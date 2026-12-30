/-
Cyclic Fuglede, partial Gram matrices on one open arm.

Research direction: Sepehr Karimi.
Mathematics, formalization and explanatory text: OpenAI Codex (GPT-6.3 Astra).
-/
import Mathlib.Data.Complex.BigOperators
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
On an open arm the sign of a column does not occur. We index only columns of
positive weight. We use the complex Gram matrix and its entrywise real part.
The latter is all the descent needs. Neither unit moduli nor rationality of
the weights are needed once the frame and the rank hypothesis are available.
-/

noncomputable section

open Finset
open scoped ComplexConjugate

namespace CF

/-- Weighted complex columns whose full Gram matrix is a scalar matrix. -/
structure Frame (X J : Type) [Fintype J] [DecidableEq X] where
  mass : ℝ
  w : J → ℝ
  pos : ∀ j, 0 < w j
  v : X → J → ℂ
  tight : ∀ x y, (∑ j, (w j : ℂ) * v x j * conj (v y j)) =
    if x = y then (mass : ℂ) else 0

namespace Frame

variable {X J : Type} [Fintype J] [DecidableEq X] (F : Frame X J)

/-- Keep exactly the columns in `s`. -/
def gram (s : Finset J) (x y : X) : ℂ :=
  ∑ j ∈ s, (F.w j : ℂ) * F.v x j * conj (F.v y j)

/-- Quadratic form on a row subset, with row coefficients `c`. -/
def form (s : Finset J) (a : Finset X) (c : X → ℂ) : ℝ :=
  (∑ x ∈ a, ∑ y ∈ a, c x * F.gram s x y * conj (c y)).re

/-- Test a partial Gram matrix on any linear combination of rows. -/
theorem form_eq (s : Finset J) (a : Finset X) (c : X → ℂ) :
    F.form s a c = ∑ j ∈ s, F.w j * Complex.normSq (∑ x ∈ a, c x * F.v x j) := by
  have h : (∑ x ∈ a, ∑ y ∈ a, c x * F.gram s x y * conj (c y)) =
      ∑ j ∈ s, (F.w j : ℂ) * ((∑ x ∈ a, c x * F.v x j) *
        conj (∑ x ∈ a, c x * F.v x j)) := by
    unfold gram
    simp only [mul_sum, sum_mul, map_sum, map_mul]
    simp_rw [show ∀ x : X, (∑ y ∈ a, ∑ j ∈ s,
        c x * ((F.w j : ℂ) * F.v x j * conj (F.v y j)) * conj (c y)) =
        ∑ j ∈ s, ∑ y ∈ a, c x * ((F.w j : ℂ) * F.v x j * conj (F.v y j)) *
          conj (c y) from fun _ => sum_comm]
    rw [sum_comm]
    apply sum_congr rfl
    intro j _
    rw [sum_comm]
    apply sum_congr rfl
    intro x _
    apply sum_congr rfl
    intro y _
    ring
  unfold form
  rw [h, Complex.re_sum]
  simp only [Complex.mul_conj, ← Complex.ofReal_mul, Complex.ofReal_re]

theorem form_nonneg (s : Finset J) (a : Finset X) (c : X → ℂ) :
    0 ≤ F.form s a c := by
  rw [F.form_eq]
  exact sum_nonneg fun j _ => mul_nonneg (F.pos j).le (Complex.normSq_nonneg _)

theorem form_split [DecidableEq J] (s : Finset J) (a : Finset X) (c : X → ℂ) :
    F.form s a c + F.form sᶜ a c = F.form univ a c := by
  simp only [F.form_eq]
  exact sum_add_sum_compl _ _

theorem form_full (a : Finset X) (c : X → ℂ) :
    F.form univ a c = F.mass * ∑ x ∈ a, Complex.normSq (c x) := by
  have h : ∀ x ∈ a, (∑ y ∈ a, c x * F.gram univ x y * conj (c y)) =
      (F.mass : ℂ) * Complex.normSq (c x) := by
    intro x hx
    rw [sum_eq_single_of_mem x hx]
    · simp only [gram, F.tight, if_true, ← Complex.mul_conj]
      ring
    · intro y _ hne
      simp [gram, F.tight, Ne.symm hne]
  unfold form
  rw [sum_congr rfl h, Complex.re_sum, mul_sum]
  simp only [← Complex.ofReal_mul, Complex.ofReal_re]

/-- The upper bound in (gram), including arbitrary complex test vectors. -/
theorem form_le [DecidableEq J] (s : Finset J) (a : Finset X) (c : X → ℂ) :
    F.form s a c ≤ F.mass * ∑ x ∈ a, Complex.normSq (c x) := by
  rw [← F.form_full, ← F.form_split s]
  exact le_add_of_nonneg_right (F.form_nonneg _ _ _)

/-- The real part of a kernel entry. -/
def K (s : Finset J) (x y : X) : ℝ := (F.gram s x y).re

theorem form_ones (s : Finset J) (a : Finset X) :
    F.form s a (fun _ => 1) = ∑ x ∈ a, ∑ y ∈ a, F.K s x y := by
  simp [form, K]

/-- Equal rows of the real Gram block force equal entries in every
retained column. This recovers constancy on prefixes from the unsigned
kernel law, with no extra hypothesis about individual retained columns. -/
theorem flat_of_gram (s : Finset J) (x y : X)
    (hx : F.K s x x = F.K s x y) (hy : F.K s y y = F.K s y x)
    (j : J) (hj : j ∈ s) : F.v x j = F.v y j := by
  have hdiff : (∑ i ∈ s, F.w i * Complex.normSq (F.v x i - F.v y i)) =
      (F.K s x x - F.K s x y) + (F.K s y y - F.K s y x) := by
    simp only [K, gram, Complex.re_sum]
    rw [← sum_sub_distrib, ← sum_sub_distrib, ← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    rw [← Complex.ofReal_re (F.w i * _), Complex.ofReal_mul, ← Complex.mul_conj,
      ← Complex.sub_re, ← Complex.sub_re, ← Complex.add_re, map_sub]
    congr 1
    ring
  by_contra hne
  have hpos : 0 < ∑ i ∈ s, F.w i * Complex.normSq (F.v x i - F.v y i) :=
    sum_pos' (fun i _ => mul_nonneg (F.pos i).le (Complex.normSq_nonneg _))
      ⟨j, hj, mul_pos (F.pos j) (Complex.normSq_pos.mpr (sub_ne_zero.mpr hne))⟩
  rw [hdiff, hx, hy, sub_self, sub_self, add_zero] at hpos
  exact lt_irrefl _ hpos

variable [Fintype X]

theorem sum_K_full (x : X) : (∑ y, F.K univ x y) = F.mass := by
  simp [K, gram, F.tight, apply_ite Complex.re]

variable [DecidableEq J]

/-- If the discarded columns have zero sum, the retained kernel has the same
row sums as the full one. The identity is complex, before taking real parts. -/
theorem sum_gram_of_annihilation (s : Finset J)
    (h : ∀ j ∉ s, (∑ x, F.v x j) = 0) (x : X) :
    (∑ y, F.gram s x y) = (F.mass : ℂ) := by
  have hkill : (∑ y, F.gram sᶜ x y) = 0 := by
    unfold gram
    rw [sum_comm]
    apply sum_eq_zero
    intro j hj
    rw [← mul_sum, ← map_sum, h j (mem_compl.mp hj), map_zero, mul_zero]
  calc
    _ = (∑ y, F.gram s x y) + ∑ y, F.gram sᶜ x y := by rw [hkill, add_zero]
    _ = ∑ y, F.gram univ x y := by
      rw [← sum_add_distrib]
      exact sum_congr rfl fun _ _ => sum_add_sum_compl _ _
    _ = _ := by simp [gram, F.tight]

theorem sum_K_of_annihilation (s : Finset J)
    (h : ∀ j ∉ s, (∑ x, F.v x j) = 0) (x : X) :
    (∑ y, F.K s x y) = F.mass := by
  unfold K
  rw [← Complex.re_sum, F.sum_gram_of_annihilation s h, Complex.ofReal_re]

/-- Identity behind the indicator test in the varying-digit case of
`first.tex`. The sum across a cut is a sum of squares for discarded columns. -/
theorem cut_eq (s : Finset J) (a : Finset X)
    (h : ∀ j ∉ s, (∑ x, F.v x j) = 0) :
    (∑ x ∈ a, ∑ y ∈ aᶜ, F.K s x y) = F.form sᶜ a (fun _ => 1) := by
  apply add_left_cancel (a := F.form s a (fun _ => 1))
  rw [F.form_split, F.form_ones, F.form_ones, ← sum_add_distrib]
  apply sum_congr rfl
  intro x hx
  rw [sum_add_sum_compl, F.sum_K_of_annihilation s h]
  simp [K, gram, F.tight, apply_ite Complex.re, hx]

theorem cut_nonneg (s : Finset J) (a : Finset X)
    (h : ∀ j ∉ s, (∑ x, F.v x j) = 0) :
    0 ≤ ∑ x ∈ a, ∑ y ∈ aᶜ, F.K s x y := by
  rw [F.cut_eq s a h]
  exact F.form_nonneg _ _ _

/-- At a varying next letter, the simultaneous-order test would force
uniform splitting if both orders were present. The cut test rules this out.
Here `u` and `v` are the **unsigned** weights. -/
theorem varying_digit [Nonempty X] {B : Type} [DecidableEq B] [Nontrivial B]
    (s : Finset J) (child : X → B) {p u v : ℝ}
    (hp : 0 < p) (hv : 0 ≤ v) (huv : u - v = 1)
    (hkill : ∀ j ∉ s, (∑ x, F.v x j) = 0)
    (hker : ∀ x y, child x ≠ child y → F.K s x y = 1 - u - (p - 1) * v)
    (hsplit : 0 < v → ∀ i k, #{x | child x = i} = #{x | child x = k}) :
    v = 0 ∧ u = 1 := by
  suffices v = 0 from ⟨this, by linarith⟩
  by_contra! hv0
  have hv' : 0 < v := lt_of_le_of_ne hv (Ne.symm hv0)
  obtain ⟨x₀⟩ := ‹Nonempty X›
  obtain ⟨k, hk⟩ := exists_ne (child x₀)
  let a : Finset X := {x | child x = child x₀}
  have ha : a.Nonempty := ⟨x₀, by simp [a]⟩
  have hb : aᶜ.Nonempty := by
    have h : 0 < #{x | child x = k} := by
      rw [hsplit hv' k (child x₀)]
      exact card_pos.mpr ha
    obtain ⟨y, hy⟩ := card_pos.mp h
    exact ⟨y, by simp [a, (mem_filter.mp hy).2, hk]⟩
  apply (not_lt_of_ge (F.cut_nonneg s a hkill))
  apply sum_neg _ ha
  intro x hx
  apply sum_neg _ hb
  intro y hy
  have hne : child x ≠ child y := by
    intro h
    apply mem_compl.mp hy
    exact mem_filter.mpr ⟨mem_univ _, h ▸ (mem_filter.mp hx).2⟩
  rw [hker x y hne]
  nlinarith [mul_pos hp hv']

/-- Concrete input for the foreign-characteristic rank lemma. Entries already
lie in the subring `A` of ℂ. Only that ring is mapped to characteristic two.
The last field spells out full row rank on the supported columns. -/
structure AtTwo (k : Type) [Field k] where
  A : Subring ℂ
  mem : ∀ x j, F.v x j ∈ A
  red : A →+* k
  rank : ∀ c : X → k,
    (∀ j, (∑ x, c x * red ⟨F.v x j, mem x j⟩) = 0) → ∀ x, c x = 0

variable {k : Type} [Field k]

omit [DecidableEq J] in
/-- An exact zero in a supported column reduces to zero, without any
assumption about reduction of the weights. -/
theorem AtTwo.reduce_zero (R : F.AtTwo k) (j : J)
    (h : (∑ x, F.v x j) = 0) :
    (∑ x, R.red ⟨F.v x j, R.mem x j⟩) = 0 := by
  have hA : (∑ x, (⟨F.v x j, R.mem x j⟩ : R.A)) = 0 := by
    apply Subtype.ext
    change R.A.subtype (∑ x, (⟨F.v x j, R.mem x j⟩ : R.A)) = R.A.subtype 0
    rw [map_sum, map_zero]
    exact h
  rw [← map_sum, hA, map_zero]

omit [DecidableEq X] in
/-- Any function constant on the fibres of an even partition has zero sum
in characteristic two. Only occupied fibres are considered. -/
theorem even_fibre_sum [CharP k 2] {B : Type} [DecidableEq B]
    (node : X → B) (g : X → k)
    (he : ∀ x, Even #{y | node y = node x})
    (hc : ∀ x y, node x = node y → g x = g y) :
    (∑ x, g x) = 0 := by
  rw [← sum_fiberwise_of_maps_to (g := node) (t := univ.image node)
    (fun i hi => mem_image_of_mem node hi)]
  apply sum_eq_zero
  intro b hb
  obtain ⟨x, _, rfl⟩ := mem_image.mp hb
  have h : ∀ y ∈ univ.filter (fun y => node y = node x), g y = g x :=
    fun y hy => hc _ _ (mem_filter.mp hy).2
  rw [sum_eq_card_nsmul h, nsmul_eq_mul,
    (CharP.cast_eq_zero_iff k 2 _).mpr (even_iff_two_dvd.mp (he x)), zero_mul]

/-- At least one omitted column has nonzero sum on an open arm whenever
each retained column is constant on the cells of an even partition. -/
theorem omitted_sum_ne [CharP k 2] [Nonempty X] {B : Type} [DecidableEq B]
    (R : F.AtTwo k) (s : Finset J) (node : X → B)
    (he : ∀ x, Even #{y | node y = node x})
    (hflat : ∀ j ∈ s, ∀ x y, node x = node y → F.v x j = F.v y j) :
    ∃ j ∉ s, (∑ x, F.v x j) ≠ 0 := by
  by_contra! h
  obtain ⟨x₀⟩ := ‹Nonempty X›
  apply one_ne_zero (α := k)
  apply R.rank (fun _ => 1) _ x₀
  intro j
  simp only [one_mul]
  by_cases hj : j ∈ s
  · apply even_fibre_sum node _ he
    intro x y hxy
    exact congrArg R.red (Subtype.ext (hflat j hj x y hxy))
  · exact AtTwo.reduce_zero F R j (h j hj)

/-- A nonzero sum for an omitted column makes the uniform row-sum bound
strict. This step itself does not use a reduction to characteristic two. -/
theorem row_lt_of_omitted [Nonempty X] (s : Finset J) {D : ℝ}
    (hrow : ∀ x, (∑ y, F.K s x y) = D)
    (homit : ∃ j ∉ s, (∑ x, F.v x j) ≠ 0) :
    D < F.mass := by
  obtain ⟨j, hj, hn⟩ := homit
  have hpos : 0 < F.form sᶜ univ (fun _ => 1) := by
    rw [F.form_eq]
    simp only [one_mul]
    exact sum_pos' (fun i _ => mul_nonneg (F.pos i).le (Complex.normSq_nonneg _))
      ⟨j, mem_compl.mpr hj, mul_pos (F.pos j) (Complex.normSq_pos.mpr hn)⟩
  have hstrict : F.form s univ (fun _ => 1) < F.form univ univ (fun _ => 1) := by
    rw [← F.form_split s]
    exact lt_add_of_pos_right _ hpos
  simp only [F.form_ones, hrow, F.sum_K_full, sum_const, card_univ, nsmul_eq_mul] at hstrict
  exact lt_of_mul_lt_mul_left hstrict (Nat.cast_nonneg _)

/-- Strict inequality (strict) of `plus.tex` from the stated rank input,
constant retained columns on prefixes and even prefix populations. -/
theorem row_lt_of_even [CharP k 2] [Nonempty X] {B : Type} [DecidableEq B]
    (R : F.AtTwo k) (s : Finset J) (node : X → B) {D : ℝ}
    (he : ∀ x, Even #{y | node y = node x})
    (hflat : ∀ j ∈ s, ∀ x y, node x = node y → F.v x j = F.v y j)
    (hrow : ∀ x, (∑ y, F.K s x y) = D) :
    D < F.mass :=
  F.row_lt_of_omitted s hrow (F.omitted_sum_ne R s node he hflat)

end Frame
end CF
