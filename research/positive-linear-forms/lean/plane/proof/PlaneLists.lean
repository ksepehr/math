import TruncationDefs

/-!
# Reindexing finite cosine sums as signed geometric lists

Each list is divided by the exact common power of p. Each real Fourier
term is then split equally between opposite signs. The indexing sets may
be empty and lists with different labels may overlap.

Research directed by Sepehr Karimi. Mathematical development, formalization and
drafting by OpenAI Codex (GPT-6.3 Astra).
-/

namespace PositiveForms.Frequency.Truncation
open AddCircle
noncomputable section

variable {α ι : Type} {x y p L k s : ℕ} {C : ℝ}

/-- Reindex one list on its nonnegative integer exponent set. -/
theorem list_families (hp : p.Prime) (S : Finset α) (j w : α → ℕ) (c : α → ℝ)
    (hn : ∀ a ∈ S, w a ≠ 0)
    (hk : ∀ a ∈ S, (w a).factorization p = k)
    (hc : ∀ a ∈ S, |c a| ≤ C)
    (hj : ∀ a ∈ S, j a ≤ L)
    (hi : Set.InjOn j ↑S)
    (hscale : ∀ a ∈ S, ∀ b ∈ S, w a * x^(j b) * y^(j a) = w b * x^(j a) * y^(j b)) :
    ∃ R : Bool → Family p x y L C, ∀ z : Torus,
      ((∑ a ∈ S, c a * (fourier (w a : ℤ) z).re : ℝ) : ℂ) =
        ∑ b, (R b).eval k z := by
  let J := fun a : S => j a.val
  have hj' : Function.Injective J := fun a b he => Subtype.ext (hi a.property b.property he)
  let F := Function.extend J (fun a : S => w a.val / p^k) 0
  let A := Function.extend J (fun a : S => c a.val / 2) 0
  have hF (a : α) (ha : a ∈ S) : F (j a) = w a / p^k :=
    hj'.extend_apply (fun a : S => w a.val / p^k) 0 ⟨a, ha⟩
  have hA (a : α) (ha : a ∈ S) : A (j a) = c a / 2 :=
    hj'.extend_apply (fun a : S => c a.val / 2) 0 ⟨a, ha⟩
  have hw (a : α) (ha : a ∈ S) : p^k * F (j a) = w a := by
    rw [hF a ha, ← hk a ha]
    exact Nat.ordProj_mul_ordCompl_eq_self _ _
  have hg : Geometric p x y L (S.image j) F := by
    constructor
    · intro i h
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp h
      exact hj a ha
    · intro i h
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp h
      rw [hF a ha, ← hk a ha]
      exact Nat.coprime_ordCompl hp (hn a ha)
    · intro i hi' l hl
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hi'
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hl
      apply mul_left_cancel₀ (pow_ne_zero k hp.ne_zero)
      rw [← mul_assoc, ← mul_assoc, hw a ha, ← mul_assoc, ← mul_assoc, hw b hb]
      exact hscale a ha b hb
  have hb : ∀ i ∈ S.image j, ‖(A i : ℂ)‖ ≤ C := by
    intro i hi'
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hi'
    rw [Complex.norm_real, Real.norm_eq_abs, hA a ha, abs_div,
      show |(2:ℝ)| = 2 from abs_of_pos zero_lt_two]
    exact (half_le_self (abs_nonneg _)).trans (hc a ha)
  let R : Bool → Family p x y L C := fun b =>
    ⟨S.image j, F, if b then 1 else -1, by cases b <;> norm_num, fun i => A i, hg, hb⟩
  refine ⟨R, fun z => ?_⟩
  rw [Fintype.sum_bool, Family.eval, Family.eval]
  simp only [R, Family.index, if_true, Bool.false_eq_true, if_false, one_mul, neg_one_mul]
  rw [← Finset.sum_add_distrib, Finset.sum_image hi, Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro a ha
  have he : (p : ℤ)^k * F (j a) = w a := by exact_mod_cast hw a ha
  rw [he, hA a ha, fourier_neg, ← mul_add, Complex.add_conj]
  push_cast
  ring

/-- Partition a real polynomial by valuation, finite label and list index.
No independence of different labels and no Fourier support disjointness
between lists are needed. -/
theorem assemble_lists [Fintype ι] (hp : p.Prime) (S : Finset α)
    (w j : α → ℕ) (key : α → ι) (c : α → ℝ)
    (hn : ∀ a ∈ S, w a ≠ 0) (hk : ∀ a ∈ S, (w a).factorization p < s)
    (hc : ∀ a ∈ S, |c a| ≤ C) (hj : ∀ a ∈ S, j a ≤ L)
    (hpair : ∀ a ∈ S, ∀ b ∈ S, (w a).factorization p = (w b).factorization p →
      key a = key b → (j a = j b → a = b) ∧
      w a * x^(j b) * y^(j a) = w b * x^(j a) * y^(j b)) :
    ∃ (R : ℕ → Fin (Fintype.card (ι × Bool)) → Family p x y L C) (u : Torus → ℕ → ℝ),
      Represents R u ∧ arraySum u s =
        fun z => ∑ a ∈ S, c a * (fourier (w a : ℤ) z).re := by
  classical
  let row := fun a => (w a).factorization p
  let cell := fun (k : ℕ) (l : ι) => (S.filter (fun a => row a = k)).filter (fun a => key a = l)
  have mem (k : ℕ) (l : ι) (a : α) (ha : a ∈ cell k l) :
      (a ∈ S ∧ row a = k) ∧ key a = l := by simpa only [cell, Finset.mem_filter] using ha
  have hcell (k : ℕ) (l : ι) : ∃ R : Bool → Family p x y L C, ∀ z : Torus,
      ((∑ a ∈ cell k l, c a * (fourier (w a : ℤ) z).re : ℝ) : ℂ) =
        ∑ b, (R b).eval k z := by
    have mm := mem k l
    refine list_families hp _ j w c (fun a h => hn a (mm a h).1.1) (fun a h => (mm a h).1.2)
      (fun a h => hc a (mm a h).1.1) (fun a h => hj a (mm a h).1.1) ?_ ?_
    · intro a ha b hb
      exact (hpair a (mm a ha).1.1 b (mm b hb).1.1
        ((mm a ha).1.2.trans (mm b hb).1.2.symm) ((mm a ha).2.trans (mm b hb).2.symm)).1
    · intro a ha b hb
      exact (hpair a (mm a ha).1.1 b (mm b hb).1.1
        ((mm a ha).1.2.trans (mm b hb).1.2.symm) ((mm a ha).2.trans (mm b hb).2.symm)).2
  choose B hB using hcell
  let e := (Fintype.equivFin (ι × Bool)).symm
  let R := fun (k : ℕ) l => B k (e l).1 (e l).2
  let g := fun z : Torus => fun a => c a * (fourier (w a : ℤ) z).re
  let u := fun (z : Torus) (k : ℕ) => ∑ a ∈ S with row a = k, g z a
  refine ⟨R, u, ?_, ?_⟩
  · intro k z
    have he := e.sum_comp (fun l => (B k l.1 l.2).eval k z)
    unfold X R
    rw [he, Fintype.sum_prod_type]
    unfold u
    rw [← Finset.sum_fiberwise _ key, Complex.ofReal_sum]
    exact Finset.sum_congr rfl (fun l _ => hB k l z)
  · funext z
    exact Finset.sum_fiberwise_of_maps_to (g := row)
      (fun a ha => Finset.mem_range.mpr (hk a ha)) (g z)

end
end PositiveForms.Frequency.Truncation
