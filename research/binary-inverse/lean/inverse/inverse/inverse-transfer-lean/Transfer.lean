/-
Research directed by Sepehr Karimi.
Mathematics and Lean formalization by OpenAI Codex (GPT-6.3 Astra).
Local verification, 29 December 2026 UTC.
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Data.Set.Card
import Mathlib.Order.ConditionallyCompleteLattice.Finset
import Mathlib.SetTheory.Cardinal.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Rounding a labelled real configuration to distinct positive integers

A deterministic transfer theorem for the proposed inverse Erdős–Fuchs construction.
The real configuration is an input. This file makes no assumption about how it was found.
All estimates are as the real threshold tends to positive infinity.
-/

open Set Filter Asymptotics
noncomputable section

namespace InverseTransfer

variable {ι κ : Type*}

/-! ## Counts and asymptotics -/

/-- The labels with positions at most a real threshold. Distinct labels may coincide in space. -/
def below (y : ι → ℝ) (x : ℝ) : Set ι := {i | y i ≤ x}

/-- Every left half-line contains only finitely many labels. -/
def LocallyFinite (y : ι → ℝ) : Prop := ∀ x, (below y x).Finite

/-- The number of labels in a left half-line. We use this only for locally finite inputs. -/
def count (y : ι → ℝ) (x : ℝ) : ℝ := (below y x).ncard

/-- Ordered sums of two labels, including equal labels. -/
def sums (y : ι → ℝ) (p : ι × ι) : ℝ := y p.1 + y p.2

/-- One-point count of a set of natural numbers. -/
def points (A : Set ℕ) (x : ℝ) : ℝ := {a ∈ A | (a : ℝ) ≤ x}.ncard

/-- Ordered cumulative pair count of a set, with diagonal. -/
def ordered (A : Set ℕ) (x : ℝ) : ℝ :=
  {p : ℕ × ℕ | p.1 ∈ A ∧ p.2 ∈ A ∧ (p.1 : ℝ) + p.2 ≤ x}.ncard

/-- Unordered cumulative pair count represented by pairs in increasing order. -/
def strict (A : Set ℕ) (x : ℝ) : ℝ :=
  {p : ℕ × ℕ | p.1 ∈ A ∧ p.2 ∈ A ∧ (p.1 : ℝ) + p.2 ≤ x ∧ p.1 < p.2}.ncard

/-- Unordered cumulative pair count represented by pairs in nondecreasing order. -/
def weak (A : Set ℕ) (x : ℝ) : ℝ :=
  {p : ℕ × ℕ | p.1 ∈ A ∧ p.2 ∈ A ∧ (p.1 : ℝ) + p.2 ≤ x ∧ p.1 ≤ p.2}.ncard

/-- The one-point error is bounded at all sufficiently large real thresholds. -/
def Density (f : ℝ → ℝ) (α : ℝ) : Prop :=
  (fun x ↦ f x - α * √x) =O[atTop] (fun _ : ℝ ↦ (1 : ℝ))

/-- Error of order at most the fourth root, with linear and square-root coefficients b and c. -/
def PairEstimate (f : ℝ → ℝ) (b c : ℝ) : Prop :=
  (fun x ↦ f x - (b * x + c * √x)) =O[atTop] (fun x : ℝ ↦ √(√x))

/-- The real input estimate in the parameters of the construction. -/
def RealInput (y : ι → ℝ) (α β : ℝ) : Prop :=
  LocallyFinite y ∧ Density (count y) α ∧
    PairEstimate (count (sums y)) (Real.pi * α ^ 2 / 4) (2 * α * β)

/-- The desired conclusion for an actual set of distinct positive integers. -/
def IntegerOutput (A : Set ℕ) (α β : ℝ) : Prop :=
  A.Infinite ∧ (∀ a ∈ A, 0 < a) ∧ Density (points A) α ∧
    PairEstimate (ordered A) (Real.pi * α ^ 2 / 4) (2 * α * β)

variable {y : ι → ℝ} {f g : ℝ → ℝ} {α β b c : ℝ}

theorem PairEstimate.iff_rpow :
    PairEstimate f b c ↔
      (fun x ↦ f x - (b * x + c * √x)) =O[atTop] (fun x : ℝ ↦ x ^ (1 / 4 : ℝ)) := by
  have he : (fun x : ℝ ↦ √(√x)) =ᶠ[atTop] (fun x : ℝ ↦ x ^ (1 / 4 : ℝ)) := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hx]
    norm_num
  exact isBigO_congr (EventuallyEq.refl _ _) he

theorem LocallyFinite.mono (hy : LocallyFinite y) : Monotone (count y) := by
  intro x z hxz
  exact Nat.cast_le.mpr (ncard_le_ncard (fun _ hi ↦ le_trans hi hxz) (hy z))

theorem LocallyFinite.lowerBound (hy : LocallyFinite y) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ i, 0 ≤ y i + B := by
  obtain ⟨b, hb⟩ := ((hy 0).image y).bddBelow
  refine ⟨|b|, abs_nonneg _, fun i ↦ ?_⟩
  rcases le_total (y i) 0 with hi | hi
  · have h : b ≤ y i := hb ⟨i, hi, rfl⟩
    linarith [neg_le_abs b]
  · exact add_nonneg hi (abs_nonneg b)

theorem LocallyFinite.sums (hy : LocallyFinite y) : LocallyFinite (sums y) := by
  obtain ⟨B, _, hB⟩ := hy.lowerBound
  intro x
  apply ((hy (x + B)).prod (hy (x + B))).subset
  intro p hp
  change y p.1 + y p.2 ≤ x at hp
  change y p.1 ≤ x + B ∧ y p.2 ≤ x + B
  constructor <;> linarith [hB p.1, hB p.2]

theorem Density.bound (hf : Density f α) :
    ∃ C > 0, ∀ᶠ x in atTop, |f x - α * √x| ≤ C := by
  obtain ⟨C, hC, h⟩ := isBigO_iff'.mp hf
  exact ⟨C, hC, by simpa only [Real.norm_eq_abs, abs_one, mul_one] using h⟩

theorem PairEstimate.bound (hf : PairEstimate f b c) :
    ∃ C > 0, ∀ᶠ x in atTop, |f x - (b * x + c * √x)| ≤ C * √(√x) := by
  obtain ⟨C, hC, h⟩ := isBigO_iff'.mp hf
  exact ⟨C, hC, by simpa only [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)] using h⟩

theorem Density.of_bound (C : ℝ) (h : ∀ᶠ x in atTop, |f x - α * √x| ≤ C) :
    Density f α := by
  apply IsBigO.of_bound C
  simpa only [Real.norm_eq_abs, abs_one, mul_one] using h

theorem PairEstimate.of_bound (C : ℝ)
    (h : ∀ᶠ x in atTop, |f x - (b * x + c * √x)| ≤ C * √(√x)) :
    PairEstimate f b c := by
  apply IsBigO.of_bound C
  simpa only [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)] using h

/-- Monotonicity extends the asymptotic one-point error to every real threshold. -/
theorem Density.uniform (hd : Density (count y) α) (hy : LocallyFinite y) (hα : 0 ≤ α) :
    ∃ C ≥ 0, ∀ x, |count y x - α * √x| ≤ C := by
  obtain ⟨C, hC, h⟩ := hd.bound
  obtain ⟨X, hX⟩ := eventually_atTop.mp h
  have hn (x) : 0 ≤ count y x := Nat.cast_nonneg _
  have hm : 0 ≤ α * √X := mul_nonneg hα (Real.sqrt_nonneg _)
  refine ⟨C + count y X + α * √X, by linarith [hn X], fun x ↦ ?_⟩
  rcases le_total X x with hx | hx
  · exact (hX x hx).trans (by linarith [hn X])
  · have hu := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hx) hα
    have hl := mul_nonneg hα (Real.sqrt_nonneg x)
    exact abs_le.mpr ⟨by linarith [hn x, hn X], by linarith [hy.mono hx]⟩

/-- Positive density forces infinitely many labels. -/
theorem Density.infinite (hd : Density (count y) α) (hy : LocallyFinite y) (hα : 0 < α) :
    Infinite ι := by
  obtain ⟨C, hC, h⟩ := hd.uniform hy hα.le
  refine ⟨fun hfin ↦ ?_⟩
  let t : ℝ := (C + Nat.card ι + 1) / α
  have ht : 0 ≤ t := by unfold t; positivity
  have he : α * t = C + Nat.card ι + 1 := mul_div_cancel₀ _ hα.ne'
  have hle : count y (t ^ 2) ≤ Nat.card ι := Nat.cast_le.mpr (ncard_le_card _)
  have hl := (abs_le.mp (h (t ^ 2))).1
  rw [Real.sqrt_sq ht, he] at hl
  linarith

/-! ## A bounded one-sided displacement

Order the labels lexicographically by position and then by a tie-breaking order.
Instead of recursing over this order, take the explicit maximum of the lower
bounds imposed by the preceding labels. The one-point estimate controls every
difference of ranks, and hence the maximum.
-/

/-- A square root changes by at most the square root of the translation.
The convention that the real square root vanishes on negative inputs is useful here. -/
theorem sqrt_translate (x : ℝ) {d : ℝ} (hd : 0 ≤ d) :
    √x ≤ √(x - d) + √d := by
  have h : x - d ≤ √(x - d) ^ 2 := by
    rcases le_total (x - d) 0 with h | h
    · exact h.trans (sq_nonneg _)
    · exact (Real.sq_sqrt h).ge
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  nlinarith [Real.sq_sqrt hd, mul_nonneg (Real.sqrt_nonneg (x - d)) (Real.sqrt_nonneg d)]

section Greedy

variable [LinearOrder ι]

private def key (y : ι → ℝ) (i : ι) : ℝ ×ₗ ι := toLex (y i, i)

private def past (y : ι → ℝ) (i : ι) : Set ι := {j | key y j ≤ key y i}

private def rank (y : ι → ℝ) (i : ι) : ℕ := (past y i).ncard

private def score (y : ι → ℝ) (i j : ι) : ℕ :=
  ⌊y j⌋₊ + 1 + (rank y i - rank y j)

private def greedy (y : ι → ℝ) (i : ι) : ℕ := sSup (score y i '' past y i)

private theorem key_le {i j : ι} (h : key y i ≤ key y j) : y i ≤ y j :=
  Prod.Lex.monotone_fst _ _ h

private theorem past_subset {i : ι} : past y i ⊆ below y (y i) := fun _ h ↦ key_le h

private theorem past_finite (hy : LocallyFinite y) (i : ι) : (past y i).Finite :=
  (hy (y i)).subset past_subset

private theorem rank_mono (hy : LocallyFinite y) {i j : ι} (h : key y i ≤ key y j) :
    rank y i ≤ rank y j :=
  ncard_le_ncard (fun _ hk ↦ le_trans hk h) (past_finite hy j)

private theorem rank_strict (hy : LocallyFinite y) {i j : ι} (h : key y i < key y j) :
    rank y i < rank y j := by
  apply ncard_lt_ncard _ (past_finite hy j)
  exact ⟨fun _ hk ↦ le_trans hk h.le,
    fun he ↦ h.not_ge (he (show j ∈ past y j from le_refl (key y j)))⟩

private theorem greedy_attained (hy : LocallyFinite y) (i : ι) :
    ∃ j ∈ past y i, score y i j = greedy y i :=
  (show (score y i '' past y i).Nonempty from ⟨_, i, le_refl (key y i), rfl⟩).csSup_mem
    ((past_finite hy i).image _)

private theorem score_le (hy : LocallyFinite y) {i j : ι} (hj : j ∈ past y i) :
    score y i j ≤ greedy y i :=
  le_csSup ((past_finite hy i).image _).bddAbove ⟨j, hj, rfl⟩

private theorem greedy_lower (hy : LocallyFinite y) (i : ι) : ⌊y i⌋₊ + 1 ≤ greedy y i := by
  simpa only [score, Nat.sub_self, Nat.add_zero] using
    score_le hy (show i ∈ past y i from le_refl (key y i))

private theorem greedy_strict (hy : LocallyFinite y) {i j : ι} (h : key y i < key y j) :
    greedy y i < greedy y j := by
  obtain ⟨k, hk, he⟩ := greedy_attained hy i
  rw [← he]
  apply lt_of_lt_of_le _ (score_le hy (show k ∈ past y j from le_trans hk h.le))
  have hki := rank_mono hy (show key y k ≤ key y i from hk)
  have hij := rank_strict hy h
  unfold score
  omega

private theorem greedy_injective (hy : LocallyFinite y) : Function.Injective (greedy y) := by
  intro i j h
  rcases lt_trichotomy (key y i) (key y j) with hl | he | hr
  · exact ((greedy_strict hy hl).ne h).elim
  · exact congrArg Prod.snd (toLex.injective he)
  · exact ((greedy_strict hy hr).ne h.symm).elim

private theorem rank_bounds (hy : LocallyFinite y) (i : ι) :
    count y (y i - 1) ≤ rank y i ∧ (rank y i : ℝ) ≤ count y (y i) := by
  refine ⟨Nat.cast_le.mpr (ncard_le_ncard ?_ (past_finite hy i)),
    Nat.cast_le.mpr (ncard_le_ncard past_subset (hy (y i)))⟩
  intro j hj
  change y j ≤ y i - 1 at hj
  exact Prod.Lex.le_iff.mpr (.inl (show y j < y i by linarith))

private theorem rank_difference (hy : LocallyFinite y) (hα : 0 ≤ α)
    {C : ℝ} (hC : ∀ x, |count y x - α * √x| ≤ C) {i j : ι} (hj : j ∈ past y i) :
    (rank y i : ℝ) - rank y j ≤ (y i - y j + 1) + α ^ 2 + 2 * C := by
  have hd : 0 ≤ y i - y j + 1 := by linarith [key_le (show key y j ≤ key y i from hj)]
  have hs := sqrt_translate (y i) hd
  rw [show y i - (y i - y j + 1) = y j - 1 by ring] at hs
  have hsq : α * √(y i - y j + 1) ≤ y i - y j + 1 + α ^ 2 := by
    nlinarith [sq_nonneg (α - √(y i - y j + 1)), Real.sq_sqrt hd, sq_nonneg α]
  linarith [(rank_bounds hy j).1, (rank_bounds hy i).2,
    (abs_le.mp (hC (y j - 1))).1, (abs_le.mp (hC (y i))).2, mul_le_mul_of_nonneg_left hs hα]

private theorem greedy_upper (hy : LocallyFinite y) (hα : 0 ≤ α)
    {C B : ℝ} (hC : ∀ x, |count y x - α * √x| ≤ C) (hB : 0 ≤ B)
    (hb : ∀ i, 0 ≤ y i + B) (i : ι) :
    (greedy y i : ℝ) ≤ y i + (B + 2 + α ^ 2 + 2 * C) := by
  obtain ⟨j, hj, he⟩ := greedy_attained hy i
  have hf : (⌊y j⌋₊ : ℝ) ≤ y j + B :=
    (Nat.cast_le.mpr (Nat.floor_mono (le_add_of_nonneg_right hB))).trans (Nat.floor_le (hb j))
  rw [← he, score, Nat.cast_add, Nat.cast_add, Nat.cast_one,
    Nat.cast_sub (rank_mono hy (show key y j ≤ key y i from hj))]
  linarith [rank_difference hy hα hC hj]

end Greedy

/-- Distinct positive integers can be assigned to all labels by moving only to the
right by a uniformly bounded amount. Neither sorted labels nor separated positions
are required. Even a finite number of nonpositive positions is allowed. -/
theorem bounded_displacement (hy : LocallyFinite y) (hα : 0 ≤ α) (hd : Density (count y) α) :
    ∃ (a : ι → ℕ) (D : ℝ), Function.Injective a ∧ 0 ≤ D ∧
      ∀ i, 0 < a i ∧ y i < a i ∧ (a i : ℝ) ≤ y i + D := by
  classical
  let : LinearOrder ι := linearOrderOfSTO WellOrderingRel
  obtain ⟨C, hC, hc⟩ := hd.uniform hy hα
  obtain ⟨B, hB, hb⟩ := hy.lowerBound
  refine ⟨greedy y, B + 2 + α ^ 2 + 2 * C, greedy_injective hy, by positivity, fun i ↦ ?_⟩
  have hl := greedy_lower hy i
  have hr : (⌊y i⌋₊ : ℝ) + 1 ≤ greedy y i := by exact_mod_cast hl
  exact ⟨Nat.lt_of_lt_of_le (Nat.succ_pos _) hl, (Nat.lt_floor_add_one _).trans_le hr,
    greedy_upper hy hα hc hB hb i⟩

/-! ## Count comparisons and stability of the errors -/

/-- The count after a rightward displacement of size at most d lies between the
original counts at the thresholds x − d and x. -/
def Sandwich (f g : ℝ → ℝ) (d : ℝ) : Prop :=
  ∀ x, f (x - d) ≤ g x ∧ g x ≤ f x

variable {d : ℝ} {z : ι → ℝ} {a : ι → ℕ}

theorem count_sandwich (hy : LocallyFinite y) (h : ∀ i, y i ≤ z i ∧ z i ≤ y i + d) :
    Sandwich (count y) (count z) d := by
  intro x
  have hu : below z x ⊆ below y x := fun i hi ↦ le_trans (h i).1 hi
  have hl : below y (x - d) ⊆ below z x := by
    intro i hi
    exact (h i).2.trans (le_sub_iff_add_le.mp hi)
  exact ⟨Nat.cast_le.mpr (ncard_le_ncard hl ((hy x).subset hu)),
    Nat.cast_le.mpr (ncard_le_ncard hu (hy x))⟩

theorem points_range (ha : Function.Injective a) :
    points (range a) = count (fun i ↦ (a i : ℝ)) := by
  ext x
  have he : {n ∈ range a | (n : ℝ) ≤ x} = a '' below (fun i ↦ (a i : ℝ)) x := by
    ext n
    constructor
    · rintro ⟨⟨i, rfl⟩, hi⟩
      exact ⟨i, hi, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨⟨i, rfl⟩, hi⟩
  unfold points count
  rw [he, ncard_image_of_injective _ ha]

theorem ordered_range (ha : Function.Injective a) :
    ordered (range a) = count (sums (fun i ↦ (a i : ℝ))) := by
  ext x
  have he : {p : ℕ × ℕ | p.1 ∈ range a ∧ p.2 ∈ range a ∧ (p.1 : ℝ) + p.2 ≤ x} =
      Prod.map a a '' below (sums (fun i ↦ (a i : ℝ))) x := by
    ext ⟨m, n⟩
    constructor
    · rintro ⟨⟨i, hi⟩, ⟨j, hj⟩, h⟩
      change a i = m at hi
      change a j = n at hj
      subst m n
      exact ⟨(i, j), h, rfl⟩
    · rintro ⟨⟨i, j⟩, hij, he⟩
      change (a i, a j) = (m, n) at he
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
      exact ⟨⟨i, rfl⟩, ⟨j, rfl⟩, hij⟩
  unfold ordered count
  rw [he, ncard_image_of_injective _ (ha.prodMap ha)]

/-- Both endpoint comparisons, simultaneously for every real threshold. -/
theorem range_sandwich (hy : LocallyFinite y) (ha : Function.Injective a)
    (h : ∀ i, y i ≤ a i ∧ (a i : ℝ) ≤ y i + d) :
    Sandwich (count y) (points (range a)) d ∧
      Sandwich (count (sums y)) (ordered (range a)) (2 * d) := by
  rw [points_range ha, ordered_range ha]
  refine ⟨count_sandwich hy h, count_sandwich hy.sums ?_⟩
  rintro ⟨i, j⟩
  change y i + y j ≤ (a i : ℝ) + a j ∧ (a i : ℝ) + a j ≤ y i + y j + 2 * d
  exact ⟨add_le_add (h i).1 (h j).1, by linarith [(h i).2, (h j).2]⟩

theorem Density.sandwich (hf : Density f α) (hd : 0 ≤ d) (hα : 0 ≤ α)
    (hs : Sandwich f g d) : Density g α := by
  obtain ⟨C, _, hC⟩ := hf.bound
  obtain ⟨X, hX⟩ := eventually_atTop.mp hC
  apply Density.of_bound (C + α * √d)
  filter_upwards [eventually_ge_atTop (X + d)] with x hx
  apply abs_le.mpr
  constructor
  · linarith [(abs_le.mp (hX (x - d) (by linarith))).1, (hs x).1,
      mul_le_mul_of_nonneg_left (sqrt_translate x hd) hα]
  · linarith [(abs_le.mp (hX x (by linarith))).2, (hs x).2,
      mul_nonneg hα (Real.sqrt_nonneg d)]

/-- Fixed translations alter the two-term model by a bounded amount even if the
coefficient of the square-root term is negative. -/
theorem model_translate (b c x : ℝ) (hd : 0 ≤ d) :
    b * x + c * √x ≤ b * (x - d) + c * √(x - d) + (|b| * d + |c| * √d) := by
  have h₁ := mul_le_mul_of_nonneg_right (le_abs_self b) hd
  have h₂ := mul_le_mul_of_nonneg_right (le_abs_self c)
    (sub_nonneg.mpr (Real.sqrt_le_sqrt (sub_le_self x hd)))
  have h₃ := mul_le_mul_of_nonneg_left (sqrt_translate x hd) (abs_nonneg c)
  linarith

theorem PairEstimate.sandwich (hf : PairEstimate f b c) (hd : 0 ≤ d)
    (hs : Sandwich f g d) : PairEstimate g b c := by
  obtain ⟨C, hC, hc⟩ := hf.bound
  obtain ⟨X, hX⟩ := eventually_atTop.mp hc
  let K := |b| * d + |c| * √d
  have hk : 0 ≤ K := by unfold K; positivity
  apply PairEstimate.of_bound (C + K)
  filter_upwards [eventually_ge_atTop (X + d), eventually_ge_atTop (1 : ℝ)] with x hx hx1
  have hu := (abs_le.mp (hX x (by linarith))).2
  have hl := (abs_le.mp (hX (x - d) (by linarith))).1
  have h₁ := mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt (Real.sqrt_le_sqrt (sub_le_self x hd))) hC.le
  have h₂ : K ≤ K * √(√x) := le_mul_of_one_le_right hk
    (Real.one_le_sqrt.mpr (Real.one_le_sqrt.mpr hx1))
  have h₃ : b * x + c * √x ≤ b * (x - d) + c * √(x - d) + K := model_translate _ _ _ hd
  exact abs_le.mpr ⟨by linarith [(hs x).1], by linarith [(hs x).2]⟩

/-- General deterministic transfer, with arbitrary coefficients in the pair estimate.
One assignment works at every threshold, and both sandwiches hold even for small x. -/
theorem transfer_with_map (hy : LocallyFinite y) (hα : 0 < α) (hd : Density (count y) α)
    (hp : PairEstimate (count (sums y)) b c) :
    ∃ (a : ι → ℕ) (D : ℝ), Function.Injective a ∧ 0 ≤ D ∧
      (∀ i, 0 < a i ∧ y i < a i ∧ (a i : ℝ) ≤ y i + D) ∧
      Sandwich (count y) (points (range a)) D ∧
      Sandwich (count (sums y)) (ordered (range a)) (2 * D) ∧
      (range a).Infinite ∧ Density (points (range a)) α ∧ PairEstimate (ordered (range a)) b c := by
  obtain ⟨a, D, ha, hD, h⟩ := bounded_displacement hy hα.le hd
  obtain ⟨hs, ht⟩ := range_sandwich hy ha (d := D) (fun i ↦ ⟨(h i).2.1.le, (h i).2.2⟩)
  have : Infinite ι := hd.infinite hy hα
  exact ⟨a, D, ha, hD, h, hs, ht, infinite_range_of_injective ha,
    hd.sandwich hD hα.le hs, hp.sandwich (by positivity) ht⟩

/-- The deterministic step for the inverse Erdős–Fuchs problem. For arbitrary positive
α and real β, every labelled real configuration with the asserted estimates yields one
infinite set of distinct positive integers with the same estimates. -/
theorem transfer (hα : 0 < α) (h : RealInput y α β) : ∃ A : Set ℕ, IntegerOutput A α β := by
  obtain ⟨hy, hd, hp⟩ := h
  obtain ⟨a, _, _, _, h, _, _, hi, hd', hp'⟩ := transfer_with_map hy hα hd hp
  refine ⟨range a, hi, ?_, hd', hp'⟩
  rintro _ ⟨i, rfl⟩
  exact (h i).1

/-- Direct transfer with the counts and error terms written out. The input may
have repetitions. The output is one set for all sufficiently large real x. -/
theorem of_real_points (y : ι → ℝ) (hα : 0 < α) (β : ℝ)
    (hfin : ∀ x : ℝ, {i | y i ≤ x}.Finite)
    (h₁ : (fun x : ℝ ↦ ({i | y i ≤ x}.ncard : ℝ) - α * √x)
      =O[atTop] (fun _ : ℝ ↦ (1 : ℝ)))
    (h₂ : (fun x : ℝ ↦ ({p : ι × ι | y p.1 + y p.2 ≤ x}.ncard : ℝ) -
        (Real.pi * α ^ 2 / 4 * x + 2 * α * β * √x))
      =O[atTop] (fun x : ℝ ↦ x ^ (1 / 4 : ℝ))) :
    ∃ A : Set ℕ, A.Infinite ∧ (∀ a ∈ A, 0 < a) ∧
      ((fun x : ℝ ↦ ({a ∈ A | (a : ℝ) ≤ x}.ncard : ℝ) - α * √x)
        =O[atTop] (fun _ : ℝ ↦ (1 : ℝ))) ∧
      ((fun x : ℝ ↦ ({p : ℕ × ℕ | p.1 ∈ A ∧ p.2 ∈ A ∧ (p.1 : ℝ) + p.2 ≤ x}.ncard : ℝ) -
          (Real.pi * α ^ 2 / 4 * x + 2 * α * β * √x))
        =O[atTop] (fun x : ℝ ↦ x ^ (1 / 4 : ℝ))) := by
  have h : RealInput y α β := ⟨hfin, h₁, PairEstimate.iff_rpow.mpr h₂⟩
  obtain ⟨A, hi, hp, hd, he⟩ := transfer hα h
  exact ⟨A, hi, hp, hd, PairEstimate.iff_rpow.mp he⟩

/-! ## Dilating the real configuration -/

variable {s : ℝ}

theorem below_div_sq (y : ι → ℝ) (hs : 0 < s) (x : ℝ) :
    below (fun i ↦ y i / s ^ 2) x = below y (s ^ 2 * x) := by
  ext i
  exact (div_le_iff₀ (sq_pos_of_pos hs)).trans (by rw [mul_comm x]; rfl)

theorem count_div_sq (y : ι → ℝ) (hs : 0 < s) (x : ℝ) :
    count (fun i ↦ y i / s ^ 2) x = count y (s ^ 2 * x) := by
  unfold count
  rw [below_div_sq y hs]

theorem sums_div_sq (y : ι → ℝ) (s : ℝ) :
    sums (fun i ↦ y i / s ^ 2) = fun p ↦ sums y p / s ^ 2 := by
  ext p
  exact (add_div _ _ _).symm

/-- Divide all positions by s² to multiply the density parameter by s.
The offset β is unchanged. -/
theorem RealInput.dilate (h : RealInput y α β) (hs : 0 < s) :
    RealInput (fun i ↦ y i / s ^ 2) (α * s) β := by
  obtain ⟨hy, hd, hp⟩ := h
  have ht : Tendsto (fun x : ℝ ↦ s ^ 2 * x) atTop atTop :=
    tendsto_id.const_mul_atTop (sq_pos_of_pos hs)
  refine ⟨fun x ↦ ?_, ?_, ?_⟩
  · rw [below_div_sq y hs]
    exact hy _
  · obtain ⟨C, _, hC⟩ := hd.bound
    apply Density.of_bound C
    filter_upwards [ht.eventually hC] with x hx
    rw [count_div_sq y hs, mul_assoc]
    rwa [Real.sqrt_mul (sq_nonneg s), Real.sqrt_sq hs.le] at hx
  · obtain ⟨C, _, hC⟩ := hp.bound
    apply PairEstimate.of_bound (C * √s)
    filter_upwards [ht.eventually hC] with x hx
    rw [sums_div_sq, count_div_sq _ hs, mul_assoc C]
    rw [Real.sqrt_mul (sq_nonneg s), Real.sqrt_sq hs.le, Real.sqrt_mul hs.le] at hx
    convert hx using 2
    ring

/-- Any single positive density parameter λ suffices for all positive α. -/
theorem transfer_at_density {L : ℝ} (hL : 0 < L) (hα : 0 < α) (h : RealInput y L β) :
    ∃ A : Set ℕ, IntegerOutput A α β := by
  have h' := h.dilate (div_pos hα hL)
  rw [mul_div_cancel₀ _ hL.ne'] at h'
  exact transfer hα h'

/-! ## Diagonal convention -/

theorem points_finite (A : Set ℕ) (x : ℝ) : {a ∈ A | (a : ℝ) ≤ x}.Finite :=
  (finite_Iic ⌊x⌋₊).subset (fun _ ha ↦ Nat.le_floor ha.2)

theorem ordered_finite (A : Set ℕ) (x : ℝ) :
    {p : ℕ × ℕ | p.1 ∈ A ∧ p.2 ∈ A ∧ (p.1 : ℝ) + p.2 ≤ x}.Finite := by
  apply ((points_finite A x).prod (points_finite A x)).subset
  rintro ⟨i, j⟩ ⟨hi, hj, h⟩
  change (i : ℝ) + j ≤ x at h
  exact ⟨⟨hi, (le_add_of_nonneg_right (Nat.cast_nonneg j)).trans h⟩,
    ⟨hj, (le_add_of_nonneg_left (Nat.cast_nonneg i)).trans h⟩⟩

/-- Exact unordered counts at every real threshold. The diagonal contributes
the one-point count at half the threshold. -/
theorem unordered_counts (A : Set ℕ) (x : ℝ) :
    2 * strict A x = ordered A x - points A (x / 2) ∧
    2 * weak A x = ordered A x + points A (x / 2) := by
  let P := {a ∈ A | (a : ℝ) ≤ x / 2}
  let O := {p : ℕ × ℕ | p.1 ∈ A ∧ p.2 ∈ A ∧ (p.1 : ℝ) + p.2 ≤ x}
  let S := {p : ℕ × ℕ | p.1 ∈ A ∧ p.2 ∈ A ∧ (p.1 : ℝ) + p.2 ≤ x ∧ p.1 < p.2}
  let W := {p : ℕ × ℕ | p.1 ∈ A ∧ p.2 ∈ A ∧ (p.1 : ℝ) + p.2 ≤ x ∧ p.1 ≤ p.2}
  let diag := fun a : ℕ ↦ (a, a)
  have hd : Function.Injective diag := fun _ _ h ↦ congrArg Prod.fst h
  have hp : P.Finite := points_finite A _
  have ho : O.Finite := ordered_finite A x
  have hs : S.Finite := ho.subset fun _ h ↦ ⟨h.1, h.2.1, h.2.2.1⟩
  have hw : W.Finite := ho.subset fun _ h ↦ ⟨h.1, h.2.1, h.2.2.1⟩
  have ew : W = S ∪ diag '' P := by
    ext p
    constructor
    · rintro ⟨hi, hj, hu, hle⟩
      rcases hle.lt_or_eq with hlt | he
      · exact Or.inl ⟨hi, hj, hu, hlt⟩
      · have h : (p.1 : ℝ) + p.1 ≤ x := by rwa [← he] at hu
        exact Or.inr ⟨p.1, ⟨hi, by linarith⟩, Prod.ext rfl he⟩
    · rintro (⟨hi, hj, hu, hlt⟩ | ⟨i, ⟨hi, hx⟩, rfl⟩)
      · exact ⟨hi, hj, hu, hlt.le⟩
      · exact ⟨hi, hi, show (i : ℝ) + i ≤ x by linarith, le_rfl⟩
  have eo : O = W ∪ Prod.swap '' S := by
    ext p
    constructor
    · rintro ⟨hi, hj, hu⟩
      rcases le_or_gt p.1 p.2 with hle | hgt
      · exact Or.inl ⟨hi, hj, hu, hle⟩
      · exact Or.inr ⟨p.swap, ⟨hj, hi, show (p.2 : ℝ) + p.1 ≤ x by linarith, hgt⟩, rfl⟩
    · rintro (⟨hi, hj, hu, _⟩ | ⟨q, ⟨hi, hj, hu, _⟩, rfl⟩)
      · exact ⟨hi, hj, hu⟩
      · exact ⟨hj, hi, show (q.2 : ℝ) + q.1 ≤ x by linarith⟩
  have dw : Disjoint S (diag '' P) := by
    rw [disjoint_left]
    rintro _ h ⟨i, _, rfl⟩
    exact lt_irrefl i h.2.2.2
  have do' : Disjoint W (Prod.swap '' S) := by
    rw [disjoint_left]
    rintro _ h ⟨q, hq, rfl⟩
    exact hq.2.2.2.not_ge h.2.2.2
  have cw : W.ncard = S.ncard + P.ncard := by
    rw [ew, ncard_union_eq dw hs (hp.image _), ncard_image_of_injective _ hd]
  have co : O.ncard = W.ncard + S.ncard := by
    rw [eo, ncard_union_eq do' hw (hs.image _), ncard_image_of_injective _ Prod.swap_injective]
  change 2 * (S.ncard : ℝ) = O.ncard - (P.ncard : ℝ) ∧
    2 * (W.ncard : ℝ) = O.ncard + (P.ncard : ℝ)
  rw [co, cw]
  push_cast
  constructor <;> ring

theorem Density.half (hd : Density g α) : Density (fun x ↦ g (x / 2)) (α / √2) := by
  obtain ⟨C, _, hC⟩ := hd.bound
  have ht : Tendsto (fun x : ℝ ↦ x / 2) atTop atTop :=
    tendsto_id.atTop_div_const (by norm_num)
  apply Density.of_bound C
  filter_upwards [ht.eventually hC] with x hx
  rw [Real.sqrt_div' x (by norm_num : (0 : ℝ) ≤ 2)] at hx
  convert hx using 2
  ring

/-- A signed point-count correction changes just the square-root coefficient. -/
theorem PairEstimate.half_with_correction {u : ℝ → ℝ} {ε : ℝ}
    (hp : PairEstimate f b c) (hd : Density g α)
    (he : ∀ x, 2 * u x = f x + ε * g x) :
    PairEstimate u (b / 2) ((c + ε * α) / 2) := by
  obtain ⟨C, _, hC⟩ := hp.bound
  obtain ⟨E, hE, he'⟩ := hd.bound
  apply PairEstimate.of_bound ((C + |ε| * E) / 2)
  filter_upwards [hC, he', eventually_ge_atTop (1 : ℝ)] with x hx hy hx1
  have hm : |ε * (g x - α * √x)| ≤ |ε| * E := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left hy (abs_nonneg ε)
  have hE' : |ε| * E ≤ |ε| * E * √(√x) :=
    le_mul_of_one_le_right (by positivity) (Real.one_le_sqrt.mpr (Real.one_le_sqrt.mpr hx1))
  have h₁ := abs_le.mp hx
  have h₂ := abs_le.mp hm
  exact abs_le.mpr ⟨by linarith [he x], by linarith [he x]⟩

/-- Both unordered estimates hold for the same set, with opposite diagonal shifts. -/
theorem IntegerOutput.unordered {A : Set ℕ} (h : IntegerOutput A α β) :
    PairEstimate (strict A) (Real.pi * α ^ 2 / 8) (α * (β - 1 / (2 * √2))) ∧
    PairEstimate (weak A) (Real.pi * α ^ 2 / 8) (α * (β + 1 / (2 * √2))) := by
  obtain ⟨_, _, hd, hp⟩ := h
  constructor
  · have h' := hp.half_with_correction (u := strict A) (ε := -1) hd.half
      (fun x ↦ by simpa only [neg_one_mul, ← sub_eq_add_neg] using (unordered_counts A x).1)
    convert h' using 1 <;> ring
  · have h' := hp.half_with_correction (u := weak A) (ε := 1) hd.half
      (fun x ↦ by simpa only [one_mul] using (unordered_counts A x).2)
    convert h' using 1 <;> ring

/-! ## Changing a finite number of labels

An integer shift of the offset β can be achieved by inserting or removing labels.
This argument does not require their positions to be in any particular initial segment.
-/

/-- Adjoin a new label at position t, even if a label there already exists. -/
def extend (y : ι → ℝ) (t : ℝ) : Option ι → ℝ
  | none => t
  | some i => y i

theorem LocallyFinite.extend (hy : LocallyFinite y) (t : ℝ) : LocallyFinite (extend y t) := by
  intro x
  apply (((hy x).image some).insert none).subset
  rintro (_ | i) hi
  · exact mem_insert _ _
  · exact mem_insert_of_mem _ ⟨i, hi, rfl⟩

theorem LocallyFinite.restrict (hy : LocallyFinite y) {e : κ → ι} (he : Function.Injective e) :
    LocallyFinite (y ∘ e) := by
  intro x
  apply Set.Finite.of_finite_image _ he.injOn
  apply (hy x).subset
  rintro _ ⟨i, hi, rfl⟩
  exact hi

theorem count_relabel (y : ι → ℝ) (e : κ ≃ ι) : count (y ∘ e) = count y := by
  ext x
  have he : e '' below (y ∘ e) x = below y x := by
    ext i
    constructor
    · rintro ⟨j, hj, rfl⟩
      exact hj
    · intro hi
      obtain ⟨j, rfl⟩ := e.surjective i
      exact ⟨j, hi, rfl⟩
  unfold count
  rw [← he, ncard_image_of_injective _ e.injective]

theorem RealInput.relabel (h : RealInput y α β) (e : κ ≃ ι) : RealInput (y ∘ e) α β := by
  obtain ⟨hy, hd, hp⟩ := h
  refine ⟨hy.restrict e.injective, by rwa [count_relabel], ?_⟩
  change PairEstimate (count (sums y ∘ e.prodCongr e)) _ _
  rwa [count_relabel]

theorem count_extend (hy : LocallyFinite y) {t x : ℝ} (ht : t ≤ x) :
    count (extend y t) x = count y x + 1 := by
  have he : below (extend y t) x = insert none (some '' below y x) := by
    ext i
    cases i <;> simp [below, extend, ht]
  unfold count
  rw [he, ncard_insert_of_notMem (by simp) ((hy x).image _),
    ncard_image_of_injective _ (Option.some_injective ι), Nat.cast_add, Nat.cast_one]

/-- The two orders of pairs involving the new label give two copies of the shifted
old point count. The new diagonal contributes one. -/
theorem pairs_extend (hy : LocallyFinite y) {t x : ℝ} (ht : 2 * t ≤ x) :
    count (sums (extend y t)) x = count (sums y) x + 2 * count y (x - t) + 1 := by
  let l : ι → Option ι × Option ι := fun i ↦ (some i, none)
  let r : ι → Option ι × Option ι := fun i ↦ (none, some i)
  let S := Prod.map some some '' below (sums y) x
  let L := l '' below y (x - t)
  let R := r '' below y (x - t)
  have il : Function.Injective l := fun _ _ h ↦ Option.some.inj (congrArg Prod.fst h)
  have ir : Function.Injective r := fun _ _ h ↦ Option.some.inj (congrArg Prod.snd h)
  have fs : S.Finite := (hy.sums x).image _
  have fl : L.Finite := (hy (x - t)).image _
  have fr : R.Finite := (hy (x - t)).image _
  have he : below (sums (extend y t)) x = insert (none, none) (S ∪ (L ∪ R)) := by
    ext ⟨i, j⟩
    cases i <;> cases j <;>
      simp [below, sums, extend, S, L, R, l, r, Prod.exists, Prod.map,
        show t + t ≤ x by linarith, le_sub_iff_add_le, add_comm t]
  have d₀ : (none, none) ∉ S ∪ (L ∪ R) := by
    simp [S, L, R, l, r, Prod.map]
  have d₁ : Disjoint S (L ∪ R) := by
    rw [disjoint_left]
    rintro _ ⟨⟨i, j⟩, _, rfl⟩ (⟨k, _, he⟩ | ⟨k, _, he⟩) <;>
      simp [l, r, Prod.map] at he
  have d₂ : Disjoint L R := by
    rw [disjoint_left]
    rintro _ ⟨i, _, rfl⟩ ⟨j, _, he⟩
    simp [l, r] at he
  have vS : S.ncard = (below (sums y) x).ncard :=
    ncard_image_of_injective _ ((Option.some_injective ι).prodMap (Option.some_injective ι))
  have vL : L.ncard = (below y (x - t)).ncard := ncard_image_of_injective _ il
  have vR : R.ncard = (below y (x - t)).ncard := ncard_image_of_injective _ ir
  unfold count
  rw [he, ncard_insert_of_notMem d₀ (fs.union (fl.union fr)),
    ncard_union_eq d₁ fs (fl.union fr), ncard_union_eq d₂ fl fr, vS, vL, vR]
  push_cast
  ring

/-- The error in the density formula stays bounded under any fixed translation. -/
theorem Density.translate (h : Density f α) (t : ℝ) : Density (fun x ↦ f (x - t)) α := by
  obtain ⟨C, _, hC⟩ := h.bound
  obtain ⟨X, hX⟩ := eventually_atTop.mp hC
  apply Density.of_bound (C + |α| * √|t|)
  filter_upwards [eventually_ge_atTop (X + t)] with x hx
  have h₁ : √x ≤ √(x - t) + √|t| :=
    (sqrt_translate x (abs_nonneg t)).trans
      (add_le_add_left (Real.sqrt_le_sqrt (by linarith [le_abs_self t])) _)
  have h₂ : √(x - t) ≤ √x + √|t| :=
    (sqrt_translate (x - t) (abs_nonneg t)).trans
      (add_le_add_left (Real.sqrt_le_sqrt (by linarith [neg_le_abs t])) _)
  have h₃ : |α * √(x - t) - α * √x| ≤ |α| * √|t| := by
    rw [← mul_sub, abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_nonneg α)
  exact (abs_sub_le _ (α * √(x - t)) _).trans (add_le_add (hX _ (by linarith)) h₃)

theorem Density.add_one_iff (he : ∀ᶠ x in atTop, g x = f x + 1) :
    Density g α ↔ Density f α := by
  constructor
  · intro hg
    obtain ⟨C, _, hC⟩ := hg.bound
    apply Density.of_bound (C + 1)
    filter_upwards [he, hC] with x hx h
    exact abs_le.mpr ⟨by linarith [(abs_le.mp h).1], by linarith [(abs_le.mp h).2]⟩
  · intro hf
    obtain ⟨C, _, hC⟩ := hf.bound
    apply Density.of_bound (C + 1)
    filter_upwards [he, hC] with x hx h
    exact abs_le.mpr ⟨by linarith [(abs_le.mp h).1], by linarith [(abs_le.mp h).2]⟩

theorem PairEstimate.add_label_iff {u : ℝ → ℝ} (hd : Density u α)
    (he : ∀ᶠ x in atTop, g x = f x + 2 * u x + 1) :
    PairEstimate g b (2 * α * (β + 1)) ↔ PairEstimate f b (2 * α * β) := by
  obtain ⟨E, hE, he'⟩ := hd.bound
  have hK (x : ℝ) (hx : 1 ≤ x) : 2 * E + 1 ≤ (2 * E + 1) * √(√x) :=
    le_mul_of_one_le_right (by positivity) (Real.one_le_sqrt.mpr (Real.one_le_sqrt.mpr hx))
  constructor
  · intro hg
    obtain ⟨C, _, hC⟩ := hg.bound
    apply PairEstimate.of_bound (C + (2 * E + 1))
    filter_upwards [he, hC, he', eventually_ge_atTop (1 : ℝ)] with x hx h hu hx1
    have h₁ := abs_le.mp h
    have h₂ := abs_le.mp hu
    exact abs_le.mpr ⟨by linarith [hK x hx1], by linarith [hK x hx1]⟩
  · intro hf
    obtain ⟨C, _, hC⟩ := hf.bound
    apply PairEstimate.of_bound (C + (2 * E + 1))
    filter_upwards [he, hC, he', eventually_ge_atTop (1 : ℝ)] with x hx h hu hx1
    have h₁ := abs_le.mp h
    have h₂ := abs_le.mp hu
    exact abs_le.mpr ⟨by linarith [hK x hx1], by linarith [hK x hx1]⟩

theorem extend_iff (hy : LocallyFinite y) (t : ℝ) :
    RealInput (extend y t) α (β + 1) ↔ RealInput y α β := by
  have hd : Density (count (extend y t)) α ↔ Density (count y) α :=
    Density.add_one_iff ((eventually_ge_atTop t).mono fun _ hx ↦ count_extend hy hx)
  have hp (h : Density (count y) α) :
      PairEstimate (count (sums (extend y t))) (Real.pi * α ^ 2 / 4) (2 * α * (β + 1)) ↔
        PairEstimate (count (sums y)) (Real.pi * α ^ 2 / 4) (2 * α * β) :=
    PairEstimate.add_label_iff (h.translate t)
      ((eventually_ge_atTop (2 * t)).mono fun _ hx ↦ pairs_extend hy hx)
  exact ⟨fun h ↦ ⟨hy, hd.mp h.2.1, (hp (hd.mp h.2.1)).mp h.2.2⟩,
    fun h ↦ ⟨hy.extend t, hd.mpr h.2.1, (hp h.2.1).mpr h.2.2⟩⟩

/-- Delete any one label and decrease the offset by exactly one. -/
theorem RealInput.delete (h : RealInput y α β) (i : ι) :
    RealInput (fun j : {j // j ≠ i} ↦ y j.val) α (β - 1) := by
  classical
  have h' := h.relabel (Equiv.optionSubtypeNe i)
  have he : y ∘ Equiv.optionSubtypeNe i =
      extend (fun j : {j // j ≠ i} ↦ y j.val) (y i) := by
    ext j
    cases j <;> rfl
  rw [he] at h'
  have hy : LocallyFinite (fun j : {j // j ≠ i} ↦ y j.val) :=
    h.1.restrict Subtype.val_injective
  apply (extend_iff hy (y i)).mp
  rwa [sub_add_cancel]

private def splitFirst (ι : Type*) (n : ℕ) : (ι ⊕ Fin (n + 1)) ≃ Option (ι ⊕ Fin n) where
  toFun := Sum.elim (fun i ↦ some (.inl i)) (Fin.cases none (fun i ↦ some (.inr i)))
  invFun
    | none => .inr 0
    | some (.inl i) => .inl i
    | some (.inr i) => .inr i.succ
  left_inv := by
    rintro (i | i)
    · rfl
    · cases i using Fin.cases <;> rfl
  right_inv := by
    rintro (_ | (i | i)) <;> rfl

/-- Any n extra real positions, with repetitions permitted, increase β by n. -/
theorem RealInput.append (h : RealInput y α β) {n : ℕ} (w : Fin n → ℝ) :
    RealInput (Sum.elim y w) α (β + n) := by
  induction n with
  | zero =>
    have he : Sum.elim y w = y ∘ Equiv.sumEmpty ι (Fin 0) := by
      funext p
      rcases p with i | i
      · rfl
      · exact Fin.elim0 i
    rw [he, Nat.cast_zero, add_zero]
    exact h.relabel _
  | succ n ih =>
    let z := Sum.elim y (fun i : Fin n ↦ w i.succ)
    have hz : RealInput z α (β + n) := ih _
    have he : Sum.elim y w = extend z (w 0) ∘ splitFirst ι n := by
      funext p
      rcases p with i | i
      · rfl
      · cases i using Fin.cases <;> rfl
    rw [he, Nat.cast_succ, ← add_assoc]
    exact ((extend_iff hz.1 (w 0)).mpr hz).relabel _

/-! ## One fixed density and one unit interval of offsets suffice -/

universe u

/-- An example in real positions, labelled by an arbitrary type in one universe. -/
def RealExample (α β : ℝ) : Prop := ∃ (ι : Type u) (y : ι → ℝ), RealInput y α β

/-- The hypothesis needed at a single fixed positive density parameter L. -/
def UnitFamily (L : ℝ) : Prop := ∀ b : ℝ, |b| ≤ 1 / 2 → RealExample.{u} L b

theorem RealExample.integer_shift (hα : 0 < α) (h : RealExample.{u} α β) (n : ℤ) :
    RealExample.{u} α (β + n) := by
  induction n using Int.inductionOn' with
  | b => exact 0
  | zero => simpa using h
  | succ k _ ih =>
    obtain ⟨ι, y, hy⟩ := ih
    refine ⟨Option ι, extend y 0, ?_⟩
    rw [Int.cast_add, Int.cast_one, ← add_assoc]
    exact (extend_iff hy.1 0).mpr hy
  | pred k _ ih =>
    obtain ⟨ι, y, hy⟩ := ih
    have : Infinite ι := hy.2.1.infinite hy.1 hα
    obtain ⟨i⟩ := Infinite.nonempty ι
    refine ⟨{j // j ≠ i}, fun j ↦ y j.val, ?_⟩
    rw [Int.cast_sub, Int.cast_one, ← add_sub_assoc]
    exact hy.delete i

variable {L : ℝ}

theorem UnitFamily.all_offsets (h : UnitFamily.{u} L) (hL : 0 < L) (β : ℝ) :
    RealExample.{u} L β := by
  let n := ⌊β + 1 / 2⌋
  have hn : |β - (n : ℝ)| ≤ 1 / 2 := by
    unfold n
    exact abs_le.mpr ⟨by linarith [Int.floor_le (β + 1 / 2)], by
      linarith [Int.lt_floor_add_one (β + 1 / 2)]⟩
  simpa only [sub_add_cancel] using (h _ hn).integer_shift hL n

/-- A family at one positive L gives the proposed conclusion for all α and β.
The label type and the chosen real example may vary with the offset. -/
theorem UnitFamily.transfer (h : UnitFamily.{u} L) (hL : 0 < L) (hα : 0 < α) (β : ℝ) :
    ∃ A : Set ℕ, IntegerOutput A α β := by
  obtain ⟨_, _, hy⟩ := h.all_offsets hL β
  exact transfer_at_density hL hα hy

/-- Expanded statement using standard big-O notation and the real fourth root. -/
theorem main (hL : 0 < L) (h : UnitFamily.{u} L) :
    ∀ α : ℝ, 0 < α → ∀ β : ℝ, ∃ A : Set ℕ, A.Infinite ∧ (∀ a ∈ A, 0 < a) ∧
      ((fun x ↦ points A x - α * √x) =O[atTop] (fun _ : ℝ ↦ (1 : ℝ))) ∧
      ((fun x ↦ ordered A x - (Real.pi * α ^ 2 / 4 * x + 2 * α * β * √x))
        =O[atTop] (fun x : ℝ ↦ x ^ (1 / 4 : ℝ))) := by
  intro α hα β
  obtain ⟨A, hi, hp, hd, he⟩ := h.transfer hL hα β
  exact ⟨A, hi, hp, hd, PairEstimate.iff_rpow.mp he⟩

/-- The linear slope can be any positive real number. The second coefficient can
also be prescribed independently, in particular as zero. -/
theorem UnitFamily.any_slope (h : UnitFamily.{u} L) (hL : 0 < L) (hb : 0 < b) (c : ℝ) :
    ∃ A : Set ℕ, A.Infinite ∧ (∀ a ∈ A, 0 < a) ∧
      Density (points A) (2 * √(b / Real.pi)) ∧ PairEstimate (ordered A) b c := by
  let a := 2 * √(b / Real.pi)
  have ha : 0 < a := by unfold a; positivity
  have hs : Real.pi * a ^ 2 / 4 = b := by
    unfold a
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    field_simp
    ring
  obtain ⟨A, hi, hp, hd, he⟩ := h.transfer hL ha (c / (2 * a))
  rw [hs, mul_div_cancel₀ c (by positivity : 2 * a ≠ 0)] at he
  exact ⟨A, hi, hp, hd, he⟩

/-- The two unordered conventions yield separate examples with no secondary term. -/
theorem UnitFamily.unordered_examples (h : UnitFamily.{u} L) (hL : 0 < L) (hα : 0 < α) :
    (∃ A : Set ℕ, A.Infinite ∧ (∀ a ∈ A, 0 < a) ∧ Density (points A) α ∧
      PairEstimate (strict A) (Real.pi * α ^ 2 / 8) 0) ∧
    (∃ B : Set ℕ, B.Infinite ∧ (∀ a ∈ B, 0 < a) ∧ Density (points B) α ∧
      PairEstimate (weak B) (Real.pi * α ^ 2 / 8) 0) := by
  obtain ⟨A, hA⟩ := h.transfer hL hα (1 / (2 * √2))
  obtain ⟨B, hB⟩ := h.transfer hL hα (-(1 / (2 * √2)))
  refine ⟨⟨A, hA.1, hA.2.1, hA.2.2.1, ?_⟩, ⟨B, hB.1, hB.2.1, hB.2.2.1, ?_⟩⟩
  · simpa only [sub_self, mul_zero] using hA.unordered.1
  · simpa only [neg_add_cancel, mul_zero] using hB.unordered.2

end InverseTransfer
