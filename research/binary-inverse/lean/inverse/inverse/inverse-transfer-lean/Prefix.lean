/-
Research directed by Sepehr Karimi.
Mathematics and Lean formalization by OpenAI Codex (GPT-6.3 Astra).
Local verification, 29 December 2026 UTC.
-/
import Transfer
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Dirac
import Mathlib.MeasureTheory.Measure.Real

/-!
# A continuous initial segment and a discrete tail

This optional transfer starts before the initial continuous mass is replaced.
The input is a finite positive Borel measure supported in a bounded interval
plus a locally finite labelled real configuration. The two estimates on their
combined counts are assumed. No estimates for the tail alone are assumed.
-/

open MeasureTheory Set Filter Asymptotics
noncomputable section

namespace InverseTransfer

open scoped ENNReal

variable {ι : Type*} {y : ι → ℝ} {μ ν : Measure ℝ} {α β B : ℝ}

/-! ## Measure counts agree with labelled counts -/

/-- The counting measure with multiplicity on all positions of the tail. -/
def atoms (y : ι → ℝ) : Measure ℝ := Measure.sum fun i ↦ Measure.dirac (y i)

/-- Cumulative mass through a real threshold. -/
def mass (μ : Measure ℝ) (x : ℝ) : ℝ := μ.real (Iic x)

/-- The region in which both ordered coordinates contribute to a pair count. -/
def sumRegion (x : ℝ) : Set (ℝ × ℝ) := {p | p.1 + p.2 ≤ x}

/-- The cumulative mass of the convolution. This is the product measure of
the inverse image of the left half-line under addition. -/
def pairMass (μ ν : Measure ℝ) (x : ℝ) : ℝ := (μ.prod ν).real (sumRegion x)

theorem measurableSet_sumRegion (x : ℝ) : MeasurableSet (sumRegion x) :=
  measurableSet_le (measurable_fst.add measurable_snd) measurable_const

theorem LocallyFinite.countable (hy : LocallyFinite y) : Countable ι := by
  apply countable_univ_iff.mp
  apply (countable_iUnion (fun n : ℕ ↦ (hy n).countable)).mono
  intro i _
  obtain ⟨n, hn⟩ := exists_nat_ge (y i)
  exact mem_iUnion.mpr ⟨n, hn⟩

theorem LocallyFinite.sfinite (hy : LocallyFinite y) : SFinite (atoms y) := by
  have : Countable ι := hy.countable
  unfold atoms
  infer_instance

private theorem dirac_sum_apply {X : Type*} [MeasurableSpace X] (v : ι → X)
    {s : Set X} (hs : MeasurableSet s) (hf : (v ⁻¹' s).Finite) :
    (Measure.sum fun i ↦ Measure.dirac (v i)) s = ((v ⁻¹' s).ncard : ℝ≥0∞) := by
  classical
  rw [Measure.sum_apply _ hs, tsum_eq_sum (s := hf.toFinset), ncard_eq_toFinset_card _ hf]
  · calc
      _ = ∑ _i ∈ hf.toFinset, (1 : ℝ≥0∞) := by
        apply Finset.sum_congr rfl
        intro i hi
        exact Measure.dirac_apply_of_mem (hf.mem_toFinset.mp hi)
      _ = _ := by simp
  · intro i hi
    have hv : v i ∉ s := fun h ↦ hi (hf.mem_toFinset.mpr h)
    rw [Measure.dirac_apply' _ hs, Set.indicator_of_notMem hv]

theorem atoms_apply (hy : LocallyFinite y) (x : ℝ) :
    atoms y (Iic x) = ((below y x).ncard : ℝ≥0∞) :=
  dirac_sum_apply y measurableSet_Iic (hy x)

theorem atoms_pair_apply (hy : LocallyFinite y) (x : ℝ) :
    (atoms y).prod (atoms y) (sumRegion x) = ((below (sums y) x).ncard : ℝ≥0∞) := by
  have : Countable ι := hy.countable
  unfold atoms
  rw [Measure.prod_sum]
  simp_rw [Measure.dirac_prod_dirac]
  exact dirac_sum_apply (fun p : ι × ι ↦ (y p.1, y p.2)) (measurableSet_sumRegion x)
    (hy.sums x)

theorem mass_atoms (hy : LocallyFinite y) : mass (atoms y) = count y := by
  ext x
  unfold mass Measure.real count
  rw [atoms_apply hy, ENNReal.toReal_natCast]

theorem pairMass_atoms (hy : LocallyFinite y) :
    pairMass (atoms y) (atoms y) = count (sums y) := by
  ext x
  unfold pairMass Measure.real count
  rw [atoms_pair_apply hy, ENNReal.toReal_natCast]

theorem pair_apply_symm (μ ν : Measure ℝ) [SFinite μ] [SFinite ν] (x : ℝ) :
    ν.prod μ (sumRegion x) = μ.prod ν (sumRegion x) := by
  have hs : Prod.swap ⁻¹' sumRegion x = sumRegion x := by
    ext ⟨a, b⟩
    exact show b + a ≤ x ↔ a + b ≤ x by rw [add_comm]
  rw [← Measure.prod_swap, Measure.map_apply measurable_swap (measurableSet_sumRegion x), hs]

/-! ## The two mixed terms -/


/-- The finite initial measure is supported on [0,B], up to null sets. -/
def Initial (μ : Measure ℝ) (B : ℝ) : Prop := 0 ≤ B ∧ ∀ᵐ t ∂μ, t ∈ Icc 0 B

private theorem mixed_upper (hy : LocallyFinite y) (hμ : Initial μ B) (x : ℝ) :
    μ.prod (atoms y) (sumRegion x) ≤ μ univ * atoms y (Iic x) := by
  have : SFinite (atoms y) := hy.sfinite
  rw [← Measure.prod_prod]
  apply measure_mono_ae
  have hf : ∀ᵐ p ∂μ.prod (atoms y), p.1 ∈ Icc 0 B :=
    Measure.quasiMeasurePreserving_fst.ae hμ.2
  filter_upwards [hf] with p hp
  intro h
  change p.1 + p.2 ≤ x at h
  exact ⟨mem_univ _, (le_add_of_nonneg_left hp.1).trans h⟩

section FinitePrefix

variable [IsFiniteMeasure μ]

theorem mixed_finite (hy : LocallyFinite y) (hμ : Initial μ B) (x : ℝ) :
    μ.prod (atoms y) (sumRegion x) ≠ ∞ := by
  apply ne_top_of_le_ne_top _ (mixed_upper hy hμ x)
  rw [atoms_apply hy]
  exact ENNReal.mul_ne_top (measure_ne_top _ _) (ENNReal.natCast_ne_top _)

/-- Two rectangles trap the mixed count. This avoids continuity assumptions on
the initial measure and on the tail. -/
theorem mixed_sandwich (hy : LocallyFinite y) (hμ : Initial μ B) :
    Sandwich (fun x ↦ μ.real univ * count y x) (pairMass μ (atoms y)) B := by
  have : SFinite (atoms y) := hy.sfinite
  intro x
  have hμ' : Icc 0 B =ᵐ[μ] univ := ae_eq_univ.mpr (ae_iff.mp hμ.2)
  have hsubset : Icc 0 B ×ˢ Iic (x - B) ⊆ sumRegion x := by
    intro p hp
    change p.1 + p.2 ≤ x
    have h₁ : p.1 ≤ B := hp.1.2
    have h₂ : p.2 ≤ x - B := hp.2
    linarith
  have hl := measureReal_mono hsubset (mixed_finite hy hμ x)
  rw [measureReal_prod_prod, measureReal_congr hμ'] at hl
  have hu := ENNReal.toReal_mono (show μ univ * atoms y (Iic x) ≠ ∞ by
    rw [atoms_apply hy]
    exact ENNReal.mul_ne_top (measure_ne_top _ _) (ENNReal.natCast_ne_top _)) (mixed_upper hy hμ x)
  rw [ENNReal.toReal_mul] at hu
  rw [← mass_atoms hy]
  exact ⟨hl, hu⟩

/-- Both cumulative masses are finite at every threshold, including before the
asymptotic estimates become effective. -/
theorem combined_finite (hy : LocallyFinite y) (hμ : Initial μ B) (x : ℝ) :
    (μ + atoms y) (Iic x) ≠ ∞ ∧
      (μ + atoms y).prod (μ + atoms y) (sumRegion x) ≠ ∞ := by
  have : SFinite (atoms y) := hy.sfinite
  constructor
  · rw [Measure.add_apply, atoms_apply hy]
    exact ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, ENNReal.natCast_ne_top _⟩
  · rw [Measure.add_prod, Measure.prod_add, Measure.prod_add, Measure.add_apply,
      Measure.add_apply, Measure.add_apply, pair_apply_symm μ (atoms y), atoms_pair_apply hy]
    have hm := mixed_finite hy hμ x
    exact ENNReal.add_ne_top.mpr
      ⟨ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, hm⟩,
        ENNReal.add_ne_top.mpr ⟨hm, ENNReal.natCast_ne_top _⟩⟩

theorem mass_split (hy : LocallyFinite y) (μ : Measure ℝ) [IsFiniteMeasure μ] (x : ℝ) :
    mass (μ + atoms y) x = mass μ x + count y x := by
  rw [← mass_atoms hy]
  unfold mass
  exact measureReal_add_apply (measure_ne_top _ _) (by rw [atoms_apply hy]; exact ENNReal.natCast_ne_top _)

/-- Full expansion of the square of the sum of the initial and tail measures. -/
theorem pairMass_split (hy : LocallyFinite y) (hμ : Initial μ B) (x : ℝ) :
    pairMass (μ + atoms y) (μ + atoms y) x =
      pairMass μ μ x + 2 * pairMass μ (atoms y) x + count (sums y) x := by
  have : SFinite (atoms y) := hy.sfinite
  have hm := mixed_finite hy hμ x
  have hs := measure_ne_top (μ.prod μ) (sumRegion x)
  have ht : (atoms y).prod (atoms y) (sumRegion x) ≠ ∞ := by
    rw [atoms_pair_apply hy]
    exact ENNReal.natCast_ne_top _
  rw [← pairMass_atoms hy]
  unfold pairMass Measure.real
  rw [Measure.add_prod, Measure.prod_add, Measure.prod_add, Measure.add_apply,
    Measure.add_apply, Measure.add_apply, pair_apply_symm μ (atoms y),
    ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨hs, hm⟩) (ENNReal.add_ne_top.mpr ⟨hm, ht⟩),
    ENNReal.toReal_add hs hm, ENNReal.toReal_add hm ht]
  ring

theorem density_tail (hy : LocallyFinite y) (hd : Density (mass (μ + atoms y)) α) :
    Density (count y) α := by
  obtain ⟨C, _, hC⟩ := hd.bound
  apply Density.of_bound (C + μ.real univ)
  filter_upwards [hC] with x hx
  rw [mass_split hy] at hx
  have hm : 0 ≤ mass μ x := measureReal_nonneg
  have hu : mass μ x ≤ μ.real univ := measureReal_mono (subset_univ _)
  exact abs_le.mpr ⟨by linarith [(abs_le.mp hx).1], by linarith [(abs_le.mp hx).2]⟩

/-- One mixed term has the same square-root leading term as the tail count
multiplied by the total initial mass. -/
theorem density_mixed (hy : LocallyFinite y) (hμ : Initial μ B) (hα : 0 ≤ α)
    (hd : Density (count y) α) : Density (pairMass μ (atoms y)) (μ.real univ * α) := by
  have hm : 0 ≤ μ.real univ := measureReal_nonneg
  have hc : Density (fun x ↦ μ.real univ * count y x) (μ.real univ * α) := by
    obtain ⟨C, _, hC⟩ := hd.bound
    apply Density.of_bound (μ.real univ * C)
    filter_upwards [hC] with x hx
    rw [mul_assoc, ← mul_sub, abs_mul, abs_of_nonneg hm]
    exact mul_le_mul_of_nonneg_left hx hm
  exact hc.sandwich hμ.1 (mul_nonneg hm hα) (mixed_sandwich hy hμ)

/-- Removing the continuous initial segment contributes the offset minus its mass. -/
theorem pair_tail (hy : LocallyFinite y) (hμ : Initial μ B) (hα : 0 ≤ α)
    (hd : Density (count y) α) {b : ℝ}
    (hp : PairEstimate (pairMass (μ + atoms y) (μ + atoms y)) b 0) :
    PairEstimate (count (sums y)) b (2 * α * (-μ.real univ)) := by
  obtain ⟨E, hE, he⟩ := (density_mixed hy hμ hα hd).bound
  obtain ⟨C, _, hc⟩ := hp.bound
  let K := 2 * E + (μ.prod μ).real univ
  have hk : 0 ≤ K := add_nonneg (by positivity) measureReal_nonneg
  apply PairEstimate.of_bound (C + K)
  filter_upwards [he, hc, eventually_ge_atTop (1 : ℝ)] with x h₁ h₂ hx
  have hm : 0 ≤ pairMass μ μ x := measureReal_nonneg
  have hu : pairMass μ μ x ≤ (μ.prod μ).real univ := measureReal_mono (subset_univ _)
  have hK : K ≤ K * √(√x) :=
    le_mul_of_one_le_right hk (Real.one_le_sqrt.mpr (Real.one_le_sqrt.mpr hx))
  rw [pairMass_split hy hμ x] at h₂
  have h₃ := abs_le.mp h₁
  have h₄ := abs_le.mp h₂
  unfold K at *
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end FinitePrefix

/-! ## Transfer from the measure estimates in the paper -/

universe u

/-- The input just before replacement of the bounded initial segment.
The only analytic hypotheses are the two estimates for the combined measure. -/
def CombinedInput (y : ι → ℝ) (μ : Measure ℝ) (L : ℝ) : Prop :=
  LocallyFinite y ∧ IsFiniteMeasure μ ∧ (∃ B, Initial μ B) ∧
    Density (mass (μ + atoms y)) L ∧
    PairEstimate (pairMass (μ + atoms y) (μ + atoms y)) (Real.pi * L ^ 2 / 4) 0

variable {L : ℝ}

/-- Extract the genuine real-list estimates for the discrete tail alone. -/
theorem CombinedInput.tail (h : CombinedInput y μ L) (hL : 0 ≤ L) :
    RealInput y L (-μ.real univ) := by
  obtain ⟨hy, hfin, ⟨B, hμ⟩, hd, hp⟩ := h
  have ht := density_tail hy hd
  exact ⟨hy, ht, pair_tail hy hμ hL ht hp⟩

/-- Replace an initial mass n − β by any n prescribed real positions. The result
is a genuine multiset with offset β, even if some of the new labels coincide. -/
theorem CombinedInput.replace_points (h : CombinedInput y μ L) (hL : 0 ≤ L)
    {n : ℕ} (hn : μ.real univ = n - β) (w : Fin n → ℝ) :
    RealInput (Sum.elim y w) L β := by
  have ht := (h.tail hL).append w
  rwa [show -μ.real univ + (n : ℝ) = β by linarith] at ht

/-- An initial mass n − β can be replaced by n labels. The proof also allows
negative n, by deleting labels instead of inserting them. -/
theorem CombinedInput.replace {I : Type u} {v : I → ℝ} (h : CombinedInput v μ L)
    (hL : 0 < L) {n : ℤ} (hn : μ.real univ = n - β) : RealExample.{u} L β := by
  have ht : RealExample.{u} L (-μ.real univ) := ⟨I, v, h.tail hL.le⟩
  have he : -μ.real univ + (n : ℝ) = β := by linarith
  rw [← he]
  exact ht.integer_shift hL n

/-- The complete transfer for a single combined example, any prescribed positive
final density, and an offset compatible with the initial mass. -/
theorem CombinedInput.transfer (h : CombinedInput y μ L) (hL : 0 < L)
    (hα : 0 < α) {n : ℤ} (hn : μ.real univ = n - β) :
    ∃ A : Set ℕ, IntegerOutput A α β := by
  obtain ⟨_, _, hv⟩ := h.replace hL hn
  exact transfer_at_density hL hα hv

/-- A family of combined measures for the offsets in one unit interval.
The initial mass may differ from −b by any integer depending on b. -/
def PrefixFamily (L : ℝ) : Prop :=
  ∀ b : ℝ, |b| ≤ 1 / 2 → ∃ (I : Type u) (v : I → ℝ) (μ : Measure ℝ),
    CombinedInput v μ L ∧ ∃ n : ℤ, μ.real univ = n - b

theorem PrefixFamily.real (h : PrefixFamily.{u} L) (hL : 0 < L) : UnitFamily.{u} L := by
  intro b hb
  obtain ⟨I, v, μ, hc, n, hn⟩ := h b hb
  exact hc.replace hL hn

/-- Starting with a family of combined measures at one fixed positive L, the
ordered conclusion holds with all quantifiers in the proposed theorem. -/
theorem from_prefix (hL : 0 < L) (h : PrefixFamily.{u} L) :
    ∀ α : ℝ, 0 < α → ∀ β : ℝ, ∃ A : Set ℕ, A.Infinite ∧ (∀ a ∈ A, 0 < a) ∧
      ((fun x ↦ points A x - α * √x) =O[atTop] (fun _ : ℝ ↦ (1 : ℝ))) ∧
      ((fun x ↦ ordered A x - (Real.pi * α ^ 2 / 4 * x + 2 * α * β * √x))
        =O[atTop] (fun x : ℝ ↦ x ^ (1 / 4 : ℝ))) :=
  main hL (h.real hL)

end InverseTransfer
