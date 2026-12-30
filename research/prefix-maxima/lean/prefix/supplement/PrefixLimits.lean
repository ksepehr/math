/-
Formal supplement to the binary prefix manuscript, 29 December 2026.
Sepehr Karimi directed the research. OpenAI Codex (GPT-6.3 Astra)
developed the argument, Lean formalization and verification.
-/
import Slopes
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecificLimits.Basic

set_option autoImplicit false
open PrefixMaximum Set Filter MeasureTheory
open scoped Topology
noncomputable section
namespace PrefixReview

variable {A : Set ℕ} {c ε θ : ℝ} {n : ℕ}

/-- Supremum over real thresholds through the given integer cutoff. -/
def maximum (A : Set ℕ) (c : ℝ) (n : ℕ) : ℝ :=
  sSup ((fun x => |err A c x|) '' Icc (0 : ℝ) n)

/-- Lebesgue integral of the squared error through the same cutoff. -/
def squareIntegral (A : Set ℕ) (c : ℝ) (n : ℕ) : ℝ :=
  ∫ x in Icc (0 : ℝ) n, (err A c x)^2

private theorem measurable_error (A : Set ℕ) (c : ℝ) : Measurable (err A c) := by
  have mf : Measurable (fun x : ℝ => ⌊x⌋₊) := Monotone.measurable (fun _ _ h => Nat.floor_mono h)
  have hg : Measurable (fun x : ℝ => ordered A ⌊x⌋₊ - c*x) :=
    ((measurable_of_countable (fun i : ℕ => ordered A i)).comp mf).sub
      (measurable_const.mul measurable_id)
  have he : err A c = fun x : ℝ => if x < 0 then 0 else ordered A ⌊x⌋₊ - c*x := by
    funext x
    unfold err
    split
    · rfl
    · rw [ordered_floor A x (by linarith)]
  rw [he]
  exact Measurable.ite measurableSet_Iio measurable_const hg

private theorem maximum_bound (hg : Good A c ε n) (hn : 0 < n) :
    0 ≤ maximum A c n / (n:ℝ)^(1/4 : ℝ) ∧ maximum A c n / (n:ℝ)^(1/4 : ℝ) ≤ ε := by
  let S := (fun x => |err A c x|) '' Icc (0 : ℝ) n
  have hz : |err A c 0| ∈ S := ⟨0, ⟨le_rfl, by positivity⟩, rfl⟩
  have hu : ∀ x ∈ S, x ≤ ε * (n:ℝ)^(1/4 : ℝ) := by
    rintro _ ⟨x,hx,rfl⟩
    change |err A c x| ≤ _
    rw [err, if_neg (not_lt.mpr hx.1), ← quarter_rpow]
    exact hg _ hx.1 hx.2
  have hpos : 0 ≤ maximum A c n :=
    (abs_nonneg _).trans (le_csSup (show BddAbove S from ⟨_,hu⟩) hz)
  exact ⟨by positivity, (div_le_iff₀ (by positivity)).mpr (csSup_le ⟨_,hz⟩ hu)⟩

private theorem integral_bound (hg : Good A c ε n) (hn : 0 < n) :
    IntegrableOn (fun x => (err A c x)^2) (Icc (0 : ℝ) n) ∧
    0 ≤ squareIntegral A c n / (n:ℝ)^(3/2 : ℝ) ∧
    squareIntegral A c n / (n:ℝ)^(3/2 : ℝ) ≤ ε^2 := by
  have hu : ∀ x ∈ Icc (0:ℝ) n, (err A c x)^2 ≤ (ε * quarter n)^2 := by
    intro x hx
    rw [err, if_neg (not_lt.mpr hx.1), ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hg x hx.1 hx.2) 2
  have hk : IntegrableOn (fun _ : ℝ => (ε * quarter n)^2) (Icc (0 : ℝ) n) :=
    integrableOn_const measure_Icc_lt_top.ne
  have hi : IntegrableOn (fun x => (err A c x)^2) (Icc (0 : ℝ) n) := by
    refine Integrable.mono' hk ((measurable_error A c).pow_const 2).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact hu x hx
  have hm := setIntegral_mono_on hi hk measurableSet_Icc hu
  rw [setIntegral_const,Real.volume_real_Icc_of_le (by positivity),sub_zero,smul_eq_mul] at hm
  have hz : 0 ≤ squareIntegral A c n := integral_nonneg (fun _ => sq_nonneg _)
  refine ⟨hi, by positivity, (div_le_iff₀ (by positivity)).mpr (hm.trans ?_)⟩
  rw [show (3/2 : ℝ) = 1 + 1/2 by norm_num, Real.rpow_add (by positivity),
    Real.rpow_one, ← Real.sqrt_eq_rpow, mul_pow, quarter, Real.sq_sqrt (Real.sqrt_nonneg _)]
  exact le_of_eq (by ring)

private theorem increment_bound (hg : Good A c ε n) (he : 0 ≤ ε) (hn : 0 < n)
    (ht : 0 < θ) (h : 2 ≤ θ * √(n:ℝ)) :
    let H := ⌊θ * √(n:ℝ)⌋₊
    0 < H ∧ 0 ≤ differenceEnergy A c n H / ((H:ℝ)*n) ∧
      differenceEnergy A c n H / ((H:ℝ)*n) ≤ 16 * ε^2 / θ := by
  intro H
  have hH : θ * √(n:ℝ) < H + 1 := Nat.lt_floor_add_one _
  have hH' : (0:ℝ) < H := by linarith
  have nn : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hz : 0 ≤ differenceEnergy A c n H := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  refine ⟨by exact_mod_cast hH', by positivity, (div_le_div_iff₀ (by positivity) ht).mpr ?_⟩
  calc
    _ ≤ 4 * ε^2 * ((n:ℝ) + 1) * √(n:ℝ) * θ := mul_le_mul_of_nonneg_right (hg.variation he H) ht.le
    _ = 4 * ε^2 * (((n:ℝ) + 1) * (θ * √(n:ℝ))) := by ring
    _ ≤ 4 * ε^2 * ((2*(n:ℝ)) * (2*H)) := by
      exact mul_le_mul_of_nonneg_left (mul_le_mul (by linarith) (by linarith)
        (by positivity) (by positivity)) (by positivity)
    _ = _ := by ring

/-- Theorem 1 and both consequences use the same set and the same increasing
sequence. The finite construction remains an explicit hypothesis. -/
theorem common_cutoffs (h : RealConfigurations) (c : ℝ) (hc : 0 < c) :
    ∃ A : Set ℕ, A.Infinite ∧ (∀ i ∈ A, 0 < i) ∧ ∃ N : ℕ → ℕ,
      StrictMono N ∧ (∀ j, 0 < N j) ∧ Tendsto N atTop atTop ∧
      (∀ j, IntegrableOn (fun x => (err A c x)^2) (Icc (0:ℝ) (N j))) ∧
      Tendsto (fun j => maximum A c (N j) / (N j : ℝ)^(1/4 : ℝ)) atTop (𝓝 0) ∧
      Tendsto (fun j => squareIntegral A c (N j) / (N j : ℝ)^(3/2 : ℝ)) atTop (𝓝 0) ∧
      ∀ θ : ℝ, 0 < θ →
        let H := fun j => ⌊θ * √(N j:ℝ)⌋₊
        (∀ᶠ j in atTop, 0 < H j) ∧
        Tendsto (fun j => differenceEnergy A c (N j) (H j) / ((H j:ℝ) * Nat.cast (N j))) atTop (𝓝 0) := by
  obtain ⟨A,hi,hp,small⟩ := (equivalence hc).mp h
  let e : ℕ → ℝ := fun j => 1 / ((j:ℝ) + 1)
  have he (j : ℕ) : 0 < e j := by unfold e; positivity
  have chooseNext (j k : ℕ) : ∃ n, k < n ∧ Good A c (e j) n :=
    frequently_atTop.mp (small _ (he j)) (k+1)
  choose f hf using chooseNext
  let N : ℕ → ℕ := Nat.rec (f 0 0) (fun j n => f (j+1) n)
  have hm : StrictMono N := strictMono_nat_of_lt_succ (fun j => (hf (j+1) (N j)).1)
  have hn (j : ℕ) : 0 < N j := lt_of_lt_of_le (show 0 < N 0 from (hf 0 0).1)
    (hm.monotone (Nat.zero_le _))
  have good (j : ℕ) : Good A c (e j) (N j) := by
    cases j with
    | zero => exact (hf 0 0).2
    | succ j => exact (hf (j+1) (N j)).2
  have ht : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hs : Tendsto (fun j => (e j)^2) atTop (𝓝 0) := by simpa using ht.pow 2
  refine ⟨A,hi,hp,N,hm,hn,hm.tendsto_atTop,fun j => (integral_bound (good j) (hn j)).1,
    ?_,?_,?_⟩
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
      (fun j => (maximum_bound (good j) (hn j)).1)
      (fun j => (maximum_bound (good j) (hn j)).2)
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hs
      (fun j => (integral_bound (good j) (hn j)).2.1)
      (fun j => (integral_bound (good j) (hn j)).2.2)
  · intro θ hθ H
    have large : ∀ᶠ j : ℕ in atTop, 2 ≤ θ * Real.sqrt (Nat.cast (N j)) :=
      ((Real.tendsto_sqrt_atTop.comp
        (tendsto_natCast_atTop_atTop.comp hm.tendsto_atTop)).const_mul_atTop hθ).eventually
        (eventually_ge_atTop 2)
    have bound : ∀ᶠ j : ℕ in atTop,
        0 < H j ∧ 0 ≤ differenceEnergy A c (N j) (H j) / ((H j:ℝ) * Nat.cast (N j)) ∧
        differenceEnergy A c (N j) (H j) / ((H j:ℝ) * Nat.cast (N j)) ≤ 16 * (e j)^2 / θ :=
      large.mono (fun j hj => increment_bound (good j) (he j).le (hn j) hθ hj)
    have hlim : Tendsto (fun j => 16 * (e j)^2 / θ) atTop (𝓝 0) := by
      simpa using (hs.const_mul 16).div_const θ
    exact ⟨bound.mono (fun _ hj => hj.1),
      tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
        (bound.mono (fun _ hj => hj.2.1)) (bound.mono (fun _ hj => hj.2.2))⟩

end PrefixReview
