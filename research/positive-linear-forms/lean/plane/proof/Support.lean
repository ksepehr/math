import Gaussian
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Measure.Portmanteau
open Filter Topology ProbabilityTheory
open MeasureTheory AddCircle
open scoped NNReal

namespace PositiveForms.Frequency
noncomputable section

/-!
A bounded law cannot tend to a nondegenerate normal distribution.

Research directed by Sepehr Karimi. Mathematics, Lean and drafting by
OpenAI Codex (GPT-6.3 Astra).
-/

def normalCF (v t : ℝ) : ℂ := Real.exp (-(t^2 * v/2))

def torusCF (Z : Torus → ℝ) (t : ℝ) : ℂ := ∫ z, phase (t * Z z) ∂μ

theorem bounded_law (Z : ℕ → Torus → ℝ) (hz : ∀ n, Continuous (Z n))
    {A v : ℝ} (hb : ∀ n z, Z n z ≤ A) (hv : 0 < v)
    (h : ∀ t, Tendsto (fun n => torusCF (Z n) t) atTop (𝓝 (normalCF v t))) : False := by
  let P : ℕ → ProbabilityMeasure ℝ := fun n =>
    ⟨μ.map (Z n), Measure.isProbabilityMeasure_map (hz n).aemeasurable⟩
  let v₀ : ℝ≥0 := ⟨v, hv.le⟩
  let G : ProbabilityMeasure ℝ := ⟨gaussianReal 0 v₀, inferInstance⟩
  have hp : ∀ n t, charFun (P n : Measure ℝ) t = torusCF (Z n) t := by
    intro n t
    change charFun (μ.map (Z n)) t = _
    rw [charFun_apply_real, integral_map (hz n).aemeasurable
      (Continuous.aestronglyMeasurable (by fun_prop))]
    simp only [torusCF, phase, Complex.ofReal_mul]
  have hg : ∀ t, charFun (G : Measure ℝ) t = normalCF v t := by
    intro t
    change charFun (gaussianReal 0 v₀) t = _
    rw [charFun_gaussianReal, normalCF, Complex.ofReal_exp]
    push_cast
    rw [show (v₀ : ℝ) = v from rfl, mul_zero, zero_mul, zero_sub, mul_comm (v:ℂ)]
  have lim : Tendsto P atTop (𝓝 G) := by
    refine ProbabilityMeasure.tendsto_iff_tendsto_charFun.2 fun t => ?_
    simp_rw [hp, hg]
    exact h t
  have hempty (n : ℕ) : (P n : Measure ℝ) (Set.Ioi A) = 0 := by
    change μ.map (Z n) (Set.Ioi A) = _
    rw [Measure.map_apply (hz n).measurable measurableSet_Ioi]
    have e : Z n ⁻¹' Set.Ioi A = ∅ := Set.eq_empty_of_forall_notMem fun z => not_lt.mpr (hb n z)
    rw [e, measure_empty]
  have upper := ProbabilityMeasure.le_liminf_measure_open_of_tendsto lim (isOpen_Ioi (a := A))
  simp_rw [hempty, liminf_const] at upper
  have null : gaussianReal 0 v₀ (Set.Ioi A) = 0 := nonpos_iff_eq_zero.mp upper
  have vz : v₀ ≠ 0 := ne_of_gt (show 0 < v₀ from hv)
  have bad := gaussianReal_absolutelyContinuous' 0 vz null
  rw [Real.volume_Ioi] at bad
  exact ENNReal.top_ne_zero bad

end
end PositiveForms.Frequency

