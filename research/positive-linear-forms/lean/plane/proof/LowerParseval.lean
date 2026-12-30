import Approximation

/-!
# Parseval for real parts of functions with strictly positive spectrum

Fourier coefficient extraction is continuous for the supremum norm. For a
function F with no frequencies at or below zero, the real part has half the
total squared norm. The normalization uses probability Haar measure.

Research directed by Sepehr Karimi. Mathematical development, Lean formalization
and drafting by OpenAI Codex (GPT-6.3 Astra).
-/

namespace PositiveForms.Frequency.Lower
open AddCircle MeasureTheory
open scoped ComplexConjugate InnerProductSpace
noncomputable section

/-- The continuous Fourier coefficient functional on the period-one circle. -/
def extract (k : ℤ) : C(Torus, ℂ) →L[ℂ] ℂ :=
  (innerSL ℂ (fourierLp 2 k : H)).comp (ContinuousMap.toLp 2 μ ℂ)

theorem extract_apply (k : ℤ) (F : C(Torus, ℂ)) :
    extract k F = fourierCoeff F k := by
  rw [extract, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
    ← coe_fourierBasis, ← HilbertBasis.repr_apply_apply, fourierBasis_repr,
    fourierCoeff_toLp]

theorem extract_mode (k m : ℤ) :
    extract k (fourier m) = if k = m then 1 else 0 := by
  rw [extract_apply, fourierCoeff_fourier, Pi.single_apply]

def conjugate (F : C(Torus, ℂ)) : C(Torus, ℂ) :=
  ⟨fun z => conj (F z), by fun_prop⟩

def realPart (F : C(Torus, ℂ)) : C(Torus, ℂ) :=
  ⟨fun z => ((F z).re : ℂ), by fun_prop⟩

theorem extract_conjugate (k : ℤ) (F : C(Torus, ℂ)) :
    extract k (conjugate F) = conj (extract (-k) F) := by
  rw [extract_apply, extract_apply, fourierCoeff, fourierCoeff, neg_neg, ← integral_conj]
  apply integral_congr_ae
  filter_upwards with z
  change fourier (-k) z * conj (F z) = conj (fourier k z * F z)
  rw [fourier_neg, map_mul]

theorem extract_realPart (k : ℤ) (F : C(Torus, ℂ)) :
    extract k (realPart F) = (extract k F + conj (extract (-k) F)) / 2 := by
  have he : realPart F = (2 : ℂ)⁻¹ • (F + conjugate F) := by
    ext z
    change ((F z).re : ℂ) = (2 : ℂ)⁻¹ * (F z + conj (F z))
    rw [Complex.re_eq_add_conj, div_eq_inv_mul]
  rw [he, map_smul, map_add, extract_conjugate, smul_eq_mul, div_eq_inv_mul]

theorem full_energy (F : C(Torus, ℂ)) :
    HasSum (fun k : ℤ => ‖extract k (realPart F)‖ ^ 2)
      (energy2 (fun z => (F z).re)) := by
  let G : H := ContinuousMap.toLp 2 μ ℂ (realPart F)
  have hInt : (∫ z, ‖G z‖ ^ 2 ∂μ) = energy2 (fun z => (F z).re) := by
    apply integral_congr_ae
    filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) μ (realPart F)] with z hz
    change G z = ((F z).re : ℂ) at hz
    rw [hz, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [← hInt]
  refine (hasSum_sq_fourierCoeff G).congr_fun fun k => ?_
  rw [extract_apply]
  exact congrArg (fun c : ℂ => ‖c‖ ^ 2) (fourierCoeff_toLp (realPart F) k).symm

/-- Exact Parseval identity in nonnegative indices. The zero term vanishes. -/
theorem positive_parseval (F : C(Torus, ℂ)) (hf : ∀ k : ℤ, k ≤ 0 → extract k F = 0) :
    HasSum (fun n : ℕ => ‖extract (n : ℤ) F‖ ^ 2)
      (2 * energy2 (fun z => (F z).re)) := by
  let w : ℤ → ℝ := fun k => ‖extract k (realPart F)‖ ^ 2
  have hall : HasSum w (energy2 (fun z => (F z).re)) := full_energy F
  have symm (k : ℤ) : w (-k) = w k := by
    have hc : extract (-k) (realPart F) = conj (extract k (realPart F)) := by
      rw [extract_realPart, extract_realPart, neg_neg, map_div₀, map_add,
        starRingEnd_self_apply, map_ofNat, add_comm]
    dsimp only [w]
    rw [hc, Complex.norm_conj]
  have hz : w 0 = 0 := by simp [w, extract_realPart, hf 0 le_rfl]
  have hs : Summable (fun n : ℕ => w (n : ℤ)) :=
    hall.summable.comp_injective Nat.cast_injective
  have ht : HasSum (fun n : ℕ => w (-(↑n+1))) (∑' n : ℕ, w (n : ℤ)) := by
    simpa only [symm, Finset.sum_range_one, Nat.cast_zero, hz, sub_zero, Nat.cast_add,
      Nat.cast_one] using (hasSum_nat_add_iff' 1).mpr hs.hasSum
  have he := (HasSum.of_nat_of_neg_add_one (f := w) hs.hasSum ht).unique hall
  have he' : 4 * (∑' n : ℕ, w (n : ℤ)) = 2 * energy2 (fun z => (F z).re) := by
    linear_combination 2 * he
  rw [← he']
  refine (hs.hasSum.mul_left 4).congr_fun fun n => ?_
  dsimp only [w]
  rw [extract_realPart, hf (-(n : ℤ)) (by omega), map_zero, add_zero,
    norm_div, show ‖(2 : ℂ)‖ = 2 by norm_num]
  ring

end
end PositiveForms.Frequency.Lower
