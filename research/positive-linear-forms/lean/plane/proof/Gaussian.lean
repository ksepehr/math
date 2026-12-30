import Moments

/-!
# From the finite rows to scalar characteristic functions

The variance here is the actual integral of the square of the row sum.
The test parameter is arbitrary. There is no limiting operation in the
statement.

Research directed by Sepehr Karimi. Mathematics, Lean and drafting by
OpenAI Codex (GPT-6.3 Astra).
-/

namespace PositiveForms.Frequency
open MeasureTheory AddCircle
noncomputable section

variable {p x y L B : ℕ} {K : ℝ}
variable {ι : Type} [Fintype ι] {R : ℕ → ι → Family p x y L K}
variable {u : Torus → ℕ → ℝ}

theorem Represents.low (hu : Represents R u) (hp : p.Prime)
    {k : ℕ} {W : Torus → ℝ} (hc : Continuous W)
    (hw : ∀ z, W (z + step (p^(k+1))) = W z) :
    ∫ z, W z * u z k ∂μ = 0 := by
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal, Complex.ofReal_zero]
  simp_rw [Complex.ofReal_mul, show ∀ z, (u z k : ℂ) = X R k z from hu k, X, Finset.mul_sum]
  have h : Continuous (fun z => (W z : ℂ)) := by fun_prop
  rw [finite_integral Finset.univ (fun i z => (W z : ℂ) * (R k i).eval k z)
      (fun i => h.mul (Family.cont _ _))]
  exact Finset.sum_eq_zero fun i _ => (R k i).low_integral hp k h fun z => by rw [hw]

theorem Represents.mean_zero (hu : Represents R u) (hp : p.Prime) (k : ℕ) :
    ∫ z, u z k ∂μ = 0 := by
  simpa using hu.low hp (k := k) (W := fun _ => 1) continuous_const (fun _ => rfl)

theorem Represents.orthogonal (hu : Represents R u) (hp : p.Prime) {k l : ℕ} (h : k ≠ l) :
    ∫ z, u z l * u z k ∂μ = 0 := by
  rcases lt_or_gt_of_ne h with h|h
  · exact hu.low hp (hu.cont l) (hu.fixed hp h)
  · simp_rw [mul_comm]
    exact hu.low hp (hu.cont k) (hu.fixed hp h)

def arraySum (u : Torus → ℕ → ℝ) (s : ℕ) (z : Torus) := ∑ k ∈ Finset.range s, u z k

theorem Represents.total_eq (hu : Represents R u) (hp : p.Prime) (s : ℕ) :
    (∫ z, (arraySum u s z)^2 ∂μ) = total u s := by
  have hc : ∀ k, Continuous (fun z => u z k) := hu.cont
  simp_rw [arraySum, sq, Finset.sum_mul_sum]
  rw [integral_finsetSum _ (f := fun k z => ∑ j ∈ Finset.range s, u z k * u z j)
    (fun k _ => continuous_L1 (by fun_prop))]
  apply Finset.sum_congr rfl
  intro k hk
  rw [integral_finsetSum _ (f := fun j z => u z k * u z j)
    (fun j _ => continuous_L1 ((hc k).mul (hc j))), Finset.sum_eq_single_of_mem k hk]
  · simp only [energy, sq]
  · exact fun j _ hj => hu.orthogonal hp hj

def Family.rescale (F : Family p x y L K) (t : ℝ) : Family p x y L (|t| * K) where
  I := F.I
  f := F.f
  σ := F.σ
  unit := F.unit
  c := fun i => (t : ℂ) * F.c i
  hf := F.hf
  hc := by
    intro i hi
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (F.hc i hi) (abs_nonneg _)

theorem Family.rescaled_eval (F : Family p x y L K) (k : ℕ) (t : ℝ) (z : Torus) :
    (F.rescale t).eval k z = (t:ℂ) * F.eval k z := by
  simp only [eval, index, rescale, Finset.mul_sum, mul_assoc]

theorem Represents.rescaled (hu : Represents R u) (t : ℝ) :
    Represents (fun k i => (R k i).rescale t) (fun z k => t * u z k) := by
  intro k z
  rw [Complex.ofReal_mul, hu k]
  simp only [X, Family.rescaled_eval, Finset.mul_sum]

/-- Pointwise-in-t Gaussian estimate. For L,s = O(T), K = O(1/T) and
B = O(log T), the right side tends to zero for fixed t, p, x, y and ι.
The exponent uses the variance of the unscaled finite trigonometric sum. -/
theorem finite_normal (hu : Represents R u) (s : ℕ) (t : ℝ)
    (hp : p.Prime) (hxy : 2*y < x) (hy0 : 0 < y) (hx : p.Coprime x) (hy : p.Coprime y)
    (hB : liftCost p x y + Nat.log p (2*(2*L)) < B) :
    let D := (Fintype.card ι:ℝ)^2
    let C := |t| * K
    let M := D * (((L:ℝ)+1)*C^2)
    let V := D * Real.sqrt (2*((L:ℝ)+1)^2 * (C^2)^2)
    let U := D * Real.sqrt (((L:ℝ)+1)*(C^2)^2)
    let v := ∫ z, (arraySum u s z)^2 ∂μ
    ‖(∫ z, phase (t * arraySum u s z) ∂μ) - (Real.exp (-(t^2 * v/2)) : ℂ)‖ ≤
      3 * (s * (Real.sqrt M * (V + M))) +
        Real.sqrt ((s:ℝ) * ((2*B)*V^2 + s*(U*V))) / 2 := by
  intro D C M V U v
  have h := gaussian_bound (hu.rescaled t) s hp hxy hy0 hx hy hB
  rw [← (hu.rescaled t).total_eq hp s] at h
  simp only [arraySum, ← Finset.mul_sum, mul_pow t, integral_const_mul] at h
  exact h

end
end PositiveForms.Frequency
