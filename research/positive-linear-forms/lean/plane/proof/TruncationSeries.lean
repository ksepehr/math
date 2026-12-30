import TruncationDefs

/-!
# Uniform expansions of the two logarithmic series

All series of continuous functions in this file converge in supremum norm.
We first sum over the multiplier, then over the base frequency. Neither an
exchange of these two infinite sums nor boundary convergence is needed.

Research directed by Sepehr Karimi. Mathematical development, formalization and
drafting by OpenAI Codex (GPT-6.3 Astra).
-/

namespace PositiveForms.Frequency.Truncation
open AddCircle Filter Topology
noncomputable section

def atom (f : ℕ → ℝ) (T : ℝ) (n m : ℕ) : C(Torus, ℂ) :=
  (coef f T n m : ℂ) • fourier ↑(m*n : ℕ)

def column (f : ℕ → ℝ) (T : ℝ) (n : ℕ) : C(Torus, ℂ) :=
  ∑' m : ℕ, atom f T n (m+1)

def complexProfile (f : ℕ → ℝ) (T : ℝ) : C(Torus, ℂ) :=
  ∑' n : ℕ, column f T (n+1)

variable {f : ℕ → ℝ} {A T : ℝ} {n : ℕ}

theorem atom_bound (hb : ∀ n, |f n| ≤ A) (hT : 0 < T) (hn : 0 < n) (m : ℕ) :
    ‖atom f T n (m+1)‖ ≤ A/T * radius T ^ n * radius T ^ m := by
  have hr := radius_pos T
  have hA : 0 ≤ A := (abs_nonneg _).trans (hb n)
  apply (ContinuousMap.norm_le_of_nonempty _).mpr
  intro z
  rw [atom, ContinuousMap.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have hu : ‖fourier (↑((m+1)*n : ℕ)) z‖ = 1 := Circle.norm_coe _
  rw [hu, mul_one, coef, abs_div, abs_div, abs_mul, abs_neg,
    abs_of_nonneg (pow_nonneg hr.le _), abs_of_nonneg (show (0:ℝ) ≤ ↑(m+1 : ℕ)
      from Nat.cast_nonneg _), abs_of_pos hT]
  rw [mul_assoc, ← pow_add, div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ hT.le
  refine (div_le_self (by positivity) (by simp)).trans ?_
  apply mul_le_mul (hb n) _ (by positivity) hA
  apply pow_le_pow_of_le_one hr.le (radius_lt_one _).le
  rw [add_mul, one_mul, add_comm n]
  exact Nat.add_le_add_right (Nat.le_mul_of_pos_right m hn) _

theorem summable_atom (hb : ∀ n, |f n| ≤ A) (hT : 0 < T) (hn : 0 < n) :
    Summable (fun m : ℕ => atom f T n (m+1)) :=
  Summable.of_norm_bounded
    ((hasSum_geometric_of_lt_one (radius_pos T).le (radius_lt_one T)).mul_left
      (A/T * radius T ^ n)).summable (atom_bound hb hT hn)

theorem column_bound (hb : ∀ n, |f n| ≤ A) (hT : 0 < T) (hn : 0 < n) :
    ‖column f T n‖ ≤ A/T * radius T ^ n * (1 - radius T)⁻¹ := by
  have hs := (hasSum_geometric_of_lt_one (radius_pos T).le (radius_lt_one T)).mul_left
    (A/T * radius T ^ n)
  have ha := Summable.of_nonneg_of_le (fun m => norm_nonneg _) (atom_bound hb hT hn) hs.summable
  exact (norm_tsum_le_tsum_norm ha).trans
    ((ha.tsum_le_tsum (atom_bound hb hT hn) hs.summable).trans_eq hs.tsum_eq)

theorem summable_column (hb : ∀ n, |f n| ≤ A) (hT : 0 < T) :
    Summable (fun n : ℕ => column f T (n+1)) := by
  have h := hasSum_geometric_of_lt_one (radius_pos T).le (radius_lt_one T)
  refine Summable.of_norm_bounded (((h.mul_right (radius T)).mul_left (A/T)).mul_right
    (1 - radius T)⁻¹).summable fun n => ?_
  rw [← pow_succ]
  exact column_bound hb hT (Nat.succ_pos _)

theorem power_phase (T : ℝ) (z : Torus) (k : ℕ) :
    ((radius T : ℂ) * fourier 1 z)^k = (radius T : ℂ)^k * fourier (k:ℤ) z := by
  rw [mul_pow, fourier_one, fourier_apply, natCast_zsmul, AddCircle.toCircle_nsmul, Circle.coe_pow]

theorem column_log (hb : ∀ n, |f n| ≤ A) (hT : 0 < T) (hn : 0 < n) (z : Torus) :
    column f T n z * T =
      (f n : ℂ) * Complex.log (1 - ((radius T : ℂ) * fourier 1 z)^n) := by
  have hz : ‖((radius T : ℂ) * fourier 1 z)^n‖ < 1 := by
    rw [norm_pow, norm_mul, Complex.norm_of_nonneg (radius_pos _).le]
    have hu : ‖fourier 1 z‖ = 1 := Circle.norm_coe _
    rw [hu, mul_one]
    exact pow_lt_one₀ (radius_pos _).le (radius_lt_one _) hn.ne'
  have hs := (Complex.hasSum_taylorSeries_neg_log' hz).mul_left (-(f n : ℂ))
  rw [neg_mul_neg] at hs
  have ha := (ContinuousMap.hasSum_apply (summable_atom hb hT hn).hasSum z).mul_right (T:ℂ)
  apply ha.unique
  refine hs.congr_fun fun m => ?_
  rw [atom, ContinuousMap.smul_apply, smul_eq_mul, coef, ← pow_mul', power_phase]
  push_cast
  have ht : (T:ℂ) ≠ 0 := by exact_mod_cast hT.ne'
  field_simp

theorem hasSum_log (hb : ∀ n, |f n| ≤ A) (hT : 0 < T) (z : Torus) :
    HasSum (fun n : ℕ => (f (n+1) : ℂ) * Complex.log
      (1 - ((radius T : ℂ) * fourier 1 z)^(n+1))) (complexProfile f T z * T) := by
  have ha := (ContinuousMap.hasSum_apply (summable_column hb hT).hasSum z).mul_right (T:ℂ)
  exact ha.congr_fun fun n => (column_log hb hT (Nat.succ_pos n) z).symm

theorem profile_eq (hb : ∀ n, |f n| ≤ A) (hT : 0 < T) (z : Torus) :
    profile f T z = (complexProfile f T z).re := by
  rw [profile, (hasSum_log hb hT z).tsum_eq, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, sub_zero, mul_div_cancel_right₀ _ hT.ne']

theorem continuous_profile (hb : ∀ n, |f n| ≤ A) (hT : 0 < T) :
    Continuous (profile f T) := by
  have e : profile f T = fun z => (complexProfile f T z).re := funext (profile_eq hb hT)
  rw [e]
  exact Complex.continuous_re.comp (complexProfile f T).continuous

end
end PositiveForms.Frequency.Truncation
