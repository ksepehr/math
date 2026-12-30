import TruncationParseval

/-!
# Limits and the exponential cutoff

For each fixed base window, pass to the infinite multiplier series in the
space of continuous functions and then in L². Bound the remaining base
frequencies by an absolutely convergent double geometric series.

Research directed by Sepehr Karimi. Mathematical development, formalization and
drafting by OpenAI Codex (GPT-6.3 Astra).
-/

namespace PositiveForms.Frequency.Truncation
open AddCircle MeasureTheory Filter Topology
noncomputable section

variable {S N : Finset ℕ} {f : ℕ → ℝ} {A D T : ℝ} {K : ℕ}

theorem integral_norm_sq (F : C(Torus, ℂ)) :
    (∫ z, ‖F z‖^2 ∂μ) = ‖lp2 F‖^2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  have h : ⇑(lp2 F) =ᵐ[μ] F := ContinuousMap.coeFn_toLp (𝕜 := ℂ) μ F
  filter_upwards [h] with z hz
  rw [hz, real_inner_self_eq_norm_sq]

theorem lp2_le_norm (F : C(Torus, ℂ)) : ‖lp2 F‖ ≤ ‖F‖ := by
  have h : ‖lp2 F‖^2 ≤ ‖F‖^2 := by
    rw [← integral_norm_sq]
    have he : (∫ z, ‖F z‖^2 ∂μ) ≤ ∫ _ : Torus, ‖F‖^2 ∂μ := by
      refine integral_mono (continuous_L1 (by fun_prop)) (integrable_const _) fun z => ?_
      exact pow_le_pow_left₀ (norm_nonneg _) (F.norm_coe_le_norm z) 2
    simpa using he
  simpa only [Real.sqrt_sq (norm_nonneg _)] using Real.sqrt_le_sqrt h

theorem real_energy_le (F : C(Torus, ℂ)) :
    energy2 (fun z => (F z).re) ≤ ‖lp2 F‖^2 := by
  rw [energy2, ← integral_norm_sq]
  refine integral_mono (continuous_L1 (by fun_prop)) (continuous_L1 (by fun_prop)) fun z => ?_
  exact sq_le_sq.mpr ((Complex.abs_re_le_norm _).trans (le_abs_self _))

theorem sum_positive {E : Type*} [AddCommMonoid E] (g : ℕ → E) (M : ℕ) :
    ∑ i ∈ Finset.Ioc 0 M, g i = ∑ i ∈ Finset.range M, g (i+1) := by
  have hi : Finset.Ioc 0 M = Finset.Ico 1 (M+1) := by
    ext i
    simp only [Finset.mem_Ioc, Finset.mem_Ico]
    omega
  rw [hi, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel]
  exact Finset.sum_congr rfl fun i _ => by rw [add_comm]

theorem polynomial_tendsto (hb : ∀ n, |f n| ≤ A) (hT : 0 < T)
    (hn : ∀ n ∈ N, 0 < n) :
    Tendsto (fun M => polynomial f T N (Finset.Ioc 0 M)) atTop
      (𝓝 (∑ n ∈ N, column f T n)) := by
  unfold polynomial
  simp_rw [sum_positive]
  exact tendsto_finsetSum _ fun n hi => (summable_atom hb hT (hn n hi)).hasSum.tendsto_sum_nat

theorem multiplier_tail (hb : ∀ n, |f n| ≤ A) (hT : 0 < T) (hK : 0 < K)
    (hn : ∀ n ∈ N, n ∈ Nat.factoredNumbers S)
    (hD : 0 ≤ D) (hc : (N.card:ℝ) ≤ D * T^2) :
    ‖lp2 ((∑ n ∈ N, column f T n) - polynomial f T N (Finset.Ioc 0 K))‖ ≤
      multiplierCost S A D K := by
  have h := (polynomial_tendsto hb hT (fun n hi => Nat.pos_of_ne_zero (hn n hi).1)).sub_const
    (polynomial f T N (Finset.Ioc 0 K))
  apply le_of_tendsto ((lp2.continuous.tendsto _).comp h).norm
  filter_upwards [eventually_ge_atTop K] with M hM
  have e : polynomial f T N (Finset.Ioc 0 M) =
      polynomial f T N (Finset.Ioc 0 K) + polynomial f T N (Finset.Ioc K M) := by
    unfold polynomial
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun n _ => (Finset.sum_Ioc_consecutive (atom f T n)
      (Nat.zero_le K) hM).symm
  simp only [Function.comp_apply, e, add_sub_cancel_left]
  exact finite_tail hb hT hK hn (fun _ hi => (Finset.mem_Ioc.mp hi).1) hD hc

theorem full_column_tail (hb : ∀ n, |f n| ≤ A) (hT : 0 < T) (M : ℕ) :
    ‖complexProfile f T - ∑ n ∈ Finset.Ioc 0 M, column f T n‖ ≤
      A/T * radius T ^ (M+1) * ((1 - radius T)⁻¹)^2 := by
  have hs := summable_column hb hT
  have ht := (summable_nat_add_iff M).mpr hs
  rw [complexProfile, sum_positive, ← hs.sum_add_tsum_nat_add M, add_sub_cancel_left]
  have hg := (hasSum_geometric_of_lt_one (radius_pos T).le (radius_lt_one T)).mul_right
    (radius T ^ (M+1))
  have hg' := (hg.mul_left (A/T)).mul_right (1 - radius T)⁻¹
  refine le_trans (ht.hasSum.norm_le_of_bounded hg' ?_) (le_of_eq (by ring))
  intro n
  rw [← pow_add, ← Nat.add_assoc]
  exact column_bound hb hT (Nat.succ_pos _)

/-- The reciprocal radial distance is at most twice exp(T). -/
theorem radius_gap (hT : 0 ≤ T) : (1 - radius T)⁻¹ ≤ 2 * Real.exp T := by
  have he := Real.exp_pos (-T)
  have h₁ : radius T ≤ (Real.exp (-T) + 1)⁻¹ := by
    rw [radius, Real.exp_neg]
    exact (inv_le_inv₀ (by positivity) (by positivity)).mpr (Real.add_one_le_exp _)
  have h₂ : 1 - (Real.exp (-T) + 1)⁻¹ = Real.exp (-T) / (Real.exp (-T) + 1) := by
    field_simp
    ring
  have h₃ : Real.exp (-T) / (Real.exp (-T) + 1) ≤ 1 - radius T := by
    rw [← h₂]
    exact sub_le_sub_left h₁ 1
  refine ((inv_le_inv₀ (sub_pos.mpr (radius_lt_one _)) (by positivity)).mpr h₃).trans ?_
  rw [inv_div, add_div, div_self he.ne', one_div, Real.exp_neg T, inv_inv]
  linarith [Real.one_le_exp hT]

theorem radius_power (T : ℝ) :
    radius T ^ (⌊Real.exp (2*T)⌋₊ + 1) ≤ Real.exp (-Real.exp T) := by
  rw [radius, ← Real.exp_nat_mul, Real.exp_le_exp, mul_neg, neg_le_neg_iff]
  push_cast
  have h := mul_le_mul_of_nonneg_right (Nat.lt_floor_add_one (Real.exp (2*T))).le
    (Real.exp_pos (-T)).le
  rwa [← Real.exp_add, show 2*T + -T = T from by ring] at h

def baseCost (A T : ℝ) : ℝ :=
  4*A * (Real.exp T ^ 2 * Real.exp (-Real.exp T))

theorem baseCost_tendsto (A : ℝ) : Tendsto (baseCost A) atTop (𝓝 0) := by
  unfold baseCost
  simpa only [Function.comp_def, mul_zero] using
    ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp Real.tendsto_exp_atTop).const_mul (4*A)

/-- Uniform in the multiplier cutoff. Frequencies with zero coefficient can
be dropped without changing any of the continuous functions. -/
theorem base_tail (hb : ∀ n, |f n| ≤ A) (hT : 1 ≤ T) :
    ‖complexProfile f T - ∑ n ∈ window f T, column f T n‖ ≤ baseCost A T := by
  have hA := (abs_nonneg _).trans (hb 0)
  have hp := zero_lt_one.trans_le hT
  have he : ∑ n ∈ window f T, column f T n =
      ∑ n ∈ Finset.Ioc 0 ⌊Real.exp (2*T)⌋₊, column f T n := by
    apply Finset.sum_filter_of_ne
    intro n _ hn hz
    apply hn
    unfold column
    have hz' : ∀ m, atom f T n (m+1) = 0 := by
      intro m
      apply ContinuousMap.ext
      intro z
      simp [atom, coef, hz]
    simp only [hz', tsum_zero]
  rw [he]
  refine (full_column_tail hb hp _).trans ?_
  have h₁ := mul_le_mul (div_le_self hA hT) (radius_power T)
    (pow_nonneg (radius_pos _).le _) hA
  have h₂ := pow_le_pow_left₀ (inv_nonneg.mpr (sub_nonneg.mpr (radius_lt_one _).le))
    (radius_gap hp.le) 2
  refine (mul_le_mul h₁ h₂ (sq_nonneg _) (by positivity)).trans_eq ?_
  unfold baseCost
  ring

end
end PositiveForms.Frequency.Truncation
