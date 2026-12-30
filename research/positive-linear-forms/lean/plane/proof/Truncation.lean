import TruncationLimits

/-!
# Section 5, logarithmic truncation and the bounded-row implication

The estimate is quantitative, with two separate errors. It applies directly
to the real part of the logarithmic generating function. The corollary uses
the finite-row representation as a separate combinatorial hypothesis.

Research directed by Sepehr Karimi. Mathematical development, formalization and
drafting by OpenAI Codex (GPT-6.3 Astra).
-/

namespace PositiveForms.Frequency.Truncation
open AddCircle MeasureTheory Filter Topology
noncomputable section

variable {S : Finset ℕ} {f : ℕ → ℝ} {A B D : ℝ} {K : ℕ}

theorem truncated_re (f : ℕ → ℝ) (T : ℝ) (K : ℕ) (z : Torus) :
    truncated f T K z = (polynomial f T (window f T) (Finset.Ioc 0 K) z).re := by
  simp only [truncated, polynomial, ContinuousMap.sum_apply, Complex.re_sum,
    atom, ContinuousMap.smul_apply, smul_eq_mul, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

/-- Equation (planetrunc), in squared form. Only smooth support, bounded
coefficients and the finite window count are used. Neither a variance
assumption nor a bound on the logarithmic generating function is needed. -/
theorem planetrunc {T : ℝ} (hs : ∀ n, f n ≠ 0 → n ∈ Nat.factoredNumbers S)
    (hb : ∀ n, |f n| ≤ A) (hT : 1 ≤ T) (hK : 0 < K) (hD : 0 ≤ D)
    (hc : ((window f T).card:ℝ) ≤ D*T^2) :
    energy2 (truncated f T K - profile f T) ≤
      (multiplierCost S A D K + baseCost A T)^2 := by
  let Y := polynomial f T (window f T) (Finset.Ioc 0 K)
  let P := ∑ n ∈ window f T, column f T n
  let Z := complexProfile f T
  have hp := zero_lt_one.trans_le hT
  have he : truncated f T K - profile f T = fun z => ((Y-Z) z).re := by
    funext z
    rw [Pi.sub_apply, truncated_re, profile_eq hb hp, ContinuousMap.sub_apply, Complex.sub_re]
  have hn : ∀ n ∈ window f T, n ∈ Nat.factoredNumbers S :=
    fun n hi => hs n (mem_window.mp hi).2
  have h₁ : ‖lp2 (P-Y)‖ ≤ multiplierCost S A D K :=
    multiplier_tail hb hp hK hn hD hc
  have h₂ : ‖lp2 (Z-P)‖ ≤ baseCost A T :=
    (lp2_le_norm _).trans (base_tail hb hT)
  rw [he]
  refine (real_energy_le _).trans (pow_le_pow_left₀ (norm_nonneg _) ?_ _)
  rw [map_sub] at h₁ h₂ ⊢
  rw [norm_sub_rev] at h₁ h₂
  exact (norm_sub_le_norm_sub_add_norm_sub _ (lp2 P) _).trans (add_le_add h₁ h₂)

/-- The L² norm of the error is bounded by a constant times 1/√K plus an
explicit term independent of K, valid simultaneously for all T ≥ 1. -/
theorem planetrunc_norm {T : ℝ} (hs : ∀ n, f n ≠ 0 → n ∈ Nat.factoredNumbers S)
    (hb : ∀ n, |f n| ≤ A) (hT : 1 ≤ T) (hK : 0 < K) (hD : 0 ≤ D)
    (hc : ((window f T).card:ℝ) ≤ D*T^2) :
    Real.sqrt (energy2 (truncated f T K - profile f T)) ≤
      Real.sqrt (D*A^2*2) / Real.sqrt K * smoothCost S +
        4*A * (Real.exp T ^ 2 * Real.exp (-Real.exp T)) := by
  have hA := (abs_nonneg _).trans (hb 0)
  have hm := multiplierCost_nonneg S A D K
  have hb' : 0 ≤ baseCost A T := by unfold baseCost; positivity
  have h := Real.sqrt_le_sqrt (planetrunc hs hb hT hK hD hc)
  rw [Real.sqrt_sq (add_nonneg hm hb'), multiplierCost, Real.sqrt_div (by positivity)] at h
  exact h

variable {T : ℕ → ℝ}

theorem profile_rowApprox (hs : ∀ n, f n ≠ 0 → n ∈ Nat.factoredNumbers S)
    (hb : ∀ n, |f n| ≤ A) (hT : Tendsto T atTop atTop)
    (hD : 0 ≤ D) (hc : ∀ᶠ i in atTop, ((window f (T i)).card:ℝ) ≤ D * (T i)^2)
    (hr : FiniteRows f T) : RowApprox (fun i => profile f (T i)) := by
  intro δ hδ
  obtain ⟨K, hK, hsmall⟩ := ((eventually_ge_atTop 1).and
    ((multiplierCost_tendsto S A D).eventually (gt_mem_nhds (half_pos hδ)))).exists
  obtain ⟨p,x,y,d,C,hp,hxy,hy,hpx,hpy,hC,hrep⟩ := hr K hK
  refine ⟨p,x,y,d,C,hp,hxy,hy,hpx,hpy,hC,fun M => ?_⟩
  have htail := ((baseCost_tendsto A).comp hT).eventually (gt_mem_nhds (half_pos hδ))
  filter_upwards [hc, hT.eventually (eventually_ge_atTop 1), htail, hrep M]
    with i hi ht hl hi'
  obtain ⟨n, hn, R, u, hu, he⟩ := hi'
  refine ⟨n, hn, R, u, hu, ?_⟩
  rw [he]
  refine (planetrunc hs hb ht hK hD hi).trans ?_
  have hA := (abs_nonneg _).trans (hb 0)
  have hb' : 0 ≤ baseCost A (T i) := by unfold baseCost; positivity
  apply pow_le_pow_left₀ (add_nonneg (multiplierCost_nonneg _ _ _ _) hb')
  exact (add_lt_add hsmall hl).le.trans_eq (add_halves _)

/-- A finite prefix of the sequence may be ignored, so the bounds and
continuity hypotheses need only hold eventually. -/
theorem eventual_row_energy {F : ℕ → Torus → ℝ} (hr : RowApprox F)
    (hB : 0 ≤ B) (hc : ∀ᶠ i in atTop, Continuous (F i))
    (hb : ∀ᶠ i in atTop, ∀ z, |F i z| ≤ B) :
    Tendsto (fun i => energy2 (F i)) atTop (𝓝 0) := by
  classical
  let G := fun i => if Continuous (F i) ∧ ∀ z, |F i z| ≤ B then F i else 0
  have hG : G =ᶠ[atTop] F := (hc.and hb).mono fun i hi => if_pos hi
  have hcont (i : ℕ) : Continuous (G i) := by
    unfold G
    split_ifs with h
    · exact h.1
    · exact continuous_const
  have hbound (i : ℕ) (z : Torus) : |G i z| ≤ B := by
    unfold G
    split_ifs with h
    · exact h.2 z
    · simpa using hB
  have hrows : RowApprox G := by
    intro δ hδ
    obtain ⟨p,x,y,d,C,hp,hxy,hy,hpx,hpy,hC,hrep⟩ := hr δ hδ
    refine ⟨p,x,y,d,C,hp,hxy,hy,hpx,hpy,hC,fun M => ?_⟩
    filter_upwards [hG,hrep M] with i he hi
    rw [he]
    exact hi
  apply (bounded_row_energy hcont hB hbound hrows).congr'
  exact hG.mono fun i hi => congrArg energy2 hi

theorem profile_energy (hs : ∀ n, f n ≠ 0 → n ∈ Nat.factoredNumbers S)
    (hb : ∀ n, |f n| ≤ A) (hT : Tendsto T atTop atTop)
    (hD : 0 ≤ D) (hc : ∀ᶠ i in atTop, ((window f (T i)).card:ℝ) ≤ D * (T i)^2)
    (hr : FiniteRows f T) (hB : 0 ≤ B)
    (hZ : ∀ᶠ i in atTop, ∀ z, |profile f (T i) z| ≤ B) :
    Tendsto (fun i => energy2 (profile f (T i))) atTop (𝓝 0) := by
  refine eventual_row_energy (profile_rowApprox hs hb hT hD hc hr) hB ?_ hZ
  exact (hT.eventually (eventually_gt_atTop 0)).mono fun i hi => continuous_profile hb hi

/-- The series in the open unit disk, prior to taking its real part or
dividing by the scale T. -/
def diskLog (f : ℕ → ℝ) (w : ℂ) : ℂ :=
  ∑' n : ℕ, (f (n+1) : ℂ) * Complex.log (1 - w^(n+1))

theorem summable_diskLog (hb : ∀ n, |f n| ≤ A) {w : ℂ} (hw : ‖w‖ < 1) :
    Summable (fun n : ℕ => (f (n+1) : ℂ) * Complex.log (1 - w^(n+1))) := by
  have hg := hasSum_geometric_of_lt_one (norm_nonneg _) hw
  refine Summable.of_norm_bounded
    (((hg.mul_right ‖w‖).mul_right (1 - ‖w‖)⁻¹).mul_left A).summable fun n => ?_
  have hA := (abs_nonneg _).trans (hb 0)
  have hle : ‖w‖^(n+1) ≤ ‖w‖ :=
    (pow_le_pow_of_le_one (norm_nonneg _) hw.le (Nat.succ_pos n : 1 ≤ n+1)).trans_eq
      (pow_one _)
  have hp : ‖-(w^(n+1))‖ < 1 := by rw [norm_neg, norm_pow]; exact hle.trans_lt hw
  have hl := Complex.norm_log_sub_logTaylor_le 0 hp
  have hzero (x : ℂ) : Complex.logTaylor 1 x = 0 := by simp [Complex.logTaylor]
  simp only [hzero, sub_zero, ← sub_eq_add_neg, norm_neg, norm_pow,
    Nat.cast_zero, zero_add, pow_one, div_one] at hl
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, ← pow_succ]
  refine mul_le_mul (hb _) (hl.trans ?_) (norm_nonneg _) hA
  exact mul_le_mul_of_nonneg_left
    ((inv_le_inv₀ (sub_pos.mpr (hle.trans_lt hw)) (sub_pos.mpr hw)).mpr
      (sub_le_sub_left hle _)) (by positivity)

theorem profile_bound {t : ℝ} (ht : 1 ≤ t) (hB : 0 ≤ B)
    (hZ : ∀ w : ℂ, ‖w‖ < 1 → |(diskLog f w).re| ≤ B * Real.log (2 / (1 - ‖w‖)))
    (z : Torus) : |profile f t z| ≤ B * (Real.log 4 + 1) := by
  have hp := zero_lt_one.trans_le ht
  have hw : ‖(radius t : ℂ) * fourier 1 z‖ = radius t := by
    rw [norm_mul, Complex.norm_of_nonneg (radius_pos _).le, fourier_apply, Circle.norm_coe, mul_one]
  have h := hZ _ (hw.trans_lt (radius_lt_one t))
  rw [hw] at h
  have he : 2 / (1 - radius t) ≤ 4 * Real.exp t := by
    rw [div_eq_mul_inv]
    linarith [radius_gap hp.le]
  have hlog := Real.log_le_log (div_pos zero_lt_two (sub_pos.mpr (radius_lt_one t))) he
  rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp] at hlog
  have hlt : Real.log (2 / (1 - radius t)) ≤ (Real.log 4 + 1) * t := by
    have hl₀ : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
    linarith [mul_le_mul_of_nonneg_left ht hl₀]
  rw [profile, abs_div, abs_of_pos hp, div_le_iff₀ hp, mul_assoc]
  exact h.trans (mul_le_mul_of_nonneg_left hlt hB)

/-- Direct application of the manuscript's uniform disk hypothesis.
The only geometric inputs are the count of base frequencies and an exact
finite-row representation for each fixed multiplier cutoff. -/
theorem profile_energy_of_disk (hs : ∀ n, f n ≠ 0 → n ∈ Nat.factoredNumbers S)
    (hb : ∀ n, |f n| ≤ A) (hT : Tendsto T atTop atTop)
    (hD : 0 ≤ D) (hc : ∀ᶠ i in atTop, ((window f (T i)).card:ℝ) ≤ D * (T i)^2)
    (hr : FiniteRows f T) (hB : 0 ≤ B)
    (hZ : ∀ z : ℂ, ‖z‖ < 1 → |(diskLog f z).re| ≤ B * Real.log (2 / (1 - ‖z‖))) :
    Tendsto (fun i => energy2 (profile f (T i))) atTop (𝓝 0) := by
  have hl : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  refine profile_energy hs hb hT hD hc hr
    (by positivity : 0 ≤ B * (Real.log 4 + 1)) ?_
  filter_upwards [hT.eventually (eventually_ge_atTop 1)] with i hi
  exact profile_bound hi hB hZ

end
end PositiveForms.Frequency.Truncation
