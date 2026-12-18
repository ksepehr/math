import FormalConjectures.ErdosProblems.«509»

/-
# Erdős 509. A disk cover with sum of radii at most two

Prepared with Codex for @ksepehr. Reused results from the LTS Wiki are credited in place.

We prove a covering estimate with twice the logarithmic capacity for a finite
union of nondegenerate continua. The equilibrium law is constructed by maximizing
energies of truncated kernels. The sign convention uses the logarithm of distance.
The polynomial sublevel has capacity one, by factorization and integration of
its logarithm over the equilibrium law.

The geometric argument minimizes capacity at fixed lower bounds for the real
part of the centroid and the capacities of all proper subfamilies. Filling and
merging reduce the number of pieces. On the real axis a contraction closes up
the gaps and an arcsine integral estimates the individual intervals.

Away from the axis we compress vertically, then enlarge using a sublevel of the
compressed potential. This lowers the full capacity and preserves the real part
of the centroid. A local energy inequality from circle means and a strict test
obtained by two weak limits ensure that no proper subfamily loses capacity.
The strict test uses the interaction with the omitted labels.

Main intermediate results in ECover include existence_proof, stable, attain,
real_alternative, horizontal, strict_obj, local_gain, gain_step and improvement.
The final theorem combines these results with induction on the number of pieces.
-/

section

/- Equilibrium certificates for the logarithmic disk covering problem. -/

open MeasureTheory Set Filter Topology
noncomputable section

namespace ECover

/-- The logarithmic kernel truncated from below at radius `h > 0`. -/
def cut (h : ℝ) (z : ℂ) : ℝ := Real.log (max h ‖z‖)

/-- The continuous truncated potential of a compactly supported law. -/
def pot (h : ℝ) (μ : Measure ℂ) (z : ℂ) : ℝ := ∫ w, cut h (z - w) ∂μ

/-- The first moment of a probability measure. -/
def cen (μ : Measure ℂ) : ℂ := ∫ z, z ∂μ

/-- A compactly supported probability law with continuous potential. -/
structure Regular (μ : Measure ℂ) (U : ℂ → ℝ) : Prop where
  prob : IsProbabilityMeasure μ
  bounded : ∃ R : ℝ, ∀ᵐ z ∂μ, ‖z‖ ≤ R
  lim : TendstoUniformly (fun h => pot h μ) U (𝓝[>] 0)
  cont : Continuous U
  na : NullSingletonClass μ

/-- A potential certificate for logarithmic capacity `exp M`. -/
structure Cert (K : Set ℂ) (μ : Measure ℂ) (U : ℂ → ℝ) (M : ℝ) : Prop
    extends Regular μ U where
  onK : ∀ᵐ z ∂μ, z ∈ K
  eq : ∀ z ∈ K, U z = M
  low : ∀ z, M ≤ U z

/-- A local distance condition shared by any finite union of nondegenerate continua. -/
def Thick (K : Set ℂ) (a : ℝ) : Prop :=
  ∀ x ∈ K, ∀ r ∈ Icc 0 a, ∃ y ∈ K, ‖x - y‖ = r

end ECover
end

end

section

/- Integrability and reciprocity of bounded-support logarithmic potentials. -/
open MeasureTheory Set Filter Topology
noncomputable section

namespace ECover

variable {μ ν : Measure ℂ} {U V : ℂ → ℝ} {h : ℝ}

theorem continuous_cut (hh : 0 < h) : Continuous (cut h) := by
  unfold cut
  exact (continuous_const.max continuous_norm).log fun _ =>
    (lt_of_lt_of_le hh (le_max_left _ _)).ne'

theorem cut_neg (h : ℝ) (x : ℂ) : cut h (-x) = cut h x := by
  simp [cut]

theorem cut_symm (h : ℝ) (x y : ℂ) : cut h (x-y) = cut h (y-x) := by
  simp only [cut, norm_sub_rev x y]

theorem cut_mono {r : ℝ} (hr : 0 < r) (hrh : r ≤ h) (x : ℂ) :
    cut r x ≤ cut h x :=
  Real.log_le_log (lt_of_lt_of_le hr (le_max_left _ _)) (max_le_max hrh le_rfl)

theorem ae_closedBall {R : ℝ} (hμ : ∀ᵐ z ∂μ, ‖z‖ ≤ R) :
    ∀ᵐ z ∂μ, z ∈ Metric.closedBall (0 : ℂ) R := by
  simpa only [Metric.mem_closedBall, dist_zero_right] using hμ

theorem int_cont {E : Type*} [NormedAddCommGroup E] [IsFiniteMeasure μ]
    (hμ : ∃ R : ℝ, ∀ᵐ z ∂μ, ‖z‖ ≤ R) {f : ℂ → E} (hf : Continuous f) :
    Integrable f μ := by
  obtain ⟨R,hR⟩ := hμ
  have hi : IntegrableOn f (Metric.closedBall (0 : ℂ) R) μ :=
    hf.continuousOn.integrableOn_compact (isCompact_closedBall _ _)
  rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem (ae_closedBall hR)] at hi

theorem int_cont_prod [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : ∃ R : ℝ, ∀ᵐ z ∂μ, ‖z‖ ≤ R) (hν : ∃ R : ℝ, ∀ᵐ z ∂ν, ‖z‖ ≤ R)
    {f : ℂ × ℂ → ℝ} (hf : Continuous f) : Integrable f (μ.prod ν) := by
  obtain ⟨R,hR⟩ := hμ
  obtain ⟨S,hS⟩ := hν
  let A := Metric.closedBall (0 : ℂ) R ×ˢ Metric.closedBall (0 : ℂ) S
  have ha : IsCompact A := (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  have hm : ∀ᵐ p ∂μ.prod ν, p ∈ A := by
    apply (Measure.ae_prod_mem_iff_ae_ae_mem ha.measurableSet).mpr
    filter_upwards [ae_closedBall hR] with x hx
    filter_upwards [ae_closedBall hS] with y hy
    exact ⟨hx,hy⟩
  have hi : IntegrableOn f A (μ.prod ν) := hf.continuousOn.integrableOn_compact ha
  rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem hm] at hi

theorem continuous_pot [IsFiniteMeasure μ] (hμ : ∃ R : ℝ, ∀ᵐ z ∂μ, ‖z‖ ≤ R)
    (hh : 0 < h) : Continuous (pot h μ) := by
  obtain ⟨R,hR⟩ := hμ
  have hc := continuous_parametric_integral_of_continuous (μ := μ)
    (f := fun z w : ℂ => cut h (z-w))
    ((continuous_cut hh).comp (continuous_fst.sub continuous_snd))
    (isCompact_closedBall (0 : ℂ) R)
  rw [Measure.restrict_eq_self_of_ae_mem (ae_closedBall hR)] at hc
  exact hc

theorem int_cut [IsFiniteMeasure μ] (hμ : ∃ R : ℝ, ∀ᵐ z ∂μ, ‖z‖ ≤ R)
    (hh : 0 < h) (z : ℂ) : Integrable (fun w => cut h (z-w)) μ :=
  int_cont hμ ((continuous_cut hh).comp (continuous_const.sub continuous_id))

theorem pot_swap [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : ∃ R : ℝ, ∀ᵐ z ∂μ, ‖z‖ ≤ R) (hν : ∃ R : ℝ, ∀ᵐ z ∂ν, ‖z‖ ≤ R)
    (hh : 0 < h) : (∫ z, pot h μ z ∂ν) = ∫ z, pot h ν z ∂μ := by
  unfold pot
  rw [integral_integral_swap (f := fun z w : ℂ => cut h (z-w))
    (int_cont_prod hν hμ ((continuous_cut hh).comp (continuous_fst.sub continuous_snd)))]
  exact integral_congr_ae (Eventually.of_forall fun w =>
    integral_congr_ae (Eventually.of_forall fun z => cut_symm h z w))

theorem Regular.integrable (hμ : Regular μ U) (hν : Regular ν V) : Integrable U ν := by
  let := hν.prob
  exact int_cont hν.bounded hμ.cont

theorem Regular.tendsto_int (hμ : Regular μ U) (hν : Regular ν V) :
    Tendsto (fun h => ∫ z, pot h μ z ∂ν) (𝓝[>] 0) (𝓝 (∫ z, U z ∂ν)) := by
  let := hμ.prob
  let := hν.prob
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [self_mem_nhdsWithin, Metric.tendstoUniformly_iff.mp hμ.lim (ε/2)
    (half_pos hε)] with h hh hu
  have hi := int_cont hν.bounded (continuous_pot hμ.bounded (show 0 < h from hh))
  rw [dist_comm, dist_eq_norm, ← integral_sub (hμ.integrable hν) hi]
  have hle : ∀ᵐ x ∂ν, ‖U x - pot h μ x‖ ≤ ε/2 :=
    Eventually.of_forall fun x => by simpa only [dist_eq_norm] using (hu x).le
  have hn := norm_integral_le_of_norm_le_const hle
  exact hn.trans_lt (show ε/2 * ν.real univ < ε by simpa using half_lt_self hε)

theorem Regular.mutual (hμ : Regular μ U) (hν : Regular ν V) :
    (∫ z, U z ∂ν) = ∫ z, V z ∂μ := by
  let := hμ.prob
  let := hν.prob
  refine tendsto_nhds_unique_of_eventuallyEq (hμ.tendsto_int hν) (hν.tendsto_int hμ) ?_
  filter_upwards [self_mem_nhdsWithin] with h hh
  exact pot_swap hμ.bounded hν.bounded hh

end ECover
end

end

section

/- The uniform circle law and the regularized mean value formula. -/
open MeasureTheory Set Filter Topology Real
open scoped ENNReal
noncomputable section

namespace ECover

def ringLaw (c : ℂ) (h : ℝ) : Measure ℂ :=
  (ENNReal.ofReal (2 * π))⁻¹ •
    Measure.map (circleMap c h) (volume.restrict (Ioc 0 (2 * π)))

instance ringLaw_prob (c : ℂ) (h : ℝ) : IsProbabilityMeasure (ringLaw c h) where
  measure_univ := by
    rw [ringLaw, Measure.smul_apply, Measure.map_apply (measurable_circleMap _ _)
      MeasurableSet.univ, preimage_univ, Measure.restrict_apply MeasurableSet.univ,
      univ_inter, Real.volume_Ioc, sub_zero, smul_eq_mul]
    exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr two_pi_pos).ne' ENNReal.ofReal_ne_top

theorem integral_ringLaw {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    {f : ℂ → E} (hf : Measurable f) (c : ℂ) (h : ℝ) :
    (∫ z, f z ∂ringLaw c h) = circleAverage f c h := by
  rw [ringLaw, integral_smul_measure, integral_map (measurable_circleMap _ _).aemeasurable
    hf.aestronglyMeasurable, ENNReal.toReal_inv, ENNReal.toReal_ofReal two_pi_pos.le,
    circleAverage_def, intervalIntegral.integral_of_le two_pi_pos.le]

theorem ringLaw_sphere (c : ℂ) (h : ℝ) :
    ∀ᵐ z ∂ringLaw c h, z ∈ Metric.sphere c |h| := by
  rw [ae_iff]
  change ringLaw c h (Metric.sphere c |h|)ᶜ = 0
  rw [ringLaw, Measure.smul_apply, Measure.map_apply
    (measurable_circleMap _ _) (show MeasurableSet (Metric.sphere c |h|)ᶜ from
      Metric.isClosed_sphere.measurableSet.compl)]
  have hz : circleMap c h ⁻¹' (Metric.sphere c |h|)ᶜ = ∅ := by
    ext θ
    simp only [mem_preimage, mem_compl_iff, circleMap_mem_sphere', not_true_eq_false,
      mem_empty_iff_false]
  rw [hz, measure_empty, smul_zero]

theorem ringLaw_bounded (c : ℂ) (h : ℝ) : ∃ R : ℝ, ∀ᵐ z ∂ringLaw c h, ‖z‖ ≤ R := by
  refine ⟨|h| + ‖c‖, ?_⟩
  filter_upwards [ringLaw_sphere c h] with z hz
  calc
    ‖z‖ ≤ ‖z-c‖ + ‖c‖ := norm_le_norm_sub_add z c
    _ = _ := by rw [mem_sphere_iff_norm.mp hz]

theorem ringLaw_na (c : ℂ) {h : ℝ} (hh : h ≠ 0) : NullSingletonClass (ringLaw c h) where
  measure_singleton z := by
    rw [ringLaw, Measure.smul_apply,
      Measure.map_apply (measurable_circleMap _ _) (measurableSet_singleton z),
      Measure.restrict_apply ((measurable_circleMap _ _) (measurableSet_singleton z))]
    have hi : InjOn (circleMap c h) (Ioc 0 (2 * π)) := by
      rw [← uIoc_of_le two_pi_pos.le]
      exact injOn_circleMap_of_abs_sub_le hh (by simp [abs_of_pos two_pi_pos])
    have hf : (circleMap c h ⁻¹' {z} ∩ Ioc 0 (2 * π)).Finite := by
      apply Set.Finite.of_finite_image (f := circleMap c h) _ (hi.mono inter_subset_right)
      exact (finite_singleton z).subset (image_subset_iff.mpr inter_subset_left)
    rw [hf.measure_zero volume, smul_zero]

end ECover
end

end

section

/- Mean identity for continuous potentials and support of equilibrium laws. -/
open MeasureTheory Set Filter Topology Real
open scoped ENNReal
noncomputable section

namespace ECover

variable {μ : Measure ℂ} {U : ℂ → ℝ} {c : ℂ} {h r : ℝ}

theorem ringLaw_log_integrable (c : ℂ) (h : ℝ) (a : ℂ) :
    Integrable (fun z : ℂ => log ‖z-a‖) (ringLaw c h) := by
  apply Integrable.smul_measure _ (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr two_pi_pos).ne')
  have hm : Measurable (fun z : ℂ => log ‖z-a‖) := by fun_prop
  rw [integrable_map_measure hm.aestronglyMeasurable (measurable_circleMap _ _).aemeasurable]
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le two_pi_pos.le).mp
    (circleIntegrable_log_norm_sub_const (a := a) (c := c) h)

theorem ringLaw_log (c : ℂ) (hh : 0 < h) (a : ℂ) :
    (∫ z, log ‖z-a‖ ∂ringLaw c h) = cut h (c-a) := by
  rw [integral_ringLaw (by fun_prop), circleAverage_log_norm_sub_const_eq_log_radius_add_posLog hh.ne',
    posLog_eq_log_max_one (by positivity), ← log_mul hh.ne' (by positivity),
    mul_max_of_nonneg _ _ hh.le, mul_one, mul_inv_cancel_left₀ hh.ne']
  rfl

theorem ringLaw_log_le (c : ℂ) (hh : 0 < h) (hr : 0 < r) (a : ℂ) :
    cut h (c-a) ≤ pot r (ringLaw c h) a := by
  let := ringLaw_na c hh.ne'
  rw [← ringLaw_log c hh a]
  apply integral_mono_ae (ringLaw_log_integrable c h a) (int_cut (ringLaw_bounded c h) hr a)
  filter_upwards [(ringLaw c h).ae_ne a] with z hz
  rw [cut_symm r a z]
  exact log_le_log (norm_pos_iff.mpr (sub_ne_zero.mpr hz)) (le_max_right _ _)

theorem norm_le_edge_sum {x y z : ℝ} (hx : x ≤ y) (hz : y ≤ z) :
    ‖y‖ ≤ ‖x‖ + ‖z‖ := by
  simp only [Real.norm_eq_abs]
  exact abs_le.mpr ⟨by linarith [neg_le_abs x, abs_nonneg z],
    by linarith [le_abs_self z, abs_nonneg x]⟩

theorem pot_ringLaw_limit (c : ℂ) (hh : 0 < h) (a : ℂ) :
    Tendsto (fun r => pot r (ringLaw c h) a) (𝓝[>] 0) (𝓝 (cut h (c-a))) := by
  let := ringLaw_na c hh.ne'
  rw [← ringLaw_log c hh a]
  unfold pot
  refine tendsto_integral_filter_of_dominated_convergence
    (fun z => ‖log ‖z-a‖‖ + ‖cut 1 (a-z)‖) ?_ ?_
    ((ringLaw_log_integrable c h a).norm.add
      (int_cut (ringLaw_bounded c h) zero_lt_one a).norm) ?_
  · filter_upwards [self_mem_nhdsWithin] with r hr
    exact (int_cut (ringLaw_bounded c h) hr a).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
      (gt_mem_nhds zero_lt_one)] with r hr hr1
    filter_upwards [(ringLaw c h).ae_ne a] with z hz
    refine norm_le_edge_sum ?_ (cut_mono hr (le_of_lt hr1) _)
    rw [cut_symm r a z]
    exact log_le_log (norm_pos_iff.mpr (sub_ne_zero.mpr hz)) (le_max_right _ _)
  · filter_upwards [(ringLaw c h).ae_ne a] with z hz
    apply Tendsto.congr' _ tendsto_const_nhds
    have hp : 0 < ‖z-a‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hz)
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds hp)] with r hr
    rw [cut_symm r a z, cut, max_eq_right (le_of_lt hr)]

theorem pot_mono [IsFiniteMeasure μ] (hμ : ∃ R : ℝ, ∀ᵐ z ∂μ, ‖z‖ ≤ R)
    (hr : 0 < r) (hrh : r ≤ h) (x : ℂ) : pot r μ x ≤ pot h μ x :=
  integral_mono (int_cut hμ hr x) (int_cut hμ (hr.trans_le hrh) x)
    fun _ => cut_mono hr hrh _

theorem pot_ringLaw_int_limit [IsFiniteMeasure μ]
    (hμ : ∃ R : ℝ, ∀ᵐ z ∂μ, ‖z‖ ≤ R) (c : ℂ) (hh : 0 < h) :
    Tendsto (fun r => ∫ z, pot r (ringLaw c h) z ∂μ) (𝓝[>] 0) (𝓝 (pot h μ c)) := by
  unfold pot
  refine tendsto_integral_filter_of_dominated_convergence
    (fun z => ‖cut h (c-z)‖ + ‖pot 1 (ringLaw c h) z‖) ?_ ?_
    ((int_cut hμ hh c).norm.add
      (int_cont hμ (continuous_pot (ringLaw_bounded c h) zero_lt_one)).norm) ?_
  · filter_upwards [self_mem_nhdsWithin] with r hr
    exact (continuous_pot (ringLaw_bounded c h) hr).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
      (gt_mem_nhds zero_lt_one)] with r hr hr1
    exact Eventually.of_forall fun z =>
      norm_le_edge_sum (ringLaw_log_le c hh hr z)
        (pot_mono (ringLaw_bounded c h) hr hr1.le z)
  · exact Eventually.of_forall fun z => pot_ringLaw_limit c hh z

theorem Regular.circle (hμ : Regular μ U) (hh : 0 < h) (z : ℂ) :
    circleAverage U z h = pot h μ z := by
  let := hμ.prob
  rw [← integral_ringLaw hμ.cont.measurable]
  have hl : Tendsto (fun r => ∫ w, pot r μ w ∂ringLaw z h)
      (𝓝[>] 0) (𝓝 (∫ w, U w ∂ringLaw z h)) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [self_mem_nhdsWithin, Metric.tendstoUniformly_iff.mp hμ.lim (ε/2)
      (half_pos hε)] with r hr hu
    have hi := int_cont (ringLaw_bounded z h) (continuous_pot hμ.bounded (show 0 < r from hr))
    rw [dist_comm, dist_eq_norm, ← integral_sub (int_cont (ringLaw_bounded z h) hμ.cont) hi]
    have hle : ∀ᵐ x ∂ringLaw z h, ‖U x - pot r μ x‖ ≤ ε/2 :=
      Eventually.of_forall fun x => by simpa only [dist_eq_norm] using (hu x).le
    have hn := norm_integral_le_of_norm_le_const hle
    exact hn.trans_lt (show ε/2 * (ringLaw z h).real univ < ε by simpa using half_lt_self hε)
  refine tendsto_nhds_unique_of_eventuallyEq hl (pot_ringLaw_int_limit hμ.bounded z hh) ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact pot_swap hμ.bounded (ringLaw_bounded z h) hr

theorem Regular.le_pot (hμ : Regular μ U) (hh : 0 < h) (z : ℂ) : U z ≤ pot h μ z := by
  let := hμ.prob
  apply le_of_tendsto (hμ.lim.tendsto_at z)
  filter_upwards [self_mem_nhdsWithin,
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds hh)] with r hr hrh
  exact pot_mono hμ.bounded hr hrh.le z

theorem Cert.frontier {K : Set ℂ} {M : ℝ} (c : Cert K μ U M) (hK : IsCompact K) :
    ∀ᵐ z ∂μ, z ∈ frontier K := by
  let := c.prob
  have hs : ∀ᵐ z ∂μ, z ∈ μ.support := Measure.support_mem_ae
  filter_upwards [c.onK, hs] with z hz hzs
  rw [_root_.frontier, hK.isClosed.closure_eq]
  refine ⟨hz, ?_⟩
  intro hz'
  obtain ⟨r,hr,hball⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (mem_interior_iff_mem_nhds.mp hz')
  have hpot : ∀ s : ℝ, 0 < s → s ≤ r → pot s μ z = M := by
    intro s hp hle
    rw [← c.toRegular.circle hp, ← integral_ringLaw c.cont.measurable]
    apply integral_eq_const
    filter_upwards [ringLaw_sphere z s] with x hx
    apply c.eq x (hball _)
    rw [Metric.mem_closedBall, Metric.mem_sphere.mp hx, abs_of_pos hp]
    exact hle
  have hhr := half_pos hr
  have hae : (fun w => cut (r/2) (z-w)) =ᵐ[μ] (fun w => cut r (z-w)) := by
    apply (integral_eq_iff_of_ae_le (int_cut c.bounded hhr z) (int_cut c.bounded hr z)
      (Eventually.of_forall fun _ => cut_mono hhr (half_le_self hr.le) _)).mp
    exact (hpot _ hhr (half_le_self hr.le)).trans (hpot _ hr le_rfl).symm
  have hclosed : IsClosed {w : ℂ | cut (r/2) (z-w) = cut r (z-w)} :=
    isClosed_eq ((continuous_cut hhr).comp (continuous_const.sub continuous_id))
      ((continuous_cut hr).comp (continuous_const.sub continuous_id))
  have hz0 : cut (r/2) (z-z) = cut r (z-z) :=
    (Measure.support_subset_of_isClosed hclosed hae) hzs
  simp only [cut, sub_self, norm_zero, max_eq_left hhr.le, max_eq_left hr.le] at hz0
  exact (Real.log_lt_log hhr (half_lt_self hr)).ne hz0

end ECover
end

end

section

/- Finite decomposition of the complete polynomial sublevel. -/
open Polynomial Set Filter Topology

namespace ECover

def Piece (K : Set ℂ) : Prop :=
  IsCompact K ∧ IsConnected K ∧ K.Nontrivial

def Family (K : Set ℂ) : Prop :=
  ∃ (ι : Type) (_ : Finite ι) (_ : Nonempty ι) (A : ι → Set ℂ),
    (∀ i, Piece (A i)) ∧ K = ⋃ i, A i

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f1c780fe0d8f9d6df1fcd27728d6f3bf4156c874/proofs/Erdos1041.exists_connected_component_contains_two_roots.lean#L155-L187 (via LTS Wiki)
theorem polynomial_component_surj (p : ℂ[X]) (hdeg : 0 < p.natDegree)
    {z : ℂ} (hz : ‖p.eval z‖ < 1) :
    p.eval '' connectedComponentIn {q : ℂ | ‖p.eval q‖ < 1} z = Metric.ball 0 1 := by
  let S := {q : ℂ | ‖p.eval q‖ < 1}
  let D := Metric.ball (0 : ℂ) 1
  let U := connectedComponentIn S z
  have hzS : z ∈ S := hz
  have hUS : U ⊆ S := connectedComponentIn_subset S z
  have hzU : z ∈ U := mem_connectedComponentIn hzS
  have hU : IsConnected U := isConnected_connectedComponentIn_iff.mpr hzS
  have hD : IsPreconnected D := (convex_ball (0 : ℂ) 1).isPreconnected
  have hSopen : IsOpen S := isOpen_lt (p.continuous.norm) continuous_const
  have hmap : IsOpenMap p.eval := by
    rcases (AnalyticOnNhd.eval_polynomial p).is_constant_or_isOpenMap with ⟨w, heq⟩ | hopen
    · have hpconst : p = C w := Polynomial.funext (by simpa using heq)
      simp [hpconst] at hdeg
    · exact hopen
  have himage : p.eval '' U ⊆ D := by
    rintro w ⟨q, hq, rfl⟩
    simpa [S, D, Metric.mem_ball, dist_zero_right] using hUS hq
  have hpart : closure U ∩ S ⊆ U := by
    have hpre : IsPreconnected (closure U ∩ S) :=
      hU.isPreconnected.subset_closure
        (fun q hq => ⟨subset_closure hq, hUS hq⟩) inter_subset_left
    exact hpre.subset_connectedComponentIn ⟨subset_closure hzU, hzS⟩ inter_subset_right
  have hclSub := p.isClosedMap_eval.closure_image_subset U
  refine Subset.antisymm himage (hD.subset_of_closure_inter_subset
    (hmap _ hSopen.connectedComponentIn) ⟨p.eval z, himage ⟨z, hzU, rfl⟩, ⟨z, hzU, rfl⟩⟩ ?_)
  intro w hw
  obtain ⟨q, hq, rfl⟩ := hclSub hw.1
  have hqS : q ∈ S := by
    simpa [S, D, Metric.mem_ball, dist_zero_right] using hw.2
  exact ⟨q, hpart ⟨hq, hqS⟩, rfl⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f1c780fe0d8f9d6df1fcd27728d6f3bf4156c874/proofs/Erdos1048.erdos_1048.variants.diam_gt_two_sub_sq.lean#L187-L192 (via LTS Wiki)
theorem escape_sublevel_compact (p : ℂ[X])
    (hdeg : 0 < p.natDegree) (c : ℝ) :
    IsCompact {z : ℂ | ‖p.eval z‖ ≤ c} := by
  simpa only [Metric.closedBall, dist_zero_right, preimage_ofPred_eq] using
    (p.isProperMap_eval (natDegree_pos_iff_degree_pos.mp hdeg)).isCompact_preimage
      (isCompact_closedBall (0 : ℂ) c)

theorem poly_openMap (p : ℂ[X]) (hdeg : 0 < p.natDegree) : IsOpenMap p.eval := by
  rcases (AnalyticOnNhd.eval_polynomial p).is_constant_or_isOpenMap with ⟨w, heq⟩ | hopen
  · have hpconst : p = C w := Polynomial.funext (by simpa using heq)
    simp [hpconst] at hdeg
  · exact hopen

theorem poly_closure (p : ℂ[X]) (hdeg : 0 < p.natDegree) :
    closure {z : ℂ | ‖p.eval z‖ < 1} = {z : ℂ | ‖p.eval z‖ ≤ 1} := by
  have h := (poly_openMap p hdeg).preimage_closure_eq_closure_preimage
    p.continuous (Metric.ball 0 1)
  rw [closure_ball _ one_ne_zero] at h
  simpa only [Metric.ball, Metric.closedBall, dist_zero_right, preimage_ofPred_eq] using h.symm

theorem poly_family (p : ℂ[X]) (hp : p.Monic) (hdeg : 0 < p.natDegree) :
    Family {z : ℂ | ‖p.eval z‖ ≤ 1} := by
  classical
  let S := {z : ℂ | ‖p.eval z‖ < 1}
  let B := p.roots.toFinset
  have hroot (a : ℂ) (ha : a ∈ B) : a ∈ S := by
    have hzero : p.eval a = 0 := (mem_roots hp.ne_zero).mp (Multiset.mem_toFinset.mp ha)
    simp [S,hzero]
  obtain ⟨a,ha⟩ := IsAlgClosed.exists_root p (natDegree_pos_iff_degree_pos.mp hdeg).ne'
  have hB : Nonempty B :=
    ⟨⟨a, Multiset.mem_toFinset.mpr ((mem_roots hp.ne_zero).mpr ha)⟩⟩
  let A : B → Set ℂ := fun i => connectedComponentIn S i.val
  have hU : S = ⋃ i, A i := by
    apply Subset.antisymm
    · intro z hz
      have hz0 : 0 ∈ p.eval '' connectedComponentIn S z := by
        rw [polynomial_component_surj p hdeg hz]
        exact Metric.mem_ball_self one_pos
      obtain ⟨w, hw, hw0⟩ := hz0
      let i : B := ⟨w,Multiset.mem_toFinset.mpr ((mem_roots hp.ne_zero).mpr hw0)⟩
      apply mem_iUnion.mpr
      refine ⟨i, ?_⟩
      change z ∈ connectedComponentIn S w
      rw [← connectedComponentIn_eq hw]
      exact mem_connectedComponentIn hz
    · exact iUnion_subset fun i => connectedComponentIn_subset S i.val
  refine ⟨B, inferInstance, hB, fun i => closure (A i), ?_, ?_⟩
  · intro i
    have hi : (i : ℂ) ∈ S := hroot _ i.property
    have hrest : A i ⊆ S := connectedComponentIn_subset _ _
    have hc : IsCompact (closure S) := by
      rw [poly_closure p hdeg]
      exact escape_sublevel_compact p hdeg 1
    refine ⟨hc.of_isClosed_subset isClosed_closure (closure_mono hrest),
      (isConnected_connectedComponentIn_iff.mpr hi).closure, ?_⟩
    have hiA : (i : ℂ) ∈ A i := mem_connectedComponentIn hi
    have hop : IsOpen S := isOpen_lt p.continuous.norm continuous_const
    have hoA : IsOpen (A i) := hop.connectedComponentIn
    have hn : ∀ᶠ z in 𝓝[≠] (i : ℂ), z ∈ A i := mem_nhdsWithin_of_mem_nhds (hoA.mem_nhds hiA)
    obtain ⟨w, hw, hne⟩ := (hn.and eventually_mem_nhdsWithin).exists
    exact ⟨w,subset_closure hw,_,subset_closure hiA,hne⟩
  · rw [← poly_closure p hdeg]
    change closure S = _
    rw [hU, closure_iUnion_of_finite]

end ECover

end

section

/- The equilibrium level of a monic unit sublevel from its boundary integral. -/
open Polynomial Set Filter Topology MeasureTheory

namespace ECover

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/ed5baad274ffe710547ffe3ccd035f75848576f0/reductions/Erdos1042.erdos_1042.variants.universal.R1.H1.R1.lean#L268-L273 (via LTS Wiki)
theorem counting_prod_index {R M : Type*} [CommMonoid M] (s : Multiset R)
    (g : R → M) : (s.map g).prod = ∏ i : Fin s.toList.length, g (s.toList.get i) := by
  rw [← List.prod_ofFn]
  change _ = (List.ofFn (g ∘ s.toList.get)).prod
  rw [← List.map_ofFn, List.ofFn_get]
  simp

theorem Cert.interior_eval {K : Set ℂ} {μ : Measure ℂ} {U : ℂ → ℝ} {M : ℝ}
    (c : Cert K μ U M) (hμ : ∀ᵐ z ∂μ, z ∈ _root_.frontier K)
    {a : ℂ} (ha : a ∈ interior K) :
    Integrable (fun z => Real.log ‖z-a‖) μ ∧ (∫ z, Real.log ‖z-a‖ ∂μ) = M := by
  let := c.prob
  obtain ⟨r, hr, hrK⟩ := Metric.isOpen_iff.mp isOpen_interior a ha
  have heq (s : ℝ) (hs : s ≤ r) :
      (fun z => cut s (a-z)) =ᵐ[μ] fun z => Real.log ‖z-a‖ := by
    filter_upwards [hμ] with z hz
    have hza : r ≤ ‖z-a‖ := by
      by_contra! h
      exact hz.2 (hrK (by rwa [Metric.mem_ball,dist_eq_norm]))
    simp only [cut, norm_sub_rev a z, max_eq_right (hs.trans hza)]
  refine ⟨(int_cut c.bounded hr a).congr (heq r le_rfl), ?_⟩
  have hp : (fun s => pot s μ a) =ᶠ[𝓝[>] (0:ℝ)] fun _ => ∫ z, Real.log ‖z-a‖ ∂μ := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hr)] with s hs
    exact integral_congr_ae (heq s (le_of_lt hs))
  have hlim := (c.lim.tendsto_at a).congr' hp
  exact (tendsto_nhds_unique tendsto_const_nhds hlim).trans (c.eq a (interior_subset ha))

theorem poly_level (p : ℂ[X]) (hp : p.Monic) (hdeg : 0 < p.natDegree)
    {μ : Measure ℂ} {U : ℂ → ℝ} {M : ℝ}
    (c : Cert {z : ℂ | ‖p.eval z‖ ≤ 1} μ U M)
    (hbd : ∀ᵐ z ∂μ, z ∈ frontier {z : ℂ | ‖p.eval z‖ ≤ 1}) : M = 0 := by
  classical
  let n := p.roots.toList.length
  let a : Fin n → ℂ := p.roots.toList.get
  have hn : n = p.natDegree := by
    simpa [n] using (IsAlgClosed.splits p).natDegree_eq_card_roots.symm
  have hroot (i : Fin n) : p.eval (a i) = 0 :=
    (mem_roots hp.ne_zero).mp (Multiset.mem_toList.mp (List.get_mem _ i))
  let f (i : Fin n) (z : ℂ) := Real.log ‖z - a i‖
  have hf (i : Fin n) : Integrable (f i) μ ∧ (∫ z, f i z ∂μ) = M := by
    apply c.interior_eval hbd
    apply mem_interior_iff_mem_nhds.mpr
    have hop : IsOpen {z : ℂ | ‖p.eval z‖ < 1} := isOpen_lt p.continuous.norm continuous_const
    apply Filter.mem_of_superset (hop.mem_nhds (show ‖p.eval (a i)‖ < 1 by simp [hroot]))
    exact fun z hz => (show ‖p.eval z‖ < 1 from hz).le
  have hsum : (fun z => ∑ i, f i z) =ᵐ[μ] fun _ => 0 := by
    filter_upwards [hbd] with z hz
    have h1 : ‖p.eval z‖ = 1 :=
      frontier_le_subset_eq p.continuous.norm continuous_const hz
    have hprod : ∏ i : Fin n, ‖z - a i‖ = 1 := by
      rw [(IsAlgClosed.splits p).eval_eq_prod_roots_of_monic hp, counting_prod_index,
        norm_prod] at h1
      exact h1
    have hnz : ∀ i ∈ (Finset.univ : Finset (Fin n)), ‖z - a i‖ ≠ 0 :=
      Finset.prod_ne_zero_iff.mp (hprod.trans_ne one_ne_zero)
    exact (Real.log_prod hnz).symm.trans ((congrArg Real.log hprod).trans Real.log_one)
  have htot := integral_congr_ae hsum
  rw [integral_finsetSum Finset.univ (f:=f) (fun i _ => (hf i).1)] at htot
  have hz : (n : ℝ) * M = 0 := by
    simpa [fun i => (hf i).2] using htot
  exact (mul_eq_zero.mp hz).resolve_left (by exact_mod_cast ((hn.trans_ne hdeg.ne')))

end ECover

end

section

/- Combining finite covers under the capacity alternative. -/
open Polynomial Set Filter Topology MeasureTheory

namespace ECover

def Block {ι : Type} (A : ι → Set ℂ) (S : Set ι) : Set ℂ :=
  ⋃ i : S, A i

def Proper {ι : Type} (S : Set ι) : Prop :=
  S.Nonempty ∧ ∃ i, i ∉ S

/-- A finite cover by proper subfamilies with total capacity at most r.
The subfamilies need not be disjoint. -/
def Split {ι : Type} (A : ι → Set ℂ) (c : Set ℂ → ℝ) (r : ℝ) : Prop :=
  ∃ (β : Type) (_ : Fintype β) (J : β → Set ι),
    (∀ j, Proper (J j)) ∧ (∀ i, ∃ j, i ∈ J j) ∧ (∑ j, c (Block A (J j))) ≤ r

structure Pack (K : Set ℂ) (r : ℝ) where
  ι : Type
  inst : Fintype ι
  center : ι → ℂ
  rad : ι → ℝ
  pos : ∀ i, 0 < rad i
  budget : ∑ i, rad i ≤ 2 * r
  covers : ∀ z ∈ K, ∃ i, ‖z - center i‖ ≤ rad i

theorem onePack {K : Set ℂ} {r : ℝ} (hr : 0 < r)
    (h : ∃ x : ℂ, ∀ z ∈ K, ‖z - x‖ ≤ 2*r) : Nonempty (Pack K r) := by
  obtain ⟨x,hx⟩ := h
  exact ⟨⟨Unit, inferInstance, fun _ => x, fun _ => 2*r,
    fun _ => by positivity, by simp, fun z hz => ⟨(),hx z hz⟩⟩⟩

theorem splitPack {ι : Type} {A : ι → Set ℂ} {c : Set ℂ → ℝ} {r : ℝ}
    (hs : Split A c r)
    (hp : ∀ S, Proper S → Nonempty (Pack (Block A S) (c (Block A S)))) :
    Nonempty (Pack (⋃ i, A i) r) := by
  classical
  obtain ⟨β,hβ,J,hJ,hi,hr⟩ := hs
  let p := fun j => Classical.choice (hp (J j) (hJ j))
  let fi : ∀ j, Fintype (p j).ι := fun j => (p j).inst
  refine ⟨⟨Σ j, (p j).ι, inferInstance, fun q => (p q.1).center q.2,
    fun q => (p q.1).rad q.2, fun q => (p q.1).pos q.2, ?_, ?_⟩⟩
  · rw [Fintype.sum_sigma]
    calc
      _ ≤ ∑ j, 2 * c (Block A (J j)) := Finset.sum_le_sum fun j _ => (p j).budget
      _ ≤ 2 * r := by rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left hr (by norm_num)
  · intro z hz
    obtain ⟨i, hi'⟩ := mem_iUnion.mp hz
    obtain ⟨j, hj⟩ := hi i
    have hmem : z ∈ Block A (J j) := mem_iUnion.mpr ⟨⟨i,hj⟩,hi'⟩
    obtain ⟨q,hq⟩ := (p j).covers z hmem
    exact ⟨⟨j,q⟩,hq⟩

def Alternative (c : Set ℂ → ℝ) : Prop :=
  ∀ (ι : Type) [Fintype ι] [Nonempty ι] (A : ι → Set ℂ),
    (∀ i, Piece (A i)) →
    (∃ x : ℂ, ∀ z ∈ ⋃ i, A i, ‖z - x‖ ≤ 2 * c (⋃ i, A i)) ∨
    Split A c (c (⋃ i, A i))

theorem family_pack {c : Set ℂ → ℝ} (hc : ∀ S, 0 < c S) (h : Alternative c)
    {K : Set ℂ} (hK : Family K) : Nonempty (Pack K (c K)) := by
  classical
  have go (n : ℕ) : ∀ (ι : Type) [Fintype ι] [Nonempty ι],
      Fintype.card ι = n → ∀ A : ι → Set ℂ, (∀ i, Piece (A i)) →
       Nonempty (Pack (⋃ i, A i) (c (⋃ i, A i))) := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro ι fin ne hn A hA
      rcases h ι A hA with hor | hsplit
      · exact onePack (hc _) hor
      apply splitPack hsplit
      rintro S ⟨hne, x, hx⟩
      let : Nonempty S := hne.to_subtype
      have hlt : Fintype.card S < n := by
        rw [← hn]
        exact Fintype.card_subtype_lt (p := fun i => i ∈ S) hx
      exact ih _ hlt S rfl (fun i => A i) (fun i => hA i)
  obtain ⟨ι,fi,ne,A,hA,rfl⟩ := hK
  let := Fintype.ofFinite ι
  exact go _ ι rfl A hA

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/ed5baad274ffe710547ffe3ccd035f75848576f0/reductions/Erdos509.erdos_509.R2.lean#L182-L190 (via LTS Wiki)
lemma finite_cover (S : Set ℂ) (ι : Type) [Fintype ι] (c : ι → ℂ) (r : ι → ℝ)
    (hpos : ∀ i, 0 < r i) (hsum : ∑ i, r i ≤ 2)
    (hcover : ∀ z ∈ S, ∃ i, ‖z - c i‖ ≤ r i) :
    ∃ κ : Type, Nonempty (Erdos509.BoundedDiscCover S 2 κ) := by
  refine ⟨ι, ⟨⟨c, r, ?_, (hasSum_fintype r).summable, ?_, hpos⟩⟩⟩
  · intro z hz
    obtain ⟨i, hi⟩ := hcover z hz
    exact Set.mem_iUnion.mpr ⟨i, by simpa [Metric.mem_closedBall, dist_eq_norm] using hi⟩
  · simpa [tsum_fintype] using hsum

theorem poly_from_alternative {c : Set ℂ → ℝ} (hc : ∀ S, 0 < c S)
    (h : Alternative c) (hcert : ∀ K, Family K →
      ∃ μ U M, Cert K μ U M ∧ (∀ᵐ z ∂μ, z ∈ frontier K) ∧ c K = Real.exp M) :
    type_of% @Erdos509.erdos_509 := by
  intro p hp hn
  have hK := poly_family p hp (Nat.pos_of_ne_zero hn)
  obtain ⟨μ,U,M,hμ,hbd,he⟩ := hcert _ hK
  have hzero := poly_level p hp (Nat.pos_of_ne_zero hn) hμ hbd
  obtain ⟨P⟩ := family_pack hc h hK
  let := P.inst
  refine finite_cover _ _ P.center P.rad P.pos ?_ P.covers
  simpa only [he, hzero, Real.exp_zero, mul_one] using P.budget

end ECover

end

section

/- Geometric families and their logarithmic capacity. -/
open Polynomial Set Filter Topology MeasureTheory Metric

noncomputable section
namespace ECover

def level (K : Set ℂ) : ℝ := sSup {M | ∃ μ U, Cert K μ U M}
def cap (K : Set ℂ) : ℝ := Real.exp (level K)

def Existence : Prop :=
  ∀ K : Set ℂ, IsCompact K → K.Nonempty → ∀ a : ℝ, 0 < a → Thick K a →
    ∃ μ U M, Cert K μ U M

variable {K L : Set ℂ} {μ ν : Measure ℂ} {U V : ℂ → ℝ} {M N : ℝ}

theorem level_le (c : Cert K μ U M) (d : Cert L ν V N) (hs : K ⊆ L) : M ≤ N := by
  let := c.prob
  let := d.prob
  calc
    M ≤ ∫ z, U z ∂ν := by
      have h : (∫ _ : ℂ, M ∂ν) ≤ ∫ z, U z ∂ν :=
        integral_mono (integrable_const M) (c.toRegular.integrable d.toRegular) c.low
      simpa using h
    _ = ∫ z, V z ∂μ := c.toRegular.mutual d.toRegular
    _ = N := integral_eq_const (c.onK.mono fun z hz => d.eq z (hs hz))

theorem Cert.level_eq (c : Cert K μ U M) : level K = M := by
  have hs : {r | ∃ μ U, Cert K μ U r} = {M} := by
    ext r
    constructor
    · rintro ⟨ν,V,d⟩
      exact (level_le d c subset_rfl).antisymm (level_le c d subset_rfl)
    · rintro rfl
      exact ⟨μ,U,c⟩
  rw [level,hs,csSup_singleton]

theorem Cert.cap_eq (c : Cert K μ U M) : cap K = Real.exp M := by
  rw [cap,c.level_eq]

theorem cap_pos (K : Set ℂ) : 0 < cap K := Real.exp_pos _

theorem Piece.family (ha : Piece K) : Family K :=
  ⟨Unit, inferInstance, inferInstance, fun _ => K, fun _ => ha, by ext z; exact ⟨fun hz => mem_iUnion.mpr ⟨(),hz⟩, fun hz => (mem_iUnion.mp hz).choose_spec⟩⟩

theorem family_union {ι : Type} [Finite ι] [Nonempty ι] {A : ι → Set ℂ}
    (h : ∀ i, Piece (A i)) : Family (⋃ i, A i) :=
  ⟨ι, inferInstance, inferInstance, A, h, rfl⟩

theorem family_block {ι : Type} [Finite ι] {A : ι → Set ℂ}
    (h : ∀ i, Piece (A i)) {S : Set ι} (hne : S.Nonempty) : Family (Block A S) := by
  let : Nonempty S := hne.to_subtype
  exact family_union (A := fun i : S => A i) fun i => h i

theorem Family.compact (h : Family K) : IsCompact K := by
  obtain ⟨ι,fi,ne,A,hA,rfl⟩ := h
  exact isCompact_iUnion fun i => (hA i).1

theorem Family.nonempty (h : Family K) : K.Nonempty := by
  obtain ⟨ι,fi,⟨i⟩,A,hA,rfl⟩ := h
  exact (hA i).2.1.nonempty.mono (subset_iUnion A i)

theorem intermediate_norm (hc : IsConnected K) {x y : ℂ} (hx : x ∈ K) (hy : y ∈ K)
    {r : ℝ} (hr : 0 ≤ r) (h : r ≤ ‖x-y‖) : ∃ z ∈ K, ‖x-z‖ = r := by
  have hf : Continuous (fun z : ℂ => ‖x-z‖) := by fun_prop
  exact hc.isPreconnected.intermediate_value hx hy hf.continuousOn
    (show r ∈ Icc ‖x-x‖ ‖x-y‖ from ⟨by simpa using hr,h⟩)

theorem thick_of_diam (h : IsConnected K) {a : ℝ} (ha : 0 < a)
    (hd : a ≤ diam K) : Thick K (a/3) := by
  intro x hx r hr
  obtain ⟨y,hy,hxy⟩ : ∃ y ∈ K, r ≤ ‖x-y‖ := by
    by_contra! hsmall
    have hle : diam K ≤ 2 * r := by
      apply diam_le_of_forall_dist_le (by linarith [hr.1])
      intro y hy z hz
      have htri := dist_triangle y x z
      rw [dist_comm y x, dist_eq_norm x y, dist_eq_norm x z] at htri
      linarith [hsmall y hy, hsmall z hz]
    linarith [hr.2]
  exact intermediate_norm h hx hy hr.1 hxy

theorem Family.thick (h : Family K) : ∃ a, 0 < a ∧ Thick K a := by
  obtain ⟨ι,fi,ne,A,hA,rfl⟩ := h
  obtain ⟨i,hi⟩ := Finite.exists_min (fun i => diam (A i))
  have hp := diam_pos (hA i).2.2 (hA i).1.isBounded
  refine ⟨diam (A i) / 3, by positivity, ?_⟩
  intro z hz r hr
  obtain ⟨j,hj⟩ := mem_iUnion.mp hz
  obtain ⟨w,hw,he⟩ := thick_of_diam (hA j).2.1 hp (hi j) z hj r hr
  exact ⟨w,mem_iUnion.mpr ⟨j,hw⟩,he⟩

theorem Family.cert (h : Family K) (ex : Existence) :
    ∃ μ U, Cert K μ U (level K) := by
  obtain ⟨a,ha,hth⟩ := h.thick
  obtain ⟨μ,U,M,c⟩ := ex K h.compact h.nonempty a ha hth
  exact ⟨μ,U,by rw [c.level_eq]; exact c⟩

theorem cap_mono (ex : Existence) (hk : Family K) (hl : Family L) (hs : K ⊆ L) :
    cap K ≤ cap L := by
  obtain ⟨μ,U,c⟩ := hk.cert ex
  obtain ⟨ν,V,d⟩ := hl.cert ex
  exact Real.exp_le_exp.mpr (level_le c d hs)

theorem poly_reduction (ex : Existence) (h : Alternative cap) : type_of% @Erdos509.erdos_509 := by
  apply poly_from_alternative cap_pos h
  intro K hK
  obtain ⟨μ,U,c⟩ := hK.cert ex
  exact ⟨μ,U,level K,c,c.frontier hK.compact,rfl⟩

end ECover
end

end

section

/- Weak continuity of energy at a fixed positive cutoff on a compact set. -/
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal BoundedContinuousFunction
noncomputable section

namespace ECover

/-- Probability measures on the plane carried by the indicated set. -/
def laws (K : Set ℂ) : Set (ProbabilityMeasure ℂ) :=
  {μ | ∀ᵐ z ∂(μ : Measure ℂ), z ∈ K}

variable {K : Set ℂ}

theorem compact_laws (hK : IsCompact K) : IsCompact (laws K) := by
  have hs : laws K = {μ : ProbabilityMeasure ℂ | ∀ _n : ℕ, μ Kᶜ ≤ 0} := by
    ext μ
    simp only [laws, mem_ofPred_eq, forall_const, nonpos_iff_eq_zero,
      ProbabilityMeasure.null_iff_toMeasure_null]
    rfl
  rw [hs]
  exact isCompact_setOfPred_probabilityMeasure_mass_eq_compl_isCompact_le
    (u := fun _ => 0) (K := fun _ => K) tendsto_const_nhds (fun _ => hK) (.inl inferInstance)

theorem laws_nonempty (hne : K.Nonempty) : (laws K).Nonempty := by
  obtain ⟨x,hx⟩ := hne
  refine ⟨⟨Measure.dirac x, inferInstance⟩, ?_⟩
  change ∀ᵐ z ∂Measure.dirac x, z ∈ K
  simpa using hx

theorem bounded_of_law {μ : Measure ℂ} (hK : IsCompact K) (hμ : ∀ᵐ z ∂μ, z ∈ K) :
    ∃ R : ℝ, ∀ᵐ z ∂μ, ‖z‖ ≤ R := by
  obtain ⟨R,hR⟩ := hK.bddAbove_image continuous_norm.continuousOn
  exact ⟨R,hμ.mono fun z hz => hR (mem_image_of_mem _ hz)⟩

theorem bound_cont_on {X : Type*} [TopologicalSpace X] {S : Set X}
    (hS : IsCompact S) {f : X → ℝ} (hf : Continuous f) :
    ∃ g : X →ᵇ ℝ, ∀ x ∈ S, g x = f x := by
  obtain ⟨b,hb⟩ := hS.bddAbove_image hf.norm.continuousOn
  let a := max b 0
  have ha : 0 ≤ a := le_max_right _ _
  let g : C(X,ℝ) := ⟨fun x => max (-a) (min a (f x)),
    continuous_const.max (continuous_const.min hf)⟩
  have hu (x : X) : -a ≤ g x ∧ g x ≤ a :=
    ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  refine ⟨BoundedContinuousFunction.mkOfBound g (2*a) ?_, ?_⟩
  · intro x y
    rw [Real.dist_eq, abs_le]
    constructor <;> linarith [hu x, hu y]
  · intro x hx
    have hn : ‖f x‖ ≤ a := (hb (mem_image_of_mem _ hx)).trans (le_max_left _ _)
    rw [Real.norm_eq_abs, abs_le] at hn
    change max (-a) (min a (f x)) = f x
    rw [min_eq_right hn.2, max_eq_right hn.1]

theorem continuousOn_laws_int (hK : IsCompact K) {f : ℂ → ℝ} (hf : Continuous f) :
    ContinuousOn (fun μ : ProbabilityMeasure ℂ => ∫ z, f z ∂(μ : Measure ℂ)) (laws K) := by
  obtain ⟨g,hg⟩ := bound_cont_on hK hf
  apply (ProbabilityMeasure.continuous_integral_boundedContinuousFunction g).continuousOn.congr
  intro μ hμ
  exact integral_congr_ae ((show ∀ᵐ z ∂(μ : Measure ℂ), z ∈ K from hμ).mono
    fun z hz => (hg z hz).symm)

theorem continuousOn_laws_prod_int (hK : IsCompact K) {f : ℂ × ℂ → ℝ}
    (hf : Continuous f) :
    ContinuousOn (fun μ : ProbabilityMeasure ℂ =>
      ∫ z, f z ∂(μ : Measure ℂ).prod (μ : Measure ℂ)) (laws K) := by
  obtain ⟨g,hg⟩ := bound_cont_on (hK.prod hK) hf
  have hc : Continuous (fun μ : ProbabilityMeasure ℂ => μ.prod μ) :=
    ProbabilityMeasure.continuous_prod.comp (continuous_id.prodMk continuous_id)
  apply ((ProbabilityMeasure.continuous_integral_boundedContinuousFunction g).comp hc
    ).continuousOn.congr
  intro μ hμ
  have hm : ∀ᵐ z ∂(μ : Measure ℂ), z ∈ K := hμ
  have hp : ∀ᵐ z ∂(μ : Measure ℂ).prod (μ : Measure ℂ), z ∈ K ×ˢ K := by
    apply (Measure.ae_prod_mem_iff_ae_ae_mem (hK.prod hK).measurableSet).mpr
    filter_upwards [hm] with x hx
    filter_upwards [hm] with y hy
    exact ⟨hx,hy⟩
  exact integral_congr_ae (hp.mono fun z hz => (hg z hz).symm)

/-- Energy with a fixed positive truncation radius. -/
def energy (h : ℝ) (μ : Measure ℂ) := ∫ z, pot h μ z ∂μ

theorem continuousOn_energy (hK : IsCompact K) {h : ℝ} (hh : 0 < h) :
    ContinuousOn (fun μ : ProbabilityMeasure ℂ => energy h μ) (laws K) := by
  have hc : Continuous (fun z : ℂ × ℂ => cut h (z.1-z.2)) :=
    (continuous_cut hh).comp (continuous_fst.sub continuous_snd)
  apply (continuousOn_laws_prod_int hK hc).congr
  intro μ hμ
  have hb := bounded_of_law (μ := (μ : Measure ℂ)) hK hμ
  exact (integral_prod _ (int_cont_prod hb hb hc)).symm

theorem max_energy (hK : IsCompact K) (hne : K.Nonempty) {h : ℝ} (hh : 0 < h) :
    ∃ μ : ProbabilityMeasure ℂ, μ ∈ laws K ∧
      ∀ ν ∈ laws K, energy h ν ≤ energy h μ :=
  (compact_laws hK).exists_isMaxOn (laws_nonempty hne) (continuousOn_energy hK hh)

end ECover
end

end

section

/- A first variation of truncated energy among probability measures. -/
open MeasureTheory Set Filter Topology
open scoped ENNReal
noncomputable section

namespace ECover

variable {K : Set ℂ} {μ : Measure ℂ} {x : ℂ} {h t : ℝ}

def spike (μ : Measure ℂ) (x : ℂ) (t : ℝ) : Measure ℂ :=
  ENNReal.ofReal (1-t) • μ + ENNReal.ofReal t • Measure.dirac x

theorem spike_prob [IsProbabilityMeasure μ] (x : ℂ) (ht : t ∈ Icc (0 : ℝ) 1) :
    IsProbabilityMeasure (spike μ x t) where
  measure_univ := by
    simp only [spike, Measure.add_apply, Measure.smul_apply, measure_univ, smul_eq_mul,
      mul_one, ← ENNReal.ofReal_add (sub_nonneg.mpr ht.2) ht.1, sub_add_cancel,
      ENNReal.ofReal_one]

theorem spike_ae (hμ : ∀ᵐ z ∂μ, z ∈ K) (hx : x ∈ K) (t : ℝ) :
    ∀ᵐ z ∂spike μ x t, z ∈ K := by
  unfold spike
  exact ae_add_measure_iff.mpr
    ⟨Measure.ae_smul_measure hμ _, Measure.ae_smul_measure (by simpa using hx) _⟩

theorem integral_spike {f : ℂ → ℝ} (hf : Integrable f μ) (x : ℂ) (ht : t ∈ Icc (0 : ℝ) 1) :
    (∫ z, f z ∂spike μ x t) = (1-t) * (∫ z, f z ∂μ) + t * f x := by
  have hd : Integrable f (Measure.dirac x) := integrable_dirac (by simp)
  rw [spike, integral_add_measure (hf.smul_measure ENNReal.ofReal_ne_top)
    (hd.smul_measure ENNReal.ofReal_ne_top),
    integral_smul_measure, integral_smul_measure, integral_dirac,
    ENNReal.toReal_ofReal (sub_nonneg.mpr ht.2), ENNReal.toReal_ofReal ht.1,
    smul_eq_mul, smul_eq_mul]

theorem energy_spike [IsProbabilityMeasure μ] (hK : IsCompact K) (hμ : ∀ᵐ z ∂μ, z ∈ K)
    (hx : x ∈ K) (ht : t ∈ Icc (0 : ℝ) 1) (hh : 0 < h) :
    energy h (spike μ x t) = (1-t)^2 * energy h μ +
      2*t*(1-t) * pot h μ x + t^2 * cut h 0 := by
  let := spike_prob (μ := μ) x ht
  have hb := bounded_of_law hK hμ
  have hs := bounded_of_law hK (spike_ae hμ hx t)
  have hp : pot h (spike μ x t) x = (1-t) * pot h μ x + t * cut h 0 := by
    unfold pot
    rw [integral_spike (int_cut hb hh x) x ht, sub_self]
  unfold energy
  rw [integral_spike (int_cont hb (continuous_pot hs hh)) x ht, pot_swap hs hb hh,
    integral_spike (int_cont hb (continuous_pot hb hh)) x ht, hp]
  ring

theorem scalar_spike {A B C : ℝ}
    (h : ∀ t ∈ Ioo (0 : ℝ) 1, (1-t)^2*A + 2*t*(1-t)*B + t^2*C ≤ A) :
    B ≤ A := by
  have hl : Tendsto (fun t : ℝ => t * (A - 2*B + C)) (𝓝[>] 0) (𝓝 0) := by
    simpa using (show Tendsto (fun t : ℝ => t * (A - 2*B + C)) (𝓝[>] 0)
      (𝓝 (0 * (A - 2*B + C))) from
        (tendsto_nhdsWithin_of_tendsto_nhds (f := fun t : ℝ => t) tendsto_id).mul_const
          (A - 2*B + C))
  have hh : 0 ≤ 2*(A-B) := by
    apply le_of_tendsto hl
    filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
      (gt_mem_nhds zero_lt_one)] with t ht hu
    apply (mul_le_mul_iff_right₀ (show 0 < t from ht)).mp
    linarith only [h t ⟨ht,hu⟩]
  linarith

/-- The continuous energy equilibrium conditions at a fixed radius. -/
structure CutEq (K : Set ℂ) (μ : Measure ℂ) (M h : ℝ) : Prop where
  prob : IsProbabilityMeasure μ
  onK : ∀ᵐ z ∂μ, z ∈ K
  up : ∀ z ∈ K, pot h μ z ≤ M
  eq : ∀ᵐ z ∂μ, pot h μ z = M

theorem exists_cutEq (hK : IsCompact K) (hne : K.Nonempty) (hh : 0 < h) :
    ∃ (μ : Measure ℂ) (M : ℝ), CutEq K μ M h := by
  obtain ⟨ρ,hρ,hmax⟩ := max_energy hK hne hh
  let μ := (ρ : Measure ℂ)
  have hp : IsProbabilityMeasure μ := ρ.property
  have hm : ∀ᵐ z ∂μ, z ∈ K := hρ
  have hu : ∀ z ∈ K, pot h μ z ≤ energy h μ := by
    intro z hz
    apply scalar_spike (C := cut h 0)
    intro t ht
    have ht' : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1.le,ht.2.le⟩
    rw [← energy_spike hK hm hz ht' hh]
    exact hmax ⟨spike μ z t, spike_prob z ht'⟩ (spike_ae hm hz t)
  refine ⟨μ,energy h μ,hp,hm,hu,?_⟩
  have hb := bounded_of_law hK hm
  have hi := int_cont hb (continuous_pot hb hh)
  apply (integral_eq_iff_of_ae_le hi (integrable_const (energy h μ))
    (hm.mono fun z hz => hu z hz)).mp
  exact (integral_eq_const (μ := μ) (Eventually.of_forall fun _ => rfl)).symm

end ECover
end

end

section

/- A one-dimensional lower test for the truncated planar kernel. -/
open MeasureTheory Set Filter Topology Real
open scoped ComplexConjugate
noncomputable section

namespace ECover

section
open Complex

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/ed5baad274ffe710547ffe3ccd035f75848576f0/proofs/Erdos509.erdos_509.R1.H1.lean#L52-L57 (via LTS Wiki)
lemma re_sq_add_im_sq_of_norm_eq_one {z : ℂ} (hz : ‖z‖ = 1) :
    z.re ^ 2 + z.im ^ 2 = 1 := by
  have h := Complex.sq_norm z
  rw [hz, Complex.normSq_apply] at h
  norm_num at h
  nlinarith

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/ed5baad274ffe710547ffe3ccd035f75848576f0/proofs/Erdos509.erdos_509.R1.H1.lean#L59-L63 (via LTS Wiki)
lemma mul_sub_conj_eq_two_mul_re_sub {z ρ : ℂ} (hz : ‖z‖ = 1) (hρ : ‖ρ‖ = 1) :
    (z - ρ) * (z - conj ρ) = 2 * z * (z.re - ρ.re) := by
  have hz' := re_sq_add_im_sq_of_norm_eq_one hz
  have hρ' := re_sq_add_im_sq_of_norm_eq_one hρ
  apply Complex.ext <;> simp [mul_re, mul_im] <;> nlinarith

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/ed5baad274ffe710547ffe3ccd035f75848576f0/proofs/Erdos509.erdos_509.R1.H1.lean#L65-L70 (via LTS Wiki)
lemma norm_mul_sub_conj {z ρ : ℂ} (hz : ‖z‖ = 1) (hρ : ‖ρ‖ = 1) :
    ‖z - ρ‖ * ‖z - conj ρ‖ = 2 * |z.re - ρ.re| := by
  rw [← Complex.norm_mul, mul_sub_conj_eq_two_mul_re_sub hz hρ, norm_mul, norm_mul]
  have hc : ((z.re : ℂ) - ρ.re) = ((z.re - ρ.re : ℝ) : ℂ) := by norm_num
  rw [hc, Complex.norm_real, Real.norm_eq_abs]
  norm_num [hz]

end

def arc (s : ℝ) (z : ℂ) := s * (1 + z.re) / 2

variable {h s d : ℝ} {z a : ℂ}

theorem continuous_arc (s : ℝ) : Continuous (arc s) := by
  unfold arc
  fun_prop

theorem arc_mem (hs : 0 < s) (hz : ‖z‖ = 1) : arc s z ∈ Icc 0 s := by
  have h := abs_le.mp ((Complex.abs_re_le_norm z).trans_eq hz)
  unfold arc
  constructor <;> nlinarith [h.1,h.2]

theorem arc_surj (hs : 0 < s) (hd : d ∈ Icc 0 s) :
    ∃ a : ℂ, ‖a‖ = 1 ∧ arc s a = d := by
  let u := 2*d/s - 1
  have huu : -1 ≤ u ∧ u ≤ 1 := by
    have hi : 0 ≤ 2*d/s := div_nonneg (by linarith [hd.1]) hs.le
    have hj : 2*d/s ≤ 2 := (div_le_iff₀ hs).mpr (by linarith [hd.2])
    unfold u
    constructor <;> linarith
  have hnn : 0 ≤ 1-u*u := by nlinarith [huu.1,huu.2]
  refine ⟨⟨u,√(1-u*u)⟩,?_,?_⟩
  · rw [Complex.norm_def, Complex.normSq_apply]
    change √(u*u + √(1-u*u) * √(1-u*u)) = 1
    rw [Real.mul_self_sqrt hnn, add_sub_cancel, Real.sqrt_one]
  · change s * (1 + (2*d/s - 1)) / 2 = d
    field_simp
    ring

theorem ringLaw_one : ∀ᵐ z ∂ringLaw 0 1, ‖z‖ = 1 := by
  filter_upwards [ringLaw_sphere 0 1] with w hw
  simpa only [mem_sphere_iff_norm, sub_zero, abs_one] using hw

theorem arc_sub (hs : 0 < s) (hz : ‖z‖ = 1) (ha : ‖a‖ = 1) :
    s/4 * (‖z-a‖ * ‖z-conj a‖) = |arc s z - arc s a| := by
  rw [norm_mul_sub_conj hz ha]
  have hi : arc s z - arc s a = (s/2)*(z.re-a.re) := by unfold arc; ring
  rw [hi, abs_mul, abs_of_pos (half_pos hs)]
  ring

theorem arc_log_lower (hs : 0 < s) (hd : 0 ≤ d) (h : ℝ) :
    ∃ a : ℂ, ‖a‖ = 1 ∧ ∀ᵐ z ∂ringLaw 0 1,
      log (s/4) + (log ‖z-a‖ + log ‖z-conj a‖) ≤ log (max h |d-arc s z|) := by
  obtain ⟨a,ha,had⟩ := arc_surj hs (show min d s ∈ Icc 0 s from
    ⟨le_min hd hs.le,min_le_right _ _⟩)
  let := ringLaw_na 0 one_ne_zero
  refine ⟨a,ha,?_⟩
  filter_upwards [ringLaw_one, (ringLaw 0 1).ae_ne a, (ringLaw 0 1).ae_ne (conj a)]
    with w hw hwa hwc
  have hp : 0 < ‖w-a‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hwa)
  have hq : 0 < ‖w-conj a‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hwc)
  rw [← log_mul hp.ne' hq.ne', ← log_mul (by positivity) (mul_pos hp hq).ne']
  apply log_le_log (by positivity)
  rw [arc_sub hs hw ha, had, abs_sub_comm]
  apply le_trans _ (le_max_right _ _)
  rcases le_total d s with hds|hsd
  · rw [min_eq_left hds]
  · have ht := (arc_mem hs hw).2
    rw [min_eq_right hsd, abs_of_nonneg (sub_nonneg.mpr ht),
      abs_of_nonneg (sub_nonneg.mpr (ht.trans hsd))]
    exact sub_le_sub_right hsd _

def arcPot (h s d : ℝ) := ∫ z, log (max h |d-arc s z|) ∂ringLaw 0 1

theorem cont_arcKernel (hh : 0 < h) (s : ℝ) :
    Continuous (fun p : ℝ × ℂ => log (max h |p.1-arc s p.2|)) :=
  (continuous_const.max (continuous_fst.sub ((continuous_arc s).comp continuous_snd)).abs).log
    fun _ => (lt_of_lt_of_le hh (le_max_left _ _)).ne'

theorem cont_arcPot (hh : 0 < h) (s : ℝ) : Continuous (arcPot h s) := by
  obtain ⟨R,hR⟩ := ringLaw_bounded 0 1
  have hc := continuous_parametric_integral_of_continuous (μ := ringLaw 0 1)
    (f := fun d z => log (max h |d-arc s z|)) (cont_arcKernel hh s)
    (isCompact_closedBall (0 : ℂ) R)
  rw [Measure.restrict_eq_self_of_ae_mem (ae_closedBall hR)] at hc
  exact hc

theorem arcPot_ge (hh : 0 < h) (hs : 0 < s) (hd : 0 ≤ d) : log (s/4) ≤ arcPot h s d := by
  obtain ⟨a,ha,he⟩ := arc_log_lower hs hd h
  have ha1 := ringLaw_log_integrable 0 1 a
  have ha2 := ringLaw_log_integrable 0 1 (conj a)
  have hc : Continuous (fun z => log (max h |d-arc s z|)) :=
    (cont_arcKernel hh s).comp (continuous_const.prodMk continuous_id)
  have hp := integral_mono_ae ((integrable_const (log (s/4))).add (ha1.add ha2))
    (int_cont (ringLaw_bounded 0 1) hc) he
  rw [integral_add' (integrable_const (log (s/4))) (ha1.add ha2), integral_add' ha1 ha2,
    ringLaw_log 0 zero_lt_one a, ringLaw_log 0 zero_lt_one (conj a)] at hp
  simpa [arcPot, cut, Complex.norm_conj, ha] using hp

variable {K : Set ℂ} {μ : Measure ℂ} {M : ℝ}

theorem arc_le_of_pot_le [IsProbabilityMeasure μ] (hk : ∀ᵐ z ∂μ, z ∈ K)
    (hu : ∀ z ∈ K, pot h μ z ≤ M) (hK : IsCompact K) (hh : 0 < h)
    (x : ℂ) (hs : 0 < s) (hc : ∀ r ∈ Icc 0 s, ∃ y ∈ K, ‖x-y‖ = r) :
    (∫ w, arcPot h s ‖x-w‖ ∂μ) ≤ M := by
  have hb := bounded_of_law hK hk
  have hr := ringLaw_bounded 0 1
  have hp : Continuous (fun p : ℂ × ℂ => log (max h |‖x-p.1‖-arc s p.2|)) :=
    (cont_arcKernel hh s).comp ((continuous_const.sub continuous_fst).norm.prodMk continuous_snd)
  have hi := int_cont_prod hb hr hp
  unfold arcPot
  rw [integral_integral_swap (f := fun w z : ℂ => log (max h |‖x-w‖-arc s z|)) hi]
  have hl := hi.integral_prod_right
  apply le_trans (integral_mono_ae hl (integrable_const M) ?_)
  · simp
  filter_upwards [ringLaw_one] with z hz
  obtain ⟨y,hy,hxy⟩ := hc _ (arc_mem hs hz)
  refine le_trans ?_ (hu y hy)
  have hq : Continuous (fun w : ℂ => log (max h |‖x-w‖-arc s z|)) :=
    hp.comp (continuous_id.prodMk continuous_const)
  apply integral_mono (int_cont hb hq) (int_cut hb hh y)
  intro w
  change log (max h |‖x-w‖-arc s z|) ≤ cut h (y-w)
  rw [← hxy]
  have hm : |‖x-w‖-‖x-y‖| ≤ ‖y-w‖ := by
    simpa only [sub_sub_sub_cancel_left] using abs_norm_sub_norm_le (x-w) (x-y)
  exact log_le_log (lt_of_lt_of_le hh (le_max_left _ _)) (max_le_max le_rfl hm)

theorem CutEq.arc_le (c : CutEq K μ M h) (hK : IsCompact K) (hh : 0 < h)
    (x : ℂ) (hs : 0 < s) (hc : ∀ r ∈ Icc 0 s, ∃ y ∈ K, ‖x-y‖ = r) :
    (∫ w, arcPot h s ‖x-w‖ ∂μ) ≤ M := by
  let := c.prob
  exact arc_le_of_pot_le c.onK c.up hK hh x hs hc

end ECover
end

end

section

/- Capacity under a real-valued contraction and under separation of two components. -/

open MeasureTheory Set Filter Topology Metric Real
noncomputable section
namespace ECover

variable {K L : Set ℂ} {μ ν : Measure ℂ} {U V : ℂ → ℝ} {M N s : ℝ}

theorem Cert.le_diam (c : Cert K μ U M) (hk : IsCompact K) (ht : K.Nontrivial) :
    cap K ≤ diam K := by
  let := c.prob
  have hd := diam_pos ht hk.isBounded
  obtain ⟨x,hx⟩ := ht.nonempty
  have hp := c.toRegular.le_pot hd x
  rw [c.eq _ hx] at hp
  have he : pot (diam K) μ x = log (diam K) := by
    apply integral_eq_const
    filter_upwards [c.onK] with z hz
    have h := dist_le_diam_of_mem hk.isBounded hx hz
    rw [dist_eq_norm] at h
    rw [cut,max_eq_left h]
  rw [c.cap_eq]
  exact (exp_le_exp.mpr (hp.trans_eq he)).trans_eq (exp_log hd)

theorem Cert.contraction (c : Cert K μ U M) (hs : 0 < s)
    {f : ℂ → ℝ} (hf : Continuous f) (hp : ∀ w ∈ K, 0 ≤ f w)
    (hc : ∀ y ∈ K, ∀ w ∈ K, |f w - f y| ≤ ‖y-w‖)
    (hi : Icc 0 s ⊆ f '' K) : s ≤ 4 * cap K := by
  let := c.prob
  suffices hl : log (s/4) ≤ M by
    have hle := Real.exp_le_exp.mpr hl
    rw [Real.exp_log (by positivity)] at hle
    rw [c.cap_eq]
    linarith
  by_contra! hbad
  let ε := (log (s/4)-M)/2
  have he : 0 < ε := by unfold ε; linarith
  obtain ⟨h,hh,hu⟩ := ((eventually_mem_nhdsWithin (a := (0:ℝ)) (s:=Ioi 0)).and
    (Metric.tendstoUniformly_iff.mp c.lim ε he)).exists
  change 0 < h at hh
  have hir : Integrable (fun w => arcPot h s (f w)) μ :=
    int_cont c.bounded ((cont_arcPot hh s).comp hf)
  have hl : log (s/4) ≤ ∫ w, arcPot h s (f w) ∂μ := by
    have hle := integral_mono_ae (integrable_const (log (s/4))) hir
      (c.onK.mono fun w hw => arcPot_ge hh hs (hp w hw))
    simpa using hle
  have hb := ringLaw_bounded 0 1
  have hco : Continuous (fun p : ℂ × ℂ => log (max h |f p.1-arc s p.2|)) :=
    (cont_arcKernel hh s).comp ((hf.comp continuous_fst).prodMk continuous_snd)
  have hprod := int_cont_prod c.bounded hb hco
  unfold arcPot at hl
  rw [integral_integral_swap (f := fun w z : ℂ => log (max h |f w-arc s z|)) hprod] at hl
  have hlo := hprod.integral_prod_right
  have hl' : log (s/4) ≤ M+ε := by
    refine hl.trans (le_trans (integral_mono_ae hlo (integrable_const (M+ε)) ?_) ?_)
    swap
    · simp
    filter_upwards [ringLaw_one] with z hz
    obtain ⟨y,hy,hyz⟩ := hi (arc_mem hs hz)
    have htest : pot h μ y ≤ M+ε := by
      have ht := hu y
      rw [Real.dist_eq,c.eq _ hy] at ht
      linarith [(abs_lt.mp ht).1, (abs_lt.mp ht).2]
    refine le_trans ?_ htest
    have hq : Continuous (fun w : ℂ => log (max h |f w-arc s z|)) :=
      hco.comp (continuous_id.prodMk continuous_const)
    apply integral_mono_ae (int_cont c.bounded hq) (int_cut c.bounded hh y)
    filter_upwards [c.onK] with w hw
    change log (max h |f w-arc s z|) ≤ cut h (y-w)
    rw [← hyz]
    exact log_le_log (lt_of_lt_of_le hh (le_max_left _ _))
      (max_le_max le_rfl (hc y hy w hw))
  unfold ε at hl'
  linarith

theorem piece_dist_bound (ex : Existence) (h : Piece K) {x y : ℂ} (hx : x ∈ K) (hy : y ∈ K) :
    ‖x-y‖ ≤ 4 * cap K := by
  obtain ⟨μ,U,c⟩ := h.family.cert ex
  rcases lt_or_ge 0 ‖x-y‖ with hd|hd
  · apply c.contraction hd (f:=fun z => ‖x-z‖) (by fun_prop) (fun _ _ => norm_nonneg _)
    · intro z _ w _
      simpa only [sub_sub_sub_cancel_left] using abs_norm_sub_norm_le (x-w) (x-z)
    · exact fun _ hr => intermediate_norm h.2.1 hx hy hr.1 hr.2
  · exact hd.trans (mul_pos (by norm_num) (cap_pos K)).le

end ECover
end

end

section

/- Uniform bounds for families in the minimization argument. -/
open MeasureTheory Set Filter Topology Metric Real
noncomputable section
namespace ECover

variable {K L F : Set ℂ} {μ ν ω : Measure ℂ} {U V W : ℂ → ℝ} {M N R : ℝ}

theorem Regular.ge_away (h : Regular μ U) (x : ℂ) (hr : ∀ᵐ w ∂μ, exp R ≤ ‖x-w‖) :
    R ≤ U x := by
  let := h.prob
  apply ge_of_tendsto (h.lim.tendsto_at x)
  filter_upwards [self_mem_nhdsWithin] with r hr'
  have he : ∀ᵐ w ∂μ, R ≤ cut r (x-w) := by
    filter_upwards [hr] with w hw
    simpa only [cut, log_exp] using log_le_log (exp_pos R)
      (hw.trans (le_max_right r _))
  have ht := integral_mono_ae (integrable_const R) (int_cut h.bounded hr' x) he
  simpa [pot] using ht

theorem Cert.average (c : Cert K μ U M) (d : Cert F ω W N)
    (hs : K ⊆ F) : (∫ z, U z ∂ω) = N := by
  let := c.prob
  rw [c.toRegular.mutual d.toRegular]
  exact integral_eq_const (c.onK.mono fun z hz => d.eq z (hs hz))

theorem Cert.center_lower (c : Cert K μ U M) (hk : IsCompact K) (hz : (0 : ℂ) ∈ K) :
    (cen μ).re ≤ diam K := by
  let := c.prob
  have hl : ∀ᵐ z ∂μ, ‖z‖ ≤ diam K := by
    filter_upwards [c.onK] with z h
    simpa using dist_le_diam_of_mem hk.isBounded h hz
  exact (Complex.re_le_norm _).trans (by simpa [cen] using
    (norm_integral_le_of_norm_le_const (f := fun z : ℂ => z) hl))

theorem diam_bound (ex : Existence) (h : Piece K) : diam K ≤ 4 * cap K := by
  apply diam_le_of_forall_dist_le_of_nonempty h.2.1.nonempty
  intro x hx y hy
  rw [dist_eq_norm]
  exact piece_dist_bound ex h hx hy

theorem no_far_parts (c : Cert K μ U M) (d : Cert L ν V N)
    {Q C D : ℝ} (e : Cert F ω W Q) (hs : K ⊆ F) (ht : L ⊆ F)
    (hc : Q ≤ C) (hm : D ≤ M) (hn : D ≤ N) :
    ∃ x ∈ K, ∃ y ∈ L, dist x y ≤ 2 * exp (2*C+1-D) := by
  let := e.prob
  by_contra! hfar
  let R := 2*C+1-D
  have lower (z : ℂ) : 2*C+1 ≤ U z + V z := by
    by_cases h : ∀ x ∈ K, exp R ≤ ‖z-x‖
    · have hu := c.toRegular.ge_away z (c.onK.mono h)
      unfold R at hu
      linarith [d.low z]
    · push Not at h
      obtain ⟨x,hx,hxz⟩ := h
      have hzy : ∀ y ∈ L, exp R ≤ ‖z-y‖ := by
        intro y hy
        have hf : 2 * exp R < dist x y := hfar x hx y hy
        have ht := dist_triangle x z y
        rw [dist_comm x z,dist_eq_norm z x,dist_eq_norm z y] at ht
        linarith
      have hv := d.toRegular.ge_away z (d.onK.mono hzy)
      unfold R at hv
      linarith [c.low z]
  have hi := c.toRegular.integrable e.toRegular
  have hj := d.toRegular.integrable e.toRegular
  have h := integral_mono (integrable_const (2*C+1)) (hi.add hj) lower
  rw [integral_add' hi hj,c.average e hs,d.average e ht] at h
  have h' : 2*C+1 ≤ Q+Q := by simpa using h
  linarith

def extent (C D : ℝ) := 8 * exp C + 2 * exp (2*C+1-D)

theorem parts_bounded (ex : Existence) {C D : ℝ} (e : Cert F ω W (level F))
    (hk : Piece K) (hl : Piece L) (hs : K ⊆ F) (ht : L ⊆ F)
    (hc : level F ≤ C) (hm : D ≤ level K) (hn : D ≤ level L)
    {z w : ℂ} (hz : z ∈ K) (hw : w ∈ L) :
    dist z w ≤ extent C D := by
  obtain ⟨μ,U,c⟩ := hk.family.cert ex
  obtain ⟨ν,V,d⟩ := hl.family.cert ex
  obtain ⟨x,hx,y,hy,hxy⟩ := no_far_parts c d e hs ht hc hm hn
  have h₁ := piece_dist_bound ex hk hz hx
  have h₂ := piece_dist_bound ex hl hy hw
  rw [← dist_eq_norm] at h₁ h₂
  have hc₁ : cap K ≤ exp C := exp_le_exp.mpr ((level_le c e hs).trans hc)
  have hc₂ : cap L ≤ exp C := exp_le_exp.mpr ((level_le d e ht).trans hc)
  unfold extent
  linarith [dist_triangle z x y, dist_triangle z y w]

end ECover
end

end

section

/- Hausdorff limits of finite families of compact nontrivial continua. -/
open MeasureTheory Set Filter Topology TopologicalSpace Metric Real
noncomputable section
namespace ECover

abbrev Tile := TopologicalSpace.NonemptyCompacts ℂ

variable {K : Tile} {A : ℕ → Tile}

theorem connected_limit (ht : Tendsto A atTop (𝓝 K))
    (ha : ∀ n, IsConnected (A n : Set ℂ)) : IsConnected (K : Set ℂ) := by
  refine ⟨K.nonempty,(isPreconnected_iff_subset_of_fully_disjoint_closed
    K.isCompact.isClosed).mpr ?_⟩
  intro u v hu hv hc hd
  obtain ⟨U,V,hU,hV,huU,hvV,hUV⟩ := normal_separation hu hv hd
  by_contra hn
  rw [not_or] at hn
  obtain ⟨x,hx,hxu⟩ := not_subset.mp hn.1
  obtain ⟨y,hy,hyv⟩ := not_subset.mp hn.2
  have hs : (K : Set ℂ) ⊆ U ∪ V := hc.trans (union_subset_union huU hvV)
  have h1 : ((K : Set ℂ) ∩ U).Nonempty := ⟨y,hy,huU ((hc hy).resolve_right hyv)⟩
  have h2 : ((K : Set ℂ) ∩ V).Nonempty := ⟨x,hx,hvV ((hc hx).resolve_left hxu)⟩
  have h3 : ∀ᶠ n in atTop, (A n : Set ℂ) ⊆ U ∪ V :=
    ht (TopologicalSpace.NonemptyCompacts.isOpen_subsets_of_isOpen
      (hU.union hV) |>.mem_nhds (x:=K) hs)
  have h4 : ∀ᶠ n in atTop, ((A n : Set ℂ) ∩ U).Nonempty :=
    ht (TopologicalSpace.NonemptyCompacts.isOpen_inter_nonempty_of_isOpen
      hU |>.mem_nhds (x:=K) h1)
  have h5 : ∀ᶠ n in atTop, ((A n : Set ℂ) ∩ V).Nonempty :=
    ht (TopologicalSpace.NonemptyCompacts.isOpen_inter_nonempty_of_isOpen
      hV |>.mem_nhds (x:=K) h2)
  obtain ⟨n,hn1,hn2,hn3⟩ := (h3.and (h4.and h5)).exists
  obtain ⟨z,_,hz,hz'⟩ := (ha n).isPreconnected U V hU hV hn1 hn2 hn3
  exact disjoint_left.mp hUV hz hz'

theorem diam_limit (ht : Tendsto A atTop (𝓝 K)) {a : ℝ} (ha : 0 < a)
    (hd : ∀ n, a ≤ diam (A n : Set ℂ)) :
    a/2 ≤ diam (K : Set ℂ) := by
  have hp : Tendsto (fun n => A n ×ˢ A n) atTop (𝓝 (K ×ˢ K)) :=
    TopologicalSpace.NonemptyCompacts.continuous_prod.continuousAt.tendsto.comp
      (ht.prodMk_nhds ht)
  let F := {p : ℂ × ℂ | a / 2 ≤ dist p.1 p.2}
  have hf : IsClosed F := isClosed_le continuous_const (continuous_fst.dist continuous_snd)
  have hh : ∀ᶠ n in atTop, (((A n ×ˢ A n : TopologicalSpace.NonemptyCompacts
      (ℂ × ℂ)) : Set (ℂ × ℂ)) ∩ F).Nonempty := by
    apply Eventually.of_forall
    intro n
    by_contra h
    have hle : diam (A n : Set ℂ) ≤ a/2 := by
      apply diam_le_of_forall_dist_le (half_pos ha).le
      intro x hx y hy
      exact le_of_not_ge fun hxy => h ⟨(x,y),⟨hx,hy⟩,hxy⟩
    linarith [hd n]
  obtain ⟨⟨x,y⟩,⟨hx,hy⟩,hxy⟩ :=
    (TopologicalSpace.NonemptyCompacts.isClosed_inter_nonempty_of_isClosed hf).mem_of_tendsto hp hh
  exact (show a/2 ≤ dist x y from hxy).trans (dist_le_diam_of_mem K.isCompact.isBounded hx hy)

def tilesUnion {ι : Type} [Finite ι] [Nonempty ι] (S : ι → Tile) : Tile :=
  ⟨⟨⋃ i, (S i : Set ℂ),isCompact_iUnion fun i => (S i).isCompact⟩,
   (S (Classical.arbitrary ι)).nonempty.mono (subset_iUnion _ _)⟩

theorem union_limit {ι : Type} [Finite ι] [Nonempty ι] {B : ℕ → ι → Tile} {L : ι → Tile}
    (ht : ∀ i, Tendsto (fun n => B n i) atTop (𝓝 (L i))) :
    Tendsto (fun n => tilesUnion (B n)) atTop (𝓝 (tilesUnion L)) := by
  apply EMetric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨δ,hδ,hde⟩ := exists_between he
  have hc : ∀ᶠ n in atTop, ∀ i, edist (B n i) (L i) < δ :=
    eventually_all.mpr fun i => EMetric.tendsto_nhds.mp (ht i) δ hδ
  filter_upwards [hc] with n hn
  exact lt_of_le_of_lt (le_trans (hausdorffEDist_iUnion_le
    (s:=fun i => (B n i : Set ℂ)) (t:=fun i => (L i : Set ℂ)))
    (iSup_le fun i => (hn i).le)) hde

end ECover
end

end

section

/- Constraints on competitors, with a fixed point and one coordinate of the centroid. -/
open MeasureTheory Set Filter Topology TopologicalSpace Metric Real
noncomputable section
namespace ECover

def Stability : Prop :=
  ∀ (S : ℕ → Set ℂ) (K : Set ℂ) (μ : ℕ → Measure ℂ) (U : ℕ → ℂ → ℝ) (M : ℕ → ℝ)
    (ν : Measure ℂ) (V : ℂ → ℝ) (N a R : ℝ),
    (∀ n, IsCompact (S n)) → (∀ n, (S n).Nonempty) → IsCompact K → K.Nonempty →
    0 < a → (∀ n, Thick (S n) a) → Thick K a →
    (∀ n, S n ⊆ closedBall 0 R) → K ⊆ closedBall 0 R →
    Tendsto (fun n => hausdorffDist (S n) K) atTop (𝓝 0) →
    (∀ n, Cert (S n) (μ n) (U n) (M n)) → Cert K ν V N →
    Tendsto M atTop (𝓝 N) ∧ Tendsto (fun n => cen (μ n)) atTop (𝓝 (cen ν))

variable {ι : Type}

structure Feasible (A : ι → Set ℂ) (d : ℝ) (B : ι → Set ℂ) : Prop where
  pieces : ∀ i, Piece (B i)
  zero : (0 : ℂ) ∈ ⋃ i, B i
  upper : level (⋃ i, B i) ≤ level (⋃ i, A i)
  lower : ∀ S, Proper S → level (Block A S) ≤ level (Block B S)
  center : ∃ μ U, Cert (⋃ i, B i) μ U (level (⋃ i, B i)) ∧ d ≤ (cen μ).re

theorem block_single (A : ι → Set ℂ) (i : ι) : Block A {i} = A i := by
  ext z
  simp [Block]

theorem block_full (A : ι → Set ℂ) : Block A univ = ⋃ i, A i := by
  ext z
  simp [Block]

theorem union_single_of_subsingleton [Subsingleton ι] (A : ι → Set ℂ) (i : ι) :
    (⋃ j, A j) = A i := by
  exact Subset.antisymm (iUnion_subset fun j => (Subsingleton.elim j i) ▸ subset_rfl)
    (subset_iUnion A i)

variable {A B : ι → Set ℂ} {d D : ℝ}

theorem feasible_lower [Finite ι] [Nonempty ι] (ex : Existence) (hd : 0 < d) (A : ι → Set ℂ) :
    ∃ D : ℝ, ∀ B, Feasible A d B → ∀ i, D ≤ level (B i) := by
  obtain ⟨i₀,hi⟩ := Finite.exists_min fun i => level (A i)
  refine ⟨min (level (A i₀)) (log (d/4)),?_⟩
  intro B h i
  rcases subsingleton_or_nontrivial ι with hsub|hnt
  · obtain ⟨μ,U,c,hr⟩ := h.center
    have hle := c.center_lower (family_union h.pieces).compact h.zero
    rw [union_single_of_subsingleton B i] at hle
    have h' := diam_bound ex (h.pieces i)
    refine (min_le_right _ _).trans ((log_le_iff_le_exp (by positivity : 0 < d/4)).mpr ?_)
    change d/4 ≤ cap (B i)
    linarith
  · obtain ⟨j,hj⟩ := exists_ne i
    have hs := h.lower {i} ⟨singleton_nonempty _, j, hj⟩
    rw [block_single,block_single] at hs
    exact (min_le_left _ _).trans ((hi i).trans hs)

theorem feasible_ball (ex : Existence) (h : Feasible A d B)
    (hd : ∀ i, D ≤ level (B i)) :
    ∀ i, B i ⊆ closedBall 0 (extent (level (⋃ i, A i)) D) := by
  intro i z hz
  obtain ⟨j,hj⟩ := mem_iUnion.mp h.zero
  obtain ⟨μ,U,c,_⟩ := h.center
  exact parts_bounded ex c (h.pieces i) (h.pieces j) (subset_iUnion B i)
    (subset_iUnion B j) h.upper (hd i) (hd j) hz hj

theorem feasible_diam (ex : Existence) (h : Feasible A d B)
    (hd : ∀ i, D ≤ level (B i)) : ∀ i, exp D ≤ diam (B i) := by
  intro i
  obtain ⟨μ,U,c⟩ := (h.pieces i).family.cert ex
  exact (exp_le_exp.mpr (hd i)).trans (c.le_diam (h.pieces i).1 (h.pieces i).2.2)

theorem piece_of_tile {a : ℝ} (ha : 0 < a) (K : Tile) (h : IsConnected (K : Set ℂ))
    (hd : a ≤ diam (K : Set ℂ)) : Piece (K : Set ℂ) := by
  refine ⟨K.isCompact,h,?_⟩
  by_contra hn
  have hz := Set.not_nontrivial_iff.mp hn
  have hh : diam (K : Set ℂ) ≤ 0 :=
    diam_le_of_forall_dist_le le_rfl fun _ hx _ hy => by rw [hz hx hy,dist_self]
  exact ha.not_ge (hd.trans hh)

theorem thick_union {a : ℝ} (ha : 0 < a)
    (h : ∀ i, Piece (A i)) (hd : ∀ i, a ≤ diam (A i)) :
    Thick (⋃ i, A i) (a/3) := by
  intro x hx r hr
  obtain ⟨i,hi⟩ := mem_iUnion.mp hx
  obtain ⟨y,hy,he⟩ := thick_of_diam (h i).2.1 ha (hd i) x hi r hr
  exact ⟨y, mem_iUnion.mpr ⟨i,hy⟩,he⟩

end ECover
end

end

section

/- Continuity on subfamilies and limits of competitors. -/

open MeasureTheory Set Filter Topology TopologicalSpace Metric Real
noncomputable section
namespace ECover

variable {ι : Type} [Finite ι] [Nonempty ι]
  {A : ℕ → ι → Tile} {B : ι → Tile} {a R : ℝ}

def unpack (B : ι → Tile) (i : ι) : Set ℂ := B i

theorem union_stability (st : Stability)
    (ht : ∀ i, Tendsto (fun n => A n i) atTop (𝓝 (B i)))
    (ha : 0 < a) (hs : ∀ n i, Piece (unpack (A n) i)) (hb : ∀ i, Piece (unpack B i))
    (hd : ∀ n i, a ≤ diam (unpack (A n) i)) (he : ∀ i, a ≤ diam (unpack B i))
    (hr : ∀ n i, unpack (A n) i ⊆ closedBall 0 R)
    (hr' : ∀ i, unpack B i ⊆ closedBall 0 R)
    {μ : ℕ → Measure ℂ} {U : ℕ → ℂ → ℝ} {ν : Measure ℂ} {V : ℂ → ℝ}
    (hm : ∀ n, Cert (⋃ i, unpack (A n) i) (μ n) (U n) (level (⋃ i, unpack (A n) i)))
    (hv : Cert (⋃ i, unpack B i) ν V (level (⋃ i, unpack B i))) :
    Tendsto (fun n => level (⋃ i, unpack (A n) i)) atTop (𝓝 (level (⋃ i, unpack B i))) ∧
    Tendsto (fun n => cen (μ n)) atTop (𝓝 (cen ν)) := by
  have hf := family_union hb
  have hg (n : ℕ) := family_union (hs n)
  exact st _ _ _ _ _ _ _ _ (a/3) R
    (fun n => (hg n).compact) (fun n => (hg n).nonempty) hf.compact hf.nonempty
    (by positivity) (fun n => thick_union ha (hs n) (hd n)) (thick_union ha hb he)
    (fun n => iUnion_subset (hr n)) (iUnion_subset hr')
    (tendsto_iff_dist_tendsto_zero.mp (union_limit ht)) hm hv

theorem union_level_limit (ex : Existence) (st : Stability)
    (ht : ∀ i, Tendsto (fun n => A n i) atTop (𝓝 (B i)))
    (ha : 0 < a) (hs : ∀ n i, Piece (unpack (A n) i)) (hb : ∀ i, Piece (unpack B i))
    (hd : ∀ n i, a ≤ diam (unpack (A n) i)) (he : ∀ i, a ≤ diam (unpack B i))
    (hr : ∀ n i, unpack (A n) i ⊆ closedBall 0 R)
    (hr' : ∀ i, unpack B i ⊆ closedBall 0 R) :
    Tendsto (fun n => level (⋃ i, unpack (A n) i)) atTop (𝓝 (level (⋃ i, unpack B i))) := by
  choose μ U hm using fun n => (family_union (hs n)).cert ex
  obtain ⟨ν,V,hv⟩ := (family_union hb).cert ex
  exact (union_stability st ht ha hs hb hd he hr hr' hm hv).1

theorem feasible_limit (ex : Existence) (st : Stability)
    {C : ι → Set ℂ} {d : ℝ}
    (ht : Tendsto A atTop (𝓝 B))
    (ha : 0 < a) (h : ∀ n, Feasible C d (unpack (A n)))
    (hd : ∀ n i, a ≤ diam (unpack (A n) i))
    (hr : ∀ n i, unpack (A n) i ⊆ closedBall 0 R)
    (hr' : ∀ i, unpack B i ⊆ closedBall 0 R) :
    Feasible C d (unpack B) ∧
      Tendsto (fun n => level (⋃ i, unpack (A n) i)) atTop (𝓝 (level (⋃ i, unpack B i))) := by
  have ht' := tendsto_pi_nhds.mp ht
  have he (i : ι) : a/2 ≤ diam (unpack B i) := diam_limit (ht' i) ha fun n => hd n i
  have hb (i : ι) : Piece (unpack B i) :=
    piece_of_tile (half_pos ha) (B i) (connected_limit (ht' i)
      (fun n => ((h n).pieces i).2.1)) (he i)
  have hd' (n : ℕ) (i : ι) : a/2 ≤ diam (unpack (A n) i) :=
    (half_le_self ha.le).trans (hd n i)
  choose μ U hμ hc using fun n => (h n).center
  obtain ⟨ν,V,hν⟩ := (family_union hb).cert ex
  obtain ⟨hlev,hcen⟩ := union_stability st ht' (half_pos ha)
    (fun n => (h n).pieces) hb hd' he hr hr' hμ hν
  refine ⟨⟨hb, ?_, le_of_tendsto hlev (Eventually.of_forall fun n => (h n).upper),
    ?_, ν, V, hν, ?_⟩,hlev⟩
  · have hh : ∀ᶠ n in atTop, ((tilesUnion (A n) : Set ℂ) ∩ {0}).Nonempty :=
      Eventually.of_forall fun n => ⟨0,(h n).zero,rfl⟩
    obtain ⟨x,hx,hx'⟩ := (TopologicalSpace.NonemptyCompacts.isClosed_inter_nonempty_of_isClosed
      (isClosed_singleton (x := (0:ℂ)))).mem_of_tendsto (union_limit ht') hh
    exact (show x = 0 from hx') ▸ (show x ∈ ⋃ i, unpack B i from hx)
  · intro S hS
    let : Nonempty S := hS.1.to_subtype
    have hlevS := union_level_limit (A:=fun n (i:S) => A n i) (B:=fun i:S => B i)
      ex st (fun i => ht' i) (half_pos ha) (fun n i => (h n).pieces i)
      (fun i => hb i) (fun n i => hd' n i) (fun i => he i)
      (fun n i => hr n i) (fun i => hr' i)
    exact ge_of_tendsto hlevS (Eventually.of_forall fun n => (h n).lower S hS)
  · exact ge_of_tendsto (Complex.continuous_re.continuousAt.tendsto.comp hcen)
      (Eventually.of_forall hc)

end ECover
end

end

section

/- Existence of a capacity minimizer without smoothness assumptions. -/
open MeasureTheory Set Filter Topology TopologicalSpace Metric Real
noncomputable section

namespace ECover

variable {ι : Type} [Finite ι] [Nonempty ι]

theorem attain (ex : Existence) (st : Stability) {C : ι → Set ℂ} {d : ℝ}
    (hd : 0 < d) (hc : Feasible C d C) :
    ∃ B, Feasible C d B ∧
      ∀ B', Feasible C d B' → level (⋃ i, B i) ≤ level (⋃ i, B' i) := by
  obtain ⟨D,hD⟩ := feasible_lower ex hd C
  let S := {x : ℝ | ∃ B, Feasible C d B ∧ level (⋃ i, B i) = x}
  have hs : S.Nonempty := ⟨_,C,hc,rfl⟩
  have hl : BddBelow S := by
    refine ⟨D,?_⟩
    rintro x ⟨B,hB,rfl⟩
    let i := Classical.arbitrary ι
    obtain ⟨μ,U,c⟩ := (hB.pieces i).family.cert ex
    obtain ⟨ν,V,c',_⟩ := hB.center
    exact (hD B hB i).trans (level_le c c' (subset_iUnion B i))
  obtain ⟨u,_,hu,hsu⟩ := exists_seq_tendsto_sInf hs hl
  choose A ha heq using hsu
  let R := extent (level (⋃ i, C i)) D
  let B : ℕ → ι → Tile := fun n i =>
    ⟨⟨A n i,((ha n).pieces i).1⟩,((ha n).pieces i).2.1.nonempty⟩
  let W := {K : Tile | (K : Set ℂ) ⊆ closedBall 0 R}
  have hw : IsCompact W :=
    TopologicalSpace.NonemptyCompacts.isCompact_subsets_of_isCompact (isCompact_closedBall _ _)
  have hb : ∀ n i, B n i ∈ W := fun n => feasible_ball ex (ha n) (hD _ (ha n))
  obtain ⟨F,hF,φ,hφ,ht⟩ := (isCompact_univ_pi (s:=fun _ : ι => W)
    (fun _ => hw)).tendsto_subseq (x:=B) (fun n i _ => hb n i)
  obtain ⟨hj,hv⟩ := feasible_limit (C:=C) (R:=R) ex st ht (exp_pos D)
    (fun n => ha (φ n)) (fun n => feasible_diam ex (ha (φ n)) (hD _ (ha (φ n))))
    (fun n => hb (φ n)) (fun i => hF i (mem_univ i))
  have hmin : level (⋃ i, unpack F i) = sInf S := by
    apply tendsto_nhds_unique hv
    exact (hu.comp hφ.tendsto_atTop).congr' (Eventually.of_forall fun n => (heq (φ n)).symm)
  refine ⟨unpack F,hj,?_⟩
  intro B' hB'
  rw [hmin]
  exact csInf_le hl ⟨B',hB',rfl⟩

end ECover
end

end

section

/- The truncated potential has a global minimum within twice the cutoff of the support. -/
open MeasureTheory Set Filter Topology Real
open scoped ENNReal
noncomputable section

namespace ECover

variable {μ : Measure ℂ} {f g : ℂ → ℝ} {z : ℂ} {h : ℝ}

theorem ringLaw_eqOn (hf : Continuous f) (hg : Continuous g)
    (he : f =ᵐ[ringLaw z h] g) : EqOn f g (Metric.sphere z |h|) := by
  have he' : ∀ᵐ x ∂Measure.map (circleMap z h) (volume.restrict (Ioc 0 (2*π))), f x = g x :=
    (Measure.ae_ennreal_smul_measure_iff (ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top)).mp he
  have hm : (f ∘ circleMap z h) =ᵐ[volume.restrict (Ioc 0 (2*π))] (g ∘ circleMap z h) :=
    ae_of_ae_map (measurable_circleMap z h).aemeasurable he'
  have heq := Measure.eqOn_Ioc_of_ae_eq volume hm
    (hf.comp (continuous_circleMap _ _)).continuousOn
    (hg.comp (continuous_circleMap _ _)).continuousOn
  rw [← image_circleMap_Ioc]
  rintro _ ⟨θ,hθ,rfl⟩
  exact heq hθ

theorem sphere_eq_min (hf : Continuous f) (hz : ∀ w, f z ≤ f w)
    (he : (∫ w, f w ∂ringLaw z h) = f z) :
    ∀ w ∈ Metric.sphere z |h|, f z = f w := by
  have hae : (fun _ : ℂ => f z) =ᵐ[ringLaw z h] f := by
    apply (integral_eq_iff_of_ae_le (integrable_const _)
      (int_cont (ringLaw_bounded z h) hf) (Eventually.of_forall hz)).mp
    simp [he]
  exact fun _ hw => ringLaw_eqOn continuous_const hf hae hw

theorem pot_ringLaw_far (hh : 0 < h) {w : ℂ} (hw : 2*h ≤ ‖z-w‖) :
    pot h (ringLaw z h) w = cut h (z-w) := by
  rw [← ringLaw_log z hh w]
  apply integral_congr_ae
  filter_upwards [ringLaw_sphere z h] with x hx
  have hxz : ‖z-x‖ = h := by
    rw [norm_sub_rev, mem_sphere_iff_norm.mp hx, abs_of_pos hh]
  have hdist : h ≤ ‖x-w‖ := by
    linarith [norm_sub_le_norm_sub_add_norm_sub z x w]
  rw [cut_symm h w x, cut, max_eq_right hdist]

theorem pot_mean_far [IsFiniteMeasure μ] (hb : ∃ R : ℝ, ∀ᵐ w ∂μ, ‖w‖ ≤ R)
    (hh : 0 < h) (hd : ∀ᵐ w ∂μ, 2*h ≤ ‖z-w‖) :
    (∫ x, pot h μ x ∂ringLaw z h) = pot h μ z := by
  rw [pot_swap hb (ringLaw_bounded z h) hh]
  exact integral_congr_ae (hd.mono fun _ hw => pot_ringLaw_far hh hw)

theorem compact_pot_sublevel [IsProbabilityMeasure μ]
    (hb : ∃ R : ℝ, ∀ᵐ w ∂μ, ‖w‖ ≤ R) (hh : 0 < h) (b : ℝ) :
    IsCompact {x | pot h μ x ≤ b} := by
  obtain ⟨R,hR⟩ := hb
  have hc := continuous_pot (μ := μ) ⟨R,hR⟩ hh
  apply (isCompact_closedBall (0 : ℂ) (R+exp (b+1))).of_isClosed_subset
    (isClosed_le hc continuous_const)
  intro x hx
  rw [Metric.mem_closedBall, dist_zero_right]
  by_contra! hlarge
  have hlow : ∀ᵐ w ∂μ, b+1 ≤ cut h (x-w) := by
    filter_upwards [hR] with w hw
    have hn : exp (b+1) ≤ ‖x-w‖ := by linarith [norm_le_norm_sub_add x w]
    simpa only [cut, log_exp] using
      log_le_log (exp_pos (b+1)) (hn.trans (le_max_right h _))
  have hle := integral_mono_ae (integrable_const (b+1)) (int_cut (μ := μ) ⟨R,hR⟩ hh x) hlow
  have he : b+1 ≤ pot h μ x := by simpa [pot] using hle
  exact (show b+1 > b by linarith).not_ge (he.trans hx)

theorem pot_near_min [IsProbabilityMeasure μ]
    (hb : ∃ R : ℝ, ∀ᵐ w ∂μ, ‖w‖ ≤ R) (hh : 0 < h) :
    ∃ z, (∀ y, pot h μ z ≤ pot h μ y) ∧ ∃ x ∈ μ.support, ‖z-x‖ ≤ 2*h := by
  let f := pot h μ
  have hc : Continuous f := continuous_pot hb hh
  have hne : {y | f y ≤ f 0}.Nonempty := ⟨(0:ℂ),show f 0 ≤ f 0 from le_rfl⟩
  obtain ⟨a,ha,hmin⟩ := (compact_pot_sublevel hb hh (f 0)).exists_isMinOn hne hc.continuousOn
  have hm : ∀ y, f a ≤ f y := by
    intro y
    rcases le_total (f y) (f 0) with hy|hy
    · exact hmin hy
    · exact le_trans ha hy
  have hne' : {y | f y ≤ f a}.Nonempty := ⟨a,show f a ≤ f a from le_rfl⟩
  obtain ⟨z,hz,hmax⟩ := (compact_pot_sublevel hb hh (f a)).exists_isMaxOn hne'
    Complex.continuous_im.continuousOn
  have hmz : ∀ y, f z ≤ f y := fun y => le_trans hz (hm y)
  refine ⟨z,hmz,?_⟩
  by_contra! hfar
  have hd : ∀ᵐ w ∂μ, 2*h ≤ ‖z-w‖ :=
    (show ∀ᵐ w ∂μ, w ∈ μ.support from Measure.support_mem_ae).mono
      fun w hw => (hfar w hw).le
  have he := sphere_eq_min hc hmz (pot_mean_far hb hh hd)
  have hy := he _ (circleMap_mem_sphere' z h (π/2))
  have hv := hmax (show circleMap z h (π/2) ∈ {y | f y ≤ f a} from hy.symm.le.trans hz)
  rw [circleMap_pi_div_two] at hv
  change (z + h * Complex.I).im ≤ z.im at hv
  simp at hv
  linarith

end ECover
end

end

section

/- Filling the minimum set and its connected components. -/
open MeasureTheory Set Filter Topology Metric Real
noncomputable section
namespace ECover

variable {K : Set ℂ} {μ : Measure ℂ} {U : ℂ → ℝ} {M : ℝ}

theorem Regular.isCompact_le (h : Regular μ U) (N : ℝ) : IsCompact {x | U x ≤ N} := by
  obtain ⟨R,hR⟩ := h.bounded
  apply (isCompact_closedBall (0 : ℂ) (R + exp (N+1))).of_isClosed_subset
    (isClosed_le h.cont continuous_const)
  intro z hz
  rw [Metric.mem_closedBall, dist_zero_right]
  by_contra! hbig
  have hs : ∀ᵐ w ∂μ, exp (N+1) ≤ ‖z-w‖ := by
    filter_upwards [hR] with w hw
    linarith [norm_le_norm_sub_add z w]
  exact (show N < N+1 by linarith).not_ge ((h.ge_away z hs).trans hz)

theorem Regular.away (h : Regular μ U) {x : ℂ} {r : ℝ}
    (hr : 0 < r) (hd : ∀ᵐ w ∂μ, r ≤ ‖x-w‖) : U x = pot r μ x := by
  have he : (fun s => pot s μ x) =ᶠ[𝓝[>] (0:ℝ)] fun _ => pot r μ x := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hr)] with s hs
    apply integral_congr_ae
    filter_upwards [hd] with w hw
    simp only [cut,max_eq_right hw, max_eq_right ((le_of_lt hs).trans hw)]
  exact tendsto_nhds_unique ((h.lim.tendsto_at x).congr' he) tendsto_const_nhds

theorem Regular.ring_far (h : Regular μ U) {x : ℂ} {r : ℝ}
    (hr : 0 < r) (hd : ∀ᵐ w ∂μ, r ≤ ‖x-w‖) :
    (∫ z, U z ∂ringLaw x r) = U x := by
  rw [integral_ringLaw h.cont.measurable, h.circle hr]
  exact (h.away hr hd).symm

theorem Regular.min_ball (h : Regular μ U) (hK : IsClosed K)
    (hon : ∀ᵐ w ∂μ, w ∈ K) {x : ℂ} (hx : x ∉ K)
    (hmin : ∀ y, U x ≤ U y) :
    ∃ r > 0, ∀ z ∈ ball x r, U x = U z := by
  obtain ⟨r,hr,hs⟩ := Metric.isOpen_iff.mp hK.isOpen_compl x hx
  refine ⟨r,hr,?_⟩
  intro z hz
  by_cases he : z = x
  · rw [he]
  have ht := dist_pos.mpr he
  have hd : ∀ᵐ w ∂μ, dist z x ≤ ‖x-w‖ := by
    filter_upwards [hon] with w hw
    have hle : r ≤ dist w x := le_of_not_gt fun h' => hs (mem_ball.mpr h') hw
    rw [dist_comm w x,dist_eq_norm] at hle
    exact (mem_ball.mp hz).le.trans hle
  exact sphere_eq_min h.cont hmin (h.ring_far ht hd) z (by rw [abs_of_pos ht]; exact rfl)

def Full (K : Set ℂ) (U : ℂ → ℝ) (M : ℝ) : Prop :=
  ∀ x, U x = M → x ∈ K

theorem Cert.support_frontier (c : Cert K μ U M) (hf : Full K U M) (hk : IsCompact K) :
    _root_.frontier K ⊆ μ.support := by
  let := c.prob
  intro x hx
  have hxk := hk.isClosed.closure_eq ▸ (show x ∈ closure K from hx.1)
  by_contra hn
  obtain ⟨r,hr,hs⟩ := c.toRegular.min_ball Measure.isClosed_support
    Measure.support_mem_ae hn (fun y => (c.eq x hxk).le.trans (c.low y))
  apply hx.2
  apply mem_interior_iff_mem_nhds.mpr
  exact mem_of_superset (ball_mem_nhds x hr) fun z hz => hf z ((hs z hz).symm.trans (c.eq x hxk))

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/239d1aef4f58100cd864b100c7289cb969a4fa30/proofs/Erdos1048.erdos_1048.variants.r_le_one.lean#L17-L22 (via LTS Wiki)
lemma closure_inter_comp {S : Set ℂ} {z : ℂ} (hz : z ∈ S) :
    closure (connectedComponentIn S z) ∩ S ⊆ connectedComponentIn S z := by
  have hpre : IsPreconnected (closure (connectedComponentIn S z) ∩ S) :=
    (isConnected_connectedComponentIn_iff.mpr hz).isPreconnected.subset_closure
      (fun _ h => ⟨subset_closure h, connectedComponentIn_subset S z h⟩) inter_subset_left
  exact hpre.subset_connectedComponentIn ⟨subset_closure (mem_connectedComponentIn hz), hz⟩ inter_subset_right

theorem compact_component (h : IsCompact K) {x : ℂ} (hx : x ∈ K) :
    IsCompact (connectedComponentIn K x) := by
  apply h.of_isClosed_subset _ (connectedComponentIn_subset K x)
  apply isClosed_of_closure_subset
  intro y hy
  exact closure_inter_comp hx ⟨hy,closure_minimal (connectedComponentIn_subset _ _) h.isClosed hy⟩

theorem Cert.filled (c : Cert K μ U M) :
    Cert {z | U z = M} μ U M :=
  { c with
    onK := c.onK.mono fun z hz => c.eq z hz
    eq := fun _ hx => hx }

theorem Cert.filled_compact (c : Cert K μ U M) :
    IsCompact {z | U z = M} :=
  (c.toRegular.isCompact_le M).of_isClosed_subset
    (isClosed_eq c.cont continuous_const) fun _ hz => le_of_eq hz

theorem Cert.attach (c : Cert K μ U M) (hk : IsCompact K) {x : ℂ} (hx : U x = M) :
    ∃ y ∈ K, y ∈ connectedComponentIn {z | U z = M} x := by
  let F := {z | U z = M}
  let C := connectedComponentIn F x
  have hxF : x ∈ F := hx
  have hxC : x ∈ C := mem_connectedComponentIn hxF
  have hc : IsCompact C := compact_component c.filled_compact hxF
  by_contra! hno
  have hop : IsOpen C := by
    apply Metric.isOpen_iff.mpr
    intro y hy
    have hnot : y ∉ K := fun h => hno y h hy
    have he : U y = M := connectedComponentIn_subset F x hy
    obtain ⟨r,hr,hb⟩ := c.toRegular.min_ball hk.isClosed c.onK hnot
      (fun w => he.le.trans (c.low w))
    have hsub : ball y r ⊆ F := fun w hw => (hb w hw).symm.trans he
    refine ⟨r,hr,?_⟩
    have hsame : C = connectedComponentIn F y := connectedComponentIn_eq hy
    rw [hsame]
    exact (convex_ball y r).isPreconnected.subset_connectedComponentIn (mem_ball_self hr) hsub
  have hh : C = univ := IsClopen.eq_univ ⟨hc.isClosed,hop⟩ ⟨x,hxC⟩
  let := c.prob
  obtain ⟨y,hy⟩ := c.onK.exists
  exact hno y hy (show y ∈ C by rw [hh]; exact mem_univ _)

end ECover
end

end

section

/- Reindexing through the full components of a minimizer. -/
open MeasureTheory Set Filter Topology Metric Real
noncomputable section
namespace ECover

variable {ι β : Type} {A : ι → Set ℂ} {B : β → Set ℂ} {r s : ℝ}

theorem split_mono {B : ι → Set ℂ} (hs : Split B cap r)
    (hh : ∀ S, Proper S → cap (Block A S) ≤ cap (Block B S)) (hrs : r ≤ s) :
    Split A cap s := by
  obtain ⟨γ,fg,J,hJ,he,hb⟩ := hs
  exact ⟨γ,fg,J,hJ,he,(Finset.sum_le_sum fun j _ => hh _ (hJ j)).trans (hb.trans hrs)⟩

theorem proper_preimage {f : ι → β} (hf : Function.Surjective f)
    {S : Set β} (hp : Proper S) : Proper (f ⁻¹' S) := by
  obtain ⟨⟨a,ha⟩,b,hb⟩ := hp
  obtain ⟨x,rfl⟩ := hf a
  obtain ⟨y,rfl⟩ := hf b
  exact ⟨⟨x,ha⟩,y,hb⟩

theorem split_pull [Finite ι] [Finite β] (ex : Existence) (hA : ∀ i, Piece (A i))
    (hB : ∀ j, Piece (B j)) {f : ι → β} (hf : Function.Surjective f)
    (h : ∀ i, A i ⊆ B (f i)) (hs : Split B cap r) : Split A cap r := by
  obtain ⟨γ,fg,J,hJ,he,hb⟩ := hs
  have hh := fun j => proper_preimage hf (hJ j)
  refine ⟨γ,fg,fun j => f ⁻¹' J j, hh, fun i => he (f i), ?_⟩
  refine le_trans (Finset.sum_le_sum fun j _ => ?_) hb
  apply cap_mono ex (family_block hA (hh j).1) (family_block hB (hJ j).1)
  exact iUnion_subset fun i => (h i).trans (subset_iUnion
    (fun x : J j => B x) (⟨f i,i.property⟩ : J j))

theorem filled_labels [Finite ι] [Nonempty ι] {μ : Measure ℂ} {U : ℂ → ℝ} {M : ℝ}
    (hA : ∀ i, Piece (A i)) (c : Cert (⋃ i, A i) μ U M) :
    ∃ B : ι → Set ℂ, (∀ i, Piece (B i)) ∧ (∀ i, A i ⊆ B i) ∧
      (⋃ i, B i) = {z | U z = M} ∧
      (∀ i j, (B i ∩ B j).Nonempty → B i = B j) := by
  choose a ha using fun i => (hA i).2.1.nonempty
  let F := {z | U z = M}
  have hsub (i) : A i ⊆ F := fun z hz => c.eq z (mem_iUnion.mpr ⟨i,hz⟩)
  let B := fun i => connectedComponentIn F (a i)
  have hin (i) : A i ⊆ B i :=
    (hA i).2.1.isPreconnected.subset_connectedComponentIn (ha i) (hsub i)
  refine ⟨B,?_,hin,?_,?_⟩
  · intro i
    have hi := hsub i (ha i)
    exact ⟨compact_component c.filled_compact hi, isConnected_connectedComponentIn_iff.mpr hi,
      (hA i).2.2.mono (hin i)⟩
  · apply Subset.antisymm (iUnion_subset fun i => connectedComponentIn_subset F (a i))
    intro z hz
    obtain ⟨y,hy,hyz⟩ := c.attach (family_union hA).compact hz
    obtain ⟨i,hy'⟩ := mem_iUnion.mp hy
    have he : connectedComponentIn F z = B i :=
      (connectedComponentIn_eq hyz).trans (connectedComponentIn_eq (hin i hy')).symm
    apply mem_iUnion.mpr
    exact ⟨i, (Set.ext_iff.mp he z).mp (mem_connectedComponentIn (show z ∈ F from hz))⟩
  · rintro i j ⟨z,hi,hj⟩
    exact (connectedComponentIn_eq hi).trans (connectedComponentIn_eq hj).symm

theorem image_pieces [Fintype ι] [Nonempty ι] (hA : ∀ i, Piece (A i))
    (hn : ¬Function.Injective A) :
    ∃ (β : Type) (_ : Fintype β) (_ : Nonempty β) (B : β → Set ℂ) (f : ι → β),
      Fintype.card β < Fintype.card ι ∧ Function.Surjective f ∧ (∀ j, Piece (B j)) ∧
      (∀ i, A i = B (f i)) ∧ (⋃ i, A i) = ⋃ j, B j := by
  classical
  let f : ι → range A := fun i => ⟨A i,i,rfl⟩
  have hf : Function.Surjective f := by
    rintro ⟨_,i,rfl⟩
    exact ⟨i,rfl⟩
  have hnf : ¬ Function.Injective f := fun hi => hn fun _ _ he => hi (Subtype.ext he)
  let : Nonempty (range A) := ⟨f (Classical.arbitrary ι)⟩
  refine ⟨range A,inferInstance,inferInstance,Subtype.val,f,
    Fintype.card_lt_of_surjective_not_injective f hf hnf,hf,?_,fun _ => rfl,?_⟩
  · rintro ⟨_,i,rfl⟩
    exact hA i
  · apply Subset.antisymm
    · exact iUnion_subset fun i => subset_iUnion (fun j : range A => j.val) (f i)
    · apply iUnion_subset
      rintro ⟨_,i,rfl⟩
      exact subset_iUnion A i

end ECover
end

end

section

/- The minimum principle for either a centroid disk or a cover by proper subfamilies. -/
open MeasureTheory Set Filter Topology Metric Real
noncomputable section
namespace ECover

def Apart {ι : Type} (B : ι → Set ℂ) : Prop :=
  ∀ i j, i ≠ j → Disjoint (B i) (B j)

def Horizontal : Prop :=
  ∀ (ι : Type) [Fintype ι] [Nonempty ι] (A : ι → Set ℂ) (μ : Measure ℂ) (U : ℂ → ℝ),
    (∀ i, Piece (A i)) → Apart A → (0 : ℂ) ∈ ⋃ i, A i →
    Cert (⋃ i, A i) μ U (level (⋃ i, A i)) →
    (∀ z ∈ ⋃ i, A i, z.im = 0) →
    2 * cap (⋃ i, A i) < (cen μ).re → Split A cap (cap (⋃ i, A i))

def Improvement : Prop :=
  ∀ (ι : Type) [Fintype ι] [Nonempty ι] (A : ι → Set ℂ) (μ : Measure ℂ) (U : ℂ → ℝ),
    (∀ i, Piece (A i)) → Apart A → (0 : ℂ) ∈ ⋃ i, A i →
    Cert (⋃ i, A i) μ U (level (⋃ i, A i)) →
    Full (⋃ i, A i) U (level (⋃ i, A i)) →
    (∃ z ∈ ⋃ i, A i, z.im ≠ 0) →
    ∃ B, Feasible A (cen μ).re B ∧ level (⋃ i, B i) < level (⋃ i, A i)

def RealAlternative : Prop :=
  ∀ (ι : Type) [Fintype ι] [Nonempty ι] (A : ι → Set ℂ) (μ : Measure ℂ) (U : ℂ → ℝ),
    (∀ i, Piece (A i)) → (0 : ℂ) ∈ ⋃ i, A i →
    Cert (⋃ i, A i) μ U (level (⋃ i, A i)) →
    2 * cap (⋃ i, A i) < (cen μ).re → Split A cap (cap (⋃ i, A i))

variable {ι : Type} {A B C : ι → Set ℂ} {d e : ℝ}

theorem Feasible.trans (hb : Feasible A d B) (hc : Feasible B e C) (h : d ≤ e) :
    Feasible A d C := by
  obtain ⟨μ,U,q,hq⟩ := hc.center
  exact ⟨hc.pieces,hc.zero,hc.upper.trans hb.upper,
    fun S hs => (hb.lower S hs).trans (hc.lower S hs), μ,U,q,h.trans hq⟩

theorem Feasible.transfer (h : Feasible A d B) (hs : Split B cap (cap (⋃ i, B i))) :
    Split A cap (cap (⋃ i, A i)) :=
  split_mono hs (fun S hp => exp_le_exp.mpr (h.lower S hp)) (exp_le_exp.mpr h.upper)

theorem Feasible.fill [Finite ι] [Nonempty ι] (ex : Existence) (h : Feasible A d B) :
    ∃ C, Feasible A d C ∧ level (⋃ i, C i) = level (⋃ i, B i) ∧
      (∀ i j, (C i ∩ C j).Nonempty → C i = C j) ∧ ∃ μ U,
      Cert (⋃ i, C i) μ U (level (⋃ i, C i)) ∧ d ≤ (cen μ).re ∧
      Full (⋃ i, C i) U (level (⋃ i, C i)) := by
  obtain ⟨μ,U,c,hd⟩ := h.center
  obtain ⟨C,hC,hs,he,hj⟩ := filled_labels h.pieces c
  have cf : Cert (⋃ i, C i) μ U (level (⋃ i, B i)) := he.symm ▸ c.filled
  have hl := cf.level_eq
  have cf' : Cert (⋃ i, C i) μ U (level (⋃ i, C i)) := by rw [hl]; exact cf
  have hz : (0 : ℂ) ∈ ⋃ i, C i := iUnion_mono hs h.zero
  have hfull : Full (⋃ i, C i) U (level (⋃ i, C i)) := by
    rw [hl, he]
    exact fun _ hx => hx
  refine ⟨C,⟨hC,hz,hl.le.trans h.upper,?_,μ,U,cf',hd⟩,hl,hj,μ,U,cf',hd,hfull⟩
  intro S hS
  refine (h.lower S hS).trans ?_
  have hm := cap_mono ex (family_block h.pieces hS.1) (family_block hC hS.1)
    (iUnion_mono fun i : S => hs i)
  exact exp_le_exp.mp hm

theorem real_alternative (ex : Existence) (st : Stability) (hor : Horizontal) (imp : Improvement) :
    RealAlternative := by
  classical
  have go (n : ℕ) :
      ∀ (ι : Type) [Fintype ι] [Nonempty ι] (A : ι → Set ℂ) (μ : Measure ℂ) (U : ℂ → ℝ),
      Fintype.card ι = n → (∀ i, Piece (A i)) → (0 : ℂ) ∈ ⋃ i, A i →
      Cert (⋃ i, A i) μ U (level (⋃ i, A i)) →
      2 * cap (⋃ i, A i) < (cen μ).re → Split A cap (cap (⋃ i, A i)) := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro ι fi ne A μ U hn ha hz c hd
      have hd' : 0 < (cen μ).re := (mul_pos zero_lt_two (cap_pos _)).trans hd
      have hc : Feasible A (cen μ).re A :=
        ⟨ha,hz,le_rfl,fun _ _ => le_rfl,μ,U,c,le_rfl⟩
      obtain ⟨B,hb,hmin⟩ := attain ex st hd' hc
      obtain ⟨C,hC,he,hj,ν,V,hv,hce,hf⟩ := hb.fill ex
      have hlarge : 2 * cap (⋃ i, C i) < (cen ν).re :=
        lt_of_le_of_lt (mul_le_mul_of_nonneg_left (exp_le_exp.mpr hC.upper) zero_le_two)
          (hd.trans_le hce)
      apply hC.transfer
      by_cases hinj : Function.Injective C
      · have hpair : Apart C := by
          intro i j hij
          exact disjoint_left.mpr fun z hi hj' => hij (hinj (hj i j ⟨z,hi,hj'⟩))
        by_cases hline : ∀ z ∈ ⋃ i, C i, z.im = 0
        · exact hor ι C ν V hC.pieces hpair hC.zero hv hline hlarge
        push Not at hline
        obtain ⟨Q,hQ,hlt⟩ := imp ι C ν V hC.pieces hpair hC.zero hv hf hline
        exact False.elim (hlt.not_ge (he.le.trans (hmin Q (hC.trans hQ hce))))
      · obtain ⟨β,fb,nb,D,f,hlt,hs,hD,hf',he'⟩ := image_pieces hC.pieces hinj
        have hz' := hC.zero
        rw [he'] at hz' hv hlarge
        have hdS := ih _ (hlt.trans_eq hn) β D ν V rfl hD hz' hv hlarge
        rw [← he'] at hdS
        exact split_pull ex hC.pieces hD hs (fun i => (hf' i).subset) hdS
  intro ι fi ne A μ U
  exact go _ ι A μ U rfl

end ECover
end

end

section

/- An affine error bound for the logarithmic kernel near small scales. -/
open MeasureTheory Set Filter Topology Real
noncomputable section

namespace ECover

/-- A pointwise comparison. Integrating the right side only requires the old energy. -/
theorem log_guard (B : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ s x : ℝ, 0 < s → s ≤ δ → s ≤ x → log x ≤ B →
      log x - log (max (s/4) (x-2*s)) ≤ ε * (1 + B - log x) := by
  let L := exp (B - log 16 / ε)
  have hL : 0 < L := exp_pos _
  refine ⟨min (L/4) (ε*L/4), by positivity, ?_⟩
  intro s x hs hδ hsx hB
  have hx := hs.trans_le hsx
  have hd := le_min_iff.mp hδ
  let y := max (s/4) (x-2*s)
  have hy : 0 < y := lt_of_lt_of_le (by positivity : 0 < s/4) (le_max_left _ _)
  have hy1 : s/4 ≤ y := le_max_left _ _
  have hy2 : x-2*s ≤ y := le_max_right _ _
  change log x - log y ≤ _
  rw [← log_div hx.ne' hy.ne']
  rcases le_total x L with hxl|hlx
  · have hlog : log x ≤ B - log 16 / ε := (log_le_iff_le_exp hx).mpr hxl
    have hrat : x/y ≤ 16 := (div_le_iff₀ hy).mpr (by linarith)
    have hdiv : log 16 ≤ (B - log x) * ε := (div_le_iff₀ he).mp (by linarith)
    exact (log_le_log (div_pos hx hy) hrat).trans (by linarith)
  · have hly : L/2 ≤ y := by linarith [hd.1]
    have hs' : 2*s ≤ ε*y := by
      linarith [hd.2, mul_le_mul_of_nonneg_left hly he.le]
    have hrat : x/y ≤ ε+1 := (div_le_iff₀ hy).mpr (by linarith)
    refine (log_le_sub_one_of_pos (div_pos hx hy)).trans ?_
    linarith [mul_le_mul_of_nonneg_left hB he.le]

variable {h s d : ℝ}

theorem arcPot_far (hh : 0 < h) (hs : 0 < s) (hd : 0 ≤ d) :
    log (max (s/4) (d-s)) ≤ arcPot h s d := by
  rcases le_total (d-s) (s/4) with ha|ha
  · rw [max_eq_left ha]
    exact arcPot_ge hh hs hd
  rw [max_eq_right ha]
  have hc : Continuous (fun z => log (max h |d-arc s z|)) :=
    (cont_arcKernel hh s).comp (continuous_const.prodMk continuous_id)
  have hi := int_cont (ringLaw_bounded 0 1) hc
  have he : ∀ᵐ z ∂ringLaw 0 1, log (d-s) ≤ log (max h |d-arc s z|) := by
    filter_upwards [ringLaw_one] with z hz
    apply log_le_log (by linarith)
    exact (sub_le_sub_left (arc_mem hs hz).2 d).trans
      ((le_abs_self _).trans (le_max_right _ _))
  simpa [arcPot] using integral_mono_ae (integrable_const (log (d-s))) hi he

end ECover
end

end

section

/- Uniform estimates for finite-radius equilibrium laws, using affine kernel comparison. -/
open MeasureTheory Set Filter Topology Real
noncomputable section

namespace ECover

/-- A single logarithmic estimate controlling both orientations of the comparison. -/
def Guard (B ε δ : ℝ) := ∀ s x : ℝ, 0 < s → s ≤ δ → s ≤ x → log x ≤ B →
  log x - log (max (s/4) (x-2*s)) ≤ ε * (1 + B - log x)

variable {K : Set ℂ} {μ : Measure ℂ} {M B R h s a ε δ : ℝ}

theorem guard_integral [IsProbabilityMeasure μ] {f g : ℂ → ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ)
    (hd : ∀ᵐ z ∂μ, f z - g z ≤ ε * (1+B - f z)) :
    (∫ z, f z ∂μ) - (∫ z, g z ∂μ) ≤ ε * (1+B - (∫ z, f z ∂μ)) := by
  have hi : Integrable (fun z => ε * (1+B-f z)) μ :=
    ((integrable_const (1+B)).sub hf).const_mul ε
  have hj : Integrable (fun z => f z - g z) μ := hf.sub hg
  have hp := integral_mono_ae hj hi hd
  rw [integral_sub hf hg, integral_const_mul, integral_sub (integrable_const _) hf] at hp
  simpa using hp

theorem CutEq.boundLo (c : CutEq K μ M h) (hK : IsCompact K) (hh : 0 < h)
    (x : ℂ) (hs : 0 < s) (hc : ∀ r ∈ Icc 0 s, ∃ y ∈ K, ‖x-y‖ = r) :
    log (s/4) ≤ M := by
  let := c.prob
  have hb := bounded_of_law hK c.onK
  have hi : Integrable (fun w => arcPot h s ‖x-w‖) μ :=
    int_cont hb ((cont_arcPot hh s).comp (continuous_const.sub continuous_id).norm)
  have hl := integral_mono (integrable_const (log (s/4))) hi
    (fun _ => arcPot_ge hh hs (norm_nonneg _))
  exact le_trans (by simpa using hl) (c.arc_le hK hh x hs hc)

theorem CutEq.at_support (c : CutEq K μ M h) (hK : IsCompact K) (hh : 0 < h)
    {x : ℂ} (hx : x ∈ μ.support) : x ∈ K ∧ pot h μ x = M := by
  let := c.prob
  have hc := continuous_pot (bounded_of_law hK c.onK) hh
  exact ⟨Measure.support_subset_of_isClosed hK.isClosed c.onK hx,
    Measure.support_subset_of_isClosed (isClosed_eq hc continuous_const) c.eq hx⟩

theorem near_cut_le {x y w : ℂ} (hr : 0 ≤ R)
    (hR : ∀ z ∈ K, ‖z‖ ≤ R) (hs : 0 < s) (hs1 : s ≤ 1)
    (hx : x ∈ K) (hw : w ∈ K) (hd : ‖y-x‖ ≤ s) :
    cut s (y-w) ≤ log (2*R+1) := by
  have ht := norm_sub_le_norm_sub_add_norm_sub y x w
  have hu := norm_sub_le x w
  apply log_le_log (lt_of_lt_of_le hs (le_max_left _ _))
  exact max_le (by linarith) (by linarith [hR x hx, hR w hw])

theorem CutEq.boundHi (c : CutEq K μ M h) (hK : IsCompact K) (hh : 0 < h)
    (hh1 : h ≤ 1) (hr : 0 ≤ R) (hR : ∀ z ∈ K, ‖z‖ ≤ R) : M ≤ log (2*R+1) := by
  let := c.prob
  obtain ⟨x,hx,he⟩ := (c.onK.and c.eq).exists
  have hb := bounded_of_law hK c.onK
  have hl : ∀ᵐ w ∂μ, cut h (x-w) ≤ log (2*R+1) :=
    c.onK.mono fun w hw => near_cut_le hr hR hh hh1 hx hw (by simpa using hh.le)
  rw [← he]
  simpa [pot] using integral_mono_ae (int_cut hb hh x) (integrable_const _) hl

theorem CutEq.lower (c : CutEq K μ M h) (hK : IsCompact K) (hh : 0 < h)
    (hr : 0 ≤ R) (hR : ∀ z ∈ K, ‖z‖ ≤ R)
    (hg : Guard (log (2*R+1)) ε δ) (hd : h ≤ δ) (hh1 : h ≤ 1) (y : ℂ) :
    M - pot h μ y ≤ ε * (1 + log (2*R+1) - M) := by
  let := c.prob
  have hb := bounded_of_law hK c.onK
  obtain ⟨z,hz,x,hx,hzx⟩ := pot_near_min hb hh
  obtain ⟨hxK,hex⟩ := c.at_support hK hh hx
  have haux : pot h μ x - pot h μ z ≤ ε * (1 + log (2*R+1) - pot h μ x) := by
    apply guard_integral (int_cut hb hh x) (int_cut hb hh z)
    filter_upwards [c.onK] with w hw
    have hB := near_cut_le hr hR hh hh1 hxK hw (y := x) (by simpa using hh.le)
    have hl := hg h (max h ‖x-w‖) hh hd (le_max_left _ _) hB
    refine le_trans (sub_le_sub_left ?_ _) hl
    apply log_le_log (lt_of_lt_of_le (by positivity : 0 < h/4) (le_max_left _ _))
    have hdist := norm_sub_le_norm_sub_add_norm_sub x z w
    rw [norm_sub_rev x z] at hdist
    apply max_le ((show h/4 ≤ h by linarith).trans (le_max_left _ _))
    rw [sub_le_iff_le_add]
    exact max_le (by linarith [le_max_left h ‖z-w‖]) (by linarith [le_max_right h ‖z-w‖])
  rw [hex] at haux
  exact le_trans (sub_le_sub_left (hz y) _) haux

theorem guard_upper [IsProbabilityMeasure μ] (hk : ∀ᵐ z ∂μ, z ∈ K)
    (hu : ∀ z ∈ K, pot h μ z ≤ M) (hK : IsCompact K) (hh : 0 < h)
    (hr : 0 ≤ R) (hR : ∀ z ∈ K, ‖z‖ ≤ R)
    (hg : Guard (log (2*R+1)) ε δ)
    (hs : 0 < s) (hd : s ≤ δ) (hs1 : s ≤ 1)
    {x y : ℂ} (hx : x ∈ K) (hxy : ‖y-x‖ ≤ s)
    (hc : ∀ r ∈ Icc 0 s, ∃ z ∈ K, ‖x-z‖ = r) :
    pot s μ y - M ≤ ε * (1 + log (2*R+1) - pot s μ y) := by
  have hb := bounded_of_law hK hk
  have hi : Integrable (fun w => arcPot h s ‖x-w‖) μ :=
    int_cont hb ((cont_arcPot hh s).comp (continuous_const.sub continuous_id).norm)
  have haux : pot s μ y - (∫ w, arcPot h s ‖x-w‖ ∂μ) ≤
      ε * (1 + log (2*R+1) - pot s μ y) := by
    apply guard_integral (int_cut hb hs y) hi
    filter_upwards [hk] with w hw
    have hB := near_cut_le hr hR hs hs1 hx hw hxy
    have hl := hg s (max s ‖y-w‖) hs hd (le_max_left _ _) hB
    refine le_trans (sub_le_sub_left ?_ _) hl
    refine le_trans ?_ (arcPot_far hh hs (norm_nonneg (x-w)))
    apply log_le_log (lt_of_lt_of_le (by positivity : 0 < s/4) (le_max_left _ _))
    apply max_le (le_max_left _ _)
    apply le_trans _ (le_max_right _ _)
    rw [sub_le_iff_le_add]
    have hdist := norm_sub_le_norm_sub_add_norm_sub y x w
    exact max_le (by linarith [norm_nonneg (x-w)]) (by linarith)
  exact (sub_le_sub_left (arc_le_of_pot_le hk hu hK hh x hs hc) _).trans haux

theorem CutEq.upper (c : CutEq K μ M h) (hK : IsCompact K) (hh : 0 < h)
    (hr : 0 ≤ R) (hR : ∀ z ∈ K, ‖z‖ ≤ R)
    (hg : Guard (log (2*R+1)) ε δ) (he : 0 < ε)
    (hs : 0 < s) (hd : s ≤ δ) (hs1 : s ≤ 1)
    (hhs : h ≤ s) {x y : ℂ} (hx : x ∈ K) (hxy : ‖y-x‖ ≤ s)
    (hc : ∀ r ∈ Icc 0 s, ∃ z ∈ K, ‖x-z‖ = r) :
    pot s μ y - M ≤ ε * (1 + log (2*R+1) - M) := by
  let := c.prob
  have haux := guard_upper c.onK c.up hK hh hr hR hg hs hd hs1 hx hxy hc
  rcases le_total M (pot s μ y) with hm|hm
  · exact haux.trans (mul_le_mul_of_nonneg_left (sub_le_sub_left hm _) he.le)
  · exact (sub_nonpos.mpr hm).trans
      (mul_nonneg he.le (by linarith [c.boundHi hK hh (hhs.trans hs1) hr hR]))

end ECover
end

end

section

/- The same estimates apply to cutoff equilibria and continuous potential certificates. -/
open MeasureTheory Set Filter Topology Real
noncomputable section

namespace ECover

def amp (R a : ℝ) : ℝ := 1 + log (2*R+1) - log (a/4)

structure Approx (K : Set ℂ) (μ : Measure ℂ) (M a R h : ℝ) : Prop where
  prob : IsProbabilityMeasure μ
  onK : ∀ᵐ z ∂μ, z ∈ K
  lo : log (a/4) ≤ M
  hi : M ≤ log (2*R+1)
  lower : ∀ {ε δ s : ℝ}, 0 < ε → Guard (log (2*R+1)) ε δ → 0 < s → h ≤ s →
    s ≤ δ → s ≤ 1 → ∀ y, M - pot s μ y ≤ ε * amp R a
  upper : ∀ {ε δ s : ℝ}, 0 < ε → Guard (log (2*R+1)) ε δ → 0 < s → h ≤ s →
    s ≤ δ → s ≤ 1 → s ≤ a → ∀ x ∈ K, ∀ y, ‖y-x‖ < s → pot s μ y - M ≤ ε * amp R a

variable {K : Set ℂ} {μ : Measure ℂ} {U : ℂ → ℝ} {M a R h : ℝ}

theorem ThinBall {x : ℂ} {r : ℝ} (ht : Thick K a) (hr : r ≤ a) (hx : x ∈ K) :
    ∀ d ∈ Icc 0 r, ∃ y ∈ K, ‖x-y‖ = d :=
  fun d hd => ht x hx d ⟨hd.1,hd.2.trans hr⟩

theorem CutEq.approx (c : CutEq K μ M h) (hK : IsCompact K)
    (hne : K.Nonempty) (ha : 0 < a) (ht : Thick K a)
    (hr : 0 ≤ R) (hR : ∀ z ∈ K, ‖z‖ ≤ R) (hh : 0 < h) (hh1 : h ≤ 1) :
    Approx K μ M a R h := by
  let := c.prob
  obtain ⟨x,hx⟩ := hne
  have hl := c.boundLo hK hh x ha (ht x hx)
  refine ⟨c.prob,c.onK,hl,c.boundHi hK hh hh1 hr hR,?_,?_⟩
  · intro ε δ s he hg _ hhs hsδ _ y
    have h1 := c.lower hK hh hr hR hg (hhs.trans hsδ) hh1 y
    have h2 := pot_mono (bounded_of_law hK c.onK) hh hhs y
    exact (sub_le_sub_left h2 M).trans (h1.trans
      (mul_le_mul_of_nonneg_left (sub_le_sub_left hl _) he.le))
  · intro ε δ s he hg hs hhs hsδ hs1 hsa z hz y hy
    exact (c.upper hK hh hr hR hg he hs hsδ hs1 hhs hz hy.le (ThinBall ht hsa hz)).trans
      (mul_le_mul_of_nonneg_left (sub_le_sub_left hl _) he.le)

theorem Cert.near_upper (c : Cert K μ U M) {η : ℝ} (hη : 0 < η) :
    ∃ r : ℝ, 0 < r ∧ ∀ z ∈ K, pot r μ z ≤ M + η := by
  have hs := Metric.tendstoUniformly_iff.mp c.lim η hη
  obtain ⟨r,hr,h⟩ := ((show ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r from self_mem_nhdsWithin).and hs).exists
  refine ⟨r,hr,fun z hz => ?_⟩
  have he := h z
  rw [Real.dist_eq, c.eq z hz] at he
  linarith [neg_le_abs (M - pot r μ z)]

theorem Cert.diam_lower (c : Cert K μ U M) (hK : IsCompact K)
    (x : ℂ) (ha : 0 < a) (ht : ∀ r ∈ Icc 0 a, ∃ y ∈ K, ‖x-y‖ = r) :
    log (a/4) ≤ M := by
  let := c.prob
  by_contra! hbad
  obtain ⟨r,hr,hu⟩ := c.near_upper (half_pos (sub_pos.mpr hbad))
  have hi : Integrable (fun w => arcPot r a ‖x-w‖) μ :=
    int_cont c.bounded ((cont_arcPot hr a).comp (continuous_const.sub continuous_id).norm)
  have hl := integral_mono (integrable_const (log (a/4))) hi
    (fun _ => arcPot_ge hr ha (norm_nonneg _))
  have hj := hl.trans (arc_le_of_pot_le c.onK hu hK hr x ha ht)
  simp only [integral_const, probReal_univ, one_smul] at hj
  linarith

theorem Cert.approx (c : Cert K μ U M) (hK : IsCompact K)
    (hne : K.Nonempty) (ha : 0 < a) (ht : Thick K a)
    (hr : 0 ≤ R) (hR : ∀ z ∈ K, ‖z‖ ≤ R) :
    Approx K μ M a R 0 := by
  let := c.prob
  obtain ⟨x,hx⟩ := hne
  have hl := c.diam_lower hK x ha (ht x hx)
  have hu : M ≤ log (2*R+1) := by
    have h1 : ∀ᵐ w ∂μ, cut 1 (x-w) ≤ log (2*R+1) :=
      c.onK.mono fun w hw => near_cut_le hr hR zero_lt_one le_rfl hx hw (by simp)
    have hi := integral_mono_ae (int_cut c.bounded zero_lt_one x) (integrable_const _) h1
    refine ((c.low x).trans (c.toRegular.le_pot zero_lt_one x)).trans ?_
    simpa [pot] using hi
  have hpos : 0 ≤ amp R a := by unfold amp; linarith
  refine ⟨c.prob,c.onK,hl,hu,?_,?_⟩
  · intro ε δ s he _ hs _ _ _ y
    exact (sub_nonpos.mpr ((c.low y).trans (c.toRegular.le_pot hs y))).trans
      (mul_nonneg he.le hpos)
  · intro ε δ s he hg hs _ hsδ hs1 hsa z hz y hy
    by_contra! hbad
    obtain ⟨r,hr',hup⟩ := c.near_upper (half_pos (sub_pos.mpr hbad))
    have hhi := guard_upper c.onK hup hK hr' hr hR hg hs hsδ hs1 hz hy.le (ThinBall ht hsa hz)
    have hly : log (a/4) ≤ pot s μ y := hl.trans (by linarith [mul_nonneg he.le hpos])
    have hmul : ε * (1 + log (2*R+1) - pot s μ y) ≤ ε * amp R a :=
      mul_le_mul_of_nonneg_left (sub_le_sub_left hly _) he.le
    linarith

end ECover
end

end

section

/- A global lower bound for the cutoff potentials rules out atoms. -/
open MeasureTheory Set Filter Topology Real
noncomputable section

namespace ECover

variable {μ : Measure ℂ} {M : ℝ}

theorem null_of_pot_lower [IsProbabilityMeasure μ]
    (hb : ∃ R : ℝ, ∀ᵐ z ∂μ, ‖z‖ ≤ R)
    (hl : ∀ s : ℝ, 0 < s → ∀ z, M ≤ pot s μ z) : NullSingletonClass μ where
  measure_singleton x := by
    by_contra hbad
    have ha : 0 < μ.real {x} := ENNReal.toReal_pos hbad (measure_ne_top μ _)
    obtain ⟨s,hs,hs1,hlog⟩ :=
      ((show ∀ᶠ s : ℝ in 𝓝[>] 0, 0 < s from self_mem_nhdsWithin).and
        ((eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds zero_lt_one)).and
          (tendsto_log_nhdsGT_zero.eventually (eventually_lt_atBot
            ((M-pot 1 μ x)/μ.real {x}))))).exists
    have hf : Integrable (({x} : Set ℂ).indicator (fun _ => -log s)) μ :=
      (integrable_const _).indicator (measurableSet_singleton _)
    have hg : Integrable (fun w => cut 1 (x-w) - cut s (x-w)) μ :=
      (int_cut hb zero_lt_one x).sub (int_cut hb hs x)
    have hle : ({x} : Set ℂ).indicator (fun _ => -log s) ≤
        (fun w => cut 1 (x-w) - cut s (x-w)) := by
      intro w
      by_cases he : w = x
      · subst w
        simp [cut, max_eq_left hs.le]
      · rw [Set.indicator_of_notMem (show w ∉ ({x} : Set ℂ) from he)]
        exact sub_nonneg.mpr (cut_mono hs hs1.le _)
    have hi := integral_mono hf hg hle
    rw [integral_indicator_const _ (measurableSet_singleton x), smul_eq_mul,
      integral_sub (int_cut hb zero_lt_one x) (int_cut hb hs x)] at hi
    change μ.real {x} * -log s ≤ pot 1 μ x - pot s μ x at hi
    linarith only [hi, (lt_div_iff₀ ha).mp hlog, hl s hs x]

end ECover
end

end

section

/- Removing the cutoff from the uniform bounds. -/
open MeasureTheory Set Filter Topology Real
noncomputable section

namespace ECover

variable {K : Set ℂ} {μ : Measure ℂ} {M a R ε δ s r : ℝ}

theorem Approx.pos_amp {h : ℝ} (c : Approx K μ M a R h) : 0 < amp R a := by
  unfold amp
  linarith [c.lo,c.hi]

theorem Approx.lo_pot (c : Approx K μ M a R 0) (hK : IsCompact K)
    (s : ℝ) (hs : 0 < s) (z : ℂ) : M ≤ pot s μ z := by
  let := c.prob
  by_contra! h
  let η := (M - pot s μ z) / (2 * amp R a)
  have he : 0 < η := div_pos (sub_pos.mpr h) (mul_pos zero_lt_two c.pos_amp)
  have hid : η * (2*amp R a) = M - pot s μ z :=
    div_mul_cancel₀ _ (mul_pos zero_lt_two c.pos_amp).ne'
  obtain ⟨δ,hd,hg⟩ := log_guard (log (2*R+1)) he
  let d := min s (min δ 1)
  have hp : 0 < d := lt_min hs (lt_min hd zero_lt_one)
  have hds : d ≤ s := min_le_left _ _
  have hδ : d ≤ min δ 1 := min_le_right _ _
  have hm := pot_mono (bounded_of_law hK c.onK) hp hds z
  have hu := c.lower he hg hp hp.le (hδ.trans (min_le_left _ _))
    (hδ.trans (min_le_right _ _)) z
  linarith

theorem Approx.cut_diff (c : Approx K μ M a R 0)
    (he : 0 < ε) (hg : Guard (log (2*R+1)) ε δ)
    (hr : 0 < r) (hrs : r ≤ s) (hd : s ≤ δ) (hs1 : s ≤ 1) (hsa : s ≤ a)
    (y : ℂ) : pot s μ y - pot r μ y ≤ 2*ε*amp R a := by
  by_cases hnear : ∃ x ∈ K, ‖y-x‖ < s
  · obtain ⟨x,hx,hxy⟩ := hnear
    have hs := hr.trans_le hrs
    have hu := c.upper he hg hs hs.le hd hs1 hsa x hx y hxy
    have hl := c.lower he hg hr hr.le (hrs.trans hd) (hrs.trans hs1) y
    linarith
  push Not at hnear
  have heq : pot s μ y = pot r μ y := by
    apply integral_congr_ae
    filter_upwards [c.onK] with w hw
    have ht := hnear w hw
    rw [cut, cut, max_eq_right ht, max_eq_right (hrs.trans ht)]
  rw [heq, sub_self]
  exact (mul_pos (mul_pos zero_lt_two he) c.pos_amp).le

def envPot (μ : Measure ℂ) (z : ℂ) : ℝ :=
  sInf ((fun r => pot r μ z) '' Ioi 0)

theorem Approx.lo_env (c : Approx K μ M a R 0) (hK : IsCompact K) (z : ℂ) :
    M ≤ envPot μ z := by
  apply le_csInf ((show (Ioi (0 : ℝ)).Nonempty from nonempty_Ioi).image _)
  rintro _ ⟨s,hs,rfl⟩
  exact c.lo_pot hK s hs z

theorem Approx.env_le (c : Approx K μ M a R 0) (hK : IsCompact K)
    (hs : 0 < s) (z : ℂ) : envPot μ z ≤ pot s μ z := by
  refine csInf_le ⟨M,?_⟩ (mem_image_of_mem _ (show s ∈ Ioi (0 : ℝ) from hs))
  rintro _ ⟨r,hr,rfl⟩
  exact c.lo_pot hK r hr z

theorem Approx.eq_env (c : Approx K μ M a R 0) (hK : IsCompact K)
    (ha : 0 < a) (z : ℂ) (hz : z ∈ K) : envPot μ z = M := by
  apply le_antisymm _ (c.lo_env hK z)
  by_contra! h
  let η := (envPot μ z - M) / (2 * amp R a)
  have he : 0 < η := div_pos (sub_pos.mpr h) (mul_pos zero_lt_two c.pos_amp)
  have hid : η * (2*amp R a) = envPot μ z - M :=
    div_mul_cancel₀ _ (mul_pos zero_lt_two c.pos_amp).ne'
  obtain ⟨δ,hd,hg⟩ := log_guard (log (2*R+1)) he
  let d := min a (min δ 1)
  have hp : 0 < d := lt_min ha (lt_min hd zero_lt_one)
  have hδ : d ≤ min δ 1 := min_le_right _ _
  have hu := c.upper he hg hp hp.le (hδ.trans (min_le_left _ _))
    (hδ.trans (min_le_right _ _)) (min_le_left _ _) z hz z (by simpa using hp)
  linarith [c.env_le hK hp z]

theorem Approx.uniform (c : Approx K μ M a R 0) (hK : IsCompact K)
    (ha : 0 < a) : TendstoUniformly (fun h => pot h μ) (envPot μ) (𝓝[>] 0) := by
  let := c.prob
  apply Metric.tendstoUniformly_iff.mpr
  intro τ hτ
  let η := τ/(4 * amp R a)
  have he : 0 < η := div_pos hτ (mul_pos (by norm_num) c.pos_amp)
  have hid : η * (4*amp R a) = τ :=
    div_mul_cancel₀ _ (mul_pos (by norm_num) c.pos_amp).ne'
  obtain ⟨δ,hd,hg⟩ := log_guard (log (2*R+1)) he
  filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
    (ge_mem_nhds (lt_min ha (lt_min hd zero_lt_one)))] with s hs hsd
  have hs' : 0 < s := hs
  have hδ := le_min_iff.mp (le_min_iff.mp hsd).2
  intro y
  have hle : pot s μ y - 2*η*amp R a ≤ envPot μ y := by
    apply le_csInf ((show (Ioi (0 : ℝ)).Nonempty from nonempty_Ioi).image _)
    rintro _ ⟨r,hr,rfl⟩
    rcases le_total r s with hrs | hsr
    · linarith [c.cut_diff he hg hr hrs hδ.1 hδ.2 (le_min_iff.mp hsd).1 y]
    · linarith [pot_mono (bounded_of_law hK c.onK) hs' hsr y]
  rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr (c.env_le hK hs' y))]
  linarith

theorem Approx.exact_cert (c : Approx K μ M a R 0) (hK : IsCompact K)
    (ha : 0 < a) : Cert K μ (envPot μ) M := by
  let := c.prob
  have hb := bounded_of_law hK c.onK
  have hu := c.uniform hK ha
  have hf : ∀ᶠ h : ℝ in 𝓝[>] 0, Continuous (pot h μ) := by
    filter_upwards [self_mem_nhdsWithin] with h hh
    exact continuous_pot hb hh
  exact ⟨⟨c.prob,hb,hu,hu.continuous hf.frequently,
    null_of_pot_lower hb (c.lo_pot hK)⟩, c.onK, c.eq_env hK ha, c.lo_env hK⟩

end ECover
end

end

section

/- Passing to the limit in the fixed-radius estimates on moving compact sets. -/
open MeasureTheory Set Filter Topology Metric Real
open scoped ENNReal
noncomputable section

namespace ECover

variable {A : ℕ → Set ℂ} {K : Set ℂ} {μ : ℕ → ProbabilityMeasure ℂ}
  {ν : ProbabilityMeasure ℂ} {M h : ℕ → ℝ} {R N a : ℝ}

theorem weak_carried (hA : ∀ n, IsCompact (A n)) (hn : ∀ n, (A n).Nonempty)
    (hK : IsCompact K) (hk : K.Nonempty) (hB : ∀ n, A n ⊆ closedBall 0 R)
    (hd : Tendsto (fun n => hausdorffDist (A n) K) atTop (𝓝 0))
    (he : ∀ n, μ n ∈ laws (A n)) (hw : Tendsto μ atTop (𝓝 ν)) :
    ν ∈ laws K := by
  have hs : ∀ᵐ x ∂(ν : Measure ℂ), x ∈ (ν : Measure ℂ).support := Measure.support_mem_ae
  change ∀ᵐ x ∂(ν : Measure ℂ), x ∈ K
  filter_upwards [hs] with x hx
  by_contra hbad
  obtain ⟨δ,hd',hsub⟩ := nhds_basis_ball.mem_iff.mp
    (hK.isClosed.isOpen_compl.mem_nhds (show x ∈ Kᶜ from hbad))
  let S := closedBall (0 : ℂ) R ∩ (ball x (δ/2))ᶜ
  have hS : IsCompact S := (isCompact_closedBall _ _).inter_right isOpen_ball.isClosed_compl
  have hem : ∀ᶠ n in atTop, μ n ∈ laws S := by
    filter_upwards [hd.eventually (gt_mem_nhds (half_pos hd'))] with n hnd
    have hne := hausdorffEDist_ne_top_of_nonempty_of_bounded (hn n) hk
      (hA n).isBounded hK.isBounded
    exact (show ∀ᵐ y ∂(μ n : Measure ℂ), y ∈ A n from he n).mono fun y hy => by
      refine ⟨hB n hy,?_⟩
      intro hxy
      obtain ⟨z,hz,hyz⟩ := exists_dist_lt_of_hausdorffDist_lt hy hnd hne
      have ht : dist y x < δ/2 := hxy
      have hu : z ∈ ball x δ := by
        rw [mem_ball]
        linarith [dist_triangle z y x, dist_comm z y]
      exact hsub hu hz
  have hv : ν ∈ laws S := (compact_laws hS).isClosed.mem_of_tendsto hw hem
  have hsx : x ∈ S := Measure.support_subset_of_isClosed hS.isClosed hv hx
  exact hsx.2 (mem_ball_self (half_pos hd'))

theorem weak_pot (hB : ∀ n, μ n ∈ laws (closedBall 0 R))
    (hν : ν ∈ laws (closedBall 0 R)) (hw : Tendsto μ atTop (𝓝 ν))
    {s : ℝ} (hs : 0 < s) (x : ℂ) :
    Tendsto (fun n => pot s (μ n) x) atTop (𝓝 (pot s ν x)) := by
  have hc : Continuous (fun w : ℂ => cut s (x-w)) :=
    (continuous_cut hs).comp (continuous_const.sub continuous_id)
  exact (continuousOn_laws_int (isCompact_closedBall _ _) hc ν hν).tendsto.comp
    (tendsto_nhdsWithin_iff.mpr ⟨hw,Eventually.of_forall hB⟩)

theorem Approx.limit (hA : ∀ n, IsCompact (A n)) (hn : ∀ n, (A n).Nonempty)
    (hK : IsCompact K) (hk : K.Nonempty)
    (hB : ∀ n, A n ⊆ closedBall 0 R) (hBK : K ⊆ closedBall 0 R)
    (hd : Tendsto (fun n => hausdorffDist (A n) K) atTop (𝓝 0))
    (hw : Tendsto μ atTop (𝓝 ν)) (hM : Tendsto M atTop (𝓝 N))
    (hh : Tendsto h atTop (𝓝 0)) (hc : ∀ n, Approx (A n) (μ n) (M n) a R (h n)) :
    Approx K ν N a R 0 := by
  have hcar : ν ∈ laws K :=
    weak_carried hA hn hK hk hB hd (fun n => (hc n).onK) hw
  have hμ : ∀ n, μ n ∈ laws (closedBall 0 R) :=
    fun n => (hc n).onK.mono fun _ hz => hB n hz
  have hν : ν ∈ laws (closedBall 0 R) :=
    (show ∀ᵐ x ∂(ν : Measure ℂ), x ∈ K from hcar).mono fun _ hz => hBK hz
  refine ⟨ν.property,hcar, ge_of_tendsto hM (Eventually.of_forall fun n => (hc n).lo),
    le_of_tendsto hM (Eventually.of_forall fun n => (hc n).hi),?_,?_⟩
  · intro ε δ s he hg hs _ hsδ hs1 y
    apply le_of_tendsto (hM.sub (weak_pot hμ hν hw hs y))
    filter_upwards [hh.eventually (ge_mem_nhds hs)] with n hns
    exact (hc n).lower he hg hs hns hsδ hs1 y
  · intro ε δ s he hg hs _ hsδ hs1 hsa x hx y hxy
    apply le_of_tendsto ((weak_pot hμ hν hw hs y).sub hM)
    filter_upwards [hh.eventually (ge_mem_nhds hs),
      hd.eventually (gt_mem_nhds (sub_pos.mpr hxy))] with n hns hdn
    have hne := hausdorffEDist_ne_top_of_nonempty_of_bounded (hn n) hk
      (hA n).isBounded hK.isBounded
    obtain ⟨z,hz,hzx⟩ := exists_dist_lt_of_hausdorffDist_lt' hx hdn hne
    rw [dist_eq_norm, norm_sub_rev] at hzx
    exact (hc n).upper he hg hs hns hsδ hs1 hsa z hz y
      (by linarith [norm_sub_le_norm_sub_add_norm_sub y x z])

end ECover
end

end

section

/- Compactness of the truncated certificates and existence on every thick compact set. -/
open MeasureTheory Set Filter Topology Metric Real
noncomputable section

namespace ECover

variable {S : ℕ → Set ℂ} {K : Set ℂ} {μ : ℕ → Measure ℂ}
  {M h : ℕ → ℝ} {R a : ℝ}

theorem continuousOn_cen (hK : IsCompact K) :
    ContinuousOn (fun ν : ProbabilityMeasure ℂ => cen ν) (laws K) := by
  have hr := Complex.continuous_ofReal.comp_continuousOn
    (continuousOn_laws_int hK Complex.continuous_re)
  have hi := Complex.continuous_ofReal.comp_continuousOn
    (continuousOn_laws_int hK Complex.continuous_im)
  apply (hr.add (hi.mul_const Complex.I)).congr
  intro ν hν
  have hb := bounded_of_law (μ := (ν : Measure ℂ)) hK hν
  have hI : Integrable (fun x : ℂ => x) (ν : Measure ℂ) := int_cont hb continuous_id
  exact (integral_re_add_im hI).symm

theorem Approx.subsequence (hS : ∀ n, IsCompact (S n)) (hn : ∀ n, (S n).Nonempty)
    (hK : IsCompact K) (hk : K.Nonempty) (ha : 0 < a)
    (hB : ∀ n, S n ⊆ closedBall 0 R) (hBK : K ⊆ closedBall 0 R)
    (hd : Tendsto (fun n => hausdorffDist (S n) K) atTop (𝓝 0))
    (hh : Tendsto h atTop (𝓝 0)) (hc : ∀ n, Approx (S n) (μ n) (M n) a R (h n)) :
    ∃ (φ : ℕ → ℕ) (ν : Measure ℂ) (N : ℝ), StrictMono φ ∧
      Cert K ν (envPot ν) N ∧ Tendsto (M ∘ φ) atTop (𝓝 N) ∧
      Tendsto (fun n => cen (μ (φ n))) atTop (𝓝 (cen ν)) := by
  let ρ : ℕ → ProbabilityMeasure ℂ := fun n => ⟨μ n,(hc n).prob⟩
  let A := closedBall (0 : ℂ) R
  have haC : IsCompact A := isCompact_closedBall _ _
  have hb : ∀ n, ρ n ∈ laws A := fun n =>
    (hc n).onK.mono fun _ hz => hB n hz
  have hpair : ∀ n, (ρ n, M n) ∈ laws A ×ˢ Icc (log (a/4)) (log (2*R+1)) :=
    fun n => ⟨hb n,(hc n).lo,(hc n).hi⟩
  obtain ⟨⟨ν,N⟩,hν,φ,hφ,ht⟩ :=
    ((compact_laws haC).prod isCompact_Icc).tendsto_subseq
      (x := fun n => (ρ n,M n)) hpair
  have hw : Tendsto (ρ ∘ φ) atTop (𝓝 ν) := (continuous_fst.tendsto (ν,N)).comp ht
  have hM : Tendsto (M ∘ φ) atTop (𝓝 N) := (continuous_snd.tendsto (ν,N)).comp ht
  have he := Approx.limit (A := S ∘ φ) (h := h ∘ φ)
    (fun n => hS (φ n)) (fun n => hn (φ n)) hK hk (fun n => hB (φ n)) hBK
    (hd.comp hφ.tendsto_atTop) hw hM (hh.comp hφ.tendsto_atTop) (fun n => hc (φ n))
  refine ⟨φ,ν,N,hφ,he.exact_cert hK ha,hM,?_⟩
  have hw' : Tendsto (ρ ∘ φ) atTop (𝓝[laws A] ν) :=
    tendsto_nhdsWithin_iff.mpr ⟨hw,Eventually.of_forall fun n => hb (φ n)⟩
  exact (continuousOn_cen haC ν hν.1).tendsto.comp hw'

theorem exists_cert (K : Set ℂ) (hK : IsCompact K) (hne : K.Nonempty)
    (a : ℝ) (ha : 0 < a) (ht : Thick K a) : ∃ μ U M, Cert K μ U M := by
  obtain ⟨R,hR⟩ := hK.isBounded.subset_closedBall 0
  have hnorm (z : ℂ) (hz : z ∈ K) : ‖z‖ ≤ R := by
    simpa only [Metric.mem_closedBall, dist_zero_right] using hR hz
  have hr : 0 ≤ R := (norm_nonneg _).trans (hnorm _ hne.some_mem)
  let h : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hh : ∀ n, 0 < h n := by intro n; unfold h; positivity
  have h1 : ∀ n, h n ≤ 1 := by
    intro n
    exact div_le_self zero_le_one (by simp)
  choose μ M he using fun n => exists_cutEq hK hne (hh n)
  have hc := fun n => (he n).approx hK hne ha ht hr hnorm (hh n) (h1 n)
  have hd : Tendsto (fun _n : ℕ => hausdorffDist K K) atTop (𝓝 0) := by
    simp
  obtain ⟨_,ν,N,_,hν,_⟩ := Approx.subsequence (S := fun _ => K)
    (fun _ => hK) (fun _ => hne) hK hne ha (fun _ => hR) hR hd
    tendsto_one_div_add_atTop_nhds_zero_nat hc
  exact ⟨ν,envPot ν,N,hν⟩

theorem existence_proof : Existence := exists_cert

end ECover
end

end

section

/- Comparison of two regular logarithmic potentials in the exterior of a compact set. -/
open MeasureTheory Set Filter Topology Metric Real
noncomputable section
namespace ECover

variable {K : Set ℂ} {μ ν : Measure ℂ} {U V : ℂ → ℝ} {M N R r : ℝ} {z : ℂ}

/-- The logarithm is harmonic away from the charge, in the form of a circle average. -/
theorem Regular.mean_far (c : Regular μ U) (hr : 0 < r)
    (hf : ∀ᵐ w ∂μ, r ≤ ‖z-w‖) :
    (∫ w, U w ∂ringLaw z r) = U z := by
  rw [integral_ringLaw c.cont.measurable, c.circle hr]
  have hl : Tendsto (fun s => pot s μ z) (𝓝[>] 0) (𝓝 (pot r μ z)) := by
    apply Tendsto.congr' _ tendsto_const_nhds
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds (ge_mem_nhds hr)] with s hs
    apply integral_congr_ae
    filter_upwards [hf] with w hw
    rw [cut, cut, max_eq_right hw, max_eq_right (hs.trans hw)]
  exact tendsto_nhds_unique hl (c.lim.tendsto_at z)

theorem Regular.radial_bounds (c : Regular μ U) (hr : 0 < R)
    (hR : ∀ᵐ w ∂μ, ‖w‖ ≤ R) (hz : R < ‖z‖) :
    log (‖z‖-R) ≤ U z ∧ U z ≤ log (‖z‖+R) := by
  let := c.prob
  constructor
  · apply ge_of_tendsto (c.lim.tendsto_at z)
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hle : ∀ᵐ w ∂μ, log (‖z‖-R) ≤ cut s (z-w) := by
      filter_upwards [hR] with w hw
      apply log_le_log (sub_pos.mpr hz)
      exact le_trans (by linarith [norm_le_norm_sub_add z w] : ‖z‖-R ≤ ‖z-w‖)
        (le_max_right _ _)
    simpa [pot] using integral_mono_ae (integrable_const _) (int_cut c.bounded hs z) hle
  · refine (c.le_pot hr z).trans ?_
    have hle : ∀ᵐ w ∂μ, cut R (z-w) ≤ log (‖z‖+R) := by
      filter_upwards [hR] with w hw
      apply log_le_log (lt_of_lt_of_le hr (le_max_left _ _))
      exact max_le (by linarith) (by linarith [norm_sub_le z w])
    simpa [pot] using integral_mono_ae (int_cut c.bounded hr z) (integrable_const _) hle

theorem Regular.diff_far (c : Regular μ U) (d : Regular ν V) {ε : ℝ} (he : 0 < ε) :
    ∃ D : ℝ, ∀ z : ℂ, D ≤ ‖z‖ → U z - V z ≤ ε := by
  obtain ⟨A,hA⟩ := c.bounded
  obtain ⟨B,hB⟩ := d.bounded
  let S := max 1 (max A B)
  have hs : 0 < S := zero_lt_one.trans_le (le_max_left _ _)
  have hma : A ≤ S := (le_max_left _ B).trans (le_max_right _ _)
  have hmb : B ≤ S := (le_max_right A _).trans (le_max_right _ _)
  refine ⟨S + 2*S/ε, ?_⟩
  intro x hx
  have hxs : S < ‖x‖ := by linarith [div_pos (mul_pos zero_lt_two hs) he]
  have ha := c.radial_bounds hs (hA.mono fun _ hw => hw.trans hma) hxs
  have hb := d.radial_bounds hs (hB.mono fun _ hw => hw.trans hmb) hxs
  refine (sub_le_sub ha.2 hb.1).trans ?_
  have hn := sub_pos.mpr hxs
  have hp : 0 < ‖x‖ + S := by positivity
  rw [← log_div hp.ne' hn.ne']
  apply (log_le_sub_one_of_pos (div_pos hp hn)).trans
  rw [sub_le_iff_le_add, div_le_iff₀ hn]
  have hh := (div_le_iff₀ he).mp (by linarith : 2*S/ε ≤ ‖x‖-S)
  linarith

theorem ring_min_local {f : ℂ → ℝ} (hf : Continuous f)
    (hz : ∀ w ∈ sphere z |r|, f z ≤ f w)
    (he : (∫ w, f w ∂ringLaw z r) = f z) :
    ∀ w ∈ sphere z |r|, f z = f w := by
  have hae : (fun _ : ℂ => f z) =ᵐ[ringLaw z r] f := by
    apply (integral_eq_iff_of_ae_le (integrable_const _)
      (int_cont (ringLaw_bounded z r) hf) ((ringLaw_sphere z r).mono hz)).mp
    simp [he]
  exact fun _ hw => ringLaw_eqOn continuous_const hf hae hw

theorem exterior_nonneg {f : ℂ → ℝ} (hf : Continuous f)
    (hbd : ∀ x ∈ frontier K, 0 ≤ f x)
    (hfar : ∀ ε : ℝ, 0 < ε → ∃ D : ℝ, ∀ z : ℂ, D ≤ ‖z‖ → -ε ≤ f z)
    (hmean : ∀ z ∉ K, ∃ r : ℝ, 0 < r ∧ closedBall z r ⊆ Kᶜ ∧
      (∫ w, f w ∂ringLaw z r) = f z) :
    ∀ z ∉ K, 0 ≤ f z := by
  intro z hz
  by_contra! hneg
  obtain ⟨D,hD⟩ := hfar (-f z/2) (by linarith)
  let E := (interior K)ᶜ
  let A := E ∩ {x | f x ≤ f z}
  have hA : IsCompact A := by
    apply (isCompact_closedBall (0 : ℂ) D).of_isClosed_subset
      (isOpen_interior.isClosed_compl.inter (isClosed_le hf continuous_const))
    intro x hx
    rw [mem_closedBall, dist_zero_right]
    by_contra! hb
    linarith [hD x hb.le, show f x ≤ f z from hx.2]
  have hzA : z ∈ A := ⟨fun h => hz (interior_subset h), show f z ≤ f z from le_rfl⟩
  obtain ⟨a,ha,hmin⟩ := hA.exists_isMinOn ⟨z,hzA⟩ hf.continuousOn
  have hm : ∀ x ∈ E, f a ≤ f x := by
    intro x hx
    rcases le_total (f x) (f z) with hxz|hxz
    · exact hmin (show x ∈ A from ⟨hx,hxz⟩)
    · exact le_trans ha.2 hxz
  have hs : IsCompact (A ∩ {x | f x ≤ f a}) :=
    hA.inter_right (isClosed_le hf continuous_const)
  obtain ⟨x,hx,hmax⟩ := hs.exists_isMaxOn
    ⟨a,ha,show f a ≤ f a from le_rfl⟩ Complex.continuous_im.continuousOn
  have hxz : f x ≤ f z := hx.1.2
  have hxa : f x ≤ f a := hx.2
  have hxo : x ∉ K := by
    intro hxin
    exact (hbd x ⟨subset_closure hxin,hx.1.1⟩).not_gt (hxz.trans_lt hneg)
  obtain ⟨r,hr,hrc,he⟩ := hmean x hxo
  have hsub : sphere x |r| ⊆ E := by
    rw [abs_of_pos hr]
    exact sphere_subset_closedBall.trans (hrc.trans (compl_subset_compl.mpr interior_subset))
  have heq := ring_min_local hf (fun y hy => hxa.trans (hm y (hsub hy))) he
  have hys := circleMap_mem_sphere' x r (π/2)
  have hy := (heq _ hys).symm.le
  have hv := hmax (show circleMap x r (π/2) ∈ A ∩ {y | f y ≤ f a} from
    ⟨⟨hsub hys,hy.trans hxz⟩,hy.trans hxa⟩)
  rw [circleMap_pi_div_two] at hv
  change (x + r * Complex.I).im ≤ x.im at hv
  simp at hv
  linarith

theorem Regular.le_exterior (c : Regular μ U) (d : Regular ν V)
    (hK : IsCompact K) (hc : ∀ᵐ w ∂μ, w ∈ K) (hd : ∀ᵐ w ∂ν, w ∈ K)
    (he : ∀ z ∈ frontier K, U z ≤ V z) :
    ∀ z ∉ K, U z ≤ V z := by
  have hm : ∀ z ∉ K, ∃ r : ℝ, 0 < r ∧ closedBall z r ⊆ Kᶜ ∧
      (∫ w, (V-U) w ∂ringLaw z r) = (V-U) z := by
    intro z hz
    obtain ⟨r,hr,hrc⟩ := nhds_basis_closedBall.mem_iff.mp
      (hK.isClosed.isOpen_compl.mem_nhds (show z ∈ Kᶜ from hz))
    have haway : ∀ w ∈ K, r ≤ ‖z-w‖ := by
      intro w hw
      by_contra! h
      exact hrc (show w ∈ closedBall z r by
        rw [mem_closedBall, dist_comm, dist_eq_norm]
        exact h.le) hw
    refine ⟨r,hr,hrc,?_⟩
    rw [integral_sub' (int_cont (ringLaw_bounded z r) d.cont)
      (int_cont (ringLaw_bounded z r) c.cont), d.mean_far hr (hd.mono haway),
      c.mean_far hr (hc.mono haway)]
    rfl
  have hf : ∀ ε : ℝ, 0 < ε → ∃ D : ℝ, ∀ z : ℂ, D ≤ ‖z‖ → -ε ≤ (V-U) z := by
    intro ε hε
    obtain ⟨D,hD⟩ := c.diff_far d hε
    exact ⟨D,fun z hz => by rw [Pi.sub_apply]; linarith [hD z hz]⟩
  intro z hz
  exact sub_nonneg.mp (exterior_nonneg (d.cont.sub c.cont)
    (fun x hx => sub_nonneg.mpr (he x hx)) hf hm z hz)

theorem Regular.eq_exterior (c : Regular μ U) (d : Regular ν V)
    (hK : IsCompact K) (hc : ∀ᵐ w ∂μ, w ∈ K) (hd : ∀ᵐ w ∂ν, w ∈ K)
    (he : ∀ z ∈ frontier K, U z = V z) :
    ∀ z ∉ K, U z = V z := by
  intro z hz
  exact le_antisymm (c.le_exterior d hK hc hd (fun x hx => (he x hx).le) z hz)
    (d.le_exterior c hK hd hc (fun x hx => (he x hx).ge) z hz)

theorem Cert.unique_pot (c : Cert K μ U M) (d : Cert K ν V N) (hK : IsCompact K) : U = V := by
  have hmn := c.level_eq.symm.trans d.level_eq
  have he : ∀ z ∈ K, U z = V z := fun z hz => (c.eq z hz).trans (hmn.trans (d.eq z hz).symm)
  ext z
  by_cases hz : z ∈ K
  · exact he z hz
  exact c.toRegular.eq_exterior d.toRegular hK c.onK d.onK
    (fun x hx => he x (hK.isClosed.frontier_subset hx)) z hz

end ECover
end

end

section

/- Hausdorff continuity of the equilibrium level and centroid. -/
open MeasureTheory Set Filter Topology Metric Bornology
noncomputable section

namespace ECover

theorem stability_proof
    (hmoment : ∀ μ U ν V, Regular μ U → Regular ν V →
      (∀ᶠ z in cobounded ℂ, U z = V z) → cen μ = cen ν) : Stability := by
  intro S K μ U M ν V N a R hS hn hK hk ha ht _ hB hBK hd hc hdK
  have hR (n : ℕ) (z : ℂ) (hz : z ∈ S n) : ‖z‖ ≤ R := by
    simpa only [mem_closedBall, dist_zero_right] using hB n hz
  have hr := (norm_nonneg _).trans (hR 0 _ (hn 0).some_mem)
  have hb : ∀ n, Approx (S n) (μ n) (M n) a R 0 :=
    fun n => (hc n).approx (hS n) (hn n) ha (ht n) hr (hR n)
  have htend : Tendsto (fun n => (M n,cen (μ n))) atTop (𝓝 (N,cen ν)) := by
    apply Filter.tendsto_of_subseq_tendsto
    intro ns hns
    obtain ⟨φ,ρ,L,_,hdρ,hl,hm⟩ :=
      Approx.subsequence (S := S ∘ ns) (μ := μ ∘ ns) (M := M ∘ ns) (h := fun _ => 0)
        (fun n => hS (ns n)) (fun n => hn (ns n)) hK hk ha
        (fun n => hB (ns n)) hBK (hd.comp hns) tendsto_const_nhds (fun n => hb (ns n))
    have heL : L = N := hdρ.level_eq.symm.trans hdK.level_eq
    have hec : cen ρ = cen ν := hmoment _ _ _ _ hdρ.toRegular hdK.toRegular
      (Eventually.of_forall (congrFun (hdρ.unique_pot hdK hK)))
    refine ⟨φ,?_⟩
    rw [heL] at hl
    rw [hec] at hm
    exact hl.prodMk_nhds hm
  exact ⟨(continuous_fst.tendsto (N,cen ν)).comp htend,
    (continuous_snd.tendsto (N,cen ν)).comp htend⟩

end ECover
end

end

section

/- The centroid is determined by the exterior potential. -/
open MeasureTheory Set Filter Topology Metric Real Bornology
noncomputable section
namespace ECover

theorem log_error {w : ℂ} (hw : ‖w‖ ≤ 1/2) :
    |log ‖1+w‖ - w.re| ≤ ‖w‖^2 := by
  have ht : ‖w‖ < 1 := hw.trans_lt one_half_lt_one
  have hi : (1-‖w‖)⁻¹ ≤ 2 := by rw [inv_le_comm₀ (sub_pos.mpr ht) two_pos]; linarith
  have hb := (Complex.abs_re_le_norm _).trans (Complex.norm_log_one_add_sub_self_le ht)
  rw [Complex.sub_re,Complex.log_re] at hb
  exact hb.trans (by linarith [mul_le_mul_of_nonneg_left hi (sq_nonneg ‖w‖)])

theorem cut_error {w z : ℂ} {R : ℝ} (hw : ‖w‖ ≤ R) (hz : 2*R+1 ≤ ‖z‖) :
    |cut 1 (z-w) - log ‖z‖ + (w/z).re| ≤ (R/‖z‖)^2 := by
  have hz' : 0 < ‖z‖ := by linarith [norm_nonneg w]
  have hn := norm_pos_iff.mp hz'
  have hzw : 1 ≤ ‖z-w‖ := by linarith [norm_le_norm_sub_add z w,norm_nonneg w]
  have hm : ‖-(w/z)‖ ≤ R / ‖z‖ := by
    rw [norm_neg,norm_div]
    exact div_le_div_of_nonneg_right hw hz'.le
  have he := log_error (hm.trans ((div_le_iff₀ hz').mpr (by linarith)))
  have hu : 1 + -(w/z) = (z-w)/z := by rw [sub_div, div_self hn,sub_eq_add_neg]
  rw [hu,norm_div,log_div (by linarith) hz'.ne',Complex.neg_re,sub_neg_eq_add] at he
  rw [cut,max_eq_right hzw]
  exact he.trans (pow_le_pow_left₀ (norm_nonneg _) hm _)

theorem Regular.first {μ : Measure ℂ} {U : ℂ → ℝ} (h : Regular μ U)
    {R : ℝ} (hR : ∀ᵐ w ∂μ, ‖w‖ ≤ R) {z : ℂ} (hz : 2*R+1 ≤ ‖z‖) :
    |U z - log ‖z‖ + (cen μ / z).re| ≤ (R/‖z‖)^2 := by
  let := h.prob
  have hd : ∀ᵐ w ∂μ, 1 ≤ ‖z-w‖ := by
    filter_upwards [hR] with w hw
    linarith [norm_nonneg w,norm_le_norm_sub_add z w]
  have he : ∀ᵐ w ∂μ, ‖cut 1 (z-w) - log ‖z‖ + (w/z).re‖ ≤ (R/‖z‖)^2 := by
    filter_upwards [hR] with w hw
    rw [Real.norm_eq_abs]
    exact cut_error hw hz
  have hb := norm_integral_le_of_norm_le_const he
  have hi := int_cut h.bounded zero_lt_one z
  have hj : Integrable (fun w : ℂ => (w/z).re) μ := int_cont h.bounded (by fun_prop)
  have hk : Integrable (fun w : ℂ => w/z) μ := int_cont h.bounded (by fun_prop)
  have hr : (∫ w : ℂ, (w/z).re ∂μ) = (cen μ / z).re := by
    have hq := integral_re hk
    rw [integral_div] at hq
    exact hq
  have hs : Integrable (fun w : ℂ => cut 1 (z-w) - log ‖z‖) μ := hi.sub (integrable_const _)
  rw [integral_add hs hj,
    integral_sub hi (integrable_const _),hr] at hb
  rw [h.away zero_lt_one hd]
  simpa [pot,Real.norm_eq_abs] using hb

theorem moment (μ : Measure ℂ) (U : ℂ → ℝ) (ν : Measure ℂ) (V : ℂ → ℝ)
    (hu : Regular μ U) (hv : Regular ν V)
    (he : ∀ᶠ z in cobounded ℂ, U z = V z) : cen μ = cen ν := by
  obtain ⟨A,hA⟩ := hu.bounded
  obtain ⟨B,hB⟩ := hv.bounded
  let R := max A B
  have ha : ∀ᵐ w ∂μ, ‖w‖ ≤ R := hA.mono fun _ hw => hw.trans (le_max_left _ _)
  have hb : ∀ᵐ w ∂ν, ‖w‖ ≤ R := hB.mono fun _ hw => hw.trans (le_max_right _ _)
  by_contra hne
  let d := cen μ - cen ν
  have hd : d ≠ 0 := sub_ne_zero.mpr hne
  have hp := norm_pos_iff.mpr hd
  have ht : Tendsto (fun t : ℝ => (t:ℂ) * d) atTop (cobounded ℂ) := by
    apply tendsto_norm_atTop_iff_cobounded.mp
    simp only [norm_mul, Complex.norm_real]
    exact (tendsto_mul_const_atTop_of_pos hp).mpr
      tendsto_norm_atTop_atTop
  have ht' := tendsto_norm_atTop_iff_cobounded.mpr ht
  obtain ⟨t,hte,htz,htp,htb⟩ := ((ht.eventually he).and
    ((ht'.eventually (eventually_ge_atTop (2*R+1))).and
    ((eventually_gt_atTop (0:ℝ)).and (eventually_gt_atTop (2*R^2/‖d‖^2))))).exists
  let z := (t : ℂ) * d
  have hi := hu.first ha htz
  have hj := hv.first hb htz
  rw [hte] at hi
  have hx : (d/z).re ≤ 2 * (R/‖z‖)^2 := by
    unfold d
    rw [sub_div,Complex.sub_re]
    linarith [(abs_le.mp hi).2, (abs_le.mp hj).1]
  have heq : d/z = ((t:ℂ)⁻¹) := by
    have ht0 : (t:ℂ) ≠ 0 := by exact_mod_cast htp.ne'
    dsimp [z]
    field_simp
  rw [heq, ← Complex.ofReal_inv,Complex.ofReal_re] at hx
  have hz : ‖z‖ = t * ‖d‖ := by simp [z,abs_of_pos htp]
  rw [hz] at hx
  have hlow : 2*R^2 < t*‖d‖^2 := (div_lt_iff₀ (by positivity)).mp htb
  field_simp at hx
  nlinarith

theorem stable : Stability := stability_proof moment

end ECover
end

end

section

/- Transport of equilibrium certificates by translations and rotations. -/
open MeasureTheory Set Filter Topology Metric Real Bornology
noncomputable section
namespace ECover

theorem Piece.map {K : Set ℂ} (hk : Piece K) {f : ℂ → ℂ} (hc : Continuous f)
    (hi : Function.Injective f) : Piece (f '' K) := by
  refine ⟨hk.1.image hc,hk.2.1.image f hc.continuousOn,?_⟩
  obtain ⟨x,hx,y,hy,hxy⟩ := hk.2.2
  exact ⟨_,mem_image_of_mem _ hx,_,mem_image_of_mem _ hy,hi.ne hxy⟩

theorem ae_image {μ : Measure ℂ} {K : Set ℂ} (hk : IsCompact K) (hs : ∀ᵐ w ∂μ, w ∈ K)
    {f : ℂ → ℂ} (hc : Continuous f) : ∀ᵐ w ∂μ.map f, w ∈ f '' K :=
  (ae_map_iff hc.measurable.aemeasurable (hk.image hc).measurableSet).mpr
    (hs.mono fun _ hx => mem_image_of_mem _ hx)

theorem null_map {μ : Measure ℂ} [NullSingletonClass μ] {f : ℂ → ℂ}
    (hc : Continuous f) (hi : Function.Injective f) : NullSingletonClass (μ.map f) := by
  constructor
  intro z
  rw [Measure.map_apply hc.measurable (measurableSet_singleton _)]
  apply Set.Subsingleton.measure_zero
  intro x hx y hy
  exact hi ((show f x = z from hx).trans (show f y = z from hy).symm)

theorem pot_map {μ : Measure ℂ} {f : ℂ → ℂ} (hc : Continuous f) {h : ℝ} (hh : 0 < h)
    (z : ℂ) : pot h (μ.map f) z = ∫ w, cut h (z - f w) ∂μ := by
  unfold pot
  exact integral_map hc.measurable.aemeasurable
    ((continuous_cut hh).comp (continuous_const.sub continuous_id)).aestronglyMeasurable

def motion (v a x : ℂ) := v * (x-a)

variable {v a : ℂ}

theorem cont_motion (v a : ℂ) : Continuous (motion v a) := by unfold motion; fun_prop

theorem motion_inv (hv : ‖v‖ = 1) (a z : ℂ) : motion v a (z/v+a) = z := by
  have hn : v ≠ 0 := norm_ne_zero_iff.mp (hv.trans_ne one_ne_zero)
  rw [motion,add_sub_cancel_right,mul_div_cancel₀ _ hn]

theorem inv_motion (hv : ‖v‖ = 1) (a z : ℂ) : motion v a z / v + a = z := by
  have hn : v ≠ 0 := norm_ne_zero_iff.mp (hv.trans_ne one_ne_zero)
  simp [motion,hn]

theorem motion_inj (hv : ‖v‖ = 1) (a : ℂ) : Function.Injective (motion v a) :=
  (show Function.LeftInverse (fun z => z/v+a) (motion v a) from inv_motion hv a).injective

theorem motion_dist (hv : ‖v‖ = 1) (a z w : ℂ) :
    ‖motion v a z - motion v a w‖ = ‖z-w‖ := by
  simp only [motion, ← mul_sub,sub_sub_sub_cancel_right,norm_mul,hv,one_mul]

theorem pot_motion (hv : ‖v‖ = 1) (a z : ℂ) {μ : Measure ℂ} {h : ℝ} (hh : 0 < h) :
    pot h (μ.map (motion v a)) z = pot h μ (z/v+a) := by
  rw [pot_map (cont_motion v a) hh]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro w
  have hd := motion_dist hv a (z/v+a) w
  rw [motion_inv hv] at hd
  simp only [cut,hd]

variable {μ : Measure ℂ} {K : Set ℂ} {U : ℂ → ℝ} {M : ℝ}

theorem cen_motion (h : Regular μ U) (v a : ℂ) :
    cen (μ.map (motion v a)) = motion v a (cen μ) := by
  let := h.prob
  have hi : Integrable (fun w : ℂ => w) μ := int_cont h.bounded continuous_id
  unfold cen
  rw [integral_map (cont_motion v a).measurable.aemeasurable (by fun_prop)]
  unfold motion
  rw [integral_const_mul,integral_sub hi (integrable_const a)]
  simp

theorem Cert.move (c : Cert K μ U M) (hk : IsCompact K) (hv : ‖v‖ = 1) (a : ℂ) :
    Cert (motion v a '' K) (μ.map (motion v a)) (fun z => U (z/v+a)) M := by
  let := c.prob
  let := c.na
  have he := ae_image hk c.onK (cont_motion v a)
  refine ⟨⟨Measure.isProbabilityMeasure_map (cont_motion v a).measurable.aemeasurable,
    bounded_of_law (hk.image (cont_motion v a)) he, ?_,c.cont.comp (by fun_prop),
    null_map (cont_motion v a) (motion_inj hv a)⟩, he, ?_, fun _ => c.low _⟩
  · apply Metric.tendstoUniformly_iff.mpr
    intro ε heps
    filter_upwards [Metric.tendstoUniformly_iff.mp c.lim ε heps,self_mem_nhdsWithin] with h hh hp
    intro z
    rw [pot_motion hv a z hp]
    exact hh _
  · rintro _ ⟨z,hz,rfl⟩
    rw [inv_motion hv a z]
    exact c.eq z hz

theorem motion_level (hk : Family K) (hv : ‖v‖ = 1) (a : ℂ) :
    level (motion v a '' K) = level K := by
  obtain ⟨μ,U,c⟩ := hk.cert existence_proof
  exact (c.move hk.compact hv a).level_eq

end ECover
end

end

section

/- Pointing the centroid in the positive real direction. -/
open MeasureTheory Set Filter Topology Metric Real Bornology
noncomputable section
namespace ECover

theorem normalized {z : ℂ} (h : z ≠ 0) :
    ∃ v : ℂ, ‖v‖ = 1 ∧ v*z = (‖z‖ : ℂ) := by
  refine ⟨(‖z‖:ℂ)/z,?_,div_mul_cancel₀ _ h⟩
  rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg z),
    div_self (norm_ne_zero_iff.mpr h)]

theorem directional (hr : RealAlternative) : Alternative cap := by
  classical
  intro ι fi ne A hA
  have hf := family_union hA
  obtain ⟨μ,U,c⟩ := hf.cert existence_proof
  by_cases h : ∀ z ∈ ⋃ i, A i, ‖z - cen μ‖ ≤ 2 * cap (⋃ i, A i)
  · exact Or.inl ⟨_,h⟩
  right
  push Not at h
  obtain ⟨a,ha,hd⟩ := h
  rw [norm_sub_rev] at hd
  have hne := norm_pos_iff.mp ((mul_pos zero_lt_two (cap_pos _)).trans hd)
  obtain ⟨v,hv,he⟩ := normalized hne
  let B := fun i => motion v a '' A i
  have hb : (⋃ i, B i) = motion v a '' (⋃ i, A i) := (image_iUnion (f := motion v a) (s := A)).symm
  have hl : level (⋃ i, B i) = level (⋃ i, A i) := hb ▸ motion_level hf hv a
  have hc : cap (⋃ i, B i) = cap (⋃ i, A i) := congrArg exp hl
  have hc' : Cert (⋃ i, B i) (μ.map (motion v a)) (fun z => U (z/v+a)) (level (⋃ i, B i)) := by
    rw [hl,hb]
    exact c.move hf.compact hv a
  have hz : (0:ℂ) ∈ ⋃ i, B i := by
    rw [hb]
    exact ⟨a,ha,by simp [motion]⟩
  have hg : 2 * cap (⋃ i, B i) < (cen (μ.map (motion v a))).re := by
    rw [hc,cen_motion c.toRegular,motion,he,Complex.ofReal_re]
    exact hd
  have hsplit := hr ι B _ _ (fun i => (hA i).map (cont_motion v a) (motion_inj hv a))
    hz hc' hg
  apply split_mono hsplit _ hc.le
  intro S hS
  have hbs : Block B S = motion v a '' Block A S := by
    rw [Block,Block,image_iUnion]
  rw [hbs,cap,cap,motion_level (family_block hA hS.1) hv]

theorem reduction (hor : Horizontal) (imp : Improvement) : type_of% @Erdos509.erdos_509 :=
  poly_reduction existence_proof (directional (real_alternative existence_proof stable hor imp))

end ECover
end

end

section

/- Exact value of the averaged truncated logarithm on the supporting interval. -/
open MeasureTheory Set Filter Topology Metric Real
open scoped ComplexConjugate
noncomputable section
namespace ECover

variable {s d r : ℝ}

theorem arc_top (hs : 0 < s) (hd : d ∈ Icc 0 s)
    (hr : 0 < r) (hr1 : r ≤ 1) {z : ℂ} (hz : ‖z‖ = 1) :
    log (max r |d-arc s z|) ≤ log (1+s) := by
  have h := arc_mem hs hz
  apply log_le_log (lt_of_lt_of_le hr (le_max_left _ _))
  exact max_le (by linarith) (abs_le.mpr ⟨by linarith [h.1,h.2,hd.1],by linarith [h.1,hd.2]⟩)

theorem arcPot_le (hs : 0 < s) (hd : d ∈ Icc 0 s)
    (hr : 0 < r) (hr1 : r ≤ 1) : arcPot r s d ≤ log (1+s) := by
  have hc : Continuous (fun z => log (max r |d-arc s z|)) :=
    (cont_arcKernel hr s).comp (continuous_const.prodMk continuous_id)
  have h := integral_mono_ae (int_cont (ringLaw_bounded 0 1) hc)
    (integrable_const (log (1+s))) (ringLaw_one.mono fun _ hz => arc_top hs hd hr hr1 hz)
  simpa [arcPot] using h

theorem arc_limit (hs : 0 < s) (hd : d ∈ Icc 0 s) :
    Tendsto (fun r => arcPot r s d) (𝓝[>] 0) (𝓝 (log (s/4))) := by
  obtain ⟨a,ha,had⟩ := arc_surj hs hd
  let := ringLaw_na 0 one_ne_zero
  let f := fun z : ℂ => log (s/4) + (log ‖z-a‖ + log ‖z-conj a‖)
  have ha1 := ringLaw_log_integrable 0 1 a
  have ha2 := ringLaw_log_integrable 0 1 (conj a)
  have hf : Integrable f (ringLaw 0 1) :=
    (integrable_const _).add (ha1.add ha2)
  have he : ∀ᵐ z ∂ringLaw 0 1, f z = log |d-arc s z| ∧ 0 < |d-arc s z| := by
    filter_upwards [ringLaw_one, (ringLaw 0 1).ae_ne a, (ringLaw 0 1).ae_ne (conj a)]
      with z hz hza hzc
    have hp : 0 < ‖z-a‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hza)
    have hq : 0 < ‖z-conj a‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hzc)
    have hb := arc_sub hs hz ha
    rw [had,abs_sub_comm] at hb
    rw [← hb, log_mul (by positivity) (mul_pos hp hq).ne', log_mul hp.ne' hq.ne']
    exact ⟨rfl,by positivity⟩
  have hi : (∫ z, f z ∂ringLaw 0 1) = log (s/4) := by
    unfold f
    have hj : Integrable (fun z => log ‖z-a‖ + log ‖z-conj a‖) (ringLaw 0 1) := ha1.add ha2
    rw [integral_add (integrable_const _) hj,
      integral_add ha1 ha2,ringLaw_log 0 zero_lt_one a, ringLaw_log 0 zero_lt_one (conj a)]
    simp [cut,ha]
  rw [← hi]
  unfold arcPot
  refine tendsto_integral_filter_of_dominated_convergence
    (fun z => ‖f z‖ + ‖log (1+s)‖) ?_ ?_
    (hf.norm.add (integrable_const _)) ?_
  · filter_upwards [self_mem_nhdsWithin] with r hr
    have hc : Continuous (fun z => log (max r |d-arc s z|)) :=
      (cont_arcKernel hr s).comp (continuous_const.prodMk continuous_id)
    exact hc.aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (Iio_mem_nhds zero_lt_one)] with r hr hr1
    filter_upwards [he,ringLaw_one] with z hz hu
    exact norm_le_edge_sum (hz.1.le.trans (log_le_log hz.2 (le_max_right _ _)))
      (arc_top hs hd hr (le_of_lt hr1) hu)
  · filter_upwards [he] with z hz
    apply Tendsto.congr' _ tendsto_const_nhds
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hz.2)] with r hr
    change r < |d-arc s z| at hr
    simpa only [max_eq_right hr.le] using hz.1

end ECover
end

end

section

/- An upper bound for compact subsets of the real axis. -/
open MeasureTheory Set Filter Topology Metric Real
noncomputable section
namespace ECover

theorem axis_norm {w : ℂ} (hw : w.im = 0) (a : ℝ) :
    ‖(a:ℂ)-w‖ = |w.re - a| := by
  have he : (a:ℂ)-w = ((a-w.re : ℝ):ℂ) := by
    apply Complex.ext <;> simp [hw]
  rw [he,Complex.norm_real,Real.norm_eq_abs,abs_sub_comm]

theorem axis_cap {K : Set ℂ} {μ : Measure ℂ} {U : ℂ → ℝ} {M : ℝ} (c : Cert K μ U M)
    {a b : ℝ} (hab : a < b) (hr : ∀ w ∈ K, w.im = 0)
    (hin : ∀ w ∈ K, w.re ∈ Icc a b) : cap K ≤ (b-a)/4 := by
  let := c.prob
  let s := b-a
  have hs : 0 < s := sub_pos.mpr hab
  let f : ℂ → ℝ := fun z => z.re - a
  have hf : Continuous f := Complex.continuous_re.sub continuous_const
  have hfK (w : ℂ) (hw : w ∈ K) : f w ∈ Icc 0 s := by
    exact ⟨sub_nonneg.mpr (hin w hw).1,sub_le_sub (hin w hw).2 le_rfl⟩
  have hlim : Tendsto (fun r => ∫ w, arcPot r s (f w) ∂μ) (𝓝[>] 0)
      (𝓝 (∫ _ : ℂ, log (s/4) ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun _ => ‖log (s/4)‖ + ‖log (1+s)‖) ?_ ?_ (integrable_const _) ?_
    · filter_upwards [self_mem_nhdsWithin] with r h
      exact ((cont_arcPot h s).comp hf).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
        (Iio_mem_nhds zero_lt_one)] with r h h1
      filter_upwards [c.onK] with w hw
      exact norm_le_edge_sum (arcPot_ge h hs (hfK w hw).1)
        (arcPot_le hs (hfK w hw) h (le_of_lt h1))
    · exact c.onK.mono fun w hw => arc_limit hs (hfK w hw)
  have hle : M ≤ ∫ _ : ℂ, log (s/4) ∂μ := by
    apply ge_of_tendsto hlim
    filter_upwards [self_mem_nhdsWithin] with r h
    change 0 < r at h
    have hco : Continuous (fun p : ℂ × ℂ => log (max r |f p.1-arc s p.2|)) :=
      (cont_arcKernel h s).comp ((hf.comp continuous_fst).prodMk continuous_snd)
    have hprod := int_cont_prod c.bounded (ringLaw_bounded 0 1) hco
    unfold arcPot
    rw [integral_integral_swap (f := fun w z : ℂ => log (max r |f w-arc s z|)) hprod]
    have haux (z : ℂ) : M ≤ ∫ w, log (max r |f w - arc s z|) ∂μ := by
      let x : ℂ := ((a+arc s z : ℝ):ℂ)
      refine (c.low x).trans ((c.toRegular.le_pot h x).trans_eq ?_)
      apply integral_congr_ae
      filter_upwards [c.onK] with w hw
      rw [cut,axis_norm (hr w hw)]
      simp only [f,sub_add_eq_sub_sub]
    have hh := integral_mono (integrable_const M) hprod.integral_prod_right haux
    simpa using hh
  rw [c.cap_eq]
  have hl : M ≤ log (s/4) := by simpa using hle
  exact (exp_le_exp.mpr hl).trans_eq (exp_log (by positivity))

end ECover
end

end

section

/- Closing the gaps in a compact subset of the real line. -/
open MeasureTheory Set Filter Topology Metric Real
noncomputable section
namespace ECover

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/afb40598c4ac244daec7f6b5602b7db8f96d583d/proofs/mo-469700.lean#L113-L158 (via LTS Wiki)
private lemma lipschitz_measure_Iic (E : Set ℝ) (hEc : IsCompact E) :
    LipschitzWith 1 (fun t : ℝ => (volume (E ∩ Set.Iic t)).toReal) := by
  refine LipschitzWith.of_le_add_mul 1 fun s t => ?_
  by_cases hst : s ≤ t
  · have hmono : (volume (E ∩ Set.Iic s)).toReal ≤ (volume (E ∩ Set.Iic t)).toReal :=
      ENNReal.toReal_mono
        (lt_of_le_of_lt (measure_mono Set.inter_subset_left) hEc.measure_lt_top).ne
        (measure_mono (Set.inter_subset_inter_right E (Set.Iic_subset_Iic.mpr hst)))
    linarith [show 0 ≤ ((1 : NNReal) : ℝ) * dist s t from mul_nonneg (by positivity) dist_nonneg]
  · have hts : t ≤ s := le_of_not_ge hst
    have hsplit : E ∩ Set.Iic s = (E ∩ Set.Iic t) ∪ (E ∩ Set.Ioc t s) := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_union, Set.mem_Ioc]
      constructor
      · rintro ⟨hxE, hxs⟩
        rcases le_or_gt x t with hxt | hxt
        · exact Or.inl ⟨hxE, hxt⟩
        · exact Or.inr ⟨hxE, hxt, hxs⟩
      · rintro (⟨hxE, hxt⟩ | ⟨hxE, _, hxs⟩)
        · exact ⟨hxE, hxt.trans hts⟩
        · exact ⟨hxE, hxs⟩
    have hdisj : Disjoint (E ∩ Set.Iic t) (E ∩ Set.Ioc t s) := by
      rw [Set.disjoint_left]
      intro x hx₁ hx₂
      exact absurd hx₂.2.1 (not_lt.mpr hx₁.2)
    have hmeas₂ : MeasurableSet (E ∩ Set.Ioc t s) :=
      hEc.isClosed.measurableSet.inter measurableSet_Ioc
    have hfin₁ : volume (E ∩ Set.Iic t) ≠ ⊤ :=
      (lt_of_le_of_lt (measure_mono Set.inter_subset_left) hEc.measure_lt_top).ne
    have hfin₂ : volume (E ∩ Set.Ioc t s) ≠ ⊤ :=
      (lt_of_le_of_lt (measure_mono Set.inter_subset_left) hEc.measure_lt_top).ne
    have hmeas_add : volume (E ∩ Set.Iic s) = volume (E ∩ Set.Iic t) + volume (E ∩ Set.Ioc t s) := by
      rw [hsplit, measure_union hdisj hmeas₂]
    have hreal_add : (volume (E ∩ Set.Iic s)).toReal =
        (volume (E ∩ Set.Iic t)).toReal + (volume (E ∩ Set.Ioc t s)).toReal := by
      rw [hmeas_add, ENNReal.toReal_add hfin₁ hfin₂]
    have hle : (volume (E ∩ Set.Ioc t s)).toReal ≤ s - t := by
      calc
        (volume (E ∩ Set.Ioc t s)).toReal ≤ (volume (Set.Ioc t s)).toReal :=
          ENNReal.toReal_mono (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
            (measure_mono Set.inter_subset_right)
        _ = s - t := by
          rw [Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr hts)]
    have hdist : dist s t = s - t := by rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hts)]
    rw [hreal_add, hdist, NNReal.coe_one, one_mul]
    linarith

theorem length_coverage {E : Set ℝ} (he : IsCompact E) (hne : E.Nonempty) :
    Icc 0 (volume.real E) ⊆ (fun t => volume.real (E ∩ Iic t)) '' E := by
  let f : ℝ → ℝ := fun t => volume.real (E ∩ Iic t)
  have hf : Continuous f := (lipschitz_measure_Iic E he).continuous
  obtain ⟨a,ha,hlo⟩ := he.exists_isMinOn hne continuous_id.continuousOn
  obtain ⟨b,hb,hhi⟩ := he.exists_isMaxOn hne continuous_id.continuousOn
  have hab : a ≤ b := hlo hb
  have hfa : f a = 0 := by
    have heq : E ∩ Iic a = {a} := by
      ext x
      exact ⟨fun h => le_antisymm h.2 (hlo h.1), fun h => by
        rw [mem_singleton_iff.mp h]; exact ⟨ha,mem_Iic.mpr le_rfl⟩⟩
    simp [f,heq,Measure.real]
  have hfb : f b = volume.real E := by
    exact congrArg volume.real (inter_eq_left.mpr fun _ h => hhi h)
  intro r hr
  rw [← hfa,← hfb] at hr
  obtain ⟨t,ht,hft⟩ := isPreconnected_Icc.intermediate_value
    (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hf.continuousOn hr
  obtain ⟨x,hx,hm⟩ := (he.inter_right isClosed_Iic).exists_isMaxOn
    (show (E ∩ Iic t).Nonempty from ⟨a,ha,ht.1⟩) continuous_id.continuousOn
  have heq : E ∩ Iic x = E ∩ Iic t :=
    Subset.antisymm (inter_subset_inter_right E (Iic_subset_Iic.mpr hx.2))
      fun _ h => ⟨h.1,hm h⟩
  exact ⟨x,hx.1,(congrArg volume.real heq).trans hft⟩

theorem projection_length {K : Set ℂ} {μ : Measure ℂ} {U : ℂ → ℝ} {M : ℝ}
    (c : Cert K μ U M) (hk : IsCompact K) (hne : K.Nonempty) :
    volume.real (Complex.re '' K) ≤ 4 * cap K := by
  let E := Complex.re '' K
  have he := hk.image Complex.continuous_re
  by_cases h : 0 < volume.real E
  · let f : ℝ → ℝ := fun x => volume.real (E ∩ Iic x)
    have hf : LipschitzWith 1 f := lipschitz_measure_Iic E he
    refine c.contraction h (hf.continuous.comp Complex.continuous_re)
      (fun _ _ => measureReal_nonneg) ?_ ?_
    · intro y _ w _
      have hd := hf.dist_le_mul w.re y.re
      rw [Real.dist_eq,Real.dist_eq,NNReal.coe_one,one_mul] at hd
      apply hd.trans
      rw [abs_sub_comm,← Complex.sub_re]
      exact Complex.abs_re_le_norm _
    · rw [image_comp]
      exact length_coverage he (hne.image _)
  · exact (le_of_not_gt h).trans (mul_pos (by norm_num) (cap_pos K)).le

end ECover
end

end

section

/- The alternative on the horizontal axis, including the singleton family. -/
open MeasureTheory Set Filter Topology Metric Real
noncomputable section
namespace ECover
variable {K : Set ℂ} {μ : Measure ℂ} {U : ℂ → ℝ} {M : ℝ}

-- Adapted to connected projections.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/afb40598c4ac244daec7f6b5602b7db8f96d583d/proofs/mo-390499.lean#L147-L152 (via LTS Wiki)
theorem axis_interval (h : Piece K) (hr : ∀ z ∈ K, z.im = 0) :
    ∃ a b, a < b ∧ Complex.re '' K = Icc a b := by
  have hc := h.1.image Complex.continuous_re
  have hn := h.2.1.nonempty.image Complex.re
  obtain ⟨a,ha⟩ := hc.exists_isLeast hn
  obtain ⟨b,hb⟩ := hc.exists_isGreatest hn
  have hin : Complex.re '' K ⊆ Icc a b := fun _ hx => ⟨ha.2 hx,hb.2 hx⟩
  refine ⟨a,b,lt_of_le_of_ne (ha.2 hb.1) ?_,Subset.antisymm hin ?_⟩
  · rintro rfl
    have he : ∀ x ∈ K, x.re = a := fun x hx =>
      le_antisymm (hb.2 (mem_image_of_mem _ hx)) (ha.2 (mem_image_of_mem _ hx))
    obtain ⟨x,hx,y,hy,hxy⟩ := h.2.2
    exact hxy (Complex.ext ((he x hx).trans (he y hy).symm)
      ((hr x hx).trans (hr y hy).symm))
  · obtain ⟨x,hx,rfl⟩ := ha.1
    obtain ⟨y,hy,rfl⟩ := hb.1
    exact h.2.1.isPreconnected.intermediate_value hx hy Complex.continuous_re.continuousOn

theorem axis_length (h : Piece K) (hr : ∀ z ∈ K, z.im = 0) :
    4 * cap K ≤ volume.real (Complex.re '' K) := by
  obtain ⟨a,b,hab,he⟩ := axis_interval h hr
  obtain ⟨ν,V,d⟩ := h.family.cert existence_proof
  rw [he,volume_real_Icc_of_le hab.le]
  have hup := axis_cap d hab hr (fun _ hz => he ▸ mem_image_of_mem _ hz)
  linarith

theorem axis_center (c : Cert K μ U M) (h : Piece K) (hr : ∀ z ∈ K, z.im = 0)
    (hz : (0 : ℂ) ∈ K) : (cen μ).re ≤ 2 * cap K := by
  obtain ⟨a,b,hab,he⟩ := axis_interval h hr
  let m : ℂ := ((a+b:ℝ):ℂ)
  let g := motion (-1) m
  have hm : ∀ z ∈ K, g z ∈ K := by
    intro z hzk
    have hi : z.re ∈ Icc a b := he ▸ mem_image_of_mem _ hzk
    have hgi : (g z).re ∈ Complex.re '' K := by
      rw [he,mem_Icc]
      simp [g,m,motion]
      constructor <;> linarith [hi.1,hi.2]
    obtain ⟨w,hw,hwe⟩ := hgi
    have heq : w = g z := Complex.ext hwe (by simp [g,m,motion,hr w hw,hr z hzk])
    exact heq ▸ hw
  have hg : g '' K = K := by
    apply Subset.antisymm (image_subset_iff.mpr hm)
    exact fun z hzk => ⟨g z,hm z hzk,by unfold g motion; ring⟩
  have d := c.move h.1 (show ‖(-1:ℂ)‖ = 1 by simp) m
  change motion (-1) m '' K = K at hg
  rw [hg] at d
  have hce := moment _ _ _ _ c.toRegular d.toRegular
    (Eventually.of_forall (congrFun (c.unique_pot d h.1)))
  rw [cen_motion c.toRegular] at hce
  have hce' := congrArg Complex.re hce
  simp [m,motion] at hce'
  have ha : (0:ℂ).re ∈ Icc a b := he ▸ mem_image_of_mem _ hz
  have hi := projection_length c h.1 h.2.1.nonempty
  rw [he,volume_real_Icc_of_le hab.le] at hi
  rw [Complex.zero_re] at ha
  linarith [ha.1]

theorem horizontal : Horizontal := by
  classical
  intro ι fi ne A μ U hA hap hz c hr hd
  rcases subsingleton_or_nontrivial ι with hsub|hnt
  · obtain ⟨i⟩ := ne
    have h : Piece (⋃ j, A j) := by rw [union_single_of_subsingleton A i]; exact hA i
    exact (not_lt.mpr (axis_center c h hr hz) hd).elim
  let E := fun i => Complex.re '' A i
  have hr' (i : ι) (z : ℂ) (hz' : z ∈ A i) : z.im = 0 := hr z (subset_iUnion A i hz')
  have hc (i : ι) : IsCompact (E i) := (hA i).1.image Complex.continuous_re
  have hp (i j : ι) (hij : i ≠ j) : Disjoint (E i) (E j) := by
    rw [disjoint_left]
    rintro _ ⟨z,hz',rfl⟩ ⟨w,hw,hwe⟩
    have he : w = z := Complex.ext hwe ((hr' j w hw).trans (hr' i z hz').symm)
    exact disjoint_left.mp (hap i j hij) hz' (he ▸ hw)
  refine ⟨ι,fi,fun i => {i},fun i => ⟨singleton_nonempty _,exists_ne i⟩,
    fun i => ⟨i,rfl⟩,?_⟩
  have hlen := projection_length c (family_union hA).compact ⟨0,hz⟩
  rw [image_iUnion, measureReal_iUnion_fintype (f := E) (fun i j => hp i j)
    (fun i => (hc i).measurableSet) (fun i => (hc i).measure_lt_top.ne)] at hlen
  have hsum : 4 * (∑ i, cap (Block A {i})) ≤ ∑ i, volume.real (E i) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [block_single]
    exact axis_length (hA i) (hr' i)
  exact le_of_mul_le_mul_left (hsum.trans hlen) (by norm_num)

theorem reduction_one (imp : Improvement) : type_of% @Erdos509.erdos_509 :=
  reduction horizontal imp

end ECover
end

end

section

/- An invertible vertical compression and its logarithmic first variation. -/
open MeasureTheory Set Filter Topology Metric Real
noncomputable section
namespace ECover

def press (t : ℝ) (z : ℂ) : ℂ := z - ((t*z.im:ℝ):ℂ) * Complex.I
def slopeY (z : ℂ) : ℝ := z.im^2 / ‖z‖^2
def loss (t : ℝ) (z : ℂ) := log ‖press t z‖ - log ‖z‖

theorem press_zero (t : ℝ) : press t 0 = 0 := by simp [press]
theorem press_re (t : ℝ) (z : ℂ) : (press t z).re = z.re := by simp [press]
theorem press_im (t : ℝ) (z : ℂ) : (press t z).im = (1-t)*z.im := by
  simp [press]; ring

theorem cont_press (t : ℝ) : Continuous (press t) := by unfold press; fun_prop
theorem press_sub (t : ℝ) (z w : ℂ) : press t z - press t w = press t (z-w) := by
  simp only [press,Complex.sub_im,Complex.ofReal_mul,Complex.ofReal_sub]
  ring

variable {t : ℝ}

theorem press_onto (ht : t ≤ 1/2) : Function.Surjective (press t) := by
  have hn : 1-t ≠ 0 := by linarith
  intro z
  refine ⟨⟨z.re,z.im/(1-t)⟩,Complex.ext (press_re _ _) ?_⟩
  rw [press_im]
  exact mul_div_cancel₀ _ hn

theorem press_inj (ht : t ≤ 1/2) : Function.Injective (press t) := by
  have hn : 1-t ≠ 0 := by linarith
  intro z w h
  exact Complex.ext (by simpa [press_re] using congrArg Complex.re h)
    (mul_left_cancel₀ hn (by simpa [press_im] using congrArg Complex.im h))

theorem press_move (h0 : 0 ≤ t) (z : ℂ) : ‖press t z - z‖ ≤ t * ‖z‖ := by
  simpa [press,norm_mul,abs_of_nonneg h0] using
    (mul_le_mul_of_nonneg_left (Complex.abs_im_le_norm z) h0)

theorem press_lo (h0 : 0 ≤ t) (ht : t ≤ 1/2) (z : ℂ) : ‖z‖ ≤ 2*‖press t z‖ := by
  have hx := norm_le_norm_sub_add z (press t z)
  rw [norm_sub_rev] at hx
  nlinarith [press_move h0 z,norm_nonneg z]

theorem press_hi (h0 : 0 ≤ t) (ht : t ≤ 1/2) (z : ℂ) : ‖press t z‖ ≤ ‖z‖ := by
  have h : (1-t)^2 ≤ 1 := by nlinarith
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← Complex.normSq_eq_norm_sq,← Complex.normSq_eq_norm_sq,Complex.normSq_apply,
    Complex.normSq_apply,press_re,press_im]
  nlinarith [mul_le_mul_of_nonneg_right h (sq_nonneg z.im)]

theorem slopeY_mem (z : ℂ) : slopeY z ∈ Icc (0:ℝ) 1 := by
  unfold slopeY
  refine ⟨by positivity,div_le_one_of_le₀ ?_ (sq_nonneg _)⟩
  rw [← sq_abs z.im]
  exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_im_le_norm _) _

theorem loss_error (h0 : 0 ≤ t) (ht : t ≤ 1/2) (z : ℂ) :
    |loss t z + t * slopeY z| ≤ t^2 := by
  by_cases hz : z = 0
  · simp [hz,loss,press_zero,slopeY,sq_nonneg]
  let w := -(((t*z.im : ℝ):ℂ) * Complex.I / z)
  have hw : ‖w‖ ≤ t := by
    simp only [w,norm_neg,norm_div,norm_mul,Complex.norm_real,Complex.norm_I,mul_one,
      Real.norm_eq_abs,abs_of_nonneg h0]
    exact (div_le_iff₀ (norm_pos_iff.mpr hz)).mpr
      (mul_le_mul_of_nonneg_left (Complex.abs_im_le_norm z) h0)
  have h1 : 1+w = press t z / z := by rw [press,sub_div,div_self hz]; rfl
  have h2 : w.re = -(t * slopeY z) := by
    simp [w,Complex.div_re,Complex.normSq_eq_norm_sq,slopeY]
    ring
  have h3 := log_error (hw.trans ht)
  have hne : press t z ≠ 0 := by rw [← press_zero t]; exact (press_inj ht).ne hz
  rw [h1,h2,norm_div,log_div (norm_ne_zero_iff.mpr hne) (norm_ne_zero_iff.mpr hz),
    sub_neg_eq_add] at h3
  exact h3.trans (pow_le_pow_left₀ (norm_nonneg w) hw _)

theorem loss_bound (h0 : 0 ≤ t) (ht : t ≤ 1/2) (z : ℂ) :
    |loss t z| ≤ 2*t := by
  obtain ⟨hl,hu⟩ := abs_le.mp (loss_error h0 ht z)
  obtain ⟨ha,hb⟩ := slopeY_mem z
  rw [abs_le]
  constructor <;> nlinarith

end ECover
end

end

section

/- Sandwich the compressed potential between two truncations of the original. -/
open MeasureTheory Set Filter Topology Metric Real
noncomputable section
namespace ECover
variable {μ : Measure ℂ} {U : ℂ → ℝ} {h t : ℝ}

theorem press_cut (h0 : 0 ≤ t) (ht : t ≤ 1/2) (hh : 0 < h) (z : ℂ) :
    cut h z + loss t z ≤ cut h (press t z) ∧
    cut h (press t z) ≤ cut (2*h) z + loss t z := by
  by_cases hz : z = 0
  · have hle := cut_mono hh (show h ≤ 2*h by linarith) 0
    simpa [hz,loss,press_zero] using hle
  have hp : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hu := press_hi h0 ht z
  have hl := press_lo h0 ht z
  have hp' : 0 < ‖press t z‖ := by linarith
  unfold cut loss
  constructor
  · rcases le_total h ‖z‖ with hx|hx
    · rw [max_eq_right hx]
      linarith [log_le_log hp' (le_max_right h ‖press t z‖)]
    · rw [max_eq_left hx,max_eq_left (hu.trans hx)]
      linarith [log_le_log hp' hu]
  · rcases le_total h ‖press t z‖ with hx|hx
    · rw [max_eq_right hx]
      linarith [log_le_log hp (le_max_right (2*h) ‖z‖)]
    · rw [max_eq_left hx]
      have he := log_le_log hp hl
      have he' := log_le_log (show 0 < 2*h by positivity) (le_max_left (2*h) ‖z‖)
      rw [log_mul (by norm_num) hp'.ne'] at he
      rw [log_mul (by norm_num) hh.ne'] at he'
      linarith

theorem int_loss [IsFiniteMeasure μ] (h0 : 0 ≤ t) (ht : t ≤ 1/2) (z : ℂ) :
    Integrable (fun w => loss t (z-w)) μ := by
  have hm : Measurable (loss t) :=
    (cont_press t).norm.measurable.log.sub continuous_norm.measurable.log
  refine Integrable.of_bound (hm.comp (continuous_const.sub continuous_id).measurable).aestronglyMeasurable
    (2*t) (ae_of_all _ fun w => ?_)
  rw [Real.norm_eq_abs]
  exact loss_bound h0 ht _

theorem press_pot_bounds (r : Regular μ U) (h0 : 0 ≤ t) (ht : t ≤ 1/2) (hh : 0 < h)
    (z : ℂ) :
    pot h μ z + (∫ w, loss t (z-w) ∂μ) ≤ pot h (μ.map (press t)) (press t z) ∧
    pot h (μ.map (press t)) (press t z) ≤ pot (2*h) μ z + (∫ w, loss t (z-w) ∂μ) := by
  let := r.prob
  rw [pot_map (cont_press t) hh]
  have hi : Integrable (fun w => cut h (press t z - press t w)) μ :=
    int_cont r.bounded ((continuous_cut hh).comp (continuous_const.sub (cont_press t)))
  have hj := int_loss (μ := μ) h0 ht z
  have hk := int_cut r.bounded hh z
  have hl := int_cut r.bounded (show 0 < 2*h by positivity) z
  unfold pot
  rw [← integral_add hk hj, ← integral_add hl hj]
  constructor
  · refine integral_mono (hk.add hj) hi fun w => ?_
    dsimp
    rw [press_sub]
    exact (press_cut h0 ht hh (z-w)).1
  · refine integral_mono hi (hl.add hj) fun w => ?_
    dsimp
    rw [press_sub]
    exact (press_cut h0 ht hh (z-w)).2

theorem press_regular (r : Regular μ U) (h0 : 0 ≤ t) (ht : t ≤ 1/2) :
    ∃ S, Regular (μ.map (press t)) S ∧
      ∀ z, S (press t z) = U z + ∫ w, loss t (z-w) ∂μ := by
  let := r.prob
  let := r.na
  let := Measure.isProbabilityMeasure_map (μ := μ) (cont_press t).measurable.aemeasurable
  let f := Function.surjInv (press_onto ht)
  let S := fun x => U (f x) + ∫ w, loss t (f x - w) ∂μ
  have he (z : ℂ) : S (press t z) = U z + ∫ w, loss t (z-w) ∂μ := by
    have hh : f (press t z) = z := press_inj ht (Function.surjInv_eq (press_onto ht) _)
    simp only [S,hh]
  have hb : ∃ R : ℝ, ∀ᵐ w ∂μ.map (press t), ‖w‖ ≤ R := by
    obtain ⟨R,hR⟩ := r.bounded
    refine ⟨R,(ae_map_iff (cont_press t).measurable.aemeasurable
      (isClosed_le continuous_norm continuous_const).measurableSet).mpr ?_⟩
    exact hR.mono fun w hw => (press_hi h0 ht w).trans hw
  have hlim : TendstoUniformly (fun h => pot h (μ.map (press t))) S (𝓝[>] 0) := by
    apply Metric.tendstoUniformly_iff.mpr
    intro ε hε
    have hmul : Tendsto (fun h : ℝ => 2*h) (𝓝[>] 0) (𝓝[>] 0) := by
      apply tendsto_nhdsWithin_iff.mpr
      constructor
      · have he' := (tendsto_nhdsWithin_of_tendsto_nhds
          (a := (0:ℝ)) (s := Ioi (0:ℝ)) (f := fun h : ℝ => h) tendsto_id).const_mul (2:ℝ)
        simpa using he'
      · filter_upwards [self_mem_nhdsWithin] with h hh
        exact show 0 < 2*h from mul_pos two_pos (mem_Ioi.mp hh)
    filter_upwards [self_mem_nhdsWithin,
      hmul.eventually (Metric.tendstoUniformly_iff.mp r.lim ε hε)] with h hh hsmall
    intro x
    obtain ⟨z,rfl⟩ := press_onto ht x
    have hdist := hsmall z
    obtain ⟨hl,hu⟩ := press_pot_bounds r h0 ht hh z
    rw [Real.dist_eq,abs_lt] at hdist
    rw [he,Real.dist_eq,abs_lt]
    constructor <;> linarith [r.le_pot hh z]
  have hcont := hlim.continuous ((show ∀ᶠ h in 𝓝[>] (0 : ℝ),
    Continuous (pot h (μ.map (press t))) from by
      filter_upwards [self_mem_nhdsWithin] with h hh
      exact continuous_pot hb hh).frequently)
  exact ⟨S,⟨inferInstance,hb,hlim,hcont,null_map (cont_press t) (press_inj ht)⟩,he⟩

end ECover
end

end

section

/- The continuous first variation for a law without atoms. -/
open MeasureTheory Set Filter Topology Metric Real
noncomputable section
namespace ECover

def avgY (μ : Measure ℂ) (z : ℂ) := ∫ w, slopeY (z-w) ∂μ

theorem slopeY_symm (z w : ℂ) : slopeY (z-w) = slopeY (w-z) := by
  rw [← neg_sub w z]
  simp only [slopeY, Complex.neg_im, neg_sq, norm_neg]

theorem slopeY_norm (z : ℂ) : ‖slopeY z‖ ≤ 1 := by
  rw [Real.norm_eq_abs,abs_of_nonneg (slopeY_mem z).1]
  exact (slopeY_mem z).2

theorem meas_slopeY : Measurable slopeY := by unfold slopeY; fun_prop

theorem int_slopeY (μ : Measure ℂ) [IsFiniteMeasure μ] (z : ℂ) :
    Integrable (fun w => slopeY (z-w)) μ :=
  Integrable.of_bound (meas_slopeY.comp (continuous_const.sub continuous_id).measurable).aestronglyMeasurable
    1 (ae_of_all _ fun _ => slopeY_norm _)

theorem avgY_nonneg (μ : Measure ℂ) (z : ℂ) : 0 ≤ avgY μ z :=
  integral_nonneg fun _ => (slopeY_mem _).1

theorem slopeY_cont_at {z w : ℂ} (hne : w ≠ z) :
    ContinuousAt (fun x => slopeY (x-w)) z := by
  unfold slopeY
  exact ((Complex.continuous_im.comp (continuous_id.sub continuous_const)).pow 2).continuousAt.div
    ((continuous_id.sub continuous_const).norm.pow 2).continuousAt
    (pow_ne_zero _ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne.symm)))

theorem cont_avgY (μ : Measure ℂ) [IsFiniteMeasure μ] [NullSingletonClass μ] :
    Continuous (avgY μ) := by
  apply continuous_iff_continuousAt.mpr
  intro z
  unfold avgY
  exact continuousAt_of_dominated (bound := fun _ => (1:ℝ))
    (Eventually.of_forall fun x => (int_slopeY μ x).aestronglyMeasurable)
    (Eventually.of_forall fun _ => ae_of_all _ fun _ => slopeY_norm _) (integrable_const _)
    ((μ.ae_ne z).mono fun _ h => slopeY_cont_at h)

end ECover
end

end

section

/- Uniform variation of logarithmic potentials and preservation of one centroid coordinate. -/
open MeasureTheory Set Filter Topology Metric Real
noncomputable section
namespace ECover

variable {μ : Measure ℂ} {U S : ℂ → ℝ} {t : ℝ}

structure Pressed (μ : Measure ℂ) (U : ℂ → ℝ) (t : ℝ) (S : ℂ → ℝ) : Prop where
  reg : Regular (μ.map (press t)) S
  bound : ∀ z, |S (press t z) - U z| ≤ 2*t
  taylor : ∀ z, |S (press t z) - U z + t * avgY μ z| ≤ t^2

theorem Regular.pressed (r : Regular μ U) (h0 : 0 ≤ t) (ht : t ≤ 1/2) :
    ∃ S, Pressed μ U t S := by
  let := r.prob
  obtain ⟨S,hs,he⟩ := press_regular r h0 ht
  refine ⟨S,hs,?_,?_⟩
  · intro z
    rw [he,add_sub_cancel_left]
    have hb : ∀ᵐ w ∂μ, ‖loss t (z-w)‖ ≤ 2*t :=
      ae_of_all _ fun w => by rw [Real.norm_eq_abs]; exact loss_bound h0 ht _
    simpa [Real.norm_eq_abs] using norm_integral_le_of_norm_le_const hb
  · intro z
    have hb : ∀ᵐ w ∂μ, ‖loss t (z-w) + t * slopeY (z-w)‖ ≤ t^2 :=
      ae_of_all _ fun w => by rw [Real.norm_eq_abs]; exact loss_error h0 ht _
    have hi := norm_integral_le_of_norm_le_const hb
    rw [integral_add (int_loss h0 ht z) ((int_slopeY μ z).const_mul t),
      integral_const_mul] at hi
    rw [he,add_sub_cancel_left]
    simpa [Real.norm_eq_abs,avgY] using hi

theorem cen_press (r : Regular μ U) (t : ℝ) : (cen (μ.map (press t))).re = (cen μ).re := by
  let := r.prob
  have hi : Integrable (fun z : ℂ => z) μ := int_cont r.bounded continuous_id
  have hj := int_cont (μ := μ) r.bounded (cont_press t)
  rw [cen,cen,integral_map (cont_press t).measurable.aemeasurable
    (by fun_prop)]
  exact (integral_re hj).symm.trans
    ((integral_congr_ae (ae_of_all μ (press_re t))).trans (integral_re hi))

end ECover
end

end

section

/- Linear perturbations of a quadratic functional on continuous test functions. -/
open MeasureTheory Set Filter Topology Metric Real
noncomputable section
namespace ECover

def quadY (μ : Measure ℂ) (f q : ℂ → ℝ) := ∫ z, q z ^ 2 * f z ∂μ

def objY (μ ν : Measure ℂ) (f q : ℂ → ℝ) :=
  2 * (∫ z, q z * f z ∂ν) - quadY μ f q

variable {μ ν : Measure ℂ} {U V f q g : ℂ → ℝ} {B : ℝ}

theorem lin_step (s : Regular ν V) (hf : Continuous f)
    (hq : Continuous q) (hg : Continuous g) (t : ℝ) :
    (∫ z, (q z + t*g z) * f z ∂ν) =
      (∫ z, q z * f z ∂ν) + t * ∫ z, g z * f z ∂ν := by
  let := s.prob
  have hi : Integrable (fun z => q z * f z) ν := int_cont s.bounded (by fun_prop)
  have hj : Integrable (fun z => g z * f z) ν := int_cont s.bounded (by fun_prop)
  rw [← integral_const_mul,← integral_add hi (hj.const_mul _)]
  apply integral_congr_ae
  exact ae_of_all _ fun _ => by ring

theorem quad_step (r : Regular μ U) (hf : Continuous f)
    (hq : Continuous q) (hg : Continuous g) (t : ℝ) :
    quadY μ f (fun z => q z + t*g z) =
      quadY μ f q + 2*t*(∫ z, q z * g z * f z ∂μ) + t^2 * quadY μ f g := by
  let := r.prob
  unfold quadY
  have hi : Integrable (fun z => q z ^ 2 * f z) μ := int_cont r.bounded (by fun_prop)
  have hj : Integrable (fun z => q z * g z * f z) μ := int_cont r.bounded (by fun_prop)
  have hk : Integrable (fun z => g z ^ 2 * f z) μ := int_cont r.bounded (by fun_prop)
  rw [← integral_const_mul,← integral_const_mul,← integral_add hi (hj.const_mul _),
    ← integral_add (hi.fun_add (hj.const_mul _)) (hk.const_mul _)]
  apply integral_congr_ae
  exact ae_of_all _ fun _ => by ring

theorem obj_step (r : Regular μ U) (s : Regular ν V) (hf : Continuous f)
    (hq : Continuous q) (hg : Continuous g) (t : ℝ) :
    objY μ ν f (fun z => q z + t * g z) =
      objY μ ν f q + 2*t*((∫ z, g z * f z ∂ν) - ∫ z, q z * g z * f z ∂μ)
      - t^2 * quadY μ f g := by
  rw [objY,lin_step s hf hq hg,quad_step r hf hq hg,objY]
  ring

theorem quad_smul (μ : Measure ℂ) (f q : ℂ → ℝ) (t : ℝ) :
    quadY μ f (fun z => t * q z) = t^2 * quadY μ f q := by
  unfold quadY
  rw [← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun _ => by ring)

theorem adjust_quad (hB : 0 ≤ B) (hall : ∀ q, Continuous q → objY μ ν f q ≤ B)
    (hq : Continuous q) :
    ∃ p, Continuous p ∧ quadY μ f p ≤ B ∧ objY μ ν f q ≤ objY μ ν f p := by
  by_cases h : quadY μ f q ≤ B
  · exact ⟨q,hq,h,le_rfl⟩
  have hp : 0 < quadY μ f q := hB.trans_lt (lt_of_not_ge h)
  let L := ∫ z, q z * f z ∂ν
  let t := L / quadY μ f q
  let p := fun z => t * q z
  have hc : Continuous p := continuous_const.mul hq
  have ht : t * quadY μ f q = L := div_mul_cancel₀ _ hp.ne'
  have hl : (∫ z, p z * f z ∂ν) = t * L := by
    unfold p L
    simp only [mul_assoc,integral_const_mul]
  have he : objY μ ν f p = quadY μ f p := by
    rw [objY,hl,← ht,quad_smul]
    ring
  refine ⟨p,hc,he.ge.trans (hall p hc),?_⟩
  rw [he,quad_smul,objY]
  change 2 * L - _ ≤ _
  rw [← ht]
  nlinarith [mul_nonneg (sq_nonneg (t-1)) hp.le]

end ECover
end

end

section

/- Nearly optimal tests recover the target integrals of continuous functions. -/
open MeasureTheory Set Filter Topology Metric Real
noncomputable section
namespace ECover

theorem first_variation_seq {A G : ℕ → ℝ} {D C H : ℝ}
    (ha : Tendsto A atTop (𝓝 D))
    (hb : ∀ n t, A n + 2*t*(H - G n) - t^2*C ≤ D) :
    Tendsto G atTop (𝓝 H) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  have ht0 : Tendsto (fun t : ℝ => t * C) (𝓝[>] 0) (𝓝 0) := by
    simpa using (show Tendsto (fun t : ℝ => t * C) (𝓝[>] 0) (𝓝 (0*C)) from
      (tendsto_nhdsWithin_of_tendsto_nhds (f := fun t : ℝ => t) tendsto_id).mul_const C)
  obtain ⟨t,ht,htc⟩ := (eventually_mem_nhdsWithin.and
    (ht0.eventually (gt_mem_nhds he))).exists
  change 0 < t at ht
  change t*C < ε at htc
  filter_upwards [ha.eventually (lt_mem_nhds (show D-t*ε < D by
    linarith [mul_pos ht he]))] with n hn
  change D - t*ε < A n at hn
  rw [Real.dist_eq,abs_lt]
  constructor
  · exact (mul_lt_mul_iff_right₀ ht).mp (by nlinarith [hb n t,mul_lt_mul_of_pos_left htc ht])
  · exact (mul_lt_mul_iff_right₀ ht).mp (by nlinarith [hb n (-t),mul_lt_mul_of_pos_left htc ht])

theorem weak_tests {μ ν : Measure ℂ} {U V f : ℂ → ℝ} {B : ℝ}
    (r : Regular μ U) (s : Regular ν V)
    (hf : Continuous f) (hp : ∀ z, 0 < f z) (hB : 0 ≤ B)
    (hall : ∀ q, Continuous q → objY μ ν f q ≤ B) :
    ∃ q : ℕ → ℂ → ℝ, (∀ n, Continuous (q n)) ∧ (∀ n, quadY μ f (q n) ≤ B) ∧
      ∀ g : ℂ → ℝ, Continuous g → Tendsto (fun n => ∫ z, q n z * g z ∂μ) atTop
        (𝓝 (∫ z, g z ∂ν)) := by
  let S := {x | ∃ p : ℂ → ℝ, Continuous p ∧ objY μ ν f p = x}
  have hn : S.Nonempty := ⟨_,fun _ => 0,continuous_const,rfl⟩
  have hu : BddAbove S := by
    refine ⟨B,?_⟩
    rintro x ⟨p,hp',rfl⟩
    exact hall p hp'
  obtain ⟨u,_,ht,hm⟩ := exists_seq_tendsto_sSup hn hu
  choose p hpc he using hm
  choose q hqc hqb hq using fun n => adjust_quad hB hall (hpc n)
  have hsup (a : ℂ → ℝ) (ha : Continuous a) : objY μ ν f a ≤ sSup S :=
    le_csSup hu ⟨a,ha,rfl⟩
  have hlim : Tendsto (fun n => objY μ ν f (q n)) atTop (𝓝 (sSup S)) := by
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le ht tendsto_const_nhds
      (fun n => (he n).ge.trans (hq n)) (fun n => hsup _ (hqc n))
  refine ⟨q,hqc,hqb,?_⟩
  intro g hg
  let h := fun z => g z / f z
  have hc : Continuous h := hg.div hf fun z => (hp z).ne'
  have hk (z : ℂ) : h z * f z = g z := div_mul_cancel₀ _ (hp z).ne'
  refine first_variation_seq (C := quadY μ f h) hlim ?_
  intro n t
  have he' := hsup (fun z => q n z + t * h z) (by fun_prop)
  rw [obj_step r s hf (hqc n) hc] at he'
  simpa only [mul_assoc,hk] using he'

end ECover
end

end

section

/- Symmetric integration of the first variation kernel. -/
open MeasureTheory Set Filter Topology Metric Real
noncomputable section
namespace ECover

def mixY (μ : Measure ℂ) (p : ℂ → ℝ) (z : ℂ) := ∫ w, p w * slopeY (z-w) ∂μ

variable {μ ν : Measure ℂ} {U V p q : ℂ → ℝ}

theorem int_mixY (r : Regular μ U) (hp : Continuous p) (z : ℂ) :
    Integrable (fun w => p w * slopeY (z-w)) μ := by
  let := r.prob
  exact (int_cont r.bounded hp).mul_bdd (int_slopeY μ z).aestronglyMeasurable
    (ae_of_all _ fun _ => slopeY_norm _)

theorem cont_mixY (r : Regular μ U) (hp : Continuous p) :
    Continuous (mixY μ p) := by
  let := r.prob
  let := r.na
  apply continuous_iff_continuousAt.mpr
  intro z
  unfold mixY
  apply continuousAt_of_dominated (bound := fun w => ‖p w‖)
    (Eventually.of_forall fun x => (int_mixY r hp x).aestronglyMeasurable)
    _ (int_cont r.bounded hp.norm)
  · exact (μ.ae_ne z).mono fun w h => continuousAt_const.mul (slopeY_cont_at h)
  · refine Eventually.of_forall fun x => ae_of_all _ fun w => ?_
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (slopeY_norm _)

theorem swap_mixY (r : Regular μ U) (s : Regular ν V) (hp : Continuous p)
    (hq : Continuous q) :
    (∫ z, p z * mixY ν q z ∂μ) = ∫ w, q w * mixY μ p w ∂ν := by
  let := r.prob
  let := s.prob
  have hi : Integrable (fun x : ℂ × ℂ => p x.1 * q x.2) (μ.prod ν) :=
    int_cont_prod r.bounded s.bounded (by fun_prop)
  have hm : Measurable (fun x : ℂ × ℂ => slopeY (x.1-x.2)) :=
    meas_slopeY.comp (continuous_fst.sub continuous_snd).measurable
  have hprod := hi.mul_bdd hm.aestronglyMeasurable (ae_of_all _ fun _ => slopeY_norm _)
  calc
    _ = ∫ z, ∫ w, p z * q w * slopeY (z-w) ∂ν ∂μ := by
      simp only [mixY,mul_assoc,integral_const_mul]
    _ = ∫ w, ∫ z, p z * q w * slopeY (z-w) ∂μ ∂ν :=
      integral_integral_swap hprod
    _ = _ := by
      apply integral_congr_ae
      refine ae_of_all _ fun w => ?_
      change (∫ z, p z * q w * slopeY (z-w) ∂μ) = q w * mixY μ p w
      rw [mixY,← integral_const_mul]
      exact integral_congr_ae (ae_of_all _ fun z => by dsimp; rw [slopeY_symm z w]; ring)

theorem swap_avgY (r : Regular μ U) (s : Regular ν V) (hp : Continuous p) :
    (∫ z, p z * avgY ν z ∂μ) = ∫ w, mixY μ p w ∂ν := by
  simpa only [avgY,mixY,one_mul] using
    swap_mixY r s hp (show Continuous (fun _ : ℂ => (1:ℝ)) from continuous_const)

theorem mix_bound (r : Regular μ U) (hp : Continuous p) (hq : Continuous q) :
    2 * (∫ z, p z * mixY μ q z ∂μ) ≤ quadY μ (avgY μ) p + quadY μ (avgY μ) q := by
  let := r.prob
  let := r.na
  have hc : Continuous (fun z => q z ^ 2) := by fun_prop
  have he := swap_avgY r r hc
  have hj : Integrable (fun z => p z ^ 2 * avgY μ z) μ :=
    int_cont r.bounded (by have := cont_avgY μ; fun_prop)
  have hi : Integrable (fun z => p z * mixY μ q z) μ :=
    int_cont r.bounded (hp.mul (cont_mixY r hq))
  have hk := int_cont (μ := μ) r.bounded (cont_mixY r hc)
  unfold quadY
  rw [he,← integral_add hj hk,← integral_const_mul]
  refine integral_mono (hi.const_mul _) (hj.add hk) fun z => ?_
  change 2 * (p z * mixY μ q z) ≤ p z ^ 2 * avgY μ z + mixY μ (fun w => q w ^ 2) z
  rw [mixY,avgY,mixY,← integral_const_mul,← integral_const_mul,← integral_const_mul,
    ← integral_add ((int_slopeY μ z).const_mul _) (int_mixY r hc z)]
  refine integral_mono (((int_mixY r hq z).const_mul _).const_mul _)
    (((int_slopeY μ z).const_mul _).add (int_mixY r hc z)) fun w => ?_
  dsimp
  nlinarith [mul_nonneg (sq_nonneg (p z-q w)) (slopeY_mem (z-w)).1]

end ECover
end

end

section

/- A strict test function from two successive weak limits of signed trials. -/
open MeasureTheory Set Filter Topology Metric Real
noncomputable section
namespace ECover

variable {μ ν : Measure ℂ} {U V b : ℂ → ℝ}

theorem strict_obj (r : Regular μ U) (s : Regular ν V)
    (hp : ∀ z, 0 < avgY μ z) (hb : Continuous b)
    (hz : ∀ᵐ z ∂ν, b z = 0) (hg : 0 < ∫ z, b z * avgY ν z ∂μ) :
    ∃ q, Continuous q ∧ (∫ z, avgY ν z ∂ν) < objY μ ν (avgY μ) q := by
  let := r.prob
  let := s.prob
  let := r.na
  let := s.na
  let J := ∫ z, avgY ν z ∂ν
  let G := ∫ z, b z * avgY ν z ∂μ
  let f := avgY μ
  have hf := cont_avgY μ
  have hh := cont_avgY ν
  have hj : 0 ≤ J := integral_nonneg fun z => avgY_nonneg _ _
  by_contra! h
  obtain ⟨q,hq,hbq,hw⟩ := weak_tests r s hf hp hj h
  have hlim (p : ℂ → ℝ) (hc : Continuous p) :
      2 * (∫ z, p z * avgY ν z ∂μ) ≤ quadY μ f p + J := by
    rw [swap_avgY r s hc]
    apply le_of_tendsto ((hw (mixY μ p) (cont_mixY r hc)).const_mul 2)
    refine Eventually.of_forall fun n => ?_
    rw [swap_mixY r r (hq n) hc]
    exact (mix_bound r hc (hq n)).trans (add_le_add le_rfl (hbq n))
  have hzero : (∫ z, b z * f z ∂ν) = 0 := by
    exact integral_eq_zero_of_ae (hz.mono fun z he => show b z * f z = 0 by rw [he,zero_mul])
  have htail : Tendsto (fun n => ∫ z, q n z * b z * f z ∂μ) atTop (𝓝 0) := by
    have he := hw (fun z => b z * f z) (hb.mul hf)
    rw [hzero] at he
    simpa only [mul_assoc] using he
  have hineq (t : ℝ) : 2 * (J + t*G) ≤ J + 2*t*0 + t^2 * quadY μ f b + J := by
    apply le_of_tendsto_of_tendsto (((hw _ hh).add_const (t*G)).const_mul 2)
      ((((htail.const_mul (2*t)).const_add J).add_const (t^2 * quadY μ f b)).add_const J)
    refine Eventually.of_forall fun n => ?_
    have hr := hlim (fun z => q n z + t * b z) (by fun_prop)
    rw [lin_step r hh (hq n) hb,quad_step r hf (hq n) hb] at hr
    exact hr.trans (add_le_add_left (add_le_add_left (add_le_add_left (hbq n) _) _) _)
  have he : Tendsto (fun t : ℝ => t * quadY μ f b) (𝓝[>] 0) (𝓝 0) := by
    simpa using (show Tendsto (fun t : ℝ => t * quadY μ f b) (𝓝[>] 0)
      (𝓝 (0 * quadY μ f b)) from
        (tendsto_nhdsWithin_of_tendsto_nhds (f := fun t : ℝ => t) tendsto_id).mul_const _)
  obtain ⟨t,ht,htg⟩ := (eventually_mem_nhdsWithin.and (he.eventually (gt_mem_nhds hg))).exists
  change 0 < t at ht
  change t * quadY μ f b < G at htg
  nlinarith [hineq t,mul_lt_mul_of_pos_left htg ht,show 0 < t*G from mul_pos ht hg]

end ECover
end

end

section

/- Strict positivity of the vertical variation and its cross terms. -/
open MeasureTheory Set Filter Topology Metric
noncomputable section
namespace ECover

def StrictY : Prop :=
  ∀ (ι : Type) [Fintype ι] [Nonempty ι] (A : ι → Set ℂ) (μ : Measure ℂ) (U : ℂ → ℝ),
    (∀ i, Piece (A i)) → Apart A → (0 : ℂ) ∈ ⋃ i, A i →
    Cert (⋃ i, A i) μ U (level (⋃ i, A i)) →
    Full (⋃ i, A i) U (level (⋃ i, A i)) →
    (∃ z ∈ ⋃ i, A i, z.im ≠ 0) →
    (∀ z, 0 < avgY μ z) ∧ ∀ J, Proper J →
      ∀ (ν : Measure ℂ) (V : ℂ → ℝ), Cert (Block A J) ν V (level (Block A J)) →
        0 < ∫ z, avgY (μ.restrict (Block A J)ᶜ) z ∂ν

end ECover
end

end

section

/- An equilibrium carried by a horizontal line has all its minimum points on that line. -/
open MeasureTheory Set Filter Topology Metric Real
noncomputable section
namespace ECover

variable {μ : Measure ℂ} {U : ℂ → ℝ} {K : Set ℂ} {M b : ℝ}

theorem horizontal_nearer {x w : ℂ} (hw : w.im = b) (hx : x.im ≠ b) :
    ‖(⟨x.re,b⟩ : ℂ) - w‖ < ‖x-w‖ := by
  apply (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [Complex.sq_norm,Complex.sq_norm,Complex.normSq_apply,Complex.normSq_apply]
  simp only [Complex.sub_re,Complex.sub_im,hw,sub_self,mul_zero,add_zero]
  linarith [mul_self_pos.mpr (sub_ne_zero.mpr hx)]

theorem Cert.on_line (c : Cert K μ U M) (hc : ∀ᵐ w ∂μ, w.im = b) :
    ∀ x ∈ K, x.im = b := by
  let := c.prob
  intro x hx
  by_contra hbad
  let y : ℂ := ⟨x.re,b⟩
  let d := |x.im-b|/2
  have hd : 0 < d := half_pos (abs_pos.mpr (sub_ne_zero.mpr hbad))
  have ha : ∀ᵐ w ∂μ, d < ‖x-w‖ := by
    filter_upwards [hc] with w hw
    have hi := Complex.abs_im_le_norm (x-w)
    rw [Complex.sub_im,hw] at hi
    unfold d
    exact (half_lt_self (abs_pos.mpr (sub_ne_zero.mpr hbad))).trans_le hi
  have hl : ∀ᵐ w ∂μ, cut d (y-w) < cut d (x-w) := by
    filter_upwards [hc,ha] with w hw hg
    rw [cut,cut,max_eq_right hg.le]
    exact Real.log_lt_log (hd.trans_le (le_max_left _ _))
      (max_lt hg (horizontal_nearer hw hbad))
  have hi := int_cut c.bounded hd y
  have hj := int_cut c.bounded hd x
  have hle : (fun w => cut d (y-w)) ≤ᵐ[μ] (fun w => cut d (x-w)) :=
    hl.mono fun _ h => h.le
  have hh : pot d μ x ≤ pot d μ y := by
    rw [← c.toRegular.away hd (ha.mono fun _ h => h.le),c.eq _ hx]
    exact (c.low y).trans (c.toRegular.le_pot hd y)
  have he := (integral_eq_iff_of_ae_le hi hj hle).mp
    (le_antisymm (integral_mono_ae hi hj hle) hh)
  obtain ⟨w,hw,hw'⟩ := (hl.and he).exists
  exact hw.ne hw'

theorem zero_avgY [IsFiniteMeasure μ] {x : ℂ} (h : avgY μ x = 0) :
    ∀ᵐ w ∂μ, w.im = x.im := by
  have hz := (integral_eq_zero_iff_of_nonneg
    (fun w => (slopeY_mem (x-w)).1) (int_slopeY μ x)).mp h
  filter_upwards [hz] with w hw
  by_contra hne
  have hn : x ≠ w := fun hh => hne (congrArg Complex.im hh.symm)
  have hi : (x-w).im ≠ 0 := by rw [Complex.sub_im]; exact sub_ne_zero.mpr (Ne.symm hne)
  have hp : 0 < slopeY (x-w) :=
    div_pos (sq_pos_of_ne_zero hi) (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr
      (sub_ne_zero.mpr hn)))
  exact hp.ne' hw

theorem Cert.pos_avgY (c : Cert K μ U M) (hz : (0:ℂ) ∈ K)
    (hx : ∃ z ∈ K, z.im ≠ 0) : ∀ z, 0 < avgY μ z := by
  let := c.prob
  intro z
  by_contra! hn
  have hh := c.on_line (zero_avgY (hn.antisymm (avgY_nonneg μ z)))
  obtain ⟨w,hw,hne⟩ := hx
  exact hne ((hh w hw).trans (hh _ hz).symm)

end ECover
end

end

section

/- Positive cross interactions with the omitted components. -/
open MeasureTheory Set Filter Topology Metric Real
noncomputable section
namespace ECover

-- Adapted from the real line to the complex plane.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/afb40598c4ac244daec7f6b5602b7db8f96d583d/proofs/mo-452283.lean#L189-L200 (via LTS Wiki)
private lemma frontier_closed_union {s t : Set ℂ}
    (hs : IsClosed s) (ht : IsClosed t) (hd : Disjoint s t) :
    frontier (s ∪ t) = frontier s ∪ frontier t := by
  have hi : interior (s ∪ t) = interior s ∪ interior t :=
    interior_union_of_disjoint_closure (by rwa [hs.closure_eq, ht.closure_eq])
  rw [(hs.union ht).frontier_eq, hs.frontier_eq, ht.frontier_eq, hi]
  ext x
  have hx : ¬ (x ∈ s ∧ x ∈ t) := fun h => (Set.disjoint_left.mp hd h.1) h.2
  have hsx : x ∈ interior s → x ∈ s := fun h => interior_subset h
  have htx : x ∈ interior t → x ∈ t := fun h => interior_subset h
  simp only [Set.mem_sdiff, mem_union]
  tauto

variable {K X : Set ℂ} {μ ν : Measure ℂ} {U V : ℂ → ℝ} {M N : ℝ}

theorem omitted_charge {ι : Type} [Finite ι] [Nonempty ι] {A : ι → Set ℂ}
    (hA : ∀ i, Piece (A i)) (ha : Apart A)
    (c : Cert (⋃ i, A i) μ U M) (hf : Full (⋃ i, A i) U M)
    {J : Set ι} (hJ : Proper J) : 0 < μ (Block A J)ᶜ := by
  let X := Block A J
  let Y := Block A Jᶜ
  have hx : Family X := family_block hA hJ.1
  have hy : Family Y := family_block hA hJ.2
  have hd : Disjoint X Y := by
    apply disjoint_left.mpr
    intro z hz hw
    obtain ⟨i,hi⟩ := mem_iUnion.mp hz
    obtain ⟨j,hj⟩ := mem_iUnion.mp hw
    have hne : (i : ι) ≠ (j : ι) := fun h => j.2 (h ▸ i.2)
    exact disjoint_left.mp (ha _ _ hne) hi hj
  have he : (⋃ i, A i) = X ∪ Y := by
    ext z
    constructor
    · intro hz
      obtain ⟨i,hi⟩ := mem_iUnion.mp hz
      by_cases hj : i ∈ J
      · exact Or.inl (mem_iUnion.mpr ⟨⟨i,hj⟩,hi⟩)
      · exact Or.inr (mem_iUnion.mpr ⟨⟨i,hj⟩,hi⟩)
    · rintro (hz|hz) <;> obtain ⟨i,hi⟩ := mem_iUnion.mp hz <;>
        exact mem_iUnion.mpr ⟨i.val,hi⟩
  have hu : Y ≠ univ := by
    obtain ⟨x,hx'⟩ := hx.nonempty
    intro h
    exact disjoint_left.mp hd hx' (h.symm ▸ mem_univ x)
  obtain ⟨y,hy'⟩ := nonempty_frontier_iff.mpr ⟨hy.nonempty,hu⟩
  have hm : y ∈ frontier (⋃ i, A i) := by
    rw [he,frontier_closed_union hx.compact.isClosed hy.compact.isClosed hd]
    exact Or.inr hy'
  have hsup := c.support_frontier hf (family_union hA).compact hm
  have hyx : y ∈ Xᶜ := fun h => disjoint_left.mp hd h (hy.compact.isClosed.frontier_subset hy')
  exact (Measure.mem_support_iff_forall y).mp hsup Xᶜ (hx.compact.isClosed.isOpen_compl.mem_nhds hyx)

theorem cross_avgY_pos (c : Cert K μ U M) (d : Cert X ν V N)
    (hX : IsCompact X) (hμ : 0 < μ Xᶜ)
    (hz : (0:ℂ) ∈ K) (hx : ∃ z ∈ K, z.im ≠ 0) :
    0 < ∫ z, avgY (μ.restrict Xᶜ) z ∂ν := by
  let := c.prob
  let := d.prob
  let := c.na
  have hne : NeZero (μ Xᶜ) := ⟨hμ.ne'⟩
  let ρ := μ.restrict Xᶜ
  have hi := int_cont d.bounded (cont_avgY ρ)
  have hge : 0 ≤ avgY ρ := fun z => avgY_nonneg ρ z
  by_contra! hbad
  have he := (integral_eq_zero_iff_of_nonneg hge hi).mp
    (le_antisymm hbad (integral_nonneg hge))
  obtain ⟨x,hx0⟩ := he.exists
  have hρ := zero_avgY (μ := ρ) (x := x) hx0
  have hν : ∀ᵐ z ∂ν, z.im = x.im := by
    filter_upwards [he] with z hz'
    obtain ⟨w,hw,hw'⟩ := (hρ.and (zero_avgY (μ := ρ) (x := z) hz')).exists
    exact hw'.symm.trans hw
  have hm : ∀ᵐ z ∂μ, z.im = x.im := by
    apply ae_of_ae_restrict_of_ae_restrict_compl X _ hρ
    exact (ae_restrict_mem hX.measurableSet).mono (d.on_line hν)
  obtain ⟨z,hz',hbad'⟩ := hx
  exact hbad' (((c.on_line hm) z hz').trans ((c.on_line hm) 0 hz).symm)

theorem strictY : StrictY := by
  intro ι fi ne A μ U ha hap hz c hf hx
  refine ⟨c.pos_avgY hz hx,?_⟩
  intro J hJ ν V d
  exact cross_avgY_pos c d (family_block ha hJ.1).compact
    (omitted_charge ha hap c hf hJ) hz hx

end ECover
end

end

section

/- Approximating the quadratic objective by globally Lipschitz trial functions. -/
open MeasureTheory Set Filter Topology Metric Real
open scoped NNReal
noncomputable section
namespace ECover

theorem lip_close {K : Set ℂ} (hk : IsCompact K) (hn : K.Nonempty)
    {q : ℂ → ℝ} (hq : Continuous q) {ε : ℝ} (he : 0 < ε) :
    ∃ (p : ℂ → ℝ) (L : ℝ≥0), LipschitzWith L p ∧ ∀ x ∈ K, |p x - q x| ≤ ε := by
  obtain ⟨δ,hd,hδ⟩ := Metric.uniformContinuousOn_iff_le.mp
    (hk.uniformContinuousOn_of_continuous hq.continuousOn) ε he
  obtain ⟨B,hB⟩ := hk.bddAbove_image hq.abs.continuousOn
  have hbd : ∀ x ∈ K, |q x| ≤ B := fun _ hx => hB (mem_image_of_mem _ hx)
  have hb := (abs_nonneg _).trans (hbd _ hn.some_mem)
  let L : ℝ≥0 := ⟨2*B/δ,by positivity⟩
  have hl : (0 : ℝ) ≤ L := L.coe_nonneg
  have hlδ : (L : ℝ)*δ = 2*B := div_mul_cancel₀ _ hd.ne'
  let F := fun x y : ℂ => q y + L * dist x y
  have hc (x : ℂ) : Continuous (F x) := by unfold F; fun_prop
  choose a ha hm using fun x => hk.exists_isMinOn hn (hc x).continuousOn
  let p := fun x => F x (a x)
  have hs (x y : ℂ) : p x - p y ≤ L * dist x y := by
    have hm' : F x (a x) ≤ F x (a y) := hm x (ha y)
    have ht := mul_le_mul_of_nonneg_left (dist_triangle x y (a y)) hl
    unfold p F
    unfold F at hm'
    linarith
  refine ⟨p,L,LipschitzWith.of_dist_le_mul (fun x y => ?_),?_⟩
  · rw [Real.dist_eq,abs_le]
    have h := hs y x
    rw [dist_comm y x] at h
    exact ⟨by linarith,hs x y⟩
  intro x hx
  have hu : p x ≤ q x := by
    have hm' : F x (a x) ≤ F x x := hm x hx
    simpa [p,F] using hm'
  rw [abs_of_nonpos (sub_nonpos.mpr hu)]
  unfold p F
  rcases le_total (dist x (a x)) δ with hh|hh
  · have he' := hδ x hx (a x) (ha x) hh
    rw [Real.dist_eq] at he'
    linarith [(abs_le.mp he').2,mul_nonneg hl (dist_nonneg (x := x) (y := a x))]
  · linarith [(abs_le.mp (hbd x hx)).2,(abs_le.mp (hbd _ (ha x))).1,
      mul_le_mul_of_nonneg_left hh hl]

theorem lip_pow_limit {μ : Measure ℂ} {U f q : ℂ → ℝ} {p : ℕ → ℂ → ℝ}
    (r : Regular μ U) (hf : Continuous f) (hq : Continuous q) (hp : ∀ n, Continuous (p n))
    (hh : ∀ᵐ z ∂μ, ∀ n, |p n z - q z| ≤ 1 / ((n:ℝ)+1)) (d : ℕ) :
    Tendsto (fun n => ∫ z, (p n z)^d * f z ∂μ) atTop (𝓝 (∫ z, (q z)^d * f z ∂μ)) := by
  let := r.prob
  refine tendsto_integral_of_dominated_convergence (fun z => (|q z|+1)^d * |f z|)
    (fun n => ((hp n).pow d |>.mul hf).aestronglyMeasurable)
    (int_cont r.bounded (by fun_prop)) ?_ ?_
  · intro n
    filter_upwards [hh] with z hz
    have hn : 1 / ((n:ℝ)+1) ≤ 1 := div_le_self zero_le_one (by simp)
    have hu : |p n z| ≤ |q z| + 1 := by
      linarith [abs_sub_abs_le_abs_sub (p n z) (q z), hz n]
    rw [Real.norm_eq_abs, abs_mul, abs_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hu _) (abs_nonneg _)
  · filter_upwards [hh] with z hz
    have hc : Tendsto (fun n => p n z) atTop (𝓝 (q z)) := by
      apply tendsto_iff_dist_tendsto_zero.mpr
      simp only [Real.dist_eq]
      exact squeeze_zero (fun _ => abs_nonneg _) hz tendsto_one_div_add_atTop_nhds_zero_nat
    exact (hc.pow d).mul_const _

theorem lip_obj {μ ν : Measure ℂ} {U V f q : ℂ → ℝ} {B : ℝ}
    (r : Regular μ U) (s : Regular ν V) (hf : Continuous f) (hq : Continuous q)
    (h : B < objY μ ν f q) :
    ∃ (p : ℂ → ℝ) (L : ℝ≥0), LipschitzWith L p ∧ B < objY μ ν f p := by
  let := r.prob
  obtain ⟨R,hR⟩ := r.bounded
  obtain ⟨S,hS⟩ := s.bounded
  let K := closedBall (0 : ℂ) (max R S)
  have hm : ∀ᵐ z ∂μ, z ∈ K := ae_closedBall (hR.mono fun _ hz => hz.trans (le_max_left _ _))
  have hn : ∀ᵐ z ∂ν, z ∈ K := ae_closedBall (hS.mono fun _ hz => hz.trans (le_max_right _ _))
  have hk : IsCompact K := isCompact_closedBall _ _
  choose p L hp he using fun n : ℕ =>
    lip_close hk (show K.Nonempty from hm.exists) hq (by positivity : 0 < 1/((n:ℝ)+1))
  have hc (n : ℕ) := (hp n).continuous
  have h1 := lip_pow_limit (p := p) s hf hq hc (hn.mono fun z hz n => he n z hz) 1
  have h2 := lip_pow_limit (p := p) r hf hq hc (hm.mono fun z hz n => he n z hz) 2
  simp only [pow_one] at h1
  have ht : Tendsto (fun n => objY μ ν f (p n)) atTop (𝓝 (objY μ ν f q)) :=
    (h1.const_mul 2).sub h2
  obtain ⟨n,hne⟩ := (ht.eventually (lt_mem_nhds h)).exists
  exact ⟨p n,L n,hp n,hne⟩

end ECover
end

end

section

/- Every proper subfamily admits a Lipschitz trial with a strict margin. -/
open MeasureTheory Set Filter Topology Metric Real
open scoped NNReal
noncomputable section
namespace ECover

variable {ι : Type} [Finite ι] {A : ι → Set ℂ} {μ ν : Measure ℂ} {U V : ℂ → ℝ}
  {J : Set ι} {M N : ℝ}

theorem block_trial (ha : ∀ i, Piece (A i)) (hd : Apart A)
    (c : Cert (⋃ i, A i) μ U M) (hJ : Proper J) (d : Cert (Block A J) ν V N)
    (hp : ∀ z, 0 < avgY μ z)
    (hg : 0 < ∫ z, avgY (μ.restrict (Block A J)ᶜ) z ∂ν) :
    ∃ (p : ℂ → ℝ) (L : ℝ≥0), LipschitzWith L p ∧
      (∫ z, avgY ν z ∂ν) < objY μ ν (avgY μ) p := by
  let := c.prob
  let := c.na
  let X := Block A J
  let Y := Block A Jᶜ
  have hx : IsClosed X := (family_block ha hJ.1).compact.isClosed
  have hy : IsClosed Y := (family_block ha hJ.2).compact.isClosed
  have hdis : Disjoint X Y := by
    rw [disjoint_left]
    intro z h h'
    obtain ⟨i,hi⟩ := mem_iUnion.mp h
    obtain ⟨j,hj⟩ := mem_iUnion.mp h'
    have hne : (i : ι) ≠ (j : ι) := fun h => j.2 (h ▸ i.2)
    exact disjoint_left.mp (hd _ _ hne) hi hj
  obtain ⟨b,hb0,hb1,_⟩ := exists_continuous_zero_one_of_isClosed hx hy hdis
  have he : mixY μ b = avgY (μ.restrict Xᶜ) := by
    ext z
    rw [mixY,avgY,← integral_indicator hx.measurableSet.compl]
    apply integral_congr_ae
    filter_upwards [c.onK] with w hw
    by_cases hi : w ∈ X
    · rw [show b w = 0 from hb0 hi,zero_mul,indicator_of_notMem (notMem_compl_iff.mpr hi)]
    · have hw' : w ∈ Y := by
        obtain ⟨i,hi'⟩ := mem_iUnion.mp hw
        exact mem_iUnion.mpr ⟨⟨i,fun hj => hi (mem_iUnion.mpr ⟨⟨i,hj⟩,hi'⟩)⟩,hi'⟩
      rw [show b w = 1 from hb1 hw',one_mul,indicator_of_mem (show w ∈ Xᶜ from hi)]
  have hgap : 0 < ∫ z, b z * avgY ν z ∂μ := by
    rw [swap_avgY c.toRegular d.toRegular b.continuous,he]
    exact hg
  obtain ⟨q,hq,hobj⟩ := strict_obj c.toRegular d.toRegular hp b.continuous
    (d.onK.mono fun _ h => hb0 h) hgap
  exact lip_obj c.toRegular d.toRegular (cont_avgY μ) hq hobj

end ECover
end

end

section

/- Geometric statement for the enlargement of compressed continua. -/
open MeasureTheory Set Filter Topology Metric
noncomputable section
namespace ECover

def Sublevel : Prop :=
  ∀ (ι : Type) [Fintype ι] [Nonempty ι] (A : ι → Set ℂ) (μ : Measure ℂ) (U : ℂ → ℝ),
    (∀ i, Piece (A i)) → Apart A → (0 : ℂ) ∈ ⋃ i, A i →
    Cert (⋃ i, A i) μ U (level (⋃ i, A i)) →
    Full (⋃ i, A i) U (level (⋃ i, A i)) →
    ∃ R : ℝ, 0 ≤ R ∧ ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ (S : ℂ → ℝ) (L : ℝ),
      Continuous S → L ≤ level (⋃ i, A i) →
      (∀ z, |S (press t z) - U z| ≤ 2*t) →
      (∀ z ∈ ⋃ i, A i, S (press t z) < L) →
      ∃ B : ι → Set ℂ, (∀ i, Piece (B i)) ∧
        (∀ i, press t '' A i ⊆ B i) ∧
        (∀ i, ∀ z ∈ B i, S z ≤ L) ∧
        (∀ i, ∀ z ∈ frontier (B i), S z = L) ∧
        (∀ i, ∀ z ∈ B i, ‖z‖ ≤ R)

end ECover
end

end

section

/- Compact continua between the open and closed sublevels, with explicit frontier control. -/
open MeasureTheory Set Filter Topology Metric
noncomputable section
namespace ECover

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/afb40598c4ac244daec7f6b5602b7db8f96d583d/proofs/mo-188420.lean#L508-L523 (via LTS Wiki)
lemma frontier_component_subset {α : Set ℂ} (hα : IsClosed α) {p : ℂ} (_hp : p ∈ αᶜ) :
    frontier (connectedComponentIn (αᶜ) p) ⊆ α := by
  have hopen : IsOpen (connectedComponentIn (αᶜ) p) :=
    hα.isOpen_compl.connectedComponentIn
  intro z hz
  by_contra hz_not
  have hz_mem : z ∈ αᶜ := hz_not
  have hopen_z : IsOpen (connectedComponentIn (αᶜ) z) := hα.isOpen_compl.connectedComponentIn
  have hz_in_cl : z ∈ closure (connectedComponentIn (αᶜ) p) := hz.1
  have hne : (connectedComponentIn (αᶜ) z ∩ connectedComponentIn (αᶜ) p).Nonempty :=
    mem_closure_iff.mp hz_in_cl _ hopen_z (mem_connectedComponentIn hz_mem)
  obtain ⟨w, hwz, hwp⟩ := hne
  have heq : connectedComponentIn (αᶜ) z = connectedComponentIn (αᶜ) p :=
    (connectedComponentIn_eq hwz).trans (connectedComponentIn_eq hwp).symm
  have hz_in_U : z ∈ connectedComponentIn (αᶜ) p := heq ▸ mem_connectedComponentIn hz_mem
  exact hz.2 (hopen.interior_eq.symm ▸ hz_in_U)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/afb40598c4ac244daec7f6b5602b7db8f96d583d/proofs/mo-307121.lean#L7-L11 (via LTS Wiki)
theorem frontier_union_fin {ι : Type*} [Finite ι] (A : ι → Set ℂ) :
    frontier (⋃ i, A i) ⊆ ⋃ i, frontier (A i) := by
  intro x hx
  obtain ⟨i, hi⟩ := mem_iUnion.mp ((closure_iUnion_of_finite A) ▸ hx.1)
  exact mem_iUnion.mpr ⟨i, hi, fun h => hx.2 (interior_mono (subset_iUnion A i) h)⟩

theorem block_frontier {ι : Type} [Finite ι] {B : ι → Set ℂ}
    (_hp : ∀ i, Piece (B i)) (S : Set ι) :
    frontier (Block B S) ⊆ ⋃ i : S, frontier (B i) :=
  frontier_union_fin (fun i : S => B i)

theorem sublevel_piece {S : ℂ → ℝ} {L R : ℝ} {A : Set ℂ} (ha : Piece A)
    (hc : Continuous S) (hin : ∀ z ∈ A, S z < L)
    (hb : ∀ z, S z ≤ L → ‖z‖ ≤ R) :
    ∃ B : Set ℂ, Piece B ∧ A ⊆ B ∧ (∀ z ∈ B, S z ≤ L) ∧
        (∀ z ∈ frontier B, S z = L) ∧ ∀ z ∈ B, ‖z‖ ≤ R := by
  let F := {z | L ≤ S z}
  have hf : IsClosed F := isClosed_le continuous_const hc
  have hsub : A ⊆ Fᶜ := fun z hz => not_le.mpr (hin z hz)
  obtain ⟨x,hx⟩ := ha.2.1.nonempty
  let C := connectedComponentIn Fᶜ x
  have hC : IsConnected C := isConnected_connectedComponentIn_iff.mpr (hsub hx)
  have hAC : A ⊆ C := ha.2.1.isPreconnected.subset_connectedComponentIn hx hsub
  have hBC : A ⊆ closure C := hAC.trans subset_closure
  have he : closure C ⊆ {z | S z ≤ L} := by
    apply closure_minimal _ (isClosed_le hc continuous_const)
    intro z hz
    have hn : ¬ L ≤ S z := connectedComponentIn_subset _ _ hz
    exact (lt_of_not_ge hn).le
  have hr : ∀ z ∈ closure C, ‖z‖ ≤ R := fun z hz => hb z (he hz)
  have hcomp : IsCompact (closure C) :=
    (isCompact_closedBall (0 : ℂ) R).of_isClosed_subset isClosed_closure fun z hz => by
      simpa only [mem_closedBall,dist_zero_right] using hr z hz
  refine ⟨closure C, ⟨hcomp,hC.closure,ha.2.2.mono hBC⟩,hBC,fun _ hz => he hz,?_,hr⟩
  intro z hz
  exact le_antisymm (he (isClosed_closure.frontier_subset hz))
    (frontier_component_subset hf (hsub hx) (frontier_closure_subset hz))

theorem sublevel : Sublevel := by
  intro ι fi ne A μ U hA _ _ c _
  obtain ⟨R,hR⟩ := (c.toRegular.isCompact_le (level (⋃ i, A i)+1)).isBounded.subset_closedBall 0
  refine ⟨max 0 R, le_max_left _ _, ?_⟩
  filter_upwards [self_mem_nhdsWithin,
    eventually_nhdsWithin_of_eventually_nhds (ge_mem_nhds (by norm_num : (0:ℝ) < 1/2))]
    with t ht0 ht
  intro S L hS hL hclose hin
  have hbound : ∀ z, S z ≤ L → ‖z‖ ≤ max 0 R := by
    intro z hz
    obtain ⟨y,rfl⟩ := press_onto ht z
    have hu : U y ≤ level (⋃ i, A i)+1 := by linarith [(abs_le.mp (hclose y)).1]
    have hy : ‖y‖ ≤ R := by
      simpa only [mem_closedBall, dist_zero_right] using
        hR (show y ∈ {w | U w ≤ level (⋃ i, A i)+1} from hu)
    exact (press_hi (le_of_lt ht0) ht y).trans (hy.trans (le_max_right _ _))
  have hi : ∀ i, ∀ z ∈ press t '' A i, S z < L := by
    rintro i _ ⟨z,hz,rfl⟩
    exact hin z (mem_iUnion.mpr ⟨i,hz⟩)
  choose B hb hc hd he hf using fun i =>
    sublevel_piece ((hA i).map (cont_press t) (press_inj ht)) hS (hi i) hbound
  exact ⟨B,hb,hc,hd,he,hf⟩

end ECover
end

end

section

/- Recover the new level, exterior potential and centroid from the boundary data. -/
open MeasureTheory Set Filter Topology Metric Real Bornology
noncomputable section
namespace ECover

variable {X : Set ℂ} {σ ω : Measure ℂ} {S W : ℂ → ℝ} {N L : ℝ}

theorem boundary_cert (r : Regular σ S) (c : Cert X ω W N) (hx : IsCompact X)
    (he : ∀ᵐ z ∂σ, z ∈ X) (hs : ∀ z ∈ frontier X, S z = L) :
    N = L ∧ (∀ z ∉ X, W z = S z) ∧ cen ω = cen σ := by
  let := r.prob
  let := c.prob
  have hn : N = L := calc
    N = ∫ z, W z ∂σ := (integral_eq_const (he.mono fun z hz => c.eq z hz)).symm
    _ = ∫ z, S z ∂ω := c.toRegular.mutual r
    _ = L := integral_eq_const ((c.frontier hx).mono fun z hz => hs z hz)
  have ho := c.toRegular.eq_exterior r hx c.onK he
    (fun z hz => (c.eq z (hx.isClosed.frontier_subset hz)).trans (hn.trans (hs z hz).symm))
  exact ⟨hn,ho,moment _ _ _ _ c.toRegular r
    ((show ∀ᶠ z in cobounded ℂ, z ∉ X from isBounded_def.mp hx.isBounded).mono ho)⟩

variable {ι : Type} {A B : ι → Set ℂ} {t : ℝ}

theorem press_union (hi : ∀ i, press t '' A i ⊆ B i) :
    press t '' (⋃ i, A i) ⊆ ⋃ i, B i := by
  rw [image_iUnion]
  exact iUnion_mono hi

theorem press_block (hi : ∀ i, press t '' A i ⊆ B i) (J : Set ι) :
    press t '' Block A J ⊆ Block B J :=
  press_union (A := fun i : J => A i) (B := fun i : J => B i) fun i => hi i

theorem block_sub (A : ι → Set ℂ) (J : Set ι) : Block A J ⊆ ⋃ i, A i :=
  iUnion_subset fun i : J => subset_iUnion A i

theorem union_boundary [Finite ι] {P : ℂ → Prop} (h : ∀ i, ∀ z ∈ frontier (B i), P z) :
    ∀ z ∈ frontier (⋃ i, B i), P z := by
  intro z hz
  obtain ⟨i,hi⟩ := mem_iUnion.mp (frontier_union_fin B hz)
  exact h i z hi

end ECover
end

end

section

/- Joint constraints for a family after compression and enlargement. -/
open MeasureTheory Set Filter Topology Metric Real
noncomputable section
namespace ECover

structure Expansion {ι : Type} (A : ι → Set ℂ) (μ : Measure ℂ) (R e t : ℝ) where
  B : ι → Set ℂ
  pieces : ∀ i, Piece (B i)
  image : ∀ i, press t '' A i ⊆ B i
  S : ℂ → ℝ
  reg : Regular (μ.map (press t)) S
  ω : Measure ℂ
  W : ℂ → ℝ
  cert : Cert (⋃ i, B i) ω W (level (⋃ i, B i))
  drop : level (⋃ i, B i) < level (⋃ i, A i)
  center : (cen ω).re = (cen μ).re
  bound : ∀ z, |W z - S z| ≤ 2*t
  large : ∀ z, R < ‖z‖ → W z = S z
  edge : ∀ i, ∀ z ∈ frontier (B i), W z = S z
  variation : ∀ z ∈ ⋃ i, A i, |(W (press t z) - S (press t z)) - t * (avgY μ z - e)| ≤ t^2

variable {ι : Type} [Fintype ι] [Nonempty ι] {A B : ι → Set ℂ} {μ : Measure ℂ}
  {U S : ℂ → ℝ} {R e t : ℝ}

theorem build_expansion (ha : ∀ i, Piece (A i))
    (c : Cert (⋃ i, A i) μ U (level (⋃ i, A i)))
    (he : 0 < e) (ht : 0 < t) (ht' : t ≤ 1/2) (s : Pressed μ U t S)
    (hb : ∀ i, Piece (B i)) (hi : ∀ i, press t '' A i ⊆ B i)
    (hl : ∀ i, ∀ z ∈ B i, S z ≤ level (⋃ j, A j) - e*t)
    (hs : ∀ i, ∀ z ∈ frontier (B i), S z = level (⋃ j, A j) - e*t)
    (hr : ∀ i, ∀ z ∈ B i, ‖z‖ ≤ R) : Nonempty (Expansion A μ R e t) := by
  have hv := family_union hb
  obtain ⟨ω,W,d⟩ := hv.cert existence_proof
  have him := (ae_image (family_union ha).compact c.onK (cont_press t)).mono
    (fun _ h => press_union hi h)
  obtain ⟨hn,ho,hcen⟩ := boundary_cert s.reg d hv.compact him (union_boundary hs)
  have hdrop : level (⋃ i, B i) < level (⋃ i, A i) := by rw [hn]; linarith [mul_pos he ht]
  refine ⟨⟨B,hb,hi,S,s.reg,ω,W,d,hdrop,by rw [hcen,cen_press c.toRegular],?_,?_,?_,?_⟩⟩
  · intro z
    by_cases hz : z ∈ ⋃ i, B i
    · have hle : S z ≤ level (⋃ i, B i) := by
        rw [hn]
        obtain ⟨i,hi'⟩ := mem_iUnion.mp hz
        exact hl i z hi'
      rw [d.eq z hz,abs_of_nonneg (sub_nonneg.mpr hle)]
      obtain ⟨x,rfl⟩ := press_onto ht' z
      linarith [c.low x,(abs_le.mp (s.bound x)).1]
    · rw [ho z hz,sub_self,abs_zero]
      positivity
  · intro z h
    apply ho
    intro hz
    obtain ⟨i,hi'⟩ := mem_iUnion.mp hz
    exact h.not_ge (hr i z hi')
  · intro i z hz
    have hzb := subset_iUnion B i ((hb i).1.isClosed.frontier_subset hz)
    rw [d.eq z hzb,hn,hs i z hz]
  · intro z hz
    have hzb := press_union hi (mem_image_of_mem _ hz)
    have hv' := s.taylor z
    rw [c.eq z hz] at hv'
    rw [d.eq _ hzb,hn]
    convert hv' using 1
    rw [← abs_neg (S _ - _ + _)]
    congr 1
    ring

theorem expansions (ha : ∀ i, Piece (A i)) (hd : Apart A) (hz : (0:ℂ) ∈ ⋃ i, A i)
    (c : Cert (⋃ i, A i) μ U (level (⋃ i, A i)))
    (hf : Full (⋃ i, A i) U (level (⋃ i, A i))) (hp : ∀ z, 0 < avgY μ z) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ᶠ e in 𝓝[>] (0:ℝ), ∀ᶠ t in 𝓝[>] (0:ℝ),
      Nonempty (Expansion A μ R e t) := by
  let := c.prob
  let := c.na
  have hK := family_union ha
  obtain ⟨x,_,hmin⟩ := hK.compact.exists_isMinOn hK.nonempty (cont_avgY μ).continuousOn
  obtain ⟨R,hR,hg⟩ := sublevel ι A μ U ha hd hz c hf
  refine ⟨R,hR,?_⟩
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (hp x))]
    with e he he'
  have he0 : 0 < avgY μ x - e := sub_pos.mpr he'
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds he0),
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num : (0:ℝ) < 1/2)),hg]
    with t ht hte ht' hgt
  change 0 < t at ht
  change 0 < e at he
  have hts : t ≤ 1/2 := le_of_lt ht'
  obtain ⟨V,hv⟩ := c.toRegular.pressed ht.le hts
  have hi : ∀ z ∈ ⋃ i, A i, V (press t z) < level (⋃ i, A i) - e*t := by
    intro z hzk
    have hle : avgY μ x ≤ avgY μ z := hmin hzk
    have hlt : t < avgY μ z - e := lt_of_lt_of_le hte (sub_le_sub hle le_rfl)
    have heq := (abs_le.mp (hv.taylor z)).2
    rw [c.eq z hzk] at heq
    nlinarith [mul_lt_mul_of_pos_left hlt ht]
  obtain ⟨B,hb,him,hl,hs,hr⟩ := hgt V _ hv.reg.cont
    (sub_le_self _ (mul_pos he ht).le) hv.bound hi
  exact build_expansion ha c he ht hts hv hb him hl hs hr

end ECover
end

end

section

/- Jointly continuous lower estimates for the two terms of a fixed trial function. -/
open MeasureTheory Set Filter Topology Metric Real
noncomputable section
namespace ECover

variable {μ ν : Measure ℂ} {U V p f u : ℂ → ℝ} {e t : ℝ}

def trialLower (p f : ℂ → ℝ) (a : ℝ × ℝ) (z : ℂ) : ℝ :=
  p (press a.2 z) * (f z - a.1) - |p (press a.2 z)| * a.2

def trialUpper (p f : ℂ → ℝ) (a : ℝ × ℝ) (z : ℂ) : ℝ :=
  p (press a.2 z) ^ 2 * (f z - a.1 + a.2)

def trialObjective (μ ν : Measure ℂ) (p f : ℂ → ℝ) (a : ℝ × ℝ) : ℝ :=
  2 * (∫ z, trialLower p f a z ∂ν) - ∫ z, trialUpper p f a z ∂μ

theorem continuous_trial_int (r : Regular μ U) {F : ℝ × ℝ → ℂ → ℝ}
    (hf : Continuous (Function.uncurry F)) :
    Continuous (fun a => ∫ z, F a z ∂μ) := by
  let := r.prob
  obtain ⟨R,hR⟩ := r.bounded
  have hc := continuous_parametric_integral_of_continuous (μ := μ) hf
    (isCompact_closedBall (0 : ℂ) R)
  rw [Measure.restrict_eq_self_of_ae_mem (ae_closedBall hR)] at hc
  exact hc

theorem continuous_trial (r : Regular μ U) (s : Regular ν V)
    (hp : Continuous p) (hf : Continuous f) : Continuous (trialObjective μ ν p f) := by
  have h1 : Continuous (Function.uncurry (trialLower p f)) := by
    unfold Function.uncurry trialLower press
    fun_prop
  have h2 : Continuous (Function.uncurry (trialUpper p f)) := by
    unfold Function.uncurry trialUpper press
    fun_prop
  exact (continuous_const.mul (continuous_trial_int s h1)).sub (continuous_trial_int r h2)

theorem trial_zero (μ ν : Measure ℂ) (f p : ℂ → ℝ) :
    trialObjective μ ν p f (0,0) = objY μ ν f p := by
  simp [trialObjective,trialLower,trialUpper,press,objY,quadY]

theorem trial_lower_ineq {a b y : ℝ} (h : |y - t*b| ≤ t^2) :
    t * (a*b - |a| * t) ≤ a*y := by
  have hb := mul_le_mul_of_nonneg_left h (abs_nonneg a)
  rw [← abs_mul] at hb
  linarith only [(abs_le.mp hb).1]

theorem trial_upper_ineq {a b y : ℝ} (h : |y - t*b| ≤ t^2) :
    a^2*y ≤ t * (a^2*(b+t)) := by
  linarith only [mul_le_mul_of_nonneg_left (abs_le.mp h).2 (sq_nonneg a)]

theorem trial_map_lower (s : Regular ν V) (hp : Continuous p) (hf : Continuous f)
    (hu : Continuous u) (h : ∀ᵐ z ∂ν, |u (press t z) - t * (f z - e)| ≤ t^2) :
    t * (∫ z, trialLower p f (e,t) z ∂ν) ≤ ∫ z, p z * u z ∂ν.map (press t) := by
  let := s.prob
  rw [← integral_const_mul, integral_map (cont_press t).measurable.aemeasurable
    (show AEStronglyMeasurable (fun z => p z * u z) _ from
      (hp.mul hu).aestronglyMeasurable)]
  have hc : Continuous (trialLower p f (e,t)) := by
    unfold trialLower press
    fun_prop
  apply integral_mono_ae ((int_cont s.bounded hc).const_mul t)
    (int_cont s.bounded ((hp.mul hu).comp (cont_press t)))
  filter_upwards [h] with z hz
  exact trial_lower_ineq (a := p (press t z)) hz

theorem trial_map_upper (r : Regular μ U) (hp : Continuous p) (hf : Continuous f)
    (hu : Continuous u) (h : ∀ᵐ z ∂μ, |u (press t z) - t * (f z - e)| ≤ t^2) :
    (∫ z, p z ^ 2 * u z ∂μ.map (press t)) ≤ t * ∫ z, trialUpper p f (e,t) z ∂μ := by
  let := r.prob
  rw [← integral_const_mul, integral_map (cont_press t).measurable.aemeasurable
    (show AEStronglyMeasurable (fun z => p z ^ 2 * u z) _ from
      ((hp.pow 2).mul hu).aestronglyMeasurable)]
  have hc : Continuous (trialUpper p f (e,t)) := by
    unfold trialUpper press
    fun_prop
  apply integral_mono_ae (int_cont r.bounded (((hp.pow 2).mul hu).comp (cont_press t)))
    ((int_cont r.bounded hc).const_mul t)
  filter_upwards [h] with z hz
  exact trial_upper_ineq (a := p (press t z)) hz

theorem press_trial (r : Regular μ U) (s : Regular ν V) (hp : Continuous p) (C : ℝ)
    (h : (∫ z, avgY ν z ∂ν) < objY μ ν (avgY μ) p) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ u : ℂ → ℝ,
      Continuous u →
      (∀ᵐ z ∂μ, |u (press t z) - t * (avgY μ z - e)| ≤ t^2) →
      (∀ᵐ z ∂ν, |u (press t z) - t * (avgY μ z - e)| ≤ t^2) →
      t * (∫ z, avgY ν z ∂ν) + C * t^2 ≤
        2 * (∫ z, p z * u z ∂ν.map (press t)) - (∫ z, p z ^ 2 * u z ∂μ.map (press t)) := by
  let := r.prob
  let := r.na
  have hf := cont_avgY μ
  have he : ∀ᶠ a : ℝ × ℝ in 𝓝 (0,0), (∫ z, avgY ν z ∂ν) + C*a.2 <
      trialObjective μ ν p (avgY μ) a := by
    apply (isOpen_lt (continuous_const.add (continuous_const.mul continuous_snd))
      (continuous_trial r s hp hf)).mem_nhds
    simpa [trial_zero] using h
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds he.curry_nhds] with e he'
  filter_upwards [self_mem_nhdsWithin,eventually_nhdsWithin_of_eventually_nhds he'] with t ht ht'
  intro u hu hm hn
  have hs : (∫ z, avgY ν z ∂ν) + C*t ≤ trialObjective μ ν p (avgY μ) (e,t) := ht'.le
  unfold trialObjective at hs
  linarith only [mul_le_mul_of_nonneg_left hs (le_of_lt (show 0 < t from ht)),
    trial_map_lower s hp hf hu hn, trial_map_upper r hp hf hu hm]

end ECover
end

end

section

/- Compactly supported real tests, integration on the plane, and bounded displacement kernels. -/
open MeasureTheory Set Filter Topology Metric Real
open scoped NNReal ENNReal
noncomputable section

namespace ECover.Shift

def Local (f : ℂ → ℝ) : Prop := ∃ R : ℝ, ∀ z : ℂ, R < ‖z‖ → f z = 0

variable {f g : ℂ → ℝ} {μ : Measure ℂ} {R h : ℝ}

theorem Local.integrable (h : Local f) (hf : Continuous f) : Integrable f volume := by
  obtain ⟨R,hR⟩ := h
  have hi : IntegrableOn f (closedBall (0 : ℂ) R) volume :=
    hf.continuousOn.integrableOn_compact (isCompact_closedBall _ _)
  apply hi.integrable_of_forall_notMem_eq_zero
  intro x hx
  exact hR x (by simpa only [mem_closedBall, dist_zero_right, not_le] using hx)

theorem Local.sub (hf : Local f) (hg : Local g) : Local (fun x => f x - g x) := by
  obtain ⟨R,hR⟩ := hf
  obtain ⟨S,hS⟩ := hg
  refine ⟨max R S, fun z hz => ?_⟩
  simp only [hR z ((le_max_left _ _).trans_lt hz), hS z ((le_max_right _ _).trans_lt hz), sub_self]

theorem Local.mul_l (hf : Local f) (p : ℂ → ℝ) : Local (fun x => p x * f x) := by
  obtain ⟨R,hR⟩ := hf
  exact ⟨R,fun z hz => by simp only [hR z hz,mul_zero]⟩

theorem Local.mul_r (hf : Local f) (p : ℂ → ℝ) : Local (fun x => f x * p x) := by
  obtain ⟨R,hR⟩ := hf
  exact ⟨R,fun z hz => by simp only [hR z hz,zero_mul]⟩

theorem int_area {R : ℝ} (h : ∀ x : ℂ, R < ‖x‖ → f x = 0) (hf : Continuous f) :
    Integrable f volume :=
  (show Local f from ⟨R,h⟩).integrable hf

theorem int_mixed [IsFiniteMeasure μ] {F : ℂ → ℂ → ℝ}
    (hb : ∃ S : ℝ, ∀ᵐ v ∂μ, ‖v‖ ≤ S)
    (hc : Continuous (Function.uncurry F))
    (ho : ∃ R : ℝ, ∀ᵐ v ∂μ, ∀ x : ℂ, R < ‖x‖ → F x v = 0) :
    Integrable (Function.uncurry F) (volume.prod μ) := by
  obtain ⟨R,hR⟩ := ho
  obtain ⟨S,hS⟩ := hb
  let B := closedBall (0 : ℂ) R ×ˢ closedBall (0 : ℂ) S
  have hi : IntegrableOn (Function.uncurry F) B (volume.prod μ) :=
    hc.continuousOn.integrableOn_compact
      ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))
  apply hi.integrable_of_ae_notMem_eq_zero
  have hs : ∀ᵐ p ∂(volume : Measure ℂ).prod μ,
      ‖p.2‖ ≤ S ∧ ∀ x : ℂ, R < ‖x‖ → F x p.2 = 0 :=
    Measure.quasiMeasurePreserving_snd.tendsto_ae.eventually (hS.and hR)
  filter_upwards [hs] with p hp
  intro hn
  apply hp.2 p.1
  by_contra! h
  exact hn ⟨by simpa using h,by simpa using hp.1⟩

theorem area_ball (R : ℝ) (hr : 0 ≤ R) :
    volume.real (closedBall (0 : ℂ) R) = R^2 * π := by
  rw [measureReal_def, Complex.volume_closedBall, ENNReal.toReal_mul,
    ENNReal.toReal_pow, ENNReal.toReal_ofReal hr, ENNReal.coe_toReal, NNReal.coe_real_pi]

end ECover.Shift
end

end

section

/- Translation and reflection identities for ring averages on the plane. -/
open MeasureTheory Set Filter Topology Metric Real
noncomputable section
namespace ECover.Shift

def avg (h : ℝ) (f : ℂ → ℝ) (x : ℂ) := ∫ z, f (x+z) ∂ringLaw 0 h

def delta (h : ℝ) (f : ℂ → ℝ) (x : ℂ) := f x - avg h f x

def form (h : ℝ) (p q : ℂ → ℝ) := ∫ x, p x * delta h q x

variable {p q : ℂ → ℝ} {μ : Measure ℂ} {h : ℝ}

theorem int_translate (h : ℝ) (hp : Continuous p) (x : ℂ) :
    Integrable (fun z => p (x+z)) (ringLaw 0 h) :=
  int_cont (ringLaw_bounded 0 h) (hp.comp (continuous_const.add continuous_id))

theorem continuous_avg (h : ℝ) (hp : Continuous p) : Continuous (avg h p) := by
  obtain ⟨R,hR⟩ := ringLaw_bounded 0 h
  have hc := continuous_parametric_integral_of_continuous (μ := ringLaw 0 h)
    (f := fun x z : ℂ => p (x+z)) (hp.comp (continuous_fst.add continuous_snd))
    (isCompact_closedBall (0 : ℂ) R)
  rw [Measure.restrict_eq_self_of_ae_mem (ae_closedBall hR)] at hc
  exact hc

theorem continuous_delta (h : ℝ) (hp : Continuous p) : Continuous (delta h p) :=
  hp.sub (continuous_avg h hp)

theorem avg_circle (h : ℝ) (hp : Continuous p) (x : ℂ) :
    avg h p x = circleAverage p x h := by
  unfold avg
  rw [integral_ringLaw (f := fun z => p (x+z)) (hp.comp (continuous_const.add continuous_id)).measurable]
  simpa only [add_comm] using
    (circleAverage_map_add_const (f := p) (c := x) (R := h))

theorem avg_neg (h : ℝ) (hp : Continuous p) :
    (∫ z, p (-z) ∂ringLaw 0 h) = ∫ z, p z ∂ringLaw 0 h := by
  rw [integral_ringLaw (f := fun z => p (-z)) (hp.comp continuous_neg).measurable,
    integral_ringLaw hp.measurable, ← circleAverage_neg_radius (f := p)]
  simp only [circleAverage_def,circleMap,zero_add,
    Complex.ofReal_neg,neg_mul]

theorem ring_norm (h : ℝ) : ∀ᵐ z ∂ringLaw 0 h, ‖z‖ = |h| := by
  filter_upwards [ringLaw_sphere 0 h] with z hz
  simpa only [mem_sphere_iff_norm,sub_zero] using hz

theorem delta_sub (h : ℝ) (hp : Continuous p) (hq : Continuous q) (x : ℂ) :
    delta h (fun y => p y - q y) x = delta h p x - delta h q x := by
  unfold delta avg
  rw [integral_sub (int_translate h hp x) (int_translate h hq x)]
  ring

theorem Local.avg_local (h : ℝ) (ht : Local p) : Local (avg h p) := by
  obtain ⟨R,hR⟩ := ht
  refine ⟨R+|h|,fun x hx => ?_⟩
  apply integral_eq_const
  filter_upwards [ring_norm h] with v hv
  have hn := norm_le_norm_sub_add x (-v)
  rw [sub_neg_eq_add,norm_neg,hv] at hn
  exact hR _ (by linarith)

theorem Local.delta_local (h : ℝ) (ht : Local p) : Local (delta h p) :=
  ht.sub (ht.avg_local h)

theorem regular_avg (hh : 0 < h) (c : Regular μ p) (x : ℂ) :
    avg h p x = pot h μ x :=
  (avg_circle h c.cont x).trans (c.circle hh x)

theorem regular_local (hh : 0 < h) (c : Regular μ p) : Local (delta h p) := by
  obtain ⟨R,hR⟩ := c.bounded
  refine ⟨R+h,fun x hx => ?_⟩
  have hs : ∀ᵐ z ∂μ, h ≤ ‖x-z‖ := by
    filter_upwards [hR] with z hz
    linarith [norm_le_norm_sub_add x z]
  rw [delta,avg_circle h c.cont,← integral_ringLaw c.cont.measurable,
    c.mean_far hh hs,sub_self]

end ECover.Shift
end

end

section

/- Elementary kernels for the mass created by averaging a logarithmic potential. -/
open MeasureTheory Set Filter Topology Metric Real
noncomputable section
namespace ECover.Shift

variable {r h : ℝ} {p : ℂ → ℝ} {μ : Measure ℂ}

def bump (h r : ℝ) (x : ℂ) := cut h x - cut r x

def mass (h r : ℝ) := ∫ x, bump h r x

theorem bump_cont (hr : 0 < r) (hh : 0 < h) : Continuous (bump h r) :=
  (continuous_cut hh).sub (continuous_cut hr)

theorem bump_nonneg (hr : 0 < r) (hrh : r ≤ h) (x : ℂ) : 0 ≤ bump h r x :=
  sub_nonneg.mpr (cut_mono hr hrh x)

theorem bump_zero (hrh : r ≤ h) {x : ℂ} (hx : h ≤ ‖x‖) : bump h r x = 0 := by
  simp only [bump,cut,max_eq_right hx,max_eq_right (hrh.trans hx),sub_self]

theorem bump_local (hrh : r ≤ h) : Local (bump h r) :=
  ⟨h,fun _ hx => bump_zero hrh hx.le⟩

theorem mass_lower (hr : 0 < r) (hh : 0 < h) (hrh : r ≤ h/2) :
    π * h^2/8 ≤ mass h r := by
  have hs := hrh.trans (half_le_self hh.le)
  let B := closedBall (0 : ℂ) (h/2)
  have hi : Integrable (B.indicator (fun _ => (1/2 : ℝ))) volume :=
    (integrableOn_const (isCompact_closedBall _ _).measure_ne_top).integrable_indicator
      measurableSet_closedBall
  have hle : B.indicator (fun _ => (1/2 : ℝ)) ≤ bump h r := by
    intro z
    by_cases hz : z ∈ B
    · rw [indicator_of_mem hz]
      have ht : ‖z‖ ≤ h/2 := by simpa [B] using hz
      have hp : 0 < max r ‖z‖ := hr.trans_le (le_max_left _ _)
      have hq : max r ‖z‖ ≤ h/2 := max_le hrh ht
      have hv : (1/2 : ℝ) ≤ log 2 := by
        linarith [one_sub_inv_le_log_of_pos (show (0:ℝ) < 2 by norm_num)]
      unfold bump cut
      rw [max_eq_left (ht.trans (half_le_self hh.le)),← log_div hh.ne' hp.ne']
      exact hv.trans (log_le_log (by norm_num) ((le_div_iff₀ hp).mpr (by linarith)))
    rw [indicator_of_notMem hz]
    exact bump_nonneg hr hs z
  have he := integral_mono hi ((bump_local hs).integrable (bump_cont hr hh)) hle
  unfold B at he
  rw [integral_indicator_const _ measurableSet_closedBall,area_ball _ (half_pos hh).le,
    smul_eq_mul] at he
  unfold mass
  linarith

end ECover.Shift
end

end

section

/- Pairing compact cutoff differences against continuous tests. -/
open MeasureTheory Set Filter Topology Metric Real
noncomputable section
namespace ECover.Shift

variable {r h : ℝ} {p U : ℂ → ℝ} {μ : Measure ℂ}

def dual (p : ℂ → ℝ) (h r : ℝ) (y : ℂ) := ∫ x, p (x+y) * bump h r x

def weight (p : ℂ → ℝ) (h r : ℝ) (μ : Measure ℂ) :=
  ∫ x, p x * (pot h μ x - pot r μ x)

theorem dual_int (hp : Continuous p) (hr : 0 < r) (hrh : r ≤ h) (y : ℂ) :
    Integrable (fun x => p (x+y) * bump h r x) volume :=
  ((bump_local hrh).mul_l _).integrable
    ((hp.comp (continuous_id.add continuous_const)).mul (bump_cont hr (hr.trans_le hrh)))

theorem dual_shift (p : ℂ → ℝ) (h r : ℝ) (y : ℂ) :
    dual p h r y = ∫ x, p x * bump h r (x-y) := by
  rw [← integral_add_right_eq_self (μ := volume) (fun x => p x * bump h r (x-y)) y]
  simp only [dual,add_sub_cancel_right]

theorem dual_mixed [IsProbabilityMeasure μ] (hb : ∃ R : ℝ, ∀ᵐ z ∂μ, ‖z‖ ≤ R)
    (hp : Continuous p) (hr : 0 < r) (hrh : r ≤ h) :
    Integrable (Function.uncurry (fun x y => p x * bump h r (x-y))) (volume.prod μ) := by
  apply int_mixed (F := fun x y => p x * bump h r (x-y)) hb ((hp.comp continuous_fst).mul
    ((bump_cont hr (hr.trans_le hrh)).comp (continuous_fst.sub continuous_snd)))
  obtain ⟨R,hR⟩ := hb
  refine ⟨R+h,?_⟩
  filter_upwards [hR] with y hy
  intro x hx
  simp only [bump_zero hrh (show h ≤ ‖x-y‖ by linarith [norm_le_norm_sub_add x y]),mul_zero]

theorem weight_dual [IsProbabilityMeasure μ] (hb : ∃ R : ℝ, ∀ᵐ z ∂μ, ‖z‖ ≤ R)
    (hp : Continuous p) (hr : 0 < r) (hrh : r ≤ h) :
    weight p h r μ = ∫ y, dual p h r y ∂μ := by
  have hi := dual_mixed hb hp hr hrh
  calc
    _ = ∫ x, ∫ y, p x * bump h r (x-y) ∂μ := by
      unfold weight
      apply integral_congr_ae
      filter_upwards with x
      rw [integral_const_mul]
      simp only [bump,pot,integral_sub (int_cut hb (hr.trans_le hrh) x) (int_cut hb hr x)]
    _ = ∫ y, (∫ x, p x * bump h r (x-y)) ∂μ := integral_integral_swap hi
    _ = _ := integral_congr_ae (Eventually.of_forall fun y => (dual_shift p h r y).symm)

theorem dual_integrable [IsProbabilityMeasure μ] (hb : ∃ R : ℝ, ∀ᵐ z ∂μ, ‖z‖ ≤ R)
    (hp : Continuous p) (hr : 0 < r) (hrh : r ≤ h) :
    Integrable (dual p h r) μ := by
  have hi := dual_mixed hb hp hr hrh
  exact hi.integral_prod_right.congr (Eventually.of_forall fun y => (dual_shift p h r y).symm)

theorem dual_one [IsProbabilityMeasure μ] (hb : ∃ R : ℝ, ∀ᵐ z ∂μ, ‖z‖ ≤ R)
    (hr : 0 < r) (hrh : r ≤ h) :
    weight (fun _ => 1) h r μ = mass h r := by
  rw [weight_dual hb continuous_const hr hrh]
  simp [dual,mass]

theorem dual_error (hp : Continuous p) (hr : 0 < r) (hrh : r ≤ h)
    (y : ℂ) {ε : ℝ}
    (hu : ∀ x : ℂ, ‖x‖ ≤ h → |p (x+y)-p y| ≤ ε) :
    |dual p h r y - p y * mass h r| ≤ ε * mass h r := by
  have hi := (bump_local hrh).integrable (bump_cont hr (hr.trans_le hrh))
  have hj := dual_int hp hr hrh y
  have hk := hi.const_mul (p y)
  unfold dual mass
  rw [← integral_const_mul,← integral_sub hj hk,← integral_const_mul]
  apply le_trans abs_integral_le_integral_abs
  apply integral_mono (hj.sub hk).abs (hi.const_mul ε)
  intro x
  change |p (x+y) * bump h r x - p y * bump h r x| ≤ ε * bump h r x
  rcases le_total ‖x‖ h with hx|hx
  · rw [← sub_mul, abs_mul, abs_of_nonneg (bump_nonneg hr hrh x)]
    exact mul_le_mul_of_nonneg_right (hu x hx) (bump_nonneg hr hrh x)
  rw [bump_zero hrh hx]
  simp

end ECover.Shift
end

end

section

/- The limit mass of cutoff differences and their action on continuous tests. -/
open MeasureTheory Set Filter Topology Metric Real
noncomputable section
namespace ECover.Shift

variable {r h : ℝ} {p U V : ℂ → ℝ} {μ ν : Measure ℂ}

theorem weight_limit (c : Regular μ U) (hp : Continuous p) (hh : 0 < h) :
    Tendsto (fun r => weight p h r μ) (𝓝[>] 0) (𝓝 (-form h p U)) := by
  let := c.prob
  have hl : Local (fun x => pot h μ x - U x) := by
    have hd := regular_local hh c
    obtain ⟨R,hR⟩ := hd
    refine ⟨R,fun z hz => ?_⟩
    have heq := hR z hz
    rw [delta,regular_avg hh c] at heq
    exact sub_eq_zero.mpr (sub_eq_zero.mp heq).symm
  have hi : Integrable (fun x => p x * (pot h μ x - U x)) volume :=
    (hl.mul_l p).integrable (hp.mul ((continuous_pot c.bounded hh).sub c.cont))
  have hm : -form h p U = ∫ x, p x * (pot h μ x - U x) := by
    rw [form, ← integral_neg]
    apply integral_congr_ae
    filter_upwards with x
    rw [delta,regular_avg hh c]
    ring
  rw [hm]
  refine tendsto_integral_filter_of_dominated_convergence
    (fun x => |p x * (pot h μ x - U x)|) ?_ ?_ hi.abs ?_
  · filter_upwards [self_mem_nhdsWithin] with r hr
    exact (hp.mul ((continuous_pot c.bounded hh).sub
      (continuous_pot c.bounded hr))).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin,
      eventually_nhdsWithin_of_eventually_nhds (ge_mem_nhds hh)] with r hr hrh
    filter_upwards with x
    have hs := pot_mono c.bounded hr hrh x
    have ht := c.le_pot hr x
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr hs),
      abs_of_nonneg (sub_nonneg.mpr (ht.trans hs))]
    exact mul_le_mul_of_nonneg_left (sub_le_sub_left ht _) (abs_nonneg _)
  · filter_upwards with x
    exact tendsto_const_nhds.mul (tendsto_const_nhds.sub (c.lim.tendsto_at x))

def unitMass (h : ℝ) (U : ℂ → ℝ) := -form h (fun _ => 1) U

theorem mass_limit (c : Regular μ U) (hh : 0 < h) :
    Tendsto (fun r => mass h r) (𝓝[>] 0) (𝓝 (unitMass h U)) := by
  let := c.prob
  apply (weight_limit c (p := fun _ => 1) continuous_const hh).congr'
  filter_upwards [self_mem_nhdsWithin,
    eventually_nhdsWithin_of_eventually_nhds (ge_mem_nhds hh)] with r hr hrh
  exact dual_one c.bounded hr hrh

theorem unitMass_lower (c : Regular μ U) (hh : 0 < h) :
    π * h^2/8 ≤ unitMass h U := by
  apply ge_of_tendsto (mass_limit c hh)
  filter_upwards [self_mem_nhdsWithin,
    eventually_nhdsWithin_of_eventually_nhds (ge_mem_nhds (half_pos hh))] with r hr hrh
  exact mass_lower hr hh hrh

theorem unitMass_pos (c : Regular μ U) (hh : 0 < h) : 0 < unitMass h U :=
  lt_of_lt_of_le (by positivity) (unitMass_lower c hh)

theorem weight_error (c : Regular μ U) (hp : Continuous p) {ε : ℝ} (he : 0 < ε) :
    ∃ δ > 0, ∀ (h r : ℝ), 0 < r → r ≤ h → h ≤ δ →
      |weight p h r μ - (∫ x, p x ∂μ) * mass h r| ≤ ε * mass h r := by
  let := c.prob
  obtain ⟨R,hR⟩ := c.bounded
  have hu := (isCompact_closedBall (0 : ℂ) (1+R)).uniformContinuousOn_of_continuous
    hp.continuousOn
  obtain ⟨δ,hd,hx⟩ := Metric.uniformContinuousOn_iff_le.mp hu ε he
  refine ⟨min δ 1,lt_min hd zero_lt_one,?_⟩
  intro h r hr hrh hh
  have hi := dual_integrable c.bounded hp hr hrh
  have hj := (int_cont c.bounded hp).mul_const (mass h r)
  rw [weight_dual c.bounded hp hr hrh,← integral_mul_const,← integral_sub hi hj]
  apply le_trans abs_integral_le_integral_abs
  have hl : ∀ᵐ y ∂μ, |dual p h r y - p y * mass h r| ≤ ε * mass h r := by
    filter_upwards [hR] with y hy
    apply dual_error hp hr hrh
    intro x hx'
    rw [← Real.dist_eq]
    apply hx
    · rw [mem_closedBall,dist_zero_right]
      linarith [norm_add_le x y,hh.trans (min_le_right _ _)]
    · rw [mem_closedBall,dist_zero_right]
      linarith
    · rw [dist_eq_norm,add_sub_cancel_right]
      exact hx'.trans (hh.trans (min_le_left _ _))
  have hb := integral_mono_ae (hi.sub hj).abs (integrable_const (ε * mass h r)) hl
  simpa only [Pi.sub_apply,integral_const,probReal_univ,one_smul] using hb

end ECover.Shift
end

end

section

/- The symmetric difference form obtained by a measure-preserving translation. -/
open MeasureTheory Set Filter Topology Metric Real
noncomputable section
namespace ECover.Shift

def planeRing (h : ℝ) : Measure (ℂ × ℂ) := volume.prod (ringLaw 0 h)

def jet (p q : ℂ → ℝ) (v : ℂ → ℂ) (w : ℂ × ℂ) :=
  p w.1 * (q w.1 - q (w.1 + v w.2))

def edge (p q : ℂ → ℝ) (w : ℂ × ℂ) :=
  (p w.1 - p (w.1+w.2)) * (q w.1 - q (w.1+w.2))

variable {p q : ℂ → ℝ} {v : ℂ → ℂ} {h : ℝ}

theorem continuous_jet (hp : Continuous p) (hq : Continuous q) (hv : Continuous v) :
    Continuous (jet p q v) := by
  unfold jet
  fun_prop

theorem jet_int (h : ℝ) (hp : Continuous p) (hq : Continuous q) (hc : Local p ∨ Local q)
    (hv : Continuous v) (hn : ∀ z, ‖v z‖ = ‖z‖) : Integrable (jet p q v) (planeRing h) := by
  apply int_mixed (F := fun x z => jet p q v (x,z)) (ringLaw_bounded 0 h)
    (continuous_jet hp hq hv)
  rcases hc with ⟨R,hR⟩|⟨R,hR⟩
  · refine ⟨R,Eventually.of_forall fun _ x hx => ?_⟩
    simp [jet,hR x hx]
  · refine ⟨R+|h|,?_⟩
    filter_upwards [ring_norm h] with z hz
    intro x hx
    have hm := norm_le_norm_sub_add x (-v z)
    rw [sub_neg_eq_add,norm_neg,hn,hz] at hm
    have hx' : R < ‖x‖ := by linarith [abs_nonneg h]
    have ha : R < ‖x+v z‖ := by linarith
    simp [jet,hR x hx',hR _ ha]

theorem jet_eq (h : ℝ) (hp : Continuous p) (hq : Continuous q) (hc : Local p ∨ Local q)
    (hv : Continuous v) (hn : ∀ z, ‖v z‖ = ‖z‖)
    (he : ∀ x, (∫ z, q (x+v z) ∂ringLaw 0 h) = avg h q x) :
    (∫ w, jet p q v w ∂planeRing h) = form h p q := by
  rw [planeRing,integral_prod _ (jet_int h hp hq hc hv hn),form]
  apply integral_congr_ae
  filter_upwards with x
  have hi : Integrable (fun z => q (x+v z)) (ringLaw 0 h) :=
    int_cont (ringLaw_bounded 0 h) (hq.comp (continuous_const.add hv))
  simp only [jet,delta]
  rw [integral_const_mul,integral_sub (integrable_const _) hi,he]
  simp

theorem shear_integral {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} {T : X → Y} {f : Y → ℝ}
    (ht : MeasurePreserving T μ ν) (hf : Integrable f ν) :
    Integrable (f ∘ T) μ ∧ (∫ x, (f ∘ T) x ∂μ) = ∫ y, f y ∂ν := by
  have hi : Integrable f (μ.map T) := ht.map_eq.symm ▸ hf
  refine ⟨(integrable_map_measure hi.aestronglyMeasurable ht.measurable.aemeasurable).mp hi,?_⟩
  exact (integral_map ht.measurable.aemeasurable hi.aestronglyMeasurable).symm.trans
    (by rw [ht.map_eq])

theorem edge_id (h : ℝ) (hp : Continuous p) (hq : Continuous q)
    (hc : Local p ∨ Local q) :
    Integrable (edge p q) (planeRing h) ∧ (∫ w, edge p q w ∂planeRing h) = 2 * form h p q := by
  let shift := fun z : ℂ × ℂ => (z.1+z.2,z.2)
  have hm : MeasurePreserving shift (planeRing h) (planeRing h) :=
    measurePreserving_add_prod volume (ringLaw 0 h)
  have hi := jet_int h hp hq hc continuous_id (fun z => rfl)
  have hj := jet_int h hp hq hc continuous_neg norm_neg
  obtain ⟨hk,hk'⟩ := shear_integral hm hj
  have he : edge p q = jet p q id + (jet p q Neg.neg) ∘ shift := by
    funext w
    simp only [edge,jet,shift,Function.comp_apply,Pi.add_apply,id_eq,add_neg_cancel_right]
    ring
  have hneg : ∀ x, (∫ z, q (x + -z) ∂ringLaw 0 h) = avg h q x :=
    fun x => avg_neg (p := fun z => q (x+z)) h (hq.comp (continuous_const.add continuous_id))
  rw [he]
  refine ⟨hi.add hk,?_⟩
  rw [integral_add' hi hk,hk',jet_eq h hp hq hc continuous_neg norm_neg hneg,
    jet_eq h hp hq hc continuous_id (fun z => rfl) (fun x => rfl),two_mul]

theorem form_symm (h : ℝ) (hp : Continuous p) (hq : Continuous q) (hc : Local p ∨ Local q) :
    form h p q = form h q p := by
  have he : edge p q = edge q p := by
    ext w
    exact mul_comm _ _
  have hl := (edge_id h hp hq hc).2
  rw [he,(edge_id h hq hp hc.symm).2] at hl
  linarith

end ECover.Shift
end

end

section

/- Positivity by monotone truncation of a function vanishing at infinity. -/
open MeasureTheory Set Filter Topology Metric Real
noncomputable section
namespace ECover.Shift

def Fades (f : ℂ → ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, ∀ x : ℂ, R < ‖x‖ → |f x| ≤ ε

variable {p q : ℂ → ℝ} {μ ν : Measure ℂ} {h ε : ℝ}

theorem fades_diff (c : Regular μ p) (d : Regular ν q) :
    Fades (fun x => p x - q x) := by
  intro ε he
  obtain ⟨A,hA⟩ := c.diff_far d he
  obtain ⟨B,hB⟩ := d.diff_far c he
  refine ⟨max A B,fun x hx => abs_le.mpr ⟨?_,hA _ ((le_max_left _ _).trans hx.le)⟩⟩
  linarith [hB x ((le_max_right _ _).trans hx.le)]

theorem Fades.sub_local (hf : Fades p) (hq : Local q) :
    Fades (fun x => p x - q x) := by
  intro ε he
  obtain ⟨A,hA⟩ := hf ε he
  obtain ⟨B,hB⟩ := hq
  refine ⟨max A B,fun x hx => ?_⟩
  simpa only [hB x ((le_max_right _ _).trans_lt hx),sub_zero] using
    hA x ((le_max_left _ _).trans_lt hx)

def trim (ε x : ℝ) := max (x-ε) 0 + min (x+ε) 0

theorem trim_mono (ε : ℝ) : Monotone (trim ε) := by
  intro a b hab
  exact add_le_add (max_le_max (sub_le_sub hab le_rfl) le_rfl)
    (min_le_min (add_le_add hab le_rfl) le_rfl)

theorem trim_small {x : ℝ} (he : 0 < ε) : |trim ε x - x| ≤ ε := by
  unfold trim
  rw [abs_le]
  rcases le_total 0 (x-ε) with hi|hi
  · rw [max_eq_left hi,min_eq_right (by linarith)]
    constructor <;> linarith
  rw [max_eq_right hi]
  rcases le_total 0 (x+ε) with hj|hj
  · rw [min_eq_right hj]
    constructor <;> linarith
  rw [min_eq_left hj]
  constructor <;> linarith

theorem Fades.trim_local (hf : Fades p) (he : 0 < ε) :
    Local (fun x => trim ε (p x)) := by
  obtain ⟨R,hR⟩ := hf ε he
  refine ⟨R,fun x hx => ?_⟩
  obtain ⟨hl,hu⟩ := abs_le.mp (hR x hx)
  simp only [trim,max_eq_right (sub_nonpos.mpr hu),min_eq_right (show 0 ≤ p x+ε by linarith),
    add_zero]

theorem form_trim (h : ℝ) (hf : Fades p) (hp : Continuous p) (he : 0 < ε) :
    0 ≤ form h (fun x => trim ε (p x)) p := by
  have ht : Continuous (fun x => trim ε (p x)) := by unfold trim; fun_prop
  apply nonneg_of_mul_nonneg_right _ (zero_lt_two (α := ℝ))
  rw [← (edge_id h ht hp (.inl (hf.trim_local he))).2]
  apply integral_nonneg
  intro w
  unfold edge
  rcases le_total (p w.1) (p (w.1+w.2)) with hl|hl
  · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (trim_mono _ hl)) (sub_nonpos.mpr hl)
  exact mul_nonneg (sub_nonneg.mpr (trim_mono _ hl)) (sub_nonneg.mpr hl)

theorem form_nonneg (hf : Fades p) (hp : Continuous p) (hd : Local (delta h p)) :
    0 ≤ form h p p := by
  have hc := continuous_delta h hp
  have hi := hd.integrable hc
  have hj : Integrable (fun x => p x * delta h p x) volume :=
    (hd.mul_l p).integrable (hp.mul hc)
  let A := ∫ x, |delta h p x|
  have ha : 0 ≤ A := integral_nonneg fun _ => abs_nonneg _
  have hle : ∀ ε : ℝ, 0 < ε → 0 ≤ form h p p + ε * A := by
    intro ε he
    have ht : Continuous (fun x => trim ε (p x)) := by unfold trim; fun_prop
    have hu : Integrable (fun x => trim ε (p x) * delta h p x) volume :=
      (hd.mul_l _).integrable (ht.mul hc)
    have hv := hi.abs.const_mul ε
    have hb : ∀ x, trim ε (p x) * delta h p x ≤ p x * delta h p x + ε * |delta h p x| := by
      intro x
      have hh := mul_le_mul_of_nonneg_right (trim_small (x := p x) he) (abs_nonneg (delta h p x))
      rw [← abs_mul] at hh
      linarith only [(le_abs_self _).trans hh]
    have hk := integral_mono hu (hj.add hv) hb
    rw [integral_add' hj hv, integral_const_mul] at hk
    exact (form_trim h hf hp he).trans hk
  by_contra! hbad
  have hpos : 0 < A+1 := by linarith
  let d := -form h p p / (A+1)
  have hp' : 0 < d := div_pos (neg_pos.mpr hbad) hpos
  have hid : d*(A+1) = -form h p p := div_mul_cancel₀ _ hpos.ne'
  linarith only [hid,hp',hle d hp']

end ECover.Shift
end

end

section

/- The square comparison for trial functions of compact support. -/
open MeasureTheory Set Filter Topology Metric Real
noncomputable section
namespace ECover.Shift

variable {p q v : ℂ → ℝ} {h : ℝ}

theorem delta_sub_local (hp : Continuous p) (hq : Continuous q)
    (hd : Local (delta h p)) (he : Local (delta h q)) :
    Local (delta h (fun x => p x - q x)) := by
  rw [show delta h (fun x => p x - q x) = (fun x => delta h p x - delta h q x)
    from funext (delta_sub h hp hq)]
  exact hd.sub he

theorem form_sub_left (hp : Continuous p) (hq : Continuous q)
    (hv : Continuous v) (hd : Local (delta h v)) :
    form h (fun x => p x - q x) v = form h p v - form h q v := by
  have hc := continuous_delta h hv
  have hi := (hd.mul_l p).integrable (hp.mul hc)
  have hj := (hd.mul_l q).integrable (hq.mul hc)
  unfold form
  simp only [sub_mul]
  exact integral_sub hi hj

theorem form_sub_right (hp : Continuous p) (hq : Continuous q)
    (hv : Continuous v) (hd : Local (delta h p)) (he : Local (delta h q)) :
    form h v (fun x => p x - q x) = form h v p - form h v q := by
  have hi := (hd.mul_l v).integrable (hv.mul (continuous_delta h hp))
  have hj := (he.mul_l v).integrable (hv.mul (continuous_delta h hq))
  unfold form
  simp only [delta_sub h hp hq, mul_sub]
  exact integral_sub hi hj

theorem form_square (hp : Continuous p) (hv : Continuous v)
    (hf : Fades p) (hd : Local (delta h p)) (hc : Local v) :
    2 * form h v p ≤ form h p p + form h v v := by
  have he := hc.delta_local h
  have hl := delta_sub_local hp hv hd he
  have hi := form_nonneg (hf.sub_local hc) (hp.sub hv) hl
  rw [form_sub_left (v := fun x => p x - v x) hp hv (hp.sub hv) hl, form_sub_right hp hv hp hd he,
    form_sub_right hp hv hv hd he, form_symm h hp hv (.inr hc)] at hi
  linarith

end ECover.Shift
end

end

section

/- A quantitative bound for the energy cost of multiplying by a Lipschitz function. -/
open MeasureTheory Set Filter Topology Metric Real
open scoped NNReal
noncomputable section
namespace ECover.Shift

variable {R ε h : ℝ} {L : ℝ≥0} {u φ : ℂ → ℝ}

def charge (R b : ℝ) (w : ℂ × ℂ) :=
  (closedBall (0 : ℂ) R).indicator (fun _ => b) w.1

theorem charge_integrable (h R b : ℝ) : Integrable (charge R b) (planeRing h) := by
  have hs : IntegrableOn (fun _ : ℂ => b) (closedBall 0 R) volume :=
    integrableOn_const (isCompact_closedBall _ _).measure_ne_top
  exact (hs.integrable_indicator measurableSet_closedBall).comp_fst (ringLaw 0 h)

theorem charge_integral (h b : ℝ) (hr : 0 ≤ R) :
    (∫ w, charge R b w ∂planeRing h) = R^2 * π * b := by
  unfold charge planeRing
  rw [integral_fun_fst,integral_indicator_const _ measurableSet_closedBall,
    area_ball R hr,probReal_univ,one_smul,smul_eq_mul]

theorem edge_compare (hh : 0 < h) (he : 0 ≤ ε) (hb : ∀ z, |u z| ≤ ε)
    (hs : ∀ z, R < ‖z‖ → u z = 0) (hf : LipschitzWith L φ) :
    ∀ᵐ w ∂planeRing h, edge (fun x => φ x * u x) (fun x => φ x * u x) w -
        edge (fun x => φ x ^ 2 * u x) u w ≤ charge R (ε^2 * ((L:ℝ) * h)^2) w := by
  have hm : ∀ᵐ w ∂planeRing h, ‖w.2‖ = |h| :=
    Measure.quasiMeasurePreserving_snd.tendsto_ae.eventually (ring_norm h)
  filter_upwards [hm] with w hw
  have heq : edge (fun x => φ x * u x) (fun x => φ x * u x) w -
      edge (fun x => φ x ^ 2 * u x) u w =
      u w.1 * u (w.1+w.2) * (φ w.1 - φ (w.1+w.2))^2 := by
    unfold edge
    ring
  rw [heq, charge]
  by_cases hR : w.1 ∈ closedBall (0 : ℂ) R
  · rw [indicator_of_mem hR]
    have hφ := hf.dist_le_mul w.1 (w.1+w.2)
    rw [Real.dist_eq,dist_eq_norm,sub_add_cancel_left,norm_neg,hw,abs_of_pos hh] at hφ
    have hp : u w.1 * u (w.1+w.2) ≤ ε^2 := by
      calc
        _ ≤ |u w.1 * u (w.1+w.2)| := le_abs_self _
        _ = _ := abs_mul _ _
        _ ≤ ε * ε := mul_le_mul (hb _) (hb _) (abs_nonneg _) he
        _ = _ := (sq ε).symm
    exact mul_le_mul hp (sq_le_sq.mpr (hφ.trans (le_abs_self _))) (sq_nonneg _) (sq_nonneg _)
  · have hx : R < ‖w.1‖ := by simpa only [mem_closedBall, dist_zero_right,not_le] using hR
    simp only [hs _ hx, zero_mul, indicator_of_notMem hR, le_refl]

theorem form_weight (hh : 0 < h) (hr : 0 ≤ R) (he : 0 ≤ ε) (hc : Continuous u)
    (hb : ∀ z, |u z| ≤ ε) (hs : ∀ z, R < ‖z‖ → u z = 0) (hf : LipschitzWith L φ) :
    form h (fun x => φ x * u x) (fun x => φ x * u x) ≤
      form h (fun x => φ x ^ 2 * u x) u + (R^2 * π * (ε^2 * ((L:ℝ) * h)^2))/2 := by
  have hu : Local u := ⟨R,hs⟩
  have hp : Continuous (fun x => φ x * u x) := hf.continuous.mul hc
  have hq : Continuous (fun x => φ x ^ 2 * u x) := (hf.continuous.pow 2).mul hc
  obtain ⟨h1,h1'⟩ := edge_id h hp hp (.inl (hu.mul_l φ))
  obtain ⟨h2,h2'⟩ := edge_id h hq hc (.inr hu)
  have hn := integral_mono_ae (h1.sub h2) (charge_integrable h R _)
    (edge_compare hh he hb hs hf)
  rw [integral_sub' h1 h2, h1',h2',charge_integral _ _ hr] at hn
  linarith

theorem form_gain {g : ℂ → ℝ} (hh : 0 < h) (hr : 0 ≤ R) (he : 0 ≤ ε)
    (hg : Continuous g) (fg : Fades g) (lg : Local (delta h g))
    (hc : Continuous u) (hb : ∀ z, |u z| ≤ ε)
    (hs : ∀ z, R < ‖z‖ → u z = 0) (hf : LipschitzWith L φ) :
    2 * form h (fun x => φ x * u x) g - form h (fun x => φ x ^ 2 * u x) u ≤
      form h g g + (R^2 * π * (ε^2 * ((L:ℝ) * h)^2))/2 := by
  have hu : Local u := ⟨R,hs⟩
  have hp : Continuous (fun x => φ x * u x) := hf.continuous.mul hc
  linarith only [form_square hg hp fg lg (hu.mul_l φ), form_weight hh hr he hc hb hs hf]

end ECover.Shift
end

end

section

/- Weak recovery of the charge and the normalized area form. -/
open MeasureTheory Set Filter Topology Metric Real
noncomputable section
namespace ECover.Shift

variable {μ ν σ : Measure ℂ} {U V S p : ℂ → ℝ}

theorem charge_limit (c : Regular μ U) (d : Regular ν V) (hp : Continuous p) :
    Tendsto (fun h => -form h p U / unitMass h V) (𝓝[>] 0) (𝓝 (∫ x, p x ∂μ)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨δ,hd,hu⟩ := weight_error c hp (half_pos he)
  filter_upwards [self_mem_nhdsWithin,
    eventually_nhdsWithin_of_eventually_nhds (ge_mem_nhds hd)] with h hh hhδ
  have hm := unitMass_pos d (show 0 < h from hh)
  have hbound : |-form h p U - (∫ x, p x ∂μ) * unitMass h V| ≤ ε/2 * unitMass h V := by
    apply le_of_tendsto_of_tendsto
      ((weight_limit c hp hh).sub ((mass_limit d hh).const_mul (∫ x, p x ∂μ))).abs
      ((mass_limit d hh).const_mul _)
    filter_upwards [self_mem_nhdsWithin,
      eventually_nhdsWithin_of_eventually_nhds (ge_mem_nhds (show 0 < h from hh))] with r hr hrh
    exact hu h r hr hrh hhδ
  rw [Real.dist_eq,div_sub' hm.ne',mul_comm (unitMass h V),abs_div,abs_of_pos hm]
  exact lt_of_le_of_lt ((div_le_iff₀ hm).mpr hbound) (half_lt_self he)

theorem diff_limit (c : Regular μ U) (d : Regular ν V) (e : Regular σ S) (hp : Continuous p) :
    Tendsto (fun h => form h p (fun x => U x - V x) / unitMass h S)
      (𝓝[>] 0) (𝓝 ((∫ x, p x ∂ν) - ∫ x, p x ∂μ)) := by
  apply ((charge_limit d e hp).sub (charge_limit c e hp)).congr'
  filter_upwards [self_mem_nhdsWithin] with h hh
  rw [form_sub_right c.cont d.cont hp (regular_local hh c) (regular_local hh d)]
  ring

end ECover.Shift
end

end

section

/- A local energy estimate for a trial function and four regular laws. -/
open MeasureTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace ECover

def LocalGain : Prop :=
  ∀ {σ ω τ ζ : Measure ℂ} {S W T V : ℂ → ℝ}
    {N R ε : ℝ} {L : ℝ≥0} {φ : ℂ → ℝ},
    Regular σ S → Regular ω W → Regular τ T → Regular ζ V →
    0 ≤ R → 0 ≤ ε →
    (∀ z, |W z - S z| ≤ ε) →
    (∀ z, R < ‖z‖ → W z = S z) →
    (∀ᵐ z ∂ω, W z = S z) → (∀ᵐ z ∂ζ, W z = S z) →
    (∀ᵐ z ∂τ, V z = N) → (∀ᵐ z ∂ζ, V z = N) →
    LipschitzWith L φ →
    2 * (∫ z, φ z * (W z - S z) ∂τ) - (∫ z, φ z ^ 2 * (W z - S z) ∂σ)
      ≤ N - (∫ z, T z ∂τ) + 4 * R ^ 2 * (L : ℝ) ^ 2 * ε ^ 2

end ECover
end

end

section

/- A local gain from testing the difference of two equilibrium laws. -/
open MeasureTheory Set Filter Topology Metric Real
open scoped NNReal
noncomputable section
namespace ECover
namespace Shift

variable {σ ω τ ζ : Measure ℂ} {S W T V : ℂ → ℝ}
  {N R ε h : ℝ} {L : ℝ≥0} {φ : ℂ → ℝ}

theorem gain_step (c : Regular σ S) (d : Regular ω W) (e : Regular τ T) (f : Regular ζ V)
    (hr : 0 ≤ R) (he : 0 ≤ ε) (hb : ∀ z, |W z - S z| ≤ ε)
    (hs : ∀ z, R < ‖z‖ → W z = S z) (hf : LipschitzWith L φ) (hh : 0 < h) :
    2 * (form h (fun x => φ x * (W x-S x)) (fun x => V x-T x) / unitMass h S) -
      form h (fun x => φ x ^ 2 * (W x-S x)) (fun x => W x-S x) / unitMass h S ≤
        form h (fun x => V x-T x) (fun x => V x-T x) / unitMass h S +
          4 * R^2 * (L:ℝ)^2 * ε^2 := by
  have hl := delta_sub_local f.cont e.cont (regular_local hh f) (regular_local hh e)
  have hu : Continuous (fun x => W x - S x) := d.cont.sub c.cont
  have hq := form_gain hh hr he (f.cont.sub e.cont) (fades_diff f e) hl hu hb
    (fun z hz => sub_eq_zero.mpr (hs z hz)) hf
  have hm := unitMass_pos c hh
  rw [← mul_div_assoc, ← sub_div,div_le_iff₀ hm,add_mul,div_mul_cancel₀ _ hm.ne']
  have hcost := mul_le_mul_of_nonneg_left (unitMass_lower c hh)
    (show 0 ≤ 4 * R^2 * (L:ℝ)^2 * ε^2 by positivity)
  exact hq.trans (add_le_add le_rfl (by linarith only [hcost]))

theorem diff_pair_integral (e : Regular τ T) (f : Regular ζ V)
    (hτ : ∀ᵐ z ∂τ, V z = N) (hζ : ∀ᵐ z ∂ζ, V z = N) :
    (∫ z, V z - T z ∂τ) - (∫ z, V z - T z ∂ζ) = N - (∫ z, T z ∂τ) := by
  let := e.prob
  let := f.prob
  rw [integral_sub (f.integrable e) (e.integrable e),
    integral_sub (f.integrable f) (e.integrable f),
    e.mutual f,integral_eq_const hτ,integral_eq_const hζ,sub_self,sub_zero]

end Shift

theorem local_gain : LocalGain := by
  intro σ ω τ ζ S W T V N R ε L φ c d e f hr he hb hs hw hz ht hv hf
  have hp : Continuous (fun x => φ x * (W x-S x)) := hf.continuous.mul (d.cont.sub c.cont)
  have hq : Continuous (fun x => φ x ^ 2 * (W x-S x)) :=
    (hf.continuous.pow 2).mul (d.cont.sub c.cont)
  have ha := Shift.diff_limit f e c hp
  have hu := Shift.diff_limit d c c hq
  have hg := Shift.diff_limit f e c (show Continuous (fun x => V x-T x) from f.cont.sub e.cont)
  have h0 : (∫ x, φ x * (W x-S x) ∂ζ) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [hz] with x hx
    simp [hx]
  have h1 : (∫ x, φ x ^ 2 * (W x-S x) ∂ω) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [hw] with x hx
    simp [hx]
  rw [h0,sub_zero] at ha
  rw [h1,sub_zero] at hu
  rw [Shift.diff_pair_integral e f ht hv] at hg
  apply le_of_tendsto_of_tendsto ((ha.const_mul 2).sub hu)
    (hg.add_const (4 * R^2 * (L:ℝ)^2 * ε^2))
  filter_upwards [self_mem_nhdsWithin] with h hh
  exact Shift.gain_step c d e f hr he hb hs hf hh

end ECover
end

end

section

/- A proper block gains capacity after applying the test and the local energy bound. -/
open MeasureTheory Set Filter Topology Metric Real
open scoped NNReal
noncomputable section
namespace ECover

def GainStep : Prop :=
  ∀ {μ ν : Measure ℂ} {U V p : ℂ → ℝ} {X : Set ℂ} {N R : ℝ} {L : ℝ≥0},
    Regular μ U → Cert X ν V N → LipschitzWith L p →
    (∫ z, avgY ν z ∂ν) < objY μ ν (avgY μ) p → 0 ≤ R →
    ∀ᶠ e in 𝓝[>] (0:ℝ), ∀ᶠ t in 𝓝[>] (0:ℝ),
    ∀ (S W : ℂ → ℝ) (ω ζ : Measure ℂ) (Y : Set ℂ) (Z : ℂ → ℝ) (P : ℝ),
    Regular (μ.map (press t)) S → Regular ω W → Cert Y ζ Z P →
    (∀ᵐ z ∂ν.map (press t), z ∈ Y) →
    (∀ z, |W z - S z| ≤ 2*t) →
    (∀ z, R < ‖z‖ → W z = S z) →
    (∀ᵐ z ∂ω, W z = S z) → (∀ᵐ z ∂ζ, W z = S z) →
    (∀ᵐ z ∂μ, |(W (press t z) - S (press t z)) - t * (avgY μ z - e)| ≤ t^2) →
    (∀ᵐ z ∂ν, |(W (press t z) - S (press t z)) - t * (avgY μ z - e)| ≤ t^2) →
    N ≤ P

end ECover
end

end

section

/- The local energy inequality pays for the entire compression cost of a proper block. -/
open MeasureTheory Set Filter Topology Metric Real
open scoped NNReal
noncomputable section
namespace ECover

theorem pressed_energy_lower {ν : Measure ℂ} {V T : ℂ → ℝ} {X : Set ℂ} {t N : ℝ}
    (d : Cert X ν V N) (ht : Pressed ν V t T) :
    N - t * (∫ z, avgY ν z ∂ν) - t^2 ≤ ∫ z, T z ∂ν.map (press t) := by
  let := d.prob
  let := d.na
  have hi := int_cont d.bounded (cont_avgY ν)
  have hj : Integrable (fun z => T (press t z)) ν :=
    int_cont d.bounded (ht.reg.cont.comp (cont_press t))
  have hle : ∀ᵐ z ∂ν, N - t * avgY ν z - t^2 ≤ T (press t z) := by
    filter_upwards [d.onK] with z hz
    have hl := (abs_le.mp (ht.taylor z)).1
    rw [d.eq z hz] at hl
    linarith
  have hk : Integrable (fun z => N - t * avgY ν z) ν :=
    (integrable_const N).sub (hi.const_mul t)
  have hb : Integrable (fun z => N - t * avgY ν z - t^2) ν :=
    hk.sub (integrable_const _)
  have hm := integral_mono_ae hb hj hle
  rw [integral_sub hk (integrable_const _),
    integral_sub (integrable_const _) (hi.const_mul _),integral_const_mul] at hm
  rw [integral_map (cont_press t).measurable.aemeasurable ht.reg.cont.aestronglyMeasurable]
  simpa using hm

theorem gain_step : GainStep := by
  intro μ ν U V p X N R L r d hp h hr
  have hh := press_trial r d.toRegular hp.continuous (1 + 16 * R^2 * (L:ℝ)^2) h
  filter_upwards [hh] with e he
  filter_upwards [he,self_mem_nhdsWithin,
    eventually_nhdsWithin_of_eventually_nhds (ge_mem_nhds (by norm_num : (0:ℝ) < 1/2))]
    with t htrial hpos ht
  intro S W ω ζ Y Z P hs hw hz hν hb hsupp hω hζ hm hn
  have h0 : 0 < t := hpos
  obtain ⟨T,hT⟩ := d.toRegular.pressed h0.le ht
  have hlow := pressed_energy_lower d hT
  have hleft := htrial (fun z => W z - S z) (hw.cont.sub hs.cont) hm hn
  have hright := local_gain hs hw hT.reg hz.toRegular hr (show 0 ≤ 2*t by positivity)
    hb hsupp hω hζ (hν.mono fun z hzy => hz.eq z hzy)
    (hz.onK.mono fun z hzy => hz.eq z hzy) hp
  linarith only [hlow,hleft,hright]

end ECover
end

end

section

/- All proper subfamilies can use the same enlargement parameters. -/
open MeasureTheory Set Filter Topology Metric Real
noncomputable section
namespace ECover

variable {ι : Type} [Fintype ι] [Nonempty ι] {A : ι → Set ℂ} {μ : Measure ℂ}
  {U : ℂ → ℝ} {R : ℝ}

theorem block_gain (ha : ∀ i, Piece (A i)) (hd : Apart A)
    (c : Cert (⋃ i, A i) μ U (level (⋃ i, A i)))
    (hp : ∀ z, 0 < avgY μ z) (hr : 0 ≤ R)
    (J : Set ι) (hJ : Proper J)
    (hg : ∀ ν V, Cert (Block A J) ν V (level (Block A J)) →
      0 < ∫ z, avgY (μ.restrict (Block A J)ᶜ) z ∂ν) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ b : Expansion A μ R e t,
      level (Block A J) ≤ level (Block b.B J) := by
  have hx := family_block ha hJ.1
  obtain ⟨ν,V,d⟩ := hx.cert existence_proof
  obtain ⟨p,L,hl,hs⟩ := block_trial ha hd c hJ d hp (hg ν V d)
  filter_upwards [gain_step c.toRegular d hl hs hr] with e he
  filter_upwards [he] with t ht
  intro b
  have hy := family_block b.pieces hJ.1
  obtain ⟨ζ,Z,k⟩ := hy.cert existence_proof
  have him := (ae_image hx.compact d.onK (cont_press t)).mono
    fun _ h => press_block b.image J h
  refine ht b.S b.W b.ω ζ _ Z _ b.reg b.cert.toRegular k him b.bound b.large ?_ ?_
    (c.onK.mono b.variation) (d.onK.mono fun z h => b.variation z (block_sub A J h))
  · exact (b.cert.frontier (family_union b.pieces).compact).mono (union_boundary b.edge)
  · filter_upwards [k.frontier hy.compact] with z hz
    obtain ⟨i,hi⟩ := mem_iUnion.mp (block_frontier b.pieces J hz)
    exact b.edge i z hi

theorem improvement : Improvement := by
  classical
  intro ι fi ne A μ U ha hd hz c hf hx
  obtain ⟨hp,hg⟩ := strictY ι A μ U ha hd hz c hf hx
  obtain ⟨R,hR,hh⟩ := expansions ha hd hz c hf hp
  let P := {J : Set ι // Proper J}
  have hg' : ∀ᶠ e in 𝓝[>] (0:ℝ), ∀ J : P, ∀ᶠ t in 𝓝[>] (0:ℝ),
      ∀ b : Expansion A μ R e t, level (Block A J) ≤ level (Block b.B J) :=
    eventually_all.mpr fun J => block_gain ha hd c hp hR J J.2 (hg J J.2)
  obtain ⟨e,hb,hl⟩ := (hh.and hg').exists
  obtain ⟨t,⟨b⟩,hs⟩ := (hb.and (eventually_all.mpr hl)).exists
  have hz' := press_union b.image (mem_image_of_mem (press t) hz)
  rw [press_zero] at hz'
  exact ⟨b.B,⟨b.pieces,hz',b.drop.le,fun J hJ => hs ⟨J,hJ⟩ b,
    b.ω,b.W,b.cert,b.center.ge⟩,b.drop⟩

theorem covering : type_of% @Erdos509.erdos_509 := reduction_one improvement

end ECover
end

end

theorem OMA.solution : type_of% @Erdos509.erdos_509 := by
  exact ECover.covering
