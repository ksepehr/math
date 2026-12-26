module

public import Tang.Small

-- SPDX-License-Identifier: Apache-2.0
-- Adapted and split from Root.lean for Lean 4.37.1. See NOTICE.
@[expose] public section
open Polynomial MeasureTheory ENNReal Erdos1044

section
section
open Set MeasureTheory MeasureTheory.Measure Polynomial ENNReal Metric Filter Topology Erdos1044
open scoped Real
section
namespace Tang
noncomputable def price (f:ℂ → ℂ) :=
  ⨆ r ∈ Ioo (0:ℝ) 1,ENNReal.ofReal (∫ t in (0:ℝ)..2*π,‖deriv f (circleMap 0 r t)‖)
structure Inverse (n:ℕ) (p:ℂ[X]) (g:ℂ → ℂ):Prop where
  high:8 ≤ n
  good:IsAdmissible p
  deg:p.natDegree = n
  cont:ContinuousOn g (closedBall 0 1)
  analytic:AnalyticOnNhd ℂ g (ball 0 1)
  pg:∀ z ∈ closedBall (0:ℂ) 1,p.eval (g z) = z
  endpoint:g (p.eval 0) = 0
  cheap:price g < maxBoundaryLength (X ^ n - 1)
namespace Inverse
variable {n:ℕ} {p:ℂ[X]} {g:ℂ → ℂ} (b:Inverse n p g)
include b
lemma nr:(8:ℝ) ≤ n:=by exact_mod_cast b.high
lemma pos:(0:ℝ) < n:=by linarith [b.nr]
lemma root:p.eval (g 0) = 0:=b.pg _ (mem_closedBall_self zero_le_one)
lemma derivative {z:ℂ} (hz:z ∈ ball (0:ℂ) 1) :
    p.derivative.eval (g z) * deriv g z = 1:=by
  have a:(fun w => p.eval (g w)) =ᶠ[𝓝 z] fun w => w:=by
    filter_upwards [isOpen_ball.mem_nhds hz] with w hw using b.pg w (ball_subset_closedBall hw)
  have d:=(p.hasDerivAt _).comp z (b.analytic _ hz).differentiableAt.hasDerivAt
  exact d.deriv.symm.trans (a.deriv_eq.trans (hasDerivAt_id' z).deriv)
lemma regular (z:ℂ) (hz:z ∈ ball (0:ℂ) 1):deriv g z ≠ 0:=by
  intro e
  have d:=b.derivative hz
  rw [e,mul_zero] at d
  exact zero_ne_one d
lemma rootProduct:∃ q:ℂ[X],p = (X - C (g 0))*q ∧ ‖q.eval 0‖ ≤ 1:=by
  obtain ⟨x,bx,e⟩:=factors b.good b.deg
  have v:=b.root
  rw [e,eval_prod,Finset.prod_eq_zero_iff] at v
  obtain ⟨i,_,hi⟩:=v
  rw [eval_sub,eval_X,eval_C,sub_eq_zero] at hi
  refine ⟨∏ j ∈ Finset.univ.erase i,(X-C (x j)),?_,?_⟩
  · refine e.trans ?_
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),hi]
  rw [eval_prod,norm_prod]
  apply Finset.prod_le_one₀ (fun _ _ => norm_nonneg _)
  intro j _
  simpa [eval_sub] using bx j
lemma leOne:‖g 0‖ ≤ 1:=by
  obtain ⟨x,bx,e⟩:=factors b.good b.deg
  have v:=b.root
  rw [e,eval_prod,Finset.prod_eq_zero_iff] at v
  obtain ⟨i,_,hi⟩:=v
  rw [eval_sub,eval_X,eval_C,sub_eq_zero] at hi
  rw [hi]
  exact bx i
lemma leRoot:‖p.eval 0‖ ≤ ‖g 0‖:=by
  obtain ⟨q,e,bq⟩:=b.rootProduct
  rw [e,eval_mul,eval_sub,eval_X,eval_C,zero_sub,norm_mul,norm_neg]
  exact mul_le_of_le_one_right (norm_nonneg _) bq
end Inverse
end Tang
end
section
namespace Tang
lemma imageVariation {f:ℝ → ℂ} {a b:ℝ} :
    μH[1] (f '' Icc a b) ≤ eVariationOn f (Icc a b):=by
  by_cases large:eVariationOn f (Icc a b) = ⊤
  · rw [large];exact le_top
  let g (x:ℝ):=(eVariationOn f (Icc a x)).toReal
  let S:=g '' Icc a b
  let h:=Function.invFunOn g (Icc a b)
  have fin {x y:ℝ} (ax:a ≤ x) (yb:y ≤ b):eVariationOn f (Icc x y) ≠ ⊤ :=
    ne_top_of_le_ne_top large (eVariationOn.mono _ (Icc_subset_Icc ax yb))
  have chord (x y:ℝ) (ax:a ≤ x) (xy:x ≤ y) (yb:y ≤ b) :
      dist (f x) (f y) ≤ g y - g x:=by
    have act:=eVariationOn.Icc_add_Icc f ax xy (mem_univ _)
    simp only [univ_inter] at act
    have l:=ENNReal.toReal_mono (fin ax yb)
      (eVariationOn.edist_le f (left_mem_Icc.mpr xy) (right_mem_Icc.mpr xy))
    rw [edist_dist,ENNReal.toReal_ofReal dist_nonneg] at l
    unfold g
    rw [← act,ENNReal.toReal_add (fin le_rfl (xy.trans yb)) (fin ax yb)]
    linarith
  have distle (x:ℝ) (hx:x ∈ Icc a b) (y:ℝ) (hy:y ∈ Icc a b) :
      dist (f x) (f y) ≤ dist (g x) (g y):=by
    rcases le_total y x with h|h
    · rw [Real.dist_eq,dist_comm]
      exact (chord y x hy.1 h hx.2).trans (le_abs_self _)
    · rw [dist_comm (g x),Real.dist_eq]
      exact (chord x y hx.1 h hy.2).trans (le_abs_self _)
  have hs:S ⊆ Icc 0 (g b):=by
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨ENNReal.toReal_nonneg,ENNReal.toReal_mono large
      (eVariationOn.mono _ (Icc_subset_Icc le_rfl hx.2))⟩
  have hi:f '' Icc a b ⊆ (f ∘ h) '' S:=by
    rintro _ ⟨x,hx,rfl⟩
    refine ⟨g x,⟨x,hx,rfl⟩,?_⟩
    have H:=distle _ (Function.invFunOn_apply_mem (f:=g) hx) _ hx
    rw [Function.invFunOn_apply_eq (f:=g) hx,dist_self] at H
    exact dist_le_zero.mp H
  have lip:LipschitzOnWith 1 (f ∘ h) S:=by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    obtain ⟨mx,ex⟩:=Function.invFunOn_pos hx
    obtain ⟨my,ey⟩:=Function.invFunOn_pos hy
    have H:=distle _ mx _ my
    rw [ex,ey] at H
    simpa only [Function.comp_apply,h,NNReal.coe_one,one_mul] using H
  refine (measure_mono hi).trans ?_
  have hL:=lip.hausdorffMeasure_image_le (d:=1) zero_le_one
  rw [ENNReal.coe_one,ENNReal.rpow_one,one_mul] at hL
  refine hL.trans ((measure_mono hs).trans ?_)
  rw [hausdorffMeasure_real,Real.volume_Icc,sub_zero,ENNReal.ofReal_toReal large]
end Tang
end
section
namespace Tang
namespace Inverse
variable {n:ℕ} {p:ℂ[X]} {F:ℂ → ℂ} (C:Inverse n p F)
include C
lemma endpointPressure:1 ≤ ‖dslope F 0 (p.eval 0)‖:=by
  obtain ⟨q,e,b⟩:=C.rootProduct
  have m:q.eval 0 * dslope F 0 (p.eval 0) = 1:=by
    by_cases nz:p.eval 0 = 0
    · have h:=C.derivative (show (0:ℂ) ∈ ball (0:ℂ) 1 from mem_ball_self one_pos)
      have z:F 0 = 0:=by simpa [nz] using C.endpoint
      rw [nz,dslope_same]
      rw [e,z,derivative_mul] at h
      simpa using h
    have k:p.eval 0 = -F 0 * q.eval 0:=by rw [e,eval_mul,eval_sub,eval_X,eval_C,zero_sub]
    rw [dslope_of_ne _ nz,slope_def_field,C.endpoint,zero_sub,sub_zero,← mul_div_assoc,
      mul_comm (q.eval 0),← k,div_self nz]
  rw [← norm_one (α:=ℂ),← m,norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) b
omit C in
lemma mean (r:ℝ) (hr:r ∈ Ioo (0:ℝ) 1) :
    ENNReal.ofReal (∫ t in (0:ℝ)..2*π,‖deriv F (circleMap 0 r t)‖) ≤ price F :=
  le_iSup₂_of_le r hr le_rfl
variable {b c M:ℝ} {w:ℝ → ℝ}
lemma derivSqrt :
    ∃ g:ℂ → ℂ,AnalyticOnNhd ℂ g (ball 0 1) ∧
      ∀ z ∈ ball (0:ℂ) 1,g z ^ 2 = deriv F z:=by
  have conn:IsConnected (ball (0:ℂ) 1) :=
    (convex_ball _ _).isConnected ⟨0,mem_ball_self one_pos⟩
  obtain ⟨g,hg,e⟩:=RM.exists_holo_sqrt isOpen_ball isBounded_ball conn diskComplement
    C.analytic.deriv.differentiableOn C.regular
  exact ⟨g,hg.analyticOnNhd isOpen_ball,e⟩
lemma cost
    {L:ℝ} (hL:price F ≤ ENNReal.ofReal L) (pos:0 ≤ L)
    (h:Weight b c M w) (hM:0 ≤ M) {u:ℂ} (hu:‖u‖ ≤ 1) :
    (∫ t in (0:ℝ)..b,‖deriv F (u*t)‖) + c*‖deriv F 0‖ ≤ M * (L/(2*π)):=by
  obtain ⟨g,d,eq⟩:=C.derivSqrt
  have norm (z:ℂ) (hz:‖z‖ < 1):‖g z‖^2 = ‖deriv F z‖:=by
    rw [← norm_pow,eq z (mem_ball_zero_iff.mpr hz)]
  have bound (r:ℝ) (hr:r ∈ Ioo (0:ℝ) 1) :
      Real.circleAverage (fun z => ‖g z‖^2) 0 r ≤ L/(2*π):=by
    have le:=(ENNReal.ofReal_le_ofReal_iff pos).mp ((mean (F:=F) r hr).trans hL)
    have e:(fun t => ‖g (circleMap 0 r t)‖^2) = fun t => ‖deriv F (circleMap 0 r t)‖:=by
      funext t
      exact norm _ (by rw [norm_circleMap_zero,abs_of_pos hr.1]; exact hr.2)
    rw [Real.circleAverage_def,smul_eq_mul,e,div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left le (by positivity)
  have val:=h.restriction hM d bound hu
  unfold sample at val
  simp only [Complex.ofReal_zero,mul_zero,norm 0 (by simp)] at val
  apply le_trans _ val
  apply le_of_eq
  congr 1
  refine intervalIntegral.integral_congr fun t ht => ?_
  rw [uIcc_of_le h.low.le] at ht
  exact (norm _ (by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ht.1]
    exact (mul_le_of_le_one_left ht.1 hu).trans_lt (ht.2.trans_lt h.high))).symm
lemma displace
    {L:ℝ} (hL:price F ≤ ENNReal.ofReal L) (pos:0 ≤ L)
    (h:Weight b c M w) (hM:0 ≤ M) {u:ℂ} (hu:‖u‖ ≤ 1) :
    ‖F (u*b) - F 0‖ ≤ ‖u‖ * (M * (L/(2*π)) - c*‖deriv F 0‖) :=
  (ray C.analytic ⟨h.low,h.high⟩ hu).trans
    (mul_le_mul_of_nonneg_left (le_sub_iff_add_le.mpr (C.cost hL pos h hM hu)) (norm_nonneg _))
lemma slope
    {L:ℝ} (hL:price F ≤ ENNReal.ofReal L) (pos:0 ≤ L)
    (h:Weight b 0 M w) (hM:0 ≤ M) {z:ℂ} (hz:‖z‖ ≤ b) :
    b * ‖dslope F 0 z‖ ≤ M * (L/(2*π)):=by
  rcases eq_or_ne z 0 with e|e
  · simpa [e,dslope_same,intervalIntegral.integral_const] using
      C.cost hL pos h hM (u:=0) (by simp)
  let t:=z / (b:ℂ)
  have sb:(b:ℂ) ≠ 0:=Complex.ofReal_ne_zero.mpr h.low.ne'
  have eq:‖t‖ = ‖z‖ / b:=by
    rw [show t = z/(b:ℂ) from rfl,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos h.low]
  have small:‖t‖ ≤ 1:=by rwa [eq,div_le_one h.low]
  have le:=C.displace hL pos h hM small
  rw [eq,show t*b = z by exact div_mul_cancel₀ _ sb,zero_mul,sub_zero] at le
  have es:=congrArg norm (sub_smul_dslope F 0 z)
  rw [sub_zero,norm_smul] at es
  have zn:=norm_pos_iff.mpr e
  apply (mul_le_mul_iff_right₀ zn).mp
  rw [← mul_assoc,mul_comm ‖z‖,mul_assoc,es]
  exact (by
    have E:=(le_div_iff₀ h.low).mp
      (show ‖F z - F 0‖ ≤ ‖z‖*(M * (L/(2*π)))/b by rw [div_mul_eq_mul_div] at le; exact le)
    rwa [mul_comm] at E)
open Pulse
lemma price8:price F ≤ ENNReal.ofReal (2+2.93/n) :=
  (C.cheap.trans (bound8 C.high)).le
lemma terminal:Real.tanh (width n) < ‖p.eval 0‖:=by
  have h:=chosen C.nr
  by_contra! low
  have up:=C.slope C.price8 (by positivity) h (scorePos C.nr) low
  have q:=pow_le_of_le_one h.low.le h.high.le (by have:=C.high;omega:n ≠ 0)
  exact (tight C.nr).not_ge (q.trans ((le_mul_of_one_le_right h.low.le C.endpointPressure).trans up))
lemma productHigh:1-0.016/(n:ℝ) < ‖p.eval 0‖:=by
  have h:=chosen C.nr
  exact (powerLower C.nr (switch8 C.nr)).trans_le
    ((pow_le_of_le_one h.low.le h.high.le (by have:=C.high;omega:n ≠ 0)).trans C.terminal.le)
lemma rootLow:0.998 < ‖p.eval 0‖:=by
  have m:=C.productHigh
  have d:=C.pos
  field_simp at m
  nlinarith [C.nr]
lemma atZero:p.eval 0 ≠ 0:=norm_pos_iff.mp (lt_trans (by norm_num) C.rootLow)
lemma centerPos:F 0 ≠ 0:=norm_pos_iff.mp (lt_of_lt_of_le (norm_pos_iff.mpr C.atZero) C.leRoot)
end Inverse
end Tang
end
section
namespace Tang
lemma derivativeVariation {f v:ℝ → ℂ} (d:∀ x,HasDerivAt f (v x) x)
    (c:Continuous v) {a b:ℝ} :
    eVariationOn f (Icc a b) ≤ ENNReal.ofReal (∫ t in a..b,‖v t‖):=by
  refine iSup_le ?_
  rintro ⟨k,u,m,r⟩
  have chord (i:ℕ):‖f (u (i+1)) - f (u i)‖ ≤ ∫ t in u i..u (i+1),‖v t‖:=by
    rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ => d t) (c.intervalIntegrable (u i) (u (i+1)))]
    exact intervalIntegral.norm_integral_le_integral_norm (m (Nat.le_succ i))
  simp only [edist_dist,dist_eq_norm]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => norm_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  refine (Finset.sum_le_sum fun i _ => chord i).trans ?_
  rw [intervalIntegral.sum_integral_adjacent_intervals (fun _ _ => c.norm.intervalIntegrable _ _)]
  exact intervalIntegral.integral_mono_interval (r 0).1 (m (Nat.zero_le k))
    (r k).2 (Eventually.of_forall fun _ => norm_nonneg _) (c.norm.intervalIntegrable _ _)
lemma innerVariation {F:ℂ → ℂ} (h:AnalyticOnNhd ℂ F (ball 0 1))
    {r:ℝ} (hr:r ∈ Ioo (0:ℝ) 1) :
    eVariationOn (F ∘ circleMap 0 r) (Icc (-π) π) ≤ price F:=by
  let v:ℝ → ℂ:=fun t => (circleMap 0 r t * Complex.I) * deriv F (circleMap 0 r t)
  have hg (t:ℝ):circleMap 0 r t ∈ ball (0:ℂ) 1:=by
    rw [mem_ball,dist_zero_right,norm_circleMap_zero,abs_of_pos hr.1]
    exact hr.2
  have df (t:ℝ):HasDerivAt (F ∘ circleMap 0 r) (v t) t :=
    (h _ (hg t)).differentiableAt.hasDerivAt.scomp t (hasDerivAt_circleMap 0 r t)
  have cv:Continuous v :=
    ((differentiable_circleMap 0 r).continuous.mul continuous_const).mul
      (h.deriv.continuousOn.comp_continuous (differentiable_circleMap 0 r).continuous hg)
  have per:Function.Periodic (fun t => ‖deriv F (circleMap 0 r t)‖) (2*π) :=
    fun t => by simp [periodic_circleMap 0 r t]
  have eq:=per.intervalIntegral_add_eq (-π) 0
  rw [show -π+2*π = π by ring,zero_add] at eq
  have nv:(fun t => ‖v t‖) = fun t => ‖deriv F (circleMap 0 r t)‖ * r:=by
    funext t
    simp only [v,norm_mul,Complex.norm_I,norm_circleMap_zero,abs_of_pos hr.1,mul_one]
    rw [mul_comm]
  refine (derivativeVariation df cv).trans (le_trans ?_ (Inverse.mean r hr))
  apply ENNReal.ofReal_le_ofReal
  rw [nv,intervalIntegral.integral_mul_const,eq]
  exact mul_le_of_le_one_right (intervalIntegral.integral_nonneg Real.two_pi_pos.le
    (fun _ _ => norm_nonneg _)) hr.2.le
end Tang
end
section
namespace Tang
lemma traceLength {F:ℂ → ℂ} (h:AnalyticOnNhd ℂ F (ball 0 1))
    (c:ContinuousOn F (closedBall 0 1)) :
    μH[1] (F '' sphere (0:ℂ) 1) ≤ price F:=by
  have sub:F '' sphere (0:ℂ) 1 ⊆ (F ∘ circleMap 0 1) '' Icc (-π) π:=by
    rintro _ ⟨z,hz,rfl⟩
    refine ⟨z.arg,⟨(Complex.neg_pi_lt_arg z).le,Complex.arg_le_pi _⟩,?_⟩
    have w:circleMap 0 1 z.arg = z:=by
      simpa [circleMap,mem_sphere_zero_iff_norm.mp hz] using Complex.norm_mul_exp_arg_mul_I z
    rw [Function.comp_apply,w]
  refine (measure_mono sub).trans (imageVariation.trans ?_)
  have near:∀ᶠ r:ℝ in 𝓝[<] 1,r ∈ Ioo (0:ℝ) 1:=Ioo_mem_nhdsLT one_pos
  have conv (t:ℝ) :
      Tendsto (fun r:ℝ => F (circleMap 0 r t)) (𝓝[<] 1) (𝓝 (F (circleMap 0 1 t))):=by
    have ct:Continuous (fun r:ℝ => circleMap 0 r t):=by unfold circleMap;fun_prop
    have ev:Tendsto (fun r:ℝ => circleMap 0 r t) (𝓝[<] 1)
        (𝓝[closedBall (0:ℂ) 1] circleMap 0 1 t):=by
      refine tendsto_nhdsWithin_iff.mpr ⟨ct.continuousAt.continuousWithinAt,?_⟩
      filter_upwards [near] with r hr
      rw [mem_closedBall_zero_iff,norm_circleMap_zero,abs_of_pos hr.1]
      exact hr.2.le
    exact (c _ (sphere_subset_closedBall (circleMap_mem_sphere 0 one_pos.le t))).tendsto.comp ev
  refine iSup_le ?_
  rintro ⟨k,u,mono,ran⟩
  let q (i:ℕ) (r:ℝ) :=
    edist (F (circleMap 0 r (u (i+1)))) (F (circleMap 0 r (u i)))
  have lim:Tendsto (fun r => ∑ i ∈ Finset.range k,q i r) (𝓝[<] 1)
      (𝓝 (∑ i ∈ Finset.range k,q i 1)) :=
    tendsto_finsetSum _ fun i _ => (conv _).edist (conv _)
  apply le_of_tendsto lim
  filter_upwards [near] with r hr
  exact (eVariationOn.sum_le (f:=F ∘ circleMap 0 r) mono ran).trans (innerVariation h hr)
end Tang
end
section
namespace Tang
noncomputable def phi (p:ℂ[X]) (f:ℂ → ℂ) (w:ℂ):=f (p.eval 0*w)/f 0
noncomputable def Q (p:ℂ[X]) (f:ℂ → ℂ) (z:ℂ):=p.eval (f 0*z)/p.eval 0
namespace Inverse
variable {n:ℕ} {p:ℂ[X]} {F:ℂ → ℂ} (C:Inverse n p F)
include C
lemma pUpper:‖p.eval 0‖ ≤ 1:=C.leRoot.trans C.leOne
lemma scaledBall {w:ℂ} (hw:w ∈ ball (0:ℂ) 1):p.eval 0*w ∈ ball (0:ℂ) 1:=by
  rw [mem_ball_zero_iff,norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) C.pUpper).trans_lt (mem_ball_zero_iff.mp hw)
lemma scaledClosed {w:ℂ} (hw:w ∈ closedBall (0:ℂ) 1) :
    p.eval 0*w ∈ closedBall (0:ℂ) 1:=by
  rw [mem_closedBall_zero_iff,norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) C.pUpper).trans (mem_closedBall_zero_iff.mp hw)
lemma normalizedCont:ContinuousOn (phi p F) (closedBall 0 1) :=
  (C.cont.comp (continuous_const.mul continuous_id).continuousOn
    (fun _ h => C.scaledClosed h)).div_const _
lemma normalizedAnalytic:AnalyticOnNhd ℂ (phi p F) (ball 0 1) :=
  fun _ hw => ((C.analytic _ (C.scaledBall hw)).comp
    (analyticAt_const.mul analyticAt_id)).div analyticAt_const C.centerPos
lemma normalizedDeriv {w:ℂ} (hw:w ∈ ball (0:ℂ) 1) :
    deriv (phi p F) w = deriv F (p.eval 0*w) * p.eval 0 / F 0:=by
  have e:=(C.analytic _ (C.scaledBall hw)).differentiableAt.hasDerivAt.comp w
    ((hasDerivAt_id' w).const_mul (p.eval 0))
  refine (e.div_const (F 0)).deriv.trans ?_
  rw [mul_one]
lemma zero:phi p F 0 = 1:=by rw [phi,mul_zero,div_self C.centerPos]
lemma one:phi p F 1 = 0:=by rw [phi,mul_one,C.endpoint,zero_div]
lemma normalizedEq {w:ℂ} (hw:w ∈ closedBall (0:ℂ) 1) :
    Q p F (phi p F w) = w:=by
  rw [Q,phi,mul_div_cancel₀ _ C.centerPos,C.pg _ (C.scaledClosed hw),mul_div_cancel_left₀ _ C.atZero]
lemma normalizedRegular (w:ℂ) (hw:w ∈ ball (0:ℂ) 1):deriv (phi p F) w ≠ 0:=by
  rw [C.normalizedDeriv hw]
  exact div_ne_zero (mul_ne_zero (C.regular _ (C.scaledBall hw)) C.atZero) C.centerPos
end Inverse
end Tang
namespace Tang
namespace Inverse
variable {n:ℕ} {p:ℂ[X]} {F:ℂ → ℂ} (C:Inverse n p F)
include C
lemma normalizedMean (r:ℝ) (hr:r ∈ Ioo (0:ℝ) 1) :
    Real.circleAverage (fun w => ‖deriv (phi p F) w‖) 0 r =
      ‖p.eval 0‖ / ‖F 0‖ *
        Real.circleAverage (fun w => ‖deriv F w‖) 0 (r*‖p.eval 0‖):=by
  have H:circleMap 0 ‖p.eval 0‖ (p.eval 0).arg = p.eval 0:=by
    rw [circleMap_zero,Complex.norm_mul_exp_arg_mul_I]
  have A (t:ℝ):‖deriv (phi p F) (circleMap 0 r t)‖ =
      ‖p.eval 0‖ / ‖F 0‖ * ‖deriv F (circleMap 0 (r*‖p.eval 0‖) (t+(p.eval 0).arg))‖:=by
    have m:circleMap 0 r t ∈ ball (0:ℂ) 1:=by
      rw [mem_ball_zero_iff,norm_circleMap_zero,abs_of_pos hr.1]
      exact hr.2
    rw [C.normalizedDeriv m,← circleMap_zero_mul,H,mul_comm (circleMap 0 r t),norm_div,norm_mul]
    ring
  rw [Real.circleAverage_eq_integral_add (f:=fun w => ‖deriv F w‖) (p.eval 0).arg,
    Real.circleAverage_def,smul_eq_mul,smul_eq_mul]
  simp_rw [A]
  rw [intervalIntegral.integral_const_mul]
  ring
end Inverse
end Tang
end
section
namespace Tang
noncomputable def reference (n:ℕ) (w:ℂ):=(1-w)^(((n:ℝ)⁻¹:ℝ):ℂ)
noncomputable def exponent (n:ℕ):=(1-(n:ℝ)⁻¹)/2
noncomputable def seed (n:ℕ) (w:ℂ):=(1-w)^(-(exponent n:ℂ))
lemma slit {w:ℂ} (hw:w ∈ ball (0:ℂ) 1):1-w ∈ Complex.slitPlane:=by
  left
  rw [Complex.sub_re,Complex.one_re]
  exact sub_pos.mpr ((Complex.re_le_norm _).trans_lt (mem_ball_zero_iff.mp hw))
lemma powerOn (a:ℂ):AnalyticOnNhd ℂ (fun w:ℂ => (1-w)^a) (ball 0 1):=by
  apply DifferentiableOn.analyticOnNhd _ isOpen_ball
  intro w hw
  exact ((Complex.hasStrictDerivAt_cpow_const (c:=a) (slit hw)).hasDerivAt.comp w
    ((hasDerivAt_id' w).const_sub 1)).differentiableAt.differentiableWithinAt
lemma referenceC {n:ℕ} (hn:0 < n):ContinuousOn (reference n) (closedBall 0 1):=by
  have c:=flower_cont (show (0:ℝ) < (n:ℝ)⁻¹ by positivity)
  have u:=c.comp (continuous_neg.continuousOn (s:=closedBall (0:ℂ) 1))
    (show MapsTo Neg.neg (closedBall (0:ℂ) 1) (closedBall 0 1) from fun x hx => by simpa using hx)
  unfold reference
  simpa only [flower,Function.comp_def,sub_eq_add_neg] using u
lemma referenceBound {n:ℕ} (hn:0 < n) :
    maxBoundaryLength (X ^ n - 1) ≤ price (reference n):=by
  refine (flower_model hn).trans ((measure_mono ?_).trans
    (traceLength (F:=reference n) (powerOn _) (referenceC hn)))
  rintro _ ⟨z,hz,rfl⟩
  exact ⟨-z,by simpa using hz,by simp [reference,flower]⟩
lemma referenceD (n:ℕ) {w:ℂ} (hw:w ∈ ball (0:ℂ) 1) :
    deriv (reference n) w = -(((n:ℝ)⁻¹:ℝ):ℂ) * seed n w^2:=by
  have D:=(Complex.hasStrictDerivAt_cpow_const (c:=(((n:ℝ)⁻¹:ℝ):ℂ)) (slit hw)).hasDerivAt.comp w
    ((hasDerivAt_id' w).const_sub 1)
  have nz:1-w ≠ 0:=Complex.slitPlane_ne_zero (slit hw)
  refine D.deriv.trans ?_
  rw [seed,sq,← Complex.cpow_add _ _ nz]
  rw [show -(exponent n:ℂ) + -(exponent n:ℂ) = (((n:ℝ)⁻¹:ℝ):ℂ)-1 by
    unfold exponent
    push_cast
    ring]
  ring
end Tang
end
section
namespace Tang
noncomputable def meanD (f:ℂ → ℂ) (r:ℝ) :=
  Real.circleAverage (fun z => ‖deriv f z‖) 0 r
noncomputable def meanSq (g:ℂ → ℂ) (r:ℝ) :=
  Real.circleAverage (fun z => ‖g z‖^2) 0 r
lemma derivativeToMean {f:ℂ → ℂ} {L:ℝ} (c:price f ≤ ENNReal.ofReal L)
    (p:0 ≤ L) {r:ℝ} (hr:r ∈ Ioo (0:ℝ) 1):meanD f r ≤ L / (2*π):=by
  have b:=(ENNReal.ofReal_le_ofReal_iff p).mp ((Inverse.mean r hr).trans c)
  rw [meanD,Real.circleAverage_def,smul_eq_mul,div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left b (by positivity)
lemma rootScale {F g:ℂ → ℂ} {n:ℕ} (sgn:ℂ) (sign:‖sgn‖ = 1)
    (e:∀ z ∈ ball (0:ℂ) 1,g z^2 = sgn*n*deriv F z) {r:ℝ} (hr:r ∈ Ioo (0:ℝ) 1) :
    meanSq g r = n * meanD F r:=by
  have q (t:ℝ):‖g (circleMap 0 r t)‖^2 = n*‖deriv F (circleMap 0 r t)‖:=by
    have m:circleMap 0 r t ∈ ball (0:ℂ) 1:=by
      rw [mem_ball_zero_iff,norm_circleMap_zero,abs_of_pos hr.1]
      exact hr.2
    rw [← norm_pow,e _ m,norm_mul,norm_mul,sign,Complex.norm_natCast,one_mul]
  rw [meanSq,meanD,Real.circleAverage_def,Real.circleAverage_def,smul_eq_mul,smul_eq_mul]
  simp_rw [q]
  rw [intervalIntegral.integral_const_mul]
  ring
lemma seedScale {n:ℕ} (hn:0 < n) {r:ℝ} (hr:r ∈ Ioo (0:ℝ) 1) :
    meanSq (seed n) r = n * meanD (reference n) r:=by
  apply rootScale (-1) (by simp) _ hr
  intro z hz
  rw [referenceD n hz]
  push_cast
  have nz:(n:ℂ) ≠ 0:=by exact_mod_cast hn.ne'
  field_simp
namespace Inverse
variable {n:ℕ} {p:ℂ[X]} {F:ℂ → ℂ} (C:Inverse n p F)
include C
lemma normalizedBound {r:ℝ} (hr:r ∈ Ioo (0:ℝ) 1) :
    meanD (phi p F) r ≤ (price F).toReal / (2*π):=by
  have pz:=norm_pos_iff.mpr C.atZero
  have fz:=norm_pos_iff.mpr C.centerPos
  have h:r*‖p.eval 0‖ ∈ Ioo (0:ℝ) 1 :=
    ⟨mul_pos hr.1 pz,(mul_le_of_le_one_right hr.1.le C.pUpper).trans_lt hr.2⟩
  have b:=derivativeToMean (ENNReal.ofReal_toReal
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top C.price8)).ge ENNReal.toReal_nonneg h
  rw [meanD,C.normalizedMean r hr]
  exact (mul_le_mul_of_nonneg_left b (div_pos pz fz).le).trans
    (mul_le_of_le_one_left (by positivity) ((div_le_one fz).mpr C.leRoot))
lemma witness:∃ R ∈ Ioo (0:ℝ) 1,(price F).toReal/(2*π) < meanD (reference n) R:=by
  have h:=C.cheap.trans_le (referenceBound (by have:=C.high;omega))
  unfold price at h
  obtain ⟨R,e⟩:=lt_iSup_iff.mp h
  obtain ⟨hr,cmp⟩:=lt_iSup_iff.mp e
  have low:=ENNReal.toReal_lt_toReal (ne_top_of_lt cmp) ENNReal.ofReal_ne_top |>.mpr cmp
  rw [ENNReal.toReal_ofReal (ENNReal.ofReal_pos.mp (bot_le.trans_lt cmp)).le] at low
  refine ⟨_,hr,?_⟩
  rw [meanD,Real.circleAverage_def,smul_eq_mul,div_eq_inv_mul]
  exact mul_lt_mul_of_pos_left low (by positivity)
lemma squareRoot :
    ∃ g:ℂ → ℂ,AnalyticOnNhd ℂ g (ball 0 1) ∧
      (∀ z ∈ ball (0:ℂ) 1,g z^2 = -(n:ℂ)*deriv (phi p F) z) ∧
      ∃ B:ℝ,(∀ r ∈ Ioo (0:ℝ) 1,meanSq g r ≤ B) ∧
        ∃ R ∈ Ioo (0:ℝ) 1,B < meanSq (seed n) R:=by
  have conn:IsConnected (ball (0:ℂ) 1) :=
    (convex_ball _ _).isConnected ⟨0,mem_ball_self one_pos⟩
  have d:AnalyticOnNhd ℂ (fun z => -(n:ℂ)*deriv (phi p F) z) (ball 0 1) :=
    analyticOnNhd_const.mul C.normalizedAnalytic.deriv
  have nz:∀ z ∈ ball (0:ℂ) 1,-(n:ℂ)*deriv (phi p F) z ≠ 0 :=
    fun z hz => mul_ne_zero (neg_ne_zero.mpr (by exact_mod_cast C.pos.ne')) (C.normalizedRegular _ hz)
  obtain ⟨g,gc,e⟩:=RM.exists_holo_sqrt isOpen_ball isBounded_ball conn diskComplement
    d.differentiableOn nz
  obtain ⟨R,hr,k⟩:=C.witness
  refine ⟨g,gc.analyticOnNhd isOpen_ball,e,n*((price F).toReal/(2*π)),?_,R,hr,?_⟩
  · intro r h
    rw [rootScale (F:=phi p F) (n:=n) (-1) (by simp) (by simpa using e) h]
    exact mul_le_mul_of_nonneg_left (C.normalizedBound h) C.pos.le
  rw [seedScale (by have:=C.high;omega) hr]
  exact mul_lt_mul_of_pos_left k C.pos
end Inverse
end Tang
end
section
namespace Tang
namespace Mellin
noncomputable def phase (a θ:ℝ):=Complex.exp (((a*(θ-π):ℝ):ℂ)*Complex.I)
lemma monomial (a r θ:ℝ) (j:ℕ) :
    phase a θ * circleMap 0 r θ ^ j =
      ((r:ℂ)^j * (-1)^j) *
        Complex.exp ((((a+j)*(θ-π):ℝ):ℂ)*Complex.I):=by
  rw [circleMap_zero,mul_pow,phase]
  calc _ = (r:ℂ)^j * (Complex.exp ((π:ℂ)*Complex.I)^j *
      Complex.exp ((((a+j)*(θ-π):ℝ):ℂ)*Complex.I)):=by
        rw [← Complex.exp_natCast_mul,← Complex.exp_natCast_mul,← Complex.exp_add]
        rw [← mul_assoc (Complex.exp _) _ _,mul_comm (Complex.exp _) ((r:ℂ)^j),mul_assoc,
          ← Complex.exp_add]
        congr 2
        push_cast
        ring
       _ = _:=by rw [Complex.exp_pi_mul_I,mul_assoc]
lemma phaseIntegral {a:ℝ} (ap:0 < a) (j:ℕ) :
    (∫ θ in (0:ℝ)..2*π,Complex.exp ((((a+j)*(θ-π):ℝ):ℂ)*Complex.I)) =
      (((a+j:ℝ)⁻¹:ℝ):ℂ) * (2 * ((-1:ℂ)^j * (Real.sin (a*π):ℂ))):=by
  let f (x:ℝ):=Complex.exp ((x:ℂ)*Complex.I)
  have ne:a+(j:ℝ) ≠ 0:=by positivity
  rw [intervalIntegral.integral_comp_sub_right
    (fun y:ℝ => f ((a+j)*y)) π,zero_sub,show (2:ℝ)*π-π = π by ring]
  rw [intervalIntegral.integral_comp_mul_left f ne,mul_neg]
  unfold f
  rw [integral_exp_mul_I_eq_sin,add_mul,Real.sin_add_nat_mul_pi,Complex.real_smul]
  push_cast
  ring
lemma rayIntegral {a:ℝ} (ap:0 < a) (j:ℕ) :
    (∫ t in (0:ℝ)..1,(t^(a-1):ℝ) * t^j) = (a+j:ℝ)⁻¹:=by
  calc _ = ∫ t in (0:ℝ)..1,t^(a-1+j:ℝ):=by
        apply intervalIntegral.integral_congr_ae
        filter_upwards with t ht
        rw [uIoc_of_le zero_le_one] at ht
        rw [Real.rpow_add ht.1,Real.rpow_natCast]
       _ = _:=by
        have hj:0 ≤ (j:ℝ):=by positivity
        rw [integral_rpow (Or.inl (by linarith)),show a-1+j+1 = a+(j:ℝ) by ring,
          Real.one_rpow,Real.zero_rpow (by positivity),sub_zero,one_div]
end Mellin
end Tang
end
section
namespace Tang
namespace Mellin
noncomputable def rayWeight (a x:ℝ):=(x^(a-1):ℝ)
noncomputable def cutoff (c:ℕ → ℂ) (N:ℕ) (z:ℂ):=∑ i ∈ Finset.range N,c i*z^i
lemma rayGood {a:ℝ} (ap:0 < a) {f:ℝ → ℂ} (h:ContinuousOn f (Icc 0 1)) :
    IntervalIntegrable (fun x:ℝ => (rayWeight a x:ℂ) * f x) volume 0 1:=by
  have u:IntervalIntegrable (rayWeight a) volume 0 1 :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  have k:=u.smul_continuousOn (f:=rayWeight a) (g:=f)
    (by rwa [uIcc_of_le zero_le_one])
  simpa only [Complex.real_smul] using k
lemma phaseCoeff {a:ℝ} (ap:0 < a) (j:ℕ) (r:ℝ) (b:ℂ) :
    (∫ θ in (0:ℝ)..2*π,phase a θ * (b * circleMap 0 r θ ^ j)) =
    (2*Real.sin (a*π):ℂ) * ∫ x in (0:ℝ)..1,
      (rayWeight a x:ℂ) * (b * ((r*x:ℝ):ℂ)^j):=by
  have L (θ:ℝ):phase a θ * (b * circleMap 0 r θ^j) =
      (b*((r:ℂ)^j * (-1)^j)) * Complex.exp ((((a+j)*(θ-π):ℝ):ℂ)*Complex.I):=by
    rw [mul_left_comm,monomial]
    ring
  have R (x:ℝ):(rayWeight a x:ℂ) * (b * ((r*x:ℝ):ℂ)^j) =
      (b*(r:ℂ)^j) * (((x^(a-1):ℝ) * x^j:ℝ):ℂ):=by
    unfold rayWeight
    rw [Complex.ofReal_mul,Complex.ofReal_mul,Complex.ofReal_pow,mul_pow]
    ring
  simp_rw [L,R]
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,phaseIntegral ap,
    intervalIntegral.integral_ofReal,rayIntegral ap]
  have sign:((-1:ℂ)^j)^2 = 1:=by rw [← pow_mul,mul_comm,pow_mul];norm_num
  ring_nf
  rw [pow_mul,sign,mul_one]
lemma phasePoly {a:ℝ} (ap:0 < a) (N:ℕ) (r:ℝ) (c:ℕ → ℂ) :
    (∫ θ in (0:ℝ)..2*π,phase a θ * cutoff c N (circleMap 0 r θ)) =
     (2*Real.sin (a*π):ℂ) * ∫ x in (0:ℝ)..1,
      (rayWeight a x:ℂ) * cutoff c N ((r*x:ℝ):ℂ):=by
  let g (i:ℕ) (θ:ℝ):=phase a θ * (c i * circleMap 0 r θ ^ i)
  let h (i:ℕ) (t:ℝ):=(rayWeight a t:ℂ) * (c i * ((r*t:ℝ):ℂ)^i)
  have gc (i:ℕ):Continuous (g i):=by unfold g phase;fun_prop
  have hc (i:ℕ):IntervalIntegrable (h i) volume 0 1 :=
    rayGood ap (f:=fun t => c i * ((r*t:ℝ):ℂ)^i) (by fun_prop)
  simp only [cutoff,Finset.mul_sum]
  rw [intervalIntegral.integral_finsetSum (f:=g)
    (fun i _ => (gc i).intervalIntegrable _ _),
    intervalIntegral.integral_finsetSum (f:=h) (fun i _ => hc i),Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => phaseCoeff ap _ _ _
end Mellin
end Tang
end
section
namespace Tang
namespace Mellin
variable {F:ℂ → ℂ} {a r:ℝ}
lemma sumTaylor (h:AnalyticOnNhd ℂ F (ball 0 1)) {z:ℂ} (hz:‖z‖ < 1) :
    HasSum (fun j => coeff F j * z^j) (F z):=by
  apply (Complex.hasSum_taylorSeries_on_ball h.differentiableOn (mem_ball_zero_iff.mpr hz)).congr
  intro S
  apply Finset.sum_congr rfl
  intro j _
  simp only [sub_zero,smul_eq_mul,coeff,div_eq_mul_inv]
  ring
lemma cutoffBound (h:AnalyticOnNhd ℂ F (ball 0 1)) (hr:r ∈ Ioo (0:ℝ) 1) :
    ∃ B:ℝ,∀ z:ℂ,‖z‖ ≤ r → ∀ N,‖cutoff (coeff F) N z‖ ≤ B:=by
  have m:‖(r:ℂ)‖ < 1:=by simpa [abs_of_pos hr.1] using hr.2
  have k:=(sumTaylor h m).summable.norm
  refine ⟨_,fun z hz N => (norm_sum_le _ _).trans (le_trans ?_
    (k.sum_le_tsum (Finset.range N) (fun i _ => norm_nonneg _)))⟩
  apply Finset.sum_le_sum
  intro j _
  rw [norm_mul,norm_mul,norm_pow,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr.1]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hz j) (norm_nonneg _)
lemma phaseNorm (a θ:ℝ):‖phase a θ‖ = 1:=by simp [phase,Complex.norm_exp]
lemma phaseAnalytic (h:AnalyticOnNhd ℂ F (ball 0 1)) (ap:0 < a)
    (hr:r ∈ Ioo (0:ℝ) 1) :
    (∫ θ in (0:ℝ)..2*π,phase a θ * F (circleMap 0 r θ)) =
     (2*Real.sin (a*π):ℂ) * ∫ x in (0:ℝ)..1,(rayWeight a x:ℂ) * F ((r*x:ℝ):ℂ):=by
  let f:=cutoff (coeff F)
  obtain ⟨B,b⟩:=cutoffBound h hr
  have c (θ:ℝ):‖circleMap 0 r θ‖ ≤ r:=by rw [norm_circleMap_zero,abs_of_pos hr.1]
  have cc (N:ℕ):Continuous (f N):=by unfold f cutoff;fun_prop
  have H (N:ℕ):Continuous (fun θ => phase a θ * f N (circleMap 0 r θ)):=by
    apply Continuous.mul
    · unfold phase;fun_prop
    exact (cc N).comp (continuous_circleMap 0 r)
  have l:Tendsto (fun N => ∫ θ in (0:ℝ)..2*π,phase a θ * f N (circleMap 0 r θ)) atTop
      (𝓝 (∫ θ in (0:ℝ)..2*π,phase a θ * F (circleMap 0 r θ))):=by
    apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => B)
    · exact Eventually.of_forall fun N => (H N).aestronglyMeasurable
    · refine Eventually.of_forall fun N => Eventually.of_forall fun θ _ => ?_
      rw [norm_mul,phaseNorm,one_mul]
      exact b _ (c _) N
    · exact intervalIntegrable_const
    exact Eventually.of_forall fun t _ =>
      (sumTaylor h ((c t).trans_lt hr.2)).tendsto_sum_nat.const_mul _
  have on (x:ℝ) (hx:x ∈ uIoc (0:ℝ) 1):0 ≤ rayWeight a x ∧ ‖((r*x:ℝ):ℂ)‖ ≤ r:=by
    rw [uIoc_of_le zero_le_one] at hx
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (mul_pos hr.1 hx.1)]
    exact ⟨Real.rpow_nonneg hx.1.le _,mul_le_of_le_one_right hr.1.le hx.2⟩
  have k:Tendsto (fun N => ∫ x in (0:ℝ)..1,(rayWeight a x:ℂ) * f N ((r*x:ℝ):ℂ)) atTop
      (𝓝 (∫ x in (0:ℝ)..1,(rayWeight a x:ℂ) * F ((r*x:ℝ):ℂ))):=by
    apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun x => rayWeight a x * B)
    · refine Eventually.of_forall fun N => ?_
      exact (show Measurable (fun x => (rayWeight a x:ℂ) * f N ((r*x:ℝ):ℂ)) by
        unfold rayWeight
        exact Measurable.mul (by fun_prop) ((cc N).measurable.comp (by fun_prop))).aestronglyMeasurable
    · refine Eventually.of_forall fun N => Eventually.of_forall fun x hx => ?_
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (on x hx).1]
      exact mul_le_mul_of_nonneg_left (b _ (on x hx).2 N) (on x hx).1
    · have d:IntervalIntegrable (rayWeight a) volume 0 1 :=
        intervalIntegral.intervalIntegrable_rpow' (by linarith)
      exact d.mul_const B
    exact Eventually.of_forall fun t ht =>
      (sumTaylor h ((on t ht).2.trans_lt hr.2)).tendsto_sum_nat.const_mul _
  exact tendsto_nhds_unique_of_eventuallyEq l (k.const_mul _)
    (Eventually.of_forall fun N => phasePoly ap N r (coeff F))
end Mellin
end Tang
end
section
namespace Tang
namespace Mellin
lemma polar (θ:ℝ) :
    1-circleMap 0 1 θ = ((2 * Real.sin (θ/2):ℝ):ℂ) *
      Complex.exp ((((θ-π)/2:ℝ):ℂ)*Complex.I):=by
  rw [circleMap_zero,Complex.ofReal_one,one_mul,sub_div]
  apply Complex.ext
  · rw [Complex.sub_re,Complex.one_re,Complex.exp_ofReal_mul_I_re,Complex.re_ofReal_mul,
      Complex.exp_ofReal_mul_I_re,Real.cos_sub_pi_div_two]
    have c:=Real.cos_two_mul (θ/2)
    rw [mul_div_cancel₀ _ (by norm_num:(2:ℝ) ≠ 0)] at c
    nlinarith [Real.sin_sq_add_cos_sq (θ/2)]
  rw [Complex.sub_im,Complex.one_im,Complex.exp_ofReal_mul_I_im,Complex.im_ofReal_mul,
    Complex.exp_ofReal_mul_I_im,Real.sin_sub_pi_div_two]
  have c:=Real.sin_two_mul (θ/2)
  rw [mul_div_cancel₀ _ (by norm_num:(2:ℝ) ≠ 0)] at c
  linarith
lemma arcP {θ:ℝ} (ht:θ ∈ Ioo (0:ℝ) (2*π)):0 < 2*Real.sin (θ/2) :=
  mul_pos two_pos (Real.sin_pos_of_pos_of_lt_pi (by linarith [ht.1]) (by linarith [ht.2]))
lemma turnArg {θ:ℝ} (ht:θ ∈ Ioo (0:ℝ) (2*π)) :
    (1-circleMap 0 1 θ).arg = (θ-π)/2:=by
  rw [polar,Complex.arg_ofReal_mul (arcP ht) _]
  have a:=Circle.arg_exp (x:=(θ-π)/2) (by linarith [Real.pi_pos,ht.1])
    (by linarith [Real.pi_pos,ht.2])
  simpa only [Circle.coe_exp] using a
lemma spoke {θ:ℝ} (ht:θ ∈ Ioo (0:ℝ) (2*π)) :
    1-circleMap 0 1 θ ∈ Complex.slitPlane:=by
  left
  rw [polar,sub_div,Complex.re_ofReal_mul,Complex.exp_ofReal_mul_I_re,Real.cos_sub_pi_div_two]
  exact mul_pos (arcP ht) (by linarith [arcP ht])
lemma rayModel {θ:ℝ} (ht:θ ∈ Ioo (0:ℝ) (2*π)) (a:ℝ) :
    phase a θ * ((1-circleMap 0 1 θ)^(-(a:ℂ)))^2 =
      (‖((1-circleMap 0 1 θ)^(-(a:ℂ)))^2‖:ℂ):=by
  let w:=1-circleMap 0 1 θ
  have ne:w ≠ 0:=Complex.slitPlane_ne_zero (spoke ht)
  have E:phase a θ * (w^(-(a:ℂ)))^2 = Complex.exp (((Real.log ‖w‖ * (-2*a):ℝ):ℂ)):=by
    rw [phase,Complex.cpow_def_of_ne_zero ne,← Complex.exp_natCast_mul,← Complex.exp_add]
    have g:Complex.log w = (Real.log ‖w‖:ℂ) + (((θ-π)/2:ℝ):ℂ)*Complex.I:=by
      rw [Complex.log,show w.arg = (θ-π)/2 from turnArg ht]
    rw [g]
    congr 1
    push_cast
    ring
  have N:=congrArg norm E
  rw [norm_mul,phaseNorm,one_mul,← Complex.ofReal_exp,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _)] at N
  change phase a θ * (w^(-(a:ℂ)))^2 = (‖(w^(-(a:ℂ)))^2‖:ℂ)
  rw [E,N,Complex.ofReal_exp]
end Mellin
end Tang
end
section
namespace Tang
namespace Mellin
variable {n:ℕ}
lemma expo (h:8 ≤ n):0 < exponent n ∧ exponent n < 1/2:=by
  have lo:(8:ℝ) ≤ n:=by exact_mod_cast h
  have p:0 < (n:ℝ):=by linarith
  have l:(n:ℝ)⁻¹ ≤ 1/8:=by field_simp;linarith
  have q:0 < (n:ℝ)⁻¹:=inv_pos.mpr p
  unfold exponent
  constructor <;> linarith
lemma sig (h:8 ≤ n):0 < Real.sin (exponent n * π):=by
  have b:=expo h
  exact Real.sin_pos_of_pos_of_lt_pi (mul_pos b.1 Real.pi_pos)
    (mul_lt_of_lt_one_left Real.pi_pos (by linarith [b.2]))
lemma angle {θ r:ℝ} (ht:θ ∈ Ioo (0:ℝ) (2*π)) (hr:r ∈ Ioo (0:ℝ) 1) :
    Real.sin (θ/2) ≤ ‖1-circleMap 0 r θ‖:=by
  have d:=norm_sub_le_norm_sub_add_norm_sub (1:ℂ) (circleMap 0 r θ) (circleMap 0 1 θ)
  have m:=norm_sub_norm_le (1:ℂ) (circleMap 0 r θ)
  rw [norm_one,norm_circleMap_zero,abs_of_pos hr.1] at m
  have e:‖circleMap 0 r θ-circleMap 0 1 θ‖ = 1-r:=by
    rw [circleMap_zero,circleMap_zero,← sub_mul,norm_mul,Complex.norm_exp_ofReal_mul_I,
      mul_one,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,abs_of_neg (sub_neg.mpr hr.2)]
    ring
  rw [e,polar,norm_mul,Complex.norm_exp_ofReal_mul_I,mul_one,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos (arcP ht)] at d
  linarith
noncomputable def cap (n:ℕ) (θ:ℝ):ℝ :=
  π^(2*exponent n) * (θ^(-2*exponent n) + (2*π-θ)^(-2*exponent n))
lemma capInt (h:8 ≤ n):IntervalIntegrable (cap n) volume 0 (2*π):=by
  have s:=(expo h).2
  have c:IntervalIntegrable (fun x:ℝ => x^(-2*exponent n)) volume 0 (2*π) :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  have d:=c.comp_sub_left (2*π)
  rw [sub_self,sub_zero] at d
  exact (c.add d.symm).const_mul _
lemma angularCap (h:8 ≤ n) {θ r:ℝ} (ht:θ ∈ Ioo (0:ℝ) (2*π))
    (hr:r ∈ Ioo (0:ℝ) 1):‖seed n (circleMap 0 r θ)‖^2 ≤ cap n θ:=by
  have aux {x:ℝ} (px:0 < x) (ux:x ≤ π) (eq:Real.sin (x/2) = Real.sin (θ/2)) :
      ‖seed n (circleMap 0 r θ)‖^2 ≤ π^(2*exponent n)*x^(-2*exponent n):=by
    have l:x/π ≤ ‖1-circleMap 0 r θ‖:=by
      have k:=Real.mul_le_sin (by linarith:0 ≤ x/2) (by linarith)
      rw [eq] at k
      rw [show x/π = 2/π*(x/2) by ring]
      exact k.trans (angle ht hr)
    have p:=(expo h).1
    rw [seed,← Complex.ofReal_neg,Complex.norm_cpow_real,← Real.rpow_mul_natCast (norm_nonneg _)]
    rw [show -exponent n * (↑(2:ℕ):ℝ) = -2*exponent n by push_cast;ring]
    apply le_trans (Real.rpow_le_rpow_of_nonpos (div_pos px Real.pi_pos) l (by linarith))
    rw [Real.div_rpow px.le Real.pi_pos.le,neg_mul,Real.rpow_neg Real.pi_pos.le]
    simp [div_eq_mul_inv,mul_comm]
  rw [cap,mul_add]
  rcases le_total θ π with p|p
  · exact (aux ht.1 p rfl).trans (le_add_of_nonneg_right
      (by have:=sub_pos.mpr ht.2;positivity))
  have m:Real.sin ((2*π-θ)/2) = Real.sin (θ/2):=by
    rw [show (2*π-θ)/2 = π-θ/2 by ring,Real.sin_pi_sub]
  exact (aux (sub_pos.mpr ht.2) (by linarith) m).trans
    (le_add_of_nonneg_left (by have:=ht.1;positivity))
end Mellin
end Tang
end
section
namespace Tang
namespace Mellin
variable {n:ℕ} {g:ℂ → ℂ} {a r:ℝ}
noncomputable def miss (a θ:ℝ) (w:ℂ):=‖w‖^2 - (phase a θ * w^2).re
noncomputable def form (a:ℝ) (g:ℂ → ℂ) (r:ℝ) :=
  ∫ x in (0:ℝ)..1,rayWeight a x * (g ((r*x:ℝ):ℂ)^2).re
noncomputable def defect (a:ℝ) (g:ℂ → ℂ) (r:ℝ) :=
  ∫ θ in (0:ℝ)..2*π,miss a θ (g (circleMap 0 r θ))
lemma missNN (a θ:ℝ) (w:ℂ):0 ≤ miss a θ w:=by
  have h:=Complex.re_le_norm (phase a θ * w^2)
  rw [norm_mul,phaseNorm,one_mul,norm_pow] at h
  exact sub_nonneg.mpr h
lemma missBound (a θ:ℝ) (w:ℂ):‖miss a θ w‖ ≤ 2*‖w‖^2:=by
  have h:=Complex.abs_re_le_norm (phase a θ * w^2)
  rw [norm_mul,phaseNorm,one_mul,norm_pow,abs_le] at h
  rw [Real.norm_of_nonneg (missNN _ _ _),miss]
  linarith
lemma nonneg (a:ℝ) (g:ℂ → ℂ) (r:ℝ):0 ≤ defect a g r :=
  intervalIntegral.integral_nonneg Real.two_pi_pos.le fun _ _ => missNN _ _ _
lemma onCircle (h:AnalyticOnNhd ℂ g (ball 0 1)) (hr:r ∈ Ioo (0:ℝ) 1) :
    Continuous (fun θ => g (circleMap 0 r θ)) :=
  h.continuousOn.comp_continuous (continuous_circleMap 0 r) (fun θ => by
    rw [mem_ball_zero_iff,norm_circleMap_zero,abs_of_pos hr.1]
    exact hr.2)
lemma onRay (h:AnalyticOnNhd ℂ g (ball 0 1)) (hr:r ∈ Ioo (0:ℝ) 1) :
    ContinuousOn (fun x => g ((r*x:ℝ):ℂ)) (Icc 0 1) :=
  h.continuousOn.comp (show ContinuousOn (fun x => ((r*x:ℝ):ℂ)) (Icc 0 1) by fun_prop)
    fun x hx => by
      rw [mem_ball_zero_iff,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg hr.1.le hx.1)]
      exact (mul_le_of_le_one_right hr.1.le hx.2).trans_lt hr.2
lemma exactForm (h:AnalyticOnNhd ℂ g (ball 0 1)) (ap:0 < a)
    (hr:r ∈ Ioo (0:ℝ) 1) :
    defect a g r = 2*π * meanSq g r - 2*Real.sin (a*π) * form a g r:=by
  let F (w:ℂ):=g w ^ 2
  have f:AnalyticOnNhd ℂ F (ball 0 1):=h.pow _
  have c:Continuous (fun θ => phase a θ * F (circleMap 0 r θ)) :=
    (show Continuous (phase a) by unfold phase;fun_prop).mul (onCircle f hr)
  have d:Continuous (fun θ => ‖g (circleMap 0 r θ)‖^2):=(onCircle h hr).norm.pow _
  have e:Continuous (fun θ => (phase a θ * F (circleMap 0 r θ)).re) :=
    Complex.continuous_re.comp c
  have H:=congrArg Complex.re (phaseAnalytic f ap hr)
  have re {u v:ℝ} {k:ℝ → ℂ} (ik:IntervalIntegrable k volume u v) :
      (∫ θ in u..v,(k θ).re) = (∫ θ in u..v,k θ).re :=
    Complex.reCLM.intervalIntegral_comp_comm ik
  rw [← re (c.intervalIntegrable _ _),← Complex.ofReal_ofNat,← Complex.ofReal_mul,
    Complex.re_ofReal_mul,← re (rayGood ap (onRay f hr))] at H
  simp only [Complex.re_ofReal_mul,F] at H
  rw [defect,meanSq,Real.circleAverage_def,smul_eq_mul,← mul_assoc,mul_inv_cancel₀
    (show 2*π ≠ 0 by positivity),one_mul]
  unfold miss form
  rw [intervalIntegral.integral_sub (d.intervalIntegrable _ _) (e.intervalIntegrable _ _)]
  rw [H]
end Mellin
end Tang
end
section
namespace Tang
namespace Mellin
variable {n:ℕ} {g:ℂ → ℂ} {a r:ℝ}
lemma seedAnalytic (n:ℕ):AnalyticOnNhd ℂ (seed n) (ball 0 1) :=
  powerOn _
lemma innerAE:∀ᵐ θ:ℝ,θ ∈ uIoc (0:ℝ) (2*π) → θ ∈ Ioo (0:ℝ) (2*π):=by
  filter_upwards [volume.ae_ne (2*π)] with θ hn ht
  rw [uIoc_of_le Real.two_pi_pos.le] at ht
  exact ⟨ht.1,lt_of_le_of_ne ht.2 hn⟩
lemma modelZero (h:8 ≤ n):Tendsto (defect (exponent n) (seed n)) (𝓝[<] 1) (𝓝 0):=by
  let a:=exponent n
  let Y (r θ:ℝ):=miss a θ (seed n (circleMap 0 r θ))
  have t:Tendsto (fun r => ∫ θ in (0:ℝ)..2*π,Y r θ) (𝓝[<] 1)
      (𝓝 (∫ _ in (0:ℝ)..2*π,(0:ℝ))):=by
    apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun θ => 2*cap n θ)
    · filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ) < 1 by norm_num)] with r hr
      have c:=onCircle (seedAnalytic n) hr
      apply Continuous.aestronglyMeasurable
      unfold Y miss phase
      fun_prop
    · filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ) < 1 by norm_num)] with r hr
      filter_upwards [innerAE] with θ m ht
      exact (missBound _ _ _).trans (mul_le_mul_of_nonneg_left (angularCap h (m ht) hr) zero_le_two)
    · exact (capInt h).const_mul _
    filter_upwards [innerAE] with θ m ht
    have K:ContinuousAt (fun r:ℝ => seed n (circleMap 0 r θ)) 1:=by
      exact (Complex.hasStrictDerivAt_cpow_const (c:=-(exponent n:ℂ)) (spoke (m ht))).hasDerivAt.continuousAt.comp
        (f:=fun r:ℝ => 1-circleMap 0 r θ) (x:=1)
        (show ContinuousAt (fun r:ℝ => 1-circleMap 0 r θ) 1 by unfold circleMap;fun_prop)
    have D:ContinuousAt (fun r => Y r θ) 1:=by unfold Y miss;fun_prop
    have E:Y 1 θ = 0:=by
      unfold Y miss seed
      rw [rayModel (m ht),Complex.ofReal_re,norm_pow,sub_self]
    exact E ▸ D.continuousWithinAt (s:=Iio 1)
  unfold defect
  simpa [Y,a] using t
end Mellin
end Tang
end
section
namespace Tang
namespace Mellin
variable {n:ℕ} {g:ℂ → ℂ} {a r:ℝ}
lemma increase (h:AnalyticOnNhd ℂ g (ball 0 1)) {R:ℝ}
    (hr:r ∈ Ioo (0:ℝ) 1) (hR:R ∈ Ioo (0:ℝ) 1) (le:R ≤ r) :
    meanSq g R ≤ meanSq g r:=by
  refine hasSum_le (fun j => ?_) (EHP.analytic_circle_parseval g R hR.1
    (h.mono (closedBall_subset_ball hR.2))) (EHP.analytic_circle_parseval g r hr.1
    (h.mono (closedBall_subset_ball hr.2)))
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hR.1.le le _) (sq_nonneg _)
lemma strict (h:AnalyticOnNhd ℂ g (ball 0 1)) (high:8 ≤ n) {B:ℝ}
    (v:∀ r ∈ Ioo (0:ℝ) 1,meanSq g r ≤ B) {R:ℝ} (hr:R ∈ Ioo (0:ℝ) 1)
    (gap:B < meanSq (seed n) R) :
    ∃ δ:ℝ,0 < δ ∧ ∀ᶠ r in 𝓝[<] (1:ℝ),
      δ + defect (exponent n) g r <
        2*Real.sin (exponent n*π) * (form (exponent n) (seed n) r - form (exponent n) g r):=by
  let δ:=π*(meanSq (seed n) R - B)
  have dp:0 < δ:=mul_pos Real.pi_pos (sub_pos.mpr gap)
  refine ⟨δ,dp,?_⟩
  filter_upwards [(modelZero high).eventually (gt_mem_nhds dp),Ioo_mem_nhdsLT hr.2] with r b l
  have m:r ∈ Ioo (0:ℝ) 1:=⟨hr.1.trans l.1,l.2⟩
  have k:defect (exponent n) (seed n) r < δ:=b
  have u:=increase (seedAnalytic n) m hr l.1.le
  rw [exactForm (seedAnalytic n) (expo high).1 m] at k
  rw [exactForm h (expo high).1 m]
  unfold δ at *
  linarith [mul_le_mul_of_nonneg_left (v r m) Real.pi_pos.le,mul_le_mul_of_nonneg_left u Real.pi_pos.le]
end Mellin
end Tang
end
section
namespace Tang
namespace Mellin
variable {n:ℕ} {g:ℂ → ℂ} {a r:ℝ}
lemma primitive {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f:ℝ → E} (h:IntervalIntegrable f volume 0 1) :
    Tendsto (fun b => ∫ t in (0:ℝ)..b,f t) (𝓝[<] (1:ℝ)) (𝓝 (∫ t in (0:ℝ)..1,f t)):=by
  have C:=intervalIntegral.continuousOn_primitive_interval' h (left_mem_uIcc)
  apply (C 1 right_mem_uIcc).tendsto.mono_left
  exact le_inf nhdsWithin_le_nhds (le_principal_iff.mpr (by
    rw [uIcc_of_le zero_le_one]
    exact mem_of_superset (Ioo_mem_nhdsLT zero_lt_one) Ioo_subset_Icc_self))
lemma partialInt {E:Type*} [NormedAddCommGroup E] {f:ℝ → E} (M:ℝ)
    (c:∀ b ∈ Ioo (0:ℝ) 1,IntervalIntegrable f volume 0 b)
    (v:∀ b ∈ Ioo (0:ℝ) 1,(∫ t in (0:ℝ)..b,‖f t‖) ≤ M) :
    IntervalIntegrable f volume 0 1:=by
  let R (b:ℝ):=if b ∈ Ioo (0:ℝ) 1 then b else 1/2
  have mem (b:ℝ):R b ∈ Ioo (0:ℝ) 1:=by unfold R;split <;> first | assumption | norm_num
  have e:R =ᶠ[𝓝[<] (1:ℝ)] id:=by
    filter_upwards [Ioo_mem_nhdsLT (by norm_num:(0:ℝ)<1)] with b hb
    exact ite_eq_left hb
  have l:Tendsto R (𝓝[<] 1) (𝓝 1):=(tendsto_id.mono_left nhdsWithin_le_nhds).congr' e.symm
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
  apply integrableOn_Ioc_of_intervalIntegral_norm_bounded_right (I:=M) _ l
  · apply Eventually.of_forall
    intro b
    rw [← intervalIntegral.integral_of_le (mem b).1.le]
    exact v _ (mem b)
  intro b
  exact (c _ (mem b)).1
lemma rayBound {B:ℝ} (h:AnalyticOnNhd ℂ g (ball 0 1))
    (v:∀ r ∈ Ioo (0:ℝ) 1,meanSq g r ≤ B) {b:ℝ} (hb:b ∈ Ioo (0:ℝ) 1) :
    (∫ t in (0:ℝ)..b,‖g t‖^2) + 1.32 * ‖g 0‖^2 ≤ π * B:=by
  simpa [sample] using (Rank.fit hb).restriction Real.pi_pos.le h v (u:=1) (by simp)
lemma raySquare {B:ℝ} (h:AnalyticOnNhd ℂ g (ball 0 1))
    (v:∀ r ∈ Ioo (0:ℝ) 1,meanSq g r ≤ B) :
    IntervalIntegrable (fun t:ℝ => ‖g t‖^2) volume 0 1:=by
  apply partialInt (π*B)
  · intro b hb
    have c:ContinuousOn (fun t:ℝ => g t) (Icc 0 b):=h.continuousOn.comp
      Complex.continuous_ofReal.continuousOn fun x hx => by
        rw [mem_ball_zero_iff,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hx.1]
        exact hx.2.trans_lt hb.2
    exact (c.norm.pow 2).intervalIntegrable_of_Icc hb.1.le
  intro b hb
  simp only [Real.norm_eq_abs,abs_pow,abs_norm]
  linarith [rayBound h v hb,sq_nonneg ‖g 0‖]
end Mellin
end Tang
end
section
namespace Tang
namespace Mellin
variable {n:ℕ} {g:ℂ → ℂ} {a r:ℝ}
lemma rayC (h:AnalyticOnNhd ℂ g (ball 0 1)) {b:ℝ} (lo:0 ≤ b) (up:b < 1) :
    ContinuousOn (fun t:ℝ => g t) (uIcc 0 b):=by
  rw [uIcc_of_le lo]
  exact h.continuousOn.comp Complex.continuous_ofReal.continuousOn fun x hx => by
    rw [mem_ball_zero_iff,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hx.1]
    exact hx.2.trans_lt up
lemma integrateRay {F:ℂ → ℂ} (Fh:AnalyticOnNhd ℂ F (ball 0 1)) (h:AnalyticOnNhd ℂ g (ball 0 1))
    (e:∀ w ∈ ball (0:ℂ) 1,g w^2 = -(n:ℂ)*deriv F w)
    {r:ℝ} (hr:r ∈ Ioo (0:ℝ) 1) :
    (∫ t in (0:ℝ)..r,(g t)^2) = -(n:ℂ)*(F r-F 0):=by
  have L:∀ t ∈ uIcc (0:ℝ) r,HasDerivAt (fun x:ℝ => -(n:ℂ)*F x) (g t^2) t:=by
    intro t ht
    rw [uIcc_of_le hr.1.le] at ht
    have m:(t:ℂ) ∈ ball (0:ℂ) 1:=by
      rw [mem_ball_zero_iff,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ht.1]
      exact ht.2.trans_lt hr.2
    rw [e _ m]
    exact ((Fh _ m).differentiableAt.hasDerivAt.comp_ofReal).const_mul _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt L
    ((rayC h hr.1.le hr.2).pow 2).intervalIntegrable,Complex.ofReal_zero,mul_sub]
lemma squareComplex (h:AnalyticOnNhd ℂ g (ball 0 1))
    (u:IntervalIntegrable (fun t:ℝ => ‖g t‖^2) volume 0 1) :
    IntervalIntegrable (fun t:ℝ => g t^2) volume 0 1:=by
  apply partialInt (∫ t in (0:ℝ)..1,‖g t‖^2)
  · exact fun _ hr => ((rayC h hr.1.le hr.2).pow 2).intervalIntegrable
  intro b hb
  simp_rw [norm_pow]
  exact intervalIntegral.integral_mono_interval le_rfl hb.1.le hb.2.le
    (Eventually.of_forall fun _ => sq_nonneg _) u
lemma weighted {f:ℝ → ℝ} (a:ℝ) (ap:0 < a)
    (hf:IntervalIntegrable f volume 0 1)
    (hc:ContinuousOn f (uIcc 0 (1/2))) :
    IntervalIntegrable (fun x:ℝ => rayWeight a x * f x) volume 0 1:=by
  have u:IntervalIntegrable (rayWeight a) volume 0 (1/2) :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  refine (u.mul_continuousOn hc).trans ?_
  have b:Icc ((1:ℝ)/2) 1 ⊆ Icc 0 1:=Icc_subset_Icc (by norm_num) le_rfl
  have c:ContinuousOn (rayWeight a) (uIcc (1/2) 1):=by
    rw [uIcc_of_le (by norm_num)]
    exact continuousOn_id.rpow_const fun x hx => Or.inl (by change x ≠ 0;linarith [hx.1])
  exact (hf.mono_set (by rwa [uIcc_of_le (by norm_num:(1:ℝ)/2 ≤ 1),
    uIcc_of_le zero_le_one])).continuousOn_mul c
end Mellin
end Tang
end
section
namespace Tang
namespace Mellin
variable {n:ℕ} {g:ℂ → ℂ} {a r:ℝ}
noncomputable def fullForm (a:ℝ) (g:ℂ → ℂ) :=
  ∫ t in (0:ℝ)..1,rayWeight a t * (g t^2).re
lemma formEquality (hr:0 < r) (a:ℝ) (g:ℂ → ℂ) :
    form a g r = r⁻¹ / r^(a-1) * ∫ x in (0:ℝ)..r,rayWeight a x * (g x^2).re:=by
  let f (x:ℝ):=rayWeight a x * (g x^2).re
  have e:(∫ x in (0:ℝ)..1,f (r*x)) = r^(a-1) * form a g r:=by
    rw [form,← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le zero_le_one] at ht
    simp only [f,rayWeight,Real.mul_rpow hr.le ht.1,mul_assoc]
  rw [intervalIntegral.integral_comp_mul_left f hr.ne',smul_eq_mul,mul_zero,mul_one] at e
  have m:=Real.rpow_pos_of_pos hr (a-1)
  rw [div_mul_eq_mul_div,eq_div_iff m.ne',mul_comm]
  exact e.symm
lemma formInt (h:AnalyticOnNhd ℂ g (ball 0 1)) (ap:0 < a)
    (u:IntervalIntegrable (fun t:ℝ => ‖g t‖^2) volume 0 1) :
    IntervalIntegrable (fun t:ℝ => rayWeight a t * (g t^2).re) volume 0 1:=by
  apply weighted a ap
  · have k:=squareComplex h u
    rw [intervalIntegrable_iff] at k ⊢
    exact k.re
  exact Complex.continuous_re.comp_continuousOn
    ((rayC h (by norm_num:(0:ℝ) ≤ 1/2) (by norm_num)).pow 2)
lemma formLimit (h:AnalyticOnNhd ℂ g (ball 0 1)) (ap:0 < a)
    (u:IntervalIntegrable (fun t:ℝ => ‖g t‖^2) volume 0 1) :
    Tendsto (form a g) (𝓝[<] 1) (𝓝 (fullForm a g)):=by
  have x:ContinuousAt (fun r:ℝ => r⁻¹ / r^(a-1)) 1:=by fun_prop (disch:=simp)
  have y:Tendsto (fun r:ℝ => r⁻¹ / r^(a-1)) (𝓝[<] 1) (𝓝 1):=by
    simpa using (x.continuousWithinAt (s:=Iio 1)).tendsto
  have d:=y.mul (primitive (formInt h ap u))
  rw [one_mul] at d
  refine d.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr using (formEquality hr.1 a g).symm
end Mellin
end Tang
end
section
namespace Tang
namespace Mellin
variable {n:ℕ} {g:ℂ → ℂ} {a r:ℝ}
lemma endpoint {F:ℂ → ℂ} (Fh:AnalyticOnNhd ℂ F (ball 0 1))
    (Fc:ContinuousOn F (closedBall 0 1)) (F0:F 0 = 1) (F1:F 1 = 0)
    (h:AnalyticOnNhd ℂ g (ball 0 1))
    (e:∀ w ∈ ball (0:ℂ) 1,g w^2 = -(n:ℂ)*deriv F w)
    (u:IntervalIntegrable (fun t:ℝ => ‖g t‖^2) volume 0 1) :
    (∫ t in (0:ℝ)..1,(g t^2).re) = n:=by
  have near:∀ᶠ r:ℝ in 𝓝[<] 1,r ∈ Ioo (0:ℝ) 1:=Ioo_mem_nhdsLT one_pos
  have d:Tendsto (fun r:ℝ => (r:ℂ)) (𝓝[<] 1) (𝓝[closedBall (0:ℂ) 1] 1):=by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa using (Complex.continuous_ofReal.continuousAt (x:=1)).continuousWithinAt
        (s:=Iio 1) |>.tendsto
    filter_upwards [near] with x hx
    rw [mem_closedBall_zero_iff,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hx.1]
    exact hx.2.le
  have v:=(Fc _ (show (1:ℂ) ∈ closedBall (0:ℂ) 1 by simp)).tendsto.comp d
  have s:=(v.sub_const (F 0)).const_mul (-(n:ℂ))
  have l:=squareComplex h u
  have eq:=tendsto_nhds_unique_of_eventuallyEq (primitive l) s
    (near.mono fun r hr => integrateRay Fh h e hr)
  have r:(∫ t in (0:ℝ)..1,(g t^2).re) = (∫ t in (0:ℝ)..1,g t^2).re :=
    Complex.reCLM.intervalIntegral_comp_comm l
  rw [r,eq,F1,F0]
  simp
lemma seedRad {t:ℝ} (h:t ∈ Ioo (0:ℝ) 1) :
    ‖seed n t‖^2 = (1-t)^(-2*exponent n):=by
  have e:‖1-(t:ℂ)‖ = 1-t:=by
    rw [← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos (sub_pos.mpr h.2)]
  rw [seed,← Complex.ofReal_neg,Complex.norm_cpow_real,e,
    ← Real.rpow_mul_natCast (sub_nonneg.mpr h.2.le)]
  congr 1
  push_cast
  ring
lemma seedInt (h:8 ≤ n):IntervalIntegrable (fun t:ℝ => ‖seed n t‖^2) volume 0 1:=by
  have d:IntervalIntegrable (fun x:ℝ => x^(-2*exponent n)) volume 0 1 :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith [(expo h).2])
  have f:=d.comp_sub_left 1
  rw [sub_self,sub_zero] at f
  refine (intervalIntegrable_congr_ae ?_).mpr f.symm
  filter_upwards [ae_restrict_mem measurableSet_uIoc,
    ae_restrict_of_ae (volume.ae_ne (1:ℝ))] with t ht ne
  rw [uIoc_of_le zero_le_one] at ht
  exact seedRad ⟨ht.1,lt_of_le_of_ne ht.2 ne⟩
lemma seedD (h:8 ≤ n) (w:ℂ) (hw:w ∈ ball (0:ℂ) 1) :
    seed n w^2 = -(n:ℂ)*deriv (reference n) w:=by
  rw [referenceD n hw]
  push_cast
  have nz:(n:ℂ) ≠ 0:=by exact_mod_cast (by omega:n ≠ 0)
  field_simp
lemma seedEndpoint (h:8 ≤ n):(∫ t in (0:ℝ)..1,(seed n t^2).re) = n:=by
  have np:0 < n:=by omega
  exact endpoint (powerOn _) (referenceC np) (by simp)
    (by simp [np.ne']) (seedAnalytic n) (seedD h) (seedInt h)
end Mellin
end Tang
end
section
namespace Tang
open scoped ComplexConjugate
noncomputable def mass (g:ℂ → ℂ):=∑' j,‖coeff g j‖^2
structure Hardy (g:ℂ → ℂ):Prop where
  analytic:AnalyticOnNhd ℂ g (ball 0 1)
  bounded:∃ B:ℝ,∀ r ∈ Ioo (0:ℝ) 1,meanSq g r ≤ B
namespace Hardy
variable {f g:ℂ → ℂ} {a r B:ℝ} {n:ℕ}
lemma summable (h:Hardy g):Summable (fun j => ‖coeff g j‖^2):=by
  obtain ⟨B,b⟩:=h.bounded
  exact summable_of_sum_range_le (fun _ => sq_nonneg _) (bessel h.analytic b)
lemma converges (h:Hardy g):Tendsto (meanSq g) (𝓝[<] 1) (𝓝 (mass g)):=by
  let u (r:ℝ) (j:ℕ):=‖coeff g j‖^2 * r^(2*j)
  have near:∀ᶠ r:ℝ in 𝓝[<] 1,r ∈ Ioo (0:ℝ) 1:=Ioo_mem_nhdsLT one_pos
  have l:Tendsto (fun r => ∑' j,u r j) (𝓝[<] 1) (𝓝 (mass g)):=by
    refine tendsto_tsum_of_dominated_convergence (f:=u) h.summable ?_ ?_
    · intro j
      have c:Continuous (fun r => u r j):=by unfold u;fun_prop
      simpa [u] using (c.continuousAt (x:=1)).continuousWithinAt (s:=Iio 1) |>.tendsto
    filter_upwards [near] with r hr
    intro j
    rw [show u r j = ‖coeff g j‖^2 * r^(2*j) by rfl,Real.norm_of_nonneg
      (mul_nonneg (sq_nonneg _) (pow_nonneg hr.1.le _))]
    exact mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ hr.1.le hr.2.le)
  apply l.congr'
  filter_upwards [near] with r hr
  exact (EHP.analytic_circle_parseval g r hr.1
    (h.analytic.mono (closedBall_subset_ball hr.2))).tsum_eq
lemma limitBound (h:Hardy g) (b:∀ r ∈ Ioo (0:ℝ) 1,meanSq g r ≤ B):mass g ≤ B :=
  le_of_tendsto h.converges (by
    filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ)<1 by norm_num)] with r hr using b r hr)
lemma budget (h:Hardy g) (r:ℝ) (hr:r ∈ Ioo (0:ℝ) 1):meanSq g r ≤ mass g:=by
  apply ge_of_tendsto h.converges
  filter_upwards [Ioo_mem_nhdsLT hr.2] with t ht
  exact Mellin.increase h.analytic ⟨hr.1.trans ht.1,ht.2⟩ hr ht.1.le
lemma radial (h:Hardy g):IntervalIntegrable (fun t:ℝ => ‖g t‖^2) volume 0 1 :=
  Mellin.raySquare h.analytic h.budget
lemma evalZero (h:Hardy g):‖g 0‖^2 ≤ mass g:=by
  simpa [coeff,mass] using h.summable.le_tsum 0 (fun _ _ => sq_nonneg _)
lemma nonneg (h:Hardy g):0 ≤ mass g:=(sq_nonneg _).trans h.evalZero
end Hardy
end Tang
end
section
namespace Tang
open scoped ComplexConjugate
noncomputable def mirror (f:ℂ → ℂ) (z:ℂ):=conj (f (conj z))
noncomputable def evenPart (f:ℂ → ℂ) (z:ℂ):=(f z + mirror f z)/2
noncomputable def oddPart (f:ℂ → ℂ) (z:ℂ):=(f z - mirror f z)/(2*Complex.I)
namespace Hardy
variable {f g:ℂ → ℂ} {a r B:ℝ} {n:ℕ}
lemma evenRay (f:ℂ → ℂ) (x:ℝ):evenPart f x = ((f x).re:ℂ):=by
  rw [evenPart,mirror,Complex.conj_ofReal,Complex.add_conj]
  push_cast
  ring
lemma oddRay (f:ℂ → ℂ) (x:ℝ):oddPart f x = ((f x).im:ℂ):=by
  rw [oddPart,mirror,Complex.conj_ofReal,Complex.sub_conj]
  push_cast
  field_simp
lemma mirrorAnalytic (h:AnalyticOnNhd ℂ f (ball 0 1)) :
    AnalyticOnNhd ℂ (mirror f) (ball 0 1):=by
  apply DifferentiableOn.analyticOnNhd _ isOpen_ball
  intro z hz
  have d:=(h (conj z) (by simpa using hz)).differentiableAt.conj_conj
  rw [starRingEnd_self_apply] at d
  exact d.differentiableWithinAt
lemma evenAnalytic (h:AnalyticOnNhd ℂ f (ball 0 1)) :
    AnalyticOnNhd ℂ (evenPart f) (ball 0 1) :=
  (h.add (mirrorAnalytic h)).div analyticOnNhd_const fun _ _ => two_ne_zero
lemma oddAnalytic (h:AnalyticOnNhd ℂ f (ball 0 1)) :
    AnalyticOnNhd ℂ (oddPart f) (ball 0 1) :=
  (h.sub (mirrorAnalytic h)).div analyticOnNhd_const
    fun _ _ => mul_ne_zero two_ne_zero Complex.I_ne_zero
lemma mirrorMean (g:ℂ → ℂ) (r:ℝ):meanSq (mirror g) r = meanSq g r:=by
  let f (t:ℝ):=‖g (circleMap 0 r t)‖^2
  have p:Function.Periodic f (2*π):=fun t => by unfold f;rw [periodic_circleMap]
  have k:=p.intervalIntegral_add_eq (-(2*π)) 0
  rw [neg_add_cancel,zero_add] at k
  rw [meanSq,meanSq,Real.circleAverage_def,Real.circleAverage_def]
  simp only [mirror,RCLike.norm_conj,conj_circleMap_zero]
  congr 1
  have m:=intervalIntegral.integral_comp_neg (a:=(0:ℝ)) (b:=2*π) f
  rw [neg_zero] at m
  exact m.trans k
lemma normSplit (f:ℂ → ℂ) (z:ℂ) :
    ‖evenPart f z‖^2 + ‖oddPart f z‖^2 =
      (‖f z‖^2 + ‖mirror f z‖^2)/2:=by
  rw [evenPart,oddPart,norm_div,norm_div,norm_mul,Complex.norm_I,mul_one]
  have n:‖(2:ℂ)‖ = 2:=by norm_num
  rw [n,div_pow,div_pow]
  linarith [parallelogram_law_with_norm ℝ (f z) (mirror f z)]
end Hardy
end Tang
end
section
namespace Tang
open scoped ComplexConjugate
namespace Hardy
variable {f g:ℂ → ℂ} {a r B:ℝ} {n:ℕ}
lemma meanSplit (h:AnalyticOnNhd ℂ g (ball 0 1)) (hr:r ∈ Ioo (0:ℝ) 1) :
    meanSq (evenPart g) r + meanSq (oddPart g) r = meanSq g r:=by
  have int {f:ℂ → ℂ} (m:AnalyticOnNhd ℂ f (ball 0 1)) :
      CircleIntegrable (fun w => ‖f w‖^2) 0 r :=
    ((Mellin.onCircle m hr).norm.pow 2).intervalIntegrable _ _
  have s:(fun z => ‖evenPart g z‖^2 + ‖oddPart g z‖^2) =
      (fun z => (1/2:ℝ) • (‖g z‖^2 + ‖mirror g z‖^2)):=by
    funext z
    rw [normSplit,smul_eq_mul]
    ring
  unfold meanSq
  rw [← Real.circleAverage_fun_add (int (evenAnalytic h)) (int (oddAnalytic h)),
    s,Real.circleAverage_fun_smul,Real.circleAverage_fun_add (int h) (int (mirrorAnalytic h)),
    smul_eq_mul]
  have b:=mirrorMean g r
  unfold meanSq at b
  rw [b]
  ring
lemma mp (g:ℂ → ℂ) (r:ℝ):0 ≤ meanSq g r :=
  Real.circleAverage_nonneg_of_nonneg fun _ _ => sq_nonneg _
lemma even (h:Hardy g):Hardy (evenPart g):=by
  refine ⟨evenAnalytic h.analytic,mass g,fun r hr => ?_⟩
  linarith [h.budget r hr,meanSplit h.analytic hr,mp (oddPart g) r]
lemma odd (h:Hardy g):Hardy (oddPart g):=by
  refine ⟨oddAnalytic h.analytic,mass g,fun r hr => ?_⟩
  linarith [h.budget r hr,meanSplit h.analytic hr,mp (evenPart g) r]
lemma total (h:Hardy g):mass (evenPart g)+mass (oddPart g) = mass g:=by
  apply tendsto_nhds_unique_of_eventuallyEq (h.even.converges.add h.odd.converges) h.converges
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr using meanSplit h.analytic hr
end Hardy
end Tang
end
section
namespace Tang
open Mellin
noncomputable def sigma (n:ℕ):=Real.sin (exponent n * π)
noncomputable def energyLoss (n:ℕ) (g:ℂ → ℂ) :=
  π * mass g - sigma n * fullForm (exponent n) g
noncomputable def lineSq (g:ℂ → ℂ):=∫ t in (0:ℝ)..1,‖g t‖^2
noncomputable def constantC (n:ℕ):=sigma n * (fullForm (exponent n) (seed n) - n)
noncomputable def kappa (n:ℕ) (g:ℂ → ℂ) :=
  constantC n - sigma n * (fullForm (exponent n) (evenPart g) - lineSq (evenPart g))
noncomputable def angular (n:ℕ) (g:ℂ → ℂ) :=
  π * mass (oddPart g) + sigma n * lineSq (oddPart g)
open scoped ComplexConjugate
namespace Hardy
variable {f g:ℂ → ℂ} {a r B:ℝ} {n:ℕ}
lemma seedLimit (h:8 ≤ n) :
    Tendsto (fun r => π*meanSq (seed n) r) (𝓝[<] 1)
      (𝓝 (sigma n * fullForm (exponent n) (seed n))):=by
  have c:=(formLimit (seedAnalytic n) (expo h).1 (seedInt h)).const_mul (sigma n)
  have d:=c.add ((modelZero h).div_const 2)
  rw [zero_div,add_zero] at d
  refine d.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
  rw [exactForm (seedAnalytic n) (expo h).1 hr,sigma]
  ring
lemma model (h:8 ≤ n):Hardy (seed n):=by
  refine ⟨seedAnalytic _,sigma n*fullForm (exponent n) (seed n)/π,?_⟩
  intro r hr
  rw [le_div_iff₀ Real.pi_pos,mul_comm]
  apply ge_of_tendsto (seedLimit h)
  filter_upwards [Ioo_mem_nhdsLT hr.2] with t ht
  exact mul_le_mul_of_nonneg_left
    (increase (seedAnalytic n) ⟨hr.1.trans ht.1,ht.2⟩ hr ht.1.le) Real.pi_pos.le
lemma modelEq (h:8 ≤ n):π*mass (seed n) = sigma n*fullForm (exponent n) (seed n) :=
  tendsto_nhds_unique ((model h).converges.const_mul _) (seedLimit h)
lemma defectLimit (h:Hardy g) (high:8 ≤ n) :
    Tendsto (defect (exponent n) g) (𝓝[<] 1) (𝓝 (2*energyLoss n g)):=by
  have l:=(h.converges.const_mul (2*π)).sub
    ((formLimit h.analytic (expo high).1 h.radial).const_mul (2*sigma n))
  rw [show 2 * energyLoss n g = 2*π * mass g - 2*sigma n * fullForm (exponent n) g by
    unfold energyLoss
    ring]
  apply l.congr'
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr using (exactForm h.analytic (expo high).1 hr).symm
lemma lossNN (h:Hardy g) (high:8 ≤ n):0 ≤ energyLoss n g:=by
  have m:=ge_of_tendsto (h.defectLimit high) (Eventually.of_forall (Mellin.nonneg _ _))
  linarith
lemma lineNN (g:ℂ → ℂ):0 ≤ lineSq g :=
  intervalIntegral.integral_nonneg zero_le_one fun _ _ => sq_nonneg _
lemma angularNN (h:Hardy g) (high:8 ≤ n):0 ≤ angular n g :=
  add_nonneg (mul_nonneg Real.pi_pos.le h.odd.nonneg) (mul_nonneg (sig high).le (lineNN _))
end Hardy
end Tang
end
section
namespace Tang
open Mellin
structure Spin (n:ℕ) (p:ℂ[X]) (F g:ℂ → ℂ) extends Inverse n p F where
  hardy:Hardy g
  rootD:∀ z ∈ ball (0:ℂ) 1,g z^2 = -(n:ℂ)*deriv (phi p F) z
  initial:0 ≤ (g 0).re
  better:mass g < mass (seed n)
namespace Hardy
variable {g:ℂ → ℂ} {n:ℕ}
lemma signedSquare (g:ℂ → ℂ) (t:ℝ) :
    (g t^2).re = ‖evenPart g t‖^2 - ‖oddPart g t‖^2:=by
  rw [evenRay,oddRay,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,
    Real.norm_eq_abs,sq_abs,sq_abs,sq,Complex.mul_re,sq,sq]
lemma endpointSplit (h:Hardy g) :
    (∫ t in (0:ℝ)..1,(g t^2).re) = lineSq (evenPart g) - lineSq (oddPart g):=by
  simp_rw [signedSquare]
  exact intervalIntegral.integral_sub h.even.radial h.odd.radial
lemma boundK (h:Hardy g) (hi:8 ≤ n):kappa n g ≤ constantC n:=by
  have S:=h.even
  have d:=formInt S.analytic (expo hi).1 S.radial
  have m:lineSq (evenPart g) ≤ fullForm (exponent n) (evenPart g):=by
    apply intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one S.radial d
    intro t ht
    have r:1 ≤ rayWeight (exponent n) t :=
      Real.one_le_rpow_of_pos_of_le_one_of_nonpos ht.1 ht.2.le (by linarith [(expo hi).2])
    rw [evenRay,Complex.norm_real,Real.norm_eq_abs,sq_abs,← Complex.ofReal_pow,
      Complex.ofReal_re]
    exact le_mul_of_one_le_left (sq_nonneg _) r
  exact sub_le_self _ (mul_nonneg (sig hi).le (sub_nonneg.mpr m))
end Hardy
lemma Inverse.obtainSpin {n:ℕ} {p:ℂ[X]} {F:ℂ → ℂ} (C:Inverse n p F) :
    ∃ g,Spin n p F g:=by
  obtain ⟨g,h,e,B,b,R,hr,gap⟩:=C.squareRoot
  have K:Hardy g:=⟨h,B,b⟩
  have strict:=(K.limitBound b).trans_lt (gap.trans_le ((Hardy.model C.high).budget R hr))
  rcases le_total 0 (g 0).re with pos|neg
  · exact ⟨g,C,K,e,pos,strict⟩
  have m (r:ℝ):meanSq (fun w => -g w) r = meanSq g r:=by simp [meanSq]
  have k:Hardy (fun w => -g w) :=
    ⟨h.neg,B,fun r h => (m r).trans_le (b _ h)⟩
  have eq:=tendsto_nhds_unique_of_eventuallyEq k.converges K.converges (Eventually.of_forall m)
  exact ⟨_,C,k,fun w hw => (neg_sq _).trans (e _ hw),by simpa using neg,eq.trans_lt strict⟩
namespace Spin
variable {n:ℕ} {p:ℂ[X]} {F g:ℂ → ℂ} (S:Spin n p F g)
include S
lemma ends:lineSq (evenPart g) - lineSq (oddPart g) = n :=
  S.hardy.endpointSplit.symm.trans (endpoint S.toInverse.normalizedAnalytic S.toInverse.normalizedCont
    S.toInverse.zero S.toInverse.one S.hardy.analytic S.rootD S.hardy.radial)
lemma loss:energyLoss n (evenPart g) + angular n g < kappa n g:=by
  unfold energyLoss angular kappa constantC
  have b:=S.hardy.total
  have u:=S.ends
  have m:=Hardy.modelEq S.high
  linarith [mul_lt_mul_of_pos_left S.better Real.pi_pos,congrArg (π * ·) b,
    congrArg (sigma n * ·) u]
lemma kPos:0 < kappa n g :=
  lt_of_le_of_lt (add_nonneg (S.hardy.even.lossNN S.high) (S.hardy.angularNN S.high)) S.loss
lemma kBound:kappa n g ≤ constantC n:=S.hardy.boundK S.high
end Spin
end Tang
end
section
namespace Tang
open scoped ComplexConjugate
namespace Hardy
variable {f g:ℂ → ℂ} {a r B:ℝ} {n:ℕ}
noncomputable def remove (g:ℂ → ℂ) (n:ℕ) (d:ℝ) (z:ℂ) :=
  g z - (d:ℂ)*seed n z
lemma meanNorm (h:AnalyticOnNhd ℂ g (ball 0 1)) (hr:r ∈ Ioo (0:ℝ) 1) :
    IntervalIntegrable (fun t => ‖g (circleMap 0 r t)‖^2) volume 0 (2*π) :=
  ((Mellin.onCircle h hr).norm.pow 2).intervalIntegrable _ _
lemma removeHardy (h:Hardy g) (hi:8 ≤ n) (d:ℝ):Hardy (remove g n d):=by
  have l:=model hi
  have a:AnalyticOnNhd ℂ (remove g n d) (ball 0 1) :=
    h.analytic.sub (analyticOnNhd_const.mul l.analytic)
  refine ⟨a,2*mass g + 2*d^2*mass (seed n),?_⟩
  intro r hr
  refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left (h.budget _ hr) zero_le_two)
    (mul_le_mul_of_nonneg_left (l.budget _ hr) (by positivity)))
  have k (t:ℝ) :
      ‖remove g n d (circleMap 0 r t)‖^2 ≤
      2 * ‖g (circleMap 0 r t)‖^2 + 2*d^2*‖seed n (circleMap 0 r t)‖^2:=by
    unfold remove
    refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2).trans ?_
    rw [norm_mul,Complex.norm_real]
    nlinarith [sq_nonneg (‖g (circleMap 0 r t)‖ -
      ‖d‖ * ‖seed n (circleMap 0 r t)‖),Real.norm_eq_abs d,
      congrArg (fun x => x * ‖seed n (circleMap 0 r t)‖^2) (show ‖d‖^2 = d^2 by simp)]
  have z:=(meanNorm h.analytic hr).const_mul 2
  have b:=(meanNorm l.analytic hr).const_mul (2*d^2)
  have s:=intervalIntegral.integral_mono_on Real.two_pi_pos.le (meanNorm a hr) (z.add b)
    (fun t _ => k t)
  rw [intervalIntegral.integral_add z b,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at s
  simp only [meanSq,Real.circleAverage_def,smul_eq_mul]
  linarith [mul_le_mul_of_nonneg_left s (inv_nonneg.mpr Real.two_pi_pos.le)]
open Mellin
lemma missShift (a θ d u:ℝ) (x y:ℂ) :
    u * miss a θ (x - d*y) ≤
      u*(1+u) * miss a θ x + ((1+u)*d^2)*miss a θ y:=by
  have l:=missNN a θ (u*x+d*y)
  unfold miss at *
  simp only [Complex.sq_norm,Complex.normSq_apply] at l ⊢
  simp only [sq,Complex.mul_re,Complex.mul_im,
    Complex.sub_re,Complex.sub_im,Complex.add_re,Complex.add_im,Complex.ofReal_re,
    Complex.ofReal_im] at l ⊢
  linear_combination l
lemma missInt (ag:AnalyticOnNhd ℂ g (ball 0 1)) (a:ℝ) (hr:r ∈ Ioo (0:ℝ) 1) :
    IntervalIntegrable (fun t => miss a t (g (circleMap 0 r t))) volume 0 (2*π):=by
  have k:=onCircle ag hr
  apply Continuous.intervalIntegrable
  exact (k.norm.pow 2).sub (Complex.continuous_re.comp
    ((show Continuous (phase a) by unfold phase;fun_prop).mul (k.pow 2)))
lemma energyStep (h:Hardy g) (hi:8 ≤ n) (d u:ℝ) (hr:r ∈ Ioo (0:ℝ) 1) :
    u * defect (exponent n) (remove g n d) r ≤
      u*(1+u)*defect (exponent n) g r + ((1+u)*d^2)*defect (exponent n) (seed n) r:=by
  have A:=(missInt (h.removeHardy hi d).analytic (exponent n) hr).const_mul u
  have B:=(missInt h.analytic (exponent n) hr).const_mul (u*(1+u))
  have D:=(missInt (seedAnalytic n) (exponent n) hr).const_mul ((1+u)*d^2)
  have m:=intervalIntegral.integral_mono_on Real.two_pi_pos.le A (B.add D)
    (fun t _ => missShift _ _ _ _ _ _)
  rwa [intervalIntegral.integral_add B D,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul] at m
lemma removeLoss (h:Hardy g) (hi:8 ≤ n) (d:ℝ) :
    energyLoss n (remove g n d) ≤ energyLoss n g:=by
  have K (u:ℝ) (hu:0 < u):energyLoss n (remove g n d) ≤ (1+u)*energyLoss n g:=by
    have bound:=((h.defectLimit hi).const_mul (u*(1+u))).add
      ((modelZero hi).const_mul ((1+u)*d^2))
    have value:=((h.removeHardy hi d).defectLimit hi).const_mul u
    have b:=le_of_tendsto_of_tendsto value bound (by
      filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr using h.energyStep hi d u hr)
    apply le_of_mul_le_mul_left _ hu
    linarith
  have c:Continuous (fun u => (1+u)*energyLoss n g):=by fun_prop
  have f:=(c.continuousAt (x:=(0:ℝ))).continuousWithinAt (s:=Ioi 0) |>.tendsto
  have t:=ge_of_tendsto f (by filter_upwards [self_mem_nhdsWithin] with u hu using K u hu)
  simpa using t
end Hardy
end Tang
end
section
namespace Tang
open scoped ComplexConjugate
namespace Hardy
variable {f g:ℂ → ℂ} {a r B:ℝ} {n:ℕ}
open Mellin
lemma divideEq (e:g 0 = 0) (z:ℂ):g z = z * dslope g 0 z:=by
  simpa [e,smul_eq_mul] using (sub_smul_dslope g 0 z).symm
lemma divideMean (e:g 0 = 0) (r:ℝ) :
    meanSq g r = r^2 * meanSq (dslope g 0) r:=by
  have k (θ:ℝ):‖g (circleMap 0 r θ)‖^2 =
      r^2 * ‖dslope g 0 (circleMap 0 r θ)‖^2:=by
    rw [divideEq e,norm_mul,mul_pow,norm_circleMap_zero,sq_abs]
  rw [meanSq,meanSq,Real.circleAverage_def,Real.circleAverage_def,smul_eq_mul,smul_eq_mul]
  simp_rw [k]
  rw [intervalIntegral.integral_const_mul]
  ring
lemma divide (h:Hardy g) (e:g 0 = 0) :
    Hardy (dslope g 0) ∧ mass (dslope g 0) = mass g:=by
  have d:AnalyticOnNhd ℂ (dslope g 0) (ball 0 1) :=
    ((Complex.differentiableOn_dslope (isOpen_ball.mem_nhds (mem_ball_self one_pos))).mpr
      h.analytic.differentiableOn).analyticOnNhd isOpen_ball
  have k:Hardy (dslope g 0):=by
    refine ⟨d,4*mass g,?_⟩
    intro r hr
    let u:=max (1/2) r
    have hu:u ∈ Ioo (0:ℝ) 1:=⟨hr.1.trans_le (le_max_right _ _),max_lt (by norm_num) hr.2⟩
    apply le_trans (increase d hu hr (le_max_right _ _))
    have b:=h.budget u hu
    rw [divideMean e] at b
    have sq:(1:ℝ)/4 ≤ u^2:=by nlinarith [show 1/2 ≤ u from le_max_left _ _]
    linarith [mul_le_mul_of_nonneg_right sq (mp (dslope g 0) u)]
  refine ⟨k,?_⟩
  have i:Tendsto (fun x:ℝ => x^2) (𝓝[<] 1) (𝓝 1):=by
    simpa using (tendsto_id.mono_left (nhdsWithin_le_nhds (s:=Iio 1) (a:=(1:ℝ)))).pow 2
  have eq:=tendsto_nhds_unique_of_eventuallyEq (i.mul k.converges) h.converges
    (Eventually.of_forall fun r => (divideMean e r).symm)
  simpa using eq
lemma lineCost (h:Hardy g) :
    lineSq g + 1.32*‖g 0‖^2 ≤ π * mass g:=by
  apply le_of_tendsto ((primitive h.radial).add_const (1.32*‖g 0‖^2))
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with b hb using rayBound h.analytic h.budget hb
end Hardy
end Tang
end
section
namespace Tang
open scoped ComplexConjugate
namespace Hardy
variable {f g:ℂ → ℂ} {a r B:ℝ} {n:ℕ}
open Mellin
lemma exponentLow (high:8 ≤ n):(1:ℝ)/3 ≤ exponent n:=by
  have p:(8:ℝ) ≤ n:=by exact_mod_cast high
  have l:0 < (n:ℝ):=by linarith
  unfold exponent
  field_simp
  linarith
lemma weightPoint (low:1/3 ≤ a) {t:ℝ} (ht:t ∈ Ioo (0:ℝ) 1) :
    3 * rayWeight a t * t^2 ≤ 1 + 2*t^2:=by
  have e:rayWeight a t * t^2 ≤ t^((4:ℝ)/3):=by
    rw [rayWeight,← Real.rpow_add_natCast ht.1.ne']
    apply Real.rpow_le_rpow_of_exponent_ge ht.1 ht.2.le
    push_cast
    linarith
  let u:=t^((2:ℝ)/3)
  have u0:0 < u:=Real.rpow_pos_of_pos ht.1 _
  have E:u^2 = t^((4:ℝ)/3):=by
    rw [show u = t^((2:ℝ)/3) by rfl,← Real.rpow_mul_natCast ht.1.le]
    norm_num
  have U:u^3 = t^2:=by
    rw [show u = t^((2:ℝ)/3) by rfl,← Real.rpow_mul_natCast ht.1.le]
    norm_num
  linarith [mul_nonneg (sq_nonneg (u-1)) (show 0 ≤ 2*u+1 by linarith)]
lemma shiftPoint (e:g 0 = 0) (low:1/3 ≤ a)
    {t:ℝ} (ht:t ∈ Ioo (0:ℝ) 1) :
    3 * (rayWeight a t * (g t ^ 2).re) ≤ ‖dslope g 0 t‖^2 + 2*‖g t‖^2:=by
  have p:0 ≤ rayWeight a t:=Real.rpow_nonneg ht.1.le _
  have q:=Complex.re_le_norm (g t ^ 2)
  rw [norm_pow] at q
  apply le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left q p)
    (by norm_num:(0:ℝ) ≤ 3))
  rw [divideEq e,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  linarith [mul_le_mul_of_nonneg_right (weightPoint low ht) (sq_nonneg ‖dslope g 0 t‖)]
lemma shiftTest (h:Hardy g) (e:g 0 = 0) (high:8 ≤ n) :
    3*fullForm (exponent n) g ≤ π*mass g + 2*lineSq g:=by
  obtain ⟨k,u⟩:=h.divide e
  have l:=intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one
    ((formInt h.analytic (expo high).1 h.radial).const_mul 3)
    (k.radial.add (h.radial.const_mul 2)) (fun _ ht => shiftPoint e (exponentLow high) ht)
  rw [intervalIntegral.integral_add k.radial (h.radial.const_mul 2),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul] at l
  have b:=k.lineCost
  rw [u] at b
  unfold fullForm lineSq at *
  linarith [sq_nonneg ‖dslope g 0 0‖]
end Hardy
end Tang
end
section
namespace Tang
open Mellin
open scoped ComplexConjugate
namespace Hardy
variable {f g:ℂ → ℂ} {a r B:ℝ} {n:ℕ}
lemma lineLE (h:Hardy g):lineSq g ≤ π * mass g:=by
  linarith [h.lineCost,sq_nonneg ‖g 0‖]
lemma control (h:Hardy g) (high:8 ≤ n) (e:g 0 = 0) :
    (1-sigma n)*lineSq g ≤ energyLoss n g ∧
      2*sigma n*(fullForm (exponent n) g - lineSq g) ≤ energyLoss n g:=by
  have a:0 ≤ sigma n:=(sig high).le
  have b:sigma n ≤ 1:=Real.sin_le_one _
  have m:=h.shiftTest e high
  have r:fullForm (exponent n) g ≤ π * mass g:=by linarith [h.lineLE]
  unfold energyLoss
  constructor
  · linarith [mul_le_mul_of_nonneg_left h.lineLE (sub_nonneg.mpr b),
      mul_le_mul_of_nonneg_left r a]
  linarith [mul_le_mul_of_nonneg_left m a,
    mul_le_mul_of_nonneg_right b (mul_nonneg Real.pi_pos.le h.nonneg)]
end Hardy
noncomputable def deviation (n:ℕ) (g:ℂ → ℂ) :=
  Hardy.remove (evenPart g) n (g 0).re
lemma deviationZero (n:ℕ) (g:ℂ → ℂ):deviation n g 0 = 0:=by
  have m:=Hardy.evenRay g 0
  rw [Complex.ofReal_zero] at m
  rw [deviation,Hardy.remove,m]
  simp [seed]
namespace Spin
variable {n:ℕ} {p:ℂ[X]} {F g:ℂ → ℂ} (S:Spin n p F g)
include S
lemma deviationHardy:Hardy (deviation n g):=S.hardy.even.removeHardy S.high _
lemma firstControl :
    (1-sigma n)*lineSq (deviation n g) + angular n g < kappa n g:=by
  have p:=(S.deviationHardy.control S.high (deviationZero n g)).1
  exact (add_le_add (p.trans (S.hardy.even.removeLoss S.high _)) le_rfl).trans_lt S.loss
lemma secondControl :
    2*sigma n*(fullForm (exponent n) (deviation n g) - lineSq (deviation n g)) +
      angular n g < kappa n g:=by
  have p:=(S.deviationHardy.control S.high (deviationZero n g)).2
  exact (add_le_add (p.trans (S.hardy.even.removeLoss S.high _)) le_rfl).trans_lt S.loss
end Spin
end Tang
end
section
namespace Tang
open scoped ComplexConjugate
namespace Mellin
lemma diskMirror (t:ℝ) {z:ℂ} (hz:‖z‖ = 1) :
    (1+(t:ℂ)*z)/(1-(t:ℂ)*z) = conj ((z+t)/(z-t)):=by
  have n:z ≠ 0:=by intro h; simp [h] at hz
  have u:z*conj z = 1:=by
    rw [Complex.mul_conj,← Complex.sq_norm,hz]
    norm_num
  rw [map_div₀,map_add,map_sub,Complex.conj_ofReal,← mul_div_mul_left (conj z + t) _ n,
    mul_add,mul_sub,u,mul_comm z]
lemma lineSchwarz {F:ℂ → ℂ} (h:DiffContOnCl ℂ F (ball 0 1))
    {t:ℝ} (ht:t ∈ Ico (0:ℝ) 1) :
    π * ((F t).re - (F 0).re) = ∫ θ in (0:ℝ)..2*π,
      t*Real.sin θ / ‖circleMap 0 1 θ - t‖^2 * (F (circleMap 0 1 θ)).im:=by
  let A (z:ℂ):=((z+t)/(z-t)).re • F z
  let B (z:ℂ):=(1+(t:ℂ)*z)/(1-(t:ℂ)*z)
  have N:‖(t:ℂ)‖ = t:=by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ht.1]
  have mem:(t:ℂ) ∈ ball (0:ℂ) 1:=mem_ball_zero_iff.mpr (N.trans_lt ht.2)
  have ha:Real.circleAverage A 0 1 = F t:=by
    simpa [A] using h.circleAverage_re_herglotzRieszKernel_smul' mem
  have hb:DiffContOnCl ℂ B (ball 0 1):=by
    apply DifferentiableOn.diffContOnCl
    rw [closure_ball _ one_ne_zero]
    have den:∀ z ∈ closedBall (0:ℂ) 1,1-(t:ℂ)*z ≠ 0:=by
      intro z hz
      have L:=mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hz) ht.1
      intro he
      have b:=congrArg norm (sub_eq_zero.mp he)
      rw [norm_one,norm_mul,N] at b
      linarith [ht.2]
    unfold B
    fun_prop (disch:=assumption)
  let C (z:ℂ):=B z * F z
  have hc:DiffContOnCl ℂ C (ball 0 1):=hb.smul h
  have m:Real.circleAverage C 0 1 = F 0:=by
    have g:DiffContOnCl ℂ C (ball 0 |(1:ℝ)|):=by simpa using hc
    simpa [C,B] using g.circleAverage
  have ia:CircleIntegrable A 0 1:=by
    apply ContinuousOn.circleIntegrable zero_le_one
    have hf:ContinuousOn F (sphere 0 1):=h.continuousOn_ball.mono sphere_subset_closedBall
    have hn:∀ z ∈ sphere (0:ℂ) 1,z-(t:ℂ) ≠ 0:=by
      intro z hz e
      rw [sub_eq_zero.mp e,mem_sphere,dist_zero_right,N] at hz
      exact ht.2.ne hz
    unfold A
    fun_prop (disch:=assumption)
  have ic:CircleIntegrable C 0 1 :=
    (hc.continuousOn_ball.mono sphere_subset_closedBall).circleIntegrable zero_le_one
  have ac:Real.circleAverage (Complex.reCLM ∘ (A-C)) 0 1 = (F t).re - (F 0).re:=by
    rw [Complex.reCLM.circleAverage_comp_comm (ia.sub ic),Real.circleAverage_sub ia ic,ha,m]
    exact Complex.sub_re _ _
  have E (θ:ℝ):(Complex.reCLM ∘ (A-C)) (circleMap 0 1 θ) =
      2 * (t*Real.sin θ / ‖circleMap 0 1 θ - t‖^2 * (F (circleMap 0 1 θ)).im):=by
    let z:=circleMap 0 1 θ
    have hz:‖z‖ = 1:=by simp [z]
    have imz:z.im = Real.sin θ:=by
      rw [show z = _ from circleMap_zero _ _,Complex.ofReal_one,one_mul,
        Complex.exp_ofReal_mul_I_im]
    change (A z - B z * F z).re = 2 * (t*Real.sin θ / ‖z - t‖^2 * (F z).im)
    unfold A B
    rw [diskMirror _ hz,Complex.sub_re,Complex.real_smul,Complex.re_ofReal_mul,Complex.mul_re,
      Complex.conj_re,Complex.conj_im,Complex.div_im,Complex.sq_norm,Complex.sub_re,
      Complex.add_re,Complex.sub_im,Complex.add_im,Complex.ofReal_im,Complex.ofReal_re,imz]
    ring
  rw [Real.circleAverage] at ac
  simp_rw [E] at ac
  rw [intervalIntegral.integral_const_mul,smul_eq_mul] at ac
  rw [← ac]
  field_simp
end Mellin
end Tang
end
section
namespace Tang
namespace Mellin
variable {n:ℕ} {g:ℂ → ℂ} {a r:ℝ}
noncomputable def turn (a θ:ℝ) (w:ℂ):=(phase (a/2) θ * w).im
noncomputable def edge (a:ℝ) (g:ℂ → ℂ) (r θ:ℝ) :=
  turn a θ (g (circleMap 0 r θ))
noncomputable def angularKernel (a t θ:ℝ) :=
  t*Real.sin θ / ‖circleMap 0 1 θ - t‖^2 * ‖1 - circleMap 0 1 θ‖^a
lemma missTurn (a θ:ℝ) (w:ℂ):miss a θ w = 2 * turn a θ w ^ 2:=by
  let z:=phase (a/2) θ * w
  have i:z^2 = phase a θ * w^2:=by
    unfold z phase
    rw [mul_pow,← Complex.exp_natCast_mul]
    congr 2
    push_cast
    ring
  have u:‖z‖ = ‖w‖:=by rw [norm_mul,phaseNorm,one_mul]
  change ‖w‖^2 - (phase a θ * w^2).re = 2 * z.im^2
  rw [← i,← u,Complex.sq_norm,Complex.normSq_apply,pow_two z,Complex.mul_re z z]
  ring
lemma edgeSq (a:ℝ) (g:ℂ → ℂ) (r:ℝ) :
    defect a g r = 2 * ∫ θ in (0:ℝ)..2*π,edge a g r θ ^ 2:=by
  unfold defect edge
  simp_rw [missTurn]
  rw [intervalIntegral.integral_const_mul]
lemma edgeCont (a:ℝ) (h:AnalyticOnNhd ℂ g (ball 0 1)) (hr:r ∈ Ioo (0:ℝ) 1) :
    Continuous (edge a g r) :=
  Complex.continuous_im.comp ((show Continuous (phase (a/2)) by unfold phase; fun_prop).mul
    (onCircle h hr))
lemma diskFactor (ap:0 < a) :
    DiffContOnCl ℂ (fun z:ℂ => (1-z)^(a:ℂ)) (ball 0 1):=by
  apply DiffContOnCl.mk_ball (powerOn _).differentiableOn
  have c:=(flower_cont ap).comp (continuous_neg.continuousOn (s:=closedBall (0:ℂ) 1))
    (show MapsTo Neg.neg (closedBall (0:ℂ) 1) (closedBall 0 1) from fun z hz => by simpa using hz)
  simpa only [flower,Function.comp_def,sub_eq_add_neg] using c
lemma phasePolar {θ:ℝ} (ht:θ ∈ Ioo (0:ℝ) (2*π)) (a:ℝ) :
    (1-circleMap 0 1 θ)^(a:ℂ) =
    ((‖1-circleMap 0 1 θ‖^a:ℝ):ℂ)*phase (a/2) θ:=by
  have ne:1-circleMap 0 1 θ ≠ 0:=Complex.slitPlane_ne_zero (spoke ht)
  rw [phase,Complex.cpow_def_of_ne_zero ne,Complex.log,turnArg ht,
    Real.rpow_def_of_pos (norm_pos_iff.mpr ne),Complex.ofReal_exp,← Complex.exp_add]
  congr 1
  push_cast
  ring
lemma edgeRelation (h:AnalyticOnNhd ℂ g (ball 0 1)) (ap:0 < a)
    (hr:r ∈ Ioo (0:ℝ) 1) {t:ℝ} (ht:t ∈ Ico (0:ℝ) 1) :
    π * ((1-t)^a * (g ((r*t:ℝ):ℂ)).re - (g 0).re) = ∫ θ in (0:ℝ)..2*π,
      angularKernel a t θ * edge a g r θ:=by
  let F (w:ℂ):=(1-w)^(a:ℂ) * g (r*w)
  have gd:DiffContOnCl ℂ (fun z:ℂ => g (r*z)) (ball 0 1):=by
    apply DifferentiableOn.diffContOnCl
    exact h.differentiableOn.comp (show DifferentiableOn ℂ (fun z:ℂ => r*z) _ by fun_prop)
      fun z hz => by
        rw [mem_ball_zero_iff,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr.1]
        exact (mul_le_of_le_one_right hr.1.le (mem_closedBall_zero_iff.mp
          (closure_ball_subset_closedBall hz))).trans_lt hr.2
  have f:DiffContOnCl ℂ F (ball 0 1):=(diskFactor ap).smul gd
  have ft:(F t).re = (1-t)^a * (g ((r*t:ℝ):ℂ)).re:=by
    unfold F
    rw [← Complex.ofReal_one,← Complex.ofReal_sub,← Complex.ofReal_cpow
      (sub_nonneg.mpr ht.2.le),Complex.re_ofReal_mul,Complex.ofReal_mul]
  have f0:F 0 = g 0:=by simp [F]
  rw [← ft,← f0,lineSchwarz f ht]
  apply intervalIntegral.integral_congr_ae
  filter_upwards [volume.ae_ne (2*π)] with θ ne hθ
  rw [uIoc_of_le Real.two_pi_pos.le] at hθ
  have hθ':θ ∈ Ioo (0:ℝ) (2*π):=⟨hθ.1,hθ.2.lt_of_ne ne⟩
  have eq:(r:ℂ)*circleMap 0 1 θ = circleMap 0 r θ:=by simp [circleMap_zero]
  unfold F angularKernel edge turn
  rw [phasePolar hθ',eq,mul_assoc,Complex.im_ofReal_mul,mul_assoc]
end Mellin
end Tang
end
section
namespace Tang
open InnerProductSpace
open scoped RealInnerProductSpace
lemma weakPoint {E:Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (u:ℝ → E) {H:ℝ} (hu:Tendsto (fun t => ‖u t‖ ^ 2) (𝓝[<] 1) (𝓝 H)) :
    ∃ v:E,‖v‖ ^ 2 ≤ H ∧ ∀ y:E,∀ z:ℝ,
      Tendsto (fun t => ⟪u t,y⟫_ℝ) (𝓝[<] 1) (𝓝 z) → ⟪v,y⟫_ℝ = z:=by
  let D (t:ℝ):=StrongDual.toWeakDual (toDual ℝ E (u t))
  let C:=WeakDual.toStrongDual ⁻¹' closedBall (0:StrongDual ℝ E) (√(H+1))
  have bnd:∀ᶠ t in 𝓝[<] (1:ℝ),D t ∈ C:=by
    filter_upwards [hu.eventually (gt_mem_nhds (show H < H+1 by linarith))] with t ht
    change ‖u t‖^2 < H+1 at ht
    change toDual ℝ E (u t) ∈ closedBall (0:StrongDual ℝ E) (√(H+1))
    rw [mem_closedBall_zero_iff,(toDual ℝ E).norm_map]
    exact Real.le_sqrt_of_sq_le ht.le
  obtain ⟨d,_,hd⟩:=(WeakDual.isCompact_closedBall (0:StrongDual ℝ E)
    (√(H+1))).exists_mapClusterPt_of_frequently bnd.frequently
  obtain ⟨L,sub,conv⟩:=mapClusterPt_iff_ultrafilter.mp hd
  let v:=(toDual ℝ E).symm (WeakDual.toStrongDual d)
  have weak (y:E):Tendsto (fun t => ⟪u t,y⟫_ℝ) L (𝓝 ⟪v,y⟫_ℝ):=by
    have eq:⟪v,y⟫_ℝ = d y:=by
      rw [← toDual_apply_apply]
      unfold v
      rw [LinearIsometryEquiv.apply_symm_apply]
      rfl
    rw [eq]
    exact ((WeakDual.continuous_eval continuous_id y).continuousAt (x:=d)).tendsto.comp conv
  refine ⟨v,?_,fun y z hz => tendsto_nhds_unique (weak y) (hz.mono_left sub)⟩
  have cmp:∀ᶠ t in L,2*⟪u t,v⟫_ℝ ≤ ‖u t‖^2 + ‖v‖^2 :=
    Eventually.of_forall fun t => by nlinarith [real_inner_le_norm (u t) v,sq_nonneg (‖u t‖-‖v‖)]
  have b:=le_of_tendsto_of_tendsto ((weak v).const_mul 2)
    ((hu.mono_left sub).add_const (‖v‖^2)) cmp
  rw [real_inner_self_eq_norm_sq] at b
  linarith
end Tang
end
section
namespace Tang
open InnerProductSpace
open scoped RealInnerProductSpace
namespace Mellin
variable {n:ℕ} {g:ℂ → ℂ} {a r:ℝ}
noncomputable def arcMeasure:Measure ℝ:=volume.restrict (Ioc (0:ℝ) (2*π))
noncomputable abbrev ArcSpace:=Lp ℝ 2 arcMeasure
noncomputable def vec (f:ℝ → ℝ):ArcSpace:=by
  classical
  exact if h:MemLp f 2 arcMeasure then h.toLp f else 0
lemma vecCoe {f:ℝ → ℝ} (c:Continuous f):(vec f:ℝ → ℝ) =ᵐ[arcMeasure] f:=by
  have mem:MemLp f 2 arcMeasure :=
    (memLp_two_iff_integrable_sq c.aestronglyMeasurable).mpr
      (((c.pow 2).intervalIntegrable 0 (2*π)).1)
  rw [vec,dite_eq_left mem]
  exact mem.coeFn_toLp
lemma vecPair {u v:ℝ → ℝ} (c:Continuous u) (d:Continuous v) :
    ⟪vec u,vec v⟫_ℝ = ∫ θ in (0:ℝ)..2*π,u θ*v θ:=by
  rw [MeasureTheory.L2.inner_def,intervalIntegral.integral_of_le Real.two_pi_pos.le]
  apply integral_congr_ae (μ:=arcMeasure)
  filter_upwards [vecCoe c,vecCoe d] with θ hu hv
  rw [Real.inner_apply,hu,hv]
lemma kernelCont {t:ℝ} (ht:t ∈ Ico (0:ℝ) 1) (ap:0 < a) :
    Continuous (angularKernel a t):=by
  have hn (θ:ℝ):‖circleMap 0 1 θ - t‖^2 ≠ 0:=by
    refine pow_ne_zero _ (norm_ne_zero_iff.mpr ?_)
    intro h
    have v:=congrArg norm (sub_eq_zero.mp h)
    rw [norm_circleMap_zero,abs_one,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ht.1] at v
    exact ht.2.ne v.symm
  exact ((continuous_const.mul Real.continuous_sin).div
    (((continuous_circleMap 0 1).sub continuous_const).norm.pow _) hn).mul
      (((continuous_const.sub (continuous_circleMap 0 1)).norm).rpow_const (fun _ => .inr ap.le))
lemma vectorEnergy (h:AnalyticOnNhd ℂ g (ball 0 1))
    (hr:r ∈ Ioo (0:ℝ) 1) (a:ℝ) :
    ‖vec (edge a g r)‖^2 = defect a g r / 2:=by
  have c:=edgeCont a h hr
  rw [← real_inner_self_eq_norm_sq,vecPair c c,edgeSq]
  simp_rw [← sq]
  ring
end Mellin
open Mellin
namespace Hardy
lemma vector {g:ℂ → ℂ} {n:ℕ} (h:Hardy g) (hi:8 ≤ n) :
    ∃ v:ArcSpace,‖v‖^2 ≤ energyLoss n g ∧ ∀ t ∈ Ico (0:ℝ) 1,
      ⟪v,vec (angularKernel (exponent n) t)⟫_ℝ =
        π * ((1-t)^(exponent n) * (g t).re - (g 0).re):=by
  let u (r:ℝ):=vec (edge (exponent n) g r)
  have near:∀ᶠ r:ℝ in 𝓝[<] 1,r ∈ Ioo (0:ℝ) 1:=Ioo_mem_nhdsLT one_pos
  have l:Tendsto (fun r => ‖u r‖^2) (𝓝[<] 1) (𝓝 (energyLoss n g)):=by
    have t:=(h.defectLimit hi).div_const 2
    rw [mul_div_cancel_left₀ _ two_ne_zero] at t
    refine t.congr' ?_
    filter_upwards [near] with r hr using (vectorEnergy h.analytic hr _).symm
  obtain ⟨v,b,e⟩:=weakPoint u l
  refine ⟨v,b,fun t ht => e _ _ ?_⟩
  have t0:(t:ℂ) ∈ ball (0:ℂ) 1:=by
    rw [mem_ball_zero_iff,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ht.1]
    exact ht.2
  have lt:Tendsto (fun r:ℝ => ((r*t:ℝ):ℂ)) (𝓝[<] 1) (𝓝 t):=by
    have c:Continuous (fun r:ℝ => ((r*t:ℝ):ℂ)):=by fun_prop
    simpa using (c.continuousAt (x:=1)).continuousWithinAt (s:=Iio 1) |>.tendsto
  have p:=(Complex.continuous_re.continuousAt.tendsto.comp
    ((h.analytic _ t0).continuousAt.tendsto.comp lt))
  refine ((((p.const_mul ((1-t)^exponent n)).sub_const (g 0).re).const_mul π)).congr' ?_
  filter_upwards [near] with r hr
  have ap:=(expo hi).1
  rw [real_inner_comm]
  exact (edgeRelation h.analytic ap hr ht).trans
    (vecPair (kernelCont ht ap) (edgeCont _ h.analytic hr)).symm
end Hardy
end Tang
end
section
namespace Tang
namespace Logistic
open Mellin
variable {θ s t u:ℝ}
noncomputable def chord (θ:ℝ):=2 * Real.sin (θ/2)
noncomputable def abscissa (θ:ℝ):=-Real.log (chord θ)
noncomputable def cut:=-Real.log 2
noncomputable def tilt (s:ℝ):=Real.sqrt (1 - Real.exp (-2*s) / 4)
noncomputable def freq (t s:ℝ):=t / (t + (1-t)^2 * Real.exp (2*s))
lemma ca (h:θ ∈ Ioo (0:ℝ) π):0 < chord θ :=
  arcP ⟨h.1,by linarith [h.2,Real.pi_pos]⟩
lemma cb (h:θ ∈ Ioo (0:ℝ) π):chord θ < 2:=by
  have L:=Real.strictMonoOn_sin (show θ/2 ∈ Icc (-(π/2)) (π/2) from
    ⟨by linarith [h.1,Real.pi_pos],by linarith [h.2]⟩)
    (show π/2 ∈ Icc (-(π/2)) (π/2) from ⟨by linarith [Real.pi_pos],le_rfl⟩)
    (show θ/2 < π/2 by linarith [h.2])
  rw [Real.sin_pi_div_two] at L
  unfold chord
  linarith
lemma tiltAngle (h:θ ∈ Ioo (0:ℝ) π):tilt (abscissa θ) = Real.cos (θ/2):=by
  have c:0 < Real.cos (θ/2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [h.1,Real.pi_pos],by linarith [h.2]⟩
  rw [tilt,abscissa,neg_mul_neg,two_mul,Real.exp_add,Real.exp_log (ca h),← sq]
  rw [show 1-(chord θ)^2/4 = Real.cos (θ/2)^2 by
    unfold chord
    nlinarith [Real.sin_sq_add_cos_sq (θ/2)],Real.sqrt_sq c.le]
lemma rangeAngle:abscissa '' Ioo (0:ℝ) π = Ioi cut:=by
  apply Subset.antisymm
  · rintro _ ⟨θ,h,rfl⟩
    exact neg_lt_neg (Real.log_lt_log (ca h) (cb h))
  intro x hx
  have le:Real.exp (-x) < 2:=by
    rw [← Real.lt_log_iff_exp_lt (by norm_num:(0:ℝ)<2)]
    change -Real.log 2 < x at hx
    linarith
  have pos:=Real.exp_pos (-x)
  let θ:=2 * Real.arcsin (Real.exp (-x)/2)
  have p:0 < Real.arcsin (Real.exp (-x)/2):=Real.arcsin_pos.mpr (by positivity)
  have q:=Real.arcsin_lt_pi_div_two.mpr (show Real.exp (-x)/2 < 1 by linarith)
  refine ⟨θ,⟨by unfold θ; positivity,by unfold θ; linarith⟩,?_⟩
  unfold θ abscissa chord
  rw [mul_div_cancel_left₀ _ two_ne_zero,Real.sin_arcsin (by linarith) (by linarith),
    mul_div_cancel₀ _ two_ne_zero,Real.log_exp,neg_neg]
lemma angleInj:InjOn abscissa (Ioo (0:ℝ) π):=by
  intro x hx y hy e
  have f:=congrArg (fun z => Real.exp (-z)) e
  simp only [abscissa,neg_neg,Real.exp_log (ca hx),Real.exp_log (ca hy)] at f
  unfold chord at f
  have l:=Real.injOn_sin (show x/2 ∈ Icc (-(π/2)) (π/2) from
    ⟨by linarith [hx.1,Real.pi_pos],by linarith [hx.2]⟩)
    (show y/2 ∈ Icc (-(π/2)) (π/2) from
    ⟨by linarith [hy.1,Real.pi_pos],by linarith [hy.2]⟩)
    (mul_left_cancel₀ two_ne_zero f)
  linarith
lemma angleDeriv (θ:ℝ) (h:θ ∈ Ioo (0:ℝ) π) :
    HasDerivWithinAt abscissa (-(Real.cos (θ/2)/chord θ)) (Ioo 0 π) θ:=by
  have D:HasDerivAt chord (Real.cos (θ/2)) θ:=by
    have d:=(((hasDerivAt_id' θ).div_const 2).sin).const_mul 2
    rw [show 2*(Real.cos (θ/2)*(1/2)) = Real.cos (θ/2) by ring] at d
    exact d
  exact ((D.log (ca h).ne').neg).hasDerivWithinAt
end Logistic
end Tang
end
section
namespace Tang
namespace Logistic
open Mellin
variable {θ s t u:ℝ}
lemma chordNorm (θ:ℝ):‖1-circleMap 0 1 θ‖ = |chord θ|:=by
  rw [polar,norm_mul,Complex.norm_real,Real.norm_eq_abs,Complex.norm_exp_ofReal_mul_I,mul_one]
  rfl
lemma kernelDen (θ t:ℝ):‖circleMap 0 1 θ - t‖ ^ 2 = (1-t)^2 + t * chord θ^2:=by
  rw [Complex.sq_norm,Complex.normSq_sub,← Complex.sq_norm,norm_circleMap_zero,abs_one,
    Complex.normSq_ofReal,Complex.conj_ofReal,Complex.re_mul_ofReal,circleMap_zero,
    Complex.ofReal_one,one_mul,Complex.exp_ofReal_mul_I_re]
  have H:=Real.cos_two_mul (θ/2)
  rw [mul_div_cancel₀ _ two_ne_zero] at H
  unfold chord
  rw [H]
  linear_combination -4*t*(Real.sin_sq_add_cos_sq (θ/2))
lemma kernelSymm (a t θ:ℝ):angularKernel a t (2*π-θ) = -angularKernel a t θ:=by
  have c:chord (2*π-θ) = chord θ:=by
    unfold chord
    rw [sub_div,mul_div_cancel_left₀ _ two_ne_zero,Real.sin_pi_sub]
  unfold angularKernel
  rw [chordNorm,chordNorm,kernelDen,kernelDen,c,Real.sin_two_pi_sub]
  ring
lemma kernelExp (h:θ ∈ Ioo (0:ℝ) π):Real.exp (2*abscissa θ) = (chord θ ^ 2)⁻¹:=by
  rw [abscissa,mul_neg,Real.exp_neg,two_mul,Real.exp_add,Real.exp_log (ca h),sq]
lemma kernelShape (h:θ ∈ Ioo (0:ℝ) π) (a t:ℝ) :
    angularKernel a t θ = Real.cos (θ/2) / chord θ * chord θ ^ a * freq t (abscissa θ):=by
  have i:Real.sin θ = chord θ * Real.cos (θ/2):=by
    rw [chord,← Real.sin_two_mul,mul_div_cancel₀ _ two_ne_zero]
  have f:(t + (1-t)^2 * Real.exp (2 * abscissa θ)) =
      ((1-t)^2 + t * chord θ^2)/chord θ^2:=by
    rw [kernelExp h]
    have:=ca h
    field_simp
    ring
  rw [angularKernel,i,kernelDen,chordNorm,abs_of_pos (ca h),freq,f,div_div_eq_mul_div]
  rw [div_eq_mul_inv _ (chord θ)]
  have H:=inv_mul_cancel₀ (ca h).ne'
  linear_combination -(t * chord θ * Real.cos (θ/2) * ((1-t)^2 + t*chord θ^2)⁻¹ *
    chord θ ^ a) * H
lemma kernelBalance (h:θ ∈ Ioo (0:ℝ) π) (a b:ℝ) (hab:2*a=1-b) :
    Real.exp (b*abscissa θ) = (chord θ^a)^2 / chord θ:=by
  have u:=ca h
  have v:=Real.rpow_def_of_pos u a
  rw [abscissa,v,sq,← Real.exp_add]
  conv_rhs => rhs; rw [← Real.exp_log (ca h)]
  rw [← Real.exp_sub]
  congr 1
  linear_combination -(Real.log (chord θ))*hab
end Logistic
end Tang
end
section
namespace Tang
open InnerProductSpace
open scoped RealInnerProductSpace
namespace Logistic
open Mellin
variable {θ s t u:ℝ}
noncomputable def density (h s:ℝ):=Real.exp (h*s) * tilt s
lemma kernelProduct (a b:ℝ) (hab:2*a=1-b) (t u:ℝ)
    (h:θ ∈ Ioo (0:ℝ) π) :
    |-(Real.cos (θ/2)/chord θ)| *
      (density b (abscissa θ) * freq t (abscissa θ) * freq u (abscissa θ)) =
    angularKernel a t θ * angularKernel a u θ:=by
  have pc:0 < Real.cos (θ/2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [h.1,Real.pi_pos],by linarith [h.2]⟩
  rw [abs_neg,abs_of_pos (div_pos pc (ca h)),density,tiltAngle h,kernelBalance h _ _ hab,
    kernelShape h,kernelShape h]
  ring
lemma upperMoment (a b:ℝ) (hab:2*a=1-b) (t u:ℝ) :
    (∫ s in Ioi cut,density b s * freq t s * freq u s) =
      ∫ θ in (0:ℝ)..π,angularKernel a t θ * angularKernel a u θ:=by
  rw [← rangeAngle,integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
    angleDeriv angleInj,intervalIntegral.integral_of_le Real.pi_pos.le,integral_Ioc_eq_integral_Ioo]
  apply setIntegral_congr_fun measurableSet_Ioo
  exact fun θ h => kernelProduct a b hab t u h
lemma integrableMoment {a b:ℝ} (hab:2*a=1-b) (ap:0 < a)
    (ht:t ∈ Ico (0:ℝ) 1) (hu:u ∈ Ico (0:ℝ) 1) :
    IntegrableOn (fun s => density b s * freq t s * freq u s) (Ioi cut):=by
  rw [← rangeAngle,integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo
    angleDeriv angleInj]
  have v:=((kernelCont ht ap).mul (kernelCont hu ap)).integrableOn_Icc (μ:=volume)
    (a:=0) (b:=π)
  refine (v.mono_set Ioo_subset_Icc_self).congr_fun ?_ measurableSet_Ioo
  exact fun θ h => (kernelProduct a b hab t u h).symm
lemma moment {a b:ℝ} (hab:2*a=1-b) (ap:0 < a)
    (ht:t ∈ Ico (0:ℝ) 1) (hu:u ∈ Ico (0:ℝ) 1) :
    ⟪vec (angularKernel a t),vec (angularKernel a u)⟫_ℝ =
      2 * ∫ s in Ioi cut,density b s * freq t s * freq u s:=by
  let F (θ:ℝ):=angularKernel a t θ * angularKernel a u θ
  have v:Continuous F:=(kernelCont ht ap).mul (kernelCont hu ap)
  have r:=intervalIntegral.integral_comp_sub_left (a:=(0:ℝ)) (b:=π) F (2*π)
  have e (θ:ℝ):F (2*π - θ) = F θ:=by unfold F;rw [kernelSymm,kernelSymm,neg_mul_neg]
  simp_rw [e,show 2*π-π=π by ring,sub_zero] at r
  rw [vecPair (kernelCont ht ap) (kernelCont hu ap),upperMoment _ _ hab]
  rw [← intervalIntegral.integral_add_adjacent_intervals (v.intervalIntegrable 0 π)
    (v.intervalIntegrable π (2*π)),← r,two_mul]
end Logistic
end Tang
end
end
section
/- # Real Hilbert transport via linear combinations and Hahn--Banach -/
namespace Tang.Logistic
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/dbc6c4431ddcc951dab2512ae0f1a1ac8feb10f1/reductions/mo-245082.R1.lean#L117-L162 (via LTS Wiki)
lemma gramTransport {ι E F:Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (f:ι → E) (g:ι → F)
    (h:∀ i j,inner ℝ (f i) (f j) = inner ℝ (g i) (g j)) (b:F) :
    ∃ v:E,‖v‖ ≤ ‖b‖ ∧ ∀ i,inner ℝ v (f i) = inner ℝ b (g i):=by
  classical
  let A:=Finsupp.linearCombination ℝ f
  let B:=Finsupp.linearCombination ℝ g
  have hAB (a d:ι →₀ ℝ):inner ℝ (A a) (A d) = inner ℝ (B a) (B d):=by
    simp only [A,B,Finsupp.linearCombination_apply,Finsupp.sum,
      sum_inner,inner_sum,inner_smul_left,inner_smul_right,h]
  have hn (a:ι →₀ ℝ):‖A a‖ = ‖B a‖:=by
    have hsq:‖A a‖ ^ 2 = ‖B a‖ ^ 2:=by
      simpa only [real_inner_self_eq_norm_sq] using hAB a a
    nlinarith [norm_nonneg (A a),norm_nonneg (B a)]
  have hk:LinearMap.ker A ≤ LinearMap.ker B:=by
    intro a ha
    rw [LinearMap.mem_ker] at ha ⊢
    simpa [ha] using (hn a).symm
  let L:LinearMap.range A →ₗ[ℝ] F :=
    ((LinearMap.ker A).liftQ B hk).comp A.quotKerEquivRange.symm.toLinearMap
  have hL (a:ι →₀ ℝ) (ha:A a ∈ LinearMap.range A):L ⟨A a,ha⟩ = B a:=by
    simp [L,LinearMap.quotKerEquivRange_symm_apply_image]
  let D:LinearMap.range A →ₗ[ℝ] ℝ:=(innerSL ℝ b).toLinearMap.comp L
  have hD (p:LinearMap.range A):‖D p‖ ≤ ‖b‖ * ‖p‖:=by
    rcases p with ⟨p,hp⟩
    obtain ⟨a,rfl⟩:=LinearMap.mem_range.mp hp
    change ‖inner ℝ b (L ⟨A a,hp⟩)‖ ≤ ‖b‖ * ‖A a‖
    rw [hL,hn]
    exact norm_inner_le_norm _ _
  obtain ⟨d,hd,hdn⟩:=exists_extension_norm_eq (LinearMap.range A)
    (D.mkContinuous ‖b‖ hD)
  let v:=(InnerProductSpace.toDual ℝ E).symm d
  refine ⟨v,?_,?_⟩
  · rw [show ‖v‖ = ‖d‖ from (InnerProductSpace.toDual ℝ E).symm.norm_map d,hdn]
    exact D.mkContinuous_norm_le (norm_nonneg b) hD
  · intro i
    let a:=Finsupp.single i (1:ℝ)
    have hf:A a = f i:=by simp [A,a]
    have hg:B a = g i:=by simp [B,a]
    have ha:A a ∈ LinearMap.range A:=⟨a,rfl⟩
    rw [← hf,← hg,show inner ℝ v (A a) = d (A a) from InnerProductSpace.toDual_symm_apply]
    rw [show d (A a) = D ⟨A a,ha⟩ from hd ⟨A a,ha⟩]
    change inner ℝ b (L ⟨A a,ha⟩) = inner ℝ b (B a)
    rw [hL]
end Tang.Logistic
end
section
open Set MeasureTheory MeasureTheory.Measure Polynomial ENNReal Metric Filter Topology Erdos1044
open scoped Real
namespace Tang
open InnerProductSpace
open scoped RealInnerProductSpace
namespace Logistic
open Mellin
variable {θ s t u:ℝ}
noncomputable def weight (h:ℝ):Measure ℝ :=
  (volume.restrict (Ioi cut)).withDensity fun s => ENNReal.ofReal (density h s)
noncomputable abbrev Space (h:ℝ):=Lp ℝ 2 (weight h)
lemma densNN (h s:ℝ):0 ≤ density h s:=by unfold density tilt; positivity
lemma densMeas (h:ℝ):Measurable (fun s => ENNReal.ofReal (density h s)):=by
  have c:Continuous (density h):=by unfold density tilt; fun_prop
  exact c.measurable.ennreal_ofReal
lemma weightIntegral (h:ℝ) (f:ℝ → ℝ) :
    (∫ s,f s ∂weight h) = ∫ s in Ioi cut,density h s * f s:=by
  rw [weight,integral_withDensity_eq_integral_toReal_smul (densMeas h)
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp_rw [ENNReal.toReal_ofReal (densNN h _),smul_eq_mul]
lemma weightInt (h:ℝ) (f:ℝ → ℝ) :
    Integrable f (weight h) ↔ IntegrableOn (fun s => density h s * f s) (Ioi cut):=by
  rw [weight,integrable_withDensity_iff_integrable_smul' (densMeas h)
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp_rw [ENNReal.toReal_ofReal (densNN h _),smul_eq_mul]
  rfl
lemma freqCont (ht:t ∈ Ico (0:ℝ) 1):Continuous (freq t):=by
  have c (s:ℝ):t + (1-t)^2 * Real.exp (2*s) ≠ 0 :=
    (add_pos_of_nonneg_of_pos ht.1 (mul_pos (sq_pos_of_pos (sub_pos.mpr ht.2))
      (Real.exp_pos _))).ne'
  unfold freq
  fun_prop (disch:=assumption)
lemma freqLp {b:ℝ} (hb:b < 1) (ht:t ∈ Ico (0:ℝ) 1) :
    MemLp (freq t) 2 (weight b):=by
  rw [memLp_two_iff_integrable_sq (freqCont ht).aestronglyMeasurable,weightInt]
  simp_rw [sq,← mul_assoc]
  exact integrableMoment (a:=(1-b)/2) (by ring) (by linarith) ht ht
noncomputable def I (b t:ℝ):Space b:=by
  classical
  exact if m:MemLp (freq t) 2 (weight b) then m.toLp _ else 0
lemma Icoe {b:ℝ} (hb:b < 1) (ht:t ∈ Ico (0:ℝ) 1) :
    (I b t:ℝ → ℝ) =ᵐ[weight b] freq t:=by
  rw [I,dite_eq_left (freqLp hb ht)]
  exact (freqLp hb ht).coeFn_toLp
lemma Ipair {b:ℝ} (hb:b < 1) (ht:t ∈ Ico (0:ℝ) 1) (hu:u ∈ Ico (0:ℝ) 1) :
    ⟪I b t,I b u⟫_ℝ = ∫ s in Ioi cut,density b s * freq t s * freq u s:=by
  have e:⟪I b t,I b u⟫_ℝ = ∫ s,freq t s * freq u s ∂weight b:=by
    rw [MeasureTheory.L2.inner_def]
    apply integral_congr_ae
    filter_upwards [Icoe hb ht,Icoe hb hu] with s i j
    rw [Real.inner_apply,i,j]
  rw [e,weightIntegral]
  simp_rw [mul_assoc]
end Logistic
end Tang
end
section
open Set MeasureTheory MeasureTheory.Measure Metric Filter Topology
open scoped Real
namespace Tang.Hilbert
open Tang.Pulse
noncomputable def phase (x y:ℝ):ℂ :=
  Complex.exp (2*Complex.I*x*y/π)
lemma phase_norm (x y:ℝ):‖phase x y‖ = 1:=by
  simp [phase,Complex.norm_exp,Complex.div_ofReal_re]
lemma phase_symm (x y:ℝ):phase x y = phase y x:=by
  unfold phase
  congr 1
  ring
lemma phase_add (x y z:ℝ):phase (x+y) z = phase x z * phase y z:=by
  unfold phase
  rw [← Complex.exp_add,Complex.ofReal_add]
  congr 1
  ring
noncomputable def logistic (x:ℝ):=(1+Real.tanh x)/2
lemma logistic_img:logistic '' univ = Ioo (0:ℝ) 1:=by
  ext y
  constructor
  · rintro ⟨x,-,rfl⟩
    unfold logistic
    exact ⟨by linarith [Real.neg_one_lt_tanh x],by linarith [Real.tanh_lt_one x]⟩
  · rintro ⟨h₁,h₂⟩
    refine ⟨Real.artanh (2*y-1),mem_univ _,?_⟩
    rw [logistic,Real.tanh_artanh (show 2*y-1 ∈ Ioo (-1) 1 from ⟨by linarith,by linarith⟩)]
    ring
lemma logistic_deriv (x:ℝ):HasDerivAt logistic (bell x^2/2) x :=
  ((tanhD x).const_add 1).div_const 2
lemma logistic_inj:InjOn logistic univ:=by
  intro x _ y _ h
  unfold logistic at h
  exact Real.tanh_injective (by linarith)
lemma logistic_form (x:ℝ) :
    logistic x = Real.exp x/(2*Real.cosh x) ∧
    1-logistic x = Real.exp (-x)/(2*Real.cosh x):=by
  rw [logistic,Real.tanh_eq_sinh_div_cosh,←Real.cosh_add_sinh,←Real.cosh_sub_sinh]
  have h:=Real.cosh_pos x
  constructor <;> field_simp
  ring
set_option maxHeartbeats 800000 in
lemma logistic_beta (x y:ℝ) :
    let z:=(1/2:ℂ)+Complex.I*y/π
    |bell x^2/2| • ((logistic x:ℂ)^(z-1) * (1-(logistic x:ℂ))^(1-z-1)) =
    phase x y * (bell x:ℂ):=by
  intro z
  have h:=Real.cosh_pos x
  have h₁:0 < logistic x:=(show logistic x ∈ Ioo (0:ℝ) 1 from
    logistic_img ▸ mem_image_of_mem _ (mem_univ x)).1
  have h₂:0 < 1-logistic x:=sub_pos.mpr (show logistic x ∈ Ioo (0:ℝ) 1 from
    logistic_img ▸ mem_image_of_mem _ (mem_univ x)).2
  rw [abs_of_nonneg (by positivity),Complex.real_smul,
    ←Complex.ofReal_one,←Complex.ofReal_sub,Complex.ofReal_one,
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr h₁.ne'),
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr h₂.ne'),← Complex.exp_add,
    ←Complex.ofReal_log h₁.le,←Complex.ofReal_log h₂.le,(logistic_form x).2,(logistic_form x).1,
    Real.log_div (by positivity) (by positivity),Real.log_div (by positivity) (by positivity),
    Real.log_exp,Real.log_exp]
  have e:((x - Real.log (2 * Real.cosh x):ℝ):ℂ) * (z-1) +
      ((-x - Real.log (2 * Real.cosh x):ℝ):ℂ) * (1-z-1) =
      ↑(Real.log (2*Real.cosh x)) + 2*Complex.I*x*y/π:=by
    unfold z
    push_cast
    ring
  rw [e,Complex.exp_add,←Complex.ofReal_exp,Real.exp_log (by positivity),phase,bell]
  push_cast
  have hh:=Complex.ofReal_ne_zero.mpr h.ne'
  field_simp
lemma bell_phase (y:ℝ):(∫ x:ℝ,phase x y * (bell x:ℂ)) = ((π * bell y:ℝ):ℂ):=by
  let z:=(1/2:ℂ)+Complex.I*y/π
  have zr:z.re = 1/2:=by simp [z,Complex.div_ofReal_re]
  have beta:=Complex.Gamma_mul_Gamma_eq_betaIntegral
    (show 0 < z.re by rw [zr];norm_num)
    (show 0 < (1-z).re by rw [Complex.sub_re,zr];norm_num)
  have hπ:=Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have e:(π:ℂ)*z = (π:ℂ)/2 + y*Complex.I:=by
    unfold z
    field_simp
  rw [Complex.Gamma_mul_Gamma_one_sub,e,Complex.sin_add,Complex.sin_pi_div_two,
    Complex.cos_pi_div_two,Complex.cos_mul_I,one_mul,zero_mul,add_zero,←Complex.ofReal_cosh,
    add_sub_cancel,Complex.Gamma_one,one_mul,Complex.betaIntegral,
    intervalIntegral.integral_of_le zero_le_one,integral_Ioc_eq_integral_Ioo,
    ←logistic_img,integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ
      (fun x _ => (logistic_deriv x).hasDerivWithinAt) logistic_inj,
    setIntegral_univ] at beta
  unfold z at beta
  simp_rw [logistic_beta] at beta
  simpa only [bell,Complex.ofReal_mul,Complex.ofReal_inv,div_eq_mul_inv] using beta.symm
lemma bell_mass:(∫ x:ℝ,bell x) = π:=by
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal]
  simpa [phase,bell] using bell_phase 0
lemma bell_int:Integrable bell:=by
  by_contra h
  exact Real.pi_ne_zero (bell_mass.symm.trans (integral_undef h))
end Tang.Hilbert
namespace Tang.Hilbert
open Tang.Pulse
noncomputable def baseLog (a x:ℝ):=-Real.log (1-Real.exp (-a*x))
lemma baseLog_int {a:ℝ} (ha:0 < a) :
    (∫ x in Ioi (0:ℝ),baseLog a x) = π^2/6/a:=by
  let f (n:ℕ) (x:ℝ):=Real.exp (-a*x)^(n+1) / (n+1)
  have e (n:ℕ):f n = fun x => Real.exp (-((n:ℝ)+1)*a*x)/((n:ℝ)+1):=by
    ext x
    unfold f
    rw [←Real.exp_natCast_mul]
    push_cast
    ring_nf
  have fi (n:ℕ):IntegrableOn (f n) (Ioi 0):=by
    rw [e]
    have p:0 < (n:ℝ)+1:=by positivity
    exact (integrableOn_exp_mul_Ioi (mul_neg_of_neg_of_pos (neg_neg_of_pos p) ha) 0).div_const _
  have val (n:ℕ):(∫ x in Ioi (0:ℝ),f n x) = (1/((n:ℝ)+1)^2)/a:=by
    have p:0 < (n:ℝ)+1:=by positivity
    rw [e,integral_div,integral_exp_mul_Ioi (mul_neg_of_neg_of_pos (neg_neg_of_pos p) ha),
      mul_zero,Real.exp_zero]
    field_simp
  have b:HasSum (fun n:ℕ => 1/((n:ℝ)+1)^2) (π^2/6):=by
    have h:HasSum (fun n:ℕ => (1:ℝ)/((n+1:ℕ):ℝ)^2) (π^2/6):=by
      rw [hasSum_nat_add_iff (f:=fun n:ℕ => (1:ℝ)/(n:ℝ)^2) 1]
      simpa using hasSum_zeta_two
    simpa using h
  have s:HasSum (fun n:ℕ => ∫ x in Ioi (0:ℝ),f n x) (π^2/6/a):=by
    simp_rw [val]
    exact b.div_const _
  have sn:Summable (fun n => ∫ x in Ioi (0:ℝ),‖f n x‖):=by
    have ep (n:ℕ) (x:ℝ):‖f n x‖ = f n x:=Real.norm_of_nonneg (by unfold f; positivity)
    simp_rw [ep]
    exact s.summable
  have eq:=(hasSum_integral_of_summable_integral_norm fi sn).unique s
  rw [←eq]
  refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
  have xh:0 < x:=hx
  exact (Real.hasSum_pow_div_log_of_abs_lt_one (show |Real.exp (-a*x)| < 1 from by
    rw [abs_of_pos (Real.exp_pos _),Real.exp_lt_one_iff]
    exact mul_neg_of_neg_of_pos (neg_neg_of_pos ha) xh)).tsum_eq.symm
lemma baseLog_ok {a:ℝ} (ha:0 < a):IntegrableOn (baseLog a) (Ioi 0):=by
  by_contra h
  have e:=(baseLog_int ha).symm.trans (integral_undef h)
  exact (by positivity:(π^2/6/a) ≠ 0) e
lemma baseLog_add {a x:ℝ} (ha:0 < a) (hx:0 < x) :
    Real.log (1+Real.exp (-a*x)) = baseLog a x - baseLog (2*a) x:=by
  have p:0 < 1-Real.exp (-a*x):=sub_pos.mpr (Real.exp_lt_one_iff.mpr
    (mul_neg_of_neg_of_pos (neg_neg_of_pos ha) hx))
  have e:1-Real.exp (-(2*a)*x) = (1-Real.exp (-a*x))*(1+Real.exp (-a*x)):=by
    rw [show -(2*a)*x = -a*x+-a*x by ring,Real.exp_add]
    ring
  rw [baseLog,baseLog,e,Real.log_mul p.ne' (by positivity)]
  ring
lemma log_bell {x:ℝ} (hx:0 < x) :
    -Real.log (1-bell x) = 2*baseLog 1 x + (baseLog 2 x-baseLog 4 x) ∧
    Real.log (1+bell x) = 2*(baseLog 1 x-baseLog 2 x) - (baseLog 2 x-baseLog 4 x):=by
  have a:=baseLog_add (by norm_num:(0:ℝ)<1) hx
  have b:=baseLog_add (by norm_num:(0:ℝ)<2) hx
  norm_num at a b
  have c:-Real.log (1-Real.exp (-x)) = baseLog 1 x:=by simp [baseLog]
  have d:0 < 1-Real.exp (-x):=sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hx))
  have q:Real.exp (-x)^2 = Real.exp (-2*x):=by
    rw [sq,←Real.exp_add]
    congr 1
    ring
  have e:1-bell x = (1-Real.exp (-x))^2/(1+Real.exp (-2*x)) ∧
      1+bell x = (1+Real.exp (-x))^2/(1+Real.exp (-2*x)):=by
    rw [bellE,← q]
    constructor <;> field_simp <;> ring
  rw [e.1,e.2,Real.log_div (by positivity) (by positivity),
    Real.log_div (by positivity) (by positivity),Real.log_pow,Real.log_pow]
  push_cast
  simp_rw [neg_mul]
  constructor <;> linarith
lemma mass_minus:(∫ x in Ioi (0:ℝ),-Real.log (1-bell x)) = 3*π^2/8:=by
  have a:=baseLog_ok (by norm_num:(0:ℝ) < 1)
  have b:=baseLog_ok (by norm_num:(0:ℝ) < 2)
  have c:=baseLog_ok (by norm_num:(0:ℝ) < 4)
  rw [setIntegral_congr_fun measurableSet_Ioi (fun _ hx => (log_bell hx).1),
    integral_add (a.const_mul 2) (b.sub' c),integral_sub b c,integral_const_mul,
    baseLog_int (by norm_num:(0:ℝ) < 1),baseLog_int (by norm_num:(0:ℝ) < 2),
    baseLog_int (by norm_num:(0:ℝ) < 4)]
  ring
lemma mass_plus:(∫ x in Ioi (0:ℝ),Real.log (1+bell x)) = π^2/8:=by
  have a:=baseLog_ok (by norm_num:(0:ℝ) < 1)
  have b:=baseLog_ok (by norm_num:(0:ℝ) < 2)
  have c:=baseLog_ok (by norm_num:(0:ℝ) < 4)
  rw [setIntegral_congr_fun measurableSet_Ioi (fun _ hx => (log_bell hx).2),
    integral_sub ((a.sub' b).const_mul 2) (b.sub' c),integral_sub b c,integral_const_mul,
    integral_sub a b,baseLog_int (by norm_num:(0:ℝ) < 1),
    baseLog_int (by norm_num:(0:ℝ) < 2),baseLog_int (by norm_num:(0:ℝ) < 4)]
  ring
lemma log_int:IntegrableOn (fun x => -Real.log (1-bell x)) (Ioi 0):=by
  by_contra h
  exact (by positivity:(3*π^2/8) ≠ 0) (mass_minus.symm.trans (integral_undef h))
noncomputable def moment (n:ℕ):=∫ x:ℝ,bell x^(n+1)
lemma moment_half (n:ℕ):moment n = 2 * (∫ x in Ioi (0:ℝ),bell x^(n+1)):=by
  have e:∀ x,bell |x| = bell x:=by
    intro x
    rcases le_total 0 x with h|h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h,bell,bell,Real.cosh_neg]
  simpa only [moment,e] using (integral_comp_abs (f:=fun x => bell x^(n+1)))
lemma moment_series {s:ℝ} (hs:|s| = 1) :
    HasSum (fun n:ℕ => s^n * moment n / (n+1))
    (2 * ∫ x in Ioi (0:ℝ),s*(-Real.log (1-s*bell x))):=by
  let F (n:ℕ) (x:ℝ):=s^n*bell x^(n+1)/(n+1)
  let A (n:ℕ) (x:ℝ):=bell x^(n+1)/(n+1)
  have p (x:ℝ) (hx:0 < x):|bell x| < 1:=by
    rw [abs_of_pos (bpos x),bell]
    exact inv_lt_one_of_one_lt₀ (Real.one_lt_cosh.mpr hx.ne')
  have L (x:ℝ) (hx:0 < x):HasSum (fun n => A n x) (-Real.log (1-bell x)) :=
    Real.hasSum_pow_div_log_of_abs_lt_one (p x hx)
  have t:HasSum (fun n => ∫ x in Ioi (0:ℝ),F n x)
      (∫ x in Ioi (0:ℝ),s*(-Real.log (1-s*bell x))):=by
    apply hasSum_integral_of_dominated_convergence A
    · intro n
      exact (show Continuous (F n) by unfold F; exact (continuous_const.mul (bc.pow _)).div_const _).aestronglyMeasurable
    · intro n
      exact Eventually.of_forall fun x => by
        simp [F,A,Real.norm_eq_abs,hs,abs_of_pos (bpos x),
          abs_of_pos (show 0 < (n:ℝ)+1 by positivity)]
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      exact (L x hx).summable
    · refine log_int.congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      exact (L x hx).tsum_eq.symm
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have b:=Real.hasSum_pow_div_log_of_abs_lt_one (show |s*bell x| < 1 by
      rw [abs_mul,hs,one_mul];exact p x hx)
    have sqs:s^2 = 1:=by rw [←sq_abs,hs,one_pow]
    convert! b.mul_left s using 1
    ext n
    unfold F
    rw [mul_pow,pow_succ s]
    linear_combination -s^n*bell x^(n+1)/(n+1) * sqs
  convert! t.mul_left 2 using 1
  ext n
  rw [moment_half]
  unfold F
  rw [integral_div,integral_const_mul]
  ring
lemma moment_positive :
    HasSum (fun n:ℕ => moment n / (n+1)) (3*π^2/4):=by
  simpa [mass_minus,show 2*(3*π^2/8) = 3*π^2/4 by ring] using
    moment_series (show |(1:ℝ)| = 1 by norm_num)
lemma moment_negative :
    HasSum (fun n:ℕ => (-1:ℝ)^n*moment n / (n+1)) (π^2/4):=by
  simpa [sub_eq_add_neg,mass_plus,show 2*(π^2/8) = π^2/4 by ring] using
    moment_series (show |(-1:ℝ)| = 1 by norm_num)
end Tang.Hilbert
namespace Tang.Hilbert
open Tang.Pulse
noncomputable def convR (f g:ℝ → ℝ):ℝ → ℝ :=
  convolution f g (ContinuousLinearMap.mul ℝ ℝ) volume
noncomputable def carry:=convR bell
lemma conv_eval (f g:ℝ → ℝ) (x:ℝ) :
    convR f g x = ∫ t:ℝ,f (x-t)*g t:=convolution_mul_swap
lemma conv_comm (f g:ℝ → ℝ):convR f g = convR g f:=by
  ext x
  rw [conv_eval]
  change _ = ∫ t:ℝ,g t * f (x-t)
  simp_rw [mul_comm]
lemma conv_int {f g:ℝ → ℝ} (hf:Integrable f) (hg:Integrable g) :
    Integrable (convR f g):=hf.integrable_convolution _ hg
lemma carry_eval (f:ℝ → ℝ) (x:ℝ) :
    carry f x = ∫ t:ℝ,bell (x-t)*f t:=conv_eval bell f x
lemma carry_int {f:ℝ → ℝ} (hf:Integrable f):Integrable (carry f) :=
  conv_int bell_int hf
lemma bell_bound (t:ℝ):‖bell t‖ ≤ 1:=by
  rw [Real.norm_of_nonneg (bpos t).le,bell]
  exact inv_le_one_of_one_le₀ (Real.one_le_cosh t)
lemma bell_even (t:ℝ):bell (-t) = bell t:=by simp [bell]
lemma carry_cont {f:ℝ → ℝ} (hf:Integrable f):Continuous (carry f):=by
  have b:BddAbove (range (fun t => ‖bell t‖)):=by
    refine ⟨1,?_⟩
    rintro _ ⟨x,rfl⟩
    exact bell_bound x
  exact b.continuous_convolution_left_of_integrable _ bc hf
lemma carry_kernel_int {f:ℝ → ℝ} (hf:Integrable f) (x:ℝ) :
    Integrable (fun t => bell (x-t)*f t):=by
  have c:Continuous (fun t => bell (x-t)):=bc.comp (continuous_const.sub continuous_id)
  refine hf.norm.mono' (c.aestronglyMeasurable.mul hf.aestronglyMeasurable) ?_
  exact Eventually.of_forall fun t => by
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (bell_bound _)
lemma carry_left {f g:ℝ → ℝ} (hf:Integrable f) (hg:Integrable g) :
    carry (convR f g) = convR (carry f) g:=by
  ext x
  symm
  refine convolution_assoc (ContinuousLinearMap.mul ℝ ℝ) (ContinuousLinearMap.mul ℝ ℝ)
    (ContinuousLinearMap.mul ℝ ℝ) (ContinuousLinearMap.mul ℝ ℝ)
    (fun a b c => mul_assoc a b c) bell_int.1 hf.1 hg.1
    (bell_int.ae_convolution_exists _ hf) (hf.norm.ae_convolution_exists _ hg.norm) ?_
  rw [convolutionExistsAt_iff_integrable_swap]
  change Integrable (fun t => ‖bell (x-t)‖ * convR (fun z => ‖f z‖) (fun z => ‖g z‖) t)
  simp_rw [Real.norm_of_nonneg (bpos _).le]
  exact carry_kernel_int (conv_int hf.norm hg.norm) x
lemma carry_right {f g:ℝ → ℝ} (hf:Integrable f) (hg:Integrable g) :
    carry (convR f g) = convR f (carry g):=by
  rw [conv_comm,carry_left hg hf,conv_comm]
lemma carry_add {f g:ℝ → ℝ} (hf:Integrable f) (hg:Integrable g) (x:ℝ) :
    carry (fun t => f t+g t) x = carry f x+carry g x:=by
  simp_rw [carry_eval,mul_add]
  rw [integral_add (carry_kernel_int hf _) (carry_kernel_int hg _)]
lemma carry_sum {f:ℕ → ℝ → ℝ} (hf:∀ i,Integrable (f i)) (x:ℝ) (n:ℕ) :
    carry (fun t => ∑ i ∈ Finset.range n,f i t) x = ∑ i ∈ Finset.range n,carry (f i) x:=by
  simp_rw [carry_eval,Finset.mul_sum]
  rw [integral_finsetSum _ (fun i _ => carry_kernel_int (hf i) x)]
noncomputable def upH (f:ℝ → ℝ):=(Ici (0:ℝ)).indicator f
noncomputable def dnH (f:ℝ → ℝ):=(Iio (0:ℝ)).indicator (fun t => f (-t))
lemma up_int {f:ℝ → ℝ} (hf:Integrable f):Integrable (upH f) :=
  hf.indicator measurableSet_Ici
lemma dn_int {f:ℝ → ℝ} (hf:Integrable f):Integrable (dnH f) :=
  hf.comp_neg.indicator measurableSet_Iio
lemma carry_up (f:ℝ → ℝ) (x:ℝ) :
    carry (upH f) x = ∫ t in Ioi (0:ℝ),bell (x-t)*f t:=by
  rw [carry_eval,upH]
  simp_rw [← Set.indicator_mul_right _ (fun t => bell (x-t))]
  rw [integral_indicator measurableSet_Ici,integral_Ici_eq_integral_Ioi]
lemma carry_dn (f:ℝ → ℝ) (x:ℝ):carry (dnH f) x = carry (upH f) (-x):=by
  rw [carry_eval,dnH,carry_up]
  simp_rw [← Set.indicator_mul_right _ (fun t => bell (x-t))]
  rw [integral_indicator measurableSet_Iio,←integral_Iic_eq_integral_Iio]
  have h:=integral_comp_neg_Iic 0 (fun t => bell (-x-t)*f t)
  rw [neg_zero] at h
  rw [←h]
  refine setIntegral_congr_fun measurableSet_Iic (fun y _ => ?_)
  rw [show -x - -y = -(x-y) by ring,bell_even]
noncomputable def ray:ℕ → ℝ → ℝ
  | 0 => bell
  | n+1 => carry (upH (ray n))
noncomputable def full:ℕ → ℝ → ℝ
  | 0 => bell
  | n+1 => carry (full n)
lemma ray_int (n:ℕ):Integrable (ray n):=by
  induction n with
  | zero => exact bell_int
  | succ n h => exact carry_int (up_int h)
lemma full_int (n:ℕ):Integrable (full n):=by
  induction n with
  | zero => exact bell_int
  | succ n h => exact carry_int h
lemma ray_cont (n:ℕ):Continuous (ray n):=by
  cases n with
  | zero => exact bc
  | succ n => exact carry_cont (up_int (ray_int n))
lemma ray_step (n:ℕ) (x:ℝ) :
    ray (n+1) x = ∫ t in Ioi (0:ℝ),bell (x-t)*ray n t :=
  carry_up _ _
lemma ray_nonneg (n:ℕ) (x:ℝ):0 ≤ ray n x:=by
  induction n generalizing x with
  | zero => exact (bpos _).le
  | succ n h =>
    rw [ray_step]
    exact integral_nonneg (fun t => mul_nonneg (bpos _).le (h t))
end Tang.Hilbert
namespace Tang.Hilbert
open Tang.Pulse
lemma up_cut {x:ℝ} (hx:0 ≤ x) (f g:ℝ → ℝ) :
    convR f (dnH g) x = convR (upH f) (dnH g) x:=by
  rw [conv_eval,conv_eval]
  apply integral_congr_ae
  filter_upwards with t
  by_cases h:t < 0
  · rw [upH,Set.indicator_of_mem (show x-t ∈ Ici 0 by exact sub_nonneg.mpr (h.le.trans hx))]
  · simp [dnH,Set.indicator_of_notMem (show t ∉ Iio 0 from h)]
lemma dn_cut {x:ℝ} (hx:x ≤ 0) (f g:ℝ → ℝ) :
    convR (upH f) g x = convR (upH f) (dnH (fun t => g (-t))) x:=by
  rw [conv_comm,conv_eval,conv_comm (upH f),conv_eval]
  apply integral_congr_ae
  filter_upwards [volume.ae_ne (0:ℝ)] with t ht
  by_cases h:0 ≤ t
  · rw [dnH,Set.indicator_of_mem (show x-t ∈ Iio 0 from sub_neg.mpr
      (hx.trans_lt (lt_of_le_of_ne h (Ne.symm ht)))),neg_neg]
  · simp [upH,Set.indicator_of_notMem (show t ∉ Ici 0 from h)]
noncomputable def crossH (i j:ℕ):=convR (upH (ray i)) (dnH (ray j))
lemma cross_int (i j:ℕ):Integrable (crossH i j) :=
  conv_int (up_int (ray_int i)) (dn_int (ray_int j))
lemma cross_pos {x:ℝ} (hx:0 ≤ x) (i j:ℕ) :
    carry (crossH i j) x = crossH (i+1) j x:=by
  rw [crossH,carry_left (up_int (ray_int i)) (dn_int (ray_int j)),up_cut hx]
  rfl
lemma cross_neg {x:ℝ} (hx:x ≤ 0) (i j:ℕ) :
    carry (crossH i j) x = crossH i (j+1) x:=by
  rw [crossH,carry_right (up_int (ray_int i)) (dn_int (ray_int j)),dn_cut hx]
  simp_rw [carry_dn,neg_neg]
  rfl
lemma carry_dn_pos {x:ℝ} (hx:0 ≤ x) (n:ℕ) :
    carry (dnH (ray n)) x = crossH 0 n x:=by
  rw [carry,up_cut hx]
  rfl
lemma carry_up_neg {x:ℝ} (hx:x ≤ 0) (n:ℕ) :
    carry (upH (ray n)) x = crossH n 0 x:=by
  rw [carry,conv_comm,dn_cut hx]
  simp_rw [bell_even]
  rfl
lemma cross_zero (i j:ℕ):crossH i j 0 = ray (i+j+1) 0:=by
  induction i generalizing j with
  | zero =>
    rw [zero_add,←carry_dn_pos le_rfl,carry_dn,neg_zero]
    rfl
  | succ i h =>
    rw [←cross_pos le_rfl,cross_neg le_rfl,h,Nat.succ_add,←Nat.add_assoc i j 1]
open Finset
lemma bridge (n:ℕ) (x:ℝ) :
    full n x = (upH (ray n) x + dnH (ray n) x) +
      ∑ i ∈ range n,crossH i (n-1-i) x:=by
  induction n generalizing x with
  | zero =>
    by_cases hx:0 ≤ x
    · simp [full,ray,upH,dnH,Set.indicator_of_mem (show x ∈ Set.Ici 0 from hx),
        Set.indicator_of_notMem (show x ∉ Set.Iio 0 from not_lt.mpr hx)]
    · simp [full,ray,upH,dnH,Set.indicator_of_notMem (show x ∉ Set.Ici 0 from hx),
        Set.indicator_of_mem (show x ∈ Set.Iio 0 from lt_of_not_ge hx),bell_even]
  | succ n h =>
    have b:Integrable (fun t => ∑ i ∈ range n,crossH i (n-1-i) t) :=
      integrable_finsetSum _ (fun _ _ => cross_int _ _)
    rw [full,funext h,
      carry_add ((up_int (ray_int n)).fun_add (dn_int (ray_int n))) b,
      carry_add (up_int (ray_int n)) (dn_int (ray_int n)),
      carry_sum (f:=fun i => crossH i (n-1-i)) (fun i => cross_int _ _),
      Nat.add_sub_cancel]
    rcases lt_or_ge x 0 with hx|hx
    · rw [sum_range_succ,Nat.sub_self,carry_up_neg hx.le,carry_dn,upH,upH,dnH,
        Set.indicator_of_notMem (show x ∉ Set.Ici 0 from not_le.mpr hx),
        Set.indicator_of_mem (show x ∈ Set.Iio 0 from hx)]
      have e:(∑ i ∈ range n,carry (crossH i (n-1-i)) x) =
          ∑ i ∈ range n,crossH i (n-i) x:=by
        refine sum_congr rfl fun i hi => ?_
        rw [cross_neg hx.le,show n-1-i+1 = n-i by have:=mem_range.mp hi; omega]
      rw [e]
      change crossH n 0 x + ray (n+1) (-x) + _ = _
      ring
    · rw [sum_range_succ',Nat.sub_zero,carry_dn_pos hx,upH,upH,dnH,
        Set.indicator_of_mem (show x ∈ Set.Ici 0 from hx),
        Set.indicator_of_notMem (show x ∉ Set.Iio 0 from not_lt.mpr hx)]
      simp_rw [cross_pos hx,show ∀ i:ℕ,n-1-i = n-(i+1) from fun i => by omega]
      change ray (n+1) x + crossH 0 n x + _ = _
      ring
lemma bridge_zero (n:ℕ):full n 0 = (n+1)*ray n 0:=by
  rw [bridge]
  have h:(∑ i ∈ range n,crossH i (n-1-i) 0) =
      ∑ _ ∈ range n,ray n 0:=by
    refine sum_congr rfl fun i hi => ?_
    rw [cross_zero,show i+(n-1-i)+1=n by have:=mem_range.mp hi; omega]
  simp [h,upH,dnH,add_mul,add_comm]
lemma ray_pair (i j:ℕ) :
    (∫ t in Set.Ioi (0:ℝ),ray i t * ray j t) = ray (i+j+1) 0:=by
  rw [←cross_zero,crossH,conv_comm,conv_eval,upH]
  simp_rw [← Set.indicator_mul_right _ (fun t => dnH (ray j) (0-t))]
  rw [integral_indicator measurableSet_Ici,integral_Ici_eq_integral_Ioi]
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  rw [dnH,Set.indicator_of_mem (show 0-t ∈ Set.Iio 0 by exact sub_neg.mpr (show 0 < t from ht)),
    zero_sub,neg_neg,mul_comm]
end Tang.Hilbert
namespace Tang.Hilbert
open Tang.Pulse
lemma bell_pow_int (n:ℕ):Integrable (fun t => bell t^(n+1)):=by
  refine bell_int.mono (bc.pow _).aestronglyMeasurable ?_
  filter_upwards with t
  rw [norm_pow,pow_succ]
  exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) (bell_bound _))
noncomputable def spec (n:ℕ) (x:ℝ):ℂ :=
  ∫ y:ℝ,phase x y * (bell y:ℂ)^(n+1)
lemma phase_sub (x t y:ℝ):phase (x-t) y = phase x y * phase t (-y):=by
  rw [sub_eq_add_neg,phase_add]
  simp [phase]
lemma spec_swap (n:ℕ) (x:ℝ) :
    (∫ t:ℝ,(bell t:ℂ) * spec n (x-t)) =
    ∫ y:ℝ,∫ t:ℝ,(bell t:ℂ) * (phase (x-t) y * (bell y:ℂ)^(n+1)):=by
  simp_rw [spec,←integral_const_mul]
  apply integral_integral_swap
  refine (bell_int.mul_prod (bell_pow_int n)).mono ?_ ?_
  · apply Continuous.aestronglyMeasurable
    exact (Complex.continuous_ofReal.comp (bc.comp continuous_fst)).mul
      ((show Continuous (fun z:ℝ × ℝ => phase (x-z.1) z.2) by unfold phase; fun_prop).mul
        ((Complex.continuous_ofReal.comp (bc.comp continuous_snd)).pow _))
  filter_upwards with z
  simp [Function.uncurry,phase_norm]
lemma spec_step (n:ℕ) (x:ℝ) :
    (∫ t:ℝ,(bell t:ℂ) * spec n (x-t)) = π * spec (n+1) x:=by
  rw [spec_swap,spec,←integral_const_mul]
  apply integral_congr_ae
  filter_upwards with y
  have e (t:ℝ) :
      (bell t:ℂ) * (phase (x-t) y * (bell y:ℂ)^(n+1)) =
      (phase x y * (bell y:ℂ)^(n+1)) * (phase t (-y) * (bell t:ℂ)):=by
    rw [phase_sub]
    ring
  simp_rw [e]
  rw [integral_const_mul,bell_phase,bell_even,Complex.ofReal_mul,pow_succ _ (n+1)]
  ring
lemma full_spec (n:ℕ) (x:ℝ) :
    (π:ℂ)*full n x = (π:ℂ)^n * spec n x:=by
  induction n generalizing x with
  | zero =>
    simp only [full,pow_zero,one_mul,spec,Nat.zero_add,pow_one]
    simp_rw [phase_symm x]
    rw [bell_phase,Complex.ofReal_mul]
  | succ n h =>
    have e:full (n+1) x = ∫ t:ℝ,bell t * full n (x-t):=rfl
    rw [e,←integral_complex_ofReal,pow_succ,mul_assoc,←spec_step,
      ←integral_const_mul,←integral_const_mul]
    apply integral_congr_ae
    filter_upwards with t
    rw [Complex.ofReal_mul,mul_left_comm,h]
    ring
lemma full_mass (n:ℕ):π*full n 0 = π^n * moment n:=by
  have h:spec n 0 = (moment n:ℂ):=by
    simp [spec,phase,moment,←integral_complex_ofReal]
  apply Complex.ofReal_injective
  push_cast
  rw [full_spec,h]
noncomputable def entry (n:ℕ):=ray n 0 / π^(n+1)
lemma entry_value (n:ℕ):entry n = (moment n / (n+1))/π^2:=by
  have h:=full_mass n
  rw [bridge_zero] at h
  rw [entry,pow_succ]
  have hp:0 < (n:ℝ)+1:=by positivity
  have hn:0 < π^n:=by positivity
  field_simp
  linarith
lemma entry_pos (n:ℕ):0 ≤ entry n:=div_nonneg (ray_nonneg _ _) (by positivity)
lemma entry_zero:entry 0 = 1/π:=by simp [entry,ray,bell]
lemma entry_sum:HasSum entry (3/4):=by
  have h:=moment_positive.div_const (π^2)
  rw [show 3*π^2/4/π^2 = 3/4 by field_simp] at h
  simpa only [←entry_value] using h
lemma entry_alt:HasSum (fun n:ℕ => (-1:ℝ)^n * entry n) (1/4):=by
  have h:=moment_negative.div_const (π^2)
  rw [show π^2/4/π^2 = 1/4 by field_simp] at h
  simpa only [entry_value,←mul_div_assoc] using h
end Tang.Hilbert
namespace Tang.Hilbert
open Tang.Pulse
lemma entry_strict (n:ℕ):0 < entry n:=by
  have q:0 < moment n:=integral_pos_of_integrable_nonneg_ne_zero
    (x:=(0:ℝ)) (bc.pow _) (bell_pow_int n)
    (fun t => pow_nonneg (bpos t).le _) (pow_ne_zero _ (bpos _).ne')
  rw [entry_value]
  positivity
lemma change_tanh (f:ℝ → ℝ) :
    (∫ x in Ioo (0:ℝ) 1,f x) = ∫ t in Ioi (0:ℝ),bell t^2 * f (Real.tanh t):=by
  have e:Real.tanh '' Ioi (0:ℝ) = Ioo 0 1:=by
    ext x
    constructor
    · rintro ⟨t,ht,rfl⟩
      exact ⟨tanhPos ht,Real.tanh_lt_one _⟩
    intro hx
    exact ⟨Real.artanh x,Real.artanh_pos hx,Real.tanh_artanh ⟨by linarith [hx.1],hx.2⟩⟩
  rw [←e,integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
    (fun t _ => (tanhD t).hasDerivWithinAt) Real.tanh_injective.injOn]
  simp only [smul_eq_mul,abs_of_nonneg (sq_nonneg (_:ℝ))]
noncomputable def level (n:ℕ) (x:ℝ) :=
  ray n (Real.artanh x) * Real.cosh (Real.artanh x)/π^(n+1)
lemma level_zero (n:ℕ):level n 0 = entry n:=by
  simp [level,entry]
lemma level_base (x:ℝ):level 0 x = 1/π:=by
  rw [level,ray,bell,inv_mul_cancel₀ (Real.cosh_pos _).ne']
  simp
lemma level_nn (n:ℕ) (x:ℝ):0 ≤ level n x :=
  div_nonneg (mul_nonneg (ray_nonneg _ _) (Real.cosh_pos _).le) (by positivity)
lemma level_cont (n:ℕ):ContinuousOn (level n) (Ico 0 1):=by
  have c:ContinuousOn Real.artanh (Ico 0 1):=by
    unfold Real.artanh
    apply ContinuousOn.log
    · exact ((continuousOn_const.add continuousOn_id).div
        (continuousOn_const.sub continuousOn_id) (fun x (hx : x ∈ Ico (0:ℝ) 1) => (sub_pos.mpr hx.2).ne')).sqrt
    intro x hx
    exact (Real.sqrt_pos.mpr (div_pos (by linarith [hx.1]) (sub_pos.mpr hx.2))).ne'
  exact (((ray_cont n).comp_continuousOn c).mul
    (Real.continuous_cosh.comp_continuousOn c)).div_const _
lemma level_pair (i j:ℕ) :
    (∫ x in Ioo (0:ℝ) 1,level i x * level j x) = entry (i+j+1):=by
  rw [change_tanh,entry,←ray_pair,←integral_div]
  refine setIntegral_congr_fun measurableSet_Ioi (fun x _ => ?_)
  simp only [level,Real.artanh_tanh,bell]
  have h:=Real.cosh_pos x
  rw [show i+j+1+1 = (i+1)+(j+1) by omega,pow_add π (i+1) (j+1)]
  field_simp
lemma level_pair_int (i j:ℕ) :
    IntegrableOn (fun x => level i x * level j x) (Ioo 0 1):=by
  by_contra h
  exact (entry_strict (i+j+1)).ne' ((level_pair i j).symm.trans (integral_undef h))
lemma level_mass (n:ℕ):(∫ x in Ioo (0:ℝ) 1,level n x) = π*entry (n+1):=by
  have h:=level_pair n 0
  simp_rw [level_base,integral_mul_const,add_zero] at h
  rw [←h]
  field_simp
lemma level_int (n:ℕ):IntegrableOn (level n) (Ioo 0 1):=by
  by_contra h
  exact (mul_pos Real.pi_pos (entry_strict (n+1))).ne'
    ((level_mass n).symm.trans (integral_undef h))
lemma level_kernel (n:ℕ) {x:ℝ} (hx:x ∈ Ico (0:ℝ) 1) :
    (∫ y in Ioo (0:ℝ) 1,level n y/(1-x*y)) = π*level (n+1) x:=by
  have e:Real.tanh (Real.artanh x) = x :=
    Real.tanh_artanh ⟨by linarith [hx.1],hx.2⟩
  rw [change_tanh]
  conv_rhs => rw [level,ray_step,←integral_mul_const,←integral_div,←integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
  have q:1-x*Real.tanh t = Real.cosh (Real.artanh x-t)/
      (Real.cosh (Real.artanh x)*Real.cosh t):=by
    rw [Real.cosh_sub]
    rw [←e,Real.artanh_tanh,Real.tanh_eq_sinh_div_cosh,Real.tanh_eq_sinh_div_cosh]
    have:=Real.cosh_pos (Real.artanh x)
    have:=Real.cosh_pos t
    field_simp
  simp only [level,Real.artanh_tanh,q,bell]
  have:=Real.cosh_pos (Real.artanh x)
  have:=Real.cosh_pos t
  have:=Real.cosh_pos (Real.artanh x-t)
  rw [pow_succ π (n+1)]
  field_simp
lemma kernel_pos {x y:ℝ} (hx:x ∈ Ico (0:ℝ) 1) (hy:y ∈ Ioo (0:ℝ) 1) :
    0 < 1-x*y:=sub_pos.mpr ((mul_le_of_le_one_right hx.1 hy.2.le).trans_lt hx.2)
lemma level_kernel_int (n:ℕ) {x:ℝ} (hx:x ∈ Ico (0:ℝ) 1) :
    IntegrableOn (fun y => level n y/(1-x*y)) (Ioo 0 1):=by
  have c:ContinuousOn (fun y => level n y/(1-x*y)) (Ioo 0 1) :=
    ((level_cont n).mono Ioo_subset_Ico_self).div
      (continuousOn_const.sub (continuousOn_const.mul continuousOn_id))
      (fun _ hy => (kernel_pos hx hy).ne')
  refine ((level_int n).div_const (1-x)).mono' (c.aestronglyMeasurable measurableSet_Ioo) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
  rw [Real.norm_of_nonneg (div_nonneg (level_nn _ _) (kernel_pos hx hy).le)]
  exact div_le_div_of_nonneg_left (level_nn _ _) (sub_pos.mpr hx.2)
    (sub_le_sub_left (mul_le_of_le_one_right hx.1 hy.2.le) 1)
lemma level_cap (n:ℕ) {x b:ℝ} (hb:b < 1) (hx:x ∈ Icc (0:ℝ) b) :
    level (n+1) x ≤ entry (n+1)/(1-b):=by
  have hx':x ∈ Ico (0:ℝ) 1:=⟨hx.1,hx.2.trans_lt hb⟩
  apply le_of_mul_le_mul_left _ Real.pi_pos
  rw [level_kernel n hx' |>.symm,←mul_div_assoc,←level_mass,←integral_div]
  refine setIntegral_mono_on (level_kernel_int n hx') ((level_int n).div_const _) measurableSet_Ioo ?_
  intro y hy
  exact div_le_div_of_nonneg_left (level_nn _ _) (sub_pos.mpr hb)
    (sub_le_sub_left ((mul_le_of_le_one_right hx.1 hy.2.le).trans hx.2) 1)
end Tang.Hilbert
namespace Tang.Hilbert
open Tang.Pulse
open Finset (range)
noncomputable def testPos (n:ℕ) (x:ℝ):=∑ i ∈ range (n+1),level i x
lemma test_lower (n:ℕ) (x:ℝ):1 ≤ π*testPos n x:=by
  rw [←div_le_iff₀' Real.pi_pos,←level_base x]
  exact Finset.single_le_sum (f:=fun i => level i x)
    (fun i _ => level_nn i x) (Finset.mem_range.mpr (Nat.succ_pos n))
lemma test_zero (n:ℕ):(4/3)*testPos n 0 ≤ 1:=by
  simp only [testPos,level_zero]
  linarith [sum_le_hasSum (range (n+1)) (fun i _ => entry_pos i) entry_sum]
lemma test_kernel (n:ℕ) {b x:ℝ} (hb:b ∈ Ioo (0:ℝ) 1) (hx:x ∈ Icc (0:ℝ) b) :
    (∫ y in (0:ℝ)..b,testPos n y/(1-x*y)) ≤ π*testPos n x - 1 + π*level (n+1) x:=by
  have hx':x ∈ Ico (0:ℝ) 1:=⟨hx.1,hx.2.trans_lt hb.2⟩
  have h (i:ℕ) :
      (∫ y in Ioo (0:ℝ) b,level i y/(1-x*y)) ≤ π*level (i+1) x:=by
    rw [←level_kernel _ hx']
    apply setIntegral_mono_set (level_kernel_int i hx')
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
      exact div_nonneg (level_nn _ _) (kernel_pos hx' hy).le
    exact Eventually.of_forall fun y hy => ⟨hy.1,hy.2.trans hb.2⟩
  rw [intervalIntegral.integral_of_le hb.1.le,integral_Ioc_eq_integral_Ioo]
  simp_rw [testPos,Finset.sum_div]
  have sub:Ioo (0:ℝ) b ⊆ Ioo (0:ℝ) 1:=fun _ hy => ⟨hy.1,hy.2.trans hb.2⟩
  rw [integral_finsetSum _ (fun i _ => (level_kernel_int i hx').mono_set sub)]
  refine le_trans (Finset.sum_le_sum fun i _ => h i) ?_
  rw [←Finset.mul_sum]
  have e:=(Finset.sum_range_succ (fun i => level i x) (n+1)).symm.trans
    (Finset.sum_range_succ' (fun i => level i x) (n+1))
  rw [level_base] at e
  linarith [congrArg (fun y => π*y) e,mul_div_cancel₀ (1:ℝ) Real.pi_ne_zero]
noncomputable def testCap (b:ℝ) (n:ℕ):=π + π^2 * (entry (n+1)/(1-b))
lemma test_weight {b:ℝ} (hb:b ∈ Ioo (0:ℝ) 1) (n:ℕ) :
    Weight b (4/3) (testCap b n) (testPos n):=by
  refine ⟨hb.1,hb.2,by norm_num,?_,?_,?_⟩
  · exact continuousOn_finsetSum _ fun i _ => (level_cont i).mono fun x hx =>
      ⟨hx.1,hx.2.trans_lt hb.2⟩
  · intro x _
    apply pos_of_mul_pos_right _ Real.pi_pos.le
    exact zero_lt_one.trans_le (test_lower n x)
  intro x hx
  rw [sample,mul_zero,sub_zero,div_one,testCap]
  refine (add_le_add (test_kernel n hb hx) (test_zero n)).trans ?_
  have e:=mul_le_mul_of_nonneg_left (level_cap n hb.2 hx) Real.pi_pos.le
  have d:=mul_le_mul_of_nonneg_left (test_lower n x)
    (mul_nonneg Real.pi_pos.le (div_nonneg (entry_pos (n+1)) (sub_pos.mpr hb.2).le))
  linarith
lemma test_limit {b:ℝ} (_hb:b ∈ Ioo (0:ℝ) 1):Tendsto (testCap b) atTop (𝓝 π):=by
  have e:Tendsto (fun n => entry (n+1)) atTop (𝓝 0) :=
    entry_sum.summable.tendsto_atTop_zero.comp (tendsto_atTop_mono (fun n => Nat.le_succ n) tendsto_id)
  unfold testCap
  simpa using (((e.div_const (1-b)).const_mul (π^2)).const_add π)
lemma sharpRay {g:ℂ → ℂ} {B:ℝ} (h:AnalyticOnNhd ℂ g (ball 0 1))
    (v:∀ r ∈ Ioo (0:ℝ) 1,meanSq g r ≤ B) {b:ℝ} (hb:b ∈ Ioo (0:ℝ) 1) :
    (∫ t in (0:ℝ)..b,‖g t‖^2) + 4/3*‖g 0‖^2 ≤ π*B:=by
  apply ge_of_tendsto ((test_limit hb).mul_const B)
  apply Eventually.of_forall
  intro n
  have m:0 ≤ testCap b n:=add_nonneg Real.pi_pos.le
    (mul_nonneg (sq_nonneg _) (div_nonneg (entry_pos _) (sub_pos.mpr hb.2).le))
  simpa [sample] using (test_weight hb n).restriction m h v (u:=1) (by simp)
theorem sharpMinus {g:ℂ → ℂ} {B:ℝ} (h:AnalyticOnNhd ℂ g (ball 0 1))
    (v:∀ r ∈ Ioo (0:ℝ) 1,meanSq g r ≤ B) :
    (∫ t in (0:ℝ)..1,‖g t‖^2) + 4/3*‖g 0‖^2 ≤ π*B:=by
  apply le_of_tendsto ((Mellin.primitive (Mellin.raySquare h v)).add_const (4/3*‖g 0‖^2))
  filter_upwards [Ioo_mem_nhdsLT (by norm_num:(0:ℝ) < 1)] with b hb
  exact sharpRay h v hb
end Tang.Hilbert
namespace Tang.Hilbert
open Tang.Pulse
lemma positive_sum {F:ℕ → ℝ → ℝ} {g:ℝ → ℝ}
    (c:∀ i,ContinuousOn (F i) (Ioo 0 1))
    (h:∀ i,∀ x ∈ Ioo (0:ℝ) 1,0 ≤ F i x)
    (e:∀ x ∈ Ioo (0:ℝ) 1,HasSum (fun i => F i x) (g x))
    (ig:IntegrableOn g (Ioo 0 1)) :
    HasSum (fun i => ∫ x in Ioo (0:ℝ) 1,F i x) (∫ x in Ioo (0:ℝ) 1,g x):=by
  apply hasSum_integral_of_dominated_convergence F
  · exact fun i => (c i).aestronglyMeasurable measurableSet_Ioo
  · intro i
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    exact le_of_eq (Real.norm_of_nonneg (h i x hx))
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    exact (e x hx).summable
  · refine ig.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    exact (e x hx).tsum_eq.symm
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  exact e x hx
noncomputable def atom:ℕ → ℕ → ℝ
  | 0,j => if j = 0 then 1 else 0
  | i+1,j => ∫ x in Ioo (0:ℝ) 1,level i x*x^j
lemma atom_zero (i:ℕ):atom i 0 = π*entry i:=by
  cases i with
  | zero => simp [atom,entry_zero,Real.pi_ne_zero]
  | succ i => simp [atom,level_mass]
lemma atom_nn (i j:ℕ):0 ≤ atom i j:=by
  cases i with
  | zero => simp only [atom]; split <;> norm_num
  | succ i =>
    exact setIntegral_nonneg measurableSet_Ioo fun x hx =>
      mul_nonneg (level_nn _ _) (pow_nonneg hx.1.le _)
lemma atom_power (i:ℕ) {t:ℝ} (ht:t ∈ Ioo (0:ℝ) 1) :
    HasSum (fun j => atom (i+1) j*t^j) (π*level (i+1) t):=by
  let f (j:ℕ) (x:ℝ):=level i x * (x*t)^j
  have hs:HasSum (fun j => ∫ x in Ioo (0:ℝ) 1,f j x)
      (∫ x in Ioo (0:ℝ) 1,level i x/(1-t*x)):=by
    apply positive_sum _ _ _ (level_kernel_int i (Ioo_subset_Ico_self ht))
    · intro j
      exact ((level_cont i).mono Ioo_subset_Ico_self).mul
        ((continuousOn_id.mul continuousOn_const).pow j)
    · intro j x hx
      exact mul_nonneg (level_nn _ _) (pow_nonneg (mul_nonneg hx.1.le ht.1.le) _)
    intro x hx
    have e:x*t < 1:=(mul_le_of_le_one_right hx.1.le ht.2.le).trans_lt hx.2
    simpa only [f,div_eq_mul_inv,mul_comm t x] using
      (hasSum_geometric_of_lt_one (mul_nonneg hx.1.le ht.1.le) e).mul_left (level i x)
  rw [level_kernel i (Ioo_subset_Ico_self ht)] at hs
  simpa only [f,atom,mul_pow,←mul_assoc,integral_mul_const] using hs
lemma atom_succ_pair (i k:ℕ) :
    HasSum (fun j => atom (i+1) j*atom (k+1) j) (π * entry (i+k+2)):=by
  let f (j:ℕ) (x:ℝ):=atom (i+1) j * (level k x * x^j)
  have ht:IntegrableOn (fun x => π*(level (i+1) x*level k x)) (Ioo 0 1) :=
    (level_pair_int _ _).const_mul _
  have hs:HasSum (fun j => ∫ x in Ioo (0:ℝ) 1,f j x)
      (∫ x in Ioo (0:ℝ) 1,π*(level (i+1) x*level k x)):=by
    apply positive_sum _ _ _ ht
    · exact fun j => continuousOn_const.mul (((level_cont k).mono Ioo_subset_Ico_self).mul
        (continuousOn_id.pow j))
    · intro j x hx
      exact mul_nonneg (atom_nn _ _) (mul_nonneg (level_nn _ _) (pow_nonneg hx.1.le _))
    intro x hx
    convert! (atom_power i hx).mul_right (level k x) using 1
    · ext j
      unfold f
      ring
    ring
  rw [integral_const_mul,level_pair,show i+1+k+1=i+k+2 by omega] at hs
  simp_rw [f,integral_const_mul] at hs
  exact hs
lemma atom_first (i:ℕ) :
    HasSum (fun j => atom 0 j*atom i j) (π*entry i):=by
  rw [←atom_zero]
  convert! hasSum_ite_eq (0:ℕ) (atom i 0) using 1
  ext j
  by_cases h:j = 0 <;> simp [atom,h]
lemma atom_pair (i k:ℕ) :
    HasSum (fun j => atom i j*atom k j) (π * entry (i+k)):=by
  cases i with
  | zero => simpa using atom_first k
  | succ i =>
    cases k with
    | zero => simpa only [add_zero,mul_comm (atom 0 _)] using atom_first (i+1)
    | succ k =>
      rw [show i.succ + k.succ = i+k+2 by omega]
      exact atom_succ_pair _ _
end Tang.Hilbert
namespace Tang.Hilbert
open Tang.Pulse
variable {g:ℂ → ℂ} {B:ℝ}
lemma g_square (h:AnalyticOnNhd ℂ g (ball 0 1))
    (v:∀ r ∈ Ioo (0:ℝ) 1,meanSq g r ≤ B) :
    IntegrableOn (fun x:ℝ => ‖g x‖^2) (Ioo 0 1) :=
  ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
    (Mellin.raySquare h v)).mono_set Ioo_subset_Ioc_self
lemma g_product {f:ℝ → ℝ} (c:ContinuousOn f (Ioo 0 1))
    (s:IntegrableOn (fun x => f x ^2) (Ioo 0 1))
    (h:AnalyticOnNhd ℂ g (ball 0 1))
    (v:∀ r ∈ Ioo (0:ℝ) 1,meanSq g r ≤ B) :
    IntegrableOn (fun x => (f x:ℂ)*g x) (Ioo 0 1):=by
  have d:ContinuousOn (fun x:ℝ => g x) (Ioo 0 1):=by
    refine h.continuousOn.comp Complex.continuous_ofReal.continuousOn (fun x hx => ?_)
    rw [mem_ball_zero_iff,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hx.1]
    exact hx.2
  have p:=(Complex.continuous_ofReal.comp_continuousOn c).mul d
  refine (s.fun_add (g_square h v)).mono' (p.aestronglyMeasurable measurableSet_Ioo) ?_
  filter_upwards with x
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
  nlinarith [sq_nonneg (|f x|-‖g x‖),sq_abs (f x),sq_nonneg (f x),sq_nonneg ‖g x‖]
lemma level_pow_int (i j:ℕ):IntegrableOn (fun x => level i x*x^j) (Ioo 0 1):=by
  refine (level_int i).mul_bdd (continuous_id.pow j).aestronglyMeasurable (c:=1) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  rw [norm_pow,Real.norm_of_nonneg hx.1.le]
  exact pow_le_one₀ hx.1.le hx.2.le
lemma atom_coeff_sum (h:AnalyticOnNhd ℂ g (ball 0 1))
    (v:∀ r ∈ Ioo (0:ℝ) 1,meanSq g r ≤ B) (i:ℕ) :
    Summable (fun j => atom i j*‖coeff g j‖):=by
  have t:Summable (fun j => ‖coeff g j‖^2) :=
    summable_of_sum_range_le (fun _ => sq_nonneg _) (bessel h v)
  apply Summable.of_nonneg_of_le (fun j => mul_nonneg (atom_nn _ _) (norm_nonneg _)) _
    ((atom_pair i i).summable.add t)
  intro j
  nlinarith [sq_nonneg (atom i j - ‖coeff g j‖),sq_nonneg (atom i j),sq_nonneg ‖coeff g j‖]
lemma level_analytic (h:AnalyticOnNhd ℂ g (ball 0 1))
    (v:∀ r ∈ Ioo (0:ℝ) 1,meanSq g r ≤ B) (i:ℕ) :
    HasSum (fun j => (atom (i+1) j:ℂ)*coeff g j)
      (∫ x in Ioo (0:ℝ) 1,(level i x:ℂ)*g x):=by
  let F (j:ℕ) (x:ℝ):=((level i x*x^j:ℝ):ℂ)*coeff g j
  have hi (j:ℕ):IntegrableOn (F j) (Ioo 0 1) :=
    ((level_pow_int i j).ofReal (𝕜:=ℂ)).mul_const _
  have hs:Summable (fun j => ∫ x in Ioo (0:ℝ) 1,‖F j x‖):=by
    convert! atom_coeff_sum h v (i+1) using 1
    ext j
    rw [atom,←integral_mul_const]
    refine setIntegral_congr_fun measurableSet_Ioo fun x hx => ?_
    unfold F
    rw [norm_mul,Complex.norm_real,
      Real.norm_of_nonneg (mul_nonneg (level_nn i x) (pow_nonneg hx.1.le _))]
  have q:=hasSum_integral_of_summable_integral_norm hi hs
  have e (j:ℕ):(∫ x in Ioo (0:ℝ) 1,F j x) = (atom (i+1) j:ℂ)*coeff g j:=by
    unfold F
    rw [integral_mul_const,integral_complex_ofReal,atom]
  simp_rw [e] at q
  have m (x:ℝ) (hx:x ∈ Ioo (0:ℝ) 1) :
      (∑' j,F j x) = (level i x:ℂ)*g x:=by
    have u:‖(x:ℂ)‖ < 1:=by simpa [abs_of_pos hx.1] using hx.2
    apply HasSum.tsum_eq
    convert! (Mellin.sumTaylor h u).mul_left (level i x:ℂ) using 1
    ext j
    unfold F
    push_cast
    ring
  rwa [setIntegral_congr_fun measurableSet_Ioo m] at q
lemma atom0_analytic (g:ℂ → ℂ) :
    HasSum (fun j => (atom 0 j:ℂ)*coeff g j) (g 0):=by
  convert! hasSum_ite_eq (0:ℕ) (g 0) using 1
  ext j
  by_cases h:j = 0 <;> simp [atom,h,coeff]
end Tang.Hilbert
namespace Tang.Hilbert
open Tang.Pulse
open Finset (range sum_congr)
noncomputable def testAlt (n:ℕ) (x:ℝ) :=
  ∑ i ∈ range n,(-1:ℝ)^i*level i x
noncomputable def vectorAlt (n:ℕ) (j:ℕ) :=
  ∑ i ∈ range (n+1),(-1:ℝ)^i*atom i j
noncomputable def signedEntry (i:ℕ):=(-1:ℝ)^i * entry i
noncomputable def boxA (n:ℕ) :=
  ∑ i ∈ range (n+1),∑ k ∈ range (n+1),signedEntry (i+k)
noncomputable def boxB (n:ℕ) :=
  ∑ i ∈ range n,∑ k ∈ range n,signedEntry (i+k+1)
lemma boxes (n:ℕ) :
    boxA n - boxB n = ∑ i ∈ range (n+1+n),signedEntry i:=by
  have e (i:ℕ):(∑ k ∈ range (n+1),signedEntry (i+1+k)) =
      (∑ k ∈ range n,signedEntry (i+k+1)) + signedEntry (n+1+i):=by
    rw [Finset.sum_range_succ]
    simp only [show ∀ k:ℕ,i+1+k = i+k+1 from fun _ => by omega]
    rw [show i+n+1=n+1+i by omega]
  rw [boxA,boxB,Finset.sum_range_succ',Finset.sum_range_add _ (n+1) n]
  simp_rw [e,zero_add,Finset.sum_add_distrib]
  ring
lemma expand_square (n:ℕ) (f:ℕ → ℝ) :
    (∑ i ∈ range n,(-1:ℝ)^i*f i)^2 =
    ∑ i ∈ range n,∑ k ∈ range n,(-1:ℝ)^(i+k)*(f i*f k):=by
  rw [sq,Finset.sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [pow_add]
  ring
lemma vector_square (n:ℕ) :
    HasSum (fun j => vectorAlt n j ^ 2) (π * boxA n):=by
  simp only [vectorAlt,expand_square,boxA,Finset.mul_sum]
  apply hasSum_sum
  intro i _
  apply hasSum_sum
  intro k _
  simpa only [signedEntry,mul_left_comm π] using
    (atom_pair i k).mul_left ((-1:ℝ)^(i+k))
lemma test_cont (n:ℕ):ContinuousOn (testAlt n) (Ioo 0 1) :=
  continuousOn_finsetSum _ fun i _ => continuousOn_const.mul
    ((level_cont i).mono Ioo_subset_Ico_self)
lemma test_term_int (i k:ℕ):IntegrableOn
    (fun x => (-1:ℝ)^(i+k)*(level i x * level k x)) (Ioo 0 1) :=
  (level_pair_int i k).const_mul _
lemma test_int (n:ℕ):IntegrableOn (fun x => testAlt n x^2) (Ioo 0 1):=by
  simp only [testAlt,expand_square]
  exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun k _ => test_term_int i k
lemma test_square (n:ℕ):(∫ x in Ioo (0:ℝ) 1,testAlt n x^2) = - boxB n:=by
  simp only [testAlt,expand_square,boxB,←Finset.sum_neg_distrib]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun k _ => test_term_int i k]
  refine sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun k _ => test_term_int i k]
  refine sum_congr rfl fun k _ => ?_
  rw [integral_const_mul,level_pair,signedEntry,pow_succ _ (i+k)]
  ring
variable {g:ℂ → ℂ} {B:ℝ}
lemma test_analytic (h:AnalyticOnNhd ℂ g (ball 0 1))
    (v:∀ r ∈ Ioo (0:ℝ) 1,meanSq g r ≤ B) (n:ℕ) :
    HasSum (fun j => (vectorAlt n j:ℂ)*coeff g j)
      (g 0 - ∫ x in Ioo (0:ℝ) 1,(testAlt n x:ℂ)*g x):=by
  have es (j:ℕ):(vectorAlt n j:ℂ)*coeff g j =
      (atom 0 j:ℂ)*coeff g j - ∑ i ∈ range n,(-1:ℂ)^i*((atom (i+1) j:ℂ)*coeff g j):=by
    rw [vectorAlt,Finset.sum_range_succ']
    push_cast
    rw [add_mul,Finset.sum_mul,add_comm,sub_eq_add_neg,←Finset.sum_neg_distrib]
    simp only [pow_zero,one_mul]
    congr 1
    apply sum_congr rfl
    intro i _
    rw [pow_succ]
    ring
  have ft (i:ℕ):IntegrableOn (fun x => (-1:ℂ)^i*((level i x:ℂ)*g x)) (Ioo 0 1) :=
    (g_product ((level_cont i).mono Ioo_subset_Ico_self)
      (by simpa only [sq] using level_pair_int i i) h v).const_mul _
  have ep (x:ℝ):(testAlt n x:ℂ)*g x =
      ∑ i ∈ range n,(-1:ℂ)^i*((level i x:ℂ)*g x):=by
    unfold testAlt
    push_cast
    rw [Finset.sum_mul]
    simp only [mul_assoc]
  simp_rw [es,ep]
  rw [integral_finsetSum _ fun i _ => ft i]
  apply (atom0_analytic g).sub
  apply hasSum_sum
  intro i _
  rw [integral_const_mul]
  exact (level_analytic h v i).mul_left _
end Tang.Hilbert
namespace Tang.Hilbert
open Tang.Pulse
open Finset (range)
lemma young_pi (d a b:ℝ) :
    2*d*(|a| * b) ≤ π*b^2+(d^2/π)*a^2:=by
  apply le_of_mul_le_mul_left _ Real.pi_pos
  have e:π * (π*b^2+(d^2/π)*a^2) = (π*b)^2 + (d*|a|)^2:=by
    rw [mul_pow d,sq_abs]
    field_simp
  rw [e]
  nlinarith [sq_nonneg (π*b-d*|a|)]
lemma coeff_bound {a:ℕ → ℝ} {c:ℕ → ℂ} {A B d:ℝ} {u:ℂ}
    (ha:HasSum (fun j => a j ^2) (π*A)) (hc:∀ n,∑ j ∈ range n,‖c j‖^2 ≤ B)
    (hu:HasSum (fun j => (a j:ℂ)*c j) u) (hd:0 ≤ d) :
    2*d*‖u‖ ≤ π*B + d^2*A:=by
  apply le_of_tendsto (hu.tendsto_sum_nat.norm.const_mul (2*d))
  filter_upwards with n
  have le:=mul_le_mul_of_nonneg_left
    (norm_sum_le (range n) (fun j => (a j:ℂ)*c j)) (show 0 ≤ 2*d by positivity)
  refine le.trans ?_
  simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,Finset.mul_sum]
  refine (Finset.sum_le_sum fun j _ => young_pi d (a j) ‖c j‖).trans ?_
  rw [Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum]
  apply add_le_add (mul_le_mul_of_nonneg_left (hc n) Real.pi_pos.le)
  have h:=sum_le_hasSum (range n) (fun j _ => sq_nonneg _) ha
  refine (mul_le_mul_of_nonneg_left h (show 0 ≤ d^2/π by positivity)).trans_eq ?_
  field_simp
variable {g:ℂ → ℂ} {B d:ℝ}
lemma ray_bound (h:AnalyticOnNhd ℂ g (ball 0 1))
    (v:∀ r ∈ Ioo (0:ℝ) 1,meanSq g r ≤ B) (n:ℕ) (hd:0 ≤ d) :
    2*d*‖∫ x in Ioo (0:ℝ) 1,(testAlt n x:ℂ)*g x‖ ≤
    (∫ x in Ioo (0:ℝ) 1,‖g x‖^2) - d^2*boxB n:=by
  have s:=test_int n
  have t:=g_square h v
  have p:=g_product (test_cont n) s h v
  have le:=norm_integral_le_integral_norm (fun x:ℝ => (testAlt n x:ℂ)*g x)
    (μ:=volume.restrict (Ioo 0 1))
  refine (mul_le_mul_of_nonneg_left le (show 0 ≤ 2*d by positivity)).trans ?_
  rw [←integral_const_mul,sub_eq_add_neg,←mul_neg,←test_square,←integral_const_mul,
    ←integral_add t (s.const_mul _)]
  refine integral_mono (p.norm.const_mul _) (t.fun_add (s.const_mul _)) (fun x => ?_)
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
  nlinarith [sq_nonneg (‖g x‖-d*|testAlt n x|),
    show (d*|testAlt n x|)^2 = d^2*testAlt n x^2 by rw [mul_pow,sq_abs]]
lemma dual_bound (h:AnalyticOnNhd ℂ g (ball 0 1))
    (v:∀ r ∈ Ioo (0:ℝ) 1,meanSq g r ≤ B) (n:ℕ) (hd:0 ≤ d) :
    2*d*‖g 0‖ ≤ π*B + (∫ x in Ioo (0:ℝ) 1,‖g x‖^2) +
      d^2*(∑ i ∈ range (n+1+n),signedEntry i):=by
  let z:=∫ x in Ioo (0:ℝ) 1,(testAlt n x:ℂ)*g x
  have r:2*d*‖g 0-z‖ ≤ π*B+d^2*boxA n :=
    coeff_bound (vector_square n) (bessel h v) (test_analytic h v n) hd
  have t:2*d*‖z‖ ≤ (∫ x in Ioo (0:ℝ) 1,‖g x‖^2) - d^2*boxB n:=ray_bound h v n hd
  have q:‖g 0‖ ≤ ‖g 0-z‖ + ‖z‖:=by simpa using norm_add_le (g 0-z) z
  rw [←boxes]
  linarith [mul_le_mul_of_nonneg_left q (show 0 ≤ 2*d by positivity)]
theorem sharpPlus (h:AnalyticOnNhd ℂ g (ball 0 1))
    (v:∀ r ∈ Ioo (0:ℝ) 1,meanSq g r ≤ B) :
    4*‖g 0‖^2 ≤ π*B + (∫ t in (0:ℝ)..1,‖g t‖^2):=by
  have l:Tendsto (fun n:ℕ => ∑ i ∈ range (n+1+n),signedEntry i) atTop (𝓝 (1/4)) :=
    entry_alt.tendsto_sum_nat.comp (tendsto_atTop_mono (fun n => by dsimp; omega) tendsto_id)
  have u:=(l.const_mul ((4*‖g 0‖)^2)).const_add
    (π*B + ∫ x in Ioo (0:ℝ) 1,‖g x‖^2)
  have e:=ge_of_tendsto u (Eventually.of_forall fun n =>
    dual_bound h v n (show 0 ≤ 4*‖g 0‖ by positivity))
  rw [intervalIntegral.integral_of_le zero_le_one,integral_Ioc_eq_integral_Ioo]
  linarith
theorem sharp (g:ℂ → ℂ) (B:ℝ) (h:AnalyticOnNhd ℂ g (ball 0 1))
    (v:∀ r ∈ Ioo (0:ℝ) 1,meanSq g r ≤ B) :
    (∫ t in (0:ℝ)..1,‖g t‖^2) + (4/3)*‖g 0‖^2 ≤ π*B ∧
    4*‖g 0‖^2 ≤ π*B + (∫ t in (0:ℝ)..1,‖g t‖^2) :=
  ⟨sharpMinus h v,sharpPlus h v⟩
end Tang.Hilbert
end
section
open Set MeasureTheory MeasureTheory.Measure Polynomial ENNReal Metric Filter Topology Erdos1044
open scoped Real
section
namespace Tang
open Mellin
namespace Hardy
variable {n:ℕ} {g:ℂ → ℂ}
lemma angularCharges (h:Hardy g) (hi:8 ≤ n) :
    (3+sigma n)*(g 0).im^2 ≤ angular n g ∧
    (1+sigma n)*lineSq (oddPart g) + 4/3 * (g 0).im^2 ≤ angular n g:=by
  have Z:‖oddPart g 0‖^2 = (g 0).im^2:=by
    have e:=oddRay g 0
    rw [Complex.ofReal_zero] at e
    rw [e,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  have S:=Hilbert.sharp _ _ h.odd.analytic h.odd.budget
  change lineSq (oddPart g) + 4/3 * ‖oddPart g 0‖^2 ≤ π * mass (oddPart g) ∧
    4*‖oddPart g 0‖^2 ≤ π*mass (oddPart g) + lineSq (oddPart g) at S
  rw [Z] at S
  have a:3 * (g 0).im^2 ≤ π*mass (oddPart g) :=
    (mul_le_mul_of_nonneg_left (Z.symm.trans_le h.odd.evalZero) (by norm_num:(0:ℝ) ≤ 3)).trans
      (mul_le_mul_of_nonneg_right Real.pi_gt_three.le h.odd.nonneg)
  have sp:0 < sigma n:=sig hi
  have sl:sigma n ≤ 1:=Real.sin_le_one _
  unfold angular
  exact ⟨by linarith [mul_le_mul_of_nonneg_left a (sub_nonneg.mpr sl),
    mul_le_mul_of_nonneg_left S.2 sp.le],by linarith [S.1]⟩
lemma radialSq (h:Hardy g):lineSq g = lineSq (evenPart g) + lineSq (oddPart g):=by
  unfold lineSq
  rw [← intervalIntegral.integral_add h.even.radial h.odd.radial]
  apply intervalIntegral.integral_congr
  intro t _
  dsimp only
  rw [evenRay,oddRay,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
    sq_abs,sq_abs,Complex.sq_norm,Complex.normSq_apply,sq,sq]
end Hardy
namespace Spin
variable {n:ℕ} {p:ℂ[X]} {F g:ℂ → ℂ} (S:Spin n p F g)
include S
lemma rayCost:lineSq g = n + 2*lineSq (oddPart g):=by
  rw [S.hardy.radialSq]
  linarith [S.ends]
lemma arcCost:lineSq g ≤ n + 2 * (angular n g - 4/3 * (g 0).im^2) / (1 + sigma n):=by
  have sp:0 < sigma n:=sig S.high
  rw [S.rayCost,add_le_add_iff_left,le_div_iff₀ (by positivity)]
  linarith [(S.hardy.angularCharges S.high).2]
end Spin
end Tang
end
section
namespace Tang
open InnerProductSpace
open scoped RealInnerProductSpace
namespace Logistic
open Mellin
variable {θ s t u:ℝ}
lemma transfer {a b:ℝ} (hab:2*a=1-b) (ap:0 < a) (z:ArcSpace) :
    ∃ y:Space b,‖y‖ ≤ ‖z‖ ∧ ∀ t ∈ Ico (0:ℝ) 1,
      √2 * ⟪y,I b t⟫_ℝ = ⟪z,vec (angularKernel a t)⟫_ℝ:=by
  let T:=Ico (0:ℝ) 1
  let A (t:T):=√2 • I b t
  let B (t:T):=vec (angularKernel a t)
  have e (t u:T):⟪A t,A u⟫_ℝ = ⟪B t,B u⟫_ℝ:=by
    unfold A B
    rw [real_inner_smul_left,real_inner_smul_right,← mul_assoc,Real.mul_self_sqrt
      (by norm_num:(0:ℝ)≤2),Ipair (by linarith:b < 1) t.2 u.2,moment hab ap t.2 u.2]
  obtain ⟨y,h,d⟩:=gramTransport A B e z
  refine ⟨y,h,fun t ht => ?_⟩
  rw [← real_inner_smul_right]
  exact d ⟨t,ht⟩
end Logistic
open Logistic
namespace Spin
variable {n:ℕ} {p:ℂ[X]} {F g:ℂ → ℂ} (S:Spin n p F g)
include S
lemma control:∃ y:Space (n:ℝ)⁻¹,‖y‖ ^ 2 + angular n g < kappa n g ∧
    ∀ t ∈ Ico (0:ℝ) 1,(1-t)^exponent n * (g t).re =
       (g 0).re + √2 / π * ⟪y,I (n:ℝ)⁻¹ t⟫_ℝ:=by
  obtain ⟨z,hz,j⟩:=S.hardy.even.vector S.high
  obtain ⟨y,hy,d⟩:=transfer (a:=exponent n) (b:=(n:ℝ)⁻¹)
    (by unfold exponent;ring) (Mellin.expo S.high).1 z
  refine ⟨y,?_,fun t ht => ?_⟩
  · exact lt_of_le_of_lt (add_le_add_left ((pow_le_pow_left₀ (norm_nonneg _) hy 2).trans hz) _)
      S.loss
  have v:=(d t ht).trans (j t ht)
  have e:=Hardy.evenRay g 0
  rw [Complex.ofReal_zero] at e
  rw [Hardy.evenRay,e,Complex.ofReal_re,Complex.ofReal_re] at v
  field_simp
  linarith
end Spin
end Tang
end
section
namespace Tang
namespace Path
open Mellin
variable {n:ℕ} {p:ℂ[X]} {F g:ℂ → ℂ} {v:ℝ}
noncomputable def t (v:ℝ):=1 - Real.exp (-v)
noncomputable def slow (n:ℕ) (v:ℝ):=Real.exp (-v / n)
noncomputable def drift (n:ℕ) (g:ℂ → ℂ) (v:ℝ) :=
  ((1-t v) ^ exponent n:ℝ) * g (t v)
noncomputable def x (n:ℕ) (g:ℂ → ℂ) (v:ℝ):=(drift n g v).re
noncomputable def y (n:ℕ) (g:ℂ → ℂ) (v:ℝ):=(drift n g v).im
noncomputable def z (p:ℂ[X]) (F:ℂ → ℂ) (v:ℝ):=phi p F (t v)
noncomputable def W (n:ℕ) (v:ℝ) :=
  sigma n * (rayWeight (exponent n) (t v)-1) * slow n v
lemma tPos (h:0 < v):0 < t v:=by
  rw [t,sub_pos,Real.exp_lt_one_iff]
  exact neg_lt_zero.mpr h
lemma tLt (v:ℝ):t v < 1:=sub_lt_self _ (Real.exp_pos _)
lemma tMem (h:0 ≤ v):t v ∈ Ico (0:ℝ) 1 :=
  ⟨sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr h)),tLt _⟩
lemma tDisk (h:0 ≤ v):(t v:ℂ) ∈ ball (0:ℂ) 1:=by
  rw [mem_ball_zero_iff,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (tMem h).1]
  exact tLt _
lemma td (v:ℝ):HasDerivAt t (Real.exp (-v)) v:=by
  have c:=((hasDerivAt_id' v).neg.exp).const_sub 1
  simp only [mul_neg,mul_one,neg_neg] at c
  exact c
lemma tRange:t '' Ioi (0:ℝ) = Ioo (0:ℝ) 1:=by
  apply Subset.antisymm
  · rintro _ ⟨v,h,rfl⟩
    exact ⟨tPos h,tLt _⟩
  intro u h
  have p:=sub_pos.mpr h.2
  exact ⟨-Real.log (1-u),neg_pos.mpr (Real.log_neg p (sub_lt_self _ h.1)),by
    rw [t,neg_neg,Real.exp_log p,show 1-(1-u) = u by ring]⟩
lemma tinj:InjOn t (Ioi (0:ℝ)):=by
  intro a _ b _ h
  exact neg_injective (Real.exp_injective (sub_right_injective h))
lemma rayChange (f:ℝ → ℝ) :
    (∫ u in (0:ℝ)..1,f u) = ∫ v in Ioi (0:ℝ),Real.exp (-v) * f (t v):=by
  rw [intervalIntegral.integral_of_le zero_le_one,integral_Ioc_eq_integral_Ioo,
    ← tRange,integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
      (f':=fun v => Real.exp (-v)) (fun v _ => (td v).hasDerivWithinAt) tinj]
  simp_rw [abs_of_pos (Real.exp_pos _),smul_eq_mul]
lemma rayChangeInt {f:ℝ → ℝ} (u:IntervalIntegrable f volume 0 1) :
    IntegrableOn (fun v => Real.exp (-v) * f (t v)) (Ioi (0:ℝ)):=by
  have r:IntegrableOn f (Ioo (0:ℝ) 1):=u.1.mono_set Ioo_subset_Ioc_self
  rw [← tRange,integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi
    (f':=fun v => Real.exp (-v)) (fun v _ => (td v).hasDerivWithinAt) tinj] at r
  simpa only [abs_of_pos (Real.exp_pos _),smul_eq_mul] using r
lemma scales (n:ℕ) (v:ℝ) :
    slow n v * ((1-t v)^exponent n)^2 = Real.exp (-v):=by
  rw [slow,t,show 1-(1-Real.exp (-v)) = Real.exp (-v) by ring,Real.rpow_def_of_pos (Real.exp_pos _),Real.log_exp,sq,
    ← Real.exp_add,← Real.exp_add]
  congr 1
  unfold exponent
  ring
lemma slowPos (n:ℕ) (v:ℝ):0 < slow n v:=Real.exp_pos _
lemma Wpos (hi:8 ≤ n) (h:0 < v):0 ≤ W n v:=by
  have r:1 ≤ rayWeight (exponent n) (t v) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos (tPos h) (tLt _).le (by linarith [(expo hi).2])
  exact mul_nonneg (mul_nonneg (sig hi).le (sub_nonneg.mpr r)) (slowPos _ _).le
end Path
end Tang
end
section
namespace Tang
namespace Path
open Mellin
variable {n:ℕ} {p:ℂ[X]} {F g:ℂ → ℂ} {v:ℝ}
def Carries (n:ℕ) (g:ℂ → ℂ) (f:ℝ → ℝ):Prop :=
  ∀ v:ℝ,drift n g v = f v
lemma xx (n:ℕ) (g:ℂ → ℂ):Carries n (evenPart g) (x n g):=by
  intro v
  rw [drift,Hardy.evenRay,x,drift,Complex.re_ofReal_mul,Complex.ofReal_mul]
lemma yy (n:ℕ) (g:ℂ → ℂ):Carries n (oddPart g) (y n g):=by
  intro v
  rw [drift,Hardy.oddRay,y,drift,Complex.im_ofReal_mul,Complex.ofReal_mul]
lemma base (n:ℕ):Carries n (seed n) (fun _ => 1):=by
  intro v
  have nz:1-(t v:ℂ) ≠ 0:=by
    rw [← Complex.ofReal_one,← Complex.ofReal_sub]
    exact Complex.ofReal_ne_zero.mpr (sub_pos.mpr (tLt v)).ne'
  rw [drift,seed,Complex.ofReal_cpow (sub_nonneg.mpr (tLt v).le),
    Complex.ofReal_sub,Complex.ofReal_one,← Complex.cpow_add _ _ nz,add_neg_cancel,
    Complex.cpow_zero]
lemma dev (n:ℕ) (g:ℂ → ℂ) :
    Carries n (deviation n g) (fun v => x n g v - (g 0).re):=by
  intro v
  rw [Complex.ofReal_sub,← xx n g v,← mul_one ((g 0).re:ℂ),
    ← Complex.ofReal_one,← base n v]
  unfold drift deviation Hardy.remove
  ring
variable {f:ℝ → ℝ} (C:Carries n g f)
include C
lemma Carries.square (v:ℝ):slow n v * f v^2 =
    Real.exp (-v) * (g (t v) ^ 2).re:=by
  have h:=congrArg (fun z:ℂ => (z^2).re) (C v)
  simp only [drift,mul_pow,← Complex.ofReal_pow,Complex.re_ofReal_mul,Complex.ofReal_re] at h
  rw [← h,← mul_assoc,scales]
lemma Carries.norm (v:ℝ):slow n v * f v^2 =
    Real.exp (-v) * ‖g (t v)‖^2:=by
  have h:=congrArg (fun z:ℂ => ‖z‖^2) (C v)
  simp only [drift,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs] at h
  rw [← h,← mul_assoc,scales]
lemma Carries.integral:(∫ v in Ioi (0:ℝ),slow n v * f v^2) = lineSq g:=by
  rw [lineSq,rayChange]
  simp_rw [C.norm]
lemma Carries.integrable (hg:Hardy g) :
    IntegrableOn (fun v => slow n v * f v^2) (Ioi 0):=by
  simp_rw [C.norm]
  exact rayChangeInt hg.radial
lemma Carries.weightedSq (v:ℝ):W n v * f v^2 =
    sigma n * (Real.exp (-v) * (rayWeight (exponent n) (t v) * (g (t v)^2).re) -
    Real.exp (-v) * ‖g (t v)‖^2):=by
  rw [W,mul_assoc,← C.norm,← mul_assoc (Real.exp _),mul_right_comm (Real.exp _),
    ← C.square]
  ring
lemma Carries.charge (hi:8 ≤ n) (hg:Hardy g) :
    IntegrableOn (fun v => W n v * f v^2) (Ioi 0) ∧
    (∫ v in Ioi (0:ℝ),W n v * f v^2) =
      sigma n * (fullForm (exponent n) g - lineSq g):=by
  have h:=rayChangeInt (formInt hg.analytic (expo hi).1 hg.radial)
  have i:=rayChangeInt hg.radial
  simp_rw [C.weightedSq]
  refine ⟨(h.sub i).const_mul _,?_⟩
  rw [integral_const_mul,integral_sub h i,fullForm,lineSq,rayChange,rayChange]
omit C in
lemma seedNorm (hi:8 ≤ n):lineSq (seed n) = n:=by
  rw [← seedEndpoint hi,rayChange,← (base n).integral]
  simp_rw [(base n).square]
omit C in
lemma baseCharge (hi:8 ≤ n):IntegrableOn (W n) (Ioi 0) ∧
    (∫ v in Ioi (0:ℝ),W n v) = constantC n:=by
  simpa only [one_pow,mul_one,seedNorm hi,constantC] using
    (base n).charge hi (Hardy.model hi)
end Path
end Tang
end
section
namespace Tang
open Tang.Path Mellin
namespace Spin
variable {n:ℕ} {p:ℂ[X]} {F g:ℂ → ℂ} (S:Spin n p F g)
include S
lemma xPath:IntegrableOn (fun v => slow n v * x n g v ^ 2) (Ioi 0) ∧
    (∫ v in Ioi (0:ℝ),slow n v * x n g v ^ 2) = lineSq (evenPart g) :=
  ⟨(xx n g).integrable S.hardy.even,(xx n g).integral⟩
lemma yPath:IntegrableOn (fun v => slow n v * y n g v ^ 2) (Ioi 0) ∧
    (∫ v in Ioi (0:ℝ),slow n v * y n g v ^ 2) = lineSq (oddPart g) :=
  ⟨(yy n g).integrable S.hardy.odd,(yy n g).integral⟩
lemma weightedPath:IntegrableOn (fun v => W n v * x n g v ^ 2) (Ioi 0) ∧
    (∫ v in Ioi (0:ℝ),W n v * x n g v ^ 2) = constantC n - kappa n g:=by
  have c:=(xx n g).charge S.high S.hardy.even
  exact ⟨c.1,c.2.trans (by unfold kappa; ring)⟩
lemma chargeIdentity:IntegrableOn (fun v => W n v * (1-x n g v ^ 2)) (Ioi 0) ∧
    (∫ v in Ioi (0:ℝ),W n v * (1-x n g v ^ 2)) = kappa n g:=by
  have c:=baseCharge S.high
  simp_rw [mul_sub,mul_one]
  refine ⟨c.1.sub S.weightedPath.1,?_⟩
  rw [integral_sub c.1 S.weightedPath.1,c.2,S.weightedPath.2]
  ring
lemma weightedError :
    IntegrableOn (fun v => W n v * (x n g v - (g 0).re) ^ 2) (Ioi 0) ∧
    2 * (∫ v in Ioi (0:ℝ),W n v * (x n g v - (g 0).re)^2) + angular n g < kappa n g:=by
  have m:=(dev n g).charge S.high S.deviationHardy
  refine ⟨m.1,?_⟩
  rw [m.2,← mul_assoc]
  exact S.secondControl
lemma slowError :
    IntegrableOn (fun v => slow n v * (x n g v - (g 0).re) ^ 2) (Ioi 0) ∧
    (1-sigma n) * (∫ v in Ioi (0:ℝ),slow n v * (x n g v - (g 0).re)^2) +
      angular n g < kappa n g:=by
  refine ⟨(dev n g).integrable S.deviationHardy,?_⟩
  rw [(dev n g).integral]
  exact S.firstControl
lemma pathD {v:ℝ} (hv:0 ≤ v) :
    HasDerivAt (fun v => -(n:ℂ) * z p F v) ((slow n v:ℂ) * drift n g v^2) v:=by
  have d:=(((S.toInverse.normalizedAnalytic _ (tDisk hv)).differentiableAt.hasDerivAt.comp_ofReal
    ).const_mul (-(n:ℂ))).scomp v (td v)
  rw [Complex.real_smul,← S.rootD _ (tDisk hv)] at d
  rw [drift,mul_pow,← mul_assoc,← Complex.ofReal_pow,← Complex.ofReal_mul,scales]
  exact d
lemma pathZero:z p F 0 = 1:=by simpa [z,t] using S.toInverse.zero
lemma pathLimit:Tendsto (z p F) atTop (𝓝 0):=by
  have l:Tendsto t atTop (𝓝 1):=by
    unfold t
    simpa using (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).const_sub 1
  have u:Tendsto (fun v => (t v:ℂ)) atTop (𝓝[closedBall (0:ℂ) 1] 1):=by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa [Function.comp_def] using (Complex.continuous_ofReal.continuousAt.tendsto.comp l)
    filter_upwards [eventually_ge_atTop (0:ℝ)] with v hv using ball_subset_closedBall (tDisk hv)
  have c:=(S.toInverse.normalizedCont _ (show (1:ℂ) ∈ closedBall (0:ℂ) 1 by simp)).tendsto.comp u
  rw [S.toInverse.one] at c
  exact c
end Spin
end Tang
end
section
namespace Tang
namespace Path
open Mellin
variable {n:ℕ} {p:ℂ[X]} {F g:ℂ → ℂ} {v:ℝ}
noncomputable def pay (n:ℕ) (f:ℝ → ℝ) (a b:ℝ) :=
  ∫ v in a..b,slow n v * f v ^ 2
lemma payNN {a b:ℝ} (h:a ≤ b) (n:ℕ) (f:ℝ → ℝ):0 ≤ pay n f a b :=
  intervalIntegral.integral_nonneg h fun _ _ => mul_nonneg (slowPos _ _).le (sq_nonneg _)
lemma tc:Continuous t:=continuous_iff_continuousAt.mpr fun v => (td v).continuousAt
lemma driftC (h:Hardy g) (n:ℕ):ContinuousOn (drift n g) (Ici 0):=by
  have r:Continuous (fun v => (1-t v)^exponent n) :=
    (continuous_const.sub tc).rpow_const (fun v => .inl (sub_pos.mpr (tLt _)).ne')
  have c:ContinuousOn (fun v => g (t v)) (Ici 0) :=
    h.analytic.continuousOn.comp (Complex.continuous_ofReal.comp tc).continuousOn
      (fun _ hv => tDisk hv)
  exact (Complex.continuous_ofReal.comp r).continuousOn.mul c
lemma speed (n:ℕ) (g:ℂ → ℂ) (v:ℝ) :
    ‖(slow n v:ℂ) * drift n g v ^ 2‖ =
      slow n v * x n g v ^ 2 + slow n v * y n g v ^ 2:=by
  rw [norm_mul,norm_pow,Complex.sq_norm,Complex.normSq_apply,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos (slowPos _ _),x,y]
  ring
lemma signedSpeed (n:ℕ) (g:ℂ → ℂ) (v:ℝ) :
    ((slow n v:ℂ) * drift n g v ^ 2).re =
      slow n v * x n g v ^ 2 - slow n v * y n g v ^ 2:=by
  rw [Complex.re_ofReal_mul,sq,Complex.mul_re,x,y]
  ring
lemma payInt {a b:ℝ} (h:0 ≤ a) (l:a ≤ b) {f:ℝ → ℝ}
    (c:ContinuousOn f (Ici 0)) (n:ℕ) :
    IntervalIntegrable (fun v => slow n v * f v ^ 2) volume a b :=
  ((show Continuous (slow n) by unfold slow; fun_prop).continuousOn.mul
    ((c.mono (show Icc a b ⊆ Ici 0 from fun _ e => h.trans e.1)).pow 2)).intervalIntegrable_of_Icc l
end Path
open Tang.Path Mellin
namespace Spin
variable {n:ℕ} {p:ℂ[X]} {F g:ℂ → ℂ} (S:Spin n p F g)
include S
lemma pathEq {v:ℝ} (h:0 ≤ v):Q p F (z p F v) = t v :=
  S.toInverse.normalizedEq (ball_subset_closedBall (tDisk h))
lemma pathNe {v:ℝ} (h:0 ≤ v):z p F v ≠ 0:=by
  intro e
  have j:=S.pathEq h
  rw [e,Q,mul_zero,div_self S.toInverse.atZero] at j
  exact (tLt v).ne (Complex.ofReal_injective (j.symm.trans Complex.ofReal_one.symm))
lemma pathC:ContinuousOn (z p F) (Ici 0) :=
  S.toInverse.normalizedAnalytic.continuousOn.comp (Complex.continuous_ofReal.comp tc).continuousOn
    (fun _ hv => tDisk hv)
lemma arcSegment {a b:ℝ} (h:0 ≤ a) (l:a ≤ b) :
    (n:ℝ) * ‖z p F a - z p F b‖ ≤ pay n (x n g) a b + pay n (y n g) a b ∧
    (n:ℝ) * ((z p F a).re - (z p F b).re) =
      pay n (x n g) a b - pay n (y n g) a b:=by
  let f (v:ℝ):=(slow n v:ℂ) * drift n g v ^ 2
  have d:=driftC S.hardy n
  have c:ContinuousOn f (Icc a b) :=
    (Complex.continuous_ofReal.comp (show Continuous (slow n) by unfold slow;fun_prop)).continuousOn.mul
      ((d.mono (fun x (e : x ∈ Icc a b) => h.trans e.1)).pow 2)
  have q:IntervalIntegrable f volume a b:=c.intervalIntegrable_of_Icc l
  have L:(∫ v in a..b,f v) = n * (z p F a - z p F b):=by
    have k:=intervalIntegral.integral_eq_sub_of_hasDerivAt (f:=fun v => -(n:ℂ)*z p F v)
      (fun v hv => S.pathD (h.trans (show a ≤ v from (uIcc_of_le l ▸ hv:v ∈ Icc a b).1))) q
    rw [k]
    ring
  have ix:=payInt h l (Complex.continuous_re.comp_continuousOn d) n
  have iy:=payInt h l (Complex.continuous_im.comp_continuousOn d) n
  change IntervalIntegrable (fun v => slow n v * x n g v ^ 2) volume a b at ix
  change IntervalIntegrable (fun v => slow n v * y n g v ^ 2) volume a b at iy
  constructor
  · have k:=intervalIntegral.norm_integral_le_integral_norm (μ:=volume) (f:=f) l
    rw [L,norm_mul,Complex.norm_natCast] at k
    simp only [f,speed] at k
    rw [intervalIntegral.integral_add ix iy] at k
    exact k
  have m:(∫ v in a..b,(f v).re) = (∫ v in a..b,f v).re :=
    Complex.reCLM.intervalIntegral_comp_comm q
  rw [L,Complex.mul_re,Complex.natCast_re,Complex.natCast_im,zero_mul,sub_zero,Complex.sub_re] at m
  simp only [f,signedSpeed] at m
  rw [intervalIntegral.integral_sub ix iy] at m
  exact m.symm
end Spin
end Tang
end
section
namespace Tang
open Tang.Path Mellin
namespace Spin
variable {n:ℕ} {p:ℂ[X]} {F g:ℂ → ℂ} (S:Spin n p F g)
include S
lemma segmentCost {a b:ℝ} (h:0 ≤ a) (l:a ≤ b) :
    n * (‖z p F a-z p F b‖ - ((z p F a).re-(z p F b).re)) ≤
      2 * pay n (y n g) a b:=by
  obtain ⟨m,u⟩:=S.arcSegment h l
  linarith
lemma payYAdd {a b:ℝ} (h:0 ≤ a) (l:a ≤ b) :
    pay n (y n g) 0 a + pay n (y n g) a b = pay n (y n g) 0 b:=by
  have r:ContinuousOn (y n g) (Ici 0) :=
    Complex.continuous_im.comp_continuousOn (driftC S.hardy _)
  exact intervalIntegral.integral_add_adjacent_intervals (payInt le_rfl h r _) (payInt h l r _)
lemma endCost {a:ℝ} (h:0 ≤ a) :
    n * (‖z p F a‖ - (z p F a).re) ≤ 2 * (lineSq (oddPart g) - pay n (y n g) 0 a):=by
  have D:=((S.pathLimit.const_sub (z p F a)).norm.sub
    ((Complex.continuous_re.continuousAt.tendsto.comp S.pathLimit).const_sub (z p F a).re)).const_mul (n:ℝ)
  have E:=(((intervalIntegral_tendsto_integral_Ioi _ S.yPath.1 tendsto_id).sub_const
    (pay n (y n g) 0 a)).const_mul 2)
  rw [sub_zero,Complex.zero_re,sub_zero] at D
  rw [S.yPath.2] at E
  apply le_of_tendsto_of_tendsto D E
  filter_upwards [eventually_ge_atTop a] with b l
  change n * (‖z p F a-z p F b‖ - ((z p F a).re-(z p F b).re)) ≤
    2 * (pay n (y n g) 0 b - pay n (y n g) 0 a)
  rw [← S.payYAdd h l,add_sub_cancel_left]
  exact S.segmentCost h l
lemma chordCost {a b:ℝ} (h:0 ≤ a) (l:a ≤ b) :
    n * ‖z p F a-z p F b‖ ≤ n * (‖z p F a‖-‖z p F b‖) + 2*lineSq (oddPart g):=by
  have v:=S.segmentCost le_rfl h
  rw [S.pathZero,Complex.one_re] at v
  have m:=mul_le_mul_of_nonneg_left (norm_sub_norm_le (1:ℂ) (z p F a)) (Nat.cast_nonneg (α:=ℝ) n)
  rw [norm_one] at m
  linarith [S.segmentCost h l,S.endCost (h.trans l),S.payYAdd h l]
lemma ellipse {a:ℝ} (h:0 ≤ a) :
    n * (‖1-z p F a‖ + ‖z p F a‖) ≤ n + 2*lineSq (oddPart g):=by
  have u:=S.chordCost le_rfl h
  rw [S.pathZero,norm_one] at u
  linarith
lemma location {a:ℝ} (h:0 ≤ a) :
    n * (1 - (z p F a).re) = pay n (x n g) 0 a - pay n (y n g) 0 a:=by
  have q:=(S.arcSegment le_rfl h).2
  rw [S.pathZero,Complex.one_re] at q
  exact q
end Spin
end Tang
end
end
section
open Set MeasureTheory MeasureTheory.Measure Metric Filter Topology
open scoped Real
namespace Tang.Constants
open Tang.Mellin
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/dbc6c4431ddcc951dab2512ae0f1a1ac8feb10f1/reductions/Transcendental.transcendental_gamma_one_div.R1.lean#L728-L756 (via LTS Wiki)
theorem beta_integral_real (a b:ℝ) (ha:0 < a) (hb:0 < b) :
    ∫ t in (0:ℝ)..1,t ^ (a - 1) * (1 - t) ^ (b - 1) =
      Real.Gamma a * Real.Gamma b / Real.Gamma (a + b):=by
  have hc:=Complex.Gamma_mul_Gamma_eq_betaIntegral (s:=(a:ℂ)) (t:=(b:ℂ))
    (by simpa using ha) (by simpa using hb)
  have hB:Complex.betaIntegral (a:ℂ) (b:ℂ) =
      ((∫ t in (0:ℝ)..1,t ^ (a - 1) * (1 - t) ^ (b - 1):ℝ):ℂ):=by
    unfold Complex.betaIntegral
    rw [← intervalIntegral.integral_ofReal]
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le zero_le_one] at ht
    obtain ⟨h0,h1⟩:=ht
    have e1:(t:ℂ) ^ ((a:ℂ) - 1) = ((t ^ (a - 1):ℝ):ℂ):=by
      rw [Complex.ofReal_cpow h0,Complex.ofReal_sub,Complex.ofReal_one]
    have e2:(1 - (t:ℂ)) ^ ((b:ℂ) - 1) = (((1 - t) ^ (b - 1):ℝ):ℂ):=by
      rw [Complex.ofReal_cpow (sub_nonneg.mpr h1),Complex.ofReal_sub,Complex.ofReal_sub,
        Complex.ofReal_one]
    simp only
    rw [e1,e2,Complex.ofReal_mul]
  have hsum:(a:ℂ) + (b:ℂ) = ((a + b:ℝ):ℂ):=by push_cast; ring
  rw [hB,hsum,Complex.Gamma_ofReal,Complex.Gamma_ofReal,Complex.Gamma_ofReal] at hc
  have hpos:Real.Gamma (a + b) ≠ 0:=(Real.Gamma_pos_of_pos (by linarith)).ne'
  rw [eq_div_iff hpos]
  have key:((∫ t in (0:ℝ)..1,t ^ (a - 1) * (1 - t) ^ (b - 1):ℝ):ℂ) *
      ((Real.Gamma (a + b):ℝ):ℂ) = ((Real.Gamma a * Real.Gamma b:ℝ):ℂ):=by
    push_cast
    linear_combination -hc
  exact_mod_cast key
noncomputable def halfLength (h:ℝ) :=
  (2:ℝ)^(2*h)*Real.Gamma (1+h/2)^2/Real.Gamma (1+h)
lemma duplicate (h a:ℝ) (hh:0 < h) (e:2*a+h=1) :
    (2:ℝ)^h * Real.Gamma (1+h/2) * Real.Gamma (1-a) = Real.Gamma (1+h)*√π:=by
  have d:=Real.Gamma_mul_Gamma_add_half (h/2)
  rw [show 2*(h/2)=h by ring,show h/2+1/2=1-a by linarith,Real.rpow_sub (by norm_num :
    (0:ℝ) < 2),Real.rpow_one] at d
  rw [add_comm 1,Real.Gamma_add_one (by positivity:h/2 ≠ 0),add_comm 1,
    Real.Gamma_add_one hh.ne',mul_assoc _ (_ * _),mul_assoc (h/2),d]
  have hp:0 < (2:ℝ)^h:=by positivity
  field_simp
lemma beta_scaled {a h:ℝ} (ha:0 < a) (hh:0 < h) (e:2*a+h=1) :
    h * Real.sin (a*π) * (Real.Gamma a * Real.Gamma h / Real.Gamma (a+h)) =
    halfLength h:=by
  have hg:=Real.Gamma_pos_of_pos (show 0 < 1-a by linarith)
  have hh':=Real.Gamma_pos_of_pos hh
  have h₁:=Real.Gamma_pos_of_pos (show 0 < 1+h by linarith)
  have hs:0 < Real.sin (a*π) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity)
      (mul_lt_of_lt_one_left Real.pi_pos (by linarith))
  have r:=Real.Gamma_mul_Gamma_one_sub a
  rw [mul_comm π a,eq_div_iff hs.ne'] at r
  calc
    _ = Real.Gamma (1+h)*π/Real.Gamma (1-a)^2:=by
      rw [show a+h=1-a by linarith,add_comm 1 h,Real.Gamma_add_one hh.ne']
      field_simp
      linear_combination r
    _ = halfLength h:=by
      rw [halfLength,show (2:ℝ)^(2*h) = ((2:ℝ)^h)^2 by
        rw [←Real.rpow_mul_natCast (by norm_num:(0:ℝ) ≤ 2)];push_cast;ring_nf]
      have d:=congrArg (fun t:ℝ => t^2) (duplicate h a hh e)
      simp only [mul_pow,Real.sq_sqrt Real.pi_pos.le] at d
      field_simp
      rw [show (2+h)/2=1+h/2 by ring]
      linarith
lemma seed_square {n:ℕ} {x:ℝ} (hx:x ∈ Ioo (0:ℝ) 1) :
    (seed n x^2).re = (1-x)^((n:ℝ)⁻¹-1):=by
  have nz:1-(x:ℂ) ≠ 0:=by
    rw [←Complex.ofReal_one,←Complex.ofReal_sub]
    exact Complex.ofReal_ne_zero.mpr (sub_pos.mpr hx.2).ne'
  rw [seed,sq,←Complex.cpow_add _ _ nz,
    show -(exponent n:ℂ)+ -(exponent n:ℂ) = (((n:ℝ)⁻¹-1:ℝ):ℂ) by
      unfold exponent;push_cast;ring,←Complex.ofReal_one,←Complex.ofReal_sub,
    ←Complex.ofReal_cpow (sub_pos.mpr hx.2).le,Complex.ofReal_re]
lemma seed_form {n:ℕ} (hn:8 ≤ n) :
    fullForm (exponent n) (seed n) =
    Real.Gamma (exponent n) * Real.Gamma ((n:ℝ)⁻¹) / Real.Gamma (exponent n+(n:ℝ)⁻¹):=by
  have p:0 < (n:ℝ):=by exact_mod_cast (by omega:0 < n)
  rw [fullForm,←beta_integral_real _ _ (expo hn).1 (inv_pos.mpr p),
    intervalIntegral.integral_of_le zero_le_one,intervalIntegral.integral_of_le zero_le_one,
    integral_Ioc_eq_integral_Ioo,integral_Ioc_eq_integral_Ioo]
  refine setIntegral_congr_fun measurableSet_Ioo fun x hx => ?_
  rw [seed_square hx,rayWeight]
lemma sigma_cos (n:ℕ):sigma n = Real.cos (π*(n:ℝ)⁻¹/2):=by
  rw [sigma,exponent,←Real.sin_pi_div_two_sub]
  congr 1
  ring
lemma constant_eq {n:ℕ} (hn:8 ≤ n) :
    constantC n = (halfLength ((n:ℝ)⁻¹) - sigma n)/(n:ℝ)⁻¹:=by
  have p:0 < (n:ℝ):=by exact_mod_cast (by omega:0 < n)
  have e:=beta_scaled (expo hn).1 (inv_pos.mpr p) (by unfold exponent;ring)
  rw [constantC,seed_form hn,←e,sigma]
  field_simp
end Tang.Constants
namespace Tang.Constants
open Tang.Mellin
open Real.BohrMollerup
noncomputable def dip (t:ℝ):=2*Real.log (1+t/2)-Real.log (1+t)
noncomputable def loss (h:ℝ):=Real.log (Real.Gamma (1+h))-2*Real.log (Real.Gamma (1+h/2))
lemma dip_log {t:ℝ} (ht:0 ≤ t) :
    dip t = Real.log ((1+t/2)^2/(1+t)):=by
  rw [Real.log_div (by positivity) (by positivity),Real.log_pow,Nat.cast_ofNat,dip]
lemma dip_window {t:ℝ} (ht:0 ≤ t) :
    t^2/(4*(1+t/2)^2) ≤ dip t ∧ dip t ≤ t^2/4:=by
  rw [dip_log ht]
  have p:0 < (1+t/2)^2/(1+t):=by positivity
  constructor
  · refine le_trans (le_of_eq ?_) (Real.one_sub_inv_le_log_of_pos p)
    rw [inv_div]
    field_simp
    ring
  · refine (Real.log_le_sub_one_of_pos p).trans ?_
    field_simp
    nlinarith [pow_nonneg ht 3]
lemma dip_nn {t:ℝ} (ht:0 ≤ t):0 ≤ dip t :=
  (show 0 ≤ t^2/(4*(1+t/2)^2) by positivity).trans (dip_window ht).1
lemma dip_term {h:ℝ} (hh:0 < h) (j:ℕ) :
    dip (h/(j+1)) =
    2*Real.log (1+h/2+j) - Real.log (1+h+j) - Real.log (1+j):=by
  have h₁:0 < (j:ℝ)+1:=by positivity
  rw [dip,show 1+h/(j+1)/2=(1+h/2+j)/(j+1) by field_simp;ring,
    show 1+h/(j+1)=(1+h+j)/(j+1) by field_simp;ring,
    Real.log_div (by positivity) h₁.ne',Real.log_div (by positivity) h₁.ne',add_comm (j:ℝ) 1]
  ring
lemma dip_partial {h:ℝ} (hh:0 < h) (N:ℕ) :
    (∑ j ∈ Finset.range (N+1),dip (h/(j+1))) =
    logGammaSeq (1+h) N + logGammaSeq 1 N - 2 * logGammaSeq (1+h/2) N:=by
  simp_rw [dip_term hh]
  rw [Finset.sum_sub_distrib,Finset.sum_sub_distrib,←Finset.mul_sum]
  unfold logGammaSeq
  ring
lemma dip_sum {h:ℝ} (hh:0 < h):HasSum (fun j:ℕ => dip (h/(j+1))) (loss h):=by
  apply (hasSum_iff_tendsto_nat_of_nonneg (fun j => dip_nn (by positivity)) _).mpr
  apply (tendsto_add_atTop_iff_nat 1).mp
  simp_rw [dip_partial hh]
  have a:=tendsto_log_gamma (show 0 < 1+h by positivity)
  have b:=tendsto_log_gamma (show 0 < 1+h/2 by positivity)
  have c:=tendsto_log_gamma (show (0:ℝ) < 1 by norm_num)
  simpa only [Real.Gamma_one,Real.log_one,add_zero,loss] using (a.add c).sub (b.const_mul 2)
lemma base_sum:HasSum (fun j:ℕ => 1/((j:ℝ)+1)^2) (π^2/6):=by
  have h:HasSum (fun j:ℕ => (1:ℝ)/((j+1:ℕ):ℝ)^2) (π^2/6):=by
    rw [hasSum_nat_add_iff (f:=fun j:ℕ => (1:ℝ)/(j:ℝ)^2) 1]
    simpa using hasSum_zeta_two
  simpa using h
lemma loss_window {h:ℝ} (hh:0 < h) :
    π^2*h^2/(24*(1+h/2)^2) ≤ loss h ∧ loss h ≤ π^2*h^2/24:=by
  have s:=dip_sum hh
  constructor
  · rw [show π^2*h^2/(24*(1+h/2)^2) = π^2/6 * (h^2/(4*(1+h/2)^2)) by field_simp;norm_num]
    refine hasSum_le ?_ (base_sum.mul_right _) s
    intro j
    have u:h/((j:ℝ)+1) ≤ h:=div_le_self hh.le (by simp)
    have hp:0 ≤ h/((j:ℝ)+1):=by positivity
    refine le_trans ?_ (dip_window hp).1
    rw [show 1/((j:ℝ)+1)^2*(h^2/(4*(1+h/2)^2)) =
      (h/(j+1))^2/(4*(1+h/2)^2) by field_simp]
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    gcongr
  · rw [show π^2*h^2/24 = π^2/6 * (h^2/4) by ring]
    refine hasSum_le ?_ s (base_sum.mul_right _)
    intro j
    refine (dip_window (show 0 ≤ h/((j:ℝ)+1) by positivity)).2.trans_eq ?_
    field_simp
lemma half_pos {h:ℝ} (hh:0 < h):0 < halfLength h:=by
  have g:=Real.Gamma_pos_of_pos (show 0 < 1+h by positivity)
  have t:=Real.Gamma_pos_of_pos (show 0 < 1+h/2 by positivity)
  unfold halfLength
  positivity
lemma half_log {h:ℝ} (hh:0 < h) :
    Real.log (halfLength h) = 2 * Real.log 2 * h - loss h:=by
  have g:=Real.Gamma_pos_of_pos (show 0 < 1+h by positivity)
  have t:=Real.Gamma_pos_of_pos (show 0 < 1+h/2 by positivity)
  rw [halfLength,Real.log_div (by positivity) g.ne',Real.log_mul (by positivity) (by positivity),
    Real.log_rpow (by positivity),Real.log_pow,Nat.cast_ofNat,loss]
  ring
end Tang.Constants
namespace Tang.Constants
open Tang.Mellin
lemma pi_square:9.869 ≤ π^2 ∧ π^2 ≤ 9.870:=by
  constructor <;> nlinarith [Real.pi_gt_d4,Real.pi_lt_d4,Real.pi_pos]
lemma dip_decimal {h:ℝ} (hh:0 < h) (hu:h ≤ 1/8) :
    0.364*h^2 ≤ loss h ∧ loss h ≤ 0.412*h^2:=by
  obtain ⟨a,b⟩:=loss_window hh
  constructor
  · refine le_trans ?_ a
    rw [le_div_iff₀ (by positivity)]
    calc
      _ = (0.364 * 24*(1+h/2)^2)*h^2:=by ring
      _ ≤ π^2*h^2:=by
        apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
        nlinarith [pi_square.1]
  · refine le_trans b ?_
    linarith [mul_le_mul_of_nonneg_right pi_square.2 (sq_nonneg h),sq_nonneg h]
lemma log_decimal:1.3862 ≤ 2*Real.log 2 ∧ 2*Real.log 2 ≤ 1.3863:=by
  constructor <;> linarith [Real.log_two_gt_d9,Real.log_two_lt_d9]
lemma cos_decimal {h:ℝ} (hh:0 < h) (hu:h ≤ 1/8) :
    1-1.234*h^2 ≤ Real.cos (π*h/2) ∧ Real.cos (π*h/2) ≤ 1-1.22*h^2:=by
  have p:=mul_le_mul_of_nonneg_right pi_square.1 (sq_nonneg h)
  have q:=mul_le_mul_of_nonneg_right pi_square.2 (sq_nonneg h)
  constructor
  · refine le_trans ?_ Real.one_sub_sq_div_two_le_cos
    linarith
  · refine le_trans (Pulse.cosUp (show 0 ≤ π*h/2 by positivity)) ?_
    have b:(π*h/2)^2 ≤ 0.04:=by nlinarith [sq_nonneg h]
    have m:=mul_le_mul_of_nonneg_right b (sq_nonneg (π*h/2))
    linarith [sq_nonneg h]
lemma exp_decimal {h x:ℝ} (hh:0 < h) (hu:h ≤ 1/8)
    (low:2*Real.log 2*h-0.412*h^2 ≤ x) (high:x ≤ 2*Real.log 2*h-0.364*h^2) :
    1 + 2*Real.log 2*h + 0.46*h^2 ≤ Real.exp x ∧
    Real.exp x ≤ 1+1.3863*h + (0.597+0.104*h)*h^2:=by
  have l:1.33*h ≤ x:=by
    nlinarith [mul_le_mul_of_nonneg_right log_decimal.1 hh.le]
  have r:x ≤ 1.3863*h-0.364*h^2:=by
    linarith [mul_le_mul_of_nonneg_right log_decimal.2 hh.le]
  have xp:0 ≤ x:=by linarith
  constructor
  · refine le_trans ?_ (Real.quadratic_le_exp_of_nonneg xp)
    nlinarith [sq_nonneg h]
  have sq:x^2 ≤ (1.3863*h-0.364*h^2)^2:=pow_le_pow_left₀ xp r _
  have sq':x^2 ≤ 1.922*h^2-0.98*h^3:=by
    have q:=mul_le_mul_of_nonneg_right hu (pow_nonneg hh.le 3)
    linarith [sq_nonneg h,pow_nonneg hh.le 3]
  have cu:x^3 ≤ (1.3863*h)^3 :=
    pow_le_pow_left₀ xp (by nlinarith [sq_nonneg h]) _
  have e:=Real.exp_bound' xp (show x ≤ 1 by nlinarith [sq_nonneg h])
    (by norm_num:0 < 3)
  norm_num [Finset.sum_range_succ,Nat.factorial] at e
  linarith [pow_nonneg hh.le 3]
lemma model_decimal {h:ℝ} (hh:0 < h) (hu:h ≤ 1/8) :
    2*Real.log 2*(1+h) ≤ (halfLength h - Real.cos (π*h/2))/h ∧
    (halfLength h - Real.cos (π*h/2))/h ≤ 1.3863+h*(1.831+0.104*h):=by
  obtain ⟨d₁,d₂⟩:=dip_decimal hh hu
  have p:=exp_decimal (x:=Real.log (halfLength h)) hh hu
    (by rw [half_log hh];linarith) (by rw [half_log hh];linarith)
  rw [Real.exp_log (half_pos hh)] at p
  obtain ⟨c₁,c₂⟩:=cos_decimal hh hu
  constructor
  · rw [le_div_iff₀ hh]
    linarith [p.1,mul_le_mul_of_nonneg_right log_decimal.2 (sq_nonneg h),sq_nonneg h]
  · rw [div_le_iff₀ hh]
    linarith [p.2]
lemma model_envelope {n:ℕ} (hn:8 ≤ n) :
    2*Real.log 2*(1+1/(n:ℝ)) ≤ constantC n ∧
    constantC n ≤ 1.3863 + (n:ℝ)⁻¹*(1.831+0.104*(n:ℝ)⁻¹):=by
  have pn:(8:ℝ) ≤ n:=by exact_mod_cast hn
  have p:0 < (n:ℝ):=by linarith
  rw [constant_eq hn,sigma_cos,one_div]
  exact model_decimal (inv_pos.mpr p) (by field_simp;linarith)
lemma model_lower {n:ℕ} (hn:8 ≤ n) :
    2*Real.log 2*(1+1/(n:ℝ)) ≤ constantC n:=(model_envelope hn).1
lemma model_upper {n:ℕ} (hn:8 ≤ n):constantC n < 1.62:=by
  have pn:(8:ℝ) ≤ n:=by exact_mod_cast hn
  have p:0 < (n:ℝ):=by linarith
  have q:(n:ℝ)⁻¹ ≤ 1/8:=by field_simp;linarith
  nlinarith [(model_envelope hn).2,inv_pos.mpr p]
lemma model_high {n:ℕ} (hn:100 ≤ n):constantC n < 1.405:=by
  have pn:(100:ℝ) ≤ n:=by exact_mod_cast hn
  have p:0 < (n:ℝ):=by linarith
  have q:(n:ℝ)⁻¹ ≤ 1/100:=by field_simp;linarith
  nlinarith [(model_envelope (by omega:8 ≤ n)).2,inv_pos.mpr p]
end Tang.Constants
end
section
open Set MeasureTheory MeasureTheory.Measure Polynomial ENNReal Metric Filter Topology Erdos1044
open scoped Real
section
namespace Tang
open Tang.Path Mellin
namespace Spin
variable {n:ℕ} {p:ℂ[X]} {F g:ℂ → ℂ} (S:Spin n p F g)
include S
lemma modelLo:1 < constantC n:=by
  have e:=Constants.model_lower S.high
  have p:0 ≤ (1:ℝ)/n:=by positivity
  nlinarith [Constants.log_decimal.1]
lemma offsetCost {c:ℝ} (cp:0 < c)
    (m:constantC n - kappa n g = c^2 * constantC n) :
    2 * constantC n * (c - (g 0).re)^2 + angular n g < kappa n g:=by
  let d:=(g 0).re
  let A:=c-d
  let B:=(d-c)*c*d
  have u:=S.weightedPath
  have w:=S.weightedError
  have b:=baseCharge S.high
  have E:=(u.1.const_mul A).add (b.1.const_mul B)
  have l:(∫ v in Ioi (0:ℝ),A*(W n v*x n g v^2) + B*W n v) ≤
      ∫ v in Ioi (0:ℝ),c*(W n v * (x n g v-d)^2):=by
    refine integral_mono_ae E (w.1.const_mul c) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
    have h:0 ≤ W n v * d * (x n g v-c)^2 :=
      mul_nonneg (mul_nonneg (Wpos S.high hv) S.initial) (sq_nonneg _)
    dsimp only [A,B]
    linarith
  rw [integral_add (u.1.const_mul A) (b.1.const_mul B),integral_const_mul,integral_const_mul,
    integral_const_mul,u.2,b.2,m] at l
  have r:constantC n * (c-d)^2 ≤ ∫ v in Ioi (0:ℝ),W n v * (x n g v-d)^2:=by
    apply le_of_mul_le_mul_left _ cp
    unfold A B at l
    linarith
  unfold d at r
  linarith [w.2]
lemma smallOffset (h:kappa n g ≤ 1/10^7) :
    |(g 0).re - 1| ≤ 0.71 * Real.sqrt (kappa n g):=by
  let k:=kappa n g
  let c:=√(1-k/constantC n)
  have kp:0 < k:=S.kPos
  have mp:1 < constantC n:=S.modelLo
  have m0:0 < constantC n:=by linarith
  have kl:k ≤ 1 / 10^7:=h
  have r:0 ≤ k/constantC n:=by positivity
  have q:k/constantC n ≤ k:=div_le_self kp.le mp.le
  have l:0 < 1-k/constantC n:=by linarith
  have cp:0 < c:=Real.sqrt_pos.mpr l
  have c2:c^2 = 1-k/constantC n:=Real.sq_sqrt l.le
  have gap:=S.offsetCost cp (by rw [c2]; unfold k;field_simp)
  have q0:=S.hardy.angularNN S.high
  have K:((g 0).re - c)^2 ≤ k/2:=by
    change _ < k at gap
    linarith [mul_le_mul_of_nonneg_right mp.le (sq_nonneg (c-(g 0).re))]
  have s:√k ≤ 0.001:=by nlinarith [Real.sq_sqrt kp.le]
  have x:|(g 0).re - c| ≤ 0.709 * √k:=by
    rw [← Real.sqrt_sq_eq_abs]
    apply Real.sqrt_le_iff.mpr
    exact ⟨by positivity,by nlinarith [Real.sq_sqrt kp.le]⟩
  have y:|c-1| ≤ 0.001 * √k:=by
    have j:c ≤ 1:=by nlinarith
    rw [abs_of_nonpos (by linarith:c-1 ≤ 0)]
    nlinarith [Real.sq_sqrt kp.le,mul_le_mul_of_nonneg_right s (Real.sqrt_nonneg k)]
  change _ ≤ 0.71 * √k
  linarith [abs_sub_le (g 0).re c 1]
lemma smallInitial (h:kappa n g ≤ 1/10^7):0.999 < (g 0).re:=by
  have l:=(abs_le.mp (S.smallOffset h)).1
  have s:√(kappa n g) ≤ 0.001:=by nlinarith [Real.sq_sqrt S.kPos.le]
  linarith
end Spin
end Tang
end
section
namespace Tang
open scoped ComplexConjugate
namespace Hardy
variable {f g:ℂ → ℂ} {a r B:ℝ} {n:ℕ}
lemma angleEval (h:Hardy g) (z:ℂ) (hz:‖z‖ < 1) :
    (1-‖z‖^2)*‖g z‖^2 ≤ mass g:=by
  have h1:0 < 1 - ‖z‖^2:=by nlinarith [norm_nonneg z]
  have m:z ∈ ball (0:ℂ) 1:=mem_ball_zero_iff.mpr hz
  have k:HasSum (fun j => coeff g j * z^j) (g z):=by
    apply (Complex.hasSum_taylorSeries_on_ball h.analytic.differentiableOn m).congr
    intro S
    apply Finset.sum_congr rfl
    intro j _
    simp only [sub_zero,smul_eq_mul,coeff,div_eq_mul_inv]
    ring
  rw [mul_comm,← le_div_iff₀ h1,div_eq_mul_one_div]
  apply le_of_tendsto (k.tendsto_sum_nat.norm.pow 2)
  filter_upwards with N
  apply (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans
  simp only [norm_mul,norm_pow]
  apply (Finset.sum_mul_sq_le_sq_mul_sq (Finset.range N) (fun j => ‖coeff g j‖)
    (fun j => ‖z‖^j)).trans
  have t:∑ j ∈ Finset.range N,(‖z‖^j)^2 ≤ 1/(1-‖z‖^2):=by
    simpa only [← pow_mul,mul_comm (2:ℕ)] using
      geomCap (sq_nonneg ‖z‖) (sub_pos.mp h1) N
  exact mul_le_mul (bessel h.analytic h.budget _) t
    (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) h.nonneg
end Hardy
open Tang.Path Mellin
namespace Spin
variable {n:ℕ} {p:ℂ[X]} {F g:ℂ → ℂ} (S:Spin n p F g)
include S
lemma chargeUpper:angular n g < kappa n g :=
  lt_of_le_of_lt (le_add_of_nonneg_left (S.hardy.even.lossNN S.high)) S.loss
lemma pointYsq {v:ℝ} (hv:0 ≤ v):π * slow n v * y n g v^2 ≤ angular n g:=by
  have h:=S.hardy.odd.angleEval _ (mem_ball_zero_iff.mp (tDisk hv))
  rw [Complex.norm_real,Real.norm_eq_abs,sq_abs] at h
  have q:Real.exp (-v) ≤ 1-t v^2:=by
    have p:=tMem hv
    have d:Real.exp (-v) = 1-t v:=by unfold t; ring
    nlinarith [p.1,p.2]
  have b:=(mul_le_mul_of_nonneg_right q (sq_nonneg ‖oddPart g (t v)‖)).trans h
  rw [mul_assoc,(yy n g).norm]
  unfold angular
  apply le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left b Real.pi_pos.le)
  exact mul_nonneg (sig S.high).le (intervalIntegral.integral_nonneg zero_le_one
    (fun _ _ => sq_nonneg _))
lemma pointY {v:ℝ} (hv:0 ≤ v) :
    |y n g v| ≤ 0.57 * √(kappa n g) * Real.exp (v/(2*n)):=by
  have p:=S.pointYsq hv
  have k:=S.chargeUpper
  have l:=S.kPos
  have a:Real.exp (v/(2*n))^2 * slow n v = 1:=by
    rw [slow,sq,← Real.exp_add,← Real.exp_add]
    rw [show v/(2*n)+v/(2*n)+ -v/n=0 by ring,Real.exp_zero]
  have q:π * slow n v * (0.57 * √(kappa n g) * Real.exp (v/(2*n)))^2 =
      π * 0.57^2 * kappa n g:=by
    rw [mul_pow,mul_pow,Real.sq_sqrt l.le]
    linear_combination π * 0.57^2 * kappa n g * a
  rw [← Real.sqrt_sq_eq_abs]
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity,le_of_mul_le_mul_left ?_ (mul_pos Real.pi_pos (slowPos n v))⟩
  rw [q]
  have r:1 ≤ π*0.57^2:=by linarith [Real.pi_gt_d4]
  exact (p.trans k.le).trans (le_mul_of_one_le_left l.le r)
end Spin
end Tang
end
section
namespace Tang
namespace Path
open Mellin
variable {n:ℕ} {p:ℂ[X]} {F g:ℂ → ℂ} {v:ℝ}
noncomputable def tail (n:ℕ) (f:ℝ → ℝ) (v:ℝ) :=
  ∫ u in Ioi v,slow n u * f u ^ 2
lemma tailNN (n:ℕ) (f:ℝ → ℝ) (v:ℝ):0 ≤ tail n f v :=
  integral_nonneg fun _ => mul_nonneg (slowPos _ _).le (sq_nonneg _)
lemma tailLE {f:ℝ → ℝ} (h:0 ≤ v)
    (k:IntegrableOn (fun u => slow n u * f u^2) (Ioi 0)) :
    tail n f v ≤ tail n f 0:=by
  apply setIntegral_mono_set k (Eventually.of_forall fun _ => mul_nonneg
    (slowPos _ _).le (sq_nonneg _))
  exact Eventually.of_forall fun _ i => Ioi_subset_Ioi h i
lemma slowInt (hn:0 < (n:ℝ)) (v:ℝ) :
    IntegrableOn (slow n) (Ioi v) ∧ (∫ u in Ioi v,slow n u) = n * slow n v:=by
  have neg:-(n:ℝ)⁻¹ < 0:=by simpa using inv_pos.mpr hn
  have e:slow n = fun u => Real.exp (-(n:ℝ)⁻¹ * u):=by
    funext u
    rw [slow,div_eq_mul_inv]
    ring_nf
  rw [e]
  refine ⟨integrableOn_exp_mul_Ioi neg v,?_⟩
  rw [integral_exp_mul_Ioi neg]
  field_simp
lemma slowPow (hn:0 < (n:ℝ)) (v:ℝ):slow n v ^ n = 1 - t v:=by
  rw [slow,← Real.exp_natCast_mul,show (n:ℝ) * (-v/n) = -v by field_simp,t]
  ring
lemma tSurj {a:ℝ} (ha:a ∈ Ico (0:ℝ) 1):∃ v ≥ (0:ℝ),t v = a:=by
  rcases eq_or_lt_of_le ha.1 with e|e
  · exact ⟨0,le_rfl,by simp [t,← e]⟩
  obtain ⟨v,hv,h⟩:=(show a ∈ t '' Ioi (0:ℝ) by rw [tRange]; exact ⟨e,ha.2⟩)
  exact ⟨v,le_of_lt hv,h⟩
end Path
open Tang.Path Mellin
namespace Spin
variable {n:ℕ} {p:ℂ[X]} {F g:ℂ → ℂ} (S:Spin n p F g)
include S
lemma tailBalance {v:ℝ} (hv:0 ≤ v) :
    tail n (x n g) v = n * (z p F v).re + tail n (y n g) v:=by
  have a:=S.location hv
  unfold pay at a
  rw [← intervalIntegral.integral_Ioi_sub_Ioi S.xPath.1 hv,
      ← intervalIntegral.integral_Ioi_sub_Ioi S.yPath.1 hv,S.xPath.2,S.yPath.2] at a
  unfold tail
  linarith [S.ends]
lemma ySmall:lineSq (oddPart g) < kappa n g:=by
  have b:=S.chargeUpper
  have u:0 ≤ lineSq (oddPart g):=by
    rw [← S.yPath.2]
    exact tailNN _ _ _
  exact lt_of_le_of_lt (by
    linarith [(S.hardy.angularCharges S.high).2,sq_nonneg (g 0).im,
      mul_nonneg (sig S.high).le u,show 0 ≤ sigma n * lineSq (oddPart g) from
      mul_nonneg (sig S.high).le u]) b
lemma dSmall:lineSq (deviation n g) ≤ 0.82 * (n:ℝ)^2 * kappa n g:=by
  have p:=S.toInverse.pos
  have m:=S.toInverse.nr
  have bound:=(Constants.cos_decimal (inv_pos.mpr p) (by field_simp;linarith)).2
  rw [← Constants.sigma_cos] at bound
  have b:1.22 ≤ (n:ℝ)^2 * (1-sigma n):=by
    have h:1.22 * (n:ℝ)⁻¹^2 ≤ 1-sigma n:=by linarith
    rw [inv_pow,← div_eq_mul_inv,div_le_iff₀ (by positivity),mul_comm _ ((n:ℝ)^2)] at h
    exact h
  have u:0 ≤ lineSq (deviation n g):=intervalIntegral.integral_nonneg zero_le_one
    fun _ _ => sq_nonneg _
  have c:(1-sigma n)*lineSq (deviation n g) ≤ kappa n g :=
    (le_add_of_nonneg_right (S.hardy.angularNN S.high)).trans S.firstControl.le
  linarith [mul_le_mul_of_nonneg_right b u,mul_le_mul_of_nonneg_left c (sq_nonneg (n:ℝ))]
end Spin
end Tang
end
section
namespace Tang
open Tang.Path Mellin
namespace Spin
variable {n:ℕ} {p:ℂ[X]} {F g:ℂ → ℂ} (S:Spin n p F g)
include S
lemma tailTriangle {a:ℝ} (h:0 ≤ a) :
    (g 0).re^2 * (n * slow n a) ≤ 2*(tail n (x n g) a + lineSq (deviation n g)):=by
  let f (u:ℝ):=x n g u - (g 0).re
  have b:=slowInt S.toInverse.pos a
  have u:=S.xPath.1.mono_set (Ioi_subset_Ioi h)
  have v:=S.slowError.1.mono_set (Ioi_subset_Ioi h)
  have e:(∫ w in Ioi a,(g 0).re^2 * slow n w) ≤
      ∫ w in Ioi a,2*(slow n w * x n g w^2 + slow n w * f w^2):=by
    refine integral_mono (b.1.const_mul _) ((u.add v).const_mul _) ?_
    intro w
    dsimp only [f]
    linarith [mul_nonneg (slowPos n w).le (sq_nonneg (2*x n g w - (g 0).re))]
  rw [integral_const_mul,integral_const_mul,b.2,integral_add u v] at e
  have j:tail n f a ≤ lineSq (deviation n g) :=
    (tailLE h S.slowError.1).trans_eq (dev n g).integral
  exact e.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl j) (by norm_num))
lemma endSlow (k:kappa n g ≤ 1/10^7) {v:ℝ} (hv:0 ≤ v)
    (hz:‖z p F v‖ ≤ n*kappa n g):slow n v ≤ 3.8*(n*kappa n g):=by
  have b:=S.toInverse.nr
  have r:=S.toInverse.pos
  have ys:tail n (y n g) v ≤ kappa n g :=
    ((tailLE hv S.yPath.1).trans_eq S.yPath.2).trans S.ySmall.le
  have small:64 * kappa n g ≤ (n:ℝ)^2 * kappa n g :=
    mul_le_mul_of_nonneg_right (by nlinarith) S.kPos.le
  have w:=S.tailTriangle hv
  rw [S.tailBalance hv] at w
  have B:0.998 ≤ (g 0).re^2:=by nlinarith [S.smallInitial k]
  apply le_of_mul_le_mul_left _ r
  linarith [mul_le_mul_of_nonneg_right B (mul_nonneg r.le (slowPos n v).le),
    mul_le_mul_of_nonneg_left ((Complex.re_le_norm _).trans hz) r.le,S.dSmall,S.kPos]
lemma endBound (k:kappa n g ≤ 1/10^7) (_u:n*kappa n g ≤ 0.001)
    {a:ℝ} (ha:a ∈ Icc (0:ℝ) 1)
    (hz:‖phi p F a‖ ≤ n*kappa n g):1-a ≤ (3.8*(n*kappa n g))^n:=by
  rcases eq_or_lt_of_le ha.2 with e|e
  · rw [e,sub_self]
    have:=S.kPos
    positivity
  obtain ⟨v,hv,rfl⟩:=tSurj ⟨ha.1,e⟩
  rw [← slowPow S.toInverse.pos]
  exact pow_le_pow_left₀ (slowPos n v).le (S.endSlow k hv hz) _
end Spin
end Tang
end
section
namespace Tang
open InnerProductSpace
open scoped RealInnerProductSpace
namespace Logistic
open Mellin
variable {θ s t u:ℝ}
open Tang.Path
lemma freqIcc (ht:t ∈ Ico (0:ℝ) 1) (s:ℝ) :
    freq t s ∈ Icc (0:ℝ) 1:=by
  have p:=mul_pos (sq_pos_of_pos (sub_pos.mpr ht.2)) (Real.exp_pos (2*s))
  exact ⟨div_nonneg ht.1 (add_nonneg ht.1 p.le),
    (div_le_one (add_pos_of_nonneg_of_pos ht.1 p)).mpr (le_add_of_nonneg_right p.le)⟩
lemma freqLog (v s:ℝ) :
    freq (Path.t v) s = Path.t v / (Path.t v + Real.exp (2*(s-v))):=by
  rw [freq,show 1 - Path.t v = Real.exp (-v) by unfold Path.t; ring,
    sq,← Real.exp_add,← Real.exp_add]
  ring_nf
lemma freqTail {v:ℝ} (h:0 ≤ v) (s:ℝ) :
    freq (Path.t v) s ≤ Real.exp (-2*(s-v)):=by
  rw [freqLog,neg_mul,Real.exp_neg,← one_div]
  exact div_le_div₀ zero_le_one (tLt _).le
    (Real.exp_pos _) (le_add_of_nonneg_left (tMem h).1)
lemma densUpper (h s:ℝ):density h s ≤ Real.exp (h*s):=by
  have v:tilt s ≤ 1:=Real.sqrt_le_iff.mpr
    ⟨zero_le_one,by linarith [Real.exp_pos (-2*s)]⟩
  exact mul_le_of_le_one_right (Real.exp_pos _).le v
lemma freqCap {h v:ℝ} (hh:0 ≤ h) (hv:0 ≤ v) (s:ℝ) (le:s ≤ v) :
    density h s * freq (Path.t v) s * freq (Path.t v) s ≤ Real.exp (h*v):=by
  have p:=freqIcc (tMem hv) s
  exact (mul_le_of_le_one_right (mul_nonneg (densNN h s) p.1) p.2).trans
    ((mul_le_of_le_one_right (densNN h s) p.2).trans ((densUpper _ _).trans
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left le hh))))
lemma freqHigh {h v:ℝ} (hh:h ≤ 1) (hv:0 ≤ v) (s:ℝ) (le:v ≤ s) :
    density h s * freq (Path.t v) s * freq (Path.t v) s ≤
      Real.exp (h*v+3*v) * Real.exp (-3*s):=by
  rw [mul_assoc,← sq]
  refine (mul_le_mul (densUpper _ _) (pow_le_pow_left₀ (freqIcc (tMem hv) _).1
    (freqTail hv _) 2) (sq_nonneg _) (Real.exp_pos _).le).trans ?_
  rw [sq,← Real.exp_add,← Real.exp_add,← Real.exp_add]
  apply Real.exp_le_exp.mpr
  linarith [mul_nonneg (sub_nonneg.mpr hh) (sub_nonneg.mpr le)]
lemma normCap {h v:ℝ} (h1:h < 1) (h0:0 ≤ h) (hv:0 ≤ v) :
    ‖I h (Path.t v)‖^2 ≤ Real.exp (h*v)*(v+1.5):=by
  let G (s:ℝ):=density h s * freq (Path.t v) s * freq (Path.t v) s
  have g:IntegrableOn G (Ioi cut):=integrableMoment (a:=(1-h)/2) (by ring)
    (by linarith) (tMem hv) (tMem hv)
  have c:cut ≤ v:=by unfold cut; linarith [Real.log_pos (show (1:ℝ)<2 by norm_num)]
  have a:(∫ s in Ioc cut v,G s) ≤ (v - cut)*Real.exp (h*v):=by
    have cmp:=setIntegral_mono_on (g.mono_set Ioc_subset_Ioi_self)
      (integrableOn_const (C:=Real.exp (h*v)) measure_Ioc_lt_top.ne) measurableSet_Ioc
      (fun s hs => freqCap h0 hv s hs.2)
    rw [setIntegral_const,Real.volume_real_Ioc_of_le c,smul_eq_mul] at cmp
    exact cmp
  have gv:=g.mono_set (Ioi_subset_Ioi c)
  have b:(∫ s in Ioi v,G s) ≤ Real.exp (h*v)/3:=by
    have m:(-3:ℝ)<0:=by norm_num
    have cmp:=setIntegral_mono_on gv
      ((integrableOn_exp_mul_Ioi m v).const_mul (Real.exp (h*v+3*v))) measurableSet_Ioi
      (fun s hs => freqHigh h1.le hv s (le_of_lt hs))
    rw [integral_const_mul,integral_exp_mul_Ioi m] at cmp
    refine cmp.trans_eq ?_
    rw [show -Real.exp (-3*v) / -3 = Real.exp (-3*v)/3 by ring,
      ← mul_div_assoc,← Real.exp_add,show h*v+3*v+ -3*v = h*v by ring]
  rw [← real_inner_self_eq_norm_sq,Ipair h1 (tMem hv) (tMem hv)]
  have j:=intervalIntegral.integral_interval_add_Ioi g gv
  rw [intervalIntegral.integral_of_le c] at j
  change (∫ s in Ioi cut,G s) ≤ _
  have k:cut ≥ -1:=by unfold cut;linarith [Constants.log_decimal.2]
  linarith [mul_le_mul_of_nonneg_right k (Real.exp_pos (h*v)).le,Real.exp_pos (h*v)]
end Logistic
end Tang
end
section
namespace Tang
open InnerProductSpace
open scoped RealInnerProductSpace
open Tang.Path Mellin
namespace Spin
variable {n:ℕ} {p:ℂ[X]} {F g:ℂ → ℂ} (S:Spin n p F g)
include S
lemma pointXsq {v:ℝ} (hv:0 ≤ v) :
    π ^ 2 * (x n g v - (g 0).re)^2 ≤
      2 * (kappa n g - angular n g) * Real.exp (v/n) * (v+1.5):=by
  obtain ⟨y,q,e⟩:=S.control
  have h:=e (t v) (tMem hv)
  have h0:=S.toInverse.pos
  have h1:(n:ℝ)⁻¹ < 1:=by
    field_simp
    linarith [S.toInverse.nr]
  let B:=Logistic.I (n:ℝ)⁻¹ (t v)
  have b:‖B‖^2 ≤ Real.exp (v/n) * (v+1.5):=by
    rw [div_eq_inv_mul]
    exact Logistic.normCap h1 (inv_nonneg.mpr h0.le) hv
  have d:‖y‖^2 < kappa n g - angular n g:=lt_sub_iff_add_lt.mpr q
  have l:⟪y,B⟫_ℝ^2 ≤ (kappa n g - angular n g) * (Real.exp (v/n) * (v+1.5)):=by
    have i:=pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm y B) 2
    rw [sq_abs,mul_pow] at i
    exact i.trans (mul_le_mul d.le b (sq_nonneg _) ((sq_nonneg _).trans d.le))
  have p:π * (x n g v - (g 0).re) = √2 * ⟪y,B⟫_ℝ:=by
    rw [x,drift,Complex.re_ofReal_mul,h,add_sub_cancel_left]
    unfold B
    field_simp
  rw [← mul_pow,p,mul_pow,Real.sq_sqrt (by norm_num:(0:ℝ) ≤ 2)]
  linarith
lemma pointX {v:ℝ} (hv:0 ≤ v) :
    |x n g v - (g 0).re| ≤ √(0.20265 * kappa n g * Real.exp (v/n) * (v+1.5)):=by
  have e:=S.pointXsq hv
  have p:=S.kPos
  have r:(2:ℝ) ≤ 0.20265 * π^2:=by nlinarith [Real.pi_gt_d6]
  rw [← Real.sqrt_sq_eq_abs]
  apply Real.sqrt_le_sqrt
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos Real.pi_pos)
  have j:=mul_le_mul_of_nonneg_right r (show 0 ≤ kappa n g * Real.exp (v/n) * (v+1.5)
    by positivity)
  linarith [mul_nonneg (S.hardy.angularNN S.high)
    (show 0 ≤ Real.exp (v/n) * (v+1.5) by positivity)]
end Spin
end Tang
end
section
namespace Tang
namespace Slit
variable {w z:ℂ} {s L R:ℝ}
noncomputable def corr (w:ℂ):=w / (1+w^2)
noncomputable def H (w:ℂ) :=
  ((0.25:ℝ):ℂ) * (w * Complex.log w) + ((0.48:ℝ):ℂ)*w -
    ((0.1:ℝ):ℂ)*w^3 + ((0.42:ℝ):ℂ)*corr w
lemma circleSq (z:ℂ):z.re^2 + z.im^2 = ‖z‖^2:=by
  rw [Complex.sq_norm,Complex.normSq_apply,sq,sq]
lemma den (h:0 < w.re):1+w^2 ≠ 0:=by
  intro d
  have r:=congrArg Complex.im d
  simp only [sq,Complex.add_im,Complex.one_im,Complex.zero_im,Complex.mul_im] at r
  have j:w.im = 0:=by
    apply (mul_eq_zero.mp (show w.re*w.im=0 by linarith)).resolve_left h.ne'
  have u:=congrArg Complex.re d
  simp only [sq,Complex.add_re,Complex.one_re,Complex.zero_re,Complex.mul_re,j] at u
  nlinarith
lemma Hd (h:0 < w.re):DifferentiableAt ℂ H w:=by
  have m:DifferentiableAt ℂ Complex.log w:=Complex.differentiableAt_log (Or.inl h)
  have c:DifferentiableAt ℂ corr w:=by unfold corr;fun_prop (disch:=exact den h)
  unfold H
  exact ((differentiableAt_const _).mul (differentiableAt_id.mul m) |>.add
    ((differentiableAt_const _).mul differentiableAt_id) |>.sub
    ((differentiableAt_const _).mul (differentiableAt_id.pow 3)) |>.add
    ((differentiableAt_const _).mul c))
lemma cubeRe (w:ℂ):(w^3).re = 4*w.re^3-3*w.re*‖w‖^2:=by
  rw [pow_succ,sq,Complex.mul_re,Complex.mul_re,Complex.mul_im,← circleSq]
  ring
lemma hRe (w:ℂ):(H w).re =
    0.25 * (w.re * Real.log ‖w‖ - w.im*w.arg) + 0.48*w.re -
    0.1*(4*w.re^3 - 3*w.re*‖w‖^2) + 0.42*(corr w).re:=by
  unfold H
  simp only [Complex.add_re,Complex.sub_re,Complex.re_ofReal_mul,cubeRe]
  rw [Complex.mul_re,Complex.log_re,Complex.log_im]
lemma corrRe (w:ℂ):(corr w).re =
    (w.re * (1 + ‖w‖^2)) / ‖1+w^2‖^2:=by
  rw [corr,Complex.div_re,Complex.sq_norm (1+w^2),← circleSq w,← add_div]
  congr 1
  simp only [sq,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,
    Complex.one_re,Complex.one_im]
  ring
lemma onCorr (h:‖w‖ = 1) (p:0 < w.re):(corr w).re = 1/(2*w.re):=by
  have d:‖1+w^2‖^2 = 4*w.re^2:=by
    rw [Complex.sq_norm,Complex.normSq_add,Complex.normSq_one,← Complex.sq_norm,norm_pow,
      h,one_mul,Complex.conj_re,sq w,Complex.mul_re]
    have e:=circleSq w
    rw [h] at e
    linarith
  rw [corrRe,d,h]
  field_simp
  ring
lemma argSign (w:ℂ):0 ≤ w.im*w.arg:=by
  rcases le_or_gt 0 w.im with a|b
  · exact mul_nonneg a (Complex.arg_nonneg_iff.mpr a)
  exact mul_nonneg_of_nonpos_of_nonpos b.le (Complex.arg_neg_iff.mpr b).le
end Slit
end Tang
end
section
namespace Tang
namespace Slit
variable {w z:ℂ} {s L R:ℝ}
lemma weightAngle (h:‖w‖ = 1) (p:0 < w.re) :
    w.im*w.arg ≤ (1-w.re^2/2)*(π/2-w.re):=by
  have tw:=(Complex.abs_arg_le_pi_div_two_iff.mpr p.le)
  have c:=Real.sin_le (sub_nonneg.mpr tw)
  rw [Real.sin_pi_div_two_sub,Real.cos_abs,Complex.cos_arg (norm_pos_iff.mp
    (show 0 < ‖w‖ by rw [h]; norm_num)),h,div_one] at c
  have a:|w.arg| ≤ π/2-w.re:=by linarith
  have m:=circleSq w
  rw [h] at m
  have b:|w.im| ≤ 1-w.re^2/2:=by nlinarith [sq_abs w.im,sq_nonneg (1-|w.im|)]
  exact (le_abs_self _).trans (by
    rw [abs_mul]
    exact mul_le_mul b a (abs_nonneg _) ((abs_nonneg _).trans b))
lemma quartic (p:0 < s) (m:s ≤ 1) :
    0.51 ≤ 0.21/s+0.78*s-0.4*s^3-0.25*((1-s^2/2)*(π/2-s)):=by
  have h:0 ≤ (1-s)*(2*s-1)^2*(0.21+0.13*s) :=
    mul_nonneg (mul_nonneg (sub_nonneg.mpr m) (sq_nonneg _)) (by positivity)
  have i:s^2 ≤ 1:=pow_le_one₀ p.le m
  have j:s^3 ≤ 1:=pow_le_one₀ p.le m
  have e:0 ≤ s*(0.017-0.004*s^2-0.005*s^3):=mul_nonneg p.le (by linarith)
  have x:=mul_le_mul_of_nonneg_right (show π/8 ≤ 0.393 by linarith [Real.pi_lt_d4]) p.le
  have y:=mul_le_mul_of_nonneg_right (show 0.196 ≤ π/16 by linarith [Real.pi_gt_d4])
    (pow_nonneg p.le 3)
  apply le_of_mul_le_mul_right _ p
  linarith [div_mul_cancel₀ (0.21:ℝ) p.ne']
lemma outer (h:‖w‖ = 1) (p:0 < w.re):0.51 ≤ (H w).re:=by
  have m:=(Complex.re_le_norm w).trans_eq h
  have v:0.42*(corr w).re = 0.21/w.re:=by rw [onCorr h p];field_simp;ring
  rw [hRe,v,h,Real.log_one]
  linarith [weightAngle h p,quartic p m]
end Slit
end Tang
end
section
namespace Tang
namespace Slit
variable {w z:ℂ} {s L R:ℝ}
lemma side (p:0 < w.re) (b:‖w‖ ≤ 1) :
    0.25*w.re*Real.log w.re - π/8*|w.im| ≤ (H w).re:=by
  have t:=Complex.re_le_norm w
  have a:=mul_le_mul_of_nonneg_left (Real.log_le_log p t) p.le
  have k:=(le_abs_self (w.im*w.arg)).trans_eq (abs_mul _ _)
  have i:=k.trans (mul_le_mul_of_nonneg_left
    (Complex.abs_arg_le_pi_div_two_iff.mpr p.le) (abs_nonneg _))
  have c:0 ≤ (corr w).re:=by rw [corrRe]; positivity
  have z:=mul_le_mul_of_nonneg_left (show w.re^2 ≤ 1 from pow_le_one₀ p.le (t.trans b)) p.le
  rw [hRe]
  linarith [mul_nonneg p.le (sq_nonneg ‖w‖)]
lemma smallLog {r:ℝ} (p:0 < r) (k:r ≤ 0.0111):Real.log r ≤ -4.50:=by
  rw [Real.log_le_iff_le_exp p]
  refine k.trans ?_
  have e:=pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_d9.le 9
  have h:Real.exp 4.5 ^2 ≤ 2.7182818286^9:=by
    rw [← Real.exp_natCast_mul]
    rw [← Real.exp_natCast_mul] at e
    rw [show ((2:ℕ):ℝ) * 4.5 = ((9:ℕ):ℝ)*1 by norm_num]
    exact e
  rw [Real.exp_neg,le_inv_comm₀ (by norm_num) (Real.exp_pos _)]
  nlinarith [Real.exp_pos 4.5]
lemma coreCorr (p:0 < w.re) (k:‖w‖ ≤ 0.0111) :
    (corr w).re ≤ 1.001*w.re:=by
  have r:‖w‖^2 ≤ 0.00013:=by nlinarith [norm_nonneg w]
  have h:=norm_sub_norm_le (1:ℂ) (-w^2)
  rw [norm_one,norm_neg,norm_pow,sub_neg_eq_add] at h
  have b:0.9997 ≤ ‖1+w^2‖^2:=by nlinarith
  rw [corrRe,div_le_iff₀ (by linarith)]
  linarith [mul_le_mul_of_nonneg_left r p.le,mul_le_mul_of_nonneg_left b p.le]
lemma core (p:0 < w.re) (k:‖w‖ ≤ 0.0111) :
    (H w).re ≤ -0.224*w.re:=by
  have l:=smallLog (p.trans_le (Complex.re_le_norm w)) k
  have b:=coreCorr p k
  have r:‖w‖^2 ≤ 0.00013:=by nlinarith [norm_nonneg w]
  rw [hRe]
  linarith [mul_le_mul_of_nonneg_left l p.le,argSign w,pow_nonneg p.le 3,
    mul_le_mul_of_nonneg_left r p.le]
end Slit
end Tang
end
section
namespace Tang
namespace Slit
variable {w z:ℂ} {s L R:ℝ}
noncomputable def radius (L:ℝ):=650*L
noncomputable def width (L:ℝ):=7*L
noncomputable def arg (L:ℝ) (z:ℂ):=(width L:ℂ)^2 - z^2
noncomputable def root (L:ℝ) (z:ℂ):=Complex.sqrt (arg L z)
noncomputable def gate (L:ℝ) (z:ℂ):=root L z / radius L
noncomputable def strength (L:ℝ) (z:ℂ):=(radius L:ℂ) * H (gate L z)
def region (L:ℝ):={z:ℂ | 0.001 < (root L z).re ∧ ‖root L z‖ < radius L}
lemma rootEq (L:ℝ) (z:ℂ):root L z ^ 2 = arg L z:=by
  rw [root,Complex.sqrt,Complex.cpow_ofNat_inv_pow]
lemma rootNorm (L:ℝ) (z:ℂ):‖root L z‖ = √(‖arg L z‖):=by
  rw [← rootEq,norm_pow,Real.sqrt_sq (norm_nonneg _)]
lemma rootNonneg (L:ℝ) (z:ℂ):0 ≤ (root L z).re:=by
  rw [root,Complex.sqrt,Complex.cpow_inv_two_re]
  positivity
lemma reContinuous (L:ℝ):Continuous (fun z => (root L z).re):=by
  simp_rw [root,Complex.sqrt,Complex.cpow_inv_two_re]
  unfold arg
  fun_prop
lemma normContinuous (L:ℝ):Continuous (fun z => ‖root L z‖):=by
  simp_rw [rootNorm]
  unfold arg
  fun_prop
lemma opened (L:ℝ):IsOpen (region L) :=
  (isOpen_lt continuous_const (reContinuous L)).inter
    (isOpen_lt (normContinuous L) continuous_const)
lemma radiusPos (hl:16 ≤ L):0 < radius L:=by unfold radius;linarith
lemma closedRegion (h:z ∈ closure (region L)) :
    0.001 ≤ (root L z).re ∧ ‖root L z‖ ≤ radius L:=by
  have c:IsClosed {z:ℂ | 0.001 ≤ (root L z).re ∧ ‖root L z‖ ≤ radius L} :=
    (isClosed_le continuous_const (reContinuous L)).inter
      (isClosed_le (normContinuous L) continuous_const)
  refine closure_minimal (s:=region L) ?_ c h
  intro w j
  exact ⟨j.1.le,j.2.le⟩
lemma rootArg (h:0 < (root L z).re):arg L z ∈ Complex.slitPlane:=by
  rw [← rootEq,Complex.mem_slitPlane_iff,sq,Complex.mul_re,Complex.mul_im]
  by_cases q:(root L z).im = 0
  · exact Or.inl (by rw [q]; nlinarith)
  exact Or.inr (by rw [mul_comm (root L z).im,← two_mul];exact mul_ne_zero two_ne_zero (mul_ne_zero h.ne' q))
lemma gateRe (L:ℝ) (z:ℂ):(gate L z).re = (root L z).re / radius L :=
  Complex.div_ofReal_re _ _
lemma gateNorm (hl:16 ≤ L) (z:ℂ):‖gate L z‖ = ‖root L z‖ / radius L:=by
  rw [gate,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (radiusPos hl)]
lemma gateDiff (p:0 < (root L z).re) :
    DifferentiableAt ℂ (gate L) z:=by
  have r:DifferentiableAt ℂ (arg L) z:=by unfold arg;fun_prop
  exact ((Complex.differentiableAt_sqrt (rootArg p)).comp z r).div_const _
lemma strengthDiff (hl:16 ≤ L) (p:0 < (root L z).re) :
    DifferentiableAt ℂ (strength L) z:=by
  have hp:0 < (gate L z).re:=by rw [gateRe]; exact div_pos p (radiusPos hl)
  exact ((Hd hp).comp z (gateDiff p)).const_mul _
end Slit
end Tang
end
section
namespace Tang
namespace Slit
variable {w z:ℂ} {s L R:ℝ}
lemma rootSquares (L:ℝ) (z:ℂ) :
    (root L z).re^2 - (root L z).im^2 + z.re^2 - z.im^2 = (width L)^2 ∧
      (root L z).re * (root L z).im + z.re*z.im = 0:=by
  have e:=rootEq L z
  have a:=congrArg Complex.re e
  have b:=congrArg Complex.im e
  simp only [arg,sq,Complex.sub_re,Complex.sub_im,Complex.mul_re,Complex.mul_im,
    Complex.ofReal_re,Complex.ofReal_im] at a b
  constructor <;> linarith
lemma rootBound (L:ℝ) (z:ℂ):‖root L z‖^2 ≤ (width L)^2 + ‖z‖^2:=by
  rw [← norm_pow,rootEq,arg]
  apply le_trans (norm_sub_le _ _)
  rw [norm_pow,norm_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs]
lemma boxBound (hl:16 ≤ L) (h:z ∈ closure (region L)) :
    ‖z‖ ≤ 1.001*radius L:=by
  have k:=(closedRegion h).2
  have d:‖z‖^2 ≤ (width L)^2 + ‖root L z‖^2:=by
    have e:z^2 = (width L:ℂ)^2 - root L z ^ 2:=by rw [rootEq,arg];ring
    rw [← norm_pow,e]
    apply le_trans (norm_sub_le _ _)
    rw [norm_pow,norm_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  have u:=pow_le_pow_left₀ (norm_nonneg _) k 2
  unfold width radius at *
  nlinarith [norm_nonneg z]
lemma regionBounded (hl:16 ≤ L):Bornology.IsBounded (region L) :=
  (isBounded_closedBall (x:=(0:ℂ)) (r:=1.001*radius L)).subset
    fun _ h => mem_closedBall_zero_iff.mpr (boxBound hl (subset_closure h))
lemma sideBounds (hl:16 ≤ L) (left:(root L z).re = 0.001) :
    width L-1 ≤ |z.re| ∧ |(root L z).im| ≤ |z.re| ∧ |z.im| ≤ 0.001:=by
  obtain ⟨a,b⟩:=rootSquares L z
  rw [left] at a b
  unfold width at *
  have p:7*L-1 ≤ |z.re|:=by
    nlinarith [sq_abs z.re,abs_nonneg z.re,sq_nonneg z.im,sq_nonneg (root L z).im]
  have q:|(root L z).im| ≤ |z.re|:=by
    nlinarith [sq_abs z.re,sq_abs (root L z).im,abs_nonneg z.re,sq_nonneg z.im]
  refine ⟨p,q,le_of_mul_le_mul_left ?_ (show 0 < |z.re| by linarith)⟩
  rw [← abs_mul,show z.re*z.im = -(0.001*(root L z).im) by linarith,
    abs_neg,abs_mul,abs_of_pos (by norm_num:(0:ℝ)<0.001)]
  linarith
lemma centerBounds (hl:16 ≤ L) (h:‖z‖ ≤ 1.6*L) :
    6.81*L ≤ (root L z).re ∧ ‖root L z‖ ≤ 7.181*L:=by
  have a:=(rootSquares L z).1
  have b:=rootBound L z
  have d:=pow_le_pow_left₀ (norm_nonneg _) h 2
  unfold width at a b
  constructor
  · nlinarith [circleSq z,rootNonneg L z,sq_nonneg z.im,sq_nonneg (root L z).im]
  nlinarith [norm_nonneg (root L z)]
lemma center (hl:16 ≤ L) (h:‖z‖ ≤ 1.6*L) :
    z ∈ region L ∧ (strength L z).re ≤ -1.5*L:=by
  obtain ⟨a,b⟩:=centerBounds hl h
  have p:=radiusPos hl
  have d:0 < (gate L z).re:=by rw [gateRe];exact div_pos (by linarith) p
  have e:‖gate L z‖ ≤ 0.0111:=by
    rw [gateNorm hl,div_le_iff₀ p,radius]
    linarith
  have m:=mul_le_mul_of_nonneg_left (core d e) p.le
  rw [gateRe,mul_left_comm,mul_div_cancel₀ _ p.ne'] at m
  refine ⟨⟨by linarith,by unfold radius; linarith⟩,?_⟩
  rw [strength,Complex.re_ofReal_mul]
  linarith
end Slit
end Tang
end
section
namespace Tang
namespace Slit
variable {w z:ℂ} {s L R:ℝ}
lemma logFourteen:Real.log 14 ≤ 2.8:=by
  have v:=Real.log_le_log (show (0:ℝ) < 14 by norm_num) (show (14:ℝ) ≤ 2^4 by norm_num)
  rw [Real.log_pow] at v
  push_cast at v
  linarith [Constants.log_decimal.2]
lemma logRadius (hl:16 ≤ L):-2*L ≤ Real.log (0.001/radius L):=by
  have p:0 < L:=by linarith
  have u:=Real.log_le_log (show (0:ℝ) < 650000 by norm_num)
    (show (650000:ℝ) ≤ 2^20 by norm_num)
  rw [Real.log_pow] at u
  push_cast at u
  rw [show 0.001/radius L = (650000*L)⁻¹ by unfold radius; field_simp; ring,Real.log_inv,
    Real.log_mul (by norm_num) p.ne']
  linarith [Constants.log_decimal.2,Real.log_le_sub_one_of_pos p]
lemma scaledOuter (hl:16 ≤ L) (h:‖root L z‖ = radius L) (a:0.001 ≤ (root L z).re) :
    0.51 * radius L ≤ (strength L z).re:=by
  have p:=radiusPos hl
  have m:‖gate L z‖ = 1:=by rw [gateNorm hl,h,div_self p.ne']
  have e:0 < (gate L z).re:=by rw [gateRe]; exact div_pos (by linarith) p
  rw [strength,Complex.re_ofReal_mul,mul_comm]
  exact mul_le_mul_of_nonneg_left (outer m e) p.le
lemma scaledSide (hl:16 ≤ L) (h:(root L z).re = 0.001) (a:‖root L z‖ ≤ radius L) :
    Real.log 14 - 0.42*|z.re| ≤ (strength L z).re:=by
  have p:=radiusPos hl
  have m:‖gate L z‖ ≤ 1:=by rw [gateNorm hl,div_le_one p];exact a
  have e:0 < (gate L z).re:=by rw [gateRe,h]; exact div_pos (by norm_num) p
  have f:=mul_le_mul_of_nonneg_left (side e m) p.le
  rw [gateRe,h,gate,Complex.div_ofReal_im,abs_div,abs_of_pos p] at f
  rw [show radius L * (0.25*(0.001/radius L) * Real.log (0.001/radius L) -
      π/8 * (|(root L z).im|/radius L)) =
      0.00025 * Real.log (0.001/radius L) - π/8 * |(root L z).im| by field_simp; ring] at f
  obtain ⟨b,c,_⟩:=sideBounds hl h
  unfold width at b
  rw [strength,Complex.re_ofReal_mul,gate]
  linarith [logFourteen,logRadius hl,mul_le_mul_of_nonneg_right Real.pi_lt_d4.le
    (abs_nonneg (root L z).im)]
end Slit
end Tang
end
section
namespace Tang
namespace Cayley
variable {n:ℕ} {p:ℂ[X]} {F g:ℂ → ℂ} {w z:ℂ} {v L:ℝ}
noncomputable def a (n:ℕ) (w:ℂ):=1+w/(2*n)
noncomputable def b (n:ℕ) (w:ℂ):=1-w/(2*n)
noncomputable def Z (n:ℕ) (w:ℂ):=b n w / a n w
noncomputable def c (n:ℕ) (p:ℂ[X]) (F:ℂ → ℂ):=(F 0)^n / p.eval 0
noncomputable def B (n:ℕ) (p:ℂ[X]) (F:ℂ → ℂ) (w:ℂ) :=
  a n w ^ n * Q p F (Z n w) - a n w^n - c n p F * b n w^n
open Slit
def Right (n:ℕ) (p:ℂ[X]) (F:ℂ → ℂ) (L:ℝ):Prop :=
  ∀ w:ℂ,width L - 1 ≤ w.re → w.re ≤ 1.002 * radius L → |w.im| ≤ 0.01 →
    ‖1-Q p F (Z n w)‖ ≤ 6 * Real.exp (-0.92*w.re)
def Bounds (n:ℕ) (p:ℂ[X]) (F:ℂ → ℂ) (L:ℝ):Prop :=
  (∀ w:ℂ,‖w‖ ≤ 1.001 * radius L → ‖B n p F w‖ ≤ Real.exp (0.51 * radius L)) ∧
  ∀ w:ℂ,width L-1 ≤ |w.re| → |w.re| ≤ 1.001 * radius L → |w.im| ≤ 0.01 →
    ‖B n p F w‖ ≤ 14 * Real.exp (-0.42*|w.re|)
end Cayley
end Tang
end
section
namespace Tang
namespace Slit
variable {w z:ℂ} {s L R:ℝ}
lemma edgeChoice (h:z ∈ frontier (region L)) :
    ‖root L z‖ = radius L ∨ (root L z).re = 0.001:=by
  obtain ⟨p,q⟩:=closedRegion h.1
  by_contra! e
  have u:z ∈ interior (region L):=by
    rw [(opened L).interior_eq]
    exact ⟨p.lt_of_ne (Ne.symm e.2),q.lt_of_ne e.1⟩
  exact h.2 u
lemma barrier (hl:16 ≤ L) {P:ℂ → ℂ}
    (d:∀ z:ℂ,‖z‖ ≤ 1.001*radius L → DifferentiableAt ℂ P z)
    (b:∀ z:ℂ,‖z‖ ≤ 1.001*radius L → ‖P z‖ ≤ Real.exp (0.51*radius L))
    (s:∀ z:ℂ,width L-1 ≤ |z.re| → |z.re| ≤ 1.001*radius L → |z.im| ≤ 0.01 →
      ‖P z‖ ≤ 14*Real.exp (-0.42*|z.re|))
    (h:‖z‖ ≤ 1.6*L):‖P z‖ ≤ Real.exp (-1.5 * L):=by
  let G (w:ℂ):=P w * Complex.exp (-strength L w)
  have diff:DiffContOnCl ℂ G (region L):=by
    apply DifferentiableOn.diffContOnCl
    intro w hw
    have m:0 < (root L w).re:=lt_of_lt_of_le (by norm_num) (closedRegion hw).1
    exact ((d _ (boxBound hl hw)).mul (strengthDiff hl m).neg.cexp).differentiableWithinAt
  have e (w:ℂ):‖G w‖ ≤ 1 ↔ ‖P w‖ ≤ Real.exp (strength L w).re:=by
    rw [show G w = P w * Complex.exp (-strength L w) from rfl,norm_mul,Complex.norm_exp,Complex.neg_re,Real.exp_neg,
      ← div_eq_mul_inv,div_le_one (Real.exp_pos _)]
  have f:∀ w ∈ frontier (region L),‖G w‖ ≤ 1:=by
    intro w hw
    rw [e]
    have k:=boxBound hl hw.1
    obtain ⟨p,q⟩:=closedRegion hw.1
    rcases edgeChoice hw with v|v
    · exact (b _ k).trans (Real.exp_le_exp.mpr (scaledOuter hl v p))
    obtain ⟨x,_,y⟩:=sideBounds hl v
    apply (s _ x ((Complex.abs_re_le_norm _).trans k) (by linarith)).trans
    rw [← Real.exp_log (show (0:ℝ)<14 by norm_num),← Real.exp_add,add_comm,neg_mul,← sub_eq_neg_add]
    exact Real.exp_le_exp.mpr (scaledSide hl v q)
  obtain ⟨i,j⟩:=center hl h
  have m:=Complex.norm_le_of_forall_mem_frontier_norm_le (regionBounded hl)
    diff f (subset_closure i)
  exact ((e _).mp m).trans (Real.exp_le_exp.mpr j)
end Slit
namespace Cayley
variable {n:ℕ} {p:ℂ[X]} {F g:ℂ → ℂ} {w z:ℂ} {v L:ℝ}
lemma nonzeroA (h:‖w‖ < 2 * (n:ℝ)):a n w ≠ 0:=by
  have den:0 < 2 * (n:ℝ):=lt_of_le_of_lt (norm_nonneg _) h
  have v:‖w / (2*n)‖ < 1:=by
    rw [norm_div,norm_mul,Complex.norm_ofNat,Complex.norm_natCast,div_lt_one den]
    exact h
  intro e
  have k:w / (2*n) = -1:=by unfold a at e;linear_combination e
  rw [k,norm_neg,norm_one] at v
  exact lt_irrefl _ v
lemma diffB (h:‖w‖ < 2 * (n:ℝ)):DifferentiableAt ℂ (B n p F) w:=by
  have u:DifferentiableAt ℂ (a n) w:=by unfold a;fun_prop
  have v:DifferentiableAt ℂ (b n) w:=by unfold b;fun_prop
  have z:DifferentiableAt ℂ (Z n) w:=v.div u (nonzeroA h)
  have q:DifferentiableAt ℂ (fun w => Q p F (Z n w)) w :=
    (p.differentiableAt.comp w (z.const_mul (F 0))).div_const _
  exact (((u.pow n).mul q).sub (u.pow n)).sub ((v.pow n).const_mul _)
lemma centerBound (hl:16 ≤ L) (hn:Slit.radius L ≤ 1.049*(n:ℝ)) (H:Bounds n p F L)
    (h:‖w‖ ≤ 1.6*L):‖B n p F w‖ ≤ Real.exp (-1.5*L) :=
  Slit.barrier hl (fun _ hw => diffB (by linarith [Slit.radiusPos hl])) H.1 H.2 h
end Cayley
end Tang
end
end
section
/- # Koebe's theorem from the exterior coefficient estimate
The source credited below establishes the normalized theorem. The two local
auxiliaries here replace its square-root and area analysis by results already used.
-/
open Set MeasureTheory MeasureTheory.Measure Polynomial ENNReal Metric Filter Topology Erdos1044
open scoped Real
namespace Tang
namespace Quarter
open Distortion
lemma normalizedRoot {f:ℂ → ℂ}
    (h:DifferentiableOn ℂ f (ball 0 1)) (u:∀ z ∈ ball (0:ℂ) 1,f z ≠ 0)
    (k:f 0 = 1):∃ g:ℂ → ℂ,DifferentiableOn ℂ g (ball 0 1) ∧
      (∀ z ∈ ball (0:ℂ) 1,g z^2 = f z) ∧ g 0 = 1:=by
  have conn:IsConnected (ball (0:ℂ) 1) :=
    (convex_ball _ _).isConnected ⟨0,mem_ball_self one_pos⟩
  obtain ⟨g,hg,e⟩:=RM.exists_holo_sqrt isOpen_ball isBounded_ball conn diskComplement h u
  have E:=(e 0 (mem_ball_self one_pos)).trans k
  have n:g 0 ≠ 0:=by intro d;simp [d] at E
  exact ⟨fun z => g z / g 0,hg.div_const _,fun z hz =>
    by rw [div_pow,e z hz,E,div_one],div_self n⟩
lemma pole_bound {f:ℂ → ℂ}
    (h:DifferentiableOn ℂ f (ball 0 1)) (i:InjOn (fun z => z⁻¹ + f z) (ball 0 1 \ {0}))
    (s:∀ z ∈ ball (0:ℂ) 1,z ≠ 0 → z⁻¹ + f z ≠ 0) :
    ‖deriv f 0‖ ≤ 1:=by
  let g (z:ℂ):=1 + z * f z
  have a:=h.analyticOnNhd isOpen_ball
  have m:AnalyticOnNhd ℂ g (ball 0 1):=analyticOnNhd_const.add (analyticOnNhd_id.mul a)
  have d (z:ℂ) (hz:1 < ‖z‖):reciprocal g z = z⁻¹⁻¹ + f z⁻¹:=by
    have z0:z ≠ 0:=norm_pos_iff.mp (zero_lt_one.trans hz)
    rw [reciprocal,inv_inv]
    unfold g
    rw [mul_add,mul_one,← mul_assoc,mul_inv_cancel₀ z0,one_mul]
  have ne (z:ℂ) (hz:1 < ‖z‖):z⁻¹ ≠ 0 :=
    inv_ne_zero (norm_pos_iff.mp (zero_lt_one.trans hz))
  have j:InjOn (reciprocal g) {z | 1 < ‖z‖}:=by
    intro x hx y hy e
    rw [d _ hx,d _ hy] at e
    exact inv_injective (i ⟨outside hx,ne _ hx⟩ ⟨outside hy,ne _ hy⟩ e)
  have b:=firstArea m (by simp [g]) j (fun z hz => by rw [d z hz]; exact s _ (outside hz) (ne _ hz))
  have r:coeff g 2 = deriv f 0:=by
    unfold coeff g
    have c:=a 0 (mem_ball_self one_pos)
    rw [iteratedDeriv_fun_add (f:=fun _:ℂ => (1:ℂ)) (g:=fun z => z*f z) contDiffAt_const
      (analyticAt_id.mul c).contDiffAt,iteratedDeriv_const,prodD c 1,iteratedDeriv_one]
    norm_num [Nat.factorial]
  rwa [r] at b
lemma scale_disk_mem {r:ℝ} (hr:0 < r) {w:ℂ} (hw:w ∈ ball (0:ℂ) 1) :
    ‖(r:ℂ)*w‖ < r:=by
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr]
  exact mul_lt_of_lt_one_right hr (mem_ball_zero_iff.mp hw)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4597f8eb5d85c2ba5184cf98c52495f068766f8c/proofs/MeanValueProblem.mean_value_problem_leq_4.lean#L731-L733 (via LTS Wiki)
lemma sq_mem_disk {z:ℂ} (hz:z ∈ ball (0:ℂ) 1):z ^ 2 ∈ ball (0:ℂ) 1:=by
  simp only [mem_ball,dist_zero_right,norm_pow] at *
  nlinarith [norm_nonneg z]
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4597f8eb5d85c2ba5184cf98c52495f068766f8c/proofs/MeanValueProblem.mean_value_problem_leq_4.lean#L735-L737 (via LTS Wiki)
lemma mul_dslope_zero (f:ℂ → ℂ) (hf0:f 0 = 0) (z:ℂ) :
    z * dslope f 0 z = f z:=by
  simpa [hf0,smul_eq_mul] using sub_smul_dslope f (0:ℂ) z
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4597f8eb5d85c2ba5184cf98c52495f068766f8c/proofs/MeanValueProblem.mean_value_problem_leq_4.lean#L739-L773 (via LTS Wiki)
theorem exists_odd_root_transform {f:ℂ → ℂ}
    (hd:DifferentiableOn ℂ f (ball 0 1)) (hi:InjOn f (ball 0 1))
    (h0:f 0 = 0) (h1:deriv f 0 = 1) :
    ∃ g:ℂ → ℂ,DifferentiableOn ℂ g (ball 0 1) ∧ g 0 = 1 ∧
      (∀ z ∈ ball (0:ℂ) 1,g z ≠ 0) ∧
      (∀ z ∈ ball (0:ℂ) 1,g z ^ 2 = dslope f 0 z) ∧
      InjOn (fun z => z * g (z ^ 2)) (ball 0 1):=by
  have hdU:DifferentiableOn ℂ (dslope f 0) (ball 0 1) :=
    (Complex.differentiableOn_dslope (isOpen_ball.mem_nhds (by simp))).mpr hd
  have hu0:dslope f 0 0 = 1:=by simpa using h1
  have hun (z:ℂ) (hz:z ∈ ball (0:ℂ) 1):dslope f 0 z ≠ 0:=by
    intro he
    by_cases hz0:z = 0
    · simp [hz0,h1] at he
    · apply hz0
      apply hi hz (by simp)
      rw [← mul_dslope_zero f h0 z,he,mul_zero,h0]
  obtain ⟨g,hg,hgsq,hg0⟩:=normalizedRoot hdU hun hu0
  have hgn (z:ℂ) (hz:z ∈ ball (0:ℂ) 1):g z ≠ 0:=by
    intro he
    apply hun z hz
    rw [← hgsq z hz,he,zero_pow (by decide:2 ≠ 0)]
  refine ⟨g,hg,hg0,hgn,hgsq,?_⟩
  intro z hz w hw he
  have he2:z ^ 2 = w ^ 2:=by
    apply hi (sq_mem_disk hz) (sq_mem_disk hw)
    calc f (z ^ 2) = (z * g (z ^ 2)) ^ 2:=by
          rw [mul_pow,hgsq _ (sq_mem_disk hz),mul_dslope_zero f h0]
         _ = (w * g (w ^ 2)) ^ 2:=congrArg (· ^ 2) he
         _ = f (w ^ 2):=by
          rw [mul_pow,hgsq _ (sq_mem_disk hw),mul_dslope_zero f h0]
  dsimp only at he
  rw [he2] at he
  exact mul_right_cancel₀ (hgn _ (sq_mem_disk hw)) he
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4597f8eb5d85c2ba5184cf98c52495f068766f8c/proofs/MeanValueProblem.mean_value_problem_leq_4.lean#L775-L824 (via LTS Wiki)
theorem second_coefficient_le_two {f:ℂ → ℂ}
    (hd:DifferentiableOn ℂ f (ball 0 1)) (hi:InjOn f (ball 0 1))
    (h0:f 0 = 0) (h1:deriv f 0 = 1):‖deriv (dslope f 0) 0‖ ≤ 2:=by
  obtain ⟨g,hg,hg0,hgn,hgsq,hqi⟩:=exists_odd_root_transform hd hi h0 h1
  let v:ℂ → ℂ:=fun z => (g z)⁻¹
  have hv:DifferentiableOn ℂ v (ball 0 1):=hg.inv hgn
  have hv0:v 0 = 1:=by simp [v,hg0]
  let H:ℂ → ℂ:=fun z => z * dslope v 0 (z ^ 2)
  have hds:DifferentiableOn ℂ (dslope v 0) (ball 0 1) :=
    (Complex.differentiableOn_dslope (isOpen_ball.mem_nhds (by simp))).mpr hv
  have hH:DifferentiableOn ℂ H (ball 0 1):=differentiableOn_id.mul
    (hds.comp (differentiableOn_id.pow 2) (fun _ hz => sq_mem_disk hz))
  have hG (z:ℂ) (hz:z ≠ 0):z⁻¹ + H z = (z * g (z ^ 2))⁻¹:=by
    have hs:=sub_smul_dslope v (0:ℂ) (z ^ 2)
    simp only [sub_zero,smul_eq_mul,hv0] at hs
    dsimp only [H]
    rw [mul_inv_rev]
    dsimp only [v] at hs
    field_simp
    linear_combination hs
  have hGi:InjOn (fun z => z⁻¹ + H z) (ball 0 1 \ {0}):=by
    intro z hz w hw he
    dsimp only at he
    rw [hG z hz.2,hG w hw.2,inv_inj] at he
    exact hqi hz.1 hw.1 he
  have ha:=pole_bound hH hGi (fun z hz zn => by
    rw [hG z zn]
    exact inv_ne_zero (mul_ne_zero zn (hgn _ (sq_mem_disk hz))))
  have hd0:=hg.differentiableAt (isOpen_ball.mem_nhds (by simp:(0:ℂ) ∈ ball 0 1))
  have hvd:HasDerivAt v (-deriv g 0) 0:=by
    convert hd0.hasDerivAt.inv (hgn 0 (by simp)) using 1
    simp [hg0]
  have hHd:deriv H 0 = -deriv g 0:=by
    have hp:HasDerivAt (fun z:ℂ => z ^ 2) 0 0:=by
      convert (hasDerivAt_id (0:ℂ)).pow 2 using 1 <;> first | rfl | norm_num
    have hdss:HasDerivAt (dslope v 0) (deriv (dslope v 0) (0 ^ 2)) (0 ^ 2) :=
      (hds.differentiableAt (isOpen_ball.mem_nhds (by simp:(0:ℂ) ^ 2 ∈ ball 0 1))).hasDerivAt
    have he:=(hasDerivAt_id (0:ℂ)).mul (hdss.comp (h:=fun z : ℂ => z ^ 2) (0:ℂ) hp)
    convert he.deriv using 1 <;> first | rfl | simp [hvd.deriv]
  have hud:deriv (dslope f 0) 0 = 2 * deriv g 0:=by
    have he:(fun z => g z ^ 2) =ᶠ[𝓝 (0:ℂ)] dslope f 0:=by
      filter_upwards [isOpen_ball.mem_nhds (by simp:(0:ℂ) ∈ ball 0 1)] with z hz
      exact hgsq z hz
    have hp:HasDerivAt (fun z => g z ^ 2) (2 * deriv g 0) 0:=by
      convert hd0.hasDerivAt.pow 2 using 1
      simp [hg0]
    exact (hp.congr_of_eventuallyEq he.symm).deriv
  rw [hHd,norm_neg] at ha
  rw [hud,norm_mul]
  norm_num
  linarith
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4597f8eb5d85c2ba5184cf98c52495f068766f8c/proofs/MeanValueProblem.mean_value_problem_leq_4.lean#L898-L915 (via LTS Wiki)
lemma omitted_mobius_normalized {f:ℂ → ℂ} {c:ℂ}
    (hd:DifferentiableOn ℂ f (ball 0 1)) (hi:InjOn f (ball 0 1))
    (h0:f 0 = 0) (h1:deriv f 0 = 1)
    (hn:∀ z ∈ ball (0:ℂ) 1,1 - c * f z ≠ 0) :
    DifferentiableOn ℂ (fun z => f z / (1 - c * f z)) (ball 0 1) ∧
    InjOn (fun z => f z / (1 - c * f z)) (ball 0 1) ∧
    (f 0 / (1 - c * f 0) = 0) ∧
    deriv (fun z => f z / (1 - c * f z)) 0 = 1:=by
  refine ⟨hd.div ((differentiableOn_const (1:ℂ)).sub (hd.const_mul c)) hn,?_,by simp [h0],?_⟩
  · intro z hz w hw he
    apply hi hz hw
    have he':=(div_eq_div_iff (hn z hz) (hn w hw)).mp he
    linear_combination he'
  · have hdf:HasDerivAt f 1 0:=by
      simpa only [h1] using (hd.differentiableAt (isOpen_ball.mem_nhds (by simp:(0:ℂ) ∈ ball 0 1))).hasDerivAt
    have he:=hdf.div ((hasDerivAt_const (0:ℂ) (1:ℂ)).sub (hdf.const_mul c)) (hn 0 (by simp))
    convert he.deriv using 1
    simp [h0]
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4597f8eb5d85c2ba5184cf98c52495f068766f8c/proofs/MeanValueProblem.mean_value_problem_leq_4.lean#L917-L943 (via LTS Wiki)
lemma omitted_mobius_coefficient {f:ℂ → ℂ} {c:ℂ}
    (hd:DifferentiableOn ℂ f (ball 0 1)) (h0:f 0 = 0) (h1:deriv f 0 = 1) :
    deriv (dslope (fun z => f z / (1 - c * f z)) 0) 0 =
      deriv (dslope f 0) 0 + c:=by
  let g:ℂ → ℂ:=fun z => f z / (1 - c * f z)
  have hd0:=hd.differentiableAt (isOpen_ball.mem_nhds (by simp:(0:ℂ) ∈ ball 0 1))
  have hdf:HasDerivAt f 1 0:=by simpa only [h1] using hd0.hasDerivAt
  have hn0:1 - c * f 0 ≠ 0:=by simp [h0]
  have hgd:HasDerivAt g 1 0:=by
    convert hdf.div ((hasDerivAt_const (0:ℂ) (1:ℂ)).sub (hdf.const_mul c)) hn0 using 1
    simp [h0]
  have hg0:g 0 = 0:=by simp [g,h0]
  have he (z:ℂ):dslope g 0 z = dslope f 0 z / (1 - c * f z):=by
    by_cases hz:z = 0
    · simp [hz,hgd.deriv,h0,h1]
    · simp only [dslope_of_ne _ hz,slope_def_field,sub_zero,hg0,h0]
      dsimp only [g]
      ring
  have hdU:=((Complex.differentiableOn_dslope
    (isOpen_ball.mem_nhds (by simp:(0:ℂ) ∈ ball 0 1))).mpr hd).differentiableAt
      (isOpen_ball.mem_nhds (by simp:(0:ℂ) ∈ ball 0 1))
  have hp:=hdU.hasDerivAt.div
    ((hasDerivAt_const (0:ℂ) (1:ℂ)).sub (hdf.const_mul c)) hn0
  have hpe:HasDerivAt (dslope g 0) (deriv (dslope f 0) 0 + c) 0:=by
    convert hp using 1
    all_goals first | exact funext he | simp [h0,h1]
  exact hpe.deriv
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4597f8eb5d85c2ba5184cf98c52495f068766f8c/proofs/MeanValueProblem.mean_value_problem_leq_4.lean#L945-L972 (via LTS Wiki)
theorem omitted_value_quarter {f:ℂ → ℂ} {w:ℂ}
    (hd:DifferentiableOn ℂ f (ball 0 1)) (hi:InjOn f (ball 0 1))
    (h0:f 0 = 0) (h1:deriv f 0 = 1) (hw:w ∉ f '' ball 0 1) :
    (1 / 4:ℝ) ≤ ‖w‖:=by
  have hw0:w ≠ 0:=by
    intro he
    apply hw
    exact ⟨0,by simp,by rw [h0,he]⟩
  have hn (z:ℂ) (hz:z ∈ ball (0:ℂ) 1):1 - w⁻¹ * f z ≠ 0:=by
    intro he
    apply hw
    refine ⟨z,hz,?_⟩
    have ha:w⁻¹ * f z = 1:=(sub_eq_zero.mp he).symm
    calc f z = w * (w⁻¹ * f z):=by rw [← mul_assoc,mul_inv_cancel₀ hw0,one_mul]
         _ = w:=by rw [ha,mul_one]
  obtain ⟨hgd,hgi,hg0,hg1⟩:=omitted_mobius_normalized hd hi h0 h1 hn
  have ha:=second_coefficient_le_two hd hi h0 h1
  have hb:=second_coefficient_le_two hgd hgi hg0 hg1
  rw [omitted_mobius_coefficient hd h0 h1] at hb
  have hc:‖w⁻¹‖ ≤ 4:=by
    calc ‖w⁻¹‖ = ‖(deriv (dslope f 0) 0 + w⁻¹) - deriv (dslope f 0) 0‖:=by ring_nf
         _ ≤ ‖deriv (dslope f 0) 0 + w⁻¹‖ + ‖deriv (dslope f 0) 0‖:=norm_sub_le _ _
         _ ≤ 4:=by linarith
  rw [norm_inv] at hc
  have hnpos:0 < ‖w‖:=norm_pos_iff.mpr hw0
  have hh:=mul_le_mul_of_nonneg_right hc hnpos.le
  rw [inv_mul_cancel₀ (ne_of_gt hnpos)] at hh
  linarith
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4597f8eb5d85c2ba5184cf98c52495f068766f8c/proofs/MeanValueProblem.mean_value_problem_leq_4.lean#L974-L981 (via LTS Wiki)
theorem koebe_quarter {f:ℂ → ℂ}
    (hd:DifferentiableOn ℂ f (ball 0 1)) (hi:InjOn f (ball 0 1))
    (h0:f 0 = 0) (h1:deriv f 0 = 1):ball (0:ℂ) (1 / 4) ⊆ f '' ball 0 1:=by
  intro w hw
  by_contra hn
  have hh:=omitted_value_quarter hd hi h0 h1 hn
  simp only [mem_ball,dist_zero_right] at hw
  linarith
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4597f8eb5d85c2ba5184cf98c52495f068766f8c/proofs/MeanValueProblem.mean_value_problem_leq_4.lean#L997-L1037 (via LTS Wiki)
theorem local_koebe_quarter {F:ℂ → ℂ} {a:ℂ} {r:ℝ} (hr:0 < r)
    (hd:DifferentiableOn ℂ F (ball a r)) (hi:InjOn F (ball a r))
    (hn:deriv F a ≠ 0) :
    ball (F a) (r * ‖deriv F a‖ / 4) ⊆ F '' ball a r:=by
  let d:ℂ:=(r:ℂ) * deriv F a
  have hdne:d ≠ 0:=mul_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne') hn
  let g:ℂ → ℂ:=fun w => (F (a + (r:ℂ) * w) - F a) / d
  have hm:MapsTo (fun w:ℂ => a + (r:ℂ) * w) (ball 0 1) (ball a r):=by
    intro w hw
    simpa only [mem_ball,dist_eq_norm,add_sub_cancel_left,sub_zero] using scale_disk_mem hr hw
  have hcomp:DifferentiableOn ℂ (fun w => F (a + (r:ℂ) * w)) (ball 0 1) :=
    hd.comp (by fun_prop) hm
  have hgd:DifferentiableOn ℂ g (ball 0 1):=hcomp.sub_const _ |>.div_const _
  have hgi:InjOn g (ball 0 1):=by
    intro w hw u hu he
    have hh:=hi (hm hw) (hm hu) (by
      have he':=(div_left_inj₀ hdne).mp he
      exact sub_left_injective he')
    exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hr.ne') (add_left_cancel hh)
  have hg0:g 0 = 0:=by simp [g]
  have hg1:deriv g 0 = 1:=by
    have ha:=(hd.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self hr))).hasDerivAt
    have hb:HasDerivAt (fun w:ℂ => a + (r:ℂ) * w) (r:ℂ) 0:=by
      simpa using ((hasDerivAt_id (0:ℂ)).const_mul (r:ℂ)).const_add a
    have he:a + (r:ℂ) * 0 = a:=by simp
    rw [← he] at ha
    have h:=((ha.comp 0 hb).sub_const (F a)).div_const d
    have hh:HasDerivAt g (deriv F (a + (r:ℂ) * 0) * (r:ℂ) / d) 0:=h
    rw [hh.deriv,he]
    dsimp [d]
    field_simp [hn,Complex.ofReal_ne_zero.mpr hr.ne']
  intro ξ hξ
  have hnorm:‖d‖ = r * ‖deriv F a‖:=by simp [d,abs_of_pos hr]
  have hh:(ξ - F a) / d ∈ ball (0:ℂ) (1 / 4):=by
    simp only [mem_ball,dist_eq_norm] at hξ
    simp only [mem_ball,dist_zero_right,norm_div]
    rw [div_lt_iff₀ (norm_pos_iff.mpr hdne),hnorm]
    linarith
  obtain ⟨w,hw,he⟩:=koebe_quarter hgd hgi hg0 hg1 hh
  refine ⟨a + r * w,hm hw,?_⟩
  exact sub_left_injective ((div_left_inj₀ hdne).mp he)
end Quarter
end Tang
end
section
open Set MeasureTheory MeasureTheory.Measure Polynomial ENNReal Metric Filter Topology Erdos1044
open scoped Real
section
namespace Tang
namespace Quarter
open Distortion
lemma image {f:ℂ → ℂ} (h:AnalyticOnNhd ℂ f (ball 0 1))
    (i:InjOn f (ball 0 1)) {z:ℂ} (hz:z ∈ ball (0:ℂ) 1) :
    ball (f z) ((1-‖z‖^2)*‖deriv f z‖/4) ⊆ f '' ball 0 1:=by
  obtain ⟨_,m,j,_⟩:=shiftProps hz
  have d:=(h.comp (shiftA hz) m).differentiableOn
  have u:=i.comp j m
  have b:=local_koebe_quarter zero_lt_one d u (RM.deriv_ne_zero_of_injOn isOpen_ball d u
    (mem_ball_self one_pos))
  have e:deriv (f ∘ shift z) 0 = deriv f z * delta z:=by
    rw [shiftDeriv hz h (mem_ball_self one_pos),shift0,mul_zero,add_zero,one_pow,div_one]
  rw [one_mul,e,norm_mul,normDelta hz,mul_comm,Function.comp_apply,shift0] at b
  exact b.trans (by rintro _ ⟨w,hw,rfl⟩;exact ⟨_,m hw,rfl⟩)
end Quarter
open Tang.Path Mellin
namespace Spin
variable {n:ℕ} {p:ℂ[X]} {F g:ℂ → ℂ} (S:Spin n p F g)
include S
lemma normalizedInj:InjOn (phi p F) (ball 0 1):=by
  intro v hv w hw e
  exact (S.toInverse.normalizedEq (ball_subset_closedBall hv)).symm.trans
    ((congrArg (Q p F) e).trans (S.toInverse.normalizedEq (ball_subset_closedBall hw)))
lemma credit {v:ℝ} (hv:0 ≤ v) :
    n * ((1-t v^2)*‖deriv (phi p F) (t v)‖/4) =
      (1+t v) * slow n v * ‖drift n g v‖^2 / 4:=by
  have e:=congrArg norm (S.rootD _ (tDisk hv))
  rw [norm_pow,norm_mul,norm_neg,Complex.norm_natCast] at e
  have a:slow n v * ‖drift n g v‖^2 = (1-t v) * ‖g (t v)‖^2:=by
    rw [drift,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,← mul_assoc,scales]
    unfold t
    ring
  rw [mul_assoc (1+t v),a,e]
  ring
lemma inDisk {v:ℝ} (hv:0 ≤ v) {r:ℝ}
    (h:n * r ≤ (1+t v) * slow n v * ‖drift n g v‖^2 / 4) :
    ∀ w ∈ ball (z p F v) r,‖Q p F w‖ < 1:=by
  rw [← S.credit hv] at h
  have H:=Quarter.image S.toInverse.normalizedAnalytic S.normalizedInj (tDisk hv)
  rw [Complex.norm_real,Real.norm_eq_abs,sq_abs] at H
  intro w hw
  obtain ⟨a,ha,rfl⟩:=H (ball_subset_ball (le_of_mul_le_mul_left h S.toInverse.pos) hw)
  rw [S.toInverse.normalizedEq (ball_subset_closedBall ha)]
  exact mem_ball_zero_iff.mp ha
end Spin
end Tang
end
section
namespace Tang
lemma caratheodory {P:ℂ → ℂ} {c z:ℂ} {R a:ℝ} (p:0 < a)
    (d:DifferentiableOn ℂ P (ball c R)) (h:∀ w ∈ ball c R,0 < (P w).re)
    (e:P c = (a:ℂ)) (m:dist z c ≤ 0.7*R) (r:0 < R) :
    ‖P z‖ ≤ 6*a:=by
  let G (w:ℂ):=(P w - a) / (P w + a)
  have G0:G c = 0:=by simp [G,e]
  have n (w:ℂ) (hw:w ∈ ball c R):P w + a ≠ 0:=by
    intro u
    have l:=congrArg Complex.re u
    rw [Complex.add_re,Complex.ofReal_re,Complex.zero_re] at l
    linarith [h w hw]
  have diff:DifferentiableOn ℂ G (ball c R):=(d.sub_const _).div (d.add_const _) n
  have M:MapsTo G (ball c R) (closedBall (G c) 1):=by
    rw [G0]
    intro w hw
    rw [mem_closedBall_zero_iff,show G w = (P w-a)/(P w+a) by rfl,norm_div,div_le_one (norm_pos_iff.mpr (n _ hw))]
    have b:‖P w - a‖^2 ≤ ‖P w + a‖^2:=by
      rw [Complex.sq_norm,Complex.sq_norm,Complex.normSq_sub,Complex.normSq_add,
        Complex.conj_ofReal,Complex.re_mul_ofReal]
      linarith [mul_pos (h w hw) p]
    nlinarith [norm_nonneg (P w-a),norm_nonneg (P w+a)]
  have hz:z ∈ ball c R:=mem_ball.mpr (by linarith)
  have u:=Complex.dist_le_div_mul_dist_of_mapsTo_ball diff M hz
  rw [G0,dist_zero_right,show G z = (P z-a)/(P z+a) by rfl,norm_div,div_le_iff₀ (norm_pos_iff.mpr (n _ hz))] at u
  have f:=mul_le_mul_of_nonneg_left m (by positivity:(0:ℝ) ≤ 1/R)
  rw [show 1/R*(0.7*R) = 0.7 by field_simp] at f
  have v:=u.trans (mul_le_mul_of_nonneg_right f (norm_nonneg _))
  have l:=norm_sub_norm_le (P z) (a:ℂ)
  have b:=norm_add_le (P z) (a:ℂ)
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos p] at l b
  linarith
open Tang.Path Mellin
namespace Spin
variable {n:ℕ} {p:ℂ[X]} {F g:ℂ → ℂ} (S:Spin n p F g)
include S
lemma nearRay {v:ℝ} (hv:0 ≤ v)
    (c:0.11 ≤ (1+t v) * slow n v * ‖drift n g v‖^2 / 4)
    {w:ℂ} (m:n * ‖w-z p F v‖ ≤ 0.077) :
    ‖1-Q p F w‖ ≤ 6*Real.exp (-v):=by
  have u:=S.toInverse.pos
  have d:Differentiable ℂ (fun z => 1-Q p F z):=by
    intro z
    exact ((p.differentiableAt.comp z (differentiableAt_id.const_mul (F 0))).div_const
      (p.eval 0)).const_sub 1
  have l:=S.inDisk (r:=0.11/n) hv (by rwa [mul_div_cancel₀ _ u.ne'])
  refine caratheodory (P:=fun z => 1-Q p F z) (z:=w) (c:=z p F v) (R:=0.11/n) (Real.exp_pos _) d.differentiableOn ?_ ?_ ?_
    (by positivity)
  · intro z hz
    rw [Complex.sub_re,Complex.one_re]
    exact sub_pos.mpr ((Complex.re_le_norm _).trans_lt (l _ hz))
  · rw [S.pathEq hv,t,Complex.ofReal_sub,Complex.ofReal_one]
    ring
  rw [dist_eq_norm,← mul_div_assoc,le_div_iff₀ u]
  linarith
end Spin
end Tang
end
section
namespace Tang
open Slit Tang.Path
structure Long (n:ℕ) (p:ℂ[X]) (F g:ℂ → ℂ) (L:ℝ) extends Spin n p F g where
  small:kappa n g ≤ 1/10^7
  large:0.001 < n * kappa n g
  length:L = -Real.log (kappa n g)
namespace Long
lemma expSixteen:Real.exp 16 ≤ 10^7 ∧ 10^7 ≤ Real.exp 16.138:=by
  have l:=pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le 16
  have u:=pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_d9.le 16
  rw [← Real.exp_natCast_mul] at l u
  norm_num only [Nat.cast_ofNat,mul_one] at l u
  rw [show (16.138:ℝ)=16+0.138 by norm_num,Real.exp_add]
  exact ⟨by linarith,by nlinarith [Real.add_one_le_exp 0.138]⟩
lemma expShort {s:ℝ} (h:s ≤ 1.417):Real.exp s ≤ 4.17:=by
  apply le_of_pow_le_pow_left₀ (by decide:(5:ℕ) ≠ 0) (by norm_num:(0:ℝ) ≤ 4.17)
  rw [← Real.exp_natCast_mul]
  have l:(5:ℕ)*s ≤ ((7:ℕ):ℝ)*1 + 0.085:=by push_cast;linarith
  apply (Real.exp_le_exp.mpr l).trans
  rw [Real.exp_add,Real.exp_natCast_mul]
  have b:Real.exp 0.085 ≤ 1.1:=by
    have d:=Real.add_one_le_exp (-0.085)
    rw [Real.exp_neg,le_inv_comm₀ (by norm_num) (Real.exp_pos _)] at d
    linarith
  exact (mul_le_mul (pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_d9.le 7) b
    (Real.exp_pos _).le (by positivity)).trans (by norm_num)
variable {n:ℕ} {p:ℂ[X]} {F g:ℂ → ℂ} {L v:ℝ} (D:Long n p F g L)
include D
lemma highN:(10000:ℝ) < n:=by
  nlinarith [D.large,mul_le_mul_of_nonneg_left D.small (Nat.cast_nonneg n)]
lemma expEq:Real.exp (-L) = kappa n g:=by rw [D.length,neg_neg,Real.exp_log D.toSpin.kPos]
lemma highL:16 ≤ L:=by
  have k:=D.small
  rw [← D.expEq,Real.exp_neg,one_div,inv_le_inv₀ (Real.exp_pos _) (by norm_num)] at k
  exact Real.exp_le_exp.mp (expSixteen.1.trans k)
lemma rk:radius L * kappa n g ≤ 0.001049:=by
  have p:=D.toSpin.kPos
  have q:=D.small
  have t:=Real.add_one_le_exp (L-16.138)
  have t':(L-16.138+1) * kappa n g ≤ 1/10^7:=by
    rw [← D.expEq]
    apply (mul_le_mul_of_nonneg_right t (Real.exp_pos _).le).trans
    rw [← Real.exp_add,show L-16.138 + -L = -16.138 by ring,Real.exp_neg,one_div]
    exact (inv_le_inv₀ (Real.exp_pos _) (by norm_num)).mpr expSixteen.2
  unfold radius
  linarith
lemma rn:radius L ≤ 1.049*(n:ℝ):=by
  apply le_of_mul_le_mul_right _ D.toSpin.kPos
  linarith [D.rk,D.large]
lemma LN:L ≤ 0.00162*n:=by
  have r:=D.rn
  unfold radius at r
  linarith [D.highN]
end Long
end Tang
end
section
namespace Tang
open Slit Tang.Path
namespace Long
variable {n:ℕ} {p:ℂ[X]} {F g:ℂ → ℂ} {L v:ℝ} (D:Long n p F g L)
include D
lemma level (v1:v ≤ 1.35 * radius L):v/n ≤ 1.417:=by
  rw [div_le_iff₀ D.toSpin.toInverse.pos]
  linarith [D.rn,D.highN]
lemma levelK (v1:v ≤ 1.35 * radius L):kappa n g * v ≤ 0.001417:=by
  linarith [mul_le_mul_of_nonneg_left v1 D.toSpin.kPos.le,D.rk]
lemma rootK:√(kappa n g) ≤ 0.000317:=by
  apply Real.sqrt_le_iff.mpr
  exact ⟨by norm_num,by linarith [D.small]⟩
lemma nearReal (v0:0 ≤ v) (v1:v ≤ 1.35 * radius L) :
    |x n g v - 1| ≤ 0.0355:=by
  have q:=D.toSpin.pointX v0
  have m:kappa n g * (v+1.5) ≤ 0.001418:=by linarith [D.levelK v1,D.small]
  have t:√(0.20265 * kappa n g * Real.exp (v/n) * (v+1.5)) ≤ 0.035:=by
    refine Real.sqrt_le_iff.mpr ⟨by norm_num,?_⟩
    have k:=D.toSpin.kPos
    have y:=mul_le_mul m (expShort (D.level v1)) (Real.exp_pos _).le (by norm_num)
    linarith
  exact (abs_sub_le _ (g 0).re _).trans (by
    linarith [D.toSpin.smallOffset D.small,D.rootK])
lemma nearImag (v0:0 ≤ v) (v1:v ≤ 1.35 * radius L) :
    |y n g v| ≤ 0.0005:=by
  have p:Real.exp (v/(2*n)) ≤ 2.1:=by
    have m:Real.exp (v/(2*n))^2 ≤ 4.17:=by
      rw [sq,← Real.exp_add,show v/(2*n) + v/(2*n) = v/n by ring]
      exact expShort (D.level v1)
    nlinarith [Real.exp_pos (v/(2*n))]
  have q:=D.toSpin.pointY v0
  linarith [mul_le_mul D.rootK p (Real.exp_pos _).le (by norm_num)]
lemma nearOne (v0:0 ≤ v) (v1:v ≤ 1.35 * radius L) :
    ‖drift n g v - 1‖ ≤ 0.036:=by
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  rw [Complex.sub_re,Complex.sub_im,Complex.one_re,Complex.one_im,sub_zero]
  change |x n g v-1| + |y n g v| ≤ 0.036
  linarith [D.nearReal v0 v1,D.nearImag v0 v1]
lemma nearSq (v0:0 ≤ v) (v1:v ≤ 1.35 * radius L) :
    ‖drift n g v ^ 2 - 1‖ ≤ 0.075:=by
  have p:=D.nearOne v0 v1
  have b:‖drift n g v + 1‖ ≤ 2.036:=by
    have i:=norm_sub_norm_le (drift n g v) 1
    have j:=norm_add_le (drift n g v) 1
    rw [norm_one] at i j
    linarith
  rw [show drift n g v ^ 2 - 1 = (drift n g v-1)*(drift n g v+1) by ring,norm_mul]
  exact (mul_le_mul p b (norm_nonneg _) (by norm_num)).trans (by norm_num)
lemma nearLower (v0:0 ≤ v) (v1:v ≤ 1.35 * radius L) :
    0.925 ≤ ‖drift n g v‖^2:=by
  have p:=norm_sub_norm_le (1:ℂ) (drift n g v ^2)
  rw [norm_one,norm_pow,norm_sub_rev] at p
  linarith [D.nearSq v0 v1]
lemma positiveSlow (v1:v ≤ 1.35 * radius L):0.239 ≤ slow n v:=by
  rw [slow,neg_div,Real.exp_neg,le_inv_comm₀ (by norm_num) (Real.exp_pos _)]
  linarith [expShort (D.level v1)]
lemma creditEnough (v0:12 ≤ v) (v1:v ≤ 1.35 * radius L) :
    0.11 ≤ (1+t v) * slow n v * ‖drift n g v‖^2 / 4:=by
  have b:0.999 ≤ t v:=by
    have h:=pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le 12
    rw [← Real.exp_natCast_mul] at h
    push_cast at h
    have k:=Real.exp_le_exp.mpr v0
    rw [t,Real.exp_neg,le_sub_comm,inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
    linarith
  have m:=mul_le_mul (show 1.999 ≤ 1 + t v by linarith) (D.positiveSlow v1)
    (by norm_num) (by linarith)
  linarith [mul_le_mul m (D.nearLower (by linarith) v1) (by norm_num) (by linarith)]
end Long
end Tang
end
section
namespace Tang
open Slit Tang.Path
namespace Long
variable {n:ℕ} {p:ℂ[X]} {F g:ℂ → ℂ} {L v:ℝ} (D:Long n p F g L)
include D
lemma slowPrefix (v0:0 ≤ v) :
    (∫ u in (0:ℝ)..v,slow n u) = n*(1-slow n v):=by
  have pos:=D.toSpin.toInverse.pos
  rw [← intervalIntegral.integral_Ioi_sub_Ioi (slowInt pos 0).1 v0,
    (slowInt pos 0).2,(slowInt pos v).2,show slow n 0 = 1 by simp [slow]]
  ring
lemma position (v0:0 ≤ v) (v1:v ≤ 1.35 * radius L) :
    0.925*(1-slow n v) ≤ 1-(z p F v).re ∧ 1-(z p F v).re ≤ 1.075*(1-slow n v):=by
  let G (u:ℝ):=slow n u * x n g u ^ 2 - slow n u * y n g u ^ 2
  have ix:=payInt le_rfl v0 (Complex.continuous_re.comp_continuousOn
    (driftC D.toSpin.hardy n)) n
  have iy:=payInt le_rfl v0 (Complex.continuous_im.comp_continuousOn
    (driftC D.toSpin.hardy n)) n
  change IntervalIntegrable (fun u => slow n u * x n g u ^ 2) volume 0 v at ix
  change IntervalIntegrable (fun u => slow n u * y n g u ^ 2) volume 0 v at iy
  have ig:IntervalIntegrable G volume 0 v:=ix.sub iy
  have h (u:ℝ) (hu:u ∈ Icc 0 v) :
      0.925 * slow n u ≤ G u ∧ G u ≤ 1.075 * slow n u:=by
    have r:=(Complex.abs_re_le_norm _).trans (D.nearSq hu.1 (hu.2.trans v1))
    rw [Complex.sub_re,Complex.one_re,abs_le] at r
    have e:G u = slow n u * (drift n g u ^ 2).re:=by
      rw [← Complex.re_ofReal_mul,signedSpeed]
    rw [e]
    constructor <;> rw [mul_comm (slow n u)] <;> apply mul_le_mul_of_nonneg_right _ (slowPos _ _).le
      <;> linarith
  have g:(∫ u in (0:ℝ)..v,G u) = n * (1-(z p F v).re):=by
    unfold G
    rw [intervalIntegral.integral_sub ix iy,D.toSpin.location v0]
    rfl
  have i:=(show Continuous (slow n) by unfold slow;fun_prop).intervalIntegrable
    (μ:=volume) 0 v
  have lower:=intervalIntegral.integral_mono_on v0 (i.const_mul 0.925) ig (fun u hu => (h u hu).1)
  have upper:=intervalIntegral.integral_mono_on v0 ig (i.const_mul 1.075) (fun u hu => (h u hu).2)
  rw [intervalIntegral.integral_const_mul,D.slowPrefix v0,g] at lower upper
  constructor <;> apply le_of_mul_le_mul_left _ D.toSpin.toInverse.pos <;> linarith
end Long
end Tang
end
section
namespace Tang
namespace Pade
noncomputable def top (a x:ℝ):=1 + x/2 + a*x^2
noncomputable def bot (a x:ℝ):=1 - x/2 + a*x^2
lemma tp {a x:ℝ} (h:0 ≤ a) (u:x ∈ Icc (0:ℝ) 1.417):0 < top a x:=by
  have p:=u.1
  unfold top
  positivity
lemma bp {a x:ℝ} (h:0 ≤ a) (u:x ∈ Icc (0:ℝ) 1.417):0 < bot a x :=
  add_pos_of_pos_of_nonneg (by linarith [u.2]) (mul_nonneg h (sq_nonneg _))
lemma compare {s a x:ℝ} (h:0 ≤ a)
    (b:∀ y ∈ Icc (0:ℝ) 1.417,0 ≤ s*(1/4 - 3*a - a^2*y^2))
    (u:x ∈ Icc (0:ℝ) 1.417) :
    0 ≤ s*(Real.log (top a x) - Real.log (bot a x) - x):=by
  let f (y:ℝ):=s*(Real.log (top a y) - Real.log (bot a y) - y)
  have d (y:ℝ) (v:y ∈ Icc (0:ℝ) 1.417):HasDerivAt f
      (s*((1/2+a*(2*y))/top a y - (-1/2+a*(2*y))/bot a y - 1)) y:=by
    have Y:=hasDerivAt_id' y
    have p:HasDerivAt (top a) (1/2+a*(2*y)) y:=by
      convert (((Y.div_const 2).const_add 1).add ((Y.pow 2).const_mul a)) using 1
      all_goals first | rfl | norm_num
    have q:HasDerivAt (bot a) (-1/2+a*(2*y)) y:=by
      convert (((Y.div_const 2).const_sub 1).add ((Y.pow 2).const_mul a)) using 1
      all_goals first | rfl | norm_num
    exact ((((p.log (tp h v).ne').sub (q.log (bp h v).ne')).sub Y).const_mul s)
  have r:MonotoneOn f (Icc (0:ℝ) 1.417):=monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    (fun y hy => (d y hy).continuousAt.continuousWithinAt)
    (fun y hy => (d y (interior_subset hy)).differentiableAt.differentiableWithinAt) (by
      intro y hy
      have v:=interior_subset hy
      rw [(d y v).deriv]
      apply le_of_mul_le_mul_right _ (mul_pos (tp h v) (bp h v))
      rw [zero_mul]
      have z:s*((1/2+a*(2*y))/top a y - (-1/2+a*(2*y))/bot a y - 1)
          * (top a y * bot a y) = s*(1/4 - 3*a - a^2*y^2)*y^2:=by
        have p:=tp h v
        have u:=bp h v
        field_simp
        unfold top bot
        ring
      rw [z]
      exact mul_nonneg (b y v) (sq_nonneg _))
  have m:=r (show 0 ∈ Icc (0:ℝ) 1.417 by norm_num) u u.1
  have z:f 0 = 0:=by simp [f,top,bot]
  exact z.symm.trans_le m
lemma lower {x:ℝ} (u:x ∈ Icc (0:ℝ) 1.417) :
    x / (1+x/2+x^2/12) ≤ 1 - Real.exp (-x):=by
  have z:0 ≤ (1:ℝ)/12:=by norm_num
  have p:=tp z u
  have m:=compare z (s:=-1) (fun y _ => by nlinarith [sq_nonneg y]) u
  have q:-x ≤ Real.log (bot (1/12) x / top (1/12) x):=by
    rw [Real.log_div (bp z u).ne' p.ne']
    linarith
  have e:=(Real.le_log_iff_exp_le (div_pos (bp z u) p)).mp q
  rw [show 1+x/2+x^2/12 = top (1/12) x by unfold top;ring,div_le_iff₀ p]
  rw [le_div_iff₀ p] at e
  linarith [show bot (1/12) x = top (1/12) x - x by unfold bot top;ring]
lemma upper {x:ℝ} (u:x ∈ Icc (0:ℝ) 1.417) :
    1 - Real.exp (-x) ≤ x / (1+x/4)^2:=by
  have z:0 ≤ (1:ℝ)/16:=by norm_num
  have p:=tp z u
  have m:=compare z (s:=1) (fun y hy => by nlinarith [hy.1,hy.2]) u
  have q:Real.log (bot (1/16) x / top (1/16) x) ≤ -x:=by
    rw [Real.log_div (bp z u).ne' p.ne']
    linarith
  have e:=(Real.log_le_iff_le_exp (div_pos (bp z u) p)).mp q
  rw [show (1+x/4)^2 = top (1/16) x by unfold top;ring,le_div_iff₀ p]
  rw [div_le_iff₀ p] at e
  linarith [show bot (1/16) x = top (1/16) x - x by unfold bot top;ring]
end Pade
end Tang
end
section
namespace Tang
namespace Pade
noncomputable def depth (x:ℝ):=x / (1+x/2)
lemma mono {x y:ℝ} (h:0 ≤ x) (e:x ≤ y):depth x ≤ depth y:=by
  have p:=h.trans e
  rw [depth,depth,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith
lemma endpoint {x:ℝ} (h:0 ≤ x) (e:x ≤ 1.049) :
    depth (1.002*x) ≤ 0.925*(1-Real.exp (-(1.35*x))):=by
  have l:=lower (show 1.35*x ∈ Icc (0:ℝ) 1.417 from ⟨by positivity,by linarith⟩)
  apply le_trans _ (mul_le_mul_of_nonneg_left l (by norm_num))
  unfold depth
  rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  have a:1.002*(1+1.35*x/2+(1.35*x)^2/12) ≤ 0.925*1.35*(1+1.002*x/2) :=
    by nlinarith
  linarith [mul_le_mul_of_nonneg_left a h]
lemma late {x y:ℝ} (h:0 ≤ x) (u:y ∈ Icc (0:ℝ) 1.417)
    (p:depth x ≤ 1.075*(1-Real.exp (-y))):0.92*x ≤ y:=by
  have e:=p.trans (mul_le_mul_of_nonneg_left (upper u) (by norm_num))
  have m:=u.1
  rw [depth,← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)] at e
  have b:1.075*0.92 ≤ (1+y/4)^2 - 1.075*y/2:=by nlinarith [sq_nonneg (y-0.3)]
  linarith [mul_le_mul_of_nonneg_left b h]
end Pade
end Tang
end
section
namespace Tang
open Slit Tang.Path
namespace Long
variable {n:ℕ} {p:ℂ[X]} {F g:ℂ → ℂ} {L v:ℝ} (D:Long n p F g L)
include D
open Pade
lemma rootRatio:radius L / n ≤ 1.049:=by
  rw [div_le_iff₀ D.toSpin.toInverse.pos]
  exact D.rn
lemma extent :
    depth (1.002*radius L / n) ≤ 1-(z p F (1.35 * radius L)).re:=by
  have a:=radiusPos D.highL
  have i:=(D.position (show 0 ≤ 1.35*radius L by positivity) le_rfl).1
  have b:=Pade.endpoint (div_nonneg a.le D.toSpin.toInverse.pos.le) D.rootRatio
  rw [slow,neg_div,mul_div_assoc] at i
  rw [mul_div_assoc]
  exact b.trans i
lemma timeBound {s:ℝ} (hs:0 ≤ s) (v0:0 ≤ v) (v1:v ≤ 1.35 * radius L)
    (e:1-(z p F v).re = depth (s/n)):0.92*s ≤ v:=by
  have h:=(D.position v0 v1).2
  rw [e,slow,neg_div] at h
  have u:=D.toSpin.toInverse.pos
  have b:=Pade.late (div_nonneg hs u.le)
    (show v/n ∈ Icc (0:ℝ) 1.417 from ⟨div_nonneg v0 u.le,D.level v1⟩) h
  rw [← mul_div_assoc,div_le_div_iff_of_pos_right u] at b
  exact b
lemma cross {s:ℝ} (hs:width L - 1 ≤ s) (hu:s ≤ 1.002 * radius L) :
    ∃ v ∈ Icc (0:ℝ) (1.35*radius L),0.92*s ≤ v ∧
        1-(z p F v).re = depth (s/n):=by
  have p0:=D.toSpin.toInverse.pos
  have u:0 ≤ s:=by unfold width at hs;linarith [D.highL]
  have m:=D.extent
  have k:depth (s/n) ≤ 1-(z p F (1.35 * radius L)).re :=
    (Pade.mono (div_nonneg u p0.le) (div_le_div_of_nonneg_right hu p0.le)).trans m
  have h:0 ≤ 1.35*radius L:=by have:=radiusPos D.highL; positivity
  have c:ContinuousOn (fun v => 1 - (z p F v).re) (Icc (0:ℝ) (1.35*radius L)) :=
    continuousOn_const.sub (Complex.continuous_re.comp_continuousOn
      (D.toSpin.pathC.mono (fun _ i => i.1)))
  have d:1-(z p F 0).re ≤ depth (s/n):=by
    rw [D.toSpin.pathZero,Complex.one_re,sub_self,depth]
    positivity
  obtain ⟨v,hv,e⟩:=intermediate_value_Icc h c ⟨d,k⟩
  exact ⟨v,hv,D.timeBound u hv.1 hv.2 e,e⟩
end Long
end Tang
end
section
namespace Tang
open Slit Tang.Path
namespace Long
variable {n:ℕ} {p:ℂ[X]} {F g:ℂ → ℂ} {L v:ℝ} (D:Long n p F g L)
include D
open Pade
lemma paySmall (h:0 ≤ v):pay n (y n g) 0 v ≤ kappa n g:=by
  unfold pay
  rw [← intervalIntegral.integral_Ioi_sub_Ioi D.toSpin.yPath.1 h,D.toSpin.yPath.2]
  exact (sub_le_self _ (tailNN _ _ _)).trans D.toSpin.ySmall.le
lemma heightSq (h:0 ≤ v):((n:ℝ) * |(z p F v).im|)^2 ≤
    4 * kappa n g * (n * (1-(z p F v).re)) + 4*kappa n g^2:=by
  have A:=D.toSpin.segmentCost le_rfl h
  rw [D.toSpin.pathZero,Complex.one_re] at A
  have u:n * ‖1-z p F v‖ ≤ n*(1-(z p F v).re)+2*kappa n g:=by
    linarith [D.paySmall h]
  have b:=pow_le_pow_left₀ (by positivity) u 2
  have c:=Slit.circleSq (1-z p F v)
  rw [Complex.sub_re,Complex.sub_im,Complex.one_re,Complex.one_im,zero_sub,neg_sq] at c
  rw [mul_pow,sq_abs]
  rw [mul_pow,← c] at b
  linarith
lemma height {s:ℝ} (hs:0 ≤ s) (hu:s ≤ 1.002*radius L) (hv:0 ≤ v)
    (e:1-(z p F v).re = depth (s/n)) :
    n * |(z p F v).im| ≤ 0.066:=by
  have p0:=D.toSpin.toInverse.pos
  have k:=D.toSpin.kPos
  have i:n * (1-(z p F v).re) ≤ 1.002*radius L:=by
    rw [e,depth,← mul_div_assoc,mul_div_cancel₀ _ p0.ne']
    exact (div_le_self hs (le_add_of_nonneg_right (by positivity))).trans hu
  have x:=mul_le_mul_of_nonneg_left i k.le
  have c:((n:ℝ) * |(z p F v).im|)^2 ≤ 0.066^2:=by
    linarith [D.heightSq hv,D.rk,pow_le_pow_left₀ k.le D.small 2]
  nlinarith
end Long
end Tang
end
end
section
open Set MeasureTheory MeasureTheory.Measure Metric Filter Topology Polynomial Erdos1044
open scoped Real
namespace Tang.Cayley.Transfer
open Tang.Slit
open scoped ComplexConjugate
variable {n:ℕ} {p:ℂ[X]} {F g:ℂ → ℂ} {L:ℝ} {u:Fin n → ℂ} {w:ℂ}
noncomputable def eps (p:ℂ[X]):=1-‖p.eval 0‖
noncomputable def rim (L:ℝ):=1.001 * radius L
structure Side (L:ℝ) (w:ℂ):Prop where
  low:width L-1 ≤ w.re
  high:w.re ≤ rim L
  slim:|w.im| ≤ 0.01
structure Data (n:ℕ) (p:ℂ[X]) (F:ℂ → ℂ) (L:ℝ) (u:Fin n → ℂ):Prop where
  inv:Inverse n p F
  large:16 ≤ L
  scale:radius L ≤ 1.049 * n
  small:(n:ℝ)^2 * eps p ≤ Real.exp (-1.2 * radius L)
  interior:Right n p F L
  root:∀ i,‖p.eval 0‖ ≤ ‖u i‖ ∧ ‖u i‖*‖p.eval 0‖ ≤ 1
  factor:∀ y:ℂ,Q p F y = ∏ i,(1-u i*y)
  leading:c n p F = ∏ i,-u i
lemma data (S:Spin n p F g) (hl:16 ≤ L) (hn:radius L ≤ 1.049 * n)
    (he:(n:ℝ)^2 * (1-‖p.eval 0‖) ≤ Real.exp (-1.2 * radius L)) (hi:Right n p F L) :
    ∃ u:Fin n → ℂ,Data n p F L u:=by
  obtain ⟨r,bound,h⟩:=factors S.good S.deg
  have e:p.eval 0 = ∏ i,-r i:=by rw [h,eval_prod];simp
  have lo (i:Fin n):‖p.eval 0‖ ≤ ‖r i‖:=by
    rw [e,← Finset.mul_prod_erase _ _ (Finset.mem_univ i),norm_mul,norm_neg]
    apply mul_le_of_le_one_right (norm_nonneg _)
    rw [norm_prod]
    exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun j _ => by simpa using bound j)
  have nz (i:Fin n):r i ≠ 0:=norm_pos_iff.mp
    ((norm_pos_iff.mpr S.toInverse.atZero).trans_le (lo i))
  refine ⟨fun i => F 0/r i,S.toInverse,hl,hn,he,hi,?_,?_,?_⟩
  · intro i
    rw [norm_div]
    have ri:=norm_pos_iff.mpr (nz i)
    constructor
    · rw [le_div_iff₀ ri]
      exact (mul_le_of_le_one_right (norm_nonneg _) (bound i)).trans S.toInverse.leRoot
    rw [div_mul_eq_mul_div,div_le_one ri]
    exact (mul_le_of_le_one_left (norm_nonneg _) S.toInverse.leOne).trans (lo i)
  · intro y
    rw [Q,e,h,eval_prod,← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [eval_sub,eval_X,eval_C]
    have:=nz i
    field_simp
    ring
  · rw [c,e]
    simp_rw [show ∀ i:Fin n,-(F 0/r i) = F 0/(-r i) from fun i => by rw [div_neg]]
    rw [Finset.prod_div_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
namespace Data
variable (D:Data n p F L u)
include D
lemma rimLarge:10400 ≤ rim L:=by unfold rim radius;linarith [D.large]
lemma radLarge:10400 ≤ radius L:=by unfold radius;linarith [D.large]
lemma rimBound:rim L ≤ 1.051*n:=by unfold rim;linarith [D.scale,D.inv.pos]
lemma nLarge:(9000:ℝ) ≤ n:=by linarith [D.scale,D.radLarge]
lemma epsNN:0 ≤ eps p:=sub_nonneg.mpr D.inv.pUpper
lemma epsTiny:(n:ℝ)^2 * eps p ≤ 0.000001:=by
  refine D.small.trans ?_
  rw [neg_mul,Real.exp_neg,inv_le_iff_one_le_mul₀ (by positivity)]
  have x:12000 ≤ 1.2 * radius L:=by linarith [D.radLarge]
  nlinarith [Real.quadratic_le_exp_of_nonneg (show 0 ≤ 1.2 * radius L by linarith)]
lemma epsLinear:n * eps p ≤ 0.000001:=by
  have b:(n:ℝ) ≤ (n:ℝ)^2:=by nlinarith [D.nLarge]
  exact (mul_le_mul_of_nonneg_right b D.epsNN).trans D.epsTiny
lemma pLow:0.999 ≤ ‖p.eval 0‖:=by
  have v:=mul_le_mul_of_nonneg_right (show (1:ℝ) ≤ n by linarith [D.nLarge]) D.epsNN
  have w:=D.epsLinear
  unfold eps at v w
  linarith
lemma rootHi (i:Fin n):‖u i‖ ≤ 1+2*eps p:=by
  have a:=(D.root i).2
  have b:=D.pLow
  have t:‖u i‖ ≤ 2:=by nlinarith [norm_nonneg (u i)]
  unfold eps
  nlinarith [D.inv.pUpper]
lemma rootAbs (i:Fin n):|1-‖u i‖^2| ≤ 6*eps p:=by
  have h:=D.rootHi i
  have l:=D.pLow
  have b:=(D.root i).1
  have e:=D.inv.pUpper
  unfold eps at *
  apply abs_le.mpr
  constructor <;> nlinarith
lemma nz (i:Fin n):u i ≠ 0 :=
  norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) (D.pLow.trans (D.root i).1))
lemma rootFlip (i:Fin n):‖u i-(conj (u i))⁻¹‖ ≤ 12*eps p:=by
  have h:0.999 ≤ ‖u i‖:=D.pLow.trans (D.root i).1
  apply le_of_mul_le_mul_right _ (show 0 < ‖u i‖ by linarith)
  have e:‖u i-(conj (u i))⁻¹‖ * ‖u i‖ = ‖(u i-(conj (u i))⁻¹)*conj (u i)‖:=by
    rw [norm_mul,RCLike.norm_conj]
  rw [e]
  have nz':conj (u i) ≠ 0:=by exact (map_ne_zero_iff _ (starRingEnd ℂ).injective).mpr (D.nz i)
  rw [sub_mul,inv_mul_cancel₀ nz',Complex.mul_conj',←Complex.ofReal_pow,
    ←Complex.ofReal_one,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,abs_sub_comm]
  nlinarith [D.rootAbs i,D.epsNN]
lemma leadBound:‖c n p F‖ ≤ 1.1:=by
  rw [c,norm_div,norm_pow,div_le_iff₀ (norm_pos_iff.mpr D.inv.atZero)]
  linarith [pow_le_one₀ (norm_nonneg _) D.inv.leOne (n:=n),D.pLow]
end Data
end Tang.Cayley.Transfer
namespace Tang.Cayley.Transfer
open Tang.Slit
open scoped ComplexConjugate
variable {n:ℕ} {p:ℂ[X]} {F g:ℂ → ℂ} {L:ℝ} {u:Fin n → ℂ} {w:ℂ}
lemma basePow (hn:0 < (n:ℝ)) {z:ℂ} {t:ℝ} (h:‖z‖ ≤ 1+t/(2*n)) :
    ‖z‖^n ≤ Real.exp (t/2):=by
  have e:1+t/(2*n) ≤ Real.exp (t/(2*n)):=by rw [add_comm];exact Real.add_one_le_exp _
  refine (pow_le_pow_left₀ (norm_nonneg _) (h.trans e) n).trans_eq ?_
  rw [←Real.exp_natCast_mul,show n*(t/(2*n))=t/2 by field_simp]
lemma smallExp:Real.exp 0.005 ≤ 1.1 :=
  (Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)).trans (by norm_num)
lemma realA (n:ℕ) (z:ℂ):(a n z).re = 1 + z.re/(2*n):=by
  rw [a,Complex.add_re,Complex.one_re,show 2*(n:ℂ)=((2*n:ℝ):ℂ) by push_cast;rfl,
    Complex.div_ofReal_re]
lemma normA (n:ℕ) (z:ℂ):‖a n z‖ ≤ 1+‖z‖/(2*n):=by
  simpa [a,norm_div,norm_mul] using norm_add_le (1:ℂ) (z/(2*n))
lemma normB (n:ℕ) (z:ℂ):‖b n z‖ ≤ 1+‖z‖/(2*n):=by
  simpa [b,norm_div,norm_mul] using norm_sub_le (1:ℂ) (z/(2*n))
namespace Data
variable (D:Data n p F L u)
include D
lemma sideLow (h:Side L w):111 ≤ w.re:=by
  have v:=h.low
  unfold width at v
  linarith [D.large]
lemma sideHigh (h:Side L w):w.re ≤ 1.051*n:=h.high.trans D.rimBound
lemma sideA (h:Side L w):1 ≤ ‖a n w‖:=by
  apply le_trans _ (Complex.re_le_norm _)
  rw [realA]
  exact le_add_of_nonneg_right (div_nonneg (by linarith [D.sideLow h]) (by positivity))
lemma sideB (h:Side L w):‖b n w‖ ≤ 1+(-w.re+0.01)/(2*n):=by
  have np:=D.inv.pos
  have m:=Complex.norm_le_abs_re_add_abs_im (b n w)
  rw [b,Complex.sub_re,Complex.sub_im,Complex.one_re,Complex.one_im,
    show 2*(n:ℂ)=((2*n:ℝ):ℂ) by push_cast;rfl,Complex.div_ofReal_re,Complex.div_ofReal_im] at m
  have v:w.re/(2*n) ≤ 1:=(div_le_one (by positivity)).mpr (by linarith [D.sideHigh h])
  rw [abs_of_nonneg (sub_nonneg.mpr v),zero_sub,abs_neg,abs_div,abs_of_pos (by positivity:(0:ℝ)<2*n)] at m
  rw [b,show 2*(n:ℂ)=((2*n:ℝ):ℂ) by push_cast;rfl]
  refine m.trans ?_
  rw [add_div,neg_div]
  linarith [div_le_div_of_nonneg_right h.slim (show (0:ℝ) ≤ 2*n by positivity)]
lemma sideZ (h:Side L w):‖Z n w‖ ≤ 1-50/(n:ℝ):=by
  have np:=D.inv.pos
  rw [Z,norm_div]
  refine (div_le_self (norm_nonneg _) (D.sideA h)).trans ((D.sideB h).trans ?_)
  field_simp
  linarith [D.sideLow h]
lemma sidePowers (h:Side L w) :
    ‖a n w‖^n ≤ 1.1*Real.exp (w.re/2) ∧ ‖b n w‖^n ≤ 1.1*Real.exp (-w.re/2):=by
  have p:0 ≤ w.re:=by linarith [D.sideLow h]
  have t:=Complex.norm_le_abs_re_add_abs_im w
  rw [abs_of_nonneg p] at t
  have e:‖a n w‖ ≤ 1+(w.re+0.01)/(2*n):=by
    refine (normA n w).trans ?_
    gcongr
    linarith [h.slim]
  constructor
  · refine (basePow D.inv.pos e).trans ?_
    rw [show (w.re+0.01)/2=0.005+w.re/2 by ring,Real.exp_add]
    exact mul_le_mul_of_nonneg_right smallExp (Real.exp_pos _).le
  · refine (basePow D.inv.pos (D.sideB h)).trans ?_
    rw [show (-w.re+0.01)/2=0.005+ -w.re/2 by ring,Real.exp_add]
    exact mul_le_mul_of_nonneg_right smallExp (Real.exp_pos _).le
lemma sideDen (h:Side L w) (i:Fin n):1/(n:ℝ) ≤ ‖1-u i*Z n w‖:=by
  have np:=D.inv.pos
  have l:=D.sideZ h
  have m:‖Z n w‖ ≤ 1:=l.trans (sub_le_self _ (by positivity))
  have b:=mul_le_mul_of_nonneg_right (D.rootHi i) (norm_nonneg (Z n w))
  have e:=mul_le_mul_of_nonneg_left m D.epsNN
  have y:eps p ≤ 1/n:=by
    rw [le_div_iff₀ np,mul_comm]
    linarith [D.epsLinear]
  rw [show 50/(n:ℝ)=50*(1/n) by ring] at l
  apply le_trans _ (norm_sub_norm_le _ _)
  rw [norm_one,norm_mul]
  linarith [show (0:ℝ) ≤ 1/n by positivity]
lemma right (h:Side L w):‖1-Q p F (Z n w)‖ ≤ 6*Real.exp (-0.92*w.re) :=
  D.interior w h.low (h.high.trans (by unfold rim;linarith [D.radLarge])) h.slim
lemma rightNorm (h:Side L w):‖Q p F (Z n w)‖ ≤ 2:=by
  have u:=D.right h
  have a:6*Real.exp (-0.92*w.re) ≤ 1:=by
    rw [neg_mul,Real.exp_neg,←div_eq_mul_inv,div_le_one (Real.exp_pos _)]
    linarith [Real.add_one_le_exp (0.92*w.re),D.sideLow h]
  have e:=norm_sub_norm_le (Q p F (Z n w)) 1
  rw [norm_one,norm_sub_rev] at e
  linarith
end Data
end Tang.Cayley.Transfer
namespace Tang.Cayley.Transfer
open Tang.Slit
open scoped ComplexConjugate
variable {n:ℕ} {p:ℂ[X]} {F g:ℂ → ℂ} {L:ℝ} {u:Fin n → ℂ} {w:ℂ}
noncomputable def flipQ {n:ℕ} (u:Fin n → ℂ) (z:ℂ) :=
  ∏ i,(1-(conj (u i))⁻¹*z)
noncomputable def rel {n:ℕ} (u:Fin n → ℂ) (z:ℂ) (i:Fin n) :=
  (u i-(conj (u i))⁻¹)*z/(1-u i*z)
lemma tiny_prod {f:Fin n → ℂ} {s:ℝ} (s₀:0 ≤ s) (s₁:s ≤ 1)
    (h:∀ i,‖f i‖ ≤ s/n) (hn:0 < (n:ℝ)) :
    ‖(∏ i,(1+f i))-1‖ ≤ 2*s:=by
  have e:(∑ i,‖f i‖) ≤ s:=by
    refine (Finset.sum_le_sum (fun i _ => h i)).trans_eq ?_
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_div_cancel₀ _ hn.ne']
  have b:=Real.abs_exp_sub_one_le (show |s| ≤ 1 by rw [abs_of_nonneg s₀];exact s₁)
  rw [abs_of_nonneg s₀] at b
  exact (Finset.univ.norm_prod_one_add_sub_one_le f).trans
      ((sub_le_sub_right (Real.exp_le_exp.mpr e) 1).trans ((le_abs_self _).trans b))
namespace Data
variable (D:Data n p F L u)
include D
lemma den_ne (h:Side L w) (i:Fin n):1-u i*Z n w ≠ 0 :=
  norm_pos_iff.mp ((one_div_pos.mpr D.inv.pos).trans_le (D.sideDen h i))
lemma rel_bound (h:Side L w) (i:Fin n) :
    ‖rel u (Z n w) i‖ ≤ 12*((n:ℝ)^2*eps p)/n:=by
  have np:=D.inv.pos
  have a:‖Z n w‖ ≤ 1:=(D.sideZ h).trans (sub_le_self _ (by positivity))
  rw [rel,norm_div,norm_mul]
  have b:=(mul_le_of_le_one_right (norm_nonneg _) a).trans (D.rootFlip i)
  have p₀:=D.epsNN
  refine (div_le_div₀ (by positivity) b (by positivity) (D.sideDen h i)).trans_eq ?_
  field_simp
lemma rel_eq (h:Side L w) :
    flipQ u (Z n w) = (∏ i,(1+rel u (Z n w) i))*Q p F (Z n w):=by
  rw [D.factor,← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [rel,add_mul,div_mul_cancel₀ _ (D.den_ne h i)]
  ring
lemma flip_diff (h:Side L w) :
    ‖flipQ u (Z n w)-Q p F (Z n w)‖ ≤ Real.exp (-0.92*w.re):=by
  let s:=12*((n:ℝ)^2*eps p)
  have p₀:=D.epsNN
  have m:=tiny_prod (show 0 ≤ s by unfold s;positivity)
    (show s ≤ 1 by unfold s;linarith [D.epsTiny]) (D.rel_bound h) D.inv.pos
  rw [D.rel_eq h,←sub_one_mul,norm_mul]
  refine (mul_le_mul m (D.rightNorm h) (norm_nonneg _) (by unfold s; positivity)).trans ?_
  have e:48 ≤ Real.exp (-0.92*w.re - (-1.2*radius L)):=by
    have u₀:=h.high
    unfold rim at u₀
    linarith [D.radLarge,Real.add_one_le_exp (-0.92*w.re - (-1.2*radius L))]
  rw [Real.exp_sub,le_div_iff₀ (Real.exp_pos _)] at e
  unfold s
  linarith [D.small]
lemma flip_error (h:Side L w):‖flipQ u (Z n w)-1‖ ≤ 7*Real.exp (-0.92*w.re):=by
  have e:=D.right h
  rw [norm_sub_rev] at e
  exact (norm_sub_le_norm_sub_add_norm_sub _ (Q p F (Z n w)) _).trans
    (by linarith [D.flip_diff h])
end Data
end Tang.Cayley.Transfer
namespace Tang.Cayley.Transfer
open Tang.Slit
open scoped ComplexConjugate
variable {n:ℕ} {p:ℂ[X]} {F g:ℂ → ℂ} {L:ℝ} {u:Fin n → ℂ} {w:ℂ}
noncomputable def T (n:ℕ) (p:ℂ[X]) (F:ℂ → ℂ) (w:ℂ) :=
  a n w ^ n * Q p F (Z n w)
noncomputable def line (n:ℕ) (d w:ℂ):=(1-d) + ((1+d)/(2*n))*w
lemma line_eq (n:ℕ) (d w:ℂ):line n d w = a n w - d*b n w:=by
  unfold line a b
  ring
lemma line_scaled (n:ℕ) (d w:ℂ) (ha:a n w ≠ 0) :
    line n d w = a n w * (1-d * Z n w):=by
  rw [line_eq,Z]
  field_simp
lemma flipA (n:ℕ) (w:ℂ):a n (-conj w) = conj (b n w):=by
  simp [a,b,neg_div,sub_eq_add_neg,map_ofNat]
lemma flipB (n:ℕ) (w:ℂ):b n (-conj w) = conj (a n w):=by
  simp [a,b,neg_div,map_ofNat]
lemma line_flip (n:ℕ) {d:ℂ} (hd:d ≠ 0) (w:ℂ) (ha:a n w ≠ 0) :
    line n d (-conj w) = -d * conj (a n w * (1-(conj d)⁻¹ * Z n w)):=by
  rw [line_eq,flipA,flipB,←line_scaled n _ _ ha,line_eq]
  simp only [map_sub,map_mul,map_inv₀,starRingEnd_self_apply]
  field_simp
  ring
namespace Data
variable (D:Data n p F L u)
include D
lemma expand (h:a n w ≠ 0):T n p F w = ∏ i,line n (u i) w:=by
  simp_rw [line_scaled n _ _ h]
  rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin,T,D.factor]
lemma side_ne (h:Side L w):a n w ≠ 0:=norm_pos_iff.mp (zero_lt_one.trans_le (D.sideA h))
lemma side_bn (h:Side L w):b n w ≠ 0:=by
  have m:=Complex.norm_le_abs_re_add_abs_im w
  rw [abs_of_pos (by linarith [D.sideLow h]:0 < w.re)] at m
  have l:‖-conj w‖ < 2*(n:ℝ):=by
    rw [norm_neg,RCLike.norm_conj]
    linarith [h.slim,D.sideHigh h,D.nLarge]
  have q:=nonzeroA l
  rw [flipA] at q
  exact fun e => q (by rw [e,map_zero])
lemma reflect (h:Side L w):T n p F (-conj w) =
    c n p F * conj (a n w ^ n * flipQ u (Z n w)):=by
  have h₁:a n (-conj w) ≠ 0:=by
    rw [flipA]
    exact (map_ne_zero_iff _ (starRingEnd ℂ).injective).mpr (D.side_bn h)
  have e:(∏ _i:Fin n,a n w) = a n w ^ n:=by simp
  rw [D.expand h₁,D.leading,flipQ,←e,←Finset.prod_mul_distrib,_root_.map_prod,
    ←Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => line_flip _ (D.nz i) _ (D.side_ne h)
lemma smallB (h:Side L w):‖b n w‖^n ≤ 1.1*Real.exp (-0.42*w.re):=by
  refine (D.sidePowers h).2.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num))
  linarith [D.sideLow h]
lemma smallA (h:Side L w) {y:ℂ} (he:‖y-1‖ ≤ 7*Real.exp (-0.92*w.re)) :
    ‖a n w ^ n * (y-1)‖ ≤ 7.7 * Real.exp (-0.42*w.re):=by
  rw [norm_mul,norm_pow]
  refine (mul_le_mul (D.sidePowers h).1 he (norm_nonneg _) (by positivity)).trans_eq ?_
  rw [mul_mul_mul_comm,←Real.exp_add,show w.re/2+ -0.92*w.re= -0.42*w.re by ring]
  ring
lemma bound_pos (h:Side L w):‖B n p F w‖ ≤ 14 * Real.exp (-0.42*w.re):=by
  have e:=D.right h
  rw [norm_sub_rev] at e
  have q:=D.smallA h (show ‖Q p F (Z n w)-1‖ ≤ 7*Real.exp (-0.92*w.re) by
    linarith [Real.exp_pos (-0.92*w.re)])
  have r:‖c n p F * b n w^n‖ ≤ 1.1*(1.1*Real.exp (-0.42*w.re)):=by
    rw [norm_mul,norm_pow]
    exact mul_le_mul D.leadBound (D.smallB h) (by positivity) (by norm_num)
  rw [B,← mul_sub_one]
  exact (norm_sub_le _ _).trans (by linarith [Real.exp_pos (-0.42*w.re)])
lemma bound_neg (h:Side L w):‖B n p F (-conj w)‖ ≤ 14 * Real.exp (-0.42*w.re):=by
  have e:B n p F (-conj w) = c n p F * conj (a n w ^ n * (flipQ u (Z n w)-1)) -
      conj (b n w)^n:=by
    change T n p F (-conj w) - a n (-conj w)^n - c n p F * b n (-conj w)^n = _
    rw [D.reflect h,flipA,flipB]
    simp only [map_mul,map_pow,map_sub,map_one]
    ring
  rw [e]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul,RCLike.norm_conj,norm_pow,RCLike.norm_conj]
  have b:=mul_le_mul D.leadBound (D.smallA h (D.flip_error h)) (norm_nonneg _) (by norm_num)
  linarith [D.smallB h,Real.exp_pos (-0.42*w.re)]
lemma both (hl:width L-1 ≤ |w.re|) (hu:|w.re| ≤ rim L) (hi:|w.im| ≤ 0.01) :
    ‖B n p F w‖ ≤ 14*Real.exp (-0.42*|w.re|):=by
  rcases le_total 0 w.re with h|h
  · rw [abs_of_nonneg h] at hl hu ⊢
    exact D.bound_pos ⟨hl,hu,hi⟩
  rw [abs_of_nonpos h] at hl hu ⊢
  have m:Side L (-conj w):=⟨by simpa using hl,by simpa using hu,by simpa using hi⟩
  simpa using D.bound_neg m
end Data
end Tang.Cayley.Transfer
namespace Tang.Cayley.Transfer
open Tang.Slit
open scoped ComplexConjugate
variable {n:ℕ} {p:ℂ[X]} {F g:ℂ → ℂ} {L:ℝ} {u:Fin n → ℂ} {w:ℂ}
noncomputable def U (n:ℕ) (p:ℂ[X]) (F:ℂ → ℂ) (w:ℂ):=Q p F (Z n w)
lemma diffU (h:‖w‖ < 2*(n:ℝ)):DifferentiableAt ℂ (U n p F) w:=by
  have u:DifferentiableAt ℂ (a n) w:=by unfold a;fun_prop
  have v:DifferentiableAt ℂ (b n) w:=by unfold b;fun_prop
  have z:DifferentiableAt ℂ (Z n) w:=v.div u (nonzeroA h)
  exact (p.differentiableAt.comp w (z.const_mul (F 0))).div_const _
lemma real_log (n:ℕ) (r:ℝ):(logDeriv (a n) (r:ℂ)).im = 0:=by
  have d:HasDerivAt (a n) (1/(2*n:ℂ)) (r:ℂ) :=
    ((hasDerivAt_id' (r:ℂ)).div_const _).const_add _
  have e:(1:ℂ)/(2*n)/a n r = ((1/(2*n)/(1+r/(2*n)):ℝ):ℂ):=by
    unfold a
    push_cast
    rfl
  rw [logDeriv_apply,d.deriv,e,Complex.ofReal_im]
namespace Data
variable (D:Data n p F L u)
include D
lemma tip:Side L (rim L:ℂ):=by
  refine ⟨?_,by simp,by norm_num⟩
  rw [Complex.ofReal_re]
  unfold width rim radius
  linarith [D.large]
lemma tip_lt:‖(rim L:ℂ)‖ < 2*(n:ℝ):=by
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by linarith [D.rimLarge]:0 ≤ rim L)]
  linarith [D.rimBound,D.nLarge]
lemma near_tip (h:‖w-(rim L:ℂ)‖ ≤ 0.005) :
    ‖U n p F w - 1‖ ≤ 0.0000002:=by
  have x:=(Complex.abs_re_le_norm _).trans h
  have y:=(Complex.abs_im_le_norm _).trans h
  rw [Complex.sub_re,Complex.ofReal_re,abs_le] at x
  rw [Complex.sub_im,Complex.ofReal_im,sub_zero] at y
  have b:10000 ≤ w.re:=by linarith [D.rimLarge,x.1]
  have s:width L-1 ≤ w.re:=by
    have a:=D.large
    unfold width
    unfold rim radius at x
    linarith [x.1]
  have u₁:w.re ≤ 1.002*radius L:=by
    unfold rim at x
    linarith [x.2,D.radLarge]
  rw [U,norm_sub_rev]
  refine (D.interior w s u₁ (by linarith)).trans ?_
  rw [neg_mul,Real.exp_neg,←div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _)]
  have r:9200 ≤ 0.92*w.re:=by linarith
  nlinarith [Real.quadratic_le_exp_of_nonneg (show 0 ≤ 0.92*w.re by linarith)]
lemma tip_slope:‖deriv (U n p F) (rim L:ℂ)‖ ≤ 0.00004:=by
  have b:DiffContOnCl ℂ (fun w => U n p F w-1) (ball (rim L:ℂ) 0.005):=by
    apply DifferentiableOn.diffContOnCl
    intro z hz
    have h:=mem_closedBall_iff_norm.mp (closure_ball_subset_closedBall hz)
    have m:=norm_sub_norm_le z (rim L:ℂ)
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by linarith [D.rimLarge]:0 ≤ rim L)] at m
    exact ((diffU (p:=p) (F:=F) (show ‖z‖ < 2*(n:ℝ) by
      linarith [D.rimBound,D.nLarge])).sub_const _).differentiableWithinAt
  have t:=Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by norm_num:(0:ℝ) < 0.005) b
    (fun _ hz => D.near_tip (mem_sphere_iff_norm.mp hz).le)
  rw [deriv_sub_const] at t
  linarith
lemma slope:|(logDeriv (T n p F) (rim L:ℂ)).im| ≤ 0.0001:=by
  have low:1/2 ≤ ‖U n p F (rim L:ℂ)‖:=by
    have h:=norm_sub_norm_le (1:ℂ) (U n p F (rim L:ℂ))
    rw [norm_one,norm_sub_rev] at h
    linarith [D.near_tip (w:=(rim L:ℂ)) (by norm_num)]
  have m:=norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) low)
  have da:DifferentiableAt ℂ (a n) (rim L:ℂ):=by unfold a;fun_prop
  change |(logDeriv ((fun z => (a n z)^n) * U n p F) (rim L:ℂ)).im| ≤ _
  rw [logDeriv_mul (f:=fun z => (a n z)^n) (g:=U n p F) (rim L:ℂ) (pow_ne_zero n (D.side_ne D.tip)) m (da.pow _) (diffU D.tip_lt),
    logDeriv_fun_pow da,Complex.add_im,Complex.mul_im,real_log]
  simp only [Complex.natCast_im,mul_zero,zero_mul,zero_add]
  refine (Complex.abs_im_le_norm _).trans ?_
  rw [logDeriv_apply,norm_div,div_le_iff₀ (by linarith)]
  linarith [D.tip_slope]
end Data
end Tang.Cayley.Transfer
namespace Tang.Cayley.Transfer
open Tang.Slit
open scoped ComplexConjugate
variable {n:ℕ} {p:ℂ[X]} {F g:ℂ → ℂ} {L:ℝ} {u:Fin n → ℂ} {w:ℂ}
lemma mul_div_im (x y:ℂ) (hy:y ≠ 0) :
    (x/y).im * ‖y‖^2 = x.im*y.re-x.re*y.im:=by
  rw [Complex.div_im,Complex.sq_norm,←sub_div,div_mul_cancel₀ _ (mt Complex.normSq_eq_zero.mp hy)]
set_option maxHeartbeats 500000 in
lemma affine_delta (A C:ℂ) {r:ℝ} (hw:‖w‖ = r) (hn:A+C*r ≠ 0) :
    ‖A+C*w‖^2-‖A+C*r‖^2 =
      2*(conj A*C).re*(w.re-r)-2*w.im*((C/(A+C*r)).im*‖A+C*r‖^2):=by
  have e:=circleSq w
  rw [hw] at e
  rw [mul_div_im C _ hn]
  simp only [←circleSq,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,
    Complex.ofReal_re,Complex.ofReal_im,Complex.conj_re,Complex.conj_im]
  linear_combination (C.re^2+C.im^2)*e
lemma real_coeff (n:ℕ) (q:ℂ) :
    (conj (1-q)*((1+q)/(2*n))).re = (1-‖q‖^2)/(2*n):=by
  rw [←mul_div_assoc,show 2*(n:ℂ)=((2*n:ℝ):ℂ) by push_cast;rfl,Complex.div_ofReal_re]
  simp only [map_sub,map_one,Complex.mul_re,Complex.add_re,Complex.add_im,Complex.sub_re,
    Complex.sub_im,Complex.one_im,Complex.one_re,Complex.conj_re,Complex.conj_im,←circleSq]
  ring
noncomputable def slopeLine (n:ℕ) (q z:ℂ):=((1+q)/(2*n))/line n q z
lemma derivLine (n:ℕ) (q z:ℂ) :
    HasDerivAt (line n q) ((1+q)/(2*n)) z:=by
  unfold line
  simpa only [mul_one] using
    (((hasDerivAt_id' z).const_mul ((1+q)/(2*n))).const_add (1-q))
namespace Data
variable (D:Data n p F L u)
include D
lemma tipDen (i:Fin n):1/(n:ℝ) ≤ ‖line n (u i) (rim L)‖:=by
  rw [line_scaled _ _ _ (D.side_ne D.tip),norm_mul]
  exact (D.sideDen D.tip i).trans <| le_mul_of_one_le_left (norm_nonneg _) (D.sideA D.tip)
lemma tip_nz (i:Fin n):line n (u i) (rim L) ≠ 0 :=
  norm_pos_iff.mp ((one_div_pos.mpr D.inv.pos).trans_le (D.tipDen i))
lemma slope_sum:|∑ i,(slopeLine n (u i) (rim L)).im| ≤ 0.0001:=by
  have eq:T n p F =ᶠ[𝓝 (rim L:ℂ)] (fun z => ∏ i,line n (u i) z):=by
    filter_upwards [isOpen_lt continuous_norm continuous_const |>.mem_nhds D.tip_lt] with z hz
    exact D.expand (nonzeroA hz)
  have h:logDeriv (T n p F) (rim L:ℂ) = ∑ i,slopeLine n (u i) (rim L):=by
    have m:=logDeriv_prod (s:=Finset.univ) (f:=fun i => line n (u i))
      (fun i _ => D.tip_nz i) (fun i _ => (derivLine _ _ _).differentiableAt)
    rw [← show (∑ i,logDeriv (line n (u i)) (rim L:ℂ)) = ∑ i,slopeLine n (u i) (rim L)
      from Finset.sum_congr rfl fun i _ => by rw [logDeriv_apply,(derivLine _ _ _).deriv,slopeLine]]
    rw [←m,logDeriv_apply,logDeriv_apply,eq.deriv_eq,eq.eq_of_nhds,show (∏ i, line n (u i)) = (fun z => ∏ i, line n (u i) z) by funext z; rw [Finset.prod_apply]]
  rw [←Complex.im_sum,←h]
  exact D.slope
lemma line_growth (i:Fin n) (hw:‖w‖ = rim L) :
    ‖line n (u i) w‖^2 ≤ ‖line n (u i) (rim L)‖^2 *
      Real.exp (12*n*eps p*rim L - 2*w.im*(slopeLine n (u i) (rim L)).im):=by
  let q:=u i
  let r:=rim L
  have np:=D.inv.pos
  have rp:0 < r:=by unfold r;linarith [D.rimLarge]
  have en:=D.epsNN
  have b:|w.re-r| ≤ 2*r:=by
    have m:=(Complex.abs_re_le_norm w).trans_eq hw
    change |w.re| ≤ r at m
    exact abs_le.mpr ⟨by linarith [abs_le.mp m |>.1],by linarith [abs_le.mp m |>.2]⟩
  have t:2*((1-‖q‖^2)/(2*n))*(w.re-r) ≤
      (12*n*eps p*r) * ‖line n q r‖^2:=by
    calc
      _ ≤ 2*(6*eps p/(2*n))*(2*r):=by
        apply le_trans (le_abs_self _)
        rw [abs_mul,abs_mul,abs_div,abs_of_pos (by norm_num:(0:ℝ)<2),
          abs_of_pos (by positivity:(0:ℝ)<2*n)]
        gcongr
        exact D.rootAbs i
      _ = (12*n*eps p*r)*(1/(n:ℝ))^2:=by field_simp;ring
      _ ≤ _:=mul_le_mul_of_nonneg_left (pow_le_pow_left₀
        (one_div_pos.mpr np).le (D.tipDen i) 2) (by positivity)
  have e:=affine_delta (1-q) ((1+q)/(2*n)) hw (D.tip_nz i)
  rw [real_coeff] at e
  change ‖line n q w‖^2-‖line n q r‖^2 =
    2*((1-‖q‖^2)/(2*n))*(w.re-r) - 2*w.im*((slopeLine n q r).im*‖line n q r‖^2) at e
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (sq_nonneg _))
  change ‖line n q w‖^2 ≤ ‖line n q r‖^2 * (12*n*eps p*r - 2*w.im*(slopeLine n q r).im + 1)
  linarith
end Data
end Tang.Cayley.Transfer
namespace Tang.Cayley.Transfer
open Tang.Slit
open scoped ComplexConjugate
variable {n:ℕ} {p:ℂ[X]} {F g:ℂ → ℂ} {L:ℝ} {u:Fin n → ℂ} {w:ℂ}
namespace Data
variable (D:Data n p F L u)
include D
lemma circle_cost (hw:‖w‖ = rim L) :
    (∑ i,(12*n*eps p*rim L-2*w.im*(slopeLine n (u i) (rim L)).im)) ≤
      0.002*rim L:=by
  have p₀:0 < rim L:=by linarith [D.rimLarge]
  have t:=mul_le_mul ((Complex.abs_im_le_norm w).trans_eq hw) D.slope_sum
    (abs_nonneg _) p₀.le
  rw [←abs_mul,abs_le] at t
  rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,←Finset.mul_sum]
  linarith [mul_le_mul_of_nonneg_right D.epsTiny p₀.le,t.1]
lemma circle_growth (hw:‖w‖ = rim L) :
    ‖T n p F w‖ ≤ ‖T n p F (rim L)‖ * Real.exp (0.001*rim L):=by
  have h:a n w ≠ 0:=nonzeroA (by linarith [D.rimBound,D.nLarge])
  have v:=Finset.prod_le_prod₀ (s:=Finset.univ)
    (fun i _ => sq_nonneg ‖line n (u i) w‖) (fun i _ => D.line_growth i hw)
  rw [Finset.prod_pow,Finset.prod_mul_distrib,Finset.prod_pow,←Real.exp_sum] at v
  apply le_of_pow_le_pow_left₀ (show (2:ℕ) ≠ 0 by decide) (by positivity)
  rw [D.expand h,D.expand (D.side_ne D.tip),norm_prod,norm_prod,mul_pow,
    sq (Real.exp _),←Real.exp_add,show 0.001*rim L + 0.001*rim L = 0.002*rim L by ring]
  exact v.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (D.circle_cost hw)) (sq_nonneg _))
lemma circle_T (hw:‖w‖ = rim L) :
    ‖T n p F w‖ ≤ 2 * Real.exp (0.501 * rim L):=by
  have rp:0 < rim L:=by linarith [D.rimLarge]
  have a₁:=normA n (rim L:ℂ)
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos rp] at a₁
  have b₁:=mul_le_mul (basePow D.inv.pos a₁) (D.rightNorm D.tip)
    (norm_nonneg _) (by positivity)
  refine (D.circle_growth hw).trans ?_
  rw [T,norm_mul,norm_pow]
  refine (mul_le_mul_of_nonneg_right b₁ (Real.exp_pos _).le).trans_eq ?_
  rw [mul_comm _ 2,mul_assoc,←Real.exp_add,show rim L / 2 + 0.001 * rim L = 0.501*rim L by ring]
lemma circle_B (hw:‖w‖ = rim L) :
    ‖B n p F w‖ ≤ Real.exp (0.51*radius L):=by
  have ea:‖a n w^n‖ ≤ Real.exp (0.501*rim L):=by
    rw [norm_pow]
    exact (basePow D.inv.pos (normA _ _)).trans (Real.exp_le_exp.mpr (by linarith [D.rimLarge]))
  have eb:‖b n w^n‖ ≤ Real.exp (0.501*rim L):=by
    rw [norm_pow]
    exact (basePow D.inv.pos (normB _ _)).trans (Real.exp_le_exp.mpr (by linarith [D.rimLarge]))
  have e:5*Real.exp (0.501*rim L) ≤ Real.exp (0.51*radius L):=by
    rw [←le_div_iff₀ (Real.exp_pos _),←Real.exp_sub]
    apply le_trans _ (Real.add_one_le_exp _)
    unfold rim
    linarith [D.radLarge]
  change ‖T n p F w-a n w^n-c n p F*b n w^n‖ ≤ _
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul]
  linarith [D.circle_T hw,norm_sub_le (T n p F w) (a n w^n),
    mul_le_mul D.leadBound eb (norm_nonneg _) (by norm_num),Real.exp_pos (0.501*rim L)]
lemma disk_B (hw:‖w‖ ≤ rim L) :
    ‖B n p F w‖ ≤ Real.exp (0.51*radius L):=by
  have rp:0 < rim L:=by linarith [D.rimLarge]
  have d:DiffContOnCl ℂ (B n p F) (ball (0:ℂ) (rim L)):=by
    apply DifferentiableOn.diffContOnCl
    intro z hz
    have r:=mem_closedBall_zero_iff.mp (closure_ball_subset_closedBall hz)
    exact (diffB (by linarith [D.rimBound,D.nLarge]:‖z‖ < 2*(n:ℝ))).differentiableWithinAt
  have m:w ∈ closure (ball (0:ℂ) (rim L)):=by
    rw [closure_ball _ rp.ne',mem_closedBall_zero_iff]
    exact hw
  exact Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball d
    (fun z hz => D.circle_B (mem_sphere_zero_iff_norm.mp (frontier_ball_subset_sphere hz))) m
end Data
end Tang.Cayley.Transfer
namespace Tang.Cayley
theorem transfer {n:ℕ} {p:ℂ[X]} {F g:ℂ → ℂ} {L:ℝ}
    (S:Spin n p F g) (hl:16 ≤ L) (hn:Slit.radius L ≤ 1.049 * n)
    (he:(n:ℝ)^2 * (1-‖p.eval 0‖) ≤ Real.exp (-1.2 * Slit.radius L))
    (hi:Right n p F L):Bounds n p F L:=by
  obtain ⟨u,D⟩:=Transfer.data S hl hn he hi
  exact ⟨fun _ hw => D.disk_B hw,fun _ l h s => D.both l h s⟩
end Tang.Cayley
end
section
open Set MeasureTheory MeasureTheory.Measure Polynomial ENNReal Metric Filter Topology Erdos1044
open scoped Real
section
namespace Tang
namespace Cayley
variable {n:ℕ} {p:ℂ[X]} {F g:ℂ → ℂ} {w z:ℂ} {v L:ℝ}
lemma normLow (h:0 ≤ w.re) (n:ℕ):1 ≤ ‖a n w‖:=by
  apply le_trans _ (Complex.re_le_norm _)
  rw [Transfer.realA]
  exact le_add_of_nonneg_right (by positivity)
lemma nearDist (hn:0 < (n:ℝ)) (h:0 ≤ w.re) (u:0 ≤ z.re) :
    n * ‖Z n w-Z n z‖ ≤ ‖w-z‖:=by
  have h0:=normLow h n
  have u0:=normLow u n
  have h1:a n w ≠ 0:=norm_pos_iff.mp (zero_lt_one.trans_le h0)
  have u1:a n z ≠ 0:=norm_pos_iff.mp (zero_lt_one.trans_le u0)
  have p:(n:ℂ) ≠ 0:=by exact_mod_cast hn.ne'
  have m:(n:ℂ)*(Z n w-Z n z)*(a n w*a n z) = z-w:=by
    rw [Z,Z]
    field_simp
    unfold b a
    field_simp
    ring
  have v:=congrArg norm m
  rw [norm_mul,norm_mul,norm_mul,Complex.norm_natCast,norm_sub_rev z] at v
  exact (le_mul_of_one_le_right (by positivity) (one_le_mul_of_one_le_of_one_le h0 u0)).trans_eq v
lemma realZ (hn:0 < (n:ℝ)) {s:ℝ} (hs:0 ≤ s) :
    Z n s = ((1-Pade.depth (s/n):ℝ):ℂ):=by
  rw [Z,a,b,Pade.depth]
  push_cast
  have p:(n:ℂ) ≠ 0:=by exact_mod_cast hn.ne'
  have q:1+(s:ℂ)/(2*n) ≠ 0:=norm_pos_iff.mp (zero_lt_one.trans_le
    (normLow (show 0 ≤ (s:ℂ).re from hs) n))
  rw [show (s:ℂ) / n / 2 = (s:ℂ)/(2*n) by ring]
  rw [eq_sub_iff_add_eq,← add_div,div_eq_iff q]
  ring
lemma gapRe (w:ℂ):‖w-(w.re:ℂ)‖ = |w.im|:=by
  have e:w-(w.re:ℂ) = w.im*Complex.I:=by linear_combination -(Complex.re_add_im w)
  rw [e,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs]
end Cayley
end Tang
end
section
namespace Tang
open Slit Tang.Path
namespace Long
variable {n:ℕ} {p:ℂ[X]} {F g:ℂ → ℂ} {L v:ℝ} (D:Long n p F g L)
include D
open Cayley
lemma right:Right n p F L:=by
  intro w low high slim
  have pos:=D.toSpin.toInverse.pos
  obtain ⟨v,hv,idx,e⟩:=D.cross low high
  have p0:0 ≤ w.re:=by unfold width at low;linarith [D.highL]
  have p1:12 ≤ v:=by unfold width at low;linarith [D.highL]
  have cr:=D.creditEnough p1 hv.2
  have u:=D.height p0 high hv.1 e
  have a:=nearDist pos p0 (show 0 ≤ (w.re:ℂ).re from p0)
  have j:Z n w.re = ((z p F v).re:ℂ):=by
    rw [realZ pos p0,← e]
    congr 1
    ring
  rw [j,gapRe] at a
  have m:n*‖Z n w-z p F v‖ ≤ 0.077:=by
    have b:=norm_sub_le_norm_sub_add_norm_sub (Z n w) ((z p F v).re:ℂ) (z p F v)
    rw [norm_sub_rev ((z p F v).re:ℂ) (z p F v),gapRe] at b
    linarith [mul_le_mul_of_nonneg_left b pos.le]
  exact (D.toSpin.nearRay hv.1 cr m).trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (by linarith)) (by norm_num))
end Long
end Tang
end
end
section
open Set MeasureTheory MeasureTheory.Measure Metric Filter Topology Polynomial Erdos1044
open scoped Real
namespace Tang.Tiny
open Tang.Mellin Tang.Path
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/2218d7a7dafb61f84be1998d3643778174caefb8/proofs/mo-379467.lean#L198-L229 (via LTS Wiki)
lemma prod_abs_sub_nat_eq (n r:ℕ) (hr:r ≤ n) :
    ∏ j ∈ (Finset.range (n + 1)).erase r,|(r:ℝ) - j| =
      (r.factorial:ℝ) * ((n - r).factorial:ℝ):=by
  have hsplit:(Finset.range (n + 1)).erase r = Finset.range r ∪ Finset.Ioc r n:=by
    ext j; simp only [Finset.mem_erase,Finset.mem_range,Finset.mem_union,Finset.mem_Ioc]; omega
  have hdisj:Disjoint (Finset.range r) (Finset.Ioc r n) :=
    Finset.disjoint_left.2 fun j hj1 hj2 => by simp only [Finset.mem_range,Finset.mem_Ioc] at hj1 hj2; omega
  rw [hsplit,Finset.prod_union hdisj]
  have h1:∏ j ∈ Finset.range r,|(r:ℝ) - j| = (r.factorial:ℝ):=by
    have:∏ j ∈ Finset.range r,|(r:ℝ) - j| = ∏ j ∈ Finset.range r,((r - j:ℕ):ℝ) :=
      Finset.prod_congr rfl fun j hj => by
        have hlt:=Finset.mem_range.1 hj
        rw [abs_of_nonneg (sub_nonneg.2 (by exact_mod_cast hlt.le)),Nat.cast_sub hlt.le]
    rw [this,← Nat.cast_prod]; congr 1
    clear hr hsplit hdisj this n
    induction r with
    | zero => simp
    | succ r ih =>
      rw [Finset.prod_range_succ',Nat.sub_zero,Nat.factorial_succ,mul_comm]
      exact congrArg _ ((Finset.prod_congr rfl fun j _ => by omega).trans ih)
  have h2:∏ j ∈ Finset.Ioc r n,|(r:ℝ) - j| = ((n - r).factorial:ℝ):=by
    have hbij:∏ j ∈ Finset.Ioc r n,|(r:ℝ) - j| = ∏ k ∈ Finset.range (n - r),((k + 1:ℕ):ℝ) :=
      Finset.prod_bij (fun j _ => j - r - 1)
        (fun j hj => by simp only [Finset.mem_Ioc,Finset.mem_range] at hj ⊢; omega)
        (fun a ha b hb hab => by simp only [Finset.mem_Ioc] at ha hb; omega)
        (fun k hk => ⟨r + k + 1,by simp only [Finset.mem_range,Finset.mem_Ioc] at hk ⊢; omega,by omega⟩)
        (fun j hj => by
          simp only [Finset.mem_Ioc] at hj
          rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.2 (by exact_mod_cast hj.1.le)),
            show (j - r - 1 + 1:ℕ) = j - r by omega,Nat.cast_sub hj.1.le])
    rw [hbij,← Nat.cast_prod,Finset.prod_range_add_one_eq_factorial]
  rw [h1,h2]
open Finset (range)
lemma prod_bound {j n:ℕ} (hn:0 < n) (hj:j ≤ n) :
    (∏ i ∈ (range (n+1)).erase j,(n+i)) * n.factorial ≤ (n+n).factorial:=by
  let f (i:ℕ):=n+i
  have a:n.factorial * (∏ i ∈ range n,f (i+1)) = (n+n).factorial:=by
    rw [Nat.factorial_eq_prod_range_add_one,Nat.factorial_eq_prod_range_add_one,
      Finset.prod_range_add]
    simp only [f,Nat.add_assoc]
  have b:(∏ i ∈ (range (n+1)).erase j,f i) * f j =
      (∏ i ∈ range n,f (i+1)) * f 0:=by
    rw [Finset.prod_erase_mul _ _ (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)),
      Finset.prod_range_succ']
  rw [←a,mul_comm n.factorial]
  refine Nat.mul_le_mul_right _ (le_of_mul_le_mul_right ?_ hn)
  change (∏ i ∈ (range (n+1)).erase j,f i) * n ≤ (∏ i ∈ range n,f (i+1)) * n
  exact le_trans (Nat.mul_le_mul_left _ (Nat.le_add_right n j)) (le_of_eq b)
lemma prod_choose {j n:ℕ} (hn:0 < n) (hj:j ≤ n) :
    (∏ i ∈ (range (n+1)).erase j,(n+i)) ≤
      4^n * n.choose j * (j.factorial * (n-j).factorial):=by
  have q:(n+n).choose n ≤ 4^n:=by
    refine (Nat.choose_le_two_pow _ _).trans_eq ?_
    rw [←two_mul,pow_mul]
    norm_num
  apply le_of_mul_le_mul_right _ n.factorial_pos
  refine le_trans (prod_bound hn hj) ?_
  rw [mul_assoc (4^n),←mul_assoc (n.choose j),Nat.choose_mul_factorial_mul_factorial hj]
  have r:=Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right n n)
  rw [Nat.add_sub_cancel_left] at r
  rw [← r]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ q)
lemma basis_bound {v:ℕ → ℂ} {n j:ℕ} {R:ℝ} (hn:0 < n)
    (hv:∀ i ≤ n,‖v i‖ = R * i / n) (hr:0 < R) (hj:j ≤ n)
    {z:ℂ} (hz:‖z‖ = R) :
    ‖(Lagrange.basis (range (n+1)) v j).eval z‖ ≤ 4^n * (n.choose j:ℝ):=by
  have np:(0:ℝ) < n:=by exact_mod_cast hn
  rw [Lagrange.basis,eval_prod,norm_prod]
  calc
    _ ≤ ∏ i ∈ (range (n+1)).erase j,((n:ℝ)+i)/|(j:ℝ)-i|:=by
      refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i hi => ?_)
      obtain ⟨ij,in'⟩:=Finset.mem_erase.mp hi
      have ib:=Nat.le_of_lt_succ (Finset.mem_range.mp in')
      have q:0 < |(j:ℝ)-i|:=abs_pos.mpr (sub_ne_zero.mpr (by exact_mod_cast ij.symm))
      have b:R*|(j:ℝ)-i|/n ≤ ‖v j-v i‖:=by
        have e:=abs_norm_sub_norm_le (v j) (v i)
        rwa [hv _ hj,hv _ ib,←sub_div,←mul_sub,abs_div,abs_mul,abs_of_pos hr,abs_of_pos np] at e
      have a:=norm_sub_le z (v i)
      rw [hz,hv _ ib] at a
      rw [Lagrange.basisDivisor,eval_mul,eval_C,eval_sub,eval_X,eval_C,
        norm_mul,norm_inv,←div_eq_inv_mul]
      refine (div_le_div₀ (by positivity) a (by positivity) b).trans_eq ?_
      field_simp
    _ ≤ _:=by
      rw [Finset.prod_div_distrib,prod_abs_sub_nat_eq _ _ hj,
        div_le_iff₀ (by positivity)]
      exact_mod_cast prod_choose hn hj
lemma interpolate_bound {v:ℕ → ℂ} {n:ℕ} {R A:ℝ} {p:ℂ[X]}
    (hn:0 < n) (hr:0 < R) (hv:∀ i ≤ n,‖v i‖ = R*i/n)
    (degree:p.natDegree ≤ n) (ha:0 ≤ A) (small:∀ i ≤ n,‖p.eval (v i)‖ ≤ A)
    {z:ℂ} (hz:‖z‖ = R):‖p.eval z‖ ≤ A*8^n:=by
  have np:(0:ℝ) < n:=by exact_mod_cast hn
  have inj:Set.InjOn v (Finset.range (n+1)):=by
    intro i hi j hj h
    have e:=congrArg norm h
    rw [hv _ (Nat.le_of_lt_succ (Finset.mem_range.mp hi)),
        hv _ (Nat.le_of_lt_succ (Finset.mem_range.mp hj))] at e
    field_simp at e
    exact_mod_cast e
  have d:p.degree < ((range (n+1)).card:WithBot ℕ):=by
    apply degree_le_natDegree.trans_lt
    rw [Finset.card_range]
    exact_mod_cast Nat.lt_succ_of_le degree
  conv_lhs => rw [Lagrange.eq_interpolate inj d,Lagrange.interpolate_apply,eval_finsetSum]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ j ∈ range (n+1),A*(4^n * (n.choose j:ℝ)):=by
      refine Finset.sum_le_sum fun j hj => ?_
      have hj':=Nat.le_of_lt_succ (Finset.mem_range.mp hj)
      rw [eval_mul,eval_C,norm_mul]
      exact mul_le_mul (small _ hj') (basis_bound hn hv hr hj' hz) (norm_nonneg _) ha
    _ = A*8^n:=by
      rw [←Finset.mul_sum,←Finset.mul_sum,←Nat.cast_sum,Nat.sum_range_choose,
        Nat.cast_pow,Nat.cast_ofNat,← mul_pow]
      norm_num
lemma coeff_deriv (p:ℂ[X]) (i:ℕ) :
    iteratedDeriv i (fun z => p.eval z) 0 = p.coeff i * (i.factorial:ℂ):=by
  induction i generalizing p with
  | zero => simp [coeff_zero_eq_eval_zero]
  | succ i hi =>
    have e:deriv (fun z => p.eval z) = fun z => p.derivative.eval z:=by
      ext z
      exact p.deriv
    rw [iteratedDeriv_succ',e,hi,coeff_derivative,Nat.factorial_succ]
    push_cast
    ring
lemma coeff_bound {R A:ℝ} {p:ℂ[X]} (hr:0 < R)
    (small:∀ z:ℂ,‖z‖ = R → ‖p.eval z‖ ≤ A) (i:ℕ) :
    ‖p.coeff i‖ * R^i ≤ A:=by
  have h:=Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le i hr
    (p.differentiable.diffContOnCl (s:=ball (0:ℂ) R))
    (fun z hz => small z (mem_sphere_zero_iff_norm.mp hz))
  rw [coeff_deriv,norm_mul,Complex.norm_natCast] at h
  have hi:0 < (i.factorial:ℝ):=by exact_mod_cast i.factorial_pos
  field_simp at h
  exact h
end Tang.Tiny
namespace Tang.Tiny
open Tang.Mellin Tang.Path
open scoped ComplexConjugate
open Finset (univ)
variable {p:ℂ[X]} {n:ℕ} {F:ℂ → ℂ}
lemma rounded_pair {u v:ℂ} (hu:‖u‖ ≤ 1) (hv:‖v‖ ≤ 1) :
    ‖u-u*v*conj v‖ ≤ 2*(1-‖u*v‖):=by
  rw [mul_assoc]
  rw [show u-u*(v*conj v)=u*(1-v*conj v) by ring,Complex.mul_conj',
    ←Complex.ofReal_pow,←Complex.ofReal_one,←Complex.ofReal_sub,
    norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (by nlinarith [norm_nonneg v]:0 ≤ 1-‖v‖^2),norm_mul]
  have e:‖u*v‖ ≤ ‖v‖:=by
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) hu
  rw [norm_mul] at e
  refine (mul_le_of_le_one_left (by nlinarith [norm_nonneg v]:0 ≤ 1-‖v‖^2) hu).trans ?_
  nlinarith [sq_nonneg (1-‖v‖)]
lemma reciprocal (hp:IsAdmissible p) (hd:p.natDegree = n) {j:ℕ} (hj:j ≤ n) :
    ‖p.coeff (n-j)‖ ≤ ‖p.eval 0‖*‖p.coeff j‖ + 2^n*(2*(1-‖p.eval 0‖)):=by
  obtain ⟨r,m,q⟩:=factors hp hd
  let f (i:Fin n):=-r i
  let u (s:Finset (Fin n)):=∏ i ∈ s,f i
  have e:p = ∏ i,(X+C (f i)):=by simp [q,f,sub_eq_add_neg]
  have pu:p.eval 0 = u univ:=by rw [e,eval_prod];simp [u]
  have bu (s:Finset (Fin n)):‖u s‖ ≤ 1:=by
    unfold u
    rw [norm_prod]
    exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun i _ => by simpa [f] using m i
  have cp (i:ℕ) (hi:i ≤ n) :
      p.coeff i = ∑ s ∈ (univ:Finset (Fin n)).powersetCard (n-i),u s:=by
    rw [e,Finset.prod_X_add_C_coeff univ f (by simpa using hi)]
    simp [u]
  have cj:p.coeff j = ∑ s ∈ (univ:Finset (Fin n)).powersetCard j,u sᶜ:=by
    rw [cp j hj]
    symm
    apply Finset.sum_bij (fun s _ => sᶜ)
    · intro s hs
      have t:=(Finset.mem_powersetCard.mp hs).2
      simp [Finset.mem_powersetCard,Finset.card_compl,t]
    · intro s _ t _ e'
      simpa using congrArg (fun a:Finset (Fin n) => aᶜ) e'
    · intro s hs
      have t:=(Finset.mem_powersetCard.mp hs).2
      exact ⟨sᶜ,by simp [Finset.mem_powersetCard,Finset.card_compl,t,Nat.sub_sub_self hj],by simp⟩
    · exact fun _ _ => rfl
  have c:‖p.coeff (n-j) - p.eval 0 * conj (p.coeff j)‖ ≤ 2^n*(2*(1-‖p.eval 0‖)):=by
    rw [cp _ (Nat.sub_le _ _),Nat.sub_sub_self hj,cj,_root_.map_sum,Finset.mul_sum,
      ←Finset.sum_sub_distrib,pu]
    refine (norm_sum_le _ _).trans ?_
    have q' (s:Finset (Fin n)):u s * u sᶜ = u univ:=Finset.prod_mul_prod_compl s f
    refine le_trans (Finset.sum_le_sum (fun s _ => show ‖u s-u univ*conj (u sᶜ)‖ ≤
      2*(1-‖u univ‖) by rw [←q' s];exact rounded_pair (bu _) (bu _))) ?_
    rw [Finset.sum_const,nsmul_eq_mul,Finset.card_powersetCard,Finset.card_univ,Fintype.card_fin]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.choose_le_two_pow n j)
      (mul_nonneg (by norm_num) (sub_nonneg.mpr (bu _)))
  have a:=norm_sub_norm_le (p.coeff (n-j)) (p.eval 0*conj (p.coeff j))
  rw [norm_mul,RCLike.norm_conj] at a
  linarith
lemma inverse_disk (S:Inverse n p F) {z:ℂ} (hz:z ∈ closedBall (0:ℂ) 1) :
    ‖F z‖ ≤ 2:=by
  obtain ⟨r,m,q⟩:=factors S.good S.deg
  by_contra! h
  have e (i:Fin n):1 < ‖F z-r i‖:=by
    linarith [norm_sub_norm_le (F z) (r i),m i]
  have ne:(univ:Finset (Fin n)).Nonempty :=
    ⟨⟨0,by have:=S.high; omega⟩,Finset.mem_univ _⟩
  have w:=Finset.prod_lt_prod_of_nonempty₀ (fun _ _ => (by norm_num:(0:ℝ)<1))
    (fun i _ => e i) ne
  have b:=mem_closedBall_zero_iff.mp hz
  rw [←S.pg z hz,q,eval_prod,norm_prod] at b
  simp only [eval_sub,eval_X,eval_C] at b
  exact (not_lt.mpr b) (by simpa using w)
lemma center_gap (S:Inverse n p F):1-‖p.eval 0‖ ≤ 2*‖p.coeff 1‖:=by
  rcases lt_or_ge ‖p.eval 0‖ 1 with h|h
  · let z:=p.eval 0
    let R:=1-‖z‖
    have hR:0 < R:=sub_pos.mpr h
    have r:R + dist z 0 ≤ 1:=by simp [R]
    have b:=closedBall_subset_closedBall' r
    have d:DiffContOnCl ℂ F (ball z R) :=
      ⟨S.analytic.differentiableOn.mono (ball_subset_ball' r),
        S.cont.mono (closure_ball_subset_closedBall.trans b)⟩
    have u:=Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hR d
      (fun _ hy => inverse_disk S (b (sphere_subset_closedBall hy)))
    have e:=S.derivative (mem_ball_zero_iff.mpr h)
    rw [S.endpoint,←coeff_zero_eq_eval_zero,coeff_derivative] at e
    have t:=congrArg norm e
    simp only [Nat.cast_zero,zero_add,mul_one,norm_mul,norm_one] at t
    change ‖p.coeff 1‖ * ‖deriv F z‖ = 1 at t
    have g:=mul_le_mul_of_nonneg_left u (norm_nonneg (p.coeff 1))
    rw [t,←mul_div_assoc,le_div_iff₀ hR,one_mul,mul_comm] at g
    exact g
  exact (sub_nonpos.mpr h).trans (by positivity)
noncomputable def coef (p:ℂ[X]) (F:ℂ → ℂ) (j:ℕ) :=
  p.coeff j * F 0 ^j / p.eval 0
lemma coef_norm (p:ℂ[X]) (F:ℂ → ℂ) (j:ℕ) :
    ‖coef p F j‖ = ‖p.coeff j‖ * ‖F 0‖^j / ‖p.eval 0‖:=by
  rw [coef,norm_div,norm_mul,norm_pow]
lemma reverse_bound (S:Inverse n p F) {j:ℕ} (hj:j ≤ n-j) (hi:0 < j) :
    ‖coef p F (n-j)‖ ≤ ‖coef p F j‖ + 4*2^n*‖coef p F 1‖:=by
  have c:=reciprocal S.good S.deg (show j ≤ n by omega)
  have e:‖p.coeff (n-j)‖ ≤ ‖p.coeff j‖+4*2^n*‖p.coeff 1‖:=by
    linarith [mul_le_of_le_one_left (norm_nonneg (p.coeff j)) S.pUpper,
      mul_le_mul_of_nonneg_left (center_gap S) (show (0:ℝ) ≤ 2^n by positivity)]
  have sm:=pow_le_pow_of_le_one (norm_nonneg _) S.leOne hj
  have m:‖F 0‖^(n-j) ≤ ‖F 0‖ :=
    (pow_le_pow_of_le_one (norm_nonneg _) S.leOne (show 1 ≤ n-j by omega)).trans_eq (pow_one _)
  rw [coef_norm,coef_norm,coef_norm,pow_one,←mul_div_assoc,←add_div]
  apply div_le_div_of_nonneg_right _ (norm_nonneg _)
  refine (mul_le_mul_of_nonneg_right e (by positivity)).trans ?_
  rw [add_mul,←mul_assoc]
  exact add_le_add (mul_le_mul_of_nonneg_left sm (norm_nonneg _))
    (mul_le_mul_of_nonneg_left m (by positivity))
end Tang.Tiny
namespace Tang.Tiny
open Tang.Mellin Tang.Path
structure Small (n:ℕ) (p:ℂ[X]) (F g:ℂ → ℂ) extends Spin n p F g where
  k:kappa n g ≤ 1/10^7
  u:n*kappa n g ≤ 0.001
noncomputable def window (n:ℕ) (g:ℂ → ℂ):=(n:ℝ)*kappa n g
noncomputable def size (n:ℕ) (g:ℂ → ℂ):=Real.sqrt ((961*window n g)^n)
noncomputable def cap (n:ℕ) (g:ℂ → ℂ):=2*n*size n g
variable {p:ℂ[X]} {n:ℕ} {F g:ℂ → ℂ}
lemma radius_point (C:Inverse n p F) {r:ℝ} (hr:r ∈ Icc (0:ℝ) 1) :
    ∃ a ∈ Icc (0:ℝ) 1,‖phi p F a‖ = r:=by
  have d:ContinuousOn (fun a:ℝ => ‖phi p F a‖) (Icc (0:ℝ) 1):=by
    refine (C.normalizedCont.comp Complex.continuous_ofReal.continuousOn fun a ha => ?_).norm
    rw [mem_closedBall_zero_iff,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ha.1]
    exact ha.2
  apply intermediate_value_Icc' zero_le_one d
  simpa [C.zero,C.one] using hr
namespace Small
variable (S:Small n p F g)
include S
lemma pos:0 < window n g:=mul_pos S.toSpin.toInverse.pos S.toSpin.kPos
lemma top:window n g ≤ 0.001:=S.u
lemma low:window n g ≤ 1:=by linarith [S.top]
lemma node (j:ℕ) (hj:j ≤ n) :
    ∃ z:ℂ,‖z‖ = ‖F 0‖*window n g*j/n ∧
      ‖p.eval z-p.eval 0‖ ≤ ‖p.eval 0‖*(3.8*window n g)^n:=by
  have p₀:=S.toSpin.toInverse
  have np:=p₀.pos
  have h:window n g*j/n ≤ window n g:=by
    rw [div_le_iff₀ np]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hj) S.pos.le
  obtain ⟨a,ha,ea⟩:=radius_point p₀
    (show window n g*j/n ∈ Icc (0:ℝ) 1 from
      ⟨div_nonneg (mul_nonneg S.pos.le (by positivity)) np.le,h.trans S.low⟩)
  refine ⟨F 0*phi p F a,by rw [norm_mul,ea];ring,?_⟩
  have d:(a:ℂ) ∈ closedBall (0:ℂ) 1:=by
    rw [mem_closedBall_zero_iff,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ha.1]
    exact ha.2
  have b:=p₀.normalizedEq d
  rw [Q,div_eq_iff p₀.atZero] at b
  have r:=S.toSpin.endBound S.k S.u ha (ea.trans_le h)
  rw [b,show (a:ℂ)*p.eval 0-p.eval 0=p.eval 0*((a:ℂ)-1) by ring,norm_mul,
    ← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonpos (sub_nonpos.mpr ha.2),neg_sub]
  exact mul_le_mul_of_nonneg_left r (norm_nonneg _)
lemma coeff (i:ℕ) (hi:0 < i) :
    ‖coef p F i‖ * window n g ^ i ≤ (31*window n g)^n:=by
  let q:=p - C (p.eval 0)
  let R:=‖F 0‖ * window n g
  let A:=‖p.eval 0‖ * (3.8 * window n g)^n
  have p₀:=S.toSpin.toInverse
  have np:0 < n:=by have:=S.high;omega
  have pr:0 < R:=mul_pos (norm_pos_iff.mpr p₀.centerPos) S.pos
  have ap:0 ≤ A:=mul_nonneg (norm_nonneg _) (pow_nonneg (mul_nonneg (by norm_num) S.pos.le) _)
  have d:q.natDegree ≤ n:=(natDegree_sub_le_iff_left (by simp:(C (p.eval 0)).natDegree ≤ n)).mpr
    S.deg.le
  choose! v e b using S.node
  have small (j:ℕ) (hj:j ≤ n):‖q.eval (v j)‖ ≤ A:=by
    simpa only [q,eval_sub,eval_C,A] using b j hj
  have a:=coeff_bound pr (fun _ hz => interpolate_bound np pr e d ap small hz) i
  have c:q.coeff i = p.coeff i:=by simp [q,coeff_C,hi.ne']
  rw [c] at a
  rw [coef_norm,div_mul_eq_mul_div,div_le_iff₀ (norm_pos_iff.mpr p₀.atZero),
    mul_assoc,←mul_pow]
  apply le_trans a
  unfold A
  rw [mul_assoc,←mul_pow,mul_comm _ ‖p.eval 0‖]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  exact pow_le_pow_left₀ (by have:=S.pos; positivity) (by linarith [S.pos]) _
lemma low_coeff {j:ℕ} (hj:j ≤ n-j) (hi:0 < j) :
    ‖coef p F j‖ ≤ size n g:=by
  have m:=S.pos
  apply Real.le_sqrt_of_sq_le
  apply le_of_mul_le_mul_right _ (pow_pos m n)
  have c:=pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) (pow_nonneg m.le _)) (S.coeff j hi) 2
  rw [mul_pow,←pow_mul (window n g)] at c
  calc
    _ ≤ ‖coef p F j‖^2 * window n g^(j*2) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one m.le S.low (by omega)) (sq_nonneg _)
    _ ≤ ((31*window n g)^n)^2:=c
    _ = _:=by
      rw [←pow_mul,mul_comm n 2,pow_mul,mul_pow,show (31:ℝ)^2=961 by norm_num,←mul_pow]
      ring
lemma scaled_first:4*2^n*‖coef p F 1‖ ≤ size n g:=by
  let M:=window n g
  have high:=S.high
  have mp:0 < M:=S.pos
  have top:M ≤ 0.001:=S.top
  have b:16*4^n*M^(n-2) ≤ 1:=by
    have e:(4:ℝ)^n = 16*4^(n-2):=by
      rw [show (16:ℝ)=4^2 by norm_num,←pow_add,Nat.add_sub_of_le (show 2 ≤ n by omega)]
    rw [e,←mul_assoc,mul_assoc,←mul_pow]
    have r:(4*M)^(n-2) ≤ 0.004^2 :=
      (pow_le_pow_left₀ (by positivity) (by linarith:4*M ≤ 0.004) _).trans
        (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega))
    linarith
  have c:=S.coeff 1 (by norm_num)
  rw [pow_one] at c
  have e:=pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) mp.le) c 2
  apply Real.le_sqrt_of_sq_le
  apply le_of_mul_le_mul_right _ (pow_pos mp n)
  calc
    _ = (16*4^n*M^(n-2)) * (‖coef p F 1‖ * M)^2:=by
      rw [mul_pow,mul_pow,←pow_mul,mul_comm n 2,pow_mul,mul_pow]
      rw [show (2:ℝ)^2=4 by norm_num]
      have q:M^(n-2)*M^2=M^n:=by rw [←pow_add,Nat.sub_add_cancel (show 2≤n by omega)]
      linear_combination -16*4^n*‖coef p F 1‖^2*q
    _ ≤ _:=(mul_le_of_le_one_left (sq_nonneg _) b).trans (e.trans_eq (by
      rw [←pow_mul,mul_comm n 2,pow_mul,mul_pow,show (31:ℝ)^2=961 by norm_num,←mul_pow]
      unfold M
      ring))
lemma inside {j:ℕ} (hi:0 < j) (hj:j < n):‖coef p F j‖ ≤ 2*size n g:=by
  by_cases h:j ≤ n-j
  · linarith [S.low_coeff h hi,norm_nonneg (coef p F j)]
  have b:=reverse_bound S.toSpin.toInverse (show n-j ≤ n-(n-j) by omega)
    (show 0 < n-j by omega)
  rw [Nat.sub_sub_self hj.le] at b
  linarith [S.low_coeff (show n-j ≤ n-(n-j) by omega) (show 0 < n-j by omega),
    S.scaled_first]
end Small
end Tang.Tiny
namespace Tang.Tiny
open Tang.Mellin Tang.Path
variable {p:ℂ[X]} {n:ℕ} {F g:ℂ → ℂ}
lemma decay_large (hn:2000 ≤ n) :
    10^94*(n:ℝ)^30*(0.76:ℝ)^(n-3) ≤ 1:=by
  induction n,hn using Nat.le_induction with
  | base =>
    have e:(0.76:ℝ)^((2000:ℕ)-3) ≤ 0.1^220 :=
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) (show 9*220 ≤ (2000:ℕ)-3 by decide)).trans
        (by rw [pow_mul];exact pow_le_pow_left₀ (by norm_num) (by norm_num) _)
    refine (mul_le_mul_of_nonneg_left e (by positivity:0 ≤ (10:ℝ)^94*(2000:ℕ)^30)).trans ?_
    norm_num
  | succ m hm ih =>
    have b:(2000:ℝ) ≤ m:=by exact_mod_cast hm
    have q:(m:ℝ)+1 ≤ 1.001*m:=by linarith
    rw [Nat.cast_succ,show m.succ-3 = m-3+1 by omega,pow_succ (0.76:ℝ)]
    calc
      _ ≤ 10^94*(1.001*m:ℝ)^30*(0.76^(m-3)*0.76):=by gcongr
      _ = (10^94*(m:ℝ)^30*0.76^(m-3))*(1.001^30*0.76):=by ring
      _ ≤ 1:=(mul_le_of_le_one_left (by positivity) ih).trans (by norm_num)
lemma decay_window {a x:ℝ} {j:ℕ} (an:0 ≤ a) (hi:(n:ℝ) ≤ x)
    (ab:a ≤ 0.0001*x) (xl:0.0001*x ≤ 1) (jb:j ≤ 7*n-16)
    (num:10^94*x^30*(0.0001*x)^j ≤ 1) :
    10^94*(n:ℝ)^30*a^(7*n-16) ≤ 1:=by
  have x0:0 ≤ x:=(Nat.cast_nonneg n).trans hi
  apply le_trans _ num
  apply mul_le_mul (by gcongr) _ (by positivity) (by positivity)
  exact (pow_le_pow_left₀ an ab _).trans (pow_le_pow_of_le_one (by positivity) xl jb)
set_option maxHeartbeats 800000 in
lemma decay_core {a:ℝ} (hn:8 ≤ n) (an:0 ≤ a) (atop:a ≤ 0.961)
    (aslope:a ≤ 0.0001*n) :
    10^94*(n:ℝ)^30*a^(7*n-16) ≤ 1:=by
  have r (m:ℕ) (hm:n ≤ m):(n:ℝ) ≤ m:=by exact_mod_cast hm
  have b (m:ℕ) (hm:n ≤ m):a ≤ 0.0001*m :=
    aslope.trans (mul_le_mul_of_nonneg_left (r m hm) (by norm_num))
  by_cases h:n ≤ 8
  · exact decay_window (j:=40) an (r 8 h) (b _ h) (by norm_num) (by omega) (by norm_num)
  by_cases h':n ≤ 15
  · exact decay_window (j:=47) an (r 15 h') (b _ h') (by norm_num) (by omega) (by norm_num)
  by_cases h'':n ≤ 100
  · exact decay_window (j:=96) an (r 100 h'') (b _ h'') (by norm_num) (by omega) (by norm_num)
  by_cases h₃:n ≤ 2000
  · exact decay_window (j:=320) an (r 2000 h₃) (b _ h₃) (by norm_num) (by omega)
      (by rw [show (320:ℕ)=160*2 by decide,pow_mul];norm_num)
  apply le_trans _ (decay_large (not_le.mp h₃).le)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (pow_le_pow_of_le_one an (by linarith) (show 7*(n-3) ≤ 7*n-16 by omega)).trans ?_
  rw [pow_mul]
  exact pow_le_pow_left₀ (pow_nonneg an _) ((pow_le_pow_left₀ an atop 7).trans (by norm_num)) _
lemma cap_pos (n:ℕ) (g:ℂ → ℂ):0 ≤ cap n g:=by
  unfold cap size
  positivity
namespace Small
variable (S:Small n p F g)
include S
lemma small_power:(32*cap n g)^7 ≤ (kappa n g/20)^8:=by
  let a:=961 * window n g
  have high:=S.high
  have ap:0 < a:=mul_pos (by norm_num) S.pos
  have atp:a ≤ 0.961:=by unfold a;linarith [S.top]
  have asp:a ≤ 0.0001*n:=by
    unfold a window
    linarith [mul_le_mul_of_nonneg_left S.k (Nat.cast_nonneg (α:=ℝ) n),Nat.cast_nonneg (α:=ℝ) n]
  have b:(64:ℝ)^14*19220^16*n^30*a^(7*n-16) ≤ 1 :=
    le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (show (64:ℝ)^14*19220^16 ≤ 10^94 by norm_num) (by positivity)) (by positivity))
      (decay_core high ap.le atp asp)
  have h:(32*cap n g)^14 =
      (64^14*19220^16*n^30*a^(7*n-16))*(kappa n g/20)^16:=by
    have d:size n g ^ 2 = a^n:=Real.sq_sqrt (pow_nonneg ap.le _)
    rw [cap,show (14:ℕ)=2*7 by decide,pow_mul,mul_pow 32 _ 2,mul_pow _ (size n g) 2,d]
    rw [mul_pow _ _ 7,mul_pow _ (a^n) 7,←pow_mul a,mul_comm n 7,
      show a^(7*n) = a^(7*n-16)*a^16 by rw [←pow_add,Nat.sub_add_cancel (by omega)]]
    unfold a window
    ring
  have kp:=S.toSpin.kPos
  apply le_of_pow_le_pow_left₀ (show (2:ℕ) ≠ 0 by decide) (by positivity)
  rw [←pow_mul,←pow_mul,show 7*2=(14:ℕ) by decide,show 8*2=(16:ℕ) by decide,h]
  exact mul_le_of_le_one_left (by positivity) b
lemma cap_small:cap n g ≤ 1/32:=by
  have kp:=S.toSpin.kPos
  have h:32*cap n g ≤ 1:=by
    apply le_of_pow_le_pow_left₀ (show (7:ℕ) ≠ 0 by decide) (by norm_num)
    rw [one_pow]
    exact S.small_power.trans (pow_le_one₀ (by positivity) (by linarith [S.k]))
  linarith
end Small
end Tang.Tiny
namespace Tang.Tiny
open Tang.Mellin Tang.Path
open Finset (range)
variable {p:ℂ[X]} {n:ℕ} {F g:ℂ → ℂ}
noncomputable def term (p:ℂ[X]) (F:ℂ → ℂ) (z:ℂ) (i:ℕ):=coef p F i * z^i
noncomputable def middle (n:ℕ) (p:ℂ[X]) (F:ℂ → ℂ) (z:ℂ) :=
  ∑ i ∈ (range n).erase 0,term p F z i
noncomputable def residual (n:ℕ) (p:ℂ[X]) (F:ℂ → ℂ) (z:ℂ) :=
  ∑ i ∈ (range n).erase 0,(1-(i:ℂ)/n)*term p F z i
lemma splitSum (hn:0 < n) (f:ℕ → ℂ) :
    (∑ j ∈ range (n+1),f j) = (f 0 + ∑ j ∈ (range n).erase 0,f j) + f n:=by
  rw [Finset.sum_range_succ,Finset.add_sum_erase _ _ (Finset.mem_range.mpr hn)]
lemma expandPoly (S:Inverse n p F) (z:ℂ) :
    Q p F z = 1 + middle n p F z + coef p F n * z^n:=by
  have hn:0 < n:=by have:=S.high; omega
  have e:Q p F z = ∑ i ∈ range (n+1),term p F z i:=by
    rw [Q,eval_eq_sum_range,S.deg,Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [term,coef,mul_pow]
    ring
  rw [e,splitSum hn]
  have a:term p F z 0 = 1:=by
    rw [term,coef,coeff_zero_eq_eval_zero,pow_zero,pow_zero,mul_one,mul_one,div_self S.atZero]
  rw [a]
  rfl
lemma expandDeriv (hd:p.natDegree = n) (hn:0 < n) (z:ℂ) :
    z*p.derivative.eval z = ∑ j ∈ range (n+1),(j:ℂ)*p.coeff j*z^j:=by
  have u:p.derivative.natDegree < n :=
    (natDegree_derivative_le _).trans_lt (by omega)
  rw [eval_eq_sum_range' u,Finset.mul_sum,Finset.sum_range_succ']
  simp only [Nat.cast_zero,zero_mul,add_zero]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [coeff_derivative,pow_succ,Nat.cast_add,Nat.cast_one]
  ring
lemma residual_eq (S:Inverse n p F) (z:ℂ) :
    residual n p F z = Q p F z - 1 -
      F 0*z*p.derivative.eval (F 0*z)/(n*p.eval 0):=by
  have hn:0 < n:=by have:=S.high; omega
  have np:(n:ℂ) ≠ 0:=Nat.cast_ne_zero.mpr hn.ne'
  have e:(∑ j ∈ range (n+1),(j:ℂ)*p.coeff j*(F 0*z)^j)/(n*p.eval 0) =
      ∑ j ∈ range (n+1),((j:ℂ)/n)*term p F z j:=by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [term,coef,mul_pow]
    ring
  rw [expandPoly S,expandDeriv S.deg hn,e,splitSum hn]
  simp only [Nat.cast_zero,zero_div,zero_mul,zero_add,div_self np,one_mul]
  have r:residual n p F z = middle n p F z -
      ∑ j ∈ (range n).erase 0,((j:ℂ)/n)*term p F z j:=by
    simp only [residual,middle,sub_mul,one_mul,Finset.sum_sub_distrib]
  rw [r]
  change _ = 1 + middle n p F z + coef p F n*z^n - 1 - (_ + coef p F n*z^n)
  ring
namespace Small
variable (S:Small n p F g)
include S
lemma termsNorm (z:ℂ) :
    (∑ j ∈ (range n).erase 0,‖term p F z j‖) ≤ cap n g * max 1 (‖z‖^n):=by
  have h (j:ℕ) (hj:j ∈ (range n).erase 0) :
      ‖term p F z j‖ ≤ 2*size n g * max 1 (‖z‖^n):=by
    obtain ⟨ne,mem⟩:=Finset.mem_erase.mp hj
    have l:=Finset.mem_range.mp mem
    rw [term,norm_mul,norm_pow]
    refine mul_le_mul (S.inside (Nat.pos_of_ne_zero ne) l) ?_ (by positivity) ?_
    · rcases le_total ‖z‖ 1 with b|b
      · exact (pow_le_one₀ (norm_nonneg _) b).trans (le_max_left _ _)
      · exact (pow_le_pow_right₀ b l.le).trans (le_max_right _ _)
    · unfold size
      positivity
  refine (Finset.sum_le_sum h).trans ?_
  rw [Finset.sum_const,nsmul_eq_mul,cap]
  have b:((range n).erase 0).card ≤ n:=by
    simpa using (Finset.card_le_card (Finset.erase_subset 0 (range n)))
  have c:(((range n).erase 0).card:ℝ) ≤ n:=by exact_mod_cast b
  refine (mul_le_mul_of_nonneg_right c (by unfold size; positivity)).trans_eq ?_
  ring
lemma middleNorm (z:ℂ):‖middle n p F z‖ ≤ cap n g * max 1 (‖z‖^n) :=
  (norm_sum_le _ _).trans (S.termsNorm z)
lemma residualNorm (z:ℂ):‖residual n p F z‖ ≤ cap n g * max 1 (‖z‖^n):=by
  refine (norm_sum_le _ _).trans (le_trans ?_ (S.termsNorm z))
  apply Finset.sum_le_sum
  intro j hj
  rw [norm_mul]
  apply mul_le_of_le_one_left (norm_nonneg _)
  have jl:=(Finset.mem_range.mp (Finset.mem_erase.mp hj).2).le
  have u:(j:ℝ)/n ≤ 1:=(div_le_one S.toSpin.toInverse.pos).mpr (by exact_mod_cast jl)
  rw [show 1-(j:ℂ)/n = ((1-(j:ℝ)/n:ℝ):ℂ) by push_cast;rfl,
    Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr u)]
  exact sub_le_self _ (by positivity)
lemma leading:1 - cap n g ≤ ‖coef p F n‖:=by
  have h:=S.middleNorm 1
  simp only [norm_one,one_pow,max_self,mul_one] at h
  have e:=S.toSpin.pathEq le_rfl
  rw [S.toSpin.pathZero,expandPoly S.toSpin.toInverse,one_pow,mul_one] at e
  simp only [t,neg_zero,Real.exp_zero,sub_self,Complex.ofReal_zero] at e
  have a:1 = ‖middle n p F 1 + coef p F n‖:=by
    rw [show middle n p F 1 + coef p F n = -1 by linear_combination e,norm_neg,norm_one]
  linarith [norm_add_le (middle n p F 1) (coef p F n)]
lemma zPower {v:ℝ} (hv:0 ≤ v) :
    ‖coef p F n‖ * ‖z p F v‖^n ≤ Real.exp (-v) + cap n g * max 1 (‖z p F v‖^n):=by
  have q:=S.toSpin.pathEq hv
  rw [expandPoly S.toSpin.toInverse,t,Complex.ofReal_sub,Complex.ofReal_one] at q
  have e:-(coef p F n * z p F v^n) = (Real.exp (-v):ℂ)+middle n p F (z p F v):=by
    linear_combination -q
  conv_lhs => rw [←norm_pow,←norm_mul,←norm_neg,e]
  refine (norm_add_le _ _).trans (add_le_add ?_ (S.middleNorm _))
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
lemma zTwo {v:ℝ} (hv:0 ≤ v):max 1 (‖z p F v‖^n) ≤ 2:=by
  have h:=S.zPower hv
  have a:=mul_le_mul_of_nonneg_right S.leading (pow_nonneg (norm_nonneg (z p F v)) n)
  rcases le_total (‖z p F v‖^n) 1 with lo|hi
  · rw [max_eq_left lo]
    norm_num
  rw [max_eq_right hi] at h ⊢
  linarith [mul_le_mul_of_nonneg_right S.cap_small (pow_nonneg (norm_nonneg (z p F v)) n),
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr hv),pow_nonneg (norm_nonneg (z p F v)) n]
end Small
end Tang.Tiny
namespace Tang.Tiny
open Tang.Mellin Tang.Path
variable {p:ℂ[X]} {n:ℕ} {F g:ℂ → ℂ} {v:ℝ}
noncomputable def unitPath (n:ℕ) (p:ℂ[X]) (F:ℂ → ℂ) (v:ℝ) :=
  z p F v / (slow n v:ℂ)
noncomputable def coeffError (n:ℕ) (p:ℂ[X]) (F:ℂ → ℂ) (v:ℝ) :=
  (Real.exp v:ℂ)*residual n p F (z p F v)
lemma implicit (S:Spin n p F g) (hv:0 ≤ v) :
    ((Real.exp (-v):ℂ) + residual n p F (z p F v))*g (t v)^2 = z p F v:=by
  have B:=S.toInverse
  have np:(n:ℂ) ≠ 0:=Nat.cast_ne_zero.mpr (by have:=S.high;omega)
  have a:=B.centerPos
  have b:=B.atZero
  have m:F 0*z p F v = F (p.eval 0*t v):=by
    rw [z,phi,mul_div_cancel₀ _ a]
  have q:=B.derivative (B.scaledBall (tDisk hv))
  have t0:(t v:ℂ) = 1-(Real.exp (-v):ℂ):=by rw [t,Complex.ofReal_sub,Complex.ofReal_one]
  rw [residual_eq B,S.pathEq hv,
    show (Real.exp (-v):ℂ) + ((t v:ℂ)-1 -
      F 0*z p F v*p.derivative.eval (F 0*z p F v)/(n*p.eval 0)) =
      -(F 0*z p F v*p.derivative.eval (F 0*z p F v)/(n*p.eval 0)) by rw [t0];ring,
    S.rootD _ (tDisk hv),B.normalizedDeriv (tDisk hv)]
  have r:p.derivative.eval (F 0*z p F v)*deriv F (p.eval 0*t v) = 1:=by rw [m];exact q
  field_simp
  linear_combination z p F v * r
lemma unit_identity (S:Spin n p F g) (hv:0 ≤ v) :
    (1+coeffError n p F v)*drift n g v^2 = unitPath n p F v:=by
  have sp:=Complex.ofReal_ne_zero.mpr (slowPos n v).ne'
  rw [unitPath,eq_div_iff sp,drift,mul_pow]
  have a:(Real.exp v:ℂ)*(Real.exp (-v):ℂ) = 1:=by
    rw [←Complex.ofReal_mul,←Real.exp_add,add_neg_cancel,Real.exp_zero,Complex.ofReal_one]
  have b:(1+coeffError n p F v)*(slow n v:ℂ)*((1-t v)^exponent n:ℝ)^2 =
      (Real.exp (-v):ℂ) + residual n p F (z p F v):=by
    rw [coeffError,mul_assoc,←Complex.ofReal_pow,←Complex.ofReal_mul,scales]
    linear_combination residual n p F (z p F v)*a
  calc
    _ = ((1+coeffError n p F v)*(slow n v:ℂ)*((1-t v)^exponent n:ℝ)^2) * g (t v)^2:=by ring
    _ = _:=by rw [b,implicit S hv]
namespace Small
variable (S:Small n p F g)
include S
lemma unit_bound (hv:0 ≤ v) (h:cap n g * Real.exp v ≤ 1/4) :
    ‖unitPath n p F v‖ ≤ 4:=by
  have a:=S.zPower hv
  have b:=mul_le_mul_of_nonneg_right S.leading (pow_nonneg (norm_nonneg (z p F v)) n)
  have c:=mul_le_mul_of_nonneg_right S.cap_small (pow_nonneg (norm_nonneg (z p F v)) n)
  have d:=mul_le_mul_of_nonneg_left (S.zTwo hv) (cap_pos n g)
  have e:=mul_le_mul_of_nonneg_right h (Real.exp_pos (-v)).le
  rw [mul_assoc,←Real.exp_add,add_neg_cancel,Real.exp_zero,mul_one] at e
  have np:=S.toSpin.toInverse.pos
  have u:‖unitPath n p F v‖^n ≤ 4:=by
    rw [unitPath,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (slowPos _ _),div_pow,
      slowPow np,t,show (1:ℝ)-(1-Real.exp (-v)) = Real.exp (-v) by ring,div_le_iff₀ (Real.exp_pos _)]
    linarith [pow_nonneg (norm_nonneg (z p F v)) n,Real.exp_pos (-v)]
  have hn:1 ≤ n:=by have:=S.high;omega
  apply le_of_pow_le_pow_left₀ (show n ≠ 0 by omega) (by norm_num)
  exact u.trans ((pow_one (4:ℝ)).symm.le.trans (pow_le_pow_right₀ (by norm_num) hn))
lemma coeff_error_bound (hv:0 ≤ v) :
    ‖coeffError n p F v‖ ≤ 2 * cap n g * Real.exp v:=by
  have e:=(S.residualNorm (z p F v)).trans
    (mul_le_mul_of_nonneg_left (S.zTwo hv) (cap_pos _ _))
  rw [coeffError,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
  linarith [mul_le_mul_of_nonneg_left e (Real.exp_pos v).le]
lemma drift_bound (hv:0 ≤ v) (h:cap n g * Real.exp v ≤ 1/4) :
    ‖drift n g v^2 - unitPath n p F v‖ ≤ 16 * cap n g * Real.exp v:=by
  have e:=S.coeff_error_bound hv
  have m:1/2 ≤ ‖1+coeffError n p F v‖:=by
    have r:=norm_sub_norm_le (1:ℂ) (-coeffError n p F v)
    rw [norm_one,norm_neg,sub_neg_eq_add] at r
    linarith
  have f:‖drift n g v^2‖ ≤ 8:=by
    have b:=S.unit_bound hv h
    rw [←unit_identity S.toSpin hv,norm_mul] at b
    linarith [mul_le_mul_of_nonneg_right m (norm_nonneg (drift n g v^2))]
  rw [←unit_identity S.toSpin hv,add_mul,one_mul,sub_add_cancel_left,norm_neg,norm_mul]
  refine (mul_le_mul e f (norm_nonneg _) ?_).trans_eq (by ring)
  exact (norm_nonneg _).trans e
end Small
end Tang.Tiny
namespace Tang.Tiny
open Tang.Mellin Tang.Path
variable {p:ℂ[X]} {n:ℕ} {F g:ℂ → ℂ} {v:ℝ}
lemma slowD (n:ℕ) (v:ℝ):HasDerivAt (slow n) (-slow n v/n) v:=by
  convert! (((hasDerivAt_id' v).neg.div_const n).exp) using 1
  simp only [slow,Pi.neg_apply]
  ring
lemma unitD (S:Spin n p F g) (hv:0 ≤ v) :
    HasDerivAt (fun u => -(n:ℝ)*(unitPath n p F u).re)
      (drift n g v^2 - unitPath n p F v).re v:=by
  have d:=Complex.reCLM.hasFDerivAt.comp_hasDerivAt v (S.pathD hv)
  have e:HasDerivAt (fun u => -(n:ℝ)*(z p F u).re)
      (slow n v * (drift n g v^2).re) v:=by
    simpa [Function.comp_def,Complex.reCLM_apply,Complex.mul_re] using d
  have m:=S.toInverse.pos
  have sp:=slowPos n v
  convert! e.fun_div (slowD n v) sp.ne' using 1
  · ext t
    rw [unitPath,Complex.div_ofReal_re,mul_div_assoc]
  rw [Complex.sub_re,unitPath,Complex.div_ofReal_re]
  field_simp
namespace Small
variable (S:Small n p F g)
include S
lemma tracked (hv:0 ≤ v) (h:cap n g * Real.exp v ≤ 1/4) :
    1 - (unitPath n p F v).re ≤ 16*cap n g*Real.exp v:=by
  let f (u:ℝ):=-(n:ℝ)*(unitPath n p F u).re - 16*cap n g*Real.exp u
  have d {u:ℝ} (hu:0 ≤ u):HasDerivAt f
      ((drift n g u^2-unitPath n p F u).re - 16*cap n g*Real.exp u) u :=
    (unitD S.toSpin hu).sub ((Real.hasDerivAt_exp _).const_mul _)
  have a:AntitoneOn f (Icc 0 v):=by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
    · exact fun _ hu => (d hu.1).continuousAt.continuousWithinAt
    · exact fun _ hu => (d (interior_subset hu).1).differentiableAt.differentiableWithinAt
    intro u hu
    have m:=interior_subset hu
    rw [(d m.1).deriv]
    apply sub_nonpos.mpr
    apply le_trans (Complex.re_le_norm _)
    exact S.drift_bound m.1 ((mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr m.2) (cap_pos n g)).trans h)
  have q:=a (left_mem_Icc.mpr hv) (right_mem_Icc.mpr hv) hv
  have z0:unitPath n p F 0 = 1:=by simp [unitPath,S.toSpin.pathZero,slow]
  unfold f at q
  rw [z0,Complex.one_re,Real.exp_zero] at q
  have high:=S.toSpin.toInverse.nr
  apply le_of_mul_le_mul_left _ S.toSpin.toInverse.pos
  linarith [cap_pos n g,mul_le_mul_of_nonneg_right (show (1:ℝ) ≤ n by linarith)
    (show 0 ≤ 16*cap n g*Real.exp v by have:=cap_pos n g; positivity)]
lemma x_tracked (hv:0 ≤ v) (h:cap n g * Real.exp v ≤ 1/4) :
    1 - x n g v^2 ≤ 32*cap n g*Real.exp v:=by
  have q:=(Complex.re_le_norm (unitPath n p F v - drift n g v^2)).trans
    ((norm_sub_rev _ _).le.trans (S.drift_bound hv h))
  rw [Complex.sub_re,sq,Complex.mul_re] at q
  unfold x
  linarith [S.tracked hv h,sq_nonneg (drift n g v).im]
lemma x_global (hv:0 ≤ v) :
    1 - x n g v^2 ≤ kappa n g/20 * Real.exp (7*v/8):=by
  have kp:=S.toSpin.kPos
  have cp:=cap_pos n g
  rcases le_or_gt 1 (kappa n g/20 * Real.exp (7*v/8)) with big|small
  · linarith [sq_nonneg (x n g v)]
  have r:32*cap n g*Real.exp (v/8) ≤ kappa n g/20:=by
    apply le_of_pow_le_pow_left₀ (show (7:ℕ) ≠ 0 by decide) (by positivity)
    rw [mul_pow,←Real.exp_natCast_mul,show (7:ℕ)*(v/8)=7*v/8 by push_cast;ring]
    refine (mul_le_mul_of_nonneg_right S.small_power (Real.exp_pos _).le).trans ?_
    rw [show (8:ℕ)=7+1 by decide,pow_succ _ 7,mul_assoc]
    exact mul_le_of_le_one_right (by positivity) small.le
  have e:=mul_le_mul_of_nonneg_right r (Real.exp_pos (7*v/8)).le
  rw [mul_assoc (32*cap n g),←Real.exp_add,show v/8+7*v/8=v by ring] at e
  exact (S.x_tracked hv (by linarith)).trans e
end Small
end Tang.Tiny
namespace Tang.Tiny
open Tang.Mellin Tang.Path
variable {p:ℂ[X]} {n:ℕ} {F g:ℂ → ℂ} {v:ℝ}
lemma weight_large (hn:8 ≤ n) (hv:0 < v) (h:2 ≤ Real.exp v) :
    W n v ≤ 2*Real.exp (-v):=by
  have l:1/2 ≤ t v:=by
    rw [t,Real.exp_neg]
    have b:=one_div_le_one_div_of_le (by norm_num) h
    rw [one_div (Real.exp _)] at b
    linarith
  have r:rayWeight (exponent n) (t v) ≤ (t v)⁻¹:=by
    rw [rayWeight,←Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_ge (tPos hv) (tLt _).le (by linarith [(expo hn).1])
  have a:0 ≤ rayWeight (exponent n) (t v)-1:=sub_nonneg.mpr
    (Real.one_le_rpow_of_pos_of_le_one_of_nonpos (tPos hv) (tLt _).le (by linarith [(expo hn).2]))
  have sl:slow n v ≤ 1:=Real.exp_le_one_iff.mpr
    (div_nonpos_of_nonpos_of_nonneg (by linarith) (Nat.cast_nonneg _))
  rw [W]
  refine (mul_le_of_le_one_right (mul_nonneg (sig hn).le a) sl).trans ?_
  refine (mul_le_of_le_one_left a (show sigma n ≤ 1 from Real.sin_le_one _)).trans ?_
  have d:(t v)⁻¹ - 1 = Real.exp (-v)/t v:=by
    have tp:=tPos hv
    field_simp
    unfold t
    ring
  have e:=div_le_div_of_nonneg_left (Real.exp_pos (-v)).le (show (0:ℝ)<1/2 by norm_num) l
  linarith
lemma weight_global (hn:8 ≤ n) (hv:0 < v) :
    W n v * Real.exp (7*v/8) ≤ 2*W n v + 2*Real.exp ((-1/8)*v):=by
  have u:=Wpos hn hv
  rcases le_total (Real.exp v) 2 with h|h
  · have b:=(Real.exp_le_exp.mpr (show 7*v/8 ≤ v by linarith)).trans h
    linarith [mul_le_mul_of_nonneg_left b u,Real.exp_pos ((-1/8)*v)]
  have b:=mul_le_mul_of_nonneg_right (weight_large hn hv h) (Real.exp_pos (7*v/8)).le
  rw [mul_assoc 2,←Real.exp_add,show -v+7*v/8=(-1/8)*v by ring] at b
  linarith
theorem reject (S:Spin n p F g) (k:kappa n g ≤ 1/10^7)
    (u:n*kappa n g ≤ 0.001):False:=by
  let D:Small n p F g:=⟨S,k,u⟩
  have j:=S.chargeIdentity
  have b:=baseCharge S.high
  have e:=integrableOn_exp_mul_Ioi (show (-1/8:ℝ) < 0 by norm_num) 0
  have q:(∫ v in Ioi (0:ℝ),W n v*(1-x n g v^2)) ≤
      ∫ v in Ioi (0:ℝ),kappa n g/20 * (2*W n v+2*Real.exp ((-1/8)*v)):=by
    apply integral_mono_ae j.1 (((b.1.const_mul 2).fun_add (e.const_mul 2)).const_mul _)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
    have l:0 < v:=hv
    refine (mul_le_mul_of_nonneg_left (D.x_global l.le) (Wpos S.high l)).trans ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (weight_global S.high l) (div_nonneg S.kPos.le (by norm_num))
  rw [j.2,integral_const_mul,integral_add (b.1.const_mul 2) (e.const_mul 2),
    integral_const_mul,integral_const_mul,b.2,
    integral_exp_mul_Ioi (show (-1/8:ℝ) < 0 by norm_num),mul_zero,Real.exp_zero] at q
  linarith [mul_lt_mul_of_pos_left (Constants.model_upper S.high) S.kPos,S.kPos]
end Tang.Tiny
end
section
open Set MeasureTheory MeasureTheory.Measure Polynomial ENNReal Metric Filter Topology Erdos1044
open scoped Real
section
namespace Tang
namespace Inverse
variable {n:ℕ} {p:ℂ[X]} {F:ℂ → ℂ} (C:Inverse n p F)
include C
lemma extensionDerivative {w:ℂ} (hw:w ∈ ball (0:ℂ) 1) :
    (1-‖p.eval 0‖) * ‖deriv (phi p F) w‖ ≤ 2:=by
  let R:=1-‖p.eval 0‖
  rcases eq_or_lt_of_le C.pUpper with h|h
  · rw [h,sub_self,zero_mul];norm_num
  have hR:0 < R:=sub_pos.mpr h
  have k:R + dist (p.eval 0*w) 0 ≤ 1:=by
    rw [dist_zero_right,norm_mul]
    unfold R
    linarith [mul_le_of_le_one_right (norm_nonneg (p.eval 0)) (mem_ball_zero_iff.mp hw).le]
  have b:=closedBall_subset_closedBall' k
  have d:DiffContOnCl ℂ F (ball (p.eval 0*w) R) :=
    ⟨C.analytic.differentiableOn.mono (ball_subset_ball' k),
      C.cont.mono (closure_ball_subset_closedBall.trans b)⟩
  have f:=Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hR d
    (fun _ hy => Tiny.inverse_disk C (b (sphere_subset_closedBall hy)))
  rw [C.normalizedDeriv hw,norm_div,norm_mul,mul_div_assoc]
  rw [mul_comm]
  exact (le_div_iff₀ hR).mp ((mul_le_of_le_one_right (norm_nonneg _)
    ((div_le_one (norm_pos_iff.mpr C.centerPos)).mpr C.leRoot)).trans f)
end Inverse
open Slit Tang.Path
namespace Long
variable {n:ℕ} {p:ℂ[X]} {F g:ℂ → ℂ} {L v:ℝ} (D:Long n p F g L)
include D
lemma fastD (v0:0 ≤ v) (v1:v ≤ 1.35*radius L) :
    0.2 ≤ n * ‖deriv (phi p F) (t v)‖ * Real.exp (-v):=by
  have q:=congrArg norm (D.toSpin.rootD _ (tDisk v0))
  rw [norm_pow,norm_mul,norm_neg,Complex.norm_natCast] at q
  have a:slow n v * ‖drift n g v‖^2 = Real.exp (-v) * ‖g (t v)‖^2:=by
    rw [drift,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,← mul_assoc,scales]
  rw [← q,mul_comm,← a]
  exact (show (0.2:ℝ) ≤ 0.239*0.925 by norm_num).trans (mul_le_mul (D.positiveSlow v1)
    (D.nearLower v0 v1) (by norm_num) (slowPos _ _).le)
lemma terminalGain (v0:0 ≤ v) (v1:v ≤ 1.35*radius L) :
    1-‖p.eval 0‖ ≤ 10*n*Real.exp (-v):=by
  have T:=D.toSpin.toInverse
  have a:=mul_le_mul_of_nonneg_left (D.fastD v0 v1) (sub_nonneg.mpr T.pUpper)
  have b:=T.extensionDerivative (tDisk v0)
  linarith [mul_le_mul_of_nonneg_right b (show 0 ≤ n*Real.exp (-v) by positivity)]
end Long
end Tang
end
section
namespace Tang
open Slit Tang.Path
namespace Long
lemma exp6 {x:ℝ} (h:10000 ≤ x):10*x^6 ≤ Real.exp (0.15*x):=by
  have p:0 < x:=by linarith
  have k:0 ≤ 0.02*x:=by positivity
  have b:x ≤ Real.exp (0.02*x):=by nlinarith [Real.quadratic_le_exp_of_nonneg k]
  have c:10 ≤ Real.exp (0.03*x):=by linarith [Real.add_one_le_exp (0.03*x)]
  have t:=mul_le_mul c (pow_le_pow_left₀ p.le b 6) (by positivity) (Real.exp_pos _).le
  rw [← Real.exp_natCast_mul,← Real.exp_add,
    show 0.03*x+((6:ℕ):ℝ)*(0.02*x) = 0.15*x by push_cast;ring] at t
  exact t
variable {n:ℕ} {p:ℂ[X]} {F g:ℂ → ℂ} {L:ℝ} (D:Long n p F g L)
include D
lemma largeR:10000 ≤ radius L:=by unfold radius;linarith [D.highL]
lemma projection :
    (n:ℝ)^2 * (1 - ‖p.eval 0‖) ≤ Real.exp (-1.2 * radius L):=by
  have r:=D.largeR
  have p0:=D.toSpin.toInverse.pos
  rcases le_or_gt (n:ℝ) (radius L ^2) with m|m
  · have a:=D.terminalGain (v:=1.35*radius L) (by linarith) le_rfl
    have d:(n:ℝ)^3 ≤ radius L ^6:=by
      rw [show 6 = 2*3 from rfl,pow_mul]
      exact pow_le_pow_left₀ p0.le m _
    have b:10*(n:ℝ)^3 ≤ Real.exp (0.15*radius L):=by linarith [exp6 r]
    have c:=mul_le_mul_of_nonneg_right b (Real.exp_pos (-(1.35*radius L))).le
    rw [← Real.exp_add,show 0.15*radius L + -(1.35*radius L) = -1.2*radius L by ring] at c
    linarith [mul_le_mul_of_nonneg_left a (sq_nonneg (n:ℝ))]
  let y:=√(n:ℝ)
  have e:(n:ℝ) = y^2:=(Real.sq_sqrt p0.le).symm
  have f:radius L ≤ y:=by nlinarith [show 0 ≤ y by unfold y; positivity]
  have y0:=r.trans f
  have d:2*(n:ℝ)^2 ≤ Real.exp (0.15*y):=by
    have h:1 ≤ y^2:=by nlinarith
    rw [e,← pow_mul]
    linarith [exp6 y0,mul_le_mul_of_nonneg_right h (pow_nonneg (by linarith:0 ≤ y) 4),
      pow_nonneg (by linarith:0 ≤ y) 4]
  have A:=(Pulse.atanLower (Pulse.width n)).trans D.toSpin.toInverse.terminal.le
  have b:1-‖p.eval 0‖ ≤ 2/Real.exp (2*Pulse.width n):=by linarith
  apply (mul_le_mul_of_nonneg_left b (sq_nonneg (n:ℝ))).trans
  rw [← mul_div_assoc,mul_comm _ 2]
  refine (div_le_div_of_nonneg_right d (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_sub,Real.exp_le_exp,Pulse.width]
  change 0.15*y - 2*(2.76*y - 3.30) ≤ _
  linarith
lemma transferred:Cayley.Bounds n p F L :=
  Cayley.transfer D.toSpin D.highL D.rn D.projection D.right
end Long
end Tang
end
end
section
open Set MeasureTheory MeasureTheory.Measure Metric Filter Topology Polynomial Erdos1044
open scoped Real
namespace Tang.Cayley.Return
open Tang.Slit Tang.Path
open scoped ComplexConjugate
variable {n:ℕ} {p:ℂ[X]} {F g:ℂ → ℂ} {L:ℝ} {v:ℝ} {w:ℂ}
noncomputable def coord (n:ℕ) (q:ℂ):=2*n*(1-q)/(1+q)
lemma reflect_back {q:ℂ} (hn:0 < (n:ℝ)) (hq:1+q ≠ 0) :
    a n (coord n q) = 2/(1+q) ∧ b n (coord n q) = 2*q/(1+q) ∧ Z n (coord n q) = q:=by
  have nz:(n:ℂ) ≠ 0:=by exact_mod_cast hn.ne'
  have l:a n (coord n q) = 2/(1+q):=by
    unfold a coord
    field_simp
    ring
  have r:b n (coord n q) = 2*q/(1+q):=by
    unfold b coord
    field_simp
    ring
  refine ⟨l,r,?_⟩
  rw [Z,l,r]
  field_simp
lemma original_disk {q:ℂ} {d:ℝ} (hd:0 ≤ d) (du:d ≤ 1) (h:‖1-q‖ ≤ 1.075*d)
    (e:0.925*d ≤ 1-q.re):‖q‖ ≤ 1:=by
  have r:=pow_le_pow_left₀ (norm_nonneg _) h 2
  rw [←circleSq,Complex.sub_re,Complex.one_re,Complex.sub_im,Complex.one_im] at r
  nlinarith [circleSq q,norm_nonneg q]
variable (D:Long n p F g L)
include D
lemma extent (v0:0 ≤ v) (v1:v ≤ 1.4*L) :
    ‖1-z p F v‖ ≤ 1.075 * (1-slow n v):=by
  have u:v ≤ 1.35 * radius L:=by unfold radius;linarith [D.highL]
  have S:=D.toSpin
  have i:=(show Continuous (slow n) by unfold slow;fun_prop).intervalIntegrable
    (μ:=volume) 0 v
  have ix:=payInt le_rfl v0 (Complex.continuous_re.comp_continuousOn (driftC S.hardy n)) n
  have iy:=payInt le_rfl v0 (Complex.continuous_im.comp_continuousOn (driftC S.hardy n)) n
  change IntervalIntegrable (fun t => slow n t * x n g t ^2) volume 0 v at ix
  change IntervalIntegrable (fun t => slow n t * y n g t ^2) volume 0 v at iy
  have b:pay n (x n g) 0 v + pay n (y n g) 0 v ≤
      ∫ t in (0:ℝ)..v,1.075 * slow n t:=by
    rw [pay,pay,←intervalIntegral.integral_add ix iy]
    refine intervalIntegral.integral_mono_on v0 (ix.add iy) (i.const_mul _) (fun t ht => ?_)
    have q:=norm_sub_norm_le (drift n g t^2) 1
    rw [norm_one] at q
    rw [←speed,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (slowPos _ _),mul_comm]
    exact mul_le_mul_of_nonneg_right (by linarith [D.nearSq ht.1 (ht.2.trans u)]) (slowPos _ _).le
  rw [intervalIntegral.integral_const_mul,D.slowPrefix v0] at b
  have c:=(S.arcSegment le_rfl v0).1
  rw [S.pathZero] at c
  apply le_of_mul_le_mul_left _ S.toInverse.pos
  linarith
lemma path_size (v0:0 ≤ v) (v1:v ≤ 1.4*L) :
    ‖z p F v‖ ≤ 1 ∧ ‖1-z p F v‖ ≤ 1.075 * (v/n):=by
  have np:=D.toSpin.toInverse.pos
  have l:0 ≤ 1-slow n v:=sub_nonneg.mpr
    (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by linarith) np.le))
  have b:1-slow n v ≤ v/(n:ℝ):=by
    have m:=Real.add_one_le_exp (-v/n)
    rw [neg_div] at m
    rw [slow,neg_div]
    linarith
  refine ⟨original_disk l (sub_le_self _ (slowPos _ _).le) (extent D v0 v1)
    (D.position v0 (by unfold radius;linarith [D.highL])).1,?_⟩
  exact (extent D v0 v1).trans (mul_le_mul_of_nonneg_left b (by norm_num))
lemma path_window (v0:0 ≤ v) (v1:v ≤ 1.4*L) :
    let q:=z p F v
    let w:=coord n q
    Z n w = q ∧ ‖w‖ ≤ 1.512*L ∧ 1 ≤ ‖a n w‖ ∧ ‖b n w‖ ≤ 1.1:=by
  intro q w
  have np:=D.toSpin.toInverse.pos
  obtain ⟨e,d⟩:=path_size D v0 v1
  have du:1.996 ≤ ‖1+q‖:=by
    have b:v/n ≤ 0.003:=(div_le_iff₀ np).mpr (by linarith [D.LN])
    have r:=norm_add_le (1-z p F v) (1+z p F v)
    rw [show (1-z p F v)+(1+z p F v)=2 by ring,Complex.norm_ofNat] at r
    unfold q
    linarith
  have dl:‖1+q‖ ≤ 2:=(norm_add_le _ _).trans (by rw [norm_one];change ‖q‖ ≤ 1 at e;linarith)
  have dp:0 < ‖1+q‖:=by linarith
  obtain ⟨r,s,t⟩:=reflect_back np (norm_pos_iff.mp dp)
  refine ⟨t,?_,?_,?_⟩
  · unfold w coord
    rw [norm_div,norm_mul,norm_mul,Complex.norm_ofNat,Complex.norm_natCast,div_le_iff₀ dp]
    have a:=mul_le_mul_of_nonneg_left d np.le
    rw [mul_left_comm,mul_div_cancel₀ _ np.ne'] at a
    unfold q at *
    linarith [mul_le_mul_of_nonneg_left du (show 0 ≤ L by linarith [D.highL])]
  · unfold w
    rw [r,norm_div,Complex.norm_ofNat,one_le_div dp]
    exact dl
  · unfold w
    rw [s,norm_div,norm_mul,Complex.norm_ofNat,div_le_iff₀ dp]
    change ‖q‖ ≤ 1 at e
    linarith
end Tang.Cayley.Return
namespace Tang.Cayley.Return
open Tang.Slit Tang.Path
open scoped ComplexConjugate
variable {n:ℕ} {p:ℂ[X]} {F g:ℂ → ℂ} {L:ℝ} {v:ℝ} {w:ℂ}
lemma dA (n:ℕ) (w:ℂ):HasDerivAt (a n) (1/(2*n:ℂ)) w :=
  ((hasDerivAt_id' w).div_const _).const_add _
lemma dB (n:ℕ) (w:ℂ):HasDerivAt (b n) (-(1/(2*n:ℂ))) w :=
  ((hasDerivAt_id' w).div_const _).const_sub _
lemma dZ (n:ℕ) (ha:a n w ≠ 0) :
    HasDerivAt (Z n) (-1/((n:ℂ)*a n w^2)) w:=by
  refine ((dB n w).fun_div (dA n w) ha).congr_deriv ?_
  have e:b n w = 2-a n w:=by unfold a b;ring
  rw [e]
  ring
lemma dQ (p:ℂ[X]) (F:ℂ → ℂ) (z:ℂ) :
    HasDerivAt (Q p F) (p.derivative.eval (F 0*z)*F 0/p.eval 0) z:=by
  have m:=(p.hasDerivAt (F 0*z)).comp z ((hasDerivAt_id' z).const_mul (F 0))
  rw [mul_one] at m
  exact m.div_const _
set_option maxHeartbeats 700000 in
lemma residual_formula (S:Inverse n p F) (ha:a n w ≠ 0) :
    B n p F w/2+b n w*deriv (B n p F) w = a n w^(n-1)*Tiny.residual n p F (Z n w):=by
  have m:=(dQ p F (Z n w)).comp w (dZ n ha)
  have d:=((((dA n w).pow n).mul m).sub ((dA n w).pow n)).sub
    (((dB n w).pow n).const_mul (c n p F))
  have np:0 < n:=by have:=S.high;omega
  have nz:(n:ℂ) ≠ 0:=Nat.cast_ne_zero.mpr np.ne'
  have h0:=S.atZero
  have e (x:ℂ):x^n = x^(n-1)*x:=by rw [←pow_succ,Nat.sub_add_cancel np]
  have q:b n w = 2-a n w:=by unfold a b;ring
  change HasDerivAt (B n p F) _ w at d
  rw [d.deriv,B,Tiny.residual_eq S,Function.comp_apply,Pi.pow_apply,e (a n w),e (b n w)]
  generalize Q p F (Z n w) = t
  generalize p.derivative.eval (F 0 * Z n w) = s
  rw [Z,q]
  field_simp
  ring
variable (D:Long n p F g L)
include D
lemma center_slope (H:Bounds n p F L) (hw:‖w‖ ≤ 1.512*L) :
    ‖deriv (B n p F) w‖ ≤ Real.exp (-1.5*L):=by
  have b {z:ℂ} (h:z ∈ closedBall w 1):‖z‖ ≤ 1.6*L:=by
    have y:=mem_closedBall_iff_norm.mp h
    linarith [norm_sub_norm_le z w,D.highL]
  have a:DiffContOnCl ℂ (B n p F) (ball w 1):=by
    apply DifferentiableOn.diffContOnCl
    intro z hz
    have u:=b (closure_ball_subset_closedBall hz)
    exact (diffB (by linarith [D.LN,D.highN]:‖z‖ < 2*(n:ℝ))).differentiableWithinAt
  have r:=Complex.norm_deriv_le_of_forall_mem_sphere_norm_le zero_lt_one a
    (fun z hz => centerBound D.highL D.rn H (b (sphere_subset_closedBall hz)))
  simpa using r
lemma residual_cap (H:Bounds n p F L) (v0:0 ≤ v) (v1:v ≤ 1.4*L) :
    ‖Tiny.residual n p F (z p F v)‖ ≤ 1.6 * Real.exp (-1.5*L):=by
  let w:=coord n (z p F v)
  obtain ⟨e,m,h,k⟩:=path_window D v0 v1
  have c:=center_slope D H m
  have y:=centerBound D.highL D.rn H (m.trans (by linarith [D.highL]))
  have q:=residual_formula D.toSpin.toInverse (norm_pos_iff.mp (zero_lt_one.trans_le h))
  rw [e] at q
  have u:=congrArg norm q
  rw [norm_mul,norm_pow] at u
  have g:=norm_add_le (B n p F w/2) (b n w*deriv (B n p F) w)
  rw [norm_div,Complex.norm_ofNat,norm_mul] at g
  have i:=mul_le_mul k c (norm_nonneg _) (by norm_num)
  refine (le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ h (n:=n-1))).trans ?_
  rw [←u]
  unfold w at g
  linarith
end Tang.Cayley.Return
namespace Tang.Cayley.Return
open Tang.Slit Tang.Path
open scoped ComplexConjugate
variable {n:ℕ} {p:ℂ[X]} {F g:ℂ → ℂ} {L:ℝ} {v:ℝ} {w:ℂ}
lemma expThree:20 ≤ Real.exp 3:=by
  have e:=pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le 3
  rw [←Real.exp_natCast_mul] at e
  norm_num at e
  linarith
lemma expFive:80 ≤ Real.exp 5:=by
  have e:=pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le 5
  rw [←Real.exp_natCast_mul] at e
  norm_num at e
  linarith
variable (D:Long n p F g L)
include D
lemma gap (H:Bounds n p F L) (v0:0 ≤ v) (v1:v ≤ 1.4*L) :
    ‖drift n g v^2 - Tiny.unitPath n p F v‖ ≤ 2*Real.exp (v - 1.5*L):=by
  have b:v ≤ 1.35*radius L:=by unfold radius;linarith [D.highL]
  have e:‖drift n g v^2‖ ≤ 1.075:=by
    have q:=norm_sub_norm_le (drift n g v^2) 1
    rw [norm_one] at q
    linarith [D.nearSq v0 b]
  have r:=residual_cap D H v0 v1
  rw [←Tiny.unit_identity D.toSpin v0,add_mul,one_mul,sub_add_cancel_left,norm_neg,norm_mul,
    Tiny.coeffError,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
  refine (mul_le_mul (mul_le_mul_of_nonneg_left r (Real.exp_pos _).le) e (norm_nonneg _)
    (by positivity)).trans ?_
  rw [show -1.5*L= -(1.5*L) by ring,mul_left_comm (Real.exp v),←Real.exp_add,←sub_eq_add_neg]
  linarith [Real.exp_pos (v-1.5*L)]
lemma shifted (H:Bounds n p F L) (v0:0 ≤ v) (v1:v ≤ 1.4*L) :
    1-(Tiny.unitPath n p F v).re ≤ 2*Real.exp (v-1.5*L):=by
  let f (s:ℝ):=-(n:ℝ)*(Tiny.unitPath n p F s).re - 2*Real.exp (s-1.5*L)
  have d {s:ℝ} (hs:0 ≤ s):HasDerivAt f
      ((drift n g s^2-Tiny.unitPath n p F s).re - 2*Real.exp (s-1.5*L)) s:=by
    have m:=(((hasDerivAt_id' s).sub_const (1.5*L)).exp).const_mul 2
    simp only [mul_one] at m
    exact (Tiny.unitD D.toSpin hs).sub m
  have a:AntitoneOn f (Icc 0 v):=by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
    · exact fun _ hs => (d hs.1).continuousAt.continuousWithinAt
    · exact fun _ hs => (d (interior_subset hs).1).differentiableAt.differentiableWithinAt
    intro s hs
    have m:=interior_subset hs
    rw [(d m.1).deriv]
    exact sub_nonpos.mpr ((Complex.re_le_norm _).trans (gap D H m.1 (m.2.trans v1)))
  have b:=a (left_mem_Icc.mpr v0) (right_mem_Icc.mpr v0) v0
  have z0:Tiny.unitPath n p F 0 = 1:=by simp [Tiny.unitPath,D.toSpin.pathZero,slow]
  unfold f at b
  rw [z0,Complex.one_re] at b
  apply le_of_mul_le_mul_left _ D.toSpin.toInverse.pos
  linarith [Real.exp_pos (0-1.5*L),mul_le_mul_of_nonneg_right
    (show (1:ℝ) ≤ n by linarith [D.highN]) (Real.exp_pos (v-1.5*L)).le]
lemma all_x (H:Bounds n p F L) (v0:0 ≤ v) :
    1-x n g v^2 ≤ kappa n g/20 * Real.exp (7*v/8):=by
  rw [←D.expEq,div_mul_eq_mul_div,←Real.exp_add]
  rcases le_total v (1.4*L) with h|h
  · have e:=(Complex.re_le_norm (Tiny.unitPath n p F v - drift n g v^2)).trans
      ((norm_sub_rev _ _).le.trans (gap D H v0 h))
    rw [Complex.sub_re,sq,Complex.mul_re] at e
    have q:1-x n g v^2 ≤ 4*Real.exp (v-1.5*L):=by
      unfold x
      linarith [shifted D H v0 h,sq_nonneg (drift n g v).im]
    refine q.trans ?_
    have r:80 ≤ Real.exp ((-L+7*v/8)-(v-1.5*L)) :=
      expFive.trans (Real.exp_le_exp.mpr (by linarith [D.highL]))
    rw [Real.exp_sub,le_div_iff₀ (Real.exp_pos _)] at r
    linarith
  have q:20 ≤ Real.exp (-L+7*v/8) :=
    expThree.trans (Real.exp_le_exp.mpr (by linarith [D.highL]))
  linarith [sq_nonneg (x n g v)]
lemma contradiction (H:Bounds n p F L):False:=by
  have S:=D.toSpin
  have j:=S.chargeIdentity
  have b:=baseCharge S.high
  have e:=integrableOn_exp_mul_Ioi (show (-1/8:ℝ) < 0 by norm_num) 0
  have q:(∫ v in Ioi (0:ℝ),W n v*(1-x n g v^2)) ≤
      ∫ v in Ioi (0:ℝ),kappa n g/20 * (2*W n v+2*Real.exp ((-1/8)*v)):=by
    apply integral_mono_ae j.1 (((b.1.const_mul 2).fun_add (e.const_mul 2)).const_mul _)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
    have l:0 < v:=hv
    refine (mul_le_mul_of_nonneg_left (all_x D H l.le) (Wpos S.high l)).trans ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (Tiny.weight_global S.high l) (div_nonneg S.kPos.le (by norm_num))
  rw [j.2,integral_const_mul,integral_add (b.1.const_mul 2) (e.const_mul 2),
    integral_const_mul,integral_const_mul,b.2,
    integral_exp_mul_Ioi (show (-1/8:ℝ) < 0 by norm_num),mul_zero,Real.exp_zero] at q
  linarith [mul_lt_mul_of_pos_left (Constants.model_upper S.high) S.kPos,S.kPos]
end Tang.Cayley.Return
open Polynomial
namespace Tang.Cayley
theorem rejectLong {n:ℕ} {p:ℂ[X]} {F g:ℂ → ℂ} {L:ℝ}
    (D:Long n p F g L) (H:Bounds n p F L):False :=
  Return.contradiction D H
end Tang.Cayley
end
section
open Set MeasureTheory MeasureTheory.Measure Polynomial ENNReal Metric Filter Topology Erdos1044
open scoped Real
section
namespace Tang
namespace Spin
variable {n:ℕ} {p:ℂ[X]} {F g:ℂ → ℂ} (S:Spin n p F g)
include S
theorem gap:1/10^7 < kappa n g:=by
  by_contra! h
  rcases le_or_gt (n*kappa n g) 0.001 with small|large
  · exact Tiny.reject S h small
  let D:Long n p F g (-Real.log (kappa n g)):=⟨S,h,large,rfl⟩
  exact Cayley.rejectLong D D.transferred
end Spin
end Tang
end
section
namespace Tang
def PositiveGap:Prop :=
  ∀ n:ℕ,∀ p:ℂ[X],∀ F g:ℂ → ℂ,Spin n p F g → 1/10^7 < kappa n g → False
theorem analytic_of_gap (h:PositiveGap) :
    OMA.R_Erdos1044_erdos_1044_variants_fixed_degree_R2.H3:=by
  intro n hi p hp hd F hc ha e endp
  apply le_of_not_gt
  intro less
  have R:Inverse n p F:=⟨hi,hp,hd,hc,ha,e,endp,less⟩
  obtain ⟨g,S⟩:=R.obtainSpin
  exact h n p F g S S.gap
end Tang
end
end
theorem Tang.fixed_of_gap:Tang.PositiveGap →
    (∀ (n : ℕ) (_ : 0 < n),
      IsLeast {L : ℝ≥0∞ | ∃ f : ℂ[X], IsAdmissible f ∧ f.natDegree = n ∧ maxBoundaryLength f = L}
        (maxBoundaryLength (X ^ n - 1))) :=
  fun h => Tang.fixed_of_analytic (Tang.analytic_of_gap h)
end
