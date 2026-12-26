module

public import Tang.Defect

-- SPDX-License-Identifier: Apache-2.0
-- Adapted and split from Root.lean for Lean 4.37.1. See NOTICE.
@[expose] public section

section
section
open Set MeasureTheory MeasureTheory.Measure Polynomial ENNReal Metric Filter Topology Erdos1044
open scoped Real
section
namespace Tang
open InnerProductSpace Tang.Path Logistic
open scoped RealInnerProductSpace
namespace Mean
variable {n:ℕ} {p:ℂ[X]} {F g:ℂ → ℂ} {h b v:ℝ} {w:ℝ → ℝ}
noncomputable def avg (w f:ℝ → ℝ):=∫ v in Ioi (0:ℝ),w v * f v
noncomputable def shape (w:ℝ → ℝ) (s:ℝ):=avg w (fun v => freq (t v) s)
structure Law (h:ℝ) (w:ℝ → ℝ):Prop where
  low:0 < h
  high:h < 1
  meas:Measurable w
  nn:∀ v:ℝ,0 < v → 0 ≤ w v
  one:(∫ v in Ioi (0:ℝ),w v) = 1
  tilt:IntegrableOn (fun v => w v * Real.exp (0.75*h*v)) (Ioi 0)
lemma finiteWeight (h:ℝ):SigmaFinite (weight h) :=
  SigmaFinite.withDensity_of_ne_top (Eventually.of_forall fun _ => ENNReal.ofReal_ne_top)
lemma Kmeas:Measurable (fun p:ℝ × ℝ => freq (t p.1) p.2):=by
  have ht:Measurable (fun p:ℝ × ℝ => t p.1):=tc.measurable.comp measurable_fst
  exact ht.div (ht.add (((measurable_const.sub ht).pow_const 2).mul
    ((measurable_const.mul measurable_snd).exp)))
namespace Law
variable (k:Law h w)
include k
lemma integrable:IntegrableOn w (Ioi 0) :=
  Integrable.of_integral_ne_zero (k.one.trans_ne one_ne_zero)
lemma shapeBound (s:ℝ):shape w s ∈ Icc (0:ℝ) 1:=by
  have c:Measurable (fun v => freq (t v) s):=by
    exact Kmeas.comp (measurable_id.prodMk measurable_const)
  have l (v:ℝ) (hv:0 < v):w v * freq (t v) s ∈ Icc (0:ℝ) (w v) :=
    ⟨mul_nonneg (k.nn v hv) (freqIcc (tMem hv.le) s).1,
     mul_le_of_le_one_right (k.nn v hv) (freqIcc (tMem hv.le) s).2⟩
  have b:IntegrableOn (fun v => w v * freq (t v) s) (Ioi 0):=by
    apply k.integrable.mono' (k.meas.mul c).aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
    rw [Pi.mul_apply,Real.norm_of_nonneg (l v hv).1]
    exact (l v hv).2
  exact ⟨setIntegral_nonneg measurableSet_Ioi (fun v hv => (l v hv).1),
    (setIntegral_mono_on b k.integrable measurableSet_Ioi (fun v hv => (l v hv).2)).trans_eq
      k.one⟩
lemma shapeMeas:Measurable (shape w):=by
  have e:Measurable (fun p:ℝ × ℝ => w p.1 * freq (t p.1) p.2) :=
    (k.meas.comp measurable_fst).mul Kmeas
  exact (e.stronglyMeasurable.integral_prod_left').measurable
end Law
end Mean
end Tang
end
section
namespace Tang
open InnerProductSpace Tang.Path Logistic
open scoped RealInnerProductSpace
namespace Mean
variable {n:ℕ} {p:ℂ[X]} {F g:ℂ → ℂ} {h b v:ℝ} {w:ℝ → ℝ}
noncomputable def half (h v:ℝ):=Real.exp (h*v/2)
noncomputable def trace (h:ℝ) (w:ℝ → ℝ) (p:ℝ × ℝ) :=
  w p.1 / half h p.1 * freq (t p.1) p.2 ^ 2
lemma halfPos (h v:ℝ):0 < half h v:=Real.exp_pos _
lemma halfC (h:ℝ):Continuous (half h):=by unfold half;fun_prop
lemma halfSq (h v:ℝ):half h v ^ 2 = Real.exp (h*v):=by
  rw [half,sq,← Real.exp_add,add_halves]
namespace Law
variable (k:Law h w)
include k
lemma intHalf:IntegrableOn (fun v => w v * half h v) (Ioi 0):=by
  apply k.tilt.mono' (k.meas.mul (halfC h).measurable).aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
  have p:0 < v:=hv
  have b:=k.nn v p
  rw [Pi.mul_apply,Real.norm_of_nonneg (mul_nonneg b (halfPos _ _).le)]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (by linarith [mul_pos k.low p])) b
lemma traceNN {s:ℝ} (p:0 < v):0 ≤ trace h w (v,s) :=
  mul_nonneg (div_nonneg (k.nn _ p) (halfPos _ _).le) (sq_nonneg _)
lemma intTrace (p:0 < v):Integrable (fun s => trace h w (v,s)) (weight h) :=
  ((freqLp k.high (tMem p.le)).integrable_sq).const_mul (w v / half h v)
lemma traceBound (p:0 < v) :
    (∫ s,‖trace h w (v,s)‖ ∂weight h) ≤ (4/h)*(w v*Real.exp (0.75*h*v)):=by
  have l:=k.low
  have z:=k.nn v p
  have hn:(∫ s,freq (t v) s ^ 2 ∂weight h) = ‖I h (t v)‖^2:=by
    rw [← real_inner_self_eq_norm_sq,MeasureTheory.L2.inner_def]
    apply integral_congr_ae
    filter_upwards [Icoe k.high (tMem p.le)] with s hs
    rw [Real.inner_apply,hs,sq]
  simp_rw [Real.norm_of_nonneg (k.traceNN p)]
  unfold trace
  dsimp only
  rw [integral_const_mul,hn]
  apply (mul_le_mul_of_nonneg_left (normCap k.high l.le p.le)
    (div_nonneg z (halfPos _ _).le)).trans
  have j:v+1.5 ≤ 4/h * Real.exp (0.25*h*v):=by
    rw [div_mul_eq_mul_div,le_div_iff₀ l]
    linarith [Real.add_one_le_exp (0.25*h*v),k.high]
  rw [← halfSq,← mul_assoc,show w v / half h v * half h v^2 = w v*half h v by
    have:=halfPos h v
    field_simp]
  apply (mul_le_mul_of_nonneg_left j (mul_nonneg z (halfPos _ _).le)).trans_eq
  rw [show 0.75*h*v = h*v/2+0.25*h*v by ring,Real.exp_add,half]
  ring
lemma intTraceProd :
    Integrable (trace h w) ((volume.restrict (Ioi 0)).prod (weight h)):=by
  have:=finiteWeight h
  have m:Measurable (trace h w) :=
    ((k.meas.comp measurable_fst).div ((halfC h).measurable.comp measurable_fst)).mul
      (Kmeas.pow_const 2)
  refine (integrable_prod_iff m.aestronglyMeasurable).mpr ⟨?_,?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv using k.intTrace hv
  refine (k.tilt.const_mul (4/h)).mono' m.stronglyMeasurable.norm.integral_prod_right'.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
  rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
  exact k.traceBound hv
end Law
end Mean
end Tang
end
section
namespace Tang
open InnerProductSpace Tang.Path Logistic
open scoped RealInnerProductSpace
namespace Mean
variable {n:ℕ} {p:ℂ[X]} {F g:ℂ → ℂ} {h b v:ℝ} {w:ℝ → ℝ}
noncomputable def blend (h:ℝ) (w:ℝ → ℝ):Space h:=by
  classical
  exact if m:MemLp (shape w) 2 (weight h) then m.toLp _ else 0
lemma scalarSquare {a b x c:ℝ} (p:0 ≤ a) (q:0 < b) :
    2*c*(a*x) ≤ c^2*(a*b)+(a/b)*x^2:=by
  apply le_of_mul_le_mul_right _ q
  rw [add_mul,mul_right_comm (a/b) _ b,div_mul_cancel₀ _ q.ne']
  linarith [mul_nonneg p (sq_nonneg (b*c-x))]
namespace Law
variable (k:Law h w)
include k
lemma meanInt (s:ℝ):IntegrableOn (fun v => w v * freq (t v) s) (Ioi 0):=by
  have c:Measurable (fun v => freq (t v) s):=Kmeas.comp (measurable_id.prodMk measurable_const)
  apply k.integrable.mono' (k.meas.mul c).aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
  have j:=freqIcc (tMem (le_of_lt hv)) s
  have p:=k.nn v hv
  rw [Pi.mul_apply,Real.norm_of_nonneg (mul_nonneg p j.1)]
  exact mul_le_of_le_one_right p j.2
lemma halfMass:1 ≤ avg w (half h):=by
  apply k.one.symm.trans_le
  apply setIntegral_mono_on k.integrable k.intHalf measurableSet_Ioi
  intro v hv
  have hp:0 < v:=hv
  exact le_mul_of_one_le_right (k.nn _ hp) (Real.one_le_exp_iff.mpr
    (div_nonneg (mul_nonneg k.low.le hp.le) zero_le_two))
lemma squareBound {s:ℝ} (hs:IntegrableOn (fun v => trace h w (v,s)) (Ioi 0)) :
    shape w s ^ 2 ≤ avg w (half h) * (∫ v in Ioi (0:ℝ),trace h w (v,s)):=by
  let c:=shape w s / avg w (half h)
  have e:=setIntegral_mono_on ((k.meanInt s).const_mul (2*c)) ((k.intHalf.const_mul (c^2)).fun_add hs)
    measurableSet_Ioi (fun v hv => scalarSquare (k.nn v hv) (halfPos h v) (x:=freq (t v) s)
      (c:=c))
  rw [integral_const_mul,integral_add (k.intHalf.const_mul (c^2)) hs,integral_const_mul] at e
  change 2*c * shape w s ≤ c^2*avg w (half h) + ∫ v in Ioi (0:ℝ),trace h w (v,s) at e
  have p:0 < avg w (half h):=zero_lt_one.trans_le k.halfMass
  have m:=mul_le_mul_of_nonneg_left e p.le
  have f:avg w (half h)*c = shape w s:=mul_div_cancel₀ _ p.ne'
  linear_combination m + (avg w (half h)*c - shape w s)*f
lemma shapeLp:MemLp (shape w) 2 (weight h):=by
  have:=finiteWeight h
  rw [memLp_two_iff_integrable_sq k.shapeMeas.aestronglyMeasurable]
  apply (k.intTraceProd.integral_prod_right.const_mul (avg w (half h))).mono'
    (k.shapeMeas.pow_const 2).aestronglyMeasurable
  filter_upwards [k.intTraceProd.prod_left_ae] with s hs
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact k.squareBound hs
lemma coe:(blend h w:ℝ → ℝ) =ᵐ[weight h] shape w:=by
  rw [blend,dite_eq_left k.shapeLp]
  exact k.shapeLp.coeFn_toLp
end Law
end Mean
end Tang
end
section
namespace Tang
open InnerProductSpace Tang.Path Logistic
open scoped RealInnerProductSpace
namespace Mean
variable {n:ℕ} {p:ℂ[X]} {F g:ℂ → ℂ} {h b v:ℝ} {w:ℝ → ℝ}
lemma prodNN (μ:Measure ℝ):∀ᵐ p ∂(volume.restrict (Ioi (0:ℝ))).prod μ,0 < p.1 :=
  quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioi)
lemma boundTwo {a b x u:ℝ} (p:0 ≤ a) (q:0 < b) :
    ‖a*x*u‖ ≤ a*b*u^2 + a/b*x^2:=by
  rw [Real.norm_eq_abs,abs_le]
  have i:=scalarSquare p q (c:=u) (x:=x)
  have j:=scalarSquare p q (c:=-u) (x:=x)
  constructor <;> linarith
namespace Law
variable (k:Law h w)
include k
lemma prodInt (u:Space h) :
    Integrable (fun p => w p.1 * freq (t p.1) p.2 * u p.2)
      ((volume.restrict (Ioi 0)).prod (weight h)):=by
  have:=finiteWeight h
  have m:Measurable (fun p:ℝ × ℝ => w p.1 * freq (t p.1) p.2 * u p.2) :=
    ((k.meas.comp measurable_fst).mul Kmeas).mul
      ((Lp.stronglyMeasurable u).measurable.comp measurable_snd)
  apply ((k.intHalf.mul_prod (Lp.memLp u).integrable_sq).fun_add k.intTraceProd).mono'
    m.aestronglyMeasurable
  filter_upwards [prodNN (weight h)] with p hp
  exact boundTwo (k.nn _ hp) (halfPos _ _)
lemma fiber (u:Space h) (p:0 < v) :
    w v * ⟪u,I h (t v)⟫_ℝ = ∫ s,w v*freq (t v) s*u s ∂weight h:=by
  rw [MeasureTheory.L2.inner_def,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [Icoe k.high (tMem p.le)] with s hs
  rw [Real.inner_apply,hs]
  ring
lemma intPair (u:Space h) :
    IntegrableOn (fun v => w v * ⟪u,I h (t v)⟫_ℝ) (Ioi 0):=by
  have:=finiteWeight h
  apply (k.prodInt u).integral_prod_left.congr
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
  exact (k.fiber u hv).symm
lemma pair (u:Space h) :
    avg w (fun v => ⟪u,I h (t v)⟫_ℝ) = ⟪u,blend h w⟫_ℝ:=by
  have:=finiteWeight h
  have eq:(∫ v in Ioi (0:ℝ),∫ s,w v * freq (t v) s * u s ∂weight h) =
      ∫ s,(∫ v in Ioi (0:ℝ),w v * freq (t v) s * u s) ∂weight h :=
    integral_integral_swap (f:=fun v s => w v*freq (t v) s*u s) (k.prodInt u)
  apply Eq.trans _ (eq.trans ?_)
  · exact setIntegral_congr_fun measurableSet_Ioi (fun _ hv => k.fiber u hv)
  rw [MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [k.coe] with s hs
  rw [integral_mul_const,Real.inner_apply,hs,mul_comm]
  rfl
lemma normIdentity:‖blend h w‖^2 = ∫ s,shape w s ^ 2 ∂weight h:=by
  rw [← real_inner_self_eq_norm_sq,MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [k.coe] with s hs
  rw [Real.inner_apply,hs,sq]
end Law
end Mean
end Tang
end
section
namespace Tang
open InnerProductSpace Tang.Path Logistic
open scoped RealInnerProductSpace
namespace Mean
variable {n:ℕ} {p:ℂ[X]} {F g:ℂ → ℂ} {h b v:ℝ} {w:ℝ → ℝ}
noncomputable def scale:ℝ:=√2/π
noncomputable def D0:ℝ:=2/π^2
lemma scalePos:0 < scale:=by unfold scale;positivity
lemma scaleSq:scale^2 = D0:=by rw [scale,div_pow,Real.sq_sqrt (by norm_num:(0:ℝ)≤2)];rfl
def Represents (h d:ℝ) (f:ℝ → ℝ) (u:Space h):Prop :=
  ∀ v:ℝ,0 ≤ v → f v = d + scale * ⟪u,I h (t v)⟫_ℝ
lemma existsControl (S:Spin n p F g) :
    ∃ u:Space (n:ℝ)⁻¹,‖u‖^2 < kappa n g - angular n g ∧
      Represents (n:ℝ)⁻¹ (g 0).re (x n g) u:=by
  obtain ⟨u,b,e⟩:=S.control
  refine ⟨u,lt_sub_iff_add_lt.mpr b,fun v hv => ?_⟩
  rw [x,drift,Complex.re_ofReal_mul]
  exact e _ (tMem hv)
namespace Law
variable (k:Law h w)
include k
lemma apply {d:ℝ} {f:ℝ → ℝ} {u:Space h} (r:Represents h d f u) :
    IntegrableOn (fun v => w v * f v) (Ioi 0) ∧ avg w f = d + scale * ⟪u,blend h w⟫_ℝ:=by
  let l (v:ℝ):=w v * d + scale * (w v * ⟪u,I h (t v)⟫_ℝ)
  have a:∀ v ∈ Ioi (0:ℝ),w v * f v = l v:=by
    intro v hv
    unfold l
    rw [r _ (le_of_lt hv)]
    ring
  have c:IntegrableOn l (Ioi 0) :=
    (k.integrable.mul_const d).fun_add ((k.intPair u).const_mul scale)
  refine ⟨c.congr_fun (fun v hv => (a v hv).symm) measurableSet_Ioi,?_⟩
  rw [avg,setIntegral_congr_fun measurableSet_Ioi (show EqOn (fun v => w v*f v) l (Ioi 0) from a)]
  unfold l
  rw [integral_add (k.integrable.mul_const d) ((k.intPair u).const_mul scale),
    integral_mul_const,integral_const_mul,k.one,one_mul,← k.pair]
  rfl
lemma sqBound {f:ℝ → ℝ}
    (m:IntegrableOn (fun v => w v * f v) (Ioi 0))
    (e:IntegrableOn (fun v => w v * f v^2) (Ioi 0)) :
    avg w f ^ 2 ≤ avg w (fun v => f v ^ 2):=by
  let c:=avg w f
  have u:=setIntegral_mono_on (m.const_mul (2*c))
    ((k.integrable.const_mul (c^2)).fun_add e) measurableSet_Ioi (fun v hv => by
      linarith [mul_nonneg (k.nn v hv) (sq_nonneg (c-f v))])
  rw [integral_const_mul,integral_add (k.integrable.const_mul (c^2)) e,integral_const_mul,
    k.one] at u
  unfold c avg at *
  linarith
end Law
end Mean
end Tang
end
section
namespace Tang
open InnerProductSpace Tang.Path Logistic
open scoped RealInnerProductSpace
namespace Mean
variable {n:ℕ} {p:ℂ[X]} {F g:ℂ → ℂ} {h b v:ℝ} {w:ℝ → ℝ}
open Mellin
noncomputable def dur (n:ℕ) (v:ℝ):=n * (1 - slow n v)
noncomputable def preWeight (n:ℕ) (v y:ℝ):=(Ioc (0:ℝ) v).indicator (slow n) y / dur n v
noncomputable def endw (n:ℕ) (v:ℝ):=slow n v / n
noncomputable def initial (n:ℕ) (v:ℝ):=W n v / constantC n
noncomputable def A (n:ℕ) (v:ℝ):=blend (n:ℝ)⁻¹ (preWeight n v)
noncomputable def Aend (n:ℕ):=blend (n:ℝ)⁻¹ (endw n)
noncomputable def J (n:ℕ):=blend (n:ℝ)⁻¹ (initial n)
noncomputable def baseMean (n:ℕ) (g:ℂ → ℂ):=avg (initial n) (x n g)
lemma positiveN (hi:8 ≤ n):0 < (n:ℝ):=by exact_mod_cast (by omega:0 < n)
lemma durPos (hi:8 ≤ n) (p:0 < v):0 < dur n v:=by
  have u:=positiveN hi
  apply mul_pos u
  rw [slow,sub_pos,Real.exp_lt_one_iff]
  exact div_neg_of_neg_of_pos (by linarith) u
lemma constantPos (hi:8 ≤ n):0 < constantC n :=
  lt_of_lt_of_le (by have:0 < Real.log 2:=Real.log_pos (by norm_num);positivity)
    (Constants.model_lower hi)
lemma factorMean {a:ℝ} (hi:8 ≤ n) (pos:0 < a) (m:Measurable w)
    (q:∀ v:ℝ,0 < v → 0 ≤ w v) (e:(∫ y in Ioi (0:ℝ),w y) = a)
    (i:IntegrableOn (fun v => w v*Real.exp (0.75*(n:ℝ)⁻¹*v)) (Ioi 0)) :
    Law (n:ℝ)⁻¹ (fun v => w v/a):=by
  have p:=positiveN hi
  refine ⟨inv_pos.mpr p,inv_lt_one_of_one_lt₀ (by exact_mod_cast (by omega:1 < n)),
    m.div_const a,fun v h => div_nonneg (q v h) pos.le,?_,?_⟩
  · rw [integral_div,e,div_self pos.ne']
  simp_rw [div_mul_eq_mul_div]
  exact i.div_const _
lemma wMeas (n:ℕ):Measurable (W n):=by
  have m:Measurable (fun v => rayWeight (exponent n) (t v)) :=
    tc.measurable.pow_const _
  exact (measurable_const.mul (m.sub measurable_const)).mul
    (show Continuous (slow n) by unfold slow; fun_prop).measurable
lemma initialLaw (hi:8 ≤ n):Law (n:ℝ)⁻¹ (initial n):=by
  have b:=baseCharge hi
  apply factorMean hi (constantPos hi) (wMeas n) (fun _ h => Wpos hi h) b.2
  have e:=integrableOn_exp_mul_Ioi (show (-1/8:ℝ) < 0 by norm_num) 0
  have h:Measurable (fun v => W n v * Real.exp (0.75*(n:ℝ)⁻¹*v)) :=
    (wMeas n).mul (measurable_const.mul measurable_id).exp
  refine ((b.1.const_mul 2).fun_add (e.const_mul 2)).mono' h.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
  have r:0 < v:=hv
  have m:(n:ℝ)⁻¹ ≤ 1:=(inv_lt_one_of_one_lt₀
    (by exact_mod_cast (by omega:1 < n):(1:ℝ)<n)).le
  rw [Real.norm_of_nonneg (mul_nonneg (Wpos hi r) (Real.exp_pos _).le)]
  exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (show 0.75*(n:ℝ)⁻¹*v ≤ 7*v/8 by nlinarith)) (Wpos hi r)).trans
      (Tiny.weight_global hi r)
lemma intShift (hi:8 ≤ n) :
    IntegrableOn (fun v => slow n v*Real.exp (0.75*(n:ℝ)⁻¹*v)) (Ioi 0):=by
  have p:=positiveN hi
  have d:(-0.25:ℝ)*(n:ℝ)⁻¹ < 0:=mul_neg_of_neg_of_pos (by norm_num) (by positivity)
  simp_rw [slow,← Real.exp_add,show ∀ v:ℝ,-v/n+0.75*(n:ℝ)⁻¹*v = -0.25*(n:ℝ)⁻¹*v by
    intro v;ring]
  exact integrableOn_exp_mul_Ioi d _
lemma endLaw (hi:8 ≤ n):Law (n:ℝ)⁻¹ (endw n):=by
  have p:=positiveN hi
  exact factorMean hi p (show Continuous (slow n) by unfold slow;fun_prop).measurable
    (fun _ _ => (slowPos _ _).le) (by simpa [slow] using (slowInt p 0).2) (intShift hi)
end Mean
end Tang
end
section
namespace Tang
open InnerProductSpace Tang.Path Logistic
open scoped RealInnerProductSpace
namespace Mean
variable {n:ℕ} {p:ℂ[X]} {F g:ℂ → ℂ} {h b v:ℝ} {w:ℝ → ℝ}
lemma cutIntegral (p:0 ≤ v) (f:ℝ → ℝ) :
    (∫ y in Ioi (0:ℝ),(Ioc 0 v).indicator f y) = ∫ y in (0:ℝ)..v,f y:=by
  rw [setIntegral_indicator measurableSet_Ioc,inter_eq_right.mpr Ioc_subset_Ioi_self,
    intervalIntegral.integral_of_le p]
lemma pathMass (hi:8 ≤ n) (p:0 ≤ v) :
    (∫ y in (0:ℝ)..v,slow n y) = dur n v:=by
  have hn:=positiveN hi
  rw [← intervalIntegral.integral_Ioi_sub_Ioi (slowInt hn 0).1 p,
    (slowInt hn 0).2,(slowInt hn v).2,show slow n 0 = 1 by simp [slow],dur]
  ring
lemma preWeightLaw (hi:8 ≤ n) (p:0 < v):Law (n:ℝ)⁻¹ (preWeight n v):=by
  let s:=Ioc (0:ℝ) v
  have c:Continuous (slow n):=by unfold slow;fun_prop
  have nn:∀ y:ℝ,0 < y → 0 ≤ s.indicator (slow n) y :=
    fun _ _ => indicator_nonneg (fun _ _ => (slowPos _ _).le) _
  refine factorMean hi (durPos hi p) (c.measurable.indicator measurableSet_Ioc)
    nn ((cutIntegral p.le _).trans (pathMass hi p.le)) ?_
  simp_rw [← indicator_mul_left _ _ (fun y => Real.exp (0.75*(n:ℝ)⁻¹*y))]
  exact (intShift hi).indicator measurableSet_Ioc
lemma meanPrefix (n:ℕ) {v:ℝ} (p:0 ≤ v) (f:ℝ → ℝ) :
    avg (preWeight n v) f = (∫ y in (0:ℝ)..v,slow n y * f y) / dur n v:=by
  unfold avg preWeight
  simp_rw [div_mul_eq_mul_div,← indicator_mul_left _ _ f]
  rw [integral_div,cutIntegral p]
lemma meanEnd (n:ℕ) (f:ℝ → ℝ) :
    avg (endw n) f = (∫ y in Ioi (0:ℝ),slow n y * f y) / n:=by
  unfold avg endw
  simp_rw [div_mul_eq_mul_div]
  rw [integral_div]
lemma meanInitial (n:ℕ) (f:ℝ → ℝ) :
    avg (initial n) f = (∫ y in Ioi (0:ℝ),W n y * f y) / constantC n:=by
  unfold avg initial
  simp_rw [div_mul_eq_mul_div]
  rw [integral_div]
end Mean
end Tang
end
section
namespace Tang
open InnerProductSpace Tang.Path Logistic
open scoped RealInnerProductSpace
namespace Mean
variable {n:ℕ} {p:ℂ[X]} {F g:ℂ → ℂ} {h b v:ℝ} {w:ℝ → ℝ}
lemma intSqEnd (S:Spin n p F g) :
    IntegrableOn (fun v => endw n v * x n g v ^ 2) (Ioi 0):=by
  unfold endw
  simp_rw [div_mul_eq_mul_div]
  exact S.xPath.1.div_const _
lemma intSqJ (S:Spin n p F g) :
    IntegrableOn (fun v => initial n v * x n g v ^ 2) (Ioi 0):=by
  unfold initial
  simp_rw [div_mul_eq_mul_div]
  exact S.weightedPath.1.div_const _
lemma initialSize (S:Spin n p F g) :
    baseMean n g ^ 2 ≤ 1-kappa n g / constantC n:=by
  obtain ⟨u,_,e⟩:=existsControl S
  have b:=initialLaw S.high
  have h:=b.sqBound (b.apply e).1 (intSqJ S)
  rw [meanInitial n (fun v => x n g v ^ 2),S.weightedPath.2,sub_div,div_self (constantPos S.high).ne'] at h
  exact h
lemma endSize (S:Spin n p F g) :
    (avg (endw n) (x n g))^2 ≤ 1 + lineSq (oddPart g) / n:=by
  obtain ⟨u,_,e⟩:=existsControl S
  have b:=endLaw S.high
  have h:=b.sqBound (b.apply e).1 (intSqEnd S)
  have m:lineSq (evenPart g) = n+lineSq (oddPart g):=by linarith [S.ends]
  rw [meanEnd n (fun v => x n g v ^ 2),S.xPath.2,m,add_div,div_self S.toInverse.pos.ne'] at h
  exact h
lemma initialUpper (S:Spin n p F g) :
    |baseMean n g| ≤ √(1-kappa n g / constantC n) :=
  (Real.sqrt_sq_eq_abs _).symm.trans_le (Real.sqrt_le_sqrt (initialSize S))
lemma endUpper (S:Spin n p F g) :
    avg (endw n) (x n g) ≤ √(1 + lineSq (oddPart g) / n) :=
  Real.le_sqrt_of_sq_le (endSize S)
lemma testBound {u r:Space h} {H:ℝ} (hu:‖u‖^2 ≤ H) :
    (scale * ⟪u,r⟫_ℝ)^2 ≤ H * D0 * ‖r‖^2:=by
  have e:=pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm u r) 2
  rw [sq_abs,mul_pow] at e
  rw [mul_pow,scaleSq,mul_comm H,mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (e.trans (mul_le_mul_of_nonneg_right hu (sq_nonneg _))) (by rw [← scaleSq]; positivity)
lemma initialDistance (S:Spin n p F g) :
    |(g 0).re - baseMean n g| ≤ √((kappa n g - angular n g) * D0 * ‖J n‖^2):=by
  obtain ⟨u,b,e⟩:=existsControl S
  have q:=((initialLaw S.high).apply e).2
  rw [abs_sub_comm,← Real.sqrt_sq_eq_abs]
  apply Real.sqrt_le_sqrt
  rw [baseMean,q,add_sub_cancel_left]
  exact testBound b.le
lemma normShift {u:Space h} (ha:Law h w) :
    ⟪u,blend h w⟫_ℝ = ∫ s,u s * shape w s ∂weight h:=by
  rw [MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [ha.coe] with s e
  rw [Real.inner_apply,e]
lemma innerShift {l:ℝ → ℝ} (ha:Law h w) (hb:Law h l) :
    ⟪blend h w,blend h l⟫_ℝ = ∫ s in Ioi cut,density h s * shape w s * shape l s:=by
  rw [normShift hb]
  have t:(∫ s,blend h w s * shape l s ∂weight h) =
      ∫ s,shape w s * shape l s ∂weight h:=by
    apply integral_congr_ae
    filter_upwards [ha.coe] with s e
    rw [e]
  rw [t,weightIntegral]
  simp_rw [mul_assoc]
end Mean
end Tang
end
section
namespace Tang
open InnerProductSpace Tang.Path Logistic
open scoped RealInnerProductSpace
namespace Mean
variable {n:ℕ} {p:ℂ[X]} {F g:ℂ → ℂ} {h b v:ℝ} {w:ℝ → ℝ}
variable {l:ℝ}
noncomputable def combination (n:ℕ) (v l b:ℝ) :=
  A n v - (1+l-b) • J n - b • Aend n
lemma comboNorm (n:ℕ) (v l b:ℝ) :
    ‖combination n v l b‖^2 =
      ‖A n v‖^2 + (1+l-b)^2 * ‖J n‖^2 + b^2 * ‖Aend n‖^2 -
      2*(1+l-b)*(⟪A n v,J n⟫_ℝ - b*⟪J n,Aend n⟫_ℝ) - 2*b*⟪A n v,Aend n⟫_ℝ:=by
  rw [← real_inner_self_eq_norm_sq]
  unfold combination
  simp only [inner_sub_left,inner_sub_right,real_inner_smul_left,real_inner_smul_right,
    real_inner_self_eq_norm_sq,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
  rw [real_inner_comm (J n) (A n v),real_inner_comm (Aend n) (J n),
    real_inner_comm (Aend n) (A n v)]
  ring
lemma dualIdentity {u:Space (n:ℝ)⁻¹}
    (hi:8 ≤ n) (p:0 < v) (r:Represents (n:ℝ)⁻¹ (g 0).re (x n g) u) (l b:ℝ) :
    avg (preWeight n v) (x n g) =
      (1-b)*baseMean n g - l*((g 0).re - baseMean n g) +
      b*avg (endw n) (x n g) + scale * ⟪u,combination n v l b⟫_ℝ:=by
  rw [baseMean,((preWeightLaw hi p).apply r).2,((initialLaw hi).apply r).2,((endLaw hi).apply r).2]
  unfold combination A J Aend
  simp only [inner_sub_right,real_inner_smul_right]
  ring
lemma dualMean (S:Spin n p F g) (pv:0 < v) (l b:ℝ) :
    avg (preWeight n v) (x n g) ≤
      (1-b)*baseMean n g - l*((g 0).re - baseMean n g) + b*avg (endw n) (x n g) +
      √((kappa n g - angular n g) * D0 * ‖combination n v l b‖^2):=by
  obtain ⟨u,hu,r⟩:=existsControl S
  rw [dualIdentity S.high pv r l b]
  exact add_le_add le_rfl (Real.le_sqrt_of_sq_le (testBound hu.le))
lemma absMean (S:Spin n p F g) (pv:0 < v) :
    |avg (preWeight n v) (x n g) - baseMean n g| ≤
      √((kappa n g - angular n g) * D0 * ‖A n v-J n‖^2):=by
  obtain ⟨u,hu,r⟩:=existsControl S
  have e:=dualIdentity S.high pv r 0 0
  simp only [combination,add_zero,sub_zero,one_smul,zero_smul,zero_mul,one_mul] at e
  rw [e,add_sub_cancel_left,← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (testBound hu.le)
end Mean
end Tang
end
section
namespace Tang
namespace Logistic
noncomputable def step (x:ℝ):=Real.exp (2*x)/(1+Real.exp (2*x))
noncomputable def slope (x:ℝ):=2*step x*(1-step x)
lemma stepPos (x:ℝ):0 < step x:=by unfold step;positivity
lemma stepLt (x:ℝ):step x < 1:=by
  unfold step
  rw [div_lt_one (by positivity)]
  linarith
lemma stepSub (x:ℝ):1-step x = 1/(1+Real.exp (2*x)):=by
  unfold step
  field_simp
  ring
lemma stepNeg (x:ℝ):step (-x) = 1-step x:=by
  rw [stepSub,step,mul_neg,Real.exp_neg]
  field_simp
  ring
lemma slopePos (x:ℝ):0 < slope x :=
  mul_pos (mul_pos two_pos (stepPos x)) (sub_pos.mpr (stepLt x))
lemma stepD (x:ℝ):HasDerivAt step (slope x) x:=by
  have d:=(((hasDerivAt_id' x).const_mul 2).exp)
  have h:=d.div (d.const_add 1) (by positivity)
  rw [slope,stepSub,step]
  convert h using 1
  all_goals first | rfl | (field_simp;ring)
lemma stepMono:StrictMono step :=
  strictMono_of_deriv_pos (fun x => by rw [(stepD x).deriv];exact slopePos x)
lemma stepRange:step '' univ = Ioo (0:ℝ) 1:=by
  apply Subset.antisymm
  · rintro _ ⟨x,_,rfl⟩
    exact ⟨stepPos x,stepLt x⟩
  intro t ht
  have a:=ht.1
  have q:=sub_pos.mpr ht.2
  refine ⟨Real.log (t/(1-t))/2,mem_univ _,?_⟩
  rw [step,mul_div_cancel₀ _ two_ne_zero,Real.exp_log (div_pos a q)]
  field_simp
  ring
lemma betaShape {a b:ℝ} (x:ℝ) :
    slope x * (step x ^ (a-1) * (1-step x) ^ (b-1)) =
      2 * (Real.exp (2*a*x) / (1+Real.exp (2*x))^(a+b)):=by
  calc
    _ = 2 * ((step x ^ (a-1) * step x) * ((1-step x)^(b-1) * (1-step x))):=by
      unfold slope;ring
    _ = 2 * (step x ^ a * (1-step x) ^ b):=by
      rw [Real.rpow_sub_one (stepPos x).ne',Real.rpow_sub_one (sub_pos.mpr (stepLt x)).ne',
        div_mul_cancel₀ _ (stepPos x).ne',div_mul_cancel₀ _ (sub_pos.mpr (stepLt x)).ne']
    _ = _:=by
      rw [stepSub,step,Real.div_rpow (by positivity) (by positivity),
        Real.div_rpow (by positivity) (by positivity),Real.one_rpow,
        Real.rpow_add (by positivity),Real.rpow_def_of_pos (Real.exp_pos _),Real.log_exp,
        show 2*x*a = 2*a*x by ring]
      ring
end Logistic
end Tang
end
section
namespace Tang
namespace Logistic
variable {x y a b h v:ℝ}
lemma betaValue (ha:0 < a) (hb:0 < b) :
    (∫ x:ℝ,Real.exp (2*a*x) / (1+Real.exp (2*x))^(a+b)) =
      Real.Gamma a * Real.Gamma b / (2*Real.Gamma (a+b)):=by
  have r:=Constants.beta_integral_real a b ha hb
  rw [intervalIntegral.integral_of_le zero_le_one,integral_Ioc_eq_integral_Ioo,← stepRange,
    integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ
      (f':=slope) (fun x _ => (stepD x).hasDerivWithinAt) stepMono.injective.injOn,setIntegral_univ] at r
  simp_rw [abs_of_pos (slopePos _),smul_eq_mul,betaShape] at r
  rw [integral_const_mul] at r
  rw [mul_comm (2:ℝ) (Real.Gamma (a+b)),← div_div]
  linarith
lemma betaInt (ha:0 < a) (hb:0 < b) :
    Integrable (fun x:ℝ => Real.exp (2*a*x) / (1+Real.exp (2*x))^(a+b)):=by
  apply Integrable.of_integral_ne_zero
  rw [betaValue ha hb]
  have p:=Real.Gamma_pos_of_pos ha
  have q:=Real.Gamma_pos_of_pos hb
  have r:=Real.Gamma_pos_of_pos (add_pos ha hb)
  positivity
noncomputable def nu (h:ℝ):=(π*h/2) / Real.sin (π*h/2)
lemma gammaStep (hp:0 < h) (hl:h < 2) :
    Integrable (fun x:ℝ => Real.exp (h*x) * (1-step x)) ∧
    (∫ x:ℝ,Real.exp (h*x) * (1-step x)) = nu h / h:=by
  have a:0 < h/2:=by positivity
  have b:0 < 1-h/2:=by linarith
  have u:=betaInt a b
  have e:=betaValue a b
  have sm:h/2+(1-h/2) = 1:=by ring
  rw [sm,Real.Gamma_one,Real.Gamma_mul_Gamma_one_sub] at e
  simp only [show 2*(h/2)=h by ring,sm,Real.rpow_one] at u e
  simp_rw [stepSub,mul_one_div]
  refine ⟨u,e.trans ?_⟩
  unfold nu
  rw [← mul_div_assoc]
  have q:0 < Real.sin (π*h/2):=Real.sin_pos_of_pos_of_lt_pi (by positivity) (by
    nlinarith [Real.pi_pos])
  field_simp
end Logistic
end Tang
end
section
namespace Tang
open Tang.Path Logistic
namespace Exposure
variable {x y a b h v s:ℝ}
noncomputable def offset:ℝ:=2 * Real.log 2 - 1
noncomputable def moment (h v:ℝ) :=
  ∫ s in Ioi cut,density h s * freq (t v) s
lemma edgeValue:Real.exp (-2*cut) = 4:=by
  rw [cut,neg_mul_neg,two_mul,Real.exp_add,Real.exp_log (by norm_num:(0:ℝ)<2)]
  norm_num
lemma tiltLow (s:ℝ):0 ≤ tilt s:=Real.sqrt_nonneg _
lemma tiltHigh (s:ℝ):tilt s ≤ 1 :=
  Real.sqrt_le_iff.mpr ⟨zero_le_one,by linarith [Real.exp_pos (-2*s)]⟩
lemma tiltZero (h:s ≤ cut):tilt s = 0:=by
  have e:=Real.exp_le_exp.mpr (show -2*cut ≤ -2*s by linarith)
  rw [edgeValue] at e
  exact Real.sqrt_eq_zero_of_nonpos (by linarith)
lemma tiltPos (h:cut < s):0 < tilt s:=by
  have e:=Real.exp_lt_exp.mpr (show -2*s < -2*cut by linarith)
  rw [edgeValue] at e
  exact Real.sqrt_pos.mpr (by linarith)
lemma tiltLt (s:ℝ):tilt s < 1:=by
  by_cases u:s ≤ cut
  · rw [tiltZero u];norm_num
  have q:0 < 1-Real.exp (-2*s)/4:=Real.sqrt_pos.mp (tiltPos (lt_of_not_ge u))
  rw [tilt,Real.sqrt_lt q.le zero_le_one]
  linarith [Real.exp_pos (-2*s)]
lemma tiltSq (h:cut ≤ s):tilt s ^ 2 = 1 - Real.exp (-2*s)/4:=by
  apply Real.sq_sqrt
  have e:=Real.exp_le_exp.mpr (show -2*s ≤ -2*cut by linarith)
  rw [edgeValue] at e
  linarith
lemma tiltMono:Monotone tilt:=by
  intro x y h
  apply Real.sqrt_le_sqrt
  linarith [Real.exp_le_exp.mpr (show -2*y ≤ -2*x by linarith)]
lemma tiltC:Continuous tilt:=by unfold tilt;fun_prop
lemma tiltEnd:Tendsto tilt atTop (𝓝 1):=by
  have u:=Real.tendsto_exp_atBot.comp
    (tendsto_id.const_mul_atTop_of_neg (show (-2:ℝ)<0 by norm_num))
  unfold tilt
  simpa [Function.comp_def] using ((u.div_const 4).const_sub 1).sqrt
lemma tiltD (h:cut < s):HasDerivAt tilt ((1-tilt s^2)/tilt s) s:=by
  have m:0 < 1-Real.exp (-2*s)/4:=Real.sqrt_pos.mp (tiltPos h)
  have d:=(((((hasDerivAt_id' s).const_mul (-2)).exp).div_const 4).const_sub 1).sqrt m.ne'
  rw [tiltSq h.le]
  convert d using 1
  all_goals first | rfl | (unfold tilt;ring)
end Exposure
end Tang
end
section
namespace Tang
open Tang.Path Logistic
namespace Exposure
variable {x y a b h v s:ℝ}
lemma lossBase :
    IntegrableOn (fun s => 1 - tilt s) (Ioi cut) ∧
    (∫ s in Ioi cut,1-tilt s) = 1-Real.log 2:=by
  let F (s:ℝ):=tilt s - Real.log (1+tilt s)
  have c:ContinuousWithinAt F (Ici cut) cut:=by
    apply ContinuousAt.continuousWithinAt
    exact tiltC.continuousAt.sub ((continuousAt_const.add tiltC.continuousAt).log
      (by rw [Pi.add_apply,tiltZero le_rfl];norm_num))
  have d (s:ℝ) (hs:s ∈ Ioi cut):HasDerivAt F (1-tilt s) s:=by
    have p:=tiltPos hs
    have h:=tiltD hs
    have m:=h.sub ((h.const_add 1).log (by exact (show (0:ℝ)<1+tilt s by positivity).ne'))
    convert m using 1
    (field_simp;ring)
  have e:Tendsto F atTop (𝓝 (1-Real.log 2)):=by
    have b:=tiltEnd.sub ((tiltEnd.const_add 1).log (by norm_num))
    norm_num at b
    exact b
  have i (s:ℝ) (_:s ∈ Ioi cut):0 ≤ 1-tilt s:=sub_nonneg.mpr (tiltHigh _)
  refine ⟨integrableOn_Ioi_deriv_of_nonneg c d i e,?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg c d i e]
  simp [F,tiltZero le_rfl]
noncomputable def hyp (y:ℝ):=(Real.log (1+y) - Real.log (1-y))/2
lemma hypD (a:0 ≤ y) (b:y < 1) :
    HasDerivAt hyp (1/(1-y^2)) y:=by
  have h:0 < 1+y:=by linarith
  have d:=hasDerivAt_id' y
  have f:=(((d.const_add 1).log h.ne').sub
    ((d.const_sub 1).log (sub_pos.mpr b).ne')).div_const 2
  have m:1-y^2 = (1+y)*(1-y):=by ring
  have g:=sub_pos.mpr b
  rw [m]
  convert f using 1
  all_goals first | rfl | (field_simp;ring)
noncomputable def primitive (q s:ℝ):=hyp (q*tilt s)/q - tilt s
lemma primitiveD (q:ℝ) (p:0 < q) (b:q < 1) (h:cut < s) :
    HasDerivAt (primitive q)
      (tilt s * (q^2*(1-tilt s^2)/(1-(q*tilt s)^2))) s:=by
  have n:=tiltPos h
  have g:q * tilt s < 1:=(mul_le_of_le_one_right p.le (tiltHigh _)).trans_lt b
  have r:=mul_pos p n
  have f:=((((hypD r.le g).comp s ((tiltD h).const_mul q)).div_const q).sub (tiltD h))
  have j:0 < 1 - (q*tilt s)^2:=by nlinarith
  have neq:1 - q^2 * tilt s ^2 ≠ 0:=by rw [← mul_pow]; exact j.ne'
  convert f using 1
  all_goals try rfl
  simp only [mul_pow]
  generalize hd:1-q^2*tilt s^2 = d at neq ⊢
  field_simp
  rw [← hd]
  ring
lemma primitiveEnd (q:ℝ) (p:0 < q) (b:q < 1) :
    Tendsto (primitive q) atTop (𝓝 (hyp q/q - 1)):=by
  have q1:=tiltEnd.const_mul q
  rw [mul_one] at q1
  exact (((hypD p.le b).continuousAt.tendsto.comp q1).div_const q).sub tiltEnd
lemma primitiveLow (q:ℝ):ContinuousWithinAt (primitive q) (Ici cut) cut:=by
  have a:ContinuousAt (fun s => q * tilt s) cut:=continuousAt_const.mul tiltC.continuousAt
  have d:ContinuousAt hyp (q*tilt cut):=by
    rw [tiltZero le_rfl,mul_zero]
    exact (hypD le_rfl zero_lt_one).continuousAt
  exact (((d.comp (f:=fun s => q*tilt s) a).div_const _).sub tiltC.continuousAt).continuousWithinAt
end Exposure
end Tang
end
section
namespace Tang
open Tang.Path Logistic
namespace Exposure
variable {x y a b h v s:ℝ}
noncomputable def dbl (r:ℝ):=2*r/(1+r^2)
lemma dblBounds (p:0 < x) (b:x < 1):dbl x ∈ Ioo (0:ℝ) 1:=by
  have h:=sub_pos.mpr b
  exact ⟨by unfold dbl;positivity,(div_lt_one (by positivity:0 < 1 + x^2)).mpr
    (by nlinarith [sq_pos_of_pos h])⟩
lemma kernelRatio (p:0 < x) (b:x < 1) (s:ℝ) (hs:cut < s) :
    dbl x^2 * (1-tilt s^2) / (1-(dbl x*tilt s)^2) = freq (x^2) s:=by
  have q:=dblBounds p b
  have l:=(mul_le_of_le_one_right q.1.le (tiltHigh s)).trans_lt q.2
  have d:0 < 1-(dbl x*tilt s)^2:=by nlinarith [mul_pos q.1 (tiltPos hs)]
  have e:0 < x^2 + (1-x^2)^2 * Real.exp (2*s):=by positivity
  rw [freq,div_eq_div_iff d.ne' e.ne',mul_pow,tiltSq hs.le,dbl,neg_mul,Real.exp_neg]
  field_simp
  ring
lemma hypDouble (p:0 < x) (b:x < 1):hyp (dbl x) = 2 * hyp x:=by
  have j:1+dbl x = (1+x)^2/(1+x^2):=by unfold dbl;field_simp;ring
  have k:1-dbl x = (1-x)^2/(1+x^2):=by unfold dbl;field_simp;ring
  have r:=sub_pos.mpr b
  rw [hyp,hyp,j,k,Real.log_div (by positivity) (by positivity),
    Real.log_div (by positivity) (by positivity),Real.log_pow,Real.log_pow]
  push_cast
  ring
lemma valueSquare (p:0 < x) (b:x < 1) :
    IntegrableOn (fun s => tilt s * freq (x^2) s) (Ioi cut) ∧
    (∫ s in Ioi cut,tilt s * freq (x^2) s) = (1+x^2)/x*hyp x - 1:=by
  have q:=dblBounds p b
  have d (s:ℝ) (hs:s ∈ Ioi cut) :
      HasDerivAt (primitive (dbl x)) (tilt s * freq (x^2) s) s:=by
    rw [← kernelRatio p b _ hs]
    exact primitiveD _ q.1 q.2 hs
  have i (s:ℝ) (_:s ∈ Ioi cut):0 ≤ tilt s * freq (x^2) s :=
    mul_nonneg (tiltLow s) (freqIcc ⟨sq_nonneg x,by nlinarith⟩ s).1
  have m:=primitiveEnd _ q.1 q.2
  refine ⟨integrableOn_Ioi_deriv_of_nonneg (primitiveLow _) d i m,?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg (primitiveLow _) d i m,
    show primitive (dbl x) cut = 0 by simp [primitive,tiltZero le_rfl,hyp],sub_zero,hypDouble p b]
  unfold dbl
  field_simp
lemma value (p:0 < v) :
    IntegrableOn (fun s => tilt s * freq (t v) s) (Ioi cut) ∧
    moment 0 v = (1+t v)/√(t v)*hyp (√(t v)) - 1:=by
  have q:=valueSquare (Real.sqrt_pos.mpr (tPos p))
    ((Real.sqrt_lt (tPos p).le zero_le_one).mpr (by linarith [tLt v]))
  rw [Real.sq_sqrt (tPos p).le] at q
  simpa only [moment,density,zero_mul,Real.exp_zero,one_mul] using q
end Exposure
end Tang
end
section
namespace Tang
open Tang.Path Logistic
namespace Exposure
variable {x y a b h v s:ℝ}
lemma hypLow (p:0 < x) (b:x < 1):x ≤ hyp x:=by
  let F (y:ℝ):=hyp y - y
  have d (y:ℝ) (hy:y ∈ Icc 0 x):HasDerivAt F (1/(1-y^2)-1) y :=
    (hypD hy.1 (hy.2.trans_lt b)).sub (hasDerivAt_id' y)
  have j:MonotoneOn F (Icc 0 x):=monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    (fun y h => (d y h).continuousAt.continuousWithinAt)
    (fun y h => (d y (interior_subset h)).differentiableAt.differentiableWithinAt) (by
      intro y hy
      have h:=interior_subset hy
      rw [(d y h).deriv,sub_nonneg,le_div_iff₀ (show 0 < 1-y^2 by nlinarith [h.1,h.2])]
      nlinarith)
  have e:=j (left_mem_Icc.mpr p.le) (right_mem_Icc.mpr p.le) p.le
  have z:F 0 = 0:=by simp [F,hyp]
  exact sub_nonneg.mp (z.symm.trans_le e)
lemma hypHigh (p:0 < x) (b:x < 1):hyp x ≤ x/(1-x):=by
  have q:=sub_pos.mpr b
  have e:=Real.log_le_sub_one_of_pos (div_pos (show 0<1+x by linarith) q)
  rw [Real.log_div (by positivity) q.ne'] at e
  unfold hyp
  linarith [show (1+x)/(1-x)-1=2*(x/(1-x)) by field_simp;ring]
lemma gapEstimate (p:0 < x) (b:x < 1) :
    -(1-x^2)/2 ≤ (1+x^2)/x*hyp x + Real.log (1-x^2) - 2 * Real.log 2 ∧
    (1+x^2)/x*hyp x + Real.log (1-x^2) - 2 * Real.log 2 ≤ 0:=by
  have h:=sub_pos.mpr b
  have a:0 < 1+x:=by linarith
  have e:(1+x^2)/x*hyp x + Real.log (1-x^2) - 2 * Real.log 2 =
      (1-x)^2/x * hyp x + 2*(Real.log (1+x)-Real.log 2):=by
    rw [show 1-x^2 = (1+x)*(1-x) by ring,Real.log_mul a.ne' h.ne',hyp]
    field_simp
    ring
  rw [e]
  constructor
  · have m:=mul_le_mul_of_nonneg_left (hypLow p b) (show 0 ≤ (1-x)^2/x by positivity)
    rw [div_mul_cancel₀ _ p.ne'] at m
    have q:1 ≤ 2/(1+x):=(one_le_div a).mpr (by linarith)
    have v:=Real.self_le_sinh_iff.mpr (Real.log_nonneg q)
    rw [Real.sinh_log (by positivity),inv_div,Real.log_div two_ne_zero a.ne'] at v
    have t:2/(1+x) - (1+x)/2 ≤ (1-x)^2+(1-x^2)/2:=by
      field_simp
      linarith [mul_nonneg p.le (sq_nonneg (1-x))]
    linarith
  have m:=mul_le_mul_of_nonneg_left (hypHigh p b) (show 0 ≤ (1-x)^2/x by positivity)
  rw [show (1-x)^2/x*(x/(1-x))=1-x by field_simp] at m
  have q:=Real.log_le_sub_one_of_pos (show 0<(1+x)/2 by positivity)
  rw [Real.log_div a.ne' two_ne_zero] at q
  linarith
lemma bounds (p:0 < v):v + offset - Real.exp (-v)/2 ≤ moment 0 v ∧
    moment 0 v ≤ v + offset:=by
  have b:=gapEstimate (Real.sqrt_pos.mpr (tPos p))
    ((Real.sqrt_lt (tPos p).le zero_le_one).mpr (by linarith [tLt v]))
  rw [Real.sq_sqrt (tPos p).le,show 1-t v=Real.exp (-v) by unfold t;ring,
    Real.log_exp] at b
  rw [(value p).2,offset]
  constructor <;> linarith
end Exposure
end Tang
end
section
namespace Tang
open Tang.Path Logistic
namespace Exposure
variable {x y a b h v s:ℝ}
noncomputable def D (v s:ℝ):=step (v-s)
noncomputable def edge (v c:ℝ):=Real.log (1+Real.exp (2*(v-c)))/2
lemma Dtail (v c:ℝ) :
    IntegrableOn (D v) (Ioi c) ∧ (∫ s in Ioi c,D v s) = edge v c:=by
  have d (s:ℝ) (_:s ∈ Ici c):HasDerivAt (fun s => -edge v s) (D v s) s:=by
    have u:=(((hasDerivAt_id' s).const_sub v).const_mul 2).exp
    have w:=(((u.const_add 1).log (by positivity)).div_const 2).neg
    convert w using 1
    all_goals first | rfl | (unfold D step; ring)
  have neg:Tendsto (fun s:ℝ => 2*(v-s)) atTop atBot:=by
    refine tendsto_atBot.mpr fun a => ?_
    filter_upwards [eventually_ge_atTop (v-a/2)] with s hs
    linarith
  have j:=Real.tendsto_exp_atBot.comp neg
  have z:Tendsto (fun s => -edge v s) atTop (𝓝 0):=by
    simpa [edge,Function.comp_def] using
      ((((j.const_add 1).log (by norm_num)).div_const 2).neg)
  have l (s:ℝ) (_:s ∈ Ioi c):0 ≤ D v s:=(stepPos _).le
  refine ⟨integrableOn_Ioi_deriv_of_nonneg' d l z,?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' d l z,zero_sub,neg_neg]
lemma Dhead (v c:ℝ) :
    IntegrableOn (fun s => 1-D v s) (Iic c) ∧
      (∫ s in Iic c,1-D v s) = edge (-v) (-c):=by
  have j:=integral_comp_neg_Ioi (-c) (fun s => 1-D v s)
  have u (s:ℝ):1-D v (-s) = D (-v) s:=by
    rw [D,D,show -v-s=-(v- -s) by ring,stepNeg]
  simp_rw [neg_neg,u] at j
  rw [← j,(Dtail _ _).2]
  refine ⟨?_,rfl⟩
  apply Integrable.of_integral_ne_zero
  rw [← j,(Dtail _ _).2,edge]
  exact (div_pos (Real.log_pos (lt_add_of_pos_right _ (Real.exp_pos _))) two_pos).ne'
lemma edgeShift (v c:ℝ):edge v c - edge (-v) (-c) = v - c:=by
  have m:1+Real.exp (2*(v-c)) =
      Real.exp (2*(v-c)) * (1 + Real.exp (2*(-v - -c))):=by
    rw [mul_add,mul_one,← Real.exp_add,show 2*(v-c)+2*(-v- -c)=0 by ring,Real.exp_zero,add_comm]
  rw [edge,edge,m,Real.log_mul (by positivity) (by positivity),Real.log_exp]
  ring
noncomputable def gap (v s:ℝ):=D v s - tilt s * freq (t v) s - (1-tilt s)
lemma gapFlat (p:0 < v) :
    Integrable (gap v) ∧ 0 ≤ ∫ s,gap v s:=by
  have c:=(Dhead v cut).1.neg
  have l:gap v =ᵐ[volume.restrict (Iic cut)] (fun s => -(1-D v s)):=by
    filter_upwards [ae_restrict_mem measurableSet_Iic] with s hs
    rw [gap,tiltZero hs]
    ring
  have i:IntegrableOn (gap v) (Iic cut):=c.congr l.symm
  have j:IntegrableOn (gap v) (Ioi cut) :=
    ((Dtail v cut).1.sub (value p).1).sub lossBase.1
  refine ⟨?_,?_⟩
  · simpa only [Iic_union_Ioi,integrableOn_univ] using i.union j
  rw [← intervalIntegral.integral_Iic_add_Ioi i j,integral_congr_ae l,integral_neg,(Dhead _ _).2]
  conv_rhs => rhs; arg 2; ext s; rw [gap]
  have ui:IntegrableOn (fun s => D v s - tilt s * freq (t v) s) (Ioi cut) :=
    (Dtail _ _).1.sub (value p).1
  rw [integral_sub ui lossBase.1,
      integral_sub (Dtail _ _).1 (value p).1,(Dtail _ _).2,lossBase.2]
  have b:=(bounds p).2
  simp only [moment,density,zero_mul,Real.exp_zero,one_mul,offset] at b
  have e:=edgeShift v cut
  rw [cut] at e ⊢
  rw [cut] at b
  linarith
end Exposure
end Tang
end
section
namespace Tang
open Tang.Path Logistic
namespace Exposure
variable {x y a b h v s:ℝ}
lemma weightedCross {f:ℝ → ℝ} {μ:Measure ℝ} (hf:Integrable f μ) (p:0 ≤ h)
    (hw:Integrable (fun s => Real.exp (h*s) * f s) μ)
    (i:0 ≤ ∫ s,f s ∂μ) {c:ℝ} (l:∀ s < c,f s ≤ 0) (u:∀ s > c,0 ≤ f s) :
    0 ≤ ∫ s,Real.exp (h*s) * f s ∂μ:=by
  have q:=mul_nonneg (Real.exp_pos (h*c)).le i
  rw [← integral_const_mul] at q
  refine q.trans (integral_mono (hf.const_mul _) hw ?_)
  intro s
  rcases lt_trichotomy s c with h|h|h
  · exact mul_le_mul_of_nonpos_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h.le p))
      (l s h)
  · rw [h]
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h.le p))
    (u s h)
lemma Ds (v s:ℝ):D v s = 1/(1+Real.exp (2*(s-v))):=by
  rw [D,← neg_sub s v,stepNeg,stepSub]
lemma Delta (p:0 < v) (s:ℝ) :
    D v s - freq (t v) s = (1 - freq (t v) s)*Real.exp (-v)*D v s:=by
  rw [freqLog,Ds]
  have j:=tPos p
  have a:0 < t v+Real.exp (2*(s-v)):=by positivity
  field_simp
  rw [t]
  ring
lemma gapFact (p:0 < v) (s:ℝ) :
    gap v s = (1-freq (t v) s)*(Real.exp (-v)*D v s-(1-tilt s)):=by
  unfold gap
  linarith only [Delta p s]
noncomputable def test (v s:ℝ):=4*(1+tilt s)*Real.exp (-v) - Real.exp (-2*s) - Real.exp (-2*v)
lemma testEq (z:cut ≤ s) (v:ℝ) :
    test v s * D v s =
      4*(1+tilt s)*(Real.exp (-v)*D v s - (1-tilt s)):=by
  rw [test,Ds,show Real.exp (-2*v)=Real.exp (-2*s)*Real.exp (2*(s-v))
    by rw [← Real.exp_add];ring_nf]
  have h:=tiltSq z
  have q:Real.exp (-2*s)=4*(1-tilt s^2):=by linarith
  rw [q]
  field_simp
  ring
lemma testRoot (p:0 < v):∃ c ∈ Icc cut v,test v c = 0:=by
  have h:cut ≤ v:=by
    unfold cut
    linarith [Real.log_pos (by norm_num:(1:ℝ)<2)]
  have k:Continuous (test v):=by
    unfold test
    have u:=tiltC
    fun_prop
  refine intermediate_value_Icc h k.continuousOn ⟨?_,?_⟩
  · rw [test,tiltZero le_rfl,edgeValue]
    have q:Real.exp (-v) ≤ 1:=by rw [Real.exp_le_one_iff];linarith
    linarith [Real.exp_pos (-2*v)]
  have q:Real.exp (-2*v) ≤ Real.exp (-v):=Real.exp_le_exp.mpr (by linarith)
  rw [test]
  nlinarith [mul_nonneg (tiltLow v) (Real.exp_pos (-v)).le,Real.exp_pos (-v)]
lemma testMono (v:ℝ):Monotone (test v):=by
  intro x y h
  unfold test
  have l:=Real.exp_le_exp.mpr (show -2*y≤-2*x by linarith)
  linarith [mul_le_mul_of_nonneg_right (tiltMono h) (Real.exp_pos (-v)).le]
end Exposure
end Tang
end
section
namespace Tang
open Tang.Path Logistic
namespace Exposure
variable {x y a b h v s:ℝ}
noncomputable def stage (a:ℝ):=(Iic a).indicator (fun _ => (1:ℝ))
noncomputable def liftI (v s:ℝ):=tilt s * freq (t v) s
lemma liftLow (p:0 < v) (s:ℝ):0 ≤ liftI v s :=
  mul_nonneg (tiltLow _) (freqIcc (tMem p.le) s).1
lemma freqD (p:0 < v) (s:ℝ):freq (t v) s ≤ D v s:=by
  apply sub_nonneg.mp
  rw [Delta p s]
  exact mul_nonneg (mul_nonneg (sub_nonneg.mpr (freqIcc (tMem p.le) s).2)
    (Real.exp_pos _).le) (stepPos _).le
lemma liftD (p:0 < v) (s:ℝ):liftI v s ≤ D v s :=
  (mul_le_of_le_one_left (freqIcc (tMem p.le) s).1 (tiltHigh _)).trans (freqD p s)
lemma massShift (v a:ℝ) :
    Integrable (fun s => D v s-stage a s) ∧ (∫ s,D v s-stage a s) = v-a:=by
  have l:(fun s => D v s-stage a s) =ᵐ[volume.restrict (Iic a)]
      (fun s => -(1-D v s)):=by
    filter_upwards [ae_restrict_mem measurableSet_Iic] with s hs
    rw [stage,indicator_of_mem hs]
    ring
  have r:(fun s => D v s-stage a s) =ᵐ[volume.restrict (Ioi a)] D v:=by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    rw [stage,indicator_of_notMem (show s ∉ Iic a from not_le_of_gt (show a < s from hs)),sub_zero]
  have i:IntegrableOn (fun s => D v s-stage a s) (Iic a) :=
    (Dhead v a).1.neg.congr l.symm
  have j:IntegrableOn (fun s => D v s-stage a s) (Ioi a) :=
    (Dtail v a).1.congr r.symm
  refine ⟨?_,?_⟩
  · simpa only [Iic_union_Ioi,integrableOn_univ] using i.union j
  rw [← intervalIntegral.integral_Iic_add_Ioi i j,integral_congr_ae l,
    integral_congr_ae r,integral_neg,(Dhead _ _).2,(Dtail _ _).2]
  linarith [edgeShift v a]
lemma liftInt (p:0 < v):Integrable (liftI v):=by
  have l:IntegrableOn (liftI v) (Iic cut):=by
    refine (integrable_zero _ _ _).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Iic] with s hs
    simp [liftI,tiltZero hs]
  simpa only [Iic_union_Ioi,integrableOn_univ] using l.union (value p).1
lemma liftExp (h v:ℝ) :
    (∫ s,Real.exp (h*s)*liftI v s) = moment h v:=by
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s:=Ioi cut)]
  · simp only [moment,liftI,density,mul_assoc]
  intro s hs
  simp [liftI,tiltZero (le_of_not_gt hs)]
lemma Dmoment (p:0 < h) (q:h < 2) (v:ℝ) :
    Integrable (fun s => Real.exp (h*s)*D v s) ∧
    (∫ s,Real.exp (h*s)*D v s) = Real.exp (h*v) * (nu h / h):=by
  have m (s:ℝ):Real.exp (h*s) * D v s =
      Real.exp (h*v) * (Real.exp (h*(s-v)) * (1-step (s-v))):=by
    rw [D,← neg_sub s v,stepNeg,← mul_assoc,← Real.exp_add]
    ring_nf
  simp_rw [m]
  refine ⟨((gammaStep p q).1.comp_sub_right v).const_mul _,?_⟩
  rw [integral_const_mul,integral_sub_right_eq_self
    (fun s => Real.exp (h*s) * (1-step s)) v,(gammaStep p q).2]
lemma liftExpInt (p:0 < h) (q:h < 2) (b:0 < v) :
    Integrable (fun s => Real.exp (h*s)*liftI v s):=by
  have c:Continuous (liftI v):=tiltC.mul (freqCont (tMem b.le))
  refine (Dmoment p q v).1.mono' (by fun_prop) (Eventually.of_forall fun s => ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (liftLow b s))]
  exact mul_le_mul_of_nonneg_left (liftD b s) (Real.exp_pos _).le
lemma stageExp (p:0 < h) (a:ℝ) :
    Integrable (fun s => Real.exp (h*s)*stage a s) ∧
    (∫ s,Real.exp (h*s)*stage a s) = Real.exp (h*a)/h:=by
  have e:(fun s => Real.exp (h*s)*stage a s) =
      (Iic a).indicator (fun s => Real.exp (h*s)):=by
    ext s
    by_cases hs:s ∈ Iic a <;> simp [stage,hs]
  rw [e,integral_indicator measurableSet_Iic,integral_exp_mul_Iic p]
  exact ⟨(integrable_indicator_iff measurableSet_Iic).mpr (integrableOn_exp_mul_Iic p a),rfl⟩
end Exposure
end Tang
end
section
namespace Tang
open Tang.Path Logistic
namespace Exposure
variable {x y a b h v s:ℝ}
lemma firstBound (p:0 < h) (q:h < 2) (j:0 < v) :
    moment h v ≤ Real.exp (h*v)*(nu h / h) - Real.exp (h*(-offset))/h:=by
  let a:=-offset
  let f:=fun s => D v s - stage a s - liftI v s
  let F:=fun s => Real.exp (h*s) * f s
  have b:Integrable f:=(massShift v a).1.sub (liftInt j)
  have p0:0 ≤ ∫ s,f s:=by
    have z:=liftExp 0 v
    simp only [zero_mul,Real.exp_zero,one_mul] at z
    unfold f
    rw [integral_sub (massShift v a).1 (liftInt j),(massShift _ _).2,z]
    unfold a
    linarith [(bounds j).2]
  have e:F = fun s => Real.exp (h*s) * D v s - Real.exp (h*s)*stage a s -
      Real.exp (h*s)*liftI v s:=by
    ext s
    simp only [F,f,mul_sub]
  have g:Integrable (fun s => Real.exp (h*s)*D v s-Real.exp (h*s)*stage a s) :=
    (Dmoment p q v).1.sub (stageExp p a).1
  have w:Integrable F:=by rw [e]; exact g.sub (liftExpInt p q j)
  have m:0 ≤ ∫ s,F s:=by
    apply weightedCross b p.le w p0 (c:=a)
    · intro s hs
      unfold f stage
      rw [indicator_of_mem (show s ∈ Iic a from hs.le)]
      linarith [show D v s < 1 from stepLt _,liftLow j s]
    intro s hs
    unfold f stage
    rw [indicator_of_notMem (show s ∉ Iic a from not_le_of_gt hs),sub_zero]
    exact sub_nonneg.mpr (liftD j s)
  rw [e,integral_sub g (liftExpInt p q j),integral_sub (Dmoment p q v).1 (stageExp p a).1,
    liftExp,(Dmoment p q _).2,(stageExp p _).2] at m
  exact sub_nonneg.mp m
lemma first (p:0 < h) (q:h < 2) (j:0 < v) :
    moment h v ≤ Real.exp (h*v)*(nu h / h) - 1/h + offset:=by
  refine (firstBound p q j).trans ?_
  have w:=div_le_div_of_nonneg_right (Real.add_one_le_exp (h*(-offset))) p.le
  rw [add_div,mul_comm h,mul_div_cancel_right₀ _ p.ne',mul_comm (-offset)] at w
  linarith
lemma momentInt (p:0 < h) (q:h < 2) (j:0 < v) :
    Integrable (freq (t v)) (weight h):=by
  rw [weightInt]
  simpa only [density,mul_assoc,liftI] using (liftExpInt p q j).integrableOn (s:=Ioi cut)
lemma momentEq (h v:ℝ) :
    (∫ s,freq (t v) s ∂weight h) = moment h v :=
  weightIntegral _ _
end Exposure
end Tang
end
section
namespace Tang
open Tang.Path Logistic
namespace Exposure
variable {x y a b h v s:ℝ}
noncomputable def center (x:ℝ):=(Real.log x)/2 - Real.log (1-x)
noncomputable def di (x s:ℝ):=2 * freq x s * (1-freq x s)
lemma freqStep (p:0 < x) (b:x < 1) (s:ℝ) :
    freq x s = 1-step (s-center x):=by
  have u:=sub_pos.mpr b
  have z:Real.exp (2*(s-center x)) = Real.exp (2*s)*(1-x)^2/x:=by
    rw [center,show 2*(s-(Real.log x/2-Real.log (1-x)))=2*s+
        (Real.log (1-x)+Real.log (1-x))-Real.log x by ring,
      Real.exp_sub,Real.exp_add,Real.exp_add,Real.exp_log p,Real.exp_log u,sq]
  rw [stepSub,z,freq]
  field_simp
lemma freqDt (p:0 < x) (b:x < 1) (s:ℝ) :
    HasDerivAt (freq x) (-di x s) s:=by
  have m:freq x = fun s => 1-step (s-center x):=funext (freqStep p b)
  have d:=((stepD (s-center x)).comp s ((hasDerivAt_id' s).sub_const (center x))).const_sub 1
  rw [di,m]
  convert d using 1
  all_goals first | rfl | (unfold Logistic.slope;ring)
lemma freqEnd (p:0 < x) (b:x < 1):Tendsto (freq x) atTop (𝓝 0):=by
  have d:Tendsto (fun s => -(2*(s-center x))) atTop atBot:=by
    refine tendsto_atBot.mpr fun a => ?_
    filter_upwards [eventually_ge_atTop (center x-a/2)] with s hs
    linarith
  have m:=Real.tendsto_exp_atBot.comp d
  have e (s:ℝ):freq x s = Real.exp (-(2*(s-center x))) /
      (1+Real.exp (-(2*(s-center x)))):=by
    rw [freqStep p b,← stepNeg,step,mul_neg]
  simpa [Pi.div_def,funext e,Function.comp_def] using m.div (m.const_add 1) (by norm_num)
lemma diNonneg (p:0 < x) (b:x < 1) (s:ℝ):0 ≤ di x s :=
  mul_nonneg (mul_nonneg zero_le_two (freqIcc ⟨p.le,b⟩ s).1)
    (sub_nonneg.mpr (freqIcc ⟨p.le,b⟩ s).2)
end Exposure
end Tang
end
section
namespace Tang
open Tang.Path Logistic
namespace Exposure
variable {x y a b h v s:ℝ}
noncomputable def anti (x s:ℝ) :=
  (dbl x)^2 * tilt s - (1-(dbl x)^2) * primitive (dbl x) s - tilt s * freq (x^2) s
lemma sqLt (p:0 < x) (b:x < 1):x^2 < 1:=by nlinarith
lemma cancellation (p:0 < x) (b:x < 1) (h:cut < s) :
    dbl x^2*((1-tilt s^2)/tilt s) -
      (1-dbl x^2)*(tilt s * freq (x^2) s) -
      ((1-tilt s^2)/tilt s)*freq (x^2) s = 0:=by
  have u:=tiltPos h
  have t:=dblBounds p b
  have w:=(mul_le_of_le_one_right t.1.le (tiltHigh s)).trans_lt t.2
  have d:0 < 1-(dbl x*tilt s)^2:=by nlinarith [mul_pos t.1 u]
  have m:=(div_eq_iff d.ne').mp (kernelRatio p b s h)
  field_simp
  linarith
lemma antiD (p:0 < x) (b:x < 1) (h:cut < s) :
    HasDerivAt (anti x) (tilt s * di (x^2) s) s:=by
  have q:=dblBounds p b
  have d:=primitiveD (dbl x) q.1 q.2 h
  rw [kernelRatio p b _ h] at d
  have w:=(((tiltD h).const_mul (dbl x^2)).sub (d.const_mul (1-dbl x^2))).sub
    ((tiltD h).mul (freqDt (sq_pos_of_pos p) (sqLt p b) s))
  convert w using 1
  all_goals first | rfl | linarith [cancellation p b h]
lemma antiEnd (p:0 < x) (b:x < 1) :
    Tendsto (anti x) atTop (𝓝 (1-(1-dbl x^2)*hyp (dbl x)/dbl x)):=by
  have q:=dblBounds p b
  have w:=(((tiltEnd.const_mul (dbl x^2)).sub
    ((primitiveEnd _ q.1 q.2).const_mul (1-dbl x^2))).sub
      (tiltEnd.mul (freqEnd (sq_pos_of_pos p) (sqLt p b))))
  convert w using 2
  all_goals first | rfl | ring
lemma antiStart (p:0 < x) (b:x < 1) :
    ContinuousWithinAt (anti x) (Ici cut) cut:=by
  have h:=tiltC.continuousWithinAt (x:=cut) (s:=Ici cut)
  exact ((h.const_mul _).sub ((primitiveLow _).const_mul _)).sub
    (h.mul (freqCont ⟨sq_nonneg _,sqLt p b⟩).continuousWithinAt)
lemma flatDefect (p:0 < x) (b:x < 1) :
    (∫ s in Ioi cut,tilt s * di (x^2) s) = 1-(1-dbl x^2)*hyp (dbl x)/dbl x:=by
  have g (s:ℝ) (_:s ∈ Ioi cut):0 ≤ tilt s * di (x^2) s :=
    mul_nonneg (tiltLow _) (diNonneg (sq_pos_of_pos p) (sqLt p b) _)
  rw [integral_Ioi_of_hasDerivAt_of_nonneg (antiStart p b)
    (fun _ h => antiD p b h) g (antiEnd p b)]
  simp [anti,primitive,hyp,tiltZero le_rfl]
lemma hypB (p:0 < x) (b:x < 1):hyp x ≤ x/(1-x^2):=by
  have z:=sub_pos.mpr b
  have y:0 < 1+x:=by linarith
  have u:=Real.self_le_sinh_iff.mpr
    (Real.log_nonneg ((one_le_div z).mpr (show 1-x ≤ 1+x by linarith)))
  rw [Real.sinh_log (by positivity),Real.log_div y.ne' z.ne',inv_div] at u
  rw [hyp,show 1-x^2=(1+x)*(1-x) by ring]
  have r:(1+x)/(1-x)-(1-x)/(1+x)=4*(x/((1+x)*(1-x))):=by field_simp;ring
  linarith
lemma flatLower (p:0 < x) (b:x < 1) :
    x^2 ≤ (∫ s in Ioi cut,tilt s * di (x^2) s):=by
  have q:=dblBounds p b
  have e:=sub_pos.mpr (sqLt p b)
  have g:=mul_le_mul_of_nonneg_left (hypB p b)
      (sub_nonneg.mpr (sqLt q.1 q.2).le)
  rw [flatDefect p b,hypDouble p b]
  suffices (1-dbl x^2)*(2*(x/(1-x^2)))/dbl x ≤ 1-x^2 by
    have e':(1-dbl x^2)*(2*hyp x) ≤ (1-dbl x^2)*(2*(x/(1-x^2))):=by linarith
    linarith [div_le_div_of_nonneg_right e' q.1.le]
  rw [dbl]
  field_simp
  nlinarith [mul_nonneg (sq_nonneg x) e.le]
end Exposure
end Tang
end
section
namespace Tang
open Tang.Path Logistic
namespace Exposure
variable {x y a b h v s:ℝ}
lemma slopeMoment (hp:0 ≤ h) (hl:h < 2) :
    Integrable (fun s => Real.exp (h*s) * Logistic.slope s) ∧
    (∫ s,Real.exp (h*s) * Logistic.slope s) =
      Real.Gamma (1+h/2)*Real.Gamma (1-h/2):=by
  let a:=1+h/2
  let b:=1-h/2
  have r:0 < a:=by unfold a;linarith
  have t:0 < b:=by unfold b;linarith
  have m (s:ℝ):Real.exp (h*s) * Logistic.slope s =
      2*(Real.exp (2*a*s)/(1+Real.exp (2*s))^(a+b)):=by
    have u:a+b = 2:=by unfold a b;ring
    rw [u,Real.rpow_two,Logistic.slope,stepSub,step,
      show 2*a*s=h*s+2*s by unfold a;ring,Real.exp_add]
    field_simp
  simp_rw [m]
  refine ⟨(betaInt r t).const_mul _,?_⟩
  rw [integral_const_mul,betaValue r t,show a+b=2 by unfold a b;ring,
    show Real.Gamma 2 = 1 by norm_num [Real.Gamma_two]]
  unfold a b
  ring
lemma diMoment (p:0 < x) (b:x < 1) (hp:0 ≤ h) (hl:h < 2) :
    Integrable (fun s => Real.exp (h*s) * di x s) ∧
    (∫ s,Real.exp (h*s) * di x s) =
      Real.exp (h*center x)*(Real.Gamma (1+h/2)*Real.Gamma (1-h/2)):=by
  have m (s:ℝ):Real.exp (h*s) * di x s =
      Real.exp (h*center x) * (Real.exp (h*(s-center x)) * Logistic.slope (s-center x)):=by
    rw [di,freqStep p b,← mul_assoc (Real.exp (h*center x)),← Real.exp_add,
        show h*center x + h*(s-center x) = h*s by ring,Logistic.slope]
    ring
  simp_rw [m]
  refine ⟨((slopeMoment hp hl).1.comp_sub_right (center x)).const_mul _,?_⟩
  rw [integral_const_mul,integral_sub_right_eq_self
    (fun s => Real.exp (h*s) * Logistic.slope s) (center x),(slopeMoment hp hl).2]
lemma gammaSlope (hp:0 < h) :
    Real.Gamma (1+h/2)*Real.Gamma (1-h/2) = nu h:=by
  rw [add_comm 1,Real.Gamma_add_one (by positivity:h/2 ≠ 0),
      mul_assoc,Real.Gamma_mul_Gamma_one_sub,nu,← mul_div_assoc,← mul_div_assoc]
  ring_nf
lemma diMass (p:0 < x) (b:x < 1) :
    Integrable (di x) ∧ (∫ s,di x s) = 1:=by
  simpa using diMoment p b le_rfl (by norm_num:(0:ℝ)<2)
lemma nuPos (hp:0 < h) (hl:h < 2):0 < nu h:=by
  rw [← gammaSlope hp]
  exact mul_pos (Real.Gamma_pos_of_pos (by positivity)) (Real.Gamma_pos_of_pos (by linarith))
end Exposure
end Tang
end
section
namespace Tang
open Tang.Path Logistic
namespace Exposure
variable {x y a b h v s:ℝ}
lemma attain (p:0 < x) (b:x < 1):∃ c,tilt c = x:=by
  refine ⟨cut-Real.log (1-x^2)/2,?_⟩
  rw [tilt,show -2*(cut-Real.log (1-x^2)/2) = -2*cut+Real.log (1-x^2) by ring,
    Real.exp_add,edgeValue,Real.exp_log (sub_pos.mpr (sqLt p b)),
    show 1-4*(1-x^2)/4=x^2 by ring,Real.sqrt_sq p.le]
lemma Integrable_tilt {f:ℝ → ℝ} (hf:Integrable f) :
    Integrable (fun s => tilt s * f s):=by
  refine hf.mono (tiltC.aestronglyMeasurable.mul hf.aestronglyMeasurable)
    (Eventually.of_forall fun s => ?_)
  rw [norm_mul,Real.norm_of_nonneg (tiltLow _)]
  exact mul_le_of_le_one_left (norm_nonneg _) (tiltHigh _)
lemma fullTilt (f:ℝ → ℝ):(∫ s,tilt s * f s) = ∫ s in Ioi cut,tilt s * f s:=by
  symm
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro s hs
  simp [tiltZero (le_of_not_gt hs)]
lemma flatI (p:0 < x) (b:x < 1):x ≤ ∫ s,tilt s * di x s:=by
  have q:=flatLower (Real.sqrt_pos.mpr p) ((Real.sqrt_lt p.le zero_le_one).mpr
    (by linarith))
  rw [Real.sq_sqrt p.le] at q
  rw [fullTilt]
  exact q
lemma compareDiff (p:0 < x) (b:x < 1) (hp:0 < h) (hl:h < 2) :
    x * (Real.exp (h * center x) * nu h) ≤ ∫ s,di x s ∂weight h:=by
  obtain ⟨c,hc⟩:=attain p b
  let g (s:ℝ):=tilt s * di x s - x * di x s
  let G (s:ℝ):=Real.exp (h*s) * g s
  have i:=(diMass p b).1
  have j:=(diMoment p b hp.le hl).1
  have e:G = fun s => tilt s * (Real.exp (h*s) * di x s) -
      x * (Real.exp (h*s) * di x s):=by ext s;unfold G g;ring
  have m:Integrable G:=by rw [e];exact (Integrable_tilt j).sub (j.const_mul _)
  have k:0 ≤ ∫ s,g s:=by
    unfold g
    rw [integral_sub (Integrable_tilt i) (i.const_mul _),integral_const_mul,
      (diMass p b).2,mul_one]
    exact sub_nonneg.mpr (flatI p b)
  have z:0 ≤ ∫ s,G s:=by
    apply weightedCross ((Integrable_tilt i).sub (i.const_mul _)) hp.le m k (c:=c)
    · intro s hs
      exact sub_nonpos.mpr (mul_le_mul_of_nonneg_right
        ((tiltMono hs.le).trans hc.le) (diNonneg p b s))
    intro s hs
    exact sub_nonneg.mpr (mul_le_mul_of_nonneg_right
      (hc.symm.le.trans (tiltMono hs.le)) (diNonneg p b s))
  rw [e,integral_sub (Integrable_tilt j) (j.const_mul _),integral_const_mul,
    (diMoment p b hp.le hl).2,gammaSlope hp,fullTilt] at z
  rw [weightIntegral]
  simp only [density,mul_assoc,mul_left_comm (Real.exp _) (tilt _)]
  exact sub_nonneg.mp z
end Exposure
end Tang
end
section
namespace Tang
open Tang.Path Logistic
namespace Exposure
variable {x y a b h v s:ℝ}
open InnerProductSpace
open scoped RealInnerProductSpace
lemma bernoulli (p:0 < v) (q:0 < h) :
    (1 - (1+h/2)*Real.exp (-v))*Real.exp (h*v) ≤ t v * Real.exp (h*center (t v)):=by
  have m:=tPos p
  have d:1 + (1+h/2)*(-Real.exp (-v)) ≤ (1 + -Real.exp (-v)) ^ (1+h/2) :=
    one_add_mul_self_le_rpow_one_add (by unfold t at m;linarith) (by linarith)
  rw [mul_neg,← sub_eq_add_neg,← sub_eq_add_neg] at d
  change 1 - (1+h/2)*Real.exp (-v) ≤ (t v)^(1+h/2) at d
  refine (mul_le_mul_of_nonneg_right d (Real.exp_pos _).le).trans_eq ?_
  rw [center,show 1-t v=Real.exp (-v) by unfold t;ring,Real.log_exp,
    Real.rpow_def_of_pos m,← Real.exp_add]
  conv_rhs => lhs; rw [← Real.exp_log m]
  rw [← Real.exp_add]
  ring_nf
lemma diLower (p:0 < v) (hp:0 < h) (hl:h < 2) :
    nu h * (1 - (1+h/2)*Real.exp (-v))*Real.exp (h*v) ≤
      ∫ s,di (t v) s ∂weight h:=by
  have z:=(mul_le_mul_of_nonneg_left (bernoulli p hp) (nuPos hp hl).le)
  refine le_trans ?_ (compareDiff (tPos p) (tLt v) hp hl)
  linarith
lemma normFormula (p:0 < v) (hp:0 < h) (hl:h < 1) :
    ‖I h (t v)‖^2 = moment h v - (∫ s,di (t v) s ∂weight h)/2:=by
  have w:=momentInt hp (hl.trans (by norm_num)) p
  have j:=(memLp_two_iff_integrable_sq (freqCont (tMem p.le)).aestronglyMeasurable).mp
    (freqLp hl (tMem p.le))
  have m (s:ℝ):di (t v) s = 2 * (freq (t v) s - (freq (t v) s)^2):=by
    unfold di;ring
  have n:‖I h (t v)‖^2 = ∫ s,(freq (t v) s)^2 ∂weight h:=by
    rw [← real_inner_self_eq_norm_sq,Ipair hl (tMem p.le) (tMem p.le),weightIntegral]
    simp_rw [sq,mul_assoc]
  simp_rw [m]
  rw [integral_const_mul,integral_sub w j,momentEq,n]
  ring
lemma second (p:0 < v) (hp:0 < h) (hl:h < 1) :
    ‖I h (t v)‖^2 ≤ Real.exp (h*v)*(nu h / h) - 1/h + offset -
      nu h * (1 - (1+h/2)*Real.exp (-v))*Real.exp (h*v)/2:=by
  rw [normFormula p hp hl]
  have z:h < 2:=by linarith
  exact sub_le_sub (first hp z p) (div_le_div_of_nonneg_right (diLower p hp z) zero_le_two)
end Exposure
end Tang
end
section
namespace Tang
open InnerProductSpace Tang.Path Logistic
open scoped RealInnerProductSpace
namespace Mean
variable {n:ℕ} {p:ℂ[X]} {F g:ℂ → ℂ} {h b v:ℝ} {w:ℝ → ℝ}
open Exposure
lemma preInt {f:ℝ → ℝ} (n:ℕ) (_p:0 ≤ v) (hf:Continuous f) :
    IntegrableOn (fun y => preWeight n v y * f y) (Ioi 0):=by
  have i:Continuous (fun y => slow n y * f y):=by unfold slow;fun_prop
  unfold preWeight
  simp_rw [div_mul_eq_mul_div,← indicator_mul_left _ _ f]
  have b:Integrable ((Ioc (0:ℝ) v).indicator (fun y => slow n y * f y)) :=
    (integrable_indicator_iff measurableSet_Ioc).mpr (i.intervalIntegrable _ _).1
  exact b.integrableOn.div_const _
lemma preCompare {f g:ℝ → ℝ} (hi:8 ≤ n) (p:0 < v)
    (i:IntegrableOn (fun y => preWeight n v y * f y) (Ioi 0))
    (j:IntegrableOn (fun y => preWeight n v y * g y) (Ioi 0))
    (e:∀ y ∈ Ioc 0 v,f y ≤ g y) :
    avg (preWeight n v) f ≤ avg (preWeight n v) g:=by
  apply setIntegral_mono_on i j measurableSet_Ioi
  intro y hy
  by_cases hh:y ∈ Ioc 0 v
  · exact mul_le_mul_of_nonneg_left (e y hh) ((preWeightLaw hi p).nn _ hy)
  simp [preWeight,hh]
lemma preUpper {u:Space (n:ℝ)⁻¹} {f:ℝ → ℝ} (hi:8 ≤ n) (p:0 < v)
    (i:Continuous f) (e:∀ y ∈ Ioc 0 v,⟪u,I (n:ℝ)⁻¹ (t y)⟫_ℝ ≤ f y) :
    ⟪u,A n v⟫_ℝ ≤ avg (preWeight n v) f :=
  ((preWeightLaw hi p).pair u).symm.trans_le
    (preCompare hi p ((preWeightLaw hi p).intPair u) (preInt _ p.le i) e)
lemma preLower {u:Space (n:ℝ)⁻¹} {f:ℝ → ℝ} (hi:8 ≤ n) (p:0 < v)
    (i:Continuous f) (e:∀ y ∈ Ioc 0 v,f y ≤ ⟪u,I (n:ℝ)⁻¹ (t y)⟫_ℝ) :
    avg (preWeight n v) f ≤ ⟪u,A n v⟫_ℝ :=
  (preCompare hi p (preInt _ p.le i) ((preWeightLaw hi p).intPair u) e).trans_eq
    ((preWeightLaw hi p).pair u)
lemma slowCancel (n:ℕ) (v:ℝ):slow n v * Real.exp ((n:ℝ)⁻¹ * v) = 1:=by
  rw [slow,← Real.exp_add,show -v/n+(n:ℝ)⁻¹*v=0 by ring,Real.exp_zero]
lemma slowIntegral (hi:8 ≤ n) (_p:0 ≤ v) :
    (∫ y in (0:ℝ)..v,slow n y*y) = n * (dur n v - v * slow n v):=by
  let f (y:ℝ):=-(n:ℝ) * slow n y * (n + y)
  have hn:=positiveN hi
  have d (y:ℝ) (_:y ∈ uIcc (0:ℝ) v):HasDerivAt f (slow n y*y) y:=by
    have g:=((Tiny.slowD n y).const_mul (-(n:ℝ))).mul ((hasDerivAt_id' y).const_add (n:ℝ))
    convert g using 1
    (field_simp;ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt d
      ((show Continuous (fun y => slow n y*y) by unfold slow;fun_prop).intervalIntegrable _ _)]
  simp only [f,show slow n 0=1 by simp [slow],dur]
  ring
end Mean
end Tang
end
section
namespace Tang
open InnerProductSpace Tang.Path Logistic
open scoped RealInnerProductSpace
namespace Mean
variable {n:ℕ} {p:ℂ[X]} {F g:ℂ → ℂ} {h b v:ℝ} {w:ℝ → ℝ}
open Exposure
noncomputable def fast (n:ℕ) (v:ℝ):=Real.exp ((n:ℝ)⁻¹*v)
lemma preAffine {f:ℝ → ℝ} (hi:8 ≤ n) (p:0 < v) (c:Continuous f) (a b:ℝ) :
    avg (preWeight n v) (fun y => a * f y + b) =
      a * avg (preWeight n v) f + b:=by
  have m (y:ℝ):preWeight n v y * (a * f y + b) =
      a * (preWeight n v y * f y) + preWeight n v y * b:=by ring
  unfold avg
  simp_rw [m]
  rw [integral_add ((preInt n p.le c).const_mul _) ((preWeightLaw hi p).integrable.mul_const _),
    integral_const_mul,integral_mul_const,(preWeightLaw hi p).one,one_mul]
lemma fastContinuous (n:ℕ):Continuous (fast n):=by unfold fast;fun_prop
lemma slowContinuous (n:ℕ):Continuous (slow n):=by unfold slow;fun_prop
lemma fastMass (hi:8 ≤ n) (p:0 < v) {u:ℝ} (x:u ∈ Ioc (0:ℝ) v) :
    avg (preWeight n v) (fun y => fast n (min u y)) =
      (u + n - (n:ℝ)*slow n v * fast n u) / dur n v:=by
  have c:Continuous (fun y => slow n y * fast n (min u y)):=by
    unfold slow fast
    fun_prop
  have l:(∫ y in (0:ℝ)..u,slow n y * fast n (min u y)) = u:=by
    have e:EqOn (fun y => slow n y * fast n (min u y)) (fun _ => 1) (uIcc 0 u):=by
      rw [uIcc_of_le x.1.le]
      intro y hy
      simp only [min_eq_right hy.2]
      exact slowCancel n y
    rw [intervalIntegral.integral_congr e]
    simp
  have r:(∫ y in u..v,slow n y * fast n (min u y)) =
      ((n:ℝ)*slow n u - (n:ℝ)*slow n v)*fast n u:=by
    have e:EqOn (fun y => slow n y * fast n (min u y))
        (fun y => slow n y * fast n u) (uIcc u v):=by
      rw [uIcc_of_le x.2]
      intro y hy
      simp only [min_eq_left hy.1]
    have z:=positiveN hi
    rw [intervalIntegral.integral_congr e,intervalIntegral.integral_mul_const,
      ← intervalIntegral.integral_Ioi_sub_Ioi (slowInt z u).1 x.2,(slowInt z u).2,(slowInt z v).2]
  rw [meanPrefix n p.le,← intervalIntegral.integral_add_adjacent_intervals
    (c.intervalIntegrable 0 u) (c.intervalIntegrable u v),l,r,sub_mul,
    mul_assoc (n:ℝ) (slow n u),show slow n u * fast n u = 1 from slowCancel _ _]
  ring
lemma fastMean (hi:8 ≤ n) (p:0 < v) :
    avg (preWeight n v) (fun u => (u + n - (n:ℝ)*slow n v * fast n u) / dur n v) =
      2 * (n:ℝ) * (dur n v - v*slow n v) / dur n v ^ 2:=by
  have e (u:ℝ):slow n u * ((u + n - (n:ℝ)*slow n v * fast n u) / dur n v) =
      (slow n u * u + (n:ℝ)*slow n u - (n:ℝ)*slow n v) / dur n v:=by
    have j:slow n u * fast n u = 1:=slowCancel _ _
    rw [← mul_div_assoc]
    congr 1
    linear_combination -(n:ℝ) * slow n v * j
  have f:=slowContinuous n
  have m:IntervalIntegrable (fun y => slow n y * y) volume 0 v :=
    (f.mul continuous_id').intervalIntegrable 0 v
  have q:=(f.const_mul (n:ℝ)).intervalIntegrable 0 v (μ:=volume)
  rw [meanPrefix n p.le]
  simp_rw [e]
  rw [intervalIntegral.integral_div,intervalIntegral.integral_sub (m.add q)
    intervalIntegrable_const,intervalIntegral.integral_add m q,
    slowIntegral hi p.le,intervalIntegral.integral_const_mul,pathMass hi p.le,
    intervalIntegral.integral_const,smul_eq_mul]
  ring
end Mean
end Tang
end
section
namespace Tang
open InnerProductSpace Tang.Path Logistic
open scoped RealInnerProductSpace
namespace Mean
variable {n:ℕ} {p:ℂ[X]} {F g:ℂ → ℂ} {h b v:ℝ} {w:ℝ → ℝ}
open Exposure
lemma ivBound {u:ℝ} (hh:0 < h) (hl:h < 1) (p:0 < v) (q:0 < u) :
    ⟪I h (t v),I h (t u)⟫_ℝ ≤ Real.exp (h*v)*(nu h / h) - 1/h + offset:=by
  refine le_trans ?_ (first hh (hl.trans (by norm_num)) p)
  rw [Ipair hl (tMem p.le) (tMem q.le),Exposure.moment]
  apply integral_mono (integrableMoment (a:=(1-h)/2) (by ring) (by linarith)
    (tMem p.le) (tMem q.le)) ((weightInt h _).mp (momentInt hh (by linarith) p))
  intro s
  exact mul_le_of_le_one_right
    (mul_nonneg (densNN h s) (freqIcc (tMem p.le) s).1) (freqIcc (tMem q.le) s).2
lemma ivPair (hi:8 ≤ n) {u:ℝ} (p:0 < u) (q:0 < v) :
    ⟪I (n:ℝ)⁻¹ (t u),I (n:ℝ)⁻¹ (t v)⟫_ℝ ≤
      (nu (n:ℝ)⁻¹*n) * fast n (min u v) + (offset-n):=by
  have k:=endLaw hi
  have r:⟪I (n:ℝ)⁻¹ (t u),I (n:ℝ)⁻¹ (t v)⟫_ℝ ≤
      Real.exp ((n:ℝ)⁻¹*min u v)*(nu (n:ℝ)⁻¹ / (n:ℝ)⁻¹) - 1/(n:ℝ)⁻¹ + offset:=by
    rcases le_total u v with h|h
    · rw [min_eq_left h]
      exact ivBound k.low k.high p q
    rw [min_eq_right h,real_inner_comm]
    exact ivBound k.low k.high q p
  refine r.trans_eq ?_
  rw [fast,div_inv_eq_mul,div_inv_eq_mul]
  ring
lemma aPair (hi:8 ≤ n) {u:ℝ} (p:0 < v) (q:u ∈ Ioc 0 v) :
    ⟪A n v,I (n:ℝ)⁻¹ (t u)⟫_ℝ ≤
      (nu (n:ℝ)⁻¹*n)*((u+n-(n:ℝ)*slow n v * fast n u)/dur n v) + (offset-n):=by
  have c:Continuous (fun y => fast n (min u y)):=by unfold fast;fun_prop
  rw [real_inner_comm,← fastMass hi p q,← preAffine hi p c]
  exact preUpper hi p ((c.const_mul _).add_const _) (fun y hy => ivPair hi q.1 hy.1)
noncomputable def U (n:ℕ) (v:ℝ) :=
  (nu (n:ℝ)⁻¹*n) * (2 * (n:ℝ) * (dur n v - v*slow n v) / dur n v ^ 2) + (offset-n)
lemma aUpper (hi:8 ≤ n) (p:0 < v):‖A n v‖^2 ≤ U n v:=by
  have c:Continuous (fun u => (u+n-(n:ℝ)*slow n v * fast n u)/dur n v):=by
    unfold fast;fun_prop
  rw [← real_inner_self_eq_norm_sq,U,← fastMean hi p,← preAffine hi p c]
  exact preUpper hi p ((c.const_mul _).add_const _) (fun _ q => aPair hi p q)
end Mean
end Tang
end
section
namespace Tang
open InnerProductSpace Tang.Path Logistic
open scoped RealInnerProductSpace
namespace Mean
variable {n:ℕ} {p:ℂ[X]} {F g:ℂ → ℂ} {h b v:ℝ} {w:ℝ → ℝ}
open Exposure
noncomputable def V (n:ℕ) (v:ℝ) :=
  nu (n:ℝ)⁻¹ * (((n:ℝ)-1/2) * v + (1+(n:ℝ)⁻¹/2)/2 * t v) / dur n v + (offset-n)
noncomputable def diag (n:ℕ) (y:ℝ) :=
  ((n:ℝ)-1/2 + (1+(n:ℝ)⁻¹/2)/2 * Real.exp (-y))*fast n y
lemma diagC (n:ℕ):Continuous (diag n):=by unfold diag fast;fun_prop
lemma diagBound (hi:8 ≤ n) (p:0 < v) :
    ‖I (n:ℝ)⁻¹ (t v)‖^2 ≤ nu (n:ℝ)⁻¹ * diag n v + (offset-n):=by
  have k:=endLaw hi
  refine (second p k.low k.high).trans_eq ?_
  rw [div_inv_eq_mul,div_inv_eq_mul,diag,fast]
  ring
lemma diagMean (hi:8 ≤ n) (p:0 < v) :
    avg (preWeight n v) (fun y => nu (n:ℝ)⁻¹ * diag n y + (offset-n)) = V n v:=by
  rw [preAffine hi p (diagC n),meanPrefix n p.le]
  have e (y:ℝ):slow n y * diag n y =
      (n:ℝ)-1/2 + (1+(n:ℝ)⁻¹/2)/2 * Real.exp (-y):=by
    rw [diag,mul_left_comm,fast,slowCancel,mul_one]
  have c:Continuous (fun y:ℝ => Real.exp (-y)):=by fun_prop
  have q:(∫ y in (0:ℝ)..v,Real.exp (-y)) = t v:=by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => td y)
      (c.intervalIntegrable _ _)]
    simp [t]
  simp_rw [e]
  rw [intervalIntegral.integral_add intervalIntegrable_const
    ((c.const_mul ((1+(n:ℝ)⁻¹/2)/2)).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul,q,intervalIntegral.integral_const,
    smul_eq_mul,V]
  ring
lemma diagInt (hi:8 ≤ n) (p:0 < v) :
    IntegrableOn (fun y => preWeight n v y * ‖I (n:ℝ)⁻¹ (t y)‖^2) (Ioi 0):=by
  have k:=preWeightLaw hi p
  have:=finiteWeight (n:ℝ)⁻¹
  have m:=((Kmeas.pow_const (2:ℕ)).stronglyMeasurable.integral_prod_right'
    (ν:=weight (n:ℝ)⁻¹))
  have g:(fun y => preWeight n v y * ‖I (n:ℝ)⁻¹ (t y)‖^2) =ᵐ[volume.restrict (Ioi (0:ℝ))]
      (fun y => preWeight n v y * (∫ s,freq (t y) s ^ 2 ∂weight (n:ℝ)⁻¹)):=by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    congr 1
    rw [← real_inner_self_eq_norm_sq,MeasureTheory.L2.inner_def]
    apply integral_congr_ae
    filter_upwards [Icoe k.high (tMem (le_of_lt hy))] with s hs
    rw [Real.inner_apply,hs,sq]
  have a:=(k.meas.stronglyMeasurable.mul m).aestronglyMeasurable
    (μ:=volume.restrict (Ioi (0:ℝ)))
  refine (preInt n p.le (((diagC n).const_mul (nu (n:ℝ)⁻¹)).add_const (offset-n))).mono'
    (a.congr g.symm) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  rw [Real.norm_of_nonneg (mul_nonneg (k.nn _ hy) (sq_nonneg _))]
  exact mul_le_mul_of_nonneg_left (diagBound hi hy) (k.nn _ hy)
lemma traceUpper (hi:8 ≤ n) (p:0 < v) :
    avg (preWeight n v) (fun y => ‖I (n:ℝ)⁻¹ (t y)‖^2) ≤ V n v:=by
  rw [← diagMean hi p]
  exact preCompare hi p (diagInt hi p) (preInt _ p.le (((diagC n).const_mul _).add_const _))
    (fun _ h => diagBound hi h.1)
end Mean
end Tang
end
section
namespace Tang
open InnerProductSpace Tang.Path Logistic
open scoped RealInnerProductSpace
namespace Mean
variable {n:ℕ} {p:ℂ[X]} {F g:ℂ → ℂ} {h b v:ℝ} {w:ℝ → ℝ}
open Exposure
lemma shapePair (q:Law h w) (p:0 < v) :
    ⟪blend h w,I h (t v)⟫_ℝ = ∫ s,shape w s * freq (t v) s ∂weight h:=by
  rw [MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [q.coe,Icoe q.high (tMem p.le)] with s a b
  rw [Real.inner_apply,a,b]
lemma shapeInt (q:Law h w) (p:0 < v) :
    Integrable (fun s => shape w s * freq (t v) s) (weight h) :=
  q.shapeLp.integrable_mul (freqLp q.high (tMem p.le))
lemma slowReverse (n:ℕ) (y:ℝ):slow n y = Real.exp ((n:ℝ)⁻¹*(-y)):=by
  rw [slow]
  ring_nf
lemma endShape (hi:8 ≤ n) (s:ℝ) :
    shape (endw n) s ≤ nu (n:ℝ)⁻¹ * slow n s:=by
  have k:=endLaw hi
  have z:=Dmoment k.low (k.high.trans (by norm_num)) (-s)
  let f (y:ℝ):=Real.exp ((n:ℝ)⁻¹*y)*D (-s) y
  have j:IntegrableOn f (Iic 0):=z.1.integrableOn
  have v:IntegrableOn (fun y => slow n y * freq (t y) s) (Ioi 0):=by
    have m:=(k.meanInt s).const_mul (n:ℝ)
    have u:=positiveN hi
    apply m.congr
    filter_upwards with y
    unfold endw
    field_simp
  rw [shape,meanEnd,div_le_iff₀ (positiveN hi)]
  have r:IntegrableOn (fun y => f (-y)) (Ioi 0) :=
    (z.1.comp_neg).integrableOn
  refine (setIntegral_mono_on v r measurableSet_Ioi ?_).trans ?_
  · intro y hy
    unfold f
    rw [slowReverse,D,show -s- -y=y-s by ring]
    exact mul_le_mul_of_nonneg_left (freqD hy s) (Real.exp_pos _).le
  rw [integral_comp_neg_Ioi,neg_zero]
  refine (setIntegral_le_integral z.1 (Eventually.of_forall fun y =>
    mul_nonneg (Real.exp_pos _).le (stepPos _).le)).trans_eq ?_
  rw [z.2,slowReverse,div_inv_eq_mul]
  ring
lemma endPair (hi:8 ≤ n) (p:0 < v) :
    ⟪Aend n,I (n:ℝ)⁻¹ (t v)⟫_ℝ ≤ nu (n:ℝ)⁻¹*(v+offset):=by
  have k:=endLaw hi
  have a:=nuPos k.low (k.high.trans (by norm_num))
  rw [Aend,shapePair k p,weightIntegral]
  have z:=(bounds p).2
  simp only [Exposure.moment,density,zero_mul,Real.exp_zero,one_mul] at z
  have j:=mul_le_mul_of_nonneg_left z a.le
  rw [← integral_const_mul] at j
  refine le_trans (integral_mono ((weightInt _ _).mp (shapeInt k p))
    ((value p).1.const_mul _) ?_) j
  intro s
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (endShape hi s)
    (freqIcc (tMem p.le) s).1) (densNN _ _)).trans_eq ?_
  rw [density]
  linear_combination tilt s * nu (n:ℝ)⁻¹ * freq (t v) s * slowCancel n s
end Mean
end Tang
end
section
namespace Tang
open InnerProductSpace Tang.Path Logistic
open scoped RealInnerProductSpace
namespace Mean
variable {n:ℕ} {p:ℂ[X]} {F g:ℂ → ℂ} {h b v:ℝ} {w:ℝ → ℝ}
open Exposure
lemma firstEnd (hi:8 ≤ n) :
    (∫ y in Ioi (0:ℝ),endw n y * y) = n:=by
  have q:=positiveN hi
  have r:=Real.integral_rpow_mul_exp_neg_mul_Ioi (by norm_num:(0:ℝ)<2) (inv_pos.mpr q)
  rw [show (2:ℝ)-1=1 by norm_num,Real.Gamma_two,one_div,inv_inv,Real.rpow_two,mul_one] at r
  simp_rw [Real.rpow_one] at r
  have m (y:ℝ):endw n y * y = (y * Real.exp (-((n:ℝ)⁻¹ * y))) / n:=by
    rw [endw,slowReverse,mul_neg,div_mul_eq_mul_div,mul_comm]
  simp_rw [m]
  rw [integral_div,r]
  field_simp
lemma endUpperSq (hi:8 ≤ n):‖Aend n‖^2 ≤ nu (n:ℝ)⁻¹ * (n+offset):=by
  have k:=endLaw hi
  have i:IntegrableOn (fun y => endw n y * y) (Ioi 0) :=
    Integrable.of_integral_ne_zero ((firstEnd hi).trans_ne (positiveN hi).ne')
  rw [← real_inner_self_eq_norm_sq,Aend,← k.pair]
  have w:=setIntegral_mono_on (k.intPair (Aend n))
    ((i.fun_add (k.integrable.mul_const offset)).const_mul (nu (n:ℝ)⁻¹)) measurableSet_Ioi
  have b:=w (by
    intro y hy
    exact (mul_le_mul_of_nonneg_left (endPair hi hy) (k.nn _ hy)).trans_eq (by ring))
  rw [integral_const_mul,integral_add i (k.integrable.mul_const offset),integral_mul_const,
    firstEnd hi,k.one,one_mul] at b
  exact b
end Mean
end Tang
end
section
namespace Tang
open Tang.Path Logistic Exposure
namespace Window
variable {a b c x s h v:ℝ}
noncomputable def axis (s:ℝ):=Real.exp (-s)/2
noncomputable def chi (s:ℝ):=axis s / tilt s * Real.arccos (axis s)
noncomputable def reach (s:ℝ):=s + chi s
lemma axisD (s:ℝ):HasDerivAt axis (-axis s) s:=by
  have d:=((hasDerivAt_id' s).neg.exp).div_const 2
  convert d using 1
  all_goals first | rfl | (unfold axis;simp only [Pi.neg_apply];ring)
lemma axisC:Continuous axis:=by unfold axis;fun_prop
lemma axisPos (s:ℝ):0 < axis s:=by unfold axis;positivity
lemma start:axis cut = 1:=by
  rw [axis,cut,neg_neg,Real.exp_log (by norm_num:(0:ℝ)<2)]
  norm_num
lemma axisLt (p:cut < s):axis s < 1:=by
  rw [← start,axis,axis]
  exact div_lt_div_of_pos_right (Real.exp_lt_exp.mpr (neg_lt_neg p)) two_pos
lemma axisEnd:Tendsto axis atTop (𝓝 0):=by
  unfold axis
  simpa [Function.comp_def] using
    (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).div_const 2
lemma axisId (s:ℝ):axis s ^ 2 = Real.exp (-2*s)/4:=by
  rw [axis,div_pow,sq,← Real.exp_add]
  ring_nf
lemma circle (p:cut ≤ s):axis s ^ 2 + tilt s ^ 2 = 1:=by
  rw [tiltSq p,axisId]
  ring
lemma tiltAxis (s:ℝ):tilt s = √(1-axis s^2):=by rw [axisId,tilt]
lemma chiNonneg (s:ℝ):0 ≤ chi s :=
  mul_nonneg (div_nonneg (axisPos _).le (tiltLow _)) (Real.arccos_nonneg _)
lemma incLoss (p:cut < s):tilt s * chi s = axis s * Real.arccos (axis s):=by
  rw [chi,← mul_assoc,mul_div_cancel₀ _ (tiltPos p).ne']
lemma massD (p:cut < s) :
    HasDerivAt (fun s => tilt s - axis s * Real.arccos (axis s)) (tilt s * chi s) s:=by
  have a:=axisPos s
  have b:=tiltPos p
  have m:=(Real.hasDerivAt_arccos (show axis s ≠ -1 by linarith)
      (axisLt p).ne).comp s (axisD s)
  have e:=(tiltD p).sub ((axisD s).mul m)
  convert e using 1
  all_goals try rfl
  rw [incLoss p,← tiltAxis,Function.comp_apply]
  field_simp
  linarith [circle p.le]
lemma chiMass :
    IntegrableOn (fun s => tilt s * chi s) (Ioi cut) ∧
    (∫ s in Ioi cut,tilt s * chi s) = 1:=by
  have c:Continuous (fun s => tilt s - axis s * Real.arccos (axis s)) :=
    tiltC.sub (axisC.mul (Real.continuous_arccos.comp axisC))
  have e:Tendsto (fun s => tilt s - axis s * Real.arccos (axis s)) atTop (𝓝 1):=by
    simpa [Pi.mul_def,Pi.sub_def,Function.comp_def] using
      tiltEnd.sub (axisEnd.mul (Real.continuous_arccos.continuousAt.tendsto.comp axisEnd))
  have j (s:ℝ) (hs:s ∈ Ioi cut):=massD hs
  have q (s:ℝ) (_:s ∈ Ioi cut):=mul_nonneg (tiltLow s) (chiNonneg s)
  refine ⟨integrableOn_Ioi_deriv_of_nonneg c.continuousWithinAt j q e,?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg c.continuousWithinAt j q e]
  simp [tiltZero le_rfl,start]
end Window
end Tang
end
section
namespace Tang
open Tang.Path Logistic Exposure
namespace Window
variable {a b c x s h v:ℝ}
noncomputable def width (a c x:ℝ):=(x-2*a^2)^2 + (2*a*c)^2
noncomputable def raw (a c x:ℝ):=Real.log (width a c x)/2 +
  a/c * Real.arctan ((x-2*a^2)/(2*a*c))
lemma widthPos (u:0 < a) (z:0 < c) (x:ℝ):0 < width a c x:=by
  unfold width
  positivity
lemma widthEq (d:a^2+c^2=1) (x:ℝ) :
    width a c x = x^2 + 4*a^2*(1-x):=by
  unfold width
  linear_combination 4*a^2*d
lemma widthD (a c x:ℝ):HasDerivAt (width a c) (2*(x-2*a^2)) x:=by
  have d:=(((hasDerivAt_id' x).sub_const (2*a^2)).pow 2).add_const ((2*a*c)^2)
  convert d using 1
  all_goals first | rfl | norm_num
lemma rawD (u:0 < a) (z:0 < c) (x:ℝ) :
    HasDerivAt (raw a c) (x/width a c x) x:=by
  have t:=widthPos u z x
  have f:=((((hasDerivAt_id' x).sub_const (2*a^2)).div_const (2*a*c)).arctan).const_mul (a/c)
  have q:=(((widthD a c x).log t.ne').div_const 2).add f
  convert q using 1
  all_goals try rfl
  field_simp
  unfold width
  ring
lemma angleSum (u:0 < a) (z:0 < c) (d:a^2+c^2=1) :
    Real.arctan ((1-2*a^2)/(2*a*c)) - Real.arctan ((0-2*a^2)/(2*a*c)) = Real.arccos a:=by
  have l:Real.arccos a = Real.arctan (c/a):=by
    rw [Real.arccos_eq_arctan u,show 1-a^2 = c^2 by linarith,Real.sqrt_sq z.le]
  have k:c/a*(-(a/c)) < 1:=by field_simp;linarith
  have e:=Real.arctan_add k
  rw [Real.arctan_neg,show (c/a+ -(a/c))/(1-c/a*(-(a/c)))=(1-2*a^2)/(2*a*c) by
    field_simp;linarith] at e
  rw [l,← e,show (0-2*a^2)/(2*a*c) = -(a/c) by field_simp;ring,Real.arctan_neg]
  ring
lemma rawEdge (p:cut < s) :
    raw (axis s) (tilt s) 1 - raw (axis s) (tilt s) 0 = reach s:=by
  have u:=axisPos s
  have z:=tiltPos p
  have w:=circle p.le
  have a:=angleSum u z w
  have e:width (axis s) (tilt s) 0 = Real.exp (-2*s):=by
    rw [widthEq w,axisId]
    ring
  have b:width (axis s) (tilt s) 1 = 1:=by rw [widthEq w];ring
  rw [raw,raw,e,b,Real.log_one,Real.log_exp,reach,chi,← a]
  ring
end Window
end Tang
end
section
namespace Tang
open Tang.Path Logistic Exposure
namespace Window
variable {a b c x s h v:ℝ}
lemma tailWidth (p:cut < s) (v:ℝ) :
    width (axis s) (tilt s) (Real.exp (-v)) =
      Real.exp (-2*s) * (t v + (1-t v)^2*Real.exp (2*s)):=by
  rw [widthEq (circle p.le),axisId,t,neg_mul,Real.exp_neg (2*s)]
  field_simp
  ring
lemma tailFrac (p:cut < s) (v:ℝ) :
    1-freq (t v) s = Real.exp (-v)^2 / width (axis s) (tilt s) (Real.exp (-v)):=by
  have q:=widthPos (axisPos s) (tiltPos p) (Real.exp (-v))
  have u:0 < t v+(1-t v)^2*Real.exp (2*s):=by
    rw [tailWidth p] at q
    exact pos_of_mul_pos_right q (Real.exp_pos _).le
  rw [freq]
  field_simp
  rw [tailWidth p,t,neg_mul,Real.exp_neg (2*s)]
  field_simp
  ring
lemma timeD (p:cut < s) (v:ℝ) :
    HasDerivAt (fun u => -raw (axis s) (tilt s) (Real.exp (-u))) (1-freq (t v) s) v:=by
  have d:HasDerivAt (fun u => Real.exp (-u)) (-Real.exp (-v)) v:=by
    convert (hasDerivAt_id' v).neg.exp using 1
    simp
  convert ((rawD (axisPos s) (tiltPos p) _).comp v d).neg using 1
  all_goals try rfl
  rw [tailFrac p]
  ring
lemma expected (p:cut < s) :
    IntegrableOn (fun v => 1-freq (t v) s) (Ioi 0) ∧
    (∫ v in Ioi (0:ℝ),1-freq (t v) s) = reach s:=by
  have q (v:ℝ) (hv:v ∈ Ioi (0:ℝ)):0 ≤ 1-freq (t v) s :=
    sub_nonneg.mpr (freqIcc (tMem (le_of_lt hv)) s).2
  have e:=((rawD (axisPos s) (tiltPos p) 0).continuousAt.tendsto.comp
    (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot)).neg
  have l:Tendsto (fun v => -raw (axis s) (tilt s) (Real.exp (-v))) atTop
      (𝓝 (-raw (axis s) (tilt s) 0)):=e
  have d (v:ℝ) (_:v ∈ Ici (0:ℝ)):=timeD p v
  refine ⟨integrableOn_Ioi_deriv_of_nonneg' d q l,?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' d q l,neg_zero,Real.exp_zero]
  linarith [rawEdge p]
lemma reachNonneg (p:cut < s):0 ≤ reach s:=by
  rw [← (expected p).2]
  exact setIntegral_nonneg measurableSet_Ioi (fun v hv =>
    sub_nonneg.mpr (freqIcc (tMem (le_of_lt hv)) s).2)
end Window
end Tang
end
section
namespace Tang
open Tang.Path Logistic Exposure
namespace Window
variable {a b c x s h v:ℝ}
open Mean
variable {n:ℕ}
lemma dec (n:ℕ):Antitone (slow n):=by
  intro x y q
  unfold slow
  exact Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (neg_le_neg q) (Nat.cast_nonneg _))
lemma slowTime (hi:8 ≤ n) (p:cut < s) :
    (∫ y in Ioi (0:ℝ),slow n y * (1-freq (t y) s)) ≤ dur n (reach s):=by
  have r:=reachNonneg p
  let f y:=slow n y - slow n (reach s)
  have c:Continuous f:=(slowContinuous n).sub continuous_const
  have i:IntegrableOn ((Ioc (0:ℝ) (reach s)).indicator f) (Ioi (0:ℝ)) :=
    ((integrable_indicator_iff measurableSet_Ioc).mpr (c.intervalIntegrable _ _).1).integrableOn
  have j:=((expected p).1.const_mul (slow n (reach s)))
  have k:IntegrableOn (fun y => slow n y * (1-freq (t y) s)) (Ioi (0:ℝ)):=by
    have w:Measurable (fun y => freq (t y) s):=Kmeas.comp (measurable_id.prodMk measurable_const)
    refine (expected p).1.mono' ((slowContinuous n).measurable.mul
      (measurable_const.sub w)).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    have a:=sub_nonneg.mpr (freqIcc (tMem (le_of_lt hy)) s).2
    rw [Real.norm_of_nonneg (mul_nonneg (slowPos _ _).le a)]
    exact mul_le_of_le_one_left a ((dec n (le_of_lt hy)).trans (by simp [slow]))
  have q:=setIntegral_mono_on k (j.fun_add i) measurableSet_Ioi
  have b:=q (by
    intro y hy
    have z:=freqIcc (tMem (le_of_lt hy)) s
    rcases le_total y (reach s) with u|u
    · rw [indicator_of_mem (show y ∈ Ioc (0:ℝ) (reach s) from ⟨hy,u⟩)]
      unfold f
      linarith [mul_le_mul_of_nonneg_right (dec n u) z.1]
    by_cases e:y = reach s
    · subst y
      simp [f,show reach s ∈ Ioc (0:ℝ) (reach s) from ⟨hy,le_rfl⟩]
    rw [indicator_of_notMem (show y ∉ Ioc (0:ℝ) (reach s) from
      fun he => e (le_antisymm he.2 u)),add_zero]
    exact mul_le_mul_of_nonneg_right (dec n u) (sub_nonneg.mpr z.2))
  rw [integral_add j i,integral_const_mul,(expected p).2,cutIntegral r] at b
  unfold f at b
  rw [intervalIntegral.integral_sub ((slowContinuous n).intervalIntegrable _ _)
    intervalIntegrable_const,pathMass hi r,intervalIntegral.integral_const,smul_eq_mul] at b
  linarith
lemma endShapeLow (hi:8 ≤ n) (p:cut < s):slow n (reach s) ≤ shape (endw n) s:=by
  have z:=positiveN hi
  have q:IntegrableOn (fun y => slow n y * freq (t y) s) (Ioi 0):=by
    apply (((endLaw hi).meanInt s).const_mul (n:ℝ)).congr
    filter_upwards with y
    unfold endw
    field_simp
  have b:=slowTime hi p
  simp_rw [mul_sub,mul_one] at b
  rw [integral_sub (slowInt z 0).1 q,(slowInt z 0).2,show slow n 0=1 by simp [slow],dur] at b
  rw [shape,meanEnd,le_div_iff₀ z]
  linarith
lemma endWeightLow (hi:8 ≤ n) (p:cut < s) :
    1 - chi s / (n:ℝ) ≤ Real.exp ((n:ℝ)⁻¹*s) * shape (endw n) s:=by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (endShapeLow hi p) (Real.exp_pos _).le)
  rw [reach,slow,← Real.exp_add,show (n:ℝ)⁻¹*s+ -(s+chi s)/n = -(chi s/n) by ring]
  linarith [Real.add_one_le_exp (-(chi s/n))]
end Window
end Tang
end
section
namespace Tang
open InnerProductSpace Tang.Path Logistic
open scoped RealInnerProductSpace
namespace Mean
variable {n:ℕ} {p:ℂ[X]} {F g:ℂ → ℂ} {h b v:ℝ} {w:ℝ → ℝ}
open Exposure Window
lemma endLower (hi:8 ≤ n) (p:0 < v) :
    v + offset - Real.exp (-v)/2 - 1/n ≤ ⟪Aend n,I (n:ℝ)⁻¹ (t v)⟫_ℝ:=by
  rw [Aend,shapePair (endLaw hi) p,weightIntegral]
  have z:=(bounds p).1
  simp only [Exposure.moment,density,zero_mul,Real.exp_zero,one_mul] at z
  have h:=setIntegral_mono_on ((value p).1.fun_sub (chiMass.1.div_const (n:ℝ)))
    ((weightInt _ _).mp (shapeInt (endLaw hi) p)) measurableSet_Ioi
  have e:=h (by
    intro s hs
    have j:=freqIcc (tMem p.le) s
    have k:=endWeightLow hi hs
    have m:=mul_le_mul_of_nonneg_left k (mul_nonneg (tiltLow s) j.1)
    have w:=mul_le_of_le_one_right
      (div_nonneg (mul_nonneg (tiltLow s) (chiNonneg s)) (Nat.cast_nonneg n)) j.2
    unfold density
    refine le_trans ?_ (m.trans_eq (by ring))
    convert sub_le_sub_left w (tilt s * freq (t v) s) using 1
    ring)
  rw [integral_sub (value p).1 (chiMass.1.div_const (n:ℝ)),integral_div,chiMass.2] at e
  exact (sub_le_sub z le_rfl).trans e
lemma preExp (hi:8 ≤ n) (p:0 < v) :
    avg (preWeight n v) (fun y => Real.exp (-y)) ≤ 1/dur n v:=by
  rw [meanPrefix n p.le]
  refine div_le_div_of_nonneg_right ?_ (durPos hi p).le
  have c:Continuous (fun y:ℝ => Real.exp (-y)):=by fun_prop
  refine (intervalIntegral.integral_mono_on p.le
    (((slowContinuous n).mul c).intervalIntegrable _ _) (c.intervalIntegrable _ _) ?_).trans ?_
  · intro y hy
    exact mul_le_of_le_one_left (Real.exp_pos _).le ((dec n hy.1).trans (by simp [slow]))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => td y)
    (c.intervalIntegrable _ _)]
  simpa [show t 0=0 by simp [t]] using (tLt v).le
noncomputable def L (n:ℕ) (v:ℝ) :=
  (n:ℝ)*(dur n v - v * slow n v) / dur n v + offset - 1/(2*dur n v) - 1/n
lemma crossFull (hi:8 ≤ n) (p:0 < v):L n v ≤ ⟪A n v,Aend n⟫_ℝ:=by
  have c:Continuous (fun y:ℝ => Real.exp (-y)):=by fun_prop
  have f:Continuous (fun y:ℝ => y+offset-Real.exp (-y)/2-1/n):=by fun_prop
  have k:=preWeightLaw hi p
  rw [real_inner_comm]
  refine le_trans ?_ (preLower hi p f (fun _ h => endLower hi h.1))
  have i:=preInt n p.le continuous_id'
  have j:=preInt n p.le c
  have w:=preExp hi p
  have u:avg (preWeight n v) (fun y => y) = n * (dur n v - v * slow n v)/dur n v:=by
    rw [meanPrefix n p.le,slowIntegral hi p.le]
  have m (y:ℝ):preWeight n v y * (y+offset-Real.exp (-y)/2-1/n) =
      preWeight n v y * y - (preWeight n v y * Real.exp (-y))/2 +
      preWeight n v y * (offset - 1/n):=by ring
  unfold avg
  simp_rw [m]
  rw [integral_add (i.fun_sub (j.div_const 2)) (k.integrable.mul_const _),
    integral_sub i (j.div_const 2),integral_div,integral_mul_const,k.one]
  unfold avg at w u
  unfold L
  rw [show 1/(2*dur n v) = (1/dur n v)/2 by ring]
  linarith
end Mean
end Tang
end
section
namespace Tang
open Tang.Path Logistic Exposure Window
namespace Profile
variable {x y a b c r u s v:ℝ}
noncomputable def tau (x:ℝ):=(1-x^2)/(1+x^2)
noncomputable def profile (a r:ℝ) :=
  4*a^2*r^2 / ((1-r^2)^2+4*a^2*r^2) / (1+r)
noncomputable def base (a:ℝ):=∫ r in (0:ℝ)..1,profile a r
noncomputable def q (a:ℝ):=base a / (Real.log 2 * a)
noncomputable def Den (c r:ℝ):=1-2*c*r+r^2
noncomputable def term (c r:ℝ):=(1+r) / Den c r
lemma tauPos (p:0 < x) (b:x < 1):0 < tau x :=
  div_pos (sub_pos.mpr (sqLt p b)) (by positivity)
lemma tauLt (p:0 < x):tau x < 1 :=
  (div_lt_one (by positivity:0 < 1+x^2)).mpr (by nlinarith)
lemma balanced (x:ℝ):(tau x)^2 + (dbl x)^2 = 1:=by
  unfold tau dbl
  field_simp
  ring
lemma axisFreq (s:ℝ) (r:ℝ) :
    profile (axis s) r = freq (r^2) s / (1+r):=by
  rw [profile,freq,axisId,neg_mul,Real.exp_neg]
  congr 1
  have m:Real.exp (2*s) ≠ 0:=(Real.exp_pos _).ne'
  rw [show 4*((Real.exp (2*s))⁻¹/4)*r^2 = r^2/Real.exp (2*s) by ring,
    show (1-r^2)^2+r^2/Real.exp (2*s)=(r^2+(1-r^2)^2*Real.exp (2*s))/Real.exp (2*s)
      by field_simp;ring]
  exact div_div_div_cancel_right₀ m _ _
lemma denEq (d:a^2+c^2=1) (r:ℝ):Den c r = (r-c)^2+a^2:=by
  unfold Den
  linear_combination -d
lemma denPos (p:0 < a) (d:a^2+c^2=1) (r:ℝ):0 < Den c r:=by
  rw [denEq d]
  positivity
lemma profilePos (p:0 < a) (r:ℝ):0 < (1-r^2)^2+4*a^2*r^2:=by
  by_cases k:r = 0
  · subst r;norm_num
  positivity
lemma pc (p:0 < a):ContinuousOn (profile a) (Icc (0:ℝ) 1):=by
  intro y h
  have e:=(profilePos p y).ne'
  have w:1+y ≠ 0:=by linarith [h.1]
  apply ContinuousAt.continuousWithinAt
  unfold profile
  fun_prop (disch:=assumption)
lemma termC (p:0 < a) (d:a^2+c^2=1):Continuous (term c):=by
  have e (r:ℝ):=(denPos p d r).ne'
  unfold term
  have j:Continuous (Den c):=by unfold Den;fun_prop
  fun_prop (disch:=apply e)
lemma partialF (p:0 < a) (z:0 < c) (d:a^2+c^2=1) (w:0 ≤ r) :
    profile a r = 1/(1+r)+(1-c)/(2*c)*term c r-(1+c)/(2*c)*term (-c) r:=by
  have e:=denPos p d r
  have e':=denPos p (show a^2+(-c)^2=1 by linarith) r
  have m:(1-r^2)^2+4*a^2*r^2 = Den c r * Den (-c) r:=by
    unfold Den
    linear_combination 4*r^2*d
  unfold profile term
  rw [m]
  field_simp
  unfold Den
  linear_combination 8*r^2*c*d
end Profile
end Tang
end
section
namespace Tang
open Tang.Path Logistic Exposure Window
namespace Profile
variable {x y a b c r u s v:ℝ}
noncomputable def TermAnti (a c r:ℝ):=Real.log (Den c r)/2 +
  (1+c)/a * Real.arctan ((r-c)/a)
lemma termD (p:0 < a) (d:a^2+c^2=1) (r:ℝ) :
    HasDerivAt (TermAnti a c) (term c r) r:=by
  have m:=(denPos p d r).ne'
  have e:HasDerivAt (Den c) (2*(r-c)) r:=by
    rw [funext (denEq d)]
    convert (((hasDerivAt_id' r).sub_const c).pow 2).add_const (a^2) using 1
    norm_num
  have z:=((((hasDerivAt_id' r).sub_const c).div_const a).arctan).const_mul ((1+c)/a)
  convert ((e.log m).div_const 2).add z using 1
  all_goals try rfl
  rw [term]
  field_simp
  rw [denEq d]
  ring
noncomputable def angle (a c:ℝ):=Real.arctan ((1-c)/a)+Real.arctan (c/a)
lemma termInt (p:0 < a) (d:a^2+c^2=1) :
    (∫ r in (0:ℝ)..1,term c r) =
      Real.log (2*(1-c))/2 + (1+c)/a * angle a c:=by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => termD p d r)
    ((termC p d).intervalIntegrable _ _),TermAnti,TermAnti,
    show Den c 1 = 2*(1-c) by unfold Den;ring,
    show Den c 0 = 1 by unfold Den;ring,Real.log_one,zero_sub,neg_div,Real.arctan_neg,angle]
  ring
lemma unitInt:(∫ r in (0:ℝ)..1,1/(1+r)) = Real.log 2:=by
  have m (r:ℝ) (h:r ∈ uIcc (0:ℝ) 1):0 < 1+r:=by
    rw [uIcc_of_le zero_le_one] at h
    linarith [h.1]
  have d (r:ℝ) (h:r ∈ uIcc (0:ℝ) 1) :
      HasDerivAt (fun u => Real.log (1+u)) (1/(1+r)) r :=
    ((hasDerivAt_id' r).const_add 1).log (m r h).ne'
  have c:ContinuousOn (fun r => 1/(1+r)) (uIcc (0:ℝ) 1) :=
    continuousOn_const.div (continuousOn_const.add (continuousOn_id' _)) (fun r h => (m r h).ne')
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt d c.intervalIntegrable]
  norm_num
lemma termSum (p:0 < a) (z:0 < c) (d:a^2+c^2=1) :
    base a = Real.log 2 +
      (1-c)/(2*c)*(Real.log (2*(1-c))/2+(1+c)/a*angle a c) -
      (1+c)/(2*c)*(Real.log (2*(1- -c))/2+(1+ -c)/a*angle a (-c)):=by
  have k:a^2+(-c)^2=1:=by linarith
  have j:EqOn (profile a) (fun r => 1/(1+r)+(1-c)/(2*c)*term c r-
      (1+c)/(2*c)*term (-c) r) (uIcc (0:ℝ) 1):=by
    rw [uIcc_of_le zero_le_one]
    exact fun _ h => partialF p z d h.1
  have b:IntervalIntegrable (fun r => 1/(1+r)) volume (0:ℝ) 1:=by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    exact Integrable.of_integral_ne_zero (by
      rw [← intervalIntegral.integral_of_le zero_le_one,unitInt]
      exact (Real.log_pos (by norm_num:(1:ℝ)<2)).ne')
  have m:=((termC p d).const_mul ((1-c)/(2*c))).intervalIntegrable 0 1 (μ:=volume)
  have l:=((termC p k).const_mul ((1+c)/(2*c))).intervalIntegrable 0 1 (μ:=volume)
  rw [base,intervalIntegral.integral_congr j,intervalIntegral.integral_sub (b.add m) l,
    intervalIntegral.integral_add b m,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul,unitInt,termInt p d,termInt p k]
end Profile
end Tang
end
section
namespace Tang
open Tang.Path Logistic Exposure Window
namespace Profile
variable {x y a b c r u s v:ℝ}
lemma angleDiff (p:0 < a) (_z:0 < c) (d:a^2+c^2=1) :
    angle a c - angle a (-c) = Real.arctan (c/a):=by
  have m:(1+c)/a*(-((1-c)/a)) < 1:=by
    field_simp
    nlinarith
  have q:=Real.arctan_add m
  have v:((1+c)/a+ -((1-c)/a))/(1-(1+c)/a*(-((1-c)/a))) = c/a:=by
    rw [show 1-(1+c)/a*(-((1-c)/a)) = 2 by field_simp;linarith]
    ring
  rw [Real.arctan_neg,v] at q
  rw [angle,angle,sub_neg_eq_add,neg_div,Real.arctan_neg]
  linarith
lemma dblAtan (p:0 < x) (b:x < 1) :
    Real.arctan (dbl x / tau x) = 2 * Real.arctan x:=by
  have m:=Real.arctan_add (show x*x<1 by nlinarith)
  have u:=sub_pos.mpr (sqLt p b)
  rw [two_mul,m,dbl,tau]
  congr 1
  field_simp
  ring
lemma tauLog (p:0 < x) (b:x < 1) :
    Real.log (2*(1-dbl x)) = Real.log 2 + 2*Real.log (1-x)-Real.log (1+x^2) ∧
    Real.log (2*(1- -dbl x)) = Real.log 2 + 2*Real.log (1+x)-Real.log (1+x^2):=by
  have m:=sub_pos.mpr b
  have z:0 < 1+x:=by positivity
  constructor
  · rw [show 1-dbl x=(1-x)^2/(1+x^2) by unfold dbl;field_simp;ring,
      Real.log_mul (by norm_num) (by positivity),Real.log_div (by positivity) (by positivity),
      Real.log_pow]
    push_cast
    ring
  rw [show 1- -dbl x=(1+x)^2/(1+x^2) by unfold dbl;field_simp;ring,
    Real.log_mul (by norm_num) (by positivity),Real.log_div (by positivity) (by positivity),
    Real.log_pow]
  push_cast
  ring
end Profile
end Tang
end
section
namespace Tang
open Tang.Path Logistic Exposure Window
namespace Profile
variable {x y a b c r u s v:ℝ}
noncomputable def correction (x u:ℝ) :=
  -(1-x)^2/(4*x)*Real.log (1-x*u) + (1+x)^2/(4*x)*Real.log (1+x*u) -
  Real.log (1+(x*u)^2)/2 - (1-x^2)/(2*x)*Real.arctan (x*u)
noncomputable def geometric (a u:ℝ):=a*(1-u)^2 / (1-a^2*u^4)
lemma phaseCut (p:0 < x) (b:x < 1) :
    base (tau x) = Real.log 2/2 - correction x 1:=by
  have e:=angleDiff (tauPos p b) (dblBounds p b).1 (balanced x)
  rw [dblAtan p b] at e
  rw [termSum (tauPos p b) (dblBounds p b).1 (balanced x),
      (tauLog p b).1,(tauLog p b).2,
      show angle (tau x) (dbl x) = 2*Real.arctan x + angle (tau x) (-dbl x) by linarith,
      correction,mul_one,dbl,tau]
  have z:=sub_pos.mpr (sqLt p b)
  field_simp
  ring
lemma coreCond (p:0 < x) (b:x < 1) (w:u ∈ Icc (0:ℝ) 1) :
    0 < 1-x*u ∧ 0 < 1+x*u ∧ 0 < 1-(x^2)^2*u^4:=by
  have t:=(mul_le_of_le_one_right p.le w.2).trans_lt b
  have j:=mul_nonneg p.le w.1
  refine ⟨by linarith,by linarith,?_⟩
  rw [show (x^2)^2*u^4=(x*u)^4 by ring]
  exact sub_pos.mpr (pow_lt_one₀ j t (by norm_num))
lemma correctionD (p:0 < x) (b:x < 1) (w:u ∈ Icc (0:ℝ) 1) :
    HasDerivAt (correction x) (geometric (x^2) u) u:=by
  obtain ⟨i,j,k⟩:=coreCond p b w
  have d:=(hasDerivAt_id' u).const_mul x
  have q:=(((((d.const_sub 1).log i.ne').const_mul (-(1-x)^2/(4*x))).add
      (((d.const_add 1).log j.ne').const_mul ((1+x)^2/(4*x)))).sub
      ((((d.pow 2).const_add 1).log (show 1+(x*u)^2≠0 by positivity)).div_const 2)).sub
      (d.arctan.const_mul ((1-x^2)/(2*x)))
  convert q using 1
  all_goals try rfl
  rw [geometric,div_eq_iff k.ne']
  norm_num [Pi.pow_apply]
  field_simp
  ring
lemma geoInt (p:0 < x) (b:x < 1) :
    IntervalIntegrable (geometric (x^2)) volume (0:ℝ) 1:=by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le zero_le_one]
  intro u hu
  apply ContinuousAt.continuousWithinAt
  have t:=(coreCond p b hu).2.2.ne'
  unfold geometric
  fun_prop (disch:=assumption)
lemma geoEq (p:0 < x) (b:x < 1) :
    base (tau x) = Real.log 2/2 - ∫ u in (0:ℝ)..1,geometric (x^2) u:=by
  have d (u:ℝ) (w:u ∈ uIcc (0:ℝ) 1):=correctionD p b
    (show u ∈ Icc (0:ℝ) 1 by rwa [uIcc_of_le zero_le_one] at w)
  rw [phaseCut p b,intervalIntegral.integral_eq_sub_of_hasDerivAt d (geoInt p b),
      show correction x 0=0 by simp [correction],sub_zero]
end Profile
end Tang
end
section
namespace Tang
open Tang.Path Logistic Exposure Window
namespace Profile
variable {x y a b c r u s v:ℝ}
noncomputable def init (u:ℝ):=(1-u)/((1+u)*(1+u^2))
noncomputable def finalK (u:ℝ):=(1+u^4)/((1+u)^2*(1+u^2)^2)
lemma initInt:IntervalIntegrable init volume (0:ℝ) 1:=by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le zero_le_one]
  intro u h
  have m:=h.1
  apply ContinuousAt.continuousWithinAt
  unfold init
  fun_prop (disch:=positivity)
lemma finalInt:IntervalIntegrable finalK volume (0:ℝ) 1:=by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le zero_le_one]
  intro u h
  have m:=h.1
  apply ContinuousAt.continuousWithinAt
  unfold finalK
  fun_prop (disch:=positivity)
lemma initEq:(∫ u in (0:ℝ)..1,init u) = Real.log 2/2:=by
  let F (u:ℝ):=Real.log (1+u)-Real.log (1+u^2)/2
  have h (u:ℝ) (e:u ∈ uIcc (0:ℝ) 1):HasDerivAt F (init u) u:=by
    rw [uIcc_of_le zero_le_one] at e
    have m:=e.1
    have d:=hasDerivAt_id' u
    convert ((d.const_add 1).log (by positivity)).sub
      ((((d.pow 2).const_add 1).log (show 1+u^2≠0 by positivity)).div_const 2) using 1
    norm_num [Pi.pow_apply,init]
    field_simp
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h initInt]
  norm_num [F]
  ring
lemma finalEq:(∫ u in (0:ℝ)..1,finalK u) = π/8:=by
  let F (u:ℝ):=1/(1+u^2)/2+Real.arctan u/2-1/(1+u)/2
  have h (u:ℝ) (e:u ∈ uIcc (0:ℝ) 1):HasDerivAt F (finalK u) u:=by
    rw [uIcc_of_le zero_le_one] at e
    have m:=e.1
    have d:=hasDerivAt_id' u
    have i:=((((d.pow 2).const_add 1).inv (show 1+u^2≠0 by positivity)).div_const 2)
    have j:=(((d.const_add 1).inv (by positivity)).div_const 2)
    unfold F
    simp_rw [one_div]
    convert (i.add ((Real.hasDerivAt_arctan u).div_const 2)).sub j using 1
    norm_num [Pi.pow_apply,finalK]
    field_simp
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h finalInt]
  norm_num [F,Real.arctan_one]
  ring
lemma atom0:(∫ u in (0:ℝ)..1,(1-u)^2) = (1:ℝ)/3:=by
  have h (u:ℝ) (_:u ∈ uIcc (0:ℝ) 1) :
      HasDerivAt (fun z => -(1-z)^3/3) ((1-u)^2) u:=by
    convert ((((hasDerivAt_id' u).const_sub 1).pow 3).neg.div_const 3) using 1
    norm_num
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h
    ((show Continuous (fun u:ℝ => (1-u)^2) by fun_prop).intervalIntegrable _ _)]
  norm_num
lemma atom1:(∫ u in (0:ℝ)..1,u^4*(1-u)^2) = (1:ℝ)/105:=by
  have h (u:ℝ) (_:u ∈ uIcc (0:ℝ) 1) :
      HasDerivAt (fun z => z^5/5-z^6/3+z^7/7) (u^4*(1-u)^2) u:=by
    have d:=hasDerivAt_id' u
    convert (((d.pow 5).div_const 5).sub ((d.pow 6).div_const 3)).add
      ((d.pow 7).div_const 7) using 1
    (norm_num;ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h
    ((show Continuous (fun u:ℝ => u^4*(1-u)^2) by fun_prop).intervalIntegrable _ _)]
  norm_num
end Profile
end Tang
end
section
namespace Tang
open Tang.Path Logistic Exposure Window
namespace Profile
variable {x y a b c r u s v:ℝ}
noncomputable def low (a u:ℝ) :=
  init u + (a+a^2)*(init u-(1-u)^2) +
    (a^3+a^4)*(init u-(1-u)^2-u^4*(1-u)^2)
noncomputable def upp (a u:ℝ):=low a u + a^5*(finalK u - low 1 u)
lemma remEq (m:0 ≤ u):finalK u - low 1 u =
    2*u^12/((1+u)^2*(1+u^2)^2):=by
  unfold finalK low init
  field_simp
  ring
lemma remMass (p:0 < a) (b:a < 1) (w:u ∈ Icc (0:ℝ) 1) :
    (1-a)*(low a u) ≤ init u - geometric a u ∧ init u - geometric a u ≤ (1-a)*(upp a u):=by
  have m:=w.1
  have w4:=pow_le_one₀ w.1 w.2 (n:=4)
  have d:0 < 1-a^2*u^4:=sub_pos.mpr
    ((mul_le_of_le_one_right (sq_nonneg a) w4).trans_lt (sqLt p b))
  have e:init u - geometric a u - (1-a)*low a u =
      (1-a) * a^5 * (finalK u - low 1 u) * ((1+a)*(1-u^4)/(2*(1-a^2*u^4))):=by
    rw [remEq m]
    unfold low init geometric
    generalize mx:1-a^2*u^4 = D at d ⊢
    field_simp
    rw [← mx]
    ring
  have r:0 ≤ (1-a) * a^5 * (finalK u - low 1 u):=by
    rw [remEq m]
    have h:=sub_pos.mpr b
    positivity
  have z:0 ≤ (1+a)*(1-u^4)/(2*(1-a^2*u^4)) :=
    div_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr w4)) (by positivity)
  have y:(1+a)*(1-u^4)/(2*(1-a^2*u^4)) ≤ 1:=by
    rw [div_le_one (by positivity)]
    exact mul_le_mul (by linarith:1+a ≤ 2)
      (sub_le_sub_left (mul_le_of_le_one_left (by positivity) (sqLt p b).le) 1)
      (sub_nonneg.mpr w4) zero_le_two
  constructor
  · exact sub_nonneg.mp (e.symm ▸ mul_nonneg r z)
  have h:=mul_le_of_le_one_right r y
  unfold upp
  linarith
end Profile
end Tang
end
section
namespace Tang
open Tang.Path Logistic Exposure Window
namespace Profile
variable {x y a b c r u s v:ℝ}
noncomputable def bot (a:ℝ):=Real.log 2/2 + (a+a^2)*(Real.log 2/2-1/3) +
  (a^3+a^4)*(Real.log 2/2-1/3-1/105)
noncomputable def top (a:ℝ):=bot a + a^5*(π/8-bot 1)
lemma lIntegral (a:ℝ):IntervalIntegrable (low a) volume (0:ℝ) 1 ∧
    (∫ u in (0:ℝ)..1,low a u) = bot a:=by
  have i:=(show Continuous (fun u:ℝ => (1-u)^2) by fun_prop).intervalIntegrable
    (μ:=volume) 0 1
  have j:=(show Continuous (fun u:ℝ => u^4*(1-u)^2) by fun_prop).intervalIntegrable
    (μ:=volume) 0 1
  have m:=(initInt.sub i).const_mul (a+a^2)
  have k:=((initInt.sub i).sub j).const_mul (a^3+a^4)
  refine ⟨(initInt.add m).add k,?_⟩
  unfold low
  rw [intervalIntegral.integral_add (initInt.add m) k,
    intervalIntegral.integral_add initInt m,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul,intervalIntegral.integral_sub (initInt.sub i) j,
    intervalIntegral.integral_sub initInt i,initEq,atom0,atom1]
  rfl
lemma uIntegral (a:ℝ):IntervalIntegrable (upp a) volume (0:ℝ) 1 ∧
    (∫ u in (0:ℝ)..1,upp a u) = top a:=by
  have i:=lIntegral a
  have j:=lIntegral 1
  have k:=(finalInt.sub j.1).const_mul (a^5)
  refine ⟨i.1.add k,?_⟩
  unfold upp
  rw [intervalIntegral.integral_add i.1 k,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub finalInt j.1,finalEq,i.2,j.2]
  rfl
lemma bands (p:0 < x) (b:x < 1) :
    (1-x^2)*bot (x^2) ≤ base (tau x) ∧ base (tau x) ≤ (1-x^2)*top (x^2):=by
  have m:=lIntegral (x^2)
  have j:=uIntegral (x^2)
  have q:=initInt.sub (geoInt p b)
  have l:=intervalIntegral.integral_mono_on zero_le_one
    (m.1.const_mul (1-x^2)) q (fun _ w => (remMass (sq_pos_of_pos p) (sqLt p b) w).1)
  have u:=intervalIntegral.integral_mono_on zero_le_one q
    (j.1.const_mul (1-x^2)) (fun _ w => (remMass (sq_pos_of_pos p) (sqLt p b) w).2)
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_sub initInt (geoInt p b),
    initEq,← geoEq p b,m.2] at l
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_sub initInt (geoInt p b),
    initEq,← geoEq p b,j.2] at u
  exact ⟨l,u⟩
lemma qBounds (p:0 < x) (b:x < 1) :
    (1+x^2)*bot (x^2)/Real.log 2 ≤ q (tau x) ∧
    q (tau x) ≤ (1+x^2)*top (x^2)/Real.log 2:=by
  have t:=tauPos p b
  have u:=sub_pos.mpr (sqLt p b)
  have s:=Real.log_pos (by norm_num:(1:ℝ)<2)
  rw [q,div_le_div_iff₀ s (by positivity),div_le_div_iff₀ (by positivity) s,tau]
  constructor
  · field_simp
    rw [mul_comm (bot _)]
    exact (bands p b).1
  field_simp
  exact (bands p b).2
end Profile
end Tang
end
section
namespace Tang
open Tang.Path Logistic Exposure Window
namespace Profile
variable {x y a b c r u s v:ℝ}
noncomputable def Plo (a:ℝ):=1/2+0.01910*(a+a^2)+0.00536*(a^3+a^4)
noncomputable def Phi (a:ℝ):=1/2+0.01911*(a+a^2)+0.00537*(a^3+a^4)+0.01762*a^5
lemma PloNN (p:0 ≤ a):0 ≤ Plo a:=by unfold Plo;positivity
lemma PhiNN (p:0 ≤ a):0 ≤ Phi a:=by unfold Phi;positivity
lemma PloBound (p:0 ≤ a):Plo a * Real.log 2 ≤ bot a:=by
  have u:0.01910*Real.log 2 ≤ Real.log 2/2-1/3:=by linarith [Real.log_two_gt_d9]
  have v:0.00536*Real.log 2 ≤ Real.log 2/2-1/3-1/105:=by linarith [Real.log_two_gt_d9]
  rw [Plo,bot]
  linarith [mul_le_mul_of_nonneg_right u (by positivity:0≤a+a^2),
    mul_le_mul_of_nonneg_right v (by positivity:0≤a^3+a^4)]
lemma PhiBound (p:0 ≤ a):top a ≤ Phi a * Real.log 2:=by
  have u:Real.log 2/2-1/3 ≤ 0.01911*Real.log 2:=by linarith [Real.log_two_lt_d9]
  have v:Real.log 2/2-1/3-1/105 ≤ 0.00537*Real.log 2:=by linarith [Real.log_two_lt_d9]
  have w:π/8-bot 1 ≤ 0.01762*Real.log 2:=by
    rw [bot]
    linarith [Real.log_two_gt_d9,Real.pi_lt_d6]
  rw [Phi,top,bot]
  linarith [mul_le_mul_of_nonneg_right u (by positivity:0≤a+a^2),
    mul_le_mul_of_nonneg_right v (by positivity:0≤a^3+a^4),
    mul_le_mul_of_nonneg_right w (by positivity:0≤a^5)]
lemma rationalBounds (p:0 < x) (b:x < 1) :
    (1+x^2)*Plo (x^2) ≤ q (tau x) ∧ q (tau x) ≤ (1+x^2)*Phi (x^2):=by
  have i:=qBounds p b
  have m:0 < Real.log 2:=Real.log_pos (by norm_num)
  constructor
  · refine le_trans ?_ i.1
    rw [le_div_iff₀ m,mul_assoc]
    exact mul_le_mul_of_nonneg_left (PloBound (sq_nonneg _)) (by positivity)
  refine i.2.trans ?_
  rw [div_le_iff₀ m,mul_assoc]
  exact mul_le_mul_of_nonneg_left (PhiBound (sq_nonneg _)) (by positivity)
noncomputable def Glo (a:ℝ) :=
  1/4+(1-a)/4+3/16*(1-a)^2+1/8*(1-a)^3+5/64*(1-a)^4+3/64*(1-a)^5+7/256*(1-a)^6
noncomputable def Ghi (a:ℝ):=Glo a + 9/256*(1-a)^7
lemma GloNN (b:a ≤ 1):0 ≤ Glo a:=by
  have w:=sub_nonneg.mpr b
  unfold Glo
  positivity
lemma GhiNN (b:a ≤ 1):0 ≤ Ghi a:=by
  have w:=sub_nonneg.mpr b
  have h:=GloNN b
  unfold Ghi
  positivity
lemma Gbounds (p:0 ≤ a) (b:a ≤ 1) :
    Glo a * (1+a)^2 ≤ 1 ∧ 1 ≤ Ghi a * (1+a)^2:=by
  have w:=sub_nonneg.mpr b
  constructor
  · rw [Glo]
    have e:0 ≤ (1-a)^7*(9+7*a):=by positivity
    linear_combination e/256
  rw [Ghi,Glo]
  have e:0 ≤ (1-a)^7 * a * (11+9*a):=by positivity
  linear_combination e/256
end Profile
end Tang
end
section
namespace Tang
open Tang.Path Logistic Exposure Window
namespace Profile
variable {x y a b c r u s v:ℝ}
noncomputable def logR (x:ℝ):=Real.log (1+x^2) - Real.log (1+x) - Real.log (1-x)
noncomputable def ell (k:ℕ):=∫ x in (0:ℝ)..1,x^(2*k)*logR x
lemma logREq (p:0 ≤ x) (b:x < 1) :
    logR x = -Real.log (tau x):=by
  have u:=sub_pos.mpr b
  have t:0 < 1+x:=by positivity
  rw [tau,show 1-x^2=(1+x)*(1-x) by ring,Real.log_div (by positivity) (by positivity),
    Real.log_mul t.ne' u.ne',logR]
  ring
lemma logRPos (p:0 < x) (b:x < 1):0 ≤ logR x:=by
  rw [logREq p.le b]
  exact neg_nonneg.mpr (Real.log_nonpos (tauPos p b).le (tauLt p).le)
lemma logRD (p:0 < x) (b:x < 1) :
    HasDerivAt logR (4*x/(1-x^4)) x:=by
  have a:=hasDerivAt_id' x
  have z:=sub_pos.mpr b
  have k:0 < 1-x^4:=sub_pos.mpr (pow_lt_one₀ p.le b (by norm_num))
  have m:=((((a.pow 2).const_add 1).log (show 1+x^2≠0 by positivity)).sub
    ((a.const_add 1).log (by positivity))).sub ((a.const_sub 1).log z.ne')
  convert m using 1
  all_goals try rfl
  rw [div_eq_iff k.ne']
  norm_num [Pi.pow_apply]
  field_simp
  ring
lemma logRC :
    ContinuousOn (fun x => (x-1)*logR x) (Icc (0:ℝ) 1):=by
  have a:ContinuousOn (fun x:ℝ => Real.log (1+x^2) - Real.log (1+x)) (Icc 0 1):=by
    intro y h
    have u:=h.1
    apply ContinuousAt.continuousWithinAt
    fun_prop (disch:=positivity)
  have m:Continuous (fun x:ℝ => (1-x)*Real.log (1-x)) :=
    Real.continuous_mul_log.comp (continuous_const.sub continuous_id')
  refine (((continuousOn_id' _).sub (continuousOn_const (c:=(1:ℝ)))).mul a).add m.continuousOn |>.congr ?_
  intro y _
  simp only [logR,Pi.add_apply,Pi.sub_apply,Pi.mul_apply]
  ring
lemma logRInt:IntervalIntegrable logR volume (0:ℝ) 1:=by
  have a:ContinuousOn (fun x:ℝ => Real.log (1+x^2) - Real.log (1+x)) (uIcc 0 1):=by
    rw [uIcc_of_le zero_le_one]
    intro y h
    have u:=h.1
    apply ContinuousAt.continuousWithinAt
    fun_prop (disch:=positivity)
  refine a.intervalIntegrable.sub ?_
  have i:=(intervalIntegral.intervalIntegrable_log' (a:=(1:ℝ)) (b:=0)).comp_sub_left 1
  simpa only [sub_self,sub_zero] using i
lemma ellInt (k:ℕ) :
    IntervalIntegrable (fun x => x^(2*k)*logR x) volume (0:ℝ) 1 :=
  logRInt.continuousOn_mul (by fun_prop)
end Profile
end Tang
end
section
namespace Tang
open Tang.Path Logistic Exposure Window
namespace Profile
variable {x y a b c r u s v:ℝ}
lemma ellZero:ell 0 = π/2-Real.log 2:=by
  let f (x:ℝ):=(x-1)*logR x - 2*Real.log (1+x) + Real.log (1+x^2) + 2*Real.arctan x
  have c:ContinuousOn f (Icc (0:ℝ) 1):=by
    have l:ContinuousOn (fun x:ℝ => 2*Real.log (1+x)) (Icc 0 1):=by
      intro y h
      have u:=h.1
      apply ContinuousAt.continuousWithinAt
      fun_prop (disch:=positivity)
    have m:Continuous (fun x:ℝ => Real.log (1+x^2)):=by fun_prop (disch:=intro x;positivity)
    exact ((logRC.sub l).add m.continuousOn).add
      (Real.continuous_arctan.const_mul 2).continuousOn
  have e (y:ℝ) (hy:y ∈ Ioo (0:ℝ) 1):HasDerivAt f (logR y) y:=by
    have u:=hy.1
    have z:=sub_pos.mpr hy.2
    have j:=hasDerivAt_id' y
    have d:=((((j.sub_const 1).mul (logRD u hy.2)).sub
      (((j.const_add 1).log (by positivity)).const_mul 2)).add
      (((j.pow 2).const_add 1).log (show 1+y^2≠0 by positivity))).add
      ((Real.hasDerivAt_arctan y).const_mul 2)
    convert d using 1
    norm_num [Pi.pow_apply]
    rw [show 1-y^4=(1-y)*(1+y)*(1+y^2) by ring]
    field_simp
    ring
  have m:=intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one c e logRInt
  rw [ell]
  simp only [mul_zero,pow_zero,one_mul,m]
  norm_num [f,logR,Real.arctan_one]
  ring
lemma ellOne:3*ell 1 = 4 - π/2 - Real.log 2:=by
  let f (x:ℝ):=(x^3-x)*logR x + 4*x-4*Real.arctan x
  have c:ContinuousOn f (Icc (0:ℝ) 1):=by
    have r:Continuous (fun y:ℝ => y*(y+1)):=by fun_prop
    have t:ContinuousOn (fun x => (x^3-x)*logR x) (Icc (0:ℝ) 1):=by
      apply (r.continuousOn.mul logRC).congr
      intro y _
      simp only [Pi.mul_apply]
      ring
    exact (t.add (continuous_id'.const_mul 4).continuousOn).sub
      (Real.continuous_arctan.const_mul 4).continuousOn
  have e (y:ℝ) (hy:y ∈ Ioo (0:ℝ) 1):HasDerivAt f (3*(y^(2*1)*logR y) - logR y) y:=by
    have u:=hy.1
    have z:=sub_pos.mpr hy.2
    have j:=hasDerivAt_id' y
    have d:=((((j.pow 3).sub j).mul (logRD u hy.2)).add (j.const_mul 4)).sub
      ((Real.hasDerivAt_arctan y).const_mul 4)
    convert d using 1
    norm_num [Pi.pow_apply]
    rw [show 1-y^4=(1-y)*(1+y)*(1+y^2) by ring]
    field_simp
    ring
  have m:=intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one c e
    (((ellInt 1).const_mul 3).sub logRInt)
  rw [intervalIntegral.integral_sub ((ellInt 1).const_mul 3) logRInt,
    intervalIntegral.integral_const_mul] at m
  have s:(∫ x in (0:ℝ)..1,logR x) = π/2 - Real.log 2:=by
    simpa only [ell,mul_zero,pow_zero,one_mul] using ellZero
  rw [s] at m
  change 3*ell 1 - _ = _ at m
  norm_num [f,logR,Real.arctan_one] at m
  linarith
end Profile
end Tang
end
section
namespace Tang
open Tang.Path Logistic Exposure Window
namespace Profile
variable {x y a b c r u s v:ℝ}
lemma ellStep (k:ℕ):(2*(k:ℝ)+5)*ell (k+2) - (2*(k:ℝ)+1)*ell k = 4/(2*(k:ℝ)+3):=by
  let f (x:ℝ):=(x^((2*k+4)+1)-x^(2*k+1))*logR x
  have c:ContinuousOn f (Icc (0:ℝ) 1):=by
    have m:Continuous (fun x:ℝ => x^(2*k+1)*(1+x+x^2+x^3)):=by fun_prop
    refine (m.continuousOn.mul logRC).congr ?_
    intro y _
    simp only [f,Pi.mul_apply]
    ring
  have e (y:ℝ) (p:y ∈ Ioo (0:ℝ) 1):HasDerivAt f
      ((2*(k:ℝ)+5)*(y^(2*(k+2))*logR y) - (2*(k:ℝ)+1)*(y^(2*k)*logR y) -
        4*y^(2*k+2)) y:=by
    have a:=p.1
    have z:=sub_pos.mpr p.2
    have d:=hasDerivAt_id' y
    convert (((d.pow ((2*k+4)+1)).sub (d.pow (2*k+1))).mul (logRD a p.2)) using 1

    simp only [Pi.sub_apply,Pi.pow_apply,Nat.add_sub_cancel,Nat.cast_add,
      Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one]
    rw [show 1-y^4=(1-y)*(1+y)*(1+y^2) by ring]
    field_simp
    ring
  have b:=(ellInt (k+2)).const_mul (2*(k:ℝ)+5)
  have l:=(ellInt k).const_mul (2*(k:ℝ)+1)
  have a:=(show Continuous (fun x:ℝ => x^(2*k+2)) by fun_prop).intervalIntegrable
    (μ:=volume) 0 1
  have m:=intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one c e
    ((b.sub l).sub (a.const_mul 4))
  rw [intervalIntegral.integral_sub (b.sub l) (a.const_mul 4),
      intervalIntegral.integral_sub b l,
      intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul,integral_pow] at m
  rw [show f 1=0 by simp [f],show f 0=0 by simp [f,logR]] at m
  unfold ell
  push_cast at m
  rw [sub_zero,sub_eq_zero] at m
  rw [m]
  simp only [one_pow,zero_pow (Nat.succ_ne_zero _),sub_zero]
  ring
end Profile
end Tang
end
section
namespace Tang
open Tang.Path Logistic Exposure Window
namespace Profile
variable {x y a b c r u s v:ℝ}
def Paid (f:ℝ → ℝ) (a:ℝ):Prop :=
  IntervalIntegrable f volume (0:ℝ) 1 ∧ (∫ x in (0:ℝ)..1,f x) = a
lemma Paid.add {f g:ℝ → ℝ} (p:Paid f a) (r:Paid g b) :
    Paid (fun x => f x + g x) (a+b) :=
  ⟨p.1.add r.1,by rw [intervalIntegral.integral_add p.1 r.1,p.2,r.2]⟩
lemma Paid.term (k:ℕ) (a:ℝ):Paid (fun x => a*x^(2*k)) (a/(2*(k:ℝ)+1)):=by
  refine ⟨(show Continuous (fun x => a*x^(2*k)) by fun_prop).intervalIntegrable _ _,?_⟩
  rw [intervalIntegral.integral_const_mul,integral_pow]
  simp
  ring
lemma Paid.logTerm (k:ℕ) (a:ℝ):Paid (fun x => a*x^(2*k)*logR x) (a*ell k):=by
  simp_rw [mul_assoc]
  exact ⟨(ellInt k).const_mul a,intervalIntegral.integral_const_mul a _⟩
noncomputable def Mup (x:ℝ) :=
  8*x^2*(1-x^2)*Ghi (x^2)*(Phi (x^2))^2
noncomputable def Lup (x:ℝ):=8*x^2*Ghi (x^2)*Phi (x^2)*logR x
noncomputable def Ldown (x:ℝ):=8*x^2*Glo (x^2)*Plo (x^2)*logR x
noncomputable def atanUp (x:ℝ):=x-x^3/3+x^5/5
noncomputable def Cup (x:ℝ):=8*x*(1-x^2)*Ghi (x^2)*Phi (x^2)*atanUp x
end Profile
end Tang
end
section
namespace Tang
open Tang.Path Logistic Exposure Window
namespace Profile
variable {x y a b c r u s v:ℝ}
set_option maxHeartbeats 1800000 in
lemma paidMup:Paid Mup (15508990582064737710373/104354130020765625000000):=by
  have p:=(Paid.add (Paid.add (Paid.add (Paid.add (Paid.term 1 (2))
    (Paid.term 2 (-2304473/400000)))
    (Paid.add (Paid.term 3 (89146680993/10000000000))
    (Paid.term 4 (-663800664129/64000000000))))
    (Paid.add (Paid.add (Paid.term 5 (116211544649/12800000000))
    (Paid.term 6 (-911694094037/160000000000)))
    (Paid.add (Paid.term 7 (362141589849/160000000000))
    (Paid.add (Paid.term 8 (-83480586079/320000000000))
    (Paid.term 9 (-146845180017/320000000000))))))
    (Paid.add (Paid.add (Paid.add (Paid.term 10 (851894713/1600000000))
    (Paid.term 11 (-28928389417/80000000000)))
    (Paid.add (Paid.term 12 (51131123769/320000000000))
    (Paid.add (Paid.term 13 (-12635245957/320000000000))
    (Paid.term 14 (-41769519/32000000000)))))
    (Paid.add (Paid.add (Paid.term 15 (49316887/6400000000))
    (Paid.term 16 (-1820912933/320000000000)))
    (Paid.add (Paid.term 17 (841881733/320000000000))
    (Paid.add (Paid.term 18 (-28529423/40000000000))
    (Paid.term 19 (6985449/80000000000)))))))
  convert p using 1
  · ext x
    simp only [Mup,Phi,Ghi,Glo]
    ring
  norm_num
set_option maxHeartbeats 1800000 in
lemma paidCup:Paid Cup (224996257470123109/846114567735937500):=by
  have p:=(Paid.add (Paid.add (Paid.add (Paid.add (Paid.term 1 (4))
    (Paid.term 2 (-7805147/600000)))
    (Paid.add (Paid.term 3 (219018551/9600000))
    (Paid.term 4 (-470545529/16000000))))
    (Paid.add (Paid.add (Paid.term 5 (57974623/2000000))
    (Paid.term 6 (-1047732923/48000000)))
    (Paid.add (Paid.term 7 (195403477/16000000))
    (Paid.term 8 (-113805013/24000000)))))
    (Paid.add (Paid.add (Paid.add (Paid.term 9 (20050487/24000000))
    (Paid.term 10 (248751/500000)))
    (Paid.add (Paid.term 11 (-29937289/48000000))
    (Paid.term 12 (18720727/48000000))))
    (Paid.add (Paid.add (Paid.term 13 (-4041991/24000000))
    (Paid.term 14 (2451443/48000000)))
    (Paid.add (Paid.term 15 (-32159/3200000))
    (Paid.term 16 (7929/8000000))))))
  convert p using 1
  · ext x
    simp only [Cup,Phi,Ghi,Glo,atanUp]
    ring
  norm_num
set_option maxHeartbeats 1800000 in
lemma paidLup:Paid Lup (-1185486337729*Real.log 2/1991900625000 - 1904206678659*π/580971015625 + 16903497463490879/1464046959375000):=by
  have p:=(Paid.add (Paid.add (Paid.add (Paid.logTerm 1 (4))
    (Paid.add (Paid.logTerm 2 (-1535049/200000))
    (Paid.logTerm 3 (6686361/640000))))
    (Paid.add (Paid.logTerm 4 (-33874281/3200000))
    (Paid.add (Paid.logTerm 5 (6212809/800000))
    (Paid.logTerm 6 (-2990309/800000)))))
    (Paid.add (Paid.add (Paid.logTerm 7 (775883/800000))
    (Paid.add (Paid.logTerm 8 (156807/1600000))
    (Paid.logTerm 9 (-477957/1600000))))
    (Paid.add (Paid.add (Paid.logTerm 10 (7709/32000))
    (Paid.logTerm 11 (-395409/3200000)))
    (Paid.add (Paid.logTerm 12 (118507/3200000))
    (Paid.logTerm 13 (-7929/1600000))))))
  convert p using 1
  · ext x
    simp only [Lup,Phi,Ghi,Glo]
    ring
  have e0:=ellStep 0
  norm_num at e0
  have e1:=ellStep 1
  norm_num at e1
  have e2:=ellStep 2
  norm_num at e2
  have e3:=ellStep 3
  norm_num at e3
  have e4:=ellStep 4
  norm_num at e4
  have e5:=ellStep 5
  norm_num at e5
  have e6:=ellStep 6
  norm_num at e6
  have e7:=ellStep 7
  norm_num at e7
  have e8:=ellStep 8
  norm_num at e8
  have e9:=ellStep 9
  norm_num at e9
  have e10:=ellStep 10
  norm_num at e10
  have e11:=ellStep 11
  norm_num at e11
  linarith only [ellZero,ellOne,e0,e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,e11]
set_option maxHeartbeats 1800000 in
lemma paidLdown:Paid Ldown (-616293003146*Real.log 2/1045747828125 - 2455922826278*π/1045747828125 + 49771868293351/5779132734375):=by
  have p:=(Paid.add (Paid.add (Paid.add (Paid.logTerm 1 (247/64))
    (Paid.logTerm 2 (-2142823/320000)))
    (Paid.add (Paid.logTerm 3 (2408519/320000))
    (Paid.add (Paid.logTerm 4 (-9185099/1600000))
    (Paid.logTerm 5 (4685547/1600000)))))
    (Paid.add (Paid.add (Paid.logTerm 6 (-1514917/1600000))
    (Paid.add (Paid.logTerm 7 (331461/1600000))
    (Paid.logTerm 8 (-95001/1600000))))
    (Paid.add (Paid.logTerm 9 (41793/1600000))
    (Paid.add (Paid.logTerm 10 (-3149/400000))
    (Paid.logTerm 11 (469/400000))))))
  convert p using 1
  · ext x
    simp only [Ldown,Plo,Glo]
    ring
  have e0:=ellStep 0
  norm_num at e0
  have e1:=ellStep 1
  norm_num at e1
  have e2:=ellStep 2
  norm_num at e2
  have e3:=ellStep 3
  norm_num at e3
  have e4:=ellStep 4
  norm_num at e4
  have e5:=ellStep 5
  norm_num at e5
  have e6:=ellStep 6
  norm_num at e6
  have e7:=ellStep 7
  norm_num at e7
  have e8:=ellStep 8
  norm_num at e8
  have e9:=ellStep 9
  norm_num at e9
  linarith only [ellZero,ellOne,e0,e1,e2,e3,e4,e5,e6,e7,e8,e9]
end Profile
end Tang
end
section
namespace Tang
open Tang.Path Logistic Exposure Window
namespace Profile
variable {x y a b c r u s v:ℝ}
noncomputable def shift (x:ℝ):=logR x - Real.log 2
noncomputable def rate (x:ℝ):=4*x/(1-x^4)
noncomputable def B (s:ℝ):=base (axis s) / Real.log 2
noncomputable def atP (x:ℝ):=q (tau x) / (1+x^2)
lemma shiftD (p:x ∈ Ioo (0:ℝ) 1):HasDerivAt shift (rate x) x :=
  (logRD p.1 p.2).sub_const _
lemma ratePos (p:x ∈ Ioo (0:ℝ) 1):0 < rate x :=
  div_pos (mul_pos (by norm_num) p.1)
    (sub_pos.mpr (pow_lt_one₀ p.1.le p.2 (by norm_num)))
lemma axisShift (p:x ∈ Ioo (0:ℝ) 1):axis (shift x) = tau x:=by
  rw [axis,shift,logREq p.1.le p.2,show -(-Real.log (tau x)-Real.log 2) =
      Real.log (tau x)+Real.log 2 by ring,Real.exp_add,Real.exp_log (tauPos p.1 p.2),
      Real.exp_log (by norm_num:(0:ℝ)<2)]
  ring
lemma tiltShift (p:x ∈ Ioo (0:ℝ) 1):tilt (shift x) = dbl x:=by
  rw [tiltAxis,axisShift p,show 1-tau x^2=dbl x^2 by linarith [balanced x],
    Real.sqrt_sq (dblBounds p.1 p.2).1.le]
lemma shiftIn (p:x ∈ Ioo (0:ℝ) 1):cut < shift x:=by
  rw [shift,cut]
  have h:=Real.log_neg (tauPos p.1 p.2) (tauLt p.1)
  rw [logREq p.1.le p.2]
  linarith
lemma shiftRange:shift '' Ioo (0:ℝ) 1 = Ioi cut:=by
  apply Subset.antisymm
  · rintro _ ⟨x,p,rfl⟩
    exact shiftIn p
  intro s hs
  let a:=axis s
  have m:=axisLt hs
  have q:0 < a:=axisPos s
  have r:0 < (1-a)/(1+a):=div_pos (sub_pos.mpr m) (by positivity)
  let x:=√((1-a)/(1+a))
  have h:x ∈ Ioo (0:ℝ) 1:=by
    refine ⟨Real.sqrt_pos.mpr r,(Real.sqrt_lt r.le zero_le_one).mpr ?_⟩
    rw [one_pow,div_lt_one (by positivity)]
    linarith
  refine ⟨x,h,?_⟩
  have z:tau x = a:=by
    rw [tau,div_eq_iff (by positivity)]
    unfold x
    rw [Real.sq_sqrt r.le]
    field_simp
    ring
  rw [shift,logREq h.1.le h.2,z]
  unfold a axis
  rw [Real.log_div (by positivity) two_ne_zero,Real.log_exp]
  ring
lemma shiftInj:InjOn shift (Ioo (0:ℝ) 1):=by
  refine (strictMonoOn_of_deriv_pos (convex_Ioo _ _)
    (fun x h => (shiftD h).continuousAt.continuousWithinAt) ?_).injOn
  intro x h
  rw [(shiftD (interior_subset h)).deriv]
  exact ratePos (interior_subset h)
lemma Bmeas:Measurable B:=by
  have m:Measurable (fun p:ℝ × ℝ => profile (axis p.1) p.2):=by
    have t:=axisC.measurable
    unfold profile
    fun_prop
  unfold B base
  simp_rw [intervalIntegral.integral_of_le zero_le_one]
  exact m.stronglyMeasurable.integral_prod_right'.measurable.div_const _
lemma evalB (p:x ∈ Ioo (0:ℝ) 1) :
    B (shift x) = (1-x^2)*atP x:=by
  have u:=Real.log_pos (by norm_num:(1:ℝ)<2)
  have d:=tauPos p.1 p.2
  rw [B,axisShift p,atP,q]
  field_simp
  rw [tau]
  field_simp
lemma atPbounds (p:x ∈ Ioo (0:ℝ) 1) :
    Plo (x^2) ≤ atP x ∧ atP x ≤ Phi (x^2):=by
  rw [atP,le_div_iff₀ (by positivity),div_le_iff₀ (by positivity),
    mul_comm (Plo _),mul_comm (Phi _)]
  exact rationalBounds p.1 p.2
end Profile
end Tang
end
section
namespace Tang
open Tang.Path Logistic Exposure Window
namespace Profile
variable {x y a b c r u s v:ℝ}
lemma shiftUpper {f g:ℝ → ℝ} (m:Measurable f) (w:Paid g a)
    (p:∀ x ∈ Ioo (0:ℝ) 1,0 ≤ rate x * f (shift x) ∧ rate x * f (shift x) ≤ g x) :
    IntegrableOn f (Ioi cut) ∧ (∫ s in Ioi cut,f s) ≤ a:=by
  have d (x:ℝ) (h:x ∈ Ioo (0:ℝ) 1):=(shiftD h).hasDerivWithinAt (s:=Ioo (0:ℝ) 1)
  rw [← shiftRange,integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo d shiftInj,
    integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo d shiftInj,← w.2,
    intervalIntegral.integral_of_le zero_le_one,integral_Ioc_eq_integral_Ioo (f:=g)]
  have i:=w.1.1.mono_set Ioo_subset_Ioc_self
  have k:Measurable shift:=by unfold shift logR;fun_prop
  have n:Measurable (fun x => |rate x| • f (shift x)):=by unfold rate;fun_prop
  have j:IntegrableOn (fun x => |rate x| • f (shift x)) (Ioo (0:ℝ) 1):=by
    apply i.mono' n.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
    rw [smul_eq_mul,abs_of_pos (ratePos hy),Real.norm_of_nonneg (p y hy).1]
    exact (p y hy).2
  refine ⟨j,setIntegral_mono_on j i measurableSet_Ioo ?_⟩
  intro y hy
  rw [smul_eq_mul,abs_of_pos (ratePos hy)]
  exact (p y hy).2
lemma shiftLower {f g:ℝ → ℝ} (m:IntegrableOn f (Ioi cut)) (w:Paid g a)
    (p:∀ x ∈ Ioo (0:ℝ) 1,g x ≤ rate x * f (shift x)) :
    a ≤ ∫ s in Ioi cut,f s:=by
  have d (x:ℝ) (h:x ∈ Ioo (0:ℝ) 1):=(shiftD h).hasDerivWithinAt (s:=Ioo (0:ℝ) 1)
  rw [← shiftRange,integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo d shiftInj] at m
  rw [← shiftRange,integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo d shiftInj,← w.2,
    intervalIntegral.integral_of_le zero_le_one,integral_Ioc_eq_integral_Ioo (f:=g)]
  refine setIntegral_mono_on (w.1.1.mono_set Ioo_subset_Ioc_self) m measurableSet_Ioo ?_
  intro y hy
  rw [smul_eq_mul,abs_of_pos (ratePos hy)]
  exact p y hy
lemma atanBound (e:0 ≤ x):Real.arctan x ≤ atanUp x:=by
  have d (y:ℝ):HasDerivAt (fun y => atanUp y - Real.arctan y)
      (1-y^2+y^4-1/(1+y^2)) y:=by
    have j:=hasDerivAt_id' y
    convert (((j.sub ((j.pow 3).div_const 3)).add ((j.pow 5).div_const 5)).sub
      (Real.hasDerivAt_arctan y)) using 1
    all_goals first | rfl | norm_num
  have k:=monotone_of_deriv_nonneg (fun x => (d x).differentiableAt)
    (fun x => by rw [(d x).deriv];field_simp;nlinarith [show 0 ≤ x^6 by positivity])
  have b:=k e
  simpa [atanUp,sub_nonneg] using b
end Profile
end Tang
end
section
namespace Tang
open Tang.Path Logistic Exposure Window
namespace Profile
variable {x y a b c r u s v:ℝ}
noncomputable def profileW (x:ℝ):=atP x / (1+x^2)^2
lemma atNN (p:x ∈ Ioo (0:ℝ) 1):0 ≤ atP x :=
  (PloNN (sq_nonneg x)).trans (atPbounds p).1
lemma wpNN (p:x ∈ Ioo (0:ℝ) 1):0 ≤ profileW x :=
  div_nonneg (atNN p) (sq_nonneg _)
lemma wpBounds (p:x ∈ Ioo (0:ℝ) 1) :
    Glo (x^2)*Plo (x^2) ≤ profileW x ∧ profileW x ≤ Ghi (x^2)*Phi (x^2):=by
  have b:=sqLt p.1 p.2
  have m:=Gbounds (sq_nonneg _) b.le
  have q:=atPbounds p
  rw [profileW,le_div_iff₀ (by positivity),div_le_iff₀ (by positivity)]
  rw [mul_right_comm (Glo _) (Plo _),mul_right_comm (Ghi _) (Phi _)]
  exact ⟨(mul_le_of_le_one_left (PloNN (sq_nonneg _)) m.1).trans q.1,
    q.2.trans (le_mul_of_one_le_left (PhiNN (sq_nonneg _)) m.2)⟩
lemma wpMass (p:x ∈ Ioo (0:ℝ) 1) :
    rate x * (tilt (shift x) * B (shift x)) = 8*x^2*profileW x:=by
  rw [tiltShift p,evalB p,rate,dbl,profileW,show 1-x^4=(1-x^2)*(1+x^2) by ring]
  have z:=sub_pos.mpr (sqLt p.1 p.2)
  field_simp
  ring
lemma m2Bound (p:x ∈ Ioo (0:ℝ) 1) :
    0 ≤ rate x * (tilt (shift x) * B (shift x)^2) ∧
    rate x * (tilt (shift x) * B (shift x)^2) ≤ Mup x:=by
  have r:=sub_pos.mpr (sqLt p.1 p.2)
  have j:=atNN p
  have u:=wpNN p
  rw [sq (B _),← mul_assoc (tilt _),← mul_assoc (rate _),wpMass p,evalB p]
  constructor
  · positivity
  exact (mul_le_mul (mul_le_mul_of_nonneg_left (wpBounds p).2 (by positivity))
    (mul_le_mul_of_nonneg_left (atPbounds p).2 r.le) (by positivity)
    (mul_nonneg (by positivity) (u.trans (wpBounds p).2))).trans_eq (by unfold Mup;ring)
lemma logBound (p:x ∈ Ioo (0:ℝ) 1) :
    Ldown x ≤ rate x * (tilt (shift x) * B (shift x) * (shift x + Real.log 2)) ∧
    rate x * (tilt (shift x) * B (shift x) * (shift x + Real.log 2)) ≤ Lup x:=by
  have j:=logRPos p.1 p.2
  rw [← mul_assoc (rate _),wpMass p,show shift x + Real.log 2 = logR x by unfold shift;ring,
    Ldown,Lup,mul_assoc (8*x^2) (Glo _),mul_assoc (8*x^2) (Ghi _)]
  exact ⟨mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (wpBounds p).1 (by positivity)) j,mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (wpBounds p).2 (by positivity)) j⟩
lemma chiBound (p:x ∈ Ioo (0:ℝ) 1) :
    0 ≤ rate x * (tilt (shift x) * B (shift x) * chi (shift x)) ∧
    rate x * (tilt (shift x) * B (shift x) * chi (shift x)) ≤ Cup x:=by
  have r:=sub_pos.mpr (sqLt p.1 p.2)
  have z:=p.1
  have a:=Real.arctan_nonneg.mpr z.le
  have j:=wpNN p
  have m:=(dblBounds p.1 p.2).1
  have q:chi (shift x) = (1-x^2)/x*Real.arctan x:=by
    rw [chi,axisShift p,tiltShift p,Real.arccos_eq_arctan (tauPos p.1 p.2),
      show √(1-tau x^2) = dbl x by rw [show 1-tau x^2=dbl x^2 by linarith [balanced x],
        Real.sqrt_sq m.le],dblAtan p.1 p.2,dbl,tau]
    field_simp
  rw [← mul_assoc (rate _),wpMass p,q,
    show 8*x^2*profileW x*((1-x^2)/x*Real.arctan x) =
        8*x*(1-x^2)*profileW x*Real.arctan x by field_simp]
  constructor
  · positivity
  rw [Cup,mul_assoc (8*x*(1-x^2)) (Ghi _)]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (wpBounds p).2 (by positivity))
    (atanBound z.le) a (mul_nonneg (by positivity) (j.trans (wpBounds p).2))
end Profile
end Tang
end
section
namespace Tang
open Tang.Path Logistic Exposure Window
namespace Profile
variable {x y a b c r u s v:ℝ}
lemma Bnonneg (s:ℝ):0 ≤ B s:=by
  refine div_nonneg (intervalIntegral.integral_nonneg zero_le_one ?_) (Real.log_pos
    (by norm_num:(1:ℝ)<2)).le
  intro r h
  have y:=h.1
  unfold profile
  positivity
lemma sqPrice :
    IntegrableOn (fun s => tilt s * B s^2) (Ioi cut) ∧
    (∫ s in Ioi cut,tilt s * B s^2) ≤ 0.149:=by
  have m:=shiftUpper (tiltC.measurable.mul (Bmeas.pow_const 2)) paidMup (@m2Bound)
  exact ⟨m.1,m.2.trans (by norm_num)⟩
lemma chiPrice :
    IntegrableOn (fun s => tilt s * B s * chi s) (Ioi cut) ∧
    (∫ s in Ioi cut,tilt s * B s * chi s) ≤ 0.266:=by
  have c:Measurable chi:=(axisC.measurable.div tiltC.measurable).mul
    (Real.continuous_arccos.comp axisC).measurable
  have m:=shiftUpper ((tiltC.measurable.mul Bmeas).mul c) paidCup (@chiBound)
  exact ⟨m.1,m.2.trans (by norm_num)⟩
lemma logPrice :
    IntegrableOn (fun s => tilt s * B s * (s+Real.log 2)) (Ioi cut) ∧
    (∫ s in Ioi cut,tilt s * B s * (s+Real.log 2)) ∈ Icc (0.8258:ℝ) 0.8363:=by
  have c:Measurable (fun s => tilt s * B s * (s+Real.log 2)) :=
    (tiltC.measurable.mul Bmeas).mul (measurable_id.add_const _)
  have z (x:ℝ) (h:x ∈ Ioo (0:ℝ) 1) :
      0 ≤ rate x * (tilt (shift x)*B (shift x)*(shift x+Real.log 2)):=by
    have q:=shiftIn h
    exact mul_nonneg (ratePos h).le (mul_nonneg (mul_nonneg (tiltLow _) (Bnonneg _))
      (by rw [cut] at q;linarith))
  have m:=shiftUpper c paidLup (fun x h => ⟨z x h,(logBound h).2⟩)
  have l:=shiftLower m.1 paidLdown (fun _ h => (logBound h).1)
  exact ⟨m.1,(by linarith [Real.log_two_lt_d9,Real.pi_lt_d6]),by
      linarith [m.2,Real.log_two_gt_d9,Real.pi_gt_d6]⟩
noncomputable def mStar:=π^2 / (24*Real.log 2)
lemma mStarBounds:mStar ∈ Icc (0.59328:ℝ) 0.59329:=by
  have a:0 < 24*Real.log 2:=mul_pos (by norm_num) (Real.log_pos (by norm_num))
  rw [mStar,mem_Icc,le_div_iff₀ a,div_le_iff₀ a]
  constructor <;> nlinarith [Real.pi_pos,Real.pi_lt_d6,Real.pi_gt_d6,
    Real.log_two_lt_d9,Real.log_two_gt_d9]
lemma logPriceS (p:IntegrableOn (fun s => tilt s * B s) (Ioi cut))
    (r:(∫ s in Ioi cut,tilt s * B s) = mStar) :
    IntegrableOn (fun s => tilt s * B s * s) (Ioi cut) ∧
    0.69*mStar ≤ (∫ s in Ioi cut,tilt s * B s * s) ∧
    (∫ s in Ioi cut,tilt s * B s * s) ≤ 0.426:=by
  have a (s:ℝ):tilt s * B s * s =
      tilt s * B s * (s+Real.log 2) - tilt s * B s * Real.log 2:=by ring
  simp_rw [a]
  refine ⟨logPrice.1.fun_sub (p.mul_const _),?_⟩
  rw [integral_sub logPrice.1 (p.mul_const _),integral_mul_const,r]
  constructor <;> nlinarith [logPrice.2.1,logPrice.2.2,mStarBounds.1,mStarBounds.2,
    Real.log_two_gt_d9,Real.log_two_lt_d9]
lemma crossPrice (p:IntegrableOn (fun s => tilt s * B s) (Ioi cut))
    (r:(∫ s in Ioi cut,tilt s * B s) = mStar) :
    IntegrableOn (fun s => tilt s * B s * reach s) (Ioi cut) ∧
    (∫ s in Ioi cut,tilt s * B s * reach s) ≤ 0.703:=by
  have w:=logPriceS p r
  simp_rw [reach,mul_add]
  refine ⟨w.1.fun_add chiPrice.1,?_⟩
  rw [integral_add w.1 chiPrice.1]
  linarith [w.2.2,chiPrice.2]
end Profile
end Tang
end
section
namespace Tang
open Tang.Path Logistic Exposure Window
namespace Bose
variable {x y a b c h s v:ℝ}
noncomputable def zeta3:=∑' i:ℕ,1/((i:ℝ)+1)^3
lemma zeta3Sum:HasSum (fun i:ℕ => 1/((i:ℝ)+1)^3) zeta3:=by
  have e:Summable (fun i:ℕ => 1/((i:ℝ)+1)^3):=by
    refine Summable.of_nonneg_of_le (fun _ => by positivity) ?_ Constants.base_sum.summable
    intro i
    exact one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ (by simp) (by norm_num:2≤3))
  exact e.hasSum
lemma zeta3Pos:0 < zeta3:=by
  exact zeta3Sum.summable.tsum_pos (fun _ => by positivity) 0 (by positivity)
lemma zeta3Price:zeta3 ≤ 1.21:=by
  let r (n:ℕ) (i:ℕ):=1/((i:ℝ)+1)^n
  have e:Summable (fun i:ℕ => r 3 (i+10)) :=
    (summable_nat_add_iff 10).mpr zeta3Sum.summable
  have f:Summable (fun i:ℕ => r 2 (i+10)) :=
    (summable_nat_add_iff 10).mpr Constants.base_sum.summable
  have b (i:ℕ):r 3 (i+10) ≤ (1/11:ℝ)*r 2 (i+10):=by
    unfold r
    push_cast
    field_simp
    linarith [Nat.cast_nonneg (α:=ℝ) i]
  have u:=e.tsum_le_tsum b (f.mul_left (1/11:ℝ))
  rw [tsum_mul_left] at u
  have a:(∑ i ∈ Finset.range 10,r 3 i) + (∑' i:ℕ,r 3 (i+10)) = zeta3 :=
    zeta3Sum.summable.sum_add_tsum_nat_add _
  have c:(∑ i ∈ Finset.range 10,r 2 i) + (∑' i:ℕ,r 2 (i+10)) = π^2/6 :=
    (Constants.base_sum.summable.sum_add_tsum_nat_add _).trans Constants.base_sum.tsum_eq
  unfold r at a c u
  norm_num [Finset.sum_range_succ] at a c u
  linarith [Constants.pi_square.2]
end Bose
end Tang
end
section
namespace Tang
open Tang.Path Logistic Exposure Window
namespace Bose
variable {x y a b c h s v:ℝ}
noncomputable def term (n:ℕ) (b x:ℝ):=x^n * Real.exp (-(b*x))
noncomputable def BoseFn (n:ℕ) (b x:ℝ):=x^n / (Real.exp (b*x)-1)
lemma intTerm (n:ℕ) (p:0 < b) :
    IntegrableOn (term n b) (Ioi 0) ∧
    (∫ x in Ioi (0:ℝ),term n b x) = Real.Gamma ((n:ℝ)+1)/b^(n+1):=by
  have u:0 < (n:ℝ)+1:=by positivity
  have t:=Real.integral_rpow_mul_exp_neg_mul_Ioi u p
  rw [add_sub_cancel_right,show (n:ℝ)+1 = ((n+1:ℕ):ℝ) by push_cast;rfl,Real.rpow_natCast] at t
  have e:(∫ x in Ioi (0:ℝ),term n b x) = Real.Gamma ((n:ℝ)+1)/b^(n+1):=by
    unfold term
    simp_rw [Real.rpow_natCast] at t
    rw [t]
    simp [one_div,← div_eq_inv_mul]
  exact ⟨Integrable.of_integral_ne_zero (e.trans_ne
    (div_pos (Real.Gamma_pos_of_pos u) (by positivity)).ne'),e⟩
lemma termSum (n:ℕ) (p:0 < b) (q:0 < x) :
    (∑' i:ℕ,term n (b*((i:ℝ)+1)) x) = BoseFn n b x:=by
  have e:=mul_pos p q
  have r:=Real.exp_pos (b*x)
  have z:0 < Real.exp (b*x)-1:=sub_pos.mpr (Real.one_lt_exp_iff.mpr e)
  have k:Real.exp (-(b*x)) < 1:=Real.exp_lt_one_iff.mpr (by linarith)
  have h:=(hasSum_geometric_of_lt_one (Real.exp_pos _).le k)
  have m (i:ℕ):term n (b*((i:ℝ)+1)) x =
      (x^n * Real.exp (-(b*x))) * Real.exp (-(b*x))^i:=by
    rw [term,← Real.exp_natCast_mul,mul_assoc (x^n),← Real.exp_add]
    ring_nf
  simp_rw [m]
  rw [tsum_mul_left,h.tsum_eq,BoseFn,Real.exp_neg]
  field_simp
lemma boseInt (n:ℕ) (p:0 < b) (q:0 < a)
    (h:HasSum (fun i:ℕ => 1/((i:ℝ)+1)^(n+1)) a) :
    IntegrableOn (BoseFn n b) (Ioi 0) ∧
    (∫ x in Ioi (0:ℝ),BoseFn n b x) = Real.Gamma ((n:ℝ)+1)/b^(n+1) * a:=by
  let f (i:ℕ):=term n (b*((i:ℝ)+1))
  have m (i:ℕ):IntegrableOn (f i) (Ioi 0):=(intTerm n (by positivity)).1
  have d:=h.mul_left (Real.Gamma ((n:ℝ)+1)/b^(n+1))
  have u:HasSum (fun i:ℕ => ∫ x in Ioi (0:ℝ),f i x)
      (Real.Gamma ((n:ℝ)+1)/b^(n+1) * a):=by
    apply d.congr_fun
    intro i
    unfold f
    rw [(intTerm n (by positivity:0 < b*((i:ℝ)+1))).2,mul_pow,← div_div,mul_one_div]
  have w:Summable (fun i:ℕ => ∫ x in Ioi (0:ℝ),‖f i x‖):=by
    apply u.summable.congr
    intro i
    apply setIntegral_congr_fun measurableSet_Ioi
    intro x hx
    have:=show 0 < x from hx
    exact (Real.norm_of_nonneg (by unfold f term;positivity)).symm
  have j:=u.unique (hasSum_integral_of_summable_integral_norm m w)
  have l:(∫ x in Ioi (0:ℝ),BoseFn n b x) = Real.Gamma ((n:ℝ)+1)/b^(n+1) * a:=by
    refine Eq.trans ?_ j.symm
    exact setIntegral_congr_fun measurableSet_Ioi (fun x hx => (termSum n p hx).symm)
  have g:=Real.Gamma_pos_of_pos (by positivity:0 < (n:ℝ)+1)
  exact ⟨Integrable.of_integral_ne_zero (l.trans_ne (by positivity)),l⟩
end Bose
end Tang
end
section
namespace Tang
open Tang.Path Logistic Exposure Window
namespace Bose
variable {x y a b c h s v:ℝ}
noncomputable def u (y:ℝ):=Real.exp (-y)
noncomputable def aux (y:ℝ):=y * u y / (1+u y)
noncomputable def auxD (y:ℝ):=u y/(1+u y) - y*u y/(1+u y)^2
noncomputable def H (y:ℝ):=BoseFn 1 2 y
noncomputable def p (y:ℝ):=H y - auxD y
lemma big :
    IntegrableOn H (Ioi 0) ∧ (∫ y in Ioi (0:ℝ),H y) = π^2/24:=by
  have z:=boseInt 1 (by norm_num:(0:ℝ)<2) (by positivity:0 < π^2/6) Constants.base_sum
  exact ⟨z.1,z.2.trans (by norm_num [Real.Gamma_two];ring)⟩
lemma bigY :
    IntegrableOn (fun y => y*H y) (Ioi 0) ∧ (∫ y in Ioi (0:ℝ),y*H y) = zeta3/4:=by
  have z:=boseInt 2 (by norm_num:(0:ℝ)<2) zeta3Pos zeta3Sum
  have e:(fun y => y*H y) = BoseFn 2 2:=by
    ext y
    unfold H BoseFn
    ring
  have g:Real.Gamma ((2:ℕ)+1:ℝ) = 2:=by
    rw [Real.Gamma_add_one (by norm_num)]
    norm_num [Real.Gamma_two]
  rw [e]
  exact ⟨z.1,z.2.trans (by rw [g];ring)⟩
lemma upos (y:ℝ):0 < u y:=Real.exp_pos _
lemma ult (a:0 < y):u y < 1:=Real.exp_lt_one_iff.mpr (by linarith)
lemma uC:Continuous u:=by unfold u;fun_prop
lemma uD (y:ℝ):HasDerivAt u (-u y) y:=by
  convert (hasDerivAt_id' y).neg.exp using 1
  all_goals first | rfl | simp [u]
lemma uAtTop:Tendsto u atTop (𝓝 0) :=
  Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
lemma auxAtTop:Tendsto aux atTop (𝓝 0):=by
  unfold aux
  simpa [u,Pi.div_def] using
    (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).div (uAtTop.const_add 1) (by norm_num)
lemma auxYAtTop:Tendsto (fun y => y*aux y) atTop (𝓝 0):=by
  have m (y:ℝ):y*aux y = y^2*u y/(1+u y):=by unfold aux;ring
  simp_rw [m]
  simpa [u,Pi.div_def] using
    (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).div (uAtTop.const_add 1) (by norm_num)
lemma auxDeriv (y:ℝ):HasDerivAt aux (auxD y) y:=by
  have z:=upos y
  have d:=((hasDerivAt_id' y).mul (uD y)).div ((uD y).const_add 1) (by positivity)
  convert d using 1
  all_goals first | rfl | (unfold auxD;simp only [Pi.mul_apply];field_simp;ring)
lemma Hvalue (y:ℝ):H y = y*u y^2/(1-u y^2):=by
  rw [H,BoseFn,pow_one]
  have m:=upos y
  have e:Real.exp (2*y) = (u y^2)⁻¹:=by
    rw [u,sq,← Real.exp_add,← Real.exp_neg];ring_nf
  rw [e,inv_eq_one_div,show 1/u y^2 - 1 = (1-u y^2)/u y^2 by field_simp,
    div_div_eq_mul_div]
lemma auxMass:IntegrableOn aux (Ioi 0) ∧ (∫ y in Ioi (0:ℝ),aux y) = π^2/12:=by
  have z:=boseInt 1 zero_lt_one (by positivity:0 < π^2/6) Constants.base_sum
  have e:aux =ᵐ[volume.restrict (Ioi (0:ℝ))] (fun y => BoseFn 1 1 y - 2*H y):=by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    have q:=upos y
    have r:=sub_pos.mpr (ult hy)
    rw [aux,BoseFn,pow_one,one_mul,Hvalue,show Real.exp y=(u y)⁻¹ by simp [u,Real.exp_neg],
      inv_eq_one_div,show 1/u y - 1=(1-u y)/u y by field_simp,
      div_div_eq_mul_div,show 1-u y^2=(1-u y)*(1+u y) by ring]
    field_simp
    ring
  refine ⟨(z.1.fun_sub (big.1.const_mul 2)).congr e.symm,?_⟩
  rw [integral_congr_ae e,integral_sub z.1 (big.1.const_mul 2),integral_const_mul,z.2,big.2]
  norm_num [Real.Gamma_two]
  ring
end Bose
end Tang
end
section
namespace Tang
open Tang.Path Logistic Exposure Window
namespace Bose
variable {x y a b c h s v:ℝ}
lemma dominated (n:ℕ) (f:ℝ → ℝ) (c:Continuous f) (e:∀ y,1 ≤ f y) :
    IntegrableOn (fun y => y^n * u y / f y) (Ioi (0:ℝ)):=by
  have z (y:ℝ):f y ≠ 0:=(zero_lt_one.trans_le (e y)).ne'
  have m:Continuous (fun y => y^n * u y / f y):=by
    have:=uC
    fun_prop (disch:=exact z)
  refine (intTerm n zero_lt_one).1.mono' m.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  have h:0 < y:=hy
  have q:=upos y
  have a:=zero_lt_one.trans_le (e y)
  rw [Real.norm_of_nonneg (by positivity),term,one_mul]
  exact div_le_self (by positivity) (e y)
lemma intD (k:ℕ) :
    IntegrableOn (fun y => y^k * auxD y) (Ioi (0:ℝ)):=by
  have a:Continuous (fun y => 1+u y):=continuous_const.add uC
  have e (y:ℝ):1 ≤ 1+u y:=le_add_of_nonneg_right (upos y).le
  have i:=dominated k _ a e
  have j:=dominated (k+1) _ (a.pow 2) (fun y => one_le_pow₀ (e y))
  refine (i.fun_sub j).congr ?_
  filter_upwards with y
  simp only [auxD,pow_succ,Pi.pow_apply]
  ring
lemma massD :
    IntegrableOn auxD (Ioi (0:ℝ)) ∧ (∫ y in Ioi (0:ℝ),auxD y) = 0:=by
  have i:IntegrableOn auxD (Ioi (0:ℝ)):=by simpa only [pow_zero,one_mul] using intD 0
  refine ⟨i,?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' (fun y _ => auxDeriv y) i auxAtTop]
  simp [aux]
lemma mass :
    IntegrableOn p (Ioi (0:ℝ)) ∧ (∫ y in Ioi (0:ℝ),p y) = π^2/24:=by
  refine ⟨big.1.fun_sub massD.1,?_⟩
  unfold p
  rw [integral_sub big.1 massD.1,big.2,massD.2,sub_zero]
lemma meanD :
    IntegrableOn (fun y => y*auxD y) (Ioi (0:ℝ)) ∧
    (∫ y in Ioi (0:ℝ),y*auxD y) = -(π^2/12):=by
  have i:IntegrableOn (fun y => y*auxD y) (Ioi (0:ℝ)):=by simpa only [pow_one] using intD 1
  have d (y:ℝ) (_:y ∈ Ici (0:ℝ)) :
      HasDerivAt (fun y => y*aux y) (aux y + y*auxD y) y:=by
    simpa only [one_mul,Pi.mul_def] using (hasDerivAt_id' y).mul (auxDeriv y)
  have z:=integral_Ioi_of_hasDerivAt_of_tendsto' d (auxMass.1.fun_add i) auxYAtTop
  rw [integral_add auxMass.1 i,auxMass.2,zero_mul] at z
  exact ⟨i,by linarith⟩
lemma mean :
    IntegrableOn (fun y => y*p y) (Ioi (0:ℝ)) ∧
    (∫ y in Ioi (0:ℝ),y*p y) = zeta3/4 + π^2/12:=by
  simp_rw [p,mul_sub]
  refine ⟨bigY.1.fun_sub meanD.1,?_⟩
  rw [integral_sub bigY.1 meanD.1,bigY.2,meanD.2,sub_neg_eq_add]
end Bose
end Tang
end
section
namespace Tang
open Tang.Path Logistic Exposure Window
namespace Bose
variable {x y a b c h s v:ℝ}
noncomputable def rebate (y:ℝ):=u y - u y^2
noncomputable def pen (y:ℝ):=y + rebate y - 2*Real.log 2
lemma rebateB (z:0 < y):rebate y ∈ Icc (0:ℝ) 1:=by
  unfold rebate
  constructor <;> nlinarith [upos y,ult z]
lemma rebateInt:IntegrableOn (fun y => rebate y*p y) (Ioi (0:ℝ)):=by
  have c:Continuous rebate:=uC.sub (uC.pow 2)
  refine Integrable.mono mass.1 (c.aestronglyMeasurable.mul mass.1.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  rw [norm_mul,Real.norm_of_nonneg (rebateB hy).1]
  exact mul_le_of_le_one_left (norm_nonneg _) (rebateB hy).2
lemma rebateD (y:ℝ) (hy:y ∈ Ioi (0:ℝ)) :
    HasDerivAt (fun y => rebate y * aux y)
      (3*term 1 2 y - 4*term 1 1 y + 4*aux y - rebate y * p y) y:=by
  have j:=(((uD y).sub ((uD y).pow 2))).mul (auxDeriv y)
  convert j using 1
  all_goals try rfl
  have z:=upos y
  have a:=sub_pos.mpr (ult hy)
  have g:Real.exp (-(2*y)) = u y^2:=by
    rw [u,sq,← Real.exp_add];ring_nf
  rw [p,Hvalue]
  simp only [term,pow_one,one_mul,g,show Real.exp (-y) = u y from rfl,
    Pi.sub_apply,Pi.pow_apply,rebate,aux,show 1-u y^2=(1-u y)*(1+u y) by ring]
  norm_num
  field_simp
  ring
lemma rebateMass :
    (∫ y in Ioi (0:ℝ),rebate y * p y) = π^2/3 - 13/4:=by
  have a:ContinuousWithinAt (fun y => rebate y*aux y) (Ici 0) 0 :=
    (((uC.sub (uC.pow 2)).continuousAt).mul (auxDeriv 0).continuousAt).continuousWithinAt
  have e:Tendsto (fun y => rebate y * aux y) atTop (𝓝 0):=by
    have t:=(uAtTop.sub (uAtTop.pow 2)).mul auxAtTop
    norm_num at t
    exact t
  have i:=intTerm 1 (by norm_num:(0:ℝ)<2)
  have j:=intTerm 1 zero_lt_one
  have k:IntegrableOn (fun y => 3*term 1 2 y - 4*term 1 1 y) (Ioi (0:ℝ)) :=
    (i.1.const_mul 3).sub (j.1.const_mul 4)
  have z:=integral_Ioi_of_hasDerivAt_of_tendsto a rebateD
    ((k.fun_add (auxMass.1.const_mul 4)).fun_sub rebateInt) e
  rw [integral_sub (k.fun_add (auxMass.1.const_mul 4)) rebateInt,
    integral_add k (auxMass.1.const_mul 4),integral_sub (i.1.const_mul 3) (j.1.const_mul 4),
    integral_const_mul,integral_const_mul,integral_const_mul,i.2,j.2,auxMass.2,
    show aux 0=0 by simp [aux]] at z
  norm_num [Real.Gamma_two] at z
  linarith
lemma penMass :
    IntegrableOn (fun y => pen y*p y) (Ioi (0:ℝ)) ∧
    (∫ y in Ioi (0:ℝ),pen y*p y) ≤ 1.45*(π^2/24):=by
  simp_rw [pen,sub_mul,add_mul]
  refine ⟨(mean.1.fun_add rebateInt).fun_sub (mass.1.const_mul _),?_⟩
  rw [integral_sub (mean.1.fun_add rebateInt) (mass.1.const_mul _),
    integral_add mean.1 rebateInt,integral_const_mul,mean.2,mass.2,rebateMass]
  nlinarith [Constants.pi_square.1,Constants.pi_square.2,zeta3Price,
    Real.log_two_gt_d9,mul_lt_mul_of_pos_right Real.log_two_gt_d9 (sq_pos_of_pos Real.pi_pos)]
end Bose
end Tang
end
section
namespace Tang
open Tang.Path Logistic Exposure Window
namespace Bose
variable {x y a b c h s v:ℝ}
noncomputable def rad (y:ℝ):=(1-u y)/(1+u y)
noncomputable def amt (y:ℝ):=u y/(1+u y)
noncomputable def kernel (y s:ℝ):=freq (rad y^2) s
noncomputable def inc (y:ℝ):=(1-rad y^2)/2
lemma radPos (z:0 < y):0 < rad y :=
  div_pos (sub_pos.mpr (ult z)) (add_pos zero_lt_one (upos y))
lemma radLt (y:ℝ):rad y < 1:=by
  have k:=upos y
  rw [rad,div_lt_one (by positivity)]
  linarith
lemma radI (z:0 < y):rad y^2 ∈ Ico (0:ℝ) 1 :=
  ⟨sq_nonneg _,sqLt (radPos z) (radLt _)⟩
lemma amtPos (y:ℝ):0 < amt y :=
  div_pos (upos y) (add_pos zero_lt_one (upos y))
lemma incPos (z:0 < y):0 < inc y :=
  half_pos (sub_pos.mpr (radI z).2)
lemma incAmt (y:ℝ):inc y = amt y * (1+rad y):=by
  have k:=upos y
  unfold inc rad amt
  field_simp
  ring
lemma radD (y:ℝ):HasDerivAt rad (inc y) y:=by
  have k:=upos y
  convert ((uD y).const_sub 1).div ((uD y).const_add 1) (by positivity) using 1
  all_goals try rfl
  unfold inc rad
  field_simp
  ring
lemma radC:Continuous rad:=continuous_iff_continuousAt.mpr fun _ => (radD _).continuousAt
lemma amtC:Continuous amt:=uC.div (continuous_const.add uC)
  (fun y => (add_pos zero_lt_one (upos y)).ne')
lemma radMono:StrictMonoOn rad (Ioi 0):=by
  refine strictMonoOn_of_deriv_pos (convex_Ioi _) radC.continuousOn ?_
  intro y h
  rw [(radD _).deriv]
  exact incPos (interior_subset h)
lemma radRange:rad '' Ioi 0 = Ioo (0:ℝ) 1:=by
  apply Subset.antisymm
  · rintro _ ⟨y,hy,rfl⟩
    exact ⟨radPos hy,radLt _⟩
  intro r hr
  have z:=hr.1
  have a:=sub_pos.mpr hr.2
  have k:=div_pos a (show 0 < 1+r by positivity)
  refine ⟨-Real.log ((1-r)/(1+r)),neg_pos.mpr (Real.log_neg k
    ((div_lt_one (by positivity)).mpr (by linarith))),?_⟩
  rw [rad,u,neg_neg,Real.exp_log k,
    show 1+(1-r)/(1+r)=2/(1+r) by field_simp;ring]
  field_simp
  ring
lemma hypRad (y:ℝ):hyp (rad y) = y/2:=by
  have k:=upos y
  have z:=radLt y
  rw [hyp,← Real.log_div (by
    rw [rad,show 1+(1-u y)/(1+u y)=2/(1+u y) by field_simp;ring]
    positivity) (sub_pos.mpr z).ne',
    show (1+rad y)/(1-rad y)=(u y)⁻¹ by
      rw [div_eq_iff (sub_pos.mpr z).ne',rad];field_simp;ring,
    Real.log_inv,u,Real.log_exp,neg_neg]
lemma pEq (z:0 < y) :
    amt y*((1+rad y^2)/rad y*hyp (rad y)-1) = p y:=by
  have k:=upos y
  have e:=sub_pos.mpr (ult z)
  rw [hypRad,p,Hvalue,auxD,rad,amt,show 1-u y^2=(1-u y)*(1+u y) by ring]
  field_simp
  ring
lemma pInt (z:0 < y) :
    IntegrableOn (fun s => tilt s * kernel y s) (Ioi cut) ∧
    amt y*(∫ s in Ioi cut,tilt s * kernel y s) = p y:=by
  have q:=valueSquare (radPos z) (radLt _)
  exact ⟨q.1,by unfold kernel;rw [q.2,pEq z]⟩
end Bose
end Tang
end
section
namespace Tang
open Tang.Path Logistic Exposure Window
namespace Bose
variable {x y a b c h s v:ℝ}
open Profile
lemma kernelMeas:Measurable (fun w:ℝ × ℝ => kernel w.1 w.2):=by
  have m:=radC.measurable
  unfold kernel freq
  fun_prop
lemma kernelBound (z:0 < y) (s:ℝ):kernel y s ∈ Icc (0:ℝ) 1 :=
  freqIcc (radI z) s
lemma mixEq (s:ℝ):(∫ y in Ioi (0:ℝ),amt y * kernel y s) = Real.log 2 * B s:=by
  have j:=Real.log_pos (by norm_num:(1:ℝ)<2)
  rw [B,mul_div_cancel₀ _ j.ne',Profile.base,intervalIntegral.integral_of_le zero_le_one,
    integral_Ioc_eq_integral_Ioo,← radRange,integral_image_eq_integral_abs_deriv_smul
      measurableSet_Ioi (f':=inc) (fun x _ => (radD x).hasDerivWithinAt) radMono.injOn]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro y hy
  have w:=radPos hy
  simp only [abs_of_pos (incPos hy),smul_eq_mul]
  rw [incAmt,axisFreq,kernel]
  field_simp
lemma amtInt:IntegrableOn amt (Ioi (0:ℝ)):=by
  refine (intTerm 0 zero_lt_one).1.mono' amtC.aestronglyMeasurable ?_
  filter_upwards with y
  rw [Real.norm_of_nonneg (amtPos y).le,term,pow_zero,one_mul,one_mul]
  exact div_le_self (upos y).le (le_add_of_nonneg_right (upos y).le)
lemma mixInt (s:ℝ):IntegrableOn (fun y => amt y * kernel y s) (Ioi (0:ℝ)):=by
  have m:Measurable (fun y => kernel y s):=by
    have:=radC
    unfold kernel freq
    fun_prop
  refine amtInt.mono' (amtC.measurable.mul m).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  have z:=kernelBound hy s
  rw [Real.norm_of_nonneg (mul_nonneg (amtPos _).le z.1)]
  exact mul_le_of_le_one_right (amtPos _).le z.2
lemma mixPenInt (s:ℝ) :
    IntegrableOn (fun y => pen y * (amt y * kernel y s)) (Ioi (0:ℝ)):=by
  have m:Measurable (fun y => kernel y s):=by
    have:=radC
    unfold kernel freq
    fun_prop
  have k:Continuous pen:=by have:=uC;unfold pen rebate;fun_prop
  have r:=(intTerm 1 zero_lt_one).1.fun_add ((intTerm 0 zero_lt_one).1.const_mul 3)
  refine r.mono' (k.measurable.mul (amtC.measurable.mul m)).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  have j:0 < y:=hy
  have z:=kernelBound j s
  have b:|pen y| ≤ y+3:=by
    rw [abs_le,pen]
    constructor <;> linarith [(rebateB j).1,(rebateB j).2,Real.log_two_gt_d9,Real.log_two_lt_d9]
  rw [norm_mul,Real.norm_eq_abs,Real.norm_of_nonneg (mul_nonneg (amtPos _).le z.1)]
  have d:amt y ≤ u y:=div_le_self (upos y).le (le_add_of_nonneg_right (upos y).le)
  refine (mul_le_mul b ((mul_le_of_le_one_right (amtPos _).le z.2).trans d)
    (mul_nonneg (amtPos _).le z.1) (by positivity)).trans_eq ?_
  simp only [term,u,one_mul,pow_zero,pow_one]
  ring
end Bose
end Tang
end
section
namespace Tang
open Tang.Path Logistic Exposure Window
namespace Bose
variable {x y a b c h s v:ℝ}
open Profile
noncomputable def sample (f:ℝ → ℝ) (z:ℝ × ℝ) :=
  f z.1 * (amt z.1 * (tilt z.2 * kernel z.1 z.2))
noncomputable def test (f:ℝ → ℝ) (s:ℝ) :=
  ∫ y in Ioi (0:ℝ),f y * (amt y * kernel y s)
lemma sampleY (f:ℝ → ℝ) (hy:0 < y) :
    (∫ s in Ioi cut,sample f (y,s)) = f y * p y:=by
  simp only [sample]
  rw [integral_const_mul,integral_const_mul,(pInt hy).2]
lemma sampleS (f:ℝ → ℝ) (s:ℝ) :
    (∫ y in Ioi (0:ℝ),sample f (y,s)) = tilt s * test f s:=by
  rw [test,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with y
  simp only [sample]
  ring
lemma pNonneg (hy:0 < y):0 ≤ p y:=by
  rw [← (pInt hy).2]
  exact mul_nonneg (amtPos _).le (integral_nonneg
    (fun s => mul_nonneg (tiltLow _) (kernelBound hy s).1))
lemma sampleInt {f:ℝ → ℝ} (c:Measurable f)
    (w:IntegrableOn (fun y => f y*p y) (Ioi (0:ℝ))) :
    Integrable (sample f)
      ((volume.restrict (Ioi (0:ℝ))).prod (volume.restrict (Ioi cut))):=by
  have m:Measurable (sample f) :=
    (c.comp measurable_fst).mul ((amtC.measurable.comp measurable_fst).mul
      ((tiltC.measurable.comp measurable_snd).mul kernelMeas))
  refine (integrable_prod_iff m.aestronglyMeasurable).mpr ⟨?_,?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    exact (((pInt hy).1.const_mul (amt y)).const_mul (f y))
  apply w.norm.congr
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  have nn (s:ℝ):0 ≤ amt y * (tilt s * kernel y s) :=
    mul_nonneg (amtPos _).le (mul_nonneg (tiltLow _) (kernelBound hy s).1)
  simp only [sample,norm_mul (f y),Real.norm_of_nonneg (nn _),
    Real.norm_of_nonneg (pNonneg hy)]
  rw [integral_const_mul,integral_const_mul,(pInt hy).2]
lemma sampleTransfer {f:ℝ → ℝ} (c:Measurable f)
    (w:IntegrableOn (fun y => f y*p y) (Ioi (0:ℝ))) :
    IntegrableOn (fun s => tilt s * test f s) (Ioi cut) ∧
    (∫ s in Ioi cut,tilt s * test f s) = ∫ y in Ioi (0:ℝ),f y*p y:=by
  have i:=sampleInt c w
  refine ⟨i.integral_prod_right.congr (Eventually.of_forall (sampleS f)),?_⟩
  calc
    _ = (∫ s in Ioi cut,∫ y in Ioi (0:ℝ),sample f (y,s)) :=
      integral_congr_ae (Eventually.of_forall (fun _ => (sampleS _ _).symm))
    _ = (∫ y in Ioi (0:ℝ),∫ s in Ioi cut,sample f (y,s)) :=
      (integral_integral_swap (f:=fun y s => sample f (y,s)) i).symm
    _ = _:=setIntegral_congr_fun measurableSet_Ioi (fun _ h => sampleY _ h)
lemma mStarExact :
    IntegrableOn (fun s => tilt s * B s) (Ioi cut) ∧
    (∫ s in Ioi cut,tilt s * B s) = mStar:=by
  have m:=sampleTransfer (f:=fun _ => (1:ℝ)) measurable_const
    (by simpa only [one_mul] using mass.1)
  have b:=Real.log_pos (by norm_num:(1:ℝ)<2)
  have e (s:ℝ):tilt s * B s = tilt s * test (fun _ => 1) s / Real.log 2:=by
    simp only [test,one_mul,mixEq]
    field_simp
  simp_rw [e]
  refine ⟨m.1.div_const _,?_⟩
  rw [integral_div,m.2]
  simp only [one_mul,mass.2,mStar]
  ring
lemma penTest :
    IntegrableOn (fun s => tilt s * test pen s) (Ioi cut) ∧
    (∫ s in Ioi cut,tilt s * test pen s) ≤ 1.45*(π^2/24):=by
  have c:Continuous pen:=by have:=uC;unfold pen rebate;fun_prop
  have q:=sampleTransfer c.measurable penMass.1
  exact ⟨q.1,q.2.trans_le penMass.2⟩
end Bose
end Tang
end
section
namespace Tang
open Tang.Path Logistic Exposure Window
namespace Bose
variable {x y a b c h s v:ℝ}
noncomputable def clock (y:ℝ):=-Real.log (1-rad y^2)
noncomputable def place (y:ℝ):=Real.log (rad y) + clock y
noncomputable def speed (y:ℝ):=(1+rad y^2)/(2*rad y)
lemma clockPos (z:0 < y):0 < clock y :=
  neg_pos.mpr (Real.log_neg (sub_pos.mpr (radI z).2) (sub_lt_self _ (sq_pos_of_pos (radPos z))))
lemma clockT (z:0 < y):t (clock y) = rad y^2:=by
  rw [t,clock,neg_neg,Real.exp_log (sub_pos.mpr (radI z).2)]
  ring
lemma clockD (z:0 < y):HasDerivAt clock (rad y) y:=by
  have q:=sub_pos.mpr (radI z).2
  have d:=((((radD y).pow 2).const_sub 1).log q.ne').neg
  convert d using 1
  all_goals try rfl
  norm_num [Pi.pow_apply,inc]
  field_simp
lemma clockInj:InjOn clock (Ioi (0:ℝ)):=by
  refine (strictMonoOn_of_deriv_pos (convex_Ioi _)
    (show ContinuousOn clock (Ioi (0:ℝ)) from fun _ h =>
      (clockD h).continuousAt.continuousWithinAt) ?_).injOn
  intro y h
  rw [(clockD (interior_subset h)).deriv]
  exact radPos (interior_subset h)
lemma clockRange:clock '' Ioi (0:ℝ) = Ioi 0:=by
  apply Subset.antisymm
  · rintro _ ⟨y,hy,rfl⟩
    exact clockPos hy
  intro v hv
  have p:=tPos hv
  have m:√(t v) ∈ rad '' Ioi (0:ℝ):=by
    rw [radRange]
    exact ⟨Real.sqrt_pos.mpr p,(Real.sqrt_lt p.le zero_le_one).mpr (by linarith [tLt v])⟩
  obtain ⟨y,hy,e⟩:=m
  refine ⟨y,hy,tinj (clockPos hy) hv ?_⟩
  rw [clockT hy,e,Real.sq_sqrt p.le]
lemma placeD (z:0 < y):HasDerivAt place (speed y) y:=by
  have m:=radPos z
  convert ((radD y).log m.ne').add (clockD z) using 1
  all_goals first | rfl | (unfold inc speed;field_simp;ring)
lemma speedPos (z:0 < y):0 < speed y:=by
  have:=radPos z
  unfold speed
  positivity
lemma placeInj:InjOn place (Ioi (0:ℝ)):=by
  refine (strictMonoOn_of_deriv_pos (convex_Ioi _)
    (show ContinuousOn place (Ioi (0:ℝ)) from fun _ h =>
      (placeD h).continuousAt.continuousWithinAt) ?_).injOn
  intro y h
  rw [(placeD (interior_subset h)).deriv]
  exact speedPos (interior_subset h)
lemma placeExp (z:0 < y):Real.exp (place y) = rad y/(1-rad y^2):=by
  rw [place,clock,← sub_eq_add_neg,Real.exp_sub,Real.exp_log (radPos z),
    Real.exp_log (sub_pos.mpr (radI z).2)]
lemma rule (y:ℝ):1-rad y^2 = 4*u y/(1+u y)^2:=by
  have k:=upos y
  rw [rad]
  field_simp
  ring
lemma placeBound (z:0 < y) :
    place y = y-2*Real.log 2 + Real.log (1-u y^2):=by
  have k:=upos y
  have b:=sub_pos.mpr (sqLt k (ult z))
  apply Real.exp_injective
  rw [placeExp z,Real.exp_add,Real.exp_log b,Real.exp_sub,two_mul,Real.exp_add,
    Real.exp_log (by norm_num:(0:ℝ)<2),show Real.exp y=(u y)⁻¹ by simp [u,Real.exp_neg],
    rule,rad]
  field_simp
  ring
lemma placeRange:place '' Ioi (0:ℝ) = univ:=by
  apply eq_univ_of_forall
  intro x
  let y:=Real.arsinh (2*Real.exp x)
  have z:0 < y:=Real.arsinh_pos_iff.mpr (by positivity)
  refine ⟨y,z,?_⟩
  have k:=upos y
  have m:=Real.sinh_arsinh (2*Real.exp x)
  change Real.sinh y = 2 * Real.exp x at m
  rw [Real.sinh_eq,show Real.exp y=(u y)⁻¹ by simp [u,Real.exp_neg],
    show Real.exp (-y)=u y from rfl] at m
  apply Real.exp_injective
  rw [placeExp z,rule,rad]
  field_simp at m ⊢
  linarith
end Bose
end Tang
end
section
namespace Tang
open Tang.Path Logistic Exposure Window
namespace Bose
variable {x y a b c h s v:ℝ}
open Mean Mellin
variable {n:ℕ}
noncomputable def wt (n:ℕ) (y:ℝ):=rad y * W n (clock y)
lemma clockInt {f:ℝ → ℝ} (i:IntegrableOn f (Ioi (0:ℝ))) :
    IntegrableOn (fun y => rad y * f (clock y)) (Ioi (0:ℝ)):=by
  rw [← clockRange,integrableOn_image_iff_integrableOn_abs_deriv_smul
    measurableSet_Ioi (f':=rad) (fun y hy => (clockD hy).hasDerivWithinAt) clockInj] at i
  refine i.congr_fun ?_ measurableSet_Ioi
  intro y hy
  simp only [abs_of_pos (radPos hy),smul_eq_mul]
lemma clockEq (f:ℝ → ℝ) :
    (∫ y in Ioi (0:ℝ),rad y * f (clock y)) = ∫ v in Ioi (0:ℝ),f v:=by
  conv_rhs => rw [← clockRange,integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
    (f':=rad) (fun y hy => (clockD hy).hasDerivWithinAt) clockInj]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro y hy
  simp only [abs_of_pos (radPos hy),smul_eq_mul]
lemma wtInt (hi:8 ≤ n) :
    IntegrableOn (wt n) (Ioi (0:ℝ)) ∧ (∫ y in Ioi (0:ℝ),wt n y) = constantC n :=
  ⟨clockInt (baseCharge hi).1,(clockEq _).trans (baseCharge hi).2⟩
lemma wtNonneg (hi:8 ≤ n) (z:0 < y):0 ≤ wt n y :=
  mul_nonneg (radPos z).le (Wpos hi (clockPos z))
lemma wtMix (hi:8 ≤ n) (s:ℝ) :
    IntegrableOn (fun y => wt n y * kernel y s) (Ioi (0:ℝ)) ∧
    (∫ y in Ioi (0:ℝ),wt n y * kernel y s) = constantC n * shape (initial n) s:=by
  have k:=initialLaw hi
  have m (v:ℝ):W n v = constantC n * initial n v:=by
    rw [initial,mul_div_cancel₀ _ (constantPos hi).ne']
  have a:IntegrableOn (fun v => W n v * freq (t v) s) (Ioi (0:ℝ)):=by
    simp_rw [m,mul_assoc]
    exact (k.meanInt s).const_mul _
  have e:(fun y => wt n y * kernel y s) =ᵐ[volume.restrict (Ioi (0:ℝ))]
      (fun y => rad y * (W n (clock y) * freq (t (clock y)) s)):=by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    rw [wt,kernel,clockT hy,mul_assoc]
  refine ⟨(clockInt a).congr e.symm,?_⟩
  rw [integral_congr_ae e,clockEq (fun v => W n v * freq (t v) s)]
  simp_rw [m,mul_assoc]
  rw [integral_const_mul]
  rfl
lemma amtMass:(∫ y in Ioi (0:ℝ),amt y) = Real.log 2:=by
  have e:=Profile.unitInt
  rw [intervalIntegral.integral_of_le zero_le_one,integral_Ioc_eq_integral_Ioo,
    ← radRange,integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
    (f':=inc) (fun x _ => (radD x).hasDerivWithinAt) radMono.injOn] at e
  refine Eq.trans ?_ e
  apply setIntegral_congr_fun measurableSet_Ioi
  intro y hy
  simp only [abs_of_pos (incPos hy),smul_eq_mul]
  have u:=radPos hy
  rw [incAmt]
  field_simp
end Bose
end Tang
end
section
namespace Tang
open Tang.Path Logistic Exposure Window
namespace Bose
variable {x y a b c h s v:ℝ}
open Mean Mellin
variable {n:ℕ}
noncomputable def tailR (h a:ℝ):=(a^(-h)-a)/(1-a)
lemma tailRpos (p:0 ≤ h) (z:0 < a) (b:a < 1):0 < tailR h a:=by
  have j:=Real.one_le_rpow_of_pos_of_le_one_of_nonpos z b.le (neg_nonpos.mpr p)
  exact div_pos (sub_pos.mpr (b.trans_le j)) (sub_pos.mpr b)
lemma tailRdec (p:0 ≤ h) (z:0 < a) (m:a ≤ b) (l:b < 1) :
    tailR h b ≤ tailR h a:=by
  let v:=(1-b)/(1-a)
  let w:=(b-a)/(1-a)
  have u:=z.trans_le m
  have t:=sub_pos.mpr (m.trans_lt l)
  have e:0 ≤ v:=div_nonneg (sub_nonneg.mpr l.le) t.le
  have f:0 ≤ w:=div_nonneg (sub_nonneg.mpr m) t.le
  have d:v+w=1:=by unfold v w;field_simp;ring
  have j:=strictConcaveOn_log_Ioi.concaveOn.2 (show a ∈ Ioi (0:ℝ) from z)
    (show (1:ℝ) ∈ Ioi (0:ℝ) from mem_Ioi.mpr zero_lt_one) e f d
  simp only [smul_eq_mul,Real.log_one,mul_zero,add_zero,mul_one] at j
  rw [show v*a+w=b by unfold v w;field_simp;ring] at j
  have g:=convexOn_exp.2 (Set.mem_univ (Real.log a * -h)) (Set.mem_univ (0:ℝ)) e f d
  simp only [smul_eq_mul,mul_zero,add_zero,Real.exp_zero,mul_one] at g
  have q:=Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_right j (neg_nonpos.mpr p))
  rw [mul_assoc] at q
  have bnd:=q.trans g
  rw [tailR,tailR,Real.rpow_def_of_pos z,Real.rpow_def_of_pos u,
    div_le_div_iff₀ (sub_pos.mpr l) t]
  unfold v w at bnd
  field_simp at bnd
  ring_nf at bnd ⊢
  linarith
lemma rootEq (z:0 < y) (n:ℕ) :
    rad y * rayWeight (exponent n) (t (clock y)) = rad y ^ (-(n:ℝ)⁻¹):=by
  have u:=radPos z
  rw [clockT z,rayWeight,Real.rpow_def_of_pos (sq_pos_of_pos u),Real.log_pow,
    Real.rpow_def_of_pos u,exponent]
  push_cast
  conv_lhs => lhs; rw [← Real.exp_log u]
  rw [← Real.exp_add]
  ring_nf
lemma wtEq (z:0 < y) (n:ℕ) :
    wt n y = 2 * sigma n * amt y * (slow n (clock y) * tailR (n:ℝ)⁻¹ (rad y)):=by
  have m:2*amt y = 1-rad y:=by
    have k:=upos y
    rw [amt,rad]
    field_simp
    ring
  have v:(1-rad y)*tailR (n:ℝ)⁻¹ (rad y) =
      rad y^(-(n:ℝ)⁻¹) - rad y:=mul_div_cancel₀ _ (sub_pos.mpr (radLt _)).ne'
  rw [wt,W,mul_right_comm (2:ℝ) (sigma n),m]
  linear_combination sigma n * slow n (clock y) * rootEq z n -
    sigma n * slow n (clock y) * v
lemma wtOrder (hi:8 ≤ n) (z:0 < x) (m:x ≤ y) :
    wt n y * amt x ≤ wt n x * amt y:=by
  have r:=wtEq (z.trans_le m) n
  have k:=endLaw hi
  have a:=radMono.monotoneOn z (z.trans_le m) m
  have b:clock x ≤ clock y:=by
    unfold clock
    exact neg_le_neg (Real.log_le_log (sub_pos.mpr (radI (z.trans_le m)).2)
      (sub_le_sub_left (pow_le_pow_left₀ (radPos z).le a 2) 1))
  have e:=mul_le_mul (Window.dec n b) (tailRdec k.low.le (radPos z) a (radLt y))
    (tailRpos k.low.le (radPos (z.trans_le m)) (radLt y)).le (slowPos _ _).le
  have h:0 ≤ 2 * sigma n * amt x * amt y :=
    mul_nonneg (mul_nonneg (mul_nonneg zero_le_two (sig hi).le) (amtPos x).le) (amtPos y).le
  rw [r,wtEq z]
  linarith [mul_le_mul_of_nonneg_left e h]
end Bose
end Tang
end
section
namespace Tang
open Tang.Path Logistic Exposure Window
namespace Bose
variable {x y a b c h s v:ℝ}
open Mean Mellin
variable {n:ℕ}
open Profile
lemma kernelMono (z:0 < x) (m:x ≤ y) (s:ℝ):kernel x s ≤ kernel y s:=by
  have q:=radI z
  have r:=radI (z.trans_le m)
  have v:=pow_le_pow_left₀ (radPos z).le (radMono.monotoneOn z (z.trans_le m) m) 2
  have j:=pow_le_pow_left₀ (sub_pos.mpr r.2).le (sub_le_sub_left v 1) 2
  have a:0 < rad x^2:=sq_pos_of_pos (radPos z)
  have b:=a.trans_le v
  rw [kernel,kernel,freq,freq,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith [mul_le_mul_of_nonneg_right (mul_le_mul v j (sq_nonneg _) b.le)
    (Real.exp_pos (2*s)).le]
lemma kernelCross (hi:8 ≤ n) (s:ℝ) (hx:0 < x) (hy:0 < y) :
    amt x * (wt n y * kernel y s) - wt n x * (amt y * kernel y s) ≤
      amt x * kernel x s * wt n y - wt n x * kernel x s * amt y:=by
  rcases le_total x y with a|a
  · linarith [mul_nonneg (sub_nonneg.mpr (wtOrder hi hx a))
      (sub_nonneg.mpr (kernelMono hx a s))]
  linarith [mul_nonneg (sub_nonneg.mpr (wtOrder hi hy a))
    (sub_nonneg.mpr (kernelMono hy a s))]
lemma flatFiber (hi:8 ≤ n) (s:ℝ) (hx:0 < x) :
    amt x * (constantC n * shape (initial n) s) - wt n x * (Real.log 2 * B s) ≤
      amt x * kernel x s * constantC n - wt n x * kernel x s * Real.log 2:=by
  have i:=wtMix hi s
  have j:=mixInt s
  have e:=setIntegral_mono_on
    (((i.1.const_mul (amt x)).sub (j.const_mul (wt n x))))
    ((((wtInt hi).1.const_mul (amt x*kernel x s)).sub (amtInt.const_mul (wt n x*kernel x s))))
    measurableSet_Ioi (fun y h => kernelCross hi s hx h)
  simp only [Pi.sub_apply] at e
  rw [integral_sub (i.1.const_mul _) (j.const_mul _),
    integral_sub ((wtInt hi).1.const_mul _) (amtInt.const_mul _)] at e
  simp only [integral_const_mul,i.2,mixEq,(wtInt hi).2,amtMass] at e
  exact e
lemma flatShape (hi:8 ≤ n) (s:ℝ):shape (initial n) s ≤ B s:=by
  have w:=wtInt hi
  have q:=wtMix hi s
  have e:=setIntegral_mono_on
    ((amtInt.mul_const (constantC n * shape (initial n) s)).sub
      (w.1.mul_const (Real.log 2 * B s)))
    (((mixInt s).mul_const (constantC n)).sub (q.1.mul_const (Real.log 2)))
    measurableSet_Ioi (fun _ h => flatFiber hi s h)
  simp only [Pi.sub_apply] at e
  rw [integral_sub (amtInt.mul_const _) (w.1.mul_const _),
    integral_sub ((mixInt s).mul_const _) (q.1.mul_const _)] at e
  simp only [integral_mul_const,w.2,q.2,mixEq,amtMass] at e
  apply le_of_mul_le_mul_left _ (mul_pos (constantPos hi) (Real.log_pos (by norm_num:(1:ℝ)<2)))
  linarith
end Bose
end Tang
end
section
namespace Tang
open Tang.Path Logistic Exposure Window
namespace Bose
variable {x y a b c h s v:ℝ}
open Mean Mellin
variable {n:ℕ}
noncomputable def quotient (h a:ℝ):=(1-a^(1+h))/(1-a)
lemma quotientEq (z:0 < a) (h:ℝ) :
    tailR h a = Real.exp (-h*Real.log a) * quotient h a:=by
  have g:a ^ (1+h) = a * a^h:=by rw [Real.rpow_add z,Real.rpow_one]
  rw [tailR,quotient,g,mul_comm (-h),← Real.rpow_def_of_pos z,
    Real.rpow_neg z.le]
  have v:=Real.rpow_pos_of_pos z h
  rw [← mul_div_assoc]
  congr 1
  field_simp
lemma wtPlace (z:0 < y) (n:ℕ) :
    wt n y = 2*sigma n*amt y*
      (Real.exp ((n:ℝ)⁻¹*(-place y)) * quotient (n:ℝ)⁻¹ (rad y)):=by
  rw [wtEq z,quotientEq (radPos z),slow,← mul_assoc (Real.exp _),
    ← Real.exp_add,place]
  ring_nf
lemma quotientUp (p:0 < a) (q:a < 1) (t:0 ≤ h):quotient h a ≤ 1+h:=by
  have d:=one_add_mul_self_le_rpow_one_add
    (show -1 ≤ a-1 by linarith) (show 1 ≤ 1+h by linarith)
  rw [show 1+(a-1)=a by ring] at d
  rw [quotient,div_le_iff₀ (sub_pos.mpr q)]
  linarith
lemma quotientInt (a:ℝ) (t:0 ≤ h) :
    (∫ x in a..1,x^h) = (1-a^(1+h))/(1+h):=by
  have m:=integral_rpow (a:=a) (b:=1) (r:=h)
    (Or.inl (show (-1:ℝ) < h by linarith))
  rw [Real.one_rpow,add_comm h] at m
  exact m
end Bose
end Tang
end
section
namespace Tang
open Tang.Path Logistic Exposure Window
namespace Bose
variable {x y a b c h s v:ℝ}
open Mean Mellin
variable {n:ℕ}
lemma radialLog (z:0 < y) :
    -(u y)*(1-rad y) ≤ ∫ x in rad y..1,Real.log x:=by
  have q:=hypLow (upos y) (ult z)
  have i:=upos y
  have j:=sub_pos.mpr (ult z)
  have m:Real.log (rad y) ≤ -2*u y:=by
    rw [rad,Real.log_div j.ne' (by positivity)]
    unfold hyp at q
    linarith
  rw [integral_log,Real.log_one]
  have d:(rad y)*(2*u y) = (1-rad y)*(1-u y):=by
    rw [rad];field_simp;ring
  linarith [mul_le_mul_of_nonneg_left m (radPos z).le]
lemma penBound (z:0 < y):place y + u y ≤ pen y:=by
  rw [placeBound z,pen,rebate]
  linarith [Real.log_le_sub_one_of_pos (sub_pos.mpr (sqLt (upos y) (ult z)))]
lemma tangent (h t x:ℝ) (p:0 < x) :
    (1 + h*(t+0.76)) + h*Real.log x ≤
    Real.exp (h*(t+0.76)) * x^h:=by
  rw [Real.rpow_def_of_pos p,← Real.exp_add]
  linarith [Real.add_one_le_exp (h*(t+0.76)+Real.log x*h)]
lemma tangentMean (z:0 < y) (l:0 ≤ h) (a:ℝ) :
    (1 + h*(a+0.76-u y)) * (1-rad y) ≤
    Real.exp (h*(a+0.76)) * ((1-(rad y)^(1+h))/(1+h)):=by
  have t:=radLt y
  have b:=radPos z
  have w:ContinuousOn (fun x:ℝ => x^h) (uIcc (rad y) 1):=by
    rw [uIcc_of_le t.le]
    intro v p
    exact (continuousAt_id.rpow_const (Or.inl (b.trans_le p.1).ne')).continuousWithinAt
  have k:=(intervalIntegral.intervalIntegrable_log' (a:=rad y) (b:=1)).const_mul h
  have e:=intervalIntegral.integral_mono_on t.le
    ((intervalIntegrable_const (c:=1+h*(a+0.76))).add k)
    (w.intervalIntegrable.const_mul (Real.exp (h*(a+0.76))))
    (fun x p => tangent h a x (b.trans_le p.1))
  rw [intervalIntegral.integral_add intervalIntegrable_const k,intervalIntegral.integral_const,
    smul_eq_mul,intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
    quotientInt _ l] at e
  linarith [mul_le_mul_of_nonneg_left (radialLog z) l]
lemma tangentLower (z:0 < y) (l:0 ≤ h) (s:ℝ) :
    Real.exp (-0.76*h) * (1+h) * (1+h*(s+0.76-pen y)) ≤
    Real.exp (h*(s-place y)) * quotient h (rad y):=by
  have d:=tangentMean z l (s-place y)
  have a:0 < 1+h:=by positivity
  have b:=sub_pos.mpr (radLt y)
  have q:(1+h*(s+0.76-pen y)) * (1-rad y) ≤
      Real.exp (h*(s-place y+0.76)) * ((1-(rad y)^(1+h))/(1+h)) :=
    (mul_le_mul_of_nonneg_right (add_le_add_right
      (mul_le_mul_of_nonneg_left (by linarith [penBound z] :
        s+0.76-pen y ≤ s-place y+0.76-u y) l) 1) b.le).trans d
  rw [quotient,← mul_div_assoc,le_div_iff₀ b]
  rw [← mul_div_assoc,le_div_iff₀ a] at q
  have m:=mul_le_mul_of_nonneg_left q (Real.exp_pos (-0.76*h)).le
  rw [← mul_assoc (Real.exp _) (Real.exp _),← Real.exp_add,
    show -0.76*h+h*(s-place y+0.76)=h*(s-place y) by ring] at m
  linarith
end Bose
end Tang
end
section
namespace Tang
open Tang.Path Logistic Exposure Window
namespace Bose
variable {x y a b c h s v:ℝ}
open Mean Mellin
variable {n:ℕ}
noncomputable def pulse (h x:ℝ):=Real.exp ((1-h)*x)/(1+Real.exp (2*x))
noncomputable def lap (h s y:ℝ):=speed y * pulse h (place y - s)
noncomputable def bias (y:ℝ):=rad y^2 / ((1+rad y)*(1+rad y^2))
lemma pulseInt (l:0 ≤ h) (q:h < 1) :
    Integrable (pulse h) ∧ (∫ x,pulse h x) =
      π / Real.sin ((1-h)/2 * π) / 2:=by
  have k:0 < (1-h)/2:=by linarith
  have m:0 < 1-(1-h)/2:=by linarith
  have i:=betaInt k m
  have j:=betaValue k m
  have b:(1-h)/2+(1-(1-h)/2)=1:=by ring
  rw [b,Real.Gamma_one,Real.Gamma_mul_Gamma_one_sub] at j
  simp only [show 2*((1-h)/2)=1-h by ring,b,Real.rpow_one] at i j
  refine ⟨i,j.trans ?_⟩
  rw [mul_one,mul_comm π ((1-h)/2)]
lemma lapInt (l:0 ≤ h) (q:h < 1) (s:ℝ) :
    IntegrableOn (lap h s) (Ioi 0) ∧
    (∫ y in Ioi (0:ℝ),lap h s y) = π / Real.sin ((1-h)/2 * π) / 2:=by
  have d (y:ℝ) (e:y ∈ Ioi (0:ℝ)):=(placeD e).hasDerivWithinAt (s:=Ioi (0:ℝ))
  let f (x:ℝ):=pulse h (x-s)
  have k:IntegrableOn f (place '' Ioi (0:ℝ)):=(pulseInt l q).1.comp_sub_right s |>.integrableOn
  have m:(∫ y in place '' Ioi (0:ℝ),f y) = π / Real.sin ((1-h)/2 * π) / 2:=by
    rw [placeRange,setIntegral_univ]
    unfold f
    rw [integral_sub_right_eq_self,(pulseInt l q).2]
  rw [integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi d placeInj] at k
  rw [integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi d placeInj] at m
  have e:(fun y => |speed y| • f (place y)) =ᵐ[volume.restrict (Ioi (0:ℝ))]
      lap h s:=by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    rw [abs_of_pos (speedPos hy),smul_eq_mul]
    rfl
  exact ⟨k.congr e,(integral_congr_ae e.symm).trans m⟩
lemma lapBalance (hi:8 ≤ n) (s:ℝ) :
    IntegrableOn (fun y => sigma n * lap (n:ℝ)⁻¹ s y - lap 0 s y) (Ioi (0:ℝ)) ∧
    (∫ y in Ioi (0:ℝ),sigma n * lap (n:ℝ)⁻¹ s y - lap 0 s y) = 0:=by
  have k:=endLaw hi
  have i:=lapInt k.low.le k.high s
  have j:=lapInt le_rfl zero_lt_one s
  have m:0 < sigma n:=sig hi
  refine ⟨(i.1.const_mul _).sub j.1,?_⟩
  rw [integral_sub (i.1.const_mul _) j.1,integral_const_mul,i.2,j.2,
    show Real.sin ((1-(n:ℝ)⁻¹)/2*π) = sigma n by rfl,
    show ((1-(0:ℝ))/2*π)=π/2 by ring,Real.sin_pi_div_two]
  field_simp
  ring
lemma biasMono (z:0 < x) (m:x ≤ y):bias x ≤ bias y:=by
  have a:=radPos z
  have b:=radPos (z.trans_le m)
  have j:=radMono.monotoneOn z (z.trans_le m) m
  rw [bias,bias,div_le_div_iff₀ (by positivity) (by positivity)]
  have t:rad x*rad y ≤ 1 :=
    (mul_le_of_le_one_right a.le (radLt y).le).trans (radLt x).le
  have q:0 ≤ rad x+rad y+rad x*rad y-rad x^2*rad y^2 :=
    by linarith [mul_le_of_le_one_right (mul_pos a b).le t]
  linarith [mul_nonneg (sub_nonneg.mpr j) q]
end Bose
end Tang
end
section
namespace Tang
open Tang.Path Logistic Exposure Window
namespace Bose
variable {x y a b c h s v:ℝ}
open Mean Mellin
variable {n:ℕ}
lemma lap0Sign (z:0 < y) (s:ℝ):0 < lap 0 s y :=
  mul_pos (speedPos z) (by unfold pulse;positivity)
lemma lapEq (h s y:ℝ) :
    lap h s y = Real.exp (h*(s-place y)) * lap 0 s y:=by
  unfold lap pulse
  rw [mul_left_comm (Real.exp _),← mul_div_assoc (Real.exp _),← Real.exp_add]
  ring_nf
lemma kernLap (z:0 < y) (s:ℝ) :
    amt y * kernel y s = Real.exp (-s)*bias y * lap 0 s y:=by
  have u:=radPos z
  have v:=sub_pos.mpr (radI z).2
  have a:amt y = (1-rad y)/2:=by
    rw [amt,rad]
    have k:=upos y
    field_simp
    ring
  have b:kernel y s = Real.exp (place y-s) * pulse 0 (place y-s):=by
    unfold kernel freq pulse
    rw [sub_zero,one_mul,two_mul (place y-s),Real.exp_add,Real.exp_sub,placeExp z,
      show Real.exp (2*s)=Real.exp s * Real.exp s by rw [two_mul,Real.exp_add]]
    have m:0 < Real.exp s:=Real.exp_pos _
    field_simp
    ring
  rw [b,a,lap,bias,speed,Real.exp_sub,placeExp z,Real.exp_neg,
    show 1-rad y^2=(1-rad y)*(1+rad y) by ring]
  have k:=sub_pos.mpr (radLt y)
  field_simp
lemma lapCut (hi:8 ≤ n) (s:ℝ) :
    ∃ a:ℝ,0 < a ∧
    ∀ y:ℝ,0 < y →
      bias y * (sigma n * lap (n:ℝ)⁻¹ s y - lap 0 s y) ≤
        bias a * (sigma n * lap (n:ℝ)⁻¹ s y - lap 0 s y):=by
  have k:=endLaw hi
  have z:0 < sigma n:=sig hi
  have q:s + Real.log (sigma n)/(n:ℝ)⁻¹ ∈ place '' Ioi (0:ℝ) :=
    placeRange.symm ▸ Set.mem_univ _
  obtain ⟨a,ha,e⟩:=q
  refine ⟨a,ha,?_⟩
  intro y hy
  have b:MonotoneOn place (Ioi (0:ℝ)) :=
    (strictMonoOn_of_deriv_pos (convex_Ioi _)
      (show ContinuousOn place (Ioi (0:ℝ)) from fun _ h =>
        (placeD h).continuousAt.continuousWithinAt) (fun x h => by
          rw [(placeD (interior_subset h)).deriv];exact speedPos (interior_subset h))).monotoneOn
  have d:Real.log (sigma n) + (n:ℝ)⁻¹*(s-place a) = 0:=by
    rw [e]
    have j:=k.low
    field_simp
    ring
  rw [lapEq (n:ℝ)⁻¹,← mul_assoc (sigma n) (Real.exp _)]
  have l (t:ℝ):sigma n*Real.exp t = Real.exp (Real.log (sigma n)+t) :=
    by rw [Real.exp_add,Real.exp_log z]
  rw [l]
  rcases le_total y a with r|r
  · apply mul_le_mul_of_nonneg_right (biasMono hy r)
    apply sub_nonneg.mpr
    apply le_mul_of_one_le_left (lap0Sign hy s).le
    rw [Real.one_le_exp_iff]
    linarith [mul_le_mul_of_nonneg_left (b hy ha r) k.low.le]
  apply mul_le_mul_of_nonpos_right (biasMono ha r)
  apply sub_nonpos.mpr
  apply mul_le_of_le_one_left (lap0Sign hy s).le
  rw [Real.exp_le_one_iff]
  linarith [mul_le_mul_of_nonneg_left (b ha hy r) k.low.le]
end Bose
end Tang
end
section
namespace Tang
open Tang.Path Logistic Exposure Window
namespace Bose
variable {x y a b c h s v:ℝ}
open Mean Mellin
variable {n:ℕ}
open Profile
noncomputable def rho (n:ℕ) :=
  2*Real.log 2 * (1+(n:ℝ)⁻¹) / constantC n
lemma rhoPos (hi:8 ≤ n):0 < rho n:=by
  have j:=constantPos hi
  have z:=Real.log_pos (by norm_num:(1:ℝ)<2)
  unfold rho
  positivity
lemma weightedEq (n:ℕ) (z:0 < y) (s:ℝ) :
    Real.exp ((n:ℝ)⁻¹*s) * (wt n y * kernel y s) =
      2*sigma n * ((Real.exp ((n:ℝ)⁻¹*(s-place y))*quotient (n:ℝ)⁻¹ (rad y)) *
        (amt y * kernel y s)):=by
  rw [wtPlace z,mul_sub,Real.exp_sub,mul_neg,Real.exp_neg]
  ring
lemma lapDelta (hi:8 ≤ n) (z:0 < y) (s:ℝ) :
    Real.exp ((n:ℝ)⁻¹*s) * (wt n y * kernel y s) - 2*(1+(n:ℝ)⁻¹)*(amt y*kernel y s) ≤
      2*(1+(n:ℝ)⁻¹)*Real.exp (-s) *
        (bias y * (sigma n * lap (n:ℝ)⁻¹ s y - lap 0 s y)):=by
  rw [weightedEq n z]
  have j:=quotientUp (radPos z) (radLt y) (endLaw hi).low.le
  have a:0 < sigma n:=sig hi
  have e:=mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left j (Real.exp_pos ((n:ℝ)⁻¹*(s-place y))).le)
      (mul_nonneg (amtPos y).le (kernelBound z s).1))
    (show 0 ≤ 2*sigma n by positivity)
  refine (sub_le_sub e le_rfl).trans_eq ?_
  rw [kernLap z,lapEq (n:ℝ)⁻¹]
  ring
lemma densityUp (hi:8 ≤ n) (s:ℝ) :
    Real.exp ((n:ℝ)⁻¹*s) * shape (initial n) s ≤ rho n * B s:=by
  obtain ⟨a,_,z⟩:=lapCut hi s
  have i:=wtMix hi s
  have b:= lapBalance hi s
  let r:=2*(1+(n:ℝ)⁻¹)*Real.exp (-s)
  have e:=setIntegral_mono_on
    (((i.1.const_mul (Real.exp ((n:ℝ)⁻¹*s))).sub
      ((mixInt s).const_mul (2*(1+(n:ℝ)⁻¹)))))
    (b.1.const_mul (r*bias a)) measurableSet_Ioi (by
      intro y hy
      exact (lapDelta hi hy s).trans ((mul_le_mul_of_nonneg_left (z y hy)
        (show 0 ≤ r by unfold r;positivity)).trans_eq (mul_assoc _ _ _).symm))
  simp only [Pi.sub_apply] at e
  rw [integral_sub (i.1.const_mul _) ((mixInt _).const_mul _),integral_const_mul,
    integral_const_mul,integral_const_mul,b.2,i.2,mixEq,mul_zero] at e
  rw [rho,div_mul_eq_mul_div,le_div_iff₀ (constantPos hi)]
  linarith
end Bose
end Tang
end
section
namespace Tang
open Tang.Path Logistic Exposure Window
namespace Bose
variable {x y a b c h s v:ℝ}
open Mean Mellin
variable {n:ℕ}
open Profile
noncomputable def panel (h s:ℝ) :=
  (1+h*(s+0.76))*(Real.log 2 * B s) - h*test pen s
noncomputable def factor (n:ℕ) :=
  2*sigma n*(Real.exp (-0.76*(n:ℝ)⁻¹)*(1+(n:ℝ)⁻¹))
lemma factorPos (hi:8 ≤ n):0 < factor n:=by
  have z:0 < sigma n:=sig hi
  unfold factor
  positivity
lemma pointDown (hi:8 ≤ n) (z:0 < y) (s:ℝ) :
    factor n * ((1+(n:ℝ)⁻¹*(s+0.76))*(amt y * kernel y s) -
      (n:ℝ)⁻¹ * (pen y * (amt y * kernel y s))) ≤
    Real.exp ((n:ℝ)⁻¹*s)*(wt n y * kernel y s):=by
  rw [weightedEq n z]
  have k:0 < sigma n:=sig hi
  have b:=mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (tangentLower z (endLaw hi).low.le s)
      (mul_nonneg (amtPos y).le (kernelBound z s).1))
    (show 0 ≤ 2*sigma n by positivity)
  exact le_trans (le_of_eq (by unfold factor;ring)) b
lemma densityDown (hi:8 ≤ n) (s:ℝ) :
    factor n * panel (n:ℝ)⁻¹ s ≤ constantC n *
      (Real.exp ((n:ℝ)⁻¹*s)*shape (initial n) s):=by
  have m:=wtMix hi s
  have i:=(mixInt s).const_mul (1+(n:ℝ)⁻¹*(s+0.76))
  have j:=(mixPenInt s).const_mul (n:ℝ)⁻¹
  have e:=setIntegral_mono_on ((i.sub j).const_mul (factor n))
    (m.1.const_mul (Real.exp ((n:ℝ)⁻¹*s))) measurableSet_Ioi (fun _ h => pointDown hi h s)
  simp only [Pi.sub_apply] at e
  rw [integral_const_mul,integral_sub i j,integral_const_mul,integral_const_mul,
    integral_const_mul,m.2,mixEq] at e
  rw [panel,test,mul_left_comm (constantC n) (Real.exp _)]
  exact e
lemma panelPrice (l:0 ≤ h) :
    IntegrableOn (fun s => tilt s * panel h s) (Ioi cut) ∧
    π^2/24 ≤ (∫ s in Ioi cut,tilt s * panel h s):=by
  have i:=mStarExact
  have j:=logPriceS i.1 i.2
  have k:=(i.1.const_mul 0.76)
  have e (s:ℝ):tilt s * panel h s =
      Real.log 2 * (tilt s * B s) +
        h * (Real.log 2 * (tilt s * B s*s + 0.76 * (tilt s * B s)) - tilt s * test pen s):=by
    unfold panel
    ring
  simp_rw [e]
  have b:IntegrableOn (fun s => Real.log 2*(tilt s * B s*s + 0.76*(tilt s*B s)) -
      tilt s*test pen s) (Ioi cut) :=
    ((j.1.fun_add k).const_mul _).sub penTest.1
  refine ⟨(i.1.const_mul _).add (b.const_mul h),?_⟩
  rw [integral_add (i.1.const_mul _) (b.const_mul h),integral_const_mul,integral_const_mul,
    integral_sub ((j.1.fun_add k).const_mul _) penTest.1,integral_const_mul,integral_add j.1 k,
    integral_const_mul,i.2]
  have v:=Real.log_pos (by norm_num:(1:ℝ)<2)
  have d:Real.log 2 * mStar = π^2/24:=by unfold mStar;field_simp
  rw [d]
  refine le_add_of_nonneg_right (mul_nonneg l ?_)
  linarith [mul_le_mul_of_nonneg_left j.2.1 v.le,penTest.2]
end Bose
end Tang
end
section
namespace Tang
open InnerProductSpace Tang.Path Logistic
open scoped RealInnerProductSpace
namespace Mean
variable {n:ℕ} {p:ℂ[X]} {F g:ℂ → ℂ} {h b v:ℝ} {w:ℝ → ℝ}
open Exposure Profile Bose
noncomputable def charge (n:ℕ) (s:ℝ) :=
  density (n:ℝ)⁻¹ s * shape (initial n) s
noncomputable def m1 (n:ℕ):=∫ s in Ioi cut,charge n s
noncomputable def M1 (n:ℕ) :=
  mStar * sigma n * rho n * Real.exp (-0.76*(n:ℝ)⁻¹)
noncomputable def M2 (n:ℕ):=0.149 * rho n
lemma chargeBounds (hi:8 ≤ n) (s:ℝ):charge n s ∈ Icc (0:ℝ) (rho n*(tilt s*B s)):=by
  have k:=initialLaw hi
  exact ⟨mul_nonneg (densNN _ _) (k.shapeBound _).1,
    by unfold charge density; linarith [mul_le_mul_of_nonneg_left (densityUp hi s) (tiltLow s)]⟩
lemma chargeInt (hi:8 ≤ n):IntegrableOn (charge n) (Ioi cut):=by
  have c:Continuous (density (n:ℝ)⁻¹):=by unfold density tilt;fun_prop
  have m:=c.measurable.mul (initialLaw hi).shapeMeas
  refine (mStarExact.1.const_mul (rho n)).mono' m.aestronglyMeasurable ?_
  filter_upwards with s
  rw [Real.norm_of_nonneg (chargeBounds hi s).1]
  exact (chargeBounds hi s).2
lemma m1Lower (hi:8 ≤ n):M1 n ≤ m1 n:=by
  have p:=panelPrice (endLaw hi).low.le
  have j:=setIntegral_mono_on (p.1.const_mul (factor n)) ((chargeInt hi).const_mul (constantC n))
    measurableSet_Ioi (by
      intro s hs
      unfold charge density
      linarith [mul_le_mul_of_nonneg_left (densityDown hi s) (tiltLow s)])
  rw [integral_const_mul,integral_const_mul] at j
  have m:=constantPos hi
  apply le_of_mul_le_mul_left _ m
  refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_left p.2 (factorPos hi).le).trans j)
  have w:=Real.log_pos (by norm_num:(1:ℝ)<2)
  unfold M1 mStar Bose.factor rho
  field_simp
lemma normJ (hi:8 ≤ n):‖J n‖^2 ≤ M2 n:=by
  have k:=initialLaw hi
  have a:=rhoPos hi
  have w:IntegrableOn (fun s => density (n:ℝ)⁻¹ s*shape (initial n) s^2) (Ioi cut) :=
    (weightInt _ _).mp k.shapeLp.integrable_sq
  rw [J,k.normIdentity,weightIntegral,M2]
  have e:=mul_le_mul_of_nonneg_right sqPrice.2 a.le
  rw [← integral_mul_const] at e
  refine (integral_mono w (sqPrice.1.mul_const _) ?_).trans e
  intro s
  have q:=chargeBounds hi s
  have z:=mul_le_mul q.2 (flatShape hi s) (k.shapeBound s).1 (q.1.trans q.2)
  unfold charge at z
  linarith
lemma pairJ {f:ℝ → ℝ} (hi:8 ≤ n) (u:Law (n:ℝ)⁻¹ f) :
    ⟪J n,blend (n:ℝ)⁻¹ f⟫_ℝ = ∫ s in Ioi cut,charge n s * shape f s :=
  innerShift (initialLaw hi) u
lemma intPairJ {f:ℝ → ℝ} (hi:8 ≤ n) (u:Law (n:ℝ)⁻¹ f) :
    IntegrableOn (fun s => charge n s * shape f s) (Ioi cut):=by
  have e:Integrable (fun s => shape (initial n) s * shape f s) (weight (n:ℝ)⁻¹) :=
    (initialLaw hi).shapeLp.integrable_mul u.shapeLp
  rw [weightInt] at e
  simp only [charge,mul_assoc]
  exact e
lemma pairJBounds {f:ℝ → ℝ} (hi:8 ≤ n) (u:Law (n:ℝ)⁻¹ f) :
    ⟪J n,blend (n:ℝ)⁻¹ f⟫_ℝ ∈ Icc (0:ℝ) (m1 n):=by
  rw [pairJ hi u,m1]
  exact ⟨integral_nonneg fun _ => mul_nonneg (chargeBounds hi _).1 (u.shapeBound _).1,
    integral_mono (intPairJ hi u) (chargeInt hi) fun s =>
      mul_le_of_le_one_right (chargeBounds hi _).1 (u.shapeBound _).2⟩
end Mean
end Tang
end
section
namespace Tang
open InnerProductSpace Tang.Path Logistic
open scoped RealInnerProductSpace
namespace Mean
variable {n:ℕ} {p:ℂ[X]} {F g:ℂ → ℂ} {h b v:ℝ} {w:ℝ → ℝ}
open Exposure Profile Bose Window
noncomputable def loss (n:ℕ) (v:ℝ):=0.703 * rho n / dur n v
lemma deficit (hi:8 ≤ n) (p:0 < v) {s:ℝ} (q:cut < s) :
    1-shape (preWeight n v) s ≤ reach s / dur n v:=by
  have k:=preWeightLaw hi p
  have d:=durPos hi p
  have b:(∫ y in Ioi (0:ℝ),preWeight n v y * (1-freq (t y) s)) =
      1-shape (preWeight n v) s:=by
    simp_rw [mul_sub,mul_one]
    rw [integral_sub k.integrable (k.meanInt s),k.one]
    rfl
  rw [← b,← (expected q).2,← integral_div]
  have j:IntegrableOn (fun y => preWeight n v y * (1-freq (t y) s)) (Ioi (0:ℝ)):=by
    simp_rw [mul_sub,mul_one]
    exact k.integrable.sub (k.meanInt s)
  refine setIntegral_mono_on j ((expected q).1.div_const _) measurableSet_Ioi ?_
  intro y hy
  rw [preWeight,div_mul_eq_mul_div]
  refine div_le_div_of_nonneg_right (mul_le_of_le_one_left
    (sub_nonneg.mpr (freqIcc (tMem (le_of_lt hy)) s).2) ?_) d.le
  by_cases z:y ∈ Ioc 0 v
  · rw [indicator_of_mem z]
    exact (dec n z.1.le).trans (by simp [slow])
  rw [indicator_of_notMem z]
  exact zero_le_one
lemma crossInitial (hi:8 ≤ n) (p:0 < v) :
    m1 n - loss n v ≤ ⟪A n v,J n⟫_ℝ:=by
  have k:=preWeightLaw hi p
  have d:=durPos hi p
  have w:=crossPrice mStarExact.1 mStarExact.2
  have j:=div_nonneg (rhoPos hi).le d.le
  have e:=setIntegral_mono_on ((chargeInt hi).fun_sub (intPairJ hi k))
    (w.1.const_mul (rho n/dur n v)) measurableSet_Ioi (by
      intro s hs
      have a:=chargeBounds hi s
      have z:=mul_le_mul a.2 (deficit hi p hs) (sub_nonneg.mpr (k.shapeBound s).2)
        (a.1.trans a.2)
      exact le_trans (le_of_eq (by ring)) (z.trans_eq (by ring)))
  rw [integral_sub (chargeInt hi) (intPairJ hi k),integral_const_mul] at e
  have l:=e.trans (mul_le_mul_of_nonneg_left w.2 j)
  rw [A,real_inner_comm,pairJ hi k,m1,loss]
  rw [show 0.703*rho n/dur n v=rho n/dur n v*0.703 by ring]
  linarith
noncomputable def K (n:ℕ) (v l b:ℝ) :=
  U n v + (1+l-b)^2*M2 n + b^2 * (nu (n:ℝ)⁻¹ * (n+offset)) -
    2*(1+l-b)*((1-b)*M1 n-loss n v) - 2*b*L n v
lemma comboUpper (hi:8 ≤ n) (p:0 < v) {l:ℝ}
    (q:0 ≤ l) (r:0 ≤ b) (s:b ≤ 1) :
    ‖combination n v l b‖^2 ≤ K n v l b:=by
  have j:⟪J n,Aend n⟫_ℝ ≤ m1 n:=(pairJBounds hi (endLaw hi)).2
  have d:0 ≤ 1+l-b:=by linarith
  have e:(1-b)*M1 n-loss n v ≤ ⟪A n v,J n⟫_ℝ - b*⟪J n,Aend n⟫_ℝ:=by
    linarith [mul_le_mul_of_nonneg_left j r,
      mul_le_mul_of_nonneg_left (m1Lower hi) (sub_nonneg.mpr s),crossInitial hi p]
  rw [comboNorm,K]
  exact sub_le_sub
    (sub_le_sub (add_le_add
        (add_le_add (aUpper hi p) (mul_le_mul_of_nonneg_left (normJ hi) (sq_nonneg _)))
        (mul_le_mul_of_nonneg_left (endUpperSq hi) (sq_nonneg _)))
      (mul_le_mul_of_nonneg_left e (by positivity)))
    (mul_le_mul_of_nonneg_left (crossFull hi p) (by positivity))
end Mean
end Tang
end
section
namespace Tang
open InnerProductSpace Tang.Path Logistic
open scoped RealInnerProductSpace
namespace Mean
variable {n:ℕ} {p:ℂ[X]} {F g:ℂ → ℂ} {h b v:ℝ} {w:ℝ → ℝ}
open Bose
noncomputable def xMean (n:ℕ) (g:ℂ → ℂ) (v:ℝ) :=
  avg (preWeight n v) (x n g)
noncomputable def xSq (n:ℕ) (g:ℂ → ℂ) (v:ℝ) :=
  pay n (x n g) 0 v / dur n v
noncomputable def H (n:ℕ) (g:ℂ → ℂ) :=
  (kappa n g - angular n g) * D0
noncomputable def VC (n:ℕ) (v:ℝ) :=
  V n v - 2*(M1 n - loss n v) + M2 n
lemma Hpos (S:Spin n p F g):0 < H n g:=by
  obtain ⟨u,b,_⟩:=existsControl S
  exact mul_pos ((sq_nonneg _).trans_lt b) (by unfold D0;positivity)
lemma intXV (S:Spin n p F g) (_z:0 < v) :
    IntegrableOn (fun y => preWeight n v y * x n g y^2) (Ioi (0:ℝ)):=by
  unfold preWeight
  simp_rw [div_mul_eq_mul_div,← indicator_mul_left _ _ (fun y => x n g y^2)]
  exact (S.xPath.1.indicator measurableSet_Ioc).div_const _
lemma variancePoint (S:Spin n p F g) (z:0 < v) :
    (x n g v - baseMean n g)^2 ≤ H n g *
      (‖I (n:ℝ)⁻¹ (t v)‖^2 - 2 * ⟪J n,I (n:ℝ)⁻¹ (t v)⟫_ℝ + ‖J n‖^2):=by
  obtain ⟨u,b,e⟩:=existsControl S
  have d:x n g v - baseMean n g = scale * ⟪u,I (n:ℝ)⁻¹ (t v) - J n⟫_ℝ:=by
    rw [baseMean,e v z.le,((initialLaw S.high).apply e).2,J,inner_sub_right]
    ring
  have m:=testBound (r:=I (n:ℝ)⁻¹ (t v)-J n) b.le
  rw [d]
  refine m.trans_eq ?_
  rw [norm_sub_sq_real,real_inner_comm (I _ _),H]
lemma varianceAvg (S:Spin n p F g) (z:0 < v) :
    xSq n g v ≤ baseMean n g^2 + 2 * baseMean n g * (xMean n g v-baseMean n g) +
      H n g * (avg (preWeight n v) (fun y => ‖I (n:ℝ)⁻¹ (t y)‖^2) -
        2 * ⟪J n,A n v⟫_ℝ + ‖J n‖^2):=by
  obtain ⟨u,_,e⟩:=existsControl S
  let k:=preWeightLaw S.high z
  have a:=(k.apply e).1
  have i:=intXV S z
  have j:=diagInt S.high z
  have r:=k.intPair (J n)
  let μ:=baseMean n g
  have b:IntegrableOn (fun y => preWeight n v y*x n g y^2 -
      2*μ*(preWeight n v y*x n g y)) (Ioi (0:ℝ)) :=
    i.sub (a.const_mul _)
  have d:IntegrableOn (fun y => preWeight n v y*‖I (n:ℝ)⁻¹ (t y)‖^2 -
      2 * (preWeight n v y * ⟪J n,I (n:ℝ)⁻¹ (t y)⟫_ℝ)) (Ioi (0:ℝ)) :=
    j.sub (r.const_mul _)
  have q:=setIntegral_mono_on (b.fun_add (k.integrable.mul_const (μ^2)))
    ((d.fun_add (k.integrable.mul_const (‖J n‖^2))).const_mul (H n g)) measurableSet_Ioi
    (by
      intro y hy
      unfold μ
      linarith [mul_le_mul_of_nonneg_left (variancePoint S hy) (k.nn y hy)])
  rw [integral_add b (k.integrable.mul_const _),integral_const_mul,integral_add d
    (k.integrable.mul_const _),integral_sub i (a.const_mul _),integral_sub j (r.const_mul _),
    integral_const_mul,integral_const_mul,integral_mul_const,integral_mul_const,k.one] at q
  have s:xSq n g v = avg (preWeight n v) (fun y => x n g y ^ 2) :=
    (meanPrefix n z.le _).symm
  rw [s,xMean,A,← k.pair (J n)]
  unfold μ at q
  unfold avg
  linarith
lemma coreBound (S:Spin n p F g) (z:0 < v) :
    xSq n g v ≤ baseMean n g^2 + 2 * baseMean n g * (xMean n g v-baseMean n g) +
      H n g * VC n v:=by
  refine (varianceAvg S z).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (Hpos S).le))
  rw [VC,real_inner_comm (A n v)]
  linarith [traceUpper S.high z,crossInitial S.high z,m1Lower S.high,normJ S.high]
end Mean
end Tang
end
section
namespace Tang
open InnerProductSpace Tang.Path Logistic
open scoped RealInnerProductSpace
namespace Mean
variable {n:ℕ} {p:ℂ[X]} {F g:ℂ → ℂ} {h b v:ℝ} {w:ℝ → ℝ}
variable {l M Z d:ℝ}
lemma μLower (S:Spin n p F g) :
    (g 0).re - √(H n g * M2 n) ≤ baseMean n g:=by
  have z:=(abs_le.mp (initialDistance S)).2
  have u:=Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (normJ S.high) (Hpos S).le)
  unfold H at *
  linarith
lemma meanDistance (S:Spin n p F g) (z:0 < v) :
    |xMean n g v-baseMean n g| ≤ √(H n g * K n v 0 0):=by
  refine (absMean S z).trans (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left ?_ (Hpos S).le))
  simpa only [combination,add_zero,sub_zero,one_smul,zero_smul] using
    comboUpper S.high z (l:=0) (b:=0) le_rfl le_rfl zero_le_one
lemma meanSigned (S:Spin n p F g) (z:0 < v)
    (hl:0 ≤ l) (hb:b ∈ Icc (0:ℝ) 1) (hd:d ≤ (g 0).re - baseMean n g)
    (hz:avg (endw n) (x n g) ≤ Z) :
    xMean n g v ≤ (1-b)*baseMean n g + √(H n g * K n v l b) - l*d + b*Z:=by
  have m:=dualMean S z l b
  have c:=Real.sqrt_le_sqrt
    (mul_le_mul_of_nonneg_left (comboUpper S.high z hl hb.1 hb.2) (Hpos S).le)
  unfold xMean
  unfold H at *
  linarith [mul_le_mul_of_nonneg_left hz hb.1,mul_le_mul_of_nonneg_left hd hl]
lemma absoluteMean (S:Spin n p F g) (z:0 < v)
    (hl:0 ≤ l) (hb:b ∈ Icc (0:ℝ) 1) (hd:d ≤ (g 0).re-baseMean n g)
    (hz:avg (endw n) (x n g) ≤ Z) (hm:|baseMean n g| ≤ M) :
    |xMean n g v| ≤
      max (M + √(H n g * K n v l b) - l*d + b*(Z-M))
      (√(H n g * K n v 0 0) + √(H n g * M2 n) - (g 0).re):=by
  have a:=(abs_le.mp (meanDistance S z)).1
  have r:=mul_le_mul_of_nonneg_left ((abs_le.mp hm).2) (sub_nonneg.mpr hb.2)
  rw [abs_le]
  constructor
  · refine (neg_le_neg (le_max_right _ _)).trans ?_
    linarith [μLower S]
  refine le_trans ?_ (le_max_left _ _)
  linarith [meanSigned S z hl hb hd hz]
lemma maxQuad {μ m a c:ℝ} (p:0 ≤ μ) (q:μ ≤ M) (u:0 ≤ a) (r:m ≤ (a+1)/2*μ+c) :
    μ^2 + 2*μ*(m-μ) ≤ max 0 (a*M^2 + 2*M*c):=by
  have b:=mul_le_mul_of_nonneg_left r p
  rcases le_total (a*μ+2*c) 0 with e|e
  · refine le_trans ?_ (le_max_left _ _)
    linarith [mul_nonpos_of_nonneg_of_nonpos p e]
  refine le_trans ?_ (le_max_right _ _)
  have l:=mul_le_mul q (add_le_add_left (mul_le_mul_of_nonneg_left q u) (2*c)) e (p.trans q)
  linarith
lemma signedEnergy (S:Spin n p F g) (z:0 < v)
    (hl:0 ≤ l) (hb:b ∈ Icc (0:ℝ) (1/2)) (hd:d ≤ (g 0).re-baseMean n g)
    (hz:avg (endw n) (x n g) ≤ Z) (hm:|baseMean n g| ≤ M)
    (hm0:0 ≤ baseMean n g ∨ l=0 ∧ b=0) :
    xSq n g v ≤
      max 0 (M^2+2*M*(√(H n g * K n v l b)-l*d+b*(Z-M))) + H n g*VC n v:=by
  refine (coreBound S z).trans (add_le_add ?_ le_rfl)
  rcases hm0 with pos|⟨rfl,rfl⟩
  · have e:=meanSigned S z hl ⟨hb.1,by linarith [hb.2]⟩ hd hz
    refine (maxQuad (a:=1-2*b) (m:=xMean n g v)
      (c:=√(H n g * K n v l b)-l*d+b*Z) pos (abs_le.mp hm).2
      (by linarith [hb.2]) (by linarith)).trans_eq ?_
    congr 1
    ring
  refine le_trans ?_ (le_max_right _ _)
  have b1:=meanDistance S z
  have j:=mul_le_mul hm b1 (abs_nonneg _) ((abs_nonneg _).trans hm)
  rw [← abs_mul] at j
  have k:=pow_le_pow_left₀ (abs_nonneg _) hm 2
  rw [sq_abs] at k
  linarith [(le_abs_self _).trans j]
end Mean
end Tang
end
section
namespace Tang
open Tang.Path Logistic Exposure
namespace Vary
variable {V k h x y v s:ℝ} {g d:ℝ → ℝ}
noncomputable def bar (V k x:ℝ):=k * Real.tan (k*(x-V/2))
lemma barD (t:0 < V) (p:0 < k) (q:k < π/V) (a:x ∈ Icc (0:ℝ) V) :
    HasDerivAt (bar V k) (k^2+bar V k x^2) x:=by
  have u:=(lt_div_iff₀ t).mp q
  have r:k*(x-V/2) ∈ Ioo (-(π/2)) (π/2) :=
    ⟨by linarith [mul_nonneg p.le a.1],by linarith [mul_le_mul_of_nonneg_left a.2 p.le]⟩
  have e:=(Real.cos_pos_of_mem_Ioo r).ne'
  have j:=(((Real.hasDerivAt_tan e).comp x
    (((hasDerivAt_id' x).sub_const (V/2)).const_mul k)).const_mul k)
  convert j using 1
  all_goals try rfl
  rw [bar,← Real.inv_one_add_tan_sq e,one_div,inv_inv]
  ring
lemma barLimit (t:0 < V) (p:0 < k) (q:k < π/V)
    (c:ContinuousOn g (Icc (0:ℝ) V)) (i:ContinuousOn d (Icc (0:ℝ) V))
    (a:g 0=0) (b:g V=0)
    (j:∀ x ∈ Ioo (0:ℝ) V,HasDerivAt g (d x + h*g x) x) :
    (k^2 + h^2) * (∫ x in (0:ℝ)..V,g x^2) ≤ ∫ x in (0:ℝ)..V,d x^2:=by
  let f (x:ℝ):=(bar V k x+h) * g x^2
  let r (x:ℝ):=(d x+(h+bar V k x)*g x)^2
  have m:ContinuousOn (bar V k) (Icc (0:ℝ) V) :=
    fun x z => (barD t p q z).continuousAt.continuousWithinAt
  have l:ContinuousOn f (Icc (0:ℝ) V) :=
    (m.add continuousOn_const).mul (c.pow 2)
  have w:ContinuousOn r (Icc (0:ℝ) V) :=
    (i.add ((continuousOn_const.add m).mul c)).pow 2
  have z (x:ℝ) (hx:x ∈ Ioo (0:ℝ) V) :
      HasDerivAt f ((k^2+h^2)*g x^2+r x-d x^2) x:=by
    have y:=((barD t p q (Ioo_subset_Icc_self hx)).add_const h).mul ((j x hx).pow 2)
    convert y using 1
    norm_num [r,Pi.pow_apply]
    ring
  have u:IntervalIntegrable (fun x => (k^2+h^2)*g x^2) volume 0 V :=
    ((c.pow 2).intervalIntegrable_of_Icc t.le).const_mul _
  have v:IntervalIntegrable (fun x => d x^2) volume 0 V:=(i.pow 2).intervalIntegrable_of_Icc t.le
  have z1:IntervalIntegrable r volume 0 V:=w.intervalIntegrable_of_Icc t.le
  have e:=intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le t.le l z
    ((u.add z1).sub v)
  rw [intervalIntegral.integral_sub (u.add z1) v,intervalIntegral.integral_add u z1,
    intervalIntegral.integral_const_mul,
    show f V=0 by simp [f,b],show f 0=0 by simp [f,a]] at e
  have o:0 ≤ ∫ x in (0:ℝ)..V,r x :=
    intervalIntegral.integral_nonneg t.le (fun _ _ => sq_nonneg _)
  linarith
lemma wirtinger (t:0 < V)
    (c:ContinuousOn g (Icc (0:ℝ) V)) (i:ContinuousOn d (Icc (0:ℝ) V))
    (a:g 0=0) (b:g V=0)
    (j:∀ x ∈ Ioo (0:ℝ) V,HasDerivAt g (d x + h*g x) x) :
    ((π/V)^2 + h^2) * (∫ x in (0:ℝ)..V,g x^2) ≤ ∫ x in (0:ℝ)..V,d x^2:=by
  have e:Continuous (fun k:ℝ => (k^2 + h^2) * (∫ x in (0:ℝ)..V,g x^2)):=by fun_prop
  refine le_of_tendsto (e.continuousWithinAt (s:=Iio (π/V)) (x:=π/V)).tendsto ?_
  filter_upwards [Ioo_mem_nhdsLT (by positivity:0 < π/V)] with k r
  exact barLimit t r.1 r.2 c i a b j
end Vary
end Tang
end
section
namespace Tang
open Tang.Path Logistic Exposure
namespace Vary
variable {V k h x y v s:ℝ} {g d:ℝ → ℝ}
noncomputable def tax (h v:ℝ):=(Real.exp (h*v)-1)/(h*(Real.exp v-1))
noncomputable def fee (h:ℝ) (k:ℕ) (v:ℝ) :=
  ((Real.exp (h*v)-1)/h) * Real.exp (-(((k:ℝ)+1)*v))
noncomputable def term (h:ℝ) (k:ℕ):=1/(((k:ℝ)+1)*((k:ℝ)+1-h))
lemma taxNN (p:0 < h) (z:0 < v):0 ≤ tax h v :=
  div_nonneg (sub_nonneg.mpr (Real.one_le_exp_iff.mpr (mul_pos p z).le))
    (mul_nonneg p.le (sub_nonneg.mpr (Real.one_le_exp_iff.mpr z.le)))
lemma feeNN (p:0 < h) (k:ℕ) (z:0 < v):0 ≤ fee h k v :=
  mul_nonneg (div_nonneg (sub_nonneg.mpr (Real.one_le_exp_iff.mpr (mul_pos p z).le)) p.le)
    (Real.exp_pos _).le
lemma feeTerm (p:0 < h) (q:h < 1) (k:ℕ) :
    IntegrableOn (fee h k) (Ioi 0) ∧
    (∫ v in Ioi (0:ℝ),fee h k v) = term h k:=by
  have e:fee h k = fun v =>
      (Real.exp ((h-(k+1))*v) - Real.exp (-(k+1)*v))/h:=by
    ext v
    rw [fee,div_mul_eq_mul_div,sub_mul,one_mul,← Real.exp_add]
    ring_nf
  have d:h-((k:ℝ)+1) < 0:=by linarith [Nat.cast_nonneg (α:=ℝ) k]
  have r:-((k:ℝ)+1) < 0:=by linarith [Nat.cast_nonneg (α:=ℝ) k]
  have i:=integrableOn_exp_mul_Ioi d 0
  have j:=integrableOn_exp_mul_Ioi r 0
  rw [e]
  refine ⟨(i.fun_sub j).div_const _,?_⟩
  rw [integral_div,integral_sub i j,integral_exp_mul_Ioi d,
    integral_exp_mul_Ioi r,mul_zero,mul_zero,Real.exp_zero,term,
    show h-(k+1) = -(((k:ℝ)+1)-h) by ring]
  have m:0 < (k:ℝ)+1-h:=by linarith
  field_simp
  ring
lemma taxSum (h:ℝ) (z:0 < v):(∑' k:ℕ,fee h k v) = tax h v:=by
  have a:=Bose.termSum 0 zero_lt_one z
  simp only [Bose.term,Bose.BoseFn,pow_zero,one_mul] at a
  unfold fee tax
  rw [tsum_mul_left,a,mul_one_div,div_div]
lemma termPos (q:h < 1) (k:ℕ):0 < term h k:=by
  have m:0 < (k:ℝ)+1-h:=by linarith [Nat.cast_nonneg (α:=ℝ) k]
  unfold term
  positivity
lemma termHigh (p:0 < h) (q:h < 1) (k:ℕ) :
    term h k ≤ 1/(1-h) * (1/((k:ℝ)+1)^2):=by
  have r:=sub_pos.mpr q
  have m:0 < (k:ℝ)+1-h:=by linarith [Nat.cast_nonneg (α:=ℝ) k]
  rw [term]
  field_simp
  nlinarith [Nat.cast_nonneg (α:=ℝ) k]
lemma termInt (p:0 < h) (q:h < 1) :
    IntegrableOn (tax h) (Ioi 0) ∧
    (∫ v in Ioi (0:ℝ),tax h v) ≤ π^2/(6*(1-h)):=by
  have e:=Constants.base_sum.mul_left (1/(1-h))
  have s:Summable (term h):=Summable.of_nonneg_of_le
    (fun k => (termPos q k).le) (termHigh p q) e.summable
  have i (k:ℕ):=(feeTerm p q k).1
  have u:Summable (fun k:ℕ => ∫ v in Ioi (0:ℝ),‖fee h k v‖):=by
    refine s.congr fun k => ?_
    rw [← (feeTerm p q k).2]
    exact setIntegral_congr_fun measurableSet_Ioi fun _ z =>
      (Real.norm_of_nonneg (feeNN p k z)).symm
  have b:=(hasSum_integral_of_summable_integral_norm i u).tsum_eq
  have f:(∫ v in Ioi (0:ℝ),tax h v) = ∑' k,term h k:=by
    simp_rw [(feeTerm p q _).2] at b
    refine Eq.trans ?_ b.symm
    exact setIntegral_congr_fun measurableSet_Ioi fun _ z => (taxSum h z).symm
  refine ⟨Integrable.of_integral_ne_zero (f.trans_ne
    (s.tsum_pos (fun k => (termPos q _).le) 0 (termPos q 0)).ne'),?_⟩
  rw [f]
  refine (s.tsum_le_tsum (termHigh p q) e.summable).trans_eq (e.tsum_eq.trans ?_)
  rw [← div_div]
  ring
end Vary
end Tang
end
section
namespace Tang
open Tang.Path Logistic Exposure
namespace Vary
variable {V k h x y v s:ℝ} {g d:ℝ → ℝ}
open Mean
variable {n:ℕ}
noncomputable def gain (n:ℕ) (v:ℝ):=Real.exp ((n:ℝ)⁻¹*v/2)
noncomputable def gate (n:ℕ) (d:ℝ → ℝ) (v:ℝ):=∫ y in (0:ℝ)..v,slow n y*d y
noncomputable def G (n:ℕ) (d:ℝ → ℝ) (v:ℝ):=gain n v * gate n d v
noncomputable def D (n:ℕ) (d:ℝ → ℝ) (v:ℝ):=gain n v * (slow n v*d v)
lemma gainSq (n:ℕ) (v:ℝ):gain n v^2 = fast n v:=by
  rw [gain,fast,sq,← Real.exp_add,add_halves]
lemma scaledD (n:ℕ) (d:ℝ → ℝ) (v:ℝ):D n d v ^ 2 = slow n v*d v^2:=by
  rw [D,mul_pow,mul_pow,gainSq,fast]
  linear_combination slow n v * d v^2 * slowCancel n v
lemma gainD (n:ℕ) (v:ℝ) :
    HasDerivAt (gain n) ((n:ℝ)⁻¹/2 * gain n v) v:=by
  convert ((((hasDerivAt_id' v).const_mul (n:ℝ)⁻¹).div_const 2).exp) using 1
  all_goals first | rfl | (unfold gain;ring)
lemma gainC (n:ℕ):Continuous (gain n):=by unfold gain;fun_prop
lemma gateZero (n:ℕ) (d:ℝ → ℝ):gate n d 0=0:=by simp [gate]
lemma gateC (n:ℕ) (c:ContinuousOn d (Ici 0)) (z:0 ≤ V) :
    ContinuousOn (gate n d) (Icc (0:ℝ) V):=by
  rw [← uIcc_of_le z]
  apply intervalIntegral.continuousOn_primitive_interval
  rw [uIcc_of_le z]
  exact ((slowContinuous n).continuousOn.mul (c.mono Icc_subset_Ici_self)).integrableOn_Icc
lemma gateD (n:ℕ) (c:ContinuousOn d (Ici 0)) (z:0 < v) :
    HasDerivAt (gate n d) (slow n v*d v) v:=by
  have e:ContinuousOn (fun y => slow n y*d y) (Ici (0:ℝ)) :=
    (slowContinuous n).continuousOn.mul c
  have a:=Ici_mem_nhds z
  exact intervalIntegral.integral_hasDerivAt_right
    ((e.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc z.le)
    ⟨Ici 0,a,e.aestronglyMeasurable measurableSet_Ici⟩ (e.continuousAt a)
lemma Gderiv (n:ℕ) (c:ContinuousOn d (Ici 0)) (z:0 < v) :
    HasDerivAt (G n d) (D n d v + (n:ℝ)⁻¹/2*G n d v) v:=by
  convert (gainD n v).mul (gateD n c z) using 1
  all_goals first | rfl | (unfold G D;ring)
lemma GC (n:ℕ) (c:ContinuousOn d (Ici 0)) (z:0 ≤ V) :
    ContinuousOn (G n d) (Icc (0:ℝ) V) :=
  (gainC n).continuousOn.mul (gateC n c z)
lemma intGsq (n:ℕ) (c:ContinuousOn d (Ici 0)) (z:0 ≤ V) :
    IntervalIntegrable (fun v => G n d v^2) volume (0:ℝ) V :=
  ((GC n c z).pow 2).intervalIntegrable_of_Icc z
lemma gateBudget (c:ContinuousOn d (Ici 0)) (z:0 < V) (e:gate n d V=0) :
    ((π/V)^2 + ((n:ℝ)⁻¹/2)^2) * (∫ y in (0:ℝ)..V,G n d y^2) ≤ pay n d 0 V:=by
  have r:ContinuousOn (D n d) (Icc (0:ℝ) V) :=
    (gainC n).continuousOn.mul ((slowContinuous n).continuousOn.mul (c.mono Icc_subset_Ici_self))
  have j:=wirtinger z (GC n c z.le) r (by simp [G,gateZero])
    (by simp [G,e]) (fun v h => Gderiv n c h.1)
  simpa only [scaledD,pay] using j
end Vary
end Tang
end
section
namespace Tang
open Tang.Path Logistic Exposure
namespace Vary
variable {V k h x y v s:ℝ} {g d:ℝ → ℝ}
open Mean
variable {n:ℕ}
lemma intPre {f:ℝ → ℝ} (n:ℕ) (c:ContinuousOn f (Ici 0)) :
    IntegrableOn (fun y => preWeight n v y * f y) (Ioi (0:ℝ)):=by
  unfold preWeight
  simp_rw [div_mul_eq_mul_div,← indicator_mul_left _ _ f]
  have j:IntegrableOn (fun y => slow n y*f y) (Ioc 0 v) :=
    (((slowContinuous n).continuousOn.mul
      (c.mono Icc_subset_Ici_self)).integrableOn_Icc).mono_set Ioc_subset_Icc_self
  exact ((integrable_indicator_iff measurableSet_Ioc).mpr j).integrableOn.div_const _
lemma gatePoint (hi:8 ≤ n) (c:ContinuousOn d (Ici 0)) (z:0 < v) (t:v ≤ V) :
    gate n d v^2 ≤ dur n v * pay n d 0 V:=by
  have a:=(preWeightLaw hi z).sqBound (intPre n c) (intPre n (c.pow 2))
  rw [meanPrefix n z.le,meanPrefix n z.le] at a
  change (gate n d v/dur n v)^2 ≤ pay n d 0 v/dur n v at a
  have u:=durPos hi z
  field_simp at a
  have r:pay n d 0 v ≤ pay n d 0 V :=
    intervalIntegral.integral_mono_interval le_rfl z.le t
      (Eventually.of_forall fun _ => mul_nonneg (slowPos _ _).le (sq_nonneg _))
      (payInt le_rfl (z.le.trans t) c n)
  exact a.trans (by linarith [mul_le_mul_of_nonneg_left r u.le])
noncomputable def stretch (v:ℝ):=1 + 1/(2*(Real.exp v-1))
lemma stretchPos (p:0 < v):0 < stretch v:=by
  have a:=sub_pos.mpr (Real.one_lt_exp_iff.mpr p)
  unfold stretch
  positivity
lemma spread (_hi:8 ≤ n) (v:ℝ) :
    fast n v * dur n v * (1/(2*(Real.exp v-1))) = tax (n:ℝ)⁻¹ v/2:=by
  rw [dur,tax,fast,mul_left_comm (Real.exp _),mul_sub (Real.exp _),
    mul_one,mul_comm (Real.exp _) (slow _ _),slowCancel]
  rw [div_mul_eq_div_div,div_mul_eq_div_div,div_inv_eq_mul]
  ring
lemma surcharge (hi:8 ≤ n) (c:ContinuousOn d (Ici 0)) (z:0 < v) (t:v ≤ V) :
    stretch v * G n d v^2 ≤
      G n d v^2 + tax (n:ℝ)⁻¹ v * (pay n d 0 V / 2):=by
  rw [stretch,add_mul,one_mul]
  apply add_le_add le_rfl
  have u:=sub_pos.mpr (Real.one_lt_exp_iff.mpr z)
  have a:=mul_le_mul_of_nonneg_left (gatePoint hi c z t)
    (show 0 ≤ fast n v * (1/(2*(Real.exp v-1))) by unfold fast;positivity)
  rw [G,mul_pow,gainSq]
  refine le_trans (le_of_eq (by ring)) (a.trans_eq ?_)
  rw [← mul_assoc,mul_right_comm (fast _ _),spread hi]
  ring
end Vary
end Tang
end
section
namespace Tang
open Tang.Path Logistic Exposure
namespace Vary
variable {V k h x y v s:ℝ} {g d:ℝ → ℝ}
open Mean
variable {n:ℕ}
noncomputable def gift (h V:ℝ):=1 / ((π/V)^2+(h/2)^2) + 0.84
noncomputable def energy (n:ℕ) (d:ℝ → ℝ) (v:ℝ):=stretch v * G n d v^2
lemma chargeTotal (hn:52 ≤ n) (V:ℝ) :
    IntegrableOn (tax (n:ℝ)⁻¹) (Ioc (0:ℝ) V) ∧
    (∫ v in Ioc (0:ℝ) V,tax (n:ℝ)⁻¹ v) ≤ 1.68:=by
  have hi:8 ≤ n:=by omega
  have k:=endLaw hi
  have t:=termInt k.low k.high
  refine ⟨t.1.mono_set Ioc_subset_Ioi_self,?_⟩
  have e:0 ≤ᵐ[volume.restrict (Ioi (0:ℝ))] tax (n:ℝ)⁻¹:=by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy using taxNN k.low hy
  refine (setIntegral_mono_set t.1 e (Eventually.of_forall (fun _ h => Ioc_subset_Ioi_self h))).trans
    (t.2.trans ?_)
  have q:=sub_pos.mpr k.high
  have j:(n:ℝ)⁻¹ ≤ 1/52:=by
    rw [← one_div]
    apply one_div_le_one_div_of_le (by norm_num)
    exact_mod_cast hn
  rw [div_le_iff₀ (by positivity)]
  linarith [Constants.pi_square.2]
lemma energyNN (n:ℕ) (d:ℝ → ℝ) (z:0 < v):0 ≤ energy n d v :=
  mul_nonneg (stretchPos z).le (sq_nonneg _)
lemma energyBudget (hn:52 ≤ n) (c:ContinuousOn d (Ici 0)) (z:0 < V)
    (e:gate n d V = 0) :
    IntegrableOn (energy n d) (Ioc (0:ℝ) V) ∧
    (∫ v in Ioc (0:ℝ) V,energy n d v) ≤ gift (n:ℝ)⁻¹ V * pay n d 0 V:=by
  have hi:8 ≤ n:=by omega
  have w:=chargeTotal hn V
  have j:=(intGsq n c z.le).1
  have t:=w.1.mul_const (pay n d 0 V / 2)
  have f:Measurable stretch:=by unfold stretch;fun_prop
  have m:AEStronglyMeasurable (energy n d) (volume.restrict (Ioc (0:ℝ) V)) :=
    f.aestronglyMeasurable.mul j.aestronglyMeasurable
  have u:IntegrableOn (energy n d) (Ioc (0:ℝ) V):=by
    refine (j.fun_add t).mono' m ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
    rw [Real.norm_of_nonneg (energyNN n d hv.1)]
    exact surcharge hi c hv.1 hv.2
  refine ⟨u,?_⟩
  have b:=setIntegral_mono_on u (j.fun_add t) measurableSet_Ioc
    (fun v hv => surcharge hi c hv.1 hv.2)
  rw [integral_add j t,integral_mul_const] at b
  have l:=gateBudget c z e
  have y:0 < (π/V)^2 + ((n:ℝ)⁻¹/2)^2:=by positivity
  have p:(∫ v in (0:ℝ)..V,G n d v^2) ≤
      (1/((π/V)^2+((n:ℝ)⁻¹/2)^2))*pay n d 0 V:=by
    rw [one_div,inv_mul_eq_div,le_div_iff₀ y,mul_comm]
    exact l
  rw [intervalIntegral.integral_of_le z.le] at p
  rw [gift]
  linarith [mul_le_mul_of_nonneg_right w.2 (div_nonneg (payNN z.le n d) zero_le_two)]
end Vary
end Tang
end
section
namespace Tang
open Tang.Path Logistic Exposure
namespace Vary
variable {V k h x y v s:ℝ} {g d:ℝ → ℝ}
open Mean
variable {n:ℕ}
noncomputable def coord (v:ℝ):=v + Real.log (t v)/2
noncomputable def jac (v s:ℝ):=stretch v * Logistic.slope (s-coord v)
lemma coordEq (_z:0 < v):coord v = center (t v):=by
  rw [coord,Exposure.center,show 1-t v=Real.exp (-v) by unfold t;ring,Real.log_exp]
  ring
lemma coordLe (z:0 < v):coord v ≤ v:=by
  rw [coord]
  linarith [Real.log_neg (tPos z) (tLt v)]
lemma coordD (z:0 < v):HasDerivAt coord (stretch v) v:=by
  have i:=tPos z
  have r:=(hasDerivAt_id' v).add (((td v).log i.ne').div_const 2)
  convert r using 1
  all_goals try rfl
  rw [stretch,show Real.exp v-1=t v * Real.exp v by
    rw [t,Real.exp_neg];field_simp,Real.exp_neg]
  field_simp
lemma coordInj:InjOn coord (Ioi (0:ℝ)):=by
  refine (strictMonoOn_of_deriv_pos (convex_Ioi _)
    (show ContinuousOn coord (Ioi (0:ℝ)) from fun _ h =>
      (coordD h).continuousAt.continuousWithinAt) ?_).injOn
  intro x h
  rw [(coordD (interior_subset h)).deriv]
  exact stretchPos (interior_subset h)
lemma coordAll:coord '' Ioi (0:ℝ) = univ:=by
  refine eq_univ_of_forall fun x => ?_
  obtain ⟨y,hy,e⟩:x ∈ Bose.place '' Ioi (0:ℝ):=by rw [Bose.placeRange];trivial
  refine ⟨Bose.clock y,Bose.clockPos hy,?_⟩
  rw [coord,Bose.clockT hy,Real.log_pow,← e,Bose.place]
  push_cast
  ring
lemma jacPos (z:0 < v) (s:ℝ):0 < jac v s :=
  mul_pos (stretchPos z) (slopePos _)
lemma jacD (z:0 < v) (s:ℝ) :
    HasDerivAt (fun y => freq (t y) s) (jac v s) v:=by
  have k:(fun y => freq (t y) s) =ᶠ[𝓝 v] (fun y => 1-step (s-coord y)):=by
    filter_upwards [Ioi_mem_nhds z] with y hy
    rw [freqStep (tPos hy) (tLt y),coordEq hy]
  apply HasDerivAt.congr_of_eventuallyEq _ k
  convert ((stepD (s-coord v)).comp v ((coordD z).const_sub s)).const_sub 1 using 1
  all_goals first | rfl | (unfold jac;ring)
lemma freqC (s:ℝ):ContinuousOn (fun y => freq (t y) s) (Ici (0:ℝ)):=by
  intro x hx
  have r:0 < t x + (1-t x)^2*Real.exp (2*s) :=
    add_pos_of_nonneg_of_pos (tMem hx).1
      (mul_pos (sq_pos_of_pos (sub_pos.mpr (tLt x))) (Real.exp_pos _))
  apply ContinuousAt.continuousWithinAt
  have:=tc
  unfold freq
  fun_prop (disch:=exact r.ne')
end Vary
end Tang
end
section
namespace Tang
open Tang.Path Logistic Exposure
namespace Vary
variable {V k h x y v s:ℝ} {g d:ℝ → ℝ}
open Mean
variable {n:ℕ}
noncomputable def bump (h v s:ℝ) :=
  Real.exp (h*(s-coord v))*Logistic.slope (s-coord v)
noncomputable def row (h s v:ℝ):=stretch v * bump h v s
lemma bumpPos (h v s:ℝ):0 < bump h v s :=
  mul_pos (Real.exp_pos _) (slopePos _)
lemma rowPos (z:0 < v) (h s:ℝ):0 < row h s v :=
  mul_pos (stretchPos z) (bumpPos _ _ _)
lemma bumpMeas (h:ℝ):Measurable (fun w:ℝ × ℝ => bump h w.1 w.2):=by
  unfold bump Logistic.slope step coord
  have:=tc
  fun_prop
lemma colRate (p:0 < h) (q:h < 2) (v:ℝ) :
    Integrable (bump h v) ∧ (∫ s,bump h v s) = nu h:=by
  have m:=slopeMoment p.le q
  refine ⟨m.1.comp_sub_right (coord v),?_⟩
  unfold bump
  rw [integral_sub_right_eq_self (fun t => Real.exp (h*t)*Logistic.slope t) (coord v),
    m.2,gammaSlope p]
lemma rowRate0 (p:0 ≤ h) (q:h < 2) (s:ℝ) :
    IntegrableOn (row h s) (Ioi 0) ∧ (∫ v in Ioi (0:ℝ),row h s v) =
    Real.Gamma (1+h/2)*Real.Gamma (1-h/2):=by
  let f (u:ℝ):=Real.exp (h*(s-u))*Logistic.slope (s-u)
  have i:=slopeMoment p q
  have k:IntegrableOn f (coord '' Ioi (0:ℝ)):=(i.1.comp_sub_left s).integrableOn
  have b:(∫ u in coord '' Ioi (0:ℝ),f u) =
      Real.Gamma (1+h/2)*Real.Gamma (1-h/2):=by
    rw [coordAll,setIntegral_univ]
    unfold f
    rw [integral_sub_left_eq_self (fun t => Real.exp (h*t)*Logistic.slope t) volume s,i.2]
  have d (v:ℝ) (z:v ∈ Ioi (0:ℝ)):=(coordD z).hasDerivWithinAt (s:=Ioi (0:ℝ))
  rw [integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi d coordInj] at k
  rw [integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi d coordInj] at b
  have e:(fun v => |stretch v| • f (coord v)) =ᵐ[volume.restrict (Ioi (0:ℝ))]
      row h s:=by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with v z
    rw [abs_of_pos (stretchPos z),smul_eq_mul]
    rfl
  exact ⟨k.congr e,(integral_congr_ae e.symm).trans b⟩
lemma rowRate (p:0 < h) (q:h < 2) (s V:ℝ) :
    IntegrableOn (row h s) (Ioc (0:ℝ) V) ∧ (∫ v in Ioc (0:ℝ) V,row h s v) ≤ nu h:=by
  have i:=rowRate0 p.le q s
  have g:0 ≤ᵐ[volume.restrict (Ioi (0:ℝ))] row h s:=by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with v z using (rowPos z h s).le
  exact ⟨i.1.mono_set Ioc_subset_Ioi_self,(setIntegral_mono_set i.1 g
    (Eventually.of_forall fun _ h => Ioc_subset_Ioi_self h)).trans_eq (i.2.trans (gammaSlope p))⟩
lemma jacInt (s V:ℝ):IntegrableOn (fun v => jac v s) (Ioc (0:ℝ) V):=by
  have i:=(rowRate0 le_rfl zero_lt_two s).1
  unfold row at i
  simpa only [bump,zero_mul,Real.exp_zero,one_mul,jac] using
    i.mono_set (show Ioc (0:ℝ) V ⊆ Ioi 0 from Ioc_subset_Ioi_self)
end Vary
end Tang
end
section
namespace Tang
open Tang.Path Logistic Exposure
namespace Vary
variable {V k h x y v s:ℝ} {g d:ℝ → ℝ}
open Mean
variable {n:ℕ}
noncomputable def tiltH (n:ℕ):=(n:ℝ)⁻¹/2
noncomputable def price (n:ℕ) (d:ℝ → ℝ) (v s:ℝ) :=
  energy n d v * bump (tiltH n) v s
noncomputable def act (n:ℕ) (d:ℝ → ℝ) (V s:ℝ) :=
  ∫ v in Ioc (0:ℝ) V,gate n d v * jac v s
lemma tiltHP (hi:8 ≤ n):0 < tiltH n ∧ tiltH n < 2 :=
  ⟨half_pos (endLaw hi).low,by unfold tiltH;linarith [(endLaw hi).high]⟩
lemma tiltNu (hi:8 ≤ n):0 < nu (tiltH n) :=
  nuPos (tiltHP hi).1 (tiltHP hi).2
lemma priceNN (n:ℕ) (d:ℝ → ℝ) (z:0 < v) (s:ℝ):0 ≤ price n d v s :=
  mul_nonneg (energyNN _ _ z) (bumpPos _ _ _).le
lemma pricePoint (n:ℕ) (d:ℝ → ℝ) (s a:ℝ) (z:0 < v) :
    2*a*fast n s * (gate n d v * jac v s) ≤
      (a^2*fast n s)*row (tiltH n) s v + price n d v s:=by
  have b:gain n s * gain n (coord v) * Real.exp (tiltH n*(s-coord v)) = fast n s:=by
    rw [gain,gain,tiltH,fast,← Real.exp_add,← Real.exp_add]
    ring_nf
  have k:=sq_nonneg (a*gain n s - gate n d v*gain n (coord v))
  rw [sub_sq,mul_pow,mul_pow,gainSq,gainSq] at k
  have e:fast n (coord v) ≤ fast n v :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (coordLe z) (by positivity))
  have q:=mul_le_mul_of_nonneg_left e (sq_nonneg (gate n d v))
  have w:=mul_le_mul_of_nonneg_right (show
      2*(a*gain n s)*(gate n d v*gain n (coord v)) ≤ a^2*fast n s + gate n d v^2 * fast n v
      by linarith) (rowPos z (tiltH n) s).le
  unfold price energy G
  rw [mul_pow (gain _ _),gainSq]
  unfold jac
  unfold row bump at w ⊢
  linear_combination w - 2*a*gate n d v*stretch v*Logistic.slope (s-coord v)*b
lemma gateJacInt (n:ℕ) (s:ℝ) (c:ContinuousOn d (Ici 0)) (t:0 < V) :
    IntegrableOn (fun v => gate n d v * jac v s) (Ioc (0:ℝ) V):=by
  have j:=(intervalIntegrable_iff_integrableOn_Ioc_of_le t.le).mpr (jacInt s V)
  have w:ContinuousOn (gate n d) (uIcc (0:ℝ) V):=by
    rw [uIcc_of_le t.le]
    exact gateC n c t.le
  exact (j.continuousOn_mul w).1
lemma priceLocal (hi:8 ≤ n) (c:ContinuousOn d (Ici 0)) (t:0 < V)
    (u:IntegrableOn (fun v => price n d v s) (Ioc (0:ℝ) V)) :
    fast n s * act n d V s^2 ≤ nu (tiltH n) * ∫ v in Ioc (0:ℝ) V,price n d v s:=by
  have k:=rowRate (tiltHP hi).1 (tiltHP hi).2 s V
  have j:=gateJacInt n s c t
  let a:=act n d V s / nu (tiltH n)
  have e:=setIntegral_mono_on (j.const_mul (2*a*fast n s))
    ((k.1.const_mul (a^2*fast n s)).add u) measurableSet_Ioc (fun _ h =>
      pricePoint n d s a h.1)
  simp only [Pi.add_apply] at e
  rw [integral_const_mul,integral_add (k.1.const_mul _) u,integral_const_mul] at e
  have w:=mul_le_mul_of_nonneg_left k.2 (show 0 ≤ a^2*fast n s by unfold fast;positivity)
  have l:a * nu (tiltH n) = act n d V s:=div_mul_cancel₀ _ (tiltNu hi).ne'
  change 2*a*fast n s * act n d V s ≤ _ at e
  have r:=mul_le_mul_of_nonneg_left (show a^2 * fast n s * nu (tiltH n) ≤
      ∫ v in Ioc (0:ℝ) V,price n d v s by
        linarith [show 2*a*fast n s * act n d V s = 2*(a^2*fast n s * nu (tiltH n)) by
          rw [← l];ring]) (tiltNu hi).le
  rw [← l]
  exact (le_of_eq (by ring)).trans r
end Vary
end Tang
end
section
namespace Tang
open Tang.Path Logistic Exposure
namespace Vary
variable {V k h x y v s:ℝ} {g d:ℝ → ℝ}
open Mean
variable {n:ℕ}
lemma actMeas (n:ℕ) (c:ContinuousOn d (Ici 0)) (t:0 < V) :
    Measurable (act n d V):=by
  let g (v:ℝ):=gate n d (min V (max 0 v))
  have m:Measurable g :=
    ((gateC n c t.le).comp_continuous (f:=fun v => min V (max 0 v)) (by fun_prop)
      (fun v => ⟨le_min t.le (le_max_left _ _),min_le_left _ _⟩)).measurable
  have k:Measurable (fun w:ℝ × ℝ =>
      g w.1 * jac w.1 w.2):=by
    have:=tc
    unfold jac stretch Logistic.slope step coord
    exact (m.comp measurable_fst).mul (by fun_prop)
  have e:=k.stronglyMeasurable.integral_prod_left' (μ:=volume.restrict (Ioc (0:ℝ) V))
  have r:(fun s => ∫ v in Ioc (0:ℝ) V,g v * jac v s) =
      act n d V:=by
    ext s
    exact setIntegral_congr_fun measurableSet_Ioc (by intro v hv;simp [g,max_eq_right hv.1.le,min_eq_right hv.2])
  rw [← r]
  exact e.measurable
lemma priceIntegrable (hi:8 ≤ n) (w:IntegrableOn (energy n d) (Ioc (0:ℝ) V)) :
    Integrable (fun z:ℝ × ℝ => price n d z.1 z.2)
      ((volume.restrict (Ioc (0:ℝ) V)).prod volume):=by
  have m:AEStronglyMeasurable (fun z:ℝ × ℝ => price n d z.1 z.2)
      ((volume.restrict (Ioc (0:ℝ) V)).prod volume) :=
    w.aestronglyMeasurable.comp_fst.mul (bumpMeas _).aestronglyMeasurable
  have e:=colRate (tiltHP hi).1 (tiltHP hi).2
  refine (integrable_prod_iff m).mpr ⟨Eventually.of_forall (fun v => (e v).1.const_mul (energy n d v)),?_⟩
  refine (w.mul_const (nu (tiltH n))).congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
  simp_rw [Real.norm_of_nonneg (priceNN n d hv.1 _),price]
  rw [integral_const_mul,(e v).2]
lemma actEnergy (hn:52 ≤ n) (c:ContinuousOn d (Ici 0)) (t:0 < V)
    (e:gate n d V=0) :
    Integrable (fun s => act n d V s ^ 2) (weight (n:ℝ)⁻¹) ∧
    (∫ s,act n d V s ^ 2 ∂weight (n:ℝ)⁻¹) ≤
      nu (tiltH n)^2 * (gift (n:ℝ)⁻¹ V * pay n d 0 V):=by
  have hi:8 ≤ n:=by omega
  have w:=energyBudget hn c t e
  have b:=priceIntegrable hi w.1
  have m:=(actMeas n c t).pow_const 2
  have a:Measurable (fun s => density (n:ℝ)⁻¹ s * act n d V s^2) :=
    ((show Continuous (density (n:ℝ)⁻¹) by unfold density tilt;fun_prop).measurable.mul m)
  have j:∀ᵐ s:ℝ,density (n:ℝ)⁻¹ s * act n d V s^2 ≤
      nu (tiltH n) * ∫ v in Ioc (0:ℝ) V,price n d v s:=by
    filter_upwards [b.prod_left_ae] with s hs
    exact (mul_le_mul_of_nonneg_right (densUpper _ _) (sq_nonneg _)).trans
      (priceLocal hi c t hs)
  have i:Integrable (fun s => density (n:ℝ)⁻¹ s * act n d V s^2):=by
    refine (b.integral_prod_right.const_mul (nu (tiltH n))).mono' a.aestronglyMeasurable ?_
    filter_upwards [j] with s hs
    rw [Real.norm_of_nonneg (mul_nonneg (densNN _ _) (sq_nonneg _))]
    exact hs
  rw [weightInt,weightIntegral]
  refine ⟨i.integrableOn,?_⟩
  have u:=setIntegral_le_integral (s:=Ioi cut) i
    (Eventually.of_forall (fun _ => mul_nonneg (densNN _ _) (sq_nonneg _)))
  have l:=u.trans (integral_mono_ae i (b.integral_prod_right.const_mul _) j)
  have y:(∫ s:ℝ,∫ v in Ioc (0:ℝ) V,price n d v s) =
      (∫ v in Ioc (0:ℝ) V,energy n d v) * nu (tiltH n):=by
    rw [← integral_integral_swap (f:=price n d) b]
    simp_rw [price,integral_const_mul,(colRate (tiltHP hi).1 (tiltHP hi).2 _).2]
    rw [integral_mul_const]
  rw [integral_const_mul,y] at l
  linarith [mul_le_mul_of_nonneg_left w.2 (sq_nonneg (nu (tiltH n)))]
end Vary
end Tang
end
section
namespace Tang
open Tang.Path Logistic Exposure
namespace Vary
variable {V k h x y v s:ℝ} {g d:ℝ → ℝ}
open Mean
variable {n:ℕ}
lemma balance (c:ContinuousOn d (Ici 0)) (t0:0 < V)
    (e:gate n d V=0) (s:ℝ) :
    (∫ v in Ioc (0:ℝ) V,slow n v*d v*freq (t v) s) = -act n d V s:=by
  let F (v:ℝ):=gate n d v * freq (t v) s
  have c0:ContinuousOn F (Icc (0:ℝ) V) :=
    (gateC n c t0.le).mul ((freqC s).mono Icc_subset_Ici_self)
  have m (v:ℝ) (h:v ∈ Ioo (0:ℝ) V) :
      HasDerivAt F (slow n v*d v*freq (t v) s + gate n d v*jac v s) v :=
    (gateD n c h.1).mul (jacD h.1 s)
  have i:IntervalIntegrable (fun v => slow n v*d v*freq (t v) s) volume (0:ℝ) V :=
    ((((slowContinuous n).continuousOn.mul c).mul (freqC s)).mono
      Icc_subset_Ici_self).intervalIntegrable_of_Icc t0.le
  have j:=(intervalIntegrable_iff_integrableOn_Ioc_of_le t0.le).mpr (gateJacInt n s c t0)
  have q:=intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le t0.le c0 m (i.add j)
  rw [intervalIntegral.integral_add i j,intervalIntegral.integral_of_le t0.le,
    intervalIntegral.integral_of_le t0.le,show F V=0 by simp [F,e],
    show F 0=0 by simp [F,gateZero],sub_zero] at q
  exact eq_neg_of_add_eq_zero_left q
variable {a:ℝ} {r:Space (n:ℝ)⁻¹}
lemma intDbl (hi:8 ≤ n) (c:ContinuousOn d (Ici 0)) (z:0 < V)
    (r:Space (n:ℝ)⁻¹) :
    Integrable (fun w:ℝ × ℝ => slow n w.1*d w.1*freq (t w.1) w.2*r w.2)
      ((volume.restrict (Ioc (0:ℝ) V)).prod (weight (n:ℝ)⁻¹)):=by
  have:=finiteWeight (n:ℝ)⁻¹
  have b:=durPos hi z
  have k:=((preWeightLaw hi z).prodInt r).mono_measure
    (Measure.prod_mono (Measure.restrict_mono (show Ioc (0:ℝ) V ⊆ Ioi 0 from Ioc_subset_Ioi_self) le_rfl) le_rfl)
  obtain ⟨C,w⟩:=isCompact_Icc.exists_bound_of_continuousOn
    (c.mono (show Icc (0:ℝ) V ⊆ Ici 0 from Icc_subset_Ici_self))
  have m:AEStronglyMeasurable (fun t:ℝ × ℝ => d t.1)
      ((volume.restrict (Ioc (0:ℝ) V)).prod (weight (n:ℝ)⁻¹)) :=
    ((c.mono (show Ioc (0:ℝ) V ⊆ Ici 0 from fun _ h => h.1.le)).aestronglyMeasurable
      measurableSet_Ioc).comp_fst
  have l:∀ᵐ p ∂((volume.restrict (Ioc (0:ℝ) V)).prod (weight (n:ℝ)⁻¹)),p.1 ∈ Ioc (0:ℝ) V :=
    quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)
  apply ((k.const_mul (dur n V)).bdd_mul m (l.mono fun _ h => w _ (Ioc_subset_Icc_self h))).congr
  filter_upwards [l] with p hp
  simp only [preWeight,indicator_of_mem hp]
  field_simp
end Vary
end Tang
end
section
namespace Tang
open Tang.Path Logistic Exposure
namespace Vary
variable {V k h x y v s:ℝ} {g d:ℝ → ℝ}
open Mean
variable {n:ℕ}
open InnerProductSpace
open scoped RealInnerProductSpace
lemma paired (hi:8 ≤ n) (c:ContinuousOn d (Ici 0)) (z:0 < V)
    (e:gate n d V = 0) (r:Space (n:ℝ)⁻¹) :
    (∫ v in Ioc (0:ℝ) V,slow n v*d v*⟪r,I (n:ℝ)⁻¹ (t v)⟫_ℝ) =
      -∫ s,act n d V s * r s ∂weight (n:ℝ)⁻¹:=by
  have:=finiteWeight (n:ℝ)⁻¹
  let f (v s:ℝ):=slow n v*d v*freq (t v) s*r s
  have u (v:ℝ) (hv:v ∈ Ioc (0:ℝ) V) :
      slow n v*d v*⟪r,I (n:ℝ)⁻¹ (t v)⟫_ℝ = ∫ s,f v s ∂weight (n:ℝ)⁻¹:=by
    rw [MeasureTheory.L2.inner_def,← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [Icoe (endLaw hi).high (tMem hv.1.le)] with s hs
    rw [Real.inner_apply,hs]
    unfold f
    ring
  have k (s:ℝ):(∫ v in Ioc (0:ℝ) V,f v s) = -(act n d V s * r s):=by
    unfold f
    rw [integral_mul_const,balance c z e,neg_mul]
  have m:=integral_integral_swap (f:=f) (intDbl hi c z r)
  simp_rw [k,integral_neg] at m
  exact Eq.trans (setIntegral_congr_fun measurableSet_Ioc u) m
lemma eqVariance {a:ℝ} {r:Space (n:ℝ)⁻¹} (hi:8 ≤ n) (c:ContinuousOn d (Ici 0))
    (z:0 < V) (e:gate n d V = 0) (h:Represents (n:ℝ)⁻¹ a d r) :
    pay n d 0 V = -scale * (∫ s,act n d V s * r s ∂weight (n:ℝ)⁻¹):=by
  let f (v:ℝ):=slow n v*d v
  have i:IntegrableOn f (Ioc (0:ℝ) V) :=
    (((slowContinuous n).continuousOn.mul (c.mono Icc_subset_Ici_self)).integrableOn_Icc).mono_set
      Ioc_subset_Icc_self
  have q:=(payInt le_rfl z.le c n).1
  have j:(∫ y in Ioc (0:ℝ) V,f y) = 0:=by
    change ∫ y in Ioc (0:ℝ) V,slow n y * d y = 0
    rw [← intervalIntegral.integral_of_le z.le]
    exact e
  have r0:(∫ y in Ioc (0:ℝ) V,slow n y*d y^2 - f y*a) = pay n d 0 V:=by
    rw [integral_sub q (i.mul_const _),integral_mul_const,j,pay,intervalIntegral.integral_of_le z.le]
    ring
  rw [← r0,neg_mul,← mul_neg,← paired hi c z e r,← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro y hy
  have w:=h y hy.1.le
  simp only [f,w]
  ring
lemma rawVariance {a H:ℝ} {r:Space (n:ℝ)⁻¹} (hn:52 ≤ n) (c:ContinuousOn d (Ici 0))
    (z:0 < V) (e:gate n d V=0) (h:Represents (n:ℝ)⁻¹ a d r) (l:‖r‖^2 ≤ H) :
    pay n d 0 V ≤ H*D0 * (nu (tiltH n)^2*gift (n:ℝ)⁻¹ V):=by
  have hi:8 ≤ n:=by omega
  have j:=actEnergy hn c z e
  have i:=(memLp_two_iff_integrable_sq (actMeas n c z).aestronglyMeasurable).mpr j.1
  let f:=i.toLp (act n d V)
  have g:(f:ℝ → ℝ) =ᵐ[weight (n:ℝ)⁻¹] act n d V:=i.coeFn_toLp
  have w:‖f‖^2 = ∫ s,act n d V s^2 ∂weight (n:ℝ)⁻¹:=by
    rw [← real_inner_self_eq_norm_sq,MeasureTheory.L2.inner_def]
    apply integral_congr_ae
    filter_upwards [g] with s hs
    rw [Real.inner_apply,hs,sq]
  have m:pay n d 0 V = -(scale * ⟪r,f⟫_ℝ):=by
    rw [eqVariance hi c z e h,neg_mul,MeasureTheory.L2.inner_def]
    congr 2
    apply integral_congr_ae
    filter_upwards [g] with s hs
    rw [Real.inner_apply,hs]
    ring
  have b:0 ≤ H*D0:=mul_nonneg ((sq_nonneg _).trans l) (by unfold D0;positivity)
  have t:0 ≤ gift (n:ℝ)⁻¹ V:=by unfold gift;positivity
  rcases eq_or_lt_of_le (payNN z.le n d) with q|q
  · rw [← q]
    exact mul_nonneg b (mul_nonneg (sq_nonneg _) t)
  have r1:=testBound (r:=f) l
  rw [w] at r1
  have y:=r1.trans (mul_le_mul_of_nonneg_left j.2 b)
  apply le_of_mul_le_mul_right _ q
  rw [← sq,show pay n d 0 V ^ 2 = (scale * ⟪r,f⟫_ℝ)^2 by rw [m,neg_sq]]
  linarith
end Vary
end Tang
end
section
namespace Tang
open InnerProductSpace Tang.Path Logistic
open scoped RealInnerProductSpace
namespace Mean
variable {n:ℕ} {p:ℂ[X]} {F g:ℂ → ℂ} {h b v:ℝ} {w:ℝ → ℝ}
open Vary
variable {V:ℝ}
noncomputable def centered (n:ℕ) (g:ℂ → ℂ) (V v:ℝ):=x n g v - xMean n g V
lemma centerC (S:Spin n p F g) (V:ℝ) :
    ContinuousOn (centered n g V) (Ici 0) :=
  (Complex.continuous_re.comp_continuousOn (driftC S.hardy n)).sub continuousOn_const
lemma firstX (S:Spin n p F g) (z:0 < V) :
    (∫ v in (0:ℝ)..V,slow n v * x n g v) = dur n V * xMean n g V:=by
  rw [xMean,meanPrefix n z.le,mul_div_cancel₀ _ (durPos S.high z).ne']
lemma centerGate (S:Spin n p F g) (z:0 < V):gate n (centered n g V) V = 0:=by
  have c:ContinuousOn (x n g) (Ici 0):=Complex.continuous_re.comp_continuousOn (driftC S.hardy n)
  have i:IntervalIntegrable (fun v => slow n v*x n g v) volume (0:ℝ) V :=
    ((slowContinuous n).continuousOn.mul (c.mono Icc_subset_Ici_self)).intervalIntegrable_of_Icc z.le
  unfold gate centered
  simp_rw [mul_sub]
  rw [intervalIntegral.integral_sub i
    (((slowContinuous n).mul_const _).intervalIntegrable _ _),
    intervalIntegral.integral_mul_const,firstX S z,pathMass S.high z.le,sub_self]
lemma centerPay (S:Spin n p F g) (z:0 < V) :
    pay n (centered n g V) 0 V = pay n (x n g) 0 V - dur n V * xMean n g V ^ 2:=by
  have c:ContinuousOn (x n g) (Ici 0):=Complex.continuous_re.comp_continuousOn (driftC S.hardy n)
  have i:IntervalIntegrable (fun v => slow n v*x n g v) volume (0:ℝ) V :=
    ((slowContinuous n).continuousOn.mul (c.mono Icc_subset_Ici_self)).intervalIntegrable_of_Icc z.le
  have j:=payInt le_rfl z.le c n
  have w:=i.mul_const (2*xMean n g V)
  have m (v:ℝ):slow n v * centered n g V v^2 =
      slow n v*x n g v^2 - slow n v*x n g v*(2*xMean n g V) +
        slow n v*xMean n g V^2:=by unfold centered;ring
  unfold pay
  simp_rw [m]
  rw [intervalIntegral.integral_add (j.sub w)
      (((slowContinuous n).mul_const _).intervalIntegrable _ _),
    intervalIntegral.integral_sub j w,intervalIntegral.integral_mul_const,
    intervalIntegral.integral_mul_const,pathMass S.high z.le,firstX S z]
  ring
lemma variance (S:Spin n p F g) (hn:52 ≤ n) (z:0 < V) :
    pay n (x n g) 0 V ≤ dur n V * (xMean n g V)^2 + H n g *
      (nu ((n:ℝ)⁻¹/2)^2 * (V^2/(π^2+(V/(2*n))^2) + 0.84)):=by
  obtain ⟨u,hu,r⟩:=existsControl S
  have w:Represents (n:ℝ)⁻¹ ((g 0).re-xMean n g V) (centered n g V) u:=by
    intro v hv
    rw [centered,r v hv]
    ring
  have b:=rawVariance hn (centerC S V) z (centerGate S z) w hu.le
  have h:gift (n:ℝ)⁻¹ V = V^2/(π^2+(V/(2*n))^2)+0.84:=by
    have j:=positiveN S.high
    rw [gift,show (π/V)^2+((n:ℝ)⁻¹/2)^2=(π^2+(V/(2*n))^2)/V^2 by field_simp]
    rw [div_div_eq_mul_div,one_mul]
  rw [centerPay S z,h,tiltH] at b
  rw [H]
  linarith
end Mean
end Tang
end
end
section
open scoped Real
namespace Tang.FP
def M:ℕ:=10^30
noncomputable def R (a:ℕ):ℝ:=(a:ℝ)/M
lemma M_pos:0 < M:=by decide
lemma MR_pos:0 < (M:ℝ):=by exact_mod_cast M_pos
@[simp] lemma R_M:R M = 1:=div_self MR_pos.ne'
@[simp] lemma R_zero:R 0 = 0:=by simp [R]
@[simp] lemma R_le {a b:ℕ}:R a ≤ R b ↔ a ≤ b:=by
  rw [R,R,div_le_div_iff_of_pos_right MR_pos,Nat.cast_le]
@[simp] lemma R_lt {a b:ℕ}:R a < R b ↔ a < b:=by
  rw [R,R,div_lt_div_iff_of_pos_right MR_pos,Nat.cast_lt]
@[simp] lemma R_pos {a:ℕ}:0 < R a ↔ 0 < a:=by
  rw [← R_zero,R_lt]
lemma R_nonneg (a:ℕ):0 ≤ R a:=by rw [← R_zero,R_le];exact Nat.zero_le _
lemma R_add (a b:ℕ):R (a+b) = R a + R b:=by
  rw [R,R,R,Nat.cast_add,add_div]
lemma R_sub {a b:ℕ} (h:b ≤ a):R (a-b) = R a - R b:=by
  rw [R,R,R,Nat.cast_sub h,sub_div]
lemma R_sub_le (a b:ℕ):R a - R b ≤ R (a-b):=by
  rcases le_total a b with h|h
  · exact (sub_nonpos.mpr (R_le.mpr h)).trans (R_nonneg _)
  exact (R_sub h).symm.le
lemma R_mul (a b:ℕ):R (a*b) = a * R b:=by
  rw [R,R,Nat.cast_mul,mul_div_assoc]
lemma R_mul_M (a:ℕ):R (a*M) = a:=by rw [R_mul,R_M,mul_one]
lemma floor_le (a:ℕ) {b:ℕ} (hb:0 < b):(↑(a/b):ℝ) ≤ a/(b:ℝ):=by
  rw [le_div_iff₀ (by exact_mod_cast hb:0 < (b:ℝ))]
  exact_mod_cast Nat.div_mul_le_self a b
lemma ceil_ge (a:ℕ) {b:ℕ} (hb:0 < b):(a:ℝ)/b ≤ ↑(a/b+1):=by
  rw [div_le_iff₀ (by exact_mod_cast hb:0 < (b:ℝ)),mul_comm]
  exact_mod_cast (Nat.lt_mul_div_succ a hb).le
lemma R_floor (a:ℕ) {b:ℕ} (hb:0 < b):R (a/b) ≤ R a / b:=by
  rw [R,R,div_right_comm _ (M:ℝ)]
  exact div_le_div_of_nonneg_right (floor_le a hb) MR_pos.le
lemma R_ceil (a:ℕ) {b:ℕ} (hb:0 < b):R a / b ≤ R (a/b+1):=by
  rw [R,R,div_right_comm _ (M:ℝ)]
  exact div_le_div_of_nonneg_right (ceil_ge a hb) MR_pos.le
def md (a b:ℕ):=a*b/M
def mu (a b:ℕ):=a*b/M+1
def qd (a b:ℕ):=a*M/b
def qu (a b:ℕ):=a*M/b+1
def pd (a n:ℕ):=a^n*M/M^n
def pu (a n:ℕ):=a^n*M/M^n+1
lemma R_md (a b:ℕ):R (md a b) ≤ R a * R b:=by
  refine (R_floor (a*b) M_pos).trans_eq ?_
  rw [R_mul]
  unfold R
  ring
lemma R_mu (a b:ℕ):R a * R b ≤ R (mu a b):=by
  refine le_trans ?_ (R_ceil (a*b) M_pos)
  rw [R_mul,R]
  exact le_of_eq (by ring)
lemma R_qd (a:ℕ) {b:ℕ} (hb:0 < b):R (qd a b) ≤ R a / R b:=by
  refine (R_floor (a*M) hb).trans_eq ?_
  rw [R_mul_M,R,R,div_div_div_cancel_right₀ MR_pos.ne']
lemma R_qu (a:ℕ) {b:ℕ} (hb:0 < b):R a / R b ≤ R (qu a b):=by
  refine le_trans ?_ (R_ceil (a*M) hb)
  rw [R_mul_M,R,R,div_div_div_cancel_right₀ MR_pos.ne']
lemma R_pd (a n:ℕ):R (pd a n) ≤ R a ^ n:=by
  refine (R_floor (a^n*M) (pow_pos M_pos n)).trans_eq ?_
  rw [R_mul_M,R,Nat.cast_pow,Nat.cast_pow,div_pow]
lemma R_pu (a n:ℕ):R a ^ n ≤ R (pu a n):=by
  refine le_trans ?_ (R_ceil (a^n*M) (pow_pos M_pos n))
  rw [R_mul_M,R,Nat.cast_pow,Nat.cast_pow,div_pow]
end Tang.FP
end
section
open scoped Real
namespace Tang.FP
def shoot (x:ℕ):ℕ → ℕ
  | 0 => 2^(Nat.log2 x / 2 + 1)
  | n+1 => let v:=shoot x n; (v+x/v)/2
def sd (a:ℕ):ℕ :=
  let x:=a*M
  let v:=shoot x 8
  if v^2 ≤ x then v else if (v-1)^2 ≤ x then v-1 else 0
def su (a:ℕ):ℕ :=
  let x:=a*M
  let v:=shoot x 8
  if x ≤ v^2 then v else if x ≤ (v+1)^2 then v+1 else x+1
lemma sd_le (a:ℕ):sd a ^ 2 ≤ a*M:=by
  simp only [sd]
  split
  · assumption
  split
  · assumption
  simp
lemma su_ge (a:ℕ):a*M ≤ su a ^ 2:=by
  simp only [su]
  split
  · assumption
  split
  · assumption
  nlinarith [Nat.zero_le ((a*M)^2)]
lemma R_sq (a b:ℕ):R a ^ 2 ≤ R b ↔ a^2 ≤ b*M:=by
  have p:=MR_pos
  rw [R,R]
  field_simp
  norm_cast
  rw [Nat.mul_comm M b]
lemma R_sd (a:ℕ):R (sd a) ≤ Real.sqrt (R a) :=
  Real.le_sqrt_of_sq_le ((R_sq _ _).mpr (sd_le a))
lemma R_su (a:ℕ):Real.sqrt (R a) ≤ R (su a):=by
  rw [Real.sqrt_le_iff]
  refine ⟨R_nonneg _,?_⟩
  have p:=MR_pos
  rw [R,R]
  field_simp
  exact_mod_cast su_ge a
end Tang.FP
end
section
open scoped Real
namespace Tang.FP
noncomputable def numerator (x:ℝ):=15120+6720*x+1260*x^2+120*x^3+5*x^4
noncomputable def denominator (x:ℝ):=15120-8400*x+2100*x^2-300*x^3+25*x^4-x^5
noncomputable def ratio (x:ℝ):=Real.exp x*denominator x/numerator x
lemma numerator_pos {x:ℝ} (h:-1 ≤ x):0 < numerator x:=by
  have c:-1 ≤ x^3:=by
    have t:0 ≤ x^2-x+1:=by nlinarith [sq_nonneg (x-1/2)]
    nlinarith [mul_nonneg (by linarith:0 ≤ x+1) t]
  unfold numerator
  linarith [sq_nonneg x,show 0 ≤ x^4 by positivity]
lemma denominator_pos {x:ℝ} (h:x ∈ Set.Icc (0:ℝ) 1):0 < denominator x:=by
  unfold denominator
  linarith [pow_le_one₀ h.1 h.2 (n:=3),pow_le_one₀ h.1 h.2 (n:=5),
    h.2,sq_nonneg x,show 0 ≤ x^4 by positivity]
lemma numDeriv (x:ℝ) :
    HasDerivAt numerator (6720+2520*x+360*x^2+20*x^3) x:=by
  have d:=hasDerivAt_id' x
  convert ((((d.const_mul 6720).const_add 15120).add ((d.pow 2).const_mul 1260)).add
    ((d.pow 3).const_mul 120)).add ((d.pow 4).const_mul 5) using 1
  all_goals first | rfl | (norm_num;ring)
lemma denDeriv (x:ℝ) :
    HasDerivAt denominator (-8400+4200*x-900*x^2+100*x^3-5*x^4) x:=by
  have d:=hasDerivAt_id' x
  convert (((((d.const_mul 8400).const_sub 15120).add ((d.pow 2).const_mul 2100)).sub
    ((d.pow 3).const_mul 300)).add ((d.pow 4).const_mul 25)).sub (d.pow 5) using 1
  all_goals first | rfl | (norm_num;ring)
lemma ratioD {x:ℝ} (h:-1 ≤ x) :
    HasDerivAt ratio (-(5*x^9)*Real.exp x/(numerator x)^2) x:=by
  convert ((Real.hasDerivAt_exp x).mul (denDeriv x)).div (numDeriv x)
    (numerator_pos h).ne' using 1
  all_goals first | rfl | (simp only [Pi.mul_apply,denominator,numerator];ring)
lemma pade {x:ℝ} (h:-1 ≤ x):Real.exp x * denominator x ≤ numerator x:=by
  rw [← div_le_one (numerator_pos h)]
  have e:ratio 0 = 1:=by norm_num [ratio,denominator,numerator]
  change ratio x ≤ 1
  rw [← e]
  have c:ContinuousOn ratio (Set.Ici (-1)) :=
    fun _ hz => (ratioD hz).continuousAt.continuousWithinAt
  have d:DifferentiableOn ℝ ratio (Set.Ici (-1)) :=
    fun _ hz => (ratioD hz).differentiableAt.differentiableWithinAt
  rcases le_total x 0 with r|r
  · have b:Set.Icc (-1:ℝ) 0 ⊆ Set.Ici (-1):=Set.Icc_subset_Ici_self
    refine (monotoneOn_of_deriv_nonneg (convex_Icc _ _) (c.mono b)
      (d.mono (interior_subset.trans b)) ?_) ⟨h,r⟩ ⟨by norm_num,le_rfl⟩ r
    intro z hz
    have p:=interior_subset hz
    rw [(ratioD p.1).deriv]
    have v:z^9 ≤ 0:=Odd.pow_nonpos (by decide) p.2
    exact div_nonneg (mul_nonneg (by linarith) (Real.exp_pos _).le) (sq_nonneg _)
  have b:Set.Ici (0:ℝ) ⊆ Set.Ici (-1):=Set.Ici_subset_Ici.mpr (by norm_num)
  refine (antitoneOn_of_deriv_nonpos (convex_Ici _) (c.mono b)
    (d.mono (interior_subset.trans b)) ?_) (by simp) (Set.mem_Ici.mpr r) r
  intro z hz
  have p:0 ≤ z:=interior_subset hz
  rw [(ratioD (by linarith:-1 ≤ z)).deriv]
  exact div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (Real.exp_pos _).le)
      (sq_nonneg _)
end Tang.FP
end
section
open scoped Real
namespace Tang.FP
def pe (a b:ℕ):=15120*b^5 + 1260*a^2*b^3 + 5*a^4*b
def po (a b:ℕ):=6720*a*b^4 + 120*a^3*b^2
def qe (a b:ℕ):=15120*b^5 + 2100*a^2*b^3 + 25*a^4*b
def qo (a b:ℕ):=8400*a*b^4 + 300*a^3*b^2 + a^5
variable {a b:ℕ}
lemma posP (hb:0 < b) :
    (↑(pe a b + po a b):ℝ) = (b:ℝ)^5*numerator ((a:ℝ)/b):=by
  have p:0 < (b:ℝ):=by exact_mod_cast hb
  unfold pe po numerator
  push_cast
  field_simp
  ring
lemma negP (hb:0 < b) :
    (pe a b:ℝ) - po a b = (b:ℝ)^5*numerator (-((a:ℝ)/b)):=by
  have p:0 < (b:ℝ):=by exact_mod_cast hb
  unfold pe po numerator
  push_cast
  field_simp
  ring
lemma posQ (hb:0 < b) :
    (qe a b:ℝ) - qo a b = (b:ℝ)^5*denominator ((a:ℝ)/b):=by
  have p:0 < (b:ℝ):=by exact_mod_cast hb
  unfold qe qo denominator
  push_cast
  field_simp
  ring
lemma negQ (hb:0 < b) :
    (↑(qe a b + qo a b):ℝ) = (b:ℝ)^5*denominator (-((a:ℝ)/b)):=by
  have p:0 < (b:ℝ):=by exact_mod_cast hb
  unfold qe qo denominator
  push_cast
  field_simp
  ring
def supExp (a b:ℕ):=qu (pe a b+po a b) (qe a b-qo a b)
def infExp (a b:ℕ):=qd (qe a b+qo a b) (pe a b-po a b)
lemma R_supExp (hb:0 < b) (h:a ≤ b) :
    Real.exp ((a:ℝ)/b) ≤ R (supExp a b):=by
  have pb:0 < (b:ℝ):=by exact_mod_cast hb
  have s:(a:ℝ)/b ∈ Set.Icc (0:ℝ) 1 :=
    ⟨by positivity,(div_le_one pb).mpr (by exact_mod_cast h)⟩
  have r:qo a b < qe a b:=by
    have t:(qo a b:ℝ) < qe a b :=
      sub_pos.mp ((posQ hb).symm ▸ mul_pos (pow_pos pb 5) (denominator_pos s))
    exact_mod_cast t
  apply le_trans _ (R_qu _ (Nat.sub_pos_of_lt r))
  rw [R,R,div_div_div_cancel_right₀ MR_pos.ne',Nat.cast_sub r.le,posQ hb,posP hb,
    mul_div_mul_left _ _ (pow_pos pb 5).ne',le_div_iff₀ (denominator_pos s)]
  exact pade (by linarith [s.1])
lemma R_infExp (hb:0 < b) (h:a ≤ b) :
    R (infExp a b) ≤ Real.exp ((a:ℝ)/b):=by
  have pb:0 < (b:ℝ):=by exact_mod_cast hb
  have s:-1 ≤ -((a:ℝ)/b):=neg_le_neg ((div_le_one pb).mpr (by exact_mod_cast h))
  have r:po a b < pe a b:=by
    have t:(po a b:ℝ) < pe a b :=
      sub_pos.mp ((negP hb).symm ▸ mul_pos (pow_pos pb 5) (numerator_pos s))
    exact_mod_cast t
  apply (R_qd _ (Nat.sub_pos_of_lt r)).trans
  rw [R,R,div_div_div_cancel_right₀ MR_pos.ne',Nat.cast_sub r.le,negQ hb,negP hb,
    mul_div_mul_left _ _ (pow_pos pb 5).ne',div_le_iff₀ (numerator_pos s)]
  have e:=pade s
  rwa [Real.exp_neg,inv_mul_le_iff₀ (Real.exp_pos _)] at e
end Tang.FP
end
section
open scoped Real
namespace Tang.FP
def growD (a:ℕ):ℕ → ℕ
  | 0 => a
  | n+1 => let u:=growD a n; md u u
def growU (a:ℕ):ℕ → ℕ
  | 0 => a
  | n+1 => let u:=growU a n; mu u u
lemma growD_le (a n:ℕ):R (growD a n) ≤ R a ^ (2^n):=by
  induction n with
  | zero => simp [growD]
  | succ n ih =>
    rw [growD,pow_succ 2 n,pow_mul]
    exact (R_md _ _).trans (by rw [← sq];exact pow_le_pow_left₀ (R_nonneg _) ih 2)
lemma growU_ge (a n:ℕ):R a ^ (2^n) ≤ R (growU a n):=by
  induction n with
  | zero => simp [growU]
  | succ n ih =>
    rw [growU,pow_succ 2 n,pow_mul]
    exact le_trans (pow_le_pow_left₀ (pow_nonneg (R_nonneg _) _) ih 2)
      (by rw [sq];exact R_mu _ _)
def upwardDN (a : ℕ) :=
  let x0 := Nat.div (Nat.mul a a) 1000000000000000000000000000000
  let x1 := Nat.div (Nat.mul x0 x0) 1000000000000000000000000000000
  let x2 := Nat.div (Nat.mul x1 x1) 1000000000000000000000000000000
  let x3 := Nat.div (Nat.mul x2 x2) 1000000000000000000000000000000
  let x4 := Nat.div (Nat.mul x3 x3) 1000000000000000000000000000000
  let x5 := Nat.div (Nat.mul x4 x4) 1000000000000000000000000000000
  let x6 := Nat.div (Nat.mul x5 x5) 1000000000000000000000000000000
  let x7 := Nat.div (Nat.mul x6 x6) 1000000000000000000000000000000
  let x8 := Nat.div (Nat.mul x7 x7) 1000000000000000000000000000000
  let x9 := Nat.div (Nat.mul x8 x8) 1000000000000000000000000000000
  let x10 := Nat.div (Nat.mul x9 x9) 1000000000000000000000000000000
  let x11 := Nat.div (Nat.mul x10 x10) 1000000000000000000000000000000
  let x12 := Nat.div (Nat.mul x11 x11) 1000000000000000000000000000000
  let x13 := Nat.div (Nat.mul x12 x12) 1000000000000000000000000000000
  let x14 := Nat.div (Nat.mul x13 x13) 1000000000000000000000000000000
  x14

lemma upwardDN_eq (x : ℕ) : upwardDN x = growD x 15 := by rfl

def upwardUP (a : ℕ) :=
  let x0 := Nat.succ (Nat.div (Nat.mul a a) 1000000000000000000000000000000)
  let x1 := Nat.succ (Nat.div (Nat.mul x0 x0) 1000000000000000000000000000000)
  let x2 := Nat.succ (Nat.div (Nat.mul x1 x1) 1000000000000000000000000000000)
  let x3 := Nat.succ (Nat.div (Nat.mul x2 x2) 1000000000000000000000000000000)
  let x4 := Nat.succ (Nat.div (Nat.mul x3 x3) 1000000000000000000000000000000)
  let x5 := Nat.succ (Nat.div (Nat.mul x4 x4) 1000000000000000000000000000000)
  let x6 := Nat.succ (Nat.div (Nat.mul x5 x5) 1000000000000000000000000000000)
  let x7 := Nat.succ (Nat.div (Nat.mul x6 x6) 1000000000000000000000000000000)
  let x8 := Nat.succ (Nat.div (Nat.mul x7 x7) 1000000000000000000000000000000)
  let x9 := Nat.succ (Nat.div (Nat.mul x8 x8) 1000000000000000000000000000000)
  let x10 := Nat.succ (Nat.div (Nat.mul x9 x9) 1000000000000000000000000000000)
  let x11 := Nat.succ (Nat.div (Nat.mul x10 x10) 1000000000000000000000000000000)
  let x12 := Nat.succ (Nat.div (Nat.mul x11 x11) 1000000000000000000000000000000)
  let x13 := Nat.succ (Nat.div (Nat.mul x12 x12) 1000000000000000000000000000000)
  let x14 := Nat.succ (Nat.div (Nat.mul x13 x13) 1000000000000000000000000000000)
  x14

lemma upwardUP_eq (x : ℕ) : upwardUP x = growU x 15 := by rfl

def prepareL (a:ℕ) :=
  let x2 := Nat.pow a 2
  let x3 := Nat.pow a 3
  let x4 := Nat.pow a 4
  let x5 := Nat.pow a 5
  let p := Nat.add (Nat.add 571217449767912285048668160000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 (Nat.mul (Nat.mul 1260 x2) 35184372088832000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)) (Nat.mul (Nat.mul 5 x4) 32768000000000000000000000000000000)
  let q := Nat.add (Nat.mul (Nat.mul 6720 a) 1152921504606846976000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (Nat.mul (Nat.mul 120 x3) 1073741824000000000000000000000000000000000000000000000000000000000000)
  let t := Nat.add (Nat.add 571217449767912285048668160000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 (Nat.mul (Nat.mul 2100 x2) 35184372088832000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)) (Nat.mul (Nat.mul 25 x4) 32768000000000000000000000000000000)
  let u := Nat.add (Nat.add (Nat.mul (Nat.mul 8400 a) 1152921504606846976000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (Nat.mul (Nat.mul 300 x3) 1073741824000000000000000000000000000000000000000000000000000000000000)) x5
  Nat.div (Nat.mul (Nat.add t u) 1000000000000000000000000000000) (Nat.sub p q)
lemma prepareL_eq (a:ℕ) : prepareL a = infExp a (M*2^15) := by rfl
def prepareU (a:ℕ) :=
  let x2 := Nat.pow a 2
  let x3 := Nat.pow a 3
  let x4 := Nat.pow a 4
  let x5 := Nat.pow a 5
  let p := Nat.add (Nat.add 571217449767912285048668160000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 (Nat.mul (Nat.mul 1260 x2) 35184372088832000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)) (Nat.mul (Nat.mul 5 x4) 32768000000000000000000000000000000)
  let q := Nat.add (Nat.mul (Nat.mul 6720 a) 1152921504606846976000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (Nat.mul (Nat.mul 120 x3) 1073741824000000000000000000000000000000000000000000000000000000000000)
  let t := Nat.add (Nat.add 571217449767912285048668160000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 (Nat.mul (Nat.mul 2100 x2) 35184372088832000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)) (Nat.mul (Nat.mul 25 x4) 32768000000000000000000000000000000)
  let u := Nat.add (Nat.add (Nat.mul (Nat.mul 8400 a) 1152921504606846976000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (Nat.mul (Nat.mul 300 x3) 1073741824000000000000000000000000000000000000000000000000000000000000)) x5
  Nat.succ (Nat.div (Nat.mul (Nat.add p q) 1000000000000000000000000000000) (Nat.sub t u))
lemma prepareU_eq (a:ℕ) : prepareU a = supExp a (M*2^15) := by rfl
def ed (a:ℕ):=upwardDN (prepareL a)
def eu (a:ℕ):=upwardUP (prepareU a)
lemma expScale (a:ℕ) :
    Real.exp ((a:ℝ)/(↑(M*2^15:ℕ):ℝ)) ^ (2^15) = Real.exp (R a):=by
  rw [← Real.exp_natCast_mul,R]
  push_cast
  congr 1
  have h:=MR_pos
  field_simp
lemma R_ed {a:ℕ} (h:a ≤ M*2^15):R (ed a) ≤ Real.exp (R a) := by
  rw [ed,prepareL_eq,upwardDN_eq]
  exact (growD_le _ _).trans ((pow_le_pow_left₀ (R_nonneg _)
    (R_infExp (by have:=M_pos; positivity) h) _).trans_eq (expScale a))
lemma R_eu {a:ℕ} (h:a ≤ M*2^15):Real.exp (R a) ≤ R (eu a) := by
  rw [eu,prepareU_eq,upwardUP_eq]
  exact (expScale a).symm.trans_le ((pow_le_pow_left₀ (Real.exp_pos _).le
    (R_supExp (by have:=M_pos; positivity) h) _).trans (growU_ge _ _))
end Tang.FP
end
section
namespace Tang.FP
def checkStep (x a m:ℕ) :=
  let b:=Nat.mul a m
  if Nat.ble (Nat.mul b b) x then b else a

def directRoot (x:ℕ) :=
  let r8 := checkStep x 1 115792089237316195423570985008687907853269984665640564039457584007913129639936
  let r7 := checkStep x r8 340282366920938463463374607431768211456
  let r6 := checkStep x r7 18446744073709551616
  let r5 := checkStep x r6 4294967296
  let r4 := checkStep x r5 65536
  let r3 := checkStep x r4 256
  let r2 := checkStep x r3 16
  let r1 := checkStep x r2 4
  let r0 := checkStep x r1 2
  let v0 := Nat.mul 2 r0
  let v1 := Nat.div (Nat.add v0 (Nat.div x v0)) 2
  let v2 := Nat.div (Nat.add v1 (Nat.div x v1)) 2
  let v3 := Nat.div (Nat.add v2 (Nat.div x v2)) 2
  let v4 := Nat.div (Nat.add v3 (Nat.div x v3)) 2
  let v5 := Nat.div (Nat.add v4 (Nat.div x v4)) 2
  let v6 := Nat.div (Nat.add v5 (Nat.div x v5)) 2
  let v7 := Nat.div (Nat.add v6 (Nat.div x v6)) 2
  let v8 := Nat.div (Nat.add v7 (Nat.div x v7)) 2
  v8

def sd2 (a:ℕ):ℕ :=
  let x:=a*M
  let v:=directRoot x
  if v^2 ≤ x then v else if (v-1)^2 ≤ x then v-1 else 0
def su2 (a:ℕ):ℕ :=
  let x:=a*M
  let v:=directRoot x
  if x ≤ v^2 then v else if x ≤ (v+1)^2 then v+1 else x+1
lemma sd_le2 (a:ℕ):sd2 a ^ 2 ≤ a*M:=by
  simp only [sd2]
  split
  · assumption
  split
  · assumption
  simp
lemma su_ge2 (a:ℕ):a*M ≤ su2 a ^ 2:=by
  simp only [su2]
  split
  · assumption
  split
  · assumption
  nlinarith [Nat.zero_le ((a*M)^2)]
lemma R_sd2 (a:ℕ):R (sd2 a) ≤ Real.sqrt (R a) :=
  Real.le_sqrt_of_sq_le ((R_sq _ _).mpr (sd_le2 a))
lemma R_su2 (a:ℕ):Real.sqrt (R a) ≤ R (su2 a):=by
  rw [Real.sqrt_le_iff]
  refine ⟨R_nonneg _,?_⟩
  have p:=MR_pos
  rw [R,R]
  field_simp
  exact_mod_cast su_ge2 a
end Tang.FP
end
section
open scoped Real
namespace Tang.FP
structure Frac where
  p:ℕ
  m:ℕ
  d:ℕ
namespace Frac
def den (x:Frac):=x.d + 1
noncomputable def val (x:Frac):=((x.p:ℝ)-x.m)/(x.den:ℝ)
lemma pos (x:Frac):0 < (x.den:ℝ):=by
  unfold den
  positivity
instance (a:ℕ):OfNat Frac a:=⟨⟨a,0,0⟩⟩
def fixed (a:ℕ):Frac:=⟨a,0,M-1⟩
def whole (a:ℕ):Frac:=⟨a,0,0⟩
instance:Add Frac:=⟨fun a b =>
  ⟨a.p*b.den+b.p*a.den,a.m*b.den+b.m*a.den,a.den*b.den-1⟩⟩
instance:Neg Frac:=⟨fun a => ⟨a.m,a.p,a.d⟩⟩
instance:Sub Frac:=⟨fun a b => a + (-b)⟩
instance:Mul Frac:=⟨fun a b =>
  ⟨a.p*b.p+a.m*b.m,a.p*b.m+a.m*b.p,a.den*b.den-1⟩⟩
def flip (x:Frac):Frac:=if x.m < x.p then ⟨x.den,0,x.p-x.m-1⟩ else
  if x.p < x.m then ⟨0,x.den,x.m-x.p-1⟩ else 0
instance:Div Frac:=⟨fun x y => x * flip y⟩
def power (x:Frac):ℕ → Frac
  | 0 => 1
  | n+1 => power x n * x
instance:Pow Frac ℕ:=⟨power⟩
def test (x y:Frac):Bool :=
  decide (x.p*y.den+y.m*x.den ≤ y.p*x.den+x.m*y.den)
def lt (x y:Frac):Bool:=!(y.test x)
def size (x:Frac):=if x.m ≤ x.p then x else -x
@[simp] lemma val_num (n:ℕ):val (OfNat.ofNat n) = (n:ℝ):=by
  change val ⟨n,0,0⟩ = _
  simp [val,den]
@[simp] lemma val_one:val 1 = 1:=by rw [val_num,Nat.cast_one]
@[simp] lemma val_zero:val 0 = 0:=by rw [val_num,Nat.cast_zero]
@[simp] lemma val_whole (n:ℕ):val (whole n) = (n:ℝ):=by simp [whole,val,den]
@[simp] lemma val_fixed (n:ℕ):val (fixed n) = R n:=by
  simp [fixed,val,den,R,Nat.sub_add_cancel M_pos]
@[simp] lemma val_add (a b:Frac):val (a+b) = val a + val b:=by
  change val ⟨a.p*b.den+b.p*a.den,a.m*b.den+b.m*a.den,a.den*b.den-1⟩ = _
  have h:1 ≤ a.den*b.den:=Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
  have u:=pos a
  have v:=pos b
  simp only [val,show ∀ i j,den ⟨i,j,a.den*b.den-1⟩ = a.den*b.den from fun _ _ =>
    Nat.sub_add_cancel h,Nat.cast_add,Nat.cast_mul]
  field_simp
  ring
@[simp] lemma val_neg (a:Frac):val (-a) = -val a:=by
  change val ⟨a.m,a.p,a.d⟩ = _
  simp only [val,den]
  ring
@[simp] lemma val_sub (a b:Frac):val (a-b) = val a - val b:=by
  change val (a + -b) = _
  rw [val_add,val_neg,sub_eq_add_neg]
@[simp] lemma val_mul (a b:Frac):val (a*b) = val a * val b:=by
  change val ⟨a.p*b.p+a.m*b.m,a.p*b.m+a.m*b.p,a.den*b.den-1⟩ = _
  have h:1 ≤ a.den*b.den:=Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
  have u:=pos a
  have v:=pos b
  simp only [val,show ∀ i j,den ⟨i,j,a.den*b.den-1⟩ = a.den*b.den from fun _ _ =>
    Nat.sub_add_cancel h,Nat.cast_add,Nat.cast_mul]
  ring
@[simp] lemma val_pow (a:Frac) (n:ℕ):val (a^n) = val a ^ n:=by
  change val (power a n) = _
  induction n with
  | zero => simp [power]
  | succ n ih => rw [power,val_mul,ih,pow_succ]
@[simp] lemma val_flip (x:Frac):val (flip x) = (val x)⁻¹:=by
  unfold flip
  split
  · next h =>
      have e:1 ≤ x.p-x.m:=by omega
      change ((x.den:ℝ)-(0:ℕ)) / (↑(x.p-x.m-1+1:ℕ):ℝ) = _
      rw [Nat.sub_add_cancel e,Nat.cast_sub h.le,Nat.cast_zero,sub_zero,val,inv_div]
  split
  · next h =>
      have e:1 ≤ x.m-x.p:=by omega
      change ((↑(0:ℕ):ℝ)-x.den) / (↑(x.m-x.p-1+1:ℕ):ℝ) = _
      rw [Nat.sub_add_cancel e,Nat.cast_sub h.le,Nat.cast_zero,zero_sub,val,inv_div,
        neg_div,← div_neg,neg_sub]
  next h k =>
    have e:x.m = x.p:=by omega
    rw [val_num,val,e]
    simp
@[simp] lemma val_div (a b:Frac):val (a/b) = val a / val b:=by
  change val (a*flip b) = _
  rw [val_mul,val_flip,div_eq_mul_inv]
@[simp] lemma test_iff {a b:Frac}:test a b = true ↔ val a ≤ val b:=by
  rw [test,decide_eq_true_eq,val,val,div_le_div_iff₀ (pos a) (pos b),sub_mul,sub_mul,
    ← Nat.cast_le (α:=ℝ)]
  push_cast
  constructor <;> intro h <;> linarith
@[simp] lemma lt_iff {a b:Frac}:lt a b = true ↔ val a < val b:=by
  simp [lt,← Bool.not_eq_true]
@[simp] lemma val_size (a:Frac):val (size a) = |val a|:=by
  unfold size
  split
  · next h =>
      exact (abs_of_nonneg (div_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr h)) (pos a).le)).symm
  next h =>
    rw [val_neg,val,abs_of_nonpos (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr
      (Nat.cast_le.mpr (le_of_not_ge h))) (pos a).le)]
end Frac
end Tang.FP
end
section
open scoped Real
namespace Tang.FP
namespace Frac
def down (x:Frac):ℕ:=qd (x.p-x.m) x.den
def up (x:Frac):ℕ:=qu (x.p-x.m) x.den
lemma den_pos (x:Frac):0 < x.den:=Nat.succ_pos _
lemma up_ge (x:Frac):x.val ≤ R x.up:=by
  apply le_trans _ (R_qu _ x.den_pos)
  rw [R,R,div_div_div_cancel_right₀ MR_pos.ne',val]
  refine div_le_div_of_nonneg_right ?_ x.pos.le
  rcases le_total x.p x.m with h|h
  · exact le_trans (sub_nonpos.mpr (Nat.cast_le.mpr h)) (Nat.cast_nonneg _)
  rw [Nat.cast_sub h]
lemma down_le {x:Frac} (h:0 ≤ x.val):R x.down ≤ x.val:=by
  rw [val,le_div_iff₀ x.pos,zero_mul,sub_nonneg,Nat.cast_le] at h
  refine (R_qd _ x.den_pos).trans_eq ?_
  rw [R,R,div_div_div_cancel_right₀ MR_pos.ne',Nat.cast_sub h,val]
def su (x:Frac):=fixed (su2 x.up)
def sd (x:Frac):=fixed (sd2 x.down)
def exu (x:Frac):=fixed (eu x.up)
def exd (x:Frac):=fixed (ed (min x.down (M*2^15)))
def light (x:Frac):=decide (x.up ≤ M*2^15)
lemma val_su (x:Frac):Real.sqrt x.val ≤ x.su.val:=by
  rw [su,val_fixed]
  exact (Real.sqrt_le_sqrt x.up_ge).trans (R_su2 _)
lemma val_sd {x:Frac} (h:0 ≤ x.val):x.sd.val ≤ Real.sqrt x.val:=by
  rw [sd,val_fixed]
  exact (R_sd2 _).trans (Real.sqrt_le_sqrt (down_le h))
lemma val_exu {x:Frac} (h:x.light = true):Real.exp x.val ≤ x.exu.val:=by
  rw [exu,val_fixed]
  exact (Real.exp_le_exp.mpr x.up_ge).trans (R_eu (of_decide_eq_true h))
lemma val_exd {x:Frac} (h:0 ≤ x.val):x.exd.val ≤ Real.exp x.val:=by
  rw [exd,val_fixed]
  exact (R_ed (min_le_right _ _)).trans (Real.exp_le_exp.mpr
    ((R_le.mpr (min_le_left _ _)).trans (down_le h)))
def least (x y:Frac):=if x.test y then x else y
@[simp] lemma val_least (x y:Frac):val (least x y) = min (val x) (val y):=by
  rw [least]
  split
  · next h => rw [min_eq_left (test_iff.mp h)]
  next h => rw [min_eq_right (le_of_not_ge (mt test_iff.mpr h))]
end Frac
end Tang.FP
end
section
open Set MeasureTheory MeasureTheory.Measure Polynomial ENNReal Metric Filter Topology Erdos1044
open scoped Real
section
namespace Tang
open scoped Classical ComplexConjugate
namespace Schur
variable {a w:ℂ} {f:ℂ → ℂ}
def right:={z:ℂ | 0 < z.re}
lemma right_open:IsOpen right:=isOpen_lt continuous_const Complex.continuous_re
noncomputable def port (a w:ℂ):=(w-a)/(w+conj a)
noncomputable def fromDisk (a u:ℂ):=(a+conj a*u)/(1-u)
lemma den (ha:a ∈ right) (hw:w ∈ right):w+conj a ≠ 0:=by
  intro e
  have h:0 < (w+conj a).re:=add_pos hw (by simpa using (show 0 < a.re from ha))
  simp [e] at h
lemma port_diff (ha:a ∈ right):DifferentiableOn ℂ (port a) right :=
  (differentiableOn_id.sub_const a).div (differentiableOn_id.add_const (conj a))
    fun _ hw => den ha hw
lemma port_lt (ha:a ∈ right) (hw:w ∈ right):‖port a w‖ < 1:=by
  rw [port,norm_div,div_lt_one (norm_pos_iff.mpr (den ha hw))]
  refine (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  simp only [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
    Complex.add_re,Complex.add_im,Complex.conj_re,Complex.conj_im]
  nlinarith [mul_pos (show 0 < w.re from hw) (show 0 < a.re from ha)]
lemma disk_den {u:ℂ} (hu:u ∈ ball (0:ℂ) 1):1-u ≠ 0:=by
  rintro h
  have k:=mem_ball_zero_iff.mp hu
  rw [← sub_eq_zero.mp h,norm_one] at k
  exact lt_irrefl _ k
lemma disk_range (ha:a ∈ right):MapsTo (fromDisk a) (ball 0 1) right:=by
  intro u hu
  change 0 < ((a+conj a*u)/(1-u)).re
  rw [Complex.div_re]
  have h:=mem_ball_zero_iff.mp hu
  have k:0 < a.re * (1-‖u‖^2):=mul_pos ha (by nlinarith [norm_nonneg u])
  rw [Complex.sq_norm,Complex.normSq_apply] at k
  have r:0 < Complex.normSq (1-u):=Complex.normSq_pos.mpr (disk_den hu)
  simp only [Complex.sub_re,Complex.sub_im,Complex.one_re,Complex.one_im,Complex.add_re,
    Complex.add_im,Complex.conj_re,Complex.conj_im,Complex.mul_re,Complex.mul_im]
  rw [← add_div]
  exact div_pos (by linarith) r
lemma disk_port (ha:a ∈ right) (hw:w ∈ right):fromDisk a (port a w) = w:=by
  have h:=disk_den (mem_ball_zero_iff.mpr (port_lt ha hw))
  rw [fromDisk,div_eq_iff h,port]
  field_simp [den ha hw]
  ring
lemma single (ha:a ∈ right) (hf:DifferentiableOn ℂ f right)
    (hb:∀ z ∈ right,‖f z‖ ≤ 1) (h:f a = 0) (hw:w ∈ right) :
    ‖f w‖ ≤ ‖port a w‖:=by
  have d:DifferentiableOn ℂ (fromDisk a) (ball 0 1) :=
    ((differentiableOn_const a).add ((differentiableOn_const (conj a)).mul
     differentiableOn_id)).div ((differentiableOn_const 1).sub differentiableOn_id)
       fun _ hu => disk_den hu
  have b:MapsTo (f ∘ fromDisk a) (ball (0:ℂ) 1) (closedBall 0 1) :=
    fun _ hu => mem_closedBall_zero_iff.mpr (hb _ (disk_range ha hu))
  have v:=Complex.norm_le_norm_of_mapsTo_ball (hf.comp d (disk_range ha)) b
    (by simp [fromDisk,h]) (port_lt ha hw)
  rwa [Function.comp_apply,disk_port ha hw] at v
noncomputable def strip (f:ℂ → ℂ) (a z:ℂ):=dslope f a z * (z+conj a)
lemma strip_diff (ha:a ∈ right) (hf:DifferentiableOn ℂ f right) :
    DifferentiableOn ℂ (strip f a) right :=
  ((Complex.differentiableOn_dslope (right_open.mem_nhds ha)).mpr hf).mul
    (differentiableOn_id.add_const (conj a))
lemma port_strip (ha:a ∈ right) (hw:w ∈ right) (h:f a = 0) :
    port a w * strip f a w = f w:=by
  rw [strip,port,mul_comm (dslope f a w),← mul_assoc,div_mul_cancel₀ _ (den ha hw),
    ← smul_eq_mul,sub_smul_dslope,h,sub_zero]
lemma strip_bound (ha:a ∈ right) (hf:DifferentiableOn ℂ f right)
    (hb:∀ z ∈ right,‖f z‖ ≤ 1) (h:f a = 0) (hw:w ∈ right) :
    ‖strip f a w‖ ≤ 1:=by
  have u:∀ z ∈ right,z ≠ a → ‖strip f a z‖ ≤ 1:=by
    intro z hz ne
    have t:=single ha hf hb h hz
    rw [← port_strip ha hz h,norm_mul] at t
    have r:0 < ‖port a z‖:=norm_pos_iff.mpr (div_ne_zero (sub_ne_zero.mpr ne) (den ha hz))
    exact le_of_mul_le_mul_left (by simpa using t) r
  rcases eq_or_ne w a with rfl|ne
  · apply le_of_tendsto (((strip_diff ha hf).continuousOn.continuousAt
      (right_open.mem_nhds ha)).norm.continuousWithinAt (s:={w}ᶜ)).tendsto
    filter_upwards [mem_nhdsWithin_of_mem_nhds (right_open.mem_nhds ha),self_mem_nhdsWithin]
      with z hz he
    exact u z hz he
  exact u w hw ne
lemma zeros {ι:Type*} (a:ι → ℂ) (ha:∀ i,a i ∈ right)
    (hi:Function.Injective a) (s:Finset ι)
    (hf:DifferentiableOn ℂ f right) (hb:∀ z ∈ right,‖f z‖ ≤ 1)
    (h:∀ i ∈ s,f (a i) = 0) (hw:w ∈ right) :
    ‖f w‖ ≤ ‖∏ i ∈ s,port (a i) w‖:=by
  induction s using Finset.induction_on generalizing f with
  | empty => simpa using hb w hw
  | @insert i s ne ih =>
    have h0:=h i (Finset.mem_insert_self _ _)
    have hr:∀ j ∈ s,strip f (a i) (a j) = 0:=by
      intro j hj
      have x:a j ≠ a i:=fun he => ne (hi he ▸ hj)
      rw [strip,dslope_of_ne _ x,slope_def_field,h0,h j (Finset.mem_insert_of_mem hj)]
      simp
    rw [← port_strip (ha i) hw h0,Finset.prod_insert ne,norm_mul,norm_mul]
    exact mul_le_mul_of_nonneg_left (ih (strip_diff (ha i) hf)
      (fun _ hz => strip_bound (ha i) hf hb h0 hz) hr) (norm_nonneg _)
end Schur
end Tang
end
section
namespace Tang
open scoped Classical ComplexConjugate
namespace Schur
variable {a w:ℂ} {f:ℂ → ℂ}
noncomputable def damping (e:ℝ) (b u:ℂ):ℂ :=
  1 + e * (1 + (‖b‖:ℂ)^2 - 2 * conj b * u)
lemma damping_cost {e:ℝ} (he:0 ≤ e) (b:ℂ) {u:ℂ} (hu:‖u‖ ≤ 1) :
    1 + e * ‖1-conj b*u‖^2 ≤ ‖damping e b u‖:=by
  refine le_trans ?_ (Complex.re_le_norm _)
  have s:‖1-conj b*u‖^2 = 1 - 2*(conj b*u).re + ‖conj b*u‖^2:=by
    simp only [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
      Complex.one_re,Complex.one_im]
    ring
  have t:‖conj b*u‖^2 ≤ ‖b‖^2:=by
    apply pow_le_pow_left₀ (norm_nonneg _)
    rw [norm_mul,RingHomIsometric.norm_map]
    simpa using mul_le_mul_of_nonneg_left hu (norm_nonneg b)
  rw [damping,Complex.add_re,Complex.one_re,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,sub_zero,
    Complex.sub_re,Complex.add_re,Complex.one_re,← Complex.ofReal_pow,
    Complex.ofReal_re,mul_assoc 2,Complex.mul_re,Complex.re_ofNat,Complex.im_ofNat,
    zero_mul,sub_zero,s]
  exact add_le_add_right (mul_le_mul_of_nonneg_left (by linarith) he) _
lemma damping_at {e:ℝ} (he:0 ≤ e) {b:ℂ} (hb:‖b‖ ≤ 1) :
    ‖damping e b b‖ = 1 + e * (1-‖b‖^2) ∧ ‖1-conj b*b‖ = 1-‖b‖^2:=by
  have t:0 ≤ 1-‖b‖^2:=by nlinarith [norm_nonneg b]
  have s:conj b*b = (↑(‖b‖^2):ℂ):=by
    rw [mul_comm,Complex.mul_conj,Complex.sq_norm]
  rw [damping,mul_assoc,s,← Complex.ofReal_pow]
  rw [show (1:ℂ) + (↑(‖b‖^2):ℂ) - 2 * (↑(‖b‖^2):ℂ) =
    1 - (↑(‖b‖^2):ℂ) by ring]
  rw [← Complex.ofReal_one,← Complex.ofReal_sub,← Complex.ofReal_mul,← Complex.ofReal_add]
  rw [Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg
    (show 0 ≤ 1 + e*(1-‖b‖^2) by positivity),abs_of_nonneg t]
  exact ⟨rfl,rfl⟩
noncomputable def noisy (f g B:ℂ → ℂ) (e:ℝ) (b z:ℂ) :=
  (f z-(1-conj b*B z)^2*g z)/damping e b (B z)
variable {g B:ℂ → ℂ} {e:ℝ}
lemma noisy_diff (hf:DifferentiableOn ℂ f right) (hg:DifferentiableOn ℂ g right)
    (hB:DifferentiableOn ℂ B right) (h₁:∀ z ∈ right,‖B z‖ ≤ 1)
    (he:0 ≤ e) (b:ℂ):DifferentiableOn ℂ (noisy f g B e b) right:=by
  refine (hf.sub ((((differentiableOn_const 1).sub
    ((differentiableOn_const (conj b)).mul hB)).pow 2).mul hg)).div ?_ ?_
  · exact (differentiableOn_const 1).add ((differentiableOn_const (e:ℂ)).mul
      ((differentiableOn_const (1+(‖b‖:ℂ)^2)).sub
        ((differentiableOn_const (2*conj b)).mul hB)))
  intro z hz
  exact norm_pos_iff.mp (lt_of_lt_of_le (by positivity) (damping_cost he b (h₁ z hz)))
lemma noisy_bound (he:0 ≤ e) (b:ℂ) {z:ℂ} (hf:‖f z‖ ≤ 1) (hg:‖g z‖ ≤ e)
    (hB:‖B z‖ ≤ 1):‖noisy f g B e b z‖ ≤ 1:=by
  have d:=damping_cost he b hB
  rw [noisy,norm_div,div_le_one (lt_of_lt_of_le (by positivity) d)]
  refine (norm_sub_le _ _).trans (le_trans ?_ d)
  rw [norm_mul,norm_pow,mul_comm _ ‖g z‖]
  exact add_le_add hf (mul_le_mul_of_nonneg_right hg (sq_nonneg _))
lemma noisy_restore (he:0 ≤ e) (hb:‖B w‖ ≤ 1) (hg:‖g w‖ ≤ e)
    (h:‖noisy f g B e (B w) w‖ ≤ ‖B w‖) :
    ‖f w‖ ≤ ‖B w‖ + 5/2 * e * (1-‖B w‖):=by
  have d:=damping_cost he (B w) hb
  rw [noisy,norm_div,div_le_iff₀ (lt_of_lt_of_le (by positivity) d),(damping_at he hb).1] at h
  have j:=norm_add_le (f w-(1-conj (B w)*B w)^2*g w) ((1-conj (B w)*B w)^2*g w)
  rw [sub_add_cancel,norm_mul,norm_pow,(damping_at he hb).2] at j
  let t:=‖B w‖
  have s:t + (1-t^2) ≤ 5/4:=by nlinarith [sq_nonneg (t-1/2)]
  have p:0 ≤ 1-t^2:=by nlinarith [norm_nonneg (B w),show t ≤ 1 from hb,show 0 ≤ t from norm_nonneg _]
  have v:1-t^2 ≤ 2*(1-t):=by nlinarith [sq_nonneg (1-t)]
  have l:=mul_le_mul_of_nonneg_left s (mul_nonneg he p)
  have m:=mul_le_mul_of_nonneg_left v he
  have c:=mul_le_mul_of_nonneg_left hg (sq_nonneg (1-t^2))
  dsimp [t] at l m c
  linarith
end Schur
end Tang
end
section
namespace Tang
open scoped Classical ComplexConjugate
namespace Schur
variable {a w:ℂ} {f:ℂ → ℂ}
lemma port_bound (ha:a ∈ right) (hw:w ∈ right) :
    |w.re-a.re| ≤ (w.re+a.re) * ‖port a w‖:=by
  have hp:=norm_pos_iff.mpr (den ha hw)
  rw [port,norm_div,← mul_div_assoc,le_div_iff₀ hp]
  have h:0 < w.re + a.re:=add_pos hw ha
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow,mul_pow,sq_abs,Complex.sq_norm,Complex.sq_norm,Complex.normSq_apply,
    Complex.normSq_apply,Complex.sub_re,Complex.add_re,Complex.add_im,Complex.sub_im,
    Complex.conj_re,Complex.conj_im,← sub_eq_add_neg]
  nlinarith only [mul_nonneg (mul_pos (show 0 < a.re from ha)
    (show 0 < w.re from hw)).le (sq_nonneg (w.im-a.im))]
variable {ι:Type*} [Fintype ι] {u:ι → ℂ}
noncomputable def full (u:ι → ℂ) (z:ℂ):=∏ i,port (u i) z
lemma full_le (hu:∀ i,u i ∈ right) (hw:w ∈ right):‖full u w‖ ≤ 1:=by
  rw [full,norm_prod]
  exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun i _ => (port_lt (hu i) hw).le
lemma full_diff (hu:∀ i,u i ∈ right):DifferentiableOn ℂ (full u) right :=
  DifferentiableOn.fun_finsetProd (f:=fun i => port (u i)) fun i _ => port_diff (hu i)
lemma full_zero (i:ι):full u (u i) = 0 :=
  Finset.prod_eq_zero (Finset.mem_univ i) (by simp [port])
lemma principle {g:ℂ → ℂ} {e:ℝ} (hu:∀ i,u i ∈ right)
    (hi:Function.Injective u) (hf:DifferentiableOn ℂ f right)
    (hf1:∀ z ∈ right,‖f z‖ ≤ 1) (hg:DifferentiableOn ℂ g right) (he:0 ≤ e)
    (hg1:∀ z ∈ right,‖g z‖ ≤ e) (h:∀ i,f (u i) = g (u i)) (hw:w ∈ right) :
    ‖f w‖ ≤ ‖full u w‖ + 5/2 * e * (1 - ‖full u w‖):=by
  apply noisy_restore he (full_le hu hw) (hg1 w hw)
  refine zeros u hu hi Finset.univ
    (noisy_diff hf hg (full_diff hu) (fun _ hz => full_le hu hz) he _)
    (fun z hz => noisy_bound he _ (hf1 z hz) (hg1 z hz) (full_le hu hz)) ?_ hw
  intro i _
  simp [noisy,full_zero,h]
noncomputable def fit (f:ℂ → ℂ) (u:ι → ℂ) (z:ℂ) :=
  ∑ i,f (u i) * ∏ j ∈ Finset.univ.erase i,port (u j) z / port (u j) (u i)
lemma fit_diff (hu:∀ i,u i ∈ right):DifferentiableOn ℂ (fit f u) right:=by
  unfold fit
  apply DifferentiableOn.fun_sum
  intro i _
  refine (differentiableOn_const _).mul ?_
  exact DifferentiableOn.fun_finsetProd
    (f:=fun j z => port (u j) z / port (u j) (u i)) fun j _ =>
    (port_diff (hu j)).div_const _
lemma fit_eval (hu:∀ i,u i ∈ right) (hi:Function.Injective u) (k:ι) :
    fit f u (u k) = f (u k):=by
  rw [fit,Finset.sum_eq_single k]
  · rw [Finset.prod_eq_one,mul_one]
    intro j hj
    refine div_self (div_ne_zero (sub_ne_zero.mpr ?_) (den (hu j) (hu k)))
    exact fun e => (Finset.mem_erase.mp hj).1 (hi e.symm)
  · intro i _ ne
    rw [Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨Ne.symm ne,Finset.mem_univ k⟩),mul_zero]
    simp [port]
  simp
lemma fit_bound (hu:∀ i,u i ∈ right) (hi:Function.Injective u)
    {D:ι → ℝ} {L:ι → ι → ℝ}
    (hd:∀ i,‖f (u i)‖ ≤ D i)
    (hl:∀ i j,j ≠ i → 1 ≤ L i j * ‖port (u j) (u i)‖)
    (hw:w ∈ right) :
    ‖fit f u w‖ ≤ ∑ i,D i * ∏ j ∈ Finset.univ.erase i,L i j:=by
  unfold fit
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [norm_mul,norm_prod]
  refine mul_le_mul (hd i) (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) ?_)
    (Finset.prod_nonneg fun _ _ => norm_nonneg _) ((norm_nonneg _).trans (hd i))
  intro j hj
  have x:=(Finset.mem_erase.mp hj).1
  have s:port (u j) (u i) ≠ 0 :=
    div_ne_zero (sub_ne_zero.mpr (fun e => x (hi e.symm))) (den (hu j) (hu i))
  rw [norm_div,div_le_iff₀ (norm_pos_iff.mpr s)]
  exact (port_lt (hu j) hw).le.trans (hl i j x)
lemma noisy_samples {e:ℝ} {D:ι → ℝ} {L:ι → ι → ℝ}
    (hu:∀ i,u i ∈ right) (hi:Function.Injective u)
    (hf:DifferentiableOn ℂ f right) (hf1:∀ z ∈ right,‖f z‖ ≤ 1)
    (he:0 ≤ e)
    (hd:∀ i,‖f (u i)‖ ≤ D i)
    (hl:∀ i j,j ≠ i → 1 ≤ L i j * ‖port (u j) (u i)‖)
    (h:(∑ i,D i * ∏ j ∈ Finset.univ.erase i,L i j) ≤ e)
    (hw:w ∈ right) :
    ‖f w‖ ≤ ‖full u w‖ + 5/2 * e * (1 - ‖full u w‖) :=
  principle hu hi hf hf1 (fit_diff hu) he
    (fun _ hz => (fit_bound hu hi hd hl hz).trans h) (fun i => (fit_eval hu hi i).symm) hw
end Schur
end Tang
end
section
namespace Tang
open scoped Classical ComplexConjugate
namespace Schur
variable {a w:ℂ} {f:ℂ → ℂ}
lemma attenuation {u v:ℝ} (hu:0 ≤ u) (h:u < v) :
    u/v ≤ Real.exp (-((v^2-u^2)/(v^2+u^2))):=by
  have hv:=hu.trans_lt h
  rcases hu.eq_or_lt with rfl|hu
  · rw [zero_div]
    exact (Real.exp_pos _).le
  have t:0 < v^2+u^2:=by positivity
  have p:0 < (v^2-u^2)/(v^2+u^2):=div_pos (by nlinarith) t
  have q:(v^2-u^2)/(v^2+u^2) < 1:=(div_lt_one t).mpr (by nlinarith)
  have c:=Exposure.hypLow p q
  rw [Exposure.hyp,← Real.log_div (by linarith:1+(v^2-u^2)/(v^2+u^2) ≠ 0)
    (by linarith:1-(v^2-u^2)/(v^2+u^2) ≠ 0)] at c
  have s:(1+(v^2-u^2)/(v^2+u^2))/(1-(v^2-u^2)/(v^2+u^2)) = v^2/u^2:=by
    rw [div_eq_iff (by linarith:1-(v^2-u^2)/(v^2+u^2) ≠ 0)]
    field_simp
    ring
  rw [s,Real.log_div (by positivity) (by positivity),Real.log_pow,Real.log_pow] at c
  rw [← Real.log_le_log_iff (by positivity) (by positivity),Real.log_exp,
    Real.log_div hu.ne' hv.ne']
  push_cast at c
  linarith
lemma angle (ha:a ∈ right) (hw:w ∈ right) :
    ‖port a w‖ ≤ Real.exp (-(2*a.re*w.re/(‖w‖^2+a.re^2+a.im^2-2*w.im*a.im))):=by
  have s:=port_lt ha hw
  rw [port,norm_div,div_lt_one (norm_pos_iff.mpr (den ha hw))] at s
  rw [port,norm_div]
  refine (attenuation (norm_nonneg _) s).trans_eq ?_
  congr 2
  have r:‖w+conj a‖^2-‖w-a‖^2 = 2*(2*a.re*w.re):=by
    simp only [Complex.sq_norm,Complex.normSq_apply,Complex.add_re,Complex.add_im,Complex.conj_re,
      Complex.conj_im,Complex.sub_re,Complex.sub_im]
    ring
  have l:‖w+conj a‖^2+‖w-a‖^2 = 2*(‖w‖^2+a.re^2+a.im^2-2*w.im*a.im):=by
    simp only [Complex.sq_norm,Complex.normSq_apply,Complex.add_re,Complex.add_im,Complex.conj_re,
      Complex.conj_im,Complex.sub_re,Complex.sub_im]
    ring
  rw [r,l,mul_div_mul_left _ _ (by norm_num:(2:ℝ) ≠ 0)]
noncomputable def slope (R X Y:ℝ):=2*R*(X-1)/(R^2+(X+1)^2+Y^2+2*R*Y)
lemma envelope {x y R:ℝ} (ha:a ∈ right) (hw:w ∈ right)
    (hr:‖w‖ = R) (hx:|a.re-x| ≤ 1) (hy:|a.im| ≤ y) :
    ‖port a w‖ ≤ Real.exp (-(slope R x y*(w.re/R))):=by
  have hp:0 < R:=hr ▸ (show 0 < ‖w‖ from
    lt_of_lt_of_le (show 0 < w.re from hw) (Complex.re_le_norm w))
  have hz:=(abs_nonneg _).trans hy
  have e:0 < a.re:=ha
  have d:0 < w.re:=hw
  have m:0 < R^2+a.re^2+a.im^2-2*w.im*a.im:=by
    rw [← hr,Complex.sq_norm,Complex.normSq_apply]
    nlinarith [sq_pos_of_pos e,sq_nonneg (w.im-a.im)]
  have q:0 < R^2+(x+1)^2+y^2+2*R*y:=by positivity
  obtain ⟨ll,rr⟩:=abs_le.mp hx
  have b:R^2+a.re^2+a.im^2-2*w.im*a.im ≤ R^2+(x+1)^2+y^2+2*R*y:=by
    have f:=mul_le_mul ((Complex.abs_im_le_norm w).trans_eq hr) hy (abs_nonneg _) hp.le
    rw [← abs_mul] at f
    nlinarith [(abs_le.mp f).1,(abs_le.mp hy).1,(abs_le.mp hy).2]
  apply (angle ha hw).trans
  rw [Real.exp_le_exp,neg_le_neg_iff,hr]
  calc
    slope R x y*(w.re/R) = 2*(x-1)*w.re/(R^2+(x+1)^2+y^2+2*R*y):=by
      unfold slope
      field_simp
    _ ≤ 2*a.re*w.re/(R^2+(x+1)^2+y^2+2*R*y) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) d.le) q.le
    _ ≤ _:=div_le_div_of_nonneg_left (by positivity) m b
end Schur
end Tang
end
section
namespace Tang
open scoped Classical ComplexConjugate
namespace Schur
variable {a w:ℂ} {f:ℂ → ℂ}
noncomputable def amp (x y:ℝ):=(x+y+2)/(|x-y|-2)
lemma scale {x y:ℝ} (ha:a ∈ right) (hw:w ∈ right)
    (hx:|w.re - x| ≤ 1) (hy:|a.re-y| ≤ 1) (hl:2 < |x-y|) :
    1 ≤ amp x y * ‖port a w‖:=by
  have h:0 < w.re+a.re:=add_pos hw ha
  obtain ⟨u,v⟩:=abs_le.mp hx
  obtain ⟨l,r⟩:=abs_le.mp hy
  have e:|x-y|-2 ≤ |w.re-a.re|:=by
    rcases le_total y x with p|p
    · rw [abs_of_nonneg (sub_nonneg.mpr p)]
      linarith [le_abs_self (w.re-a.re)]
    rw [abs_of_nonpos (sub_nonpos.mpr p)]
    linarith [neg_le_abs (w.re-a.re)]
  rw [amp,div_mul_eq_mul_div,le_div_iff₀ (sub_pos.mpr hl),one_mul]
  exact e.trans ((port_bound ha hw).trans (mul_le_mul_of_nonneg_right (by linarith)
    (norm_nonneg _)))
variable {ι:Type*} [Fintype ι] {u:ι → ℂ}
variable {x y D:ι → ℝ} {R A:ℝ}
lemma circle (hu:∀ i,u i ∈ right) (hx:∀ i,|(u i).re-x i| ≤ 1)
    (hy:∀ i,|(u i).im| ≤ y i) (hs:A ≤ ∑ i,slope R (x i) (y i))
    (hw:w ∈ right) (hr:‖w‖ = R) :
    ‖full u w‖ ≤ Real.exp (-(A*(w.re/R))):=by
  have q:0 < w.re:=hw
  have r:0 ≤ R:=(norm_nonneg _).trans_eq hr
  rw [full,norm_prod]
  refine (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
    (fun i _ => envelope (hu i) hw hr (hx i) (hy i))).trans ?_
  rw [← Real.exp_sum,Finset.sum_neg_distrib,← Finset.sum_mul,Real.exp_le_exp,neg_le_neg_iff]
  exact mul_le_mul_of_nonneg_right hs (by positivity)
noncomputable def budget (x D:ι → ℝ) :=
  ∑ i,D i * ∏ j ∈ Finset.univ.erase i,amp (x i) (x j)
theorem grid (hu:∀ i,u i ∈ right) (hx:∀ i,|(u i).re-x i| ≤ 1)
    (hy:∀ i,|(u i).im| ≤ y i) (hs:A ≤ ∑ i,slope R (x i) (y i))
    (hl:∀ i j,j ≠ i → 2 < |x i-x j|) (hf:DifferentiableOn ℂ f right)
    (hf1:∀ z ∈ right,‖f z‖ ≤ 1) (hd:∀ i,‖f (u i)‖ ≤ D i)
    (hb:budget x D ≤ 1/5000) (hw:w ∈ right) (hr:‖w‖ = R) :
    ‖f w‖ ≤ 1/2000 + 1999/2000 * Real.exp (-(A*(w.re/R))):=by
  have hi:Function.Injective u:=by
    intro i j h
    by_contra ne
    have d:=hl i j (Ne.symm ne)
    have v:=(abs_le.mp (hx i))
    rw [h] at v
    exact d.not_ge (abs_le.mpr (by constructor <;> linarith [(abs_le.mp (hx j)).1,
      (abs_le.mp (hx j)).2,v.1,v.2]))
  have a:=noisy_samples (L:=fun i j => amp (x i) (x j)) hu hi hf hf1
    (by norm_num:(0:ℝ) ≤ 1/5000) hd (fun i j h =>
      scale (hu j) (hu i) (hx i) (hx j) (hl i j h)) hb hw
  linarith [circle hu hx hy hs hw hr]
end Schur
end Tang
end
end
section
open Set MeasureTheory MeasureTheory.Measure Metric Filter Topology Polynomial Erdos1044
open scoped Real
section
namespace Tang.GammaTest
open Tang.Path Mellin
open scoped ComplexConjugate
lemma last_contact {f g:ℝ → ℝ} {T X:ℝ}
    (u:0 < T) (v:0 < X)
    (h:ContinuousOn f (Icc 0 T)) (k:ContinuousOn g (Icc 0 T))
    (a:g 0 = 0) (b:X < g T) (c:0 < f T)
    (p:∀ y ∈ Icc 0 T,g y = X → f y ≤ 0) :
    ∃ s ∈ Ioo 0 T,X ≤ g s ∧ f s = 0 ∧ ∀ y ∈ Ioc s T,0 < f y:=by
  let C:=Icc 0 T ∩ f ⁻¹' {0}
  have hc:IsCompact C :=
    isCompact_Icc.of_isClosed_subset
      (h.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton) inter_subset_left
  have zero {x:ℝ} (hx:x ∈ Icc 0 T) (hy:f x ≤ 0):∃ w ∈ C,x ≤ w:=by
    have sub:=Icc_subset_Icc hx.1 (le_refl T)
    obtain ⟨w,hw,e⟩:=intermediate_value_Icc hx.2 (h.mono sub) (show 0 ∈ Icc (f x) (f T) from ⟨hy,c.le⟩)
    exact ⟨w,⟨sub hw,e⟩,hw.1⟩
  obtain ⟨x,hx,e⟩:=intermediate_value_Icc u.le k (show X ∈ Icc (g 0) (g T) from ⟨a.trans_le v.le,b.le⟩)
  obtain ⟨w,hw,l⟩:=zero hx (p x hx e)
  obtain ⟨s,hs,m⟩:=hc.exists_isMaxOn ⟨w,hw⟩ continuousOn_id
  have sp:0 < s:=by
    have xp:0 < x:=hx.1.lt_of_ne fun n => by rw [← n,a] at e;exact v.ne e
    exact xp.trans_le (l.trans (m hw))
  have fz:f s = 0:=hs.2
  have st:=hs.1.2.lt_of_ne (fun n => by rw [n] at fz;exact c.ne' fz)
  have endp:∀ y ∈ Ioc s T,0 < f y:=by
    intro y hy
    by_contra! bad
    obtain ⟨d,hd,r⟩:=zero ⟨(sp.trans hy.1).le,hy.2⟩ bad
    exact hy.1.not_ge (r.trans (m hd))
  refine ⟨s,⟨sp,st⟩,?_,fz,endp⟩
  by_contra! bad
  have sub:=Icc_subset_Icc sp.le (le_refl T)
  obtain ⟨y,hy,r⟩:=intermediate_value_Icc st.le (k.mono sub)
    (show X ∈ Icc (g s) (g T) from ⟨bad.le,b.le⟩)
  have sy:s < y:=hy.1.lt_of_ne (fun n => by rw [← n] at r;exact bad.ne r)
  exact (endp y ⟨sy,hy.2⟩).not_ge (p y (sub hy) r)
lemma outward {f:ℝ → ℝ} {d x T:ℝ} (h:HasDerivAt f d x)
    (k:x < T) (a:f x = 0) (b:∀ y ∈ Ioc x T,0 < f y):0 ≤ d:=by
  apply ge_of_tendsto h.tendsto_slope_zero_right
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (sub_pos.mpr k))] with s hs ht
  change 0 < s at hs
  change s < T-x at ht
  rw [a,sub_zero,smul_eq_mul]
  exact mul_nonneg (inv_nonneg.mpr hs.le) (b _ ⟨by linarith,by linarith⟩).le
lemma ellipseBound {n q:ℝ} {u:ℂ}
    (a:0 < n) (b:0 ≤ q) (c:‖u‖ + ‖(n:ℂ)-u‖ ≤ n+q) :
    ‖u‖ ≤ (2*n*u.re + q*(2*n+q))/(2*(n+q)):=by
  have d:=pow_le_pow_left₀ (norm_nonneg ((n:ℂ)-u))
    (show ‖(n:ℂ)-u‖ ≤ n+q-‖u‖ by linarith) 2
  rw [Complex.sq_norm,Complex.normSq_sub,← Complex.sq_norm,← Complex.sq_norm,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos a,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,sub_zero,Complex.conj_re] at d
  rw [le_div_iff₀ (by positivity)]
  linarith
lemma outward_re {u v:ℂ} {L c:ℝ} (a:c/2 ≤ u.re)
    (b:‖u‖^2 = L*(u.re-c/2))
    (h:0 ≤ 2*u.re*v.re + 2*u.im*v.im-L*v.re) :
    0 ≤ (u * (u-c) * conj v).re:=by
  simp only [Complex.mul_re,Complex.mul_im,Complex.sub_re,Complex.sub_im,Complex.ofReal_re,
    Complex.ofReal_im,Complex.conj_re,Complex.conj_im]
  rw [Complex.sq_norm,Complex.normSq_apply] at b
  refine (mul_nonneg (sub_nonneg.mpr a) h).trans_eq ?_
  linear_combination v.re * b
end Tang.GammaTest
namespace Tang.GammaTest
open Tang.Path Mellin
open scoped ComplexConjugate
noncomputable def testPoint (n q X:ℝ):=(2*n*X + q*(2*n+q))/(2*(n+q))
lemma contact {n q c X L:ℝ} {u d:ℝ → ℂ}
    (hc:0 ≤ c) (hx:c < X) (hn:X < n) (lp:0 < L) (ll:L < n) (qp:0 ≤ q)
    (ineq:testPoint n q X ^ 2 ≤ L*(X-c/2))
    (a:u 0 = 0) (b:Tendsto u atTop (𝓝 (n:ℂ)))
    (der:∀ s,0 ≤ s → HasDerivAt u (d s) s)
    (el:∀ s,0 ≤ s → ‖u s‖ + ‖(n:ℂ)-u s‖ ≤ n+q) :
    ∃ s,0 < s ∧ X ≤ (u s).re ∧ ‖u s‖^2 = L*((u s).re-c/2) ∧
      0 ≤ (u s * (u s-c) * conj (d s)).re:=by
  let f (s:ℝ):=‖u s‖^2-L*((u s).re-c/2)
  have np:=lp.trans ll
  have yr:Tendsto (fun s => (u s).re) atTop (𝓝 n) :=
    (Complex.continuous_re.continuousAt.tendsto.comp b)
  have fr:Tendsto f atTop (𝓝 (n^2-L*(n-c/2))):=by
    have h:=(b.norm.pow 2).sub ((yr.sub_const (c/2)).const_mul L)
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos np] at h
    exact h
  have fp:0 < n^2-L*(n-c/2):=by nlinarith
  obtain ⟨T,tp,xt,ft⟩:=((eventually_gt_atTop (0:ℝ)).and
    ((yr.eventually (lt_mem_nhds hn)).and (fr.eventually (lt_mem_nhds fp)))).exists
  have cu:ContinuousOn u (Icc 0 T):=fun s hs => (der _ hs.1).continuousAt.continuousWithinAt
  have cr:ContinuousOn (fun s => (u s).re) (Icc 0 T) :=
    Complex.continuous_re.comp_continuousOn cu
  have cf:ContinuousOn f (Icc 0 T) :=
    (cu.norm.pow 2).sub (continuousOn_const.mul (cr.sub continuousOn_const))
  have low:∀ y ∈ Icc 0 T,(u y).re = X → f y ≤ 0:=by
    intro y hy ey
    have r:=ellipseBound np qp (el _ hy.1)
    rw [ey] at r
    unfold f
    rw [ey,sub_nonpos]
    exact (pow_le_pow_left₀ (norm_nonneg _) r 2).trans ineq
  obtain ⟨s,st,xs,zs,ps⟩:=last_contact tp (hc.trans_lt hx) cf cr
    (by rw [a,Complex.zero_re]) xt ft low
  have e:=sub_eq_zero.mp zs
  refine ⟨s,st.1,xs,e,outward_re (by linarith) e ?_⟩
  have z:=der _ st.1.le
  have w:=Complex.reCLM.hasFDerivAt.comp_hasDerivAt s z
  have sign:=outward (f:=f) (z.norm_sq.sub ((w.sub_const (c/2)).const_mul L)) st.2 zs ps
  rw [Complex.inner,Complex.mul_re,Complex.conj_re,Complex.conj_im,Complex.reCLM_apply] at sign
  linarith
noncomputable def u (n:ℕ) (p:ℂ[X]) (F:ℂ → ℂ) (v:ℝ):=(n:ℂ)*(1-z p F v)
noncomputable def du (n:ℕ) (g:ℂ → ℂ) (v:ℝ):=(slow n v:ℂ)*drift n g v^2
variable {n:ℕ} {p:ℂ[X]} {F g:ℂ → ℂ} {v q c X L:ℝ}
lemma arc (S:Spin n p F g)
    (hc:0 ≤ c) (hx:c < X) (hn:X < n) (lp:0 < L) (ll:L < n) (qp:0 ≤ q)
    (qg:2*lineSq (oddPart g) ≤ q)
    (ineq:testPoint n q X ^ 2 ≤ L*(X-c/2)) :
    ∃ s,0 < s ∧ X ≤ (u n p F s).re ∧ ‖u n p F s‖^2 = L*((u n p F s).re-c/2) ∧
      0 ≤ (u n p F s * (u n p F s-c) * conj (du n g s)).re:=by
  apply contact hc hx hn lp ll qp ineq
  · rw [u,S.pathZero,sub_self,mul_zero]
  · have h:=(S.pathLimit.const_sub 1).const_mul (n:ℂ)
    rw [sub_zero,mul_one] at h
    rw [Complex.ofReal_natCast]
    exact h
  · intro s hs
    have d:=(S.pathD hs).const_add (n:ℂ)
    have eq:u n p F = fun v => (n:ℂ) + -(n:ℂ)*z p F v:=by
      ext v
      unfold u
      ring
    rw [eq]
    exact d
  intro s hs
  rw [u,Complex.ofReal_natCast,show (n:ℂ)-n*(1-z p F s) = n*z p F s by ring,norm_mul,norm_mul,Complex.norm_natCast]
  linarith [S.ellipse hs]
end Tang.GammaTest
namespace Tang.GammaTest
open Tang.Path Mellin
open scoped ComplexConjugate
variable {n:ℕ} {p:ℂ[X]} {F g:ℂ → ℂ} {v c:ℝ}
lemma deriv_pair (S:Spin n p F g) {w:ℂ} (hw:w ∈ ball (0:ℂ) 1) :
    deriv (Q p F) (phi p F w) * g w^2 = -(n:ℂ):=by
  have h:(Q p F ∘ phi p F) =ᶠ[𝓝 w] id:=by
    filter_upwards [isOpen_ball.mem_nhds hw] with t ht
    exact S.toInverse.normalizedEq (ball_subset_closedBall ht)
  have d:DifferentiableAt ℂ (Q p F) (phi p F w) :=
    ((p.differentiable.differentiableAt.comp _ (differentiableAt_id.const_mul (F 0))).div_const _)
  have e:deriv (Q p F) (phi p F w) * deriv (phi p F) w = 1:=by
    have r:=d.hasDerivAt.comp w (S.toInverse.normalizedAnalytic w hw).differentiableAt.hasDerivAt
    exact (r.congr_of_eventuallyEq h.symm).unique (hasDerivAt_id w)
  rw [S.rootD _ hw]
  linear_combination -(n:ℂ) * e
lemma deriv_arc (S:Spin n p F g) (hv:0 ≤ v) :
    deriv (Q p F) (z p F v) * du n g v = -(n:ℂ)*Real.exp (-v):=by
  rw [du,drift,mul_pow,← mul_assoc ((slow n v):ℂ),← Complex.ofReal_pow,← Complex.ofReal_mul,scales,
    mul_left_comm,z,deriv_pair S (tDisk hv),mul_comm]
lemma slope_sign {n c t E:ℝ} {Z v k:ℂ} (np:0 < n) (tp:0 < t) (ep:0 < E)
    (d:k*v = -(n:ℂ)*E)
    (s:0 ≤ ((n:ℂ)*(1-Z) * ((n:ℂ)*(1-Z)-c) * conj v).re) :
    ((1-Z) * ((1-c/n:ℝ)-Z) * (k/t)).re ≤ 0:=by
  have pn:=Complex.ofReal_ne_zero.mpr np.ne'
  have pt:=Complex.ofReal_ne_zero.mpr tp.ne'
  have pe:=Complex.ofReal_ne_zero.mpr ep.ne'
  have vn:v ≠ 0:=right_ne_zero_of_mul (d.trans_ne (mul_ne_zero (neg_ne_zero.mpr pn) pe))
  have a:(1-Z) * ((1-c/n:ℝ)-Z) * (k/t) * ((n*t*‖v‖^2:ℝ):ℂ) =
      ((-E:ℝ):ℂ)*((n:ℂ)*(1-Z) * ((n:ℂ)*(1-Z)-c) * conj v):=by
    rw [Complex.ofReal_sub,Complex.ofReal_one,Complex.ofReal_div,Complex.ofReal_mul,
      Complex.ofReal_mul,Complex.ofReal_neg,Complex.sq_norm,← Complex.mul_conj]
    field_simp
    linear_combination (1-Z)*((n:ℂ)*(1-Z)-c)*conj v * d
  have b:=congrArg Complex.re a
  rw [Complex.re_mul_ofReal,Complex.re_ofReal_mul] at b
  exact nonpos_of_mul_nonpos_left (b.trans_le (mul_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr ep.le) s)) (by positivity)
lemma log_sign (S:Spin n p F g) (hv:0 < v)
    (s:0 ≤ (u n p F v * (u n p F v-c) * conj (du n g v)).re) :
    ((1-z p F v)*((1-c/n:ℝ)-z p F v)*logDeriv (Q p F) (z p F v)).re ≤ 0:=by
  rw [logDeriv_apply,S.pathEq hv.le]
  refine slope_sign (v:=du n g v) S.toInverse.pos (tPos hv) (Real.exp_pos (-v)) ?_ ?_
  · rw [Complex.ofReal_natCast]
    exact deriv_arc S hv.le
  rw [Complex.ofReal_natCast]
  exact s
end Tang.GammaTest
namespace Tang.GammaTest
open Tang.Path Mellin
open scoped ComplexConjugate
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/47720e717a2b732de1be6f1b5f98e4b5948bf838/proofs/Erdos699.erdos_szekeres_strengthening.R1.H2.R1.H2.lean#L423-L434 (via LTS Wiki)
lemma deriv_prod_X_sub_C_eval_root {i:ℕ} (x:Fin i → ℂ) (a:Fin i) :
    (Polynomial.derivative (∏ b:Fin i,(Polynomial.X - Polynomial.C (x b)))).eval (x a) =
      ∏ b ∈ (Finset.univ:Finset (Fin i)).erase a,(x a - x b):=by
  have huniv:(Finset.univ:Finset (Fin i)) = insert a (Finset.univ.erase a) :=
    (Finset.insert_erase (Finset.mem_univ a)).symm
  conv_lhs => rw [huniv,Finset.prod_insert (Finset.notMem_erase a Finset.univ)]
  rw [Polynomial.derivative_mul,
    show Polynomial.derivative (Polynomial.X - Polynomial.C (x a)) = 1 by simp,one_mul,
    Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_sub,Polynomial.eval_X,
    Polynomial.eval_C,sub_self,zero_mul,add_zero,Polynomial.eval_prod]
  refine Finset.prod_congr rfl fun b _ => ?_
  simp
variable {n:ℕ} {p:ℂ[X]} {F g:ℂ → ℂ} {Z:ℂ}
structure Factorization (n:ℕ) (p:ℂ[X]) (F:ℂ → ℂ) where
  a:Fin n → ℂ
  j:Fin n
  lead:ℂ
  lead_ne:lead ≠ 0
  root:a j = 1
  bound:∀ i,‖p.eval 0‖ ≤ ‖a i‖
  form:∀ w,Q p F w = lead * ∏ i,(w-a i)
lemma normalized_factors (S:Inverse n p F):Nonempty (Factorization n p F):=by
  obtain ⟨r,b,h⟩:=factors S.good S.deg
  have val (w:ℂ):p.eval w = ∏ i,(w-r i):=by rw [h,eval_prod];simp
  have root:=S.root
  rw [val,Finset.prod_eq_zero_iff] at root
  obtain ⟨j,_,ej⟩:=root
  have f:=S.centerPos
  have e:p.eval 0 = ∏ i,-r i:=by simp [val]
  refine ⟨fun i => r i/F 0,j,(F 0)^n/p.eval 0,div_ne_zero (pow_ne_zero n f) S.atZero,?_,?_,?_⟩
  · rw [← sub_eq_zero.mp ej,div_self f]
  · intro i
    rw [norm_div,le_div_iff₀ (norm_pos_iff.mpr f)]
    refine (mul_le_of_le_one_right (norm_nonneg _) S.leOne).trans ?_
    rw [e,← Finset.mul_prod_erase _ _ (Finset.mem_univ i),norm_mul,norm_neg]
    apply mul_le_of_le_one_right (norm_nonneg _)
    rw [norm_prod]
    exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun j _ => by simpa using b j)
  intro w
  rw [Q,val,div_mul_eq_mul_div,show (F 0)^n = ∏ _:Fin n,F 0 by simp,
    ← Finset.prod_mul_distrib]
  refine congrArg (· / p.eval 0) (Finset.prod_congr rfl fun i _ => ?_)
  rw [mul_sub,mul_div_cancel₀ _ f]
namespace Factorization
variable (A:Factorization n p F)
lemma inverse_sum (nz:Q p F Z ≠ 0) :
    logDeriv (Q p F) Z = ∑ i,(Z-A.a i)⁻¹:=by
  have eq:Q p F = fun w => A.lead * ∏ i,(w-A.a i):=funext A.form
  have h:=nz
  rw [A.form] at h
  have a:=Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul h)
  rw [eq,logDeriv_const_mul Z _ A.lead_ne]
  have l:=logDeriv_prod (f:=fun i w => w - A.a i) (s:=Finset.univ) (x:=Z)
    a (fun _ _ => differentiableAt_id.sub_const _)
  rw [show (∏ i, fun w : ℂ => w - A.a i) = (fun w => ∏ i, (w - A.a i)) by funext w; rw [Finset.prod_apply]] at l
  refine l.trans (Finset.sum_congr rfl ?_)
  intro i _
  rw [logDeriv_apply,((hasDerivAt_id' Z).sub_const _).deriv,one_div]
lemma derivative_one :
    deriv (Q p F) 1 = A.lead * ∏ i ∈ Finset.univ.erase A.j,(1-A.a i):=by
  let R:ℂ[X]:=∏ i,(Polynomial.X-C (A.a i))
  have e:Q p F = fun w => A.lead * R.eval w:=by
    funext w
    rw [A.form]
    simp only [R,eval_prod,eval_sub,eval_X,eval_C]
  have h:R.derivative.eval (A.a A.j) =
      ∏ i ∈ Finset.univ.erase A.j,(A.a A.j-A.a i) :=
    deriv_prod_X_sub_C_eval_root A.a A.j
  rw [A.root] at h
  rw [e,deriv_const_mul_field,R.deriv,h]
noncomputable def ratio (Z:ℂ) (i:Fin n):=‖1-A.a i‖/‖Z-A.a i‖
lemma product (nz:Q p F Z ≠ 0) :
    (∏ i ∈ Finset.univ.erase A.j,A.ratio Z i) * ‖Q p F Z‖ =
      ‖deriv (Q p F) 1‖ * ‖1-Z‖:=by
  have h:=nz
  rw [A.form] at h
  have ne:(∏ i ∈ Finset.univ.erase A.j,‖Z-A.a i‖) ≠ 0:=by
    rw [← norm_prod,norm_ne_zero_iff]
    exact Finset.prod_ne_zero_iff.mpr (fun i _ => Finset.prod_ne_zero_iff.mp
      (right_ne_zero_of_mul h) i (Finset.mem_univ _))
  simp only [ratio,Finset.prod_div_distrib,A.form,A.derivative_one,norm_mul,norm_prod]
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ A.j),A.root,norm_sub_rev Z 1]
  field_simp
end Factorization
end Tang.GammaTest
namespace Tang.GammaTest
open Tang.Path Mellin
open scoped ComplexConjugate
lemma ratio_bound {Z A:ℂ} {s:ℝ} (h:s ≤ ‖A‖^2)
    (nz:Z-A ≠ 0) :
    (s-‖Z‖^2) * (‖1-A‖/‖Z-A‖)^2 ≤ (s-‖Z‖^2) + ‖1-Z‖^2 +
      2*((1-Z) * (s-Z) * (Z-A)⁻¹).re:=by
  have e (w:ℂ):(w*(Z-A)⁻¹).re*‖Z-A‖^2 = (w*conj (Z-A)).re:=by
    rw [← Complex.re_mul_ofReal,Complex.sq_norm,← Complex.mul_conj,mul_assoc,
      inv_mul_cancel_left₀ nz]
  rw [div_pow,← mul_div_assoc,div_le_iff₀ (by positivity),add_mul,mul_assoc 2,e]
  have m:=mul_nonneg (sq_nonneg ‖1-Z‖) (sub_nonneg.mpr h)
  simp only [Complex.sq_norm,Complex.normSq_apply,Complex.mul_re,Complex.mul_im,
    Complex.sub_re,Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im,Complex.one_re,
    Complex.one_im,Complex.conj_re,Complex.conj_im] at m ⊢
  linarith only [m]
namespace Factorization
variable {n:ℕ} {p:ℂ[X]} {F g:ℂ → ℂ} {Z:ℂ}
    {c X L s:ℝ} (A:Factorization n p F)
lemma square_sum (nz:Q p F Z ≠ 0) (h:s ≤ ‖p.eval 0‖^2)
    (k:((1-Z)*(s-Z)*logDeriv (Q p F) Z).re ≤ 0) :
    (s-‖Z‖^2) * ∑ i ∈ Finset.univ.erase A.j,A.ratio Z i ^ 2 ≤
      n * ((s-‖Z‖^2) + ‖1-Z‖^2):=by
  have hq:=nz
  rw [A.form] at hq
  have m (i:Fin n):=ratio_bound (Z:=Z)
    (h.trans (pow_le_pow_left₀ (norm_nonneg _) (A.bound i) 2))
    (Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul hq) i (Finset.mem_univ _))
  have a:=Finset.sum_le_sum (s:=Finset.univ) (fun i _ => m i)
  rw [← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,← Finset.mul_sum,← Complex.re_sum,← Finset.mul_sum,← A.inverse_sum nz] at a
  have z:A.ratio Z A.j = 0:=by rw [ratio,A.root,sub_self,norm_zero,zero_div]
  have e:∑ i ∈ Finset.univ.erase A.j,A.ratio Z i ^ 2 = ∑ i,A.ratio Z i ^ 2:=by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ A.j),z]
    norm_num
  rw [e]
  exact a.trans (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos (by norm_num) k))
end Factorization
lemma radial_identity {n L c:ℝ} {Z:ℂ} (np:0 < n)
    (h:‖(n:ℂ)*(1-Z)‖^2 = L*(((n:ℂ)*(1-Z)).re-c/2)) :
    (1-c/n)-‖Z‖^2 = (((n:ℂ)*(1-Z)).re-c/2)*(2-L/n)/n ∧
      n*‖1-Z‖^2 = (((n:ℂ)*(1-Z)).re-c/2)*L/n:=by
  rw [norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos np] at h
  constructor
  · have e:‖1-Z‖^2 = 1+‖Z‖^2-2*Z.re:=by
      rw [Complex.sq_norm,Complex.normSq_sub,← Complex.sq_norm,← Complex.sq_norm,
        norm_one,one_pow,one_mul,Complex.conj_re]
    rw [e,Complex.re_ofReal_mul,Complex.sub_re,Complex.one_re] at h
    rw [Complex.re_ofReal_mul,Complex.sub_re,Complex.one_re]
    field_simp
    linear_combination -2*h
  rw [eq_div_iff np.ne']
  linear_combination h
end Tang.GammaTest
namespace Tang.GammaTest
open Tang.Path Mellin
open scoped ComplexConjugate
variable {n:ℕ} {p:ℂ[X]} {F g:ℂ → ℂ} {Z:ℂ} {v c X L q M:ℝ}
noncomputable def power (n L:ℝ) :=
  (n-1)/2 * Real.log ((n+L/(2-L/n))/(n-1))
lemma contact_price (S:Spin n p F g) (hc:n*(1-‖p.eval 0‖^2) ≤ c)
    (hx:c/2 < (u n p F v).re)
    (lp:0 < L) (ll:L < n) (hv:0 < v)
    (e:‖u n p F v‖^2 = L*((u n p F v).re-c/2))
    (s:0 ≤ (u n p F v * (u n p F v-c) * conj (du n g v)).re)
    (A:Factorization n p F) :
    ∑ i ∈ Finset.univ.erase A.j,A.ratio (z p F v) i ^ 2 ≤ (n:ℝ)+L/(2-L/n):=by
  have np:=S.toInverse.pos
  have h:1-c/n ≤ ‖p.eval 0‖^2:=by
    rw [sub_le_comm,le_div_iff₀ np,mul_comm]
    exact hc
  have nz:Q p F (z p F v) ≠ 0:=(S.pathEq hv.le).trans_ne (Complex.ofReal_ne_zero.mpr (tPos hv).ne')
  have m:=A.square_sum nz h (log_sign S hv s)
  have ueq:u n p F v = ((n:ℝ):ℂ)*(1-z p F v):=by rw [u,Complex.ofReal_natCast]
  rw [ueq] at hx e
  obtain ⟨a,b⟩:=radial_identity np e
  have lt:0 < 2-L/n:=by linarith [(div_lt_one np).mpr ll]
  rw [a,mul_add,b] at m
  have dp:=sub_pos.mpr hx
  apply le_of_mul_le_mul_left _ (div_pos (mul_pos dp lt) np)
  refine m.trans_eq ?_
  have ll':0 < (n:ℝ)*2-L:=by linarith
  field_simp
lemma mean_price (A:Factorization n p F) (b:(n:ℝ)-1 ≤ M)
    (h:∑ i ∈ Finset.univ.erase A.j,A.ratio Z i ^ 2 ≤ M) :
    ∏ i ∈ Finset.univ.erase A.j,A.ratio Z i ≤ Real.exp (((n:ℝ)-1)/2*Real.log (M/(n-1))):=by
  have count:((Finset.univ.erase A.j).card:ℝ) = n-1:=by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ,Fintype.card_fin,
      Nat.cast_sub (by have:=A.j.isLt;omega),Nat.cast_one]
  by_cases hp:∀ i ∈ Finset.univ.erase A.j,0 < A.ratio Z i
  · have a:=meanLog _ hp count.le b h
    rw [count,sub_self,zero_div,add_zero,← Real.log_prod (fun i hi => (hp i hi).ne')] at a
    have e:=Real.exp_le_exp.mpr a
    rw [Real.exp_log (Finset.prod_pos hp)] at e
    exact e
  push Not at hp
  obtain ⟨i,hi,k⟩:=hp
  have e:A.ratio Z i = 0:=k.antisymm (by unfold Factorization.ratio; positivity)
  rw [Finset.prod_eq_zero hi e]
  exact (Real.exp_pos _).le
lemma gamma_norm (S:Spin n p F g) :
    ‖deriv (Q p F) 1‖ = (1/‖g 0‖^2)*n:=by
  have e:=deriv_pair S (mem_ball_self (x:=(0:ℂ)) one_pos)
  rw [S.toInverse.zero] at e
  have m:=congrArg norm e
  rw [norm_mul,norm_pow,norm_neg,Complex.norm_natCast] at m
  have t:=right_ne_zero_of_mul (m.trans_ne S.toInverse.pos.ne')
  rw [div_mul_eq_mul_div,one_mul,eq_div_iff t,m]
theorem exact_test (S:Spin n p F g)
    (hc:n*(1-‖p.eval 0‖^2) ≤ c) (hx:c < X) (hn:X < n)
    (lp:0 < L) (ll:L < n) (qp:0 ≤ q) (qg:2*lineSq (oddPart g) ≤ q)
    (ineq:testPoint n q X ^ 2 ≤ L*(X-c/2)) :
    (1/‖g 0‖^2)*Real.sqrt (L*(X-c/2)) ≤ Real.exp (power n L):=by
  have np:=S.toInverse.pos
  have cp:0 ≤ c:=(mul_nonneg np.le (sub_nonneg.mpr (pow_le_one₀
    (norm_nonneg _) S.toInverse.pUpper))).trans hc
  obtain ⟨v,hv,xv,e,s⟩:=arc S cp hx hn lp ll qp qg ineq
  obtain ⟨A⟩:=normalized_factors S.toInverse
  have zlow:c/2 < (u n p F v).re:=by linarith
  have lt:0 < 2-L/n:=by linarith [(div_lt_one np).mpr ll]
  have h:=contact_price S hc zlow lp ll hv e s A
  have b:(n:ℝ)-1 ≤ n+L/(2-L/n):=by linarith [div_pos lp lt]
  have m:=mean_price A b h
  have nz:Q p F (z p F v) ≠ 0 :=
    (S.pathEq hv.le).trans_ne (Complex.ofReal_ne_zero.mpr (tPos hv).ne')
  have l:Real.sqrt (L*(X-c/2)) ≤ ‖u n p F v‖:=by
    apply Real.sqrt_le_iff.mpr
    rw [e]
    exact ⟨norm_nonneg _,mul_le_mul_of_nonneg_left (by linarith) lp.le⟩
  have unit:‖Q p F (z p F v)‖ ≤ 1:=by
    rw [S.pathEq hv.le,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (tPos hv)]
    exact (tLt _).le
  refine (mul_le_mul_of_nonneg_left l (by positivity:0 ≤ 1/‖g 0‖^2)).trans ?_
  rw [u,norm_mul,Complex.norm_natCast,← mul_assoc,← gamma_norm S,← A.product nz]
  exact (mul_le_of_le_one_right (Finset.prod_nonneg
    (fun _ _ => by unfold Factorization.ratio; positivity)) unit).trans m
end Tang.GammaTest
namespace Tang.GammaTest
open Tang.Path Mellin
open scoped ComplexConjugate
variable {n q L c X:ℝ}
noncomputable def theta (n q:ℝ):=q*(2*n+q)/(n+q)^2
noncomputable def disc (n q L c:ℝ) :=
  (L-n*theta n q)^2 - 4*(1-theta n q)*(L*c/2+theta n q*q*(2*n+q)/4)
noncomputable def rightX (n q L c:ℝ) :=
  (L-n*theta n q+Real.sqrt (disc n q L c))/(2*(1-theta n q))
lemma quadratic_test (np:0 < n) (qp:0 ≤ q) (dc:0 ≤ disc n q L c) :
    testPoint n q (rightX n q L c) ^ 2 = L*(rightX n q L c-c/2):=by
  have ne:0 < 1-theta n q:=by
    rw [sub_pos,theta,div_lt_one (by positivity)]
    nlinarith
  have e (x:ℝ):testPoint n q x ^ 2 =
      (1-theta n q)*x^2 + n*theta n q*x + theta n q*q*(2*n+q)/4:=by
    unfold testPoint theta
    field_simp
    ring
  rw [e,rightX]
  have r:=Real.sq_sqrt dc
  conv_rhs at r => unfold disc
  apply mul_left_cancel₀ (show 4*(1-theta n q) ≠ 0 by positivity)
  generalize theta n q = a at ne r ⊢
  generalize Real.sqrt (disc n q L c) = x at r ⊢
  field_simp
  linear_combination 4*r
lemma first_power (np:1 < n) (lp:0 < L) (ll:L < n) :
    power n L ≤ 1/2 + L/(2*(2-L/n)):=by
  have npos:0 < n:=by linarith
  have one:=sub_pos.mpr np
  have b:0 < 2-L/n:=by linarith [(div_lt_one npos).mpr ll]
  apply (mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos
    (show 0 < (n+L/(2-L/n))/(n-1) by positivity)) (by positivity:0 ≤ (n-1)/2)).trans_eq
  rw [mul_sub,mul_one,mul_comm ((n-1)/2),div_mul_div_cancel₀ one.ne',div_mul_eq_div_div_swap]
  ring
theorem finite_test {m:ℕ} {p:ℂ[X]} {F g:ℂ → ℂ} (S:Spin m p F g)
    (hc:m*(1-‖p.eval 0‖^2) ≤ c) (hx:c < X) (hn:X < m)
    (lp:0 < L) (ll:L < m) (qp:0 ≤ q) (qg:2*lineSq (oddPart g) ≤ q)
    (ineq:testPoint m q X ^ 2 ≤ L*(X-c/2)) :
    1/‖g 0‖^2 ≤ Real.exp (1/2+L/(2*(2-L/m)))/Real.sqrt (L*(X-c/2)):=by
  have np:=S.toInverse.pos
  have cp:0 ≤ c:=(mul_nonneg np.le (sub_nonneg.mpr (pow_le_one₀
    (norm_nonneg _) S.toInverse.pUpper))).trans hc
  have xp:0 < X-c/2:=by linarith
  rw [le_div_iff₀ (by positivity)]
  exact (exact_test S hc hx hn lp ll qp qg ineq).trans
    (Real.exp_le_exp.mpr (first_power (by linarith [S.toInverse.nr]) lp ll))
theorem finite_gamma {m:ℕ} {p:ℂ[X]} {F g:ℂ → ℂ} (S:Spin m p F g)
    (hc:m*(1-‖p.eval 0‖^2) ≤ c) (lp:0 < L) (ll:L < m)
    (qp:0 ≤ q) (qg:2*lineSq (oddPart g) ≤ q)
    (dc:0 ≤ disc m q L c)
    (hx:c < rightX m q L c) (hn:rightX m q L c < m) :
    1/‖g 0‖^2 ≤ Real.exp (1/2+L/(2*(2-L/m)))/Real.sqrt (L*(rightX m q L c-c/2)) :=
  finite_test S hc hx hn lp ll qp qg (quadratic_test S.toInverse.pos qp dc).le
end Tang.GammaTest
namespace Tang.GammaTest
open Tang.Path Mellin
open scoped ComplexConjugate
variable {n s b:ℝ}
lemma log_bound (a:0 ≤ s) (h:s < n) :
    Real.log (n/(n-s)) ≤ s/n + s^2/(2*n*(n-s)):=by
  have np:=a.trans_lt h
  have q:=sub_pos.mpr h
  have p:=div_pos np q
  have x:1 ≤ n/(n-s):=(one_le_div q).mpr (by linarith)
  refine (Real.self_le_sinh_iff.mpr (Real.log_nonneg x)).trans_eq ?_
  rw [Real.sinh_eq,Real.exp_neg,Real.exp_log p]
  field_simp
  ring
lemma finite_correction (nh:100 ≤ n) (sl:2 ≤ s) (sh:s ≤ 3.27) :
    2*power n (2*s) ≤
      1+s+(-1/2-s+s^2/2*((n-1)/(n-s)))/n:=by
  have a:0 < n:=by linarith
  have t:1 < n:=by linarith
  have u:s < n:=by linarith
  have h:0 < 2*n-2*s:=by linarith
  have c:=sub_pos.mpr t
  have d:=sub_pos.mpr u
  have e:(n+2*s/(2-2*s/n))/(n-1) = n/(n-1)*(n/(n-s)):=by
    field_simp
    ring
  rw [power,e,Real.log_mul (by positivity) (by positivity),← mul_assoc,
    show 2*((n-1)/2) = n-1 by ring]
  refine (mul_le_mul_of_nonneg_left (add_le_add (log_bound zero_le_one t)
    (log_bound (by linarith) u)) c.le).trans_eq ?_
  field_simp
  ring
lemma power_bound (nh:100 ≤ n) (bp:0 ≤ b) (bh:b ≤ 1.463)
    (e:s = 2+b/2+b^2/4) :
    2*power n (2*s) ≤ 1+s+0.012*b:=by
  have sl:2 ≤ s:=by nlinarith
  have sm:s ≤ 2+0.866*b:=by nlinarith
  have sh:s ≤ 3.27:=by linarith
  have np:0 < n:=by linarith
  have g:(n-1)/(n-s) ≤ 1.025:=(div_le_iff₀ (by linarith:0 < n-s)).mpr (by linarith)
  have w:=mul_le_mul_of_nonneg_left g (show 0 ≤ s^2/2 by positivity)
  refine (finite_correction nh sl sh).trans (add_le_add_right ?_ _)
  rw [div_le_iff₀ np]
  nlinarith [mul_nonneg (sub_nonneg.mpr sl) (sub_nonneg.mpr sh)]
end Tang.GammaTest
namespace Tang.GammaTest
open Tang.Path Mellin
open scoped ComplexConjugate
variable {n x y s b q c L:ℝ}
noncomputable def scale (b:ℝ):=4+b+b^2/2
noncomputable def anchor (b:ℝ) :=
  (scale b-2*b+Real.sqrt (scale b*(scale b-4*b)))/2
lemma anchor_props (bp:0 ≤ b) (bh:b ≤ 1.463) :
    1 ≤ anchor b ∧ anchor b ≤ 4 ∧ anchor b+b ≤ scale b ∧
      (anchor b+b)^2 = scale b*anchor b:=by
  have lo:4 ≤ scale b:=by unfold scale;nlinarith
  have p:0 ≤ scale b-4*b:=by
    unfold scale
    nlinarith [mul_nonneg (by linarith:0 ≤ 2-b) (by linarith:0 ≤ 4-b)]
  have eq:(anchor b+b)^2 = scale b*anchor b:=by
    unfold anchor
    linear_combination (1/4)*Real.sq_sqrt (mul_nonneg (by linarith:0 ≤ scale b) p)
  have a:1 ≤ anchor b:=by
    have t:2 ≤ scale b - 2*b:=by unfold scale; nlinarith
    unfold anchor
    linarith [Real.sqrt_nonneg (scale b*(scale b-4*b))]
  have r:anchor b + 2*b ≤ scale b:=by
    apply le_of_mul_le_mul_left _ (by linarith:0 < anchor b)
    nlinarith
  have m:anchor b ≤ 4:=by unfold scale at r; nlinarith
  exact ⟨a,m,by linarith,eq⟩
lemma test_shift (np:0 < n) (qp:0 ≤ q) (qb:q ≤ 0.962*b)
    (bp:0 ≤ b) (bh:b ≤ 1.463) (cb:c ≤ 0.002*b)
    (lp:4 ≤ L) (xp:1 ≤ x) (xm:x+b ≤ L) (e:(x+b)^2 = L*x) :
    testPoint n q (x+0.06*b) ^ 2 ≤ L*(x+0.06*b-c/2):=by
  have xp':0 < x:=by linarith
  have tp:0 ≤ testPoint n q (x+0.06*b):=by unfold testPoint; positivity
  have up:testPoint n q (x+0.06*b) ≤ x+0.06*b+q:=by
    rw [testPoint,div_le_iff₀ (by positivity)]
    nlinarith
  have z:testPoint n q (x+0.06*b) ≤ x+b+0.022*b:=by linarith
  refine (pow_le_pow_left₀ tp z 2).trans ?_
  nlinarith [mul_le_mul_of_nonneg_right xm bp,
    mul_le_mul_of_nonneg_left cb (by linarith:0 ≤ L),
    mul_le_mul_of_nonneg_left (show 0.000484*b ≤ 0.015*L by linarith) bp]
lemma log_shift (bp:0 ≤ b) (bh:b ≤ 1.463) (xp:1 ≤ x) (xh:x ≤ 4)
    (l:x+0.059*b ≤ y):0.012*b ≤ Real.log (y/x):=by
  have x0:0 < x:=by linarith
  have y0:0 < y:=by linarith
  refine le_trans ?_ (Real.one_sub_inv_le_log_of_pos (div_pos y0 x0))
  rw [le_sub_comm,inv_div,div_le_iff₀ y0]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left l (by linarith:0 ≤ 1-0.012*b))
  nlinarith
lemma price_shift (nh:100 ≤ n) (bp:0 ≤ b) (bh:b ≤ 1.463)
    (xp:1 ≤ x) (xh:x ≤ 4) (l:x+0.059*b ≤ y) :
    Real.exp (power n (scale b))/Real.sqrt (scale b*y) ≤
      Real.exp (1/2+scale b/4)/Real.sqrt (scale b*x):=by
  have x0:0 < x:=by linarith
  have y0:0 < y:=by linarith
  have s0:0 < scale b:=by unfold scale; positivity
  have e:=power_bound (s:=scale b/2) nh bp bh (by unfold scale; ring)
  rw [show 2*(scale b/2) = scale b by ring] at e
  have f:=log_shift bp bh xp xh l
  rw [Real.log_div y0.ne' x0.ne'] at f
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  rw [Real.log_div (by positivity) (by positivity),Real.log_div (by positivity) (by positivity),
    Real.log_exp,Real.log_exp,Real.log_sqrt (by positivity),Real.log_sqrt (by positivity),
    Real.log_mul s0.ne' y0.ne',Real.log_mul s0.ne' x0.ne']
  linarith
end Tang.GammaTest
namespace Tang.GammaTest
open Tang.Path Mellin
open scoped ComplexConjugate
variable {n:ℕ} {p:ℂ[X]} {F g:ℂ → ℂ} {b r:ℝ}
theorem large_test (S:Spin n p F g) (nh:100 ≤ n)
    (bp:0 ≤ b) (bh:b ≤ 1.463)
    (cb:n*(1-‖p.eval 0‖^2) ≤ 0.002*b)
    (qg:2*lineSq (oddPart g) ≤ 0.962*b) :
    1/‖g 0‖^2 ≤ Real.exp (1/2+scale b/4)/Real.sqrt (scale b*anchor b):=by
  have nh':100 ≤ (n:ℝ):=by exact_mod_cast nh
  have low:4 ≤ scale b:=by unfold scale; nlinarith
  have lp:0 < scale b:=by linarith
  have high:scale b < n:=by unfold scale; nlinarith
  obtain ⟨a,z,x,e⟩:=anchor_props bp bh
  have qp:0 ≤ 0.962*b:=by positivity
  have hx:0.002*b < anchor b+0.06*b:=by linarith
  have hn:anchor b+0.06*b < n:=by linarith
  have y:0 < anchor b+0.06*b-0.002*b/2:=by linarith
  have eq:=test_shift S.toInverse.pos qp le_rfl bp bh (le_refl (0.002*b)) low a x e
  refine le_trans ?_ (price_shift nh' bp bh a z
    (show anchor b + 0.059*b ≤ anchor b+0.06*b-0.002*b/2 by linarith))
  rw [le_div_iff₀ (by positivity)]
  exact exact_test S cb hx hn lp high qp qg eq
theorem large_gamma (S:Spin n p F g) (nh:100 ≤ n)
    (rp:0 ≤ r) (rh:r ≤ 1.406)
    (small:n*(1-‖p.eval 0‖) ≤ 1/10^10)
    (qg:2*lineSq (oddPart g) ≤ 1.0001*r) :
    let b:=1.04*r+1/10^7
    1/‖g 0‖^2 ≤ Real.exp (1/2+scale b/4)/Real.sqrt (scale b*anchor b):=by
  apply large_test S nh
  · positivity
  · linarith
  · have k:1-‖p.eval 0‖^2 ≤ 2*(1-‖p.eval 0‖):=by nlinarith [sq_nonneg (1-‖p.eval 0‖)]
    linarith [mul_le_mul_of_nonneg_left k S.toInverse.pos.le]
  linarith
end Tang.GammaTest
end
section
namespace Tang.PairInterp
open Finset
open scoped ComplexConjugate
variable {n m:ℕ} {v:Fin m × Bool → ℂ} {P:ℂ[X]} {t:ℂ}
lemma split (f:Fin m × Bool → ℂ) (j:Fin m) (b:Bool) :
    ∏ i ∈ Finset.univ.erase (j,b),f i =
      f (j,!b) * ∏ l ∈ Finset.univ.erase j,f (l,true)*f (l,false):=by
  have e:Finset.univ.erase (j,b) = Finset.univ.filter (· ≠ (j,b)):=by ext; simp
  rw [e,Finset.prod_filter,Fintype.prod_prod_type]
  simp only [Fintype.prod_bool]
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
  congr 1
  · cases b <;> simp
  refine Finset.prod_congr rfl fun i hi => ?_
  have ne:=(Finset.mem_erase.mp hi).1
  simp [ne]
lemma evaluate (inj:Function.Injective v) (d:P.natDegree < 2*m) (t:ℂ) :
    P.eval t = ∑ i,P.eval (v i)*(Lagrange.basis Finset.univ v i).eval t:=by
  have h:P.degree < ((Finset.univ:Finset (Fin m × Bool)).card:WithBot ℕ):=by
    apply degree_le_natDegree.trans_lt
    rw [Finset.card_univ,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,mul_comm m]
    exact_mod_cast d
  conv_lhs => rw [Lagrange.eq_interpolate inj.injOn h,Lagrange.interpolate_apply,eval_finsetSum]
  exact Finset.sum_congr rfl fun i _ => by rw [eval_mul,eval_C]
lemma evaluate_zero (inj:Function.Injective v) (nz:∀ i,v i ≠ 0)
    (mp:0 < m) (a:P.eval 0 = 0) (d:P.natDegree ≤ 2*m) (t:ℂ) :
    P.eval t = ∑ i,(t/v i)*P.eval (v i)*(Lagrange.basis Finset.univ v i).eval t:=by
  have e (s:ℂ):P.eval s = s*P.divX.eval s:=by
    have h:=congrArg (eval s) P.divX_mul_X_add
    rw [coeff_zero_eq_eval_zero,a,map_zero,add_zero,eval_mul,eval_X,mul_comm] at h
    exact h.symm
  have d':P.divX.natDegree < 2*m:=by rw [natDegree_divX_eq_natDegree_tsub_one]; omega
  rw [e t,evaluate inj d' t,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [e (v i),← mul_assoc (t/v i),div_mul_cancel₀ _ (nz _),mul_assoc]
noncomputable def weight (n:ℕ) (t r:ℂ) :=
  if n%2 = 0 then (1+t/r)/2 else t/r
lemma weighted (inj:Function.Injective v) (nz:∀ i,v i ≠ 0)
    (np:2 ≤ n) (mn:n/2 = m) (a:P.eval 0 = 0) (d:P.natDegree < n) (t:ℂ) :
    P.eval t = ∑ i,weight n t (v i)*P.eval (v i)*(Lagrange.basis Finset.univ v i).eval t:=by
  have e:=evaluate_zero inj nz (by omega) a (by omega) t
  by_cases b:n%2 = 0
  · have q:=evaluate (P:=P) inj (by omega) t
    calc
      P.eval t = (P.eval t+P.eval t)/2:=by ring
      _ = _:=by
        conv_lhs => lhs; lhs; rw [q]
        conv_lhs => lhs; rhs; rw [e]
        rw [← Finset.sum_add_distrib,Finset.sum_div]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [weight,ite_eq_left b]
        ring
  simpa only [weight,ite_eq_right b] using e
lemma basis_formula (v:Fin m × Bool → ℂ) (t:ℂ) (j:Fin m) (b:Bool) :
    (Lagrange.basis Finset.univ v (j,b)).eval t =
      (t-v (j,!b))/(v (j,b)-v (j,!b)) *
      ∏ l ∈ Finset.univ.erase j,(t-v (l,true))*(t-v (l,false)) /
        ((v (j,b)-v (l,true))*(v (j,b)-v (l,false))):=by
  rw [Lagrange.basis,eval_prod,split]
  simp only [Lagrange.basisDivisor,eval_mul,eval_C,eval_sub,eval_X]
  congr 1
  · rw [div_eq_mul_inv,mul_comm]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [div_eq_mul_inv,mul_inv]
  ring
end Tang.PairInterp
namespace Tang.PairInterp
open Finset
open scoped ComplexConjugate
open Complex (exp sinh cosh I)
variable {m:ℕ} {z:Fin m → ℂ}
noncomputable def radial (w:ℂ):=(w.re:ℂ)
noncomputable def phase (w:ℂ):=(w.im:ℂ)*I
noncomputable def point (w:ℂ) (b:Bool):=if b then w else -conj w
noncomputable def node (z:Fin m → ℂ) (i:Fin m × Bool):=exp (-point (z i.1) i.2)
noncomputable def pole (u w:ℂ):=cosh (radial u)-cosh (w-phase u)
noncomputable def rest (z:Fin m → ℂ) (j:Fin m) (w:ℂ) :=
  ∏ l ∈ Finset.univ.erase j,pole (z l) w
lemma point_eq (u:ℂ):radial u + phase u = u:=Complex.re_add_im _
lemma mirror_eq (u:ℂ):radial u - phase u = conj u:=by
  apply Complex.ext <;> simp [radial,phase]
lemma injective (a:∀ i,0 < (z i).re) (d:Function.Injective (fun i => (z i).re)) :
    Function.Injective (node z):=by
  rintro ⟨j,b⟩ ⟨k,c⟩ h
  have e:=Complex.norm_exp_eq_iff_re_eq.mp (congrArg norm h)
  have p:=a j
  have q:=a k
  cases b <;> cases c <;> simp [point] at e
  · rw [d e]
  · exfalso;linarith
  · exfalso;linarith
  · rw [d e]
lemma pole_pair (x s:ℂ) :
    (exp (-s)-exp (-x))*(exp (-s)-exp x) = -2*exp (-s)*(cosh x-cosh s):=by
  have r (t:ℂ):exp (-t)*exp t = 1:=by rw [← Complex.exp_add,neg_add_cancel,Complex.exp_zero]
  unfold cosh
  linear_combination r x - r s
lemma coord (u w:ℂ):exp (-w) = exp (-phase u)*exp (-(w-phase u)):=by
  rw [← Complex.exp_add,show -phase u + -(w-phase u) = -w by ring]
lemma pos_node (z:Fin m → ℂ) (j:Fin m) :
    node z (j,true) = exp (-phase (z j))*exp (-radial (z j)):=by
  rw [node,point,ite_eq_left rfl,← Complex.exp_add,← neg_add,add_comm,point_eq]
lemma neg_node (z:Fin m → ℂ) (j:Fin m) :
    node z (j,false) = exp (-phase (z j))*exp (radial (z j)):=by
  rw [node,point,ite_eq_right (by simp),neg_neg,← Complex.exp_add,add_comm,← sub_eq_add_neg,mirror_eq]
lemma factor (z:Fin m → ℂ) (j:Fin m) (w:ℂ) :
    (exp (-w)-node z (j,true))*(exp (-w)-node z (j,false)) =
      -2*exp (-phase (z j))*exp (-w)*pole (z j) w:=by
  rw [pos_node,neg_node,coord (z j) w,← mul_sub,← mul_sub,pole]
  linear_combination exp (-phase (z j))^2*pole_pair (radial (z j)) (w-phase (z j))
lemma conj_pole (u w:ℂ):pole u (-conj w) = conj (pole u w):=by
  have e:-conj w-phase u = -conj (w-phase u):=by simp [phase,sub_eq_add_neg,add_comm]
  rw [pole,pole,e,Complex.cosh_neg,Complex.cosh_conj,map_sub,← Complex.cosh_conj (x:=radial u)]
  simp only [radial,Complex.conj_ofReal]
lemma conj_rest (z:Fin m → ℂ) (j:Fin m) (w:ℂ) :
    rest z j (-conj w) = conj (rest z j w):=by
  simp only [rest,conj_pole,map_prod]
end Tang.PairInterp
namespace Tang.PairInterp
open Finset
open scoped ComplexConjugate
open Complex (exp sinh cosh I)
variable {m n:ℕ}
lemma factor_div (z:Fin m → ℂ) (l:Fin m) (w u:ℂ) :
    (exp (-w)-node z (l,true))*(exp (-w)-node z (l,false)) /
      ((exp (-u)-node z (l,true))*(exp (-u)-node z (l,false))) =
    exp (u-w)*(pole (z l) w/pole (z l) u):=by
  have ne:-2*exp (-phase (z l)) ≠ 0:=mul_ne_zero (by norm_num) (Complex.exp_ne_zero _)
  rw [factor,factor,mul_assoc (-2*_),mul_assoc (-2*_),mul_div_mul_left _ _ ne,
    mul_div_mul_comm,← Complex.exp_sub,show -w - -u = u-w by ring]
lemma basis_node (z:Fin m → ℂ) (j:Fin m) (b:Bool) (w:ℂ) :
    (Lagrange.basis Finset.univ (node z) (j,b)).eval (exp (-w)) =
      (exp (-w)-node z (j,!b))/(node z (j,b)-node z (j,!b)) *
      (exp (((m-1:ℕ):ℂ)*(point (z j) b-w)) *
        (rest z j w/rest z j (point (z j) b))):=by
  rw [basis_formula]
  congr 1
  have e:node z (j,b) = exp (-point (z j) b):=rfl
  rw [e]
  simp_rw [factor_div]
  rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_erase_of_mem (Finset.mem_univ j),
    Finset.card_univ,Fintype.card_fin,Complex.exp_natCast_mul,Finset.prod_div_distrib]
  rfl
lemma first_pos (z:Fin m → ℂ) (j:Fin m) (w:ℂ) :
    (exp (-w)-node z (j,false))/(node z (j,true)-node z (j,false)) =
      (exp (radial (z j))-exp (-(w-phase (z j))))/(2*sinh (radial (z j))):=by
  rw [coord (z j) w,pos_node,neg_node,← mul_sub,← mul_sub,
    mul_div_mul_left _ _ (Complex.exp_ne_zero _),← neg_div_neg_eq,neg_sub,neg_sub,neg_sub]
  unfold sinh
  rw [mul_div_cancel₀ _ (by norm_num:(2:ℂ) ≠ 0)]
lemma first_neg (z:Fin m → ℂ) (j:Fin m) (w:ℂ) :
    (exp (-w)-node z (j,true))/(node z (j,false)-node z (j,true)) =
      (exp (-(w-phase (z j)))-exp (-radial (z j)))/(2*sinh (radial (z j))):=by
  rw [coord (z j) w,pos_node,neg_node,← mul_sub,← mul_sub,
    mul_div_mul_left _ _ (Complex.exp_ne_zero _)]
  unfold sinh
  rw [mul_div_cancel₀ _ (by norm_num:(2:ℂ) ≠ 0)]
end Tang.PairInterp
namespace Tang.PairInterp
open Finset
open scoped ComplexConjugate
open Complex (exp sinh cosh I)
variable {m n:ℕ}
noncomputable def blend (n:ℕ) (d:ℂ) :=
  if n%2 = 0 then (1+exp d)/2 else exp (d/2)
noncomputable def kernel (n:ℕ) (x s:ℂ) :=
  if n%2 = 0 then (sinh x+sinh s)/2 else sinh ((x+s)/2)
lemma rescale (np:2 ≤ n) (mn:n/2 = m) (w v:ℂ) :
    exp (n*w/2)*weight n (exp (-w)) (exp (-v))*exp (((m-1:ℕ):ℂ)*(v-w)) =
      exp (n*v/2)*blend n (w-v):=by
  rw [weight,blend,← Complex.exp_sub,show -w - -v = v-w by ring,
    Nat.cast_sub (show 1 ≤ m by omega),Nat.cast_one]
  split_ifs with hn
  · have e:(n:ℂ) = 2*m:=by exact_mod_cast (show n = 2*m by omega)
    rw [e,mul_right_comm,← Complex.exp_add,
      show 2*(m:ℂ)*w/2+(m-1)*(v-w) = 2*m*v/2+(w-v) by ring,
      Complex.exp_add,mul_assoc]
    congr 1
    rw [← mul_div_assoc,mul_add,mul_one,← Complex.exp_add,
      show w-v+(v-w) = 0 by ring,Complex.exp_zero,add_comm]
  have e:(n:ℂ) = 2*m+1:=by exact_mod_cast (show n = 2*m+1 by omega)
  rw [e,← Complex.exp_add,← Complex.exp_add,← Complex.exp_add]
  congr 1
  ring
lemma kernel_pos (n:ℕ) (x s:ℂ) :
    blend n (s-x)*(exp x-exp (-s))/2 = kernel n x s:=by
  rw [blend,kernel]
  split_ifs
  · have e:exp (s-x)*exp x = exp s:=by rw [← Complex.exp_add,sub_add_cancel]
    have h:exp (s-x)*exp (-s) = exp (-x):=by
      rw [← Complex.exp_add,show s-x + -s = -x by ring]
    unfold sinh
    linear_combination (1/4)*e - (1/4)*h
  rw [mul_sub,← Complex.exp_add,← Complex.exp_add,
    show (s-x)/2+x = (x+s)/2 by ring,show (s-x)/2 + -s = -((x+s)/2) by ring]
  rfl
lemma kernel_neg (n:ℕ) (x s:ℂ) :
    blend n (s+x)*(exp (-s)-exp (-x))/2 = kernel n x (-s):=by
  rw [blend,kernel]
  split_ifs
  · have e:exp (s+x)*exp (-s) = exp x:=by
      rw [← Complex.exp_add,show s+x + -s = x by ring]
    have h:exp (s+x)*exp (-x) = exp s:=by
      rw [← Complex.exp_add,show s+x + -x = s by ring]
    rw [Complex.sinh_neg]
    unfold sinh
    linear_combination (1/4)*e - (1/4)*h
  rw [mul_sub,← Complex.exp_add,← Complex.exp_add,
    show (s+x)/2 + -s = (x + -s)/2 by ring,show (s+x)/2 + -x = -((x + -s)/2) by ring]
  rfl
end Tang.PairInterp
namespace Tang.PairInterp
open Finset
open scoped ComplexConjugate
open Complex (exp sinh cosh I)
variable {m n:ℕ} {P:ℂ[X]} {z:Fin m → ℂ}
noncomputable def V (n:ℕ) (P:ℂ[X]) (w:ℂ) :=
  exp (n*w/2)*P.eval (exp (-w))
noncomputable def atom (n:ℕ) (P:ℂ[X]) (z:Fin m → ℂ) (j:Fin m) (b:Bool) (w:ℂ) :=
  exp (n*w/2)*(weight n (exp (-w)) (node z (j,b))*P.eval (node z (j,b))*
    (Lagrange.basis Finset.univ (node z) (j,b)).eval (exp (-w)))
noncomputable def quotient (n:ℕ) (P:ℂ[X]) (z:Fin m → ℂ) (j:Fin m) :=
  V n P (z j)/rest z j (z j)
noncomputable def pair (n:ℕ) (z:Fin m → ℂ) (j:Fin m) (v w:ℂ) :=
  rest z j w / sinh (radial (z j)) *
    (kernel n (radial (z j)) (w-phase (z j))*v -
      kernel n (radial (z j)) (-(w-phase (z j)))*conj v)
lemma atom_rule (np:2 ≤ n) (mn:n/2 = m) (P:ℂ[X]) (z:Fin m → ℂ)
    (j:Fin m) (b:Bool) (w:ℂ) :
    atom n P z j b w =
      rest z j w * (blend n (w-point (z j) b) *
        ((exp (-w)-node z (j,!b))/(node z (j,b)-node z (j,!b)))) *
        (V n P (point (z j) b)/rest z j (point (z j) b)):=by
  let v:=point (z j) b
  have a:node z (j,b) = exp (-v):=rfl
  rw [atom,basis_node,V]
  change exp _*(weight _ _ _ * _ * (_*(exp _*(_/_)))) = _
  rw [a]
  calc
    _ = (exp (n*w/2)*weight n (exp (-w)) (exp (-v))*exp (((m-1:ℕ):ℂ)*(v-w))) *
        (P.eval (exp (-v))*((exp (-w)-node z (j,!b))/(exp (-v)-node z (j,!b)))*
          (rest z j w/rest z j v)):=by unfold v; ring
    _ = _:=by rw [rescale np mn]; unfold v; ring
lemma atoms (np:2 ≤ n) (mn:n/2 = m) (j:Fin m) (w:ℂ)
    (reflect:V n P (-conj (z j)) = -conj (V n P (z j))) :
    atom n P z j true w + atom n P z j false w =
      pair n z j (quotient n P z j) w:=by
  have e:w-z j = w-phase (z j)-radial (z j):=by
    linear_combination point_eq (z j)
  have f:w - -conj (z j) = w-phase (z j)+radial (z j):=by
    linear_combination -mirror_eq (z j)
  rw [atom_rule np mn,atom_rule np mn]
  simp only [point,ite_true,Bool.false_eq_true,ite_false,Bool.not_true,Bool.not_false]
  rw [e,f,first_pos,first_neg,conj_rest,reflect,pair,quotient,← kernel_pos,← kernel_neg,map_div₀]
  ring
theorem interpolate (np:2 ≤ n) (mn:n/2 = m)
    (a:∀ i,0 < (z i).re) (d:Function.Injective (fun i => (z i).re))
    (r:P.eval 0 = 0) (deg:P.natDegree < n)
    (reflect:∀ i,V n P (-conj (z i)) = -conj (V n P (z i))) (w:ℂ) :
    V n P w = ∑ j,pair n z j (quotient n P z j) w:=by
  have nz (i:Fin m × Bool):node z i ≠ 0:=Complex.exp_ne_zero _
  rw [V,weighted (injective a d) nz np mn r deg,Finset.mul_sum,Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Fintype.sum_bool]
  exact atoms np mn j w (reflect j)
end Tang.PairInterp
namespace Tang.PairInterp
open Finset
open scoped ComplexConjugate
open Complex (exp sinh cosh I)
variable {m n:ℕ}
noncomputable def realWeight (n:ℕ) (P:ℂ) (X x δ:ℝ) :=
  if n%2 = 0 then
    P.re * sinh (x:ℂ) * Complex.cos δ +
      P.im * (cosh (x:ℂ) * Complex.sin δ + I*sinh (X:ℂ))
  else
    2 * P.re * sinh ((x:ℂ)/2) * cosh (((X:ℂ)-δ*I)/2) +
      2 * I * P.im * cosh ((x:ℂ)/2) * sinh (((X:ℂ)-δ*I)/2)
lemma reflect_linear (P a b:ℂ) :
    P*a-conj P*b = radial P*(a-b)+phase P*(a+b):=by
  linear_combination -a * point_eq P + b * mirror_eq P
lemma conj_kernel (n:ℕ) (X:ℝ) (s:ℂ) :
    conj (kernel n X s) = kernel n X (conj s):=by
  unfold kernel
  split_ifs <;> simp only [map_div₀,map_add,← Complex.sinh_conj,Complex.conj_ofReal,map_ofNat]
lemma combine (n:ℕ) (P:ℂ) (X x δ:ℝ) :
    P*kernel n X ((x:ℂ)-δ*I) - conj P*kernel n X (-((x:ℂ)+δ*I)) =
      realWeight n P X x δ:=by
  rw [reflect_linear,kernel,kernel,realWeight,radial,phase]
  split_ifs
  · rw [Complex.sinh_neg,Complex.sinh_sub,Complex.sinh_add,
      Complex.cosh_mul_I,Complex.sinh_mul_I]
    linear_combination -P.im * cosh (x:ℂ) * Complex.sin δ * Complex.I_sq
  rw [show ((X:ℂ)+(x-δ*I))/2 = (X-δ*I)/2+x/2 by ring,
    show ((X:ℂ) + -(x+δ*I))/2 = (X-δ*I)/2-x/2 by ring,Complex.sinh_add,Complex.sinh_sub]
  ring
lemma real_linear (P a b v:ℂ) (h:ℝ) :
    (P/(h:ℂ)*(a*v-b*conj v)).re =
      (((P*a-conj P*conj b)*v)/(h:ℂ)).re:=by
  rw [mul_sub,Complex.sub_re,← Complex.conj_re (P/(h:ℂ)*(b*conj v)),map_mul,map_mul,
    starRingEnd_self_apply,map_div₀,Complex.conj_ofReal]
  rw [← Complex.sub_re]
  congr 1
  ring
lemma real_pair (n:ℕ) (z:Fin m → ℂ) (j:Fin m) (v w:ℂ) :
    (pair n z j v w).re =
      ((realWeight n (rest z j w) (z j).re w.re ((z j).im-w.im)*v) /
        sinh (radial (z j))).re:=by
  let δ:=(z j).im-w.im
  have e:w-phase (z j) = (w.re:ℂ)-δ*I:=by
    rw [show (δ:ℂ) = ((z j).im:ℂ)-w.im by exact Complex.ofReal_sub _ _]
    unfold phase
    linear_combination -Complex.re_add_im w
  have h:conj (-((w.re:ℂ)-δ*I)) = -((w.re:ℂ)+δ*I):=by simp [sub_eq_add_neg]
  rw [pair,e,radial,← Complex.ofReal_sinh,real_linear,conj_kernel,h,combine]
theorem interpolate_real {P:ℂ[X]} {z:Fin m → ℂ} (np:2 ≤ n) (mn:n/2 = m)
    (a:∀ i,0 < (z i).re) (d:Function.Injective (fun i => (z i).re))
    (r:P.eval 0 = 0) (deg:P.natDegree < n)
    (reflect:∀ i,V n P (-conj (z i)) = -conj (V n P (z i))) (w:ℂ) :
    (V n P w).re = ∑ j,
      ((realWeight n (rest z j w) (z j).re w.re ((z j).im-w.im)*quotient n P z j) /
        sinh (radial (z j))).re:=by
  rw [interpolate np mn a d r deg reflect w,Complex.re_sum]
  exact Finset.sum_congr rfl fun j _ => real_pair _ _ _ _ _
end Tang.PairInterp
namespace Tang.PairInterp
open Finset
open scoped ComplexConjugate
open Complex (exp sinh cosh I)
variable {m:ℕ} {z:Fin m → ℂ}
noncomputable def dist0 (u:ℂ):=Real.cosh u.re - Real.cos u.im
noncomputable def base (z:Fin m → ℂ) (j:Fin m) :=
  ∏ l ∈ Finset.univ.erase j,dist0 (z l)
noncomputable def slope (z:Fin m → ℂ) (j:Fin m) :=
  ∑ l ∈ Finset.univ.erase j,Real.sin (z l).im/dist0 (z l)
lemma dist_pos {u:ℂ} (h:0 < u.re):0 < dist0 u :=
  sub_pos.mpr ((Real.cos_le_one _).trans_lt (Real.one_lt_cosh.mpr h.ne'))
lemma base_pos (a:∀ l,0 < (z l).re) (j:Fin m):0 < base z j :=
  Finset.prod_pos fun _ _ => dist_pos (a _)
lemma pole_zero (u:ℂ):pole u 0 = (dist0 u:ℂ):=by
  rw [pole,zero_sub,Complex.cosh_neg,phase,Complex.cosh_mul_I,radial,
    dist0,Complex.ofReal_sub,Complex.ofReal_cosh,Complex.ofReal_cos]
lemma rest_zero (z:Fin m → ℂ) (j:Fin m):rest z j 0 = (base z j:ℂ):=by
  simp only [base,rest,pole_zero,Complex.ofReal_prod]
lemma poleD {u:ℂ} (h:0 < u.re) :
    HasDerivAt (pole u) (pole u 0 * ((Real.sin u.im/dist0 u:ℝ):ℂ) * I) 0:=by
  have d:=(Complex.hasDerivAt_cosh ((0:ℂ)-phase u)).comp (0:ℂ)
    ((hasDerivAt_id' (0:ℂ)).sub_const (phase u))
  refine (d.const_sub (cosh (radial u))).congr_deriv ?_
  rw [zero_sub,Complex.sinh_neg,mul_one,neg_neg,phase,Complex.sinh_mul_I,pole_zero,
    Complex.ofReal_div,Complex.ofReal_sin,mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr (dist_pos h).ne')]
lemma productD (f:Fin m → ℂ → ℂ) (q:Fin m → ℂ) (s:Finset (Fin m))
    (h:∀ j,HasDerivAt (f j) (f j 0 * q j) 0) :
    HasDerivAt (fun w => ∏ i ∈ s,f i w) ((∏ i ∈ s,f i 0)*(∑ i ∈ s,q i)) 0:=by
  induction s using Finset.induction_on with
  | empty => simpa using hasDerivAt_const (0:ℂ) (1:ℂ)
  | @insert i s hi ih =>
    simp only [Finset.prod_insert hi,Finset.sum_insert hi]
    refine ((h i).fun_mul ih).congr_deriv ?_
    ring
lemma restD (a:∀ l,0 < (z l).re) (j:Fin m) :
    HasDerivAt (rest z j) ((base z j:ℂ)*((slope z j:ℂ)*I)) 0:=by
  have h:=productD (fun i => pole (z i)) (fun i => ((Real.sin (z i).im/dist0 (z i):ℝ):ℂ)*I)
    (Finset.univ.erase j) (fun i => by rw [← mul_assoc]; exact poleD (a i))
  rw [← Finset.sum_mul,← Complex.ofReal_sum,← rest,rest_zero] at h
  exact h
end Tang.PairInterp
namespace Tang.PairInterp
open Finset
open scoped ComplexConjugate
open Complex (exp sinh cosh I)
variable {m:ℕ} {z:Fin m → ℂ}
noncomputable def dk (n:ℕ) (X s:ℂ) :=
  if n%2 = 0 then cosh s/2 else cosh ((X+s)/2)/2
noncomputable def originWeight (n:ℕ) (u:ℂ) (r:ℝ) :=
  if n%2 = 0 then
    (Real.cos u.im:ℂ) + r*((Real.sin u.im:ℂ)+I*sinh (radial u))
  else
    cosh ((conj u)/2) + 2*I*r*sinh ((conj u)/2)
lemma kernelD (n:ℕ) (X s:ℂ):HasDerivAt (kernel n X) (dk n X s) s:=by
  by_cases b:n%2 = 0
  · have e:kernel n X = fun w => (sinh X+sinh w)/2:=by funext w;rw [kernel,ite_eq_left b]
    rw [e,dk,ite_eq_left b]
    exact ((Complex.hasDerivAt_sinh s).const_add _).div_const _
  have e:kernel n X = fun w => sinh ((X+w)/2):=by funext w;rw [kernel,ite_eq_right b]
  rw [e,dk,ite_eq_right b]
  refine ((Complex.hasDerivAt_sinh ((X+s)/2)).comp s
    (((hasDerivAt_id' s).const_add X).div_const 2)).congr_deriv ?_
  ring
lemma dk_conj (n:ℕ) (X:ℝ) (s:ℂ):conj (dk n X s) = dk n X (conj s):=by
  unfold dk
  split_ifs <;> simp only [map_div₀,map_add,← Complex.cosh_conj,Complex.conj_ofReal,map_ofNat]
lemma conj_phase (u:ℂ):conj (-phase u) = phase u:=by simp [phase]
lemma dk_plus (n:ℕ) (u:ℂ) :
    HasDerivAt (fun w => kernel n (radial u) (w-phase u))
      (dk n (radial u) (-phase u)) 0:=by
  refine ((kernelD n (radial u) ((0:ℂ)-phase u)).comp (0:ℂ)
    ((hasDerivAt_id' (0:ℂ)).sub_const (phase u))).congr_deriv ?_
  rw [mul_one,zero_sub]
lemma dk_minus (n:ℕ) (u:ℂ) :
    HasDerivAt (fun w => kernel n (radial u) (-(w-phase u)))
      (-conj (dk n (radial u) (-phase u))) 0:=by
  refine ((kernelD n (radial u) (-((0:ℂ)-phase u))).comp (0:ℂ)
    ((hasDerivAt_id' (0:ℂ)).sub_const (phase u)).neg).congr_deriv ?_
  rw [mul_neg,mul_one,zero_sub,neg_neg,radial,dk_conj,conj_phase]
lemma origin_eq (n:ℕ) (u:ℂ) (r:ℝ) :
    originWeight n u r =
      2*(dk n (radial u) (-phase u) + r*I*kernel n (radial u) (-phase u)):=by
  rw [originWeight,dk,kernel]
  split_ifs
  · rw [Complex.cosh_neg,Complex.sinh_neg,phase,Complex.cosh_mul_I,Complex.sinh_mul_I,
      Complex.ofReal_cos,Complex.ofReal_sin]
    linear_combination (r:ℂ)*Complex.sin u.im*Complex.I_sq
  rw [← sub_eq_add_neg,mirror_eq]
  ring
lemma rate_identity (b h:ℂ) (r:ℝ) (A D v:ℂ) :
    (b*(r*I)/h)*(A*v-conj A*conj v) + b/h*(D*v - -conj D*conj v) =
      (b/h)*((2*(D+r*I*A)*v).re:ℂ):=by
  rw [Complex.re_eq_add_conj]
  simp only [map_mul,map_add,map_ofNat,Complex.conj_ofReal,Complex.conj_I]
  ring
end Tang.PairInterp
namespace Tang.PairInterp
open Finset
open scoped ComplexConjugate
open Complex (exp sinh cosh I)
variable {m n:ℕ} {P:ℂ[X]} {z:Fin m → ℂ}
noncomputable def origin (n:ℕ) (z:Fin m → ℂ) (j:Fin m) (v:ℂ):ℝ :=
  base z j / Real.sinh (z j).re * (originWeight n (z j) (slope z j)*v).re
lemma pairD (n:ℕ) (a:∀ l,0 < (z l).re) (j:Fin m) (v:ℂ) :
    HasDerivAt (pair n z j v) (origin n z j v:ℂ) 0:=by
  have e:kernel n (radial (z j)) (phase (z j)) =
      conj (kernel n (radial (z j)) (-phase (z j))):=by
    rw [radial,conj_kernel,conj_phase]
  have b:=((dk_plus n (z j)).mul_const v).sub ((dk_minus n (z j)).mul_const (conj v))
  refine (((restD a j).div_const (sinh (radial (z j)))).mul b).congr_deriv ?_
  simp only [Pi.sub_apply,zero_sub,neg_neg,rest_zero,e,origin,origin_eq,
    Complex.ofReal_mul,Complex.ofReal_div,Complex.ofReal_sinh]
  exact rate_identity _ _ _ _ _ _
theorem interpolateD (np:2 ≤ n) (mn:n/2 = m)
    (a:∀ i,0 < (z i).re) (d:Function.Injective (fun i => (z i).re))
    (r:P.eval 0 = 0) (deg:P.natDegree < n)
    (reflect:∀ i,V n P (-conj (z i)) = -conj (V n P (z i))) :
    HasDerivAt (V n P) ((∑ j,origin n z j (quotient n P z j):ℝ):ℂ) 0:=by
  have e:V n P = fun w => ∑ j,pair n z j (quotient n P z j) w :=
    funext (interpolate np mn a d r deg reflect)
  rw [e,Complex.ofReal_sum]
  exact HasDerivAt.fun_sum (fun j _ => pairD n a j (quotient n P z j))
noncomputable def W (n:ℕ) (P:ℂ[X]) (w:ℂ) :=
  exp (w/2)*P.eval (exp (-w/n))
lemma shift (np:2 ≤ n) (P:ℂ[X]) (w:ℂ):W n P w = V n P (w/n):=by
  have h:(n:ℂ) ≠ 0:=Nat.cast_ne_zero.mpr (by omega)
  rw [W,V,mul_div_cancel₀ _ h,neg_div]
theorem originalD (np:2 ≤ n) (mn:n/2 = m)
    (a:∀ i,0 < (z i).re) (d:Function.Injective (fun i => (z i).re))
    (r:P.eval 0 = 0) (deg:P.natDegree < n)
    (reflect:∀ i,V n P (-conj (z i)) = -conj (V n P (z i))) :
    HasDerivAt (W n P) (((∑ j,origin n z j (quotient n P z j))/n:ℝ):ℂ) 0:=by
  have h:W n P = fun w => V n P (w/n):=funext (shift np P)
  have e:=interpolateD np mn a d r deg reflect
  have q:=(hasDerivAt_id' (0:ℂ)).div_const (n:ℂ)
  rw [h,Complex.ofReal_div,Complex.ofReal_natCast]
  have v:=e
  rw [← zero_div (n:ℂ)] at v
  refine (v.comp (0:ℂ) q).congr_deriv ?_
  ring
end Tang.PairInterp
end
section
namespace Tang.PairInterp
open Finset
open scoped ComplexConjugate
open Complex (exp sinh cosh I)
variable {u w:ℂ} {D:ℝ}
noncomputable def rho (u:ℂ):=Real.exp (-u.re)
noncomputable def delta (u w:ℂ):=2*(1-Real.cos (u.im-w.im))
noncomputable def height (u:ℂ):=Real.cosh u.re
lemma delta_ge (u w:ℂ):0 ≤ delta u w:=by
  unfold delta
  linarith [Real.cos_le_one (u.im-w.im)]
lemma delta_le (u w:ℂ):delta u w ≤ 4:=by
  unfold delta
  linarith [Real.neg_one_le_cos (u.im-w.im)]
lemma delta_half (u w:ℂ) :
    delta u w = 4*Real.sin ((u.im-w.im)/2)^2:=by
  have e:=Real.cos_two_mul_eq_one_sub ((u.im-w.im)/2)
  rw [mul_div_cancel₀ _ (by norm_num:(2:ℝ) ≠ 0)] at e
  rw [delta,e]
  ring
lemma delta_sin (u w:ℂ):|Real.sin (u.im-w.im)| ≤ min 1 (Real.sqrt (delta u w)):=by
  refine le_min (Real.abs_sin_le_one _) (Real.le_sqrt_of_sq_le ?_)
  rw [sq_abs,delta]
  nlinarith [Real.sin_sq_add_cos_sq (u.im-w.im),sq_nonneg (1-Real.cos (u.im-w.im))]
lemma chord_identity (u w:ℂ) :
    ‖exp (-w)-exp (-u)‖^2 = (rho w-rho u)^2+rho w*rho u*delta u w:=by
  rw [Complex.sq_norm,Complex.normSq_sub,← Complex.sq_norm,← Complex.sq_norm,
    Complex.norm_exp,Complex.norm_exp,← Complex.exp_conj,← Complex.exp_add,Complex.exp_re]
  simp only [Complex.neg_re,Complex.neg_im,Complex.add_re,Complex.add_im,Complex.conj_re,
    Complex.conj_im,neg_neg,Real.exp_add,show -w.im+u.im = u.im-w.im by ring]
  unfold rho delta
  ring
lemma chord_delta {n q:ℝ} (np:0 < n)
    (h:n*‖exp (-w)-exp (-u)‖ ≤ n*(rho w-rho u)+q) :
    delta u w ≤ min 4 ((2*q*(n*(rho w-rho u))+q^2)/(n^2*rho w*rho u)):=by
  refine le_min (delta_le _ _) ?_
  have a:=pow_le_pow_left₀ (by positivity) h 2
  rw [mul_pow,chord_identity] at a
  rw [le_div_iff₀ (by unfold rho; positivity)]
  linarith
lemma pole_coordinates (u w:ℂ) :
    (pole u w).re = height u - height w * Real.cos (u.im-w.im) ∧
      (pole u w).im = Real.sinh w.re * Real.sin (u.im-w.im):=by
  have e:w-phase u = (w.re:ℂ)-((u.im-w.im:ℝ):ℂ)*I:=by
    rw [Complex.ofReal_sub,phase]
    linear_combination -Complex.re_add_im w
  rw [pole,e,Complex.cosh_sub,Complex.cosh_mul_I,Complex.sinh_mul_I,radial,
    ← Complex.ofReal_cosh,← Complex.ofReal_cosh,← Complex.ofReal_sinh,
    ← Complex.ofReal_cos,← Complex.ofReal_sin]
  simp only [height,Complex.mul_re,Complex.mul_im,Complex.sub_re,Complex.sub_im,
    Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im]
  constructor <;> ring
noncomputable def squareBound (u w:ℂ) (D:ℝ) :=
  (height u-height w)^2+(height u*height w-1)*D+D^2/4
lemma pole_sq (u w:ℂ):‖pole u w‖^2 = squareBound u w (delta u w):=by
  rw [Complex.sq_norm,Complex.normSq_apply,(pole_coordinates u w).1,(pole_coordinates u w).2]
  unfold squareBound height delta
  linear_combination -Real.sin (u.im-w.im)^2 * Real.cosh_sq_sub_sinh_sq w.re +
    (Real.cosh w.re^2-1) * Real.sin_sq_add_cos_sq (u.im-w.im)
lemma pole_lower (u w:ℂ):|height u-height w| ≤ ‖pole u w‖:=by
  have h:1 ≤ height u*height w :=
    one_le_mul_of_one_le_of_one_le (Real.one_le_cosh _) (Real.one_le_cosh _)
  apply le_of_pow_le_pow_left₀ (by decide:2 ≠ 0) (norm_nonneg _)
  rw [sq_abs,pole_sq,squareBound]
  linarith [mul_nonneg (sub_nonneg.mpr h) (delta_ge u w),sq_nonneg (delta u w)]
lemma pole_upper (h:delta u w ≤ D):‖pole u w‖ ≤ Real.sqrt (squareBound u w D):=by
  have e:1 ≤ height u*height w :=
    one_le_mul_of_one_le_of_one_le (Real.one_le_cosh _) (Real.one_le_cosh _)
  apply Real.le_sqrt_of_sq_le
  rw [pole_sq,squareBound,squareBound]
  linarith [mul_le_mul_of_nonneg_left h (sub_nonneg.mpr e),pow_le_pow_left₀ (delta_ge _ _) h 2]
end Tang.PairInterp
namespace Tang.PairInterp
open Finset
open scoped ComplexConjugate
variable {m:ℕ} {u:ℂ} {a:ℝ}
noncomputable def unit (u:ℂ):=u/(‖u‖:ℂ)
lemma unit_norm (h:u ≠ 0):‖unit u‖ = 1:=by
  rw [unit,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _),
    div_self (norm_ne_zero_iff.mpr h)]
lemma unit_restore (u:ℂ):(‖u‖:ℂ)*unit u = u:=by
  by_cases z:u = 0
  · simp [z]
  exact mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr z))
lemma unit_estimate {v:ℂ} (h:‖v‖ = 1) (p:0 ≤ v.re) :
    ‖v-1‖ * v.re ≤ |v.im|:=by
  have k:v.re ≤ 1:=(Complex.re_le_norm _).trans_eq h
  have e:=congrArg (·^2) h
  rw [Complex.sq_norm,Complex.normSq_apply,one_pow] at e
  have f:‖v-1‖^2 = 2*(1-v.re):=by
    rw [Complex.sq_norm,Complex.normSq_sub,← Complex.sq_norm,← Complex.sq_norm,
      h,norm_one,map_one,mul_one]
    ring
  apply le_of_pow_le_pow_left₀ (by decide:2 ≠ 0) (abs_nonneg _)
  rw [sq_abs,mul_pow,f]
  have g:2*v.re^2 ≤ 1+v.re:=by nlinarith
  linarith [mul_le_mul_of_nonneg_left g (sub_nonneg.mpr k)]
lemma unit_single (p:0 < u.re):‖unit u-1‖ ≤ |u.im|/u.re:=by
  have r:=p.trans_le (Complex.re_le_norm _)
  have hu:=norm_pos_iff.mp r
  have h:=unit_estimate (unit_norm hu)
    (show 0 ≤ (unit u).re by rw [unit,Complex.div_ofReal_re]; positivity)
  unfold unit at *
  rw [Complex.div_ofReal_re,Complex.div_ofReal_im,abs_div,abs_of_pos r,
    ← mul_div_assoc,div_le_div_iff_of_pos_right r] at h
  exact (le_div_iff₀ p).mpr h
lemma unit_lower (nz:u ≠ 0) (h:‖unit u-1‖ ≤ a):1-a^2/2 ≤ (unit u).re:=by
  have e:=pow_le_pow_left₀ (norm_nonneg _) h 2
  rw [Complex.sq_norm,Complex.normSq_sub,← Complex.sq_norm,← Complex.sq_norm,
    unit_norm nz,norm_one,map_one,mul_one] at e
  linarith
lemma unit_near (f:Fin m → ℂ) (s:Finset (Fin m)) :
    ‖unit (∏ i ∈ s,f i)-1‖ ≤ ∑ i ∈ s,‖unit (f i)-1‖:=by
  have eq:unit (∏ i ∈ s,f i) = ∏ i ∈ s,unit (f i):=by
    simp only [unit,norm_prod,Complex.ofReal_prod,Finset.prod_div_distrib]
  rw [eq]
  clear eq
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi,Finset.sum_insert hi,add_comm]
    rw [← dist_eq_norm]
    refine (dist_triangle _ (unit (f i)) _).trans ?_
    rw [dist_eq_norm,dist_eq_norm,← mul_sub_one,norm_mul]
    refine add_le_add_left ?_ _
    have l:‖unit (f i)‖ ≤ 1:=by
      by_cases e:f i = 0
      · simp [unit,e]
      exact (unit_norm e).le
    exact (mul_le_of_le_one_left (norm_nonneg _) l).trans ih
end Tang.PairInterp
namespace Tang.PairInterp
open Finset
open scoped ComplexConjugate
variable {m:ℕ} {z:Fin m → ℂ} {w u:ℂ} {D:Fin m → ℝ}
noncomputable def tilt (u w:ℂ) (d:ℝ):=min 1 (Real.sqrt d)/(height u-height w)
noncomputable def budget (z:Fin m → ℂ) (w:ℂ) (D:Fin m → ℝ) (j:Fin m) :=
  ∑ l ∈ Finset.univ.erase j,tilt (z l) w (D l)
noncomputable def cost (z:Fin m → ℂ) (w:ℂ) (D:Fin m → ℝ) (j:Fin m) :=
  ∏ l ∈ Finset.univ.erase j,
    Real.sqrt (squareBound (z l) w (D l))/|height (z l)-height (z j)|
lemma height_gap (h:0 ≤ w.re) (hu:w.re < u.re):height w < height u :=
  Real.cosh_strictMonoOn h (h.trans hu.le) hu
lemma pole_real (u w:ℂ):height u-height w ≤ (pole u w).re:=by
  rw [(pole_coordinates u w).1]
  exact sub_le_sub_left (mul_le_of_le_one_right
    (zero_le_one.trans (Real.one_le_cosh _)) (Real.cos_le_one _)) _
lemma unit_pole {d:ℝ} (h:0 ≤ w.re) (hu:w.re < u.re) (hd:delta u w ≤ d) :
    ‖unit (pole u w)-1‖ ≤ Real.sinh w.re * tilt u w d:=by
  have l:=sub_pos.mpr (height_gap h hu)
  have hp:=l.trans_le (pole_real u w)
  have r:=Real.sinh_nonneg_iff.mpr h
  refine (unit_single hp).trans ?_
  rw [tilt,← mul_div_assoc,(pole_coordinates u w).2,abs_mul,abs_of_nonneg r]
  exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left
    ((delta_sin u w).trans (min_le_min_left _ (Real.sqrt_le_sqrt hd))) r)
    l (pole_real u w)
lemma unit_rest (h:0 ≤ w.re) (a:∀ i,w.re < (z i).re)
    (e:∀ i,delta (z i) w ≤ D i) (j:Fin m) :
    ‖unit (rest z j w)-1‖ ≤ Real.sinh w.re * budget z w D j:=by
  rw [rest,budget,Finset.mul_sum]
  exact (unit_near _ _).trans (Finset.sum_le_sum fun l _ => unit_pole h (a l) (e l))
lemma rest_ne (h:0 ≤ w.re) (a:∀ i,w.re < (z i).re) (j:Fin m) :
    rest z j w ≠ 0:=by
  refine Finset.prod_ne_zero_iff.mpr fun l _ => norm_pos_iff.mp ?_
  exact (sub_pos.mpr (height_gap h (a l))).trans_le
    ((pole_real _ _).trans (Complex.re_le_norm _))
lemma abs_gap (a:∀ i,0 < (z i).re)
    (inj:Function.Injective (fun i => (z i).re)) {l j:Fin m} (ne:l ≠ j) :
    0 < |height (z l)-height (z j)|:=by
  apply abs_pos.mpr
  intro h
  exact ne (inj (Real.cosh_strictMonoOn.injOn (a l).le (a j).le (sub_eq_zero.mp h)))
lemma node_rest_ne (a:∀ i,0 < (z i).re)
    (inj:Function.Injective (fun i => (z i).re)) (j:Fin m) :
    rest z j (z j) ≠ 0:=by
  refine Finset.prod_ne_zero_iff.mpr fun l hl => norm_pos_iff.mp ?_
  exact (abs_gap a inj (Finset.mem_erase.mp hl).1).trans_le (pole_lower _ _)
lemma cost_bound (a:∀ i,0 < (z i).re)
    (inj:Function.Injective (fun i => (z i).re))
    (e:∀ i,delta (z i) w ≤ D i) (j:Fin m) :
    ‖rest z j w‖ / ‖rest z j (z j)‖ ≤ cost z w D j:=by
  rw [rest,rest,norm_prod,norm_prod,← Finset.prod_div_distrib]
  refine Finset.prod_le_prod₀ (fun _ _ => by positivity) (fun l hl => ?_)
  exact div_le_div₀ (by positivity) (pole_upper (e l))
    (abs_gap a inj (Finset.mem_erase.mp hl).1) (pole_lower _ _)
lemma slope_budget (a:∀ i,0 < (z i).re)
    (e:∀ i,delta (z i) 0 ≤ D i) (j:Fin m) :
    |slope z j| ≤ budget z 0 D j:=by
  rw [slope,budget]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ => ?_)
  have p:=dist_pos (a l)
  have b:=(delta_sin (z l) 0).trans (min_le_min_left _ (Real.sqrt_le_sqrt (e l)))
  rw [Complex.zero_im,sub_zero] at b
  rw [tilt,abs_div,abs_of_pos p]
  have t:height 0 = 1:=by simp [height]
  rw [t]
  exact div_le_div₀ (by positivity) b (sub_pos.mpr (Real.one_lt_cosh.mpr (a l).ne'))
    (sub_le_sub_left (Real.cos_le_one _) _)
end Tang.PairInterp
namespace Tang.PairInterp
open Finset
open scoped ComplexConjugate
open Complex (exp sinh cosh I)
variable {m:ℕ} {z:Fin m → ℂ} {w:ℂ} {D:Fin m → ℝ}
noncomputable def reduced (n:ℕ) (X x δ a t:ℝ) :=
  if n%2 = 0 then
    a * Complex.cos δ + t * (cosh (x:ℂ) * Complex.sin δ + I*sinh (X:ℂ))
  else
    a / cosh ((x:ℂ)/2) * cosh (((X:ℂ)-δ*I)/2) +
      2 * I * t * cosh ((x:ℂ)/2) * sinh (((X:ℂ)-δ*I)/2)
lemma origin_reduced (n:ℕ) (u:ℂ) (t:ℝ) :
    originWeight n u t = reduced n u.re 0 u.im 1 t:=by
  rw [originWeight,reduced,← mirror_eq,phase,radial]
  split_ifs <;> simp only [Complex.ofReal_cos,Complex.ofReal_sin,Complex.ofReal_zero,
    Complex.ofReal_one,Complex.cosh_zero,zero_div,one_div,inv_one] <;> ring
lemma reduced_scale (n:ℕ) (P:ℂ) (X x δ R a t:ℝ) (e:P.re = R*a)
    (f:P.im = R*Real.sinh x*t) :
    realWeight n P X x δ = ((R*Real.sinh x:ℝ):ℂ)*reduced n X x δ a t:=by
  rw [realWeight,reduced,e,f]
  simp only [Complex.ofReal_mul,Complex.ofReal_sinh]
  split_ifs
  · ring
  have p:cosh ((x:ℂ)/2) ≠ 0:=by
    rw [← Complex.ofReal_ofNat (n:=2),← Complex.ofReal_div,← Complex.ofReal_cosh]
    exact Complex.ofReal_ne_zero.mpr (Real.cosh_pos _).ne'
  have q:=Complex.sinh_two_mul ((x:ℂ)/2)
  rw [mul_div_cancel₀ _ (by norm_num:(2:ℂ) ≠ 0)] at q
  rw [q]
  field_simp
noncomputable def acoord (z:Fin m → ℂ) (w:ℂ) (j:Fin m) :=
  (unit (rest z j w)).re
noncomputable def tcoord (z:Fin m → ℂ) (w:ℂ) (j:Fin m) :=
  (unit (rest z j w)).im/Real.sinh w.re
lemma coordinates (h:0 < w.re) (a:∀ i,w.re < (z i).re)
    (e:∀ i,delta (z i) w ≤ D i) (j:Fin m) :
    |acoord z w j| ≤ 1 ∧ 1-(Real.sinh w.re*budget z w D j)^2/2 ≤ acoord z w j ∧
      |tcoord z w j| ≤ budget z w D j:=by
  have b:=unit_rest h.le a e j
  have r:=rest_ne h.le a j
  have sp:=Real.sinh_pos_iff.mpr h
  refine ⟨(Complex.abs_re_le_norm _).trans_eq (unit_norm r),unit_lower r b,?_⟩
  have u:=Complex.abs_im_le_norm (unit (rest z j w)-1)
  rw [Complex.sub_im,Complex.one_im,sub_zero] at u
  rw [tcoord,abs_div,abs_of_pos sp,div_le_iff₀ sp,mul_comm]
  exact u.trans b
lemma weight_scale (n:ℕ) (h:0 < w.re) (z:Fin m → ℂ) (j:Fin m) :
    realWeight n (rest z j w) (z j).re w.re ((z j).im-w.im) =
      ((‖rest z j w‖*Real.sinh w.re:ℝ):ℂ)*
      reduced n (z j).re w.re ((z j).im-w.im) (acoord z w j) (tcoord z w j):=by
  apply reduced_scale
  · have e:=congrArg Complex.re (unit_restore (rest z j w))
    rw [Complex.re_ofReal_mul] at e
    exact e.symm
  have e:=congrArg Complex.im (unit_restore (rest z j w))
  rw [Complex.im_ofReal_mul] at e
  rw [tcoord,mul_assoc,mul_div_cancel₀ _ (Real.sinh_pos_iff.mpr h).ne']
  exact e.symm
end Tang.PairInterp
namespace Tang.PairInterp
open Finset
open scoped ComplexConjugate
open Complex (exp sinh cosh I)
variable {n:ℕ}
lemma coord_norm (a b:ℝ):‖(a:ℂ)+b*I‖^2 = a^2+b^2:=by
  rw [Complex.sq_norm,Complex.normSq_apply]
  simp only [Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,Complex.I_re,
    Complex.I_im,Complex.ofReal_re,Complex.ofReal_im]
  ring
lemma even_coords (ne:n%2 = 0) (X x δ a t:ℝ) :
    reduced n X x δ a t =
      ((a*Real.cos δ+t*Real.cosh x*Real.sin δ:ℝ):ℂ) + ((t*Real.sinh X:ℝ):ℂ)*I:=by
  rw [reduced,ite_eq_left ne]
  simp only [Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_cos,Complex.ofReal_sin,
    Complex.ofReal_cosh,Complex.ofReal_sinh]
  ring
lemma odd_coords (X δ a t:ℝ) :
    a*cosh ((X:ℂ)-δ*I) + I*t*sinh ((X:ℂ)-δ*I) =
      (((a*Real.cos δ+t*Real.sin δ)*Real.cosh X:ℝ):ℂ) +
        (((t*Real.cos δ-a*Real.sin δ)*Real.sinh X:ℝ):ℂ)*I:=by
  rw [Complex.cosh_sub,Complex.sinh_sub,Complex.cosh_mul_I,Complex.sinh_mul_I]
  simp only [Complex.ofReal_add,Complex.ofReal_sub,Complex.ofReal_mul,Complex.ofReal_cos,
    Complex.ofReal_sin,Complex.ofReal_cosh,Complex.ofReal_sinh]
  linear_combination -(t:ℂ)*cosh (X:ℂ)*Complex.sin δ*Complex.I_sq
lemma odd_norm (X δ a t:ℝ) :
    ‖a*cosh ((X:ℂ)-δ*I) + I*t*sinh ((X:ℂ)-δ*I)‖^2 =
      (a*Real.cos δ+t*Real.sin δ)^2 + (a^2+t^2)*Real.sinh X^2:=by
  rw [odd_coords,coord_norm]
  linear_combination (a*Real.cos δ+t*Real.sin δ)^2*Real.cosh_sq_sub_sinh_sq X +
    (a^2+t^2)*Real.sinh X^2*Real.sin_sq_add_cos_sq δ
lemma odd_scaled (ne:n%2 ≠ 0) (X x δ a t:ℝ) :
    reduced n X x δ a t =
      ((a/Real.cosh (x/2):ℝ):ℂ)*cosh (((X/2:ℝ):ℂ)-((δ/2:ℝ):ℂ)*I) +
      I*((2*t*Real.cosh (x/2):ℝ):ℂ)*sinh (((X/2:ℝ):ℂ)-((δ/2:ℝ):ℂ)*I):=by
  rw [reduced,ite_eq_right ne]
  simp only [Complex.ofReal_mul,Complex.ofReal_div,Complex.ofReal_ofNat,Complex.ofReal_cosh]
  rw [show ((X:ℂ)-δ*I)/2 = (X:ℂ)/2-δ/2*I by ring]
  ring
lemma even_norm (ne:n%2 = 0) (X x δ a t:ℝ) :
    ‖reduced n X x δ a t‖^2 =
      (a*Real.cos δ+t*Real.cosh x*Real.sin δ)^2+(t*Real.sinh X)^2:=by
  rw [even_coords ne,coord_norm]
end Tang.PairInterp
namespace Tang.PairInterp
open Finset
open scoped ComplexConjugate
variable {n:ℕ} {a b t B X x δ d:ℝ}
noncomputable def cap (n:ℕ) (X x d B:ℝ) :=
  if n%2 = 0 then
    Real.sqrt ((1+B*Real.cosh x*min 1 (Real.sqrt d))^2+(B*Real.sinh X)^2)
  else
    let u:=2*B*Real.cosh (x/2)
    Real.sqrt ((1+u*(Real.sqrt d/2))^2+(1+u^2)*Real.sinh (X/2)^2)
lemma plus_sq (ha:|a| ≤ 1) (ht:|t| ≤ B) (h:|Real.sin δ| ≤ b) :
    (a*Real.cos δ+t*Real.sin δ)^2 ≤ (1+B*b)^2:=by
  rw [← sq_abs (a*Real.cos δ+t*Real.sin δ)]
  apply pow_le_pow_left₀ (abs_nonneg _)
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) ha).trans (Real.abs_cos_le_one _)
  rw [abs_mul]
  exact mul_le_mul ht h (abs_nonneg _) ((abs_nonneg _).trans ht)
lemma abs_sq {r u:ℝ} (h:|r| ≤ u):r^2 ≤ u^2:=by
  rw [← sq_abs r]
  exact pow_le_pow_left₀ (abs_nonneg _) h 2
lemma cap_bound (n:ℕ) (X x:ℝ)
    (ha:|a| ≤ 1) (ht:|t| ≤ B)
    (hs:|Real.sin δ| ≤ min 1 (Real.sqrt d))
    (hh:|Real.sin (δ/2)| ≤ Real.sqrt d/2) :
    ‖reduced n X x δ a t‖ ≤ cap n X x d B:=by
  rw [cap]
  split_ifs with ne
  · apply Real.le_sqrt_of_sq_le
    rw [even_norm ne]
    have k:|t*Real.cosh x| ≤ B*Real.cosh x:=by
      rw [abs_mul,abs_of_pos (Real.cosh_pos _)]
      exact mul_le_mul_of_nonneg_right ht (Real.cosh_pos _).le
    refine add_le_add (plus_sq ha k hs) ?_
    rw [mul_pow,mul_pow]
    exact mul_le_mul_of_nonneg_right (abs_sq ht) (sq_nonneg _)
  apply Real.le_sqrt_of_sq_le
  rw [odd_scaled ne,odd_norm]
  have k:|2*t*Real.cosh (x/2)| ≤ 2*B*Real.cosh (x/2):=by
    rw [abs_mul,abs_mul,abs_of_pos (Real.cosh_pos _),abs_of_pos (by norm_num:(0:ℝ) < 2)]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left ht (by norm_num)) (Real.cosh_pos _).le
  have i:|a/Real.cosh (x/2)| ≤ 1:=by
    rw [abs_div,abs_of_pos (Real.cosh_pos _),div_le_one (Real.cosh_pos _)]
    exact ha.trans (Real.one_le_cosh _)
  have l:=abs_sq i
  rw [one_pow] at l
  exact add_le_add (plus_sq i k hh)
    (mul_le_mul_of_nonneg_right (add_le_add l (abs_sq k)) (sq_nonneg _))
lemma cap_delta {u w:ℂ} (n:ℕ)
    (ha:|a| ≤ 1) (ht:|t| ≤ B) (hd:delta u w ≤ d) :
    ‖reduced n u.re w.re (u.im-w.im) a t‖ ≤ cap n u.re w.re d B:=by
  refine cap_bound n _ _ ha ht ((delta_sin u w).trans
    (min_le_min_left _ (Real.sqrt_le_sqrt hd))) ?_
  rw [delta_half] at hd
  rw [le_div_iff₀ (by norm_num:(0:ℝ) < 2)]
  apply Real.le_sqrt_of_sq_le
  rw [mul_pow,sq_abs]
  linarith
end Tang.PairInterp
namespace Tang.PairInterp
open Finset
open scoped ComplexConjugate
open Complex (exp sinh cosh I)
variable {m n:ℕ} {P:ℂ[X]} {z:Fin m → ℂ} {w:ℂ}
noncomputable def target (n:ℕ) (P:ℂ[X]) (w:ℂ) :=
  if w = 0 then (deriv (W n P) 0).re else (V n P w).re/(n*Real.sinh w.re)
noncomputable def partA (z:Fin m → ℂ) (w:ℂ) (j:Fin m) :=
  if w = 0 then 1 else acoord z w j
noncomputable def partT (z:Fin m → ℂ) (w:ℂ) (j:Fin m) :=
  if w = 0 then slope z j else tcoord z w j
noncomputable def amplitude (n:ℕ) (z:Fin m → ℂ) (w:ℂ) (j:Fin m) :=
  ‖rest z j w‖/(n*Real.sinh (z j).re)
noncomputable def direction (n:ℕ) (z:Fin m → ℂ) (w:ℂ) (j:Fin m) :=
  reduced n (z j).re w.re ((z j).im-w.im) (partA z w j) (partT z w j)
noncomputable def multiplier (n:ℕ) (z:Fin m → ℂ) (w:ℂ) (j:Fin m) :=
  (amplitude n z w j:ℂ)*direction n z w j/rest z j (z j)
lemma multiply (n:ℕ) (z:Fin m → ℂ) (w:ℂ) (j:Fin m) (y:ℂ) :
    (multiplier n z w j*y).re =
      amplitude n z w j * (direction n z w j*(y/rest z j (z j))).re:=by
  rw [multiplier,← Complex.re_ofReal_mul]
  congr 1
  ring
lemma at_origin (a:∀ i,0 < (z i).re) (n:ℕ) (j:Fin m) (v:ℂ) :
    origin n z j v / n = amplitude n z 0 j * (direction n z 0 j*v).re:=by
  rw [origin,origin_reduced,amplitude,direction,partA,partT,ite_eq_left rfl,ite_eq_left rfl,
    Complex.zero_re,Complex.zero_im,sub_zero,rest_zero,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (base_pos a j)]
  ring
lemma interior (h:0 < w.re) (n:ℕ) (z:Fin m → ℂ) (j:Fin m) (v:ℂ) :
    (pair n z j v w).re/(n*Real.sinh w.re) =
      amplitude n z w j * (direction n z w j*v).re:=by
  have nz:w ≠ 0:=by intro e;rw [e,Complex.zero_re] at h; exact h.false
  have p:=Real.sinh_pos_iff.mpr h
  rw [real_pair,weight_scale n h,radial,← Complex.ofReal_sinh,Complex.div_ofReal_re,mul_assoc,
    Complex.re_ofReal_mul,amplitude,direction,partA,partT,ite_eq_right nz,ite_eq_right nz]
  field_simp
theorem formula (np:2 ≤ n) (mn:n/2 = m)
    (a:∀ i,0 < (z i).re) (d:Function.Injective (fun i => (z i).re))
    (r:P.eval 0 = 0) (deg:P.natDegree < n)
    (reflect:∀ i,V n P (-conj (z i)) = -conj (V n P (z i))) (h:w = 0 ∨ 0 < w.re) :
    target n P w = ∑ j,(multiplier n z w j*V n P (z j)).re:=by
  rcases h with rfl|h
  · rw [target,ite_eq_left rfl,(originalD np mn a d r deg reflect).deriv,
      Complex.ofReal_re,Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [multiply,at_origin a,quotient]
  have nz:w ≠ 0:=by intro e;rw [e,Complex.zero_re] at h; exact h.false
  rw [target,ite_eq_right nz,interpolate np mn a d r deg reflect w,Complex.re_sum,Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [multiply,interior h,quotient]
end Tang.PairInterp
namespace Tang.PairInterp
open Finset
open scoped ComplexConjugate
variable {m n:ℕ} {P:ℂ[X]} {z:Fin m → ℂ} {w:ℂ} {D:Fin m → ℝ}
noncomputable def envelope (n:ℕ) (z:Fin m → ℂ) (w:ℂ) (D:Fin m → ℝ) (j:Fin m) :=
  cost z w D j * cap n (z j).re w.re (D j) (budget z w D j)/(n*Real.sinh (z j).re)
lemma control (h:w = 0 ∨ 0 < w.re) (a:∀ i,w.re < (z i).re)
    (e:∀ i,delta (z i) w ≤ D i) (j:Fin m) :
    |partA z w j| ≤ 1 ∧ 1-(Real.sinh w.re*budget z w D j)^2/2 ≤ partA z w j ∧
      |partT z w j| ≤ budget z w D j:=by
  rw [partA,partT]
  rcases h with rfl|h
  · rw [ite_eq_left rfl,ite_eq_left rfl,abs_one]
    have l:=slope_budget (z:=z) (by simpa only [Complex.zero_re] using a) e j
    exact ⟨le_rfl,by linarith [sq_nonneg (Real.sinh (0:ℂ).re*budget z 0 D j)],l⟩
  have nz:w ≠ 0:=by intro r;rw [r,Complex.zero_re] at h;exact h.false
  rw [ite_eq_right nz,ite_eq_right nz]
  exact coordinates h a e j
lemma multiplier_bound (n:ℕ) (h:w = 0 ∨ 0 < w.re)
    (a:∀ i,w.re < (z i).re) (d:Function.Injective (fun i => (z i).re))
    (e:∀ i,delta (z i) w ≤ D i) (j:Fin m) :
    ‖multiplier n z w j‖ ≤ envelope n z w D j:=by
  have h0:0 ≤ w.re:=h.elim (by intro i;rw [i,Complex.zero_re]) le_of_lt
  have p (i:Fin m):0 < (z i).re:=h0.trans_lt (a i)
  have l:=cost_bound p d e j
  have k:=control h a e j
  have r:‖direction n z w j‖ ≤ cap n (z j).re w.re (D j) (budget z w D j) :=
    cap_delta n k.1 k.2.2 (e j)
  have q:=(Real.sinh_pos_iff.mpr (p j)).le
  have an:0 ≤ amplitude n z w j:=by unfold amplitude; positivity
  rw [multiplier,norm_div,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg an,
    amplitude,envelope]
  calc
    _ = (‖rest z j w‖/‖rest z j (z j)‖)*‖direction n z w j‖/(n*Real.sinh (z j).re):=by ring
    _ ≤ _:=div_le_div_of_nonneg_right
      (mul_le_mul l r (norm_nonneg _) ((by positivity:0 ≤ ‖rest z j w‖/‖rest z j (z j)‖).trans l))
      (by positivity)
theorem envelope_sum (np:2 ≤ n) (mn:n/2 = m)
    (h:w = 0 ∨ 0 < w.re) (a:∀ i,w.re < (z i).re)
    (d:Function.Injective (fun i => (z i).re))
    (r:P.eval 0 = 0) (deg:P.natDegree < n)
    (reflect:∀ i,V n P (-conj (z i)) = -conj (V n P (z i)))
    (e:∀ i,delta (z i) w ≤ D i) :
    |target n P w| ≤ ∑ j,envelope n z w D j * ‖V n P (z j)‖:=by
  have h0:0 ≤ w.re:=h.elim (by intro i;rw [i,Complex.zero_re]) le_of_lt
  rw [formula np mn (fun i => h0.trans_lt (a i)) d r deg reflect h]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (multiplier_bound n h a d e j) (norm_nonneg _)
end Tang.PairInterp
end
section
namespace Tang.PairInterp
open Finset
open scoped ComplexConjugate
open Complex (exp I)
variable {m:ℕ} {u w:ℂ} {ξ θ B:ℝ}
noncomputable def loss (B:ℝ):=min 1 (max 0 (B-π/2))
def Polar (u:ℂ) (θ:ℝ):Prop:=(‖u‖:ℂ)*exp (θ*I) = u
lemma polar_arg (u:ℂ):Polar u u.arg:=Complex.norm_mul_exp_arg_mul_I _
lemma polar_ofReal {a:ℝ} (h:0 ≤ a):Polar (a:ℂ) 0:=by
  rw [Polar,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg h,Complex.ofReal_zero,zero_mul,
    Complex.exp_zero,mul_one]
lemma Polar.mul (a:Polar u ξ) (b:Polar w θ):Polar (u*w) (ξ+θ):=by
  unfold Polar at *
  rw [norm_mul,Complex.ofReal_mul,Complex.ofReal_add,add_mul,Complex.exp_add,
    mul_mul_mul_comm,a,b]
lemma Polar.div (a:Polar u ξ) (b:Polar w θ):Polar (u/w) (ξ-θ):=by
  unfold Polar at *
  rw [norm_div,Complex.ofReal_div,Complex.ofReal_sub,sub_mul,Complex.exp_sub,
    div_mul_div_comm,a,b]
lemma prod_polar (f:Fin m → ℂ) (s:Finset (Fin m)) :
    Polar (∏ i ∈ s,f i) (∑ i ∈ s,(f i).arg):=by
  rw [Polar,norm_prod,Complex.ofReal_prod,Complex.ofReal_sum,Finset.sum_mul,
    Complex.exp_sum,← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => Complex.norm_mul_exp_arg_mul_I _
lemma arg_bound (h:0 < u.re):|u.arg| ≤ |u.im|/u.re:=by
  have p:=Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl h)
  refine (Real.le_tan (abs_nonneg _) p).trans ((le_abs_self _).trans_eq ?_)
  rcases le_total 0 u.arg with k|k
  · rw [abs_of_nonneg k,Complex.tan_arg,abs_div,abs_of_pos h]
  rw [abs_of_nonpos k,Real.tan_neg,abs_neg,Complex.tan_arg,abs_div,abs_of_pos h]
lemma angle_loss (h:|θ| ≤ B):-Real.cos θ ≤ loss B:=by
  refine le_min (neg_le.mpr (Real.neg_one_le_cos _)) ?_
  by_cases k:|θ| ≤ π/2
  · exact le_trans (neg_nonpos.mpr (Real.cos_nonneg_of_mem_Icc (abs_le.mp k))) (le_max_left _ _)
  apply le_trans _ (le_max_right _ _)
  have l:0 ≤ |θ|-π/2:=sub_nonneg.mpr (le_of_not_ge k)
  have a:=Real.abs_sin_le_abs (x:=|θ|-π/2)
  rw [abs_of_nonneg l,Real.sin_sub_pi_div_two,Real.cos_abs] at a
  exact (le_abs_self _).trans (a.trans (sub_le_sub_right h _))
lemma Polar.bound (a:Polar u θ) (h:|θ| ≤ B):-u.re ≤ loss B*‖u‖:=by
  have e:=congrArg Complex.re a
  simp only [Complex.exp_re,Complex.mul_re,Complex.mul_im,
    Complex.I_re,Complex.I_im,Complex.ofReal_re,Complex.ofReal_im,
    mul_zero,zero_mul,sub_zero,Real.exp_zero,mul_one,add_zero,one_mul] at e
  rw [←e,← mul_neg,mul_comm]
  exact mul_le_mul_of_nonneg_right (angle_loss h) (norm_nonneg _)
end Tang.PairInterp
namespace Tang.PairInterp
open Finset
open scoped ComplexConjugate
variable {m n:ℕ} {u w:ℂ} {z:Fin m → ℂ} {E:Fin m → ℝ}
    {j:Fin m} {B Q θ:ℝ}
lemma arg_pole {d:ℝ} (h:0 ≤ w.re) (hu:w.re < u.re) (hd:delta u w ≤ d) :
    |(pole u w).arg| ≤ Real.sinh w.re * tilt u w d:=by
  have l:=sub_pos.mpr (height_gap h hu)
  have hp:=l.trans_le (pole_real u w)
  have r:=Real.sinh_nonneg_iff.mpr h
  refine (arg_bound hp).trans ?_
  rw [tilt,← mul_div_assoc,(pole_coordinates u w).2,abs_mul,abs_of_nonneg r]
  exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left
    ((delta_sin u w).trans (min_le_min_left _ (Real.sqrt_le_sqrt hd))) r)
    l (pole_real u w)
lemma first_rest (x:0 < (z j).re) (a:∀ i,i ≠ j → (z j).re < (z i).re)
    (e:∀ i,i ≠ j → delta (z i) (z j) ≤ E i) :
    ∃ p,Polar (rest z j (z j)) p ∧ |p| ≤ Real.sinh (z j).re * budget z (z j) E j:=by
  refine ⟨_,prod_polar (fun i => pole (z i) (z j)) (Finset.univ.erase j),?_⟩
  rw [budget,Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi => ?_)
  have ne:=(Finset.mem_erase.mp hi).1
  exact arg_pole x.le (a i ne) (e i ne)
lemma first_loss (x:0 < (z j).re) (a:∀ i,i ≠ j → (z j).re < (z i).re)
    (e:∀ i,i ≠ j → delta (z i) (z j) ≤ E i) (v:Polar u θ)
    (k:|(direction n z w j).arg| ≤ Q)
    (b:|θ|+Real.sinh (z j).re*budget z (z j) E j+Q ≤ B) :
    -(multiplier n z w j*u).re ≤ ‖multiplier n z w j‖*(loss B*‖u‖):=by
  obtain ⟨p,hp,l⟩:=first_rest x a e
  have ha:0 ≤ amplitude n z w j:=by
    have:=Real.sinh_pos_iff.mpr x
    unfold amplitude
    positivity
  have y:=(((polar_ofReal ha).mul (polar_arg (direction n z w j))).div hp).mul v
  have r:|0+(direction n z w j).arg-p+θ| ≤ B:=by
    rw [zero_add]
    refine (abs_add_le _ _).trans ?_
    linarith [abs_sub (direction n z w j).arg p]
  have t:=y.bound r
  change -(multiplier n z w j*u).re ≤ loss B*‖multiplier n z w j*u‖ at t
  rw [norm_mul,mul_left_comm] at t
  exact t
lemma signed_term {M U V:ℂ} {τ W:ℝ} (tp:0 ≤ τ)
    (hm:‖M‖ ≤ W) (h:-(M*V).re ≤ ‖M‖*(τ*‖V‖)) :
    (M*(U-V)).re ≤ W*(‖U‖+τ*‖V‖):=by
  rw [mul_sub,Complex.sub_re,sub_eq_add_neg]
  have e:=Complex.re_le_norm (M*U)
  rw [norm_mul] at e
  refine (add_le_add e h).trans ?_
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_right hm (by positivity)
lemma unsigned_term {M U V:ℂ} {W:ℝ} (hm:‖M‖ ≤ W) :
    (M*(U-V)).re ≤ W*(‖U‖+1*‖V‖):=by
  apply signed_term zero_le_one hm
  have e:=(neg_le_abs _).trans (Complex.abs_re_le_norm (M*V))
  rw [norm_mul] at e
  rwa [one_mul]
end Tang.PairInterp
namespace Tang.PairInterp
open Finset
open scoped ComplexConjugate
open Complex (I)
variable {n:ℕ} {X x δ a t d χ B s c H K:ℝ} {u w:ℂ}
lemma first_real (hp:0 ≤ χ) (ha:χ ≤ a) (ht:|t| ≤ B)
    (cp:0 ≤ c) (hc:c ≤ Real.cos δ) (hs:|Real.sin δ| ≤ s) :
    χ*c-B*s ≤ a*Real.cos δ+t*Real.sin δ:=by
  have e:=mul_le_mul ha hc cp (hp.trans ha)
  have f:|t*Real.sin δ| ≤ B*s:=by
    rw [abs_mul]
    exact mul_le_mul ht hs (abs_nonneg _) ((abs_nonneg _).trans ht)
  linarith [neg_le_abs (t*Real.sin δ)]
lemma first_imag (ha:|a| ≤ 1) (ht:|t| ≤ B) (hs:|Real.sin δ| ≤ s) :
    |t*Real.cos δ-a*Real.sin δ| ≤ s+B:=by
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_mul,add_comm]
  exact add_le_add (mul_le_of_le_one_left (abs_nonneg _) ha |>.trans hs)
    (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _) |>.trans ht)
lemma even_box (ne:n%2 = 0) (xp:0 ≤ X) (x:ℝ)
    (hp:0 ≤ χ) (ha:χ ≤ a) (ht:|t| ≤ B)
    (cp:0 ≤ c) (hc:c ≤ Real.cos δ) (hs:|Real.sin δ| ≤ s) :
    χ*c-B*Real.cosh x*s ≤ (reduced n X x δ a t).re ∧
      |(reduced n X x δ a t).im| ≤ B*Real.sinh X:=by
  rw [even_coords ne]
  simp only [Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,Complex.I_re,
    Complex.I_im,Complex.ofReal_re,Complex.ofReal_im,mul_zero,mul_one,sub_zero,
    add_zero,zero_add]
  have k:|t*Real.cosh x| ≤ B*Real.cosh x:=by
    rw [abs_mul,abs_of_pos (Real.cosh_pos _)]
    exact mul_le_mul_of_nonneg_right ht (Real.cosh_pos _).le
  refine ⟨first_real hp ha k cp hc hs,?_⟩
  rw [abs_mul,abs_of_nonneg (Real.sinh_nonneg_iff.mpr xp)]
  exact mul_le_mul_of_nonneg_right ht (Real.sinh_nonneg_iff.mpr xp)
lemma odd_box (ne:n%2 ≠ 0) (xp:0 ≤ X) (x:ℝ)
    (hp:0 ≤ χ) (ha:χ ≤ a) (hu:|a| ≤ 1) (ht:|t| ≤ B)
    (cp:0 ≤ c) (hc:c ≤ Real.cos (δ/2)) (hs:|Real.sin (δ/2)| ≤ s) :
    let r:=Real.cosh (x/2)
    let k:=2*B*r
    (χ/r*c-k*s)*Real.cosh (X/2) ≤ (reduced n X x δ a t).re ∧
      |(reduced n X x δ a t).im| ≤ (s+k)*Real.sinh (X/2):=by
  rw [odd_scaled ne,odd_coords]
  simp only [Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,Complex.I_re,
    Complex.I_im,Complex.ofReal_re,Complex.ofReal_im,mul_zero,mul_one,sub_zero,
    add_zero,zero_add]
  have h:=Real.cosh_pos (x/2)
  have q:|2*t*Real.cosh (x/2)| ≤ 2*B*Real.cosh (x/2):=by
    rw [abs_mul,abs_mul,abs_of_pos h,abs_of_pos (by norm_num:(0:ℝ) < 2)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht (by norm_num)) h.le
  have l:=first_real (div_nonneg hp h.le) (div_le_div_of_nonneg_right ha h.le) q cp hc hs
  have i:|a/Real.cosh (x/2)| ≤ 1:=by
    rw [abs_div,abs_of_pos h,div_le_one h]
    exact hu.trans (Real.one_le_cosh _)
  refine ⟨mul_le_mul_of_nonneg_right l (Real.cosh_pos _).le,?_⟩
  have p:=Real.sinh_nonneg_iff.mpr (by positivity:0 ≤ X/2)
  rw [abs_mul,abs_of_nonneg p]
  exact mul_le_mul_of_nonneg_right (first_imag i q hs) p
lemma half_cos (hd:delta u w ≤ d) (hp:|u.im-w.im| ≤ π) :
    Real.sqrt (1-d/4) ≤ Real.cos ((u.im-w.im)/2):=by
  have c:0 ≤ Real.cos ((u.im-w.im)/2):=by
    apply Real.cos_nonneg_of_mem_Icc
    rcases abs_le.mp hp with ⟨l,r⟩
    exact ⟨by linarith,by linarith⟩
  rw [delta_half] at hd
  exact Real.sqrt_le_iff.mpr ⟨c,by linarith [Real.sin_sq_add_cos_sq ((u.im-w.im)/2)]⟩
lemma half_sin (hd:delta u w ≤ d) :
    |Real.sin ((u.im-w.im)/2)| ≤ Real.sqrt d/2:=by
  rw [delta_half] at hd
  rw [le_div_iff₀ (by norm_num:(0:ℝ) < 2)]
  apply Real.le_sqrt_of_sq_le
  rw [mul_pow,sq_abs]
  linarith
lemma phase_box {v:ℂ} (h:0 < H) (a:H ≤ v.re) (b:|v.im| ≤ K) :
    |v.arg| ≤ K/H :=
  (arg_bound (h.trans_le a)).trans (div_le_div₀ ((abs_nonneg _).trans b) b h a)
end Tang.PairInterp
namespace Tang.PairInterp
open Finset
open scoped ComplexConjugate
variable {m n:ℕ} {u w:ℂ} {z:Fin m → ℂ} {D E:Fin m → ℝ}
    {j:Fin m} {B Q θ:ℝ}
noncomputable def chi (x b:ℝ):=1-(Real.sinh x*b)^2/2
noncomputable def floorRe (n:ℕ) (x d b:ℝ) :=
  if n%2 = 0 then
    chi x b*(1-d/2)-b*Real.cosh x*min 1 (Real.sqrt d)
  else
    chi x b/Real.cosh (x/2)*Real.sqrt (1-d/4) -
      2*b*Real.cosh (x/2)*(Real.sqrt d/2)
noncomputable def ceilIm (n:ℕ) (X x d b:ℝ) :=
  if n%2 = 0 then b*Real.sinh X
  else (Real.sqrt d/2+2*b*Real.cosh (x/2))*Real.sinh (X/2)/Real.cosh (X/2)
noncomputable def errorArg (n:ℕ) (z:Fin m → ℂ) (w:ℂ) (D:Fin m → ℝ) (j:Fin m) :=
  ceilIm n (z j).re w.re (D j) (budget z w D j) /
    floorRe n w.re (D j) (budget z w D j)
lemma angle (h:w = 0 ∨ 0 < w.re) (a:∀ i,w.re < (z i).re)
    (e:∀ i,delta (z i) w ≤ D i)
    (cp:0 ≤ chi w.re (budget z w D j)) (hd:D j ≤ 2)
    (hp:|(z j).im-w.im| ≤ π)
    (hR:0 < floorRe n w.re (D j) (budget z w D j)) :
    |(direction n z w j).arg| ≤ errorArg n z w D j:=by
  have h0:0 ≤ w.re:=h.elim (by intro i;rw [i,Complex.zero_re]) le_of_lt
  have p:=h0.trans (a j).le
  obtain ⟨ha,l,t⟩:=control h a e j
  rw [errorArg,ceilIm,floorRe,direction]
  by_cases ne:n%2 = 0
  · have cc:1-D j/2 ≤ Real.cos ((z j).im-w.im):=by
      have b:=e j
      rw [delta] at b
      linarith
    have s:=(delta_sin (z j) w).trans (min_le_min_left _ (Real.sqrt_le_sqrt (e j)))
    have r:=even_box ne p w.re cp l t (by linarith:0 ≤ 1-D j/2) cc s
    rw [ite_eq_left ne,ite_eq_left ne]
    rw [floorRe,ite_eq_left ne] at hR
    exact phase_box hR r.1 r.2
  have r:=odd_box ne p w.re cp l ha t (Real.sqrt_nonneg _) (half_cos (e j) hp) (half_sin (e j))
  rw [ite_eq_right ne,ite_eq_right ne,← div_mul_eq_div_div]
  rw [floorRe,ite_eq_right ne] at hR
  rw [mul_comm (Real.cosh ((z j).re/2))]
  exact phase_box (mul_pos hR (Real.cosh_pos _)) r.1 r.2
lemma loss_nn (B:ℝ):0 ≤ loss B :=
  le_min zero_le_one (le_max_left _ _)
lemma signed_bound (n:ℕ) (h:w = 0 ∨ 0 < w.re)
    (a:∀ i,w.re < (z i).re) (d:Function.Injective (fun i => (z i).re))
    (e:∀ i,delta (z i) w ≤ D i)
    (first:∀ i,i ≠ j → (z j).re < (z i).re)
    (s:∀ i,i ≠ j → delta (z i) (z j) ≤ E i)
    (cp:0 ≤ chi w.re (budget z w D j)) (hd:D j ≤ 2)
    (hp:|(z j).im-w.im| ≤ π)
    (hR:0 < floorRe n w.re (D j) (budget z w D j))
    (v:Polar u θ)
    (b:|θ|+Real.sinh (z j).re*budget z (z j) E j+errorArg n z w D j ≤ B)
    (U:ℂ) :
    (multiplier n z w j*(U-u)).re ≤ envelope n z w D j * (‖U‖+loss B*‖u‖):=by
  have h0:0 ≤ w.re:=h.elim (by intro i;rw [i,Complex.zero_re]) le_of_lt
  have r:=first_loss (h0.trans_lt (a j)) first s v (angle h a e cp hd hp hR) b
  exact signed_term (loss_nn B) (multiplier_bound n h a d e j) r
end Tang.PairInterp
namespace Tang.PairInterp
open Finset
open scoped ComplexConjugate
variable {u w:ℂ} {d e θ:ℝ}
noncomputable def absangle (d:ℝ) :=
  if d < 3.9 then Real.sqrt (d/(4-d)) else π/2
lemma half_angle (p:|θ| ≤ π) (h:2*(1-Real.cos θ) ≤ d) :
    |θ|/2 ≤ absangle d:=by
  rw [absangle]
  split_ifs with l
  · have e:=Real.cos_two_mul_eq_one_sub (|θ|/2)
    rw [mul_div_cancel₀ _ (by norm_num:(2:ℝ) ≠ 0),Real.cos_abs] at e
    have r:=Real.sin_sq_add_cos_sq (|θ|/2)
    have c:0 < Real.cos (|θ|/2)^2:=by linarith
    have t:|θ|/2 < π/2:=by
      apply lt_of_le_of_ne (by linarith)
      intro b
      rw [b,Real.cos_pi_div_two] at c
      norm_num at c
    refine (Real.le_tan (by positivity) t).trans (Real.le_sqrt_of_sq_le ?_)
    rw [Real.tan_eq_sin_div_cos,div_pow,div_le_div_iff₀ c (by linarith:0 < 4-d)]
    linarith [congrArg (fun x => d*x) r]
  linarith
lemma absangle_bound (p:|u.im| ≤ π) (h:delta u 0 ≤ d):|u.im|/2 ≤ absangle d:=by
  rw [delta,Complex.zero_im,sub_zero] at h
  exact half_angle p h
lemma phase_range (p:|u.im| ≤ π) (h:delta u 0 ≤ d)
    (q:|w.im| ≤ π) (f:delta w 0 ≤ e)
    (b:absangle d + absangle e ≤ π/2):|u.im-w.im| ≤ π:=by
  linarith [absangle_bound p h,absangle_bound q f,abs_sub u.im w.im]
lemma phase_size (n:ℕ) (p:|u.im| ≤ π) (h:delta u 0 ≤ d) (ψ:ℝ) :
    |-ψ+n*u.im/2| ≤ |ψ|+n*absangle d:=by
  refine (abs_add_le _ _).trans ?_
  rw [abs_neg,abs_div,abs_mul,abs_of_nonneg (show 0 ≤ (n:ℝ) by positivity),
    abs_of_pos (by norm_num:(0:ℝ) < 2),mul_div_assoc]
  exact add_le_add_right (mul_le_mul_of_nonneg_left (absangle_bound p h) (Nat.cast_nonneg _)) _
end Tang.PairInterp
namespace Tang.PairInterp
open Finset
open scoped ComplexConjugate
variable {m n:ℕ} {P:ℂ[X]} {z:Fin m → ℂ} {w:ℂ} {D E:Fin m → ℝ}
    {j:Fin m} {τ:ℝ}
def Corrected (n:ℕ) (z:Fin m → ℂ) (w:ℂ) (D E:Fin m → ℝ) (j:Fin m) (v:ℂ) (τ:ℝ):Prop :=
  τ = 1 ∨
    (0 ≤ chi w.re (budget z w D j) ∧ D j ≤ 2 ∧ |(z j).im-w.im| ≤ π ∧
    0 < floorRe n w.re (D j) (budget z w D j) ∧
    ∃ θ B,Polar v θ ∧ |θ|+Real.sinh (z j).re*budget z (z j) E j+errorArg n z w D j ≤ B ∧
      τ = loss B)
theorem signed_sum (np:2 ≤ n) (mn:n/2 = m)
    (h:w = 0 ∨ 0 < w.re) (a:∀ i,w.re < (z i).re)
    (d:Function.Injective (fun i => (z i).re))
    (r:P.eval 0 = 0) (deg:P.natDegree < n)
    (reflect:∀ i,V n P (-conj (z i)) = -conj (V n P (z i)))
    (e:∀ i,delta (z i) w ≤ D i)
    (first:∀ i,i ≠ j → (z j).re < (z i).re)
    (s:∀ i,i ≠ j → delta (z i) (z j) ≤ E i)
    (U R:Fin m → ℂ) (split:∀ i,V n P (z i) = U i - R i)
    (ok:Corrected n z w D E j (R j) τ) :
    target n P w ≤ ∑ i,envelope n z w D i * (‖U i‖+(if i = j then τ else 1)*‖R i‖):=by
  have h0:0 ≤ w.re:=h.elim (by intro i;rw [i,Complex.zero_re]) le_of_lt
  rw [formula np mn (fun i => h0.trans_lt (a i)) d r deg reflect h]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [split]
  have u:=unsigned_term (U:=U i) (V:=R i) (multiplier_bound n h a d e i)
  by_cases k:i = j
  · rw [ite_eq_left k]
    subst i
    rcases ok with rfl|⟨cp,hd,hp,hR,θ,B,v,b,rfl⟩
    · exact u
    exact signed_bound n h a d e first s cp hd hp hR v b (U j)
  rw [ite_eq_right k]
  exact u
end Tang.PairInterp
end
section
namespace Tang.Mirror
open Tang.GammaTest Tang.PairInterp
open scoped ComplexConjugate
open Complex (exp I)
variable {n:ℕ} {p:ℂ[X]} {F g:ℂ → ℂ}
lemma orient {z:ℂ} (h:z ≠ 0) (u:ℂ) :
    ∃ b:ℂ,‖b‖ = 1 ∧ b^2 = -z/‖z‖ ∧ 0 ≤ (u*conj b).re:=by
  let b:=exp ((((-z).arg/2:ℝ):ℂ)*I)
  have p:‖b‖ = 1:=Complex.norm_exp_ofReal_mul_I _
  have e:b^2 = -z/‖z‖:=by
    have v:=Complex.norm_mul_exp_arg_mul_I (-z)
    rw [norm_neg] at v
    rw [eq_div_iff (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h)),mul_comm]
    unfold b
    rw [sq,← Complex.exp_add,Complex.ofReal_div,Complex.ofReal_ofNat,
      show ((-z).arg:ℂ)/2*I+((-z).arg:ℂ)/2*I = ((-z).arg:ℂ)*I by ring]
    exact v
  rcases le_total 0 (u*conj b).re with a|a
  · exact ⟨b,p,e,a⟩
  refine ⟨-b,by rwa [norm_neg],by rwa [neg_sq],?_⟩
  rw [map_neg,mul_neg,Complex.neg_re]
  exact neg_nonneg.mpr a
structure Data (n:ℕ) (p:ℂ[X]) (F g:ℂ → ℂ) where
  S:Spin n p F g
  A:Factorization n p F
  leading:A.lead = (F 0)^n/p.eval 0
  upper:∀ i,‖A.a i‖*‖F 0‖ ≤ 1
  β:ℂ
  norm:‖β‖ = 1
  square:β^2 = -A.lead/‖A.lead‖
  facing:0 ≤ ((g 0 ^ 2)⁻¹*conj β).re
lemma data (S:Spin n p F g):Nonempty (Data n p F g):=by
  obtain ⟨r,b,h⟩:=factors S.good S.deg
  have val (w:ℂ):p.eval w = ∏ i,(w-r i):=by rw [h,eval_prod];simp
  have root:=S.toInverse.root
  rw [val,Finset.prod_eq_zero_iff] at root
  obtain ⟨j,_,ej⟩:=root
  have f:=S.toInverse.centerPos
  have nz:=div_ne_zero (pow_ne_zero n f) S.toInverse.atZero
  have e:p.eval 0 = ∏ i,-r i:=by simp [val]
  obtain ⟨β,pb,qb,ub⟩:=orient nz (g 0 ^ 2)⁻¹
  refine ⟨S,⟨fun i => r i/F 0,j,(F 0)^n/p.eval 0,nz,?_,?_,?_⟩,rfl,?_,β,pb,qb,ub⟩
  · rw [← sub_eq_zero.mp ej,div_self f]
  · intro i
    rw [norm_div,le_div_iff₀ (norm_pos_iff.mpr f)]
    refine (mul_le_of_le_one_right (norm_nonneg _) S.toInverse.leOne).trans ?_
    rw [e,← Finset.mul_prod_erase _ _ (Finset.mem_univ i),norm_mul,norm_neg]
    apply mul_le_of_le_one_right (norm_nonneg _)
    rw [norm_prod]
    exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun j _ => by simpa using b j)
  · intro w
    rw [Q,val,div_mul_eq_mul_div,show (F 0)^n = ∏ _:Fin n,F 0 by simp,
      ← Finset.prod_mul_distrib]
    refine congrArg (· / p.eval 0) (Finset.prod_congr rfl fun i _ => ?_)
    rw [mul_sub,mul_div_cancel₀ _ f]
  intro i
  rw [norm_div,div_mul_cancel₀ _ (norm_ne_zero_iff.mpr f)]
  exact b i
namespace Data
variable (M:Data n p F g)
noncomputable def size:=‖M.A.lead‖
lemma size_pos:0 < M.size:=norm_pos_iff.mpr M.A.lead_ne
lemma size_eq:M.size = ‖F 0‖^n / ‖p.eval 0‖:=by
  rw [size,M.leading,norm_div,norm_pow]
lemma size_ne:(M.size:ℂ) ≠ 0:=Complex.ofReal_ne_zero.mpr M.size_pos.ne'
lemma beta_inv:M.β*conj M.β = 1:=by
  rw [Complex.mul_conj,← Complex.sq_norm,M.norm,one_pow,Complex.ofReal_one]
lemma beta_ne:M.β ≠ 0:=norm_ne_zero_iff.mp (M.norm.trans_ne one_ne_zero)
lemma lead_eq:M.A.lead = -M.β^2 * M.size:=by
  rw [M.square,neg_div,neg_neg]
  exact (div_mul_cancel₀ _ M.size_ne).symm
lemma total_ne:(1+(M.size:ℂ)) ≠ 0:=by
  rw [← Complex.ofReal_one,← Complex.ofReal_add]
  exact Complex.ofReal_ne_zero.mpr (by linarith [M.size_pos])
include M in
lemma orig_pos:0 < ‖p.eval 0‖:=norm_pos_iff.mpr M.S.toInverse.atZero
lemma root_ne (i:Fin n):M.A.a i ≠ 0 :=
  norm_pos_iff.mp (M.orig_pos.trans_le (M.A.bound i))
lemma root_hi (i:Fin n):‖M.A.a i‖ * ‖p.eval 0‖ ≤ 1 :=
  (mul_le_mul_of_nonneg_left M.S.toInverse.leRoot (norm_nonneg _)).trans (M.upper i)
end Data
end Tang.Mirror
namespace Tang.Mirror
open Tang.GammaTest Tang.PairInterp
open scoped ComplexConjugate
variable {n:ℕ} {p:ℂ[X]} {F g:ℂ → ℂ}
lemma product_degree (f:Fin n → ℂ[X]) (h:∀ i,(f i).natDegree ≤ 1) :
    (∏ i,f i).natDegree ≤ n ∧ (∏ i,f i).coeff n = ∏ i,(f i).coeff 1:=by
  have e:=coeff_prod_of_natDegree_le Finset.univ f 1 (fun i _ => h i)
  rw [Finset.card_univ,Fintype.card_fin,mul_one] at e
  refine ⟨(natDegree_prod_le Finset.univ f).trans
    ((Finset.sum_le_sum (fun i _ => h i)).trans_eq ?_),e⟩
  simp
lemma cut_degree {R:ℂ[X]} (hn:0 < n) (le:R.natDegree ≤ n) (h:R.coeff n = 0) :
    R.natDegree < n:=by
  refine le.lt_of_ne fun e => ?_
  rw [← e,coeff_natDegree,leadingCoeff_eq_zero] at h
  rw [h,natDegree_zero] at e
  exact hn.ne e
namespace Data
variable (M:Data n p F g)
noncomputable def raw:=C M.A.lead * ∏ i,(Polynomial.X-C (M.A.a i))
noncomputable def dual:=∏ i,(1-C (conj (M.A.a i))*Polynomial.X)
noncomputable def average:=C (1+(M.size:ℂ))⁻¹ * (M.raw+C (M.size:ℂ)*M.dual)
noncomputable def body:=C (conj M.β) * (M.average-1+C (M.β^2)*Polynomial.X^n)
lemma raw_eq (z:ℂ):M.raw.eval z = Q p F z:=by
  rw [M.A.form,raw,eval_mul,eval_C,eval_prod]
  simp only [eval_sub,eval_X,eval_C]
lemma dual_eq (z:ℂ):M.dual.eval z = ∏ i,(1-conj (M.A.a i)*z):=by
  rw [dual,eval_prod]
  simp only [eval_sub,eval_one,eval_mul,eval_C,eval_X]
lemma average_eq (z:ℂ) :
    M.average.eval z = (Q p F z+M.size*M.dual.eval z)/(1+M.size):=by
  rw [average,eval_mul,eval_C,eval_add,eval_mul,eval_C,M.raw_eq,div_eq_inv_mul]
lemma body_eq (z:ℂ) :
    M.body.eval z = conj M.β * (M.average.eval z-1+M.β^2*z^n):=by
  rw [body,eval_mul,eval_C,eval_add,eval_sub,eval_one,eval_mul,eval_C,eval_pow,eval_X]
lemma raw_zero:M.raw.eval 0 = 1:=by
  rw [M.raw_eq,Q,mul_zero,div_self M.S.toInverse.atZero]
lemma dual_zero:M.dual.eval 0 = 1:=by simp [M.dual_eq]
lemma average_zero:M.average.eval 0 = 1:=by
  rw [M.average_eq,← M.raw_eq,M.raw_zero,M.dual_zero,mul_one,div_self M.total_ne]
lemma body_zero:M.body.eval 0 = 0:=by
  have np:n ≠ 0:=by have:=M.S.high; omega
  rw [M.body_eq,M.average_zero,zero_pow np]
  ring
lemma lead_conj:conj M.A.lead * M.β^2 = -(M.size:ℂ):=by
  rw [M.lead_eq,map_mul,map_neg,map_pow,Complex.conj_ofReal]
  have e:=congrArg (·^2) M.beta_inv
  rw [mul_pow,one_pow] at e
  linear_combination -(M.size:ℂ)*e
lemma dual_leading:M.size*(∏ i,-conj (M.A.a i)) = -M.β^2:=by
  have h:=M.raw_zero
  rw [raw,eval_mul,eval_C,eval_prod] at h
  simp only [eval_sub,eval_X,eval_C,zero_sub] at h
  have e:=congrArg (conj:ℂ → ℂ) h
  simp only [map_one,map_mul,map_prod,map_neg] at e
  linear_combination (∏ i,-conj (M.A.a i))*M.lead_conj - M.β^2*e
lemma raw_degree:M.raw.natDegree ≤ n ∧ M.raw.coeff n = M.A.lead:=by
  have h:=product_degree (fun i => Polynomial.X-C (M.A.a i)) (by intro i;simp)
  rw [raw,coeff_C_mul,h.2]
  refine ⟨(natDegree_C_mul_le _ _).trans h.1,?_⟩
  simp
lemma dual_degree:M.dual.natDegree ≤ n ∧ M.size*M.dual.coeff n = -M.β^2:=by
  have h:=product_degree (fun i => 1-C (conj (M.A.a i))*Polynomial.X) (by
    intro i
    exact (natDegree_sub_le _ _).trans (max_le (by simp)
      ((natDegree_C_mul_le _ _).trans natDegree_X_le)))
  rw [dual,h.2]
  refine ⟨h.1,?_⟩
  simpa only [coeff_sub,coeff_one,one_ne_zero,ite_false,coeff_C_mul,coeff_X_one,
    mul_one,zero_sub] using M.dual_leading
lemma average_degree:M.average.natDegree ≤ n ∧ M.average.coeff n = -M.β^2:=by
  rw [average,coeff_C_mul,coeff_add,coeff_C_mul,M.raw_degree.2,M.dual_degree.2,M.lead_eq]
  refine ⟨(natDegree_C_mul_le _ _).trans
    (natDegree_add_le_of_degree_le M.raw_degree.1 ((natDegree_C_mul_le _ _).trans M.dual_degree.1)),?_⟩
  rw [← div_eq_inv_mul,div_eq_iff M.total_ne]
  ring
lemma body_degree:M.body.natDegree < n:=by
  have hn:0 < n:=by have:=M.S.high; omega
  apply cut_degree hn
  · rw [body]
    refine (natDegree_C_mul_le _ _).trans (natDegree_add_le_of_degree_le ?_ ?_)
    · exact (natDegree_sub_le _ _).trans (max_le M.average_degree.1 (by simp))
    exact (natDegree_C_mul_le _ _).trans (natDegree_X_pow_le _)
  rw [body,coeff_C_mul,coeff_add,coeff_sub,M.average_degree.2,coeff_C_mul,coeff_X_pow_self]
  simp [coeff_one,hn.ne']
end Data
end Tang.Mirror
namespace Tang.Mirror
open Tang.GammaTest Tang.PairInterp
open scoped ComplexConjugate
open Complex (exp I)
variable {n:ℕ} {p:ℂ[X]} {F g:ℂ → ℂ} {z:ℂ}
namespace Data
variable (M:Data n p F g)
lemma raw_flip (nz:z ≠ 0) :
    z^n * conj (Q p F (conj z)⁻¹) = conj M.A.lead * M.dual.eval z:=by
  rw [M.A.form,M.dual_eq,map_mul,mul_left_comm,map_prod,
    show z^n = ∏ _:Fin n,z by simp,← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [map_sub,map_inv₀,starRingEnd_self_apply,mul_sub,mul_inv_cancel₀ nz,mul_comm z]
lemma dual_flip (nz:z ≠ 0) :
    M.A.lead * (z^n * conj (M.dual.eval (conj z)⁻¹)) = Q p F z:=by
  rw [M.dual_eq,M.A.form,map_prod,show z^n = ∏ _:Fin n,z by simp,
    ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [map_sub,map_one,map_mul,map_inv₀,starRingEnd_self_apply,starRingEnd_self_apply,
    mul_sub,mul_one,mul_comm (M.A.a i),mul_inv_cancel_left₀ nz]
lemma average_flip (nz:z ≠ 0) :
    M.β^2 * (z^n * conj (M.average.eval (conj z)⁻¹)) = -M.average.eval z:=by
  rw [M.average_eq,M.average_eq,map_div₀,map_add,map_add,map_one,map_mul,Complex.conj_ofReal,
    ← mul_div_assoc,← mul_div_assoc,← neg_div]
  congr 1
  rw [mul_add,M.raw_flip nz,mul_left_comm (z^n),mul_add,
    ← mul_assoc,mul_comm (M.β^2) (conj M.A.lead),M.lead_conj]
  have d:=M.dual_flip nz
  rw [M.lead_eq] at d
  linear_combination -d
lemma body_flip (nz:z ≠ 0) :
    z^n * conj (M.body.eval (conj z)⁻¹) = -M.body.eval z:=by
  rw [M.body_eq,M.body_eq,map_mul,starRingEnd_self_apply,map_add,map_sub,
    map_one,map_mul,map_pow,map_pow,map_inv₀,starRingEnd_self_apply]
  have iv:z^n * (z⁻¹)^n = 1:=by rw [← mul_pow,mul_inv_cancel₀ nz,one_pow]
  linear_combination (conj M.β) * M.average_flip nz +
    (-M.β*z^n*conj (M.average.eval (conj z)⁻¹)+M.β*z^n+conj M.β) * M.beta_inv +
    M.β*(conj M.β)^2 * iv
lemma reflection (w:ℂ) :
    V n M.body (-conj w) = -conj (V n M.body w):=by
  have h:=M.body_flip (Complex.exp_ne_zero (-w))
  rw [← Complex.exp_conj,map_neg,Complex.exp_neg (x:=conj w),inv_inv] at h
  have e:conj (exp (n * -conj w / 2)) = exp (n*w/2) * exp (-w)^n:=by
    rw [← Complex.exp_conj,map_div₀,map_mul,map_natCast,map_neg,starRingEnd_self_apply,
      map_ofNat,← Complex.exp_natCast_mul,← Complex.exp_add]
    congr 1
    ring
  apply (conj:ℂ →+* ℂ).injective
  rw [V,V,neg_neg,map_neg,starRingEnd_self_apply,map_mul,e,mul_assoc,h,mul_neg]
end Data
end Tang.Mirror
namespace Tang.Mirror
open Tang.GammaTest Tang.PairInterp
open scoped ComplexConjugate
open Complex (exp I)
variable {n:ℕ} {p:ℂ[X]} {F g:ℂ → ℂ}
noncomputable def initial (g:ℂ → ℂ):=(g 0 ^ 2)⁻¹
lemma chain_zero (n:ℕ) (P:ℂ[X]) :
    deriv (W n P) 0 = P.eval 1/2-P.derivative.eval 1/n:=by
  have h:=((hasDerivAt_id' (0:ℂ)).neg.div_const (n:ℂ)).cexp
  have k:=((hasDerivAt_id' (0:ℂ)).div_const 2).cexp
  have d:=k.mul ((P.hasDerivAt (exp (-(0:ℂ)/n))).comp (0:ℂ) h)
  refine d.deriv.trans ?_
  simp only [Function.comp_apply,Pi.neg_apply,neg_zero,zero_div,Complex.exp_zero]
  ring
namespace Data
variable (M:Data n p F g)
lemma raw_one:M.raw.eval 1 = 0:=by
  rw [M.raw_eq,Q,mul_one,M.S.toInverse.root,zero_div]
lemma dual_one:M.dual.eval 1 = 0:=by
  rw [M.dual_eq]
  exact Finset.prod_eq_zero (Finset.mem_univ M.A.j)
    (by rw [M.A.root,map_one,mul_one,sub_self])
lemma average_one:M.average.eval 1 = 0:=by
  rw [M.average_eq,← M.raw_eq,M.raw_one,M.dual_one,mul_zero,add_zero,zero_div]
lemma beta_cube:conj M.β * M.β^2 = M.β:=by
  linear_combination M.β * M.beta_inv
lemma body_one:M.body.eval 1 = M.β-conj M.β:=by
  rw [M.body_eq,M.average_one,one_pow]
  linear_combination M.beta_cube
lemma dual_D :
    (M.size:ℂ)*M.dual.derivative.eval 1 = M.β^2 * conj (deriv (Q p F) 1):=by
  have h:M.dual.derivative.eval 1 = -∏ i ∈ Finset.univ.erase M.A.j,(1-conj (M.A.a i)):=by
    rw [dual,← Finset.mul_prod_erase _ _ (Finset.mem_univ M.A.j),M.A.root,map_one]
    simp [derivative_mul,eval_prod]
  rw [h,M.A.derivative_one,map_mul,map_prod]
  simp only [map_sub,map_one]
  linear_combination -(∏ i ∈ Finset.univ.erase M.A.j,(1-conj (M.A.a i)))*M.lead_conj
include M in
lemma signed_derivative:deriv (Q p F) 1 = -(n:ℂ)*initial g:=by
  have e:=deriv_pair M.S (mem_ball_self (x:=(0:ℂ)) one_pos)
  rw [M.S.toInverse.zero] at e
  have np:(n:ℂ) ≠ 0:=Nat.cast_ne_zero.mpr (by have:=M.S.high; omega)
  have gn:=right_ne_zero_of_mul (e.trans_ne (neg_ne_zero.mpr np))
  rw [initial,← div_eq_mul_inv,eq_div_iff gn,e]
lemma average_D :
    M.average.derivative.eval 1 =
      -(n:ℂ)*(initial g+M.β^2*conj (initial g))/(1+M.size):=by
  rw [average,derivative_C_mul,derivative_add,derivative_C_mul,
    eval_mul,eval_C,eval_add,eval_mul,eval_C,M.dual_D]
  have h:M.raw.derivative.eval 1 = deriv (Q p F) 1:=by
    rw [← M.raw.deriv,show (fun z => M.raw.eval z) = Q p F from funext M.raw_eq]
  rw [h,M.signed_derivative,map_mul,map_neg,map_natCast]
  ring
lemma body_D :
    M.body.derivative.eval 1 =
      n*(M.β-(initial g*conj M.β+conj (initial g)*M.β)/(1+M.size)):=by
  rw [body,derivative_C_mul,derivative_add,derivative_sub,derivative_one,sub_zero,
    derivative_C_mul,derivative_X_pow,eval_mul,eval_C,eval_add,eval_mul,eval_C,eval_mul,
    eval_C,eval_pow,eval_X,one_pow,mul_one,M.average_D]
  linear_combination (n-(n:ℂ)*conj (initial g)/(1+M.size))*M.beta_cube
lemma central :
    deriv (W n M.body) 0 =
      ((2*(initial g*conj M.β).re/(1+M.size)-M.β.re:ℝ):ℂ):=by
  have np:(n:ℂ) ≠ 0:=Nat.cast_ne_zero.mpr (by have:=M.S.high; omega)
  rw [chain_zero,M.body_one,M.body_D,mul_div_cancel_left₀ _ np]
  simp only [Complex.ofReal_sub,Complex.ofReal_div,Complex.ofReal_mul,Complex.ofReal_add,
    Complex.ofReal_ofNat,Complex.ofReal_one,Complex.re_eq_add_conj,
    map_mul,starRingEnd_self_apply]
  ring
lemma price_zero:target n M.body 0 = 2*(initial g*conj M.β).re/(1+M.size)-M.β.re:=by
  rw [target,ite_eq_left rfl,M.central,Complex.ofReal_re]
end Data
end Tang.Mirror
namespace Tang.Mirror
open Tang.GammaTest Tang.PairInterp
open scoped ComplexConjugate
variable {n:ℕ} {p:ℂ[X]} {F g:ℂ → ℂ} {z:ℂ} {r:ℝ}
noncomputable def excess (r:ℝ):=1/r^2-1
lemma excess_nn (p:0 < r) (h:r ≤ 1):0 ≤ excess r:=by
  rw [excess,sub_nonneg,one_le_div (by positivity)]
  exact pow_le_one₀ p.le h
lemma norm_shift {a:ℂ} (hp:0 < r) (hr:r ≤ 1)
    (l:r ≤ ‖a‖) (h:‖a‖*r ≤ 1):‖a⁻¹-conj a‖ ≤ excess r:=by
  have ap:=hp.trans_le l
  have m:=excess_nn hp hr
  have e:‖a⁻¹-conj a‖*‖a‖ = |1-‖a‖^2|:=by
    rw [← norm_mul,sub_mul,inv_mul_cancel₀ (norm_pos_iff.mp ap),mul_comm (conj a),
      Complex.mul_conj,← Complex.sq_norm,← Complex.ofReal_one,← Complex.ofReal_sub,
      Complex.norm_real,Real.norm_eq_abs]
  apply le_of_mul_le_mul_right _ ap
  rw [e,abs_le]
  constructor
  · rcases le_total ‖a‖ 1 with q|q
    · exact (neg_nonpos.mpr (mul_nonneg m ap.le)).trans (sub_nonneg.mpr (pow_le_one₀ ap.le q))
    have he:‖a‖^2 ≤ 1/r^2:=by
      rw [le_div_iff₀ (by positivity),← mul_pow]
      exact pow_le_one₀ (by positivity) h
    have lo:=le_mul_of_one_le_right m q
    unfold excess at *
    linarith
  have v:1-r^2 = excess r*r^2:=by
    rw [excess,sub_mul,div_mul_cancel₀ _ (by positivity:r^2 ≠ 0),one_mul]
  exact (sub_le_sub_left (pow_le_pow_left₀ hp.le l 2) _).trans
    (v.trans_le (mul_le_mul_of_nonneg_left (by nlinarith:r^2 ≤ ‖a‖) m))
namespace Data
variable (M:Data n p F g)
noncomputable def linear (z:ℂ) (i:Fin n):=1-z/M.A.a i
noncomputable def eps (z:ℂ) (i:Fin n):=((M.A.a i)⁻¹-conj (M.A.a i))*z / M.linear z i
noncomputable def reciprocals (z:ℂ) :=
  ∑ i ∈ Finset.univ.erase M.A.j,‖M.linear z i‖⁻¹
lemma normalized (z:ℂ):Q p F z = ∏ i,M.linear z i:=by
  have h:=M.raw_zero
  rw [M.raw_eq,M.A.form] at h
  simp only [zero_sub] at h
  rw [M.A.form]
  have e:(∏ i,(z-M.A.a i)) = (∏ i,-M.A.a i)*(∏ i,M.linear z i):=by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [linear,neg_mul,mul_sub,mul_one,mul_div_cancel₀ _ (M.root_ne i)]
    ring
  rw [e,← mul_assoc,h,one_mul]
lemma nonzero (nz:Q p F z ≠ 0) (i:Fin n):M.linear z i ≠ 0:=by
  rw [M.normalized z] at nz
  exact Finset.prod_ne_zero_iff.mp nz i (Finset.mem_univ _)
lemma nonspecial_prod (z:ℂ) :
    (1-z) * (∏ i ∈ Finset.univ.erase M.A.j,M.linear z i) = Q p F z:=by
  rw [M.normalized z,← Finset.mul_prod_erase _ _ (Finset.mem_univ M.A.j)]
  congr 1
  rw [linear,M.A.root,div_one]
lemma dual_product (nz:Q p F z ≠ 0) :
    M.dual.eval z = Q p F z * ∏ i ∈ Finset.univ.erase M.A.j,(1+M.eps z i):=by
  have h (i:Fin n):1-conj (M.A.a i)*z = M.linear z i*(1+M.eps z i):=by
    rw [eps,mul_add,mul_one,mul_div_cancel₀ _ (M.nonzero nz i),linear,div_eq_mul_inv]
    ring
  rw [M.dual_eq,M.normalized z]
  simp_rw [h]
  rw [Finset.prod_mul_distrib]
  have e:1+M.eps z M.A.j = 1:=by simp [eps,M.A.root]
  rw [← Finset.mul_prod_erase _ (fun i => 1+M.eps z i) (Finset.mem_univ M.A.j),e,one_mul]
lemma error_cap (hp:0 < r) (h:r ≤ ‖p.eval 0‖) (z:ℂ) (i:Fin n) :
    ‖M.eps z i‖ ≤ excess r * ‖z‖ * ‖M.linear z i‖⁻¹:=by
  have u:=((mul_le_mul_of_nonneg_left h (norm_nonneg (M.A.a i))).trans (M.root_hi i))
  have b:=norm_shift hp (h.trans M.S.toInverse.pUpper) (h.trans (M.A.bound i)) u
  rw [eps,norm_div,norm_mul,div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right b (norm_nonneg _)) (by positivity)
lemma projection (nz:Q p F z ≠ 0) (hp:0 < r) (h:r ≤ ‖p.eval 0‖) :
    ‖M.average.eval z-Q p F z‖ ≤
      M.size*‖Q p F z‖/(1+M.size) *
        (Real.exp (excess r*‖z‖*M.reciprocals z)-1):=by
  let s:=Finset.univ.erase M.A.j
  have k:‖(∏ i ∈ s,(1+M.eps z i))-1‖ ≤ Real.exp (excess r*‖z‖*M.reciprocals z)-1:=by
    apply (s.norm_prod_one_add_sub_one_le (M.eps z)).trans
    apply sub_le_sub_right
    apply Real.exp_le_exp.mpr
    rw [reciprocals,Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => M.error_cap hp h z i
  have e:M.average.eval z-Q p F z =
      (M.size*Q p F z/(1+M.size))*((∏ i ∈ s,(1+M.eps z i))-1):=by
    have ne:=M.total_ne
    rw [M.average_eq,M.dual_product nz]
    unfold s
    field_simp
    ring
  have pos:=M.size_pos
  rw [e,norm_mul,norm_div,norm_mul,← Complex.ofReal_one,← Complex.ofReal_add,
    Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_pos pos,abs_of_pos (by positivity:0 < 1+M.size)]
  exact mul_le_mul_of_nonneg_left k (by positivity)
end Data
end Tang.Mirror
namespace Tang.Mirror
open Tang.GammaTest Tang.PairInterp
open scoped ComplexConjugate
variable {n:ℕ} {p:ℂ[X]} {F g:ℂ → ℂ} {z:ℂ} {r:ℝ}
lemma product_excess (s:Finset (Fin n)) (f:Fin n → ℝ)
    (h:∀ i ∈ s,1 ≤ f i):1 + ∑ i ∈ s,(f i-1) ≤ ∏ i ∈ s,f i:=by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have p:=h i (Finset.mem_insert_self _ _)
    have a:∀ j ∈ s,1 ≤ f j:=fun j hj => h _ (Finset.mem_insert_of_mem hj)
    have b:=Finset.one_le_prod₀ a
    rw [Finset.sum_insert hi,Finset.prod_insert hi]
    linarith [ih a,mul_nonneg (sub_nonneg.mpr p) (sub_nonneg.mpr b)]
lemma sum_reciprocal (s:Finset (Fin n)) (f:Fin n → ℝ) (a:s.Nonempty)
    (p:0 < r) (l:∀ i ∈ s,0 < f i) (h:∀ i ∈ s,f i ≤ r) :
    ∑ i ∈ s,(f i)⁻¹ ≤ ((s.card:ℝ)-1)/r + r^(s.card-1)/(∏ i ∈ s,f i):=by
  have e:=product_excess s (fun i => r*(f i)⁻¹) (by
    intro i hi
    rw [← div_eq_mul_inv,one_le_div (l _ hi)]
    exact h _ hi)
  rw [Finset.sum_sub_distrib,← Finset.mul_sum,Finset.sum_const,nsmul_eq_mul,mul_one,
    Finset.prod_mul_distrib,Finset.prod_const,Finset.prod_inv_distrib,← div_eq_mul_inv] at e
  apply le_of_mul_le_mul_left _ p
  have sn:=Finset.card_pos.mpr a
  rw [mul_add,mul_div_cancel₀ _ p.ne',← mul_div_assoc,← pow_succ',Nat.sub_add_cancel sn]
  linarith
namespace Data
variable (M:Data n p F g)
lemma card:(Finset.univ.erase M.A.j).card = n-1:=by
  rw [Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ,Fintype.card_fin]
lemma real_card:((Finset.univ.erase M.A.j).card:ℝ) = n-1:=by
  rw [M.card,Nat.cast_sub (by have:=M.S.high;omega),Nat.cast_one]
lemma plenty:(Finset.univ.erase M.A.j).Nonempty :=
  Finset.card_pos.mp (by rw [M.card];have:=M.S.high;omega)
lemma nonspecial_norm (z:ℂ) :
    ‖1-z‖ * (∏ i ∈ Finset.univ.erase M.A.j,‖M.linear z i‖) = ‖Q p F z‖:=by
  rw [← norm_prod,← norm_mul,M.nonspecial_prod]
lemma term_bound (hp:0 < r) (h:r ≤ ‖p.eval 0‖) (z:ℂ) (i:Fin n) :
    1-‖z‖/r ≤ ‖M.linear z i‖ ∧ ‖M.linear z i‖ ≤ 1+‖z‖/r:=by
  have m:‖z/M.A.a i‖ ≤ ‖z‖/r:=by
    rw [norm_div]
    exact div_le_div_of_nonneg_left (norm_nonneg _) hp (h.trans (M.A.bound i))
  have a:=norm_sub_norm_le (1:ℂ) (z/M.A.a i)
  have b:=norm_sub_le (1:ℂ) (z/M.A.a i)
  rw [norm_one] at a b
  rw [linear]
  exact ⟨by linarith,by linarith⟩
lemma node_sum (hp:0 < r) (h:r ≤ ‖p.eval 0‖) (hz:‖z‖ < r) :
    M.reciprocals z ≤ ((n:ℝ)-1)/(1-‖z‖/r):=by
  have b:0 < 1-‖z‖/r:=sub_pos.mpr ((div_lt_one hp).mpr hz)
  have k (i:Fin n):‖M.linear z i‖⁻¹ ≤ (1-‖z‖/r)⁻¹:=by
    rw [← one_div,← one_div]
    exact one_div_le_one_div_of_le b (M.term_bound hp h z i).1
  rw [reciprocals]
  refine (Finset.sum_le_sum (fun i _ => k i)).trans_eq ?_
  rw [Finset.sum_const,nsmul_eq_mul,M.real_card,← div_eq_mul_inv]
lemma arc_sum (hp:0 < r) (h:r ≤ ‖p.eval 0‖) (nz:Q p F z ≠ 0) :
    M.reciprocals z ≤ ((n:ℝ)-2)/(1+‖z‖/r) + (1+‖z‖/r)^(n-2)*‖1-z‖/‖Q p F z‖:=by
  have b:0 < 1+‖z‖/r:=by positivity
  have g:=sum_reciprocal _ (fun i => ‖M.linear z i‖) M.plenty b
    (fun i _ => norm_pos_iff.mpr (M.nonzero nz i)) (fun i _ => (M.term_bound hp h z i).2)
  rw [M.real_card,show (n:ℝ)-1-1 = n-2 by ring,M.card,Nat.sub_sub] at g
  have a:=left_ne_zero_of_mul ((M.nonspecial_norm z).trans_ne (norm_ne_zero_iff.mpr nz))
  refine g.trans_eq ?_
  rw [← M.nonspecial_norm,mul_comm ‖1-z‖,mul_div_mul_right _ _ a]
end Data
end Tang.Mirror
end
end
end
