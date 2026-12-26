module

public import Mathlib

-- SPDX-License-Identifier: Apache-2.0
-- Modified from Formal Conjectures, copyright 2025, 2026 The Formal Conjectures Authors.
-- Extracted the definitions and fixed-degree statement, omitting unrelated claims and attributes.
-- See NOTICE for sources.

@[expose] public section

open Polynomial MeasureTheory ENNReal

namespace Erdos1041

/--
The length of a subset $s$ of $\mathbb{C}$ is defined to be its 1-dimensional
Hausdorff measure $\mathcal{H}^1(s)$.
-/
noncomputable def length (s : Set ℂ) : ℝ≥0∞ := μH[1] s

end Erdos1041

namespace Erdos1044

/--
The polynomials under consideration: those of the form $f(z)=\prod_{i=1}^n(z-z_i)$, for some
$n\geq 1$, where $\lvert z_i\rvert\leq 1$ for all $i$.
-/
def IsAdmissible (f : ℂ[X]) : Prop :=
  ∃ n : ℕ, 0 < n ∧ ∃ z : Fin n → ℂ, (∀ i, ‖z i‖ ≤ 1) ∧ f = ∏ i, (X - C (z i))

/--
$\Lambda(f)$, the supremum of the lengths of the boundaries of the connected components of
$\{ z: \lvert f(z)\rvert<1\}$, where the length of a subset of $\mathbb{C}$ is its
$1$-dimensional Hausdorff measure.
-/
noncomputable def maxBoundaryLength (f : ℂ[X]) : ℝ≥0∞ :=
  ⨆ z ∈ {w : ℂ | ‖f.eval w‖ < 1},
    Erdos1041.length (frontier (connectedComponentIn {w : ℂ | ‖f.eval w‖ < 1} z))

end Erdos1044

/- # Tang's fixed-degree lemniscate theorem

The argument uses the inverse branch on a short central component,
the positive Hardy defect, and separate interpolation bounds in the
finite and large degree ranges. All arithmetic tables are checked
using the kernel. Solution.lean states the result under its Formal Conjectures name.
-/

section
section
open Set MeasureTheory MeasureTheory.Measure Polynomial ENNReal Metric Filter Topology Erdos1044
open scoped Real
section
namespace Tang
noncomputable def sample (b c:ℝ) (f:ℝ → ℝ) :=
  (∫ x in (0:ℝ)..b,f x) + c*f 0
structure Weight (b c M:ℝ) (w:ℝ → ℝ):Prop where
  low:0 < b
  high:b < 1
  nn:0 ≤ c
  wc:ContinuousOn w (Icc 0 b)
  wp:∀ x ∈ Icc 0 b,0 < w x
  schur:∀ x ∈ Icc 0 b,sample b c (fun y => w y/(1-x*y)) ≤ M*w x
variable {b c M:ℝ} {w:ℝ → ℝ}
lemma sample_mono (hb:0 ≤ b) (hc:0 ≤ c) {f g:ℝ → ℝ}
    (cf:ContinuousOn f (Icc 0 b)) (cg:ContinuousOn g (Icc 0 b))
    (le:∀ x ∈ Icc 0 b,f x ≤ g x) :
    sample b c f ≤ sample b c g:=by
  apply add_le_add
  · exact intervalIntegral.integral_mono_on hb
      (cf.intervalIntegrable_of_Icc hb) (cg.intervalIntegrable_of_Icc hb) le
  exact mul_le_mul_of_nonneg_left (le _ (left_mem_Icc.mpr hb)) hc
lemma sample_sum (hb:0 ≤ b) (c:ℝ) {N:ℕ} {f:ℕ → ℝ → ℝ}
    (h:∀ j,ContinuousOn (f j) (Icc 0 b)) :
    sample b c (fun x => ∑ j ∈ Finset.range N,f j x) =
      ∑ j ∈ Finset.range N,sample b c (f j):=by
  simp only [sample,intervalIntegral.integral_finsetSum
    (f:=f) (fun j _ => (h j).intervalIntegrable_of_Icc hb),
    Finset.mul_sum,Finset.sum_add_distrib]
lemma sample_mul (b c a:ℝ) (f:ℝ → ℝ) :
    sample b c (fun x => a * f x) = a * sample b c f:=by
  unfold sample
  rw [intervalIntegral.integral_const_mul]
  ring
lemma geomCap {x:ℝ} (h:0 ≤ x) (u:x < 1) (N:ℕ) :
    ∑ j ∈ Finset.range N,x^j ≤ 1/(1-x):=by
  apply (le_div_iff₀ (sub_pos.mpr u)).mpr
  have e:=geom_sum_mul x N
  nlinarith [pow_nonneg h N]
noncomputable def moment (b c:ℝ) (w:ℝ → ℝ) (j:ℕ) :=
  sample b c (fun t => t^j*w t)
lemma Weight.pos (h:Weight b c M w) (j:ℕ):0 < moment b c w j:=by
  apply add_pos_of_pos_of_nonneg
  · apply intervalIntegral.integral_pos h.low
    · exact (continuousOn_id.pow j).mul h.wc
    · intro x hx
      exact mul_nonneg (pow_nonneg hx.1.le _) (h.wp x (Ioc_subset_Icc_self hx)).le
    exact ⟨b,right_mem_Icc.mpr h.low.le,mul_pos (pow_pos h.low _)
      (h.wp b (right_mem_Icc.mpr h.low.le))⟩
  exact mul_nonneg h.nn (mul_nonneg (pow_nonneg le_rfl _) (h.wp 0 (left_mem_Icc.mpr h.low.le)).le)
lemma Weight.momentSum (h:Weight b c M w) (N:ℕ) {x:ℝ} (hx:x ∈ Icc 0 b) :
    ∑ j ∈ Finset.range N,x^j*moment b c w j ≤ M*w x:=by
  have lt (y:ℝ) (hy:y ∈ Icc 0 b):x*y < 1 :=
    (mul_le_of_le_one_right hx.1 (hy.2.trans h.high.le)).trans_lt (hx.2.trans_lt h.high)
  let F (j:ℕ) (t:ℝ):=x^j*(t^j*w t)
  have fc (j:ℕ):ContinuousOn (F j) (Icc 0 b) :=
    continuousOn_const.mul ((continuousOn_id.pow j).mul h.wc)
  have eq:∀ j,x^j*moment b c w j = sample b c (F j) :=
    fun j => (sample_mul b c (x^j) (fun t => t^j*w t)).symm
  simp_rw [eq]
  rw [← sample_sum h.low.le c fc]
  refine (sample_mono h.low.le h.nn (continuousOn_finsetSum _ (fun j _ => fc j))
    (h.wc.div (continuousOn_const.sub (continuousOn_const.mul continuousOn_id))
      (fun y hy => (sub_pos.mpr (lt y hy)).ne')) ?_).trans (h.schur x hx)
  intro y hy
  have q:=mul_le_mul_of_nonneg_right
    (geomCap (mul_nonneg hx.1 hy.1) (lt y hy) N) (h.wp y hy).le
  simp only [F,← mul_assoc,← mul_pow,← Finset.sum_mul]
  exact q.trans (by change 1/(1-x*y)*w y ≤ w y/(1-x*y); apply le_of_eq; ring)
end Tang
end
section
namespace Tang
namespace Pulse
noncomputable def bell (t:ℝ):=(Real.cosh t)⁻¹
lemma bpos (t:ℝ):0 < bell t:=inv_pos.mpr (Real.cosh_pos _)
lemma bc:Continuous bell:=Real.continuous_cosh.inv₀ fun x => (Real.cosh_pos x).ne'
lemma bellE (t:ℝ):bell t = 2*Real.exp (-t)/(1+(Real.exp (-t))^2):=by
  unfold bell
  rw [Real.cosh_eq,inv_eq_iff_eq_inv]
  have:=Real.exp_pos (-t)
  field_simp
  rw [Real.exp_neg]
  have:=Real.exp_pos t
  field_simp
lemma bu (t:ℝ):bell t ≤ 2*Real.exp (-t):=by
  rw [bellE]
  apply div_le_self (by positivity)
  exact le_add_of_nonneg_right (sq_nonneg _)
lemma bl (t:ℝ):2*(Real.exp (-t)-Real.exp (-3*t)) ≤ bell t:=by
  have E:Real.exp (-3*t) = Real.exp (-t)^3:=by
    rw [← Real.exp_natCast_mul]
    congr 1
    norm_num
  rw [bellE,E,le_div_iff₀ (by positivity)]
  nlinarith [show 0 < Real.exp (-t)^5 by positivity]
lemma cosUp {t:ℝ} (ht:0 ≤ t) :
    Real.cos t ≤ 1-t^2/2+t^4/24:=by
  let f (x:ℝ):=1-x^2/2+x^4/24-Real.cos x
  have hf (x:ℝ):HasDerivAt f (Real.sin x-x+x^3/6) x:=by
    convert! (((((hasDerivAt_id' x).pow 2).div_const 2).const_sub 1).add
      (((hasDerivAt_id' x).pow 4).div_const 24)).sub (Real.hasDerivAt_cos x) using 1
    norm_num
    ring
  have m:MonotoneOn f (Ici 0):=by
    refine monotoneOn_of_deriv_nonneg (convex_Ici _)
      (fun x _ => (hf x).continuousAt.continuousWithinAt)
      (fun x _ => (hf x).differentiableAt.differentiableWithinAt) ?_
    intro x hx
    rw [(hf x).deriv]
    linarith [Real.sin_ge_sub_cube (show 0 ≤ x from interior_subset hx)]
  have z:f 0 = 0:=by simp [f]
  exact sub_nonneg.mp (z.ge.trans (m self_mem_Ici ht ht))
lemma six (k:ℝ) (hk:0 ≤ k) (ku:k ≤ 0.41) :
    1.5*k ≤ Real.sin (k*1.65):=by
  apply le_trans _ (Real.sin_ge_sub_cube (by positivity:0 ≤ k*1.65))
  nlinarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hk ku 2) hk]
lemma pulseLower (a t k:ℝ) (ha:0 ≤ a) (ht:0 ≤ t) (hk:0 ≤ k) (ku:k ≤ 0.41) :
    2*k*Real.exp (-a)*((1.5-t)*Real.exp (-t)-1.5*Real.exp (-3*t)) ≤
      bell (a+t)*Real.sin (k*(1.65-t)):=by
  have s:1.5*k-k*t ≤ Real.sin (k*(1.65-t)):=by
    have E:=(le_abs_self _).trans (Real.abs_sin_sub_sin_le (k*1.65) (k*(1.65-t)))
    rw [show k*1.65-k*(1.65-t)=k*t by ring,abs_of_nonneg (mul_nonneg hk ht)] at E
    linarith [six k hk ku]
  have upper:bell (a+t) ≤ 2*Real.exp (-a)*Real.exp (-t):=by
    rw [mul_assoc,← Real.exp_add,← neg_add]
    exact bu _
  have lower:2*Real.exp (-a)*(Real.exp (-t)-Real.exp (-3*t)) ≤ bell (a+t):=by
    apply le_trans _ (bl _)
    rw [mul_assoc,mul_sub (Real.exp _),← Real.exp_add,← Real.exp_add,← neg_add]
    have h:Real.exp (-3*(a+t)) ≤ Real.exp (-a+-3*t):=Real.exp_le_exp.mpr (by linarith)
    linarith
  apply le_trans _ (mul_le_mul_of_nonneg_left s (bpos _).le)
  nlinarith only [mul_le_mul_of_nonneg_left lower (by positivity:0 ≤ 1.5*k),
    mul_le_mul_of_nonneg_left upper (mul_nonneg hk ht)]
end Pulse
end Tang
end
section
namespace Tang
namespace Pulse
lemma endNonneg {a b k:ℝ} (ha:0 ≤ a) (hb:0 ≤ b) (hk:0 ≤ k) (ku:k ≤ 0.41) :
    0 ≤ ∫ t in (0:ℝ)..b,bell (a+t) * Real.sin (k*(1.65-t)):=by
  let v (t:ℝ):=(1.5-t)*Real.exp (-t) - 1.5*Real.exp (-3*t)
  let H (t:ℝ):=(t-0.5)*Real.exp (-t) + 0.5*Real.exp (-3*t)
  have d (t:ℝ):HasDerivAt H (v t) t:=by
    let e:=hasDerivAt_id' t
    convert! (((e.sub_const 0.5).mul e.neg.exp).add
      ((e.const_mul (-3)).exp.const_mul 0.5)) using 1
    unfold v
    simp only [Pi.neg_apply]
    ring
  have c:Continuous v:=by unfold v; fun_prop
  have s:=intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a:=(0:ℝ)) (fun t _ => d t) (c.intervalIntegrable 0 b)
  have l:0 ≤ H b - H 0:=by
    have u:=mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-2*b)) (Real.exp_pos (-b)).le
    rw [← Real.exp_add,show -2*b + -b = -3*b by ring] at u
    simp only [H,neg_zero,Real.exp_zero,mul_zero]
    nlinarith
  let A:=2*k*Real.exp (-a)
  have lc:Continuous (fun t => A*v t):=continuous_const.mul c
  have rc:Continuous (fun t => bell (a+t) * Real.sin (k*(1.65-t))) :=
    (bc.comp (continuous_const.add continuous_id)).mul (by fun_prop)
  apply le_trans _ (intervalIntegral.integral_mono_on hb
    (lc.intervalIntegrable 0 b) (rc.intervalIntegrable 0 b)
      (fun t ht => pulseLower a t k ha ht.1 hk ku))
  rw [intervalIntegral.integral_const_mul,s]
  exact mul_nonneg (by unfold A; positivity) l
lemma bellMax (b:ℝ):(∫ t in (0:ℝ)..b,bell t) ≤ π/2:=by
  let H (t:ℝ):=-2*Real.arctan (Real.exp (-t))
  have d (t:ℝ):HasDerivAt H (bell t) t:=by
    convert! (hasDerivAt_id' t).neg.exp.arctan.const_mul (-2) using 1
    rw [bellE]
    simp only [Pi.neg_apply]
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => d t)
    (bc.intervalIntegrable 0 b)]
  simp only [H,neg_zero,Real.exp_zero,Real.arctan_one]
  linarith [Real.arctan_pos.mpr (Real.exp_pos (-b))]
noncomputable def loss (k t:ℝ):=bell t * (1 - Real.cos (k*t))
noncomputable def stand (k t:ℝ) :=
  k^2*t^2*(Real.exp (-t)-Real.exp (-3*t)) - k^4/12*t^4*Real.exp (-t)
noncomputable def W (k t:ℝ) :=
  k^2*((t^2/3+2*t/9+2/27)*Real.exp (-3*t)-(t^2+2*t+2)*Real.exp (-t)) +
    k^4/12*(t^4+4*t^3+12*t^2+24*t+24)*Real.exp (-t)
lemma standLower {k t:ℝ} (hk:0 ≤ k) (ht:0 ≤ t):stand k t ≤ loss k t:=by
  have g:=mul_le_mul_of_nonneg_left (cosUp (mul_nonneg hk ht)) (bpos t).le
  have l:=mul_le_mul_of_nonneg_left (bl t) (by positivity:0 ≤ (k*t)^2)
  have u:=mul_le_mul_of_nonneg_left (bu t) (by positivity:0 ≤ (k*t)^4)
  unfold stand loss
  linarith only [g,l,u]
lemma Wdiff (k t:ℝ):HasDerivAt (W k) (stand k t) t:=by
  let d:=hasDerivAt_id' t
  let u:=((((d.pow 2).div_const 3).add ((d.const_mul 2).div_const 9)).add_const (2/27)).mul
    (d.const_mul (-3)).exp
  let v:=(((d.pow 2).add (d.const_mul 2)).add_const 2).mul d.neg.exp
  let r:=(((((d.pow 4).add ((d.pow 3).const_mul 4)).add ((d.pow 2).const_mul 12)).add
    (d.const_mul 24)).add_const 24).const_mul (k^4/12)
  convert! ((u.sub v).const_mul (k^2)).add (r.mul d.neg.exp) using 1
  unfold stand
  simp only [Pi.add_apply,Pi.pow_apply]
  norm_num
  ring
end Pulse
end Tang
end
section
namespace Tang
namespace Pulse
noncomputable def score (k:ℝ):=π - 3.79*k^2 + 4*k^4
lemma lossInt {k b:ℝ} (hk:0 ≤ k) (hb:8 ≤ b) :
    1.895*k^2-2*k^4 ≤ ∫ t in (0:ℝ)..b,loss k t:=by
  have cl:Continuous (loss k) :=
    bc.mul (continuous_const.sub (by fun_prop))
  have sc:Continuous (stand k):=by unfold stand; fun_prop
  apply le_trans _ (intervalIntegral.integral_mono_interval
    (μ:=volume) (a:=(0:ℝ)) (c:=(0:ℝ)) le_rfl (by norm_num:(0:ℝ) ≤ 8) hb
    (f:=loss k) (Eventually.of_forall fun t =>
      mul_nonneg (bpos t).le (sub_nonneg.mpr (Real.cos_le_one _))) (cl.intervalIntegrable 0 b))
  apply le_trans _ (intervalIntegral.integral_mono_on (by norm_num:(0:ℝ) ≤ 8)
    (sc.intervalIntegrable 0 8) (cl.intervalIntegrable 0 8) (fun t ht => standLower hk ht.1))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => Wdiff k t)
    (sc.intervalIntegrable 0 8)]
  have ee:Real.exp (-8) ≤ 0.00034:=by
    rw [Real.exp_neg,inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
    have e:=pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le 8
    rw [← Real.exp_natCast_mul] at e
    norm_num at e ⊢
    linarith
  unfold W
  simp only [neg_zero,Real.exp_zero,mul_zero]
  have one:0 ≤ k^2*Real.exp (-3*8):=by positivity
  have two:0 ≤ k^4*Real.exp (-8):=by positivity
  have three:=mul_le_mul_of_nonneg_left ee (sq_nonneg k)
  norm_num at one two three ⊢
  linarith only [one,two,three,sq_nonneg k]
lemma cosInt {k b:ℝ} (hk:0 ≤ k) (hb:8 ≤ b) :
    (∫ t in (0:ℝ)..b,bell t * Real.cos (k*t)) ≤ score k / 2:=by
  have a:=lossInt hk hb
  have ct:Continuous (fun t => bell t*Real.cos (k*t)) :=
    bc.mul (by fun_prop)
  have E:loss k = fun t => bell t-bell t*Real.cos (k*t):=by
    funext t
    rw [loss,mul_sub,mul_one]
  rw [E,intervalIntegral.integral_sub (bc.intervalIntegrable 0 b)
    (ct.intervalIntegrable 0 b)] at a
  unfold score
  linarith [bellMax b]
noncomputable def pulse (k q t:ℝ):=bell t*Real.cos (q+k*t)
lemma pc (k q:ℝ):Continuous (pulse k q):=bc.mul (by fun_prop)
lemma pairInt {k b q:ℝ} (hk:0 ≤ k) (hb:8 ≤ b) (cq:0 ≤ Real.cos q) :
    (∫ t in (0:ℝ)..b,pulse k q t) + (∫ t in (0:ℝ)..b,pulse k q (-t)) ≤
      score k * Real.cos q:=by
  have hn:Continuous (fun t => pulse k q (-t)):=(pc k q).comp continuous_neg
  rw [← intervalIntegral.integral_add ((pc k q).intervalIntegrable 0 b)
    (hn.intervalIntegrable 0 b)]
  have E:(fun t => pulse k q t+pulse k q (-t)) =
      fun t => 2*Real.cos q*(bell t * Real.cos (k*t)):=by
    funext t
    rw [pulse,pulse,mul_neg,Real.cos_add,Real.cos_add]
    simp only [Real.cos_neg,Real.sin_neg,bell,Real.cosh_neg]
    ring
  rw [E,intervalIntegral.integral_const_mul]
  linarith only [mul_le_mul_of_nonneg_left (cosInt hk hb) cq]
end Pulse
end Tang
end
section
namespace Tang
namespace Pulse
variable {k R u:ℝ}
lemma pad {a q b:ℝ} (ha:0 ≤ a) (hb:a ≤ b) (hk:0 ≤ k)
    (ku:k ≤ 0.41) (align:q+k*a = π/2-k*1.65) :
    (∫ t in (0:ℝ)..a,pulse k q t) ≤ ∫ t in (0:ℝ)..b,pulse k q t:=by
  have l:0 ≤ ∫ t in a..b,pulse k q t:=by
    have e:(fun t => pulse k q (a+t)) = fun t =>
        bell (a+t)*Real.sin (k*(1.65-t)):=by
      funext t
      rw [pulse,show q+k*(a+t) = π/2-k*(1.65-t) by linarith,Real.cos_pi_div_two_sub]
    have v:=endNonneg ha (sub_nonneg.mpr hb) hk ku
    rw [← e,intervalIntegral.integral_comp_add_left,add_zero,add_sub_cancel] at v
    exact v
  have E:=intervalIntegral.integral_add_adjacent_intervals (μ:=volume)
    ((pc k q).intervalIntegrable 0 a) ((pc k q).intervalIntegrable a b)
  exact (le_add_of_nonneg_right l).trans_eq E
lemma phase (h:0 < k) (e:k*(R+3.30) = π) (hu:u ∈ Icc 0 R) :
    0 < Real.cos (k*(u-R/2)):=by
  apply Real.cos_pos_of_mem_Ioo
  constructor
  · linarith [mul_nonneg h.le hu.1]
  linarith [mul_le_mul_of_nonneg_left hu.2 h.le]
lemma foldKernel (h:0 < k) (hk:k ≤ 0.41) (e:k*(R+3.30) = π) (hu:u ∈ Icc 0 R) :
    (∫ v in (0:ℝ)..R,bell (v-u) * Real.cos (k*(v-R/2))) ≤ score k * Real.cos (k*(u-R/2)):=by
  let q:=k*(u-R/2)
  let B:=R+8
  have l:=pad hu.1 (show u ≤ B by unfold B; linarith [hu.2])
    h.le hk (show -q+k*u = π/2-k*1.65 by unfold q; linarith)
  have r:=pad (sub_nonneg.mpr hu.2) (show R-u ≤ B by unfold B; linarith [hu.1])
    h.le hk (show q+k*(R-u) = π/2-k*1.65 by unfold q; linarith)
  have reflected:pulse k (-q) = fun t => pulse k q (-t):=by
    funext t
    rw [pulse,pulse,show -q+k*t = -(q+k*(-t)) by ring,Real.cos_neg]
    simp [bell]
  have near:(fun v => bell (v-u)*Real.cos (k*(v-R/2))) =
      fun v => pulse k q (v-u):=by
    funext v
    rw [pulse,show q+k*(v-u)=k*(v-R/2) by unfold q; ring]
  rw [near,intervalIntegral.integral_comp_sub_right,zero_sub]
  rw [← intervalIntegral.integral_add_adjacent_intervals
    ((pc k q).intervalIntegrable (-u) 0) ((pc k q).intervalIntegrable 0 (R-u)),add_comm]
  rw [reflected] at l
  have eq:=intervalIntegral.integral_comp_neg (pulse k q) (a:=(0:ℝ)) (b:=u)
  rw [neg_zero] at eq
  rw [eq] at l
  exact (add_le_add r l).trans (pairInt h.le
    (show 8 ≤ B by unfold B; linarith [hu.1,hu.2]) (phase h e hu).le)
end Pulse
end Tang
end
section
namespace Tang
namespace Pulse
noncomputable def win (k R x:ℝ) :=
  Real.cosh (Real.artanh x) * Real.cos (k*(Real.artanh x-R/2))
lemma tanhD (x:ℝ):HasDerivAt Real.tanh ((bell x)^2) x:=by
  have h:=(Real.hasDerivAt_sinh x).div (Real.hasDerivAt_cosh x) (Real.cosh_pos x).ne'
  have e:(Real.sinh / Real.cosh) = Real.tanh:=funext
    (fun t => (Real.tanh_eq_sinh_div_cosh t).symm)
  rw [e] at h
  simpa only [← sq,Real.cosh_sq_sub_sinh_sq,one_div,bell,inv_pow] using h
lemma tanhPos {R:ℝ} (h:0 < R):0 < Real.tanh R:=by
  rw [Real.tanh_eq]
  exact div_pos (sub_pos.mpr (Real.exp_lt_exp.mpr (by linarith))) (by positivity)
lemma transform (R u k:ℝ) :
    (∫ y in (0:ℝ)..Real.tanh R,win k R y/(1-Real.tanh u*y)) =
    Real.cosh u * ∫ v in (0:ℝ)..R,bell (v-u) * Real.cos (k*(v-R/2)):=by
  have eq:=intervalIntegral.integral_deriv_smul_comp_of_deriv_nonneg
    (a:=(0:ℝ)) (b:=R) (f:=Real.tanh) (f':=fun v => bell v ^ 2)
    (g:=fun y => win k R y/(1-Real.tanh u*y))
    (fun v _ => (tanhD v).continuousAt.continuousWithinAt)
    (fun v _ => tanhD v) (fun _ _ => sq_nonneg _)
  rw [Real.tanh_zero] at eq
  rw [← eq,← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro v _
  simp only [Function.comp_apply,smul_eq_mul,win,Real.artanh_tanh,bell]
  have h:1-Real.tanh u*Real.tanh v =
      Real.cosh (v-u)/(Real.cosh u*Real.cosh v):=by
    rw [Real.cosh_sub,Real.tanh_eq_sinh_div_cosh,Real.tanh_eq_sinh_div_cosh]
    have:=Real.cosh_pos u
    have:=Real.cosh_pos v
    field_simp
  rw [h]
  have:=Real.cosh_pos u
  have:=Real.cosh_pos v
  have:=Real.cosh_pos (v-u)
  field_simp
lemma inverseRange {R x:ℝ} (hx:x ∈ Icc 0 (Real.tanh R)) :
    Real.artanh x ∈ Icc 0 R:=by
  have q:Real.artanh x ≤ Real.artanh (Real.tanh R) :=
    Real.artanh_le_artanh (by linarith [hx.1]) (Real.tanh_lt_one _) hx.2
  rw [Real.artanh_tanh] at q
  exact ⟨Real.artanh_nonneg hx.1,q⟩
lemma weight {k R:ℝ} (h:0 < k) (hk:k ≤ 0.41) (hR:0 < R)
    (e:k*(R+3.30) = π) :
    Weight (Real.tanh R) 0 (score k) (win k R):=by
  have x1 (x:ℝ) (hx:x ∈ Icc 0 (Real.tanh R)):x < 1 :=
    hx.2.trans_lt (Real.tanh_lt_one _)
  refine ⟨tanhPos hR,Real.tanh_lt_one R,le_rfl,?_,?_,?_⟩
  · have c:ContinuousOn Real.artanh (Icc 0 (Real.tanh R)):=by
      unfold Real.artanh
      apply ContinuousOn.log
      · exact ((continuousOn_const.add continuousOn_id).div
          (continuousOn_const.sub continuousOn_id) (fun x hx => (sub_pos.mpr (x1 x hx)).ne')).sqrt
      intro x hx
      have:=hx.1
      exact (Real.sqrt_pos.mpr (div_pos (by linarith) (sub_pos.mpr (x1 x hx)))).ne'
    exact (Real.continuous_cosh.comp_continuousOn c).mul
      (Real.continuous_cos.comp_continuousOn
        (continuousOn_const.mul (c.sub continuousOn_const)))
  · exact fun x hx => mul_pos (Real.cosh_pos _) (phase h e (inverseRange hx))
  intro x hx
  have eq:=transform R (Real.artanh x) k
  rw [Real.tanh_artanh (show x ∈ Ioo (-1:ℝ) 1 from ⟨by linarith [hx.1],x1 x hx⟩)] at eq
  rw [sample,zero_mul,add_zero,eq,win]
  rw [mul_left_comm (score k)]
  exact mul_le_mul_of_nonneg_left (foldKernel h hk e (inverseRange hx)) (Real.cosh_pos _).le
end Pulse
end Tang
end
section
namespace Tang
namespace Pulse
noncomputable def width (N:ℝ):=2.76*Real.sqrt N - 3.30
noncomputable def freq (N:ℝ):=π/(2.76*Real.sqrt N)
lemma tail {t a η:ℝ} (ha:2 ≤ a) (ht:a ≤ t) (hη:0 ≤ η)
    (start:2*a^4 < η * Real.exp (2*(2.76*a-3.30))) :
    2*t^4 < η * Real.exp (2*(2.76*t-3.30)):=by
  have lo:0 < a:=by linarith
  have t0:0 < t:=by linarith
  have s:t ≤ a * Real.exp (t-a):=by
    apply le_trans _ (mul_le_mul_of_nonneg_left (Real.add_one_le_exp (t-a)) lo.le)
    nlinarith
  have v:=pow_le_pow_left₀ t0.le s 4
  rw [mul_pow,← Real.exp_natCast_mul] at v
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left v (by norm_num:(0:ℝ) ≤ 2))
  rw [← mul_assoc]
  apply lt_of_lt_of_le (mul_lt_mul_of_pos_right start (Real.exp_pos _))
  rw [mul_assoc,← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ hη
  apply Real.exp_le_exp.mpr
  norm_num
  linarith
lemma switch8 {N:ℝ} (hn:8 ≤ N) :
    2*N^2 < 0.016 * Real.exp (2*width N):=by
  have s:2.828 ≤ Real.sqrt N:=(Real.le_sqrt (by norm_num) (by linarith)).mpr (by linarith)
  have E:2.7182818283^9 ≤ Real.exp (2*(2.76*2.828-3.30)):=by
    apply (pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le 9).trans
    rw [← Real.exp_natCast_mul]
    exact Real.exp_le_exp.mpr (by norm_num)
  have t:=tail (by norm_num:(2:ℝ) ≤ 2.828) s (by norm_num:(0:ℝ) ≤ 0.016) (by linarith)
  rw [show (4:ℕ) = 2*2 from rfl,pow_mul,Real.sq_sqrt (by linarith:0 ≤ N)] at t
  exact t
lemma switch16 {N:ℝ} (hn:16 ≤ N) :
    2*N^2 < 0.00015 * Real.exp (2*width N):=by
  have s:4 ≤ Real.sqrt N:=(Real.le_sqrt (by norm_num) (by linarith)).mpr (by linarith)
  have E:2.7182818283^15 * 1.4 ≤ Real.exp (2*(2.76*4-3.30)):=by
    apply (mul_le_mul (pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le 15)
      (by linarith [Real.add_one_le_exp 0.4]:1.4 ≤ Real.exp 0.4)
      (by norm_num) (by positivity)).trans
    rw [← Real.exp_natCast_mul,← Real.exp_add]
    exact Real.exp_le_exp.mpr (by norm_num)
  have t:=tail (by norm_num:(2:ℝ) ≤ 4) s (by norm_num:(0:ℝ) ≤ 0.00015) (by linarith)
  rw [show (4:ℕ) = 2*2 from rfl,pow_mul,Real.sq_sqrt (by linarith:0 ≤ N)] at t
  exact t
lemma low {N:ℝ} (hn:8 ≤ N):0 < width N:=by
  have s:2 ≤ Real.sqrt N:=(Real.le_sqrt (by norm_num) (by linarith)).mpr (by linarith)
  unfold width
  linarith
lemma atanLower (r:ℝ):1 - 2/Real.exp (2*r) ≤ Real.tanh r:=by
  rw [Real.tanh_eq,Real.exp_neg,two_mul,Real.exp_add]
  have e:=Real.exp_pos r
  field_simp
  nlinarith
lemma powerLower {n:ℕ} (hn:8 ≤ (n:ℝ)) {η:ℝ}
    (slip:2*(n:ℝ)^2 < η * Real.exp (2*width n)) :
    1 - η/(n:ℝ) < Real.tanh (width n)^n:=by
  let r:=width n
  have n0:(0:ℝ) < n:=by linarith
  have p:=tanhPos (low hn)
  have t:=one_add_mul_le_pow (show -2 ≤ Real.tanh (width n) - 1 by linarith) n
  rw [add_sub_cancel] at t
  have le:=mul_le_mul_of_nonneg_left (atanLower (width n)) n0.le
  have e:(n:ℝ) * (2 / Real.exp (2*width n)) < η/(n:ℝ):=by
    field_simp
    linarith
  linarith
end Pulse
end Tang
end
end
section
/- # Parseval for analytic functions on circles
Adapted from Zhang's EHP.CircleParseval (arXiv:2611.12830),via the credited Lean 4.33.1 port. -/
noncomputable section
open scoped ComplexConjugate
namespace Tang
section
open Complex Metric Set MeasureTheory Filter
open scoped Real Topology BigOperators
namespace EHP
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/69f23a8d045c7f82970a4b55df4c9b165e0e4b76/proofs/Erdos114.erdos_114.R1.H2.R1.H1.R2.H1.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H3.lean#L2243-L2370 (via LTS Wiki)
def circleFourierCoeff (f:ℂ → ℂ) (r:ℝ) (k:ℤ):ℂ :=
  AddCircle.fourierCoeffOn (mul_pos (by norm_num:(0:ℝ) < 2) Real.pi_pos)
    (fun θ => f (circleMap 0 r θ)) k
theorem circle_parseval (f:ℂ → ℂ) (r:ℝ)
    (hf:ContinuousOn f (sphere (0:ℂ) |r|)) :
    HasSum (fun k:ℤ => ‖circleFourierCoeff f r k‖ ^ 2)
      (Real.circleAverage (fun z => ‖f z‖ ^ 2) 0 r):=by
  have hc:Continuous (fun θ => f (circleMap 0 r θ)) :=
    hf.comp_continuous (continuous_circleMap 0 r) (circleMap_mem_sphere' 0 r)
  obtain ⟨B,hB⟩:=(isCompact_Icc (a:=(0:ℝ)) (b:=2 * Real.pi)).exists_bound_of_continuousOn
    hc.continuousOn
  have hlp:MemLp (fun θ => f (circleMap 0 r θ)) 2
      (volume.restrict (Ioc 0 (2 * Real.pi))):=by
    apply MemLp.of_bound hc.aestronglyMeasurable B
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with θ hθ
    exact hB θ ⟨hθ.1.le,hθ.2⟩
  simpa only [circleFourierCoeff,Real.circleAverage,sub_zero]
    using AddCircle.hasSum_sq_fourierCoeffOn (mul_pos (by norm_num:(0:ℝ) < 2) Real.pi_pos) hlp
theorem fourier_two_pi_one (θ:ℝ) :
    AddCircle.fourier 1 (θ:AddCircle (2 * Real.pi)) = Complex.exp (θ * I):=by
  rw [AddCircle.fourier_coe_apply]
  congr 1
  push_cast
  field_simp
theorem fourier_two_pi_nat (k:ℕ) (θ:ℝ) :
    AddCircle.fourier (k:ℤ) (θ:AddCircle (2 * Real.pi)) = Complex.exp (θ * I) ^ k:=by
  induction k with
  | zero => simp
  | succ k hk =>
      rw [Nat.cast_add,Nat.cast_one,AddCircle.fourier_add,hk,fourier_two_pi_one,pow_succ]
theorem circleFourierCoeff_nonneg_formula (f:ℂ → ℂ) (r:ℝ) (hr:r ≠ 0) (k:ℕ) :
    circleFourierCoeff f r k = (r:ℂ) ^ k *
      Real.circleAverage (fun z => f z / z ^ k) 0 r:=by
  have hphase (θ:ℝ) :
      AddCircle.fourier (-(k:ℤ)) (θ:AddCircle (2 * Real.pi)) =
        (r:ℂ) ^ k / (circleMap 0 r θ) ^ k:=by
    rw [AddCircle.fourier_neg,fourier_two_pi_nat,map_pow,← Complex.exp_conj]
    simp only [map_mul,conj_ofReal,conj_I,circleMap,zero_add]
    rw [mul_pow,mul_neg,Complex.exp_neg,inv_pow]
    field_simp [hr]
  calc
    circleFourierCoeff f r k =
        Real.circleAverage (fun z => ((r:ℂ) ^ k / z ^ k) * f z) 0 r:=by
      rw [circleFourierCoeff,AddCircle.fourierCoeffOn_eq_integral,Real.circleAverage]
      simp only [sub_zero,one_div,smul_eq_mul]
      congr 1
      apply intervalIntegral.integral_congr
      intro θ _
      simpa only [AddCircle.fourier_coe_apply,sub_zero] using!
        congrArg (fun u:ℂ => u * f (circleMap 0 r θ)) (hphase θ)
    _ = (r:ℂ) ^ k * Real.circleAverage (fun z => f z / z ^ k) 0 r:=by
      rw [← smul_eq_mul,← Real.circleAverage_fun_smul]
      apply Real.circleAverage_congr_sphere
      intro z _
      simp only [smul_eq_mul]
      ring
theorem circle_cauchy_coefficient (f:ℂ → ℂ) (r:ℝ) (hr:0 < r)
    (hf:AnalyticOnNhd ℂ f (closedBall (0:ℂ) r)) (k:ℕ) :
    Real.circleAverage (fun z => f z / z ^ k) 0 r =
      iteratedDeriv k f 0 / (k.factorial:ℂ):=by
  rw [Real.circleAverage_eq_circleIntegral hr.ne']
  have he:(∮ z in C(0,r),(z - 0)⁻¹ • (f z / z ^ k)) =
      ∮ z in C(0,r),(1 / (z - 0) ^ (k + 1)) • f z:=by
    apply circleIntegral.integral_congr hr.le
    intro z hz
    have hz0:z ≠ 0:=ne_of_mem_sphere hz hr.ne'
    simp only [sub_zero,smul_eq_mul,pow_succ]
    field_simp
  rw [he,hf.differentiableOn.circleIntegral_one_div_sub_center_pow_smul hr k]
  simp only [smul_eq_mul]
  field_simp
theorem circleFourierCoeff_eq_taylor (f:ℂ → ℂ) (r:ℝ) (hr:0 < r)
    (hf:AnalyticOnNhd ℂ f (closedBall (0:ℂ) r)) (k:ℕ) :
    circleFourierCoeff f r k = (r:ℂ) ^ k * (iteratedDeriv k f 0 / (k.factorial:ℂ)):=by
  rw [circleFourierCoeff_nonneg_formula f r hr.ne',circle_cauchy_coefficient f r hr hf]
theorem circleFourierCoeff_negative_formula (f:ℂ → ℂ) (r:ℝ) (hr:r ≠ 0) (k:ℕ) :
    circleFourierCoeff f r (-(k:ℤ)) = ((r:ℂ) ^ k)⁻¹ *
      Real.circleAverage (fun z => z ^ k * f z) 0 r:=by
  have hphase (θ:ℝ) :
      AddCircle.fourier (k:ℤ) (θ:AddCircle (2 * Real.pi)) =
        ((r:ℂ) ^ k)⁻¹ * (circleMap 0 r θ) ^ k:=by
    rw [fourier_two_pi_nat]
    simp only [circleMap,zero_add,mul_pow]
    field_simp [hr]
  calc
    circleFourierCoeff f r (-(k:ℤ)) =
        Real.circleAverage (fun z => (((r:ℂ) ^ k)⁻¹ * z ^ k) * f z) 0 r:=by
      rw [circleFourierCoeff,AddCircle.fourierCoeffOn_eq_integral,Real.circleAverage]
      simp only [sub_zero,one_div,smul_eq_mul,neg_neg]
      congr 1
      apply intervalIntegral.integral_congr
      intro θ _
      simpa only [AddCircle.fourier_coe_apply,sub_zero] using!
        congrArg (fun u:ℂ => u * f (circleMap 0 r θ)) (hphase θ)
    _ = ((r:ℂ) ^ k)⁻¹ * Real.circleAverage (fun z => z ^ k * f z) 0 r:=by
      rw [← smul_eq_mul,← Real.circleAverage_fun_smul]
      apply Real.circleAverage_congr_sphere
      intro z _
      simp only [smul_eq_mul]
      ring
theorem circleFourierCoeff_negative_eq_zero (f:ℂ → ℂ) (r:ℝ) (hr:0 < r)
    (hf:AnalyticOnNhd ℂ f (closedBall (0:ℂ) r)) (k:ℕ) (hk:0 < k) :
    circleFourierCoeff f r (-(k:ℤ)) = 0:=by
  rw [circleFourierCoeff_negative_formula f r hr.ne']
  have hpoly:AnalyticOnNhd ℂ (fun z => z ^ k * f z) (closedBall (0:ℂ) r) :=
    (analyticOnNhd_id.pow k).mul hf
  have H:Real.circleAverage (fun z => z ^ k * f z) 0 r = 0:=by
    have H:=circleAverage_of_differentiable_on_off_countable
      (f:=fun z => z ^ k * f z) (c:=(0:ℂ)) (R:=r)
      (s:=(∅:Set ℂ)) countable_empty
      (by simpa only [abs_of_pos hr] using hpoly.continuousOn)
      (by intro z hz; exact (hpoly z (ball_subset_closedBall (by simpa only [abs_of_pos hr] using hz.1))).differentiableAt)
    simpa only [zero_pow hk.ne',zero_mul] using H
  rw [H,mul_zero]
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/69f23a8d045c7f82970a4b55df4c9b165e0e4b76/proofs/Erdos114.erdos_114.R1.H2.R1.H1.R2.H1.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H3.lean#L2372-L2390 (via LTS Wiki)
theorem analytic_circle_parseval (f:ℂ → ℂ) (r:ℝ) (hr:0 < r)
    (hf:AnalyticOnNhd ℂ f (closedBall (0:ℂ) r)) :
    HasSum (fun k:ℕ => ‖iteratedDeriv k f 0 / (k.factorial:ℂ)‖ ^ 2 * r ^ (2 * k))
      (Real.circleAverage (fun z => ‖f z‖ ^ 2) 0 r):=by
  have H:=(circle_parseval f r (by
    rw [abs_of_pos hr]
    exact hf.continuousOn.mono sphere_subset_closedBall)).nat_add_neg_add_one
  apply H.congr
  intro S
  apply Finset.sum_congr rfl
  intro k _
  dsimp only
  rw [show -((k:ℤ) + 1) = -((k + 1:ℕ):ℤ) by norm_cast,
    circleFourierCoeff_negative_eq_zero f r hr hf (k + 1) (by omega),
    norm_zero,zero_pow (by norm_num:(2:ℕ) ≠ 0),add_zero,
    circleFourierCoeff_eq_taylor f r hr hf,norm_mul,norm_pow,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr,mul_pow]
  rw [← pow_mul]
  ring
end EHP
end
end Tang
end
end
section
open Set MeasureTheory MeasureTheory.Measure Polynomial ENNReal Metric Filter Topology Erdos1044
open scoped Real
section
namespace Tang
variable {b c M:ℝ} {w:ℝ → ℝ}
noncomputable def partialValue (a:ℕ → ℂ) (N:ℕ) (x:ℝ) :=
  ∑ j ∈ Finset.range N,a j * (x:ℂ)^j
lemma Weight.poincare (h:Weight b c M w) (a:ℕ → ℂ) (N:ℕ)
    {x:ℝ} (hx:x ∈ Icc 0 b) :
    ‖partialValue a N x‖^2 ≤ (M*w x) *
      ∑ j ∈ Finset.range N,(‖a j‖^2 / moment b c w j)*x^j:=by
  have x0:=hx.1
  apply (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans
  have q:=Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul (Finset.range N)
    (f:=fun j => x^j*moment b c w j)
    (g:=fun j => (‖a j‖^2 / moment b c w j)*x^j)
    (r:=fun j => ‖a j*(x:ℂ)^j‖)
    (fun j _ => mul_nonneg (pow_nonneg x0 _) (h.pos j).le)
    (fun j _ => mul_nonneg (div_nonneg (sq_nonneg _) (h.pos j).le) (pow_nonneg x0 _))
    (by
      intro j _
      rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg x0]
      apply le_of_eq
      have pos:=h.pos j
      field_simp)
  exact q.trans (mul_le_mul_of_nonneg_right (h.momentSum N hx)
    (Finset.sum_nonneg fun j _ =>
      mul_nonneg (div_nonneg (sq_nonneg _) (h.pos j).le) (pow_nonneg x0 _)))
lemma Weight.polySchur (h:Weight b c M w) (a:ℕ → ℂ) (N:ℕ) :
    sample b c (fun x => ‖partialValue a N x‖^2) ≤
      M * ∑ j ∈ Finset.range N,‖a j‖^2:=by
  let A (j:ℕ):=M*‖a j‖^2 / moment b c w j
  let B (j:ℕ) (x:ℝ):=A j * (x^j*w x)
  have cb (j:ℕ):ContinuousOn (B j) (Icc 0 b) :=
    continuousOn_const.mul ((continuousOn_id.pow j).mul h.wc)
  have cf:Continuous (fun x => ‖partialValue a N x‖^2):=by
    unfold partialValue
    fun_prop
  apply le_trans (b:=sample b c (fun x => ∑ j ∈ Finset.range N,B j x))
  · refine sample_mono h.low.le h.nn cf.continuousOn
      (continuousOn_finsetSum _ fun j _ => cb j) ?_
    intro x hx
    refine (h.poincare a N hx).trans_eq ?_
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    unfold B A
    ring
  rw [sample_sum h.low.le c cb,Finset.mul_sum]
  apply le_of_eq
  apply Finset.sum_congr rfl
  intro j _
  unfold B
  rw [sample_mul]
  exact div_mul_cancel₀ _ (h.pos j).ne'
end Tang
end
section
namespace Tang
variable {b c M:ℝ} {w:ℝ → ℝ}
noncomputable def coeff (g:ℂ → ℂ) (j:ℕ):=iteratedDeriv j g 0 / (j.factorial:ℂ)
lemma bessel {g:ℂ → ℂ} {B:ℝ} (d:AnalyticOnNhd ℂ g (ball 0 1))
    (gc:∀ r ∈ Ioo (0:ℝ) 1,Real.circleAverage (fun z => ‖g z‖^2) 0 r ≤ B) (N:ℕ) :
    ∑ j ∈ Finset.range N,‖coeff g j‖^2 ≤ B:=by
  let s (r:ℝ):=∑ j ∈ Finset.range N,‖coeff g j‖^2 * r^(2*j)
  have cont:Continuous s:=by unfold s; fun_prop
  have he:∀ᶠ r in 𝓝[<] (1:ℝ),s r ≤ B:=by
    filter_upwards [Ioo_mem_nhdsLT (by norm_num:(0:ℝ) < 1)] with r hr
    have sum:=EHP.analytic_circle_parseval g r hr.1 (d.mono (closedBall_subset_ball hr.2))
    exact (sum_le_hasSum _ (fun j _ => mul_nonneg (sq_nonneg _) (pow_nonneg hr.1.le _))
      sum).trans (gc r hr)
  simpa only [s,one_pow,mul_one] using
    le_of_tendsto (cont.continuousWithinAt (x:=1) (s:=Iio 1)) he
lemma taylor {g:ℂ → ℂ} (d:AnalyticOnNhd ℂ g (ball 0 1))
    {u:ℂ} {t:ℝ} (hu:‖u‖ ≤ 1) (ht:t ∈ Ico (0:ℝ) 1) :
    Tendsto (fun N => ‖partialValue (fun j => coeff g j * u^j) N t‖^2)
      atTop (𝓝 (‖g (u*t)‖^2)):=by
  have mem:u*t ∈ ball (0:ℂ) 1:=by
    rw [mem_ball_zero_iff,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ht.1]
    exact (mul_le_of_le_one_left ht.1 hu).trans_lt ht.2
  have k:HasSum (fun j => coeff g j*u^j*(t:ℂ)^j) (g (u*t)):=by
    apply (Complex.hasSum_taylorSeries_on_ball d.differentiableOn mem).congr
    intro S
    apply Finset.sum_congr rfl
    intro j _
    simp only [sub_zero,smul_eq_mul,coeff,mul_pow,div_eq_mul_inv]
    ring
  exact k.tendsto_sum_nat.norm.pow 2
lemma uniformPoly {N:ℕ} {a:ℕ → ℂ} {B:ℝ}
    (h:∑ j ∈ Finset.range N,‖a j‖^2 ≤ B)
    (hb:b < 1) {t:ℝ} (ht:t ∈ Icc (0:ℝ) b) :
    ‖partialValue a N t‖^2 ≤ B*(1/(1-b)):=by
  apply (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans
  simp only [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ht.1]
  apply (Finset.sum_mul_sq_le_sq_mul_sq (Finset.range N) (fun j => ‖a j‖) (fun j => t^j)).trans
  have k:∑ j ∈ Finset.range N,(t^j)^2 ≤ 1/(1-b):=by
    apply le_trans _ (geomCap (ht.1.trans ht.2) hb N)
    apply Finset.sum_le_sum
    intro j _
    rw [← pow_mul,mul_comm,pow_mul]
    exact pow_le_pow_left₀ (sq_nonneg t) (by nlinarith [ht.1,ht.2]) _
  exact mul_le_mul h k (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
    ((Finset.sum_nonneg fun _ _ => sq_nonneg _).trans h)
end Tang
end
end
section
-- Credit: @ksepehr
/-
# Tang's fixed-degree problem via the inverse of a central component
This reduction proves attainment. For the lower bound choose one component
whose closure contains zero,which is possible even if zero is on the unit
level. A simple zero with no companions gives an analytic inverse,including
a continuous extension to the circle. No regularity of the level set is
required. A Schwarz estimate for sums of weighted chords then controls the
integral means of the modulus of the inverse derivative by the original
one-dimensional Hausdorff measure.
The three remaining statements are the small degrees,the root count in a
short central component,and a lower bound for integral means in the
one-root case. The last statement quantifies over ordinary functions on
the complex plane. It has no component or rectifiability hypotheses.
-/
open Set MeasureTheory MeasureTheory.Measure Polynomial ENNReal Metric Filter Topology Erdos1044
open scoped Real
namespace OMA.R_Erdos1044_erdos_1044_variants_fixed_degree_R2
def H1:Prop:=∀ n:ℕ,0 < n → n ≤ 7 →
  ∀ p:ℂ[X],IsAdmissible p → p.natDegree = n →
    maxBoundaryLength (X ^ n - 1) ≤ maxBoundaryLength p
def H2:Prop:=∀ n:ℕ,8 ≤ n → ∀ p:ℂ[X],IsAdmissible p → p.natDegree = n →
  ∀ a:ℂ,p.eval a = 0 →
    let U:=connectedComponentIn {w:ℂ | ‖p.eval w‖ < 1} a
    (0:ℂ) ∈ closure U →
    Erdos1041.length (frontier U) < maxBoundaryLength (X ^ n - 1) →
    p.derivative.eval a ≠ 0 ∧ ∀ x ∈ U,p.eval x = 0 → x = a
def H3:Prop:=∀ n:ℕ,8 ≤ n → ∀ p:ℂ[X],IsAdmissible p → p.natDegree = n →
  ∀ g:ℂ → ℂ,ContinuousOn g (closedBall 0 1) → AnalyticOnNhd ℂ g (ball 0 1) →
  (∀ w ∈ closedBall (0:ℂ) 1,p.eval (g w) = w) → g (p.eval 0) = 0 →
    maxBoundaryLength (X ^ n - 1) ≤
      ⨆ r ∈ Ioo (0:ℝ) 1,ENNReal.ofReal (∫ t in (0:ℝ)..2*π,‖deriv g (circleMap 0 r t)‖)
lemma model (n:ℕ) (hn:0 < n) :
    IsAdmissible (X ^ n - 1) ∧ (X ^ n - 1:ℂ[X]).natDegree = n:=by
  let p:ℂ[X]:=X ^ n - 1
  have mon:p.Monic:=by simpa [p] using monic_X_pow_sub_C (1:ℂ) hn.ne'
  have deg:p.natDegree = n:=by
    simpa [p] using (natDegree_X_pow_sub_C (n:=n) (a:=(1:ℂ)))
  have sp:=IsAlgClosed.splits p
  refine ⟨⟨p.roots.toList.length,?_,p.roots.toList.get,?_,?_⟩,deg⟩
  · rw [Multiset.length_toList,← sp.natDegree_eq_card_roots,deg]
    exact hn
  · intro i
    let z:=p.roots.toList.get i
    have hz:z ∈ p.roots:=Multiset.mem_toList.mp (List.get_mem _ _)
    have hz':z ^ n = 1:=by
      simpa [IsRoot,p,sub_eq_zero] using (mem_roots mon.ne_zero).mp hz
    change ‖z‖ ≤ 1
    by_contra! gt
    have big:=one_lt_pow₀ gt hn.ne'
    rw [← norm_pow,hz',norm_one] at big
    exact (lt_irrefl _) big
  · refine (sp.eq_prod_roots_of_monic mon).trans ?_
    rw [← Multiset.prod_map_toList,← Fin.prod_ofFn]
    exact (congrArg List.prod (List.map_ofFn (f:=p.roots.toList.get)
      (g:=fun z => X - C z))).symm.trans (by rw [List.ofFn_get]) |>.symm
lemma polynomialOpen (p:ℂ[X]) (hn:0 < p.natDegree):IsOpenMap p.eval:=by
  rcases (AnalyticOnNhd.eval_polynomial p).is_constant_or_isOpenMap with ⟨w,h⟩ | h
  · have hp:p = C w:=Polynomial.funext (by simpa using h)
    simp [hp] at hn
  · exact h
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c52913e9ca86b2b5676162851feb4bc34c55d936/proofs/Erdos1041.exists_connected_component_contains_two_roots.lean#L155-L187 (via LTS Wiki)
theorem polynomial_component_surj (p:ℂ[X]) (hdeg:0 < p.natDegree)
    {z:ℂ} (hz:‖p.eval z‖ < 1) :
    p.eval '' connectedComponentIn {q:ℂ | ‖p.eval q‖ < 1} z = Metric.ball 0 1:=by
  let S:={q:ℂ | ‖p.eval q‖ < 1}
  let D:=Metric.ball (0:ℂ) 1
  let U:=connectedComponentIn S z
  have hzS:z ∈ S:=hz
  have hUS:U ⊆ S:=connectedComponentIn_subset S z
  have hzU:z ∈ U:=mem_connectedComponentIn hzS
  have hU:IsConnected U:=isConnected_connectedComponentIn_iff.mpr hzS
  have hD:IsPreconnected D:=(convex_ball (0:ℂ) 1).isPreconnected
  have hSopen:IsOpen S:=isOpen_lt (p.continuous.norm) continuous_const
  have hmap:IsOpenMap p.eval:=by
    rcases (AnalyticOnNhd.eval_polynomial p).is_constant_or_isOpenMap with ⟨w,heq⟩ | hopen
    · have hpconst:p = C w:=Polynomial.funext (by simpa using heq)
      simp [hpconst] at hdeg
    · exact hopen
  have himage:p.eval '' U ⊆ D:=by
    rintro w ⟨q,hq,rfl⟩
    simpa [S,D,Metric.mem_ball,dist_zero_right] using hUS hq
  have hpart:closure U ∩ S ⊆ U:=by
    have hpre:IsPreconnected (closure U ∩ S) :=
      hU.isPreconnected.subset_closure
        (fun q hq => ⟨subset_closure hq,hUS hq⟩) inter_subset_left
    exact hpre.subset_connectedComponentIn ⟨subset_closure hzU,hzS⟩ inter_subset_right
  have hclSub:=p.isClosedMap_eval.closure_image_subset U
  refine Subset.antisymm himage (hD.subset_of_closure_inter_subset
    (hmap _ hSopen.connectedComponentIn) ⟨p.eval z,himage ⟨z,hzU,rfl⟩,⟨z,hzU,rfl⟩⟩ ?_)
  intro w hw
  obtain ⟨q,hq,rfl⟩:=hclSub hw.1
  have hqS:q ∈ S:=by
    simpa [S,D,Metric.mem_ball,dist_zero_right] using hw.2
  exact ⟨q,hpart ⟨hq,hqS⟩,rfl⟩
lemma central (p:ℂ[X]) (hn:0 < p.natDegree) (hp:IsAdmissible p) :
    ∃ a,p.eval a = 0 ∧ 0 ∈ closure (connectedComponentIn {w:ℂ | ‖p.eval w‖ < 1} a):=by
  have hp0:‖p.eval 0‖ ≤ 1:=by
    obtain ⟨m,_,z,hz,rfl⟩:=hp
    simp only [eval_prod,eval_sub,eval_X,eval_C,zero_sub,norm_prod,norm_neg]
    exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun i _ => hz i)
  let S:={z:ℂ | ‖p.eval z‖ < 1}
  let A:=p.eval ⁻¹' {0}
  have hA:A.Finite :=
    (tendstoCofinite_iff_finite_preimage_singleton _).1
      (p.tendstoCofinite_of_natDegree_ne_zero hn.ne') 0
  have h0:(0:ℂ) ∈ closure S:=by
    have hmem:p.eval 0 ∈ closure (ball (0:ℂ) 1):=by
      rwa [closure_ball _ one_ne_zero,mem_closedBall,dist_zero_right]
    simpa only [S,preimage,mem_ball,dist_zero_right] using
      (polynomialOpen p hn).preimage_closure_subset_closure_preimage
        (s:=ball (0:ℂ) 1) (a:=(0:ℂ)) hmem
  have hsub:S ⊆ ⋃ a ∈ A,connectedComponentIn S a:=by
    intro z hz
    have hm:(0:ℂ) ∈ p.eval '' connectedComponentIn S z:=by
      rw [polynomial_component_surj p hn hz]
      exact mem_ball_self one_pos
    obtain ⟨a,ha,he⟩:=hm
    refine mem_iUnion₂.mpr ⟨a,he,?_⟩
    rw [← connectedComponentIn_eq ha]
    exact mem_connectedComponentIn hz
  have h:=closure_mono hsub h0
  rw [hA.closure_biUnion] at h
  obtain ⟨a,ha,h'⟩:=mem_iUnion₂.mp h
  exact ⟨a,ha,h'⟩
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c52913e9ca86b2b5676162851feb4bc34c55d936/reductions/mo-235589.R1.lean#L191-L223 (via LTS Wiki)
lemma regularDisk (B:Set ℂ) (hB:B.Finite) :
    IsConnected (ball (0:ℂ) 1 \ B):=by
  let e:ℂ ≃ₜ ball (0:ℂ) 1:=Homeomorph.unitBall
  let f:ℂ → ℂ:=fun z => e z
  have cf:Continuous f:=continuous_subtypeVal.comp e.continuous
  have inj:Function.Injective f:=fun _ _ h => e.injective (Subtype.ext h)
  have dim:1 < Module.rank ℝ ℂ:=by
    rw [← Module.finrank_eq_rank,Complex.finrank_real_complex]
    norm_num
  have hi:f '' (f ⁻¹' B)ᶜ = ball (0:ℂ) 1 \ B:=by
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨(e x).2,hx⟩
    · rintro ⟨hy,hne⟩
      refine ⟨e.symm ⟨y,hy⟩,?_,?_⟩
      · change ¬f (e.symm ⟨y,hy⟩) ∈ B
        simpa [f] using hne
      · simp [f]
  rw [← hi]
  exact ((hB.preimage inj.injOn).countable.isConnected_compl_of_one_lt_rank dim).image _
    cf.continuousOn
lemma uniqueBranch (p:ℂ[X]) (hn:0 < p.natDegree) {U:Set ℂ}
    (hu:IsOpen U) (surj:p.eval '' U = ball (0:ℂ) 1)
    (closed:∀ x ∈ closure U,p.eval x ∈ ball (0:ℂ) 1 → x ∈ U)
    (a:ℂ) (da:p.derivative.eval a ≠ 0)
    (single:∀ x ∈ U,p.eval x = 0 → x = a):InjOn p.eval U:=by
  let B:=p.eval '' (U ∩ {x | p.derivative.IsRoot x})
  have hB:B.Finite :=
    ((finite_setOfPred_isRoot (derivative_ne_zero.mpr hn.ne')).subset
      inter_subset_right).image _
  let T:={w:ℂ | ∃ x ∈ U,∃ y ∈ U,p.eval x = w ∧ p.eval y = w ∧ x ≠ y}
  have ho:=polynomialOpen p hn
  have op:IsOpen T:=by
    refine isOpen_iff_forall_mem_open.mpr ?_
    rintro w ⟨x,hx,y,hy,ex,ey,ne⟩
    obtain ⟨A,D,hA,hD,xa,yd,ad⟩:=t2_separation ne
    refine ⟨p.eval '' (A ∩ U) ∩ p.eval '' (D ∩ U),?_,
      (ho _ (hA.inter hu)).inter (ho _ (hD.inter hu)),
      ⟨x,⟨xa,hx⟩,ex⟩,y,⟨yd,hy⟩,ey⟩
    rintro z ⟨⟨u,⟨ua,us⟩,uz⟩,⟨v,⟨vd,vs⟩,vz⟩⟩
    exact ⟨u,us,v,vs,uz,vz,fun h => disjoint_left.mp ad ua (h.symm ▸ vd)⟩
  have contain:T ⊆ ball (0:ℂ) 1:=by
    rintro w ⟨x,hx,y,hy,ex,_⟩
    rw [← surj]
    exact ⟨x,hx,ex⟩
  have stable:closure T ∩ (ball (0:ℂ) 1 \ B) ⊆ T:=by
    rintro w ⟨hw,wd,wb⟩
    by_contra bad
    obtain ⟨x,xu,ex⟩:w ∈ p.eval '' U:=surj.symm ▸ wd
    have reg:p.derivative.eval x ≠ 0:=fun h => wb ⟨x,⟨xu,h⟩,ex⟩
    obtain ⟨V,hV,vo,xv⟩ :=
      _root_.mem_nhds_iff.mp ((p.hasStrictDerivAt x).eventually_left_inverse reg)
    have ic:InjOn p.eval V:=by
      intro u h v k e
      exact (hV h).symm.trans ((congrArg _ e).trans (hV k))
    have hc:=p.isClosedMap_eval _ ((isClosed_closure (s:=U)).sdiff vo)
    have wn:w ∈ (p.eval '' (closure U \ V))ᶜ:=by
      rintro ⟨y,⟨yc,yn⟩,ey⟩
      have yu:=closed y yc (by change p.eval y = w at ey; rwa [ey])
      have e:x = y:=Classical.byContradiction fun h => bad ⟨x,xu,y,yu,ex,ey,h⟩
      exact yn (e ▸ xv)
    obtain ⟨w',wout,u,uu,v,vu,eu,ev,ne⟩ :=
      _root_.mem_closure_iff.mp hw _ hc.isOpen_compl wn
    have uv:u ∈ V :=
      Classical.byContradiction fun h => wout ⟨u,⟨subset_closure uu,h⟩,eu⟩
    have vv:v ∈ V :=
      Classical.byContradiction fun h => wout ⟨v,⟨subset_closure vu,h⟩,ev⟩
    exact ne (ic uv vv (eu.trans ev.symm))
  intro x hx y hy e
  by_contra ne
  have tx:p.eval x ∈ T:=⟨x,hx,y,hy,rfl,e.symm,ne⟩
  have hit:((ball (0:ℂ) 1 \ B) ∩ T).Nonempty:=by
    obtain ⟨w,wt,wb⟩:=(infinite_of_mem_nhds _ (op.mem_nhds tx)).exists_notMem_finite hB
    exact ⟨w,⟨contain wt,wb⟩,wt⟩
  have z:(0:ℂ) ∈ ball (0:ℂ) 1 \ B:=by
    refine ⟨mem_ball_self one_pos,?_⟩
    rintro ⟨u,⟨hu',du⟩,eu⟩
    exact da (single u hu' eu ▸ du)
  obtain ⟨u,hu',v,hv,eu,ev,une⟩ :=
    (regularDisk B hB).isPreconnected.subset_of_closure_inter_subset op hit stable z
  exact une ((single u hu' eu).trans (single v hv ev).symm)
lemma closureBranch (p:ℂ[X]) (hn:0 < p.natDegree) {U:Set ℂ}
    (hu:IsOpen U) (surj:p.eval '' U = ball (0:ℂ) 1)
    (inj:InjOn p.eval U):InjOn p.eval (closure U):=by
  let g:=Function.invFunOn p.eval U
  have left:LeftInvOn g p.eval U:=inj.leftInvOn_invFunOn
  have gc:ContinuousOn g (ball (0:ℂ) 1):=by
    rw [← surj]
    exact ((polynomialOpen p hn).domRestrict hu).continuousOn_image_of_leftInvOn left
  have right:RightInvOn g p.eval (ball (0:ℂ) 1):=by
    have hs:SurjOn p.eval U (ball (0:ℂ) 1):=surj.ge
    exact hs.rightInvOn_invFunOn
  intro x hx y hy eq
  by_contra ne
  let w:=p.eval x
  have fin:(p.eval ⁻¹' {w}).Finite :=
    (tendstoCofinite_iff_finite_preimage_singleton _).1
      (p.tendstoCofinite_of_natDegree_ne_zero hn.ne') w
  obtain ⟨r,⟨hr,hr'⟩,miss⟩ :=
    (Ioo_infinite (dist_pos.mpr (Ne.symm ne))).exists_notMem_finite (fin.image (fun z => dist z x))
  have hw:w ∈ (p.eval '' sphere x r)ᶜ:=by
    rintro ⟨z,hz,ez⟩
    exact miss ⟨z,ez,hz⟩
  obtain ⟨δ,hδ,avoid⟩:=Metric.nhds_basis_closedBall.mem_iff.mp
    ((p.isClosedMap_eval _ isClosed_sphere).isOpen_compl.mem_nhds hw)
  let D:=ball (0:ℂ) 1 ∩ ball w δ
  let V:=g '' D
  have con:IsPreconnected V :=
    ((convex_ball (0:ℂ) 1).inter (convex_ball w δ)).isPreconnected.image g
      (gc.mono inter_subset_left)
  have both:∀ a ∈ closure U,p.eval a = w → a ∈ closure V:=by
    intro a ha e
    refine _root_.mem_closure_iff.mpr fun O ho ao => ?_
    have mem:p.eval a ∈ ball w δ:=e.symm ▸ mem_ball_self hδ
    obtain ⟨b,⟨bo,bp⟩,bu⟩:=_root_.mem_closure_iff.mp ha _
      (ho.inter (isOpen_ball.preimage p.continuous)) ⟨ao,mem⟩
    have bd:p.eval b ∈ ball (0:ℂ) 1:=surj.le ⟨b,bu,rfl⟩
    exact ⟨b,bo,p.eval b,⟨bd,bp⟩,left bu⟩
  have sub:V ⊆ p.eval ⁻¹' closedBall w δ:=by
    rintro _ ⟨u,⟨ub,uw⟩,rfl⟩
    change p.eval (g u) ∈ closedBall w δ
    rw [show p.eval (g u) = u from right ub]
    exact ball_subset_closedBall uw
  obtain ⟨z,hz,ze⟩:=con.closure.intermediate_value (both x hx rfl) (both y hy eq.symm)
    (f:=fun z => dist z x) (continuous_id.dist continuous_const).continuousOn
    (show r ∈ Icc (dist x x) (dist y x) by simpa using And.intro hr.le hr'.le)
  exact avoid (closure_minimal sub (isClosed_closedBall.preimage p.continuous) hz) ⟨z,ze,rfl⟩
lemma analyticBranch (p:ℂ[X]) (hn:0 < p.natDegree) {U:Set ℂ}
    (hu:IsOpen U) (surj:p.eval '' U = ball (0:ℂ) 1)
    (inj:InjOn p.eval (closure U)) (cen:(0:ℂ) ∈ closure U) :
    ∃ g:ℂ → ℂ,ContinuousOn g (closedBall 0 1) ∧ AnalyticOnNhd ℂ g (ball 0 1) ∧
      (∀ w ∈ closedBall (0:ℂ) 1,p.eval (g w) = w) ∧ g (p.eval 0) = 0 ∧
      g '' sphere 0 1 = frontier U:=by
  have onto:p.eval '' closure U = closedBall (0:ℂ) 1:=by
    rw [← p.isClosedMap_eval.closure_image_eq_of_continuous p.continuous,surj,
      closure_ball _ one_ne_zero]
  let g:=Function.invFunOn p.eval (closure U)
  have left:LeftInvOn g p.eval (closure U):=inj.leftInvOn_invFunOn
  have hs:SurjOn p.eval (closure U) (closedBall (0:ℂ) 1):=onto.ge
  have right:∀ w ∈ closedBall (0:ℂ) 1,p.eval (g w) = w :=
    fun _ hw => hs.rightInvOn_invFunOn hw
  have gc:ContinuousOn g (closedBall 0 1):=by
    rw [← onto]
    refine continuousOn_iff_isClosed.mpr fun t ht =>
      ⟨p.eval '' (t ∩ closure U),p.isClosedMap_eval _ (ht.inter isClosed_closure),?_⟩
    rw [inter_eq_self_of_subset_left (image_mono inter_subset_right),left.image_inter']
  refine ⟨g,gc,?_,right,left cen,?_⟩
  · let B:=p.eval '' {x | p.derivative.IsRoot x}
    have hb:B.Finite :=
      (finite_setOfPred_isRoot (derivative_ne_zero.mpr hn.ne')).image _
    have hd:∀ z ∈ ball (0:ℂ) 1 \ B,DifferentiableAt ℂ g z:=by
      rintro z ⟨hz,hnz⟩
      have ca:=gc.continuousAt (closedBall_mem_nhds_of_mem hz)
      have hder:p.derivative.eval (g z) ≠ 0 :=
        fun h => hnz ⟨g z,h,right z (ball_subset_closedBall hz)⟩
      exact (HasDerivAt.of_local_left_inverse ca (p.hasDerivAt _) hder
        (Filter.eventually_of_mem (closedBall_mem_nhds_of_mem hz) right)).differentiableAt
    have an:=(Complex.hasFPowerSeriesOnBall_of_differentiable_off_countable (R:=1)
      hb.countable gc hd one_pos).analyticOnNhd
    rwa [Metric.eball_coe,NNReal.coe_one] at an
  · have eq:p.eval '' frontier U = sphere 0 1:=by
      rw [hu.frontier_eq,inj.image_sdiff,inter_eq_self_of_subset_right subset_closure,
        onto,surj,closedBall_sdiff_ball]
    rw [← eq]
    exact (left.mono frontier_subset_closure).image_image
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c52913e9ca86b2b5676162851feb4bc34c55d936/proofs/mo-453030.lean#L2145-L2154 (via LTS Wiki)
theorem chord_le_arc_length {A:Set ℂ} (conn:IsPreconnected A)
    {x y:ℂ} (hx:x ∈ A) (hy:y ∈ A):edist x y ≤ μH[1] A:=by
  let f:=dist x
  have lip:LipschitzWith 1 f:=LipschitzWith.dist_right x
  have c:=conn.image f lip.continuous.continuousOn
  have h0:(0:ℝ) ∈ f '' A:=⟨x,hx,dist_self x⟩
  have hd:dist x y ∈ f '' A:=⟨y,hy,rfl⟩
  have lower:μH[1] (Icc 0 (dist x y)) ≤ μH[1] (f '' A):=measure_mono (c.Icc_subset h0 hd)
  rw [hausdorffMeasure_real,Real.volume_Icc,sub_zero,← edist_dist] at lower
  exact lower.trans (by simpa using lip.hausdorffMeasure_image_le (d:=1) (by norm_num) A)
lemma chords {f:ℝ → ℂ} {u:ℕ → ℝ} (mono:Monotone u) (k:ℕ)
    (hc:ContinuousOn f (Icc (u 0) (u k))) (hi:InjOn f (Icc (u 0) (u k))) :
    ∑ j ∈ Finset.range k,edist (f (u (j+1))) (f (u j)) ≤ μH[1] (f '' Icc (u 0) (u k)):=by
  induction k with
  | zero => simp
  | succ k ih =>
    have le1:u 0 ≤ u k:=mono (Nat.zero_le _)
    have le2:u k ≤ u (k+1):=mono (Nat.le_succ _)
    have L:Icc (u 0) (u k) ⊆ Icc (u 0) (u (k+1)):=Icc_subset_Icc le_rfl le2
    have R:Icc (u k) (u (k+1)) ⊆ Icc (u 0) (u (k+1)):=Icc_subset_Icc le1 le_rfl
    let A:=f '' Icc (u 0) (u k)
    let B:=f '' Icc (u k) (u (k+1))
    have conn:IsPreconnected B:=isPreconnected_Icc.image f (hc.mono R)
    have measurable:MeasurableSet B :=
      (isCompact_Icc.image_of_continuousOn (hc.mono R)).measurableSet
    have overlap:A ∩ B ⊆ {f (u k)}:=by
      rintro _ ⟨⟨x,hx,rfl⟩,⟨y,hy,he⟩⟩
      have e:=hi (R hy) (L hx) he
      have xk:x = u k:=le_antisymm hx.2 (e ▸ hy.1)
      exact congrArg f xk
    let _:=nullSingletonClass_hausdorff ℂ (d:=1) one_pos
    have zero:μH[1] (A ∩ B) = 0:=measure_mono_null overlap (measure_singleton _)
    have add:=measure_union_add_inter (μ:=μH[1]) A measurable
    rw [zero,add_zero] at add
    have cover:f '' Icc (u 0) (u (k+1)) = A ∪ B:=by
      rw [← Icc_union_Icc_eq_Icc le1 le2,image_union]
    rw [Finset.sum_range_succ,cover,add]
    exact add_le_add (ih (hc.mono L) (hi.mono L))
      (chord_le_arc_length conn ⟨_,right_mem_Icc.mpr le2,rfl⟩ ⟨_,left_mem_Icc.mpr le2,rfl⟩)
lemma rotatedChords {g:ℂ → ℂ} (gc:ContinuousOn g (closedBall 0 1))
    (hi:InjOn g (closedBall 0 1)) (w:ℂ) (hw:w ∈ sphere (0:ℂ) 1)
    {u:ℕ → ℝ} (mono:Monotone u) (mem:∀ i,u i ∈ Ico 0 (2 * π)) (k:ℕ) :
    ∑ j ∈ Finset.range k,edist (g (w * Circle.exp (u (j+1)))) (g (w * Circle.exp (u j))) ≤
      μH[1] (g '' sphere 0 1):=by
  let v:ℝ → ℂ:=fun t => w * Circle.exp t
  have vw:‖w‖ = 1:=mem_sphere_zero_iff_norm.mp hw
  have vv (t:ℝ):v t ∈ sphere (0:ℂ) 1:=by
    simp [v,vw]
  have vo:MapsTo v (Icc (u 0) (u k)) (closedBall (0:ℂ) 1) :=
    fun t _ => sphere_subset_closedBall (vv t)
  have vi:InjOn v (Icc (u 0) (u k)):=by
    have wne:w ≠ 0:=norm_ne_zero_iff.mp (by rw [vw]; exact one_ne_zero)
    have ran:Icc (u 0) (u k) ⊆ Ico 0 (2*π) :=
      fun t ht => ⟨(mem 0).1.trans ht.1,ht.2.trans_lt (mem k).2⟩
    intro x hx y hy e
    exact (Circle.exp_injOn_Ico (by simp:2*π - 0 ≤ 2*π)) (ran hx) (ran hy)
      (Subtype.ext (mul_left_cancel₀ wne e))
  have vc:Continuous v:=continuous_const.mul (continuous_subtypeVal.comp Circle.exp.continuous)
  refine (chords mono k (gc.comp vc.continuousOn vo) (hi.comp vi vo)).trans ?_
  exact measure_mono (fun _ ⟨t,_,e⟩ => ⟨v t,vv t,e⟩)
lemma direction (u:ℂ):∃ c:ℂ,‖c‖ ≤ 1 ∧ c * u = ↑‖u‖:=by
  by_cases h:u = 0
  · exact ⟨0,by simp,by simp [h]⟩
  exact ⟨↑‖u‖ / u,by simp [div_self (norm_ne_zero_iff.mpr h)],div_mul_cancel₀ _ h⟩
lemma diskSchwarz {f:ℂ → ℂ} (hd:DiffContOnCl ℂ f (ball 0 1)) (hz:f 0 = 0)
    {L:ℝ} (bd:∀ w ∈ sphere (0:ℂ) 1,‖f w‖ ≤ L) {z:ℂ} (h:‖z‖ < 1) :
    ‖f z‖ ≤ L * ‖z‖:=by
  have maps:MapsTo f (ball (0:ℂ) 1) (closedBall (f 0) L):=by
    intro w hw
    rw [hz,mem_closedBall,dist_zero_right]
    exact Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hd
      (fun x hx => bd x (frontier_ball_subset_sphere hx)) (subset_closure hw)
  have mem:z ∈ ball (0:ℂ) 1:=by simpa using h
  simpa [hz] using Complex.dist_le_div_mul_dist_of_mapsTo_ball hd.1 maps mem
lemma innerChords {g:ℂ → ℂ} (gc:ContinuousOn g (closedBall 0 1))
    (ga:AnalyticOnNhd ℂ g (ball 0 1)) (hi:InjOn g (closedBall 0 1))
    {L:ℝ} (hL:μH[1] (g '' sphere 0 1) ≤ ENNReal.ofReal L) (nonneg:0 ≤ L)
    {z:ℂ} (hz:‖z‖ < 1) {u:ℕ → ℝ} (mono:Monotone u)
    (mem:∀ i,u i ∈ Ico 0 (2 * π)) (k:ℕ) :
    ∑ j ∈ Finset.range k,edist (g (z * Circle.exp (u (j+1)))) (g (z * Circle.exp (u j))) ≤
      ENNReal.ofReal (L * ‖z‖):=by
  let a (j:ℕ) (w:ℂ):=g (w * Circle.exp (u j))
  let d (j:ℕ) (w:ℂ):=a (j+1) w - a j w
  choose c hc ec using fun i => direction (d i z)
  let F (w:ℂ):=∑ i ∈ Finset.range k,c i * d i w
  have ca (i:ℕ):DiffContOnCl ℂ (a i) (ball 0 1):=by
    have h:DiffContOnCl ℂ g (ball 0 1) :=
      ⟨ga.differentiableOn,by rwa [closure_ball _ one_ne_zero]⟩
    exact h.comp ((differentiable_id.mul_const (Circle.exp (u i):ℂ)).diffContOnCl)
      (fun w hw => by simpa using hw)
  have cf:DiffContOnCl ℂ F (ball 0 1):=by
    refine ⟨DifferentiableOn.fun_sum (A:=fun i w => c i * d i w) fun i _ => ?_,continuousOn_finsetSum (Finset.range k) fun i _ => ?_⟩
    · exact (((ca (i+1)).sub (ca i)).const_smul (c i)).1
    · exact continuousOn_const.mul ((ca (i+1)).2.sub (ca i).2)
  have f0:F 0 = 0:=by simp [F,d,a]
  have bd (w:ℂ) (hw:w ∈ sphere (0:ℂ) 1):‖F w‖ ≤ L:=by
    calc
      ‖F w‖ ≤ ∑ i ∈ Finset.range k,‖c i * d i w‖:=norm_sum_le _ _
      _ ≤ ∑ i ∈ Finset.range k,‖d i w‖:=by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [norm_mul]
        exact mul_le_of_le_one_left (norm_nonneg _) (hc i)
      _ ≤ L:=by
        apply (ENNReal.ofReal_le_ofReal_iff nonneg).mp
        rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => norm_nonneg _)]
        simpa only [edist_dist,dist_eq_norm,a,d] using
          (rotatedChords gc hi w hw mono mem k).trans hL
  have value:F z = ↑(∑ i ∈ Finset.range k,‖d i z‖):=by
    simp only [F,ec,Complex.ofReal_sum]
  have v:=diskSchwarz cf f0 bd hz
  rw [value,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg
    (Finset.sum_nonneg (fun _ _ => norm_nonneg _))] at v
  have res:=ENNReal.ofReal_le_ofReal v
  rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => norm_nonneg _)] at res
  simpa only [edist_dist,dist_eq_norm,d,a] using res
lemma slopeComparison {f:ℝ → ℂ} {G:ℝ → ℝ} (a b:ℝ) (ab:a ≤ b)
    (loc:∀ x,∀ᶠ y in 𝓝 x,slope G x y ≤ ‖slope f x y‖) :
    ENNReal.ofReal (G b - G a) ≤ eVariationOn f (Icc a b):=by
  let S:={x ∈ Icc a b | ENNReal.ofReal (G x - G a) ≤ eVariationOn f (Icc a x)}
  have start:a ∈ S:=⟨left_mem_Icc.mpr ab,by simp⟩
  have bdd:BddAbove S:=⟨b,fun _ h => h.1.2⟩
  have step {x y:ℝ} (hx:x ∈ S) (xy:x ≤ y) (yb:y ≤ b)
      (cmp:slope G x y ≤ ‖slope f x y‖):y ∈ S:=by
    have inc:G y - G x ≤ dist (f y) (f x):=by
      calc
        G y - G x = (y-x) * slope G x y:=(sub_smul_slope G x y).symm
        _ ≤ (y-x) * ‖slope f x y‖:=mul_le_mul_of_nonneg_left cmp (sub_nonneg.mpr xy)
        _ = dist (f y) (f x):=by
          rw [dist_eq_norm,← show (y-x) • slope f x y = f y - f x from sub_smul_slope f x y,
            norm_smul,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr xy)]
    refine ⟨⟨hx.1.1.trans xy,yb⟩,?_⟩
    have eq:eVariationOn f (Icc a x) + eVariationOn f (Icc x y) =
        eVariationOn f (Icc a y):=by
      simpa using eVariationOn.Icc_add_Icc f hx.1.1 xy (mem_univ x)
    rw [← eq,show G y - G a = (G x - G a) + (G y - G x) by ring]
    refine ENNReal.ofReal_add_le.trans (add_le_add hx.2 ((ENNReal.ofReal_le_ofReal inc).trans ?_))
    rw [← edist_dist]
    exact eVariationOn.edist_le f (right_mem_Icc.mpr xy) (left_mem_Icc.mpr xy)
  let c:=sSup S
  have hcb:c ≤ b:=csSup_le ⟨a,start⟩ (fun _ h => h.1.2)
  have hc:c ∈ S:=by
    have hcl:c ∈ closure S:=csSup_mem_closure ⟨a,start⟩ bdd
    obtain ⟨x,hx,cmp⟩:=((mem_closure_iff_frequently.mp hcl).and_eventually (loc c)).exists
    exact step hx (le_csSup bdd hx) hcb (by rwa [slope_comm G,slope_comm f])
  have cb:b = c:=by
    refine le_antisymm ?_ hcb
    by_contra! lt
    have h:∀ᶠ y in 𝓝[>] c,y ∈ S ∧ c < y:=by
      filter_upwards [self_mem_nhdsWithin,(loc c).filter_mono nhdsWithin_le_nhds,
        (eventually_lt_nhds lt).filter_mono nhdsWithin_le_nhds] with y cy cmp yb
      exact ⟨step hc (le_of_lt cy) yb.le cmp,cy⟩
    obtain ⟨y,hy,cy⟩:=h.exists
    exact (not_lt_of_ge (le_csSup bdd hy)) cy
  exact (show b ∈ S from cb.symm ▸ hc).2
lemma integralLeVariation {f v:ℝ → ℂ} (df:∀ t,HasDerivAt f (v t) t)
    (cv:Continuous v) (a b:ℝ) (ab:a ≤ b) :
    ENNReal.ofReal (∫ t in a..b,‖v t‖) ≤ eVariationOn f (Icc a b):=by
  let F (x:ℝ):=∫ t in a..x,‖v t‖
  have fd (x:ℝ):HasDerivAt F ‖v x‖ x :=
    intervalIntegral.integral_hasDerivAt_right (cv.norm.intervalIntegrable a x)
      cv.norm.aestronglyMeasurable.stronglyMeasurableAtFilter cv.norm.continuousAt
  let G (ε x:ℝ):=F x - ε*x
  have approx (ε:ℝ) (pos:0 < ε) :
      ENNReal.ofReal (G ε b - G ε a) ≤ eVariationOn f (Icc a b):=by
    apply slopeComparison a b ab
    intro x
    have gd:HasDerivAt (G ε) (‖v x‖ - ε) x:=by
      simpa only [mul_one] using! (fd x).sub ((hasDerivAt_id' x).const_mul ε)
    have near:=gd.tendsto_slope.eventually_lt (df x).tendsto_slope.norm (sub_lt_self _ pos)
    filter_upwards [eventually_nhdsWithin_iff.mp near] with y hy
    by_cases ne:y = x
    · simp [ne]
    · exact (hy ne).le
  have ct:Continuous (fun ε => ENNReal.ofReal (G ε b - G ε a)):=by
    unfold G
    apply ENNReal.continuous_ofReal.comp
    fun_prop
  have h:=le_of_tendsto (ct.continuousWithinAt (x:=0) (s:=Ioi 0))
    (eventually_nhdsWithin_iff.mpr (Eventually.of_forall approx))
  simpa [G,F] using h
lemma integralLeLength {g:ℂ → ℂ} (gc:ContinuousOn g (closedBall 0 1))
    (ga:AnalyticOnNhd ℂ g (ball 0 1)) (hi:InjOn g (closedBall 0 1))
    (r:ℝ) (hr:r ∈ Ioo (0:ℝ) 1) :
    ENNReal.ofReal (∫ t in (0:ℝ)..2*π,‖deriv g (circleMap 0 r t)‖) ≤
      μH[1] (g '' sphere 0 1):=by
  by_cases huge:μH[1] (g '' sphere 0 1) = ∞
  · rw [huge]
    exact le_top
  let L:=(μH[1] (g '' sphere 0 1)).toReal
  have l0:0 ≤ L:=ENNReal.toReal_nonneg
  have len:μH[1] (g '' sphere 0 1) = ENNReal.ofReal L:=(ENNReal.ofReal_toReal huge).symm
  let f:=g ∘ circleMap 0 r
  let v:ℝ → ℂ:=fun t => (circleMap 0 r t * Complex.I) * deriv g (circleMap 0 r t)
  have hg (t:ℝ):circleMap 0 r t ∈ ball (0:ℂ) 1:=by
    rw [mem_ball,dist_zero_right,norm_circleMap_zero,abs_of_pos hr.1]
    exact hr.2
  have df (t:ℝ):HasDerivAt f (v t) t :=
    (ga _ (hg t)).differentiableAt.hasDerivAt.scomp t (hasDerivAt_circleMap 0 r t)
  have cf:Continuous f:=continuous_iff_continuousAt.mpr fun t => (df t).continuousAt
  have cv:Continuous v :=
    ((differentiable_circleMap 0 r).continuous.mul continuous_const).mul
      (ga.deriv.continuousOn.comp_continuous (differentiable_circleMap 0 r).continuous hg)
  have var:eVariationOn f (Icc 0 (2*π)) ≤ ENNReal.ofReal (L * r):=by
    rw [← eVariationOn.eVariationOn_Ico_eq_Icc_of_continuousWithinAt
      (cf.continuousWithinAt (x:=2*π) (s:=Iic (2*π)))]
    refine iSup_le fun p => ?_
    have zr:‖(r:ℂ)‖ = r:=by simp [abs_of_pos hr.1]
    have m:=innerChords gc ga hi len.le l0
      (show ‖(r:ℂ)‖ < 1 by rw [zr]; exact hr.2) p.2.2.1 p.2.2.2 p.1
    rw [zr] at m
    simpa only [f,Function.comp_apply,circleMap_zero,Circle.coe_exp] using m
  have b:=(integralLeVariation df cv 0 (2*π) Real.two_pi_pos.le).trans var
  have nv:(fun t => ‖v t‖) = fun t => ‖deriv g (circleMap 0 r t)‖ * r:=by
    funext t
    simp only [v,norm_mul,Complex.norm_I,norm_circleMap_zero,abs_of_pos hr.1,mul_one]
    rw [mul_comm]
  rw [nv,intervalIntegral.integral_mul_const] at b
  have h:=(ENNReal.ofReal_le_ofReal_iff (mul_nonneg l0 hr.1.le)).mp b
  exact (ENNReal.ofReal_le_ofReal ((mul_le_mul_iff_left₀ hr.1).mp h)).trans_eq len.symm
theorem main : H1 → H2 → H3 →
    (∀ (n : ℕ) (_ : 0 < n),
      IsLeast {L : ℝ≥0∞ | ∃ f : ℂ[X], IsAdmissible f ∧ f.natDegree = n ∧ maxBoundaryLength f = L}
        (maxBoundaryLength (X ^ n - 1))) := by
  rintro small roots estimate n hn
  obtain ⟨had,hdeg⟩:=model n hn
  refine ⟨⟨X ^ n - 1,had,hdeg,rfl⟩,?_⟩
  rintro _ ⟨p,hp,hd,rfl⟩
  by_cases low:n ≤ 7
  · exact small n hn low p hp hd
  have high:8 ≤ n:=by omega
  have hpos:0 < p.natDegree:=hd.symm ▸ hn
  obtain ⟨a,ha,cen⟩:=central p hpos hp
  let S:={z:ℂ | ‖p.eval z‖ < 1}
  let U:=connectedComponentIn S a
  have aS:a ∈ S:=by simp [S,ha]
  have aU:a ∈ U:=mem_connectedComponentIn aS
  have hu:IsOpen U:=(isOpen_lt p.continuous.norm continuous_const).connectedComponentIn
  have sub:Erdos1041.length (frontier U) ≤ maxBoundaryLength p :=
    le_iSup_of_le a (le_iSup_of_le aS le_rfl)
  apply le_of_not_gt
  intro bad
  obtain ⟨reg,unique⟩:=roots n high p hp hd a ha cen (sub.trans_lt bad)
  have surj:p.eval '' U = ball (0:ℂ) 1:=polynomial_component_surj p hpos aS
  have closed:∀ x ∈ closure U,p.eval x ∈ ball (0:ℂ) 1 → x ∈ U:=by
    have conn:IsConnected U:=isConnected_connectedComponentIn_iff.mpr aS
    have inside:U ⊆ S:=connectedComponentIn_subset S a
    have hc:IsPreconnected (closure U ∩ S) :=
      conn.isPreconnected.subset_closure
        (fun _ h => ⟨subset_closure h,inside h⟩) inter_subset_left
    intro x hx h
    exact hc.subset_connectedComponentIn ⟨subset_closure aU,aS⟩ inter_subset_right
      ⟨hx,by simpa [S] using h⟩
  have inj:=uniqueBranch p hpos hu surj closed a reg unique
  obtain ⟨g,gc,ga,eq,zero,trace⟩ :=
    analyticBranch p hpos hu surj (closureBranch p hpos hu surj inj) cen
  have gi:InjOn g (closedBall 0 1):=by
    intro w hw z hz ew
    exact (eq w hw).symm.trans ((congrArg p.eval ew).trans (eq z hz))
  apply (not_le_of_gt bad)
  refine (estimate n high p hp hd g gc ga eq zero).trans (iSup₂_le fun r hr => ?_)
  have b:=integralLeLength gc ga gi r hr
  rw [trace] at b
  exact b.trans sub
end OMA.R_Erdos1044_erdos_1044_variants_fixed_degree_R2
end
section
open Set MeasureTheory MeasureTheory.Measure Polynomial ENNReal Metric Filter Topology Erdos1044
open scoped Real
namespace Tang
open OMA.R_Erdos1044_erdos_1044_variants_fixed_degree_R2
lemma exteriorConn (R:ℝ) (hR:0 < R) :
    IsPreconnected (ball (0:ℂ) R)ᶜ:=by
  let F:ℝ × ℂ → ℂ:=fun p => p.1 • p.2
  have p:IsPreconnected (Ici R ×ˢ sphere (0:ℂ) 1) :=
    isPreconnected_Ici.prod (isPreconnected_sphere (by simp) _ _)
  have E:F '' (Ici R ×ˢ sphere 0 1) = (ball (0:ℂ) R)ᶜ:=by
    ext z
    rw [mem_compl_iff,mem_ball_zero_iff,not_lt]
    constructor
    · rintro ⟨⟨s,y⟩,⟨(h:R ≤ s),hy⟩,rfl⟩
      simpa only [F,norm_smul,Real.norm_eq_abs,abs_of_pos (hR.trans_le h),
        mem_sphere_zero_iff_norm.mp hy,mul_one] using h
    · intro hz
      have pos:=hR.trans_le hz
      refine ⟨(‖z‖,‖z‖⁻¹ • z),⟨hz,mem_sphere_zero_iff_norm.mpr ?_⟩,?_⟩
      · simp [inv_mul_cancel₀ pos.ne']
      · exact smul_inv_smul₀ pos.ne' _
  rw [← E]
  exact p.image F (continuous_fst.smul continuous_snd).continuousOn
lemma centralBounded {p:ℂ[X]} (hp:0 < p.natDegree) (a:ℂ) :
    Bornology.IsBounded (connectedComponentIn {z | ‖p.eval z‖ < 1} a):=by
  have b:=(p.isProperMap_eval (natDegree_pos_iff_degree_pos.mp hp)).isCompact_preimage
    (isCompact_closedBall (0:ℂ) 1)
  exact b.isBounded.subset fun x hx =>
    mem_closedBall_zero_iff.mpr (le_of_lt (connectedComponentIn_subset {z | ‖p.eval z‖ < 1} a hx))
lemma noMax {p:ℂ[X]} (hp:0 < p.natDegree) (x:ℂ) :
    ¬ IsLocalMax (fun y => ‖p.eval y‖) x:=by
  intro mx
  have h:closedBall 0 ‖p.eval x‖ ∈ 𝓝 (p.eval x):=by
    rw [← (polynomialOpen p hp).map_nhds_eq p.continuous.continuousAt]
    exact show ∀ᶠ y in 𝓝 x,p.eval y ∈ closedBall 0 ‖p.eval x‖ from
      mx.mono (fun y hy => mem_closedBall_zero_iff.mpr hy)
  rw [← mem_interior_iff_mem_nhds,interior_closedBall',mem_ball_zero_iff] at h
  exact lt_irrefl _ h
lemma centralConn {p:ℂ[X]} (hp:0 < p.natDegree) {a:ℂ} (ha:‖p.eval a‖ < 1) :
    IsPreconnected (connectedComponentIn {z | ‖p.eval z‖ < 1} a)ᶜ:=by
  let S:={z | ‖p.eval z‖ < 1}
  let U:=connectedComponentIn S a
  have op:IsOpen U:=(isOpen_lt p.continuous.norm continuous_const).connectedComponentIn
  have sub:U ⊆ S:=connectedComponentIn_subset S a
  have hU:IsConnected U:=isConnected_connectedComponentIn_iff.mpr ha
  have hpart:IsPreconnected (closure U ∩ S) :=
    hU.isPreconnected.subset_closure (fun x hx => ⟨subset_closure hx,sub hx⟩)
      inter_subset_left
  have hUS:closure U ∩ S ⊆ U:=hpart.subset_connectedComponentIn
    ⟨subset_closure (mem_connectedComponentIn ha),ha⟩ inter_subset_right
  obtain ⟨r,hr⟩:=(centralBounded hp a).subset_ball 0
  let R:=max r 1
  have hR:0 < R:=lt_of_lt_of_le one_pos (le_max_right _ _)
  have ext:(ball (0:ℂ) R)ᶜ ⊆ Uᶜ:=compl_subset_compl.mpr
    (hr.trans (ball_subset_ball (le_max_left _ _)))
  have unique (s t:Set ℂ) (hs:IsClosed s) (ht:IsClosed t)
      (h:Uᶜ ⊆ s ∪ t) (dj:Disjoint s t) (big:(ball 0 R)ᶜ ⊆ s):Uᶜ ⊆ s:=by
    by_contra failure
    obtain ⟨y,hy,hys⟩:=not_subset.mp failure
    have hsub:Uᶜ ∩ t ⊆ ball 0 R:=by
      intro z hz
      exact by_contra fun e => Set.disjoint_left.mp dj (big e) hz.2
    have k:=(isCompact_of_isClosed_isBounded (op.isClosed_compl.inter ht)
      (isBounded_ball.subset hsub))
    obtain ⟨x,hx,mx⟩:=k.exists_isMaxOn ⟨y,hy,(h hy).resolve_left hys⟩
      p.continuous.norm.continuousOn
    apply noMax hp x
    have away:∀ᶠ z in 𝓝 x,z ∈ sᶜ :=
      hs.isOpen_compl.mem_nhds (fun e => Set.disjoint_left.mp dj e hx.2)
    by_cases lo:‖p.eval x‖ < 1
    · have edge:x ∈ (closure U)ᶜ:=fun e => hx.1 (hUS ⟨e,lo⟩)
      filter_upwards [away,isClosed_closure.isOpen_compl.mem_nhds edge] with z hz e
      have e':z ∈ Uᶜ:=fun hzU => e (subset_closure hzU)
      exact mx ⟨e',(h e').resolve_left hz⟩
    · filter_upwards [away] with z hz
      by_cases inside:z ∈ U
      · exact (show ‖p.eval z‖ < 1 from sub inside).le.trans (le_of_not_gt lo)
      exact mx ⟨inside,(h inside).resolve_left hz⟩
  apply (isPreconnected_iff_subset_of_fully_disjoint_closed op.isClosed_compl).mpr
  intro s t hs ht h dj
  have E:=(isPreconnected_iff_subset_of_fully_disjoint_closed isOpen_ball.isClosed_compl).mp
    (exteriorConn R hR) s t hs ht (ext.trans h) dj
  rcases E with left|right
  · exact Or.inl (unique s t hs ht h dj left)
  · exact Or.inr (unique t s ht hs (by rwa [union_comm]) dj.symm right)
end Tang
end
section
namespace Tang.RM
open Filter Metric Set Topology Complex MeasureTheory
open scoped Classical
noncomputable section
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/89dcb9557f66fad3a4939dee43b144a16acdf7b1/proofs/mo-235589.lean#L16-L37 (via LTS Wiki)
private lemma arg_of_pos_re {u:ℝ} (hu:0 < u) (v:ℝ) :
    ((u:ℂ) + (v:ℂ) * I).arg = Real.arctan (v / u):=by
  let z:ℂ:=(u:ℂ) + (v:ℂ) * I
  have hz_re:z.re = u:=by simp [z]
  have hz_im:z.im = v:=by simp [z]
  have hne:z ≠ 0:=fun h => hu.ne' (by simpa [h] using hz_re.symm)
  have hn:0 < ‖z‖:=norm_pos_iff.mpr hne
  have hcos:0 < Real.cos z.arg:=by
    rw [Complex.cos_arg hne,hz_re]; exact div_pos hu hn
  have hlt1:-(Real.pi / 2) < z.arg:=by
    by_contra hle; push Not at hle
    have hge:-Real.pi < z.arg:=Complex.neg_pi_lt_arg z
    have:=Real.cos_nonpos_of_pi_div_two_le_of_le (x :=
      -z.arg) (by linarith) (by linarith [Real.pi_pos])
    rw [Real.cos_neg] at this; linarith
  have hlt2:z.arg < Real.pi / 2:=by
    by_contra hge; push Not at hge
    have hle:z.arg ≤ Real.pi:=Complex.arg_le_pi z
    have:=Real.cos_nonpos_of_pi_div_two_le_of_le hge (by linarith [Real.pi_pos])
    linarith
  rw [← Real.arctan_tan hlt1 hlt2,Real.tan_eq_sin_div_cos,Complex.sin_arg,
    Complex.cos_arg hne,hz_im,hz_re,div_div_div_cancel_right₀ hn.ne']
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/89dcb9557f66fad3a4939dee43b144a16acdf7b1/proofs/mo-235589.lean#L1469-L2404 (via LTS Wiki)
private inductive GridDir:Type
  | right | left | up | down
private def dirStep:GridDir → ℤ × ℤ
  | .right => (1,0)
  | .left => (-1,0)
  | .up => (0,1)
  | .down => (0,-1)
private def dirRev:GridDir → GridDir
  | .right => .left
  | .left => .right
  | .up => .down
  | .down => .up
private def pAdd (p q:ℤ × ℤ):ℤ × ℤ:=(p.1 + q.1,p.2 + q.2)
private def gPt (h:ℝ) (p:ℤ × ℤ):ℂ:=((p.1:ℝ) * h:ℝ) + ((p.2:ℝ) * h:ℝ) * I
private lemma gPt_re (h:ℝ) (p:ℤ × ℤ):(gPt h p).re = (p.1:ℝ) * h:=by
  rw [gPt,Complex.add_re,Complex.ofReal_re,Complex.mul_re,Complex.ofReal_im,
    Complex.I_re,Complex.I_im,mul_zero,mul_one,sub_self,add_zero]
private lemma gPt_im (h:ℝ) (p:ℤ × ℤ):(gPt h p).im = (p.2:ℝ) * h:=by
  rw [gPt,Complex.add_im,Complex.ofReal_im,Complex.mul_im,Complex.ofReal_re,
    Complex.I_im,Complex.I_re,mul_one,mul_zero,add_zero,zero_add]
private def cPt (h:ℝ) (p:ℤ × ℤ):ℂ :=
  (((p.1:ℝ) + 1 / 2) * h:ℝ) + (((p.2:ℝ) + 1 / 2) * h:ℝ) * I
private def edgeSet (h:ℝ) (p:ℤ × ℤ):GridDir → Set ℂ
  | .right => (fun x:ℝ => (x:ℂ) + ((p.2:ℝ) * h:ℝ) * I) ''
      Icc ((p.1:ℝ) * h) (((p.1 + 1:ℤ):ℝ) * h)
  | .left => (fun x:ℝ => (x:ℂ) + ((p.2:ℝ) * h:ℝ) * I) ''
      Icc (((p.1 - 1:ℤ):ℝ) * h) ((p.1:ℝ) * h)
  | .up => (fun y:ℝ => ((p.1:ℝ) * h:ℝ) + (y:ℂ) * I) ''
      Icc ((p.2:ℝ) * h) (((p.2 + 1:ℤ):ℝ) * h)
  | .down => (fun y:ℝ => ((p.1:ℝ) * h:ℝ) + (y:ℂ) * I) ''
      Icc (((p.2 - 1:ℤ):ℝ) * h) ((p.2:ℝ) * h)
private def stepInt (f:ℂ → ℂ) (h:ℝ) (p:ℤ × ℤ):GridDir → ℂ
  | .right => ∫ x in ((p.1:ℝ) * h)..(((p.1 + 1:ℤ):ℝ) * h),
      f ((x:ℂ) + ((p.2:ℝ) * h:ℝ) * I)
  | .left => -∫ x in (((p.1 - 1:ℤ):ℝ) * h)..((p.1:ℝ) * h),
      f ((x:ℂ) + ((p.2:ℝ) * h:ℝ) * I)
  | .up => I * ∫ y in ((p.2:ℝ) * h)..(((p.2 + 1:ℤ):ℝ) * h),
      f (((p.1:ℝ) * h:ℝ) + (y:ℂ) * I)
  | .down => -(I * ∫ y in (((p.2 - 1:ℤ):ℝ) * h)..((p.2:ℝ) * h),
      f (((p.1:ℝ) * h:ℝ) + (y:ℂ) * I))
private def pathEnd:ℤ × ℤ → List GridDir → ℤ × ℤ
  | p,[] => p
  | p,d :: ds => pathEnd (pAdd p (dirStep d)) ds
private def pathIn (W:Set ℂ) (h:ℝ):ℤ × ℤ → List GridDir → Prop
  | _,[] => True
  | p,d :: ds => edgeSet h p d ⊆ W ∧ pathIn W h (pAdd p (dirStep d)) ds
private def pathInt (f:ℂ → ℂ) (h:ℝ):ℤ × ℤ → List GridDir → ℂ
  | _,[] => 0
  | p,d :: ds => stepInt f h p d + pathInt f h (pAdd p (dirStep d)) ds
private def hMult:ℤ × ℤ → List GridDir → ℤ × ℤ → ℤ
  | _,[],_ => 0
  | p,d :: ds,q =>
    let cur:ℤ:=match d with
      | .right => if p = q then 1 else 0
      | .left => if (p.1 - 1,p.2) = q then -1 else 0
      | _ => 0
    cur + hMult (pAdd p (dirStep d)) ds q
private def vMult:ℤ × ℤ → List GridDir → ℤ × ℤ → ℤ
  | _,[],_ => 0
  | p,d :: ds,q =>
    let cur:ℤ:=match d with
      | .up => if p = q then 1 else 0
      | .down => if (p.1,p.2 - 1) = q then -1 else 0
      | _ => 0
    cur + vMult (pAdd p (dirStep d)) ds q
private def pathRev:List GridDir → List GridDir
  | [] => []
  | d :: ds => pathRev ds ++ [dirRev d]
private def pathDouble:List GridDir → List GridDir
  | [] => []
  | d :: ds => d :: d :: pathDouble ds
private lemma pathEnd_append (p:ℤ × ℤ) (l₁ l₂:List GridDir) :
    pathEnd p (l₁ ++ l₂) = pathEnd (pathEnd p l₁) l₂:=by
  induction l₁ generalizing p with
  | nil => rfl
  | cons d ds ih => exact ih _
private lemma pathIn_append (W:Set ℂ) (h:ℝ) (p:ℤ × ℤ) (l₁ l₂:List GridDir) :
    pathIn W h p (l₁ ++ l₂) ↔ pathIn W h p l₁ ∧ pathIn W h (pathEnd p l₁) l₂:=by
  induction l₁ generalizing p with
  | nil => simp [pathIn,pathEnd]
  | cons d ds ih => simp only [List.cons_append,pathIn,pathEnd,ih,and_assoc]
private lemma pathInt_append (f:ℂ → ℂ) (h:ℝ) (p:ℤ × ℤ) (l₁ l₂:List GridDir) :
    pathInt f h p (l₁ ++ l₂) = pathInt f h p l₁ + pathInt f h (pathEnd p l₁) l₂:=by
  induction l₁ generalizing p with
  | nil => simp [pathInt,pathEnd]
  | cons d ds ih => simp only [List.cons_append,pathInt,pathEnd,ih,add_assoc]
private lemma pAdd_dirRev (p:ℤ × ℤ) (d:GridDir) :
    pAdd (pAdd p (dirStep d)) (dirStep (dirRev d)) = p:=by
  cases d <;> simp [pAdd,dirStep,dirRev]
private lemma edgeSet_dirRev (h:ℝ) (p:ℤ × ℤ) (d:GridDir) :
    edgeSet h (pAdd p (dirStep d)) (dirRev d) = edgeSet h p d:=by
  cases d <;> simp [edgeSet,pAdd,dirStep,dirRev,sub_eq_add_neg]
private lemma stepInt_dirRev (f:ℂ → ℂ) (h:ℝ) (p:ℤ × ℤ) (d:GridDir) :
    stepInt f h (pAdd p (dirStep d)) (dirRev d) = -stepInt f h p d:=by
  cases d <;> simp [stepInt,pAdd,dirStep,dirRev,sub_eq_add_neg]
private lemma pathEnd_rev (p:ℤ × ℤ) (l:List GridDir) :
    pathEnd (pathEnd p l) (pathRev l) = p:=by
  induction l generalizing p with
  | nil => rfl
  | cons d ds ih =>
    simp only [pathEnd,pathRev,pathEnd_append,ih,pAdd_dirRev]
private lemma pathIn_rev {W:Set ℂ} {h:ℝ} {p:ℤ × ℤ} {l:List GridDir}
    (hl:pathIn W h p l):pathIn W h (pathEnd p l) (pathRev l):=by
  induction l generalizing p with
  | nil => trivial
  | cons d ds ih =>
    simp only [pathRev,pathEnd,pathIn_append]
    refine ⟨ih hl.2,?_⟩
    rw [pathEnd_rev]
    exact ⟨(edgeSet_dirRev h p d).symm ▸ hl.1,trivial⟩
private lemma pathInt_rev (f:ℂ → ℂ) (h:ℝ) (p:ℤ × ℤ) (l:List GridDir) :
    pathInt f h (pathEnd p l) (pathRev l) = -pathInt f h p l:=by
  induction l generalizing p with
  | nil => simp [pathInt,pathRev]
  | cons d ds ih =>
    simp only [pathRev,pathEnd,pathInt_append,ih,pathEnd_rev,pathInt,stepInt_dirRev]
    ring
private lemma pathEnd_double (p:ℤ × ℤ) (l:List GridDir) :
    pathEnd (2 * p.1,2 * p.2) (pathDouble l) = (2 * (pathEnd p l).1,2 * (pathEnd p l).2):=by
  induction l generalizing p with
  | nil => rfl
  | cons d ds ih =>
    simp only [pathDouble,pathEnd]
    have hstep:pAdd (pAdd (2 * p.1,2 * p.2) (dirStep d)) (dirStep d) =
        (2 * (pAdd p (dirStep d)).1,2 * (pAdd p (dirStep d)).2):=by
      cases d <;> (simp [pAdd,dirStep]; omega)
    rw [hstep,ih]
private lemma pathIn_double {W:Set ℂ} {h:ℝ} (hh:0 < h) {p:ℤ × ℤ} {l:List GridDir}
    (hl:pathIn W h p l):pathIn W (h / 2) (2 * p.1,2 * p.2) (pathDouble l):=by
  induction l generalizing p with
  | nil => trivial
  | cons d ds ih =>
    simp only [pathDouble,pathIn]
    have hstep:pAdd (pAdd (2 * p.1,2 * p.2) (dirStep d)) (dirStep d) =
        (2 * (pAdd p (dirStep d)).1,2 * (pAdd p (dirStep d)).2):=by
      cases d <;> (simp [pAdd,dirStep]; omega)
    refine ⟨?_,?_,hstep.symm ▸ ih hl.2⟩
    · refine Subset.trans ?_ hl.1
      cases d <;> {
        rintro _ ⟨t,ht,rfl⟩
        refine ⟨t,?_,by push_cast; ring_nf⟩
        push_cast at ht ⊢
        exact ⟨by linarith [ht.1],by linarith [ht.2]⟩
      }
    · refine Subset.trans ?_ hl.1
      cases d <;> {
        rintro _ ⟨t,ht,rfl⟩
        refine ⟨t,?_,by simp [pAdd,dirStep]; ring_nf⟩
        simp only [pAdd,dirStep] at ht
        push_cast at ht ⊢
        exact ⟨by linarith [ht.1],by linarith [ht.2]⟩
      }
private lemma pathInt_double {f:ℂ → ℂ} {W:Set ℂ} (hf:ContinuousOn f W) {h:ℝ} (hh:0 < h)
    {p:ℤ × ℤ} {l:List GridDir} (hl:pathIn W h p l) :
    pathInt f (h / 2) (2 * p.1,2 * p.2) (pathDouble l) = pathInt f h p l:=by
  induction l generalizing p with
  | nil => rfl
  | cons d ds ih =>
    simp only [pathDouble,pathInt]
    have hstep:pAdd (pAdd (2 * p.1,2 * p.2) (dirStep d)) (dirStep d) =
        (2 * (pAdd p (dirStep d)).1,2 * (pAdd p (dirStep d)).2):=by
      cases d <;> (simp [pAdd,dirStep]; omega)
    rw [hstep,ih hl.2,← add_assoc]
    congr 1
    cases d with
    | right =>
      simp only [stepInt,pAdd,dirStep]
      have ha:((2 * p.1:ℤ):ℝ) * (h / 2) = (p.1:ℝ) * h:=by push_cast; ring
      have hb:((2 * p.1 + 1:ℤ):ℝ) * (h / 2) = ((p.1:ℝ) + 1 / 2) * h:=by push_cast; ring
      have hc:((2 * p.1 + 1 + 1:ℤ):ℝ) * (h / 2) = ((p.1 + 1:ℤ):ℝ) * h:=by
        push_cast; ring
      have hy:((2 * p.2:ℤ):ℝ) * (h / 2) = (p.2:ℝ) * h:=by push_cast; ring
      have hy':((2 * p.2 + 0:ℤ):ℝ) * (h / 2) = (p.2:ℝ) * h:=by push_cast; ring
      rw [ha,hb,hc,hy,hy']
      have hcont:ContinuousOn (fun x:ℝ => f ((x:ℂ) + ((p.2:ℝ) * h:ℝ) * I))
          (Icc ((p.1:ℝ) * h) (((p.1 + 1:ℤ):ℝ) * h)) :=
        hf.comp (by fun_prop) (fun x hx => hl.1 ⟨x,hx,rfl⟩)
      have h1:IntervalIntegrable (fun x:ℝ => f ((x:ℂ) + ((p.2:ℝ) * h:ℝ) * I))
          volume ((p.1:ℝ) * h) (((p.1:ℝ) + 1 / 2) * h) :=
        (hcont.mono (by
          rw [Set.uIcc_of_le (by linarith)]
          exact Icc_subset_Icc_right (by push_cast; linarith))).intervalIntegrable
      have h2:IntervalIntegrable (fun x:ℝ => f ((x:ℂ) + ((p.2:ℝ) * h:ℝ) * I))
          volume (((p.1:ℝ) + 1 / 2) * h) (((p.1 + 1:ℤ):ℝ) * h) :=
        (hcont.mono (by
          rw [Set.uIcc_of_le (by push_cast; linarith)]
          exact Icc_subset_Icc_left (by linarith))).intervalIntegrable
      exact intervalIntegral.integral_add_adjacent_intervals h1 h2
    | left =>
      simp only [stepInt,pAdd,dirStep]
      have ha:((2 * p.1 + -1 - 1:ℤ):ℝ) * (h / 2) = ((p.1 - 1:ℤ):ℝ) * h:=by
        push_cast; ring
      have hb:((2 * p.1 + -1:ℤ):ℝ) * (h / 2) = ((p.1:ℝ) - 1 / 2) * h:=by
        push_cast; ring
      have hb':((2 * p.1 - 1:ℤ):ℝ) * (h / 2) = ((p.1:ℝ) - 1 / 2) * h:=by
        push_cast; ring
      have hc:((2 * p.1:ℤ):ℝ) * (h / 2) = (p.1:ℝ) * h:=by push_cast; ring
      have hy:((2 * p.2:ℤ):ℝ) * (h / 2) = (p.2:ℝ) * h:=by push_cast; ring
      have hy':((2 * p.2 + 0:ℤ):ℝ) * (h / 2) = (p.2:ℝ) * h:=by push_cast; ring
      rw [ha,hb,hb',hc,hy,hy']
      have hcont:ContinuousOn (fun x:ℝ => f ((x:ℂ) + ((p.2:ℝ) * h:ℝ) * I))
          (Icc (((p.1 - 1:ℤ):ℝ) * h) ((p.1:ℝ) * h)) :=
        hf.comp (by fun_prop) (fun x hx => hl.1 ⟨x,hx,rfl⟩)
      have h1:IntervalIntegrable (fun x:ℝ => f ((x:ℂ) + ((p.2:ℝ) * h:ℝ) * I))
          volume (((p.1 - 1:ℤ):ℝ) * h) (((p.1:ℝ) - 1 / 2) * h) :=
        (hcont.mono (by
          rw [Set.uIcc_of_le (by push_cast; linarith)]
          exact Icc_subset_Icc_right (by linarith))).intervalIntegrable
      have h2:IntervalIntegrable (fun x:ℝ => f ((x:ℂ) + ((p.2:ℝ) * h:ℝ) * I))
          volume (((p.1:ℝ) - 1 / 2) * h) ((p.1:ℝ) * h) :=
        (hcont.mono (by
          rw [Set.uIcc_of_le (by linarith)]
          exact Icc_subset_Icc_left (by push_cast; linarith))).intervalIntegrable
      rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2]; ring
    | up =>
      simp only [stepInt,pAdd,dirStep]
      have ha:((2 * p.2:ℤ):ℝ) * (h / 2) = (p.2:ℝ) * h:=by push_cast; ring
      have hb:((2 * p.2 + 1:ℤ):ℝ) * (h / 2) = ((p.2:ℝ) + 1 / 2) * h:=by push_cast; ring
      have hc:((2 * p.2 + 1 + 1:ℤ):ℝ) * (h / 2) = ((p.2 + 1:ℤ):ℝ) * h:=by
        push_cast; ring
      have hx:((2 * p.1:ℤ):ℝ) * (h / 2) = (p.1:ℝ) * h:=by push_cast; ring
      have hx':((2 * p.1 + 0:ℤ):ℝ) * (h / 2) = (p.1:ℝ) * h:=by push_cast; ring
      rw [ha,hb,hc,hx,hx',← mul_add]
      congr 1
      have hcont:ContinuousOn (fun y:ℝ => f (((p.1:ℝ) * h:ℝ) + (y:ℂ) * I))
          (Icc ((p.2:ℝ) * h) (((p.2 + 1:ℤ):ℝ) * h)) :=
        hf.comp (by fun_prop) (fun y hy => hl.1 ⟨y,hy,rfl⟩)
      have h1:IntervalIntegrable (fun y:ℝ => f (((p.1:ℝ) * h:ℝ) + (y:ℂ) * I))
          volume ((p.2:ℝ) * h) (((p.2:ℝ) + 1 / 2) * h) :=
        (hcont.mono (by
          rw [Set.uIcc_of_le (by linarith)]
          exact Icc_subset_Icc_right (by push_cast; linarith))).intervalIntegrable
      have h2:IntervalIntegrable (fun y:ℝ => f (((p.1:ℝ) * h:ℝ) + (y:ℂ) * I))
          volume (((p.2:ℝ) + 1 / 2) * h) (((p.2 + 1:ℤ):ℝ) * h) :=
        (hcont.mono (by
          rw [Set.uIcc_of_le (by push_cast; linarith)]
          exact Icc_subset_Icc_left (by linarith))).intervalIntegrable
      exact intervalIntegral.integral_add_adjacent_intervals h1 h2
    | down =>
      simp only [stepInt,pAdd,dirStep]
      have ha:((2 * p.2 + -1 - 1:ℤ):ℝ) * (h / 2) = ((p.2 - 1:ℤ):ℝ) * h:=by
        push_cast; ring
      have hb:((2 * p.2 + -1:ℤ):ℝ) * (h / 2) = ((p.2:ℝ) - 1 / 2) * h:=by
        push_cast; ring
      have hb':((2 * p.2 - 1:ℤ):ℝ) * (h / 2) = ((p.2:ℝ) - 1 / 2) * h:=by
        push_cast; ring
      have hc:((2 * p.2:ℤ):ℝ) * (h / 2) = (p.2:ℝ) * h:=by push_cast; ring
      have hx:((2 * p.1:ℤ):ℝ) * (h / 2) = (p.1:ℝ) * h:=by push_cast; ring
      have hx':((2 * p.1 + 0:ℤ):ℝ) * (h / 2) = (p.1:ℝ) * h:=by push_cast; ring
      rw [ha,hb,hb',hc,hx,hx']
      have hcont:ContinuousOn (fun y:ℝ => f (((p.1:ℝ) * h:ℝ) + (y:ℂ) * I))
          (Icc (((p.2 - 1:ℤ):ℝ) * h) ((p.2:ℝ) * h)) :=
        hf.comp (by fun_prop) (fun y hy => hl.1 ⟨y,hy,rfl⟩)
      have h1:IntervalIntegrable (fun y:ℝ => f (((p.1:ℝ) * h:ℝ) + (y:ℂ) * I))
          volume (((p.2 - 1:ℤ):ℝ) * h) (((p.2:ℝ) - 1 / 2) * h) :=
        (hcont.mono (by
          rw [Set.uIcc_of_le (by push_cast; linarith)]
          exact Icc_subset_Icc_right (by linarith))).intervalIntegrable
      have h2:IntervalIntegrable (fun y:ℝ => f (((p.1:ℝ) * h:ℝ) + (y:ℂ) * I))
          volume (((p.2:ℝ) - 1 / 2) * h) ((p.2:ℝ) * h) :=
        (hcont.mono (by
          rw [Set.uIcc_of_le (by linarith)]
          exact Icc_subset_Icc_left (by push_cast; linarith))).intervalIntegrable
      have:=intervalIntegral.integral_add_adjacent_intervals h1 h2
      linear_combination -I * this
private lemma pathInt_eq_sum_mult (f:ℂ → ℂ) (h:ℝ) (p:ℤ × ℤ) (l:List GridDir)
    (N:ℕ) (hsupp:∀ q,hMult p l q ≠ 0 ∨ vMult p l q ≠ 0 →
      q ∈ Finset.Icc (-(N:ℤ)) N ×ˢ Finset.Icc (-(N:ℤ)) N) :
    pathInt f h p l =
      ∑ q ∈ Finset.Icc (-(N:ℤ)) N ×ˢ Finset.Icc (-(N:ℤ)) N,
        ((hMult p l q:ℂ) * (∫ x in ((q.1:ℝ) * h)..(((q.1 + 1:ℤ):ℝ) * h),
            f ((x:ℂ) + ((q.2:ℝ) * h:ℝ) * I)) +
         (vMult p l q:ℂ) * (I * ∫ y in ((q.2:ℝ) * h)..(((q.2 + 1:ℤ):ℝ) * h),
            f (((q.1:ℝ) * h:ℝ) + (y:ℂ) * I))):=by
  let B:=Finset.Icc (-(N:ℤ)) N ×ˢ Finset.Icc (-(N:ℤ)) N
  suffices ∀ (S:Finset (ℤ × ℤ)) (p:ℤ × ℤ) (l:List GridDir),
      (∀ q,q ∉ S → hMult p l q = 0 ∧ vMult p l q = 0) →
      pathInt f h p l = ∑ q ∈ S,
        ((hMult p l q:ℂ) * (∫ x in ((q.1:ℝ) * h)..(((q.1 + 1:ℤ):ℝ) * h),
            f ((x:ℂ) + ((q.2:ℝ) * h:ℝ) * I)) +
         (vMult p l q:ℂ) * (I * ∫ y in ((q.2:ℝ) * h)..(((q.2 + 1:ℤ):ℝ) * h),
            f (((q.1:ℝ) * h:ℝ) + (y:ℂ) * I))) by
    refine this B p l fun q hq => ?_
    exact ⟨by by_contra h1; exact hq (hsupp q (Or.inl h1)),
           by by_contra h2; exact hq (hsupp q (Or.inr h2))⟩
  clear hsupp p l
  intro S p l
  induction l generalizing p S with
  | nil => intro _; simp [pathInt,hMult,vMult]
  | cons d ds ih =>
    intro hS
    let q₀:ℤ × ℤ:=match d with
      | .right => p | .left => (p.1 - 1,p.2) | .up => p | .down => (p.1,p.2 - 1)
    let S':=insert q₀ S
    have hsum_eq:∀ (hm vm:ℤ × ℤ → ℤ),(∀ q,q ∉ S → hm q = 0 ∧ vm q = 0) →
        ∑ q ∈ S,((hm q:ℂ) * (∫ x in ((q.1:ℝ) * h)..(((q.1 + 1:ℤ):ℝ) * h),
            f ((x:ℂ) + ((q.2:ℝ) * h:ℝ) * I)) +
          (vm q:ℂ) * (I * ∫ y in ((q.2:ℝ) * h)..(((q.2 + 1:ℤ):ℝ) * h),
            f (((q.1:ℝ) * h:ℝ) + (y:ℂ) * I))) =
        ∑ q ∈ S',((hm q:ℂ) * (∫ x in ((q.1:ℝ) * h)..(((q.1 + 1:ℤ):ℝ) * h),
            f ((x:ℂ) + ((q.2:ℝ) * h:ℝ) * I)) +
          (vm q:ℂ) * (I * ∫ y in ((q.2:ℝ) * h)..(((q.2 + 1:ℤ):ℝ) * h),
            f (((q.1:ℝ) * h:ℝ) + (y:ℂ) * I))):=by
      intro hm vm h0
      refine Finset.sum_subset (Finset.subset_insert q₀ S) fun q _ hq => ?_
      rw [(h0 q hq).1,(h0 q hq).2]; simp
    rw [hsum_eq _ _ hS,pathInt,ih S' (pAdd p (dirStep d)) fun q hq => by
      have hqS:q ∉ S:=fun hm => hq (Finset.mem_insert_of_mem hm)
      have hqq:q ≠ q₀:=fun he => hq (he ▸ Finset.mem_insert_self q₀ S)
      have ⟨hh0,hv0⟩:=hS q hqS
      cases d <;> (simp [q₀,hMult,vMult,Ne.symm hqq] at hh0 hv0 hqq ⊢; exact ⟨hh0,hv0⟩)]
    have hq₀:q₀ ∈ S':=Finset.mem_insert_self q₀ S
    have hite1:∀ (r:ℤ × ℤ) (hr:r ∈ S') (g:ℤ × ℤ → ℂ),
        ∑ q ∈ S',((if r = q then (1:ℤ) else 0:ℤ):ℂ) * g q = g r:=fun r hr g => by
      simp [hr]
    have hiten:∀ (r:ℤ × ℤ) (hr:r ∈ S') (g:ℤ × ℤ → ℂ),
        ∑ q ∈ S',((if r = q then (-1:ℤ) else 0:ℤ):ℂ) * g q = -g r:=fun r hr g => by
      simp [hr]
    cases d
    · simp only [hMult,vMult,stepInt,Int.cast_add,add_mul,Finset.sum_add_distrib]
      rw [hite1 p hq₀]; simp only [Int.cast_zero,zero_mul,Finset.sum_const_zero]; ring
    · simp only [hMult,vMult,stepInt,Int.cast_add,add_mul,Finset.sum_add_distrib]
      rw [hiten (p.1 - 1,p.2) hq₀]
      dsimp only
      have hsc:((p.1 - 1:ℤ):ℝ) * h + (1:ℤ) * h = (p.1:ℝ) * h:=by push_cast; ring
      rw [hsc]; simp only [Int.cast_zero,zero_mul,Finset.sum_const_zero]; ring
    · simp only [hMult,vMult,stepInt,Int.cast_add,add_mul,Finset.sum_add_distrib]
      rw [hite1 p hq₀]; simp only [Int.cast_zero,zero_mul,Finset.sum_const_zero]; ring
    · simp only [hMult,vMult,stepInt,Int.cast_add,add_mul,Finset.sum_add_distrib]
      rw [hiten (p.1,p.2 - 1) hq₀]
      dsimp only
      have hsc:((p.2 - 1:ℤ):ℝ) * h + (1:ℤ) * h = (p.2:ℝ) * h:=by push_cast; ring
      rw [hsc]; simp only [Int.cast_zero,zero_mul,Finset.sum_const_zero]; ring
private lemma stepInt_diff_horiz (h:ℝ) (hh:0 < h) (p q:ℤ × ℤ) (d:GridDir) :
    let w₁:=cPt h q
    let w₂:=cPt h (q.1,q.2 - 1)
    let F:ℂ → ℂ:=fun z => Complex.log ((z - w₁) / (z - w₂))
    stepInt (fun z => (z - w₁)⁻¹) h p d - stepInt (fun z => (z - w₂)⁻¹) h p d =
      F (gPt h (pAdd p (dirStep d))) - F (gPt h p) +
        (match d with
          | .right => if p = q then 1 else 0
          | .left => if (p.1 - 1,p.2) = q then -1 else 0
          | _ => (0:ℤ)) * (2 * Real.pi * I):=by
  intro w₁ w₂ F
  have hw_re:w₁.re = ((q.1:ℝ) + 1 / 2) * h ∧ w₂.re = ((q.1:ℝ) + 1 / 2) * h:=by
    simp [w₁,w₂,cPt]
  have hw_im:w₁.im = ((q.2:ℝ) + 1 / 2) * h ∧ w₂.im = ((q.2:ℝ) - 1 / 2) * h:=by
    refine ⟨by simp [w₁,cPt],by simp only [w₂,cPt,Complex.add_im,Complex.ofReal_im,
      Complex.mul_im,Complex.ofReal_re,Complex.I_im,Complex.I_re,mul_one,mul_zero,
      add_zero,zero_add,Int.cast_sub,Int.cast_one]; ring⟩
  have hslit':∀ z:ℂ,(z.re ≠ ((q.1:ℝ) + 1 / 2) * h ∨
      z.im < ((q.2:ℝ) - 1 / 2) * h ∨ ((q.2:ℝ) + 1 / 2) * h < z.im) →
      (z - w₁) / (z - w₂) ∈ Complex.slitPlane ∧ z - w₁ ≠ 0 ∧ z - w₂ ≠ 0:=by
    intro z hz
    have h1:z - w₁ ≠ 0:=sub_ne_zero.mpr fun he => by
      subst he; rcases hz with hr | hi | hi
      · exact hr hw_re.1
      · linarith [hw_im.1]
      · linarith [hw_im.1]
    have h2:z - w₂ ≠ 0:=sub_ne_zero.mpr fun he => by
      subst he; rcases hz with hr | hi | hi
      · exact hr hw_re.2
      · linarith [hw_im.2]
      · linarith [hw_im.2]
    refine ⟨Complex.mem_slitPlane_iff.mpr ?_,h1,h2⟩
    have hns:0 < Complex.normSq (z - w₂):=Complex.normSq_pos.mpr h2
    rcases hz with hre | him | him
    · right
      rw [Complex.div_im]
      have hnum:(z - w₁).im * (z - w₂).re / Complex.normSq (z - w₂) -
          (z - w₁).re * (z - w₂).im / Complex.normSq (z - w₂) =
          (z.re - ((q.1:ℝ) + 1 / 2) * h) * (-h) / Complex.normSq (z - w₂):=by
        rw [← sub_div]; congr 1
        simp only [Complex.sub_re,Complex.sub_im,hw_re.1,hw_re.2,hw_im.1,hw_im.2]; ring
      rw [hnum]
      exact div_ne_zero (mul_ne_zero (sub_ne_zero.mpr hre) (neg_ne_zero.mpr hh.ne')) hns.ne'
    · left
      rw [Complex.div_re,← add_div]
      refine div_pos ?_ hns
      simp only [Complex.sub_re,Complex.sub_im,hw_re.1,hw_re.2,hw_im.1,hw_im.2]
      have:(z.im - ((q.2:ℝ) + 1 / 2) * h) * (z.im - ((q.2:ℝ) - 1 / 2) * h) > 0 :=
        mul_pos_of_neg_of_neg (by linarith) (by linarith)
      nlinarith [sq_nonneg (z.re - ((q.1:ℝ) + 1 / 2) * h)]
    · left
      rw [Complex.div_re,← add_div]
      refine div_pos ?_ hns
      simp only [Complex.sub_re,Complex.sub_im,hw_re.1,hw_re.2,hw_im.1,hw_im.2]
      have:(z.im - ((q.2:ℝ) + 1 / 2) * h) * (z.im - ((q.2:ℝ) - 1 / 2) * h) > 0 :=
        mul_pos (by linarith) (by linarith)
      nlinarith [sq_nonneg (z.re - ((q.1:ℝ) + 1 / 2) * h)]
  have hFderiv:∀ z:ℂ,(z.re ≠ ((q.1:ℝ) + 1 / 2) * h ∨
      z.im < ((q.2:ℝ) - 1 / 2) * h ∨ ((q.2:ℝ) + 1 / 2) * h < z.im) →
      HasDerivAt F ((z - w₁)⁻¹ - (z - w₂)⁻¹) z:=by
    intro z hz
    obtain ⟨hs,h1,h2⟩:=hslit' z hz
    have hd:HasDerivAt (fun u:ℂ => (u - w₁) / (u - w₂))
        ((1 * (z - w₂) - (z - w₁) * 1) / (z - w₂) ^ 2) z :=
      ((hasDerivAt_id z).sub_const w₁).div ((hasDerivAt_id z).sub_const w₂) h2
    have hlog:=(Complex.hasDerivAt_log hs).comp z hd
    have hdeq:((z - w₁) / (z - w₂))⁻¹ *
        ((1 * (z - w₂) - (z - w₁) * 1) / (z - w₂) ^ 2) =
        (z - w₁)⁻¹ - (z - w₂)⁻¹:=by field_simp [h1,h2]
    rwa [hdeq] at hlog
  have hint_inv:∀ (w:ℂ) (γ:ℝ → ℂ) (a b:ℝ),Continuous γ →
      (∀ t ∈ Set.uIcc a b,γ t - w ≠ 0) →
      IntervalIntegrable (fun t => (γ t - w)⁻¹) volume a b:=fun w γ a b hγ hne =>
    (ContinuousOn.intervalIntegrable fun t ht =>
      ((hγ.sub continuous_const).continuousAt.inv₀ (hne t ht)).continuousWithinAt)
  have hhoriz_nc:∀ (i j:ℤ),(i,j) ≠ q →
      (∫ x in ((i:ℝ) * h)..(((i + 1:ℤ):ℝ) * h),
        (((x:ℂ) + ((j:ℝ) * h:ℝ) * I - w₁)⁻¹)) -
      (∫ x in ((i:ℝ) * h)..(((i + 1:ℤ):ℝ) * h),
        (((x:ℂ) + ((j:ℝ) * h:ℝ) * I - w₂)⁻¹)) =
      F (gPt h (i + 1,j)) - F (gPt h (i,j)):=by
    intro i j hne
    have hle:(i:ℝ) * h ≤ ((i + 1:ℤ):ℝ) * h:=by push_cast; linarith
    have hcond:∀ x ∈ Icc ((i:ℝ) * h) (((i + 1:ℤ):ℝ) * h),
        let z:ℂ:=(x:ℂ) + ((j:ℝ) * h:ℝ) * I
        z.re ≠ ((q.1:ℝ) + 1 / 2) * h ∨ z.im < ((q.2:ℝ) - 1 / 2) * h ∨
          ((q.2:ℝ) + 1 / 2) * h < z.im:=by
      intro x hx
      by_cases hj:j = q.2
      · have hi:i ≠ q.1:=fun hi => hne (Prod.ext hi hj)
        left
        have hre:((x:ℂ) + ((j:ℝ) * h:ℝ) * I).re = x:=by simp
        rw [hre]
        rcases lt_or_gt_of_ne hi with hlt | hgt
        · have:(i:ℝ) + 1 ≤ q.1:=by exact_mod_cast Int.add_one_le_iff.mpr hlt
          push_cast at hx; nlinarith [hx.2]
        · have:(q.1:ℝ) + 1 ≤ i:=by exact_mod_cast Int.add_one_le_iff.mpr hgt
          nlinarith [hx.1]
      · right
        simp only [Complex.add_im,Complex.ofReal_im,Complex.mul_im,Complex.ofReal_re,
          Complex.I_im,mul_one,Complex.I_re,mul_zero,add_zero,zero_add]
        rcases lt_or_gt_of_ne hj with hlt | hgt
        · left
          have:(j:ℝ) + 1 ≤ q.2:=by exact_mod_cast Int.add_one_le_iff.mpr hlt
          nlinarith
        · right
          have:(q.2:ℝ) + 1 ≤ j:=by exact_mod_cast Int.add_one_le_iff.mpr hgt
          nlinarith
    have hi1:=hint_inv w₁ (fun x:ℝ => (x:ℂ) + ((j:ℝ) * h:ℝ) * I) _ _ (by fun_prop)
      (fun x hx => (hslit' _ (hcond x (by rwa [Set.uIcc_of_le hle] at hx))).2.1)
    have hi2:=hint_inv w₂ (fun x:ℝ => (x:ℂ) + ((j:ℝ) * h:ℝ) * I) _ _ (by fun_prop)
      (fun x hx => (hslit' _ (hcond x (by rwa [Set.uIcc_of_le hle] at hx))).2.2)
    rw [← intervalIntegral.integral_sub hi1 hi2]
    have hFd:∀ x ∈ Set.uIcc ((i:ℝ) * h) (((i + 1:ℤ):ℝ) * h),
        HasDerivAt (fun u:ℝ => F ((u:ℂ) + ((j:ℝ) * h:ℝ) * I))
          (((x:ℂ) + ((j:ℝ) * h:ℝ) * I - w₁)⁻¹ -
           ((x:ℂ) + ((j:ℝ) * h:ℝ) * I - w₂)⁻¹) x:=fun x hx => by
      rw [Set.uIcc_of_le hle] at hx
      have h1:HasDerivAt (fun u:ℝ => (u:ℂ) + ((j:ℝ) * h:ℝ) * I) 1 x:=by
        simpa using (hasDerivAt_id x).ofReal_comp.add_const (((j:ℝ) * h:ℝ) * I)
      have h2:=(hFderiv _ (hcond x hx)).comp x h1
      rw [mul_one] at h2; exact h2
    simpa [gPt] using intervalIntegral.integral_eq_sub_of_hasDerivAt hFd (hi1.sub hi2)
  have hhoriz_cr :
      (∫ x in ((q.1:ℝ) * h)..(((q.1 + 1:ℤ):ℝ) * h),
        (((x:ℂ) + ((q.2:ℝ) * h:ℝ) * I - w₁)⁻¹)) -
      (∫ x in ((q.1:ℝ) * h)..(((q.1 + 1:ℤ):ℝ) * h),
        (((x:ℂ) + ((q.2:ℝ) * h:ℝ) * I - w₂)⁻¹)) =
      F (gPt h (q.1 + 1,q.2)) - F (gPt h q) + 2 * Real.pi * I:=by
    have hp2:0 < h / 2:=half_pos hh
    have hlog_p2:Complex.log (((h / 2:ℝ):ℂ) + ((h / 2:ℝ):ℂ) * I) -
        Complex.log (((h / 2:ℝ):ℂ) + ((-(h / 2):ℝ):ℂ) * I) = (Real.pi / 2:ℝ) * I:=by
      apply Complex.ext
      · have hn:‖((h / 2:ℝ):ℂ) + ((h / 2:ℝ):ℂ) * I‖ =
            ‖((h / 2:ℝ):ℂ) + ((-(h / 2):ℝ):ℂ) * I‖:=by
          have hc:(starRingEnd ℂ) (((h / 2:ℝ):ℂ) + ((h / 2:ℝ):ℂ) * I) =
              ((h / 2:ℝ):ℂ) + ((-(h / 2):ℝ):ℂ) * I:=by
            rw [map_add,Complex.conj_ofReal,map_mul,Complex.conj_ofReal,Complex.conj_I]
            push_cast; ring
          rw [← hc,Complex.norm_conj]
        change (Complex.log (((h / 2:ℝ):ℂ) + ((h / 2:ℝ):ℂ) * I)).re -
          (Complex.log (((h / 2:ℝ):ℂ) + ((-(h / 2):ℝ):ℂ) * I)).re =
          (((Real.pi / 2:ℝ):ℂ) * I).re
        rw [Complex.log_re,Complex.log_re,hn,sub_self]; simp
      · rw [Complex.sub_im,Complex.log_im,Complex.log_im,arg_of_pos_re hp2 (h / 2),
          arg_of_pos_re hp2 (-(h / 2)),neg_div,div_self hp2.ne',Real.arctan_neg,
          Real.arctan_one]
        simp; ring
    have he1:(∫ x in ((q.1:ℝ) * h)..(((q.1 + 1:ℤ):ℝ) * h),
        (((x:ℂ) + ((q.2:ℝ) * h:ℝ) * I - w₁)⁻¹)) = (Real.pi / 2:ℝ) * I:=by
      let u:ℝ → ℂ:=fun x => ((h / 2:ℝ):ℂ) + ((x - ((q.1:ℝ) + 1 / 2) * h:ℝ):ℂ) * I
      have hus:∀ x:ℝ,u x ∈ Complex.slitPlane:=fun x =>
        Complex.mem_slitPlane_iff.mpr (Or.inl (by simp [u,hp2]))
      have hrew:∀ x:ℝ,((x:ℂ) + ((q.2:ℝ) * h:ℝ) * I - w₁) = (-I) * u x:=fun x => by
        apply Complex.ext <;> simp [u,w₁,cPt]; ring
      have hGd:∀ x ∈ Set.uIcc ((q.1:ℝ) * h) (((q.1 + 1:ℤ):ℝ) * h),
          HasDerivAt (fun s => Complex.log (u s))
            (((x:ℂ) + ((q.2:ℝ) * h:ℝ) * I - w₁)⁻¹) x:=fun x _ => by
        have h1:HasDerivAt u I x:=by
          have:=(((hasDerivAt_id x).sub_const (((q.1:ℝ) + 1 / 2) * h)).ofReal_comp.mul_const
            I).const_add ((h / 2:ℝ):ℂ)
          simpa [u] using this
        have h2:=(Complex.hasDerivAt_log (hus x)).comp x h1
        rwa [hrew x,mul_inv_rev,inv_neg,inv_I,neg_neg]
      have hne1:∀ s ∈ Set.uIcc ((q.1:ℝ) * h) (((q.1 + 1:ℤ):ℝ) * h),
          ((s:ℂ) + ((q.2:ℝ) * h:ℝ) * I) - w₁ ≠ 0:=fun s _ => by
        rw [hrew s]
        exact mul_ne_zero (neg_ne_zero.mpr I_ne_zero) (Complex.slitPlane_ne_zero (hus s))
      have hint:=hint_inv w₁ (fun x:ℝ => (x:ℂ) + ((q.2:ℝ) * h:ℝ) * I) _ _
        (by fun_prop) hne1
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hGd hint]
      have ha:((q.1 + 1:ℤ):ℝ) * h - ((q.1:ℝ) + 1 / 2) * h = h / 2:=by push_cast; ring
      have hb:(q.1:ℝ) * h - ((q.1:ℝ) + 1 / 2) * h = -(h / 2):=by ring
      simpa only [u,ha,hb] using hlog_p2
    have he2:(∫ x in ((q.1:ℝ) * h)..(((q.1 + 1:ℤ):ℝ) * h),
        (((x:ℂ) + ((q.2:ℝ) * h:ℝ) * I - w₂)⁻¹)) = -((Real.pi / 2:ℝ) * I):=by
      let v:ℝ → ℂ:=fun x => ((h / 2:ℝ):ℂ) + ((((q.1:ℝ) + 1 / 2) * h - x:ℝ):ℂ) * I
      have hvs:∀ x:ℝ,v x ∈ Complex.slitPlane:=fun x =>
        Complex.mem_slitPlane_iff.mpr (Or.inl (by simp [v,hp2]))
      have hrew:∀ x:ℝ,((x:ℂ) + ((q.2:ℝ) * h:ℝ) * I - w₂) = I * v x:=fun x => by
        apply Complex.ext <;> simp [v,w₂,cPt]; ring
      have hGd:∀ x ∈ Set.uIcc ((q.1:ℝ) * h) (((q.1 + 1:ℤ):ℝ) * h),
          HasDerivAt (fun s => Complex.log (v s))
            (((x:ℂ) + ((q.2:ℝ) * h:ℝ) * I - w₂)⁻¹) x:=fun x _ => by
        have h1:HasDerivAt v (-I) x:=by
          have:=(((hasDerivAt_id x).const_sub (((q.1:ℝ) + 1 / 2) * h)).ofReal_comp.mul_const
            I).const_add ((h / 2:ℝ):ℂ)
          simpa [v] using this
        have h2:=(Complex.hasDerivAt_log (hvs x)).comp x h1
        rwa [hrew x,mul_inv_rev,inv_I]
      have hne2:∀ s ∈ Set.uIcc ((q.1:ℝ) * h) (((q.1 + 1:ℤ):ℝ) * h),
          ((s:ℂ) + ((q.2:ℝ) * h:ℝ) * I) - w₂ ≠ 0:=fun s _ => by
        rw [hrew s]
        exact mul_ne_zero I_ne_zero (Complex.slitPlane_ne_zero (hvs s))
      have hint:=hint_inv w₂ (fun x:ℝ => (x:ℂ) + ((q.2:ℝ) * h:ℝ) * I) _ _
        (by fun_prop) hne2
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hGd hint]
      have ha:((q.1:ℝ) + 1 / 2) * h - ((q.1 + 1:ℤ):ℝ) * h = -(h / 2):=by push_cast; ring
      have hb:((q.1:ℝ) + 1 / 2) * h - (q.1:ℝ) * h = h / 2:=by ring
      simp only [v,ha,hb]
      linear_combination -hlog_p2
    have hr1:(gPt h (q.1 + 1,q.2) - w₁) / (gPt h (q.1 + 1,q.2) - w₂) = -I:=by
      have hn:gPt h (q.1 + 1,q.2) - w₁ = ((h / 2:ℝ):ℂ) * (1 - I):=by
        apply Complex.ext <;> (simp [gPt,w₁,cPt]; ring)
      have hd:gPt h (q.1 + 1,q.2) - w₂ = ((h / 2:ℝ):ℂ) * (1 + I):=by
        apply Complex.ext <;> (simp [gPt,w₂,cPt]; ring)
      have h1I:(1 + I:ℂ) ≠ 0:=fun hc => by
        have:=congrArg Complex.re hc; simp at this
      rw [hn,hd,mul_div_mul_left _ _ (Complex.ofReal_ne_zero.mpr (half_pos hh).ne'),
        div_eq_iff h1I]
      linear_combination Complex.I_mul_I
    have hr0:(gPt h q - w₁) / (gPt h q - w₂) = I:=by
      have hn:gPt h q - w₁ = ((h / 2:ℝ):ℂ) * (-1 - I):=by
        apply Complex.ext <;> (simp [gPt,w₁,cPt]; ring)
      have hd:gPt h q - w₂ = ((h / 2:ℝ):ℂ) * (-1 + I):=by
        apply Complex.ext <;> (simp [gPt,w₂,cPt]; ring)
      have h1I:(-1 + I:ℂ) ≠ 0:=fun hc => by
        have:=congrArg Complex.im hc; simp at this
      rw [hn,hd,mul_div_mul_left _ _ (Complex.ofReal_ne_zero.mpr (half_pos hh).ne'),
        div_eq_iff h1I]
      linear_combination -Complex.I_mul_I
    have hlogI:Complex.log I = (Real.pi / 2:ℝ) * I:=by
      apply Complex.ext <;> simp [Complex.log_re,Complex.log_im,Complex.arg_I]
    have hlognI:Complex.log (-I) = -((Real.pi / 2:ℝ) * I):=by
      apply Complex.ext <;> simp [Complex.log_re,Complex.log_im,Complex.arg_neg_I]
    simp only [F,he1,he2,hr1,hr0,hlogI,hlognI]
    push_cast; ring
  have hvert_nc:∀ (i j:ℤ),
      I * (∫ y in ((j:ℝ) * h)..(((j + 1:ℤ):ℝ) * h),
        ((((i:ℝ) * h:ℝ) + (y:ℂ) * I - w₁)⁻¹)) -
      I * (∫ y in ((j:ℝ) * h)..(((j + 1:ℤ):ℝ) * h),
        ((((i:ℝ) * h:ℝ) + (y:ℂ) * I - w₂)⁻¹)) =
      F (gPt h (i,j + 1)) - F (gPt h (i,j)):=by
    intro i j
    have hne_re:(i:ℝ) * h ≠ ((q.1:ℝ) + 1 / 2) * h:=fun he => by
      have:(i:ℝ) = (q.1:ℝ) + 1 / 2:=mul_right_cancel₀ hh.ne' he
      have:(2 * i:ℤ) = 2 * q.1 + 1:=by
        exact_mod_cast (show (2:ℝ) * i = 2 * q.1 + 1 by linarith)
      omega
    have hcond:∀ y:ℝ,(((i:ℝ) * h:ℝ) + (y:ℂ) * I).re ≠ ((q.1:ℝ) + 1 / 2) * h :=
      fun y => by simpa using hne_re
    have hi1:=hint_inv w₁ (fun y:ℝ => ((i:ℝ) * h:ℝ) + (y:ℂ) * I)
      ((j:ℝ) * h) (((j + 1:ℤ):ℝ) * h) (by fun_prop)
      (fun y _ => (hslit' _ (Or.inl (hcond y))).2.1)
    have hi2:=hint_inv w₂ (fun y:ℝ => ((i:ℝ) * h:ℝ) + (y:ℂ) * I)
      ((j:ℝ) * h) (((j + 1:ℤ):ℝ) * h) (by fun_prop)
      (fun y _ => (hslit' _ (Or.inl (hcond y))).2.2)
    rw [← mul_sub,← intervalIntegral.integral_sub hi1 hi2]
    have hFd:∀ y ∈ Set.uIcc ((j:ℝ) * h) (((j + 1:ℤ):ℝ) * h),
        HasDerivAt (fun u:ℝ => (-I) * F (((i:ℝ) * h:ℝ) + (u:ℂ) * I))
          ((((i:ℝ) * h:ℝ) + (y:ℂ) * I - w₁)⁻¹ -
           (((i:ℝ) * h:ℝ) + (y:ℂ) * I - w₂)⁻¹) y:=fun y _ => by
      have h1:HasDerivAt (fun u:ℝ => ((i:ℝ) * h:ℝ) + (u:ℂ) * I) I y:=by
        simpa using ((hasDerivAt_id y).ofReal_comp.mul_const I).const_add (((i:ℝ) * h:ℝ):ℂ)
      have h2:=((hFderiv _ (Or.inl (hcond y))).comp y h1).const_mul (-I)
      have he:-I * ((((i:ℝ) * h:ℝ) + (y:ℂ) * I - w₁)⁻¹ -
          (((i:ℝ) * h:ℝ) + (y:ℂ) * I - w₂)⁻¹) * I =
          (((i:ℝ) * h:ℝ) + (y:ℂ) * I - w₁)⁻¹ -
          (((i:ℝ) * h:ℝ) + (y:ℂ) * I - w₂)⁻¹:=by
        linear_combination -((((i:ℝ) * h:ℝ) + (y:ℂ) * I - w₁)⁻¹ -
          (((i:ℝ) * h:ℝ) + (y:ℂ) * I - w₂)⁻¹) * Complex.I_mul_I
      rw [← mul_assoc] at h2; rwa [he] at h2
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hFd (hi1.sub hi2)]
    simp only [gPt]
    linear_combination -(F (((i:ℝ) * h:ℝ) + (((j + 1:ℤ):ℝ) * h:ℝ) * I) -
      F (((i:ℝ) * h:ℝ) + ((j:ℝ) * h:ℝ) * I)) * Complex.I_mul_I
  cases d with
  | right =>
    simp only [stepInt,pAdd,dirStep,add_zero]
    by_cases hpq:p = q
    · subst hpq; simpa using hhoriz_cr
    · simpa [hpq] using hhoriz_nc p.1 p.2 hpq
  | left =>
    simp only [stepInt,pAdd,dirStep,add_zero,← sub_eq_add_neg]
    by_cases hpq:(p.1 - 1,p.2) = q
    · simp only [ite_eq_left hpq]
      have hcr:=hhoriz_cr
      rw [← hpq] at hcr
      dsimp only at hcr
      rw [sub_add_cancel,show (p.1,p.2) = p from Prod.mk.eta] at hcr
      linear_combination -hcr
    · simp only [ite_eq_right hpq,zero_mul,add_zero]
      have hnc:=hhoriz_nc (p.1 - 1) p.2 hpq
      rw [sub_add_cancel,show (p.1,p.2) = p from Prod.mk.eta] at hnc
      linear_combination -hnc
  | up =>
    simpa only [stepInt,pAdd,dirStep,zero_add,Int.cast_zero,zero_mul,
      add_zero] using hvert_nc p.1 p.2
  | down =>
    dsimp only [stepInt,pAdd,dirStep]
    rw [add_zero,← sub_eq_add_neg,Int.cast_zero,zero_mul,add_zero]
    have hnc:=hvert_nc p.1 (p.2 - 1)
    rw [sub_add_cancel,show (p.1,p.2) = p from Prod.mk.eta] at hnc
    linear_combination -hnc
private def rotDir:GridDir → GridDir
  | .right => .down | .down => .left | .left => .up | .up => .right
private lemma stepInt_rot (h:ℝ) (p:ℤ × ℤ) (d:GridDir) (w:ℂ) :
    stepInt (fun z => (z - (-I) * w)⁻¹) h (p.2,-p.1) (rotDir d) =
      stepInt (fun z => (z - w)⁻¹) h p d:=by
  have hfactor:∀ a b:ℝ,((a:ℂ) + (b:ℂ) * I - (-I) * w)⁻¹ =
      I * (((-b:ℝ):ℂ) + (a:ℂ) * I - w)⁻¹:=fun a b => by
    have:(a:ℂ) + (b:ℂ) * I - (-I) * w = (-I) * (((-b:ℝ):ℂ) + (a:ℂ) * I - w):=by
      apply Complex.ext <;> (simp; ring)
    rw [this,mul_inv_rev,inv_neg,inv_I,neg_neg,mul_comm]
  cases d with
  | up =>
    simp only [rotDir,stepInt,hfactor,intervalIntegral.integral_const_mul]
    congr 1; push_cast; congr 2; ext y; simp
  | down =>
    simp only [rotDir,stepInt,hfactor,intervalIntegral.integral_const_mul]
    congr 2; push_cast; congr 2; ext y; simp
  | right =>
    simp only [rotDir,stepInt,hfactor,intervalIntegral.integral_const_mul]
    have hmul:∀ z:ℂ,-(I * (I * z)) = z:=fun z => by linear_combination -z * Complex.I_mul_I
    rw [hmul]
    have:=intervalIntegral.integral_comp_neg
      (fun x:ℝ => ((x:ℂ) + ((p.2:ℝ) * h:ℝ) * I - w)⁻¹)
      (a:=((-p.1 - 1:ℤ):ℝ) * h) (b:=((-p.1:ℤ):ℝ) * h)
    convert this using 2 <;> (push_cast; ring)
  | left =>
    simp only [rotDir,stepInt,hfactor,intervalIntegral.integral_const_mul]
    have hmul:∀ z:ℂ,I * (I * z) = -z:=fun z => by linear_combination z * Complex.I_mul_I
    rw [hmul]; congr 1
    have:=intervalIntegral.integral_comp_neg
      (fun x:ℝ => ((x:ℂ) + ((p.2:ℝ) * h:ℝ) * I - w)⁻¹)
      (a:=((-p.1:ℤ):ℝ) * h) (b:=((-p.1 + 1:ℤ):ℝ) * h)
    convert this using 2 <;> (push_cast; ring)
private lemma loopWind_jump_horiz (h:ℝ) (hh:0 < h) (p:ℤ × ℤ) (l:List GridDir)
    (hclosed:pathEnd p l = p) (q:ℤ × ℤ) :
    pathInt (fun z => (z - cPt h q)⁻¹) h p l -
      pathInt (fun z => (z - cPt h (q.1,q.2 - 1))⁻¹) h p l =
      (hMult p l q:ℂ) * (2 * Real.pi * I):=by
  let F:ℂ → ℂ:=fun z => Complex.log ((z - cPt h q) / (z - cPt h (q.1,q.2 - 1)))
  suffices ∀ (r:ℤ × ℤ) (m:List GridDir),
      pathInt (fun z => (z - cPt h q)⁻¹) h r m -
        pathInt (fun z => (z - cPt h (q.1,q.2 - 1))⁻¹) h r m =
        F (gPt h (pathEnd r m)) - F (gPt h r) + (hMult r m q:ℂ) * (2 * Real.pi * I) by
    simpa [hclosed] using this p l
  intro r m
  induction m generalizing r with
  | nil => simp [pathInt,pathEnd,hMult]
  | cons d ds ih =>
    simp only [pathInt,pathEnd,hMult,Int.cast_add]
    have hs:=stepInt_diff_horiz h hh r q d
    have hi:=ih (pAdd r (dirStep d))
    dsimp only at hs
    calc stepInt (fun z => (z - cPt h q)⁻¹) h r d +
            pathInt (fun z => (z - cPt h q)⁻¹) h (pAdd r (dirStep d)) ds -
          (stepInt (fun z => (z - cPt h (q.1,q.2 - 1))⁻¹) h r d +
            pathInt (fun z => (z - cPt h (q.1,q.2 - 1))⁻¹) h (pAdd r (dirStep d)) ds)
        = (stepInt (fun z => (z - cPt h q)⁻¹) h r d -
            stepInt (fun z => (z - cPt h (q.1,q.2 - 1))⁻¹) h r d) +
          (pathInt (fun z => (z - cPt h q)⁻¹) h (pAdd r (dirStep d)) ds -
            pathInt (fun z => (z - cPt h (q.1,q.2 - 1))⁻¹) h (pAdd r (dirStep d)) ds):=by ring
      _ = _:=by
        rw [hs,hi]
        cases d
        · by_cases h0:r = q <;> (simp [h0]; ring)
        · by_cases h0:(r.1 - 1,r.2) = q <;> (simp [h0]; ring)
        · simp; ring
        · simp; ring
private lemma loopWind_jump_vert (h:ℝ) (hh:0 < h) (p:ℤ × ℤ) (l:List GridDir)
    (hclosed:pathEnd p l = p) (q:ℤ × ℤ) :
    pathInt (fun z => (z - cPt h (q.1 - 1,q.2))⁻¹) h p l -
      pathInt (fun z => (z - cPt h q)⁻¹) h p l =
      (vMult p l q:ℂ) * (2 * Real.pi * I):=by
  let rotPt:ℤ × ℤ → ℤ × ℤ:=fun r => (r.2,-r.1)
  have hrot_step:∀ r d,pAdd (rotPt r) (dirStep (rotDir d)) = rotPt (pAdd r (dirStep d)):=by
    intro r d; cases d <;> simp [rotPt,pAdd,dirStep,rotDir] <;> omega
  have hrot_end:∀ r m,pathEnd (rotPt r) (m.map rotDir) = rotPt (pathEnd r m):=by
    intro r m; induction m generalizing r with
    | nil => rfl
    | cons d ds ih => simp [pathEnd,hrot_step,ih]
  have hrot_int:∀ r m w,pathInt (fun z => (z - (-I) * w)⁻¹) h (rotPt r) (m.map rotDir) =
      pathInt (fun z => (z - w)⁻¹) h r m:=by
    intro r m w; induction m generalizing r with
    | nil => rfl
    | cons d ds ih =>
      simp only [List.map_cons,pathInt,hrot_step,ih]; rw [stepInt_rot]
  have hrot_mult:∀ r m,hMult (rotPt r) (m.map rotDir) (q.2,-q.1) = vMult r m q:=by
    intro r m; induction m generalizing r with
    | nil => rfl
    | cons d ds ih =>
      have h1:(rotPt r = (q.2,-q.1)) ↔ (r = q):=by
        simp [rotPt,Prod.ext_iff]; omega
      have h2:(((rotPt r).1 - 1,(rotPt r).2) = (q.2,-q.1)) ↔ ((r.1,r.2 - 1) = q):=by
        simp [rotPt,Prod.ext_iff]; omega
      cases d
      · change 0 + hMult (pAdd (rotPt r) (dirStep (rotDir .right))) _ _ = 0 + vMult _ _ _
        rw [hrot_step,ih]
      · change 0 + hMult (pAdd (rotPt r) (dirStep (rotDir .left))) _ _ = 0 + vMult _ _ _
        rw [hrot_step,ih]
      · change (if rotPt r = (q.2,-q.1) then 1 else 0) +
          hMult (pAdd (rotPt r) (dirStep (rotDir .up))) _ _ =
          (if r = q then 1 else 0) + vMult _ _ _
        rw [hrot_step,ih]
        by_cases h0:r = q
        · rw [ite_eq_left (h1.mpr h0),ite_eq_left h0]
        · rw [ite_eq_right (fun hh => h0 (h1.mp hh)),ite_eq_right h0]
      · change (if ((rotPt r).1 - 1,(rotPt r).2) = (q.2,-q.1) then -1 else 0) +
          hMult (pAdd (rotPt r) (dirStep (rotDir .down))) _ _ =
          (if (r.1,r.2 - 1) = q then -1 else 0) + vMult _ _ _
        rw [hrot_step,ih]
        by_cases h0:(r.1,r.2 - 1) = q
        · rw [ite_eq_left (h2.mpr h0),ite_eq_left h0]
        · rw [ite_eq_right (fun hh => h0 (h2.mp hh)),ite_eq_right h0]
  have hc1:(-I) * cPt h (q.1 - 1,q.2) = cPt h (q.2,-q.1):=by
    apply Complex.ext <;> simp [cPt]; ring
  have hc2:(-I) * cPt h q = cPt h (q.2,-q.1 - 1):=by
    apply Complex.ext <;> simp [cPt]; ring
  rw [← hrot_int p l (cPt h (q.1 - 1,q.2)),← hrot_int p l (cPt h q),hc1,hc2,
    loopWind_jump_horiz h hh (rotPt p) (l.map rotDir) (by rw [hrot_end,hclosed]) (q.2,-q.1),
    hrot_mult]
private def pathSupp (h:ℝ):ℤ × ℤ → List GridDir → Set ℂ
  | r,[] => {gPt h r}
  | r,d :: ds => edgeSet h r d ∪ pathSupp h (pAdd r (dirStep d)) ds
private lemma edge_start_mem (h:ℝ) (hh:0 < h) (r:ℤ × ℤ) (d:GridDir) :
    gPt h r ∈ edgeSet h r d:=by
  cases d
  · exact ⟨(r.1:ℝ) * h,⟨le_rfl,by push_cast; linarith⟩,by simp [gPt]⟩
  · exact ⟨(r.1:ℝ) * h,⟨by push_cast; linarith,le_rfl⟩,by simp [gPt]⟩
  · exact ⟨(r.2:ℝ) * h,⟨le_rfl,by push_cast; linarith⟩,by simp [gPt]⟩
  · exact ⟨(r.2:ℝ) * h,⟨by push_cast; linarith,le_rfl⟩,by simp [gPt]⟩
private lemma edge_end_mem (h:ℝ) (hh:0 < h) (r:ℤ × ℤ) (d:GridDir) :
    gPt h (pAdd r (dirStep d)) ∈ edgeSet h r d:=by
  cases d
  · exact ⟨((r.1 + 1:ℤ):ℝ) * h,⟨by push_cast; linarith,le_rfl⟩,
      by simp [gPt,pAdd,dirStep]⟩
  · exact ⟨((r.1 - 1:ℤ):ℝ) * h,⟨le_rfl,by push_cast; linarith⟩,
      by simp [gPt,pAdd,dirStep,sub_eq_add_neg]⟩
  · exact ⟨((r.2 + 1:ℤ):ℝ) * h,⟨by push_cast; linarith,le_rfl⟩,
      by simp [gPt,pAdd,dirStep]⟩
  · exact ⟨((r.2 - 1:ℤ):ℝ) * h,⟨le_rfl,by push_cast; linarith⟩,
      by simp [gPt,pAdd,dirStep,sub_eq_add_neg]⟩
private lemma pathSupp_isCompact (h:ℝ) (r:ℤ × ℤ) (m:List GridDir) :
    IsCompact (pathSupp h r m):=by
  induction m generalizing r with
  | nil => exact isCompact_singleton
  | cons d ds ih =>
    refine IsCompact.union ?_ (ih _)
    cases d <;> exact isCompact_Icc.image (by fun_prop)
private lemma pathSupp_subset {W:Set ℂ} {h:ℝ} (hh:0 < h) (r:ℤ × ℤ) (m:List GridDir)
    (hr:gPt h r ∈ W) (hm:pathIn W h r m):pathSupp h r m ⊆ W:=by
  induction m generalizing r with
  | nil => exact singleton_subset_iff.mpr hr
  | cons d ds ih => exact union_subset hm.1 (ih _ (hm.1 (edge_end_mem h hh r d)) hm.2)
private lemma exp_seg_inv_integral {γ:ℝ → ℂ} {γ' w:ℂ} {a b:ℝ} (hab:a ≤ b)
    (hγ:∀ t,HasDerivAt γ γ' t) (hne:∀ t ∈ Icc a b,γ t ≠ w) :
    Complex.exp (γ' * ∫ t in a..b,(γ t - w)⁻¹) = (γ b - w) / (γ a - w):=by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp [div_self (sub_ne_zero.mpr (hne a ⟨le_rfl,le_rfl⟩))]
  let ψ:ℝ → ℂ:=fun s =>
    Complex.exp (γ' * ∫ t in a..s,(γ t - w)⁻¹) * (γ a - w) / (γ s - w)
  have hcont:ContinuousOn (fun t => (γ t - w)⁻¹) (Icc a b):=fun t ht =>
    (((hγ t).continuousAt.sub continuousAt_const).inv₀
      (sub_ne_zero.mpr (hne t ht))).continuousWithinAt
  have hint_s:∀ s ∈ Icc a b,IntervalIntegrable (fun t => (γ t - w)⁻¹) volume a s :=
    fun s hs => (hcont.mono (by
      rw [Set.uIcc_of_le hs.1]; exact Icc_subset_Icc_right hs.2)).intervalIntegrable
  have hψc:ContinuousOn ψ (Icc a b):=by
    have hic:ContinuousOn (fun s => ∫ t in a..s,(γ t - w)⁻¹) (Icc a b):=by
      obtain ⟨tm,_,hmax⟩:=isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hab) hcont.norm
      let C:=‖(γ tm - w)⁻¹‖ + 1
      have hCp:0 < C:=by positivity
      intro s hs
      rw [Metric.continuousWithinAt_iff]
      intro ε hε
      refine ⟨ε / C,div_pos hε hCp,fun s' hs' hsd => ?_⟩
      have h12:IntervalIntegrable (fun t => (γ t - w)⁻¹) volume s s' :=
        (hcont.mono (by
          rcases le_total s s' with hle | hle
          · rw [Set.uIcc_of_le hle]; exact fun t ht => ⟨hs.1.trans ht.1,ht.2.trans hs'.2⟩
          · rw [Set.uIcc_of_ge hle]; exact fun t ht =>
            ⟨hs'.1.trans ht.1,ht.2.trans hs.2⟩)).intervalIntegrable
      have hsub:(∫ t in a..s',(γ t - w)⁻¹) - (∫ t in a..s,(γ t - w)⁻¹) =
          ∫ t in s..s',(γ t - w)⁻¹:=by
        linear_combination -(intervalIntegral.integral_add_adjacent_intervals (hint_s s hs) h12)
      rw [dist_eq_norm,hsub]
      calc ‖∫ t in s..s',(γ t - w)⁻¹‖
          ≤ C * |s' - s|:=intervalIntegral.norm_integral_le_of_norm_le_const fun t ht => by
            have hti:t ∈ Icc a b:=by
              rcases Set.mem_uIoc.mp ht with ⟨g1,g2⟩ | ⟨g1,g2⟩
              · exact ⟨hs.1.trans g1.le,g2.trans hs'.2⟩
              · exact ⟨hs'.1.trans g1.le,g2.trans hs.2⟩
            have:‖(γ t - w)⁻¹‖ ≤ ‖(γ tm - w)⁻¹‖:=hmax hti
            dsimp [C]; linarith
        _ < C * (ε / C):=mul_lt_mul_of_pos_left (by rwa [← Real.dist_eq]) hCp
        _ = ε:=mul_div_cancel₀ ε hCp.ne'
    refine (((hic.const_mul γ').cexp).mul continuousOn_const).div
      ((continuous_iff_continuousAt.mpr fun t => (hγ t).continuousAt).sub
        continuous_const).continuousOn
      (fun s hs => sub_ne_zero.mpr (hne s hs))
  have hψd:∀ s ∈ Ioo a b,HasDerivAt ψ 0 s:=fun s hs => by
    have hs':s ∈ Icc a b:=⟨hs.1.le,hs.2.le⟩
    have hi:HasDerivAt (fun u => ∫ t in a..u,(γ t - w)⁻¹) (γ s - w)⁻¹ s :=
      intervalIntegral.integral_hasDerivAt_right (hint_s s hs')
        ⟨Ioo a b,isOpen_Ioo.mem_nhds hs,
          (hcont.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo⟩
        ((hγ s).continuousAt.sub continuousAt_const |>.inv₀ (sub_ne_zero.mpr (hne s hs')))
    have he:=((hi.const_mul γ').cexp).mul_const (γ a - w)
    have hq:=he.div ((hγ s).sub_const w) (sub_ne_zero.mpr (hne s hs'))
    have hsw:γ s - w ≠ 0:=sub_ne_zero.mpr (hne s hs')
    have hzero:(Complex.exp (γ' * ∫ t in a..s,(γ t - w)⁻¹) * (γ' * (γ s - w)⁻¹) * (γ a - w) *
        (γ s - w) - Complex.exp (γ' * ∫ t in a..s,(γ t - w)⁻¹) * (γ a - w) * γ') /
        (γ s - w) ^ 2 = 0:=by field_simp [hsw]; ring
    rwa [hzero] at hq
  have hconst:∀ s ∈ Icc a b,ψ s = ψ a:=fun s hs => by
    have hioo:∀ u ∈ Ioo a b,ψ u = ψ ((a + b) / 2):=fun u hu =>
      isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
        (fun v hv => (hψd v hv).differentiableAt.differentiableWithinAt)
        (fun v hv => (hψd v hv).deriv) hu ⟨by linarith,by linarith⟩
    have hcl:∀ u ∈ Icc a b,ψ u = ψ ((a + b) / 2):=fun u hu => by
      let m:=(a + b) / 2
      let un:ℕ → ℝ:=fun n => u + (m - u) / ((n:ℝ) + 2)
      have hun_in:∀ n,un n ∈ Ioo a b:=fun n => by
        have hp:0 < (n:ℝ) + 2:=by positivity
        have h1:1 < (n:ℝ) + 2:=by linarith [Nat.cast_nonneg (α:=ℝ) n]
        constructor
        · have:0 < (((n:ℝ) + 1) * (u - a) + (m - a)) / ((n:ℝ) + 2) :=
            div_pos (by dsimp [m]; nlinarith [hu.1,Nat.cast_nonneg (α:=ℝ) n]) hp
          have he:un n - a = (((n:ℝ) + 1) * (u - a) + (m - a)) / ((n:ℝ) + 2):=by
            dsimp [un]; field_simp [hp.ne']; ring
          linarith
        · have:0 < (((n:ℝ) + 1) * (b - u) + (b - m)) / ((n:ℝ) + 2) :=
            div_pos (by dsimp [m]; nlinarith [hu.2,Nat.cast_nonneg (α:=ℝ) n]) hp
          have he:b - un n = (((n:ℝ) + 1) * (b - u) + (b - m)) / ((n:ℝ) + 2):=by
            dsimp [un]; field_simp [hp.ne']; ring
          linarith
      have hun_t:Tendsto un atTop (𝓝 u):=by
        have h0:Tendsto (fun n:ℕ => (m - u) / ((n:ℝ) + 2)) atTop (𝓝 0):=by
          have h1:Tendsto (fun n:ℕ => 1 / ((n:ℝ) + 2)) atTop (𝓝 0):=by
            have:=tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 :=
              ℝ) |>.comp (tendsto_add_atTop_nat 1)
            simpa only [Function.comp_def,Nat.cast_add,Nat.cast_one,add_assoc,
              one_add_one_eq_two] using this
          simpa [div_eq_mul_inv] using h1.const_mul (m - u)
        simpa [un] using tendsto_const_nhds.add h0
      have hψt:Tendsto (ψ ∘ un) atTop (𝓝 (ψ u)) :=
        (hψc u hu).tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within un hun_t
          (Eventually.of_forall fun n => Ioo_subset_Icc_self (hun_in n)))
      exact tendsto_nhds_unique hψt
        (tendsto_const_nhds.congr fun n => (hioo (un n) (hun_in n)).symm)
    exact (hcl s hs).trans (hcl a ⟨le_rfl,hab⟩).symm
  have hba:ψ b = 1:=(hconst b ⟨hab,le_rfl⟩).trans
    (by simp [ψ,div_self (sub_ne_zero.mpr (hne a ⟨le_rfl,hab⟩))])
  have hbw:γ b - w ≠ 0:=sub_ne_zero.mpr (hne b ⟨hab,le_rfl⟩)
  have haw:γ a - w ≠ 0:=sub_ne_zero.mpr (hne a ⟨le_rfl,hab⟩)
  have h1:=(div_eq_iff hbw).mp hba
  rw [one_mul] at h1
  exact (eq_div_iff haw).mpr h1
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/89dcb9557f66fad3a4939dee43b144a16acdf7b1/proofs/mo-235589.lean#L2405-L2925 (via LTS Wiki)
private lemma pathInt_closed_eq_zero {W:Set ℂ} (_hWo:IsOpen W) (hWb:Bornology.IsBounded W)
    (hWc:IsPreconnected Wᶜ) {f:ℂ → ℂ} (hf:DifferentiableOn ℂ f W)
    {h:ℝ} (hh:0 < h) {p:ℤ × ℤ} {l:List GridDir}
    (hin:pathIn W h p l) (hclosed:pathEnd p l = p) :
    pathInt f h p l = 0:=by
  cases l with
  | nil => rfl
  | cons d₀ ds₀ =>
    have hpW:gPt h p ∈ W:=hin.1 (edge_start_mem h hh p d₀)
    let L:=d₀ :: ds₀
    have hSW:pathSupp h p L ⊆ W:=pathSupp_subset hh p L hpW hin
    let wind:ℂ → ℂ:=fun w => pathInt (fun z => (z - w)⁻¹) h p L
    have hexp_step:∀ (r:ℤ × ℤ) (d:GridDir) (w:ℂ),w ∉ edgeSet h r d →
        Complex.exp (stepInt (fun z => (z - w)⁻¹) h r d) =
          (gPt h (pAdd r (dirStep d)) - w) / (gPt h r - w):=by
      intro r d w hw
      cases d with
      | right =>
        have hs:=exp_seg_inv_integral (w:=w)
          (γ:=fun x:ℝ => (x:ℂ) + ((r.2:ℝ) * h:ℝ) * I) (γ':=1)
          (a:=(r.1:ℝ) * h) (b:=((r.1 + 1:ℤ):ℝ) * h) (by push_cast; linarith)
          (fun x => by simpa using (hasDerivAt_id x).ofReal_comp.add_const (((r.2:ℝ) * h:ℝ) *
            I))
          (fun x hx he => hw ⟨x,hx,he⟩)
        simpa [stepInt,gPt,pAdd,dirStep] using hs
      | left =>
        have hs:=exp_seg_inv_integral (w:=w)
          (γ:=fun x:ℝ => (x:ℂ) + ((r.2:ℝ) * h:ℝ) * I) (γ':=1)
          (a:=((r.1 - 1:ℤ):ℝ) * h) (b:=(r.1:ℝ) * h) (by push_cast; linarith)
          (fun x => by simpa using (hasDerivAt_id x).ofReal_comp.add_const (((r.2:ℝ) * h:ℝ) *
            I))
          (fun x hx he => hw ⟨x,hx,he⟩)
        rw [one_mul] at hs
        simp only [stepInt,Complex.exp_neg,hs,inv_div,gPt,pAdd,dirStep,add_zero,
          ← sub_eq_add_neg]
      | up =>
        have hs:=exp_seg_inv_integral (w:=w)
          (γ:=fun y:ℝ => ((r.1:ℝ) * h:ℝ) + (y:ℂ) * I) (γ':=I)
          (a:=(r.2:ℝ) * h) (b:=((r.2 + 1:ℤ):ℝ) * h) (by push_cast; linarith)
          (fun y => by
            have hd:=((hasDerivAt_id y).ofReal_comp.mul_const I).const_add (((r.1:ℝ) * h:ℝ) :
              ℂ)
            simpa only [id_eq,Complex.ofReal_one,one_mul] using hd)
          (fun y hy he => hw ⟨y,hy,he⟩)
        simpa [stepInt,gPt,pAdd,dirStep] using hs
      | down =>
        have hs:=exp_seg_inv_integral (w:=w)
          (γ:=fun y:ℝ => ((r.1:ℝ) * h:ℝ) + (y:ℂ) * I) (γ':=I)
          (a:=((r.2 - 1:ℤ):ℝ) * h) (b:=(r.2:ℝ) * h) (by push_cast; linarith)
          (fun y => by
            have hd:=((hasDerivAt_id y).ofReal_comp.mul_const I).const_add (((r.1:ℝ) * h:ℝ) :
              ℂ)
            simpa only [id_eq,Complex.ofReal_one,one_mul] using hd)
          (fun y hy he => hw ⟨y,hy,he⟩)
        simp only [stepInt,Complex.exp_neg,hs,inv_div,gPt,pAdd,dirStep,add_zero,
          ← sub_eq_add_neg]
    have hexp_wind:∀ w ∉ pathSupp h p L,Complex.exp (wind w) = 1:=by
      intro w hw
      suffices ∀ r m,w ∉ pathSupp h r m →
          Complex.exp (pathInt (fun z => (z - w)⁻¹) h r m) =
            (gPt h (pathEnd r m) - w) / (gPt h r - w) by
        have hpne:gPt h p - w ≠ 0:=sub_ne_zero.mpr fun he =>
          hw (Or.inl (he ▸ edge_start_mem h hh p d₀))
        have h0:=this p L hw; rw [hclosed,div_self hpne] at h0; exact h0
      intro r m; induction m generalizing r with
      | nil =>
        intro hwn
        have hne:gPt h r - w ≠ 0:=sub_ne_zero.mpr fun he => hwn (mem_singleton_iff.mpr he.symm)
        simp [pathInt,pathEnd,div_self hne]
      | cons d ds ih =>
        intro hwn
        have h1:w ∉ edgeSet h r d:=fun hm => hwn (Or.inl hm)
        have h2:w ∉ pathSupp h (pAdd r (dirStep d)) ds:=fun hm => hwn (Or.inr hm)
        have hmid:gPt h (pAdd r (dirStep d)) - w ≠ 0:=sub_ne_zero.mpr fun he =>
          h1 (he ▸ edge_end_mem h hh r d)
        rw [pathInt,Complex.exp_add,hexp_step r d w h1,ih _ h2,pathEnd,
          div_mul_div_cancel₀' hmid]
    have hwind_cont:ContinuousOn wind (pathSupp h p L)ᶜ:=by
      have hseg_c:∀ (γ:ℝ → ℂ) (a b:ℝ),a ≤ b → Continuous γ →
          ∀ w₀:ℂ,(∀ t ∈ Icc a b,γ t ≠ w₀) →
            ContinuousAt (fun w => ∫ t in a..b,(γ t - w)⁻¹) w₀:=by
        intro γ a b hab hγ w₀ hne
        obtain ⟨t₀,ht₀,hmin⟩:=isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hab)
          (hγ.sub continuous_const).norm.continuousOn
        let δ:=‖γ t₀ - w₀‖ / 2
        have hδ:0 < δ:=half_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (hne t₀ ht₀)))
        have hlb:∀ w ∈ Metric.ball w₀ δ,∀ t ∈ Icc a b,δ ≤ ‖γ t - w‖:=by
          intro w hw t ht
          have h1:2 * δ ≤ ‖γ t - w₀‖:=by simpa [δ,two_mul] using hmin ht
          have h2:‖w - w₀‖ < δ:=mem_ball_iff_norm.mp hw
          have h3:‖γ t - w₀‖ ≤ ‖γ t - w‖ + ‖w - w₀‖:=by
            simpa using norm_add_le (γ t - w) (w - w₀)
          linarith
        rw [Metric.continuousAt_iff]
        intro ε hε
        let η:=min δ (ε * δ ^ 2 / (b - a + 1))
        refine ⟨η,lt_min hδ (by positivity),fun w hw => ?_⟩
        have hwb:w ∈ Metric.ball w₀ δ:=lt_of_lt_of_le hw (min_le_left _ _)
        have hi1:IntervalIntegrable (fun t => (γ t - w)⁻¹) volume a b :=
          (ContinuousOn.intervalIntegrable fun t ht =>
            ((hγ.sub continuous_const).continuousAt.inv₀ (norm_pos_iff.mp
              (lt_of_lt_of_le hδ (hlb w hwb t
                (by rwa [Set.uIcc_of_le hab] at ht))))).continuousWithinAt)
        have hi0:IntervalIntegrable (fun t => (γ t - w₀)⁻¹) volume a b :=
          (ContinuousOn.intervalIntegrable fun t ht =>
            ((hγ.sub continuous_const).continuousAt.inv₀ (sub_ne_zero.mpr
              (hne t (by rwa [Set.uIcc_of_le hab] at ht)))).continuousWithinAt)
        rw [dist_eq_norm,← intervalIntegral.integral_sub hi1 hi0]
        have hbd:∀ t ∈ Set.uIoc a b,
            ‖(γ t - w)⁻¹ - (γ t - w₀)⁻¹‖ ≤ ‖w - w₀‖ / δ ^ 2:=by
          intro t ht
          have ht':t ∈ Icc a b:=⟨(Set.uIoc_of_le hab ▸ ht).1.le,(Set.uIoc_of_le hab ▸ ht).2⟩
          have hw1:δ ≤ ‖γ t - w‖:=hlb w hwb t ht'
          have hw0:δ ≤ ‖γ t - w₀‖:=hlb w₀ (mem_ball_self hδ) t ht'
          have hn1:γ t - w ≠ 0:=norm_pos_iff.mp (lt_of_lt_of_le hδ hw1)
          have hn0:γ t - w₀ ≠ 0:=norm_pos_iff.mp (lt_of_lt_of_le hδ hw0)
          rw [inv_sub_inv' hn1 hn0,norm_mul,norm_mul,norm_inv,norm_inv,
            show (γ t - w₀) - (γ t - w) = w - w₀ by ring,div_eq_mul_inv,sq,mul_inv]
          have:‖γ t - w‖⁻¹ * ‖γ t - w₀‖⁻¹ ≤ δ⁻¹ * δ⁻¹ :=
            mul_le_mul (inv_anti₀ hδ hw1) (inv_anti₀ hδ hw0)
              (inv_nonneg.mpr (norm_nonneg _)) (inv_nonneg.mpr hδ.le)
          calc ‖γ t - w‖⁻¹ * ‖w - w₀‖ * ‖γ t - w₀‖⁻¹
              = ‖w - w₀‖ * (‖γ t - w‖⁻¹ * ‖γ t - w₀‖⁻¹):=by ring
            _ ≤ ‖w - w₀‖ * (δ⁻¹ * δ⁻¹):=mul_le_mul_of_nonneg_left this (norm_nonneg _)
        calc ‖∫ t in a..b,((γ t - w)⁻¹ - (γ t - w₀)⁻¹)‖
            ≤ (‖w - w₀‖ / δ ^ 2) * |b - a| :=
              intervalIntegral.norm_integral_le_of_norm_le_const hbd
          _ ≤ (‖w - w₀‖ / δ ^ 2) * (b - a + 1):=by
              rw [abs_of_nonneg (sub_nonneg.mpr hab)]
              exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          _ < (ε * δ ^ 2 / (b - a + 1) / δ ^ 2) * (b - a + 1):=by
              refine mul_lt_mul_of_pos_right (div_lt_div_of_pos_right ?_ (sq_pos_of_pos hδ))
                (by linarith)
              have hwd:‖w - w₀‖ < η:=mem_ball_iff_norm.mp hw
              exact lt_of_lt_of_le hwd (min_le_right _ _)
          _ = ε:=by
              have hb1:(b - a + 1) ≠ 0:=by linarith
              have hd2:δ ^ 2 ≠ 0:=(sq_pos_of_pos hδ).ne'
              field_simp [hb1,hd2]
      suffices ∀ r m w₀,w₀ ∉ pathSupp h r m →
          ContinuousAt (fun w => pathInt (fun z => (z - w)⁻¹) h r m) w₀ from
        fun w₀ hw₀ => (this p L w₀ hw₀).continuousWithinAt
      intro r m; induction m generalizing r with
      | nil => intro _ _; simpa [pathInt] using continuousAt_const
      | cons d ds ih =>
        intro w₀ hw₀
        have h1:w₀ ∉ edgeSet h r d:=fun hm => hw₀ (Or.inl hm)
        have h2:w₀ ∉ pathSupp h (pAdd r (dirStep d)) ds:=fun hm => hw₀ (Or.inr hm)
        refine ContinuousAt.add ?_ (ih _ w₀ h2)
        cases d with
        | right =>
          exact hseg_c _ _ _ (by push_cast; linarith) (by fun_prop) w₀ fun x hx he => h1 ⟨x,hx,he⟩
        | left =>
          exact (hseg_c _ _ _ (by push_cast; linarith) (by fun_prop) w₀
            fun x hx he => h1 ⟨x,hx,he⟩).neg
        | up =>
          exact continuousAt_const.mul (hseg_c _ _ _ (by push_cast; linarith) (by fun_prop) w₀
            fun y hy he => h1 ⟨y,hy,he⟩)
        | down =>
          exact (continuousAt_const.mul (hseg_c _ _ _ (by push_cast; linarith) (by fun_prop) w₀
            fun y hy he => h1 ⟨y,hy,he⟩)).neg
    have hwind_eq:∀ {s:Set ℂ},IsPreconnected s → s ⊆ (pathSupp h p L)ᶜ →
        ∀ a ∈ s,∀ b ∈ s,wind a = wind b:=by
      intro s hsp hss a ha b hb
      have hloc:IsLocallyConstant (s.domRestrict wind):=by
        rw [IsLocallyConstant.iff_eventually_eq]
        rintro ⟨u,hu⟩
        have hc:=(continuousOn_iff_continuous_domRestrict.mp
          (hwind_cont.mono hss)).continuousAt (x:=⟨u,hu⟩)
        filter_upwards [hc (Metric.ball_mem_nhds (wind u) one_pos)] with v hv
        have hv':‖wind v.1 - wind u‖ < 1:=by simpa [dist_eq_norm] using hv
        have hexp:Complex.exp (wind v.1) = Complex.exp (wind u):=by
          rw [hexp_wind v.1 (hss v.2),hexp_wind u (hss hu)]
        obtain ⟨n,hn⟩:=Complex.exp_eq_exp_iff_exists_int.mp hexp
        have hsub:wind v.1 - wind u = (n:ℂ) * (2 * Real.pi * I):=by linear_combination hn
        rw [hsub,norm_mul,Complex.norm_intCast,norm_mul,norm_mul,Complex.norm_two,
          Complex.norm_real,Complex.norm_I,mul_one,Real.norm_of_nonneg Real.pi_pos.le] at hv'
        have hn0:n = 0:=by
          by_contra hnz
          have:(1:ℝ) ≤ |(n:ℝ)|:=by exact_mod_cast Int.one_le_abs hnz
          nlinarith [Real.pi_gt_three]
        simp only [Set.domRestrict_apply]
        exact sub_eq_zero.mp (by simpa [hn0] using hsub)
      have _:PreconnectedSpace s:=isPreconnected_iff_preconnectedSpace.mp hsp
      exact hloc.apply_eq_of_preconnectedSpace ⟨a,ha⟩ ⟨b,hb⟩
    obtain ⟨R,hR⟩:=hWb.subset_ball (0:ℂ)
    let M:ℝ:=max R 0 + (L.length:ℝ) * h + 1
    have hM_notW:∀ w:ℂ,M ≤ ‖w‖ → w ∈ Wᶜ:=fun w hw hm => by
      have:‖w‖ < R:=by simpa using mem_ball.mp (hR hm)
      have:R ≤ max R 0:=le_max_left _ _
      linarith [mul_nonneg (Nat.cast_nonneg L.length) hh.le]
    have hwind_far:∀ w:ℂ,M ≤ ‖w‖ → wind w = 0:=by
      intro w hw
      have hnorm_lt:‖wind w‖ < 1:=by
        have hstep_bd:∀ r m,pathSupp h r m ⊆ W →
            ‖pathInt (fun z => (z - w)⁻¹) h r m‖ ≤ (m.length:ℝ) * h / ((L.length:ℝ) * h + 1) :=
              by
          intro r m; induction m generalizing r with
          | nil => intro _; simp [pathInt]
          | cons d ds ih =>
            intro hrm
            have hdW:edgeSet h r d ⊆ W:=fun z hz => hrm (Or.inl hz)
            have hlb:∀ z ∈ edgeSet h r d,(L.length:ℝ) * h + 1 ≤ ‖z - w‖:=fun z hz => by
              have hzR:‖z‖ < max R 0 :=
                lt_of_lt_of_le (by simpa using mem_ball.mp (hR (hdW hz))) (le_max_left _ _)
              have htri:‖w‖ - ‖z‖ ≤ ‖z - w‖:=by
                rw [norm_sub_rev]; exact norm_sub_norm_le w z
              linarith
            have hpos:0 < (L.length:ℝ) * h + 1:=by positivity
            have hsb:‖stepInt (fun z => (z - w)⁻¹) h r d‖ ≤ h / ((L.length:ℝ) * h + 1):=by
              cases d <;> {
                dsimp only [stepInt]
                try rw [norm_neg]
                try rw [norm_mul,Complex.norm_I,one_mul]
                refine (intervalIntegral.norm_integral_le_of_norm_le_const
                  (C:=((L.length:ℝ) * h + 1)⁻¹) fun t ht => ?_).trans ?_
                · rw [norm_inv]
                  refine inv_anti₀ hpos (hlb _ ⟨t,?_,rfl⟩)
                  rw [Set.uIoc_of_le (by push_cast; linarith)] at ht
                  exact ⟨ht.1.le,ht.2⟩
                · rw [abs_of_nonneg (by push_cast; linarith),div_eq_inv_mul]
                  push_cast; ring_nf; rfl
              }
            rw [pathInt,List.length_cons,Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_div]
            exact (norm_add_le _ _).trans
              (by rw [add_comm ((ds.length:ℝ) * h / _)]; exact add_le_add hsb (ih _ (fun z hz =>
                hrm (Or.inr hz))))
        refine lt_of_le_of_lt (hstep_bd p L hSW) ?_
        exact (div_lt_one (by positivity)).mpr (by linarith)
      have hexp:Complex.exp (wind w) = Complex.exp 0:=by
        rw [Complex.exp_zero]; exact hexp_wind w (fun hm => hM_notW w hw (hSW hm))
      obtain ⟨n,hn⟩:=Complex.exp_eq_exp_iff_exists_int.mp hexp
      simp only [zero_add] at hn
      rw [hn,norm_mul,Complex.norm_intCast,norm_mul,norm_mul,Complex.norm_two,
        Complex.norm_real,Complex.norm_I,mul_one,Real.norm_of_nonneg Real.pi_pos.le] at hnorm_lt
      have hn0:n = 0:=by
        by_contra hnz
        have:(1:ℝ) ≤ |(n:ℝ)|:=by exact_mod_cast Int.one_le_abs hnz
        nlinarith [Real.pi_gt_three]
      simp [hn0] at hn; exact hn
    have hwind_Wc:∀ w ∈ Wᶜ,wind w = 0:=fun w hw => by
      have hMw:(M:ℂ) ∈ Wᶜ:=hM_notW (M:ℂ) (by
        rw [Complex.norm_real,Real.norm_of_nonneg (by positivity)])
      rw [hwind_eq hWc (compl_subset_compl.mpr hSW) w hw (M:ℂ) hMw]
      exact hwind_far (M:ℂ) (by rw [Complex.norm_real,Real.norm_of_nonneg (by positivity)])
    have hsupp_grid:∀ z ∈ pathSupp h p L,(∃ k:ℤ,z.re = (k:ℝ) * h) ∨
        (∃ k:ℤ,z.im = (k:ℝ) * h):=by
      suffices ∀ r m z,z ∈ pathSupp h r m → (∃ k:ℤ,z.re = (k:ℝ) * h) ∨
          (∃ k:ℤ,z.im = (k:ℝ) * h) from this p L
      intro r m; induction m generalizing r with
      | nil => intro z hz; rw [mem_singleton_iff.mp hz]; exact Or.inl ⟨r.1,by simp [gPt]⟩
      | cons d ds ih =>
        intro z hz; rcases hz with he | hs
        · rcases d with _ | _ | _ | _ <;> obtain ⟨t,_,rfl⟩:=he
          · exact Or.inr ⟨r.2,by simp⟩
          · exact Or.inr ⟨r.2,by simp⟩
          · exact Or.inl ⟨r.1,by simp⟩
          · exact Or.inl ⟨r.1,by simp⟩
        · exact ih _ z hs
    have hcell_in_W:∀ q:ℤ × ℤ,wind (cPt h q) ≠ 0 →
        Icc ((q.1:ℝ) * h) (((q.1 + 1:ℤ):ℝ) * h) ×ℂ
          Icc ((q.2:ℝ) * h) (((q.2 + 1:ℤ):ℝ) * h) ⊆ W:=by
      intro q hne z hz
      by_contra hzW
      let seg:ℝ → ℂ:=fun t => ((1 - t:ℝ):ℂ) * cPt h q + (t:ℂ) * z
      have hseg_miss:seg '' Icc 0 1 ⊆ (pathSupp h p L)ᶜ:=by
        rintro _ ⟨t,ht,rfl⟩ hmem
        by_cases ht1:t = 1
        · subst ht1; simp [seg] at hmem; exact hzW (hSW hmem)
        · have htlt:t < 1:=lt_of_le_of_ne ht.2 ht1
          have hre_in:(q.1:ℝ) * h < (seg t).re ∧ (seg t).re < ((q.1 + 1:ℤ):ℝ) * h:=by
            have hsr:(seg t).re = (1 - t) * (((q.1:ℝ) + 1 / 2) * h) + t * z.re:=by
              simp [seg,cPt]
            rw [hsr]
            have h1:(q.1:ℝ) * h ≤ z.re:=hz.1.1
            have h2:z.re ≤ ((q.1:ℝ) + 1) * h:=by push_cast at hz; exact hz.1.2
            push_cast
            constructor <;> nlinarith [mul_pos (sub_pos.mpr htlt) hh,ht.1]
          have him_in:(q.2:ℝ) * h < (seg t).im ∧ (seg t).im < ((q.2 + 1:ℤ):ℝ) * h:=by
            have hsi:(seg t).im = (1 - t) * (((q.2:ℝ) + 1 / 2) * h) + t * z.im:=by
              simp [seg,cPt]
            rw [hsi]
            have h1:(q.2:ℝ) * h ≤ z.im:=hz.2.1
            have h2:z.im ≤ ((q.2:ℝ) + 1) * h:=by push_cast at hz; exact hz.2.2
            push_cast
            constructor <;> nlinarith [mul_pos (sub_pos.mpr htlt) hh,ht.1]
          rcases hsupp_grid (seg t) hmem with ⟨k,hk⟩ | ⟨k,hk⟩
          · rw [hk] at hre_in; push_cast at hre_in
            have a:(q.1:ℝ) < k:=(mul_lt_mul_iff_left₀ hh).mp hre_in.1
            have b:(k:ℝ) < (q.1:ℝ) + 1:=(mul_lt_mul_iff_left₀ hh).mp hre_in.2
            have:q.1 < k:=by exact_mod_cast a
            have:k < q.1 + 1:=by exact_mod_cast b
            omega
          · rw [hk] at him_in; push_cast at him_in
            have a:(q.2:ℝ) < k:=(mul_lt_mul_iff_left₀ hh).mp him_in.1
            have b:(k:ℝ) < (q.2:ℝ) + 1:=(mul_lt_mul_iff_left₀ hh).mp him_in.2
            have:q.2 < k:=by exact_mod_cast a
            have:k < q.2 + 1:=by exact_mod_cast b
            omega
      have heq:=hwind_eq (isPreconnected_Icc.image seg (by fun_prop)) hseg_miss
        (cPt h q) ⟨0,⟨le_rfl,zero_le_one⟩,by simp [seg]⟩
        z ⟨1,⟨zero_le_one,le_rfl⟩,by simp [seg]⟩
      exact hne (heq.trans (hwind_Wc z hzW))
    obtain ⟨N,hN⟩:=exists_nat_gt (M / h + |p.1| + |p.2| + L.length + 3)
    have hwind_out:∀ q:ℤ × ℤ,(N:ℤ) < |q.1| ∨ (N:ℤ) < |q.2| → wind (cPt h q) = 0:=by
      intro q hq
      refine hwind_far (cPt h q) ?_
      have hNh:M + h < (N:ℝ) * h:=by
        have h1:M / h + 1 < N:=by
          have a1:(0:ℝ) ≤ |(p.1:ℝ)|:=abs_nonneg _
          have a2:(0:ℝ) ≤ |(p.2:ℝ)|:=abs_nonneg _
          have a3:(0:ℝ) ≤ (L.length:ℝ):=Nat.cast_nonneg _
          have hN':M / h + |(p.1:ℝ)| + |(p.2:ℝ)| + (L.length:ℝ) + 3 < (N:ℝ):=by
            simpa using hN
          linarith
        have:=mul_lt_mul_of_pos_right h1 hh
        rwa [add_mul,div_mul_cancel₀ _ hh.ne',one_mul] at this
      rcases hq with h1 | h2
      · have hre:((N:ℝ) + 1 / 2) * h ≤ |(cPt h q).re|:=by
          have hcr:|(cPt h q).re| = |(q.1:ℝ) + 1 / 2| * h:=by
            simp [cPt,abs_mul,abs_of_pos hh]
          rw [hcr]
          refine mul_le_mul_of_nonneg_right ?_ hh.le
          have:(N:ℤ) + 1 ≤ |q.1|:=Int.add_one_le_iff.mpr h1
          have hr:(N:ℝ) + 1 ≤ |(q.1:ℝ)|:=by exact_mod_cast this
          rcases le_or_gt 0 (q.1:ℝ) with h0 | h0
          · rw [abs_of_nonneg h0] at hr; rw [abs_of_nonneg (by linarith)]; linarith
          · rw [abs_of_neg h0] at hr; rw [abs_of_neg (by linarith)]; linarith
        exact (by linarith:M ≤ ((N:ℝ) + 1 / 2) * h).trans
          (hre.trans (Complex.abs_re_le_norm _))
      · have him:((N:ℝ) + 1 / 2) * h ≤ |(cPt h q).im|:=by
          simp only [cPt,Complex.add_im,Complex.ofReal_im,Complex.mul_im,Complex.ofReal_re,
            Complex.I_im,mul_one,Complex.I_re,mul_zero,add_zero,zero_add,abs_mul,
            abs_of_pos hh]
          refine mul_le_mul_of_nonneg_right ?_ hh.le
          have:(N:ℤ) + 1 ≤ |q.2|:=Int.add_one_le_iff.mpr h2
          have hr:(N:ℝ) + 1 ≤ |(q.2:ℝ)|:=by exact_mod_cast this
          rcases le_or_gt 0 (q.2:ℝ) with h0 | h0
          · rw [abs_of_nonneg h0] at hr; rw [abs_of_nonneg (by linarith)]; linarith
          · rw [abs_of_neg h0] at hr; rw [abs_of_neg (by linarith)]; linarith
        exact (by linarith:M ≤ ((N:ℝ) + 1 / 2) * h).trans
          (him.trans (Complex.abs_im_le_norm _))
    let K:ℤ:=(N:ℤ) + 1
    let B:Finset (ℤ × ℤ):=Finset.Icc (-K) K ×ˢ Finset.Icc (-K) K
    have hsupp_mult:∀ q,hMult p L q ≠ 0 ∨ vMult p L q ≠ 0 →
        q ∈ Finset.Icc (-(N + 1:ℕ):ℤ) (N + 1:ℕ) ×ˢ
            Finset.Icc (-(N + 1:ℕ):ℤ) (N + 1:ℕ):=by
      intro q hq
      have hK:∀ q',|q'.1| ≤ K ∧ |q'.2| ≤ K →
          q' ∈ Finset.Icc (-(N + 1:ℕ):ℤ) (N + 1:ℕ) ×ˢ
               Finset.Icc (-(N + 1:ℕ):ℤ) (N + 1:ℕ):=fun q' ⟨h1,h2⟩ => by
        rw [abs_le] at h1 h2
        exact Finset.mem_product.mpr
          ⟨Finset.mem_Icc.mpr ⟨by push_cast; omega,by push_cast; omega⟩,
           Finset.mem_Icc.mpr ⟨by push_cast; omega,by push_cast; omega⟩⟩
      refine hK q ⟨?_,?_⟩
      · by_contra hc; push Not at hc
        have hw1:wind (cPt h q) = 0:=hwind_out q (Or.inl (by omega))
        have hw2:wind (cPt h (q.1,q.2 - 1)) = 0:=hwind_out _ (Or.inl (by dsimp; omega))
        have hw3:wind (cPt h (q.1 - 1,q.2)) = 0:=hwind_out _ (Or.inl (by
          dsimp
          have:(N:ℤ) + 2 ≤ |q.1|:=by omega
          rcases le_or_gt 0 q.1 with h0 | h0 <;> [rw [abs_of_nonneg h0] at this; rw [abs_of_neg h0]
            at this]
          · rw [abs_of_nonneg (by omega)]; omega
          · rw [abs_of_neg (by omega)]; omega))
        have jh:=loopWind_jump_horiz h hh p L hclosed q
        have jv:=loopWind_jump_vert h hh p L hclosed q
        change wind (cPt h q) - wind (cPt h (q.1,q.2 - 1)) = _ at jh
        change wind (cPt h (q.1 - 1,q.2)) - wind (cPt h q) = _ at jv
        rw [hw1,hw2,sub_self] at jh
        rw [hw3,hw1,sub_self] at jv
        have hpi:(2 * (Real.pi:ℂ) * I) ≠ 0 :=
          mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
            I_ne_zero
        have hh0:hMult p L q = 0:=by
          exact_mod_cast (mul_eq_zero.mp jh.symm).resolve_right hpi
        have hv0:vMult p L q = 0:=by
          exact_mod_cast (mul_eq_zero.mp jv.symm).resolve_right hpi
        exact hq.elim (fun h => h hh0) (fun h => h hv0)
      · by_contra hc; push Not at hc
        have hw1:wind (cPt h q) = 0:=hwind_out q (Or.inr (by omega))
        have hw3:wind (cPt h (q.1 - 1,q.2)) = 0:=hwind_out _ (Or.inr (by dsimp; omega))
        have hw2:wind (cPt h (q.1,q.2 - 1)) = 0:=hwind_out _ (Or.inr (by
          dsimp
          have:(N:ℤ) + 2 ≤ |q.2|:=by omega
          rcases le_or_gt 0 q.2 with h0 | h0 <;> [rw [abs_of_nonneg h0] at this; rw [abs_of_neg h0]
            at this]
          · rw [abs_of_nonneg (by omega)]; omega
          · rw [abs_of_neg (by omega)]; omega))
        have jh:=loopWind_jump_horiz h hh p L hclosed q
        have jv:=loopWind_jump_vert h hh p L hclosed q
        change wind (cPt h q) - wind (cPt h (q.1,q.2 - 1)) = _ at jh
        change wind (cPt h (q.1 - 1,q.2)) - wind (cPt h q) = _ at jv
        rw [hw1,hw2,sub_self] at jh
        rw [hw3,hw1,sub_self] at jv
        have hpi:(2 * (Real.pi:ℂ) * I) ≠ 0 :=
          mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
            I_ne_zero
        have hh0:hMult p L q = 0:=by
          exact_mod_cast (mul_eq_zero.mp jh.symm).resolve_right hpi
        have hv0:vMult p L q = 0:=by
          exact_mod_cast (mul_eq_zero.mp jv.symm).resolve_right hpi
        exact hq.elim (fun h => h hh0) (fun h => h hv0)
    have hpi:(2 * (Real.pi:ℂ) * I) ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero
    refine (mul_eq_zero.mp ?_).resolve_left hpi
    rw [pathInt_eq_sum_mult f h p L (N + 1) hsupp_mult,Finset.mul_sum]
    let hi_fn:ℤ × ℤ → ℂ:=fun q =>
      ∫ x in ((q.1:ℝ) * h)..(((q.1 + 1:ℤ):ℝ) * h),f ((x:ℂ) + ((q.2:ℝ) * h:ℝ) * I)
    let vi_fn:ℤ × ℤ → ℂ:=fun q =>
      I * ∫ y in ((q.2:ℝ) * h)..(((q.2 + 1:ℤ):ℝ) * h),f (((q.1:ℝ) * h:ℝ) + (y:ℂ) * I)
    have hB_eq:Finset.Icc (-(N + 1:ℕ):ℤ) (N + 1:ℕ) ×ˢ
        Finset.Icc (-(N + 1:ℕ):ℤ) (N + 1:ℕ) = B:=by
      simp [B,K]
    rw [hB_eq]
    have hterm:∀ q ∈ B,(2 * (Real.pi:ℂ) * I) *
        ((hMult p L q:ℂ) * hi_fn q + (vMult p L q:ℂ) * vi_fn q) =
        (wind (cPt h q) - wind (cPt h (q.1,q.2 - 1))) * hi_fn q +
        (wind (cPt h (q.1 - 1,q.2)) - wind (cPt h q)) * vi_fn q:=by
      intro q _
      have jh:wind (cPt h q) - wind (cPt h (q.1,q.2 - 1)) =
          (hMult p L q:ℂ) * (2 * Real.pi * I):=loopWind_jump_horiz h hh p L hclosed q
      have jv:wind (cPt h (q.1 - 1,q.2)) - wind (cPt h q) =
          (vMult p L q:ℂ) * (2 * Real.pi * I):=loopWind_jump_vert h hh p L hclosed q
      rw [jh,jv]; ring
    rw [Finset.sum_congr rfl hterm,Finset.sum_add_distrib]
    have hshift_h:∑ q ∈ B,wind (cPt h (q.1,q.2 - 1)) * hi_fn q =
        ∑ q ∈ B,wind (cPt h q) * hi_fn (q.1,q.2 + 1):=by
      simp only [B,Finset.sum_product]
      refine Finset.sum_congr rfl fun i _ => ?_
      have h1:∑ j ∈ Finset.Icc (-K) K,wind (cPt h (i,j - 1)) * hi_fn (i,j) =
          ∑ j ∈ Finset.Icc (-K - 1) (K - 1),wind (cPt h (i,j)) * hi_fn (i,j + 1):=by
        refine Finset.sum_bij (fun j _ => j - 1) ?_ ?_ ?_ ?_
        · intro j hj; simp only [Finset.mem_Icc] at hj ⊢; omega
        · intro j₁ _ j₂ _ he; omega
        · intro j hj; simp only [Finset.mem_Icc] at hj
          exact ⟨j + 1,Finset.mem_Icc.mpr ⟨by omega,by omega⟩,by omega⟩
        · intro j _; simp
      rw [h1]
      have hK0:wind (cPt h (i,-K - 1)) = 0 :=
        hwind_out _ (Or.inr (by dsimp; rw [abs_of_neg (by omega)]; omega))
      have hK1:wind (cPt h (i,K)) = 0 :=
        hwind_out _ (Or.inr (by dsimp; rw [abs_of_nonneg (by omega)]; omega))
      have hsub1:∑ j ∈ Finset.Icc (-K - 1) (K - 1),wind (cPt h (i,j)) * hi_fn (i,j + 1) =
          ∑ j ∈ Finset.Icc (-K) (K - 1),wind (cPt h (i,j)) * hi_fn (i,j + 1):=by
        symm
        refine Finset.sum_subset (Finset.Icc_subset_Icc_left (by omega)) fun j hj hnj => ?_
        have:j = -K - 1:=by simp only [Finset.mem_Icc] at hj hnj; omega
        rw [this,hK0,zero_mul]
      have hsub2:∑ j ∈ Finset.Icc (-K) K,wind (cPt h (i,j)) * hi_fn (i,j + 1) =
          ∑ j ∈ Finset.Icc (-K) (K - 1),wind (cPt h (i,j)) * hi_fn (i,j + 1):=by
        symm
        refine Finset.sum_subset (Finset.Icc_subset_Icc_right (by omega)) fun j hj hnj => ?_
        have:j = K:=by simp only [Finset.mem_Icc] at hj hnj; omega
        rw [this,hK1,zero_mul]
      rw [hsub1,hsub2]
    have hshift_v:∑ q ∈ B,wind (cPt h (q.1 - 1,q.2)) * vi_fn q =
        ∑ q ∈ B,wind (cPt h q) * vi_fn (q.1 + 1,q.2):=by
      simp only [B,Finset.sum_product]
      rw [Finset.sum_comm (s:=Finset.Icc (-K) K),
          Finset.sum_comm (s:=Finset.Icc (-K) K) (f :=
            fun i j => wind (cPt h (i,j)) * vi_fn (i + 1,j))]
      refine Finset.sum_congr rfl fun j _ => ?_
      have h1:∑ i ∈ Finset.Icc (-K) K,wind (cPt h (i - 1,j)) * vi_fn (i,j) =
          ∑ i ∈ Finset.Icc (-K - 1) (K - 1),wind (cPt h (i,j)) * vi_fn (i + 1,j):=by
        refine Finset.sum_bij (fun i _ => i - 1) ?_ ?_ ?_ ?_
        · intro i hi; simp only [Finset.mem_Icc] at hi ⊢; omega
        · intro i₁ _ i₂ _ he; omega
        · intro i hi; simp only [Finset.mem_Icc] at hi
          exact ⟨i + 1,Finset.mem_Icc.mpr ⟨by omega,by omega⟩,by omega⟩
        · intro i _; simp
      rw [h1]
      have hK0:wind (cPt h (-K - 1,j)) = 0 :=
        hwind_out _ (Or.inl (by dsimp; rw [abs_of_neg (by omega)]; omega))
      have hK1:wind (cPt h (K,j)) = 0 :=
        hwind_out _ (Or.inl (by dsimp; rw [abs_of_nonneg (by omega)]; omega))
      have hsub1:∑ i ∈ Finset.Icc (-K - 1) (K - 1),wind (cPt h (i,j)) * vi_fn (i + 1,j) =
          ∑ i ∈ Finset.Icc (-K) (K - 1),wind (cPt h (i,j)) * vi_fn (i + 1,j):=by
        symm
        refine Finset.sum_subset (Finset.Icc_subset_Icc_left (by omega)) fun i hi hni => ?_
        have:i = -K - 1:=by simp only [Finset.mem_Icc] at hi hni; omega
        rw [this,hK0,zero_mul]
      have hsub2:∑ i ∈ Finset.Icc (-K) K,wind (cPt h (i,j)) * vi_fn (i + 1,j) =
          ∑ i ∈ Finset.Icc (-K) (K - 1),wind (cPt h (i,j)) * vi_fn (i + 1,j):=by
        symm
        refine Finset.sum_subset (Finset.Icc_subset_Icc_right (by omega)) fun i hi hni => ?_
        have:i = K:=by simp only [Finset.mem_Icc] at hi hni; omega
        rw [this,hK1,zero_mul]
      rw [hsub1,hsub2]
    simp only [sub_mul,Finset.sum_sub_distrib,hshift_h,hshift_v]
    rw [show (∑ q ∈ B,wind (cPt h q) * hi_fn q - ∑ q ∈ B,wind (cPt h q) * hi_fn (q.1,q.2 + 1)) +
        (∑ q ∈ B,wind (cPt h q) * vi_fn (q.1 + 1,q.2) - ∑ q ∈ B,wind (cPt h q) * vi_fn q) =
        ∑ q ∈ B,wind (cPt h q) * ((hi_fn q - hi_fn (q.1,q.2 + 1)) +
          vi_fn (q.1 + 1,q.2) - vi_fn q) by
      simp only [← Finset.sum_sub_distrib,← Finset.sum_add_distrib]; congr 1; ext q; ring]
    refine Finset.sum_eq_zero fun q _ => ?_
    by_cases hw0:wind (cPt h q) = 0
    · rw [hw0,zero_mul]
    · have hsub:=hcell_in_W q hw0
      have cg:=Complex.integral_boundary_rect_eq_zero_of_differentiableOn f
        (((q.1:ℝ) * h:ℝ) + ((q.2:ℝ) * h:ℝ) * I)
        ((((q.1 + 1:ℤ):ℝ) * h:ℝ) + (((q.2 + 1:ℤ):ℝ) * h:ℝ) * I)
        (hf.mono fun u hu => hsub ⟨by
          have hr:u.re ∈ Set.uIcc ((q.1:ℝ) * h) (((q.1 + 1:ℤ):ℝ) * h):=by simpa using hu.1
          rwa [Set.uIcc_of_le (by push_cast; linarith)] at hr,by
          have hi:u.im ∈ Set.uIcc ((q.2:ℝ) * h) (((q.2 + 1:ℤ):ℝ) * h):=by simpa using hu.2
          rwa [Set.uIcc_of_le (by push_cast; linarith)] at hi⟩)
      have hcg:(hi_fn q - hi_fn (q.1,q.2 + 1)) + vi_fn (q.1 + 1,q.2) - vi_fn q = 0:=by
        simpa [hi_fn,vi_fn] using cg
      rw [hcg,mul_zero]
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/89dcb9557f66fad3a4939dee43b144a16acdf7b1/proofs/mo-235589.lean#L2926-L3606 (via LTS Wiki)
private lemma exists_holo_primitive {W:Set ℂ} (hWo:IsOpen W) (hWb:Bornology.IsBounded W)
    (hWconn:IsConnected W) (hWc:IsPreconnected Wᶜ) {f:ℂ → ℂ}
    (hf:DifferentiableOn ℂ f W) :
    ∃ F:ℂ → ℂ,∀ z ∈ W,HasDerivAt F (f z) z:=by
  have hfc:ContinuousOn f W:=hf.continuousOn
  let dyad (k:ℕ) (p:ℤ × ℤ):ℂ:=gPt ((2:ℝ)⁻¹ ^ k) p
  have hdyad_near:∀ z ∈ W,∀ ε > (0:ℝ),∃ (k:ℕ) (p:ℤ × ℤ),
      k ≥ 1 ∧ dyad k p ∈ Metric.ball z ε:=by
    intro z _ ε hε
    obtain ⟨k,hk⟩:=exists_nat_gt (2 / ε)
    let k':=k + 1
    have hh:0 < (2:ℝ)⁻¹ ^ k':=by positivity
    have hlt:(2:ℝ)⁻¹ ^ k' < ε / 2:=by
      have h1:(k':ℝ) < (2:ℝ) ^ k':=by
        exact_mod_cast Nat.lt_two_pow_self (n:=k')
      have h2:2 / ε < (2:ℝ) ^ k':=lt_trans (lt_trans hk (by simp [k'])) h1
      rw [inv_pow,inv_lt_comm₀ (by positivity) (half_pos hε),inv_div]
      exact h2
    let p:ℤ × ℤ:=(⌊z.re / (2:ℝ)⁻¹ ^ k'⌋,⌊z.im / (2:ℝ)⁻¹ ^ k'⌋)
    refine ⟨k',p,Nat.succ_pos k,mem_ball_iff_norm.mpr ?_⟩
    have hr:|(dyad k' p).re - z.re| < (2:ℝ)⁻¹ ^ k':=by
      have hdr:(dyad k' p).re = (p.1:ℝ) * (2:ℝ)⁻¹ ^ k':=gPt_re _ _
      rw [hdr]
      have h1:(p.1:ℝ) * (2:ℝ)⁻¹ ^ k' ≤ z.re :=
        (le_div_iff₀ hh).mp (Int.floor_le (z.re / (2:ℝ)⁻¹ ^ k'))
      have h2:z.re < ((p.1:ℝ) + 1) * (2:ℝ)⁻¹ ^ k' :=
        (div_lt_iff₀ hh).mp (Int.lt_floor_add_one (z.re / (2:ℝ)⁻¹ ^ k'))
      rw [abs_lt]; constructor <;> nlinarith
    have hi:|(dyad k' p).im - z.im| < (2:ℝ)⁻¹ ^ k':=by
      simp only [dyad,gPt,Complex.add_im,Complex.ofReal_im,Complex.mul_im,Complex.ofReal_re,
        Complex.I_im,mul_one,Complex.I_re,mul_zero,add_zero,zero_add]
      have h1:(p.2:ℝ) * (2:ℝ)⁻¹ ^ k' ≤ z.im :=
        (le_div_iff₀ hh).mp (Int.floor_le (z.im / (2:ℝ)⁻¹ ^ k'))
      have h2:z.im < ((p.2:ℝ) + 1) * (2:ℝ)⁻¹ ^ k' :=
        (div_lt_iff₀ hh).mp (Int.lt_floor_add_one (z.im / (2:ℝ)⁻¹ ^ k'))
      rw [abs_lt]; constructor <;> nlinarith
    calc ‖dyad k' p - z‖ ≤ |(dyad k' p).re - z.re| + |(dyad k' p).im - z.im|:=by
          simpa using Complex.norm_le_abs_re_add_abs_im (dyad k' p - z)
      _ < ε / 2 + ε / 2:=add_lt_add (hr.trans hlt) (hi.trans hlt)
      _ = ε:=add_halves ε
  have hscale:∀ (m k:ℕ) (p:ℤ × ℤ) (l:List GridDir),
      pathIn W ((2:ℝ)⁻¹ ^ k) p l →
      pathEnd ((2 ^ m:ℤ) * p.1,(2 ^ m:ℤ) * p.2) (pathDouble^[m] l) =
        ((2 ^ m:ℤ) * (pathEnd p l).1,(2 ^ m:ℤ) * (pathEnd p l).2) ∧
      pathIn W ((2:ℝ)⁻¹ ^ (k + m)) ((2 ^ m:ℤ) * p.1,(2 ^ m:ℤ) * p.2) (pathDouble^[m] l) ∧
      pathInt f ((2:ℝ)⁻¹ ^ (k + m)) ((2 ^ m:ℤ) * p.1,(2 ^ m:ℤ) * p.2) (pathDouble^[m] l) =
        pathInt f ((2:ℝ)⁻¹ ^ k) p l:=by
    intro m; induction m with
    | zero =>
      intro k p l hl
      change pathEnd (1 * p.1,1 * p.2) l = (1 * (pathEnd p l).1,1 * (pathEnd p l).2) ∧
        pathIn W ((2:ℝ)⁻¹ ^ k) (1 * p.1,1 * p.2) l ∧
        pathInt f ((2:ℝ)⁻¹ ^ k) (1 * p.1,1 * p.2) l = pathInt f ((2:ℝ)⁻¹ ^ k) p l
      refine ⟨by simp,?_,by simp⟩
      simpa only [one_mul,Prod.mk.eta] using hl
    | succ n ih =>
      intro k p l hl
      obtain ⟨he,hi,hint⟩:=ih k p l hl
      have hh:0 < (2:ℝ)⁻¹ ^ (k + n):=by positivity
      have hpow:(2:ℝ)⁻¹ ^ (k + n) / 2 = (2:ℝ)⁻¹ ^ (k + (n + 1)):=by
        rw [← add_assoc,pow_succ]; ring
      have hmul:∀ a:ℤ,(2:ℤ) * ((2 ^ n:ℤ) * a) = (2 ^ (n + 1):ℤ) * a:=fun a => by
        rw [pow_succ']; ring
      rw [Function.iterate_succ_apply']
      refine ⟨?_,?_,?_⟩
      · have:=pathEnd_double ((2 ^ n:ℤ) * p.1,(2 ^ n:ℤ) * p.2) (pathDouble^[n] l)
        simpa [hmul,he] using this
      · have:=pathIn_double hh hi
        rwa [hpow,hmul,hmul] at this
      · have:=pathInt_double hfc hh hi
        rwa [hpow,hmul,hmul,hint] at this
  let lInt:ℂ → ℂ → ℂ:=fun w z =>
    (∫ x in w.re..z.re,f ((x:ℂ) + (w.im:ℂ) * I)) +
      I * (∫ y in w.im..z.im,f ((z.re:ℂ) + (y:ℂ) * I))
  let hSteps (dx:ℤ):List GridDir :=
    if 0 ≤ dx then List.replicate dx.natAbs .right else List.replicate dx.natAbs .left
  let vSteps (dy:ℤ):List GridDir :=
    if 0 ≤ dy then List.replicate dy.natAbs .up else List.replicate dy.natAbs .down
  let hvPath (p q:ℤ × ℤ):List GridDir:=hSteps (q.1 - p.1) ++ vSteps (q.2 - p.2)
  have hrep_h:∀ (k:ℕ) (p:ℤ × ℤ) (dx:ℤ) {c:ℂ} {ε:ℝ},
      Metric.ball c ε ⊆ W → dyad k p ∈ Metric.ball c ε →
      dyad k (p.1 + dx,p.2) ∈ Metric.ball c ε →
      pathEnd p (hSteps dx) = (p.1 + dx,p.2) ∧
      pathIn W ((2:ℝ)⁻¹ ^ k) p (hSteps dx) ∧
      pathInt f ((2:ℝ)⁻¹ ^ k) p (hSteps dx) =
        ∫ x in ((p.1:ℝ) * (2:ℝ)⁻¹ ^ k)..(((p.1 + dx:ℤ):ℝ) * (2:ℝ)⁻¹ ^ k),
          f ((x:ℂ) + ((p.2:ℝ) * (2:ℝ)⁻¹ ^ k:ℝ) * I):=by
    intro k p dx c ε hcW hp hq
    let h:=(2:ℝ)⁻¹ ^ k
    have hh:0 < h:=by positivity
    have hmem_seg:∀ x ∈ Set.uIcc ((p.1:ℝ) * h) (((p.1 + dx:ℤ):ℝ) * h),
        (x:ℂ) + ((p.2:ℝ) * h:ℝ) * I ∈ Metric.ball c ε:=by
      intro x hx
      have hconv:=convex_ball c ε hp hq
      rw [Set.mem_uIcc] at hx
      let a:=(p.1:ℝ) * h; let b:=((p.1 + dx:ℤ):ℝ) * h
      by_cases hab:a = b
      · have hxa:x = a:=by rcases hx with ⟨h1,h2⟩ | ⟨h1,h2⟩ <;> linarith
        simpa only [hxa,a,dyad,gPt,h] using hp
      · let t:ℝ:=(x - a) / (b - a)
        have ht:0 ≤ t ∧ t ≤ 1:=by
          rcases hx with ⟨h1,h2⟩ | ⟨h1,h2⟩
          · have hlt:a < b:=lt_of_le_of_ne (h1.trans h2) hab
            exact ⟨div_nonneg (by linarith) (sub_pos.mpr hlt).le,
              (div_le_one (sub_pos.mpr hlt)).mpr (by linarith)⟩
          · have hlt:b < a:=lt_of_le_of_ne (h1.trans h2) (Ne.symm hab)
            have:t = (a - x) / (a - b):=by simp only [t]; rw [← neg_div_neg_eq]; ring_nf
            rw [this]
            exact ⟨div_nonneg (by linarith) (sub_pos.mpr hlt).le,
              (div_le_one (sub_pos.mpr hlt)).mpr (by linarith)⟩
        have hcomb:(1 - t) • dyad k p + t • dyad k (p.1 + dx,p.2) =
            (x:ℂ) + ((p.2:ℝ) * h:ℝ) * I:=by
          have htx:(1 - t) * a + t * b = x:=by
            have hne:b - a ≠ 0:=sub_ne_zero.mpr (Ne.symm hab)
            simp only [t]; field_simp; ring
          apply Complex.ext
          · simp only [dyad,gPt,Complex.add_re,Complex.real_smul,Complex.mul_re,
              Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,mul_zero,
              sub_self,add_zero,zero_mul]
            rw [sub_zero,sub_zero]; exact htx
          · simp only [dyad,gPt,Complex.add_im,Complex.real_smul,Complex.mul_im,
              Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,mul_zero,
              mul_one,add_zero,zero_add]
            ring
        rw [← hcomb]
        exact hconv (sub_nonneg.mpr ht.2) ht.1 (by ring)
    have hpos:∀ (n:ℕ) (r:ℤ × ℤ),
        (∀ x ∈ Icc ((r.1:ℝ) * h) (((r.1 + n:ℤ):ℝ) * h),
          (x:ℂ) + ((r.2:ℝ) * h:ℝ) * I ∈ W) →
        pathEnd r (List.replicate n .right) = (r.1 + n,r.2) ∧
        pathIn W h r (List.replicate n .right) ∧
        pathInt f h r (List.replicate n .right) =
          ∫ x in ((r.1:ℝ) * h)..(((r.1 + n:ℤ):ℝ) * h),
            f ((x:ℂ) + ((r.2:ℝ) * h:ℝ) * I):=by
      intro n; induction n with
      | zero => intro r _; simp [pathEnd,pathIn,pathInt]
      | succ m ih =>
        intro r hr
        have h1:∀ x ∈ Icc ((r.1:ℝ) * h) (((r.1 + 1:ℤ):ℝ) * h),
            (x:ℂ) + ((r.2:ℝ) * h:ℝ) * I ∈ W:=fun x hx =>
          hr x ⟨hx.1,hx.2.trans (by push_cast; nlinarith)⟩
        have h2:∀ x ∈ Icc (((r.1 + 1:ℤ):ℝ) * h) (((r.1 + 1 + m:ℤ):ℝ) * h),
            (x:ℂ) + ((r.2:ℝ) * h:ℝ) * I ∈ W:=fun x hx =>
          hr x ⟨(by push_cast at hx ⊢; linarith [hx.1]),
            (by push_cast at hx ⊢; linarith [hx.2])⟩
        obtain ⟨he,hi,hint⟩:=ih (r.1 + 1,r.2) h2
        rw [List.replicate_succ]
        refine ⟨by
          simp only [pathEnd,pAdd,dirStep,add_zero,he]; ext <;> dsimp; omega,
          ⟨by rintro _ ⟨x,hx,rfl⟩; exact h1 x hx,by simpa [pAdd,dirStep] using hi⟩,?_⟩
        simp only [pathInt,stepInt,pAdd,dirStep,add_zero,hint]
        have hi1:IntervalIntegrable (fun x:ℝ => f ((x:ℂ) + ((r.2:ℝ) * h:ℝ) * I))
            volume ((r.1:ℝ) * h) (((r.1 + 1:ℤ):ℝ) * h) :=
          (hfc.comp (by fun_prop) (fun x hx =>
            h1 x (by rwa [Set.uIcc_of_le (by push_cast; linarith)] at hx))).intervalIntegrable
        have hi2:IntervalIntegrable (fun x:ℝ => f ((x:ℂ) + ((r.2:ℝ) * h:ℝ) * I))
            volume (((r.1 + 1:ℤ):ℝ) * h) (((r.1 + 1 + m:ℤ):ℝ) * h) :=
          (hfc.comp (by fun_prop) (fun x hx =>
            h2 x (by rwa [Set.uIcc_of_le (by push_cast; nlinarith)] at hx))).intervalIntegrable
        rw [intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
        congr 1; push_cast; ring
    by_cases hdx:0 ≤ dx
    · have hnat:(dx.natAbs:ℤ) = dx:=Int.natAbs_of_nonneg hdx
      simp only [hSteps,ite_eq_left hdx]
      have:=hpos dx.natAbs p fun x hx => hcW (hmem_seg x (by
        have hd0:(0:ℝ) ≤ (dx:ℝ):=by exact_mod_cast hdx
        rw [hnat] at hx; rw [Set.uIcc_of_le (by push_cast; nlinarith)]; exact hx))
      simpa [h,hnat] using this
    · have hdx':dx < 0:=not_le.mp hdx
      have hnat:(dx.natAbs:ℤ) = -dx:=Int.ofNat_natAbs_of_nonpos hdx'.le
      have hrev:pathRev (List.replicate dx.natAbs .right) = List.replicate dx.natAbs .left:=by
        induction dx.natAbs with
        | zero => rfl
        | succ m ihm =>
          rw [List.replicate_succ,pathRev,ihm,dirRev,List.replicate_succ']
      obtain ⟨he,hi,hint⟩:=hpos dx.natAbs (p.1 + dx,p.2) fun x hx => hcW (hmem_seg x (by
        have hsub:p.1 + dx + (dx.natAbs:ℤ) = p.1:=by omega
        rw [hsub] at hx
        have hd0:(dx:ℝ) < 0:=by exact_mod_cast hdx'
        rw [Set.uIcc_of_ge (by push_cast; nlinarith)]; exact hx))
      have hpe:(p.1 + dx + (dx.natAbs:ℤ),p.2) = p:=by ext <;> dsimp; omega
      rw [hpe] at he
      dsimp only at hint
      have hpe1:p.1 + dx + (dx.natAbs:ℤ) = p.1:=by omega
      rw [hpe1] at hint
      simp only [hSteps,ite_eq_right hdx,← hrev]
      refine ⟨by simpa [he] using pathEnd_rev (p.1 + dx,p.2) (List.replicate dx.natAbs .right),
        by simpa [h,he] using pathIn_rev hi,?_⟩
      have hpr:=pathInt_rev f h (p.1 + dx,p.2) (List.replicate dx.natAbs .right)
      rw [he,hint,← intervalIntegral.integral_symm] at hpr
      exact hpr
  have hrep_v:∀ (k:ℕ) (p:ℤ × ℤ) (dy:ℤ) {c:ℂ} {ε:ℝ},
      Metric.ball c ε ⊆ W → dyad k p ∈ Metric.ball c ε →
      dyad k (p.1,p.2 + dy) ∈ Metric.ball c ε →
      pathEnd p (vSteps dy) = (p.1,p.2 + dy) ∧
      pathIn W ((2:ℝ)⁻¹ ^ k) p (vSteps dy) ∧
      pathInt f ((2:ℝ)⁻¹ ^ k) p (vSteps dy) =
        I * ∫ y in ((p.2:ℝ) * (2:ℝ)⁻¹ ^ k)..(((p.2 + dy:ℤ):ℝ) * (2:ℝ)⁻¹ ^ k),
          f (((p.1:ℝ) * (2:ℝ)⁻¹ ^ k:ℝ) + (y:ℂ) * I):=by
    intro k p dy c ε hcW hp hq
    let h:=(2:ℝ)⁻¹ ^ k
    have hh:0 < h:=by positivity
    have hmem_seg:∀ y ∈ Set.uIcc ((p.2:ℝ) * h) (((p.2 + dy:ℤ):ℝ) * h),
        ((p.1:ℝ) * h:ℝ) + (y:ℂ) * I ∈ Metric.ball c ε:=by
      intro y hy
      have hconv:=convex_ball c ε hp hq
      rw [Set.mem_uIcc] at hy
      let a:=(p.2:ℝ) * h; let b:=((p.2 + dy:ℤ):ℝ) * h
      by_cases hab:a = b
      · have hya:y = a:=by rcases hy with ⟨h1,h2⟩ | ⟨h1,h2⟩ <;> linarith
        simpa only [hya,a,dyad,gPt,h] using hp
      · let t:ℝ:=(y - a) / (b - a)
        have ht:0 ≤ t ∧ t ≤ 1:=by
          rcases hy with ⟨h1,h2⟩ | ⟨h1,h2⟩
          · have hlt:a < b:=lt_of_le_of_ne (h1.trans h2) hab
            exact ⟨div_nonneg (by linarith) (sub_pos.mpr hlt).le,
              (div_le_one (sub_pos.mpr hlt)).mpr (by linarith)⟩
          · have hlt:b < a:=lt_of_le_of_ne (h1.trans h2) (Ne.symm hab)
            have:t = (a - y) / (a - b):=by simp only [t]; rw [← neg_div_neg_eq]; ring_nf
            rw [this]
            exact ⟨div_nonneg (by linarith) (sub_pos.mpr hlt).le,
              (div_le_one (sub_pos.mpr hlt)).mpr (by linarith)⟩
        have hcomb:(1 - t) • dyad k p + t • dyad k (p.1,p.2 + dy) =
            ((p.1:ℝ) * h:ℝ) + (y:ℂ) * I:=by
          have hty:(1 - t) * a + t * b = y:=by
            have hne:b - a ≠ 0:=sub_ne_zero.mpr (Ne.symm hab)
            simp only [t]; field_simp; ring
          apply Complex.ext
          · simp only [dyad,gPt,Complex.add_re,Complex.real_smul,Complex.mul_re,
              Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,mul_zero,
              sub_self,add_zero,zero_mul]
            ring
          · simp only [dyad,gPt,Complex.add_im,Complex.real_smul,Complex.mul_im,
              Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,mul_zero,
              mul_one,add_zero,zero_add]
            simp only [zero_mul,add_zero]; exact hty
        rw [← hcomb]
        exact hconv (sub_nonneg.mpr ht.2) ht.1 (by ring)
    have hpos:∀ (n:ℕ) (r:ℤ × ℤ),
        (∀ y ∈ Icc ((r.2:ℝ) * h) (((r.2 + n:ℤ):ℝ) * h),
          ((r.1:ℝ) * h:ℝ) + (y:ℂ) * I ∈ W) →
        pathEnd r (List.replicate n .up) = (r.1,r.2 + n) ∧
        pathIn W h r (List.replicate n .up) ∧
        pathInt f h r (List.replicate n .up) =
          I * ∫ y in ((r.2:ℝ) * h)..(((r.2 + n:ℤ):ℝ) * h),
            f (((r.1:ℝ) * h:ℝ) + (y:ℂ) * I):=by
      intro n; induction n with
      | zero => intro r _; simp [pathEnd,pathIn,pathInt]
      | succ m ih =>
        intro r hr
        have h1:∀ y ∈ Icc ((r.2:ℝ) * h) (((r.2 + 1:ℤ):ℝ) * h),
            ((r.1:ℝ) * h:ℝ) + (y:ℂ) * I ∈ W:=fun y hy =>
          hr y ⟨hy.1,hy.2.trans (by push_cast; nlinarith)⟩
        have h2:∀ y ∈ Icc (((r.2 + 1:ℤ):ℝ) * h) (((r.2 + 1 + m:ℤ):ℝ) * h),
            ((r.1:ℝ) * h:ℝ) + (y:ℂ) * I ∈ W:=fun y hy =>
          hr y ⟨(by push_cast at hy ⊢; linarith [hy.1]),
            (by push_cast at hy ⊢; linarith [hy.2])⟩
        obtain ⟨he,hi,hint⟩:=ih (r.1,r.2 + 1) h2
        rw [List.replicate_succ]
        have hstp:pAdd r (dirStep .up) = (r.1,r.2 + 1):=by simp [pAdd,dirStep]
        refine ⟨by rw [pathEnd,hstp,he]; ext <;> dsimp; omega,
          ⟨by rintro _ ⟨y,hy,rfl⟩; exact h1 y hy,by simpa [pAdd,dirStep] using hi⟩,?_⟩
        simp only [pathInt,stepInt,pAdd,dirStep,add_zero,hint,← mul_add]
        congr 1
        have hi1:IntervalIntegrable (fun y:ℝ => f (((r.1:ℝ) * h:ℝ) + (y:ℂ) * I))
            volume ((r.2:ℝ) * h) (((r.2 + 1:ℤ):ℝ) * h) :=
          (hfc.comp (by fun_prop) (fun y hy =>
            h1 y (by rwa [Set.uIcc_of_le (by push_cast; linarith)] at hy))).intervalIntegrable
        have hi2:IntervalIntegrable (fun y:ℝ => f (((r.1:ℝ) * h:ℝ) + (y:ℂ) * I))
            volume (((r.2 + 1:ℤ):ℝ) * h) (((r.2 + 1 + m:ℤ):ℝ) * h) :=
          (hfc.comp (by fun_prop) (fun y hy =>
            h2 y (by rwa [Set.uIcc_of_le (by push_cast; nlinarith)] at hy))).intervalIntegrable
        rw [intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
        congr 1; push_cast; ring
    by_cases hdy:0 ≤ dy
    · have hnat:(dy.natAbs:ℤ) = dy:=Int.natAbs_of_nonneg hdy
      simp only [vSteps,ite_eq_left hdy]
      have:=hpos dy.natAbs p fun y hy => hcW (hmem_seg y (by
        have hd0:(0:ℝ) ≤ (dy:ℝ):=by exact_mod_cast hdy
        rw [hnat] at hy; rw [Set.uIcc_of_le (by push_cast; nlinarith)]; exact hy))
      simpa [h,hnat] using this
    · have hdy':dy < 0:=not_le.mp hdy
      have hrev:pathRev (List.replicate dy.natAbs .up) = List.replicate dy.natAbs .down:=by
        induction dy.natAbs with
        | zero => rfl
        | succ m ihm =>
          rw [List.replicate_succ,pathRev,ihm,dirRev,List.replicate_succ']
      obtain ⟨he,hi,hint⟩:=hpos dy.natAbs (p.1,p.2 + dy) fun y hy => hcW (hmem_seg y (by
        have hsub:p.2 + dy + (dy.natAbs:ℤ) = p.2:=by omega
        have hd0:(dy:ℝ) < 0:=by exact_mod_cast hdy'
        rw [hsub] at hy; rw [Set.uIcc_of_ge (by push_cast; nlinarith)]; exact hy))
      have hpe:(p.1,p.2 + dy + (dy.natAbs:ℤ)) = p:=by ext <;> dsimp; omega
      rw [hpe] at he
      dsimp only at hint
      have hpe2:p.2 + dy + (dy.natAbs:ℤ) = p.2:=by omega
      rw [hpe2] at hint
      simp only [vSteps,ite_eq_right hdy,← hrev]
      refine ⟨by simpa [he] using pathEnd_rev (p.1,p.2 + dy) (List.replicate dy.natAbs .up),
        by simpa [h,he] using pathIn_rev hi,?_⟩
      have hpr:=pathInt_rev f h (p.1,p.2 + dy) (List.replicate dy.natAbs .up)
      rw [he,hint,← mul_neg,← intervalIntegral.integral_symm] at hpr
      exact hpr
  have hpt_in_W:∀ {c:ℂ} {ε:ℝ},0 < ε → Metric.ball c ε ⊆ W →
      ∀ {x y:ℝ},|x - c.re| < ε / 2 → |y - c.im| < ε / 2 → (x:ℂ) + (y:ℂ) * I ∈ W:=by
    intro c ε _ hcW x y hx hy
    refine hcW (mem_ball_iff_norm.mpr ?_)
    calc ‖((x:ℂ) + (y:ℂ) * I) - c‖
        ≤ |(((x:ℂ) + (y:ℂ) * I) - c).re| + |(((x:ℂ) + (y:ℂ) * I) - c).im| :=
          Complex.norm_le_abs_re_add_abs_im _
      _ = |x - c.re| + |y - c.im|:=by simp
      _ < ε / 2 + ε / 2:=add_lt_add hx hy
      _ = ε:=add_halves ε
  have huIcc_re:∀ {c a b:ℂ} {r:ℝ},a ∈ Metric.ball c r → b ∈ Metric.ball c r →
      ∀ x ∈ Set.uIcc a.re b.re,|x - c.re| < r:=by
    intro c a b r ha hb x hx
    have h1:=(Complex.abs_re_le_norm (a - c)).trans_lt (mem_ball_iff_norm.mp ha)
    have h2:=(Complex.abs_re_le_norm (b - c)).trans_lt (mem_ball_iff_norm.mp hb)
    simp only [Complex.sub_re] at h1 h2
    rcases Set.mem_uIcc.mp hx with ⟨g1,g2⟩ | ⟨g1,g2⟩ <;>
      exact abs_lt.mpr ⟨by linarith [(abs_lt.mp h1).1,(abs_lt.mp h2).1],
                        by linarith [(abs_lt.mp h1).2,(abs_lt.mp h2).2]⟩
  have huIcc_im:∀ {c a b:ℂ} {r:ℝ},a ∈ Metric.ball c r → b ∈ Metric.ball c r →
      ∀ y ∈ Set.uIcc a.im b.im,|y - c.im| < r:=by
    intro c a b r ha hb y hy
    have h1:=(Complex.abs_im_le_norm (a - c)).trans_lt (mem_ball_iff_norm.mp ha)
    have h2:=(Complex.abs_im_le_norm (b - c)).trans_lt (mem_ball_iff_norm.mp hb)
    simp only [Complex.sub_im] at h1 h2
    rcases Set.mem_uIcc.mp hy with ⟨g1,g2⟩ | ⟨g1,g2⟩ <;>
      exact abs_lt.mpr ⟨by linarith [(abs_lt.mp h1).1,(abs_lt.mp h2).1],
                        by linarith [(abs_lt.mp h1).2,(abs_lt.mp h2).2]⟩
  have hlInt_add:∀ {c:ℂ} {ε:ℝ},0 < ε → Metric.ball c ε ⊆ W →
      ∀ {w₁ w₂ z:ℂ},w₁ ∈ Metric.ball c (ε / 2) → w₂ ∈ Metric.ball c (ε / 2) →
      z ∈ Metric.ball c (ε / 2) → lInt w₁ w₂ + lInt w₂ z = lInt w₁ z:=by
    intro c ε hε hcW w₁ w₂ z hw₁ hw₂ hz
    have hhi:∀ {u a b:ℂ},u ∈ Metric.ball c (ε / 2) → a ∈ Metric.ball c (ε / 2) →
        b ∈ Metric.ball c (ε / 2) →
        IntervalIntegrable (fun x:ℝ => f ((x:ℂ) + (u.im:ℂ) * I)) volume a.re b.re :=
      fun {u a b} hu ha hb => (hfc.comp (by fun_prop) fun x hx =>
        hpt_in_W hε hcW (huIcc_re ha hb x hx) (huIcc_im hu hu u.im (by simp))).intervalIntegrable
    have hvi:∀ {u a b:ℂ},u ∈ Metric.ball c (ε / 2) → a ∈ Metric.ball c (ε / 2) →
        b ∈ Metric.ball c (ε / 2) →
        IntervalIntegrable (fun y:ℝ => f ((u.re:ℂ) + (y:ℂ) * I)) volume a.im b.im :=
      fun {u a b} hu ha hb => (hfc.comp (by fun_prop) fun y hy =>
        hpt_in_W hε hcW (huIcc_re hu hu u.re (by simp)) (huIcc_im ha hb y hy)).intervalIntegrable
    have h1:=intervalIntegral.integral_add_adjacent_intervals
      (hhi hw₁ hw₁ hw₂) (hhi hw₁ hw₂ hz)
    have h2:=intervalIntegral.integral_add_adjacent_intervals
      (hvi hz hw₁ hw₂) (hvi hz hw₂ hz)
    have hcg:=Complex.integral_boundary_rect_eq_zero_of_differentiableOn f
      ((w₂.re:ℂ) + (w₁.im:ℂ) * I) ((z.re:ℂ) + (w₂.im:ℂ) * I)
      (hf.mono fun u hu => by
        have hre:u.re ∈ Set.uIcc w₂.re z.re:=by simpa using hu.1
        have him:u.im ∈ Set.uIcc w₁.im w₂.im:=by simpa using hu.2
        have hueq:((u.re:ℂ) + (u.im:ℂ) * I) = u:=Complex.re_add_im u
        rw [← hueq]
        exact hpt_in_W hε hcW (huIcc_re hw₂ hz u.re hre) (huIcc_im hw₁ hw₂ u.im him))
    have hre1:((w₂.re:ℂ) + (w₁.im:ℂ) * I).re = w₂.re:=by simp
    have him1:((w₂.re:ℂ) + (w₁.im:ℂ) * I).im = w₁.im:=by simp
    have hre2:((z.re:ℂ) + (w₂.im:ℂ) * I).re = z.re:=by simp
    have him2:((z.re:ℂ) + (w₂.im:ℂ) * I).im = w₂.im:=by simp
    rw [hre1,him1,hre2,him2] at hcg
    dsimp only [lInt]
    linear_combination h1 + I * h2 - hcg
  have hlInt_deriv:∀ {c:ℂ} {ε:ℝ},0 < ε → Metric.ball c ε ⊆ W →
      ∀ {w z:ℂ},w ∈ Metric.ball c (ε / 2) → z ∈ Metric.ball c (ε / 2) →
      HasDerivAt (lInt w) (f z) z:=by
    intro c ε hε hcW w z hw hz
    rw [hasDerivAt_iff_isLittleO,Asymptotics.isLittleO_iff]
    intro η hη
    have hzW:z ∈ W:=hcW (Metric.ball_subset_ball (by linarith) hz)
    obtain ⟨δ₁,hδ₁,Hδ₁⟩:=Metric.continuousAt_iff.mp (hfc.continuousAt (hWo.mem_nhds hzW))
      (η / 2) (half_pos hη)
    obtain ⟨δ₂,hδ₂,Hδ₂⟩:=Metric.isOpen_iff.mp Metric.isOpen_ball z hz
    let δ:=min (δ₁ / 2) δ₂
    have hδ:0 < δ:=lt_min (half_pos hδ₁) hδ₂
    filter_upwards [Metric.ball_mem_nhds z hδ] with z' hz'
    have hz'b:z' ∈ Metric.ball c (ε / 2) :=
      Hδ₂ (lt_of_lt_of_le (mem_ball.mp hz') (min_le_right _ _))
    have hz'd:‖z' - z‖ < δ₁ / 2 :=
      lt_of_lt_of_le (mem_ball_iff_norm.mp hz') (min_le_left _ _)
    have hdiff:lInt w z' - lInt w z = lInt z z':=by
      linear_combination -(hlInt_add hε hcW hw hz hz'b)
    have hlin:(z' - z) • f z =
        (∫ _ in z.re..z'.re,f z) + I * (∫ _ in z.im..z'.im,f z):=by
      simp only [smul_eq_mul,intervalIntegral.integral_const,real_smul]
      have hre:((z'.re - z.re:ℝ):ℂ) + I * ((z'.im - z.im:ℝ):ℂ) = z' - z:=by
        apply Complex.ext <;> simp
      linear_combination -f z * hre
    have hi1:IntervalIntegrable (fun x:ℝ => f ((x:ℂ) + (z.im:ℂ) * I)) volume z.re z'.re :=
      (hfc.comp (by fun_prop) fun x hx =>
        hpt_in_W hε hcW (huIcc_re hz hz'b x hx) (huIcc_im hz hz z.im (by simp))).intervalIntegrable
    have hi2:IntervalIntegrable (fun y:ℝ => f ((z.re + (z'.re - z.re):ℝ) + (y:ℂ) * I))
        volume z.im z'.im:=by
      simp only [add_sub_cancel]
      exact (hfc.comp (by fun_prop) fun y hy =>
        hpt_in_W hε hcW (huIcc_re hz'b hz'b z'.re (by simp))
          (huIcc_im hz hz'b y hy)).intervalIntegrable
    simp only [add_sub_cancel] at hi2
    rw [hdiff,hlin]
    dsimp only [lInt]
    rw [show ((∫ x in z.re..z'.re,f ((x:ℂ) + (z.im:ℂ) * I)) +
          I * ∫ y in z.im..z'.im,f ((z'.re:ℂ) + (y:ℂ) * I)) -
        ((∫ _ in z.re..z'.re,f z) + I * ∫ _ in z.im..z'.im,f z) =
        (∫ x in z.re..z'.re,(f ((x:ℂ) + (z.im:ℂ) * I) - f z)) +
        I * (∫ y in z.im..z'.im,(f ((z'.re:ℂ) + (y:ℂ) * I) - f z)) by
      rw [intervalIntegral.integral_sub hi1 intervalIntegrable_const,
          intervalIntegral.integral_sub hi2 intervalIntegrable_const]; ring]
    have hb1:‖∫ x in z.re..z'.re,(f ((x:ℂ) + (z.im:ℂ) * I) - f z)‖ ≤
        (η / 2) * |z'.re - z.re|:=by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun x hx => le_of_lt ?_
      have hxd:|x - z.re| ≤ |z'.re - z.re|:=by
        rcases Set.mem_uIoc.mp hx with ⟨h1,h2⟩ | ⟨h1,h2⟩
        · rw [abs_of_nonneg (by linarith),abs_of_nonneg (by linarith)]; linarith
        · rw [abs_of_nonpos (by linarith),abs_of_nonpos (by linarith)]; linarith
      have hd:dist ((x:ℂ) + (z.im:ℂ) * I) z < δ₁:=by
        rw [dist_eq_norm]
        have hn:‖((x:ℂ) + (z.im:ℂ) * I) - z‖ = |x - z.re|:=by
          have:((x:ℂ) + (z.im:ℂ) * I) - z = ((x - z.re:ℝ):ℂ):=by
            apply Complex.ext <;> simp
          rw [this,Complex.norm_real,Real.norm_eq_abs]
        rw [hn]
        have hre_le:|z'.re - z.re| ≤ ‖z' - z‖:=by
          simpa using Complex.abs_re_le_norm (z' - z)
        linarith
      simpa [dist_eq_norm] using Hδ₁ hd
    have hb2:‖∫ y in z.im..z'.im,(f ((z'.re:ℂ) + (y:ℂ) * I) - f z)‖ ≤
        (η / 2) * |z'.im - z.im|:=by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun y hy => le_of_lt ?_
      have hyd:|y - z.im| ≤ |z'.im - z.im|:=by
        rcases Set.mem_uIoc.mp hy with ⟨h1,h2⟩ | ⟨h1,h2⟩
        · rw [abs_of_nonneg (by linarith),abs_of_nonneg (by linarith)]; linarith
        · rw [abs_of_nonpos (by linarith),abs_of_nonpos (by linarith)]; linarith
      have hd:dist ((z'.re:ℂ) + (y:ℂ) * I) z < δ₁:=by
        rw [dist_eq_norm]
        have h1:‖((z'.re:ℂ) + (y:ℂ) * I) - z‖ ≤ |z'.re - z.re| + |y - z.im|:=by
          simpa using Complex.norm_le_abs_re_add_abs_im (((z'.re:ℂ) + (y:ℂ) * I) - z)
        have hre_le:|z'.re - z.re| ≤ ‖z' - z‖:=by simpa using Complex.abs_re_le_norm (z' - z)
        have him_le:|z'.im - z.im| ≤ ‖z' - z‖:=by simpa using Complex.abs_im_le_norm (z' - z)
        linarith
      simpa [dist_eq_norm] using Hδ₁ hd
    have hre_le:|z'.re - z.re| ≤ ‖z' - z‖:=by simpa using Complex.abs_re_le_norm (z' - z)
    have him_le:|z'.im - z.im| ≤ ‖z' - z‖:=by simpa using Complex.abs_im_le_norm (z' - z)
    calc ‖(∫ x in z.re..z'.re,(f ((x:ℂ) + (z.im:ℂ) * I) - f z)) +
            I * (∫ y in z.im..z'.im,(f ((z'.re:ℂ) + (y:ℂ) * I) - f z))‖
        ≤ ‖∫ x in z.re..z'.re,(f ((x:ℂ) + (z.im:ℂ) * I) - f z)‖ +
            ‖I * (∫ y in z.im..z'.im,(f ((z'.re:ℂ) + (y:ℂ) * I) - f z))‖:=norm_add_le _ _
      _ ≤ (η / 2) * |z'.re - z.re| + (η / 2) * |z'.im - z.im|:=by
          rw [norm_mul,Complex.norm_I,one_mul]; exact add_le_add hb1 hb2
      _ ≤ (η / 2) * ‖z' - z‖ + (η / 2) * ‖z' - z‖ :=
          add_le_add (mul_le_mul_of_nonneg_left hre_le (by positivity))
            (mul_le_mul_of_nonneg_left him_le (by positivity))
      _ = η * ‖z' - z‖:=by ring
  -- Connecting two dyadic points in ball c (ε / 2) via hvPath
  have hhv:∀ (k:ℕ) (p q:ℤ × ℤ) {c:ℂ} {ε:ℝ},0 < ε → Metric.ball c ε ⊆ W →
      dyad k p ∈ Metric.ball c (ε / 2) → dyad k q ∈ Metric.ball c (ε / 2) →
      pathEnd p (hvPath p q) = q ∧
      pathIn W ((2:ℝ)⁻¹ ^ k) p (hvPath p q) ∧
      pathInt f ((2:ℝ)⁻¹ ^ k) p (hvPath p q) = lInt (dyad k p) (dyad k q):=by
    intro k p q c ε _ hcW hp hq
    have hmid:dyad k (q.1,p.2) ∈ Metric.ball c ε:=by
      rw [mem_ball_iff_norm]
      have hr:|(dyad k q).re - c.re| < ε / 2 :=
        (Complex.abs_re_le_norm (dyad k q - c)).trans_lt (mem_ball_iff_norm.mp hq)
      have hi:|(dyad k p).im - c.im| < ε / 2 :=
        (Complex.abs_im_le_norm (dyad k p - c)).trans_lt (mem_ball_iff_norm.mp hp)
      have h1:‖dyad k (q.1,p.2) - c‖ ≤
          |(dyad k (q.1,p.2)).re - c.re| + |(dyad k (q.1,p.2)).im - c.im|:=by
        simpa using Complex.norm_le_abs_re_add_abs_im (dyad k (q.1,p.2) - c)
      have h2:(dyad k (q.1,p.2)).re = (dyad k q).re:=by
        have a:(dyad k (q.1,p.2)).re = (q.1:ℝ) * (2:ℝ)⁻¹ ^ k:=gPt_re _ _
        have b:(dyad k q).re = (q.1:ℝ) * (2:ℝ)⁻¹ ^ k:=gPt_re _ _
        exact a.trans b.symm
      have h3:(dyad k (q.1,p.2)).im = (dyad k p).im:=by
        have a:(dyad k (q.1,p.2)).im = (p.2:ℝ) * (2:ℝ)⁻¹ ^ k:=gPt_im _ _
        have b:(dyad k p).im = (p.2:ℝ) * (2:ℝ)⁻¹ ^ k:=gPt_im _ _
        exact a.trans b.symm
      rw [h2,h3] at h1
      linarith
    have hsub:Metric.ball c (ε / 2) ⊆ Metric.ball c ε:=Metric.ball_subset_ball (by linarith)
    have hpe:(p.1 + (q.1 - p.1),p.2) = (q.1,p.2):=by ext <;> simp
    have hqe:(q.1,p.2 + (q.2 - p.2)) = q:=by ext <;> simp
    obtain ⟨he1,hi1,hint1⟩:=hrep_h k p (q.1 - p.1) hcW (hsub hp) (hpe.symm ▸ hmid)
    obtain ⟨he2,hi2,hint2⟩:=hrep_v k (q.1,p.2) (q.2 - p.2) hcW hmid (hqe.symm ▸ hsub hq)
    rw [hpe] at he1
    rw [hqe] at he2
    have h1r:p.1 + (q.1 - p.1) = q.1:=by omega
    have h2r:p.2 + (q.2 - p.2) = q.2:=by omega
    rw [h1r] at hint1; rw [h2r] at hint2
    refine ⟨by dsimp only [hvPath]; rw [pathEnd_append,he1,he2],
      (pathIn_append _ _ _ _ _).mpr ⟨hi1,he1.symm ▸ hi2⟩,?_⟩
    dsimp only [hvPath]; rw [pathInt_append,he1,hint1,hint2]
    have hpr:(dyad k p).re = (p.1:ℝ) * (2:ℝ)⁻¹ ^ k:=gPt_re _ _
    have hpi:(dyad k p).im = (p.2:ℝ) * (2:ℝ)⁻¹ ^ k:=gPt_im _ _
    have hqr:(dyad k q).re = (q.1:ℝ) * (2:ℝ)⁻¹ ^ k:=gPt_re _ _
    have hqi:(dyad k q).im = (q.2:ℝ) * (2:ℝ)⁻¹ ^ k:=gPt_im _ _
    dsimp only [lInt]; rw [hpr,hpi,hqr,hqi]
  have hdyad_scale:∀ (m k:ℕ) (p:ℤ × ℤ),
      dyad (k + m) ((2 ^ m:ℤ) * p.1,(2 ^ m:ℤ) * p.2) = dyad k p:=fun m k p => by
    have h1:∀ a:ℤ,(((2 ^ m:ℤ) * a:ℤ):ℝ) * (2:ℝ)⁻¹ ^ (k + m) =
        (a:ℝ) * (2:ℝ)⁻¹ ^ k:=fun a => by
      push_cast
      have h2m:(2:ℝ) ^ m * (2:ℝ)⁻¹ ^ m = 1:=by rw [← mul_pow]; norm_num
      calc (2:ℝ) ^ m * (a:ℝ) * (2:ℝ)⁻¹ ^ (k + m)
          = (a:ℝ) * (2:ℝ)⁻¹ ^ k * ((2:ℝ) ^ m * (2:ℝ)⁻¹ ^ m):=by rw [pow_add]; ring
        _ = (a:ℝ) * (2:ℝ)⁻¹ ^ k:=by rw [h2m,mul_one]
    simp only [dyad,gPt,h1]
  obtain ⟨z₀,hz₀⟩:=hWconn.nonempty
  obtain ⟨ε₀,hε₀,Hε₀⟩:=Metric.isOpen_iff.mp hWo z₀ hz₀
  obtain ⟨k₀,p₀,_,hp₀⟩:=hdyad_near z₀ hz₀ (ε₀ / 2) (half_pos hε₀)
  let sc (m:ℕ) (p:ℤ × ℤ):ℤ × ℤ:=((2 ^ m:ℤ) * p.1,(2 ^ m:ℤ) * p.2)
  have hsc_comp:∀ m₁ m₂ p,sc m₁ (sc m₂ p) = sc (m₂ + m₁) p:=fun m₁ m₂ p => by
    simp only [sc,pow_add]; ext <;> (dsimp; ring)
  let Witness (z:ℂ) (ε:ℝ) (m:ℕ) (p:ℤ × ℤ) (l:List GridDir):Prop :=
    0 < ε ∧ Metric.ball z ε ⊆ W ∧ dyad (k₀ + m) p ∈ Metric.ball z (ε / 2) ∧
      pathIn W ((2:ℝ)⁻¹ ^ (k₀ + m)) (sc m p₀) l ∧ pathEnd (sc m p₀) l = p
  have hwit_step:∀ {z z':ℂ} {ε ε':ℝ} {m:ℕ} {p:ℤ × ℤ} {l:List GridDir},
      Witness z ε m p l → 0 < ε' → Metric.ball z' ε' ⊆ W →
      (Metric.ball z (ε / 2) ∩ Metric.ball z' (ε' / 2)).Nonempty →
      ∃ (m':ℕ) (p':ℤ × ℤ) (l':List GridDir),Witness z' ε' m' p' l' ∧
        pathInt f ((2:ℝ)⁻¹ ^ (k₀ + m')) (sc m' p₀) l' + lInt (dyad (k₀ + m') p') z' =
        pathInt f ((2:ℝ)⁻¹ ^ (k₀ + m)) (sc m p₀) l +
          lInt (dyad (k₀ + m) p) (dyad (k₀ + m') p') + lInt (dyad (k₀ + m') p') z':=by
    rintro z z' ε ε' m p l ⟨hε,hzW,hpb,hli,hle⟩ hε' hz'W ⟨u,hu1,hu2⟩
    have huo:IsOpen (Metric.ball z (ε / 2) ∩ Metric.ball z' (ε' / 2)) :=
      Metric.isOpen_ball.inter Metric.isOpen_ball
    obtain ⟨η,hη,Hη⟩:=Metric.isOpen_iff.mp huo u ⟨hu1,hu2⟩
    have huW:u ∈ W:=hzW (Metric.ball_subset_ball (by linarith) hu1)
    obtain ⟨k₁,q₁,_,hq₁⟩:=hdyad_near u huW η hη
    obtain ⟨hq1z,hq1z'⟩:=Hη hq₁
    let m':=m + k₁
    let d₁:=k₀ + m
    have hk_eq:k₁ + d₁ = k₀ + m':=by dsimp [d₁,m']; omega
    obtain ⟨hse,hsi,hsint⟩:=hscale k₁ (k₀ + m) (sc m p₀) l hli
    have hsc0:sc k₁ (sc m p₀) = sc m' p₀:=hsc_comp k₁ m p₀
    have hsc1:sc k₁ (pathEnd (sc m p₀) l) = sc k₁ p:=by rw [hle]
    have hkm:(k₀ + m) + k₁ = k₀ + m':=by dsimp [m']; omega
    rw [hkm] at hsi hsint
    change pathEnd (sc k₁ (sc m p₀)) _ = sc k₁ (pathEnd (sc m p₀) l) at hse
    change pathIn W ((2:ℝ)⁻¹ ^ (k₀ + m')) (sc k₁ (sc m p₀)) _ at hsi
    change pathInt f ((2:ℝ)⁻¹ ^ (k₀ + m')) (sc k₁ (sc m p₀)) _ = _ at hsint
    rw [hsc0] at hse hsi hsint; rw [hsc1] at hse
    let p':ℤ × ℤ:=sc d₁ q₁
    have hdp:dyad (k₀ + m') (sc k₁ p) = dyad (k₀ + m) p:=by
      rw [← hkm]; exact hdyad_scale k₁ (k₀ + m) p
    have hdp':dyad (k₀ + m') p' = dyad k₁ q₁:=by
      rw [← hk_eq]; exact hdyad_scale d₁ k₁ q₁
    obtain ⟨hce,hci,hcint⟩:=hhv (k₀ + m') (sc k₁ p) p' hε hzW
      (by rwa [hdp]) (by rwa [hdp'])
    refine ⟨m',p',pathDouble^[k₁] l ++ hvPath (sc k₁ p) p',
      ⟨hε',hz'W,by rwa [hdp'],
        (pathIn_append _ _ _ _ _).mpr ⟨hsi,hse.symm ▸ hci⟩,
        by rw [pathEnd_append,hse,hce]⟩,?_⟩
    rw [pathInt_append,hse,hsint,hcint,hdp]
  let R:Set ℂ:={z | ∃ ε m p l,Witness z ε m p l}
  have hR_sub:R ⊆ W:=by
    rintro z ⟨ε,_,_,_,hε,hzW,_⟩; exact hzW (Metric.mem_ball_self hε)
  have hz₀R:z₀ ∈ R :=
    ⟨ε₀,0,p₀,[],hε₀,Hε₀,by simpa using hp₀,trivial,by simp [sc,pathEnd]⟩
  have hR_open:IsOpen R:=by
    rw [Metric.isOpen_iff]
    rintro z ⟨ε,m,p,l,hw⟩
    refine ⟨ε / 2,half_pos hw.1,fun z' hz' => ?_⟩
    obtain ⟨ε',hε',hz'W⟩:=Metric.isOpen_iff.mp hWo z'
      (hw.2.1 (Metric.ball_subset_ball (by linarith [hw.1]) hz'))
    obtain ⟨m',p',l',hw',_⟩:=hwit_step hw hε' hz'W
      ⟨z',hz',Metric.mem_ball_self (half_pos hε')⟩
    exact ⟨ε',m',p',l',hw'⟩
  have hWR_open:IsOpen (W \ R):=by
    rw [Metric.isOpen_iff]
    rintro z ⟨hzW,hzR⟩
    obtain ⟨ε,hε,Hε⟩:=Metric.isOpen_iff.mp hWo z hzW
    refine ⟨ε / 2,half_pos hε,fun z' hz' =>
      ⟨Hε (Metric.ball_subset_ball (by linarith) hz'),fun ⟨ε',m',p',l',hw'⟩ => hzR ?_⟩⟩
    obtain ⟨m,p,l,hw,_⟩:=hwit_step hw' hε Hε
      ⟨z',Metric.mem_ball_self (half_pos hw'.1),hz'⟩
    exact ⟨ε,m,p,l,hw⟩
  have hW_sub_R:W ⊆ R:=by
    intro z hz
    by_contra hzR
    obtain ⟨u,_,huR,_,huNR⟩:=hWconn.isPreconnected R (W \ R) hR_open hWR_open
      (fun w hw => by_cases Or.inl (fun h => Or.inr ⟨hw,h⟩))
      ⟨z₀,hz₀,hz₀R⟩ ⟨z,hz,hz,hzR⟩
    exact huNR huR
  have hwit_uniq:∀ {z:ℂ} {ε₁ ε₂:ℝ} {m₁ m₂:ℕ} {p₁ p₂:ℤ × ℤ} {l₁ l₂:List GridDir},
      Witness z ε₁ m₁ p₁ l₁ → Witness z ε₂ m₂ p₂ l₂ →
      pathInt f ((2:ℝ)⁻¹ ^ (k₀ + m₁)) (sc m₁ p₀) l₁ + lInt (dyad (k₀ + m₁) p₁) z =
      pathInt f ((2:ℝ)⁻¹ ^ (k₀ + m₂)) (sc m₂ p₀) l₂ + lInt (dyad (k₀ + m₂) p₂) z:=by
    rintro z ε₁ ε₂ m₁ m₂ p₁ p₂ l₁ l₂ hw₁ hw₂
    have hzW:z ∈ W:=hw₁.2.1 (Metric.mem_ball_self hw₁.1)
    let ε:=min ε₁ ε₂
    have hε:0 < ε:=lt_min hw₁.1 hw₂.1
    obtain ⟨k₃,q₃,_,hq₃⟩:=hdyad_near z hzW (ε / 2) (half_pos hε)
    have hq3_1:dyad k₃ q₃ ∈ Metric.ball z (ε₁ / 2) :=
      Metric.ball_subset_ball (div_le_div_of_nonneg_right (min_le_left ε₁ ε₂) zero_le_two) hq₃
    have hq3_2:dyad k₃ q₃ ∈ Metric.ball z (ε₂ / 2) :=
      Metric.ball_subset_ball (div_le_div_of_nonneg_right (min_le_right ε₁ ε₂) zero_le_two) hq₃
    let M:=m₁ + m₂ + k₃
    let a₁:=m₂ + k₃
    let a₂:=m₁ + k₃
    let a₃:=k₀ + m₁ + m₂
    have ha1:(k₀ + m₁) + a₁ = k₀ + M:=by dsimp [a₁,M]; omega
    have ha2:(k₀ + m₂) + a₂ = k₀ + M:=by dsimp [a₂,M]; omega
    have ha3:k₃ + a₃ = k₀ + M:=by dsimp [a₃,M]; omega
    obtain ⟨se1,si1,sint1⟩:=hscale a₁ (k₀ + m₁) (sc m₁ p₀) l₁ hw₁.2.2.2.1
    obtain ⟨se2,si2,sint2⟩:=hscale a₂ (k₀ + m₂) (sc m₂ p₀) l₂ hw₂.2.2.2.1
    change pathEnd (sc a₁ (sc m₁ p₀)) _ = sc a₁ (pathEnd (sc m₁ p₀) l₁) at se1
    change pathIn W _ (sc a₁ (sc m₁ p₀)) _ at si1
    change pathInt f _ (sc a₁ (sc m₁ p₀)) _ = _ at sint1
    change pathEnd (sc a₂ (sc m₂ p₀)) _ = sc a₂ (pathEnd (sc m₂ p₀) l₂) at se2
    change pathIn W _ (sc a₂ (sc m₂ p₀)) _ at si2
    change pathInt f _ (sc a₂ (sc m₂ p₀)) _ = _ at sint2
    rw [hsc_comp,show m₁ + a₁ = M by dsimp [a₁,M]; omega] at se1 si1 sint1
    rw [hw₁.2.2.2.2] at se1; rw [ha1] at si1 sint1
    rw [hsc_comp,show m₂ + a₂ = M by dsimp [a₂,M]; omega] at se2 si2 sint2
    rw [hw₂.2.2.2.2] at se2; rw [ha2] at si2 sint2
    have hd1:dyad (k₀ + M) (sc a₁ p₁) = dyad (k₀ + m₁) p₁:=by
      rw [← ha1]; exact hdyad_scale a₁ (k₀ + m₁) p₁
    have hd2:dyad (k₀ + M) (sc a₂ p₂) = dyad (k₀ + m₂) p₂:=by
      rw [← ha2]; exact hdyad_scale a₂ (k₀ + m₂) p₂
    have hd3:dyad (k₀ + M) (sc a₃ q₃) = dyad k₃ q₃:=by
      rw [← ha3]; exact hdyad_scale a₃ k₃ q₃
    obtain ⟨ce1,ci1,cint1⟩:=hhv (k₀ + M) (sc a₁ p₁) (sc a₃ q₃) hw₁.1 hw₁.2.1
      (by rw [hd1]; exact hw₁.2.2.1) (by rw [hd3]; exact hq3_1)
    obtain ⟨ce2,ci2,cint2⟩:=hhv (k₀ + M) (sc a₂ p₂) (sc a₃ q₃) hw₂.1 hw₂.2.1
      (by rw [hd2]; exact hw₂.2.2.1) (by rw [hd3]; exact hq3_2)
    let L₁:=pathDouble^[a₁] l₁ ++ hvPath (sc a₁ p₁) (sc a₃ q₃)
    let L₂:=pathDouble^[a₂] l₂ ++ hvPath (sc a₂ p₂) (sc a₃ q₃)
    have hL1e:pathEnd (sc M p₀) L₁ = sc a₃ q₃:=by simp [L₁,pathEnd_append,se1,ce1]
    have hL2e:pathEnd (sc M p₀) L₂ = sc a₃ q₃:=by simp [L₂,pathEnd_append,se2,ce2]
    have hL1i:pathIn W ((2:ℝ)⁻¹ ^ (k₀ + M)) (sc M p₀) L₁ :=
      (pathIn_append _ _ _ _ _).mpr ⟨si1,se1.symm ▸ ci1⟩
    have hL2i:pathIn W ((2:ℝ)⁻¹ ^ (k₀ + M)) (sc M p₀) L₂ :=
      (pathIn_append _ _ _ _ _).mpr ⟨si2,se2.symm ▸ ci2⟩
    have hloop:pathInt f ((2:ℝ)⁻¹ ^ (k₀ + M)) (sc M p₀) (L₁ ++ pathRev L₂) = 0 :=
      pathInt_closed_eq_zero hWo hWb hWc hf (by positivity)
        ((pathIn_append _ _ _ _ _).mpr ⟨hL1i,hL1e.symm ▸ hL2e ▸ pathIn_rev hL2i⟩)
        (by rw [pathEnd_append,hL1e,← hL2e,pathEnd_rev])
    rw [pathInt_append,hL1e,← hL2e,pathInt_rev] at hloop
    simp only [L₁,L₂,pathInt_append,se1,se2,sint1,sint2,cint1,cint2,hd1,hd2,hd3] at hloop
    have ha_1:=hlInt_add hw₁.1 hw₁.2.1 hw₁.2.2.1 hq3_1 (Metric.mem_ball_self (half_pos hw₁.1))
    have ha_2:=hlInt_add hw₂.1 hw₂.2.1 hw₂.2.2.1 hq3_2 (Metric.mem_ball_self (half_pos hw₂.1))
    linear_combination hloop - ha_1 + ha_2
  let F:ℂ → ℂ:=fun z =>
    if hz:z ∈ W then
      let ε:=(hW_sub_R hz).choose
      let m:=(hW_sub_R hz).choose_spec.choose
      let p:=(hW_sub_R hz).choose_spec.choose_spec.choose
      let l:=(hW_sub_R hz).choose_spec.choose_spec.choose_spec.choose
      pathInt f ((2:ℝ)⁻¹ ^ (k₀ + m)) (sc m p₀) l + lInt (dyad (k₀ + m) p) z
    else 0
  have hF_eq:∀ {z:ℂ} (hz:z ∈ W) {ε:ℝ} {m:ℕ} {p:ℤ × ℤ} {l:List GridDir},
      Witness z ε m p l →
      F z = pathInt f ((2:ℝ)⁻¹ ^ (k₀ + m)) (sc m p₀) l + lInt (dyad (k₀ + m) p) z:=by
    intro z hz ε m p l hw
    simp only [F,dite_eq_left hz]
    exact hwit_uniq (hW_sub_R hz).choose_spec.choose_spec.choose_spec.choose_spec hw
  refine ⟨F,fun z hz => ?_⟩
  obtain ⟨ε,m,p,l,hw⟩:=hW_sub_R hz
  have hloc:F =ᶠ[𝓝 z] fun z' =>
      pathInt f ((2:ℝ)⁻¹ ^ (k₀ + m)) (sc m p₀) l + lInt (dyad (k₀ + m) p) z':=by
    filter_upwards [Metric.ball_mem_nhds z (half_pos hw.1)] with z' hz'
    have hz'W:z' ∈ W:=hw.2.1 (Metric.ball_subset_ball (by linarith [hw.1]) hz')
    obtain ⟨δ,hδ,hδb⟩:=Metric.isOpen_iff.mp Metric.isOpen_ball z' hz'
    have hδW:Metric.ball z' δ ⊆ W:=fun u hu =>
      hw.2.1 (Metric.ball_subset_ball (by linarith [hw.1]) (hδb hu))
    obtain ⟨m',p',l',hw',hval⟩:=hwit_step hw hδ hδW
      ⟨z',hz',Metric.mem_ball_self (half_pos hδ)⟩
    rw [hF_eq hz'W hw',hval,add_assoc,
      hlInt_add hw.1 hw.2.1 hw.2.2.1 (hδb (Metric.ball_subset_ball (by linarith) hw'.2.2.1)) hz']
  exact ((hlInt_deriv hw.1 hw.2.1 hw.2.2.1
    (Metric.mem_ball_self (half_pos hw.1))).const_add _).congr_of_eventuallyEq hloc
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/89dcb9557f66fad3a4939dee43b144a16acdf7b1/proofs/mo-235589.lean#L3607-L3644 (via LTS Wiki)
lemma exists_holo_log {W:Set ℂ} (hWo:IsOpen W) (hWb:Bornology.IsBounded W)
    (hWconn:IsConnected W) (hWc:IsPreconnected Wᶜ) {f:ℂ → ℂ}
    (hf:DifferentiableOn ℂ f W) (hne:∀ z ∈ W,f z ≠ 0) :
    ∃ g:ℂ → ℂ,DifferentiableOn ℂ g W ∧ ∀ z ∈ W,Complex.exp (g z) = f z:=by
  have hfd:DifferentiableOn ℂ (deriv f) W:=fun z hz =>
    ((hf.analyticAt (hWo.mem_nhds hz)).deriv.differentiableAt).differentiableWithinAt
  have hquot:DifferentiableOn ℂ (fun z => deriv f z / f z) W :=
    hfd.div hf hne
  obtain ⟨G,hG⟩:=exists_holo_primitive hWo hWb hWconn hWc hquot
  obtain ⟨w₀,hw₀⟩:=hWconn.nonempty
  let g:ℂ → ℂ:=fun z => G z + (Complex.log (f w₀) - G w₀)
  have hgd:∀ z ∈ W,HasDerivAt g (deriv f z / f z) z:=fun z hz => by
    exact (hG z hz).add_const (Complex.log (f w₀) - G w₀)
  let H:ℂ → ℂ:=fun z => f z * Complex.exp (-g z)
  have hHd:∀ z ∈ W,HasDerivAt H 0 z:=fun z hz => by
    have h1:HasDerivAt f (deriv f z) z:=(hf.differentiableAt (hWo.mem_nhds hz)).hasDerivAt
    have h2:HasDerivAt (fun u => Complex.exp (-g u))
        (Complex.exp (-g z) * -(deriv f z / f z)) z :=
      Complex.hasDerivAt_exp (-g z) |>.comp z (hgd z hz).neg
    have h3:=h1.mul h2
    have hzero:deriv f z * Complex.exp (-g z) +
        f z * (Complex.exp (-g z) * -(deriv f z / f z)) = 0:=by
      have hfne:=hne z hz
      field_simp; ring
    rwa [hzero] at h3
  have hHconst:∀ z ∈ W,H z = H w₀:=fun z hz =>
    hWo.is_const_of_deriv_eq_zero hWconn.isPreconnected
      (fun u hu => (hHd u hu).differentiableAt.differentiableWithinAt)
      (fun u hu => (hHd u hu).deriv) hz hw₀
  have hHw₀:H w₀ = 1:=by
    simp only [H,g,add_sub_cancel,Complex.exp_neg,Complex.exp_log (hne w₀ hw₀),
      mul_inv_cancel₀ (hne w₀ hw₀)]
  refine ⟨g,fun z hz => (hgd z hz).differentiableAt.differentiableWithinAt,fun z hz => ?_⟩
  have h1:f z * Complex.exp (-g z) = 1:=(hHconst z hz).trans hHw₀
  calc Complex.exp (g z) = (f z * Complex.exp (-g z)) * Complex.exp (g z):=by rw [h1,one_mul]
    _ = f z * Complex.exp (-g z + g z):=by rw [mul_assoc,← Complex.exp_add]
    _ = f z:=by simp
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/89dcb9557f66fad3a4939dee43b144a16acdf7b1/proofs/mo-235589.lean#L3645-L3652 (via LTS Wiki)
lemma exists_holo_sqrt {W:Set ℂ} (hWo:IsOpen W) (hWb:Bornology.IsBounded W)
    (hWconn:IsConnected W) (hWc:IsPreconnected Wᶜ) {f:ℂ → ℂ}
    (hf:DifferentiableOn ℂ f W) (hne:∀ z ∈ W,f z ≠ 0) :
    ∃ s:ℂ → ℂ,DifferentiableOn ℂ s W ∧ ∀ z ∈ W,s z ^ 2 = f z:=by
  obtain ⟨g,hgd,hge⟩:=exists_holo_log hWo hWb hWconn hWc hf hne
  refine ⟨fun z => Complex.exp (g z / 2),
    (hgd.div_const 2).cexp,fun z hz => ?_⟩
  rw [sq,← Complex.exp_add,add_halves,hge z hz]
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/89dcb9557f66fad3a4939dee43b144a16acdf7b1/proofs/mo-235589.lean#L3658-L3725 (via LTS Wiki)
lemma holo_open_map {W:Set ℂ} (hWo:IsOpen W) (hWconn:IsConnected W)
    {f:ℂ → ℂ} (hf:DifferentiableOn ℂ f W) (hnc:∃ a ∈ W,∃ b ∈ W,f a ≠ f b)
    {z₀:ℂ} (hz₀:z₀ ∈ W) {ε:ℝ} (hε:0 < ε) (hsub:Metric.ball z₀ ε ⊆ W) :
    f z₀ ∈ interior (f '' Metric.ball z₀ ε):=by
  have han:AnalyticOnNhd ℂ (fun z => f z - f z₀) W :=
    (hf.sub (differentiableOn_const (f z₀))).analyticOnNhd hWo
  have hnot_ev:¬ ((fun z => f z - f z₀) =ᶠ[𝓝 z₀] 0):=fun hev => by
    have hzero:=han.eqOn_zero_of_preconnected_of_eventuallyEq_zero hWconn.isPreconnected hz₀ hev
    obtain ⟨a,ha,b,hb,hab⟩:=hnc
    exact hab ((sub_eq_zero.mp (hzero ha)).trans (sub_eq_zero.mp (hzero hb)).symm)
  have hev_ne:∀ᶠ z in 𝓝[≠] z₀,f z - f z₀ ≠ 0 :=
    (han z₀ hz₀).eventually_eq_zero_or_eventually_ne_zero.resolve_left hnot_ev
  rw [eventually_nhdsWithin_iff,Metric.eventually_nhds_iff] at hev_ne
  obtain ⟨δ,hδ,Hδ⟩:=hev_ne
  let r:=min (ε / 2) (δ / 2)
  have hr:0 < r:=lt_min (half_pos hε) (half_pos hδ)
  have hrε:r < ε:=lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
  have hrδ:r < δ:=lt_of_le_of_lt (min_le_right _ _) (half_lt_self hδ)
  have hcbW:Metric.closedBall z₀ r ⊆ W :=
    (Metric.closedBall_subset_ball hrε).trans hsub
  have hsph_ne:∀ z ∈ Metric.sphere z₀ r,f z - f z₀ ≠ 0:=fun z hz =>
    Hδ (by rw [mem_sphere.mp hz]; exact hrδ)
      (fun he => hr.ne' (by rw [← mem_sphere.mp hz,he,dist_self]))
  have hsph_cp:IsCompact (Metric.sphere z₀ r):=isCompact_sphere z₀ r
  have hsph_nonempty:(Metric.sphere z₀ r).Nonempty :=
    ⟨z₀ + r,by simp [abs_of_pos hr]⟩
  obtain ⟨zm,hzm,hmin⟩:=hsph_cp.exists_isMinOn hsph_nonempty
    ((hf.continuousOn.mono (Metric.sphere_subset_closedBall.trans hcbW)).sub
      continuousOn_const).norm
  let μ:=‖f zm - f z₀‖
  have hμ:0 < μ:=norm_pos_iff.mpr (hsph_ne zm hzm)
  rw [mem_interior]
  refine ⟨Metric.ball (f z₀) (μ / 2),?_,Metric.isOpen_ball,Metric.mem_ball_self (half_pos hμ)⟩
  intro w hw
  have hwd:‖w - f z₀‖ < μ / 2:=mem_ball_iff_norm.mp hw
  by_contra hnot
  have hsph_lb:∀ z ∈ Metric.sphere z₀ r,μ / 2 ≤ ‖f z - w‖:=fun z hz => by
    have h1:μ ≤ ‖f z - f z₀‖:=hmin hz
    have h2:‖f z - f z₀‖ ≤ ‖f z - w‖ + ‖w - f z₀‖:=by
      simpa using norm_add_le (f z - w) (w - f z₀)
    linarith
  have hne_cb:∀ z ∈ Metric.closedBall z₀ r,f z - w ≠ 0:=fun z hz he => by
    rcases lt_or_eq_of_le (mem_closedBall.mp hz) with hlt | heq
    · exact hnot ⟨z,Metric.ball_subset_ball hrε.le hlt,sub_eq_zero.mp he⟩
    · have:=hsph_lb z (mem_sphere.mpr heq)
      rw [he,norm_zero] at this; linarith
  have hdiff_inv:DiffContOnCl ℂ (fun z => (f z - w)⁻¹) (Metric.ball z₀ r):=by
    refine ⟨(hf.mono (Metric.ball_subset_closedBall.trans hcbW)).sub
        (differentiableOn_const w) |>.inv (fun z hz => hne_cb z (Metric.ball_subset_closedBall hz)),
      ?_⟩
    rw [closure_ball z₀ hr.ne']
    exact ((hf.continuousOn.mono hcbW).sub continuousOn_const).inv₀ hne_cb
  have hmax:=Complex.norm_le_of_forall_mem_frontier_norm_le
    (Metric.isBounded_ball (x:=z₀) (r:=r)) hdiff_inv (C:=(μ / 2)⁻¹)
    (by
      rw [frontier_ball z₀ hr.ne']
      intro z hz
      rw [norm_inv]
      exact inv_anti₀ (half_pos hμ) (hsph_lb z hz))
    (closure_ball z₀ hr.ne' ▸ Metric.mem_closedBall_self hr.le)
  rw [norm_inv,norm_sub_rev] at hmax
  have hlt_inv:(μ / 2)⁻¹ < ‖w - f z₀‖⁻¹:=by
    by_cases hw0:w = f z₀
    · exfalso; exact hnot ⟨z₀,Metric.mem_ball_self hε,hw0.symm⟩
    · exact (inv_lt_inv₀ (half_pos hμ) (norm_pos_iff.mpr (sub_ne_zero.mpr hw0))).mpr hwd
  linarith
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/89dcb9557f66fad3a4939dee43b144a16acdf7b1/proofs/mo-235589.lean#L3726-L3997 (via LTS Wiki)
private lemma hurwitz_injOn {W:Set ℂ} (hWo:IsOpen W) (hWconn:IsConnected W)
    {fn:ℕ → ℂ → ℂ} {f:ℂ → ℂ}
    (hfn:∀ n,DifferentiableOn ℂ (fn n) W) (hinj:∀ n,InjOn (fn n) W)
    (htend:TendstoLocallyUniformlyOn fn f atTop W)
    (hf:DifferentiableOn ℂ f W) (hnc:∃ a ∈ W,∃ b ∈ W,f a ≠ f b) :
    InjOn f W:=by
  intro z₁ hz₁ z₂ hz₂ hfeq
  by_contra hne12
  let g:ℂ → ℂ:=fun z => f z - f z₁
  have hgan:AnalyticOnNhd ℂ g W :=
    (hf.sub (differentiableOn_const (f z₁))).analyticOnNhd hWo
  have hg_not0:¬ (g =ᶠ[𝓝 z₂] 0):=fun hev => by
    have hzero:=hgan.eqOn_zero_of_preconnected_of_eventuallyEq_zero hWconn.isPreconnected hz₂ hev
    obtain ⟨a,ha,b,hb,hab⟩:=hnc
    exact hab ((sub_eq_zero.mp (hzero ha)).trans (sub_eq_zero.mp (hzero hb)).symm)
  obtain ⟨m,h,hhan,hhz₂,hfac⟩ :=
    ((hgan z₂ hz₂).exists_eventuallyEq_pow_smul_ne_zero_iff).mpr hg_not0
  have hm_pos:0 < m:=by
    by_contra hm0
    have hm0':m = 0:=by omega
    have hgz₂:g z₂ = (z₂ - z₂) ^ m • h z₂:=hfac.self_of_nhds
    simp [hm0',g,hfeq] at hgz₂
    exact hhz₂ hgz₂.symm
  have hev_all:∀ᶠ z in 𝓝 z₂,g z = (z - z₂) ^ m * h z ∧ AnalyticAt ℂ h z ∧
      ‖h z - h z₂‖ < ‖h z₂‖ ∧ z ∈ W:=by
    filter_upwards [hfac,hhan.eventually_analyticAt,
      hhan.continuousAt (Metric.ball_mem_nhds (h z₂) (norm_pos_iff.mpr hhz₂)),
      hWo.mem_nhds hz₂] with z h1 h2 h3 h4
    exact ⟨by simpa [smul_eq_mul] using h1,h2,by simpa [dist_eq_norm] using h3,h4⟩
  obtain ⟨δ,hδ,Hδ⟩:=Metric.eventually_nhds_iff.mp hev_all
  let r:ℝ:=min (δ / 3) (‖z₂ - z₁‖ / 3)
  have hr:0 < r:=lt_min (by positivity) (div_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm
    hne12))) three_pos)
  have h2rδ:∀ {z:ℂ},z ∈ Metric.closedBall z₂ (2 * r) → dist z z₂ < δ:=fun hz =>
    lt_of_le_of_lt (mem_closedBall.mp hz) (by have:r ≤ δ / 3:=min_le_left _ _; linarith)
  have hcb2W:Metric.closedBall z₂ (2 * r) ⊆ W:=fun z hz => (Hδ (h2rδ hz)).2.2.2
  have hz₁_out:z₁ ∉ Metric.closedBall z₂ (2 * r):=fun hz => by
    have h1:‖z₁ - z₂‖ ≤ 2 * r:=mem_closedBall_iff_norm.mp hz
    have h2:r ≤ ‖z₂ - z₁‖ / 3:=min_le_right _ _
    rw [norm_sub_rev] at h1
    linarith [norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hne12))]
  have hh_ne:∀ z ∈ Metric.ball z₂ δ,h z ≠ 0:=fun z hz he => by
    have:=(Hδ hz).2.2.1; rw [he,zero_sub,norm_neg] at this; exact lt_irrefl _ this
  have hh_diff:DifferentiableOn ℂ (fun z => deriv h z / h z) (Metric.ball z₂ (2 * r)):=by
    intro z hz
    have hzd:dist z z₂ < δ:=h2rδ (Metric.ball_subset_closedBall hz)
    have ha:AnalyticAt ℂ h z:=(Hδ hzd).2.1
    exact (ha.deriv.differentiableAt.div ha.differentiableAt (hh_ne z hzd)).differentiableWithinAt
  have hint_h:(∮ z in C(z₂,r),deriv h z / h z) = 0 :=
    Complex.circleIntegral_eq_zero_of_differentiable_on_off_countable hr.le Set.countable_empty
      (hh_diff.continuousOn.mono (Metric.closedBall_subset_ball (by linarith)))
      (fun z hz => (hh_diff.differentiableAt
        (Metric.isOpen_ball.mem_nhds (Metric.ball_subset_ball (by linarith) hz.1))))
  have hlogd_g:∀ z ∈ Metric.sphere z₂ r,
      deriv g z / g z = (m:ℂ) * (z - z₂)⁻¹ + deriv h z / h z:=fun z hz => by
    have hzd:dist z z₂ < δ :=
      h2rδ (Metric.closedBall_subset_closedBall (by linarith) (Metric.sphere_subset_closedBall hz))
    have hzne:z - z₂ ≠ 0:=sub_ne_zero.mpr fun he =>
      hr.ne' (by simpa [he] using (mem_sphere.mp hz).symm)
    have hhne:h z ≠ 0:=hh_ne z hzd
    have hda:HasDerivAt g
        ((m:ℂ) * (z - z₂) ^ (m - 1) * h z + (z - z₂) ^ m * deriv h z) z:=by
      have hp:HasDerivAt (fun u:ℂ => (u - z₂) ^ m) ((m:ℂ) * (z - z₂) ^ (m - 1)) z:=by
        have hd:=HasDerivAt.pow (f:=fun u:ℂ => u - z₂) ((hasDerivAt_id z).sub_const z₂) m
        rw [mul_one] at hd; exact hd
      have hmul:=hp.mul (Hδ hzd).2.1.differentiableAt.hasDerivAt
      exact hmul.congr_of_eventuallyEq
        (Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hzd) fun u hu => (Hδ hu).1)
    rw [hda.deriv,(Hδ hzd).1]
    have hpow:(z - z₂) ^ m = (z - z₂) ^ (m - 1) * (z - z₂):=by
      cases m with
      | zero => omega
      | succ k => simp [pow_succ]
    have hpne:(z - z₂) ^ (m - 1) ≠ 0:=pow_ne_zero _ hzne
    rw [hpow]; field_simp [hzne,hhne,hpne]
  have hint_g:(∮ z in C(z₂,r),deriv g z / g z) = (m:ℂ) * (2 * Real.pi * I):=by
    rw [circleIntegral.integral_congr hr.le hlogd_g]
    have hi1:CircleIntegrable (fun z:ℂ => (m:ℂ) * (z - z₂)⁻¹) z₂ r :=
      ContinuousOn.circleIntegrable hr.le fun z hz =>
        (continuousAt_const.mul ((continuousAt_id.sub continuousAt_const).inv₀
          (sub_ne_zero.mpr fun he => hr.ne' (by
            have h0:z = z₂:=he; rw [← mem_sphere.mp hz,h0,dist_self])))).continuousWithinAt
    have hi2:CircleIntegrable (fun z:ℂ => deriv h z / h z) z₂ r :=
      (hh_diff.continuousOn.mono
        (Metric.sphere_subset_closedBall.trans (Metric.closedBall_subset_ball (by
          linarith)))).circleIntegrable hr.le
    rw [circleIntegral.integral_add hi1 hi2,hint_h,add_zero,
      circleIntegral.integral_const_mul]
    have hci:=Complex.circleIntegral_sub_center_inv_smul_of_differentiable_on_off_countable hr
      Set.countable_empty (f:=fun _:ℂ => (1:ℂ)) (c:=z₂) continuousOn_const
      (fun _ _ => differentiableAt_const (1:ℂ))
    simp only [smul_eq_mul,mul_one] at hci
    rw [hci]
  have hint_g_pos:0 < ‖∮ z in C(z₂,r),deriv g z / g z‖:=by
    rw [hint_g]
    exact norm_pos_iff.mpr (mul_ne_zero (Nat.cast_ne_zero.mpr hm_pos.ne')
      (mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
        I_ne_zero))
  let gn:ℕ → ℂ → ℂ:=fun n z => fn n z - fn n z₁
  have hg_sph_ne:∀ z ∈ Metric.sphere z₂ r,g z ≠ 0:=fun z hz => by
    rw [(Hδ (h2rδ (Metric.closedBall_subset_closedBall (by linarith)
      (Metric.sphere_subset_closedBall hz)))).1]
    exact mul_ne_zero (pow_ne_zero _ (sub_ne_zero.mpr fun he =>
        hr.ne' (by simpa [he] using (mem_sphere.mp hz).symm)))
      (hh_ne z (h2rδ (Metric.closedBall_subset_closedBall (by linarith)
        (Metric.sphere_subset_closedBall hz))))
  obtain ⟨zm,hzm,hmin⟩:=(isCompact_sphere z₂ r).exists_isMinOn
    ⟨z₂ + r,by simp [abs_of_pos hr]⟩
    (((hf.continuousOn.mono (Metric.sphere_subset_closedBall.trans
      ((Metric.closedBall_subset_closedBall (by linarith)).trans hcb2W))).sub
      continuousOn_const).norm)
  let μ:=‖g zm‖
  have hμ:0 < μ:=norm_pos_iff.mpr (hg_sph_ne zm hzm)
  obtain ⟨zM,hzM,hmax_dg⟩:=(isCompact_sphere z₂ r).exists_isMaxOn
    ⟨z₂ + r,by simp [abs_of_pos hr]⟩
    (ContinuousOn.mono (fun z hz =>
      ((hf.analyticAt (hWo.mem_nhds hz)).deriv.continuousAt).continuousWithinAt)
      (Metric.sphere_subset_closedBall.trans
        ((Metric.closedBall_subset_closedBall (by linarith)).trans hcb2W))).norm
  let Mdg:=‖deriv f zM‖ + 1
  have hMdg:0 < Mdg:=by positivity
  have hunif_cb:TendstoUniformlyOn fn f atTop (Metric.closedBall z₂ (2 * r)) :=
    (tendstoLocallyUniformlyOn_iff_forall_isCompact hWo).mp htend _ hcb2W
      (isCompact_closedBall z₂ (2 * r))
  have hpt_z₁:Tendsto (fun n => fn n z₁) atTop (𝓝 (f z₁)):=htend.tendsto_at hz₁
  have hev_unif:∀ ε > (0:ℝ),∀ᶠ n in atTop,
      ∀ z ∈ Metric.closedBall z₂ (2 * r),‖fn n z - f z‖ < ε:=fun ε hε => by
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hunif_cb ε hε] with n hn z hz
    rw [← dist_eq_norm,dist_comm]; exact hn z hz
  -- Derivative uniform bound on sphere z₂ r via Cauchy estimate of radius r
  have hderiv_unif:∀ ε > (0:ℝ),∀ᶠ n in atTop,
      ∀ z ∈ Metric.sphere z₂ r,‖deriv (gn n) z - deriv g z‖ ≤ ε / r:=fun ε hε => by
    filter_upwards [hev_unif ε hε] with n hn z hz
    have hdiff_sub:DiffContOnCl ℂ (fun u => fn n u - f u) (Metric.ball z r):=by
      have hcb_sub:Metric.closedBall z r ⊆ Metric.closedBall z₂ (2 * r):=fun u hu => by
        rw [mem_closedBall] at hu ⊢
        calc dist u z₂ ≤ dist u z + dist z z₂:=dist_triangle u z z₂
          _ ≤ r + r:=by linarith [mem_sphere.mp hz]
          _ = 2 * r:=by ring
      exact ⟨((hfn n).sub hf).mono (Metric.ball_subset_closedBall.trans (hcb_sub.trans hcb2W)),
        by rw [closure_ball z hr.ne']; exact ((hfn n).sub hf).continuousOn.mono (hcb_sub.trans
          hcb2W)⟩
    have hce:=Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr hdiff_sub (C:=ε)
      (fun u hu => (hn u (by
        rw [mem_closedBall]
        calc dist u z₂ ≤ dist u z + dist z z₂:=dist_triangle u z z₂
          _ = 2 * r:=by rw [mem_sphere.mp hu,mem_sphere.mp hz]; ring)).le)
    have hd1:deriv (gn n) z = deriv (fn n) z :=
      deriv_sub_const (f:=fn n) (fn n z₁)
    have hd2:deriv g z = deriv f z:=deriv_sub_const (f:=f) (f z₁)
    have hd3:deriv (fun u => fn n u - f u) z = deriv (fn n) z - deriv f z :=
      deriv_sub ((hfn n).differentiableAt (hWo.mem_nhds (hcb2W (Metric.closedBall_subset_closedBall
        (by linarith) (Metric.sphere_subset_closedBall hz)))))
        (hf.differentiableAt (hWo.mem_nhds (hcb2W (Metric.closedBall_subset_closedBall (by
          linarith) (Metric.sphere_subset_closedBall hz)))))
    rwa [hd1,hd2,← hd3]
  let K₀:=‖∮ z in C(z₂,r),deriv g z / g z‖
  let η₁:=min (μ / 4) (K₀ * μ ^ 2 / (16 * Real.pi * r * Mdg))
  have hη₁:0 < η₁:=lt_min (by positivity) (by positivity)
  let η₂:=r * (K₀ * μ / (16 * Real.pi * r))
  have hη₂:0 < η₂:=by positivity
  have hev_all_n:∀ᶠ n in atTop,
      (∀ z ∈ Metric.closedBall z₂ (2 * r),‖fn n z - f z‖ < η₁ / 2) ∧
      fn n z₁ ∈ Metric.ball (f z₁) (η₁ / 2) ∧
      (∀ z ∈ Metric.sphere z₂ r,‖deriv (gn n) z - deriv g z‖ ≤ η₂ / r) :=
    (hev_unif (η₁ / 2) (half_pos hη₁)).and
      ((hpt_z₁.eventually (Metric.ball_mem_nhds (f z₁) (half_pos hη₁))).and (hderiv_unif η₂ hη₂))
  obtain ⟨n,hn1,hn2,hn3⟩:=hev_all_n.exists
  have hgn_zero:(∮ z in C(z₂,r),deriv (gn n) z / gn n z) = 0:=by
    have hgn_d:DifferentiableOn ℂ (fun z => deriv (gn n) z / gn n z)
        (Metric.ball z₂ (2 * r)):=by
      intro z hz
      have hzW:z ∈ W:=hcb2W (Metric.ball_subset_closedBall hz)
      have ha:AnalyticAt ℂ (gn n) z :=
        ((hfn n).sub (differentiableOn_const (fn n z₁))).analyticAt (hWo.mem_nhds hzW)
      have hne0:gn n z ≠ 0:=sub_ne_zero.mpr fun he =>
        hz₁_out (hinj n hzW hz₁ he ▸ Metric.ball_subset_closedBall hz)
      exact (ha.deriv.differentiableAt.div ha.differentiableAt hne0).differentiableWithinAt
    exact Complex.circleIntegral_eq_zero_of_differentiable_on_off_countable hr.le
      Set.countable_empty
      (hgn_d.continuousOn.mono (Metric.closedBall_subset_ball (by linarith)))
      (fun z hz => hgn_d.differentiableAt
        (Metric.isOpen_ball.mem_nhds (Metric.ball_subset_ball (by linarith) hz.1)))
  have hdiff_bound:∀ z ∈ Metric.sphere z₂ r,
      ‖deriv (gn n) z / gn n z - deriv g z / g z‖ ≤ K₀ / (4 * Real.pi * r):=by
    intro z hz
    have hgz_lb:μ ≤ ‖g z‖:=hmin hz
    have hgn_close:‖gn n z - g z‖ < η₁:=by
      have h1:=hn1 z (Metric.closedBall_subset_closedBall (by linarith)
        (Metric.sphere_subset_closedBall hz))
      have h2:‖fn n z₁ - f z₁‖ < η₁ / 2:=by simpa [dist_eq_norm] using hn2
      calc ‖gn n z - g z‖ = ‖(fn n z - f z) - (fn n z₁ - f z₁)‖:=by dsimp [gn,g]; ring_nf
        _ ≤ ‖fn n z - f z‖ + ‖fn n z₁ - f z₁‖:=norm_sub_le _ _
        _ < η₁ / 2 + η₁ / 2:=add_lt_add h1 h2
        _ = η₁:=add_halves η₁
    have hgn_lb:μ / 2 ≤ ‖gn n z‖:=by
      have h1:η₁ ≤ μ / 4:=min_le_left _ _
      have h2:‖g z‖ ≤ ‖gn n z‖ + ‖gn n z - g z‖:=by
        simpa using norm_sub_le (gn n z) (gn n z - g z)
      linarith
    have hgn_pos:0 < ‖gn n z‖:=by linarith
    have hgz_pos:0 < ‖g z‖:=by linarith
    have hdg_ub:‖deriv g z‖ ≤ Mdg:=by
      rw [show deriv g z = deriv f z from deriv_sub_const (f z₁)]
      have:‖deriv f z‖ ≤ ‖deriv f zM‖:=hmax_dg hz
      dsimp [Mdg]; linarith
    have hsplit:deriv (gn n) z / gn n z - deriv g z / g z =
        (deriv (gn n) z - deriv g z) / gn n z +
          deriv g z * (g z - gn n z) / (gn n z * g z):=by
      have h1:gn n z ≠ 0:=norm_ne_zero_iff.mp hgn_pos.ne'
      have h2:g z ≠ 0:=norm_ne_zero_iff.mp hgz_pos.ne'
      field_simp; ring
    rw [hsplit]
    have ht1:‖(deriv (gn n) z - deriv g z) / gn n z‖ ≤ K₀ / (8 * Real.pi * r):=by
      rw [norm_div]
      have hd:=hn3 z hz
      have hd':‖deriv (gn n) z - deriv g z‖ ≤ K₀ * μ / (16 * Real.pi * r):=by
        rwa [mul_div_cancel_left₀ _ hr.ne'] at hd
      calc ‖deriv (gn n) z - deriv g z‖ / ‖gn n z‖
          ≤ (K₀ * μ / (16 * Real.pi * r)) / (μ / 2) :=
            div_le_div₀ (by positivity) hd' (half_pos hμ) hgn_lb
        _ = K₀ / (8 * Real.pi * r):=by field_simp [hμ.ne']; ring
    have ht2:‖deriv g z * (g z - gn n z) / (gn n z * g z)‖ ≤ K₀ / (8 * Real.pi * r):=by
      rw [norm_div,norm_mul,norm_mul,norm_sub_rev]
      have hnum:‖deriv g z‖ * ‖gn n z - g z‖ ≤ Mdg * (K₀ * μ ^ 2 / (16 * Real.pi * r * Mdg)) :=
        mul_le_mul hdg_ub (hgn_close.le.trans (min_le_right _ _)) (norm_nonneg _) hMdg.le
      have hden:(μ / 2) * μ ≤ ‖gn n z‖ * ‖g z‖ :=
        mul_le_mul hgn_lb hgz_lb hμ.le (by positivity)
      calc ‖deriv g z‖ * ‖gn n z - g z‖ / (‖gn n z‖ * ‖g z‖)
          ≤ (Mdg * (K₀ * μ ^ 2 / (16 * Real.pi * r * Mdg))) / ((μ / 2) * μ) :=
            div_le_div₀ (by positivity) hnum (by positivity) hden
        _ = K₀ / (8 * Real.pi * r):=by field_simp [hμ.ne',hMdg.ne']; ring
    calc ‖(deriv (gn n) z - deriv g z) / gn n z +
            deriv g z * (g z - gn n z) / (gn n z * g z)‖
        ≤ ‖(deriv (gn n) z - deriv g z) / gn n z‖ +
            ‖deriv g z * (g z - gn n z) / (gn n z * g z)‖:=norm_add_le _ _
      _ ≤ K₀ / (8 * Real.pi * r) + K₀ / (8 * Real.pi * r):=add_le_add ht1 ht2
      _ = K₀ / (4 * Real.pi * r):=by ring
  have hci_gn:CircleIntegrable (fun z => deriv (gn n) z / gn n z) z₂ r :=
    ContinuousOn.circleIntegrable hr.le fun z hz => by
      have hzW:z ∈ W :=
        hcb2W (Metric.closedBall_subset_closedBall (by linarith) (Metric.sphere_subset_closedBall
          hz))
      have ha:AnalyticAt ℂ (gn n) z :=
        ((hfn n).sub (differentiableOn_const (fn n z₁))).analyticAt (hWo.mem_nhds hzW)
      have hne0:gn n z ≠ 0:=sub_ne_zero.mpr fun he =>
        hz₁_out (hinj n hzW hz₁ he ▸ Metric.closedBall_subset_closedBall (by linarith)
          (Metric.sphere_subset_closedBall hz))
      exact (ha.deriv.continuousAt.div ha.continuousAt hne0).continuousWithinAt
  have hci_g:CircleIntegrable (fun z => deriv g z / g z) z₂ r :=
    ContinuousOn.circleIntegrable hr.le fun z hz => by
      have hzW:z ∈ W :=
        hcb2W (Metric.closedBall_subset_closedBall (by linarith) (Metric.sphere_subset_closedBall
          hz))
      have ha:AnalyticAt ℂ g z:=hgan z hzW
      exact (ha.deriv.continuousAt.div ha.continuousAt (hg_sph_ne z hz)).continuousWithinAt
  have hle_half:K₀ ≤ K₀ / 2:=by
    calc K₀ = ‖(∮ z in C(z₂,r),deriv (gn n) z / gn n z) -
                  (∮ z in C(z₂,r),deriv g z / g z)‖:=by
            rw [hgn_zero,zero_sub,norm_neg]
      _ = ‖∮ z in C(z₂,r),(deriv (gn n) z / gn n z - deriv g z / g z)‖:=by
            rw [circleIntegral.integral_sub hci_gn hci_g]
      _ ≤ 2 * Real.pi * r * (K₀ / (4 * Real.pi * r)) :=
            circleIntegral.norm_integral_le_of_norm_le_const hr.le hdiff_bound
      _ = K₀ / 2:=by field_simp [Real.pi_ne_zero,hr.ne']; ring
  linarith [hint_g_pos]
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/89dcb9557f66fad3a4939dee43b144a16acdf7b1/proofs/mo-235589.lean#L3998-L4120 (via LTS Wiki)
lemma deriv_ne_zero_of_injOn {W:Set ℂ} (hWo:IsOpen W) {f:ℂ → ℂ}
    (hf:DifferentiableOn ℂ f W) (hinj:InjOn f W) {z₀:ℂ} (hz₀:z₀ ∈ W) :
    deriv f z₀ ≠ 0:=by
  intro hd0
  let g:ℂ → ℂ:=fun z => f z - f z₀
  have hgan:AnalyticAt ℂ g z₀ :=
    (hf.sub (differentiableOn_const (f z₀))).analyticAt (hWo.mem_nhds hz₀)
  have hg_not0:¬ (g =ᶠ[𝓝 z₀] 0):=fun hev => by
    obtain ⟨δ,hδ,Hδ⟩:=Metric.eventually_nhds_iff.mp (hev.and (hWo.mem_nhds hz₀))
    let z₁:ℂ:=z₀ + ((δ / 2:ℝ):ℂ)
    have hz₁d:dist z₁ z₀ < δ:=by
      rw [dist_eq_norm,show z₁ - z₀ = ((δ / 2:ℝ):ℂ) by simp [z₁],Complex.norm_real,
        Real.norm_eq_abs,abs_of_pos (half_pos hδ)]
      exact half_lt_self hδ
    have hne:z₁ ≠ z₀:=fun he => by
      have:((δ / 2:ℝ):ℂ) = 0:=by linear_combination he
      exact (half_pos hδ).ne' (Complex.ofReal_eq_zero.mp this)
    exact hne (hinj (Hδ hz₁d).2 hz₀ (sub_eq_zero.mp (Hδ hz₁d).1))
  obtain ⟨m,h,hhan,hhz₀,hfac⟩ :=
    (hgan.exists_eventuallyEq_pow_smul_ne_zero_iff).mpr hg_not0
  have hm2:2 ≤ m:=by
    by_contra hlt
    interval_cases m
    · have h0:g z₀ = h z₀:=by simpa using hfac.self_of_nhds
      simp [g] at h0; exact hhz₀ h0.symm
    · have h1:HasDerivAt g (1 * h z₀ + 0 * deriv h z₀) z₀:=by
        have:=((hasDerivAt_id z₀).sub_const z₀).mul hhan.differentiableAt.hasDerivAt
        simpa using this.congr_of_eventuallyEq (by
          filter_upwards [hfac] with z hz using by simpa [smul_eq_mul] using hz)
      have hdg:deriv g z₀ = 0:=by rw [show deriv g z₀ = deriv f z₀ from deriv_sub_const _,hd0]
      rw [h1.deriv] at hdg; simp at hdg; exact hhz₀ hdg
  have hev:∀ᶠ z in 𝓝 z₀,g z = (z - z₀) ^ m * h z ∧ AnalyticAt ℂ h z ∧
      h z / h z₀ ∈ Complex.slitPlane ∧ z ∈ W:=by
    have hclose:∀ᶠ z in 𝓝 z₀,h z / h z₀ ∈ Complex.slitPlane:=by
      have hc:ContinuousAt (fun z => h z / h z₀) z₀ :=
        hhan.continuousAt.div_const (h z₀)
      exact hc.tendsto (by
        rw [div_self hhz₀]; exact Complex.isOpen_slitPlane.mem_nhds Complex.one_mem_slitPlane)
    filter_upwards [hfac,hhan.eventually_analyticAt,hclose,hWo.mem_nhds hz₀] with z a b c d
    exact ⟨by simpa [smul_eq_mul] using a,b,c,d⟩
  obtain ⟨r,hr,Hr⟩:=Metric.eventually_nhds_iff.mp hev
  let c₀:=Complex.log (h z₀)
  let u:ℂ → ℂ:=fun z =>
    (z - z₀) * Complex.exp ((c₀ + Complex.log (h z / h z₀)) / (m:ℂ))
  have hud:∀ z ∈ Metric.ball z₀ r,DifferentiableAt ℂ u z:=fun z hz => by
    obtain ⟨_,ha,hs,_⟩:=Hr hz
    have hl:DifferentiableAt ℂ (fun w => Complex.log (h w / h z₀)) z :=
      DifferentiableAt.comp (g:=Complex.log) (f:=fun w => h w / h z₀) z
        (Complex.hasDerivAt_log hs).differentiableAt (ha.differentiableAt.div_const _)
    exact (differentiableAt_id.sub (differentiableAt_const z₀)).mul
      (((differentiableAt_const c₀).add hl).div_const (m:ℂ)).cexp
  have hum:∀ z ∈ Metric.ball z₀ r,u z ^ m = g z:=fun z hz => by
    obtain ⟨hgf,_,hs,_⟩:=Hr hz
    have hne_hz:h z / h z₀ ≠ 0:=Complex.slitPlane_ne_zero hs
    dsimp only [u]
    rw [mul_pow,← Complex.exp_natCast_mul,
      mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (by omega)),
      Complex.exp_add,Complex.exp_log hhz₀,Complex.exp_log hne_hz,
      mul_div_cancel₀ _ hhz₀,hgf]
  have huz₀:u z₀ = 0:=by simp [u]
  have hu_nc:∃ a ∈ Metric.ball z₀ r,∃ b ∈ Metric.ball z₀ r,u a ≠ u b:=by
    let z₁:ℂ:=z₀ + ((r / 2:ℝ):ℂ)
    have hz₁:z₁ ∈ Metric.ball z₀ r:=by
      rw [mem_ball_iff_norm,show z₁ - z₀ = ((r / 2:ℝ):ℂ) by simp [z₁],Complex.norm_real,
        Real.norm_eq_abs,abs_of_pos (half_pos hr)]
      exact half_lt_self hr
    refine ⟨z₀,Metric.mem_ball_self hr,z₁,hz₁,fun he => ?_⟩
    rw [huz₀] at he
    have:z₁ - z₀ = 0:=(mul_eq_zero.mp he.symm).resolve_right (Complex.exp_ne_zero _)
    have:((r / 2:ℝ):ℂ) = 0:=by simpa [z₁] using this
    exact (half_pos hr).ne' (Complex.ofReal_eq_zero.mp this)
  have hopen:=holo_open_map Metric.isOpen_ball (isConnected_ball hr)
    (fun z hz => (hud z hz).differentiableWithinAt) hu_nc
    (Metric.mem_ball_self hr) hr Subset.rfl
  rw [huz₀,mem_interior_iff_mem_nhds,Metric.mem_nhds_iff] at hopen
  obtain ⟨η,hη,Hη⟩:=hopen
  let w₁:ℂ:=((η / 2:ℝ):ℂ)
  let ζ:ℂ:=Complex.exp (2 * Real.pi * I / (m:ℂ))
  let w₂:ℂ:=w₁ * ζ
  have hζn:‖ζ‖ = 1:=by
    have:2 * (Real.pi:ℂ) * I / (m:ℂ) = ((2 * Real.pi / (m:ℝ):ℝ):ℂ) * I:=by
      push_cast; ring
    rw [show ζ = _ from congrArg Complex.exp this,Complex.norm_exp_ofReal_mul_I]
  have hw₁:w₁ ∈ Metric.ball (0:ℂ) η:=by
    rw [mem_ball_zero_iff,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (half_pos hη)]
    exact half_lt_self hη
  have hw₂:w₂ ∈ Metric.ball (0:ℂ) η:=by
    rw [mem_ball_zero_iff,norm_mul,hζn,mul_one,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos (half_pos hη)]
    exact half_lt_self hη
  obtain ⟨z₁,hz₁,h1⟩:=Hη hw₁
  obtain ⟨z₂,hz₂,h2⟩:=Hη hw₂
  have hζne1:ζ ≠ 1:=by
    intro h1'
    rw [Complex.exp_eq_one_iff] at h1'
    obtain ⟨k,hk⟩:=h1'
    have hpi:(2 * (Real.pi:ℂ) * I) ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero
    have hkm:(1:ℂ) / (m:ℂ) = (k:ℂ):=by
      refine mul_right_cancel₀ hpi ?_
      simpa [div_eq_inv_mul,mul_comm,mul_left_comm,mul_assoc] using hk
    have hmk:(k:ℂ) * (m:ℂ) = 1:=by
      rw [← hkm]; field_simp [show (m:ℂ) ≠ 0 from Nat.cast_ne_zero.mpr (by omega)]
    have hmki:k * (m:ℤ) = 1:=by exact_mod_cast hmk
    have:(m:ℤ) ∣ 1:=⟨k,by linarith⟩
    have:m ≤ 1:=by
      have hle:=Int.le_of_dvd one_pos this
      omega
    omega
  have hw12:w₁ ≠ w₂:=fun he => hζne1 <|
    mul_left_cancel₀ (show w₁ ≠ 0 from Complex.ofReal_ne_zero.mpr (half_pos hη).ne')
      (by simpa [w₂] using he.symm)
  have hz12:z₁ ≠ z₂:=fun he => hw12 (by rw [← h1,← h2,he])
  have hζm:ζ ^ m = 1:=by
    dsimp only [ζ]
    rw [← Complex.exp_natCast_mul,mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (by omega)),
      Complex.exp_two_pi_mul_I]
  have hgeq:g z₁ = g z₂:=by
    rw [← hum z₁ hz₁,← hum z₂ hz₂,h1,h2,mul_pow,hζm,mul_one]
  exact hz12 (hinj (Hr hz₁).2.2.2 (Hr hz₂).2.2.2 (by dsimp [g] at hgeq; linear_combination hgeq))
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/89dcb9557f66fad3a4939dee43b144a16acdf7b1/proofs/mo-235589.lean#L4121-L4336 (via LTS Wiki)
private lemma montel_unit_ball {W:Set ℂ} (hWo:IsOpen W) (hWne:W.Nonempty)
    {fn:ℕ → ℂ → ℂ} (hfn:∀ n,DifferentiableOn ℂ (fn n) W)
    (hbdd:∀ n,∀ z ∈ W,‖fn n z‖ < 1) :
    ∃ (φ:ℕ → ℕ) (f:ℂ → ℂ),StrictMono φ ∧ DifferentiableOn ℂ f W ∧
      TendstoLocallyUniformlyOn (fn ∘ φ) f atTop W ∧
      (∀ z ∈ W,‖f z‖ ≤ 1) ∧
      (∀ z ∈ W,Tendsto (fun n => deriv (fn (φ n)) z) atTop (𝓝 (deriv f z))):=by
  -- 1. Countable dense subset d : ℕ → ℂ of W via ℚ × ℚ
  let qPt:ℚ × ℚ → ℂ:=fun q => ((q.1:ℝ):ℂ) + ((q.2:ℝ):ℂ) * I
  let S:Set ℂ:=(range qPt) ∩ W
  have hS_cnt:S.Countable:=(Set.countable_range qPt).mono inter_subset_left
  obtain ⟨w₀,hw₀⟩:=hWne
  have hS_dense:∀ z ∈ W,∀ ε > (0:ℝ),∃ u ∈ S,dist u z < ε:=by
    intro z hz ε hε
    obtain ⟨δ,hδ,Hδ⟩:=Metric.isOpen_iff.mp hWo z hz
    let η:=min ε δ / 2
    have hη:0 < η:=half_pos (lt_min hε hδ)
    obtain ⟨q₁,hq₁1,hq₁2⟩:=exists_rat_btwn (show z.re - η < z.re + η by linarith)
    obtain ⟨q₂,hq₂1,hq₂2⟩:=exists_rat_btwn (show z.im - η < z.im + η by linarith)
    have hd:dist (qPt (q₁,q₂)) z < min ε δ:=by
      rw [dist_eq_norm]
      calc ‖qPt (q₁,q₂) - z‖
          ≤ |(qPt (q₁,q₂) - z).re| + |(qPt (q₁,q₂) - z).im| :=
            Complex.norm_le_abs_re_add_abs_im _
        _ = |(q₁:ℝ) - z.re| + |(q₂:ℝ) - z.im|:=by simp [qPt]
        _ < η + η:=add_lt_add (abs_lt.mpr ⟨by linarith,by linarith⟩)
            (abs_lt.mpr ⟨by linarith,by linarith⟩)
        _ = min ε δ:=add_halves _
    exact ⟨qPt (q₁,q₂),⟨⟨(q₁,q₂),rfl⟩,Hδ (lt_of_lt_of_le hd (min_le_right _ _))⟩,
      lt_of_lt_of_le hd (min_le_left _ _)⟩
  have hS_ne:S.Nonempty:=by
    obtain ⟨u,hu,_⟩:=hS_dense w₀ hw₀ 1 one_pos; exact ⟨u,hu⟩
  obtain ⟨d,hd_range⟩:=hS_cnt.exists_eq_range hS_ne
  have hdW:∀ k,d k ∈ W:=fun k => by
    have:d k ∈ S:=hd_range ▸ mem_range_self k; exact this.2
  have hstep:∀ (ψ:ℕ → ℕ),StrictMono ψ → ∀ k:ℕ,
      ∃ (χ:ℕ → ℕ),StrictMono χ ∧ ∃ L ∈ Metric.closedBall (0:ℂ) 1,
        Tendsto (fun n => fn (ψ (χ n)) (d k)) atTop (𝓝 L):=by
    intro ψ _ k
    obtain ⟨L,hL,χ,hχ,ht⟩:=(isCompact_closedBall (0:ℂ) 1).tendsto_subseq
      (fun n => mem_closedBall_zero_iff.mpr (hbdd (ψ n) (d k) (hdW k)).le)
    exact ⟨χ,hχ,L,hL,ht⟩
  let stepFn:{ψ:ℕ → ℕ // StrictMono ψ} → ℕ → {ψ:ℕ → ℕ // StrictMono ψ} :=
    fun ⟨ψ,hψ⟩ k =>
      let χ:=(hstep ψ hψ k).choose
      ⟨ψ ∘ χ,hψ.comp (hstep ψ hψ k).choose_spec.1⟩
  let seq:ℕ → {ψ:ℕ → ℕ // StrictMono ψ} :=
    Nat.rec ⟨id,strictMono_id⟩ (fun k s => stepFn s k)
  let φ:ℕ → ℕ:=fun n => (seq n).1 n
  have hseq_sub:∀ k m,k ≤ m → ∃ α:ℕ → ℕ,StrictMono α ∧ (seq m).1 = (seq k).1 ∘ α:=by
    intro k m hkm
    induction hkm with
    | refl => exact ⟨id,strictMono_id,rfl⟩
    | @step m _ ih =>
      obtain ⟨α,hα,heq⟩:=ih
      let χ:=(hstep (seq m).1 (seq m).2 m).choose
      have hχ:StrictMono χ:=(hstep (seq m).1 (seq m).2 m).choose_spec.1
      exact ⟨α ∘ χ,hα.comp hχ,by change (seq m).1 ∘ χ = _; rw [heq]; rfl⟩
  have hφ_mono:StrictMono φ:=by
    refine strictMono_nat_of_lt_succ fun n => ?_
    let χ:=(hstep (seq n).1 (seq n).2 n).choose
    have hχ:StrictMono χ:=(hstep (seq n).1 (seq n).2 n).choose_spec.1
    change (seq n).1 n < (seq n).1 (χ (n + 1))
    exact (seq n).2 (lt_of_lt_of_le (Nat.lt_succ_self n) (hχ.id_le (n + 1)))
  have hφ_conv_d:∀ k,∃ L,Tendsto (fun n => fn (φ n) (d k)) atTop (𝓝 L):=by
    intro k
    obtain ⟨L,_,hL⟩:=(hstep (seq k).1 (seq k).2 k).choose_spec.2
    refine ⟨L,Metric.tendsto_atTop.mpr fun ε hε => ?_⟩
    obtain ⟨N,hN⟩:=Metric.tendsto_atTop.mp hL ε hε
    refine ⟨max N (k + 1),fun n hn => ?_⟩
    obtain ⟨α,hα,heq⟩:=hseq_sub (k + 1) n (le_of_max_le_right hn)
    have hval:φ n = (seq (k + 1)).1 (α n):=congrFun heq n
    rw [hval]
    exact hN (α n) (le_trans (le_of_max_le_left hn) (hα.id_le n))
  have hlip:∀ {z:ℂ} {δ:ℝ},0 < δ → Metric.closedBall z (2 * δ) ⊆ W →
      ∀ n,∀ u ∈ Metric.ball z δ,∀ v ∈ Metric.ball z δ,
        ‖fn n u - fn n v‖ ≤ (1 / δ) * ‖u - v‖:=by
    intro z δ hδ hcb n u hu v hv
    have hd_le:∀ w ∈ Metric.ball z δ,‖deriv (fn n) w‖ ≤ 1 / δ:=fun w hw => by
      have hw_cb:Metric.closedBall w δ ⊆ W:=fun ξ hξ => hcb (mem_closedBall.mpr (by
        calc dist ξ z ≤ dist ξ w + dist w z:=dist_triangle ξ w z
          _ ≤ δ + δ:=by linarith [mem_closedBall.mp hξ,mem_ball.mp hw]
          _ = 2 * δ:=by ring))
      have hdc:DiffContOnCl ℂ (fn n) (Metric.ball w δ) :=
        ⟨(hfn n).mono (Metric.ball_subset_closedBall.trans hw_cb),
          by rw [closure_ball w hδ.ne']; exact (hfn n).continuousOn.mono hw_cb⟩
      simpa [one_div] using Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hδ hdc (C:=1)
        (fun ξ hξ => (hbdd n ξ (hw_cb (Metric.sphere_subset_closedBall hξ))).le)
    exact (convex_ball z δ).norm_image_sub_le_of_norm_deriv_le
      (fun w hw => (hfn n).differentiableAt (hWo.mem_nhds (hcb (Metric.ball_subset_closedBall
        (Metric.ball_subset_ball (by linarith) hw)))))
      hd_le hv hu
  have huc:∀ {z:ℂ} {δ:ℝ},0 < δ → Metric.closedBall z (2 * δ) ⊆ W →
      UniformCauchySeqOn (fn ∘ φ) atTop (Metric.ball z (δ / 2)):=by
    intro z δ hδ hcb
    rw [Metric.uniformCauchySeqOn_iff]
    intro ε hε
    let η:=min (δ / 2) (ε * δ / 6)
    have hη:0 < η:=lt_min (half_pos hδ) (by positivity)
    obtain ⟨t,ht⟩:=(isCompact_closedBall z (δ / 2)).elim_finite_subcover
      (fun k:ℕ => Metric.ball (d k) η) (fun _ => Metric.isOpen_ball)
      (fun w hw => by
        have hwW:w ∈ W:=hcb (Metric.closedBall_subset_closedBall (by linarith) hw)
        obtain ⟨u,huS,hud⟩:=hS_dense w hwW η hη
        rw [hd_range] at huS
        obtain ⟨k,rfl⟩:=huS
        exact mem_iUnion.mpr ⟨k,by rwa [dist_comm] at hud⟩)
    have hc_k:∀ k:ℕ,∃ N:ℕ,∀ a ≥ N,∀ b ≥ N,
        ‖fn (φ a) (d k) - fn (φ b) (d k)‖ < ε / 3:=fun k => by
      obtain ⟨L,hL⟩:=hφ_conv_d k
      obtain ⟨N,hN⟩:=Metric.tendsto_atTop.mp hL (ε / 6) (by positivity)
      refine ⟨N,fun a ha b hb => ?_⟩
      rw [← dist_eq_norm]
      calc dist (fn (φ a) (d k)) (fn (φ b) (d k))
          ≤ dist (fn (φ a) (d k)) L + dist (fn (φ b) (d k)) L:=dist_triangle_right _ _ _
        _ < ε / 6 + ε / 6:=add_lt_add (hN a ha) (hN b hb)
        _ = ε / 3:=by ring
    choose Nf hNf using hc_k
    refine ⟨t.sup Nf,fun a ha b hb w hw => ?_⟩
    obtain ⟨k,hkt,hwk⟩:=mem_iUnion₂.mp (ht (Metric.ball_subset_closedBall hw))
    have hdk_b:d k ∈ Metric.ball z δ:=mem_ball.mpr (by
      calc dist (d k) z ≤ dist w (d k) + dist w z:=by
            rw [dist_comm w (d k)]; exact dist_triangle _ _ _
        _ < η + δ / 2:=add_lt_add (mem_ball.mp hwk) (mem_ball.mp hw)
        _ ≤ δ / 2 + δ / 2:=by linarith [min_le_left (δ / 2) (ε * δ / 6)]
        _ = δ:=add_halves δ)
    have hwb:w ∈ Metric.ball z δ:=Metric.ball_subset_ball (by linarith) hw
    have hl1:=hlip hδ hcb (φ a) w hwb (d k) hdk_b
    have hl2:=hlip hδ hcb (φ b) w hwb (d k) hdk_b
    have hstep_bd:(1 / δ) * ‖w - d k‖ ≤ ε / 6:=by
      have h1:‖w - d k‖ ≤ ε * δ / 6 :=
        (mem_ball_iff_norm.mp hwk).le.trans (min_le_right _ _)
      calc (1 / δ) * ‖w - d k‖ ≤ (1 / δ) * (ε * δ / 6) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = ε / 6:=by field_simp [hδ.ne']
    have hmid:=hNf k a (le_trans (Finset.le_sup hkt) ha) b (le_trans (Finset.le_sup hkt) hb)
    rw [dist_eq_norm]
    change ‖fn (φ a) w - fn (φ b) w‖ < ε
    calc ‖fn (φ a) w - fn (φ b) w‖
        = ‖(fn (φ a) w - fn (φ a) (d k)) + (fn (φ a) (d k) - fn (φ b) (d k)) -
            (fn (φ b) w - fn (φ b) (d k))‖:=by ring_nf
      _ ≤ ‖fn (φ a) w - fn (φ a) (d k)‖ + ‖fn (φ a) (d k) - fn (φ b) (d k)‖ +
            ‖fn (φ b) w - fn (φ b) (d k)‖ :=
          (norm_sub_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
      _ < ε / 6 + ε / 3 + ε / 6:=by linarith
      _ < ε:=by linarith
  have hpt:∀ z ∈ W,∃ L,Tendsto (fun n => fn (φ n) z) atTop (𝓝 L):=fun z hz => by
    obtain ⟨r,hr,Hr⟩:=Metric.isOpen_iff.mp hWo z hz
    have hcb:Metric.closedBall z (2 * (r / 3)) ⊆ W :=
      (Metric.closedBall_subset_ball (by linarith)).trans Hr
    exact cauchySeq_tendsto_of_complete
      ((huc (by positivity) hcb).cauchySeq (Metric.mem_ball_self (by positivity)))
  let f:ℂ → ℂ:=fun z => if hz:z ∈ W then (hpt z hz).choose else 0
  have hf_pt:∀ z ∈ W,Tendsto (fun n => fn (φ n) z) atTop (𝓝 (f z)):=fun z hz => by
    simp only [f,dite_eq_left hz]; exact (hpt z hz).choose_spec
  have htlu:TendstoLocallyUniformlyOn (fn ∘ φ) f atTop W:=by
    rw [tendstoLocallyUniformlyOn_iff_forall_isCompact hWo]
    intro K hKW hKcp
    exact (UniformCauchySeqOn.tendstoUniformlyOn_of_tendsto (by
      have hcov:∀ z ∈ K,∃ δ > (0:ℝ),Metric.closedBall z (2 * δ) ⊆ W:=fun z hz => by
        obtain ⟨r,hr,Hr⟩:=Metric.isOpen_iff.mp hWo z (hKW hz)
        exact ⟨r / 3,by positivity,(Metric.closedBall_subset_ball (by linarith)).trans Hr⟩
      choose δf hδf hδW using hcov
      obtain ⟨t,htK⟩:=hKcp.elim_finite_subcover
        (fun z:K => Metric.ball z.1 (δf z.1 z.2 / 2)) (fun _ => Metric.isOpen_ball)
        (fun z hz => mem_iUnion.mpr ⟨⟨z,hz⟩,Metric.mem_ball_self (half_pos (hδf z hz))⟩)
      rw [Metric.uniformCauchySeqOn_iff]
      intro ε hε
      have hN:∀ x:K,∃ N,∀ a ≥ N,∀ b ≥ N,
          ∀ w ∈ Metric.ball x.1 (δf x.1 x.2 / 2),dist ((fn ∘ φ) a w) ((fn ∘ φ) b w) < ε :=
        fun x => Metric.uniformCauchySeqOn_iff.mp (huc (hδf x.1 x.2) (hδW x.1 x.2)) ε hε
      choose Ng hNg using hN
      exact ⟨t.sup Ng,fun a ha b hb w hw => by
        obtain ⟨x,hxt,hwx⟩:=mem_iUnion₂.mp (htK hw)
        exact hNg x a (le_trans (Finset.le_sup hxt) ha) b (le_trans (Finset.le_sup hxt) hb) w hwx⟩)
      (fun z hz => hf_pt z (hKW hz)))
  have hf_diff:DifferentiableOn ℂ f W :=
    htlu.differentiableOn (Eventually.of_forall fun n => hfn (φ n)) hWo
  have hf_le:∀ z ∈ W,‖f z‖ ≤ 1:=fun z hz =>
    le_of_tendsto (hf_pt z hz).norm (Eventually.of_forall fun n => (hbdd (φ n) z hz).le)
  have hf_deriv:∀ z ∈ W,Tendsto (fun n => deriv (fn (φ n)) z) atTop (𝓝 (deriv f z)):=by
    intro z hz
    obtain ⟨r,hr,Hr⟩:=Metric.isOpen_iff.mp hWo z hz
    let δ:=r / 2
    have hδ:0 < δ:=half_pos hr
    have hcb:Metric.closedBall z δ ⊆ W :=
      (Metric.closedBall_subset_ball (half_lt_self hr)).trans Hr
    have hunif:TendstoUniformlyOn (fn ∘ φ) f atTop (Metric.closedBall z δ) :=
      (tendstoLocallyUniformlyOn_iff_forall_isCompact hWo).mp htlu _ hcb
        (isCompact_closedBall z δ)
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N,hN⟩:=Filter.eventually_atTop.mp
      (Metric.tendstoUniformlyOn_iff.mp hunif (ε * δ / 2) (by positivity))
    refine ⟨N,fun n hn => ?_⟩
    rw [dist_eq_norm,← deriv_sub ((hfn (φ n)).differentiableAt (hWo.mem_nhds hz))
      (hf_diff.differentiableAt (hWo.mem_nhds hz))]
    have hdc:DiffContOnCl ℂ (fun w => fn (φ n) w - f w) (Metric.ball z δ) :=
      ⟨((hfn (φ n)).sub hf_diff).mono (Metric.ball_subset_closedBall.trans hcb),
        by rw [closure_ball z hδ.ne']; exact ((hfn (φ n)).sub hf_diff).continuousOn.mono hcb⟩
    have hce:=Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hδ hdc (C:=ε * δ / 2)
      (fun w hw => by
        have:=hN n hn w (Metric.sphere_subset_closedBall hw)
        rw [dist_eq_norm,norm_sub_rev] at this
        exact this.le)
    calc ‖deriv (fun w => fn (φ n) w - f w) z‖ ≤ (ε * δ / 2) / δ:=hce
      _ = ε / 2:=by field_simp [hδ.ne']
      _ < ε:=half_lt_self hε
  exact ⟨φ,f,hφ_mono,hf_diff,htlu,hf_le,hf_deriv⟩
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/89dcb9557f66fad3a4939dee43b144a16acdf7b1/proofs/mo-235589.lean#L4337-L4393 (via LTS Wiki)
lemma mobius_props {α:ℂ} (hα:‖α‖ < 1) :
    let φ:ℂ → ℂ:=fun z => (z - α) / (1 - starRingEnd ℂ α * z)
    (∀ z ∈ Metric.ball (0:ℂ) 1,1 - starRingEnd ℂ α * z ≠ 0) ∧
    (∀ z ∈ Metric.ball (0:ℂ) 1,φ z ∈ Metric.ball (0:ℂ) 1) ∧
    InjOn φ (Metric.ball (0:ℂ) 1) ∧
    (∀ z ∈ Metric.ball (0:ℂ) 1,
      HasDerivAt φ ((1 - (‖α‖:ℂ) ^ 2) / (1 - starRingEnd ℂ α * z) ^ 2) z):=by
  intro φ
  have hden:∀ z ∈ Metric.ball (0:ℂ) 1,1 - starRingEnd ℂ α * z ≠ 0:=fun z hz he => by
    have h1:‖starRingEnd ℂ α * z‖ < 1:=by
      rw [norm_mul,RingHomIsometric.norm_map]
      calc ‖α‖ * ‖z‖ ≤ ‖α‖ * 1 :=
            mul_le_mul_of_nonneg_left (mem_ball_zero_iff.mp hz).le (norm_nonneg α)
        _ < 1:=by linarith
    have h2:(1:ℂ) = starRingEnd ℂ α * z:=sub_eq_zero.mp he
    rw [← h2,norm_one] at h1; exact lt_irrefl _ h1
  have hmap:∀ z ∈ Metric.ball (0:ℂ) 1,φ z ∈ Metric.ball (0:ℂ) 1:=fun z hz => by
    have hz1:‖z‖ < 1:=mem_ball_zero_iff.mp hz
    rw [mem_ball_zero_iff]
    dsimp only [φ]
    rw [norm_div,div_lt_one (norm_pos_iff.mpr (hden z hz))]
    have hdiff:Complex.normSq (1 - starRingEnd ℂ α * z) - Complex.normSq (z - α) =
        (1 - Complex.normSq α) * (1 - Complex.normSq z):=by
      simp only [Complex.normSq_apply,Complex.sub_re,Complex.sub_im,Complex.one_re,
        Complex.one_im,Complex.mul_re,Complex.mul_im,Complex.conj_re,Complex.conj_im]
      ring
    have ha2:Complex.normSq α < 1:=by rw [← Complex.sq_norm]; nlinarith [norm_nonneg α]
    have hz2:Complex.normSq z < 1:=by rw [← Complex.sq_norm]; nlinarith [norm_nonneg z]
    have hlt:‖z - α‖ ^ 2 < ‖1 - starRingEnd ℂ α * z‖ ^ 2:=by
      rw [Complex.sq_norm,Complex.sq_norm]; nlinarith [mul_pos (sub_pos.mpr ha2) (sub_pos.mpr hz2)]
    nlinarith [norm_nonneg (z - α),norm_nonneg (1 - starRingEnd ℂ α * z)]
  have hinj:InjOn φ (Metric.ball (0:ℂ) 1):=fun z₁ hz₁ z₂ hz₂ heq => by
    have hd1:=hden z₁ hz₁; have hd2:=hden z₂ hz₂
    dsimp only [φ] at heq
    rw [div_eq_div_iff hd1 hd2] at heq
    have hfac:(z₁ - z₂) * (1 - (starRingEnd ℂ α) * α) = 0:=by linear_combination heq
    have h1a:1 - (starRingEnd ℂ α) * α ≠ 0:=by
      rw [mul_comm,Complex.mul_conj,← Complex.ofReal_one,← Complex.ofReal_sub,
        Complex.ofReal_ne_zero,Complex.normSq_eq_norm_sq]
      nlinarith [norm_nonneg α]
    exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_right h1a)
  have hder:∀ z ∈ Metric.ball (0:ℂ) 1,
      HasDerivAt φ ((1 - (‖α‖:ℂ) ^ 2) / (1 - starRingEnd ℂ α * z) ^ 2) z:=fun z hz => by
    have h1:HasDerivAt (fun u:ℂ => u - α) 1 z:=(hasDerivAt_id z).sub_const α
    have h2:HasDerivAt (fun u:ℂ => 1 - starRingEnd ℂ α * u) (-starRingEnd ℂ α) z:=by
      simpa using ((hasDerivAt_id z).const_mul (starRingEnd ℂ α)).const_sub 1
    have h3:=h1.div h2 (hden z hz)
    have hnum:(1:ℂ) * (1 - starRingEnd ℂ α * z) - (z - α) * (-starRingEnd ℂ α) =
        1 - (‖α‖:ℂ) ^ 2:=by
      have hca:α * starRingEnd ℂ α = (‖α‖:ℂ) ^ 2:=by
        rw [Complex.mul_conj,Complex.normSq_eq_norm_sq]; push_cast; rfl
      linear_combination -hca
    rwa [hnum] at h3
  exact ⟨hden,hmap,hinj,hder⟩
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/89dcb9557f66fad3a4939dee43b144a16acdf7b1/proofs/mo-235589.lean#L4394-L4674 (via LTS Wiki)
lemma riemann_mapping_bounded {W:Set ℂ} (hWo:IsOpen W) (hWb:Bornology.IsBounded W)
    (hWconn:IsConnected W) (hWc:IsPreconnected Wᶜ) {w₀:ℂ} (hw₀:w₀ ∈ W) :
    ∃ (ψ f:ℂ → ℂ),DifferentiableOn ℂ ψ (Metric.ball 0 1) ∧
      DifferentiableOn ℂ f W ∧
      MapsTo ψ (Metric.ball 0 1) W ∧
      MapsTo f W (Metric.ball 0 1) ∧
      (∀ z ∈ Metric.ball (0:ℂ) 1,f (ψ z) = z) ∧
      (∀ w ∈ W,ψ (f w) = w) ∧
      ψ 0 = w₀ ∧
      (∀ z ∈ Metric.ball (0:ℂ) 1,deriv ψ z ≠ 0):=by
  let Fam:Set (ℂ → ℂ):={f | DifferentiableOn ℂ f W ∧ InjOn f W ∧
    MapsTo f W (Metric.ball 0 1) ∧ f w₀ = 0 ∧ 0 < (deriv f w₀).re}
  obtain ⟨R,hR⟩:=hWb.subset_ball w₀
  let R':=max R 1
  have hR':0 < R':=lt_of_lt_of_le one_pos (le_max_right R 1)
  let f₀:ℂ → ℂ:=fun z => (z - w₀) / ((2 * R':ℝ):ℂ)
  have hf₀:f₀ ∈ Fam:=by
    have hcne:((2 * R':ℝ):ℂ) ≠ 0:=Complex.ofReal_ne_zero.mpr (by positivity)
    have hd:∀ z,HasDerivAt f₀ (((2 * R':ℝ):ℂ)⁻¹) z:=fun z => by
      simpa [f₀,div_eq_mul_inv] using ((hasDerivAt_id z).sub_const w₀).div_const ((2 * R':ℝ):ℂ)
    refine ⟨fun z _ => (hd z).differentiableAt.differentiableWithinAt,
      fun z₁ _ z₂ _ he => sub_eq_zero.mp (by
        have:=div_left_inj₀ hcne |>.mp he; linear_combination this),
      fun z hz => mem_ball_zero_iff.mpr ?_,
      by simp [f₀],?_⟩
    · simp only [f₀,norm_div,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos (by positivity:0 < 2 * R')]
      rw [div_lt_one (by positivity)]
      have:‖z - w₀‖ < R:=mem_ball_iff_norm.mp (hR hz)
      have:R ≤ R':=le_max_left R 1
      linarith
    · rw [(hd w₀).deriv,← Complex.ofReal_inv,Complex.ofReal_re]
      positivity
  -- Upper bound on (deriv f w₀).re via Cauchy estimate
  obtain ⟨r₀,hr₀,Hr₀⟩:=Metric.isOpen_iff.mp hWo w₀ hw₀
  let δ₀:=r₀ / 2
  have hδ₀:0 < δ₀:=half_pos hr₀
  have hcb₀:Metric.closedBall w₀ δ₀ ⊆ W :=
    (Metric.closedBall_subset_ball (half_lt_self hr₀)).trans Hr₀
  let S:Set ℝ:=(fun f:ℂ → ℂ => (deriv f w₀).re) '' Fam
  have hS_ne:S.Nonempty:=⟨(deriv f₀ w₀).re,f₀,hf₀,rfl⟩
  have hS_bdd:BddAbove S:=by
    refine ⟨1 / δ₀,?_⟩
    rintro _ ⟨f,hf,rfl⟩
    have hdc:DiffContOnCl ℂ f (Metric.ball w₀ δ₀) :=
      ⟨hf.1.mono (Metric.ball_subset_closedBall.trans hcb₀),
        by rw [closure_ball w₀ hδ₀.ne']; exact hf.1.continuousOn.mono hcb₀⟩
    have hce:=Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hδ₀ hdc (C:=1)
      (fun z hz => (mem_ball_zero_iff.mp (hf.2.2.1 (hcb₀ (Metric.sphere_subset_closedBall hz)))).le)
    exact (Complex.re_le_norm _).trans (by simpa [one_div] using hce)
  let M:=sSup S
  have hM_pos:0 < M:=lt_of_lt_of_le hf₀.2.2.2.2 (le_csSup hS_bdd ⟨f₀,hf₀,rfl⟩)
  have hseq:∀ n:ℕ,∃ g ∈ Fam,M - 1 / ((n:ℝ) + 1) < (deriv g w₀).re:=fun n => by
    obtain ⟨y,⟨g,hg,rfl⟩,hy⟩:=exists_lt_of_lt_csSup hS_ne
      (show M - 1 / ((n:ℝ) + 1) < M by linarith [show 0 < 1 / ((n:ℝ) + 1) by positivity])
    exact ⟨g,hg,hy⟩
  choose fn hfn_fam hfn_lt using hseq
  obtain ⟨φ,f,hφ,hf_diff,htlu,hf_le,hf_deriv⟩:=montel_unit_ball hWo ⟨w₀,hw₀⟩
    (fun n => (hfn_fam n).1) (fun n z hz => mem_ball_zero_iff.mp ((hfn_fam n).2.2.1 hz))
  have hfw₀:f w₀ = 0:=tendsto_nhds_unique (htlu.tendsto_at hw₀)
    (by simp only [Function.comp_def,(hfn_fam _).2.2.2.1]; exact tendsto_const_nhds)
  have hdf_re:(deriv f w₀).re = M:=by
    have ht:Tendsto (fun n => (deriv (fn (φ n)) w₀).re) atTop (𝓝 (deriv f w₀).re) :=
      (Complex.continuous_re.tendsto _).comp (hf_deriv w₀ hw₀)
    refine le_antisymm (le_of_tendsto ht (Eventually.of_forall fun n =>
        le_csSup hS_bdd ⟨fn (φ n),hfn_fam (φ n),rfl⟩)) ?_
    have hlb:Tendsto (fun n:ℕ => M - 1 / ((φ n:ℝ) + 1)) atTop (𝓝 (M - 0)) :=
      tendsto_const_nhds.sub (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop)
    rw [sub_zero] at hlb
    exact le_of_tendsto_of_tendsto hlb ht
      (Eventually.of_forall fun n => (hfn_lt (φ n)).le)
  have hf_nc:∃ a ∈ W,∃ b ∈ W,f a ≠ f b:=by
    by_contra hconst; push Not at hconst
    have hfeq:EqOn f (fun _ => f w₀) W:=fun z hz => hconst z hz w₀ hw₀
    have hd0:deriv f w₀ = 0:=by
      have:HasDerivAt f 0 w₀ :=
        (hasDerivAt_const w₀ (f w₀)).congr_of_eventuallyEq
          (Filter.eventually_of_mem (hWo.mem_nhds hw₀) fun z hz => hfeq hz)
      exact this.deriv
    rw [hd0,Complex.zero_re] at hdf_re; linarith
  have hf_inj:InjOn f W:=hurwitz_injOn hWo hWconn (fun n => (hfn_fam (φ n)).1)
    (fun n => (hfn_fam (φ n)).2.1) htlu hf_diff hf_nc
  have hf_map:MapsTo f W (Metric.ball 0 1):=fun z hz => by
    rw [mem_ball_zero_iff]
    refine lt_of_le_of_ne (hf_le z hz) fun he1 => ?_
    obtain ⟨ε,hε,Hε⟩:=Metric.isOpen_iff.mp hWo z hz
    have hint:=holo_open_map hWo hWconn hf_diff hf_nc hz hε Hε
    obtain ⟨η,hη,Hη⟩:=Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hint)
    let w:ℂ:=((1 + η / 2:ℝ):ℂ) * f z
    have hwb:w ∈ Metric.ball (f z) η:=by
      have hsub:w - f z = ((η / 2:ℝ):ℂ) * f z:=by dsimp [w]; push_cast; ring
      rw [mem_ball_iff_norm,hsub,norm_mul,he1,mul_one,Complex.norm_real,Real.norm_eq_abs,
        abs_of_pos (half_pos hη)]
      exact half_lt_self hη
    obtain ⟨u,hu,hfu⟩:=Hη hwb
    have h1:‖w‖ ≤ 1:=hfu ▸ hf_le u (Hε hu)
    have h2:‖w‖ = 1 + η / 2:=by
      dsimp only [w]
      rw [norm_mul,he1,mul_one,Complex.norm_real,Real.norm_eq_abs,
        abs_of_pos (by positivity:0 < 1 + η / 2)]
    linarith
  have hf_surj:SurjOn f W (Metric.ball 0 1):=by
    intro α hα
    by_contra hnot
    have hα1:‖α‖ < 1:=mem_ball_zero_iff.mp hα
    have hα0:α ≠ 0:=fun he => hnot ⟨w₀,hw₀,hfw₀.trans he.symm⟩
    obtain ⟨hden_α,hmap_α,hinj_α,hder_α⟩:=mobius_props hα1
    let φα:ℂ → ℂ:=fun z => (z - α) / (1 - starRingEnd ℂ α * z)
    let g:ℂ → ℂ:=fun z => φα (f z)
    have hgd:DifferentiableOn ℂ g W:=fun z hz =>
      ((hder_α (f z) (hf_map hz)).differentiableAt.differentiableWithinAt).comp z (hf_diff z hz)
        hf_map
    have hg_ne:∀ z ∈ W,g z ≠ 0:=fun z hz he => by
      dsimp only [g,φα] at he
      rcases div_eq_zero_iff.mp he with h1 | h2
      · exact hnot ⟨z,hz,sub_eq_zero.mp h1⟩
      · exact hden_α (f z) (hf_map hz) h2
    obtain ⟨s,hsd,hsq⟩:=exists_holo_sqrt hWo hWb hWconn hWc hgd hg_ne
    have hs_map:MapsTo s W (Metric.ball 0 1):=fun z hz => by
      rw [mem_ball_zero_iff]
      have:‖s z‖ ^ 2 < 1:=by
        rw [← norm_pow,hsq z hz]; exact mem_ball_zero_iff.mp (hmap_α (f z) (hf_map hz))
      nlinarith [norm_nonneg (s z)]
    have hs_inj:InjOn s W:=fun z₁ hz₁ z₂ hz₂ he =>
      hf_inj hz₁ hz₂ (hinj_α (hf_map hz₁) (hf_map hz₂)
        (show g z₁ = g z₂ by rw [← hsq z₁ hz₁,← hsq z₂ hz₂,he]))
    let β:=s w₀
    have hβ_sq:β ^ 2 = -α:=by
      have:=hsq w₀ hw₀; simp [g,φα,hfw₀] at this; exact this
    have hβ_norm_sq:‖β‖ ^ 2 = ‖α‖:=by rw [← norm_pow,hβ_sq,norm_neg]
    have hβ1:‖β‖ < 1:=mem_ball_zero_iff.mp (hs_map hw₀)
    have hβ0:β ≠ 0:=fun he => hα0 (by rw [← neg_eq_zero,← hβ_sq,he]; simp)
    have hβp:0 < ‖β‖:=norm_pos_iff.mpr hβ0
    obtain ⟨_,hmap_β,hinj_β,hder_β⟩:=mobius_props hβ1
    let φβ:ℂ → ℂ:=fun z => (z - β) / (1 - starRingEnd ℂ β * z)
    let h₁:ℂ → ℂ:=fun z => φβ (s z)
    have hh₁_d:DifferentiableOn ℂ h₁ W:=fun z hz =>
      ((hder_β (s z) (hs_map hz)).differentiableAt.differentiableWithinAt).comp z (hsd z hz) hs_map
    have hds_eq:(2:ℂ) * β * deriv s w₀ = (1 - (‖α‖:ℂ) ^ 2) * deriv f w₀:=by
      have h1:HasDerivAt (fun z => s z ^ 2) ((2:ℂ) * β * deriv s w₀) w₀:=by
        have hd:=HasDerivAt.pow (hsd.differentiableAt (hWo.mem_nhds hw₀)).hasDerivAt 2
        have hde:((2:ℕ):ℂ) * s w₀ ^ (2 - 1) * deriv s w₀ = (2:ℂ) * β * deriv s w₀:=by
          simp [β]
        rwa [hde] at hd
      have h2:HasDerivAt g ((1 - (‖α‖:ℂ) ^ 2) * deriv f w₀) w₀:=by
        have hda:=hder_α (f w₀) (hf_map hw₀)
        have hde:(1 - (‖α‖:ℂ) ^ 2) / (1 - (starRingEnd ℂ) α * f w₀) ^ 2 =
            1 - (‖α‖:ℂ) ^ 2:=by simp [hfw₀]
        rw [hde] at hda
        exact HasDerivAt.comp (h₂:=φα) (h:=f) w₀ hda
          (hf_diff.differentiableAt (hWo.mem_nhds hw₀)).hasDerivAt
      have h3:HasDerivAt (fun z => s z ^ 2) ((1 - (‖α‖:ℂ) ^ 2) * deriv f w₀) w₀ :=
        h2.congr_of_eventuallyEq (Filter.eventually_of_mem (hWo.mem_nhds hw₀) fun z hz => hsq z hz)
      exact h1.unique h3
    have hdh₁:deriv h₁ w₀ =
        ((1 - (‖β‖:ℂ) ^ 2) / (1 - (‖β‖:ℂ) ^ 2) ^ 2) * deriv s w₀:=by
      have hdb:=hder_β β (hs_map hw₀)
      have hcb:starRingEnd ℂ β * β = (‖β‖:ℂ) ^ 2:=by
        rw [mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq]; push_cast; rfl
      rw [hcb] at hdb
      exact (hdb.comp w₀ (hsd.differentiableAt (hWo.mem_nhds hw₀)).hasDerivAt).deriv
    have hdh₁_norm:‖deriv h₁ w₀‖ = ((1 + ‖β‖ ^ 2) / (2 * ‖β‖)) * ‖deriv f w₀‖:=by
      have h1b:(1:ℝ) - ‖β‖ ^ 2 > 0:=by nlinarith
      have h1bc:(1:ℂ) - (‖β‖:ℂ) ^ 2 ≠ 0:=by exact_mod_cast h1b.ne'
      have hds_n:2 * ‖β‖ * ‖deriv s w₀‖ = (1 - ‖α‖ ^ 2) * ‖deriv f w₀‖:=by
        have:=congrArg norm hds_eq
        have h1a:0 ≤ 1 - ‖α‖ ^ 2:=by nlinarith [norm_nonneg α]
        have h1ac:(1:ℂ) - (‖α‖:ℂ) ^ 2 = ((1 - ‖α‖ ^ 2:ℝ):ℂ):=by push_cast; ring
        rw [norm_mul,norm_mul,Complex.norm_ofNat,norm_mul,h1ac,Complex.norm_real,
          Real.norm_eq_abs,abs_of_nonneg h1a] at this
        exact this
      have hsimp:(1 - (‖β‖:ℂ) ^ 2) / (1 - (‖β‖:ℂ) ^ 2) ^ 2 =
          ((1 - ‖β‖ ^ 2:ℝ)⁻¹:ℝ):=by
        have hsq2:(1 - (‖β‖:ℂ) ^ 2) ^ 2 = (1 - (‖β‖:ℂ) ^ 2) * (1 - (‖β‖:ℂ) ^ 2):=sq _
        rw [hsq2,div_mul_cancel_left₀ h1bc,Complex.ofReal_inv]
        congr 1; push_cast; rfl
      rw [← hβ_norm_sq] at hds_n
      rw [hdh₁,hsimp,norm_mul,Complex.norm_real,Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr h1b)]
      have hds_val:‖deriv s w₀‖ =
          (1 - ‖β‖ ^ 2) * (1 + ‖β‖ ^ 2) / (2 * ‖β‖) * ‖deriv f w₀‖:=by
        have h2b:2 * ‖β‖ ≠ 0:=by positivity
        refine mul_left_cancel₀ h2b ?_
        calc 2 * ‖β‖ * ‖deriv s w₀‖ = (1 - (‖β‖ ^ 2) ^ 2) * ‖deriv f w₀‖:=hds_n
          _ = 2 * ‖β‖ * ((1 - ‖β‖ ^ 2) * (1 + ‖β‖ ^ 2) / (2 * ‖β‖) * ‖deriv f w₀‖):=by
              field_simp [h2b]; ring
      rw [hds_val]; field_simp [h1b.ne',hβp.ne']
    have hdh₁_pos:0 < ‖deriv h₁ w₀‖:=by
      rw [hdh₁_norm]
      have hdf_pos:0 < ‖deriv f w₀‖ :=
        lt_of_lt_of_le (hdf_re.symm ▸ hM_pos) (Complex.re_le_norm _)
      positivity
    let c:ℂ:=starRingEnd ℂ (deriv h₁ w₀) / (‖deriv h₁ w₀‖:ℂ)
    have hcn:‖c‖ = 1:=by
      simp [c,div_self hdh₁_pos.ne']
    have hcne:c ≠ 0:=fun he => by rw [he,norm_zero] at hcn; norm_num at hcn
    let h₂:ℂ → ℂ:=fun z => c * h₁ z
    have hdh₂:deriv h₂ w₀ = (‖deriv h₁ w₀‖:ℂ):=by
      have hd:=((hh₁_d.differentiableAt (hWo.mem_nhds hw₀)).hasDerivAt.const_mul c).deriv
      change deriv h₂ w₀ = c * deriv h₁ w₀ at hd
      rw [hd]
      dsimp only [c]
      rw [div_mul_eq_mul_div,mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq]
      push_cast
      rw [sq,mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr hdh₁_pos.ne')]
    have hh₂_fam:h₂ ∈ Fam :=
      ⟨hh₁_d.const_mul c,
        fun z₁ hz₁ z₂ hz₂ he => hs_inj hz₁ hz₂ (hinj_β (hs_map hz₁) (hs_map hz₂)
          (mul_left_cancel₀ hcne he)),
        fun z hz => by
          rw [mem_ball_zero_iff]; dsimp [h₂]; rw [norm_mul,hcn,one_mul]
          exact mem_ball_zero_iff.mp (hmap_β (s z) (hs_map hz)),
        by simp [h₂,h₁,φβ,β],
        by rw [hdh₂,Complex.ofReal_re]; exact hdh₁_pos⟩
    have hle_M:(deriv h₂ w₀).re ≤ M:=le_csSup hS_bdd ⟨h₂,hh₂_fam,rfl⟩
    rw [hdh₂,Complex.ofReal_re,hdh₁_norm] at hle_M
    have hgt1:1 < (1 + ‖β‖ ^ 2) / (2 * ‖β‖):=by
      rw [one_lt_div (by positivity)]
      have:0 < (1 - ‖β‖) ^ 2:=sq_pos_of_pos (sub_pos.mpr hβ1)
      nlinarith
    have hdf_ge:M ≤ ‖deriv f w₀‖:=hdf_re ▸ Complex.re_le_norm (deriv f w₀)
    have hgt_M:M < ((1 + ‖β‖ ^ 2) / (2 * ‖β‖)) * ‖deriv f w₀‖:=by
      calc M = 1 * M:=(one_mul M).symm
        _ < ((1 + ‖β‖ ^ 2) / (2 * ‖β‖)) * M:=mul_lt_mul_of_pos_right hgt1 hM_pos
        _ ≤ ((1 + ‖β‖ ^ 2) / (2 * ‖β‖)) * ‖deriv f w₀‖ :=
            mul_le_mul_of_nonneg_left hdf_ge (by positivity)
    linarith
  let ψ:ℂ → ℂ:=fun z => if hz:z ∈ Metric.ball (0:ℂ) 1 then (hf_surj hz).choose else w₀
  have hψ_mem:∀ z ∈ Metric.ball (0:ℂ) 1,ψ z ∈ W:=fun z hz => by
    simp only [ψ,dite_eq_left hz]; exact (hf_surj hz).choose_spec.1
  have hfψ:∀ z ∈ Metric.ball (0:ℂ) 1,f (ψ z) = z:=fun z hz => by
    simp only [ψ,dite_eq_left hz]; exact (hf_surj hz).choose_spec.2
  have hψf:∀ w ∈ W,ψ (f w) = w:=fun w hw =>
    hf_inj (hψ_mem (f w) (hf_map hw)) hw (hfψ (f w) (hf_map hw))
  have hψ0:ψ 0 = w₀:=by rw [← hfw₀]; exact hψf w₀ hw₀
  have hψ_cont:∀ z ∈ Metric.ball (0:ℂ) 1,ContinuousAt ψ z:=fun z hz => by
    rw [Metric.continuousAt_iff]
    intro ε hε
    obtain ⟨δ,hδ,Hδ⟩:=Metric.isOpen_iff.mp hWo (ψ z) (hψ_mem z hz)
    let r:=min ε δ
    have hr:0 < r:=lt_min hε hδ
    have hint:=holo_open_map hWo hWconn hf_diff hf_nc (hψ_mem z hz) hr
      ((Metric.ball_subset_ball (min_le_right ε δ)).trans Hδ)
    rw [hfψ z hz,mem_interior_iff_mem_nhds,Metric.mem_nhds_iff] at hint
    obtain ⟨η,hη,Hη⟩:=hint
    obtain ⟨η',hη',Hη'⟩:=Metric.isOpen_iff.mp Metric.isOpen_ball z hz
    refine ⟨min η η',lt_min hη hη',fun z' hz' => ?_⟩
    have hz'1:z' ∈ Metric.ball (0:ℂ) 1:=Hη' (lt_of_lt_of_le hz' (min_le_right _ _))
    obtain ⟨w,hw,hfw⟩:=Hη (lt_of_lt_of_le hz' (min_le_left _ _))
    have hweq:ψ z' = w:=by
      rw [← hfw]; exact hψf w (Hδ (Metric.ball_subset_ball (min_le_right ε δ) hw))
    rw [hweq]
    exact lt_of_lt_of_le (mem_ball.mp hw) (min_le_left ε δ)
  have hψ_der:∀ z ∈ Metric.ball (0:ℂ) 1,HasDerivAt ψ (deriv f (ψ z))⁻¹ z:=fun z hz => by
    have hdf_ne:deriv f (ψ z) ≠ 0:=deriv_ne_zero_of_injOn hWo hf_diff hf_inj (hψ_mem z hz)
    rw [hasDerivAt_iff_tendsto_slope]
    have hslope_f:Tendsto (slope f (ψ z)) (𝓝[≠] (ψ z)) (𝓝 (deriv f (ψ z))) :=
      hasDerivAt_iff_tendsto_slope.mp
        (hf_diff.differentiableAt (hWo.mem_nhds (hψ_mem z hz))).hasDerivAt
    have hψ_nhds:Tendsto ψ (𝓝[≠] z) (𝓝[≠] (ψ z)):=by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨(hψ_cont z hz).continuousWithinAt,?_⟩
      filter_upwards [nhdsWithin_le_nhds (Metric.isOpen_ball.mem_nhds hz),
        self_mem_nhdsWithin] with z' hz'1 hz'ne
      intro heq
      have heq':ψ z' = ψ z:=heq
      exact hz'ne (show z' = z by rw [← hfψ z' hz'1,← hfψ z hz,heq'])
    have hcomp:=(hslope_f.comp hψ_nhds).inv₀ hdf_ne
    refine hcomp.congr' ?_
    filter_upwards [nhdsWithin_le_nhds (Metric.isOpen_ball.mem_nhds hz)] with z' hz'
    simp only [Function.comp_apply,slope_def_field,hfψ z' hz',hfψ z hz,inv_div]
  have hψ_dne:∀ z ∈ Metric.ball (0:ℂ) 1,deriv ψ z ≠ 0:=fun z hz => by
    rw [(hψ_der z hz).deriv]
    exact inv_ne_zero (deriv_ne_zero_of_injOn hWo hf_diff hf_inj (hψ_mem z hz))
  exact ⟨ψ,f,fun z hz => (hψ_der z hz).differentiableAt.differentiableWithinAt,
    hf_diff,hψ_mem,hf_map,hfψ,hψf,hψ0,hψ_dne⟩
end
end Tang.RM
end
section
open Set MeasureTheory MeasureTheory.Measure Polynomial ENNReal Metric Filter Topology Erdos1044
open scoped Real
section
namespace Tang
noncomputable def region (p:ℂ[X]) (a:ℂ) :=
  connectedComponentIn {z | ‖p.eval z‖ < 1} a
structure Chart (p:ℂ[X]) (U:Set ℂ) (F G:ℂ → ℂ):Prop where
  compactCl:IsCompact (closure U)
  openSet:IsOpen U
  small:∀ z ∈ U,‖p.eval z‖ < 1
  relClosed:∀ z ∈ closure U,‖p.eval z‖ < 1 → z ∈ U
  fd:DifferentiableOn ℂ F (ball 0 1)
  gd:DifferentiableOn ℂ G U
  fmap:MapsTo F (ball 0 1) U
  gmap:MapsTo G U (ball 0 1)
  gf:LeftInvOn G F (ball 0 1)
  fg:RightInvOn G F U
  regular:∀ z ∈ ball (0:ℂ) 1,deriv F z ≠ 0
lemma chartExists {p:ℂ[X]} (hp:0 < p.natDegree) {a:ℂ} (ha:‖p.eval a‖ < 1)
    (z:ℂ) (hz:z ∈ region p a) :
    ∃ F G,Chart p (region p a) F G ∧ F 0 = z:=by
  let U:=region p a
  have co:IsConnected U:=isConnected_connectedComponentIn_iff.mpr ha
  have bd:Bornology.IsBounded U:=centralBounded hp a
  have op:IsOpen U:=(isOpen_lt p.continuous.norm continuous_const).connectedComponentIn
  obtain ⟨F,G,fd,gd,l,r,w,u,h,v⟩ :=
    RM.riemann_mapping_bounded op bd co (centralConn hp ha) hz
  have sub:U ⊆ {z | ‖p.eval z‖ < 1}:=connectedComponentIn_subset _ _
  have part:IsPreconnected (closure U ∩ {z | ‖p.eval z‖ < 1}) :=
    co.isPreconnected.subset_closure (fun x hx => ⟨subset_closure hx,sub hx⟩)
      inter_subset_left
  have rel:=part.subset_connectedComponentIn
    (show a ∈ closure U ∩ {z | ‖p.eval z‖ < 1} from ⟨subset_closure (mem_connectedComponentIn ha),ha⟩)
    inter_subset_right
  exact ⟨F,G,⟨bd.isCompact_closure,op,fun _ hx => sub hx,fun _ hx e => rel ⟨hx,e⟩,
    fd,gd,l,r,w,u,v⟩,h⟩
namespace Chart
variable {p:ℂ[X]} {U:Set ℂ} {F G:ℂ → ℂ}
lemma modulus (C:Chart p U F G) {x:ℂ} (hx:x ∈ sphere (0:ℂ) 1) :
    Tendsto (fun w => ‖p.eval (F w)‖) (𝓝[ball (0:ℂ) 1] x) (𝓝 1):=by
  apply tendsto_order.2
  constructor
  · intro r hr
    let K:=closure U ∩ {y | ‖p.eval y‖ ≤ r}
    have kc:IsCompact K:=C.compactCl.inter_right
      (isClosed_le p.continuous.norm continuous_const)
    have ks:K ⊆ U:=fun y hy => C.relClosed y hy.1 (lt_of_le_of_lt hy.2 hr)
    have kg:IsCompact (G '' K):=kc.image_of_continuousOn (C.gd.continuousOn.mono ks)
    have out:x ∈ (G '' K)ᶜ:=by
      rintro ⟨y,hy,rfl⟩
      exact (lt_irrefl (1:ℝ)) ((mem_sphere_zero_iff_norm.mp hx).symm.trans_lt
        (mem_ball_zero_iff.mp (C.gmap (ks hy))))
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (kg.isClosed.isOpen_compl.mem_nhds out)] with w hw he
    exact lt_of_not_ge fun e => he ⟨F w,⟨subset_closure (C.fmap hw),e⟩,C.gf hw⟩
  · intro r hr
    filter_upwards [self_mem_nhdsWithin] with w hw
    exact (C.small _ (C.fmap hw)).trans hr
lemma fdiff (C:Chart p U F G):AnalyticOnNhd ℂ F (ball 0 1) :=
  C.fd.analyticOnNhd isOpen_ball
lemma ginj (C:Chart p U F G):InjOn G U:=C.fg.injOn
lemma finj (C:Chart p U F G):InjOn F (ball 0 1):=C.gf.injOn
end Chart
end Tang
end
section
namespace Tang
lemma boundaryCap {T:ℂ → ℂ} (d:DifferentiableOn ℂ T (ball 0 1))
    (b:∀ x ∈ sphere (0:ℂ) 1,Tendsto (fun w => ‖T w‖) (𝓝[ball 0 1] x) (𝓝 1)) :
    ∀ w ∈ ball (0:ℂ) 1,‖T w‖ ≤ 1:=by
  intro w hw
  by_contra! lt
  obtain ⟨r,hr,rw⟩:=exists_between lt
  let D:=ball (0:ℂ) 1
  let B:=D ∩ {z | r < ‖T z‖}
  have op:IsOpen B:=d.continuousOn.norm.isOpen_inter_preimage isOpen_ball isOpen_Ioi
  have cl:closure B ⊆ D:=by
    intro z hz
    have c:=closure_mono (show B ⊆ D from inter_subset_left) hz
    rw [show D = ball 0 1 from rfl,closure_ball _ one_ne_zero,mem_closedBall_zero_iff] at c
    rcases c.lt_or_eq with h|h
    · exact mem_ball_zero_iff.mpr h
    obtain ⟨x,y,t⟩:=mem_closure_iff_nhds.mp hz _
      (eventually_nhdsWithin_iff.mp ((b z (mem_sphere_zero_iff_norm.mpr h)).eventually
        (gt_mem_nhds hr)))
    exact False.elim (not_lt.mpr (le_of_lt (show r < ‖T x‖ from t.2)) (y t.1))
  have F:∀ z ∈ frontier B,‖T z‖ ≤ r:=by
    intro z hz
    rw [op.frontier_eq] at hz
    exact le_of_not_gt fun h => hz.2 ⟨cl hz.1,h⟩
  have L:DiffContOnCl ℂ T B :=
    ⟨d.mono inter_subset_left,d.continuousOn.mono cl⟩
  exact rw.not_ge (Complex.norm_le_of_forall_mem_frontier_norm_le
    (isBounded_ball.subset inter_subset_left) L F (subset_closure ⟨hw,rw⟩))
lemma flat {T:ℂ → ℂ} (d:DifferentiableOn ℂ T (ball 0 1))
    (ne:∀ w ∈ ball (0:ℂ) 1,T w ≠ 0)
    (b:∀ x ∈ sphere (0:ℂ) 1,Tendsto (fun w => ‖T w‖) (𝓝[ball 0 1] x) (𝓝 1)) :
    ‖T 0‖ = 1 ∧ ∀ w ∈ ball (0:ℂ) 1,T w = T 0:=by
  have zero:(0:ℂ) ∈ ball (0:ℂ) 1:=mem_ball_self one_pos
  have upper:=boundaryCap d b
  have inv:‖(T 0)⁻¹‖ ≤ 1:=by
    refine boundaryCap (T:=fun z => (T z)⁻¹) (d.inv ne) ?_ 0 zero
    intro x hx
    simpa only [norm_inv,inv_one] using (b x hx).inv₀ (one_ne_zero:(1:ℝ) ≠ 0)
  have eq:‖T 0‖ = 1:=le_antisymm (upper 0 zero)
    ((inv_le_one₀ (norm_pos_iff.mpr (ne 0 zero))).mp (by rwa [norm_inv] at inv))
  refine ⟨eq,fun w hw => ?_⟩
  have e:IsMaxOn (norm ∘ T) (ball (0:ℂ) 1) 0 :=
    fun z hz => (upper z hz).trans_eq eq.symm
  exact Complex.eqOn_of_isPreconnected_of_isMaxOn_norm
    (convex_ball (0:ℂ) 1).isPreconnected isOpen_ball d zero e hw
end Tang
end
section
namespace Tang
open scoped Classical ComplexConjugate
noncomputable def atom (a w:ℂ):=(w-a)/(1-conj a*w)
lemma atom_den {a w:ℂ} (ha:‖a‖ < 1) (hw:‖w‖ ≤ 1):1-conj a*w ≠ 0:=by
  intro e
  have h:‖conj a*w‖ < 1:=by
    rw [norm_mul,RingHomIsometric.norm_map]
    exact (mul_le_mul_of_nonneg_left hw (norm_nonneg a)).trans_lt (by simpa using ha)
  rw [← sub_eq_zero.mp e,norm_one] at h
  exact lt_irrefl _ h
lemma atom_identity (a w:ℂ) :
    ‖1-conj a*w‖^2 - ‖w-a‖^2 = (1-‖a‖^2)*(1-‖w‖^2):=by
  simp only [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,Complex.one_re,
    Complex.one_im,Complex.mul_re,Complex.mul_im,Complex.conj_re,Complex.conj_im]
  ring
lemma atom_unit {a w:ℂ} (ha:‖a‖ < 1) (hw:‖w‖ = 1):‖atom a w‖ = 1:=by
  rw [atom,norm_div,div_eq_one_iff_eq (norm_ne_zero_iff.mpr (atom_den ha hw.le))]
  have h:=atom_identity a w
  rw [hw] at h
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)]
  linarith
lemma atom_outer {a w:ℂ} (ha:‖a‖ < 1) (hw:1 ≤ ‖w‖)
    (he:1-conj a*w ≠ 0):1 ≤ ‖atom a w‖:=by
  rw [atom,norm_div,le_div_iff₀ (norm_pos_iff.mpr he),one_mul]
  have h:=atom_identity a w
  have e:0 ≤ 1-‖a‖^2:=by nlinarith [norm_nonneg a]
  have f:1-‖w‖^2 ≤ 0:=by nlinarith
  nlinarith [norm_nonneg (w-a),norm_nonneg (1-conj a*w),mul_nonpos_of_nonneg_of_nonpos e f]
noncomputable def piece (U:Set ℂ) (G:ℂ → ℂ) (a w:ℂ) :=
  if a ∈ U then atom (G a) w else 1
noncomputable def rem (U:Set ℂ) (F G:ℂ → ℂ) (a w:ℂ) :=
  if a ∈ U then dslope F (G a) w * (1-conj (G a)*w) else F w-a
namespace Chart
variable {p:ℂ[X]} {U:Set ℂ} {F G:ℂ → ℂ}
lemma split (C:Chart p U F G) (a:ℂ) {w:ℂ} (hw:w ∈ ball (0:ℂ) 1) :
    F w-a = rem U F G a w * piece U G a w:=by
  by_cases h:a ∈ U
  · have D:=atom_den (mem_ball_zero_iff.mp (C.gmap h)) (mem_ball_zero_iff.mp hw).le
    have e:=sub_smul_dslope F (G a) w
    rw [smul_eq_mul,C.fg h] at e
    rw [rem,piece,ite_eq_left h,ite_eq_left h,atom,mul_assoc,mul_div_cancel₀ _ D,
      mul_comm,e]
  simp [rem,piece,h]
lemma remDiff (C:Chart p U F G) (a:ℂ) :
    DifferentiableOn ℂ (rem U F G a) (ball 0 1):=by
  unfold rem
  by_cases h:a ∈ U
  · simp only [ite_eq_left h]
    have dp:=(Complex.differentiableOn_dslope (isOpen_ball.mem_nhds (C.gmap h))).mpr C.fd
    exact dp.mul ((differentiableOn_const 1).sub
      ((differentiableOn_const (conj (G a))).mul differentiableOn_id))
  simp only [ite_eq_right h]
  exact C.fd.sub_const a
lemma remNonzero (C:Chart p U F G) (a:ℂ) {w:ℂ} (hw:w ∈ ball (0:ℂ) 1) :
    rem U F G a w ≠ 0:=by
  by_cases h:a ∈ U
  · have H:=C.gmap h
    rw [rem,ite_eq_left h]
    refine mul_ne_zero ?_ (atom_den (mem_ball_zero_iff.mp H) (mem_ball_zero_iff.mp hw).le)
    rcases eq_or_ne w (G a) with e|e
    · rw [e,dslope_same]
      exact C.regular _ H
    rw [dslope_of_ne _ e,slope_def_field]
    exact div_ne_zero (sub_ne_zero.mpr (fun t => e (C.finj hw H t))) (sub_ne_zero.mpr e)
  rw [rem,ite_eq_right h]
  exact sub_ne_zero.mpr fun e => h (e ▸ C.fmap hw)
end Chart
end Tang
end
section
namespace Tang
open scoped Classical ComplexConjugate
variable {n:ℕ} {p:ℂ[X]} {U:Set ℂ} {F G:ℂ → ℂ}
noncomputable def core (U:Set ℂ) (G:ℂ → ℂ) (a:Fin n → ℂ) (w:ℂ) :=
  ∏ i,piece U G (a i) w
noncomputable def outer (U:Set ℂ) (F G:ℂ → ℂ) (a:Fin n → ℂ) (w:ℂ) :=
  ∏ i,rem U F G (a i) w
namespace Chart
lemma coreAnalytic (C:Chart p U F G) (a:Fin n → ℂ) :
    AnalyticOnNhd ℂ (core U G a) (closedBall 0 1):=by
  intro w hw
  unfold core
  apply Finset.analyticAt_fun_prod
  intro i _
  change AnalyticAt ℂ (fun z => piece U G (a i) z) w
  by_cases h:a i ∈ U
  · simp only [piece,ite_eq_left h,atom]
    refine AnalyticAt.div ?_ ?_ (atom_den (mem_ball_zero_iff.mp (C.gmap h))
      (mem_closedBall_zero_iff.mp hw))
    · exact analyticAt_id.sub analyticAt_const
    · exact analyticAt_const.sub (analyticAt_const.mul analyticAt_id)
  simp only [piece,ite_eq_right h]
  exact analyticAt_const
lemma coreSphere (C:Chart p U F G) (a:Fin n → ℂ) {w:ℂ}
    (hw:w ∈ sphere (0:ℂ) 1):‖core U G a w‖ = 1:=by
  rw [core,norm_prod]
  apply Finset.prod_eq_one
  intro i _
  by_cases h:a i ∈ U
  · rw [piece,ite_eq_left h]
    exact atom_unit (mem_ball_zero_iff.mp (C.gmap h)) (mem_sphere_zero_iff_norm.mp hw)
  simp [piece,h]
lemma coreOutside (C:Chart p U F G) (a:Fin n → ℂ) {x:ℂ}
    (hx:x ∈ sphere (0:ℂ) 1) :
    ∀ᶠ w in 𝓝 x,‖core U G a w‖ < 1 → w ∈ ball (0:ℂ) 1:=by
  have h:∀ i:Fin n,∀ᶠ w in 𝓝 x,1 ≤ ‖w‖ → 1 ≤ ‖piece U G (a i) w‖:=by
    intro i
    by_cases g:a i ∈ U
    · have pos:=mem_ball_zero_iff.mp (C.gmap g)
      have d:=atom_den pos (mem_sphere_zero_iff_norm.mp hx).le
      have ct:Continuous (fun z => 1-conj (G (a i))*z):=by fun_prop
      filter_upwards [(ct.continuousAt (x:=x)).eventually_ne d] with w hw h1
      rw [piece,ite_eq_left g]
      exact atom_outer pos h1 hw
    exact Eventually.of_forall fun _ _ => by simp [piece,g]
  filter_upwards [eventually_all.mpr h] with w hw t
  by_contra bad
  have nonneg:1 ≤ ‖w‖:=not_lt.mp (fun e => bad (mem_ball_zero_iff.mpr e))
  rw [core,norm_prod] at t
  exact t.not_ge (Finset.one_le_prod₀ (fun i _ => hw i nonneg))
lemma product (C:Chart p U F G) (a:Fin n → ℂ)
    (hp:p = ∏ i,(X-Polynomial.C (a i))) (w:ℂ) (hw:w ∈ ball (0:ℂ) 1) :
    p.eval (F w) = outer U F G a w * core U G a w:=by
  rw [hp,eval_prod,outer,core,← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  rw [eval_sub,eval_X,eval_C]
  exact C.split (a i) hw
lemma constantOuter (C:Chart p U F G) (a:Fin n → ℂ)
    (hp:p = ∏ i,(X-Polynomial.C (a i))) :
    ‖outer U F G a 0‖ = 1 ∧ ∀ w ∈ ball (0:ℂ) 1,outer U F G a w = outer U F G a 0:=by
  apply flat
  · exact DifferentiableOn.fun_finsetProd (f:=fun i => rem U F G (a i))
      (fun i _ => C.remDiff (a i))
  · exact fun w hw => Finset.prod_ne_zero_iff.mpr (fun i _ => C.remNonzero (a i) hw)
  intro x hx
  have A:Tendsto (fun w => ‖core U G a w‖) (𝓝[ball (0:ℂ) 1] x) (𝓝 1):=by
    simpa only [C.coreSphere a hx] using
      ((C.coreAnalytic a x (sphere_subset_closedBall hx)).continuousAt.norm.continuousWithinAt
        (s:=ball 0 1)).tendsto
  have B:=(C.modulus hx).div A (one_ne_zero:(1:ℝ) ≠ 0)
  rw [div_one] at B
  refine B.congr' ?_
  filter_upwards [self_mem_nhdsWithin,A.eventually_ne (one_ne_zero:(1:ℝ) ≠ 0)] with w hw hne
  exact show ‖p.eval (F w)‖ / ‖core U G a w‖ = ‖outer U F G a w‖ by
    rw [C.product a hp w hw,norm_mul,mul_div_cancel_right₀ _ hne]
lemma outerNorm (C:Chart p U F G) (a:Fin n → ℂ)
    (hp:p = ∏ i,(X-Polynomial.C (a i))) (w:ℂ) (hw:w ∈ ball (0:ℂ) 1) :
    (∏ i,‖rem U F G (a i) w‖) = 1:=by
  obtain ⟨h,k⟩:=C.constantOuter a hp
  rw [← norm_prod]
  exact (congrArg norm (k w hw)).trans h
end Chart
end Tang
end
section
namespace Tang
variable {n:ℕ} {p:ℂ[X]} {U:Set ℂ} {F G:ℂ → ℂ}
structure Bridge (p:ℂ[X]) (F B:ℂ → ℂ):Prop where
  analytic:AnalyticOnNhd ℂ B (closedBall 0 1)
  eq:∀ w ∈ ball (0:ℂ) 1,p.eval (F w) = B w
  unit:∀ w ∈ sphere (0:ℂ) 1,‖B w‖ = 1
  outer:∀ x ∈ sphere (0:ℂ) 1,∀ᶠ w in 𝓝 x,‖B w‖ < 1 → w ∈ ball (0:ℂ) 1
lemma Chart.bridge (C:Chart p U F G) (a:Fin n → ℂ)
    (hp:p = ∏ i,(X-Polynomial.C (a i))):∃ B,Bridge p F B:=by
  obtain ⟨K,E⟩:=C.constantOuter a hp
  refine ⟨fun w => outer U F G a 0 * core U G a w,
    ⟨analyticOnNhd_const.mul (C.coreAnalytic a),?_,?_,?_⟩⟩
  · intro w hw
    rw [C.product a hp w hw,E w hw]
  · intro w hw
    rw [norm_mul,K,C.coreSphere a hw,one_mul]
  · intro x hx
    simpa only [norm_mul,K,one_mul] using C.coreOutside a hx
lemma chartExtension {B:ℂ → ℂ} (C:Chart p U F G) (h:0 < p.natDegree)
    (B0:Bridge p F B) :
    ∃ E:ℂ → ℂ,ContinuousOn E (closedBall 0 1) ∧ EqOn E F (ball 0 1) ∧
      (∀ w ∈ closedBall (0:ℂ) 1,p.eval (E w) = B w) ∧
      E '' sphere 0 1 = frontier U:=by
  let D:=ball (0:ℂ) 1
  let K:=closedBall (0:ℂ) 1
  have ck:closure D = K:=closure_ball _ one_ne_zero
  let E:=extendFrom D F
  have ex:EqOn E F D:=fun _ hx => extendFrom_extends C.fd.continuousOn _ hx
  have cont:ContinuousOn E K:=by
    apply continuousOn_extendFrom ck.ge
    intro x hx
    let L:=𝓝[D] x
    have:L.NeBot:=mem_closure_iff_nhdsWithin_neBot.mp (ck.ge hx)
    have inU:∀ᶠ z in L,F z ∈ closure U :=
      by filter_upwards [show ∀ᶠ z in L,z ∈ D from self_mem_nhdsWithin] with z hz
         exact subset_closure (C.fmap hz)
    obtain ⟨a,_,ca⟩:=C.compactCl.exists_mapClusterPt (u:=F) (f:=L)
      (le_principal_iff.mpr inU)
    refine ⟨a,C.compactCl.tendsto_nhds_of_unique_mapClusterPt inU ?_⟩
    intro b _ cb
    by_contra e
    have fin:(p.eval ⁻¹' {B x}).Finite :=
      (tendstoCofinite_iff_finite_preimage_singleton _).1
        (p.tendstoCofinite_of_natDegree_ne_zero h.ne') (B x)
    obtain ⟨r,⟨hr,rb⟩,miss⟩ :=
      (Ioo_infinite (dist_pos.mpr e)).exists_notMem_finite (fin.image (fun z => dist z a))
    have safe:B x ∈ (p.eval '' sphere a r)ᶜ:=by
      rintro ⟨y,hy,ey⟩
      exact miss ⟨y,ey,hy⟩
    obtain ⟨δ,hδ,ok⟩:=Metric.mem_nhds_iff.mp
      ((B0.analytic x hx).continuousAt.preimage_mem_nhds
        ((p.isClosedMap_eval _ isClosed_sphere).isOpen_compl.mem_nhds safe))
    let S:=D ∩ ball x δ
    have con:IsPreconnected S:=((convex_ball _ _).inter (convex_ball _ _)).isPreconnected
    have near:∀ᶠ w in L,w ∈ S :=
      inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x hδ))
    obtain ⟨u,hu,us⟩:=((ca.frequently (ball_mem_nhds a hr)).and_eventually near).exists
    have upper:∀ᶠ z in 𝓝 b,r < dist z a :=
      (continuousAt_id.dist continuousAt_const).eventually (lt_mem_nhds rb)
    obtain ⟨v,hv,vs⟩:=((cb.frequently upper).and_eventually near).exists
    obtain ⟨w,ws,ww⟩:=con.intermediate_value us vs
      (f:=fun z => dist (F z) a)
      ((continuous_id.dist continuous_const).comp_continuousOn
        (C.fd.continuousOn.mono inter_subset_left))
      (show r ∈ Icc (dist (F u) a) (dist (F v) a) from ⟨(mem_ball.mp hu).le,hv.le⟩)
    exact ok ws.2 ⟨F w,ww,B0.eq w ws.1⟩
  have equal:EqOn (p.eval ∘ E) B K :=
    Set.EqOn.of_subset_closure (s:=D)
      (fun z hz => by rw [Function.comp_apply,ex hz,B0.eq z hz])
      (p.continuous.comp_continuousOn cont) B0.analytic.continuousOn ball_subset_closedBall ck.ge
  have src:E '' D = U:=by
    rw [ex.image_eq]
    exact Set.Subset.antisymm C.fmap.image_subset (fun y hy => ⟨G y,C.gmap hy,C.fg hy⟩)
  have onto:E '' K = closure U:=by
    refine le_antisymm ?_ (closure_minimal (src.ge.trans (image_mono ball_subset_closedBall))
      ((isCompact_closedBall _ _).image_of_continuousOn cont).isClosed)
    rw [← src]
    rintro _ ⟨x,hx,rfl⟩
    exact ((cont _ hx).mono ball_subset_closedBall).mem_closure_image (ck.ge hx)
  refine ⟨E,cont,ex,fun w hw => equal hw,?_⟩
  rw [C.openSet.frontier_eq]
  apply Subset.antisymm
  · rintro _ ⟨w,hw,rfl⟩
    have mm:=sphere_subset_closedBall hw
    refine ⟨onto.le ⟨w,mm,rfl⟩,fun hy => ?_⟩
    have l:=C.small _ hy
    rw [show p.eval (E w) = B w from equal mm,B0.unit w hw] at l
    exact lt_irrefl _ l
  rintro y ⟨hy,ne⟩
  obtain ⟨w,hw,rfl⟩:=onto.ge hy
  refine ⟨w,?_,rfl⟩
  exact mem_sphere_zero_iff_norm.mpr (le_antisymm (mem_closedBall_zero_iff.mp hw)
    (le_of_not_gt fun lt => ne (src.le ⟨w,mem_ball_zero_iff.mpr lt,rfl⟩)))
end Tang
end
section
namespace Tang
variable {p:ℂ[X]} {U:Set ℂ} {F G B:ℂ → ℂ}
lemma Bridge.openAt (H:Bridge p F B) (C:Chart p U F G) {x:ℂ}
    (hx:x ∈ sphere (0:ℂ) 1) :
    𝓝 (B x) ≤ Filter.map B (𝓝 x):=by
  apply (H.analytic x (sphere_subset_closedBall hx)).eventually_constant_or_nhds_le_map_nhds.resolve_left
  intro e
  have sub:x ∈ closure (ball (0:ℂ) 1):=by
    rw [closure_ball _ one_ne_zero]
    exact sphere_subset_closedBall hx
  obtain ⟨u,hu,ep⟩:=((mem_closure_iff_frequently.mp sub).and_eventually e).exists
  have sm:=C.small _ (C.fmap hu)
  rw [H.eq u hu,ep,H.unit x hx] at sm
  exact lt_irrefl _ sm
lemma Bridge.approach (H:Bridge p F B) (C:Chart p U F G)
    {E:ℂ → ℂ} (ct:ContinuousOn E (closedBall 0 1))
    (ex:EqOn E F (ball 0 1)) {x:ℂ} (hx:x ∈ sphere (0:ℂ) 1)
    {V A:Set ℂ} (hv:V ∈ 𝓝 (E x)) (ha:A ∈ 𝓝 x) :
    B '' {z | z ∈ ball 0 1 ∧ z ∈ A ∧ F z ∈ V} ∈ 𝓝[ball (0:ℂ) 1] (B x):=by
  let W:={z | z ∈ A ∧ (‖B z‖ < 1 → z ∈ ball 0 1 ∧ F z ∈ V)}
  have w:W ∈ 𝓝 x:=by
    have e:∀ᶠ z in 𝓝[ball (0:ℂ) 1] x,E z ∈ V :=
      ((ct _ (sphere_subset_closedBall hx)).mono ball_subset_closedBall) hv
    filter_upwards [ha,H.outer x hx,eventually_nhdsWithin_iff.mp e] with z hZ ho he
    exact ⟨hZ,fun hz => ⟨ho hz,ex (ho hz) ▸ he (ho hz)⟩⟩
  have b:B '' W ∈ 𝓝 (B x):=H.openAt C hx (image_mem_map w)
  filter_upwards [mem_nhdsWithin_of_mem_nhds b,self_mem_nhdsWithin] with z hz he
  obtain ⟨u,⟨uA,imp⟩,rfl⟩:=hz
  obtain ⟨uD,e⟩:=imp (mem_ball_zero_iff.mp he)
  exact ⟨u,⟨uD,uA,e⟩,rfl⟩
lemma Bridge.regularTrace (H:Bridge p F B) (C:Chart p U F G)
    {E:ℂ → ℂ} (ct:ContinuousOn E (closedBall 0 1))
    (ex:EqOn E F (ball 0 1))
    (eq:∀ w ∈ closedBall (0:ℂ) 1,p.eval (E w) = B w)
    {x y:ℂ} (hx:x ∈ sphere (0:ℂ) 1) (hy:y ∈ sphere (0:ℂ) 1)
    (same:E x = E y) (reg:p.derivative.eval (E x) ≠ 0):x = y:=by
  by_contra bad
  obtain ⟨L,R,lo,ro,xl,yr,dj⟩:=t2_separation bad
  obtain ⟨V,inv,op,hv⟩:=_root_.mem_nhds_iff.mp
    ((p.hasStrictDerivAt (E x)).eventually_left_inverse reg)
  have ic:InjOn p.eval V:=by
    intro u h v k e
    exact (inv h).symm.trans ((congrArg _ e).trans (inv k))
  have equal:B x = B y :=
    (eq _ (sphere_subset_closedBall hx)).symm.trans
      ((congrArg p.eval same).trans (eq _ (sphere_subset_closedBall hy)))
  have ne:B x ∈ closure (ball (0:ℂ) 1):=by
    rw [closure_ball _ one_ne_zero,mem_closedBall_zero_iff,H.unit x hx]
  have:(𝓝[ball (0:ℂ) 1] (B x)).NeBot:=mem_closure_iff_nhdsWithin_neBot.mp ne
  have c:=H.approach C ct ex hx (op.mem_nhds hv) (lo.mem_nhds xl)
  have d:=H.approach C ct ex hy (op.mem_nhds (show E y ∈ V by rwa [← same])) (ro.mem_nhds yr)
  rw [← equal] at d
  obtain ⟨_,⟨u,⟨du,ul,fu⟩,eu⟩,⟨v,⟨dv,vr,fv⟩,ev⟩⟩:=Filter.nonempty_of_mem (inter_mem c d)
  have j:p.eval (F u) = p.eval (F v) :=
    (H.eq u du).trans (eu.trans (ev.symm.trans (H.eq v dv).symm))
  have uv:=C.finj du dv (ic fu fv j)
  exact Set.disjoint_left.mp dj ul (uv.symm ▸ vr)
end Tang
end
section
namespace Tang
open OMA.R_Erdos1044_erdos_1044_variants_fixed_degree_R2
lemma arcChords {T:Set ℂ} (hT:T.Finite) {f:ℝ → ℂ} {u:ℕ → ℝ} (mono:Monotone u) (k:ℕ)
    (hc:ContinuousOn f (Icc (u 0) (u k))) (hi:InjOn f (Icc (u 0) (u k) \ (f ⁻¹' T))) :
    ∑ j ∈ Finset.range k,edist (f (u (j+1))) (f (u j)) ≤ μH[1] (f '' Icc (u 0) (u k)):=by
  induction k with
  | zero => simp
  | succ k ih =>
    have le1:u 0 ≤ u k:=mono (Nat.zero_le _)
    have le2:u k ≤ u (k+1):=mono (Nat.le_succ _)
    have L:Icc (u 0) (u k) ⊆ Icc (u 0) (u (k+1)):=Icc_subset_Icc le_rfl le2
    have R:Icc (u k) (u (k+1)) ⊆ Icc (u 0) (u (k+1)):=Icc_subset_Icc le1 le_rfl
    let A:=f '' Icc (u 0) (u k)
    let B:=f '' Icc (u k) (u (k+1))
    have conn:IsPreconnected B:=isPreconnected_Icc.image f (hc.mono R)
    have measurable:MeasurableSet B :=
      (isCompact_Icc.image_of_continuousOn (hc.mono R)).measurableSet
    have overlap:A ∩ B ⊆ insert (f (u k)) T:=by
      rintro _ ⟨⟨x,hx,rfl⟩,⟨y,hy,he⟩⟩
      by_cases o:f x ∈ T
      · exact Or.inr o
      have e:=hi ⟨R hy,show f y ∉ T by rwa [he]⟩ ⟨L hx,o⟩ he
      have xk:x = u k:=le_antisymm hx.2 (e ▸ hy.1)
      exact Or.inl (congrArg f xk)
    let _:=nullSingletonClass_hausdorff ℂ (d:=1) one_pos
    have zero:μH[1] (A ∩ B) = 0:=measure_mono_null overlap
      ((hT.insert _).measure_zero _)
    have add:=measure_union_add_inter (μ:=μH[1]) A measurable
    rw [zero,add_zero] at add
    have cover:f '' Icc (u 0) (u (k+1)) = A ∪ B:=by
      rw [← Icc_union_Icc_eq_Icc le1 le2,image_union]
    rw [Finset.sum_range_succ,cover,add]
    exact add_le_add (ih (hc.mono L) (fun _ x _ y e => hi ⟨L x.1,x.2⟩ ⟨L y.1,y.2⟩ e))
      (chord_le_arc_length conn ⟨_,right_mem_Icc.mpr le2,rfl⟩ ⟨_,left_mem_Icc.mpr le2,rfl⟩)
lemma boundarySum {g:ℂ → ℂ} (gc:ContinuousOn g (closedBall 0 1))
    {T:Set ℂ} (hT:T.Finite)
    (hi:InjOn g (sphere 0 1 \ (g ⁻¹' T))) (w:ℂ) (hw:w ∈ sphere (0:ℂ) 1)
    {u:ℕ → ℝ} (mono:Monotone u) (mem:∀ i,u i ∈ Ico 0 (2 * π)) (k:ℕ) :
    ∑ j ∈ Finset.range k,edist (g (w * Circle.exp (u (j+1)))) (g (w * Circle.exp (u j))) ≤
      μH[1] (g '' sphere 0 1):=by
  let v:ℝ → ℂ:=fun t => w * Circle.exp t
  have vw:‖w‖ = 1:=mem_sphere_zero_iff_norm.mp hw
  have vv (t:ℝ):v t ∈ sphere (0:ℂ) 1:=by
    simp [v,vw]
  have vo:MapsTo v (Icc (u 0) (u k)) (closedBall (0:ℂ) 1) :=
    fun t _ => sphere_subset_closedBall (vv t)
  have vi:InjOn v (Icc (u 0) (u k)):=by
    have wne:w ≠ 0:=norm_ne_zero_iff.mp (by rw [vw]; exact one_ne_zero)
    have ran:Icc (u 0) (u k) ⊆ Ico 0 (2*π) :=
      fun t ht => ⟨(mem 0).1.trans ht.1,ht.2.trans_lt (mem k).2⟩
    intro x hx y hy e
    exact (Circle.exp_injOn_Ico (by simp:2*π - 0 ≤ 2*π)) (ran hx) (ran hy)
      (Subtype.ext (mul_left_cancel₀ wne e))
  have vc:Continuous v:=continuous_const.mul (continuous_subtypeVal.comp Circle.exp.continuous)
  have i:InjOn (g ∘ v) (Icc (u 0) (u k) \ ((g ∘ v) ⁻¹' T)):=by
    intro x hx y hy e
    exact vi hx.1 hy.1 (hi ⟨vv x,hx.2⟩ ⟨vv y,hy.2⟩ e)
  refine (arcChords hT mono k (gc.comp vc.continuousOn vo) i).trans ?_
  exact measure_mono (fun _ ⟨t,_,e⟩ => ⟨v t,vv t,e⟩)
lemma radialSum {g:ℂ → ℂ} (gc:ContinuousOn g (closedBall 0 1))
    (ga:AnalyticOnNhd ℂ g (ball 0 1)) {T:Set ℂ} (hT:T.Finite)
    (hi:InjOn g (sphere 0 1 \ (g ⁻¹' T)))
    {L:ℝ} (hL:μH[1] (g '' sphere 0 1) ≤ ENNReal.ofReal L) (nonneg:0 ≤ L)
    {z:ℂ} (hz:‖z‖ < 1) {u:ℕ → ℝ} (mono:Monotone u)
    (mem:∀ i,u i ∈ Ico 0 (2 * π)) (k:ℕ) :
    ∑ j ∈ Finset.range k,edist (g (z * Circle.exp (u (j+1)))) (g (z * Circle.exp (u j))) ≤
      ENNReal.ofReal (L * ‖z‖):=by
  let a (j:ℕ) (w:ℂ):=g (w * Circle.exp (u j))
  let d (j:ℕ) (w:ℂ):=a (j+1) w - a j w
  choose c hc ec using fun i => direction (d i z)
  let F (w:ℂ):=∑ i ∈ Finset.range k,c i * d i w
  have ca (i:ℕ):DiffContOnCl ℂ (a i) (ball 0 1):=by
    have h:DiffContOnCl ℂ g (ball 0 1) :=
      ⟨ga.differentiableOn,by rwa [closure_ball _ one_ne_zero]⟩
    exact h.comp ((differentiable_id.mul_const (Circle.exp (u i):ℂ)).diffContOnCl)
      (fun w hw => by simpa using hw)
  have cf:DiffContOnCl ℂ F (ball 0 1):=by
    refine ⟨DifferentiableOn.fun_sum (A:=fun i w => c i * d i w) fun i _ => ?_,continuousOn_finsetSum (Finset.range k) fun i _ => ?_⟩
    · exact (((ca (i+1)).sub (ca i)).const_smul (c i)).1
    · exact continuousOn_const.mul ((ca (i+1)).2.sub (ca i).2)
  have f0:F 0 = 0:=by simp [F,d,a]
  have bd (w:ℂ) (hw:w ∈ sphere (0:ℂ) 1):‖F w‖ ≤ L:=by
    calc
      ‖F w‖ ≤ ∑ i ∈ Finset.range k,‖c i * d i w‖:=norm_sum_le _ _
      _ ≤ ∑ i ∈ Finset.range k,‖d i w‖:=by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [norm_mul]
        exact mul_le_of_le_one_left (norm_nonneg _) (hc i)
      _ ≤ L:=by
        apply (ENNReal.ofReal_le_ofReal_iff nonneg).mp
        rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => norm_nonneg _)]
        simpa only [edist_dist,dist_eq_norm,a,d] using
          (boundarySum gc hT hi w hw mono mem k).trans hL
  have value:F z = ↑(∑ i ∈ Finset.range k,‖d i z‖):=by
    simp only [F,ec,Complex.ofReal_sum]
  have v:=diskSchwarz cf f0 bd hz
  rw [value,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg
    (Finset.sum_nonneg (fun _ _ => norm_nonneg _))] at v
  have res:=ENNReal.ofReal_le_ofReal v
  rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => norm_nonneg _)] at res
  simpa only [edist_dist,dist_eq_norm,d,a] using res
lemma derivativeMean {g:ℂ → ℂ} (gc:ContinuousOn g (closedBall 0 1))
    (ga:AnalyticOnNhd ℂ g (ball 0 1)) {T:Set ℂ} (hT:T.Finite)
    (hi:InjOn g (sphere 0 1 \ (g ⁻¹' T)))
    (r:ℝ) (hr:r ∈ Ioo (0:ℝ) 1) :
    ENNReal.ofReal (∫ t in (0:ℝ)..2*π,‖deriv g (circleMap 0 r t)‖) ≤
      μH[1] (g '' sphere 0 1):=by
  by_cases huge:μH[1] (g '' sphere 0 1) = ∞
  · rw [huge]
    exact le_top
  let L:=(μH[1] (g '' sphere 0 1)).toReal
  have l0:0 ≤ L:=ENNReal.toReal_nonneg
  have len:μH[1] (g '' sphere 0 1) = ENNReal.ofReal L:=(ENNReal.ofReal_toReal huge).symm
  let f:=g ∘ circleMap 0 r
  let v:ℝ → ℂ:=fun t => (circleMap 0 r t * Complex.I) * deriv g (circleMap 0 r t)
  have hg (t:ℝ):circleMap 0 r t ∈ ball (0:ℂ) 1:=by
    rw [mem_ball,dist_zero_right,norm_circleMap_zero,abs_of_pos hr.1]
    exact hr.2
  have df (t:ℝ):HasDerivAt f (v t) t :=
    (ga _ (hg t)).differentiableAt.hasDerivAt.scomp t (hasDerivAt_circleMap 0 r t)
  have cf:Continuous f:=continuous_iff_continuousAt.mpr fun t => (df t).continuousAt
  have cv:Continuous v :=
    ((differentiable_circleMap 0 r).continuous.mul continuous_const).mul
      (ga.deriv.continuousOn.comp_continuous (differentiable_circleMap 0 r).continuous hg)
  have var:eVariationOn f (Icc 0 (2*π)) ≤ ENNReal.ofReal (L * r):=by
    rw [← eVariationOn.eVariationOn_Ico_eq_Icc_of_continuousWithinAt
      (cf.continuousWithinAt (x:=2*π) (s:=Iic (2*π)))]
    refine iSup_le fun p => ?_
    have zr:‖(r:ℂ)‖ = r:=by simp [abs_of_pos hr.1]
    have m:=radialSum gc ga hT hi len.le l0
      (show ‖(r:ℂ)‖ < 1 by rw [zr]; exact hr.2) p.2.2.1 p.2.2.2 p.1
    rw [zr] at m
    simpa only [f,Function.comp_apply,circleMap_zero,Circle.coe_exp] using m
  have b:=(integralLeVariation df cv 0 (2*π) Real.two_pi_pos.le).trans var
  have nv:(fun t => ‖v t‖) = fun t => ‖deriv g (circleMap 0 r t)‖ * r:=by
    funext t
    simp only [v,norm_mul,Complex.norm_I,norm_circleMap_zero,abs_of_pos hr.1,mul_one]
    rw [mul_comm]
  rw [nv,intervalIntegral.integral_mul_const] at b
  have h:=(ENNReal.ofReal_le_ofReal_iff (mul_nonneg l0 hr.1.le)).mp b
  exact (ENNReal.ofReal_le_ofReal ((mul_le_mul_iff_left₀ hr.1).mp h)).trans_eq len.symm
end Tang
end
section
namespace Tang
variable {p:ℂ[X]} {U:Set ℂ} {F G:ℂ → ℂ}
lemma Chart.extend (C:Chart p U F G) {E:ℂ → ℂ} (ex:EqOn E F (ball 0 1)) :
    Chart p U E G:=by
  have evt {x:ℂ} (hx:x ∈ ball (0:ℂ) 1):E =ᶠ[𝓝 x] F :=
    ex.eventuallyEq_of_mem (isOpen_ball.mem_nhds hx)
  refine ⟨C.compactCl,C.openSet,C.small,C.relClosed,?_,C.gd,?_,C.gmap,?_,?_,?_⟩
  · intro x hx
    exact (((C.fdiff x hx).differentiableAt).congr_of_eventuallyEq (evt hx)).differentiableWithinAt
  · intro x hx
    rw [ex hx]
    exact C.fmap hx
  · intro x hx
    rw [ex hx]
    exact C.gf hx
  · intro x hx
    rw [ex (C.gmap hx)]
    exact C.fg hx
  intro x hx
  rw [(evt hx).deriv_eq]
  exact C.regular x hx
structure Full (p:ℂ[X]) (U:Set ℂ) (F G:ℂ → ℂ):Prop extends Chart p U F G where
  cont:ContinuousOn F (closedBall 0 1)
  boundary:F '' sphere 0 1 = frontier U
  normal:InjOn F (sphere 0 1 \ (F ⁻¹' {x | p.derivative.IsRoot x}))
lemma fullExists {a:ℂ} (hp:0 < p.natDegree) (had:IsAdmissible p)
    (ha:‖p.eval a‖ < 1) (z:ℂ) (hz:z ∈ region p a) :
    ∃ F G,Full p (region p a) F G ∧ F 0 = z:=by
  obtain ⟨f,g,c,fz⟩:=chartExists hp ha z hz
  obtain ⟨_,_,A,_,e⟩:=had
  obtain ⟨B,h⟩:=c.bridge A e
  obtain ⟨E,ct,ex,eq,onto⟩:=chartExtension c hp h
  refine ⟨E,g,⟨c.extend ex,ct,onto,?_⟩,(ex (mem_ball_self one_pos)).trans fz⟩
  intro x hx y hy same
  exact h.regularTrace c ct ex eq hx.1 hy.1 same hx.2
lemma Full.mean (C:Full p U F G) (hp:0 < p.natDegree)
    (r:ℝ) (hr:r ∈ Ioo (0:ℝ) 1) :
    ENNReal.ofReal (∫ t in (0:ℝ)..2*π,‖deriv F (circleMap 0 r t)‖) ≤
      Erdos1041.length (frontier U):=by
  rw [← C.boundary]
  exact derivativeMean C.cont C.fdiff
    (finite_setOfPred_isRoot (derivative_ne_zero.mpr hp.ne')) C.normal r hr
end Tang
end
section
namespace Tang
variable {b c M:ℝ} {w:ℝ → ℝ}
lemma Weight.restriction (h:Weight b c M w) (hM:0 ≤ M) {g:ℂ → ℂ} {B:ℝ}
    (d:AnalyticOnNhd ℂ g (ball 0 1))
    (gc:∀ r ∈ Ioo (0:ℝ) 1,Real.circleAverage (fun z => ‖g z‖^2) 0 r ≤ B)
    {u:ℂ} (hu:‖u‖ ≤ 1) :
    sample b c (fun t => ‖g (u*t)‖^2) ≤ M * B:=by
  let a (j:ℕ):=coeff g j*u^j
  let f (N:ℕ) (t:ℝ):=‖partialValue a N t‖^2
  let v (t:ℝ):=‖g (u*t)‖^2
  have small (N:ℕ):∑ j ∈ Finset.range N,‖a j‖^2 ≤ B:=by
    refine le_trans ?_ (bessel d gc N)
    apply Finset.sum_le_sum
    intro j _
    apply pow_le_pow_left₀ (norm_nonneg _)
    unfold a
    rw [norm_mul,norm_pow]
    exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hu)
  have lim (t:ℝ) (ht:t ∈ Icc 0 b) :
      Tendsto (fun N => f N t) atTop (𝓝 (v t)) :=
    taylor d hu ⟨ht.1,ht.2.trans_lt h.high⟩
  have dom:∀ t ∈ uIoc (0:ℝ) b,t ∈ Icc 0 b:=by
    rw [uIoc_of_le h.low.le]
    exact fun _ t => Ioc_subset_Icc_self t
  have l:Tendsto (fun N => ∫ t in (0:ℝ)..b,f N t) atTop (𝓝 (∫ t in (0:ℝ)..b,v t)):=by
    apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (bound:=fun _ => B*(1/(1-b)))
    · apply Eventually.of_forall
      intro N
      exact (show Continuous (f N) by unfold f partialValue; fun_prop).aestronglyMeasurable
    · apply Eventually.of_forall
      intro N
      exact Eventually.of_forall fun t ht =>
        (Real.norm_of_nonneg (sq_nonneg _)).le.trans (uniformPoly (small N) h.high (dom t ht))
    · exact intervalIntegrable_const
    · exact Eventually.of_forall fun t ht => lim t (dom t ht)
  have l':=l.add ((lim 0 (left_mem_Icc.mpr h.low.le)).const_mul c)
  exact le_of_tendsto l' (Eventually.of_forall fun N =>
    (h.polySchur a N).trans (mul_le_mul_of_nonneg_left (small N) hM))
variable {p:ℂ[X]} {U:Set ℂ} {F G:ℂ → ℂ}
lemma diskComplement:IsPreconnected (ball (0:ℂ) 1)ᶜ:=exteriorConn 1 one_pos
lemma Full.derivSqrt (C:Full p U F G) :
    ∃ g:ℂ → ℂ,AnalyticOnNhd ℂ g (ball 0 1) ∧
      ∀ z ∈ ball (0:ℂ) 1,g z ^ 2 = deriv F z:=by
  have conn:IsConnected (ball (0:ℂ) 1) :=
    (convex_ball _ _).isConnected ⟨0,mem_ball_self one_pos⟩
  obtain ⟨g,hg,e⟩:=RM.exists_holo_sqrt isOpen_ball isBounded_ball conn diskComplement
    C.fdiff.deriv.differentiableOn C.regular
  exact ⟨g,hg.analyticOnNhd isOpen_ball,e⟩
lemma Full.cost (C:Full p U F G) (hp:0 < p.natDegree)
    {L:ℝ} (hL:Erdos1041.length (frontier U) ≤ ENNReal.ofReal L) (pos:0 ≤ L)
    (h:Weight b c M w) (hM:0 ≤ M) {u:ℂ} (hu:‖u‖ ≤ 1) :
    (∫ t in (0:ℝ)..b,‖deriv F (u*t)‖) + c*‖deriv F 0‖ ≤ M * (L/(2*π)):=by
  obtain ⟨g,d,eq⟩:=C.derivSqrt
  have norm (z:ℂ) (hz:‖z‖ < 1):‖g z‖^2 = ‖deriv F z‖:=by
    rw [← norm_pow,eq z (mem_ball_zero_iff.mpr hz)]
  have bound (r:ℝ) (hr:r ∈ Ioo (0:ℝ) 1) :
      Real.circleAverage (fun z => ‖g z‖^2) 0 r ≤ L/(2*π):=by
    have le:=(ENNReal.ofReal_le_ofReal_iff pos).mp ((C.mean hp r hr).trans hL)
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
end Tang
end
section
namespace Tang
variable {b c M:ℝ} {w:ℝ → ℝ}
variable {p:ℂ[X]} {U:Set ℂ} {F G:ℂ → ℂ}
lemma ray (d:AnalyticOnNhd ℂ F (ball 0 1)) (hb:b ∈ Ioo (0:ℝ) 1)
    {u:ℂ} (hu:‖u‖ ≤ 1) :
    ‖F (u*b)-F 0‖ ≤ ‖u‖ * ∫ t in (0:ℝ)..b,‖deriv F (u*t)‖:=by
  let v (t:ℝ):=u * deriv F (u*t)
  have inD (t:ℝ) (ht:t ∈ Icc 0 b):u*t ∈ ball (0:ℂ) 1:=by
    rw [mem_ball_zero_iff,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ht.1]
    exact (mul_le_of_le_one_left ht.1 hu).trans_lt (ht.2.trans_lt hb.2)
  have D (t:ℝ) (ht:t ∈ uIcc 0 b):HasDerivAt (fun x:ℝ => F (u*x)) (v t) t:=by
    rw [uIcc_of_le hb.1.le] at ht
    have eq:=(d _ (inD _ ht)).differentiableAt.hasDerivAt.scomp (t:ℂ)
      (h:=fun s:ℂ => u*s) ((hasDerivAt_id' (t:ℂ)).const_mul u)
    simpa [Function.comp_def,v] using eq.comp_ofReal
  have vc:ContinuousOn v (Icc 0 b) :=
    continuousOn_const.mul (d.deriv.continuousOn.comp
      (continuous_const.mul Complex.continuous_ofReal).continuousOn inD)
  have e:=intervalIntegral.integral_eq_sub_of_hasDerivAt D
    (vc.intervalIntegrable_of_Icc hb.1.le)
  rw [Complex.ofReal_zero,mul_zero] at e
  rw [← e,← intervalIntegral.integral_const_mul]
  exact (intervalIntegral.norm_integral_le_integral_norm hb.1.le).trans_eq
    (intervalIntegral.integral_congr (fun t _ => norm_mul u _))
lemma Full.displace (C:Full p U F G) (hp:0 < p.natDegree)
    {L:ℝ} (hL:Erdos1041.length (frontier U) ≤ ENNReal.ofReal L) (pos:0 ≤ L)
    (h:Weight b c M w) (hM:0 ≤ M) {u:ℂ} (hu:‖u‖ ≤ 1) :
    ‖F (u*b) - F 0‖ ≤ ‖u‖ * (M * (L/(2*π)) - c*‖deriv F 0‖) :=
  (ray C.fdiff ⟨h.low,h.high⟩ hu).trans
    (mul_le_mul_of_nonneg_left (le_sub_iff_add_le.mpr (C.cost hp hL pos h hM hu)) (norm_nonneg _))
lemma Full.slope (C:Full p U F G) (hp:0 < p.natDegree)
    {L:ℝ} (hL:Erdos1041.length (frontier U) ≤ ENNReal.ofReal L) (pos:0 ≤ L)
    (h:Weight b 0 M w) (hM:0 ≤ M) {z:ℂ} (hz:‖z‖ ≤ b) :
    b * ‖dslope F 0 z‖ ≤ M * (L/(2*π)):=by
  rcases eq_or_ne z 0 with e|e
  · simpa [e,dslope_same,intervalIntegral.integral_const] using
      C.cost hp hL pos h hM (u:=0) (by simp)
  let t:=z / (b:ℂ)
  have sb:(b:ℂ) ≠ 0:=Complex.ofReal_ne_zero.mpr h.low.ne'
  have eq:‖t‖ = ‖z‖ / b:=by
    rw [show t = z/(b:ℂ) from rfl,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos h.low]
  have small:‖t‖ ≤ 1:=by rwa [eq,div_le_one h.low]
  have le:=C.displace hp hL pos h hM small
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
end Tang
end
section
namespace Tang
open scoped Classical
variable {n:ℕ} {b M:ℝ} {w:ℝ → ℝ}
variable {p:ℂ[X]} {U:Set ℂ} {F G:ℂ → ℂ}
lemma oneFactor {n:ℕ} {f:Fin n → ℝ} (lo:∀ i,0 ≤ f i) (hi:∀ i,f i ≤ 1)
    (j:Fin n):∏ i,f i ≤ f j:=by
  simpa only [Finset.prod_singleton] using Finset.prod_le_prod_of_subset_of_le_one₀
    (Finset.subset_univ ({j}:Finset (Fin n))) (f:=f) (fun i _ => lo i)
    (fun i _ _ => hi i)
lemma Full.rootBarrier (C:Full p U F G) (hp:0 < p.natDegree) (zero:F 0 = 0)
    (a:Fin n → ℂ) (adm:∀ i,‖a i‖ ≤ 1) (prod:p = ∏ i,(X-Polynomial.C (a i)))
    {L:ℝ} (hL:Erdos1041.length (frontier U) ≤ ENNReal.ofReal L) (pos:0 ≤ L)
    (h:Weight b 0 M w) (hM:0 ≤ M) (tight:M*(L/(2*π)) < b^n) :
    b^n ≤ ‖p.eval 0‖:=by
  let r (i:Fin n):=b * ‖rem U F G (a i) 0‖
  have e:∏ i,r i = b^n:=by
    simp only [r,Finset.prod_mul_distrib,C.outerNorm a prod 0 (mem_ball_self one_pos),
      mul_one,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  have sm (i:Fin n) (hi:a i ∈ U) (low:‖G (a i)‖ ≤ b):r i < b^n:=by
    have se:dslope F (G (a i)) 0 = dslope F 0 (G (a i)):=by
      rcases eq_or_ne (G (a i)) 0 with y|y
      · rw [y]
      rw [dslope_of_ne _ y.symm,dslope_of_ne _ y,slope_comm]
    simp only [r,rem,ite_eq_left hi,mul_zero,sub_zero,mul_one,se]
    exact (C.slope hp hL pos h hM low).trans_lt tight
  have val (i:Fin n):‖rem U F G (a i) 0‖ * ‖piece U G (a i) 0‖ ≤ 1:=by
    rw [← norm_mul,← C.split _ (mem_ball_self one_pos),zero,zero_sub,norm_neg]
    exact adm i
  have all (i:Fin n):r i ≤ 1:=by
    by_cases hi:a i ∈ U
    · by_cases low:‖G (a i)‖ ≤ b
      · exact (sm i hi low).le.trans (pow_le_one₀ h.low.le h.high.le)
      have big:b ≤ ‖piece U G (a i) 0‖:=by simpa [piece,hi,atom] using (le_of_not_ge low)
      exact (mul_le_mul_of_nonneg_right big (norm_nonneg _)).trans
        (by rw [mul_comm]; exact val i)
    simpa [r,rem,hi,zero] using ((mul_le_of_le_one_left (norm_nonneg _) h.high.le).trans (adm i))
  have big (i:Fin n):b ≤ ‖piece U G (a i) 0‖:=by
    by_cases hi:a i ∈ U
    · have bo:b < ‖G (a i)‖:=by
        apply lt_of_not_ge
        intro low
        have le:=oneFactor (f:=r) (fun j => mul_nonneg h.low.le (norm_nonneg _)) all i
        exact (sm i hi low).not_ge (e.ge.trans le)
      simpa [piece,hi,atom] using bo.le
    simpa [piece,hi] using h.high.le
  have prod0:=C.product a prod 0 (mem_ball_self one_pos)
  rw [zero] at prod0
  rw [prod0,norm_mul,(C.constantOuter a prod).1,one_mul,core,norm_prod]
  simpa only [Finset.prod_const,Finset.card_univ,Fintype.card_fin] using
    Finset.prod_le_prod₀ (s:=Finset.univ) (fun (_:Fin n) _ => h.low.le) (fun i _ => big i)
end Tang
end
section
namespace Tang
lemma traceUpper {f:ℝ → ℂ} {g:ℝ → ℝ} {a b:ℝ} (_hab:a ≤ b)
    (hf:ContinuousOn f (Icc a b)) (hg:ContinuousOn g (Icc a b))
    (hd:∀ x ∈ Ico a b,∃ v:ℂ,∃ r:ℝ,
      HasDerivAt f v x ∧ HasDerivAt g r x ∧ ‖v‖ ≤ r) :
    μH[1] (f '' Icc a b) ≤ ENNReal.ofReal (g b - g a):=by
  choose! v r df dg le using hd
  have chord (x y:ℝ) (ax:a ≤ x) (xy:x ≤ y) (yb:y ≤ b) :
      ‖f y - f x‖ ≤ g y - g x:=by
    have K:Icc x y ⊆ Icc a b:=Icc_subset_Icc ax yb
    have J:Ico x y ⊆ Ico a b:=Ico_subset_Ico ax yb
    refine image_norm_le_of_norm_deriv_right_le_deriv_boundary'
      ((hf.mono K).sub (continuousOn_const (c:=f x)))
      (f':=v) (fun t ht => ((df t (J ht)).sub_const _).hasDerivWithinAt)
      (B':=r) ?_ ((hg.mono K).sub (continuousOn_const (c:=g x)))
      (fun t ht => ((dg t (J ht)).sub_const _).hasDerivWithinAt)
      (fun t ht => le t (J ht)) (right_mem_Icc.mpr xy)
    simp
  have distle (x:ℝ) (hx:x ∈ Icc a b) (y:ℝ) (hy:y ∈ Icc a b) :
      dist (f x) (f y) ≤ dist (g x) (g y):=by
    rcases le_total y x with h|h
    · rw [dist_eq_norm,Real.dist_eq]
      exact (chord y x hy.1 h hx.2).trans (le_abs_self _)
    · rw [dist_comm,dist_comm (g x),dist_eq_norm,Real.dist_eq]
      exact (chord x y hx.1 h hy.2).trans (le_abs_self _)
  let S:=g '' Icc a b
  let h:=Function.invFunOn g (Icc a b)
  have hs:S ⊆ Icc (g a) (g b):=by
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨sub_nonneg.mp ((norm_nonneg _).trans (chord a x le_rfl hx.1 hx.2)),
      sub_nonneg.mp ((norm_nonneg _).trans (chord x b hx.1 hx.2 le_rfl))⟩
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
  rw [hausdorffMeasure_real,Real.volume_Icc]
end Tang
end
section
namespace Tang
noncomputable def flower (s:ℝ) (w:ℂ):=(1+w) ^ (s:ℂ)
lemma flower_cont {s:ℝ} (hs:0 < s):ContinuousOn (flower s) (closedBall 0 1):=by
  intro w hw
  have hw1:=mem_closedBall_zero_iff.mp hw
  have hn:0 ≤ (1+w).re:=by
    rw [Complex.add_re,Complex.one_re]
    linarith [(abs_le.mp ((Complex.abs_re_le_norm w).trans hw1)).1]
  exact ((Complex.continuousAt_cpow_const_of_re_pos
    (Or.inl hn) (show 0 < (s:ℂ).re by simpa using hs)).comp
      (continuousAt_const.add continuousAt_id)).continuousWithinAt
lemma flower_model {n:ℕ} (hn:0 < n) :
    maxBoundaryLength (X ^ n - 1) ≤
      μH[1] (flower (n:ℝ)⁻¹ '' sphere (0:ℂ) 1):=by
  let S:={x:ℂ | ‖x^n-1‖ < 1}
  let w (x:ℂ):=x^n-1
  have cw:Continuous w:=by unfold w; fun_prop
  let r:=flower (n:ℝ)⁻¹
  have reg:ContinuousOn r (closedBall 0 1):=flower_cont (by positivity)
  have rpow (x:ℂ):r (w x) ^ n = x ^ n:=by
    simp only [r,flower,w,add_sub_cancel,Complex.ofReal_inv,
      Complex.ofReal_natCast,Complex.cpow_nat_inv_pow _ hn.ne']
  have cf:Set.Finite {x:ℂ | x^n = 1}:=by
    have q:(X^n - 1:ℂ[X]) ≠ 0:=by
      simpa using (monic_X_pow_sub_C (1:ℂ) hn.ne').ne_zero
    simpa [IsRoot,sub_eq_zero] using finite_setOfPred_isRoot q
  unfold maxBoundaryLength
  simp only [eval_sub,eval_pow,eval_X,eval_one]
  refine iSup₂_le ?_
  intro z hz
  let U:=connectedComponentIn S z
  have hU:IsConnected U:=isConnected_connectedComponentIn_iff.mpr hz
  have sub:U ⊆ S:=connectedComponentIn_subset S z
  have hu:IsOpen U:=(isOpen_lt cw.norm continuous_const).connectedComponentIn
  have hzU:z ∈ U:=mem_connectedComponentIn hz
  have sb:MapsTo w U (closedBall 0 1):=fun x hx =>
    mem_closedBall_zero_iff.mpr (le_of_lt (sub hx))
  have cl:MapsTo w (closure U) (closedBall 0 1) :=
    closure_minimal sb (isClosed_closedBall.preimage cw)
  have cR:ContinuousOn (r ∘ w) (closure U):=reg.comp cw.continuousOn cl
  have nz (x:ℂ) (hx:x ∈ U):r (w x) ≠ 0:=by
    intro eq
    have t:=sub hx
    change ‖x^n-1‖ < 1 at t
    rw [← rpow,eq,zero_pow hn.ne'] at t
    simp at t
  let F (x:ℂ):=x / r (w x)
  have hF:ContinuousOn F U:=continuousOn_id.div (cR.mono subset_closure) nz
  have pow (x:ℂ) (hx:x ∈ U):F x ^ n = 1:=by
    unfold F
    rw [div_pow,← rpow x,div_self (pow_ne_zero _ (nz x hx))]
  have eq:EqOn id (fun x => F z * r (w x)) U:=by
    intro x hx
    have h:=hU.isPreconnected.constant_of_mapsTo cf.isDiscrete hF (fun y hy => pow y hy) hx hzU
    exact (div_eq_iff (nz x hx)).mp h
  have oncl:=eq.of_subset_closure continuousOn_id (continuousOn_const.mul cR)
    subset_closure (Subset.refl _)
  have subset:frontier U ⊆ (fun y => F z*y) '' (r '' sphere 0 1):=by
    intro x hx
    rw [hu.frontier_eq] at hx
    have b:‖w x‖ = 1:=by
      refine le_antisymm (mem_closedBall_zero_iff.mp (cl hx.1)) (le_of_not_gt ?_)
      intro e
      have hc:IsPreconnected (closure U ∩ S) :=
        hU.isPreconnected.subset_closure
          (fun y hy => ⟨subset_closure hy,sub hy⟩) inter_subset_left
      exact hx.2 (hc.subset_connectedComponentIn
        ⟨subset_closure hzU,hz⟩ inter_subset_right ⟨hx.1,e⟩)
    exact ⟨r (w x),⟨_,mem_sphere_zero_iff_norm.mpr b,rfl⟩,(oncl hx.1).symm⟩
  have lip:LipschitzWith 1 (fun y:ℂ => F z*y):=by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simp [dist_eq_norm,← mul_sub,Complex.norm_eq_one_of_pow_eq_one (pow z hzU) hn.ne']
  exact (measure_mono subset).trans (by
    simpa using lip.hausdorffMeasure_image_le (d:=1) zero_le_one (r '' sphere 0 1))
end Tang
end
section
namespace Tang
noncomputable def turn (s q t:ℝ):=flower s (circleMap 0 1 (q*t))
noncomputable def budget (s t:ℝ):ℝ :=
  2^s * (1-(Real.cos t)^s + s*(1-s)*Real.log (1+Real.sin t) + s^2*(t-1+Real.cos t))
lemma budgetCont {s:ℝ} (hs:0 < s) :
    ContinuousOn (budget s) (Icc 0 (π/2)):=by
  have hc:ContinuousOn (fun t => (Real.cos t)^s) (Icc 0 (π/2)) :=
    Real.continuous_cos.continuousOn.rpow_const fun _ _ => Or.inr hs.le
  have ht:ContinuousOn (fun t => Real.log (1+Real.sin t)) (Icc 0 (π/2)):=by
    apply (continuousOn_const.add Real.continuous_sin.continuousOn).log
    intro t ht
    have sn:=Real.sin_nonneg_of_nonneg_of_le_pi ht.1 (by linarith [ht.2,Real.pi_pos])
    exact ne_of_gt (by dsimp; linarith)
  unfold budget
  exact continuousOn_const.mul (((continuousOn_const.sub hc).add
    (continuousOn_const.mul ht)).add (continuousOn_const.mul
      ((continuousOn_id.sub continuousOn_const).add Real.continuous_cos.continuousOn)))
lemma turnSpeed {s q t:ℝ} (hs:0 < s) (hq:|q| = 2) (ht:t ∈ Ico (0:ℝ) (π/2)) :
    ∃ v,HasDerivAt (turn s q) v t ∧ ‖v‖ = 2^s * s * (Real.cos t)^(s-1):=by
  have ct:=Real.cos_pos_of_mem_Ioo (show t ∈ Ioo (-(π/2)) (π/2) from
    ⟨by linarith [ht.1,Real.pi_pos],ht.2⟩)
  let w:=circleMap 0 1 (q*t)
  have wr:w.re = 2*(Real.cos t)^2-1:=by
    have qc:Real.cos (q*t) = Real.cos (2*t):=by
      rcases (abs_eq (by norm_num:(0:ℝ) ≤ 2)).mp hq with rfl|rfl
      · rfl
      · rw [neg_mul,Real.cos_neg]
    simpa only [w,circleMap_zero,Complex.ofReal_one,one_mul,Complex.exp_ofReal_mul_I_re] using qc.trans (Real.cos_two_mul t)
  have slit:1+w ∈ Complex.slitPlane:=by
    left
    rw [Complex.add_re,Complex.one_re,wr]
    nlinarith
  have wn:‖1+w‖ = 2*Real.cos t:=by
    have w1:‖w‖ = 1:=by simp [w]
    rw [← sq_eq_sq₀ (norm_nonneg _) (by positivity),Complex.sq_norm,Complex.normSq_add]
    rw [Complex.normSq_eq_norm_sq w,w1]
    simp [wr]
    ring
  have c:=(hasDerivAt_circleMap 0 1 (q*t)).scomp t (h:=fun x:ℝ => q*x) ((hasDerivAt_id' t).const_mul q)
  have d:=(Complex.hasStrictDerivAt_cpow_const (c:=(s:ℂ)) slit).hasDerivAt.scomp t
    (c.const_add 1)
  refine ⟨_,d,?_⟩
  change ‖((q * 1:ℝ) • (w * Complex.I)) * ((s:ℂ) * (1+w)^((s:ℂ)-1))‖ = _
  rw [mul_one,norm_mul,norm_smul,Real.norm_eq_abs,hq,norm_mul,Complex.norm_I,mul_one,
    show ‖w‖ = 1 by simp [w],norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hs,
    ← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_cpow_real,Complex.ofReal_one,
    wn,Real.mul_rpow (by norm_num) ct.le,Real.rpow_sub_one (by norm_num:(2:ℝ) ≠ 0)]
  ring
lemma budgetSpeed {s t:ℝ} (hs:0 < s) (hu:s ≤ 1) (ht:t ∈ Ico (0:ℝ) (π/2)) :
    ∃ r,HasDerivAt (budget s) r t ∧ 2^s*s*(Real.cos t)^(s-1) ≤ r:=by
  have c:=Real.cos_pos_of_mem_Ioo (show t ∈ Ioo (-(π/2)) (π/2) from
    ⟨by linarith [ht.1,Real.pi_pos],ht.2⟩)
  have v:=Real.sin_nonneg_of_nonneg_of_le_pi ht.1 (by linarith [ht.2,Real.pi_pos])
  have v0:0 < 1+Real.sin t:=by linarith
  have d:=(((((Real.hasDerivAt_cos t).rpow_const (p:=s) (Or.inl c.ne')).const_sub 1).add
    ((((Real.hasDerivAt_sin t).const_add 1).log v0.ne').const_mul (s*(1-s)))).add
      ((((hasDerivAt_id' t).sub_const 1).add (Real.hasDerivAt_cos t)).const_mul (s^2))).const_mul
        ((2:ℝ)^s)
  refine ⟨_,d,?_⟩
  have h:(Real.cos t)^s ≤ 1+s*(Real.cos t-1):=by
    simpa only [add_sub_cancel] using
      rpow_one_add_le_one_add_mul_self (show -1 ≤ Real.cos t-1 by linarith) hs.le hu
  have k:=mul_le_mul_of_nonneg_right h (show 0 ≤ 1-Real.sin t from
    sub_nonneg.mpr (Real.sin_le_one t))
  have e:(1-Real.sin t)*(1+Real.sin t) = (Real.cos t)^2:=by
    nlinarith [Real.sin_sq_add_cos_sq t]
  rw [Real.rpow_sub_one c.ne']
  refine le_trans (b:=(2:ℝ)^s * s *
    ((Real.cos t)^s / Real.cos t * Real.sin t + (1-s)*Real.cos t/(1+Real.sin t)
      + s*(1-Real.sin t))) ?_ (by apply le_of_eq; ring)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have eq:Real.cos t / (1+Real.sin t) = (1-Real.sin t)/Real.cos t:=by
    rw [div_eq_div_iff v0.ne' c.ne',e,sq]
  rw [mul_div_assoc,eq]
  field_simp
  linarith
end Tang
end
section
namespace Tang
noncomputable def halfBound (s:ℝ) :=
  2^s*(1+s*(1-s)*Real.log 2+s^2*(π/2-1))
lemma halfPetal {s q:ℝ} (hs:0 < s) (hu:s ≤ 1) (hq:|q| = 2) :
    μH[1] (turn s q '' Icc 0 (π/2)) ≤ ENNReal.ofReal (halfBound s):=by
  have C:ContinuousOn (turn s q) (Icc 0 (π/2)):=by
    have m:MapsTo (fun t => circleMap 0 1 (q*t)) (Icc 0 (π/2)) (closedBall (0:ℂ) 1) :=
      fun _ _ => mem_closedBall_zero_iff.mpr (by simp)
    exact (flower_cont hs).comp
      ((differentiable_circleMap 0 1).continuous.comp (continuous_const.mul continuous_id)).continuousOn m
  have h:budget s (π/2) - budget s 0 = halfBound s:=by
    simp [budget,halfBound,Real.zero_rpow hs.ne',show (1:ℝ)+1 = 2 by norm_num]
  rw [← h]
  apply traceUpper Real.pi_div_two_pos.le C (budgetCont hs)
  intro t ht
  obtain ⟨v,d,e⟩:=turnSpeed hs hq ht
  obtain ⟨r,u,b⟩:=budgetSpeed hs hu ht
  exact ⟨v,r,d,u,e.trans_le b⟩
lemma fullPetal {s:ℝ} (hs:0 < s) (hu:s ≤ 1) :
    μH[1] (flower s '' sphere (0:ℂ) 1) ≤ ENNReal.ofReal (2*halfBound s):=by
  let J:=Icc (0:ℝ) (π/2)
  have h:flower s '' sphere (0:ℂ) 1 ⊆
      (turn s 2 '' J) ∪ (turn s (-2) '' J):=by
    rintro _ ⟨w,hw,rfl⟩
    have a:=Complex.arg_le_pi w
    have b:=Complex.neg_pi_lt_arg w
    have c:circleMap 0 1 w.arg = w:=by
      simpa [circleMap,mem_sphere_zero_iff_norm.mp hw] using Complex.norm_mul_exp_arg_mul_I w
    rcases le_total 0 w.arg with e|e
    · left
      refine ⟨w.arg/2,⟨by linarith,by linarith⟩,?_⟩
      unfold turn
      rw [show 2*(w.arg/2) = w.arg by ring,c]
    · right
      refine ⟨-w.arg/2,⟨by linarith,by linarith⟩,?_⟩
      unfold turn
      rw [show -2*(-w.arg/2) = w.arg by ring,c]
  refine (measure_mono h).trans ((measure_union_le _ _).trans ?_)
  have b:0 ≤ halfBound s:=by
    have:=Real.log_nonneg (show (1:ℝ) ≤ 2 by norm_num)
    have:=sub_nonneg.mpr hu
    have:=show 0 ≤ π/2-1 by linarith [Real.pi_gt_three]
    unfold halfBound
    positivity
  rw [two_mul,ENNReal.ofReal_add b b]
  exact add_le_add (halfPetal hs hu (by norm_num)) (halfPetal hs hu (by norm_num))
lemma petalBound {n:ℕ} (hn:0 < n) :
    maxBoundaryLength (X ^ n - 1) ≤ ENNReal.ofReal (2*halfBound (n:ℝ)⁻¹) :=
  (flower_model hn).trans (fullPetal (by positivity)
    (inv_le_one_of_one_le₀ (by exact_mod_cast hn)))
end Tang
end
section
namespace Tang
lemma shortBudget {s:ℝ} {m:ℕ} {a u:ℝ}
    (hs:0 < s) (hm:0 < m) (hu:s ≤ (m:ℝ)⁻¹)
    (ha:1 ≤ a) (hp:2 ≤ a^m)
    (hcoef:0.12235 ≤ (m:ℝ)*(a-1)*0.69315)
    (hlim:2*((m:ℝ)*(a-1)+0.69315+((m:ℝ)*(a-1)*0.69315-0.12235)*(m:ℝ)⁻¹) < u) :
    2*halfBound s < 2 + u*s:=by
  have m1:1 ≤ (m:ℝ):=by exact_mod_cast hm
  have sp:(m:ℝ)*s ≤ 1:=by
    rw [mul_comm,← le_div_iff₀ (by positivity),one_div]
    exact hu
  have sb:s ≤ 1:=hu.trans (inv_le_one_of_one_le₀ m1)
  let c:=(m:ℝ)*(a-1)
  have c0:0 ≤ c:=mul_nonneg (by positivity) (sub_nonneg.mpr ha)
  have pow:(2:ℝ)^s ≤ 1+c*s:=by
    apply (Real.rpow_le_rpow (by norm_num:(0:ℝ) ≤ 2) hp hs.le).trans
    have b:=rpow_one_add_le_one_add_mul_self
      (show -1 ≤ a-1 by linarith) (show 0 ≤ (m:ℝ)*s by positivity) sp
    rw [add_sub_cancel,Real.rpow_mul (by linarith:0 ≤ a),Real.rpow_natCast] at b
    exact b.trans (by unfold c; apply le_of_eq; ring)
  have R:1+s*(1-s)*Real.log 2+s^2*(π/2-1) ≤ 1+0.69315*s-0.12235*s^2:=by
    have h:=mul_le_mul_of_nonneg_left (show Real.log 2 ≤ 0.69315 by
      linarith [Real.log_two_lt_d9]) (mul_nonneg hs.le (sub_nonneg.mpr sb))
    have k:=mul_le_mul_of_nonneg_left Real.pi_lt_d4.le (sq_nonneg s)
    linarith
  have R0:0 ≤ 1+0.69315*s-0.12235*s^2:=by nlinarith
  have B:=mul_le_mul_of_nonneg_right hu (sub_nonneg.mpr hcoef)
  have last:2*(c+0.69315+(c*0.69315-0.12235)*s) < u:=by
    unfold c
    linarith
  have prod:=mul_lt_mul_of_pos_right last hs
  have cubic:=mul_nonneg c0 (show 0 ≤ s^3 by positivity)
  unfold halfBound
  refine (mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_left R (by positivity:0 ≤ (2:ℝ)^s)).trans
      (mul_le_mul_of_nonneg_right pow R0)) (by norm_num:(0:ℝ) ≤ 2)).trans_lt ?_
  linarith
lemma shortModel {m n:ℕ} {a u:ℝ} (hm:0 < m) (hn:m ≤ n)
    (ha:1 ≤ a) (hp:2 ≤ a^m)
    (hcoef:0.12235 ≤ (m:ℝ)*(a-1)*0.69315)
    (hlim:2*((m:ℝ)*(a-1)+0.69315+((m:ℝ)*(a-1)*0.69315-0.12235)*(m:ℝ)⁻¹) < u)
    (hu:0 ≤ u) :
    maxBoundaryLength (X ^ n - 1) < ENNReal.ofReal (2+u/n):=by
  have hn0:=hm.trans_le hn
  refine (petalBound hn0).trans_lt (ENNReal.ofReal_lt_ofReal_iff (by positivity) |>.mpr ?_)
  rw [div_eq_mul_inv]
  have low:(m:ℝ) ≤ n:=by exact_mod_cast hn
  have ht:=one_div_le_one_div_of_le (show (0:ℝ) < m by positivity) low
  simp only [one_div] at ht
  exact shortBudget (by positivity) hm ht ha hp hcoef hlim
lemma bound8 {n:ℕ} (hn:8 ≤ n) :
    maxBoundaryLength (X ^ n - 1) < ENNReal.ofReal (2+2.93/n):=by
  apply shortModel (a:=1.090508) (by decide:0 < (8:ℕ)) hn <;> norm_num
lemma bound16 {n:ℕ} (hn:16 ≤ n) :
    maxBoundaryLength (X ^ n - 1) < ENNReal.ofReal (2+2.85/n):=by
  apply shortModel (a:=1.044274) (by decide:0 < (16:ℕ)) hn <;> norm_num
end Tang
end
section
namespace Tang
namespace Pulse
variable {N:ℝ}
lemma freqPos (hn:8 ≤ N):0 < freq N:=by
  have:=show 0 < N by linarith
  unfold freq
  positivity
lemma freqUpper (hn:8 ≤ N):freq N ≤ 0.41:=by
  have s:2.8 ≤ Real.sqrt N:=(Real.le_sqrt (by norm_num) (by linarith)).mpr (by linarith)
  rw [freq,div_le_iff₀ (by linarith:0 < 2.76*Real.sqrt N)]
  linarith [Real.pi_lt_d4]
lemma chosen (hn:8 ≤ N) :
    Weight (Real.tanh (width N)) 0 (score (freq N)) (win (freq N) (width N)):=by
  apply weight (freqPos hn) (freqUpper hn) (low hn)
  unfold freq width
  rw [sub_add_cancel]
  have:=show 0 < N by linarith
  field_simp
lemma scorePos (hn:8 ≤ N):0 ≤ score (freq N):=by
  have h:=pow_le_pow_left₀ (freqPos hn).le (freqUpper hn) 2
  unfold score
  linarith [Real.pi_gt_three,show 0 ≤ freq N ^ 4 by positivity]
lemma scoreGap (hn:8 ≤ N) :
    score (freq N) * ((2+2.93/N)/(2*π)) < 1-0.016/N:=by
  have n0:0 < N:=by linarith
  have j:freq N^2 = (π/2.76)^2 / N:=by
    rw [freq,div_pow,mul_pow,Real.sq_sqrt n0.le,div_pow]
    field_simp
  have p:1.295 ≤ (π/2.76)^2:=by
    have:=pow_le_pow_left₀ (by norm_num) Real.pi_gt_d4.le 2
    rw [div_pow,le_div_iff₀ (by positivity)]
    norm_num at this ⊢
    linarith
  have v:(π/2.76)^2 ≤ 1.296:=by
    have:=pow_le_pow_left₀ Real.pi_pos.le Real.pi_lt_d4.le 2
    rw [div_pow,div_le_iff₀ (by positivity)]
    norm_num at this ⊢
    linarith
  have r:1.295/N ≤ freq N^2:=(div_le_div_of_nonneg_right p n0.le).trans_eq j.symm
  have s:freq N^4 ≤ 1.296^2/N^2:=by
    rw [show (4:ℕ)=2*2 from rfl,pow_mul,j,← div_pow]
    exact pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right v n0.le) _
  have t:score (freq N) ≤ π - 4.90/N + 6.72/N^2:=by
    unfold score
    have a:=show (0:ℝ) ≤ N⁻¹ by positivity
    have b:=show (0:ℝ) ≤ N⁻¹^2 by positivity
    simp only [div_eq_mul_inv,← inv_pow] at r s ⊢
    linarith
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right t (by positivity:0 ≤ (2+2.93/N)/(2*π)))
  have P:=Real.pi_pos
  field_simp
  nlinarith [mul_le_mul_of_nonneg_right Real.pi_lt_d4.le (sq_nonneg N)]
lemma tight {n:ℕ} (hn:8 ≤ (n:ℝ)) :
    score (freq n)*((2+2.93/n)/(2*π)) < Real.tanh (width n)^n :=
  (scoreGap hn).trans (powerLower hn (switch8 hn))
end Pulse
end Tang
end
section
namespace Tang
namespace Rank
noncomputable def lower (x:ℝ) :=
  1 + (1/3)*(1-x)^1 +
    (2/15)*(1-x)^2 +
    (2/35)*(1-x)^3 +
    (8/315)*(1-x)^4 +
    (8/693)*(1-x)^5 +
    (16/3003)*(1-x)^6 +
    (16/6435)*(1-x)^7 +
    (128/109395)*(1-x)^8
noncomputable def correction (x:ℝ) :=
  (91/1200)*x^0 +
    (17/800)*x^1 +
    (113/12000)*x^2 +
    (31/6000)*x^3 +
    (9/2800)*x^4 +
    (73/33600)*x^5 +
    (157/100800)*x^6 +
    (7/6000)*x^7 +
    (179/198000)*x^8
noncomputable def tail (x:ℝ):=0.055*(1-x) + 0.145*(1-x)^2
lemma majorant {x:ℝ} (hx:x ∈ Icc (0:ℝ) 1) :
    1.32 + π * tail x ≤ 1.2 * lower x + correction x:=by
  have h0:=hx.1
  have h1:=sub_nonneg.mpr hx.2
  have t:0 ≤ tail x:=by unfold tail; positivity
  have H:0 ≤
    (28576159/2552550000)*x^0*(1-x)^8 +
    (10960813/1501500000)*x^1*(1-x)^7 +
    (44167993/250250000)*x^2*(1-x)^6 +
    (6913331/7700000)*x^3*(1-x)^5 +
    (37519/21875)*x^4*(1-x)^4 +
    (2229189/1400000)*x^5*(1-x)^3 +
    (3261659/4500000)*x^6*(1-x)^2 +
    (8102981/63000000)*x^7*(1-x)^1 +
    (3/4400)*x^8*(1-x)^0:=by positivity
  apply le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right Real.pi_lt_d4.le t))
  rw [← sub_nonneg]
  refine H.trans_eq ?_
  unfold lower correction tail
  ring
lemma desc {x:ℝ} (hx:x ∈ Ioo (0:ℝ) 1) :
    ∃ h,HasDerivAt (fun y => Real.arccos y - Real.sqrt (1-y^2)*lower y) h x ∧ h ≤ 0:=by
  have c:0 < 1-x^2:=by nlinarith [hx.1,hx.2]
  have r:=Real.sqrt_pos.mpr c
  have d:=(hasDerivAt_id' x).const_sub 1
  have q:=((((((((((hasDerivAt_const x (1:ℝ))).add ((d.pow 1).const_mul (1/3:ℝ))).add ((d.pow 2).const_mul (2/15:ℝ))).add ((d.pow 3).const_mul (2/35:ℝ))).add ((d.pow 4).const_mul (8/315:ℝ))).add ((d.pow 5).const_mul (8/693:ℝ))).add ((d.pow 6).const_mul (16/3003:ℝ))).add ((d.pow 7).const_mul (16/6435:ℝ))).add ((d.pow 8).const_mul (128/109395:ℝ)))
  have f:=(Real.hasDerivAt_arccos (by linarith [hx.1]:x ≠ -1) hx.2.ne).sub
    (((((hasDerivAt_id' x).pow 2).const_sub 1).sqrt c.ne').mul q)
  refine ⟨_,f,?_⟩
  apply (mul_le_mul_iff_left₀ r).mp
  rw [zero_mul]
  have k:0 ≤ (1-x)^9:=pow_nonneg (sub_nonneg.mpr hx.2.le) _
  apply le_trans (b:=-(128/12155)*(1-x)^9)
  · apply le_of_eq
    simp only [Pi.add_apply,Pi.pow_apply]
    field_simp
    ring_nf
    rw [Real.sq_sqrt c.le]
    ring
  exact mul_nonpos_of_nonpos_of_nonneg (by norm_num) k
lemma angle {x:ℝ} (hx:x ∈ Icc (0:ℝ) 1) :
    Real.sqrt (1-x^2)*lower x ≤ Real.arccos x:=by
  let F (y:ℝ):=Real.arccos y - Real.sqrt (1-y^2)*lower y
  have c:Continuous F:=by unfold F lower; fun_prop
  have a:AntitoneOn F (Icc 0 1):=by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) c.continuousOn
    · rw [interior_Icc]
      intro t ht
      obtain ⟨_,e,_⟩:=desc ht
      exact e.differentiableAt.differentiableWithinAt
    rw [interior_Icc]
    intro t ht
    obtain ⟨_,e,o⟩:=desc ht
    exact e.deriv.trans_le o
  have g:F 1 = 0:=by simp [F]
  exact sub_nonneg.mp (g.ge.trans (a hx (right_mem_Icc.mpr zero_le_one) hx.2))
end Rank
end Tang
end
section
namespace Tang
namespace Rank
noncomputable def P (x y:ℝ):=∑ j ∈ Finset.range 9,(x*y)^j*tail y
lemma pc (x:ℝ):Continuous (P x):=by unfold P tail; fun_prop
lemma tailInt (j:ℕ) :
    (∫ y in (0:ℝ)..1,y^j*tail y) =
      0.2/(j+1:ℝ) - 0.345/(j+2:ℝ) + 0.145/(j+3:ℝ):=by
  have q:(fun y:ℝ => y^j*tail y) = fun y =>
      0.2*y^j-0.345*y^(j+1)+0.145*y^(j+2):=by
    funext y
    unfold tail
    ring
  have ct (c:ℝ) (n:ℕ):IntervalIntegrable (fun y => c*y^n) volume 0 1 :=
    (continuous_const.mul (continuous_id.pow n)).intervalIntegrable _ _
  rw [q,intervalIntegral.integral_add ((ct _ _).sub (ct _ _)) (ct _ _),
    intervalIntegral.integral_sub (ct _ _) (ct _ _)]
  simp only [intervalIntegral.integral_const_mul,integral_pow,one_pow,zero_pow
    (Nat.succ_ne_zero _),sub_zero,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat]
  ring
lemma pInt (x:ℝ):(∫ y in (0:ℝ)..1,P x y) = correction x:=by
  have ct (j:ℕ):Continuous (fun y:ℝ => (x*y)^j*tail y):=by unfold tail; fun_prop
  unfold P
  rw [intervalIntegral.integral_finsetSum (f:=fun j y => (x*y)^j*tail y)
    (fun j _ => (ct j).intervalIntegrable _ _)]
  simp only [mul_pow,mul_assoc,intervalIntegral.integral_const_mul,tailInt]
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,correction]
  norm_num
  ring
lemma pBound {x y:ℝ} (hx:x ∈ Ico (0:ℝ) 1) (hy:y ∈ Icc (0:ℝ) 1) :
    P x y ≤ tail y / (1-x*y):=by
  have t:0 ≤ tail y:=by unfold tail; have:=sub_nonneg.mpr hy.2; positivity
  have v:x*y < 1:=(mul_le_of_le_one_right hx.1 hy.2).trans_lt hx.2
  rw [P,← Finset.sum_mul]
  exact (mul_le_mul_of_nonneg_right (geomCap (mul_nonneg hx.1 hy.1) v 9) t).trans_eq
    (by ring)
end Rank
end Tang
end
section
namespace Tang
namespace Rank
noncomputable def aweight (x:ℝ):=1.2/Real.sqrt (1-x^2) - tail x
noncomputable def escape (x y:ℝ):=(x-y)/(1-x*y)
noncomputable def major (x y:ℝ) :=
  1.2*Real.arccos (escape x y)/Real.sqrt (1-x^2) - ∫ t in (0:ℝ)..y,P x t
noncomputable def speed (x y:ℝ) :=
  1.2/Real.sqrt (1-y^2)/(1-x*y) - P x y
variable {x y:ℝ}
lemma gap (h:x ∈ Ico (0:ℝ) 1):0 < 1-x^2:=by nlinarith [h.1,h.2]
lemma den (h:x ∈ Ico (0:ℝ) 1) (k:y ∈ Icc (0:ℝ) 1):0 < 1-x*y :=
  sub_pos.mpr ((mul_le_of_le_one_right h.1 k.2).trans_lt h.2)
lemma aweightPos (h:x ∈ Ico (0:ℝ) 1):0 < aweight x:=by
  have pos:=Real.sqrt_pos.mpr (gap h)
  have s:Real.sqrt (1-x^2) ≤ 1 :=
    (Real.sqrt_le_sqrt (sub_le_self (1:ℝ) (sq_nonneg x))).trans_eq Real.sqrt_one
  have a:1.2 ≤ 1.2/Real.sqrt (1-x^2):=by
    rw [le_div_iff₀ pos]
    exact mul_le_of_le_one_right (by norm_num) s
  unfold aweight tail
  nlinarith [h.1,h.2]
lemma majorCt (h:x ∈ Ico (0:ℝ) 1) :
    ContinuousOn (major x) (Icc 0 1):=by
  have rel:ContinuousOn (escape x) (Icc 0 1) :=
    (continuousOn_const.sub continuousOn_id).div
      (continuousOn_const.sub (continuousOn_const.mul continuousOn_id))
      (fun _ t => (den h t).ne')
  have fc:Continuous (fun y => ∫ t in (0:ℝ)..y,P x t) :=
    intervalIntegral.continuous_primitive (pc x).intervalIntegrable _
  exact ((continuousOn_const.mul (Real.continuous_arccos.comp_continuousOn rel)).div_const
    _).sub fc.continuousOn
lemma majorD (h:x ∈ Ico (0:ℝ) 1) (k:y ∈ Ico (0:ℝ) 1) :
    HasDerivAt (major x) (speed x y) y:=by
  have D:=den h (Ico_subset_Icc_self k)
  have X:=gap h
  have Y:=gap k
  have e:1-(escape x y)^2 = ((1-x^2)*(1-y^2))/(1-x*y)^2:=by
    unfold escape
    field_simp
    ring
  have q:0 < 1-(escape x y)^2:=by rw [e]; positivity
  have r:Real.sqrt (1-(escape x y)^2) =
      Real.sqrt (1-x^2)*Real.sqrt (1-y^2)/(1-x*y):=by
    rw [e,Real.sqrt_div (mul_nonneg X.le Y.le),Real.sqrt_mul X.le,Real.sqrt_sq D.le]
  have d:HasDerivAt (escape x) (-(1-x^2)/(1-x*y)^2) y:=by
    convert! ((hasDerivAt_id' y).const_sub x).div
      (((hasDerivAt_id' y).const_mul x).const_sub 1) D.ne' using 1
    ring
  have v:=(Real.hasDerivAt_arccos (by nlinarith:escape x y ≠ -1)
    (by nlinarith:escape x y ≠ 1)).comp y d
  have t:=intervalIntegral.integral_hasDerivAt_right ((pc x).intervalIntegrable 0 y)
    (pc x).aestronglyMeasurable.stronglyMeasurableAtFilter (pc x).continuousAt
  convert! ((v.const_mul 1.2).div_const (Real.sqrt (1-x^2))).sub t using 1
  rw [r]
  unfold speed
  have:=Real.sqrt_pos.mpr X
  have:=Real.sqrt_pos.mpr Y
  field_simp
  ring_nf
  rw [Real.sq_sqrt X.le]
  ring
lemma smallSpeed (h:x ∈ Ico (0:ℝ) 1) (k:y ∈ Ico (0:ℝ) 1) :
    aweight y/(1-x*y) ≤ speed x y:=by
  rw [aweight,sub_div,speed]
  exact sub_le_sub_left (pBound h (Ico_subset_Icc_self k)) _
end Rank
end Tang
end
section
namespace Tang
namespace Rank
lemma fit {b:ℝ} (hb:b ∈ Ioo (0:ℝ) 1) :
    Weight b 1.32 π aweight:=by
  have k:Icc (0:ℝ) b ⊆ Ico 0 1:=fun t ht => ⟨ht.1,ht.2.trans_lt hb.2⟩
  have ct:ContinuousOn aweight (Icc 0 b):=by
    unfold aweight
    exact (continuousOn_const.div ((continuousOn_const.sub (continuousOn_id.pow 2)).sqrt)
      (fun t ht => (Real.sqrt_pos.mpr (gap (k ht))).ne')).sub
      (show Continuous tail by unfold tail; fun_prop).continuousOn
  refine ⟨hb.1,hb.2,by norm_num,ct,fun _ hy => aweightPos (k hy),?_⟩
  intro x hx
  have xc:=k hx
  have nonneg (t:ℝ) (ht:t ∈ Ico (0:ℝ) 1):0 ≤ speed x t :=
    (div_nonneg (aweightPos ht).le (den xc (Ico_subset_Icc_self ht)).le).trans (smallSpeed xc ht)
  have up:MonotoneOn (major x) (Icc 0 1):=by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) (majorCt xc)
    · rw [interior_Icc]
      exact fun z hz => (majorD xc (Ioo_subset_Ico_self hz)).differentiableAt.differentiableWithinAt
    rw [interior_Icc]
    intro y hy
    rw [(majorD xc (Ioo_subset_Ico_self hy)).deriv]
    exact nonneg _ (Ioo_subset_Ico_self hy)
  have div:ContinuousOn (fun y => aweight y/(1-x*y)) (Icc 0 b) :=
    ct.div (continuousOn_const.sub (continuousOn_const.mul continuousOn_id))
      (fun y hy => (den xc (Ico_subset_Icc_self (k hy))).ne')
  have sc:ContinuousOn (speed x) (Icc 0 b):=by
    unfold speed
    exact ((continuousOn_const.div ((continuousOn_const.sub (continuousOn_id.pow 2)).sqrt)
      (fun t ht => (Real.sqrt_pos.mpr (gap (k ht))).ne')).div
      (continuousOn_const.sub (continuousOn_const.mul continuousOn_id))
      (fun y hy => (den xc (Ico_subset_Icc_self (k hy))).ne')).sub (pc x).continuousOn
  have inc:=intervalIntegral.integral_mono_on (μ:=volume) hb.1.le
    (div.intervalIntegrable_of_Icc hb.1.le) (sc.intervalIntegrable_of_Icc hb.1.le)
    (fun t ht => smallSpeed xc (k ht))
  have deriv (t:ℝ) (ht:t ∈ uIcc (0:ℝ) b):HasDerivAt (major x) (speed x t) t :=
    majorD xc (k (by rwa [uIcc_of_le hb.1.le] at ht))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt deriv
    (sc.intervalIntegrable_of_Icc hb.1.le)] at inc
  have cap:=inc.trans
    (sub_le_sub_right (up ⟨hb.1.le,hb.2.le⟩ (right_mem_Icc.mpr zero_le_one) hb.2.le) _)
  have x1:escape x 1 = -1:=by
    unfold escape
    rw [mul_one,div_eq_iff (sub_pos.mpr xc.2).ne']
    ring
  have x0:escape x 0 = x:=by simp [escape]
  have a0:aweight 0 = 1:=by norm_num [aweight,tail]
  unfold major at cap
  rw [x1,x0,Real.arccos_neg_one,pInt,intervalIntegral.integral_same,sub_zero] at cap
  rw [sample,mul_zero,sub_zero,div_one,a0,mul_one]
  apply (add_le_add cap le_rfl).trans
  have g:=Real.sqrt_pos.mpr (gap xc)
  have Z:=angle (Ico_subset_Icc_self xc)
  have P:=majorant (Ico_subset_Icc_self xc)
  unfold aweight
  field_simp
  nlinarith [mul_le_mul_of_nonneg_right P g.le]
end Rank
end Tang
end
section
namespace Tang
variable {p:ℂ[X]} {U:Set ℂ} {F G:ℂ → ℂ} {L:ℝ}
lemma Full.perimeter (C:Full p U F G) (hp:0 < p.natDegree)
    (hL:Erdos1041.length (frontier U) ≤ ENNReal.ofReal L) (pos:0 ≤ L)
    {z:ℂ} (hz:z ∈ closedBall (0:ℂ) 1) :
    ‖F z - F 0‖ + 1.32 * ‖deriv F 0‖ ≤ L / 2:=by
  let q:=L/2 - 1.32*‖deriv F 0‖
  have e:π*(L/(2*π)) = L/2:=by field_simp
  have ge:0 ≤ q:=by
    have v:=C.displace hp hL pos (Rank.fit (b:=1/2) (by norm_num)) Real.pi_pos.le
      (u:=1) (norm_one.le)
    simp only [e,norm_one,one_mul] at v
    exact (norm_nonneg _).trans v
  have step (b:ℝ) (hb:b ∈ Ioo (0:ℝ) 1):‖F (z*b) - F 0‖ ≤ q:=by
    have le:=mem_closedBall_zero_iff.mp hz
    have t:=C.displace hp hL pos (Rank.fit hb) Real.pi_pos.le le
    rw [e] at t
    exact t.trans (mul_le_of_le_one_left ge le)
  have cone:∀ᶠ b in 𝓝[<] (1:ℝ),b ∈ Ioo (0:ℝ) 1:=Ioo_mem_nhdsLT zero_lt_one
  have cv:Tendsto (fun b:ℝ => z*b) (𝓝[<] 1) (𝓝[closedBall (0:ℂ) 1] z):=by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · simpa using! ((continuous_const.mul Complex.continuous_ofReal :
        Continuous (fun b:ℝ => z*b)).continuousWithinAt (x:=1) (s:=Iio 1)).tendsto
    filter_upwards [cone] with b hb
    rw [mem_closedBall_zero_iff,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hb.1]
    exact (mul_le_of_le_one_left hb.1.le (mem_closedBall_zero_iff.mp hz)).trans hb.2.le
  exact le_sub_iff_add_le.mp (le_of_tendsto
    (((C.cont z hz).tendsto.comp cv).sub_const (F 0)).norm (cone.mono step))
lemma Full.costToZero (C:Full p U F G) (hp:0 < p.natDegree)
    (hL:Erdos1041.length (frontier U) ≤ ENNReal.ofReal L) (pos:0 ≤ L)
    (h0:(0:ℂ) ∈ closure U) :
    ‖F 0‖ + 1.32 * ‖deriv F 0‖ ≤ L / 2:=by
  have src:F '' ball (0:ℂ) 1 = U :=
    Set.Subset.antisymm C.fmap.image_subset (fun y hy => ⟨G y,C.gmap hy,C.fg hy⟩)
  have sub:closure U ⊆ F '' closedBall (0:ℂ) 1 :=
    closure_minimal (src.ge.trans (image_mono ball_subset_closedBall))
      ((isCompact_closedBall _ _).image_of_continuousOn C.cont).isClosed
  obtain ⟨z,hz,ez⟩:=sub h0
  simpa only [ez,zero_sub,norm_neg] using C.perimeter hp hL pos hz
end Tang
end
section
namespace Tang
open Pulse
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/89dcb9557f66fad3a4939dee43b144a16acdf7b1/proofs/Erdos1044.erdos_1044.variants.fixed_degree_of_le_two.lean#L375-L381 (via LTS Wiki)
lemma factors {f:ℂ[X]} {n:ℕ} (hf:Erdos1044.IsAdmissible f)
    (hdeg:f.natDegree = n) :
    ∃ z:Fin n → ℂ,(∀ i,‖z i‖ ≤ 1) ∧ f = ∏ i,(X - C (z i)):=by
  obtain ⟨m,-,z,hz,rfl⟩:=hf
  have:m = n:=by rw [← hdeg,natDegree_finsetProd_X_sub_C_eq_card]; simp
  subst this
  exact ⟨z,hz,rfl⟩
variable {p:ℂ[X]} {a:ℂ} {n:ℕ}
structure Short (n:ℕ) (p:ℂ[X]) (a:ℂ):Prop where
  high:8 ≤ n
  good:IsAdmissible p
  deg:p.natDegree = n
  root:p.eval a = 0
  central:(0:ℂ) ∈ closure (region p a)
  len:Erdos1041.length (frontier (region p a)) < maxBoundaryLength (X ^ n - 1)
namespace Short
lemma degPos (h:Short n p a):0 < p.natDegree:=by rw [h.deg]; have:=h.high; omega
lemma small (h:Short n p a):‖p.eval a‖ < 1:=by simp [h.root]
lemma budget8 (h:Short n p a) :
    Erdos1041.length (frontier (region p a)) ≤ ENNReal.ofReal (2+2.93/n) :=
  (h.len.trans (bound8 h.high)).le
lemma near (h:Short n p a) :
    Real.tanh (width n)^n ≤ ‖p.eval 0‖:=by
  have N:(8:ℝ) ≤ n:=by exact_mod_cast h.high
  by_cases sm:‖p.eval 0‖ < 1
  · have sub:region p a ⊆ {z | ‖p.eval z‖ < 1}:=connectedComponentIn_subset _ _
    have con:IsPreconnected (region p a):=isPreconnected_connectedComponentIn
    have part:IsPreconnected (closure (region p a) ∩ {z | ‖p.eval z‖ < 1}) :=
      con.subset_closure (fun x hx => ⟨subset_closure hx,sub hx⟩) inter_subset_left
    have z:(0:ℂ) ∈ region p a :=
      part.subset_connectedComponentIn ⟨subset_closure (mem_connectedComponentIn h.small),
        h.small⟩ inter_subset_right ⟨h.central,sm⟩
    obtain ⟨F,G,c,e⟩:=fullExists h.degPos h.good h.small 0 z
    obtain ⟨r,rh,rp⟩:=factors h.good h.deg
    exact c.rootBarrier h.degPos e r rh rp h.budget8 (by positivity)
      (chosen N) (scorePos N) (tight N)
  exact (pow_le_one₀ (tanhPos (low N)).le (Real.tanh_lt_one _).le).trans (le_of_not_gt sm)
lemma near8 (h:Short n p a):1 - 0.016/(n:ℝ) < ‖p.eval 0‖:=by
  have N:(8:ℝ) ≤ n:=by exact_mod_cast h.high
  exact (powerLower N (switch8 N)).trans_le h.near
lemma near16 (h:Short n p a) (hi:16 ≤ n) :
    1 - 0.00015/(n:ℝ) < ‖p.eval 0‖:=by
  have N:(16:ℝ) ≤ n:=by exact_mod_cast hi
  exact (powerLower (n:=n) (by linarith) (switch16 N)).trans_le h.near
lemma point (h:Short n p a) {x:ℂ} (e:p.eval x = 0) :
    ‖p.eval 0‖ ≤ ‖x‖:=by
  obtain ⟨r,rh,rp⟩:=factors h.good h.deg
  rw [rp,eval_prod] at e
  obtain ⟨i,_,ri⟩:=Finset.prod_eq_zero_iff.mp e
  rw [eval_sub,eval_X,eval_C,sub_eq_zero] at ri
  rw [ri,rp,eval_prod,norm_prod]
  simp only [eval_sub,eval_X,eval_C,zero_sub,norm_neg]
  exact oneFactor (fun j => norm_nonneg (r j)) rh i
lemma pressure8 (h:Short n p a) {F G:ℂ → ℂ} (c:Full p (region p a) F G)
    (e:p.eval (F 0) = 0):(n:ℝ)*‖deriv F 0‖ < 1.123:=by
  have N:(8:ℝ) ≤ n:=by exact_mod_cast h.high
  have n0:(0:ℝ) < n:=by linarith
  have one:=(h.near8.trans_le (h.point e))
  have two:=c.costToZero h.degPos h.budget8 (by positivity) h.central
  field_simp at one two
  linarith
lemma pressure16 (h:Short n p a) (hi:16 ≤ n)
    {F G:ℂ → ℂ} (c:Full p (region p a) F G)
    (e:p.eval (F 0) = 0):(n:ℝ)*‖deriv F 0‖ < 1.080:=by
  have N:(16:ℝ) ≤ n:=by exact_mod_cast hi
  have n0:(0:ℝ) < n:=by linarith
  have one:=((h.near16 hi).trans_le (h.point e))
  have two:=c.costToZero h.degPos (h.len.trans (bound16 hi)).le (by positivity) h.central
  field_simp at one two
  linarith
end Short
end Tang
end
section
namespace Tang
namespace Distortion
noncomputable def right (f:ℂ → ℂ) (z:ℂ):=z*deriv f z
noncomputable def left (f:ℂ → ℂ) (z:ℂ):=2*f z-right f z
variable {f:ℂ → ℂ}
lemma prodD (h:AnalyticAt ℂ f 0) (n:ℕ) :
    iteratedDeriv (n+1) (fun z => z * f z) 0 = ((n+1:ℕ):ℂ) * iteratedDeriv n f 0:=by
  rw [iteratedDeriv_fun_mul (f:=fun z:ℂ => z) (g:=f)
    contDiffAt_id h.contDiffAt,Finset.sum_eq_single_of_mem 1
      (Finset.mem_range.mpr (by omega))]
  · simp [iteratedDeriv_fun_id_zero]
  intro j _ e
  simp [iteratedDeriv_fun_id_zero,e]
lemma rightCoeff (h:AnalyticAt ℂ f 0) (n:ℕ) :
    coeff (right f) n = (n:ℂ)*coeff f n:=by
  cases n with
  | zero => simp [coeff,right]
  | succ j =>
    unfold coeff right
    rw [prodD h.deriv,iteratedDeriv_succ' (n:=j) (f:=f),mul_div_assoc]
lemma leftCoeff (h:AnalyticAt ℂ f 0) (n:ℕ) :
    coeff (left f) n = (2-(n:ℂ))*coeff f n:=by
  have ca:AnalyticAt ℂ (right f) 0:=analyticAt_id.mul h.deriv
  have cb:AnalyticAt ℂ (fun z => 2*f z) 0:=analyticAt_const.mul h
  have e:coeff (left f) n = 2*coeff f n - coeff (right f) n:=by
    unfold coeff left
    rw [iteratedDeriv_fun_sub cb.contDiffAt ca.contDiffAt,iteratedDeriv_const_mul_field]
    ring
  rw [e,rightCoeff h]
  ring
lemma rightAnalytic (h:AnalyticOnNhd ℂ f (ball 0 1)) :
    AnalyticOnNhd ℂ (right f) (ball 0 1):=analyticOnNhd_id.mul h.deriv
lemma leftAnalytic (h:AnalyticOnNhd ℂ f (ball 0 1)) :
    AnalyticOnNhd ℂ (left f) (ball 0 1) :=
  (analyticOnNhd_const.mul h).sub (rightAnalytic h)
end Distortion
end Tang
end
end
section
/- # Weighted boundary flux
Original complex-analytic method credited to Wikström (arXiv:2610.34580) in the source. -/
namespace Tang
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5f450bd13c452f4981ea900636e8b2da5e4f63fd/proofs/Bloch.univalentBlochConstant_lower_bound.lean#L29-L138 (via LTS Wiki)
section
open MeasureTheory Set Complex Module
open scoped Interval ComplexConjugate
namespace GrunskyArea
abbrev Plane:=ℝ × ℝ
private theorem det_cols (L:Plane →L[ℝ] Plane) :
    L.toLinearMap.det = (L (1,0)).1 * (L (0,1)).2 - (L (0,1)).1 * (L (1,0)).2:=by
  let B:=Basis.finTwoProd ℝ
  rw [← LinearMap.det_toMatrix B]
  have hM:LinearMap.toMatrix B B L.toLinearMap =
      !![(L (1,0)).1,(L (0,1)).1; (L (1,0)).2,(L (0,1)).2]:=by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [LinearMap.toMatrix_apply,B,Basis.finTwoProd_zero,Basis.finTwoProd_one,
        Basis.coe_finTwoProd_repr]
  rw [hM,Matrix.det_fin_two]
  simp
theorem det_eq_flux (L:Plane →L[ℝ] Plane) {u v:ℂ}
    (hu:L (1,0) = (u.re,u.im)) (hv:L (0,1) = (v.re,v.im)) :
    L.toLinearMap.det = (conj u * v).im:=by
  rw [det_cols,hu,hv]
  simp only [Complex.mul_im,Complex.conj_re,Complex.conj_im]
  ring
theorem chart_integral_le (f g:Plane → Plane) (df dg:Plane → Plane →L[ℝ] Plane)
    (w:Plane → ℝ) (a b c d e k l m:ℝ)
    (ha:a ≤ b) (hc:c ≤ d) (he:e ≤ k) (hl:l ≤ m)
    (hfi:InjOn f (uIoc a b ×ˢ uIoc c d)) (hgi:InjOn g (uIoc e k ×ˢ uIoc l m))
    (hf':∀ x ∈ uIoc a b ×ˢ uIoc c d,HasFDerivAt f (df x) x)
    (hg':∀ x ∈ uIoc e k ×ˢ uIoc l m,HasFDerivAt g (dg x) x)
    (hsub:f '' (uIoc a b ×ˢ uIoc c d) ⊆ g '' (uIoc e k ×ˢ uIoc l m))
    (hg:ContinuousOn g (uIcc e k ×ˢ uIcc l m)) (hw:Continuous w)
    (hw0:∀ x,0 ≤ w x) :
    (∫ t in a..b,∫ θ in c..d,|(df (t,θ)).toLinearMap.det| * w (f (t,θ))) ≤
      (∫ t in e..k,∫ θ in l..m,|(dg (t,θ)).toLinearMap.det| * w (g (t,θ))):=by
  let S:=uIoc a b ×ˢ uIoc c d
  let T:=uIoc e k ×ˢ uIoc l m
  have hST:(g '' T) ⊆ g '' (uIcc e k ×ˢ uIcc l m) :=
    Set.image_mono (Set.prod_mono uIoc_subset_uIcc uIoc_subset_uIcc)
  have hK:IsCompact (g '' (uIcc e k ×ˢ uIcc l m)) :=
    (isCompact_uIcc.prod isCompact_uIcc).image_of_continuousOn hg
  have hgInt:IntegrableOn w (g '' T) volume :=
    (hw.continuousOn.integrableOn_compact hK).mono_set hST
  have hfInt:IntegrableOn w (f '' S) volume:=hgInt.mono_set hsub
  have hcomp:(∫ z in f '' S,w z) ≤ (∫ z in g '' T,w z) :=
    setIntegral_mono_set hgInt (Filter.Eventually.of_forall hw0)
      (Filter.Eventually.of_forall hsub)
  have hS:MeasurableSet S:=measurableSet_uIoc.prod measurableSet_uIoc
  have hT:MeasurableSet T:=measurableSet_uIoc.prod measurableSet_uIoc
  have hfW:∀ x ∈ S,HasFDerivWithinAt f (df x) S x :=
    fun x hx => (hf' x hx).hasFDerivWithinAt
  have hgW:∀ x ∈ T,HasFDerivWithinAt g (dg x) T x :=
    fun x hx => (hg' x hx).hasFDerivWithinAt
  rw [integral_image_eq_integral_abs_det_fderiv_smul volume hS hfW hfi,
    integral_image_eq_integral_abs_det_fderiv_smul volume hT hgW hgi] at hcomp
  have hfD:=(integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume hS hfW hfi w).1 hfInt
  have hgD:=(integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume hT hgW hgi w).1 hgInt
  simp only [S,T,Measure.volume_eq_prod] at hcomp hfD hgD
  rw [setIntegral_prod _ hfD,setIntegral_prod _ hgD,
    uIoc_of_le ha,uIoc_of_le hc,uIoc_of_le he,uIoc_of_le hl] at hcomp
  simpa only [intervalIntegral.integral_of_le ha,intervalIntegral.integral_of_le hc,
    intervalIntegral.integral_of_le he,intervalIntegral.integral_of_le hl,smul_eq_mul] using hcomp
theorem derivative_in_coordinates (F:Plane → ℂ) (p:Plane) {u v:ℂ}
    (hF:DifferentiableAt ℝ F p)
    (hu:HasDerivAt (fun t => F (t,p.2)) u p.1)
    (hv:HasDerivAt (fun θ => F (p.1,θ)) v p.2) :
    ∃ D:Plane →L[ℝ] Plane,
      HasFDerivAt (fun x => Complex.equivRealProdCLM (F x)) D p ∧
      D.toLinearMap.det = (conj u * v).im:=by
  let L:=fderiv ℝ F p
  have hL:HasFDerivAt F L p:=hF.hasFDerivAt
  have hr:HasDerivAt (fun t:ℝ => (t,p.2)) (1,0) p.1 :=
    (hasDerivAt_id _).prodMk (hasDerivAt_const _ _)
  have ha:HasDerivAt (fun θ:ℝ => (p.1,θ)) (0,1) p.2 :=
    (hasDerivAt_const _ _).prodMk (hasDerivAt_id _)
  have hu':L (1,0) = u:=by
    have ht:HasDerivAt (fun t:ℝ => F (t,p.2)) (L (1,0)) p.1 :=
      hL.comp_hasDerivAt p.1 hr
    exact ht.deriv.symm.trans hu.deriv
  have hv':L (0,1) = v:=by
    have ht:HasDerivAt (fun θ:ℝ => F (p.1,θ)) (L (0,1)) p.2 :=
      hL.comp_hasDerivAt p.2 ha
    exact ht.deriv.symm.trans hv.deriv
  let D:=Complex.equivRealProdCLM.toContinuousLinearMap.comp L
  have hD:HasFDerivAt (fun x => Complex.equivRealProdCLM (F x)) D p :=
    Complex.equivRealProdCLM.toContinuousLinearMap.hasFDerivAt.comp p hL
  refine ⟨D,hD,?_⟩
  apply det_eq_flux D
  · change Complex.equivRealProdCLM (L (1,0)) = (u.re,u.im)
    rw [hu']
    rfl
  · change Complex.equivRealProdCLM (L (0,1)) = (v.re,v.im)
    rw [hv']
    rfl
end GrunskyArea
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5f450bd13c452f4981ea900636e8b2da5e4f63fd/proofs/Bloch.univalentBlochConstant_lower_bound.lean#L140-L420 (via LTS Wiki)
open Set Complex Metric
namespace GrunskyStar
noncomputable section
def direction (z:ℂ):ℂ:=z / (‖z‖:ℂ)
def radial (γ:ℝ → ℂ) (p:ℝ × ℝ):ℂ:=(p.1:ℂ) * γ p.2
theorem norm_direction {z:ℂ} (hz:z ≠ 0):‖direction z‖ = 1:=by
  rw [direction,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg z)]
  exact div_self (ne_of_gt (norm_pos_iff.mpr hz))
theorem direction_mul_pos (z:ℂ) {s:ℝ} (hs:0 < s) :
    direction ((s:ℂ) * z) = direction z:=by
  by_cases hz:z = 0
  · simp [hz,direction]
  simp only [direction,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hs,
    Complex.ofReal_mul]
  exact mul_div_mul_left _ _ (Complex.ofReal_ne_zero.mpr hs.ne')
theorem norm_circle_factor {z:ℂ} {ρ:ℝ} {t:ℝ}
    (hz:z = (ρ:ℂ) * circleMap 0 1 t) (hρ:0 < ρ) :
    ‖z‖ = ρ:=by
  rw [hz,norm_mul,norm_circleMap_zero,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos hρ,abs_one,mul_one]
theorem direction_circle_factor {z:ℂ} {ρ t:ℝ}
    (hz:z = (ρ:ℂ) * circleMap 0 1 t) (hρ:0 < ρ) :
    direction z = circleMap 0 1 t:=by
  rw [direction,norm_circle_factor hz hρ,hz]
  exact mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr hρ.ne')
theorem direction_inj (γ:ℝ → ℂ) (ρ φ:ℝ → ℝ) {a b:ℝ} (hab:a ≤ b)
    (hρ:∀ t ∈ Ioc a b,0 < ρ t)
    (hγ:∀ t ∈ Ioc a b,γ t = (ρ t:ℂ) * circleMap 0 1 (φ t))
    (hmono:StrictMonoOn φ (Icc a b)) (hend:φ b = φ a + 2*Real.pi) :
    InjOn (direction ∘ γ) (Ioc a b):=by
  intro x hx y hy hxy
  have hx':φ x ∈ uIoc (φ a) (φ b):=by
    rw [uIoc_of_le (hmono.monotoneOn (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab)]
    exact hmono.mapsTo_Ioc hx
  have hy':φ y ∈ uIoc (φ a) (φ b):=by
    rw [uIoc_of_le (hmono.monotoneOn (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab)]
    exact hmono.mapsTo_Ioc hy
  have hd:|φ a - φ b| ≤ 2*Real.pi:=by
    rw [hend,show φ a - (φ a + 2 * Real.pi) = -(2*Real.pi) by ring,
      abs_neg,abs_of_nonneg (by positivity)]
  apply hmono.injOn (Ioc_subset_Icc_self hx) (Ioc_subset_Icc_self hy)
  apply injOn_circleMap_of_abs_sub_le (by norm_num:(1:ℝ) ≠ 0) hd hx' hy'
  simpa only [Function.comp_apply,direction_circle_factor (hγ x hx) (hρ x hx),
    direction_circle_factor (hγ y hy) (hρ y hy)] using hxy
theorem radial_inj (γ:ℝ → ℂ) {a b:ℝ}
    (hnz:∀ t ∈ Ioc a b,γ t ≠ 0) (hdir:InjOn (direction ∘ γ) (Ioc a b)) :
    InjOn (radial γ) (Ioc 0 1 ×ˢ Ioc a b):=by
  intro x hx y hy heq
  have hangle:x.2 = y.2:=by
    apply hdir hx.2 hy.2
    have he:=congrArg direction heq
    simpa only [radial,Function.comp_apply,direction_mul_pos _ hx.1.1,
      direction_mul_pos _ hy.1.1] using he
  refine Prod.ext ?_ hangle
  apply Complex.ofReal_injective
  rw [radial,radial,hangle] at heq
  exact mul_right_cancel₀ (hnz y.2 hy.2) heq
private theorem circleMap_angle_mod (s θ:ℝ) :
    circleMap 0 1 (toIocMod Real.two_pi_pos s θ) = circleMap 0 1 θ:=by
  rw [circleMap_eq_circleMap_iff 0 (by norm_num:(1:ℝ) ≠ 0)]
  refine ⟨-toIocDiv Real.two_pi_pos s θ,?_⟩
  simp only [toIocMod,zsmul_eq_mul,Complex.ofReal_sub,Complex.ofReal_mul,
    Complex.ofReal_intCast,Complex.ofReal_ofNat,Int.cast_neg]
  ring
theorem exists_radial (γ:ℝ → ℂ) (ρ φ:ℝ → ℝ) {a b:ℝ} (hab:a ≤ b)
    (hρ:∀ t ∈ Ioc a b,0 < ρ t)
    (hγ:∀ t ∈ Ioc a b,γ t = (ρ t:ℂ) * circleMap 0 1 (φ t))
    (hc:ContinuousOn φ (Icc a b)) (hend:φ b = φ a + 2*Real.pi)
    {z:ℂ} (_hz:z ≠ 0) :
    ∃ t ∈ Ioc a b,z = ((‖z‖ / ‖γ t‖:ℝ):ℂ) * γ t:=by
  let α:=toIocMod Real.two_pi_pos (φ a) z.arg
  have hα:α ∈ Ioc (φ a) (φ b):=by
    rw [hend]
    exact toIocMod_mem_Ioc Real.two_pi_pos _ _
  obtain ⟨t,ht,htα⟩:=intermediate_value_Icc hab hc (Ioc_subset_Icc_self hα)
  have ht':t ∈ Ioc a b:=⟨by
    refine lt_of_le_of_ne ht.1 ?_
    intro he
    exact (ne_of_lt hα.1) (he ▸ htα),ht.2⟩
  have hθ:circleMap 0 1 (φ t) = circleMap 0 1 z.arg:=by
    rw [htα]
    exact circleMap_angle_mod _ _
  refine ⟨t,ht',?_⟩
  rw [norm_circle_factor (hγ t ht') (hρ t ht'),hγ t ht',← mul_assoc,
    ← Complex.ofReal_mul,div_mul_cancel₀ _ (hρ t ht').ne',hθ,circleMap_zero]
  simpa only [Complex.ofReal_one,one_mul] using (Complex.norm_mul_exp_arg_mul_I z).symm
private theorem angle_to_Ioc {γ:ℝ → ℂ} {a b t:ℝ} (hab:a < b)
    (hends:γ a = γ b) (ht:t ∈ Icc a b):∃ u ∈ Ioc a b,γ u = γ t:=by
  by_cases h:t = a
  · subst t
    exact ⟨b,⟨hab,le_rfl⟩,hends.symm⟩
  · exact ⟨t,⟨lt_of_le_of_ne ht.1 (Ne.symm h),ht.2⟩,rfl⟩
theorem subset_radial_of_preconnected (γ:ℝ → ℂ) {a b m B:ℝ} (hab:a < b)
    (hcont:Continuous γ) (hends:γ a = γ b)
    (hm:0 < m) (hlower:∀ t ∈ Ioc a b,m ≤ ‖γ t‖)
    (hdir:InjOn (direction ∘ γ) (Ioc a b))
    (hrays:∀ z:ℂ,z ≠ 0 → ∃ t ∈ Ioc a b,z = ((‖z‖ / ‖γ t‖:ℝ):ℂ) * γ t)
    (S:Set ℂ) (hconn:IsPreconnected S) (h0:0 ∉ S) (hB:∀ z ∈ S,‖z‖ ≤ B)
    (hboundary:Disjoint S (γ '' Icc a b))
    (hinside:∃ z ∈ S,‖z‖ < m) :
    S ⊆ radial γ '' (Ioc 0 1 ×ˢ Ioc a b):=by
  let M:=max 1 (B/m)
  let Inner:=radial γ '' (Icc 0 1 ×ˢ Icc a b)
  let Outer:=radial γ '' (Icc 1 M ×ˢ Icc a b)
  have hRadCont:Continuous (radial γ):=by
    unfold radial
    fun_prop
  have hI:IsClosed Inner:=(isCompact_Icc.prod isCompact_Icc).image hRadCont |>.isClosed
  have hO:IsClosed Outer:=(isCompact_Icc.prod isCompact_Icc).image hRadCont |>.isClosed
  have hcover:S ⊆ Inner ∪ Outer:=by
    intro z hz
    have hz0:z ≠ 0:=fun h => h0 (h ▸ hz)
    obtain ⟨t,ht,hzrep⟩:=hrays z hz0
    have hn:0 < ‖γ t‖:=hm.trans_le (hlower t ht)
    let q:=‖z‖ / ‖γ t‖
    have hq:0 < q:=div_pos (norm_pos_iff.mpr hz0) hn
    rcases le_or_gt q 1 with h | h
    · exact Or.inl ⟨(q,t),⟨⟨hq.le,h⟩,Ioc_subset_Icc_self ht⟩,hzrep.symm⟩
    · have hqB:q ≤ M :=
        (div_le_div_of_nonneg_left (norm_nonneg _) hm (hlower t ht)).trans
          ((div_le_div_of_nonneg_right (hB z hz) hm.le).trans (le_max_right _ _))
      exact Or.inr ⟨(q,t),⟨⟨h.le,hqB⟩,Ioc_subset_Icc_self ht⟩,hzrep.symm⟩
  have huniq {s t x y:ℝ} (hs:0 < s) (ht:0 < t) (hx:x ∈ Ioc a b) (hy:y ∈ Ioc a b)
      (h:(s:ℂ) * γ x = (t:ℂ) * γ y):s = t ∧ x = y:=by
    have hxy:x = y:=by
      apply hdir hx hy
      simpa only [Function.comp_apply,direction_mul_pos _ hs,direction_mul_pos _ ht]
        using congrArg direction h
    subst y
    have hnz:γ x ≠ 0:=norm_pos_iff.mp (hm.trans_le (hlower x hx))
    exact ⟨Complex.ofReal_injective (mul_right_cancel₀ hnz h),rfl⟩
  have hcross:S ∩ (Inner ∩ Outer) = ∅:=by
    apply eq_empty_iff_forall_notMem.mpr
    rintro z ⟨hz,⟨⟨s,x⟩,⟨hs,hx⟩,he⟩,⟨t,y⟩,⟨ht,hy⟩,hf⟩
    obtain ⟨x',hx',hxEq⟩:=angle_to_Ioc hab hends hx
    obtain ⟨y',hy',hyEq⟩:=angle_to_Ioc hab hends hy
    change (s:ℂ)*γ x = z at he
    change (t:ℂ)*γ y = z at hf
    rw [← hxEq] at he
    rw [← hyEq] at hf
    have hspos:0 < s:=by
      refine lt_of_le_of_ne hs.1 ?_
      intro hzero
      have hzEq:(0:ℂ) = z:=by simpa [← hzero] using he
      exact h0 (hzEq ▸ hz)
    have heq:=(huniq hspos (zero_lt_one.trans_le ht.1) hx' hy' (he.trans hf.symm)).1
    have hs1:s = 1:=le_antisymm hs.2 (heq ▸ ht.1)
    have hγz:γ x' = z:=by simpa [hs1] using he
    exact Set.disjoint_left.mp hboundary hz ⟨x',Ioc_subset_Icc_self hx',hγz⟩
  have hInner:S ⊆ Inner:=by
    rcases (isPreconnected_iff_subset_of_disjoint_closed.mp hconn) Inner Outer hI hO hcover hcross with h | h
    · exact h
    · obtain ⟨z,hz,hsmall⟩:=hinside
      obtain ⟨⟨t,u⟩,⟨ht,hu⟩,he⟩:=h hz
      obtain ⟨u',hu',huEq⟩:=angle_to_Ioc hab hends hu
      change (t:ℂ)*γ u = z at he
      rw [← huEq] at he
      have hnorm:‖z‖ = t * ‖γ u'‖:=by
        rw [← he,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (zero_le_one.trans ht.1)]
      have hle:‖γ u'‖ ≤ t * ‖γ u'‖:=by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right ht.1 (norm_nonneg _)
      exact False.elim ((not_lt_of_ge ((hlower u' hu').trans (hle.trans_eq hnorm.symm))) hsmall)
  intro z hz
  obtain ⟨⟨t,u⟩,⟨ht,hu⟩,he⟩:=hInner hz
  obtain ⟨u',hu',huEq⟩:=angle_to_Ioc hab hends hu
  change (t:ℂ)*γ u = z at he
  rw [← huEq] at he
  have htpos:0 < t:=by
    refine lt_of_le_of_ne ht.1 ?_
    intro hzero
    have hze:(0:ℂ) = z:=by simpa [← hzero] using he
    exact h0 (hze ▸ hz)
  exact ⟨(t,u'),⟨⟨htpos,ht.2⟩,hu'⟩,he⟩
theorem circular_inj (r R a:ℝ) (hr:0 ≤ r) :
    InjOn (fun p:ℝ × ℝ => circleMap 0 p.1 p.2)
      (Ioc r R ×ˢ Ioc a (a+2*Real.pi)):=by
  intro x hx y hy he
  have hx0:0 < x.1:=hr.trans_lt hx.1.1
  have hy0:0 < y.1:=hr.trans_lt hy.1.1
  have hrads:x.1 = y.1:=by
    simpa only [norm_circleMap_zero,abs_of_pos hx0,abs_of_pos hy0] using
      congrArg (fun z:ℂ => ‖z‖) he
  refine Prod.ext hrads ?_
  have hd:|a-(a+2*Real.pi)| ≤ 2*Real.pi:=by
    rw [show a-(a+2*Real.pi) = -(2*Real.pi) by ring,abs_neg,abs_of_nonneg (by positivity)]
  change circleMap 0 x.1 x.2 = circleMap 0 y.1 y.2 at he
  rw [hrads] at he
  have ha:a ≤ a+2*Real.pi:=by linarith [Real.pi_pos]
  exact injOn_circleMap_of_abs_sub_le hy0.ne' hd (by simpa only [uIoc_of_le ha] using hx.2)
    (by simpa only [uIoc_of_le ha] using hy.2) he
theorem annulus_to_radial (h:ℂ → ℂ) (r R a m B:ℝ) (hr:0 < r) (hrR:r < R)
    (hcont:ContinuousOn h {z:ℂ | r ≤ ‖z‖ ∧ ‖z‖ ≤ R})
    (hinj:InjOn h {z:ℂ | r ≤ ‖z‖ ∧ ‖z‖ ≤ R})
    (hnz:∀ z:ℂ,r ≤ ‖z‖ → ‖z‖ ≤ R → h z ≠ 0)
    (hB:∀ z:ℂ,r ≤ ‖z‖ → ‖z‖ ≤ R → ‖h z‖ ≤ B)
    (hm:0 < m) (hw:‖h (circleMap 0 r a)‖ < m)
    (hlo:∀ t ∈ Ioc a (a+2*Real.pi),m ≤ ‖h (circleMap 0 R t)‖)
    (hdir:InjOn (fun t => direction (h (circleMap 0 R t))) (Ioc a (a+2*Real.pi)))
    (hrays:∀ z:ℂ,z ≠ 0 → ∃ t ∈ Ioc a (a+2*Real.pi),
      z = ((‖z‖ / ‖h (circleMap 0 R t)‖:ℝ):ℂ) * h (circleMap 0 R t)) :
    (fun p:ℝ × ℝ => h (circleMap 0 p.1 p.2)) '' (Ioc r R ×ˢ Ioc a (a+2*Real.pi)) ⊆
      radial (fun t => h (circleMap 0 R t)) '' (Ioc 0 1 ×ˢ Ioc a (a+2*Real.pi)):=by
  let b:=a+2*Real.pi
  have hab:a < b:=by dsimp [b]; linarith [Real.pi_pos]
  let γ:=fun t => h (circleMap 0 R t)
  let H:=fun p:ℝ × ℝ => h (circleMap 0 p.1 p.2)
  let D:=Ico r R ×ˢ Icc a b
  let S:=H '' D
  have hR0:0 < R:=hr.trans hrR
  have hcoord (s t:ℝ) (hs:r ≤ s) (hR:s ≤ R) :
      circleMap 0 s t ∈ {z:ℂ | r ≤ ‖z‖ ∧ ‖z‖ ≤ R}:=by
    simpa only [mem_ofPred_eq,norm_circleMap_zero,abs_of_nonneg (hr.le.trans hs)] using
      And.intro hs hR
  have hC:Continuous γ:=by
    apply hcont.comp_continuous
    · unfold circleMap
      fun_prop
    · exact fun t => hcoord R t hrR.le le_rfl
  have hP:γ a = γ b:=congrArg h ((periodic_circleMap 0 R a).symm)
  have hDH:ContinuousOn H D:=by
    change ContinuousOn (h ∘ fun p:ℝ × ℝ => circleMap 0 p.1 p.2) D
    apply hcont.comp
    · apply Continuous.continuousOn
      unfold circleMap
      fun_prop
    · intro p hp
      exact hcoord p.1 p.2 hp.1.1 hp.1.2.le
  have hS:IsPreconnected S:=(isPreconnected_Ico.prod isPreconnected_Icc).image _ hDH
  have hS0:0 ∉ S:=by
    rintro ⟨p,hp,he⟩
    have hc:=hcoord p.1 p.2 hp.1.1 hp.1.2.le
    exact hnz _ hc.1 hc.2 he
  have hSB:∀ z ∈ S,‖z‖ ≤ B:=by
    rintro z ⟨p,hp,rfl⟩
    have hc:=hcoord p.1 p.2 hp.1.1 hp.1.2.le
    exact hB _ hc.1 hc.2
  have hdisj:Disjoint S (γ '' Icc a b):=by
    apply disjoint_left.mpr
    rintro z ⟨p,hp,rfl⟩ ⟨t,_,ht⟩
    have he:=hinj (hcoord R t hrR.le le_rfl) (hcoord p.1 p.2 hp.1.1 hp.1.2.le) ht
    have hrads:R = p.1:=by
      simpa only [norm_circleMap_zero,abs_of_pos hR0,abs_of_nonneg (hr.le.trans hp.1.1)]
        using congrArg (fun w:ℂ => ‖w‖) he
    exact (ne_of_lt hp.1.2) hrads.symm
  have hsmall:∃ z ∈ S,‖z‖ < m :=
    ⟨H (r,a),⟨(r,a),⟨⟨le_rfl,hrR⟩,⟨le_rfl,hab.le⟩⟩,rfl⟩,hw⟩
  have hsub:=subset_radial_of_preconnected γ hab hC hP hm hlo hdir hrays S hS hS0 hSB hdisj hsmall
  rintro z ⟨p,hp,rfl⟩
  by_cases hpR:p.1 = R
  · refine ⟨(1,p.2),⟨⟨zero_lt_one,le_rfl⟩,hp.2⟩,?_⟩
    simp [radial,hpR]
  · exact hsub ⟨p,⟨⟨hp.1.1.le,lt_of_le_of_ne hp.1.2 hpR⟩,Ioc_subset_Icc_self hp.2⟩,rfl⟩
end
end GrunskyStar
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5f450bd13c452f4981ea900636e8b2da5e4f63fd/proofs/Bloch.univalentBlochConstant_lower_bound.lean#L422-L572 (via LTS Wiki)
open Set Filter Complex Metric
open scoped Topology ComplexConjugate
namespace GrunskyOuter
noncomputable section
def probe (R θ:ℝ):ℂ:=circleMap 0 R⁻¹ (-θ)
def outer (u:ℂ → ℂ) (R θ:ℝ):ℂ:=circleMap 0 R θ * u (probe R θ)
def angle (u:ℂ → ℂ) (R θ:ℝ):ℝ:=θ + (Complex.log (u (probe R θ))).im
theorem probe_eq_inv (R θ:ℝ):probe R θ = (circleMap 0 R θ)⁻¹ :=
  (circleMap_zero_inv R θ).symm
theorem probe_periodic (R:ℝ):Function.Periodic (probe R) (2*Real.pi):=by
  intro θ
  unfold probe
  rw [neg_add,← sub_eq_add_neg]
  exact (periodic_circleMap 0 R⁻¹).sub_eq _
theorem angle_period (u:ℂ → ℂ) (R θ:ℝ) :
    angle u R (θ+2*Real.pi) = angle u R θ + 2*Real.pi:=by
  unfold angle
  rw [probe_periodic R θ]
  ring
private theorem probe_deriv (R θ:ℝ) :
    HasDerivAt (probe R) (-(probe R θ * I)) θ:=by
  unfold probe
  simpa only [Function.comp_def,neg_one_smul]
    using (hasDerivAt_circleMap 0 R⁻¹ (-θ)).scomp θ (hasDerivAt_id θ).neg
private theorem local_data (u:ℂ → ℂ) (hu:AnalyticAt ℂ u 0) (h1:u 0 = 1) :
    ∃ ε K:ℝ,0 < ε ∧ 0 < K ∧ ∀ z ∈ ball (0:ℂ) ε,
      AnalyticAt ℂ u z ∧ ‖u z-1‖ < 1/2 ∧ ‖deriv u z‖ < K:=by
  let K:=‖deriv u 0‖+1
  have hK:0 < K:=by positivity
  have hu₁:∀ᶠ z in 𝓝 (0:ℂ),‖u z-1‖ < 1/2:=by
    have hc:ContinuousAt (fun z => ‖u z-1‖) (0:ℂ) :=
      (hu.continuousAt.sub continuousAt_const).norm
    have ht:‖u (0:ℂ)-1‖ < (1:ℝ)/2:=by simp [h1]
    exact hc.eventually (gt_mem_nhds ht)
  have hd₁:∀ᶠ z in 𝓝 (0:ℂ),‖deriv u z‖ < K :=
    hu.deriv.continuousAt.norm.eventually (gt_mem_nhds (by dsimp [K]; linarith))
  obtain ⟨ε,hε,h⟩:=Metric.eventually_nhds_iff_ball.mp
    (hu.eventually_analyticAt.and (hu₁.and hd₁))
  exact ⟨ε,K,hε,hK,h⟩
theorem large_radius_angle (u:ℂ → ℂ) (hu:AnalyticAt ℂ u 0) (h1:u 0 = 1) :
    ∀ᶠ R:ℝ in atTop,0 < R ∧ Differentiable ℝ (angle u R) ∧
      (∀ θ:ℝ,0 < deriv (angle u R) θ) ∧
      (∀ θ:ℝ,R/2 < ‖outer u R θ‖ ∧
        outer u R θ = (‖outer u R θ‖:ℂ) * circleMap 0 1 (angle u R θ)):=by
  obtain ⟨ε,K,hε,hK,hlocal⟩:=local_data u hu h1
  filter_upwards [eventually_gt_atTop ε⁻¹,eventually_gt_atTop (2*K)] with R hRε hRK
  have hR:0 < R:=lt_trans (by positivity) hRK
  have hprobe (θ:ℝ):‖probe R θ‖ = R⁻¹:=by
    simp only [probe,norm_circleMap_zero,abs_of_pos (inv_pos.mpr hR)]
  have hsmall (θ:ℝ):probe R θ ∈ ball (0:ℂ) ε:=by
    rw [mem_ball,dist_zero_right,hprobe]
    exact (inv_lt_comm₀ hR hε).mpr hRε
  have hnorm (θ:ℝ):1/2 < ‖u (probe R θ)‖:=by
    have hn:=norm_sub_norm_le (1:ℂ) (u (probe R θ))
    rw [norm_one,norm_sub_rev] at hn
    linarith [(hlocal _ (hsmall θ)).2.1]
  have hslit (θ:ℝ):u (probe R θ) ∈ slitPlane:=by
    have hn:‖u (probe R θ)-1‖ < 1:=(hlocal _ (hsmall θ)).2.1.trans (by norm_num)
    simpa only [add_sub_cancel] using
      (show 1 + (u (probe R θ)-1) ∈ slitPlane from mem_slitPlane_of_norm_lt_one hn)
  have hderiv (θ:ℝ):HasDerivAt (angle u R)
      (1 + ((-(probe R θ*I)) * deriv u (probe R θ) / u (probe R θ)).im) θ:=by
    have hU:=(hlocal _ (hsmall θ)).1.differentiableAt.hasDerivAt
    have hcomp:HasDerivAt (fun t => u (probe R t))
        ((-(probe R θ*I)) * deriv u (probe R θ)) θ:=by
      simpa [Function.comp_def] using
        ((hU.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt θ (probe_deriv R θ))
    exact (hasDerivAt_id θ).add
      (imCLM.hasFDerivAt.comp_hasDerivAt θ (hcomp.clog_real (hslit θ)))
  refine ⟨hR,fun θ => (hderiv θ).differentiableAt,?_,?_⟩
  · intro θ
    rw [(hderiv θ).deriv]
    have hn :
        ‖(-(probe R θ*I)) * deriv u (probe R θ) / u (probe R θ)‖ < 1:=by
      rw [norm_div,norm_mul,norm_neg,norm_mul,norm_I,mul_one,hprobe,div_lt_one (by linarith [hnorm θ])]
      have hd:=(hlocal _ (hsmall θ)).2.2
      have h₁:R⁻¹ * ‖deriv u (probe R θ)‖ < R⁻¹ * K :=
        mul_lt_mul_of_pos_left hd (inv_pos.mpr hR)
      have h₂:R⁻¹ * K < 1/2:=by
        rw [inv_mul_eq_div,div_lt_iff₀ hR]
        linarith
      exact (h₁.trans h₂).trans (hnorm θ)
    have him:=Complex.abs_im_le_norm
      ((-(probe R θ*I)) * deriv u (probe R θ) / u (probe R θ))
    have hopen:=neg_lt_of_abs_lt (him.trans_lt hn)
    linarith
  · intro θ
    have hN:‖outer u R θ‖ = R*‖u (probe R θ)‖:=by
      rw [outer,norm_mul,norm_circleMap_zero,abs_of_pos hR]
    refine ⟨by rw [hN]; nlinarith only [mul_pos hR (sub_pos.mpr (hnorm θ))],?_⟩
    rw [hN,Complex.ofReal_mul,angle,Complex.log_im]
    calc
      outer u R θ = circleMap 0 R θ *
          ((‖u (probe R θ)‖:ℂ) * exp ((u (probe R θ)).arg * I)) :=
        congrArg (fun z:ℂ => circleMap 0 R θ * z)
          (norm_mul_exp_arg_mul_I (u (probe R θ))).symm
      _ = _:=by
        simp only [circleMap_zero,Complex.ofReal_one,one_mul,Complex.ofReal_add,add_mul,Complex.exp_add]
        ring
private theorem phase_identity (u:ℂ) (r s d:ℝ) (hu:‖u‖ = 1) :
    (conj ((r:ℂ)*u) * ((s:ℂ)*u + (r:ℂ)*(u*I*(d:ℂ)))).im = r^2*d:=by
  have h:conj ((r:ℂ)*u) * ((s:ℂ)*u + (r:ℂ)*(u*I*(d:ℂ))) =
      (conj u*u) * ((r:ℂ)*(s:ℂ) + (r:ℂ)^2*(d:ℂ)*I):=by
    rw [map_mul,Complex.conj_ofReal]
    ring
  rw [h,← normSq_eq_conj_mul_self,normSq_eq_norm_sq,hu,one_pow,Complex.ofReal_one,one_mul]
  simp only [Complex.add_im,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
    Complex.I_re,Complex.I_im,Complex.mul_re,zero_mul,mul_zero,zero_add,add_zero,
    sub_zero,mul_one,← Complex.ofReal_pow]
theorem phase_flux (γ:ℝ → ℂ) (φ:ℝ → ℝ) (θ:ℝ)
    (hγ:DifferentiableAt ℝ γ θ) (hφ:DifferentiableAt ℝ φ θ) (hn:γ θ ≠ 0)
    (hshape:∀ t,γ t = (‖γ t‖:ℂ) * circleMap 0 1 (φ t)) :
    (conj (γ θ) * deriv γ θ).im = ‖γ θ‖^2 * deriv φ θ:=by
  have hr:=(hγ.norm ℂ hn).hasDerivAt
  have hrC:HasDerivAt (fun t => (‖γ t‖:ℂ)) ((deriv (fun t => ‖γ t‖) θ:ℝ):ℂ) θ:=by
    simpa [Function.comp_def] using ofRealCLM.hasFDerivAt.comp_hasDerivAt θ hr
  have hCircle:HasDerivAt (fun t => circleMap 0 1 (φ t))
      (circleMap 0 1 (φ θ) * I * ((deriv φ θ:ℝ):ℂ)) θ:=by
    simpa [Function.comp_def,Complex.real_smul,mul_comm] using
      (hasDerivAt_circleMap 0 1 (φ θ)).scomp θ hφ.hasDerivAt
  have hProd:=hrC.mul hCircle
  have hEq:(fun t => (‖γ t‖:ℂ)*circleMap 0 1 (φ t)) = γ :=
    funext fun t => (hshape t).symm
  change HasDerivAt (fun t => (‖γ t‖:ℂ)*circleMap 0 1 (φ t)) _ θ at hProd
  rw [hEq] at hProd
  rw [hProd.deriv]
  conv_lhs => arg 1; arg 1; rw [hshape θ]
  apply phase_identity
  simp [norm_circleMap_zero]
end
end GrunskyOuter
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5f450bd13c452f4981ea900636e8b2da5e4f63fd/proofs/Bloch.univalentBlochConstant_lower_bound.lean#L574-L802 (via LTS Wiki)
open Filter
open scoped Topology
open Complex
open scoped ComplexConjugate
namespace GrunskyJacobian
theorem flux_eq_det (u v:ℂ) :
    (conj u * v).im = Matrix.det !![u.re,v.re; u.im,v.im]:=by
  simp [Matrix.det_fin_two,Complex.mul_im,sub_eq_add_neg,mul_comm,add_comm]
theorem weighted_flux (g u v:ℂ) (r:ℝ) :
    (conj (g*u) * (g * ((r:ℂ) * v))).im = r * ‖g‖^2 * (conj u * v).im:=by
  have h:conj (g*u) * (g * ((r:ℂ) * v)) =
      ((Complex.normSq g * r:ℝ):ℂ) * (conj u * v):=by
    calc
      _ = (conj g * g) * ((r:ℂ) * (conj u * v)):=by rw [map_mul]; ring
      _ = _:=by rw [← Complex.normSq_eq_conj_mul_self,Complex.ofReal_mul,mul_assoc]
  rw [h,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero,
    Complex.normSq_eq_norm_sq,mul_comm (‖g‖^2) r]
end GrunskyJacobian
open Complex MeasureTheory intervalIntegral Set
namespace GrunskyFlux
def flux (z w:ℂ):ℝ:=(conj z * w).im
theorem flux_deriv {f g:ℝ → ℂ} {f' g':ℂ} {x:ℝ}
    (hf:HasDerivAt f f' x) (hg:HasDerivAt g g' x) :
    HasDerivAt (fun t => flux (f t) (g t))
      ((conj f' * g x + conj (f x) * g').im) x:=by
  have hconj:HasDerivAt (fun t => conj (f t)) (conj f') x :=
    conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt x hf
  exact imCLM.hasFDerivAt.comp_hasDerivAt x (hconj.mul hg)
private theorem flux_difference (z u v w:ℂ) :
    (conj u * v + conj z * w).im = 2 * flux u v + (conj v * u + conj z * w).im:=by
  simp only [flux,add_im,mul_im,conj_im,conj_re]
  ring
theorem boundary_flux (F U V W:ℝ → ℝ → ℂ) {r R a b:ℝ}
    (hF:Continuous F.uncurry) (hU:Continuous U.uncurry)
    (hV:Continuous V.uncurry) (hW:Continuous W.uncurry)
    (hrF:∀ t ∈ uIcc r R,∀ θ ∈ uIcc a b,
      HasDerivAt (fun x => F x θ) (U t θ) t)
    (hrV:∀ t ∈ uIcc r R,∀ θ ∈ uIcc a b,
      HasDerivAt (fun x => V x θ) (W t θ) t)
    (haF:∀ t ∈ uIcc r R,∀ θ ∈ uIcc a b,
      HasDerivAt (F t) (V t θ) θ)
    (haU:∀ t ∈ uIcc r R,∀ θ ∈ uIcc a b,
      HasDerivAt (U t) (W t θ) θ)
    (hper:∀ t ∈ uIcc r R,flux (F t a) (U t a) = flux (F t b) (U t b)) :
    (∫ θ in a..b,flux (F R θ) (V R θ) - flux (F r θ) (V r θ)) =
      (∫ θ in a..b,∫ t in r..R,2 * flux (U t θ) (V t θ)):=by
  let rad (θ t:ℝ):=(conj (U t θ) * V t θ + conj (F t θ) * W t θ).im
  let ang (θ t:ℝ):=(conj (V t θ) * U t θ + conj (F t θ) * W t θ).im
  let jac (θ t:ℝ):=2 * flux (U t θ) (V t θ)
  have hFc:Continuous fun p:ℝ × ℝ => F p.2 p.1 :=
    hF.comp (continuous_snd.prodMk continuous_fst)
  have hUc:Continuous fun p:ℝ × ℝ => U p.2 p.1 :=
    hU.comp (continuous_snd.prodMk continuous_fst)
  have hVc:Continuous fun p:ℝ × ℝ => V p.2 p.1 :=
    hV.comp (continuous_snd.prodMk continuous_fst)
  have hWc:Continuous fun p:ℝ × ℝ => W p.2 p.1 :=
    hW.comp (continuous_snd.prodMk continuous_fst)
  have hr:Continuous rad.uncurry:=by
    dsimp [Function.uncurry,rad]
    fun_prop
  have ha:Continuous ang.uncurry:=by
    dsimp [Function.uncurry,ang]
    fun_prop
  have hj:Continuous jac.uncurry:=by
    dsimp [Function.uncurry,jac,flux]
    fun_prop
  have hr' (θ:ℝ):Continuous (rad θ) :=
    hr.comp (continuous_const.prodMk continuous_id)
  have ha' (θ:ℝ):Continuous (ang θ) :=
    ha.comp (continuous_const.prodMk continuous_id)
  have hj' (θ:ℝ):Continuous (jac θ) :=
    hj.comp (continuous_const.prodMk continuous_id)
  have ha'' (t:ℝ):Continuous (fun θ => ang θ t) :=
    ha.comp (continuous_id.prodMk continuous_const)
  have hRad (θ:ℝ) (hθ:θ ∈ uIcc a b) :
      (∫ t in r..R,rad θ t) =
        flux (F R θ) (V R θ) - flux (F r θ) (V r θ) :=
    integral_eq_sub_of_hasDerivAt
      (fun t ht => flux_deriv (hrF t ht θ hθ) (hrV t ht θ hθ))
      ((hr' θ).intervalIntegrable _ _)
  have hAng (t:ℝ) (ht:t ∈ uIcc r R):(∫ θ in a..b,ang θ t) = 0:=by
    rw [integral_eq_sub_of_hasDerivAt
      (fun θ hθ => flux_deriv (haF t ht θ hθ) (haU t ht θ hθ))
      ((ha'' t).intervalIntegrable _ _)]
    rw [hper t ht,sub_self]
  have hAZ:(∫ θ in a..b,∫ t in r..R,ang θ t) = 0:=by
    have hK:=(isCompact_uIcc (a:=a) (b:=b)).prod (isCompact_uIcc (a:=r) (b:=R))
    have hbox:=ha.continuousOn.integrableOn_compact (μ:=volume) hK
    rw [MeasureTheory.intervalIntegral_intervalIntegral_swap
      (hbox.mono_set (Set.prod_mono uIoc_subset_uIcc uIoc_subset_uIcc))]
    calc
      (∫ t in r..R,∫ θ in a..b,ang θ t) = ∫ t in r..R,(0:ℝ) :=
        intervalIntegral.integral_congr hAng
      _ = 0:=by simp
  have hcombine (θ:ℝ):(∫ t in r..R,rad θ t) =
      (∫ t in r..R,jac θ t) + (∫ t in r..R,ang θ t):=by
    rw [← intervalIntegral.integral_add ((hj' θ).intervalIntegrable _ _)
      ((ha' θ).intervalIntegrable _ _)]
    exact intervalIntegral.integral_congr (fun t _ => flux_difference (F t θ) _ _ _)
  calc
    _ = (∫ θ in a..b,∫ t in r..R,rad θ t) :=
      intervalIntegral.integral_congr (fun θ hθ => (hRad θ hθ).symm)
    _ = (∫ θ in a..b,((∫ t in r..R,jac θ t) + ∫ t in r..R,ang θ t)) :=
      intervalIntegral.integral_congr (fun θ _ => hcombine θ)
    _ = (∫ θ in a..b,∫ t in r..R,jac θ t):=by
      rw [intervalIntegral.integral_add
        ((continuous_parametric_intervalIntegral_of_continuous' hj r R).intervalIntegrable _ _)
        ((continuous_parametric_intervalIntegral_of_continuous' ha r R).intervalIntegrable _ _),
        hAZ,add_zero]
    _ = _:=rfl
private theorem deriv_comp_real {K:ℂ → ℂ} {k:ℂ} {q:ℝ → ℂ} {v:ℂ} {t:ℝ}
    (hK:HasDerivAt K k (q t)) (hq:HasDerivAt q v t) :
    HasDerivAt (fun s => K (q s)) (v*k) t:=by
  simpa [Function.comp_def] using (hK.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t hq
set_option maxHeartbeats 1200000 in
theorem analytic_radial_flux (K:ℂ → ℂ) (γ:ℝ → ℂ) {r R c a b:ℝ}
    (hr:r ≤ R) (hc:c < r) (hγ:Differentiable ℝ γ)
    (hdγ:Continuous (deriv γ)) (hends:γ a = γ b)
    (hK:∀ t:ℝ,c ≤ t → ∀ θ:ℝ,AnalyticAt ℂ K ((t:ℂ)*γ θ)) :
    (∫ θ in a..b,
      flux (K ((R:ℂ)*γ θ)) (deriv K ((R:ℂ)*γ θ) * ((R:ℂ)*deriv γ θ)) -
      flux (K ((r:ℂ)*γ θ)) (deriv K ((r:ℂ)*γ θ) * ((r:ℂ)*deriv γ θ))) =
    (∫ θ in a..b,∫ t in r..R,2*t*‖deriv K ((t:ℂ)*γ θ)‖^2 * flux (γ θ) (deriv γ θ)):=by
  let x (t θ:ℝ):ℂ:=((max c t:ℝ):ℂ)*γ θ
  let F (t θ:ℝ):=K (x t θ)
  let U (t θ:ℝ):=deriv K (x t θ) * γ θ
  let V (t θ:ℝ):=deriv K (x t θ) * (((max c t:ℝ):ℂ) * deriv γ θ)
  let W (t θ:ℝ):=deriv (deriv K) (x t θ) * (((max c t:ℝ):ℂ) * γ θ * deriv γ θ) +
    deriv K (x t θ) * deriv γ θ
  have hγC:Continuous γ:=hγ.continuous
  have hα (t θ:ℝ):AnalyticAt ℂ K (x t θ):=hK (max c t) (le_max_left _ _) θ
  have hx:Continuous x.uncurry:=by
    unfold Function.uncurry x
    fun_prop
  have hFC:Continuous F.uncurry :=
    continuous_iff_continuousAt.mpr fun p =>
      (hα p.1 p.2).continuousAt.comp (f:=x.uncurry) (x:=p) hx.continuousAt
  have hDC:Continuous (fun p:ℝ×ℝ => deriv K (x p.1 p.2)) :=
    continuous_iff_continuousAt.mpr fun p =>
      (hα p.1 p.2).deriv.continuousAt.comp (f:=x.uncurry) (x:=p) hx.continuousAt
  have hDDC:Continuous (fun p:ℝ×ℝ => deriv (deriv K) (x p.1 p.2)) :=
    continuous_iff_continuousAt.mpr fun p =>
      (hα p.1 p.2).deriv.deriv.continuousAt.comp (f:=x.uncurry) (x:=p) hx.continuousAt
  have hUC:Continuous U.uncurry:=by unfold Function.uncurry U; fun_prop
  have hVC:Continuous V.uncurry:=by unfold Function.uncurry V; fun_prop
  have hWC:Continuous W.uncurry:=by unfold Function.uncurry W; fun_prop
  have hcoef (t:ℝ) (ht:c < t) :
      HasDerivAt (fun s:ℝ => ((max c s:ℝ):ℂ)) 1 t:=by
    have he:max c =ᶠ[𝓝 t] (fun s:ℝ => s) :=
      (lt_mem_nhds ht).mono fun s hs => max_eq_right hs.le
    have h1:=he.hasDerivAt_iff.mpr (hasDerivAt_id t)
    simpa [Function.comp_def] using ofRealCLM.hasFDerivAt.comp_hasDerivAt t h1
  have hxr (t θ:ℝ) (ht:c < t):HasDerivAt (fun s => x s θ) (γ θ) t:=by
    simpa only [x,one_mul] using (hcoef t ht).mul_const (γ θ)
  have hxθ (t θ:ℝ) :
      HasDerivAt (x t) (((max c t:ℝ):ℂ)*deriv γ θ) θ :=
    (hγ θ).hasDerivAt.const_mul ((max c t:ℝ):ℂ)
  have htpos (t:ℝ) (ht:t ∈ uIcc r R):c < t:=by
    rw [uIcc_of_le hr] at ht
    exact hc.trans_le ht.1
  have hrF (t:ℝ) (ht:t ∈ uIcc r R) (θ:ℝ) (_:θ ∈ uIcc a b) :
      HasDerivAt (fun s => F s θ) (U t θ) t:=by
    simpa only [F,U,mul_comm] using
      deriv_comp_real (q:=fun s => x s θ) (t:=t) (hα t θ).differentiableAt.hasDerivAt (hxr t θ (htpos t ht))
  have hrV (t:ℝ) (ht:t ∈ uIcc r R) (θ:ℝ) (_:θ ∈ uIcc a b) :
      HasDerivAt (fun s => V s θ) (W t θ) t:=by
    have hd:=deriv_comp_real (q:=fun s => x s θ) (t:=t) (hα t θ).deriv.differentiableAt.hasDerivAt (hxr t θ (htpos t ht))
    have hv:=(hcoef t (htpos t ht)).mul_const (deriv γ θ)
    have heq:γ θ * deriv (deriv K) (x t θ) * (((max c t:ℝ):ℂ) * deriv γ θ) +
        deriv K (x t θ) * (1 * deriv γ θ) = W t θ:=by
      simp only [W,one_mul]
      ring
    rw [← heq]
    exact hd.mul hv
  have haF (t:ℝ) (_:t ∈ uIcc r R) (θ:ℝ) (_:θ ∈ uIcc a b) :
      HasDerivAt (F t) (V t θ) θ:=by
    simpa only [F,V,mul_comm] using
      deriv_comp_real (hα t θ).differentiableAt.hasDerivAt (hxθ t θ)
  have haU (t:ℝ) (_:t ∈ uIcc r R) (θ:ℝ) (_:θ ∈ uIcc a b) :
      HasDerivAt (U t) (W t θ) θ:=by
    have hd:=deriv_comp_real (hα t θ).deriv.differentiableAt.hasDerivAt (hxθ t θ)
    have heq:(((max c t:ℝ):ℂ) * deriv γ θ) * deriv (deriv K) (x t θ) * γ θ +
        deriv K (x t θ) * deriv γ θ = W t θ:=by
      unfold W
      ring
    rw [← heq]
    exact hd.mul ((hγ θ).hasDerivAt)
  have hper (t:ℝ) (_:t ∈ uIcc r R):flux (F t a) (U t a) = flux (F t b) (U t b):=by
    simp [F,U,x,hends]
  have hflux:=boundary_flux F U V W hFC hUC hVC hWC hrF hrV haF haU hper
  have hxR:max c R = R:=max_eq_right (hc.le.trans hr)
  have hxr':max c r = r:=max_eq_right hc.le
  rw [show (∫ θ in a..b,flux (K ((↑R)*γ θ))
    (deriv K ((↑R)*γ θ) * ((↑R) * deriv γ θ)) -
    flux (K ((↑r)*γ θ)) (deriv K ((↑r)*γ θ) * ((↑r) * deriv γ θ))) =
      (∫ θ in a..b,flux (F R θ) (V R θ) - flux (F r θ) (V r θ)) from by
        simp only [F,V,x,hxR,hxr'],hflux]
  apply intervalIntegral.integral_congr
  intro θ _
  apply intervalIntegral.integral_congr
  intro t ht
  have ht':max c t = t:=max_eq_right (htpos t ht).le
  simp only [U,V,x,ht',flux]
  rw [GrunskyJacobian.weighted_flux]
  ring
end GrunskyFlux
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5f450bd13c452f4981ea900636e8b2da5e4f63fd/proofs/Bloch.univalentBlochConstant_lower_bound.lean#L804-L994 (via LTS Wiki)
open Complex Filter MeasureTheory Set Metric
open scoped Interval ComplexConjugate Topology
namespace GrunskyPositive
open GrunskyArea GrunskyStar
noncomputable section
private def ray (γ:ℝ → ℂ) (p:Plane):ℂ:=(p.1:ℂ) * γ p.2
private theorem radial_line (γ:ℝ → ℂ) (p:Plane) :
    HasDerivAt (fun t:ℝ => ray γ (t,p.2)) (γ p.2) p.1:=by
  simpa only [ray,one_mul] using
    (show HasDerivAt (fun t:ℝ => (t:ℂ)) 1 p.1 from ofRealCLM.hasDerivAt).mul_const (γ p.2)
private theorem angular_line (γ:ℝ → ℂ) (p:Plane) (hγ:DifferentiableAt ℝ γ p.2) :
    HasDerivAt (fun θ:ℝ => ray γ (p.1,θ)) ((p.1:ℂ)*deriv γ p.2) p.2 :=
  hγ.hasDerivAt.const_mul (p.1:ℂ)
private theorem deriv_comp_real {K:ℂ → ℂ} {k:ℂ} {q:ℝ → ℂ} {v:ℂ} {t:ℝ}
    (hk:HasDerivAt K k (q t)) (hq:HasDerivAt q v t) :
    HasDerivAt (fun s => K (q s)) (k*v) t:=by
  simpa [Function.comp_def,mul_comm] using (hk.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t hq
private theorem mapped_radial_deriv (K:ℂ → ℂ) (γ:ℝ → ℂ) (p:Plane)
    (hγ:DifferentiableAt ℝ γ p.2) (hK:DifferentiableAt ℂ K (ray γ p)) :
    ∃ D:Plane →L[ℝ] Plane,
      HasFDerivAt (fun x => Complex.equivRealProdCLM (K (ray γ x))) D p ∧
      D.toLinearMap.det =
        p.1 * ‖deriv K (ray γ p)‖^2 * (conj (γ p.2) * deriv γ p.2).im:=by
  have hR:DifferentiableAt ℝ (ray γ) p:=by
    unfold ray
    apply DifferentiableAt.mul
    · exact ofRealCLM.differentiableAt.comp p differentiableAt_fst
    · exact hγ.comp p differentiableAt_snd
  have hmap:DifferentiableAt ℝ (fun x => K (ray γ x)) p :=
    hK.real_of_complex.comp p hR
  have h₁:HasDerivAt (fun t => K (ray γ (t,p.2))) (deriv K (ray γ p) * γ p.2) p.1 :=
    deriv_comp_real (q:=fun t => ray γ (t,p.2)) (t:=p.1) hK.hasDerivAt (radial_line γ p)
  have h₂:HasDerivAt (fun θ => K (ray γ (p.1,θ))) (deriv K (ray γ p) *
      ((p.1:ℂ)*deriv γ p.2)) p.2 :=
    deriv_comp_real (q:=fun θ => ray γ (p.1,θ)) (t:=p.2) hK.hasDerivAt (angular_line γ p hγ)
  obtain ⟨D,hD,hdet⟩:=derivative_in_coordinates _ p hmap h₁ h₂
  exact ⟨D,hD,hdet.trans (GrunskyJacobian.weighted_flux _ _ _ _)⟩
open GrunskyOuter
private def E:ℝ → ℂ:=circleMap 0 1
private theorem ray_E (p:Plane):ray E p = circleMap 0 p.1 p.2:=by
  simp [ray,E,circleMap_zero]
private theorem E_differentiable:Differentiable ℝ E :=
  fun θ => (hasDerivAt_circleMap 0 1 θ).differentiableAt
private theorem E_deriv (θ:ℝ):deriv E θ = E θ * I :=
  (hasDerivAt_circleMap 0 1 θ).deriv
private theorem E_flux (θ:ℝ):(conj (E θ) * deriv E θ).im = 1:=by
  rw [E_deriv,← mul_assoc,← normSq_eq_conj_mul_self,normSq_eq_norm_sq]
  have hn:‖E θ‖ = 1:=by simp [E,norm_circleMap_zero]
  simp [hn]
private theorem analytic_ext {h:ℂ → ℂ}
    (hh:DifferentiableOn ℂ h {z:ℂ | 1 < ‖z‖}) {z:ℂ} (hz:1 < ‖z‖) :
    AnalyticAt ℂ h z :=
  hh.analyticOnNhd (isOpen_lt continuous_const continuous_norm) z hz
private theorem circle_analytic {h:ℂ → ℂ}
    (hh:DifferentiableOn ℂ h {z:ℂ | 1 < ‖z‖}) {R:ℝ} (hR:1 < R) (θ:ℝ) :
    AnalyticAt ℂ h (circleMap 0 R θ) :=
  analytic_ext hh (by simpa only [norm_circleMap_zero,abs_of_pos (zero_lt_one.trans hR)] using hR)
set_option maxHeartbeats 1600000 in
private theorem weighted_area_le (h P:ℂ → ℂ) (r R:ℝ)
    (hr:1 < r) (hrR:r < R)
    (hh:DifferentiableOn ℂ h {z:ℂ | 1 < ‖z‖})
    (hP:Differentiable ℂ P) (γ:ℝ → ℂ)
    (hγ:Differentiable ℝ γ) (hflux:∀ θ,0 ≤ (conj (γ θ) * deriv γ θ).im)
    (hfi:InjOn (fun p:Plane => h (ray E p)) (Ioc r R ×ˢ Ioc 0 (2*Real.pi)))
    (hgi:InjOn (ray γ) (Ioc 0 1 ×ˢ Ioc 0 (2*Real.pi)))
    (hsub:(fun p:Plane => h (ray E p)) '' (Ioc r R ×ˢ Ioc 0 (2*Real.pi)) ⊆
      ray γ '' (Ioc 0 1 ×ˢ Ioc 0 (2*Real.pi))) :
    (∫ t in r..R,∫ θ in 0..2*Real.pi,t * ‖deriv (P ∘ h) (ray E (t,θ))‖^2) ≤
      (∫ s in 0..1,∫ θ in 0..2*Real.pi,
        s * ‖deriv P (ray γ (s,θ))‖^2 * (conj (γ θ) * deriv γ θ).im):=by
  classical
  let e:=Complex.equivRealProdCLM
  let f (p:Plane):Plane:=e (h (ray E p))
  let g (p:Plane):Plane:=e (ray γ p)
  let w (p:Plane):ℝ:=‖deriv P (e.symm p)‖^2
  let b:=2*Real.pi
  have h0b:0 ≤ b:=by dsimp [b]; positivity
  rw [← uIoc_of_le hrR.le,← uIoc_of_le h0b] at hfi hsub
  rw [← uIoc_of_le zero_le_one,← uIoc_of_le h0b] at hgi
  rw [← uIoc_of_le zero_le_one] at hsub
  let S:=uIoc r R ×ˢ uIoc 0 b
  let T:Set Plane:=uIoc 0 1 ×ˢ uIoc 0 b
  have ha (p:Plane) (hp:r ≤ p.1):AnalyticAt ℂ h (ray E p):=by
    rw [ray_E]
    exact circle_analytic hh (hr.trans_le hp) p.2
  have hf' (p:Plane) (hp:r ≤ p.1):∃ D:Plane →L[ℝ] Plane,
      HasFDerivAt f D p ∧ D.toLinearMap.det = p.1 * ‖deriv h (ray E p)‖^2:=by
    obtain ⟨D,hD,hd⟩:=mapped_radial_deriv h E p (E_differentiable _)
      (ha p hp).differentiableAt
    exact ⟨D,hD,by simpa only [E_flux,mul_one] using hd⟩
  have hg' (p:Plane):∃ D:Plane →L[ℝ] Plane,
      HasFDerivAt g D p ∧ D.toLinearMap.det = p.1 * (conj (γ p.2) * deriv γ p.2).im:=by
    obtain ⟨D,hD,hd⟩:=mapped_radial_deriv id γ p (hγ _) differentiableAt_id
    exact ⟨D,hD,by simpa [deriv_id] using hd⟩
  let df (p:Plane):=if hp:r ≤ p.1 then Classical.choose (hf' p hp) else 0
  let dg (p:Plane):=Classical.choose (hg' p)
  have hdf (p:Plane) (hp:r ≤ p.1):HasFDerivAt f (df p) p ∧
      (df p).toLinearMap.det = p.1 * ‖deriv h (ray E p)‖^2:=by
    simpa only [df,dite_eq_left hp] using Classical.choose_spec (hf' p hp)
  have hdg (p:Plane):HasFDerivAt g (dg p) p ∧
      (dg p).toLinearMap.det = p.1 * (conj (γ p.2) * deriv γ p.2).im :=
    Classical.choose_spec (hg' p)
  have hfI:InjOn f S:=fun _ hx _ hy he => hfi hx hy (e.injective he)
  have hgI:InjOn g T:=fun _ hx _ hy he => hgi hx hy (e.injective he)
  have hfg:f '' S ⊆ g '' T:=by
    rintro z ⟨p,hp,rfl⟩
    obtain ⟨q,hq,he⟩:=hsub (show h (ray E p) ∈ _ from ⟨p,hp,rfl⟩)
    exact ⟨q,hq,congrArg e he⟩
  have hγC:=hγ.continuous
  have hgC:Continuous g:=by
    unfold g ray e
    fun_prop
  have hPC:Continuous (deriv P):=continuousOn_univ.mp (Complex.analyticOnNhd_univ_iff_differentiable.mpr hP).deriv.continuousOn
  have hw:Continuous w:=by
    unfold w
    fun_prop
  have harea:=chart_integral_le f g df dg w r R 0 b 0 1 0 b hrR.le h0b zero_le_one h0b
    hfI hgI (fun p hp => (hdf p (((uIoc_of_le hrR.le) ▸ hp.1).1.le)).1) (fun p _ => (hdg p).1) hfg hgC.continuousOn hw
    (fun p => sq_nonneg _)
  have hfEq:(∫ t in r..R,∫ θ in 0..b,|(df (t,θ)).toLinearMap.det| * w (f (t,θ))) =
      (∫ t in r..R,∫ θ in 0..b,t * ‖deriv (P ∘ h) (ray E (t,θ))‖^2):=by
    apply intervalIntegral.integral_congr
    intro t ht
    apply intervalIntegral.integral_congr
    intro θ _
    have hrt:r ≤ t:=((uIcc_of_le hrR.le) ▸ ht).1
    have ht0:0 ≤ t:=(zero_lt_one.trans hr).le.trans hrt
    dsimp only
    rw [(hdf (t,θ) hrt).2,abs_of_nonneg (mul_nonneg ht0 (sq_nonneg _))]
    rw [deriv_comp _ (hP _) (ha (t,θ) hrt).differentiableAt,norm_mul,mul_pow]
    simp only [w,f,e,ContinuousLinearEquiv.symm_apply_apply]
    ring
  have hgEq:(∫ s in 0..1,∫ θ in 0..b,|(dg (s,θ)).toLinearMap.det| * w (g (s,θ))) =
      (∫ s in 0..1,∫ θ in 0..b,s * ‖deriv P (ray γ (s,θ))‖^2 *
        (conj (γ θ) * deriv γ θ).im):=by
    apply intervalIntegral.integral_congr
    intro s hs
    apply intervalIntegral.integral_congr
    intro θ _
    have hs0:0 ≤ s:=((uIcc_of_le (show (0:ℝ) ≤ 1 from zero_le_one)) ▸ hs).1
    dsimp only
    rw [(hdg (s,θ)).2,abs_of_nonneg (mul_nonneg hs0 (hflux θ))]
    simp only [w,g,e,ContinuousLinearEquiv.symm_apply_apply]
    ring
  rw [hfEq,hgEq] at harea
  exact harea
private theorem swap_integrals {f:ℝ → ℝ → ℝ} {a b c d:ℝ}
    (hab:a ≤ b) (hcd:c ≤ d)
    (hf:ContinuousOn f.uncurry (Icc a b ×ˢ Icc c d)) :
    (∫ x in a..b,∫ y in c..d,f x y) = (∫ y in c..d,∫ x in a..b,f x y):=by
  have h:IntegrableOn f.uncurry (Ioc a b ×ˢ Ioc c d) ((volume:Measure ℝ).prod volume):=by
    apply IntegrableOn.mono_set ?_ (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
    exact hf.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  simp_rw [intervalIntegral.integral_of_le hab,intervalIntegral.integral_of_le hcd]
  apply integral_integral_swap
  rw [Measure.prod_restrict]
  exact h
private def boundary (K:ℂ → ℂ) (γ:ℝ → ℂ) (r θ:ℝ) :=
  (conj (K (ray γ (r,θ))) * deriv (fun t => K (ray γ (r,t))) θ).im
private theorem boundary_eq (K:ℂ → ℂ) (γ:ℝ → ℂ) (r θ:ℝ)
    (hγ:DifferentiableAt ℝ γ θ) (hK:DifferentiableAt ℂ K (ray γ (r,θ))) :
    boundary K γ r θ = GrunskyFlux.flux (K ((r:ℂ)*γ θ))
      (deriv K ((r:ℂ)*γ θ) * ((r:ℂ)*deriv γ θ)):=by
  have hd:=deriv_comp_real (q:=fun t => ray γ (r,t)) (t:=θ)
    hK.hasDerivAt (angular_line γ (r,θ) hγ)
  unfold boundary GrunskyFlux.flux
  rw [hd.deriv]
  rfl
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5f450bd13c452f4981ea900636e8b2da5e4f63fd/proofs/Bloch.univalentBlochConstant_lower_bound.lean#L995-L1180 (via LTS Wiki)
set_option maxHeartbeats 2000000 in
theorem exterior_positive (h b P:ℂ → ℂ)
    (hh:DifferentiableOn ℂ h {z:ℂ | 1 < ‖z‖})
    (hi:InjOn h {z:ℂ | 1 < ‖z‖})
    (hn:∀ w:ℂ,1 < ‖w‖ → h w ≠ 0)
    (hb:AnalyticAt ℂ b 0) (hb0:b 0 = 1)
    (he:∀ w:ℂ,1 < ‖w‖ → h w = w*b w⁻¹)
    (hP:Differentiable ℂ P) (r:ℝ) (hr:1 < r) :
    0 ≤ ∫ θ in 0..2*Real.pi,
      (conj (P (h (circleMap 0 r θ))) * deriv (fun t => P (h (circleMap 0 r t))) θ).im:=by
  let L:=2*Real.pi
  have hL:0 ≤ L:=by dsimp [L]; positivity
  let K:=P ∘ h
  have hPE:∀ z:ℂ,AnalyticAt ℂ P z:=fun z => (Complex.analyticOnNhd_univ_iff_differentiable.mpr hP) z (mem_univ _)
  have hE (t θ:ℝ) (ht:1 < t):1 < ‖circleMap 0 t θ‖:=by
    rwa [norm_circleMap_zero,abs_of_pos (zero_lt_one.trans ht)]
  have hbig:∀ᶠ R:ℝ in atTop,r < R ∧ 2*‖h (circleMap 0 r 0)‖ < R :=
    (eventually_gt_atTop r).and (eventually_gt_atTop _)
  obtain ⟨R,⟨hrR,hsmall⟩,hR0,hφ,hφpos,hshape⟩ :=
    (hbig.and (large_radius_angle b hb hb0)).exists
  have hR:1 < R:=hr.trans hrR
  let γ:=fun t => h (circleMap 0 R t)
  let φ:=angle b R
  have hγeq (θ:ℝ):γ θ = GrunskyOuter.outer b R θ:=by
    unfold γ GrunskyOuter.outer
    rw [he _ (hE R θ hR),probe_eq_inv]
  have hγlo (θ:ℝ):R/2 < ‖γ θ‖:=by rw [hγeq]; exact (hshape θ).1
  have hγnz (θ:ℝ):γ θ ≠ 0:=hn _ (hE R θ hR)
  have hγshape (θ:ℝ):γ θ = (‖γ θ‖:ℂ)*circleMap 0 1 (φ θ):=by
    rw [hγeq]
    exact (hshape θ).2
  have hφends:φ L = φ 0 + 2*Real.pi:=by
    simpa only [L,zero_add] using angle_period b R 0
  have hγd (θ:ℝ):HasDerivAt γ
      (deriv h (circleMap 0 R θ) * (circleMap 0 R θ * I)) θ :=
    deriv_comp_real (q:=circleMap 0 R) (t:=θ)
      (circle_analytic hh hR θ).differentiableAt.hasDerivAt (hasDerivAt_circleMap 0 R θ)
  have hγD:Differentiable ℝ γ:=fun θ => (hγd θ).differentiableAt
  have hγflux (θ:ℝ):0 ≤ (conj (γ θ) * deriv γ θ).im:=by
    rw [phase_flux γ φ θ (hγD θ) (hφ θ) (hγnz θ) hγshape]
    exact mul_nonneg (sq_nonneg _) (hφpos θ).le
  have hγdc:Continuous (deriv γ):=by
    rw [show deriv γ = _ from funext fun θ => (hγd θ).deriv]
    apply Continuous.mul
    · apply continuous_iff_continuousAt.mpr
      intro θ
      exact (circle_analytic hh hR θ).deriv.continuousAt.comp
        (f:=circleMap 0 R) (x:=θ) (hasDerivAt_circleMap 0 R θ).continuousAt
    · exact ((differentiable_circleMap 0 R).continuous).mul continuous_const
  have hdir:InjOn (direction ∘ γ) (Ioc 0 L) :=
    direction_inj γ (fun θ => ‖γ θ‖) φ hL
      (fun θ _ => norm_pos_iff.mpr (hγnz θ)) (fun θ _ => hγshape θ)
      ((strictMono_of_deriv_pos hφpos).strictMonoOn _) hφends
  have hrays (z:ℂ) (hz:z ≠ 0):∃ θ ∈ Ioc 0 L,
      z = ((‖z‖ / ‖γ θ‖:ℝ):ℂ) * γ θ :=
    exists_radial γ (fun θ => ‖γ θ‖) φ hL
      (fun θ _ => norm_pos_iff.mpr (hγnz θ)) (fun θ _ => hγshape θ)
      hφ.continuous.continuousOn hφends hz
  let A:={z:ℂ | r ≤ ‖z‖ ∧ ‖z‖ ≤ R}
  have hA:A ⊆ {z:ℂ | 1 < ‖z‖}:=fun z hz => hr.trans_le hz.1
  have hAh:=hh.continuousOn.mono hA
  have hAc:IsCompact A:=by
    have heq:A = closedBall (0:ℂ) R \ ball 0 r:=by
      ext z
      simp [A,Metric.mem_ball,Metric.mem_closedBall,dist_zero_right,not_lt,and_comm]
    rw [heq]
    exact (isCompact_closedBall _ _).diff isOpen_ball
  have hAr:circleMap 0 r 0 ∈ A:=by
    simp [A,norm_circleMap_zero,abs_of_pos (zero_lt_one.trans hr),hrR.le]
  obtain ⟨z,hz,hmax⟩:=hAc.exists_isMaxOn ⟨_,hAr⟩ hAh.norm
  have hsub:=annulus_to_radial h r R 0 (R/2) ‖h z‖ (zero_lt_one.trans hr) hrR hAh
    (hi.mono hA) (fun w hw _ => hn w (hr.trans_le hw))
    (fun w hw hw' => (isMaxOn_iff.mp hmax) w (show w ∈ A from ⟨hw,hw'⟩)) (by positivity)
    (by linarith) (fun θ _ => (hγlo θ).le)
    (by
      rw [zero_add]
      change InjOn (direction ∘ γ) (Ioc 0 L)
      exact hdir)
    (by simpa only [L,zero_add] using hrays)
  have hsub':(fun p:Plane => h (ray E p)) '' (Ioc r R ×ˢ Ioc 0 L) ⊆
      ray γ '' (Ioc 0 1 ×ˢ Ioc 0 L):=by
    simp only [ray_E]
    rw [zero_add] at hsub
    exact hsub
  have hfi:InjOn (fun p:Plane => h (ray E p)) (Ioc r R ×ˢ Ioc 0 L):=by
    simp only [ray_E]
    have hm:MapsTo (fun p:Plane => circleMap 0 p.1 p.2) (Ioc r R ×ˢ Ioc 0 L)
        {z:ℂ | 1 < ‖z‖} :=
      fun p hp => hE p.1 p.2 (hr.trans hp.1.1)
    exact hi.comp (by simpa only [L,zero_add] using circular_inj r R 0 (zero_lt_one.trans hr).le) hm
  have hgi:InjOn (ray γ) (Ioc 0 1 ×ˢ Ioc 0 L) :=
    radial_inj γ (fun θ _ => hγnz θ) hdir
  have harea:=weighted_area_le h P r R hr hrR hh hP γ hγD hγflux hfi hgi hsub'
  have hθE:E 0 = E L:=by
    simpa only [E,L,zero_add] using (periodic_circleMap 0 1 0).symm
  have hθγ:γ 0 = γ L:=by
    simpa only [γ,L,zero_add] using congrArg h (periodic_circleMap 0 R 0).symm
  let c:=(1+r)/2
  have hc1:1 < c:=by dsimp [c]; linarith
  have hcr:c < r:=by dsimp [c]; linarith
  have hKan (t:ℝ) (ht:c ≤ t) (θ:ℝ):AnalyticAt ℂ K (ray E (t,θ)):=by
    rw [ray_E]
    exact (hPE _).comp (circle_analytic hh (hc1.trans_le ht) θ)
  have hdEc:Continuous (deriv E):=by
    rw [show deriv E = _ from funext E_deriv]
    exact E_differentiable.continuous.mul continuous_const
  have hfluxA:=GrunskyFlux.analytic_radial_flux K E (r:=r) (R:=R) (c:=c)
    (a:=0) (b:=L) hrR.le hcr E_differentiable hdEc hθE hKan
  have hfluxB:=GrunskyFlux.analytic_radial_flux P γ (r:=0) (R:=1) (c:=-1)
    (a:=0) (b:=L) zero_le_one (by norm_num) hγD hγdc hθγ (fun _ _ _ => hPE _)
  have hEqA (t:ℝ) (ht:c ≤ t) (θ:ℝ):=boundary_eq K E t θ (E_differentiable θ) (hKan t ht θ).differentiableAt
  have hEqB (t θ:ℝ):=boundary_eq P γ t θ (hγD θ) (hP _)
  simp_rw [← hEqA R (hcr.le.trans hrR.le),← hEqA r hcr.le,
    GrunskyFlux.flux,E_flux,mul_one] at hfluxA
  simp_rw [← hEqB 1,← hEqB 0,GrunskyFlux.flux] at hfluxB
  have hzero (θ:ℝ):boundary P γ 0 θ = 0:=by
    simp [hEqB,GrunskyFlux.flux]
  have houter (θ:ℝ):boundary P γ 1 θ = boundary K E R θ:=by
    rw [boundary,boundary]
    have hfun:(fun t => P (ray γ (1,t))) = fun t => K (ray E (R,t)):=by
      funext t
      rw [ray_E]
      simp [ray,γ,K]
    rw [hfun]
    exact congrArg (fun z => (conj z * deriv (fun t => K (ray E (R,t))) θ).im) (congrFun hfun θ)
  simp_rw [hzero,sub_zero,houter] at hfluxB
  have C1:ContinuousOn (fun p:Plane => p.1 * ‖deriv K (ray E p)‖^2)
      (Icc r R ×ˢ Icc 0 L):=by
    have hRay:Continuous (ray E):=by
      unfold ray
      have:=E_differentiable.continuous
      fun_prop
    have hD:ContinuousOn (fun p:Plane => deriv K (ray E p)) (Icc r R ×ˢ Icc 0 L) :=
      fun p hp => ((hKan p.1 (hcr.le.trans hp.1.1) p.2).deriv.continuousAt.comp
        (f:=ray E) (x:=p) hRay.continuousAt).continuousWithinAt
    exact continuous_fst.continuousOn.mul (hD.norm.pow 2)
  have C2:ContinuousOn
      (fun p:Plane => p.1 * ‖deriv P (ray γ p)‖^2 * (conj (γ p.2) * deriv γ p.2).im)
      (Icc 0 1 ×ˢ Icc 0 L):=by
    apply Continuous.continuousOn
    unfold ray
    have hγC:=hγD.continuous
    have hPC:Continuous (deriv P):=continuousOn_univ.mp (Complex.analyticOnNhd_univ_iff_differentiable.mpr hP).deriv.continuousOn
    fun_prop
  have hswapA:=swap_integrals (f:=fun t θ => t*‖deriv K (ray E (t,θ))‖^2) hrR.le hL C1
  have hswapB:=swap_integrals (f:=fun s θ => s*‖deriv P (ray γ (s,θ))‖^2 *
    (conj (γ θ) * deriv γ θ).im) zero_le_one hL C2
  have hBdiff (t:ℝ) (ht:c ≤ t) :
      Continuous fun θ => boundary K E t θ:=by
    simp_rw [hEqA t ht,GrunskyFlux.flux]
    have hC:Continuous fun θ => (t:ℂ)*E θ :=
      continuous_const.mul E_differentiable.continuous
    have hKC:Continuous fun θ => K ((t:ℂ)*E θ) :=
      continuous_iff_continuousAt.mpr fun θ =>
        (hKan t ht θ).continuousAt.comp
          (f:=fun a => (t:ℂ)*E a) (x:=θ) hC.continuousAt
    have hKDC:Continuous fun θ => deriv K ((t:ℂ)*E θ) :=
      continuous_iff_continuousAt.mpr fun θ =>
        (hKan t ht θ).deriv.continuousAt.comp
          (f:=fun a => (t:ℂ)*E a) (x:=θ) hC.continuousAt
    exact Complex.continuous_im.comp ((Complex.continuous_conj.comp hKC).mul
      (hKDC.mul (continuous_const.mul hdEc)))
  rw [intervalIntegral.integral_sub
    ((hBdiff R (hcr.le.trans hrR.le)).intervalIntegrable _ _)
    ((hBdiff r hcr.le).intervalIntegrable _ _)] at hfluxA
  change _ ≤ _ at harea
  rw [hswapA,hswapB] at harea
  have h2A:(∫ θ in 0..L,∫ t in r..R,2*t*‖deriv K ((t:ℂ)*E θ)‖^2) =
      2 * (∫ θ in 0..L,∫ t in r..R,t*‖deriv K (ray E (t,θ))‖^2):=by
    simp_rw [ray,mul_assoc,intervalIntegral.integral_const_mul]
  have h2B:(∫ θ in 0..L,∫ t in 0..1,2*t*‖deriv P ((t:ℂ)*γ θ)‖^2 *
      (conj (γ θ) * deriv γ θ).im) =
      2 * (∫ θ in 0..L,∫ t in 0..1,t*‖deriv P (ray γ (t,θ))‖^2 *
        (conj (γ θ) * deriv γ θ).im):=by
    simp_rw [ray,mul_assoc,intervalIntegral.integral_const_mul]
  rw [h2A] at hfluxA
  rw [h2B] at hfluxB
  have hresult:0 ≤ ∫ θ in 0..L,boundary K E r θ:=by linarith
  simpa only [boundary,ray_E,K,L,Function.comp_apply] using hresult
end
end GrunskyPositive
end
end Tang
end
section
open Set MeasureTheory MeasureTheory.Measure Polynomial ENNReal Metric Filter Topology Erdos1044
open scoped Real
section
namespace Tang
open scoped ComplexConjugate
namespace Distortion
variable {f:ℂ → ℂ}
lemma first {r:ℝ} (hr:0 < r) (ru:r < 1) (h:AnalyticOnNhd ℂ f (ball 0 1))
    (hf:f 0 = 1)
    (sum:Real.circleAverage (fun z => ‖right f z‖^2) 0 r ≤
        Real.circleAverage (fun z => ‖left f z‖^2) 0 r) :
    ‖coeff f 2‖^2 * r^4 ≤ 1:=by
  have h0:=h 0 (mem_ball_self one_pos)
  have lr:=(leftAnalytic h).mono (closedBall_subset_ball ru)
  have rr:=(rightAnalytic h).mono (closedBall_subset_ball ru)
  let a (k:ℕ):=‖coeff (right f) k‖^2 * r^(2*k) - ‖coeff (left f) k‖^2 * r^(2*k)
  have b:HasSum a (Real.circleAverage (fun z => ‖right f z‖^2) 0 r -
      Real.circleAverage (fun z => ‖left f z‖^2) 0 r) :=
    (EHP.analytic_circle_parseval _ _ hr rr).sub (EHP.analytic_circle_parseval _ _ hr lr)
  have eq (k:ℕ):a k = 4*((k:ℝ)-1)*‖coeff f k‖^2*r^(2*k):=by
    simp only [a,rightCoeff h0 k,leftCoeff h0 k,norm_mul,mul_pow,
      show 2-(k:ℂ) = ((2-(k:ℝ):ℝ):ℂ) by push_cast; rfl,
      Complex.norm_real,Real.norm_eq_abs,sq_abs,Complex.norm_natCast]
    ring
  have t:∑ k ∈ Finset.range 3,a k ≤ 0:=by
    apply le_trans _ (sub_nonpos.mpr sum)
    apply sum_le_hasSum _ _ b
    intro k hk
    have z:1 ≤ (k:ℝ):=by exact_mod_cast (by simp at hk; omega:1 ≤ k)
    rw [eq]
    have:=sub_nonneg.mpr z
    positivity
  have c:coeff f 0 = 1:=by simp [coeff,hf]
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,eq,c] at t
  norm_num at t
  linarith
noncomputable def reciprocal (f:ℂ → ℂ) (w:ℂ):=w*f w⁻¹
lemma reciprocalArc (h:AnalyticOnNhd ℂ f (ball 0 1)) {r:ℝ} (hr:1 < r) (t:ℝ) :
    let v:=circleMap 0 r t
    HasDerivAt (fun s => reciprocal f (circleMap 0 r s))
      (v*Complex.I*(f v⁻¹-right f v⁻¹)) t:=by
  intro v
  have vn:‖v‖ = r:=by rw [show v = circleMap 0 r t from rfl,
    norm_circleMap_zero,abs_of_pos (zero_lt_one.trans hr)]
  have vi:v⁻¹ ∈ ball (0:ℂ) 1:=by
    rw [mem_ball_zero_iff,norm_inv,vn]
    exact inv_lt_one_of_one_lt₀ hr
  have vz:=norm_pos_iff.mp (vn.symm ▸ zero_lt_one.trans hr)
  have k:HasDerivAt (fun z:ℂ => z⁻¹) (-(v^2)⁻¹) v:=hasDerivAt_inv vz
  have d:HasDerivAt (reciprocal f) (f v⁻¹-right f v⁻¹) v:=by
    convert! (hasDerivAt_id' v).mul
      ((h v⁻¹ vi).differentiableAt.hasDerivAt.comp v k) using 1
    simp only [right,Function.comp_apply]
    field_simp
    ring
  exact d.scomp t (hasDerivAt_circleMap 0 r t)
lemma fluxIdentity (w a b:ℂ) :
    4 * (conj (w*a) * (w*Complex.I*(a-b))).im =
      ‖w‖^2 * (‖2*a-b‖^2-‖b‖^2):=by
  simp only [Complex.sq_norm,Complex.normSq_apply,Complex.conj_re,Complex.conj_im,
    Complex.mul_re,Complex.mul_im,Complex.sub_re,Complex.sub_im,Complex.I_re,
    Complex.I_im,two_mul,Complex.add_re,Complex.add_im]
  ring
lemma invertAverage (g:ℂ → ℝ) (r:ℝ) :
    (∫ t in (0:ℝ)..2*π,g (circleMap 0 r t)⁻¹) =
      ∫ t in (0:ℝ)..2*π,g (circleMap 0 r⁻¹ t):=by
  simp only [circleMap_zero_inv]
  rw [intervalIntegral.integral_comp_neg (fun w => g (circleMap 0 r⁻¹ w))]
  have periodic:Function.Periodic (fun w => g (circleMap 0 r⁻¹ w)) (2*π) :=
    fun x => by simp [periodic_circleMap 0 r⁻¹ x]
  simpa using (periodic.intervalIntegral_add_eq (-(2*π)) 0)
end Distortion
end Tang
end
section
namespace Tang
open scoped ComplexConjugate
namespace Distortion
variable {f:ℂ → ℂ}
lemma outside {z:ℂ} (hz:1 < ‖z‖):z⁻¹ ∈ ball (0:ℂ) 1:=by
  rw [mem_ball_zero_iff,norm_inv]
  exact inv_lt_one_of_one_lt₀ hz
lemma avgLE (h:AnalyticOnNhd ℂ f (ball 0 1)) (e:f 0 = 1)
    (hi:InjOn (reciprocal f) {z | 1 < ‖z‖})
    (ne:∀ z,1 < ‖z‖ → reciprocal f z ≠ 0)
    {R:ℝ} (hR:1 < R) :
    Real.circleAverage (fun z => ‖right f z‖^2) 0 R⁻¹ ≤
      Real.circleAverage (fun z => ‖left f z‖^2) 0 R⁻¹:=by
  have p0:=zero_lt_one.trans hR
  have diff:DifferentiableOn ℂ (reciprocal f) {z | 1 < ‖z‖}:=by
    intro z hz
    have z0:z ≠ 0:=norm_pos_iff.mp (zero_lt_one.trans hz)
    exact (differentiableAt_id.mul
      ((h z⁻¹ (outside hz)).differentiableAt.comp z
        (differentiableAt_id.inv z0))).differentiableWithinAt
  have cr (t:ℝ):‖circleMap 0 R t‖ = R:=by rw [norm_circleMap_zero,abs_of_pos p0]
  have ci {p:ℂ → ℂ} (a:AnalyticOnNhd ℂ p (ball 0 1)) :
      IntervalIntegrable (fun t => ‖p (circleMap 0 R t)⁻¹‖^2) volume 0 (2*π):=by
    have ct:Continuous (fun t => (circleMap 0 R t)⁻¹) :=
      (continuous_circleMap 0 R).inv₀ fun t => norm_pos_iff.mp ((cr t).symm ▸ p0)
    exact ((a.continuousOn.comp_continuous ct (fun t => outside (by rw [cr]; exact hR))).norm.pow 2).intervalIntegrable _ _
  have comp:=GrunskyPositive.exterior_positive (reciprocal f) f id diff hi ne
    (h 0 (mem_ball_self one_pos)) e (fun _ _ => rfl) differentiable_id R hR
  let v (t:ℝ):=circleMap 0 R t
  let T (t:ℝ):=(conj (reciprocal f (v t)) * deriv (fun s => reciprocal f (v s)) t).im
  have eq:(fun t => 4*T t) = fun t => R^2*
      (‖left f (v t)⁻¹‖^2 - ‖right f (v t)⁻¹‖^2):=by
    funext t
    unfold T v
    rw [(reciprocalArc h hR t).deriv]
    unfold reciprocal left
    rw [fluxIdentity,cr]
  have le:0 ≤ ∫ t in (0:ℝ)..2*π,4*T t:=by
    rw [intervalIntegral.integral_const_mul]
    exact mul_nonneg (by norm_num) comp
  rw [eq,intervalIntegral.integral_const_mul] at le
  have key:=nonneg_of_mul_nonneg_right le (pow_pos p0 2)
  unfold v at key
  rw [intervalIntegral.integral_sub (ci (leftAnalytic h)) (ci (rightAnalytic h)),
      invertAverage (fun z => ‖left f z‖^2),invertAverage (fun z => ‖right f z‖^2)] at key
  rw [Real.circleAverage_def,Real.circleAverage_def,smul_eq_mul,smul_eq_mul]
  exact mul_le_mul_of_nonneg_left (sub_nonneg.mp key) (by positivity)
lemma firstArea (h:AnalyticOnNhd ℂ f (ball 0 1)) (e:f 0 = 1)
    (hi:InjOn (reciprocal f) {z | 1 < ‖z‖})
    (ne:∀ z,1 < ‖z‖ → reciprocal f z ≠ 0) :
    ‖coeff f 2‖ ≤ 1:=by
  have j:∀ᶠ r in 𝓝[<] (1:ℝ),‖coeff f 2‖^2*r^4 ≤ 1:=by
    filter_upwards [Ioo_mem_nhdsLT (by norm_num:(0:ℝ) < 1)] with r hr
    apply first hr.1 hr.2 h e
    simpa only [inv_inv] using avgLE h e hi ne (one_lt_inv₀ hr.1 |>.mpr hr.2)
  have c:Continuous (fun r:ℝ => ‖coeff f 2‖^2*r^4):=by fun_prop
  have m:=le_of_tendsto (c.continuousWithinAt (x:=1) (s:=Iio 1)) j
  norm_num at m
  nlinarith
end Distortion
end Tang
end
section
namespace Tang
namespace Distortion
variable {f:ℂ → ℂ}
noncomputable def reciprocalAt (f:ℂ → ℂ) (z:ℂ):=deriv f 0 / dslope f 0 z
lemma dsAnal (h:AnalyticOnNhd ℂ f (ball 0 1)) :
    AnalyticOnNhd ℂ (dslope f 0) (ball 0 1) :=
  ((Complex.differentiableOn_dslope (isOpen_ball.mem_nhds (mem_ball_self one_pos))).mpr
    h.differentiableOn).analyticOnNhd isOpen_ball
lemma dsNZ (h:AnalyticOnNhd ℂ f (ball 0 1)) (i:InjOn f (ball 0 1))
    {z:ℂ} (hz:z ∈ ball (0:ℂ) 1):dslope f 0 z ≠ 0:=by
  rcases eq_or_ne z 0 with rfl|e
  · rw [dslope_same]
    exact RM.deriv_ne_zero_of_injOn isOpen_ball h.differentiableOn i hz
  rw [dslope_of_ne _ e,slope_def_field,sub_zero]
  exact div_ne_zero (sub_ne_zero.mpr (fun a => e (i hz (mem_ball_self one_pos) a))) e
lemma da (h:AnalyticOnNhd ℂ f (ball 0 1)) (i:InjOn f (ball 0 1)) :
    AnalyticOnNhd ℂ (reciprocalAt f) (ball 0 1) :=
  analyticOnNhd_const.div (dsAnal h) fun _ hz => dsNZ h i hz
lemma univalentCoeff (h:AnalyticOnNhd ℂ f (ball 0 1)) (i:InjOn f (ball 0 1)) :
    ‖coeff (reciprocalAt f) 2‖ ≤ 1:=by
  have z0:(0:ℂ) ∈ ball (0:ℂ) 1:=mem_ball_self one_pos
  have d:=RM.deriv_ne_zero_of_injOn isOpen_ball h.differentiableOn i z0
  have q:reciprocalAt f 0 = 1:=by rw [reciprocalAt,dslope_same,div_self d]
  have out (w:ℂ) (hw:1 < ‖w‖):reciprocal (reciprocalAt f) w =
      deriv f 0 / (f w⁻¹-f 0):=by
    have ne:=norm_pos_iff.mp (zero_lt_one.trans hw)
    rw [reciprocal,reciprocalAt,dslope_of_ne _ (inv_ne_zero ne),slope_def_field,sub_zero]
    rw [div_div_eq_mul_div,← mul_div_assoc,mul_comm (deriv f 0),← mul_assoc,mul_inv_cancel₀ ne,one_mul]
  have neq (w:ℂ) (hw:1 < ‖w‖):f w⁻¹-f 0 ≠ 0 :=
    sub_ne_zero.mpr fun e => inv_ne_zero (norm_pos_iff.mp (zero_lt_one.trans hw))
      (i (outside hw) z0 e)
  apply firstArea (da h i) q
  · intro x hx y hy e
    rw [out x hx,out y hy] at e
    have se:=mul_left_cancel₀ d ((div_eq_div_iff (neq x hx) (neq y hy)).mp e)
    exact inv_injective (i (outside hx) (outside hy) (sub_left_injective se.symm))
  intro w hw
  rw [out w hw]
  exact div_ne_zero d (neq w hw)
end Distortion
end Tang
end
section
namespace Tang
namespace Distortion
variable {f g:ℂ → ℂ}
lemma twoProduct (hf:AnalyticAt ℂ f 0) (hg:AnalyticAt ℂ g 0) :
    iteratedDeriv 2 (fun z => f z*g z) 0 =
      f 0*iteratedDeriv 2 g 0 + 2*deriv f 0*deriv g 0 + iteratedDeriv 2 f 0*g 0:=by
  rw [iteratedDeriv_fun_mul hf.contDiffAt hg.contDiffAt]
  norm_num [Finset.sum_range_succ,Nat.choose]
lemma jet (hf:AnalyticAt ℂ f 0) (hg:AnalyticAt ℂ g 0) {c:ℂ}
    (eq:(fun z => f z*g z) =ᶠ[𝓝 0] (fun _ => c)) :
    deriv f 0*g 0 + f 0*deriv g 0 = 0 ∧
    f 0*iteratedDeriv 2 g 0 + 2*deriv f 0*deriv g 0 + iteratedDeriv 2 f 0*g 0 = 0:=by
  constructor
  · have h:=eq.deriv_eq (𝕜:=ℂ)
    rw [(hf.differentiableAt.hasDerivAt.fun_mul hg.differentiableAt.hasDerivAt).deriv,
      deriv_const] at h
    exact h
  have h:=eq.iteratedDeriv_eq 2 (𝕜:=ℂ)
  rw [twoProduct hf hg] at h
  simpa [iteratedDeriv_const] using h
lemma dsJet (h:AnalyticOnNhd ℂ f (ball 0 1)) (n:ℕ) :
    iteratedDeriv (n+1) f 0 = ((n+1:ℕ):ℂ)*iteratedDeriv n (dslope f 0) 0:=by
  rw [← prodD (dsAnal h 0 (mem_ball_self one_pos)) n]
  have E:(fun z => z * dslope f 0 z) = fun z => f z-f 0:=by
    funext z
    simpa [smul_eq_mul] using sub_smul_dslope f 0 z
  rw [E,iteratedDeriv_fun_sub (h 0 (mem_ball_self one_pos)).contDiffAt contDiffAt_const]
  simp [iteratedDeriv_const]
lemma invJet (h:AnalyticOnNhd ℂ f (ball 0 1)) (i:InjOn f (ball 0 1)) :
    2 * deriv f 0 * deriv (reciprocalAt f) 0 + iteratedDeriv 2 f 0 = 0 ∧
    3 * deriv f 0 * iteratedDeriv 2 (reciprocalAt f) 0 +
      3 * iteratedDeriv 2 f 0 * deriv (reciprocalAt f) 0 + iteratedDeriv 3 f 0 = 0:=by
  have z0:(0:ℂ) ∈ ball (0:ℂ) 1:=mem_ball_self one_pos
  have d:=RM.deriv_ne_zero_of_injOn isOpen_ball h.differentiableOn i z0
  have r:reciprocalAt f 0 = 1:=by rw [reciprocalAt,dslope_same,div_self d]
  have E:(fun z => reciprocalAt f z * dslope f 0 z) =ᶠ[𝓝 0] fun _ => deriv f 0:=by
    filter_upwards [isOpen_ball.mem_nhds z0] with w hw
    exact div_mul_cancel₀ _ (dsNZ h i hw)
  obtain ⟨j,k⟩:=jet (da h i 0 z0) (dsAnal h 0 z0) E
  rw [r,dslope_same] at j k
  rw [dsJet h 1,dsJet h 2]
  norm_num [iteratedDeriv_one]
  constructor
  · linear_combination 2*j
  · linear_combination 3*k
lemma sqrtJet (h:AnalyticAt ℂ f 0) (g0:AnalyticAt ℂ g 0)
    {c:ℂ} (eq:(fun z => deriv f z * (g z * g z)) =ᶠ[𝓝 0] (fun _ => c)) :
    iteratedDeriv 2 f 0 * (g 0)^2 + 2*deriv f 0*g 0*deriv g 0 = 0 ∧
    iteratedDeriv 3 f 0 * (g 0)^2 + 4*iteratedDeriv 2 f 0*g 0*deriv g 0 +
      2*deriv f 0*((deriv g 0)^2 + g 0*iteratedDeriv 2 g 0) = 0:=by
  obtain ⟨j,k⟩:=jet (g:=fun z => g z*g z) h.deriv (g0.mul g0) eq
  have E:=(g0.differentiableAt.hasDerivAt.fun_mul g0.differentiableAt.hasDerivAt).deriv
  rw [E] at j
  rw [E,twoProduct g0 g0] at k
  rw [iteratedDeriv_succ' (n:=1) (f:=f),iteratedDeriv_succ' (n:=2) (f:=f),
    iteratedDeriv_one]
  constructor
  · linear_combination j
  · linear_combination k
end Distortion
end Tang
end
section
namespace Tang
namespace Distortion
variable {f g:ℂ → ℂ}
lemma origin (h:AnalyticOnNhd ℂ f (ball 0 1)) (i:InjOn f (ball 0 1))
    (hg:AnalyticAt ℂ g 0) (ng:g 0 ≠ 0) {c:ℂ}
    (eq:(fun z => deriv f z * (g z * g z)) =ᶠ[𝓝 0] fun _ => c) :
    ‖deriv (deriv g) 0‖ ≤ 3 * ‖g 0‖:=by
  have z0:(0:ℂ) ∈ ball (0:ℂ) 1:=mem_ball_self one_pos
  have d:=RM.deriv_ne_zero_of_injOn isOpen_ball h.differentiableOn i z0
  obtain ⟨j,k⟩:=invJet h i
  obtain ⟨s,t⟩:=sqrtJet (h 0 z0) hg eq
  have J:iteratedDeriv 2 f 0 * g 0 + 2 * deriv f 0 * deriv g 0 = 0:=by
    apply mul_left_cancel₀ ng
    linear_combination s
  have E:deriv (reciprocalAt f) 0 * g 0 = deriv g 0:=by
    apply mul_left_cancel₀ (mul_ne_zero two_ne_zero d)
    linear_combination g 0 * j - J
  have K:3 * iteratedDeriv 2 (reciprocalAt f) 0 * g 0 = 2 * iteratedDeriv 2 g 0:=by
    apply mul_left_cancel₀ (mul_ne_zero d ng)
    linear_combination (g 0)^2 * k - t + deriv g 0 * J - (3 * iteratedDeriv 2 f 0 * g 0) * E
  have t2:deriv (deriv g) 0 = (3:ℂ) * coeff (reciprocalAt f) 2 * g 0:=by
    norm_num [coeff,Nat.factorial]
    rw [iteratedDeriv_succ' (n:=1) (f:=g),iteratedDeriv_one] at K
    linear_combination -K/2
  rw [t2,norm_mul,norm_mul]
  norm_num
  exact mul_le_mul_of_nonneg_right (by linarith [univalentCoeff h i]) (norm_nonneg _)
end Distortion
end Tang
end
section
namespace Tang
namespace Distortion
variable {f g:ℂ → ℂ} {z:ℂ}
noncomputable def shift (z w:ℂ):=(w + z) / (1 + starRingEnd ℂ z * w)
noncomputable def delta (z:ℂ):ℂ:=1 - (‖z‖:ℂ)^2
lemma shiftProps (hz:z ∈ ball (0:ℂ) 1) :
    (∀ w ∈ ball (0:ℂ) 1,1 + starRingEnd ℂ z * w ≠ 0) ∧
    MapsTo (shift z) (ball 0 1) (ball 0 1) ∧ InjOn (shift z) (ball 0 1) ∧
    (∀ w ∈ ball (0:ℂ) 1,
      HasDerivAt (shift z) (delta z / (1 + starRingEnd ℂ z * w)^2) w):=by
  have nz:‖-z‖ < 1:=by simpa using mem_ball_zero_iff.mp hz
  have K:=RM.mobius_props nz
  simp only [map_neg,neg_mul,sub_neg_eq_add,norm_neg] at K
  exact ⟨K.1,fun {w} hw => K.2.1 w hw,K.2.2⟩
lemma shift0 (z:ℂ):shift z 0 = z:=by simp [shift]
lemma shiftD (hz:z ∈ ball (0:ℂ) 1):HasDerivAt (shift z) (delta z) 0:=by
  simpa using (shiftProps hz).2.2.2 0 (mem_ball_self one_pos)
lemma shiftA (hz:z ∈ ball (0:ℂ) 1) :
    AnalyticOnNhd ℂ (shift z) (ball 0 1):=by
  refine DifferentiableOn.analyticOnNhd ?_ isOpen_ball
  intro w hw
  exact ((shiftProps hz).2.2.2 w hw).differentiableAt.differentiableWithinAt
lemma shiftDeriv (hz:z ∈ ball (0:ℂ) 1) (h:AnalyticOnNhd ℂ f (ball 0 1))
    {w:ℂ} (hw:w ∈ ball (0:ℂ) 1):deriv (f ∘ shift z) w =
      deriv f (shift z w) * (delta z / (1 + starRingEnd ℂ z * w)^2) :=
  ((h _ ((shiftProps hz).2.1 hw)).differentiableAt.hasDerivAt.comp w
    ((shiftProps hz).2.2.2 w hw)).deriv
noncomputable def halfShift (g:ℂ → ℂ) (z w:ℂ) :=
  (1 + starRingEnd ℂ z * w) * g (shift z w)
lemma halfD (hz:z ∈ ball (0:ℂ) 1) (hg:AnalyticOnNhd ℂ g (ball 0 1))
    {w:ℂ} (hw:w ∈ ball (0:ℂ) 1) :
    deriv (halfShift g z) w = starRingEnd ℂ z * g (shift z w) +
      deriv g (shift z w) * (delta z / (1 + starRingEnd ℂ z * w)):=by
  have m:=(shiftProps hz).2.1 hw
  have A:HasDerivAt (fun w => 1 + starRingEnd ℂ z * w) (starRingEnd ℂ z) w:=by
    simpa using (((hasDerivAt_id' w).const_mul (starRingEnd ℂ z)).const_add 1)
  have B:=(hg _ m).differentiableAt.hasDerivAt.comp w ((shiftProps hz).2.2.2 w hw)
  refine (A.fun_mul B).deriv.trans ?_
  simp only [Function.comp_apply]
  have n:=(shiftProps hz).1 w hw
  field_simp
lemma halfDD (hz:z ∈ ball (0:ℂ) 1) (hg:AnalyticOnNhd ℂ g (ball 0 1)) :
    deriv (deriv (halfShift g z)) 0 = deriv (deriv g) z * (delta z)^2:=by
  have near:deriv (halfShift g z) =ᶠ[𝓝 0] fun w => starRingEnd ℂ z * (g ∘ shift z) w +
      (deriv g ∘ shift z) w * (delta z / (1 + starRingEnd ℂ z * w)):=by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self (x:=(0:ℂ)) one_pos)] with w hw
    exact halfD hz hg hw
  have M:=(shiftProps hz).2.1 (mem_ball_self one_pos)
  have B:=(hg _ M).differentiableAt.hasDerivAt.comp 0 (shiftD hz)
  have D:=(hg.deriv _ M).differentiableAt.hasDerivAt.comp 0 (shiftD hz)
  have A:HasDerivAt (fun w => 1 + starRingEnd ℂ z * w) (starRingEnd ℂ z) 0:=by
    simpa using (((hasDerivAt_id' (0:ℂ)).const_mul (starRingEnd ℂ z)).const_add 1)
  have E:=(hasDerivAt_const (0:ℂ) (delta z)).fun_div A (by simp)
  rw [near.deriv_eq,((B.const_mul _).fun_add (D.fun_mul E)).deriv]
  simp [shift0]
  ring
end Distortion
end Tang
end
section
namespace Tang
namespace Distortion
variable {f g:ℂ → ℂ}
lemma normDelta {z:ℂ} (hz:z ∈ ball (0:ℂ) 1):‖delta z‖ = 1 - ‖z‖^2:=by
  rw [delta,← Complex.ofReal_pow,← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos]
  nlinarith [mem_ball_zero_iff.mp hz,norm_nonneg z]
lemma globalBound (h:AnalyticOnNhd ℂ f (ball 0 1)) (i:InjOn f (ball 0 1))
    (hg:AnalyticOnNhd ℂ g (ball 0 1))
    (eq:∀ z ∈ ball (0:ℂ) 1,deriv f z * (g z * g z) = 1)
    {z:ℂ} (hz:z ∈ ball (0:ℂ) 1) :
    ‖deriv (deriv g) z‖ * (1 - ‖z‖ ^ 2)^2 ≤ 3 * ‖g z‖:=by
  obtain ⟨n,m,j,d⟩:=shiftProps hz
  have z0:(0:ℂ) ∈ ball (0:ℂ) 1:=mem_ball_self one_pos
  have ca:AnalyticAt ℂ (halfShift g z) 0 :=
    (analyticAt_const.add (analyticAt_const.mul analyticAt_id)).mul
      ((hg _ (m z0)).comp (shiftA hz 0 z0))
  have nz:halfShift g z 0 ≠ 0:=by
    simp only [halfShift,mul_zero,add_zero,one_mul,shift0]
    exact fun e => by simpa [e] using eq z hz
  have loc:(fun w => deriv (f ∘ shift z) w * (halfShift g z w * halfShift g z w)) =ᶠ[𝓝 0]
      fun _ => delta z:=by
    filter_upwards [isOpen_ball.mem_nhds z0] with w hw
    rw [shiftDeriv hz h hw,halfShift]
    have den:=n _ hw
    calc _ = delta z * (deriv f (shift z w) * (g (shift z w) * g (shift z w))):=by field_simp
         _ = _:=by rw [eq _ (m hw),mul_one]
  have R:=origin (h.comp (shiftA hz) m) (i.comp j m) ca nz loc
  rw [halfDD hz hg,norm_mul,norm_pow,normDelta hz,halfShift,shift0,mul_zero,add_zero,one_mul] at R
  exact R
lemma cancel {z:ℂ} (hz:z ∈ ball (0:ℂ) 1) (h:AnalyticOnNhd ℂ f (ball 0 1))
    (hg:AnalyticOnNhd ℂ g (ball 0 1))
    (eq:∀ z ∈ ball (0:ℂ) 1,deriv f z * (g z * g z) = 1) :
    deriv (deriv f) z * g z + 2 * deriv f z * deriv g z = 0:=by
  have nz:g z ≠ 0:=fun e => by simpa [e] using eq z hz
  have near:(fun w => deriv f w * (g w * g w)) =ᶠ[𝓝 z] fun _ => (1:ℂ):=by
    filter_upwards [isOpen_ball.mem_nhds hz] using eq
  have D:=(hg z hz).differentiableAt.hasDerivAt
  have A:=(h.deriv z hz).differentiableAt.hasDerivAt
  have E:=near.deriv_eq (𝕜:=ℂ)
  rw [(A.fun_mul (D.fun_mul D)).deriv,deriv_const] at E
  apply mul_left_cancel₀ nz
  linear_combination E
noncomputable def solution (f g:ℂ → ℂ) (z:ℂ):=(f z - f 0) * g z * g 0
lemma twoD {z:ℂ} (hz:z ∈ ball (0:ℂ) 1) (h:AnalyticOnNhd ℂ f (ball 0 1))
    (hg:AnalyticOnNhd ℂ g (ball 0 1))
    (eq:∀ z ∈ ball (0:ℂ) 1,deriv f z * (g z * g z) = 1) :
    deriv (deriv (solution f g)) z = (f z - f 0) * deriv (deriv g) z * g 0:=by
  have u (w:ℂ) (hw:w ∈ ball (0:ℂ) 1) :=
    ((((h _ hw).differentiableAt.hasDerivAt.sub_const (f 0)).fun_mul
      (hg _ hw).differentiableAt.hasDerivAt).mul_const (g 0)).deriv
  have near:deriv (solution f g) =ᶠ[𝓝 z] fun w =>
      (deriv f w * g w + (f w - f 0) * deriv g w) * g 0:=by
    filter_upwards [isOpen_ball.mem_nhds hz] using u
  have A:=(h.deriv z hz).differentiableAt.hasDerivAt.fun_mul
    (hg z hz).differentiableAt.hasDerivAt
  have B:=((h z hz).differentiableAt.hasDerivAt.sub_const (f 0)).fun_mul
    (hg.deriv z hz).differentiableAt.hasDerivAt
  rw [near.deriv_eq,((A.fun_add B).mul_const (g 0)).deriv]
  linear_combination g 0 * cancel hz h hg eq
end Distortion
end Tang
end
section
namespace Tang
namespace Distortion
noncomputable def valY (t:ℝ):=t / Real.sqrt (1-t^2)
noncomputable def rate (t:ℝ):=1 / ((1-t^2) * Real.sqrt (1-t^2))
lemma auxPos {t:ℝ} (ht:t ∈ Ico (0:ℝ) 1):0 < 1-t^2:=by
  nlinarith [ht.1,ht.2]
lemma dY {t:ℝ} (ht:t ∈ Ico (0:ℝ) 1):HasDerivAt valY (rate t) t:=by
  have q:=auxPos ht
  have r:=Real.sqrt_pos.mpr q
  have B:=((hasDerivAt_id' t).pow 2).const_sub 1
  convert (hasDerivAt_id' t).fun_div (B.sqrt q.ne') r.ne' using 1 <;> try rfl
  norm_num [rate,Pi.pow_apply]
  field_simp
  nlinarith [Real.sq_sqrt q.le]
lemma dRate {t:ℝ} (ht:t ∈ Ico (0:ℝ) 1) :
    HasDerivAt rate (3 * valY t / (1-t^2)^2) t:=by
  have q:=auxPos ht
  have r:=Real.sqrt_pos.mpr q
  have B:=((hasDerivAt_id' t).pow 2).const_sub 1
  convert (hasDerivAt_const t (1:ℝ)).fun_div
    (B.fun_mul (B.sqrt q.ne')) (mul_ne_zero q.ne' r.ne') using 1 <;> try rfl
  norm_num [valY,Pi.pow_apply]
  field_simp
  nlinarith [congrArg (fun s => (t:ℝ) * s) (Real.sq_sqrt q.le)]
lemma ratePos {t:ℝ} (ht:t ∈ Ico (0:ℝ) 1):0 < rate t :=
  one_div_pos.mpr (mul_pos (auxPos ht) (Real.sqrt_pos.mpr (auxPos ht)))
lemma rayCompare {u:ℂ} (hu:‖u‖ = 1) {r:ℝ} (hr:r ∈ Ico (0:ℝ) 1)
    {f:ℂ → ℂ} (h:AnalyticOnNhd ℂ f (ball 0 1))
    {a b:ℝ → ℝ} (d:∀ t ∈ Icc 0 r,HasDerivAt a (b t) t)
    (bound:∀ t ∈ Icc 0 r,‖deriv f (u*t)‖ ≤ b t) :
    ∀ t ∈ Icc 0 r,‖f (u*t)-f 0‖ ≤ a t-a 0:=by
  have D (t:ℝ) (ht:t ∈ Icc 0 r) :
      HasDerivAt (fun x:ℝ => f (u*x)) (u * deriv f (u*t)) t:=by
    have m:u*t ∈ ball (0:ℂ) 1:=by
      rw [mem_ball_zero_iff,norm_mul,hu,one_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ht.1]
      exact ht.2.trans_lt hr.2
    have eq:=(h _ m).differentiableAt.hasDerivAt.scomp (t:ℂ)
      (h:=fun s:ℂ => u*s) ((hasDerivAt_id' (t:ℂ)).const_mul u)
    simpa [Function.comp_def] using eq.comp_ofReal
  have J:Ico (0:ℝ) r ⊆ Icc 0 r:=Ico_subset_Icc_self
  intro t ht
  refine image_norm_le_of_norm_deriv_right_le_deriv_boundary'
    (show ContinuousOn (fun x:ℝ => f (u*x) - f 0) (Icc 0 r) from
      fun x hx => ((D x hx).sub_const _).continuousAt.continuousWithinAt)
    (f':=fun x => u * deriv f (u*x)) (fun x hx => ((D x (J hx)).sub_const _).hasDerivWithinAt)
    (B':=b) ?_ (show ContinuousOn (fun x => a x - a 0) (Icc 0 r) from
      fun x hx => ((d x hx).sub_const _).continuousAt.continuousWithinAt)
    (fun x hx => ((d x (J hx)).sub_const _).hasDerivWithinAt) ?_ ht
  · simp
  intro x hx
  rw [norm_mul,hu,one_mul]
  exact bound x (J hx)
end Distortion
end Tang
end
section
namespace Tang
namespace Distortion
variable {H:ℂ → ℂ}
lemma unitRay (h:AnalyticOnNhd ℂ H (ball 0 1))
    (e:H 0 = 0) (d:deriv H 0 = 1)
    (b:∀ w ∈ ball (0:ℂ) 1,‖deriv (deriv H) w‖ * (1 - ‖w‖^2)^2 ≤ 3 * ‖H w‖)
    {r:ℝ} (hr:r ∈ Ico (0:ℝ) 1) {u:ℂ} (hu:‖u‖ = 1) :
    ‖H (u*r)‖ ≤ valY r:=by
  have sub:Icc 0 r ⊆ Ico (0:ℝ) 1:=fun _ hx => ⟨hx.1,hx.2.trans_lt hr.2⟩
  have nr (t:ℝ) (ht:t ∈ Icc 0 r):‖u*t‖ = t:=by
    rw [norm_mul,hu,one_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ht.1]
  have m (t:ℝ) (ht:t ∈ Icc 0 r):u*t ∈ ball (0:ℂ) 1 :=
    mem_ball_zero_iff.mpr ((nr _ ht).trans_lt (sub ht).2)
  let W (s:ℝ):=‖deriv H (u*s)‖ / rate s
  have wc:ContinuousOn W (Icc 0 r) :=
    ((h.deriv.continuousOn.comp (continuous_const.mul Complex.continuous_ofReal).continuousOn
      m).norm).div (fun _ ht => (dRate (sub ht)).continuousAt.continuousWithinAt)
      (fun _ ht => (ratePos (sub ht)).ne')
  obtain ⟨s,hs,peak⟩:=isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hr.1) wc
  let M:=W s
  have bound (t:ℝ) (ht:t ∈ Icc 0 r):‖deriv H (u*t)‖ ≤ M * rate t :=
    (div_le_iff₀ (ratePos (sub ht))).mp (peak ht)
  have head (t:ℝ) (ht:t ∈ Icc 0 r):‖H (u*t)‖ ≤ M * valY t:=by
    simpa [e,valY] using rayCompare hu hr h (a:=fun x => M * valY x)
      (b:=fun x => M * rate x) (fun _ hx => (dY (sub hx)).const_mul _) bound t ht
  have tail (t:ℝ) (ht:t ∈ Icc 0 r) :
      ‖deriv (deriv H) (u*t)‖ ≤ M * (3 * valY t / (1-t^2)^2):=by
    have A:=b _ (m _ ht)
    rw [nr _ ht] at A
    rw [← mul_div_assoc]
    apply (le_div_iff₀ (pow_pos (auxPos (sub ht)) 2)).mpr
    linarith [head _ ht]
  have uB:=rayCompare hu hr h.deriv (a:=fun x => M * rate x)
    (b:=fun x => M * (3 * valY x / (1-x^2)^2))
    (fun _ hx => (dRate (sub hx)).const_mul _) tail s hs
  have rr:rate 0 = 1:=by norm_num [rate]
  rw [d,rr,mul_one] at uB
  have sat:‖deriv H (u*s)‖ = M * rate s :=
    (div_eq_iff (ratePos (sub hs)).ne').mp rfl
  have tri:=norm_sub_norm_le (deriv H (u*s)) 1
  rw [norm_one] at tri
  have low:0 ≤ valY r:=div_nonneg hr.1 (Real.sqrt_nonneg _)
  exact (head _ (right_mem_Icc.mpr hr.1)).trans (mul_le_of_le_one_left low (by linarith))
lemma compare (h:AnalyticOnNhd ℂ H (ball 0 1))
    (e:H 0 = 0) (d:deriv H 0 = 1)
    (b:∀ w ∈ ball (0:ℂ) 1,‖deriv (deriv H) w‖ * (1 - ‖w‖^2)^2 ≤ 3 * ‖H w‖)
    {z:ℂ} (hz:z ∈ ball (0:ℂ) 1) :
    ‖H z‖^2 * (1 - ‖z‖^2) ≤ ‖z‖^2:=by
  rcases eq_or_ne z 0 with rfl|nz
  · simp [e]
  have p:=norm_pos_iff.mpr nz
  have hr:‖z‖ ∈ Ico (0:ℝ) 1:=⟨p.le,mem_ball_zero_iff.mp hz⟩
  have hu:‖z / (‖z‖:ℂ)‖ = 1:=by
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos p,div_self p.ne']
  have R:=unitRay h e d b hr hu
  rw [div_mul_cancel₀ _ (by exact_mod_cast p.ne'),valY] at R
  have y:=(le_div_iff₀ (Real.sqrt_pos.mpr (auxPos hr))).mp R
  have sq:=pow_le_pow_left₀ (show 0 ≤ ‖H z‖ * Real.sqrt (1-‖z‖^2) by positivity) y 2
  rwa [mul_pow,Real.sq_sqrt (auxPos hr).le] at sq
end Distortion
end Tang
end
section
namespace Tang
namespace Distortion
variable {p:ℂ[X]} {U:Set ℂ} {F G f g:ℂ → ℂ}
lemma solutionBound (h:AnalyticOnNhd ℂ f (ball 0 1)) (i:InjOn f (ball 0 1))
    (hg:AnalyticOnNhd ℂ g (ball 0 1))
    (eq:∀ z ∈ ball (0:ℂ) 1,deriv f z * (g z * g z) = 1)
    {z:ℂ} (hz:z ∈ ball (0:ℂ) 1) :
    ‖f z - f 0‖^2 * (1 - ‖z‖^2) ≤ ‖z‖^2 * (‖deriv f z‖ * ‖deriv f 0‖):=by
  have z0:(0:ℂ) ∈ ball (0:ℂ) 1:=mem_ball_self one_pos
  have a:AnalyticOnNhd ℂ (solution f g) (ball 0 1) :=
    ((h.sub analyticOnNhd_const).mul hg).mul analyticOnNhd_const
  have d:deriv (solution f g) 0 = 1:=by
    refine ((((h _ z0).differentiableAt.hasDerivAt.sub_const (f 0)).fun_mul
      (hg _ z0).differentiableAt.hasDerivAt).mul_const (g 0)).deriv.trans ?_
    simpa [mul_assoc] using eq 0 z0
  have b (w:ℂ) (hw:w ∈ ball (0:ℂ) 1) :
      ‖deriv (deriv (solution f g)) w‖ * (1 - ‖w‖^2)^2 ≤ 3 * ‖solution f g w‖:=by
    rw [twoD hw h hg eq,solution]
    simp only [norm_mul]
    have E:=globalBound h i hg eq hw
    linear_combination ‖f w - f 0‖ * ‖g 0‖ * E
  have c:=compare a (by simp [solution]) d b hz
  have k (w:ℂ) (hw:w ∈ ball (0:ℂ) 1):‖g w‖^2 * ‖deriv f w‖ = 1:=by
    rw [sq,mul_comm,← norm_mul,← norm_mul,eq _ hw,norm_one]
  apply le_trans _ (mul_le_mul_of_nonneg_right c
    (show 0 ≤ ‖deriv f z‖ * ‖deriv f 0‖ by positivity))
  simp only [solution,norm_mul,mul_pow]
  rw [show ‖f z - f 0‖^2 * ‖g z‖^2 * ‖g 0‖^2 * (1 - ‖z‖^2) *
      (‖deriv f z‖ * ‖deriv f 0‖) =
    ‖f z - f 0‖^2 * (1 - ‖z‖^2) * (‖g z‖^2 * ‖deriv f z‖) *
      (‖g 0‖^2 * ‖deriv f 0‖) by ring,k z hz,k _ z0,mul_one,mul_one]
lemma slopeBound (C:Full p U F G) {z:ℂ} (hz:z ∈ ball (0:ℂ) 1) :
    ‖dslope F 0 z‖^2 * (1-‖z‖^2) ≤ ‖deriv F z‖ * ‖deriv F 0‖:=by
  rcases eq_or_ne z 0 with rfl|nz
  · simp [sq]
  obtain ⟨g,d,e⟩:=C.derivSqrt
  have ng (w:ℂ) (hw:w ∈ ball (0:ℂ) 1):g w ≠ 0 :=
    fun h => C.regular w hw (by rw [← e _ hw,h]; norm_num)
  have a:AnalyticOnNhd ℂ (fun w => (g w)⁻¹) (ball 0 1):=fun w hw =>
    (d _ hw).inv (ng _ hw)
  have E:∀ w ∈ ball (0:ℂ) 1,deriv F w * ((g w)⁻¹ * (g w)⁻¹) = 1:=by
    intro w hw
    have hn:=ng _ hw
    rw [← e w hw]
    field_simp
  have b:=solutionBound C.fdiff C.finj a E hz
  have ht:0 < ‖z‖:=norm_pos_iff.mpr nz
  rw [dslope_of_ne _ nz,slope_def_field,sub_zero,norm_div,div_pow,div_mul_eq_mul_div]
  exact (div_le_iff₀ (pow_pos ht 2)).mpr (b.trans_eq (mul_comm _ _))
end Distortion
end Tang
end
section
namespace Tang
namespace Distortion
variable {p:ℂ[X]} {U:Set ℂ} {F G f g:ℂ → ℂ}
lemma centered (C:Chart p U F G) (h:DifferentiableOn ℂ f (ball 0 1))
    (m:MapsTo f (ball 0 1) U) (e:f 0 = F 0) :
    ‖deriv f 0‖ ≤ ‖deriv F 0‖:=by
  have z0:(0:ℂ) ∈ ball (0:ℂ) 1:=mem_ball_self one_pos
  have a:=C.gd.comp h m
  have at0:(G ∘ f) 0 = 0:=by rw [Function.comp_apply,e,C.gf z0]
  have b:MapsTo (G ∘ f) (ball 0 1) (closedBall ((G ∘ f) 0) 1):=by
    rw [at0]
    exact (C.gmap.comp m).mono_right ball_subset_closedBall
  have B:=Complex.norm_deriv_le_one_of_mapsTo_ball a b one_pos
  have d:=(C.fdiff _ (C.gmap (m z0))).differentiableAt.hasDerivAt.comp 0
    (a.differentiableAt (isOpen_ball.mem_nhds z0)).hasDerivAt
  have E:F ∘ (G ∘ f) =ᶠ[𝓝 0] f:=by
    filter_upwards [isOpen_ball.mem_nhds z0] with w hw using C.fg (m hw)
  have de:deriv f 0 = deriv F ((G ∘ f) 0) * deriv (G ∘ f) 0:=E.deriv_eq.symm.trans d.deriv
  rw [de,at0,norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) B
lemma comparison (C:Full p U F G) (D:Chart p U f g)
    {z:ℂ} (hz:z ∈ ball (0:ℂ) 1) (fz:F z = f 0) :
    ‖dslope F 0 z‖ * (1 - ‖z‖^2) ≤ Real.sqrt (‖deriv F 0‖ * ‖deriv f 0‖):=by
  have z0:(0:ℂ) ∈ ball (0:ℂ) 1:=mem_ball_self one_pos
  have m:=(shiftProps hz).2.1
  have d:=centered D (C.fd.comp (shiftA hz).differentiableOn m)
    (C.fmap.comp m) (by rw [Function.comp_apply,shift0,fz])
  rw [shiftDeriv hz C.fdiff z0,shift0,mul_zero,add_zero,one_pow,div_one,norm_mul,normDelta hz] at d
  have h:=slopeBound C hz
  have B:=(mul_le_mul_of_nonneg_right h
    (show 0 ≤ 1-‖z‖^2 from (auxPos ⟨norm_nonneg _,mem_ball_zero_iff.mp hz⟩).le))
  refine Real.le_sqrt_of_sq_le ?_
  linear_combination B + ‖deriv F 0‖ * d
lemma multiplicative (C:Full p U F G) (D:Chart p U f g)
    {z:ℂ} (hz:z ∈ ball (0:ℂ) 1) (fz:F z = f 0) {n:ℝ} (hn:0 ≤ n) :
    (n * ‖dslope F 0 z‖)^2 ≤
      (n * ‖F 0 - f 0‖)^2 + (n * ‖dslope F 0 z‖) *
        Real.sqrt ((n * ‖deriv F 0‖) * (n * ‖deriv f 0‖)):=by
  have e:‖F 0 - f 0‖ = ‖z‖ * ‖dslope F 0 z‖:=by
    rw [norm_sub_rev,← fz,← norm_mul]
    simpa only [smul_eq_mul,sub_zero] using congrArg norm (sub_smul_dslope F 0 z).symm
  have sq:Real.sqrt ((n * ‖deriv F 0‖) * (n * ‖deriv f 0‖)) =
      n * Real.sqrt (‖deriv F 0‖ * ‖deriv f 0‖):=by
    rw [show (n * ‖deriv F 0‖) * (n * ‖deriv f 0‖) =
      n^2 * (‖deriv F 0‖ * ‖deriv f 0‖) by ring,
      Real.sqrt_mul (sq_nonneg n),Real.sqrt_sq hn]
  rw [e,sq]
  linear_combination n^2 * ‖dslope F 0 z‖ * comparison C D hz fz
end Distortion
end Tang
end
section
namespace Tang
namespace Hull
lemma mesh {f:ℝ → ℂ} (hf:Continuous f) {ε:ℝ} (ep:0 < ε) :
    ∃ (k:ℕ) (u:ℕ → ℝ),Monotone u ∧ u 0 = -π ∧ u k = π ∧
      ∀ t ∈ Icc (-π) π,∃ j ≤ k,‖f t - f (u j)‖ ≤ ε:=by
  have h:=isCompact_Icc.uniformContinuousOn_of_continuous (hf.continuousOn
    (s:=Icc (-π) π))
  obtain ⟨δ,dpos,close⟩:=Metric.uniformContinuousOn_iff.mp h ε ep
  obtain ⟨k,large⟩:=exists_nat_gt (2*π/δ)
  have kp:(0:ℝ) < k:=by exact lt_trans (by positivity) large
  let w:=2*π / (k:ℝ)
  have wp:0 < w:=by unfold w; positivity
  have times:(k:ℝ)*w = 2*π:=by unfold w; field_simp
  have wd:w < δ:=(div_lt_iff₀ kp).mpr (by linarith [(div_lt_iff₀ dpos).mp large])
  let u (j:ℕ):=(j:ℝ)*w - π
  refine ⟨k,u,fun i j le => sub_le_sub ?_ le_rfl,by simp [u],by simp [u,times]; ring,?_⟩
  · exact mul_le_mul_of_nonneg_right (by exact_mod_cast le) wp.le
  intro t ht
  let j:=⌊(t+π)/w⌋₊
  have divp:0 ≤ (t+π)/w:=div_nonneg (by linarith [ht.1]) wp.le
  have low:(j:ℝ)*w ≤ t+π:=(le_div_iff₀ wp).mp (Nat.floor_le divp)
  have high:t+π < ((j:ℝ)+1)*w:=(div_lt_iff₀ wp).mp (Nat.lt_floor_add_one _)
  have small:(j:ℝ) ≤ k:=le_of_mul_le_mul_right (by linarith [ht.2]) wp
  refine ⟨j,by exact_mod_cast small,?_⟩
  have pr:0 ≤ (j:ℝ)*w:=by positivity
  have ju:u j ∈ Icc (-π) π:=by unfold u; constructor <;> linarith [ht.2]
  have dis:dist t (u j) < δ:=by
    rw [Real.dist_eq,abs_lt]
    unfold u
    constructor <;> linarith
  simpa only [dist_eq_norm] using (close t ht (u j) ju dis).le
end Hull
end Tang
end
end
section
open MeasureTheory Filter
open scoped Topology ENNReal NNReal
namespace Tang.EHP
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/69f23a8d045c7f82970a4b55df4c9b165e0e4b76/proofs/Erdos114.erdos_114.R1.H2.R1.H1.R2.H1.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H3.lean#L1478-L1497 (via LTS Wiki)
theorem integral_abs_sin_pi:(∫ θ in (0:ℝ)..Real.pi,|Real.sin θ|) = 2:=by
  have heq:(∫ θ in (0:ℝ)..Real.pi,|Real.sin θ|) =
      ∫ θ in (0:ℝ)..Real.pi,Real.sin θ:=by
    apply intervalIntegral.integral_congr
    intro θ hθ
    rw [Set.uIcc_of_le Real.pi_pos.le] at hθ
    exact abs_of_nonneg (Real.sin_nonneg_of_mem_Icc hθ)
  rw [heq,integral_sin]
  norm_num
theorem integral_abs_sin_sub (a:ℝ) :
    (∫ θ in (0:ℝ)..Real.pi,|Real.sin (a - θ)|) = 2:=by
  have hper:Function.Periodic (fun θ:ℝ => |Real.sin θ|) Real.pi:=by
    intro θ
    simp [Real.sin_add_pi]
  rw [intervalIntegral.integral_comp_sub_left (fun θ:ℝ => |Real.sin θ|) a]
  have h:=hper.intervalIntegral_add_eq (a - Real.pi) 0
  simpa only [sub_add_cancel,sub_zero,zero_add,integral_abs_sin_pi] using h
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8a2760658754b6348277942cfb8aff03c7f792c6/proofs/Erdos114.erdos_114.R1.H2.R1.H4.R2.H4.R1.H2.R1.H3.lean#L2100-L2123 (via LTS Wiki)
theorem integral_absolute_normal_projection (v:ℂ) :
    (∫ θ in (0:ℝ)..Real.pi,
      |(Complex.exp (-(θ:ℂ) * Complex.I) * v).im|) = 2 * ‖v‖:=by
  have heq (θ:ℝ):|(Complex.exp (-(θ:ℂ) * Complex.I) * v).im| =
      ‖v‖ * |Real.sin (v.arg - θ)|:=by
    have hc:Complex.exp (-(θ:ℂ) * Complex.I) * v =
        (‖v‖:ℂ) * Complex.exp (((v.arg - θ:ℝ):ℂ) * Complex.I):=by
      calc
        Complex.exp (-(θ:ℂ) * Complex.I) * v =
            Complex.exp (-(θ:ℂ) * Complex.I) *
              ((‖v‖:ℂ) * Complex.exp ((v.arg:ℂ) * Complex.I)) :=
          congrArg _ (Complex.norm_mul_exp_arg_mul_I v).symm
        _ = (‖v‖:ℂ) * (Complex.exp (-(θ:ℂ) * Complex.I) *
              Complex.exp ((v.arg:ℂ) * Complex.I)):=by ring
        _ = _:=by
          rw [← Complex.exp_add]
          congr 2
          push_cast
          ring
    rw [hc]
    simp [Complex.mul_im,Complex.exp_im,abs_mul,abs_of_nonneg (norm_nonneg v)]
  simp_rw [heq]
  rw [intervalIntegral.integral_const_mul,integral_abs_sin_sub]
  ring
end Tang.EHP
end
section
open Set MeasureTheory MeasureTheory.Measure Polynomial ENNReal Metric Filter Topology Erdos1044
open scoped Real
section
namespace Tang
namespace Hull
variable {p:ℂ[X]} {U:Set ℂ} {F G:ℂ → ℂ}
lemma outline (C:Full p U F G) (hp:0 < p.natDegree)
    {L:ℝ} (hl:Erdos1041.length (frontier U) ≤ ENNReal.ofReal L)
    (lp:0 ≤ L) {ε:ℝ} (ep:0 < ε) :
    ∃ (k:ℕ) (X:ℕ → ℂ),X 0 = X k ∧
      (∑ j ∈ Finset.range k,‖X (j+1) - X j‖) ≤ L ∧
      ∀ w ∈ frontier U,∃ j ≤ k,‖w - X j‖ ≤ ε:=by
  let f (t:ℝ):=F (Circle.exp t)
  have on (t:ℝ):(Circle.exp t:ℂ) ∈ sphere (0:ℂ) 1:=by simp
  have cont:Continuous f :=
    C.cont.comp_continuous (continuous_subtypeVal.comp Circle.exp.continuous)
      (fun t => sphere_subset_closedBall (on t))
  obtain ⟨k,u,mono,u0,uk,ap⟩:=mesh cont ep
  let T:=insert (f π) {x | p.derivative.IsRoot x}
  have fin:T.Finite:=(finite_setOfPred_isRoot (derivative_ne_zero.mpr hp.ne')).insert _
  have inter:Icc (u 0) (u k) = Icc (-π) π:=by rw [u0,uk]
  have inj:InjOn f (Icc (u 0) (u k) \ f ⁻¹' T):=by
    rw [inter]
    have I (x:ℝ) (hx:x ∈ Icc (-π) π \ f ⁻¹' T):x ∈ Ico (-π) π :=
      ⟨hx.1.1,hx.1.2.lt_of_ne fun e => hx.2 (e ▸ mem_insert _ _)⟩
    intro x hx y hy e
    have xx:(Circle.exp x:ℂ) ∈ sphere (0:ℂ) 1 \ (F ⁻¹' {w | p.derivative.IsRoot w}) :=
      ⟨on _,fun w => hx.2 (Or.inr w)⟩
    have yy:(Circle.exp y:ℂ) ∈ sphere (0:ℂ) 1 \ (F ⁻¹' {w | p.derivative.IsRoot w}) :=
      ⟨on _,fun w => hy.2 (Or.inr w)⟩
    exact (Circle.exp_injOn_Ico (by linarith:π - (-π) ≤ 2*π)) (I _ hx) (I _ hy)
      (Subtype.ext (C.normal xx yy e))
  refine ⟨k,fun j => f (u j),?_,?_,?_⟩
  · simp [u0,uk,f,Circle.coe_exp,Complex.exp_neg,Complex.exp_pi_mul_I]
  · apply (ENNReal.ofReal_le_ofReal_iff lp).mp
    rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => norm_nonneg _)]
    have sub:f '' Icc (u 0) (u k) ⊆ frontier U:=by
      rw [← C.boundary]
      exact fun _ ⟨t,_,e⟩ => ⟨_,on t,e⟩
    simpa only [edist_dist,dist_eq_norm] using
      (arcChords fin mono k cont.continuousOn inj).trans ((measure_mono sub).trans hl)
  rw [← C.boundary]
  rintro _ ⟨w,hw,rfl⟩
  have arg:(Circle.exp w.arg:ℂ) = w:=by
    simpa [Circle.coe_exp,mem_sphere_zero_iff_norm.mp hw] using Complex.norm_mul_exp_arg_mul_I w
  obtain ⟨j,jk,close⟩:=ap _ ⟨(Complex.neg_pi_lt_arg w).le,Complex.arg_le_pi _⟩
  exact ⟨j,jk,by simpa only [f,arg] using close⟩
end Hull
end Tang
end
section
namespace Tang
namespace Hull
noncomputable def un (θ:ℝ):ℂ:=Complex.exp (-(θ:ℂ) * Complex.I)
noncomputable def pr (θ:ℝ) (w:ℂ):ℝ:=(un θ * w).re
lemma nc (t:ℝ):‖un t‖ = 1:=by simp [un,Complex.norm_exp]
lemma pc (w:ℂ):Continuous (fun t => pr t w):=by unfold pr un; fun_prop
lemma ps (w:ℂ) (t:ℝ):pr (t+π) w = -pr t w:=by
  simp [pr,un,add_mul,Complex.exp_add,Complex.exp_neg,Complex.exp_pi_mul_I]
lemma pp (w:ℂ):Function.Periodic (fun t => pr t w) (2*π):=by
  intro t
  simp only [two_mul,← add_assoc,ps,neg_neg]
lemma pd (x y:ℂ) (t:ℝ):pr t x - pr t y = pr t (x-y):=by
  simp [pr,mul_sub]
lemma pl (x y:ℂ) (t:ℝ):pr t x - pr t y ≤ ‖x-y‖:=by
  rw [pd]
  exact (Complex.re_le_norm _).trans_eq (by rw [norm_mul,nc,one_mul])
lemma pa (x:ℂ):(∫ t in (0:ℝ)..π,|pr t x|) = 2*‖x‖:=by
  simpa [pr,un,← mul_assoc] using EHP.integral_absolute_normal_projection (x * Complex.I)
noncomputable def fluct (y:ℕ → ℝ) (k:ℕ) :=
  ∑ j ∈ Finset.range k,|y (j+1) - y j|
lemma diff (y:ℕ → ℝ) {i k:ℕ} (ik:i ≤ k) :
    |y k - y i| ≤ fluct y k - fluct y i:=by
  induction k,ik using Nat.le_induction with
  | base => simp
  | succ k _ ih =>
    have t:=abs_add_le (y (k+1) - y k) (y k - y i)
    rw [sub_add_sub_cancel] at t
    unfold fluct at *
    rw [Finset.sum_range_succ]
    linarith
lemma cycle (y:ℕ → ℝ) {k:ℕ} (e:y 0 = y k)
    {i j:ℕ} (hi:i ≤ k) (hj:j ≤ k) :
    2*(y i - y j) ≤ fluct y k:=by
  have u {l m:ℕ} (lm:l ≤ m) (mk:m ≤ k):2*|y m - y l| ≤ fluct y k:=by
    have head:=diff y (Nat.zero_le l)
    have body:=diff y lm
    have tail:=diff y mk
    have cross:=abs_add_le (y l - y 0) (y 0 - y m)
    rw [sub_add_sub_cancel,abs_sub_comm (y l)] at cross
    rw [← e] at tail
    have start:fluct y 0 = 0:=by simp [fluct]
    linarith
  rcases le_total j i with ji|ij
  · linarith [u ji hi,le_abs_self (y i-y j)]
  have t:=u ij hj
  rw [abs_sub_comm] at t
  linarith [le_abs_self (y i-y j)]
lemma variation {X:ℕ → ℂ} {k:ℕ} (e:X 0 = X k)
    {i j:ℕ} (hi:i ≤ k) (hj:j ≤ k) (t:ℝ) :
    2*(pr t (X i) - pr t (X j)) ≤
      ∑ l ∈ Finset.range k,|pr t (X (l+1) - X l)|:=by
  simpa only [fluct,pd] using cycle (fun j => pr t (X j)) (congrArg (pr t) e) hi hj
end Hull
end Tang
end
section
namespace Tang
namespace Hull
variable {p:ℂ[X]} {U:Set ℂ} {F G:ℂ → ℂ}
lemma split {H:ℝ → ℝ} (h:Continuous H) :
    (∫ t in (0:ℝ)..π,H t + H (t+π)) = ∫ t in (0:ℝ)..2*π,H t:=by
  have k:Continuous (fun t => H (t+π)):=h.comp (continuous_id.add continuous_const)
  rw [intervalIntegral.integral_add (h.intervalIntegrable _ _) (k.intervalIntegrable _ _),
    intervalIntegral.integral_comp_add_right,zero_add,two_mul,
    intervalIntegral.integral_add_adjacent_intervals (h.intervalIntegrable _ _)
      (h.intervalIntegrable _ _)]
lemma polygon {H:ℝ → ℝ} (h:Continuous H) {n δ:ℝ}
    (k:ℕ) (X:ℕ → ℂ)
    (bound:∀ t:ℝ,H t + H (t+π) ≤
      n / 2 * (∑ l ∈ Finset.range k,|pr t (X (l+1) - X l)|) + 2*δ) :
    (∫ t in (0:ℝ)..2*π,H t) ≤ n * (∑ l ∈ Finset.range k,‖X (l+1) - X l‖) + 2*π*δ:=by
  let f (l:ℕ) (t:ℝ):=|pr t (X (l+1) - X l)|
  let s (t:ℝ):=∑ l ∈ Finset.range k,f l t
  have fc (l:ℕ):Continuous (f l):=(pc _).abs
  have sc:Continuous s:=continuous_finsetSum _ (fun i _ => fc i)
  have hc:Continuous (fun t => H t + H (t+π)) :=
    h.add (h.comp (continuous_id.add continuous_const))
  have cc:Continuous (fun t => n/2 * s t + 2*δ) :=
    (continuous_const.mul sc).add continuous_const
  have L:=intervalIntegral.integral_mono_on (μ:=volume) Real.pi_pos.le
    (hc.intervalIntegrable 0 π) (cc.intervalIntegrable 0 π) (fun t _ => bound t)
  have id:(∫ t in (0:ℝ)..π,s t) = 2 * ∑ l ∈ Finset.range k,‖X (l+1) - X l‖:=by
    rw [Finset.mul_sum]
    exact (intervalIntegral.integral_finsetSum (μ:=volume) (f:=f) (s:=Finset.range k)
      (fun i _ => (fc i).intervalIntegrable 0 π)).trans (Finset.sum_congr rfl (fun i _ => pa _))
  rw [split h,intervalIntegral.integral_add (f:=fun t => n/2 * s t)
    ((continuous_const.mul sc).intervalIntegrable _ _) intervalIntegrable_const,
    intervalIntegral.integral_const_mul,id,intervalIntegral.integral_const,
    sub_zero,smul_eq_mul] at L
  linarith
lemma supportBound (C:Full p U F G) (hp:0 < p.natDegree)
    {L:ℝ} (hl:Erdos1041.length (frontier U) ≤ ENNReal.ofReal L)
    (lp:0 ≤ L) {H:ℝ → ℝ} (h:Continuous H) {n η:ℝ} (np:0 < n)
    (bound:∀ t:ℝ,∃ w ∈ frontier U,H t ≤ n * pr t w + η) :
    (∫ t in (0:ℝ)..2*π,H t) ≤ n * L + 2*π*η:=by
  by_contra! gap
  let ε:=((∫ t in (0:ℝ)..2*π,H t) - (n*L + 2*π*η))/(4*π*n)
  have ep:0 < ε:=div_pos (sub_pos.mpr gap) (by positivity)
  obtain ⟨k,X,cycle,len,ap⟩:=outline C hp hl lp ep
  have b (t:ℝ):∃ j ≤ k,H t ≤ n * pr t (X j) + (η+n*ε):=by
    obtain ⟨w,hw,A⟩:=bound t
    obtain ⟨j,jk,E⟩:=ap w hw
    refine ⟨j,jk,?_⟩
    linarith [mul_le_mul_of_nonneg_left ((pl _ _ t).trans E) np.le]
  have val:=polygon h (n:=n) (δ:=η+n*ε) k X (by
    intro t
    obtain ⟨i,ik,I⟩:=b t
    obtain ⟨j,jk,J⟩:=b (t+π)
    rw [ps] at J
    linarith [mul_le_mul_of_nonneg_left (variation cycle ik jk t) np.le])
  have E:ε*(4*π*n) = (∫ t in (0:ℝ)..2*π,H t) - (n*L + 2*π*η) :=
    div_mul_cancel₀ _ (by positivity)
  linarith [mul_le_mul_of_nonneg_left len np.le]
end Hull
end Tang
end
section
namespace Tang
namespace Hull
variable {p:ℂ[X]} {U:Set ℂ} {F G:ℂ → ℂ}
lemma maxPoint (C:Chart p U F G) (t:ℝ) :
    ∃ w ∈ frontier U,(∀ z ∈ closure U,pr t z ≤ pr t w) ∧
      (∀ z ∈ U,pr t z < pr t w):=by
  have h:Continuous (pr t) :=
    Complex.continuous_re.comp (continuous_const.mul continuous_id)
  obtain ⟨w,hw,M⟩:=C.compactCl.exists_isMaxOn
    ⟨F 0,subset_closure (C.fmap (mem_ball_self one_pos))⟩ h.continuousOn
  have m (z:ℂ) (hz:z ∈ U):pr t z < pr t w:=by
    obtain ⟨r,rp,sub⟩:=Metric.isOpen_iff.mp C.openSet z hz
    have ne:un t ≠ 0:=norm_ne_zero_iff.mp (by rw [nc];exact one_ne_zero)
    let x:=((r/2:ℝ):ℂ)/un t
    have q:z + x ∈ ball z r:=by
      rw [mem_ball,dist_eq_norm,add_sub_cancel_left]
      unfold x
      rw [norm_div,nc,div_one,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity)]
      exact half_lt_self rp
    have g:pr t (z+x) = pr t z + r/2:=by
      simp only [pr,mul_add,Complex.add_re,x,mul_div_cancel₀ _ ne,Complex.ofReal_re]
    apply lt_of_lt_of_le _ (M (subset_closure (sub q)))
    rw [g]
    linarith
  have notin:w ∉ U:=fun e => lt_irrefl _ (m _ e)
  exact ⟨w,⟨hw,fun e => notin (interior_subset e)⟩,fun _ hx => M hx,m⟩
lemma diskReduce {f:ℂ → ℂ} (h:AnalyticOnNhd ℂ f (ball 0 1))
    (e:f 0 = 0) {a:ℝ} (hp:0 < a)
    (b:∀ z ∈ ball (0:ℂ) 1,(f z).re ≤ a) :
    ‖deriv f 0‖ ≤ 2*a:=by
  let u:ℂ:=((2*a:ℝ):ℂ)
  have uR:u.re = 2*a:=rfl
  have uI:u.im = 0:=rfl
  have up:0 < 2*a:=by positivity
  have ne (z:ℂ) (hz:z ∈ ball (0:ℂ) 1):u - f z ≠ 0:=by
    intro v
    have r:=congrArg Complex.re (sub_eq_zero.mp v)
    linarith [b z hz]
  let q (z:ℂ):=f z/(u-f z)
  have q0:q 0 = 0:=by simp [q,e]
  have M:MapsTo q (ball 0 1) (closedBall (q 0) 1):=by
    rw [q0]
    intro x hx
    rw [mem_closedBall,dist_zero_right]
    unfold q
    rw [norm_div,div_le_one (norm_pos_iff.mpr (ne x hx))]
    refine le_of_sq_le_sq ?_ (norm_nonneg _)
    rw [Complex.sq_norm,Complex.sq_norm,Complex.normSq_apply,Complex.normSq_apply,
      Complex.sub_re,Complex.sub_im,uR,uI]
    nlinarith [mul_le_mul_of_nonneg_left (b _ hx) hp.le]
  have d:DifferentiableOn ℂ q (ball 0 1) :=
    (h.div (analyticOnNhd_const.sub h) ne).differentiableOn
  have l:=Complex.norm_deriv_le_one_of_mapsTo_ball d M one_pos
  have d0:=(h 0 (mem_ball_self one_pos)).differentiableAt.hasDerivAt
  have D:deriv q 0 = deriv f 0 / u:=by
    refine (d0.fun_div (d0.const_sub u) (ne _ (mem_ball_self one_pos))).deriv.trans ?_
    have un:u ≠ 0:=Complex.ofReal_ne_zero.mpr up.ne'
    rw [e]
    field_simp
    ring
  have nu:‖u‖ = 2*a:=by rw [show u = ((2*a:ℝ):ℂ) by rfl,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos up]
  rwa [D,norm_div,nu,div_le_one up] at l
lemma radius (C:Chart p U F G) (t:ℝ) :
    ∃ w ∈ frontier U,pr t (F 0) + ‖deriv F 0‖/2 ≤ pr t w:=by
  obtain ⟨w,hw,M,m⟩:=maxPoint C t
  have hp:=sub_pos.mpr (m _ (C.fmap (mem_ball_self one_pos)))
  let f:ℂ → ℂ:=fun z => un t * (F z - F 0)
  have a:AnalyticOnNhd ℂ f (ball 0 1) :=
    analyticOnNhd_const.mul (C.fdiff.sub analyticOnNhd_const)
  have d:deriv f 0 = un t * deriv F 0 :=
    (((C.fdiff _ (mem_ball_self one_pos)).differentiableAt.hasDerivAt.sub_const _).const_mul _).deriv
  have e:=diskReduce a (by simp [f]) hp (by
    intro z hz
    change pr t (F z - F 0) ≤ _
    rw [← pd]
    exact sub_le_sub (M _ (subset_closure (C.fmap hz))) le_rfl)
  rw [d,norm_mul,nc,one_mul] at e
  exact ⟨w,hw,by linarith⟩
end Hull
end Tang
end
section
namespace Tang
namespace Hull
structure Frame (H:ℝ → ℝ) (L:ℝ):Prop where
  cont:Continuous H
  turn:Function.Periodic H (2*π)
  nn:∀ t,0 ≤ H t
  bd:(∫ t in (0:ℝ)..2*π,H t) ≤ L
def Covers (H:ℝ → ℝ) (x:ℂ) (d:ℝ):Prop :=
  ∀ t,pr t x + d/2 ≤ H t
noncomputable def profile (U:Set ℂ) (n η t:ℝ):=n * sSup (pr t '' closure U) + η
lemma scale (a t:ℝ) (z:ℂ):pr t (a*z) = a * pr t z:=by
  rw [pr,pr,← mul_assoc,mul_comm (un t),mul_assoc,Complex.re_ofReal_mul]
variable {p:ℂ[X]} {U:Set ℂ} {F G:ℂ → ℂ} {n η:ℝ}
lemma top (C:Chart p U F G) (t:ℝ) :
    ∃ w ∈ frontier U,sSup (pr t '' closure U) = pr t w ∧
      ∀ z ∈ closure U,pr t z ≤ pr t w:=by
  obtain ⟨w,h,M,_⟩:=maxPoint C t
  have a:IsGreatest (pr t '' closure U) (pr t w):=by
    refine ⟨⟨w,h.1,rfl⟩,?_⟩
    rintro _ ⟨x,hx,rfl⟩
    exact M x hx
  exact ⟨w,h,a.csSup_eq,M⟩
lemma pointCover (C:Chart p U F G) (np:0 < n) (ep:0 ≤ η)
    {x:ℂ} (xU:x ∈ closure U) :
    Covers (profile U n η) (n*x) 0:=by
  intro t
  obtain ⟨_,_,eq,b⟩:=top C t
  rw [profile,eq,scale,zero_div,add_zero]
  exact (mul_le_mul_of_nonneg_left (b _ xU) np.le).trans (le_add_of_nonneg_right ep)
lemma diskCover (C:Chart p U F G) (np:0 < n)
    {x:ℂ} (close:‖x-n*F 0‖ ≤ η) :
    Covers (profile U n η) x (n*‖deriv F 0‖):=by
  intro t
  obtain ⟨w,hw,b⟩:=radius C t
  obtain ⟨_,_,eq,M⟩:=top C t
  have eq':=(pl _ _ t).trans close
  rw [scale] at eq'
  rw [profile,eq]
  linarith [mul_le_mul_of_nonneg_left (b.trans (M _ hw.1)) np.le]
lemma frame (C:Full p U F G) (hp:0 < p.natDegree) (z:(0:ℂ) ∈ closure U)
    {L:ℝ} (hl:Erdos1041.length (frontier U) ≤ ENNReal.ofReal L)
    (lp:0 ≤ L) (np:0 < n) (ep:0 ≤ η) :
    Frame (profile U n η) (n*L + 2*π*η):=by
  have P:Continuous (Function.uncurry pr):=by
    unfold Function.uncurry pr un
    fun_prop
  have cc:Continuous (profile U n η) :=
    (continuous_const.mul (C.compactCl.continuous_sSup P)).add continuous_const
  refine ⟨cc,?_,?_,supportBound C hp hl lp cc np ?_⟩
  · intro t
    have e:pr (t+2*π) = pr t:=funext fun w => pp w t
    rw [profile,profile,e]
  · intro t
    simpa [pr] using pointCover C.toChart np ep z t
  intro t
  obtain ⟨w,hw,e,_⟩:=top C.toChart t
  exact ⟨w,hw,by rw [profile,e]⟩
end Hull
end Tang
end
section
namespace Tang
namespace Hull
noncomputable def tri (x y:ℂ) (t:ℝ):=max 0 (max (pr t x) (pr t y))
noncomputable def quad (x y z:ℂ) (t:ℝ):=max (tri x y t) (pr t z)
lemma tc (x y:ℂ):Continuous (tri x y) :=
  continuous_const.max ((pc x).max (pc y))
lemma qc (x y z:ℂ):Continuous (quad x y z):=(tc x y).max (pc z)
lemma tp (x y:ℂ):Function.Periodic (tri x y) (2*π) :=
  fun t => by rw [tri,tri,two_mul,← add_assoc,ps,ps,ps,ps,neg_neg,neg_neg]
lemma qp (x y z:ℂ):Function.Periodic (quad x y z) (2*π) :=
  fun t => by rw [quad,quad,tp x y t,two_mul,← add_assoc,ps,ps,neg_neg]
lemma triWidth (x y:ℂ) (t:ℝ) :
    2 * (tri x y t + tri x y (t+π)) = |pr t x| + |pr t y| + |pr t (x-y)|:=by
  rw [tri,tri,ps,ps,← pd]
  simp only [abs_eq_max_neg]
  grind
lemma triMean (x y:ℂ):(∫ t in (0:ℝ)..2*π,tri x y t) = ‖x‖ + ‖y‖ + ‖x-y‖:=by
  have A:=intervalIntegral.integral_congr (a:=(0:ℝ)) (b:=π) (μ:=volume)
    (f:=fun t => 2 * (tri x y t + tri x y (t+π)))
    (g:=fun t => |pr t x| + |pr t y| + |pr t (x-y)|) (fun t _ => triWidth x y t)
  have bc:Continuous (fun t => |pr t x| + |pr t y|):=(pc x).abs.add (pc y).abs
  rw [intervalIntegral.integral_const_mul,split (tc _ _),
    intervalIntegral.integral_add (bc.intervalIntegrable _ _) ((pc _).abs.intervalIntegrable _ _),
    intervalIntegral.integral_add ((pc _).abs.intervalIntegrable _ _)
      ((pc _).abs.intervalIntegrable _ _),pa,pa,pa] at A
  linarith
variable {H:ℝ → ℝ} {L r s:ℝ} {x y z:ℂ}
lemma Covers.line (hx:Covers H x r) (hr:0 ≤ r) (t:ℝ):pr t x ≤ H t :=
  le_trans (le_add_of_nonneg_right (by positivity)) (hx t)
lemma triangle (h:Frame H L) (hx:Covers H x r) (hy:Covers H y s)
    (hr:0 ≤ r) (hs:0 ≤ s):‖x‖ + ‖y‖ + ‖x-y‖ ≤ L:=by
  rw [← triMean]
  apply le_trans _ h.bd
  apply intervalIntegral.integral_mono_on (by positivity) ((tc _ _).intervalIntegrable _ _)
    (h.cont.intervalIntegrable _ _)
  exact fun t _ => max_le (h.nn t) (max_le (hx.line hr t) (hy.line hs t))
end Hull
end Tang
end
section
namespace Tang
namespace Hull
lemma cone {H J:ℝ → ℝ} {L a b c p q θ:ℝ} (h:Frame H L)
    (jc:Continuous J) (jp:Function.Periodic J (2*π))
    (j:∀ t,J t ≤ H t) (ab:a ≤ b) (bc:b ≤ c) (span:c ≤ a + 2*π)
    (A:∀ t ∈ Icc a b,J (θ+t) + p ≤ H (θ+t))
    (B:∀ t ∈ Icc b c,J (θ+t) + q ≤ H (θ+t)) :
    (∫ t in (0:ℝ)..2*π,J t) + (b-a)*p + (c-b)*q ≤ L:=by
  let F (t:ℝ):=H t - J t
  have fc:Continuous F:=h.cont.sub jc
  have fp:Function.Periodic F (2*π):=fun t => by simp only [F,h.turn t,jp t]
  have part {u v r:ℝ} (uv:u ≤ v)
      (K:∀ t ∈ Icc u v,J (θ+t) + r ≤ H (θ+t)) :
      (v-u)*r ≤ ∫ t in (θ+u)..(θ+v),F t:=by
    have mono:=intervalIntegral.integral_mono_on (μ:=volume) (add_le_add_right uv θ)
      (intervalIntegrable_const (c:=r)) (fc.intervalIntegrable _ _) (by
        intro t ht
        have val:=K (t-θ) ⟨by linarith [ht.1],by linarith [ht.2]⟩
        rw [add_sub_cancel] at val
        exact le_sub_iff_add_le'.mpr val)
    rw [intervalIntegral.integral_const,smul_eq_mul] at mono
    linarith
  have L0:=add_le_add (part ab A) (part bc B)
  rw [intervalIntegral.integral_add_adjacent_intervals (fc.intervalIntegrable _ _)
    (fc.intervalIntegrable _ _)] at L0
  have L1:=L0.trans (intervalIntegral.integral_mono_interval (c:=θ+a) (d:=θ+a+2*π)
    le_rfl (by linarith) (by linarith)
    (Eventually.of_forall fun t => sub_nonneg.mpr (j t)) (fc.intervalIntegrable _ _))
  rw [fp.intervalIntegral_add_eq (θ+a) 0,zero_add] at L1
  unfold F at L1
  rw [intervalIntegral.integral_sub (h.cont.intervalIntegrable _ _) (jc.intervalIntegrable _ _)] at L1
  linarith [h.bd]
lemma rotation (θ t:ℝ) (x:ℂ) :
    pr (θ+t) x = Real.cos t * (un θ*x).re + Real.sin t * (un θ*x).im:=by
  have d:un (θ+t) = Complex.exp (((-t:ℝ):ℂ)*Complex.I) * un θ:=by
    unfold un
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [pr,d,mul_assoc,Complex.mul_re,Complex.exp_ofReal_mul_I_re,Complex.exp_ofReal_mul_I_im,
    Real.cos_neg,Real.sin_neg]
  ring
lemma normalize (x:ℂ):un x.arg * x = (‖x‖:ℂ):=by
  have A:=Complex.norm_mul_exp_arg_mul_I x
  unfold un
  rw [neg_mul,Complex.exp_neg]
  calc _ = (Complex.exp ((x.arg:ℂ)*Complex.I))⁻¹ *
      ((‖x‖:ℂ) * Complex.exp ((x.arg:ℂ)*Complex.I)):=congrArg _ A.symm
       _ = _:=by rw [mul_comm (‖x‖:ℂ),inv_mul_cancel_left₀ (Complex.exp_ne_zero _)]
lemma centered (x:ℂ) (t:ℝ) :
    pr (x.arg+t) x = Real.cos t * ‖x‖:=by
  simp [rotation,normalize]
lemma forward (x:ℂ) {t:ℝ} (ht:t ∈ Icc (-(π/2)) (π/2)) :
    0 ≤ pr (x.arg+t) x:=by
  rw [centered]
  exact mul_nonneg (Real.cos_nonneg_of_neg_pi_div_two_le_of_le ht.1 ht.2) (norm_nonneg _)
end Hull
end Tang
end
section
namespace Tang
namespace Hull
lemma arcPlus {u:ℝ} {x:ℂ} (a:0 ≤ (un u*x).re) (b:0 ≤ (un u*x).im)
    {t:ℝ} (ht:t ∈ Icc 0 (π/2)):0 ≤ pr (u+t) x:=by
  rw [rotation]
  exact add_nonneg (mul_nonneg (Real.cos_nonneg_of_neg_pi_div_two_le_of_le
      (by linarith [ht.1,Real.pi_pos]) ht.2) a)
    (mul_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi ht.1 (by linarith [ht.2,Real.pi_pos])) b)
lemma arcMinus {u:ℝ} {x:ℂ} (a:0 ≤ (un u*x).re) (b:(un u*x).im ≤ 0)
    {t:ℝ} (ht:t ∈ Icc (-(π/2)) 0):0 ≤ pr (u+t) x:=by
  rw [rotation]
  exact add_nonneg (mul_nonneg (Real.cos_nonneg_of_neg_pi_div_two_le_of_le
      ht.1 (by linarith [ht.2,Real.pi_pos])) a)
    (mul_nonneg_of_nonpos_of_nonpos (Real.sin_nonpos_of_nonpos_of_neg_pi_le
      ht.2 (by linarith [ht.1,Real.pi_pos])) b)
variable {H:ℝ → ℝ} {L r s:ℝ} {x y:ℂ}
lemma axial (x y:ℂ):‖x‖ - ‖y‖ ≤ (un x.arg * (x-y)).re:=by
  rw [mul_sub,Complex.sub_re,normalize,Complex.ofReal_re]
  exact sub_le_sub le_rfl ((Complex.re_le_norm _).trans_eq (by rw [norm_mul,nc,one_mul]))
lemma pairSupport (h:Frame H L) (hx:Covers H x r) (hy:Covers H y s)
    (hr:0 ≤ r) (hs:0 ≤ s) (e:‖x‖ = ‖y‖) (ord:s ≤ r) :
    ‖x‖ + ‖y‖ + ‖x-y‖ + π/4*(r+s) ≤ L:=by
  have bas (t:ℝ):tri x y t ≤ H t :=
    max_le (h.nn t) (max_le (hx.line hr t) (hy.line hs t))
  have big (t:ℝ) (ht:t ∈ Icc (-(π/2)) (π/2)) :
      tri x y (x.arg+t) + s/2 ≤ H (x.arg+t):=by
    have P:=forward x ht
    have X:=hx (x.arg+t)
    have Y:=hy (x.arg+t)
    unfold tri
    grind
  have top (t:ℝ) (ht:t ∈ Icc (-(π/2)) (π/2))
      (g:0 ≤ pr (x.arg+t) (x-y)) :
      tri x y (x.arg+t) + r/2 ≤ H (x.arg+t):=by
    have P:=forward x ht
    have X:=hx (x.arg+t)
    rw [← pd] at g
    unfold tri
    grind
  have a:0 ≤ (un x.arg * (x-y)).re:=by simpa [e] using axial x y
  have z:-(π/2) ≤ 0:=by linarith [Real.pi_pos]
  have p:0 ≤ π/2:=by positivity
  have len:π/2 ≤ -(π/2) + 2*π:=by linarith [Real.pi_pos]
  rcases le_total 0 (un x.arg * (x-y)).im with b|b
  · have V:=cone h (tc _ _) (tp _ _) bas z p len
      (fun t ht => big _ ⟨ht.1,ht.2.trans p⟩)
      (fun t ht => top _ ⟨z.trans ht.1,ht.2⟩ (arcPlus a b ht))
    rw [triMean] at V
    linarith
  have V:=cone h (tc _ _) (tp _ _) bas z p len
    (fun t ht => top _ ⟨ht.1,ht.2.trans p⟩ (arcMinus a b ht))
    (fun t ht => big _ ⟨z.trans ht.1,ht.2⟩)
  rw [triMean] at V
  linarith
lemma pairLength (h:Frame H L) (hx:Covers H x r) (hy:Covers H y s)
    (hr:0 ≤ r) (hs:0 ≤ s) (e:‖x‖ = ‖y‖) :
    ‖x‖ + ‖y‖ + ‖x-y‖ + π/4*(r+s) ≤ L:=by
  rcases le_total s r with sr|rs
  · exact pairSupport h hx hy hr hs e sr
  have A:=pairSupport h hy hx hs hr e.symm rs
  rw [norm_sub_rev] at A
  linarith
end Hull
end Tang
end
section
namespace Tang
namespace Hull
def Between (x y z:ℂ):Prop :=
  ∃ u v:ℝ,0 ≤ u ∧ 0 ≤ v ∧ 1 ≤ u+v ∧ y = u*x + v*z
lemma floorBound {x y z u v:ℝ} (a:0 ≤ u) (b:0 ≤ v)
    (c:1 ≤ u+v) (e:y = u*x+v*z) (px:0 ≤ x) (pz:0 ≤ z) :
    min x z ≤ y:=by
  have h:=mul_le_mul_of_nonneg_right c (le_min px pz)
  linarith [mul_le_mul_of_nonneg_left (min_le_left x z) a,
    mul_le_mul_of_nonneg_left (min_le_right x z) b]
lemma wedgeWidth {x y z u v:ℝ} (a:0 ≤ u) (b:0 ≤ v)
    (c:1 ≤ u+v) (e:y = u*x+v*z) :
    |x| + |x-y| + |y-z| + |z| ≤
      2 * (max (max 0 (max x y)) z + max (max 0 (max (-x) (-y))) (-z)):=by
  have low:0 ≤ x → 0 ≤ z → min x z ≤ y:=floorBound a b c e
  have high:x ≤ 0 → z ≤ 0 → y ≤ max x z:=by
    intro hx hz
    have K:=floorBound a b c (show -y = u * (-x) + v * (-z) by linarith)
      (neg_nonneg.mpr hx) (neg_nonneg.mpr hz)
    exact neg_le_neg_iff.mp ((le_min (neg_le_neg (le_max_left x z))
      (neg_le_neg (le_max_right x z))).trans K)
  clear a b c e
  simp only [abs_eq_max_neg]
  grind
lemma quadWidth {x y z:ℂ} (w:Between x y z) (t:ℝ) :
    |pr t x| + |pr t (x-y)| + |pr t (y-z)| + |pr t z| ≤
      2 * (quad x y z t + quad x y z (t+π)):=by
  obtain ⟨u,v,a,b,c,e⟩:=w
  have d:pr t y = u * pr t x + v * pr t z:=by
    rw [e]
    have eq (l m:ℂ):pr t (l+m) = pr t l + pr t m:=by simp [pr,mul_add]
    rw [eq,scale,scale]
  simp only [quad,tri,ps,← pd]
  exact wedgeWidth a b c d
end Hull
end Tang
end
section
namespace Tang
namespace Hull
noncomputable def dot (x y:ℂ):ℝ:=x.re*y.re + x.im*y.im
noncomputable def det (x y:ℂ):ℝ:=x.re*y.im - x.im*y.re
lemma dotComm (x y:ℂ):dot x y = dot y x:=by unfold dot;ring
lemma dotSelf (x:ℂ):dot x x = ‖x‖^2:=by rw [Complex.sq_norm,Complex.normSq_apply];rfl
lemma dd (x y z:ℂ):det x z * det y z = dot z z * dot x y - dot x z * dot y z:=by
  unfold dot det
  ring
lemma sqdist (x y:ℂ):‖x-y‖^2 = ‖x‖^2 + ‖y‖^2 - 2*dot x y:=by
  simp only [Complex.sq_norm,Complex.normSq_apply,dot,Complex.sub_re,Complex.sub_im]
  ring
lemma dotLe (x y:ℂ):dot x y ≤ ‖x‖*‖y‖:=by
  have s:=dd x x y
  rw [dotSelf,dotSelf] at s
  refine le_trans (le_abs_self (dot x y)) ?_
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [sq_abs]
  nlinarith [sq_nonneg (det x y)]
lemma wedgeId {x y z:ℂ} (ne:det x z ≠ 0) :
    y = ((det y z / det x z:ℝ):ℂ)*x + ((det x y / det x z:ℝ):ℂ)*z:=by
  apply Complex.ext
  · simp only [Complex.add_re,Complex.re_ofReal_mul]
    field_simp
    unfold det
    ring
  · simp only [Complex.add_im,Complex.im_ofReal_mul]
    field_simp
    unfold det
    ring
lemma between {x y z:ℂ} (e:‖x‖ = ‖y‖) (r:‖z‖ < ‖x‖) (h:0 ≤ dot x z)
    (xy:‖x‖ * dot x z < ‖z‖ * dot x y) (yz:dot x z ≤ dot y z) :
    Between x y z:=by
  have xp:0 < ‖x‖:=(norm_nonneg z).trans_lt r
  have zl:=dotLe y z
  have xl:=dotLe x y
  rw [← e] at xl zl
  have den:dot x z < ‖x‖ * ‖z‖:=by
    apply lt_of_mul_lt_mul_left _ xp.le
    linarith [mul_le_mul_of_nonneg_left xl (norm_nonneg z)]
  have dim:det x z ≠ 0:=by
    have s:=dd x x z
    rw [dotSelf,dotSelf] at s
    intro bad
    rw [bad] at s
    nlinarith [mul_pos (sub_pos.mpr den) (show 0 < ‖x‖ * ‖z‖ + dot x z by linarith)]
  have e1:0 ≤ det y z * det x z:=by
    rw [mul_comm,dd,dotSelf]
    linarith [mul_le_mul_of_nonneg_left zl h,mul_le_mul_of_nonneg_left xy.le (norm_nonneg z)]
  have e2:0 ≤ det x y * det x z:=by
    have E:det x y * det x z = dot x x * dot y z - dot x y * dot x z:=by
      unfold det dot
      ring
    rw [E,dotSelf]
    linarith [mul_le_mul_of_nonneg_left yz (sq_nonneg ‖x‖),mul_le_mul_of_nonneg_right xl h]
  have pos {a:ℝ} (ha:0 ≤ a * det x z):0 ≤ a / det x z:=by
    rw [div_eq_mul_inv]
    have m:=div_nonneg ha (sq_nonneg (det x z))
    field_simp at m ⊢
    exact m
  have u:=pos e1
  have v:=pos e2
  refine ⟨_,_,u,v,?_,wedgeId dim⟩
  have N:=norm_add_le (((det y z / det x z:ℝ):ℂ)*x) (((det x y / det x z:ℝ):ℂ)*z)
  rw [← wedgeId dim,norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,
    Real.norm_eq_abs,abs_of_nonneg u,abs_of_nonneg v,← e] at N
  apply le_of_mul_le_mul_right _ xp
  linarith [mul_le_mul_of_nonneg_left r.le v]
end Hull
end Tang
end
section
namespace Tang
namespace Hull
lemma quadMean {x y z:ℂ} (w:Between x y z) :
    ‖x‖ + ‖x-y‖ + ‖y-z‖ + ‖z‖ ≤ ∫ t in (0:ℝ)..2*π,quad x y z t:=by
  have c:Continuous (fun t => |pr t x| + |pr t (x-y)|):=(pc _).abs.add (pc _).abs
  have d:Continuous (fun t => |pr t x| + |pr t (x-y)| + |pr t (y-z)|):=c.add (pc _).abs
  have e:Continuous (fun t => |pr t x| + |pr t (x-y)| + |pr t (y-z)| + |pr t z|) :=
    d.add (pc _).abs
  have a:Continuous (fun t => quad x y z t + quad x y z (t+π)) :=
    (qc _ _ _).add ((qc _ _ _).comp (continuous_id.add continuous_const))
  have b:Continuous (fun t => 2 * (quad x y z t + quad x y z (t+π))):=continuous_const.mul a
  have K:=intervalIntegral.integral_mono_on (μ:=volume) Real.pi_pos.le
    (e.intervalIntegrable 0 π) (b.intervalIntegrable 0 π) (fun t _ => quadWidth w t)
  rw [intervalIntegral.integral_const_mul,split (qc _ _ _),
    intervalIntegral.integral_add (d.intervalIntegrable _ _) ((pc _).abs.intervalIntegrable _ _),
    intervalIntegral.integral_add (c.intervalIntegrable _ _) ((pc _).abs.intervalIntegrable _ _),
    intervalIntegral.integral_add ((pc _).abs.intervalIntegrable _ _)
      ((pc _).abs.intervalIntegrable _ _),pa,pa,pa,pa] at K
  linarith
lemma trigQuarter {t:ℝ} (ht:t ∈ Icc (-(π/4)) (π/4)) :
    |Real.sin t| ≤ Real.cos t:=by
  have d:0 ≤ Real.cos (2*t):=Real.cos_nonneg_of_neg_pi_div_two_le_of_le
    (by linarith [ht.1]) (by linarith [ht.2])
  have g:0 ≤ Real.cos t:=Real.cos_nonneg_of_neg_pi_div_two_le_of_le
    (by linarith [ht.1,Real.pi_pos]) (by linarith [ht.2,Real.pi_pos])
  refine le_of_sq_le_sq ?_ g
  rw [sq_abs]
  rw [Real.cos_two_mul] at d
  nlinarith [Real.sin_sq_add_cos_sq t]
lemma extra {θ t:ℝ} {u:ℂ} (hint:|(un θ*u).im| ≤ (un θ*u).re)
    (ht:t ∈ Icc (-(π/4)) (π/4)):0 ≤ pr (θ+t) u:=by
  rw [rotation]
  have h:=mul_le_mul (trigQuarter ht) hint (abs_nonneg _) ((abs_nonneg _).trans (trigQuarter ht))
  rw [← abs_mul] at h
  linarith [neg_le_abs (Real.sin t * (un θ * u).im)]
lemma far {x z:ℂ} (deep:‖z‖ ≤ ‖x‖-9) (near:‖x-z‖ ≤ 11.852) :
    |(un x.arg * (x-z)).im| ≤ (un x.arg * (x-z)).re:=by
  have b:=axial x z
  have n:=Complex.sq_norm_sub_sq_re (un x.arg * (x-z))
  rw [norm_mul,nc,one_mul] at n
  refine le_of_sq_le_sq ?_ (by linarith)
  rw [sq_abs]
  nlinarith [norm_nonneg (x-z)]
end Hull
end Tang
end
section
namespace Tang
namespace Hull
variable {H:ℝ → ℝ} {r s L n:ℝ} {x y z:ℂ}
lemma Covers.mono (hx:Covers H x r) (sr:s ≤ r):Covers H x s:=by
  intro t
  linarith [hx t]
lemma quadLength (h:Frame H L) (hx:Covers H x r) (hy:Covers H y r)
    (hz:Covers H z 0) (hr:0 ≤ r)
    (deep:‖z‖ ≤ ‖x‖-9) (near:‖x-z‖ ≤ 11.852) (w:Between x y z) :
    ‖x‖ + ‖x-y‖ + ‖y-z‖ + ‖z‖ + 7*r/6 ≤ L:=by
  have bas (t:ℝ):quad x y z t ≤ H t:=max_le
    (max_le (h.nn t) (max_le (hx.line hr t) (hy.line hr t))) (hz.line le_rfl t)
  have f:=far deep near
  have g:0 ≤ (un x.arg * (x-z)).re:=(abs_nonneg _).trans f
  have bonus (t:ℝ) (ht:t ∈ Icc (-(π/2)) (π/2))
      (gt:0 ≤ pr (x.arg+t) (x-z)) :
      quad x y z (x.arg+t) + r/2 ≤ H (x.arg+t):=by
    rw [← pd] at gt
    have P:=forward x ht
    have X:=hx (x.arg+t)
    have Y:=hy (x.arg+t)
    unfold quad tri
    grind
  have central (t:ℝ) (ht:t ∈ Icc (-(π/4)) (π/4)) :
      quad x y z (x.arg+t) + r/2 ≤ H (x.arg+t) :=
    bonus t ⟨by linarith [ht.1,Real.pi_pos],by linarith [ht.2,Real.pi_pos]⟩ (extra f ht)
  have m:=quadMean w
  have e:=mul_le_mul_of_nonneg_right Real.pi_gt_d2.le hr
  rcases le_total 0 (un x.arg * (x-z)).im with b|b
  · have V:=cone h (qc _ _ _) (qp _ _ _) bas
      (by linarith [Real.pi_pos]:-(π/4) ≤ 0) (by positivity:(0:ℝ) ≤ π/2)
      (by linarith [Real.pi_pos])
      (fun t ht => central _ ⟨ht.1,by linarith [ht.2,Real.pi_pos]⟩)
      (fun t ht => bonus _ ⟨by linarith [ht.1,Real.pi_pos],ht.2⟩ (arcPlus g b ht))
    linarith
  have V:=cone h (qc _ _ _) (qp _ _ _) bas
    (by linarith [Real.pi_pos]:-(π/2) ≤ 0) (by positivity:(0:ℝ) ≤ π/4)
    (by linarith [Real.pi_pos])
    (fun t ht => bonus _ ⟨ht.1,by linarith [ht.2,Real.pi_pos]⟩ (arcMinus g b ht))
    (fun t ht => central _ ⟨by linarith [ht.1,Real.pi_pos],ht.2⟩)
  linarith
lemma wedgeTest (np:16 ≤ n) (hx:‖x‖ = n) (hy:‖y‖ = n) (hz:‖z‖ = n-9)
    (near:‖x-z‖ ≤ 11.852) (ord:‖y-z‖ ≤ ‖x-z‖)
    (far:81 + ‖x-y‖^2 < ‖x-z‖^2):Between x y z:=by
  have xz:=sqdist x z
  have yz:=sqdist y z
  have xy:=sqdist x y
  rw [hx,hz] at xz
  rw [hy,hz] at yz
  rw [hx,hy] at xy
  refine between (hx.trans hy.symm) (by rw [hx,hz];linarith) ?_ ?_ ?_
  · nlinarith [norm_nonneg (x-z)]
  · rw [hx,hz]
    have l:2 * (n^2-9*n-dot x z) > ‖x-y‖^2:=by linarith
    linarith [mul_lt_mul_of_pos_left l (by linarith:0 < n),
      congrArg (fun a:ℝ => n*a) xy,sq_nonneg ‖x-y‖]
  nlinarith [norm_nonneg (y-z)]
end Hull
end Tang
end
section
namespace Tang
namespace Hull
variable {n a:ℝ} {x y z:ℂ}
lemma chordSq (h:‖x‖ = n) (k:‖z‖ = n-9) :
    ‖(n-9:ℝ)*x - n*z‖^2 = n*(n-9)*(‖x-z‖^2 - 81):=by
  have f:=sqdist x z
  rw [h,k] at f
  have g:dot ((n-9:ℝ)*x) (n*z) = (n-9)*n*dot x z:=by
    simp only [dot,Complex.re_ofReal_mul,Complex.im_ofReal_mul]
    ring
  rw [sqdist,g,f,norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,
    Real.norm_eq_abs,Real.norm_eq_abs,h,k,mul_pow,mul_pow,sq_abs,sq_abs]
  ring
lemma extendChord (np:16 ≤ n) (hx:‖x‖ = n) (hy:‖y‖ = n) (hz:‖z‖ = n-9)
    (ap:0 ≤ a) (bound:‖y-z‖ ≤ 9 + a) :
    ‖x-z‖^2 ≤ 81 + (‖x-y‖ + Real.sqrt (a*(18+a)))^2:=by
  let R:=Real.sqrt (n*(n-9))
  have m:0 < n-9:=by linarith
  have p:0 < n:=by linarith
  have rpos:0 < R:=Real.sqrt_pos.mpr (mul_pos p m)
  have rr:R^2 = n*(n-9):=Real.sq_sqrt (mul_pos p m).le
  have rmin:n-9 ≤ R:=by nlinarith
  let W:=Real.sqrt (a*(18+a))
  have ww:W^2 = a*(18+a):=Real.sq_sqrt (by positivity)
  have up:‖(n-9:ℝ)*y - n*z‖ ≤ R*W:=by
    refine le_of_sq_le_sq ?_ (mul_nonneg rpos.le (Real.sqrt_nonneg _))
    rw [chordSq hy hz,mul_pow,rr,ww]
    exact mul_le_mul_of_nonneg_left (by nlinarith [norm_nonneg (y-z)]) (mul_pos p m).le
  have val:‖(n-9:ℝ)*x - n*z‖ ≤ R*(‖x-y‖+W):=by
    apply le_trans (norm_sub_le_norm_sub_add_norm_sub _ ((n-9:ℝ)*y) _)
    rw [← mul_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos m]
    linarith [mul_le_mul_of_nonneg_right rmin (norm_nonneg (x-y))]
  have fin:=pow_le_pow_left₀ (norm_nonneg _) val 2
  rw [chordSq hx hz,mul_pow,rr] at fin
  exact (sub_le_iff_le_add'.mp (le_of_mul_le_mul_left fin (mul_pos p m)))
end Hull
end Tang
end
section
namespace Tang
namespace Hull
variable {H:ℝ → ℝ} {r n L:ℝ} {x y z:ℂ}
lemma ordered (h:Frame H L) (limit:L ≤ 2*n + 2.852)
    (dx:Covers H x r) (dy:Covers H y r) (dz:Covers H z 0) (hr:0 ≤ r)
    (np:16 ≤ n) (hx:‖x‖ = n) (hy:‖y‖ = n) (hz:‖z‖ = n-9)
    (ord:‖y-z‖ ≤ ‖x-z‖) :
    let a:=2.852 - ‖x-y‖ - 7*r/6
    ‖x-z‖^2 ≤ 81 + (‖x-y‖ + Real.sqrt (a*(18+a)))^2:=by
  intro a
  rcases le_or_gt (‖x-z‖^2) (81+‖x-y‖^2) with close|far
  · exact close.trans (add_le_add le_rfl (pow_le_pow_left₀ (norm_nonneg _)
      (le_add_of_nonneg_right (Real.sqrt_nonneg _)) _))
  have near:‖x-z‖ ≤ 11.852:=by
    linarith [triangle h dx dz hr le_rfl]
  have w:=wedgeTest np hx hy hz near ord far
  have p:=quadLength h dx dy dz hr (by linarith) near w
  have lb:9 ≤ ‖y-z‖:=by linarith [norm_sub_norm_le y z]
  exact extendChord np hx hy hz (by unfold a; linarith) (by unfold a; linarith)
lemma farRoot (h:Frame H L) (limit:L ≤ 2*n + 2.852)
    (dx:Covers H x r) (dy:Covers H y r) (dz:Covers H z 0) (hr:0 ≤ r)
    (np:16 ≤ n) (hx:‖x‖ = n) (hy:‖y‖ = n) (hz:‖z‖ = n-9) :
    let a:=2.852 - ‖x-y‖ - 7*r/6
    ‖x-z‖^2 ≤ 81 + (‖x-y‖ + Real.sqrt (a*(18+a)))^2:=by
  rcases le_total ‖y-z‖ ‖x-z‖ with p|p
  · exact ordered h limit dx dy dz hr np hx hy hz p
  have g:=ordered h limit dy dx dz hr np hy hx hz p
  rw [norm_sub_rev y x] at g
  exact (pow_le_pow_left₀ (norm_nonneg _) p 2).trans g
end Hull
end Tang
end
section
namespace Tang
open scoped Classical
structure Pack (n:ℕ) (p:ℂ[X]) (a:ℂ) extends Short n p a where
  x:Fin n → ℂ
  bound:∀ i,‖x i‖ ≤ 1
  prod:p = ∏ i,(X - C (x i))
  f:Fin n → ℂ → ℂ
  g:Fin n → ℂ → ℂ
  charts:∀ i,x i ∈ region p a → Full p (region p a) (f i) (g i)
  base:∀ i,x i ∈ region p a → f i 0 = x i
variable {n:ℕ} {p:ℂ[X]} {a:ℂ}
lemma Short.pack (h:Short n p a):Nonempty (Pack n p a):=by
  obtain ⟨x,b,e⟩:=factors h.good h.deg
  choose! f g c d using fun (i:Fin n) (u:x i ∈ region p a) =>
    fullExists h.degPos h.good h.small _ u
  exact ⟨⟨h,x,b,e,f,g,c,d⟩⟩
namespace Pack
variable (P:Pack n p a)
noncomputable def S:=Finset.univ.filter fun i => P.x i ∈ region p a
noncomputable def E:=P.Sᶜ
noncomputable def rad (i:Fin n):ℝ:=n * ‖deriv (P.f i) 0‖
noncomputable def pair (j i:Fin n):ℝ :=
  n * ‖rem (region p a) (P.f j) (P.g j) (P.x i) 0‖
noncomputable def Xn (i:Fin n):ℂ:=n * P.x i
noncomputable def tip (i:Fin n):ℂ:=(n / (‖P.x i‖:ℂ)) * P.x i
noncomputable def gap (i j:Fin n):ℝ:=‖P.tip i - P.tip j‖
noncomputable def height (z:ℂ) (i:Fin n):ℝ:=n * ‖P.x i-z‖
include P in
lemma geo:(8:ℝ) ≤ n:=by exact_mod_cast P.high
include P in
lemma np:(0:ℝ) < n:=lt_of_lt_of_le (by norm_num) P.geo
lemma mem {i:Fin n}:i ∈ P.S ↔ P.x i ∈ region p a:=by simp [S]
lemma outside {i:Fin n}:i ∈ P.E ↔ P.x i ∉ region p a:=by simp [E,P.mem]
lemma inside {i:Fin n} (hi:i ∈ P.S):Full p (region p a) (P.f i) (P.g i) :=
  P.charts _ (P.mem.mp hi)
lemma at0 {i:Fin n} (hi:i ∈ P.S):P.f i 0 = P.x i:=P.base _ (P.mem.mp hi)
lemma value (w:ℂ):p.eval w = ∏ i,(w-P.x i):=by
  refine (congrArg (Polynomial.eval w) P.prod).trans ?_
  rw [eval_prod]
  simp
lemma zero (i:Fin n):p.eval (P.x i) = 0:=by
  rw [P.value]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (sub_self _)
lemma locate {w:ℂ} (hw:p.eval w = 0):∃ i,P.x i = w:=by
  rw [P.value,Finset.prod_eq_zero_iff] at hw
  obtain ⟨i,_,e⟩:=hw
  exact ⟨i,(sub_eq_zero.mp e).symm⟩
lemma distinguished:∃ i ∈ P.S,P.x i = a:=by
  obtain ⟨i,e⟩:=P.locate P.root
  exact ⟨i,P.mem.mpr (by rw [e];exact mem_connectedComponentIn P.toShort.small),e⟩
lemma rootNear (i:Fin n):1-0.016/(n:ℝ) < ‖P.x i‖ :=
  P.toShort.near8.trans_le (P.toShort.point (P.zero i))
lemma rootNear16 (hi:16 ≤ n) (i:Fin n) :
    1-0.00015/(n:ℝ) < ‖P.x i‖ :=
  (P.toShort.near16 hi).trans_le (P.toShort.point (P.zero i))
lemma positive (i:Fin n):0 < ‖P.x i‖:=by
  apply lt_trans _ (P.rootNear i)
  have nz:=P.np
  field_simp
  linarith [P.geo]
end Pack
end Tang
end
section
namespace Tang
noncomputable def score (p:ℂ[X]) (z:ℂ):=p.derivative.eval z / p.eval z
lemma localRoot {p:ℂ[X]} {z:ℂ} (hp:0 < p.natDegree)
    (m:IsLocalMin (fun w => ‖p.eval w‖) z):p.eval z = 0:=by
  rcases Complex.eventually_eq_or_eq_zero_of_isLocalMin_norm
      (f:=fun w => p.eval w) (Eventually.of_forall fun _ => p.differentiableAt) m with e|e
  · let _:=p.tendstoCofinite_of_natDegree_ne_zero hp.ne'
    have g:=(TendstoCofinite.tendsto_cofinite (fun w => p.eval w)).mono_left (nhdsNE_le_cofinite z)
    have u:∀ᶠ w in 𝓝[≠] z,p.eval w ≠ p.eval z :=
      g.eventually (eventually_cofinite_ne (p.eval z))
    obtain ⟨w,neq,eq⟩:=(u.and (e.filter_mono nhdsWithin_le_nhds)).exists
    exact (neq eq).elim
  exact e
lemma constrained {p:ℂ[X]} {a:ℂ} {K:Set ℂ} (hp:0 < p.natDegree)
    (ha:‖p.eval a‖ < 1) (zero:0 ∈ closure (region p a)) (ck:IsClosed K)
    (zK:K ∈ 𝓝 (0:ℂ)) (miss:∀ z ∈ region p a,z ∈ K → p.eval z ≠ 0) :
    ∃ z ∈ region p a,z ∈ K ∧ z ∉ interior K ∧ p.eval z ≠ 0 ∧
      ∀ w ∈ region p a,w ∈ K → ‖p.eval z‖ ≤ ‖p.eval w‖:=by
  have op:IsOpen (region p a):=(isOpen_lt p.continuous.norm continuous_const).connectedComponentIn
  have cap:=(centralBounded hp a).isCompact_closure.inter_right ck
  have ne:=(mem_closure_iff_nhds.mp zero) K zK
  obtain ⟨v,vK,vU⟩:=ne
  obtain ⟨z,hz,M⟩:=cap.exists_isMinOn ⟨v,subset_closure vU,vK⟩ p.continuous.norm.continuousOn
  obtain ⟨_,_,c,_⟩:=chartExists hp ha a (mem_connectedComponentIn ha)
  have zu:=c.relClosed z hz.1 ((M (show v ∈ closure (region p a) ∩ K from
    ⟨subset_closure vU,vK⟩)).trans_lt (c.small v vU))
  have nz:=miss z zu hz.2
  refine ⟨z,zu,hz.2,?_,nz,fun w hw g => M ⟨subset_closure hw,g⟩⟩
  intro f
  apply nz
  apply localRoot hp
  filter_upwards [op.mem_nhds zu,mem_interior_iff_mem_nhds.mp f] with w g b
  exact M ⟨subset_closure g,b⟩
lemma rightNorm {F:ℝ → ℂ} {v:ℂ} (f:F 0 = 1) (d:HasDerivAt F v 0)
    (h:∀ᶠ t in 𝓝[>] (0:ℝ),1 ≤ ‖F t‖):0 ≤ v.re:=by
  have l:0 ≤ 2 * inner ℝ (F 0) v:=by
    apply ge_of_tendsto d.norm_sq.tendsto_slope_zero_right
    filter_upwards [h,self_mem_nhdsWithin] with t ht tp
    rw [zero_add,f,norm_one,one_pow,smul_eq_mul]
    exact mul_nonneg (inv_nonneg.mpr (le_of_lt tp)) (by nlinarith)
  rw [f,Complex.inner,map_one,mul_one] at l
  linarith
lemma scoreRule {p:ℂ[X]} {z u:ℂ} (nz:p.eval z ≠ 0)
    (h:∀ᶠ (t:ℝ) in 𝓝[>] (0:ℝ),‖p.eval z‖ ≤ ‖p.eval (z + t*u)‖) :
    0 ≤ (u * score p z).re:=by
  let f (t:ℝ):=p.eval (z + t*u) / p.eval z
  have d:HasDerivAt f (u * score p z) 0:=by
    have b:=((hasDerivAt_id' (0:ℂ)).mul_const u).const_add z
    have a:=(p.hasDerivAt (z+0*u)).scomp (0:ℂ) b
    simpa [Function.comp_def,f,score,mul_div_assoc] using (a.comp_ofReal.div_const (p.eval z))
  apply rightNorm (by simp [f,div_self nz]) d
  filter_upwards [h] with t ht
  unfold f
  rw [norm_div,le_div_iff₀ (norm_pos_iff.mpr nz),one_mul]
  exact ht
end Tang
end
end
end
