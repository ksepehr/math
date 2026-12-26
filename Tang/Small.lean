module

public import Tang.Geometry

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
noncomputable def inward (u:ℂ) (v:ℝ):=u * (-1 + v * Complex.I)
lemma normalScore {p:ℂ[X]} {a z u:ℂ} {K:Set ℂ} (hz:z ∈ region p a)
    (nz:p.eval z ≠ 0) (minim:∀ w ∈ region p a,w ∈ K → ‖p.eval z‖ ≤ ‖p.eval w‖)
    (enter:∀ v:ℝ,∀ᶠ (t:ℝ) in 𝓝[>] (0:ℝ),z+t*inward u v ∈ K) :
    ∃ A:ℝ,A ≤ 0 ∧ u * score p z = A:=by
  have op:IsOpen (region p a):=(isOpen_lt p.continuous.norm continuous_const).connectedComponentIn
  have m (v:ℝ):0 ≤ (inward u v * score p z).re:=by
    apply scoreRule nz
    have ct:Continuous (fun t:ℝ => z + t * inward u v):=by fun_prop
    have e:Tendsto (fun t:ℝ => z + t * inward u v) (𝓝[>] 0) (𝓝 z):=by
      simpa using (ct.continuousAt (x:=0)).continuousWithinAt (s:=Ioi 0)
        |>.tendsto
    filter_upwards [e.eventually (op.mem_nhds hz),enter v] with t U V using minim _ U V
  let b:=u * score p z
  have ord (v:ℝ):b.re + v*b.im ≤ 0:=by
    have g:=m v
    rw [show inward u v * score p z = (-1 + v * Complex.I)*b by unfold b inward;ring] at g
    simp [Complex.mul_re,Complex.mul_im] at g
    linarith
  have re:b.re ≤ 0:=by simpa using ord 0
  have im:b.im = 0:=by
    by_contra ne
    have k:=ord ((1-b.re)/b.im)
    rw [div_mul_cancel₀ _ ne] at k
    linarith
  exact ⟨b.re,re,by change b = (b.re:ℂ);apply Complex.ext <;> simp [im]⟩
lemma enterDisk (z:ℂ) (v:ℝ) :
    ∀ᶠ (t:ℝ) in 𝓝[>] (0:ℝ),‖z+t*inward z v‖ ≤ ‖z‖:=by
  have g:0 < 1/(1+v^2):=by positivity
  filter_upwards [Ioo_mem_nhdsGT g] with t ht
  have l:‖1+(t:ℂ)*(-1+v*Complex.I)‖ ≤ 1:=by
    refine le_of_sq_le_sq ?_ one_pos.le
    simp only [Complex.sq_norm,Complex.normSq_apply,Complex.add_re,Complex.add_im,Complex.one_re,
      Complex.one_im,Complex.mul_re,Complex.mul_im,Complex.I_re,Complex.I_im,Complex.ofReal_re,
      Complex.ofReal_im,Complex.neg_re,Complex.neg_im]
    have b:=(lt_div_iff₀ (by positivity:0 < 1+v^2)).mp ht.2
    linarith [mul_lt_mul_of_pos_left b ht.1,ht.1]
  rw [show z+t*inward z v = z * (1+(t:ℂ)*(-1+v*Complex.I)) by unfold inward;ring,norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) l
end Tang
end
section
namespace Tang
open scoped Classical
namespace Pack
variable {n:ℕ} {p:ℂ[X]} {a:ℂ} (P:Pack n p a) {i j:Fin n}
lemma xNorm (i:Fin n):‖P.Xn i‖ = n*‖P.x i‖:=by simp [Xn]
lemma tNorm (i:Fin n):‖P.tip i‖ = n:=by
  rw [tip,norm_mul,norm_div,Complex.norm_natCast,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (P.positive i),div_mul_cancel₀ _ (P.positive i).ne']
lemma scaleTip (i:Fin n):P.Xn i = (‖P.x i‖:ℂ)*P.tip i:=by
  rw [tip,Xn,← mul_assoc,mul_div_cancel₀ _ (by exact_mod_cast (P.positive i).ne')]
lemma loss (i:Fin n):‖P.tip i - P.Xn i‖ = n*(1-‖P.x i‖):=by
  rw [P.scaleTip,← one_sub_mul,norm_mul,P.tNorm,mul_comm,
    ← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (sub_nonneg.mpr (P.bound i))]
lemma loss8 (i:Fin n):‖P.tip i - P.Xn i‖ < 0.016:=by
  rw [P.loss]
  have h:=P.rootNear i
  have pos:=P.np
  field_simp at h
  linarith
lemma loss16 (hi:16 ≤ n) (i:Fin n):‖P.tip i - P.Xn i‖ < 0.00015:=by
  rw [P.loss]
  have h:=P.rootNear16 hi i
  have pos:=P.np
  field_simp at h
  linarith
lemma lossPair (ij:i ≠ j):‖P.tip i-P.Xn i‖ + ‖P.tip j-P.Xn j‖ < 0.017:=by
  have l:=P.toShort.near8
  have normprod:‖p.eval 0‖ = ∏ i,‖P.x i‖:=by
    simp [P.value,norm_prod]
  have per:(∏ i,‖P.x i‖) ≤ ‖P.x i‖*‖P.x j‖:=by
    simpa [ij] using Finset.prod_le_prod_of_subset_of_le_one₀
      (Finset.subset_univ ({i,j}:Finset (Fin n))) (f:=fun l => ‖P.x l‖)
      (fun _ _ => norm_nonneg _) (fun j _ _ => P.bound j)
  rw [normprod] at l
  have k:=l.trans_le per
  have pos:=P.np
  have b:=P.loss8 i
  have c:=P.loss8 j
  rw [P.loss] at b c
  have M:1-‖P.x i‖ ≤ 0.002:=by
    nlinarith [P.geo,P.bound i]
  have Q:=mul_le_mul M c.le (mul_nonneg pos.le (sub_nonneg.mpr (P.bound j)))
    (by norm_num:(0:ℝ) ≤ 0.002)
  rw [P.loss,P.loss]
  field_simp at k
  linarith
lemma dx (i j:Fin n):‖P.Xn i-P.Xn j‖ = n * ‖P.x i - P.x j‖:=by
  rw [Xn,Xn,← mul_sub,norm_mul,Complex.norm_natCast]
lemma gapSym (i j:Fin n):P.gap i j = P.gap j i:=norm_sub_rev _ _
lemma transfer (i j:Fin n) :
    |‖P.Xn i-P.Xn j‖ - P.gap i j| ≤ ‖P.tip i-P.Xn i‖ + ‖P.tip j-P.Xn j‖:=by
  apply le_trans (abs_norm_sub_norm_le _ _)
  rw [show P.Xn i-P.Xn j-(P.tip i-P.tip j) =
    (P.tip j-P.Xn j)-(P.tip i-P.Xn i) by ring,add_comm]
  exact norm_sub_le _ _
lemma hX (z:ℂ) (i:Fin n):P.height z i = ‖P.Xn i - n*z‖:=by
  rw [height,Xn,← mul_sub,norm_mul,Complex.norm_natCast]
lemma hPos {z:ℂ} (nz:p.eval z ≠ 0) (i:Fin n):0 < P.height z i :=
  mul_pos P.np (norm_pos_iff.mpr (sub_ne_zero.mpr fun e => nz (e ▸ P.zero i)))
end Pack
end Tang
end
section
namespace Tang
open scoped Classical
namespace Pack
variable {n:ℕ} {p:ℂ[X]} {a:ℂ} (P:Pack n p a) {i j:Fin n}
lemma radPos (hi:i ∈ P.S):0 < P.rad i :=
  mul_pos P.np (norm_pos_iff.mpr ((P.inside hi).regular _ (mem_ball_self one_pos)))
lemma rad8 (hi:i ∈ P.S):P.rad i < 1.123 :=
  P.toShort.pressure8 (P.inside hi) (by rw [P.at0 hi];exact P.zero i)
lemma rad16 (high:16 ≤ n) (hi:i ∈ P.S):P.rad i < 1.080 :=
  P.toShort.pressure16 high (P.inside hi) (by rw [P.at0 hi];exact P.zero i)
lemma pairPos (hj:j ∈ P.S) (i:Fin n):0 < P.pair j i :=
  mul_pos P.np (norm_pos_iff.mpr ((P.inside hj).remNonzero _ (mem_ball_self one_pos)))
lemma pairSelf (hi:i ∈ P.S):P.pair i i = P.rad i:=by
  have g0:P.g i (P.x i) = 0:=by
    rw [← P.at0 hi]
    exact (P.inside hi).gf (mem_ball_self one_pos)
  simp [pair,rem,P.mem.mp hi,g0,rad]
lemma pairIn (hi:i ∈ P.S) (j:Fin n) :
    P.pair j i = n * ‖dslope (P.f j) 0 (P.g j (P.x i))‖:=by
  have se:dslope (P.f j) (P.g j (P.x i)) 0 = dslope (P.f j) 0 (P.g j (P.x i)):=by
    rcases eq_or_ne (P.g j (P.x i)) 0 with y|y
    · rw [y]
    rw [dslope_of_ne _ y.symm,dslope_of_ne _ y,slope_comm]
  simp only [pair,rem,ite_eq_left (P.mem.mp hi),mul_zero,sub_zero,mul_one,se]
lemma pairOut (hj:j ∈ P.S) (hi:i ∈ P.E) :
    P.pair j i = n * ‖P.x j - P.x i‖:=by
  simp [pair,rem,P.outside.mp hi,P.at0 hj]
lemma distort (hi:i ∈ P.S) (hj:j ∈ P.S) :
    P.pair j i ^ 2 ≤ ‖P.Xn i - P.Xn j‖^2 +
      P.pair j i * Real.sqrt (P.rad j * P.rad i):=by
  have c:=P.inside hj
  have M:=P.mem.mp hi
  have Z:P.f j (P.g j (P.x i)) = P.f i 0:=(c.fg M).trans (P.at0 hi).symm
  have h:=Distortion.multiplicative c (P.inside hi).toChart (c.gmap M) Z P.np.le
  rw [P.at0 hj,P.at0 hi,norm_sub_rev] at h
  rw [P.pairIn hi,P.dx]
  exact h
lemma distBound (hi:i ∈ P.S) (hj:j ∈ P.S) {s d:ℝ}
    (hs:P.rad j * P.rad i ≤ s^2) (sn:0 ≤ s) (hd:‖P.Xn i-P.Xn j‖ ≤ d) :
    P.pair j i ≤ (s + Real.sqrt (s^2 + 4*d^2))/2:=by
  have le:=Real.sqrt_le_iff.mpr ⟨sn,hs⟩
  have t:=(P.distort hi hj).trans (add_le_add (pow_le_pow_left₀ (norm_nonneg _) hd 2)
    (mul_le_mul_of_nonneg_left le (P.pairPos hj i).le))
  have k:2*P.pair j i-s ≤ Real.sqrt (s^2 + 4*d^2) :=
    Real.le_sqrt_of_sq_le (by nlinarith)
  linarith
end Pack
end Tang
end
section
namespace Tang
open scoped Classical
namespace Pack
variable {n:ℕ} {p:ℂ[X]} {a:ℂ} (P:Pack n p a) {i j:Fin n}
open Hull
noncomputable def shell (_P:Pack n p a) (η:ℝ):=profile (region p a) n η
lemma view {η c d:ℝ} (ep:0 ≤ η) (cp:0 ≤ c)
    (cost:Erdos1041.length (frontier (region p a)) ≤ ENNReal.ofReal (2+c/n))
    (cap:c + 2*π*η ≤ d):Frame (P.shell η) (2*n+d):=by
  obtain ⟨l,hl,_⟩:=P.distinguished
  have b:=frame (P.inside hl) P.toShort.degPos P.central cost (by positivity) P.np ep
  have nz:=P.np
  refine ⟨b.cont,b.turn,b.nn,b.bd.trans ?_⟩
  rw [mul_add,mul_div_cancel₀ _ nz.ne']
  linarith
lemma plain:Frame (P.shell 0) (2*n+2.93) :=
  P.view le_rfl (by norm_num) P.toShort.budget8 (by norm_num)
lemma tiny:Frame (P.shell 0.016) (2*n+3.031) :=
  P.view (by norm_num) (by norm_num) P.toShort.budget8 (by linarith [Real.pi_lt_d4])
lemma broad (hi:16 ≤ n):Frame (P.shell 0.00015) (2*n+2.852) :=
  P.view (by norm_num) (by norm_num) (P.len.trans (bound16 hi)).le (by linarith [Real.pi_lt_d4])
lemma witness {z:ℂ} (hz:z ∈ closure (region p a)) {η:ℝ} (ep:0 ≤ η) :
    Covers (P.shell η) (n*z) 0:=by
  obtain ⟨l,hl,_⟩:=P.distinguished
  exact pointCover (P.inside hl).toChart P.np ep hz
lemma actual (hi:i ∈ P.S):Covers (P.shell 0) (P.Xn i) 0 :=
  P.witness (subset_closure (P.mem.mp hi)) le_rfl
lemma ideal (hi:i ∈ P.S) {η:ℝ} (b:‖P.tip i-P.Xn i‖ ≤ η) :
    Covers (P.shell η) (P.tip i) (P.rad i) :=
  diskCover (P.inside hi).toChart P.np (by rw [P.at0 hi];exact b)
lemma liftGap (hi:i ∈ P.S) (hj:j ∈ P.S) {η c:ℝ}
    (vi:Frame (P.shell η) (2*n+c))
    (b:∀ k,‖P.tip k-P.Xn k‖ ≤ η) :
    P.gap i j + 0.785*(P.rad i + P.rad j) ≤ c:=by
  have ri:=P.radPos hi
  have rj:=P.radPos hj
  have l:=pairLength vi (P.ideal hi (b _)) (P.ideal hj (b _)) ri.le rj.le
    ((P.tNorm _).trans (P.tNorm _).symm)
  rw [P.tNorm,P.tNorm] at l
  unfold gap
  linarith [mul_le_mul_of_nonneg_right Real.pi_gt_d2.le (add_pos ri rj).le]
lemma gap8 (hi:i ∈ P.S) (hj:j ∈ P.S) :
    P.gap i j + 0.785*(P.rad i + P.rad j) ≤ 3.031 :=
  P.liftGap hi hj P.tiny (fun k => (P.loss8 k).le)
lemma gap16 (high:16 ≤ n) (hi:i ∈ P.S) (hj:j ∈ P.S) :
    P.gap i j + 0.785*(P.rad i + P.rad j) ≤ 2.852 :=
  P.liftGap hi hj (P.broad high) (fun k => (P.loss16 high k).le)
end Pack
end Tang
end
section
namespace Tang
open scoped Classical
namespace Pack
variable {n:ℕ} {p:ℂ[X]} {a:ℂ} (P:Pack n p a) {i j:Fin n}
open Hull
lemma radialSq (i j:Fin n) :
    ‖P.Xn i - P.Xn j‖^2 = (n:ℝ)^2 * (‖P.x i‖-‖P.x j‖)^2 +
      ‖P.x i‖ * ‖P.x j‖ * P.gap i j^2:=by
  have d:dot (P.Xn i) (P.Xn j) = ‖P.x i‖ * ‖P.x j‖ * dot (P.tip i) (P.tip j):=by
    rw [P.scaleTip i,P.scaleTip j,dot,dot,Complex.re_ofReal_mul,Complex.re_ofReal_mul,
      Complex.im_ofReal_mul,Complex.im_ofReal_mul]
    ring
  rw [sqdist,P.xNorm,P.xNorm,d,gap,sqdist,P.tNorm,P.tNorm]
  ring
lemma actual8 (hi:i ∈ P.S) (hj:j ∈ P.S):‖P.Xn i - P.Xn j‖ ≤ 2.947:=by
  rcases eq_or_ne i j with rfl|ij
  · simp;norm_num
  have b:=triangle P.plain (P.actual hi) (P.actual hj) le_rfl le_rfl
  have l:=P.lossPair ij
  rw [P.xNorm,P.xNorm] at b
  rw [P.loss,P.loss] at l
  linarith
lemma normalized8 (hi:i ∈ P.S) (hj:j ∈ P.S):P.gap i j ≤ 2.962:=by
  have m (k:Fin n):0.998 ≤ ‖P.x k‖:=by
    have H:=P.loss8 k
    rw [P.loss] at H
    nlinarith [P.bound k,P.geo]
  have l:=mul_le_mul (m i) (m j) (by norm_num) (P.positive i).le
  have e:=mul_le_mul_of_nonneg_right l (sq_nonneg (P.gap i j))
  have u:=pow_le_pow_left₀ (norm_nonneg _) (P.actual8 hi hj) 2
  rw [P.radialSq] at u
  nlinarith [mul_nonneg (sq_nonneg (n:ℝ)) (sq_nonneg (‖P.x i‖ - ‖P.x j‖))]
lemma heightIdeal {z:ℂ} (small:‖(n:ℂ)*z‖ ≤ (n:ℝ)-9) (i:Fin n) :
    P.height z i ≤ ‖P.tip i - n*z‖:=by
  have n0:=P.np
  have d:dot (P.Xn i) (n*z) = ‖P.x i‖ * dot (P.tip i) (n*z):=by
    rw [P.scaleTip i,dot,dot,Complex.re_ofReal_mul,Complex.im_ofReal_mul]
    ring
  have l:=dotLe (P.tip i) (n*z)
  rw [P.tNorm] at l
  have m:=P.loss8 i
  rw [P.loss] at m
  have r:0 ≤ n*((n:ℝ)*‖P.x i‖ + n) - 2*dot (P.tip i) (n*z):=by
    linarith [mul_le_mul_of_nonneg_left small n0.le,mul_lt_mul_of_pos_left m n0]
  rw [P.hX]
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [sqdist,sqdist,P.tNorm,P.xNorm,d]
  linarith [mul_nonneg (sub_nonneg.mpr (P.bound i)) r]
end Pack
end Tang
end
section
namespace Tang
open scoped Classical
namespace Pack
variable {n:ℕ} {p:ℂ[X]} {a:ℂ} (P:Pack n p a) {i j:Fin n}
open Hull
variable {z:ℂ}
lemma remHeight (high:16 ≤ n) (hz:z ∈ closure (region p a)) (pos:‖(n:ℂ)*z‖ = n-9)
    (hi:i ∈ P.S):9 - 0.00015 ≤ P.height z i ∧ P.height z i ≤ 9 + 2.852:=by
  rw [P.hX]
  have m:=P.loss16 high i
  rw [P.loss] at m
  constructor
  · have B:=norm_sub_norm_le (P.Xn i) (n*z)
    rw [P.xNorm] at B
    linarith
  rw [← P.hX]
  apply le_trans (P.heightIdeal pos.le i)
  have d:=triangle (P.broad high) (P.ideal hi (P.loss16 high _).le)
    (P.witness hz (by norm_num)) (P.radPos hi).le le_rfl
  rw [P.tNorm] at d
  linarith
lemma nearPair (high:16 ≤ n) (hz:z ∈ closure (region p a)) (pos:‖(n:ℂ)*z‖ = n-9)
    (hi:i ∈ P.S) (hj:j ∈ P.S) (small:P.rad j ≤ P.rad i) :
    let b:=2.852 - P.gap i j - 7*P.rad j/6
    let T:=(P.gap i j + Real.sqrt (b*(18+b)))/9
    P.height z j^2 ≤ 81*(1+T^2):=by
  have A:=farRoot (P.broad high) le_rfl
    (P.ideal hj (P.loss16 high _).le) ((P.ideal hi (P.loss16 high _).le).mono small)
    (P.witness hz (by norm_num)) (P.radPos hj).le (by exact_mod_cast high)
    (P.tNorm _) (P.tNorm _) pos
  rw [norm_sub_rev (P.tip j) (P.tip i)] at A
  have b:=pow_le_pow_left₀ (show 0 ≤ P.height z j by unfold height;positivity)
    (P.heightIdeal pos.le j) 2
  apply le_trans (b.trans A)
  unfold gap
  exact le_of_eq (by ring)
end Pack
end Tang
end
section
namespace Tang
open scoped Classical
namespace Pack
variable {n:ℕ} {p:ℂ[X]} {a:ℂ} (P:Pack n p a) {i j:Fin n}
include P in
lemma radial (high:16 ≤ n) :
    ∃ z ∈ region p a,‖(n:ℂ)*z‖ = n-9 ∧ p.eval z ≠ 0 ∧
      ∃ A:ℝ,A ≤ 0 ∧ z * score p z = A:=by
  let R:ℝ:=(n-9)/n
  have h:(16:ℝ) ≤ n:=by exact_mod_cast high
  have np:=P.np
  have rp:0 < R:=div_pos (by linarith) np
  have miss (z:ℂ) (_hz:z ∈ region p a) (hz:z ∈ closedBall (0:ℂ) R):p.eval z ≠ 0:=by
    intro e
    obtain ⟨i,rfl⟩:=P.locate e
    have l:=P.rootNear i
    have m:=mem_closedBall_zero_iff.mp hz
    unfold R at m
    field_simp at l m
    linarith
  obtain ⟨z,hz,m,k,nz,minim⟩:=constrained P.toShort.degPos P.toShort.small P.central
    isClosed_closedBall (closedBall_mem_nhds (0:ℂ) rp) miss
  rw [interior_closedBall _ rp.ne',mem_ball_zero_iff] at k
  have ne:=mem_closedBall_zero_iff.mp m
  have eq:=le_antisymm ne (not_lt.mp k)
  refine ⟨z,hz,?_,nz,normalScore hz nz minim ?_⟩
  · rw [norm_mul,Complex.norm_natCast,eq]
    unfold R
    exact mul_div_cancel₀ _ np.ne'
  intro v
  filter_upwards [enterDisk z v] with t ht using mem_closedBall_zero_iff.mpr (ht.trans ne)
end Pack
end Tang
end
section
namespace Tang
namespace Pack
variable {n:ℕ} {p:ℂ[X]} {a:ℂ} (P:Pack n p a) {z:ℂ}
lemma avoids (nz:p.eval z ≠ 0) (i:Fin n):z - P.x i ≠ 0 :=
  sub_ne_zero.mpr fun e => nz (e.symm ▸ P.zero i)
lemma scoreSum (nz:p.eval z ≠ 0):score p z = ∑ i,(z-P.x i)⁻¹:=by
  have h:(fun w => p.eval w) = fun w => ∏ i,(w - P.x i):=funext P.value
  have d:score p z = logDeriv (fun w => p.eval w) z:=by
    rw [logDeriv_apply,p.deriv,score]
  rw [d,h]
  have l:=logDeriv_prod (f:=fun i w => w - P.x i) (s:=Finset.univ) (x:=z)
    (fun i _ => P.avoids nz i) (fun _ _ => differentiableAt_id.sub_const _)
  rw [show (∏ i, fun w : ℂ => w - P.x i) = (fun w => ∏ i, (w - P.x i)) by funext w; rw [Finset.prod_apply]] at l
  refine l.trans (Finset.sum_congr rfl ?_)
  intro i _
  rw [logDeriv_apply,((hasDerivAt_id' z).sub_const _).deriv,one_div]
noncomputable def ratio (z:ℂ) (j i:Fin n):ℝ :=
  ‖P.x j - P.x i‖ / ‖z - P.x i‖
lemma ratioIndex (nz:p.eval z ≠ 0) (j i:Fin n) :
    P.ratio z j i ^ 2 = 1 + 2*((P.x j-z)*(z-P.x i)⁻¹).re +
      P.height z j^2 * (P.height z i^2)⁻¹:=by
  have nz0:=P.avoids nz i
  have m:=norm_pos_iff.mpr nz0
  have r:P.ratio z j i = ‖1 + (P.x j-z)*(z-P.x i)⁻¹‖:=by
    rw [show 1 + (P.x j-z)*(z-P.x i)⁻¹ = (P.x j-P.x i)/(z-P.x i)
      by field_simp;ring,norm_div,ratio]
  have norm (w:ℂ):‖1+w‖^2 = 1+2*w.re+‖w‖^2:=by
    simp only [Complex.sq_norm,Complex.normSq_apply,Complex.add_re,Complex.one_re,Complex.add_im,
      Complex.one_im]
    ring
  rw [r,norm,norm_mul,norm_inv,height,height,norm_sub_rev (P.x i)]
  have np:=P.np
  field_simp
lemma squareIndex (nz:p.eval z ≠ 0) (i:Fin n) :
    (‖P.Xn i‖^2 - ‖(n:ℂ)*z‖^2) * (P.height z i^2)⁻¹ =
      1 - 2 * (z * (z-P.x i)⁻¹).re:=by
  have t:=P.avoids nz i
  have m:=norm_pos_iff.mpr t
  rw [P.xNorm,norm_mul,Complex.norm_natCast,height,norm_sub_rev (P.x i),
    Complex.mul_re,Complex.inv_re,Complex.inv_im,← Complex.sq_norm]
  have np:=P.np
  field_simp
  simp only [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im]
  ring
end Pack
end Tang
end
section
namespace Tang
open scoped Classical
namespace Pack
variable {n:ℕ} {p:ℂ[X]} {a:ℂ} (P:Pack n p a) {i j:Fin n}
variable {z:ℂ} {D:ℝ}
lemma ratioIdentity (nz:p.eval z ≠ 0) (j:Fin n) :
    (∑ i,P.ratio z j i ^ 2) =
      n + 2*((P.x j-z)*score p z).re + P.height z j^2 * ∑ i,(P.height z i^2)⁻¹:=by
  simp only [P.ratioIndex nz j,Finset.sum_add_distrib,← Finset.mul_sum,← Complex.re_sum,
    P.scoreSum nz,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
lemma potentialBound (nz:p.eval z ≠ 0)
    (h:∀ i,D ≤ ‖P.Xn i‖^2 - ‖(n:ℂ)*z‖^2) :
    D * (∑ i,(P.height z i^2)⁻¹) ≤ n - 2 * (z * score p z).re:=by
  calc
    _ ≤ ∑ i,(‖P.Xn i‖^2 - ‖(n:ℂ)*z‖^2) * (P.height z i^2)⁻¹:=by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (h i) (by positivity)
    _ = _:=by
      simp only [P.squareIndex nz,Finset.sum_sub_distrib,← Finset.mul_sum,← Complex.re_sum,
        P.scoreSum nz,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
lemma ratioMajor (nz:p.eval z ≠ 0)
    (h:∀ i,D ≤ ‖P.Xn i‖^2 - ‖(n:ℂ)*z‖^2) (dp:0 < D)
    (sign:D * ((P.x j-z)*score p z).re ≤ P.height z j^2 * (z * score p z).re) :
    (∑ i,P.ratio z j i ^ 2) ≤ n + n * P.height z j^2 / D:=by
  rw [P.ratioIdentity nz]
  have u:=P.potentialBound nz h
  rw [add_assoc,add_le_add_iff_left,le_div_iff₀ dp]
  linarith [mul_le_mul_of_nonneg_left u (sq_nonneg (P.height z j))]
lemma exterior:P.S.card + P.E.card = n:=by
  rw [E,Finset.card_add_card_compl,Fintype.card_fin]
lemma secant {j:Fin n} (hi:i ∈ P.S) :
    (∑ l ∈ P.E,P.ratio z j l ^ 2) + P.ratio z j i^2 ≤ ∑ l,P.ratio z j l ^ 2:=by
  rw [← Finset.sum_add_sum_compl P.S,add_comm]
  exact add_le_add (Finset.single_le_sum (f:=fun l => P.ratio z j l ^ 2)
    (fun l _ => sq_nonneg _) hi) le_rfl
lemma scaleRatio (z:ℂ) (j i:Fin n) :
    P.ratio z j i = ‖P.Xn j-P.Xn i‖ / P.height z i:=by
  rw [P.dx,height,norm_sub_rev (P.x i),mul_div_mul_left _ _ P.np.ne']
  rfl
end Pack
end Tang
end
section
namespace Tang
open scoped Classical
namespace Pack
variable {n:ℕ} {p:ℂ[X]} {a:ℂ} (P:Pack n p a) {i j:Fin n}
variable {z:ℂ}
noncomputable def charge (z:ℂ) (j i:Fin n) :=
  Real.log (P.height z i) - Real.log (P.pair j i)
lemma totalPair (hj:j ∈ P.S):(∏ i,P.pair j i) = (n:ℝ)^n:=by
  simp only [pair,Finset.prod_mul_distrib,(P.inside hj).outerNorm P.x P.prod 0
    (mem_ball_self one_pos),mul_one,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
lemma totalHeight (z:ℂ):(∏ i,P.height z i) = (n:ℝ)^n * ‖p.eval z‖:=by
  rw [P.value,norm_prod]
  simp only [height,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  exact congrArg ((n:ℝ)^n * ·) (Finset.prod_congr rfl (fun i _ => norm_sub_rev _ _))
lemma totalCharge (nz:p.eval z ≠ 0) (hz:z ∈ region p a) (hj:j ∈ P.S) :
    (∑ i,P.charge z j i) < 0:=by
  simp only [charge,Finset.sum_sub_distrib]
  rw [← Real.log_prod (f:=P.height z) (fun i _ => (P.hPos nz i).ne'),
    ← Real.log_prod (f:=P.pair j) (fun i _ => (P.pairPos hj i).ne'),
    P.totalPair hj,P.totalHeight]
  have k:=(P.inside hj).small z hz
  have pos:=pow_pos P.np n
  rw [sub_neg]
  exact Real.log_lt_log (mul_pos pos (norm_pos_iff.mpr nz)) (mul_lt_of_lt_one_right pos k)
lemma ratioPos (nz:p.eval z ≠ 0) (hj:j ∈ P.S) (hi:i ∈ P.E) :
    0 < P.ratio z j i:=by
  have pos:=P.pairPos hj i
  rw [P.pairOut hj hi] at pos
  exact div_pos (pos_of_mul_pos_right pos P.np.le) (norm_pos_iff.mpr (P.avoids nz i))
lemma outCharge (nz:p.eval z ≠ 0) (hj:j ∈ P.S) (hi:i ∈ P.E) :
    P.charge z j i = -Real.log (P.ratio z j i):=by
  have b:=P.pairPos hj i
  have h:=P.hPos nz i
  have e:P.ratio z j i = P.pair j i / P.height z i:=by
    rw [P.scaleRatio,P.dx,P.pairOut hj hi]
  rw [charge,e,Real.log_div b.ne' h.ne',neg_sub]
lemma charges (nz:p.eval z ≠ 0) (hz:z ∈ region p a) (hj:j ∈ P.S) :
    (∑ i ∈ P.S,P.charge z j i) < ∑ i ∈ P.E,Real.log (P.ratio z j i):=by
  have out:(∑ i ∈ P.E,P.charge z j i) = -∑ i ∈ P.E,Real.log (P.ratio z j i):=by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i hi => P.outCharge nz hj hi
  have b:=P.totalCharge nz hz hj
  rw [← Finset.sum_add_sum_compl P.S] at b
  change (∑ i ∈ P.S,P.charge z j i) + (∑ i ∈ P.E,P.charge z j i) < 0 at b
  linarith
end Pack
end Tang
end
section
namespace Tang
lemma meanLog {ι:Type*} (s:Finset ι) {v:ι → ℝ}
    (vp:∀ i ∈ s,0 < v i) {M m:ℝ} (mm:(s.card:ℝ) ≤ m)
    (b:m ≤ M) (bound:∑ i ∈ s,v i ^ 2 ≤ M) :
    (∑ i ∈ s,Real.log (v i)) ≤ m/2 * Real.log (M/m) + (m - s.card)/2:=by
  by_cases se:s = ∅
  · simp only [se,Finset.sum_empty,Finset.card_empty,Nat.cast_zero] at mm ⊢
    rcases mm.eq_or_lt with eq|lt
    · simp [← eq]
    have one:1 ≤ M/m:=(one_le_div lt).mpr b
    have pos:=Real.log_nonneg one
    linarith [mul_nonneg lt.le pos]
  have mp:0 < m:=(Nat.cast_pos.mpr (Finset.card_pos.mpr (Finset.ne_empty_iff_nonempty.mp se))).trans_le mm
  let c:=M/m
  have one:1 ≤ c:=(one_le_div mp).mpr b
  have cp:0 < c:=zero_lt_one.trans_le one
  have cm:c*m = M:=div_mul_cancel₀ _ mp.ne'
  have k (i:ι) (hi:i ∈ s) :
      2 * Real.log (v i) ≤ Real.log c + (v i ^ 2 / c - 1):=by
    have hp:=vp i hi
    have h:=Real.log_le_sub_one_of_pos (div_pos (pow_pos hp 2) cp)
    rw [Real.log_div (pow_pos hp 2).ne' cp.ne',Real.log_pow,Nat.cast_ofNat] at h
    linarith
  have l:=Finset.sum_le_sum k
  rw [← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.sum_div,
    Finset.sum_const,Finset.sum_const,nsmul_eq_mul,nsmul_eq_mul,mul_one] at l
  have q:=(div_le_iff₀ cp).mpr (by linarith:(∑ i ∈ s,v i ^ 2) ≤ m*c)
  have t:=mul_le_mul_of_nonneg_right mm (Real.log_nonneg one)
  change (∑ i ∈ s,Real.log (v i)) ≤ m/2 * Real.log c + _
  linarith
open scoped Classical
namespace Pack
variable {n:ℕ} {p:ℂ[X]} {a:ℂ} (P:Pack n p a) {i j:Fin n}
variable {z:ℂ} {M m:ℝ}
lemma amgm (nz:p.eval z ≠ 0) (hz:z ∈ region p a) (hj:j ∈ P.S)
    (count:(P.E.card:ℝ) ≤ m) (extra:m ≤ M)
    (cap:∑ i ∈ P.E,P.ratio z j i ^ 2 ≤ M) :
    (∑ i ∈ P.S,P.charge z j i) < m/2 * Real.log (M/m) + (m - P.E.card)/2 :=
  (P.charges nz hz hj).trans_le (meanLog P.E (fun _ hi => P.ratioPos nz hj hi) count extra cap)
lemma count:(P.E.card:ℝ) = n-(P.S.card:ℝ):=by
  have h:(P.S.card:ℝ) + P.E.card = n:=by exact_mod_cast P.exterior
  linarith
lemma tight (nz:p.eval z ≠ 0) (hz:z ∈ region p a) (hj:j ∈ P.S)
    (extra:n-(P.S.card:ℝ) ≤ M) (cap:∑ i ∈ P.E,P.ratio z j i ^ 2 ≤ M) :
    (∑ i ∈ P.S,P.charge z j i) <
      (n-(P.S.card:ℝ))/2 * Real.log (M/(n-(P.S.card:ℝ))):=by
  have r:=P.amgm nz hz hj P.count.le extra cap
  simpa [P.count] using r
end Pack
end Tang
end
end
section
namespace Tang.Cert
def allCells (test:ℕ → ℕ → ℕ → ℕ → Bool) :
    ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0,p,q,d,e => test p q d e
  | f+1,p,q,d,e =>
    test p q d e ||
      if e-d ≤ 3*(q-p) then
        allCells test f p ((p+q)/2) d e && allCells test f ((p+q)/2) q d e
      else
        allCells test f p q d ((d+e)/2) && allCells test f p q ((d+e)/2) e
theorem allCells_valid {test:ℕ → ℕ → ℕ → ℕ → Bool} {x y:ℝ} {P:Prop}
    (sound:∀ p q d e:ℕ,test p q d e = true →
      (p:ℝ) ≤ x → x ≤ q → (d:ℝ) ≤ y → y ≤ e → P)
    {fuel p q d e:ℕ} (cert:allCells test fuel p q d e = true)
    (px:(p:ℝ) ≤ x) (xq:x ≤ q) (dy:(d:ℝ) ≤ y) (ye:y ≤ e):P:=by
  induction fuel generalizing p q d e with
  | zero => exact sound p q d e cert px xq dy ye
  | succ f ih =>
    rw [allCells,Bool.or_eq_true] at cert
    rcases cert with passed | splitCase
    · exact sound p q d e passed px xq dy ye
    split at splitCase <;> rw [Bool.and_eq_true] at splitCase
    · rcases le_total x (((p+q)/2:ℕ):ℝ) with h | h
      · exact ih splitCase.1 px h dy ye
      · exact ih splitCase.2 h xq dy ye
    · rcases le_total y (((d+e)/2:ℕ):ℝ) with h | h
      · exact ih splitCase.1 px xq dy h
      · exact ih splitCase.2 px xq h ye
end Tang.Cert
namespace Tang.Cert
theorem rootUpper {x:ℝ} {a:ℕ} (h:x ≤ a) :
    Real.sqrt x ≤ ((a.sqrt + 1:ℕ):ℝ):=by
  apply Real.sqrt_le_iff.mpr
  refine ⟨Nat.cast_nonneg _,h.trans ?_⟩
  exact_mod_cast (Nat.lt_succ_sqrt' a).le
theorem rootLower {x:ℝ} {a:ℕ} (h:(a:ℝ) ≤ x) :
    (a.sqrt:ℝ) ≤ Real.sqrt x:=by
  apply Real.le_sqrt_of_sq_le
  exact le_trans (by exact_mod_cast Nat.sqrt_le' a) h
theorem roundedUp (a b:ℕ) (hb:0 < b) :
    (a:ℝ) / b ≤ ((a/b + 1:ℕ):ℝ):=by
  apply (div_le_iff₀ (by exact_mod_cast hb:(0:ℝ) < b)).mpr
  have hu:a ≤ (a/b + 1)*b:=by
    rw [Nat.add_mul,Nat.one_mul,Nat.mul_comm (a/b)]
    have:=Nat.div_add_mod a b
    have:=Nat.mod_lt a hb
    omega
  exact_mod_cast hu
theorem roundedDown (a b:ℕ) (hb:0 < b) :
    ((a/b:ℕ):ℝ) ≤ (a:ℝ) / b:=by
  apply (le_div_iff₀ (by exact_mod_cast hb:(0:ℝ) < b)).mpr
  exact_mod_cast Nat.div_mul_le_self a b
theorem castGap (a b:ℕ):((a-b:ℕ):ℝ) = max ((a:ℝ) - b) 0:=by
  rcases le_total b a with h | h
  · rw [Nat.cast_sub h,max_eq_left]
    exact sub_nonneg.mpr (by exact_mod_cast h)
  · rw [Nat.sub_eq_zero_of_le h,Nat.cast_zero,max_eq_right]
    exact sub_nonpos.mpr (by exact_mod_cast h)
theorem gapUpper (a b:ℕ):(a:ℝ) - b ≤ ((a-b:ℕ):ℝ):=by
  rw [castGap]
  exact le_max_left _ _
theorem scaledRoot (x:ℝ):1000 * Real.sqrt x = Real.sqrt (1000^2 * x):=by
  rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (by norm_num:(0:ℝ) ≤ 1000)]
end Tang.Cert
namespace Tang.Cert
def pairCheck (p q d e:ℕ):Bool :=
  decide (285200 < 100*d+157*p) ||
    let a:=2852 - d - 7*p/6
    let T:=(e + (a*(18000+a)).sqrt + 1)/9 + 1
    let R:=((1080*q).sqrt + (1080*q + 4*(e+1)^2).sqrt + 2)/2 + 1
    decide (7*T^2*1000^2 + T^4 + 2*q*R*1000^2 < 4*1447*1000^3)
set_option maxHeartbeats 6000000 in
theorem pairVerified:allCells pairCheck 16 0 1080 0 2852 = true:=by
  decide +kernel
end Tang.Cert
namespace Tang.Cert
theorem pairUpperT {r u:ℝ} {p d e:ℕ}
    (hp:(p:ℝ) ≤ 1000*r) (hd:(d:ℝ) ≤ 1000*u) (he:1000*u ≤ e)
    (ha:0 ≤ 2.852-u-7*r/6) :
    let a:=2.852-u-7*r/6
    let b:=2852-d-7*p/6
    1000*((u+Real.sqrt (a*(18+a)))/9) ≤ ((((e+(b*(18000+b)).sqrt+1)/9+1):ℕ):ℝ):=by
  intro a b
  have ha₀:0 ≤ a:=ha
  have hb:1000*a ≤ b:=by
    have hf:=roundedDown (7*p) 6 (by norm_num)
    have hg:=gapUpper 2852 d
    have hi:=gapUpper (2852-d) (7*p/6)
    push_cast at hf hg
    unfold a b
    linarith only [hf,hg,hi,hp,hd]
  have hs:1000 * Real.sqrt (a*(18+a)) ≤ (((b*(18000+b)).sqrt+1:ℕ):ℝ):=by
    rw [scaledRoot]
    apply rootUpper
    push_cast
    calc
      _ = 1000*a*(18000+1000*a):=by ring
      _ ≤ _:=by gcongr
  have h9:=roundedUp (e+(b*(18000+b)).sqrt+1) 9 (by norm_num)
  push_cast at hs h9 ⊢
  linarith only [he,hs,h9]
theorem pairUpperR {r u:ℝ} {q e:ℕ}
    (hu:0 ≤ u) (hq:1000*r ≤ q) (he:1000*u ≤ e) :
    1000*((Real.sqrt (1.080*r) + Real.sqrt (1.080*r + 4*(u+0.001)^2))/2) ≤
      (((((1080*q).sqrt+(1080*q+4*(e+1)^2).sqrt+2)/2+1):ℕ):ℝ):=by
  have hs:1000 * Real.sqrt (1.080*r) ≤ (((1080*q).sqrt+1:ℕ):ℝ):=by
    rw [scaledRoot]
    apply rootUpper
    push_cast
    linarith only [hq]
  have ht:1000 * Real.sqrt (1.080*r+4*(u+0.001)^2) ≤
      (((1080*q+4*(e+1)^2).sqrt+1:ℕ):ℝ):=by
    rw [scaledRoot]
    apply rootUpper
    push_cast
    calc
      _ = 1080*(1000*r)+4*(1000*u+1)^2:=by norm_num; ring
      _ ≤ _:=by gcongr
  have h2:=roundedUp ((1080*q).sqrt+(1080*q+4*(e+1)^2).sqrt+2) 2 (by norm_num)
  push_cast at hs ht h2 ⊢
  linarith only [hs,ht,h2]
theorem pairPass {r t z:ℝ} {q T R:ℕ}
    (ht:0 ≤ t) (hz:0 ≤ z)
    (hq:1000*r ≤ q) (hT:1000*t ≤ T) (hR:1000*z ≤ R)
    (h:7*T^2*1000^2 + T^4 + 2*q*R*1000^2 < 4*1447*1000^3) :
    0 < 1.447 - 7/4*t^2 - 1/4*t^4 - r*z/2:=by
  have h':7*(T:ℝ)^2*1000^2 + (T:ℝ)^4 + 2*q*R*1000^2 < 4*1447*1000^3:=by
    exact_mod_cast h
  have h'':7*(1000*t)^2*1000^2+(1000*t)^4+2*(1000*r)*(1000*z)*1000^2 <
      4*1447*1000^3:=lt_of_le_of_lt (by gcongr) h'
  linarith only [h'']
theorem pairNine (r d:ℝ)
    (hr:0 ≤ r) (ru:r ≤ 1.080) (hd:0 ≤ d) (du:d + 1.57*r ≤ 2.852) :
    let a:=2.852 - d - 7*r/6
    let T:=(d + Real.sqrt (a * (18 + a))) / 9
    let R:=(Real.sqrt (1.080*r) + Real.sqrt (1.080*r + 4*(d+0.001)^2)) / 2
    0 < 1.447 - 7/4*T^2 - 1/4*T^4 - r*R/2:=by
  intro a T R
  have ha:0 ≤ a:=by unfold a; linarith only [du,hr]
  have ht:0 ≤ T:=by unfold T; positivity
  have hz:0 ≤ R:=by unfold R; positivity
  refine allCells_valid (x:=1000*r) (y:=1000*d) ?_ pairVerified ?_ ?_ ?_ ?_
  · intro p q l u h hp hq hl hu
    unfold pairCheck at h
    rw [Bool.or_eq_true] at h
    rcases h with excluded | passed
    · have hi:(285200:ℝ) < 100*l+157*p:=by exact_mod_cast of_decide_eq_true excluded
      linarith only [hi,du,hp,hl]
    · exact pairPass ht hz hq (pairUpperT hp hl hu ha) (pairUpperR hd hq hu)
        (of_decide_eq_true passed)
  · simp [hr]
  · push_cast
    linarith only [ru]
  · simp [hd]
  · push_cast
    linarith only [du,hr]
end Tang.Cert
namespace Tang.Cert
def vertCheck (n d e y w:ℕ):Bool :=
  let N:=1000*n
  let x:=1000*(n-6)
  let q:=(N^2-e^2).sqrt
  let Q:=(N^2-d^2).sqrt + 1
  let i:=((q-x)^2+(y+d)^2).sqrt
  let I:=((Q-x)^2+(w+e)^2).sqrt + 1 + 16
  let j:=((q-x)^2+(max (y-e) (d-w))^2).sqrt
  let J:=((Q-x)^2+(max (e-y) (w-d))^2).sqrt + 1 + 16
  let T:=(N-16)^2 - x^2 - w^2
  let rr:=400*(3031-2*d)/314 + 1
  let r:=min 1123 rr
  let s:=min 1123 (rr/2 + 1)
  let R:=(s + (s^2 + 4*(2*e+32)^2).sqrt + 1)/2 + 1
  let M:=N + N*J^2/T + 1 - 1000*(2*d-32)^2/I^2
  decide (e ≤ N) && decide (x+3000 ≤ q) &&
    (decide (N+2962 < (x^2+y^2).sqrt + i) ||
      (decide (0 < T) && decide (x*J^2 < (q-16-x)*T) &&
       decide ((r*R)^2 * M^(n-2) < ((j-16)*(i-16))^2 * (1000*(n-2))^(n-2))))
set_option maxHeartbeats 12000000 in
theorem vertVerified (n:ℕ) (lo:8 ≤ n) (hi:n ≤ 15) :
    allCells (vertCheck n) 18 0 1481 0 6000 = true:=by
  interval_cases n <;> decide +kernel
end Tang.Cert
namespace Tang.Cert
theorem vertQ {n d:ℝ} {N a b:ℕ}
    (hn:1000*n = N) (hd:0 ≤ d)
    (ha:(a:ℝ) ≤ 1000*(d/2)) (hb:1000*(d/2) ≤ b) (h:b ≤ N) :
    let q:=Real.sqrt (n^2-d^2/4)
    ((N^2-b^2).sqrt:ℝ) ≤ 1000*q ∧
      1000*q ≤ (((N^2-a^2).sqrt+1:ℕ):ℝ):=by
  intro q
  unfold q
  rw [scaledRoot]
  constructor
  · apply rootLower
    rw [Nat.cast_sub (show b^2 ≤ N^2 by gcongr)]
    push_cast
    calc
      _ ≤ (N:ℝ)^2-(1000*(d/2))^2:=by gcongr
      _ = _:=by rw [← hn]; ring
  · apply rootUpper
    refine le_trans ?_ (gapUpper (N^2) (a^2))
    push_cast
    calc
      _ = (N:ℝ)^2-(1000*(d/2))^2:=by rw [← hn]; ring
      _ ≤ _:=by gcongr
theorem vertShift {q x:ℝ} {l u X:ℕ} (hx:1000*x = X)
    (hl:(l:ℝ) ≤ 1000*q) (hu:1000*q ≤ u) (h:X+3000 ≤ l) :
    3 ≤ q-x ∧ ((l-X:ℕ):ℝ) ≤ 1000*(q-x) ∧ 1000*(q-x) ≤ ((u-X:ℕ):ℝ):=by
  have hp:(X:ℝ)+3000 ≤ l:=by exact_mod_cast h
  refine ⟨by linarith only [hp,hx,hl],?_,?_⟩
  · rw [Nat.cast_sub (show X ≤ l by omega)]
    linarith only [hx,hl]
  · exact le_trans (by linarith only [hx,hu]) (gapUpper u X)
theorem vertGap {d Y:ℝ} {a b y w:ℕ}
    (ha:(a:ℝ) ≤ 1000*(d/2)) (hb:1000*(d/2) ≤ b)
    (hy:(y:ℝ) ≤ 1000*Y) (hw:1000*Y ≤ w) :
    ((max (y-b) (a-w):ℕ):ℝ) ≤ |1000*(Y-d/2)| ∧
      |1000*(Y-d/2)| ≤ ((max (b-y) (w-a):ℕ):ℝ):=by
  rw [Nat.cast_max,Nat.cast_max]
  constructor
  · rw [castGap,castGap]
    have h₁:=le_abs_self (1000*(Y-d/2))
    have h₂:=neg_le_abs (1000*(Y-d/2))
    apply max_le
    · exact max_le (by linarith only [hy,hb,h₁]) (abs_nonneg _)
    · exact max_le (by linarith only [ha,hw,h₂]) (abs_nonneg _)
  · rw [abs_le]
    constructor
    · have h₁:=(gapUpper b y).trans (le_max_left _ ((↑(w-a:ℕ)):ℝ))
      linarith only [hy,hb,h₁]
    · have h₂:=(gapUpper w a).trans (le_max_right ((↑(b-y:ℕ)):ℝ) _)
      linarith only [ha,hw,h₂]
theorem vertRoot {v z:ℝ} {l u a b:ℕ}
    (hl:(l:ℝ) ≤ 1000*v) (hu:1000*v ≤ u)
    (ha:(a:ℝ) ≤ |1000*z|) (hb:|1000*z| ≤ b) :
    let H:=Real.sqrt (v^2+z^2)
    ((l^2+a^2).sqrt:ℝ) ≤ 1000*H ∧
      1000*(H+0.016) ≤ (((u^2+b^2).sqrt+1+16:ℕ):ℝ):=by
  intro H
  have h₀:=(Nat.cast_nonneg l).trans hl
  constructor
  · unfold H
    rw [scaledRoot]
    apply rootLower
    push_cast
    calc
      _ ≤ (1000*v)^2 + |1000*z|^2:=by gcongr
      _ = _:=by rw [sq_abs]; ring
  · have h:1000*H ≤ (((u^2+b^2).sqrt+1:ℕ):ℝ):=by
      unfold H
      rw [scaledRoot]
      apply rootUpper
      push_cast
      calc
        _ = (1000*v)^2 + |1000*z|^2:=by rw [sq_abs]; ring
        _ ≤ _:=by gcongr
    push_cast at h ⊢
    linarith only [h]
theorem vertRootMin {v:ℝ} (h:3 ≤ v) (z:ℝ) :
    3 ≤ Real.sqrt (v^2+z^2):=by
  apply Real.le_sqrt_of_sq_le
  nlinarith only [h,sq_nonneg z]
end Tang.Cert
namespace Tang.Cert
theorem vertCap {z:ℝ} {m:ℕ} (h:1000*z ≤ m) :
    1000 * min 1.123 z ≤ ((min 1123 m:ℕ):ℝ):=by
  rw [Nat.cast_min]
  push_cast
  exact le_min (by linarith only [min_le_left 1.123 z])
    (by linarith only [min_le_right 1.123 z,h])
theorem vertMean {v w:ℝ} {a b:ℕ}
    (hv:1000*v ≤ a) (hw:1000*w ≤ ((b+1:ℕ):ℝ)) :
    1000*((v+w)/2) ≤ (((a+b+1)/2+1:ℕ):ℝ):=by
  refine le_trans ?_ (roundedUp (a+b+1) 2 (by norm_num))
  push_cast at hw ⊢
  linarith only [hv,hw]
theorem vertCapRadical {d s:ℝ} {b S:ℕ}
    (hd:0 ≤ d) (hb:1000*(d/2) ≤ b) (hs₀:0 ≤ s) (hs:1000*s ≤ S) :
    1000*((s + Real.sqrt (s^2+4*(d+0.032)^2))/2) ≤
      (((S+(S^2+4*(2*b+32)^2).sqrt+1)/2+1:ℕ):ℝ):=by
  have ht:1000*Real.sqrt (s^2+4*(d+0.032)^2) ≤
      (((S^2+4*(2*b+32)^2).sqrt+1:ℕ):ℝ):=by
    rw [scaledRoot]
    apply rootUpper
    push_cast
    have hb':1000*d ≤ 2*b:=by linarith only [hb]
    calc
      _ = (1000*s)^2 + 4*(1000*d+32)^2:=by norm_num; ring
      _ ≤ _:=by gcongr
  exact vertMean hs ht
theorem vertRadius {d:ℝ} {a b:ℕ}
    (hd:0 ≤ d) (du:d ≤ 2.962) (ha:(a:ℝ) ≤ 1000*(d/2)) (hb:1000*(d/2) ≤ b) :
    let B:=4/3.14*(3.031-d)
    let r:=min 1.123 B
    let s:=min 1.123 (B/2)
    let R:=(s + Real.sqrt (s^2+4*(d+0.032)^2))/2
    let rr:=400*(3031-2*a)/314 + 1
    let S:=min 1123 (rr/2+1)
    0 ≤ r ∧ 0 ≤ R ∧ 1000*r ≤ ((min 1123 rr:ℕ):ℝ) ∧
      1000*R ≤ ((((S+(S^2+4*(2*b+32)^2).sqrt+1)/2+1:ℕ)):ℝ):=by
  intro B r s R rr S
  have hB₀:0 ≤ B:=by unfold B; linarith only [du]
  have hs₀:0 ≤ s:=le_min (by norm_num) (by positivity)
  have hB:1000*B ≤ rr:=by
    refine le_trans ?_ (roundedUp (400*(3031-2*a)) 314 (by norm_num))
    have hg:=gapUpper 3031 (2*a)
    push_cast at hg ⊢
    unfold B
    linarith only [hg,ha]
  have hs:1000*s ≤ S:=by
    apply vertCap
    refine le_trans ?_ (roundedUp rr 2 (by norm_num))
    push_cast
    linarith only [hB]
  exact ⟨le_min (by norm_num) hB₀,by unfold R; positivity,vertCap hB,
    vertCapRadical hd hb hs₀ hs⟩
theorem vertInDomain {x Y H n:ℝ} {X y i N:ℕ}
    (hx:1000*x = X) (hn:1000*n = N)
    (hy:(y:ℝ) ≤ 1000*Y) (hi:(i:ℝ) ≤ 1000*H)
    (h:Real.sqrt (x^2+Y^2)+H ≤ n+2.962) :
    (X^2+y^2).sqrt+i ≤ N+2962:=by
  have h₁:((X^2+y^2).sqrt:ℝ) ≤ 1000*Real.sqrt (x^2+Y^2):=by
    rw [scaledRoot]
    apply rootLower
    push_cast
    rw [← hx]
    calc
      _ ≤ (1000*x)^2+(1000*Y)^2:=by gcongr
      _ = _:=by ring
  have h₂:((X^2+y^2).sqrt:ℝ)+i ≤ N+2962:=by linarith only [h₁,hi,hn,h]
  exact_mod_cast h₂
theorem vertT {n x Y:ℝ} {N X w:ℕ}
    (hn:1000*n = N) (hx:1000*x = X) (hn₀:8 ≤ n)
    (hy:0 ≤ Y) (hw:1000*Y ≤ w)
    (ht:0 < (N-16)^2 - X^2 - w^2) :
    (((N-16)^2 - X^2 - w^2:ℕ):ℝ) ≤ 1000^2*((n-0.016)^2-x^2-Y^2):=by
  have hN:16 ≤ N:=by exact_mod_cast (show (16:ℝ) ≤ N by linarith only [hn,hn₀])
  have h₁:X^2 ≤ (N-16)^2:=by omega
  have h₂:w^2 ≤ (N-16)^2-X^2:=by omega
  rw [Nat.cast_sub h₂,Nat.cast_sub h₁]
  push_cast
  rw [Nat.cast_sub hN,← hn,← hx]
  push_cast
  calc
    _ ≤ (1000*n-16)^2-(1000*x)^2-(1000*Y)^2:=by gcongr
    _ = _:=by norm_num; ring
theorem vertSlope {q x J T:ℝ} {l X j t:ℕ}
    (hx:1000*x = X) (hq:(l:ℝ) ≤ 1000*q) (hg:X+3000 ≤ l)
    (hj:1000*(J+0.016) ≤ j) (hj₀:0 ≤ J) (ht:(t:ℝ) ≤ 1000^2*T)
    (h:X*j^2 < (l-16-X)*t) :
    x*(J+0.016)^2 < (q-0.016-x)*T:=by
  have h₁:1000*x*(1000*(J+0.016))^2 ≤ ((X*j^2:ℕ):ℝ):=by
    rw [hx]
    push_cast
    gcongr
  have h₂:((l-16-X:ℕ):ℝ) ≤ 1000*(q-0.016-x):=by
    rw [Nat.cast_sub (show X ≤ l-16 by omega),Nat.cast_sub (show 16 ≤ l by omega)]
    push_cast
    linarith only [hq,hx]
  have h₃:(((l-16-X)*t:ℕ):ℝ) ≤ 1000*(q-0.016-x)*(1000^2*T):=by
    rw [Nat.cast_mul]
    exact mul_le_mul h₂ ht (Nat.cast_nonneg _) ((Nat.cast_nonneg _).trans h₂)
  have h₄:((X*j^2:ℕ):ℝ) < (((l-16-X)*t:ℕ):ℝ):=by exact_mod_cast h
  linarith only [lt_of_le_of_lt h₁ (lt_of_lt_of_le h₄ h₃)]
end Tang.Cert
namespace Tang.Cert
theorem vertPlus {n J T:ℝ} {N j t:ℕ}
    (hn:1000*n = N) (hj:1000*(J+0.016) ≤ j) (hj₀:0 ≤ J)
    (ht:(t:ℝ) ≤ 1000^2*T) (ht₀:0 < t) :
    1000*(n*(J+0.016)^2/T) ≤ ((N*j^2/t+1:ℕ):ℝ):=by
  have ht':(0:ℝ) < t:=by exact_mod_cast ht₀
  have hT:0 < T:=by linarith only [ht',ht]
  refine le_trans ?_ (roundedUp (N*j^2) t ht₀)
  push_cast
  calc
    _ = (1000*n)*(1000*(J+0.016))^2/(1000^2*T):=by field_simp
    _ ≤ _:=by
      rw [hn]
      apply div_le_div₀ (by positivity) _ ht' ht
      gcongr
theorem vertMinus {d I:ℝ} {a i:ℕ}
    (ha:(a:ℝ) ≤ 1000*(d/2)) (hi:1000*(I+0.016) ≤ i) (hi₀:3 ≤ I) :
    ((1000*(2*a-32)^2/i^2:ℕ):ℝ) ≤
      1000*((max (d-0.032) 0)^2/(I+0.016)^2):=by
  have hI:0 < I+0.016:=by linarith only [hi₀]
  have hi':(0:ℝ) < i:=lt_of_lt_of_le (by positivity) hi
  have hi₂:0 < i^2:=pow_pos (by exact_mod_cast hi') 2
  have hg:((2*a-32:ℕ):ℝ) ≤ 1000*max (d-0.032) 0:=by
    rw [castGap]
    push_cast
    apply max_le
    · linarith only [ha,le_max_left (d-0.032) (0:ℝ)]
    · linarith only [le_max_right (d-0.032) (0:ℝ)]
  refine le_trans (roundedDown (1000*(2*a-32)^2) (i^2) hi₂) ?_
  push_cast
  calc
    _ ≤ 1000*(1000*max (d-0.032) 0)^2/(1000*(I+0.016))^2:=by
      apply div_le_div₀ (by positivity) _ (by positivity) (by gcongr)
      gcongr
    _ = _:=by field_simp
theorem vertM {n d I J T:ℝ} {N a i j t:ℕ}
    (hn:1000*n = N) (hn₀:8 ≤ n) (du:d ≤ 2.962) (ha:(a:ℝ) ≤ 1000*(d/2))
    (hi:1000*(I+0.016) ≤ i) (hi₀:3 ≤ I) (hj:1000*(J+0.016) ≤ j) (hj₀:0 ≤ J)
    (ht:(t:ℝ) ≤ 1000^2*T) (ht₀:0 < t) :
    let M:=n+n*(J+0.016)^2/T-(max (d-0.032) 0)^2/(I+0.016)^2
    0 ≤ M ∧ 1000*M ≤ ((N+N*j^2/t+1-1000*(2*a-32)^2/i^2:ℕ):ℝ):=by
  intro M
  constructor
  · have hI:0 < I+0.016:=by linarith only [hi₀]
    have hT:0 < T:=by
      have h':(0:ℝ) < t:=by exact_mod_cast ht₀
      linarith only [h',ht]
    have hN:0 ≤ n:=by linarith only [hn₀]
    have hp:max (d-0.032) 0 ≤ I+0.016 :=
      max_le (by linarith only [hi₀,du]) hI.le
    have hm:(max (d-0.032) 0)^2/(I+0.016)^2 ≤ 1 :=
      (div_le_one (by positivity)).mpr (pow_le_pow_left₀ (le_max_right _ _) hp 2)
    have hh:0 ≤ n*(J+0.016)^2/T:=by positivity
    unfold M
    linarith only [hn₀,hh,hm]
  · have hp:=vertPlus hn hj hj₀ ht ht₀
    have hm:=vertMinus ha hi hi₀
    refine le_trans ?_ (gapUpper (N+N*j^2/t+1) (1000*(2*a-32)^2/i^2))
    push_cast at hp ⊢
    unfold M
    linarith only [hp,hm,hn]
end Tang.Cert
namespace Tang.Cert
theorem vertErode {a:ℕ} {x:ℝ} (ha:(a:ℝ) ≤ 1000*x) (hx:3 ≤ x) :
    ((a-16:ℕ):ℝ) ≤ 1000*(x-0.016):=by
  rw [castGap]
  push_cast
  exact max_le (by linarith only [ha]) (by linarith only [hx])
theorem vertPower {n a b i j m:ℕ} {r R I J M:ℝ}
    (hn:8 ≤ n) (hr₀:0 ≤ r) (hR₀:0 ≤ R) (hM₀:0 ≤ M)
    (hr:1000*r ≤ a) (hR:1000*R ≤ b) (hM:1000*M ≤ m)
    (hi:(i:ℝ) ≤ 1000*I) (hI:3 ≤ I) (hj:(j:ℝ) ≤ 1000*J) (hJ:3 ≤ J)
    (h:(a*b)^2*m^(n-2) < ((j-16)*(i-16))^2*(1000*(n-2))^(n-2)) :
    (r*R)^2*M^(n-2) < ((J-0.016)*(I-0.016))^2*((n:ℝ)-2)^(n-2):=by
  have hN:((1000*(n-2):ℕ):ℝ) = 1000*((n:ℝ)-2):=by
    rw [Nat.cast_mul,Nat.cast_sub (show 2 ≤ n by omega)]
    push_cast
    rfl
  have hi':=vertErode hi hI
  have hj':=vertErode hj hJ
  have hI':=(Nat.cast_nonneg _).trans hi'
  have hJ':=(Nat.cast_nonneg _).trans hj'
  have h₁:((1000*r)*(1000*R))^2*(1000*M)^(n-2) <
      ((1000*(J-0.016))*(1000*(I-0.016)))^2*(1000*((n:ℝ)-2))^(n-2):=by
    calc
      _ ≤ ((a:ℝ)*b)^2*(m:ℝ)^(n-2):=by gcongr
      _ < (((j-16:ℕ):ℝ)*((i-16:ℕ):ℝ))^2*((1000*(n-2):ℕ):ℝ)^(n-2):=by
        exact_mod_cast h
      _ ≤ _:=by rw [← hN]; gcongr
  have hp:0 < (1000:ℝ)^4 * 1000^(n-2):=by positivity
  apply (mul_lt_mul_iff_right₀ hp).mp
  rw [mul_pow (1000:ℝ) M,mul_pow (1000:ℝ) ((n:ℝ)-2)] at h₁
  linarith only [h₁]
end Tang.Cert
namespace Tang.Cert
theorem vertPos {T:ℝ} {t:ℕ} (ht:0 < t) (h:(t:ℝ) ≤ 1000^2*T) :
    0 < T:=by
  have h₀:(0:ℝ) < t:=by exact_mod_cast ht
  linarith only [h,h₀]
theorem vertical (n:ℕ) (d Y:ℝ) (lo:8 ≤ n) (hi:n ≤ 15)
    (hd:0 ≤ d) (du:d ≤ 2.962) (hy:0 ≤ Y) (yu:Y < 6) :
    let N:=(n:ℝ)
    let q:=Real.sqrt (N^2 - d^2/4)
    let x:=N - 6
    let I:=Real.sqrt ((q-x)^2 + (Y+d/2)^2)
    let J:=Real.sqrt ((q-x)^2 + (Y-d/2)^2)
    let T:=(N-0.016)^2 - x^2 - Y^2
    let M:=N + N * (J+0.016)^2 / T - (max (d-0.032) 0)^2 / (I+0.016)^2
    let b:=4/3.14 * (3.031-d)
    let r:=min 1.123 b
    let s:=min 1.123 (b/2)
    let R:=(s + Real.sqrt (s^2 + 4*(d+0.032)^2))/2
    Real.sqrt (x^2 + Y^2) + I ≤ N + 2.962 →
      0 < T ∧ x * (J+0.016)^2 < (q-0.016-x)*T ∧
      (r*R)^2 * M^(n-2) < ((J-0.016)*(I-0.016))^2 * (N-2)^(n-2):=by
  intro N q x I J T M b r s R source
  have hn:8 ≤ N:=by unfold N; exact_mod_cast lo
  have hN:1000*N = ((1000*n:ℕ):ℝ):=by simp [N]
  have hx:1000*x = ((1000*(n-6):ℕ):ℝ):=by
    rw [Nat.cast_mul,Nat.cast_sub (show 6 ≤ n by omega)]
    simp [x,N]
  refine allCells_valid (x:=1000*(d/2)) (y:=1000*Y) ?_ (vertVerified n lo hi) ?_ ?_ ?_ ?_
  · intro a c y w h ha hc hyl hw
    simp only [vertCheck,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at h
    obtain ⟨⟨hcN,hg⟩,hcheck⟩:=h
    obtain ⟨hq,hQ⟩:=vertQ hN hd ha hc hcN
    obtain ⟨hgap,hl,hu⟩:=vertShift hx hq hQ hg
    have hsumₗ:((y+a:ℕ):ℝ) ≤ |1000*(Y+d/2)|:=by
      rw [abs_of_nonneg (by positivity),Nat.cast_add]
      linarith only [hyl,ha]
    have hsumᵤ:|1000*(Y+d/2)| ≤ ((w+c:ℕ):ℝ):=by
      rw [abs_of_nonneg (by positivity),Nat.cast_add]
      linarith only [hw,hc]
    obtain ⟨hiₗ,hiᵤ⟩:=vertRoot hl hu hsumₗ hsumᵤ
    rcases hcheck with excluded | ⟨⟨ht,slope⟩,power⟩
    · exact False.elim (not_lt_of_ge (vertInDomain hx hN hyl hiₗ source) excluded)
    obtain ⟨hsubₗ,hsubᵤ⟩:=vertGap ha hc hyl hw
    obtain ⟨hjₗ,hjᵤ⟩:=vertRoot hl hu hsubₗ hsubᵤ
    have hI:3 ≤ I:=vertRootMin hgap (Y+d/2)
    have hJ:3 ≤ J:=vertRootMin hgap (Y-d/2)
    have hJ₀:0 ≤ J:=le_trans (by norm_num) hJ
    have hT:=vertT hN hx hn hy hw ht
    refine ⟨vertPos ht hT,vertSlope hx hq hg hjᵤ hJ₀ hT slope,?_⟩
    obtain ⟨hM₀,hM⟩:=vertM hN hn du ha hiᵤ hI hjᵤ hJ₀ hT ht
    obtain ⟨hr₀,hR₀,hr,hR⟩:=vertRadius hd du ha hc
    exact vertPower lo hr₀ hR₀ hM₀ hr hR hM hiₗ hI hjₗ hJ power
  · rw [Nat.cast_zero]
    positivity
  · push_cast
    linarith only [du]
  · rw [Nat.cast_zero]
    positivity
  · push_cast
    linarith only [yu]
end Tang.Cert
namespace Tang.Cert
theorem radialCoeff (n h:ℝ) (lo:16 ≤ n) (hp:9-0.00015 ≤ h) (hu:h ≤ 9+2.852) :
    let D:=(n-0.00015)^2 - (n-9)^2
    0 < D ∧ h^2*((n-0.00015)^2+(n-9)^2) ≤ D^2:=by
  intro D
  have h₀:0 ≤ h:=by linarith only [hp]
  constructor
  · unfold D
    linarith only [lo]
  · calc
      _ ≤ (9+2.852)^2*((n-0.00015)^2+(n-9)^2):=by gcongr
      _ ≤ _:=by
        unfold D
        linarith only [lo,sq_nonneg (n-16)]
theorem radialMajorant (n:ℝ) (lo:16 ≤ n) :
    let D:=(n-0.00015)^2 - (n-9)^2
    n/D ≤ 1/18+0.00001+0.26/(n-2)+0.56/(n-2)^2+0.9/(n-2)^3:=by
  intro D
  have hp:0 < D:=by unfold D; linarith only [lo]
  have hm:0 < n-2:=by linarith only [lo]
  have ht:=sub_nonneg.mpr lo
  field_simp
  unfold D
  linarith only [ht,pow_nonneg ht 2,pow_nonneg ht 3,pow_nonneg ht 4]
theorem radialQuartic {m c:ℝ} (hm:0 < m) (hc:0 ≤ c) :
    m+c+c^2/(2*m)+c^3/(6*m^2)+c^4/(24*m^3) ≤ m*Real.exp (c/m):=by
  have ht:=Real.sum_le_exp_of_nonneg (div_nonneg hc hm.le) 5
  norm_num [Finset.sum_range_succ,Nat.factorial] at ht
  refine le_trans ?_ (mul_le_mul_of_nonneg_left ht hm.le)
  apply le_of_eq
  field_simp
theorem radialTerms {s c m u:ℝ}
    (hs:80.9 ≤ s) (hu:s ≤ 141) (hc:2+s/18 ≤ c) (hm:0 < m) (hmu:m ≤ u) :
    (1/18+0.00001+0.26/u+0.56/u^2+0.9/u^3)*s ≤
      s/18+0.002+c^2/(2*m)+c^3/(6*m^2)+c^4/(24*m^3):=by
  have hs₀:0 ≤ s:=by linarith only [hs]
  have hc₀:6.49 ≤ c:=by linarith only [hs,hc]
  have h₂:0.52*s ≤ c^2:=by
    refine le_trans ?_ (pow_le_pow_left₀ (by positivity) hc 2)
    linarith only [hs,sq_nonneg (s-80.9)]
  have h₃:3.36*s ≤ c^3:=by
    calc
      _ ≤ 0.52*s*6.49:=by linarith only [hs₀]
      _ ≤ c^2*c:=by gcongr
      _ = _:=by ring
  have h₄:21.6*s ≤ c^4:=by
    calc
      _ ≤ 3.36*s*6.49:=by linarith only [hs₀]
      _ ≤ c^3*c:=by gcongr
      _ = _:=by ring
  rw [add_mul,add_mul,add_mul]
  refine add_le_add (add_le_add (add_le_add ?_ ?_) ?_) ?_
  · linarith only [hu]
  · rw [div_mul_eq_mul_div,← div_div]
    exact div_le_div₀ (by positivity) (by linarith only [h₂]) hm hmu
  · rw [div_mul_eq_mul_div,← div_div]
    have hc':0 ≤ c:=by linarith only [hc₀]
    exact div_le_div₀ (by positivity) (by linarith only [h₃]) (sq_pos_of_pos hm) (by gcongr)
  · rw [div_mul_eq_mul_div,← div_div]
    exact div_le_div₀ (by positivity) (by linarith only [h₄]) (pow_pos hm 3) (by gcongr)
theorem radialCost (n h k:ℝ) (lo:16 ≤ n) (hp:9-0.00015 ≤ h)
    (hu:h ≤ 9+2.852) (kl:2 ≤ k) (ku:k ≤ n) :
    let D:=(n-0.00015)^2 - (n-9)^2
    (n-k)/2 * Real.log ((n+n*h^2/D)/(n-k)) ≤ k/2 + h^2/36 + 0.001:=by
  intro D
  have hn:0 < n:=by linarith only [lo]
  have hk:0 < k:=by linarith only [kl]
  rcases ku.eq_or_lt with eq | lt
  · rw [eq,sub_self,zero_div,zero_mul]
    positivity
  have hm:=sub_pos.mpr lt
  let c:=k+h^2/18+0.002
  have hc:0 ≤ c:=by unfold c; positivity
  have hD:0 < D:=(radialCoeff n h lo hp hu).1
  have h₀:80.9 ≤ h^2:=by nlinarith only [hp]
  have h₁:h^2 ≤ 141:=by nlinarith only [hp,hu]
  have h₂:2+h^2/18 ≤ c:=by unfold c; linarith only [kl]
  have h₃:n-k ≤ n-2:=by linarith only [kl]
  have hmain:n+n*h^2/D ≤ (n-k)*Real.exp (c/(n-k)):=by
    calc
      _ = n+n/D*h^2:=by rw [div_mul_eq_mul_div]
      _ ≤ n+(1/18+0.00001+0.26/(n-2)+0.56/(n-2)^2+0.9/(n-2)^3)*h^2 :=
        add_le_add_right (mul_le_mul_of_nonneg_right (radialMajorant n lo) (sq_nonneg _)) _
      _ ≤ n+(h^2/18+0.002+c^2/(2*(n-k))+c^3/(6*(n-k)^2)+c^4/(24*(n-k)^3)) :=
        add_le_add_right (radialTerms h₀ h₁ h₂ hm h₃) _
      _ = n-k+c+c^2/(2*(n-k))+c^3/(6*(n-k)^2)+c^4/(24*(n-k)^3):=by
        unfold c
        ring
      _ ≤ _:=radialQuartic hm hc
  have hl:Real.log ((n+n*h^2/D)/(n-k)) ≤ c/(n-k):=by
    apply (Real.log_le_iff_le_exp (by positivity)).mpr
    rw [div_le_iff₀ hm,mul_comm _ (n-k)]
    exact hmain
  have hc':=(le_div_iff₀ hm).mp hl
  unfold c at hc'
  linarith only [hc']
end Tang.Cert
end
section
open Set MeasureTheory MeasureTheory.Measure Polynomial ENNReal Metric Filter Topology Erdos1044
open scoped Real
section
namespace Tang
open scoped ComplexConjugate
lemma radialSignAux {z x b:ℂ} {A:ℝ} (e:z*b = (A:ℂ)) :
    2 * ‖z‖^2 * ((x-z)*b).re = A * (‖x‖^2 - ‖z‖^2 - ‖x-z‖^2):=by
  have m:(‖z‖:ℂ)^2 * ((x-z)*b) = (A:ℂ) * ((x-z)*conj z):=by
    rw [← e,← Complex.ofReal_pow,Complex.sq_norm,← Complex.mul_conj]
    ring
  have k:=congrArg Complex.re m
  rw [← Complex.ofReal_pow,Complex.re_ofReal_mul,Complex.re_ofReal_mul] at k
  rw [mul_assoc,k,Hull.sqdist,Complex.mul_re,Complex.sub_re,Complex.sub_im,Complex.conj_re,
    Complex.conj_im,Hull.dot,Complex.sq_norm z,Complex.normSq_apply z]
  ring
lemma radialSign {D n h r t A B:ℝ} (rp:0 < r) (dp:0 < D)
    (ap:A ≤ 0) (e:2 * r^2 * B = A * (t^2-r^2 - h^2))
    (l:n ≤ t^2) (d:D = n-r^2) (u:h^2 * (n+r^2) ≤ D^2) :
    D * B ≤ h^2 * A:=by
  have b:=mul_le_mul_of_nonneg_left l dp.le
  have k:2 * r^2 * h^2 ≤ D*(t^2-r^2-h^2):=by
    subst D
    nlinarith
  apply le_of_mul_le_mul_left _ (show 0 < 2*r^2 by positivity)
  linarith [mul_le_mul_of_nonpos_left k ap,congrArg (D * ·) e]
open scoped Classical
namespace Pack
variable {n:ℕ} {p:ℂ[X]} {a:ℂ} (P:Pack n p a) {i j:Fin n}
lemma upperScore (hi:16 ≤ n) (hj:j ∈ P.S)
    {z:ℂ} (hz:z ∈ region p a) (pos:‖(n:ℂ)*z‖ = n-9)
    (nz:p.eval z ≠ 0) {A:ℝ} (ap:A ≤ 0) (e:z * score p z = A) :
    let D:=((n:ℝ)-0.00015)^2 - ((n:ℝ)-9)^2
    (∑ i ∈ P.E,P.ratio z j i^2) ≤ n + n * P.height z j^2 / D:=by
  intro D
  have h:(16:ℝ) ≤ n:=by exact_mod_cast hi
  have l (i:Fin n):((n:ℝ)-0.00015)^2 ≤ ‖P.Xn i‖^2:=by
    have w:=P.loss16 hi i
    rw [P.loss] at w
    rw [P.xNorm]
    exact pow_le_pow_left₀ (by linarith) (by linarith) 2
  obtain ⟨lo,hu⟩:=P.remHeight hi (subset_closure hz) pos hj
  obtain ⟨dp,u⟩:=Cert.radialCoeff n (P.height z j) h lo hu
  refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ P.E)
    (fun _ _ _ => sq_nonneg _)) (P.ratioMajor nz ?_ dp ?_)
  · intro i
    rw [pos]
    exact sub_le_sub (l i) le_rfl
  rw [e,Complex.ofReal_re]
  refine radialSign (r:=(n:ℝ)-9) (by linarith) dp ap ?_ (l j) rfl u
  have m:=radialSignAux (x:=P.x j) e
  rw [norm_mul,Complex.norm_natCast] at pos
  rw [P.xNorm,height,← pos]
  linear_combination (n:ℝ)^2 * m
end Pack
end Tang
end
section
namespace Tang
namespace Cost
lemma lower {x:ℝ} (h:0 < x) (a b:ℕ) :
    (b:ℝ)*Real.log 2 + (1-2^b/x^a) ≤ (a:ℝ)*Real.log x:=by
  have u:=Real.log_le_sub_one_of_pos (show 0 < (2:ℝ)^b / x^a by positivity)
  rw [Real.log_div (by positivity) (by positivity),Real.log_pow,Real.log_pow] at u
  linarith
lemma baseLog:2.197 ≤ Real.log (9-0.00015):=by
  have b:=lower (by norm_num:(0:ℝ) < 9-0.00015) 6 19
  norm_num at b
  linarith [Real.log_two_gt_d9]
lemma endLog:2.471 ≤ Real.log (9+2.852):=by
  have b:=lower (by norm_num:(0:ℝ) < 9+2.852) 5 18
  norm_num at b
  linarith [Real.log_two_gt_d9]
lemma base {x:ℝ} (hx:9-0.00015 ≤ x):2.197 ≤ Real.log x :=
  baseLog.trans (Real.log_le_log (by norm_num) hx)
lemma half {x:ℝ} (hx:0 < x):Real.log x ≤ x/2-0.306:=by
  have u:=Real.log_le_sub_one_of_pos (show 0 < x/2 by positivity)
  rw [Real.log_div hx.ne' (by norm_num)] at u
  linarith [Real.log_two_lt_d9]
lemma logQuad {t:ℝ} (ht:0 ≤ t):t - t^2 / 2 ≤ Real.log (1+t):=by
  let f (x:ℝ):=Real.log (1+x) - (x - x^2 / 2)
  have d {x:ℝ} (hx:0 ≤ x):HasDerivAt f ((1+x)⁻¹ - (1-x)) x:=by
    have D:=hasDerivAt_id' x
    convert ((D.const_add 1).log (by simp;positivity)).sub
      (D.sub ((D.pow 2).div_const 2)) using 1
    norm_num
  have c:ContinuousOn f (Ici 0):=fun _ hx => (d hx).continuousAt.continuousWithinAt
  have l:DifferentiableOn ℝ f (interior (Ici 0)) :=
    fun _ hx => (d (interior_subset hx)).differentiableAt.differentiableWithinAt
  have m:MonotoneOn f (Ici 0):=monotoneOn_of_deriv_nonneg (convex_Ici _) c l (by
    intro x hx
    have p:0 ≤ x:=interior_subset hx
    rw [(d p).deriv]
    field_simp
    nlinarith [sq_nonneg x])
  have g:=m (show (0:ℝ) ∈ Ici 0 by simp) (show t ∈ Ici 0 from ht) ht
  simp [f] at g
  linarith
lemma costCompare {h X:ℝ} (hp:9-0.00015 ≤ h) (b:h^2 ≤ X) :
    Real.log X / 2 - X/36 ≤ Real.log h - h^2/36:=by
  have ph:0 < h:=by linarith
  have ph2:18 ≤ h^2:=by nlinarith
  have xp:0 < X:=by linarith
  have r:=Real.log_le_sub_one_of_pos (div_pos xp (pow_pos ph 2))
  rw [Real.log_div xp.ne' (by positivity),Real.log_pow,Nat.cast_ofNat] at r
  have g:X/h^2 - 1 ≤ (X - h^2)/18:=by
    field_simp
    nlinarith [mul_nonneg (sub_nonneg.mpr b) (sub_nonneg.mpr ph2)]
  linarith
end Cost
end Tang
end
section
namespace Tang
open scoped Classical
namespace Pack
variable {n:ℕ} {p:ℂ[X]} {a:ℂ} (P:Pack n p a) {i j:Fin n}
lemma pair8 (hi:i ∈ P.S) (hj:j ∈ P.S):P.pair j i ≤ 3.063:=by
  let s:=(P.rad i + P.rad j)/2
  have ri:=P.radPos hi
  have rj:=P.radPos hj
  have sp:0 ≤ s:=by unfold s;positivity
  have sq:P.rad j * P.rad i ≤ s^2:=by unfold s;nlinarith [sq_nonneg (P.rad i-P.rad j)]
  let d:=‖P.Xn i - P.Xn j‖
  have sd:s+d ≤ 3.063:=by
    have b:=(le_abs_self _).trans (P.transfer i j)
    unfold s d
    linarith [P.gap8 hi hj,P.loss8 i,P.loss8 j]
  have up:Real.sqrt (s^2+4*d^2) ≤ s+2*d:=by
    have p:0 ≤ d:=norm_nonneg _
    exact Real.sqrt_le_iff.mpr ⟨by positivity,by nlinarith⟩
  have U:=P.distBound hi hj sq sp (le_refl d)
  linarith
lemma pairByGap (high:16 ≤ n) (hi:i ∈ P.S) (hj:j ∈ P.S) :
    P.pair j i ≤ (Real.sqrt (1.080 * P.rad j) +
       Real.sqrt (1.080 * P.rad j + 4*(P.gap i j + 0.001)^2))/2:=by
  have b:=(le_abs_self _).trans (P.transfer i j)
  have rj:=P.radPos hj
  have d:‖P.Xn i-P.Xn j‖ ≤ P.gap i j + 0.001:=by
    linarith [P.loss16 high i,P.loss16 high j]
  have E:=Real.sq_sqrt (show 0 ≤ 1.080 * P.rad j by positivity)
  have m:P.rad j * P.rad i ≤ Real.sqrt (1.080 * P.rad j)^2:=by
    rw [E,mul_comm]
    exact mul_le_mul_of_nonneg_right (P.rad16 high hi).le rj.le
  have g:=P.distBound hi hj m (Real.sqrt_nonneg _) d
  rwa [E] at g
lemma affine (high:16 ≤ n) (hi:i ∈ P.S) (hj:j ∈ P.S)
    (small:P.rad j ≤ P.rad i):P.pair j i ≤ 2.853-0.95*P.rad j:=by
  let s:=Real.sqrt (P.rad j * P.rad i)
  have ri:=P.radPos hi
  have rj:=P.radPos hj
  have sp:0 ≤ s:=Real.sqrt_nonneg _
  have se:s^2 = P.rad j * P.rad i:=Real.sq_sqrt (by positivity)
  have low:P.rad j ≤ s :=
    le_of_sq_le_sq (by nlinarith [mul_le_mul_of_nonneg_left small rj.le]) sp
  have md:2*s ≤ P.rad i + P.rad j:=by
    refine le_of_sq_le_sq ?_ (by positivity)
    nlinarith [sq_nonneg (P.rad i-P.rad j)]
  have su:s ≤ 1.080:=by linarith [P.rad16 high hi,P.rad16 high hj]
  have d:‖P.Xn i-P.Xn j‖ ≤ 2.853-1.57*s:=by
    have b:=(le_abs_self _).trans (P.transfer i j)
    linarith [P.loss16 high i,P.loss16 high j,P.gap16 high hi hj]
  have b:=P.distBound hi hj se.ge sp d
  have R:Real.sqrt (s^2+4*(2.853-1.57*s)^2) ≤ 2*2.853-2.90*s:=by
    apply Real.sqrt_le_iff.mpr
    constructor
    · linarith
    nlinarith [mul_nonneg sp (sub_nonneg.mpr su)]
  linarith
end Pack
end Tang
end
section
namespace Tang
namespace Cost
lemma logarithmCap {r:ℝ} (p:0 < r) (u:r ≤ 1.080) :
    Real.log r + 2 * Real.log (2.853-0.95*r) ≤ 1.39:=by
  let b:=2.853-0.95*r
  have bp:0 < b:=by unfold b;linarith
  have q:r*b^2 ≤ 4:=by
    unfold b
    linarith [mul_nonneg (sq_nonneg (3*0.95*r-2.853))
      (show 0 ≤ 4*2.853-3*0.95*r by linarith)]
  have g:=Real.log_le_log (mul_pos p (pow_pos bp 2)) q
  rw [Real.log_mul p.ne' (pow_pos bp 2).ne',Real.log_pow,
    show (4:ℝ) = 2^2 by norm_num,Real.log_pow,Nat.cast_ofNat] at g
  unfold b at g
  linarith [Real.log_two_lt_d9]
lemma many {r h k:ℝ} (rp:0 < r) (ru:r ≤ 1.080)
    (hp:9-0.00015 ≤ h) (hu:h ≤ 9+2.852) (kl:3 ≤ k) :
    k/2+h^2/36+0.001 ≤ Real.log h - Real.log r +
      (k-1)*(2.197-Real.log (2.853-0.95*r)):=by
  have p:=costCompare hp (pow_le_pow_left₀ (by linarith) hu 2)
  rw [Real.log_pow,Nat.cast_ofNat] at p
  have b:=half (show 0 < 2.853-0.95*r by linarith)
  have t:Real.log (2.853-0.95*r) ≤ 1.697:=by linarith
  linarith [endLog,logarithmCap rp ru,mul_nonneg (sub_nonneg.mpr kl) (sub_nonneg.mpr t)]
lemma two {T h:ℝ} (hp:9-0.00015 ≤ h) (hu:h^2 ≤ 81*(1+T^2)) :
    2.197 - 2.25 - 7/4*T^2 - 1/4*T^4 ≤ Real.log h - h^2/36:=by
  have g:=costCompare hp hu
  have l:=base (show (9:ℝ)-0.00015 ≤ 9 by norm_num)
  rw [Real.log_mul (by norm_num) (by positivity),show (81:ℝ) = 9^2 by norm_num,
    Real.log_pow,Nat.cast_ofNat] at g
  linarith [logQuad (sq_nonneg T)]
end Cost
open scoped Classical
namespace Pack
variable {n:ℕ} {p:ℂ[X]} {a:ℂ} (P:Pack n p a) {i j:Fin n}
lemma highMean (hi:16 ≤ n) (count:2 ≤ P.S.card) (hj:j ∈ P.S) :
    ∃ z ∈ region p a,‖(n:ℂ)*z‖ = n-9 ∧
      (∑ i ∈ P.S,P.charge z j i) < (P.S.card:ℝ)/2 + P.height z j^2/36 + 0.001:=by
  obtain ⟨z,hz,pos,nz,A,ap,e⟩:=P.radial hi
  refine ⟨z,hz,pos,?_⟩
  obtain ⟨lo,hu⟩:=P.remHeight hi (subset_closure hz) pos hj
  have h:(16:ℝ) ≤ n:=by exact_mod_cast hi
  have e0:=P.exterior
  have c:(P.S.card:ℝ) ≤ n:=by exact_mod_cast (by omega:P.S.card ≤ n)
  have b:=Cert.radialCost n (P.height z j) P.S.card h lo hu (by exact_mod_cast count) c
  refine LT.lt.trans_le (P.tight nz hz hj ?_ (P.upperScore hi hj hz pos nz ap e)) b
  apply le_trans (sub_le_self _ (Nat.cast_nonneg _))
  have t:=(Cert.radialCoeff _ _ h lo hu).1
  exact le_add_of_nonneg_right (by positivity)
end Pack
end Tang
end
section
namespace Tang
open scoped Classical
namespace Pack
variable {n:ℕ} {p:ℂ[X]} {a:ℂ} (P:Pack n p a) {i j:Fin n}
lemma minRoot:∃ j ∈ P.S,∀ i ∈ P.S,P.rad j ≤ P.rad i:=by
  obtain ⟨i,hi,_⟩:=P.distinguished
  exact P.S.exists_min_image P.rad ⟨i,hi⟩
lemma noMany (high:16 ≤ n) (many:3 ≤ P.S.card):False:=by
  obtain ⟨j,hj,minimal⟩:=P.minRoot
  obtain ⟨z,hz,pos,cheap⟩:=P.highMean high (by omega) hj
  obtain ⟨lo,up⟩:=P.remHeight high (subset_closure hz) pos hj
  have key:=Cost.many (P.radPos hj) (P.rad16 high hj).le lo up
    (show (3:ℝ) ≤ P.S.card by exact_mod_cast many)
  have other (i:Fin n) (hi:i ∈ P.S.erase j) :
      2.197 - Real.log (2.853 - 0.95*P.rad j) ≤ P.charge z j i:=by
    have im:=Finset.mem_of_mem_erase hi
    have q:=(P.remHeight high (subset_closure hz) pos im).1
    exact sub_le_sub (Cost.base q) (Real.log_le_log (P.pairPos hj i)
      (P.affine high im hj (minimal i im)))
  have sum:=Finset.sum_le_sum other
  rw [Finset.sum_const,nsmul_eq_mul,Finset.cast_card_erase_of_mem hj] at sum
  have one:P.charge z j j = Real.log (P.height z j) - Real.log (P.rad j):=by
    rw [charge,P.pairSelf hj]
  rw [← Finset.sum_erase_add _ _ hj,one] at cheap
  linarith
lemma edge {s:Finset (Fin n)} (j:Fin n) (hj:j ∈ s) (eq:s.card = 2) :
    ∃ i ∈ s,i ≠ j ∧ s = {i,j}:=by
  have l:(s.erase j).card = 1:=by rw [Finset.card_erase_of_mem hj,eq]
  obtain ⟨i,hi⟩:=Finset.card_eq_one.mp l
  have v:i ∈ s.erase j:=by simp [hi]
  obtain ⟨ij,im⟩:=Finset.mem_erase.mp v
  exact ⟨i,im,ij,by rw [← Finset.insert_erase hj,hi,Finset.pair_comm]⟩
end Pack
end Tang
end
section
namespace Tang
open scoped Classical
namespace Pack
variable {n:ℕ} {p:ℂ[X]} {a:ℂ} (P:Pack n p a) {i j:Fin n}
lemma noTwo (high:16 ≤ n) (eq:P.S.card = 2):False:=by
  obtain ⟨j,hj,minimal⟩:=P.minRoot
  obtain ⟨i,hi,ij,pair⟩:=edge j hj eq
  obtain ⟨z,hz,pos,cheap⟩:=P.highMean high eq.ge hj
  rw [eq,pair,Finset.sum_pair ij,charge,charge,P.pairSelf hj,Nat.cast_ofNat] at cheap
  have g:=minimal i hi
  have lo:=Cost.base (P.remHeight high (subset_closure hz) pos hi).1
  have rp:=P.radPos hj
  have rr:=P.pairPos hj i
  let r:=P.rad j
  let d:=P.gap i j
  let b:=2.852 - d - 7*r/6
  let T:=(d + Real.sqrt (b*(18+b)))/9
  let R:=(Real.sqrt (1.080*r) + Real.sqrt (1.080*r+4*(d+0.001)^2))/2
  have near:=P.nearPair high (subset_closure hz) pos hi hj g
  have k:=Cost.two (T:=T) (P.remHeight high (subset_closure hz) pos hj).1 near
  have du:d + 1.57*r ≤ 2.852:=by unfold d r; linarith [P.gap16 high hi hj]
  have key:0 < 1.447 - 7/4*T^2 - 1/4*T^4 - r*R/2 :=
    Cert.pairNine r d rp.le (P.rad16 high hj).le (norm_nonneg _) du
  have top:P.pair j i ≤ R:=P.pairByGap high hi hj
  have q:Real.log (P.rad j) + Real.log (P.pair j i) ≤ r*R/2 - 0.306:=by
    have low:=Cost.half (mul_pos rp rr)
    rw [Real.log_mul rp.ne' rr.ne'] at low
    unfold r
    linarith [mul_le_mul_of_nonneg_left top rp.le]
  linarith
lemma highUnique (high:16 ≤ n):P.S.card ≤ 1:=by
  by_contra! gt
  exact (Nat.eq_or_lt_of_le (show 2 ≤ P.S.card by omega)).elim
    (fun e => P.noTwo high e.symm) (fun h => P.noMany high h)
end Pack
end Tang
end
section
namespace Tang
open scoped Classical
namespace Pack
variable {n:ℕ} {p:ℂ[X]} {a:ℂ} (P:Pack n p a) {i j:Fin n}
lemma simpleUnique (k:P.S.card ≤ 1) :
    p.derivative.eval a ≠ 0 ∧ ∀ w ∈ region p a,p.eval w = 0 → w = a:=by
  obtain ⟨j,hj,e⟩:=P.distinguished
  have u (i:Fin n) (hi:i ∈ P.S):i = j:=Finset.card_le_one.mp k i hi j hj
  have q:∃ f:ℂ[X],p = (X-C a)*f ∧ f.eval a ≠ 0:=by
    refine ⟨∏ i ∈ Finset.univ.erase j,(X-C (P.x i)),?_,?_⟩
    · refine P.prod.trans ?_
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j),e]
    rw [eval_prod]
    apply Finset.prod_ne_zero_iff.mpr
    intro i hi
    rw [eval_sub,eval_X,eval_C]
    intro g
    have h:P.x i = a:=(sub_eq_zero.mp g).symm
    exact (Finset.mem_erase.mp hi).1
      (u i (P.mem.mpr (by rw [h];exact mem_connectedComponentIn P.toShort.small)))
  constructor
  · obtain ⟨f,eq,ne⟩:=q
    have h:p.derivative.eval a = f.eval a:=by
      rw [eq,derivative_mul]
      simp
    exact h.symm ▸ ne
  intro w hw hz
  obtain ⟨i,rfl⟩:=P.locate hz
  exact (congrArg P.x (u _ (P.mem.mpr hw))).trans e
end Pack
lemma highRoots (n:ℕ) (hn:16 ≤ n) (p:ℂ[X]) (had:IsAdmissible p)
    (deg:p.natDegree = n) (a:ℂ) (root:p.eval a = 0)
    (zero:(0:ℂ) ∈ closure (region p a))
    (cost:Erdos1041.length (frontier (region p a)) < maxBoundaryLength (X ^ n - 1)) :
    p.derivative.eval a ≠ 0 ∧ ∀ w ∈ region p a,p.eval w = 0 → w = a:=by
  have s:Short n p a:=⟨by omega,had,deg,root,zero,cost⟩
  obtain ⟨P⟩:=s.pack
  exact P.simpleUnique (P.highUnique hn)
end Tang
end
section
namespace Tang
namespace Axis
noncomputable def abscissa (n d:ℝ):=Real.sqrt (n^2 - d^2/4)
lemma qBound {n d:ℝ} (np:8 ≤ n) (dp:0 ≤ d) (du:d ≤ 2.962) :
    n - 0.15 ≤ abscissa n d:=Real.le_sqrt_of_sq_le (by nlinarith)
lemma eqNorm {w:ℂ} {n:ℝ} (s:‖w‖ = n):w.re^2 + w.im^2 = n^2:=by
  rw [← s,Complex.sq_norm,Complex.normSq_apply]
  ring
structure Centered (n d:ℝ) (x y:ℂ):Prop where
  a:x.re = abscissa n d
  b:y.re = abscissa n d
  im:x.im + y.im = 0
  mag:|x.im| = d/2
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/402bb1a3c5c9f6fc61e988e5aa4cf72cecb5eff4/reductions/Erdos114.erdos_114.R1.H2.R1.H4.R2.H2.R1.H1.R1.lean#L115-L204 (via LTS Wiki)
lemma center {n d:ℝ} {x y:ℂ} (np:8 ≤ n) (hx:‖x‖ = n) (hy:‖y‖ = n)
    (e:‖x-y‖ = d) (du:d ≤ 2.962) :
    ∃ t:ℂ,‖t‖ = 1 ∧ Centered n d (t*x) (t*y):=by
  have dp:0 ≤ d:=(norm_nonneg _).trans_eq e
  have b:0 < ‖x+y‖:=by
    apply norm_pos_iff.mpr
    intro he
    have yx:y = -x:=by linear_combination he
    rw [yx,sub_neg_eq_add,← two_mul,norm_mul,hx] at e
    norm_num at e
    linarith
  let t:=Hull.un (x+y).arg
  have tu:‖t‖ = 1:=Hull.nc _
  have H:t*x+t*y = (‖x+y‖:ℂ):=by rw [← mul_add]; exact Hull.normalize _
  have s:(t*x).re + (t*y).re = ‖x+y‖:=by simpa using congrArg Complex.re H
  have p:(t*x).im + (t*y).im = 0:=by simpa using congrArg Complex.im H
  have f:=eqNorm (show ‖t*x‖ = n by rw [norm_mul,tu,hx,one_mul])
  have g:=eqNorm (show ‖t*y‖ = n by rw [norm_mul,tu,hy,one_mul])
  have re:(t*x).re = (t*y).re:=by
    have j:(t*y).im = -(t*x).im:=by linarith
    rw [j,neg_sq] at g
    have k:(t*x).re^2 = (t*y).re^2:=by linarith
    exact (sq_eq_sq_iff_eq_or_eq_neg.mp k).resolve_right (by linarith)
  have u:=eqNorm (show ‖t*x-t*y‖ = d by rw [← mul_sub,norm_mul,tu,e,one_mul])
  rw [Complex.sub_re,Complex.sub_im,re,sub_self,show (t*y).im = -(t*x).im by linarith] at u
  have m:|(t*x).im| = d/2:=by
    rw [← sq_eq_sq₀ (abs_nonneg _) (by positivity:0 ≤ d/2),sq_abs]
    linarith
  have xq:(t*x).re = abscissa n d:=by
    unfold abscissa
    rw [← Real.sqrt_sq (by linarith:0 ≤ (t*x).re)]
    congr 1
    linarith
  exact ⟨t,tu,xq,re.symm.trans xq,p,m⟩
end Axis
end Tang
end
section
namespace Tang
namespace Axis
variable {n d:ℝ} {x y w:ℂ}
lemma Centered.swap (c:Centered n d x y):Centered n d y x :=
  ⟨c.b,c.a,by linarith [c.im],by rw [show y.im = -x.im by linarith [c.im],abs_neg,c.mag]⟩
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/402bb1a3c5c9f6fc61e988e5aa4cf72cecb5eff4/reductions/Erdos114.erdos_114.R1.H2.R1.H4.R2.H2.R1.H1.R1.lean#L115-L204 (via LTS Wiki)
lemma Centered.leftBound (c:Centered n d x y) (np:8 ≤ n) (du:d ≤ 2.962)
    (wx:‖w-x‖ ≤ d) (wy:‖w-y‖ ≤ d) (nw:‖w‖ = n):abscissa n d ≤ w.re:=by
  have dp:=(norm_nonneg _).trans wx
  have a:=qBound np dp du
  have b:=(Complex.re_le_norm _).trans ((norm_sub_rev x w).trans_le wx)
  rw [Complex.sub_re,c.a] at b
  have r:0 ≤ w.re:=by linarith
  have A:=(Complex.abs_im_le_norm _).trans wx
  have B:=(Complex.abs_im_le_norm _).trans wy
  rw [Complex.sub_im,abs_le] at A B
  have v:|w.im| ≤ d/2:=by
    have E:=c.im
    have M:=c.mag
    rw [abs_le]
    rcases le_total 0 x.im with s|s
    · rw [abs_of_nonneg s] at M
      constructor <;> linarith
    rw [abs_of_nonpos s] at M
    constructor <;> linarith
  have k:=pow_le_pow_left₀ (abs_nonneg _) v 2
  rw [sq_abs] at k
  exact Real.sqrt_le_iff.mpr ⟨r,by linarith [eqNorm nw]⟩
end Axis
open scoped Classical
namespace Pack
variable {n:ℕ} {p:ℂ[X]} {a:ℂ} (P:Pack n p a) {i j:Fin n}
lemma maxGap (many:2 ≤ P.S.card) :
    ∃ i ∈ P.S,∃ j ∈ P.S,i ≠ j ∧
      ∀ l ∈ P.S,∀ m ∈ P.S,P.gap l m ≤ P.gap i j:=by
  let s:=(P.S ×ˢ P.S).filter (fun b => b.1 ≠ b.2)
  obtain ⟨a,u,b,v,ne⟩:=Finset.one_lt_card.mp many
  have pos:s.Nonempty:=⟨(a,b),Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨u,v⟩,ne⟩⟩
  obtain ⟨⟨i,j⟩,h,max⟩:=s.exists_max_image (fun t => P.gap t.1 t.2) pos
  obtain ⟨m,w⟩:=Finset.mem_filter.mp h
  obtain ⟨hi,hj⟩:=Finset.mem_product.mp m
  refine ⟨i,hi,j,hj,w,?_⟩
  intro l hl m hm
  rcases eq_or_ne l m with e|e
  · simp [gap,e]
  exact max (l,m) (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hl,hm⟩,e⟩)
lemma axis (many:2 ≤ P.S.card) :
    ∃ i ∈ P.S,∃ j ∈ P.S,i ≠ j ∧ ∃ t:ℂ,‖t‖ = 1 ∧
      Axis.Centered n (P.gap i j) (t*P.tip i) (t*P.tip j) ∧
      ∀ l ∈ P.S,Axis.abscissa n (P.gap i j) - 0.016 ≤ (t * P.Xn l).re:=by
  obtain ⟨i,hi,j,hj,ij,max⟩:=P.maxGap many
  have g:=P.normalized8 hi hj
  obtain ⟨t,tu,c⟩:=Axis.center (d:=P.gap i j) P.geo (P.tNorm i) (P.tNorm j) rfl g
  refine ⟨i,hi,j,hj,ij,t,tu,c,?_⟩
  intro l hl
  have d (k:Fin n) (hk:k ∈ P.S):‖t*P.tip l - t*P.tip k‖ ≤ P.gap i j:=by
    rw [← mul_sub,norm_mul,tu,one_mul]
    exact max l hl k hk
  have le:=c.leftBound P.geo g (d i hi) (d j hj) (by rw [norm_mul,tu,P.tNorm,one_mul])
  have loss:=Complex.re_le_norm (t*P.tip l - t*P.Xn l)
  rw [Complex.sub_re,← mul_sub,norm_mul,tu,one_mul] at loss
  linarith [P.loss8 l]
end Pack
end Tang
end
section
namespace Tang
namespace Axis
noncomputable def project (n:ℕ) (t z:ℂ):=(t*(n*z)).re
lemma shift {n:ℕ} {t z:ℂ} (tn:t ≠ 0) (s v:ℝ) :
    project n t (z+s*inward t⁻¹ v) = project n t z - n*s:=by
  have E:t*(n*(z+s*inward t⁻¹ v)) = t*(n*z) + ((n*s:ℝ):ℂ)*(-1+v*Complex.I):=by
    unfold inward
    push_cast
    field_simp
  rw [project,E,project]
  simp [Complex.mul_re,Complex.mul_im,sub_eq_add_neg]
end Axis
open scoped Classical
namespace Pack
variable {n:ℕ} {p:ℂ[X]} {a:ℂ} (P:Pack n p a) {i j:Fin n}
open Axis
lemma vertical {t:ℂ} (tu:‖t‖ = 1) (bound:∀ i ∈ P.S,(n:ℝ)-6 < (t * P.Xn i).re) :
    ∃ z ∈ region p a,project n t z = n-6 ∧ p.eval z ≠ 0 ∧
      ∃ A:ℝ,A ≤ 0 ∧ score p z = t*A:=by
  let K:={w:ℂ | project n t w ≤ n-6}
  have ct:Continuous (project n t):=by unfold project;fun_prop
  have ck:IsClosed K:=isClosed_le ct continuous_const
  have zK:K ∈ 𝓝 (0:ℂ):=by
    have c:project n t 0 < n-6:=by
      rw [project,mul_zero,mul_zero,Complex.zero_re]
      linarith [P.geo]
    exact (ct.continuousAt.eventually (ge_mem_nhds c))
  have miss (z:ℂ) (hz:z ∈ region p a) (g:z ∈ K):p.eval z ≠ 0:=by
    intro f
    obtain ⟨i,rfl⟩:=P.locate f
    exact not_le.mpr (bound i (P.mem.mpr hz)) g
  obtain ⟨z,hz,m,k,nz,minim⟩:=constrained P.toShort.degPos P.toShort.small P.central ck zK miss
  have e:project n t z = n-6:=by
    refine le_antisymm m (le_of_not_gt fun e => k (mem_interior_iff_mem_nhds.mpr ?_))
    exact ct.continuousAt.eventually (ge_mem_nhds e)
  have tn:=norm_ne_zero_iff.mp (show ‖t‖ ≠ 0 by rw [tu];exact one_ne_zero)
  have enter (v:ℝ):∀ᶠ (s:ℝ) in 𝓝[>] (0:ℝ),z+s*inward t⁻¹ v ∈ K:=by
    filter_upwards [self_mem_nhdsWithin] with s hs
    change project n t (z+s*inward t⁻¹ v) ≤ _
    rw [shift tn,e]
    exact sub_le_self _ (mul_nonneg P.np.le (le_of_lt hs))
  obtain ⟨A,ap,d⟩:=normalScore hz nz minim enter
  exact ⟨z,hz,e,nz,A,ap,by rw [← d,mul_inv_cancel_left₀ tn]⟩
structure Vertical (P:Pack n p a) (i j:Fin n) (z t:ℂ):Prop where
  first:i ∈ P.S
  second:j ∈ P.S
  diff:i ≠ j
  dir:‖t‖ = 1
  sym:Centered n (P.gap i j) (t*P.tip i) (t*P.tip j)
  farSide:(t*(n*z)).im * (t*P.tip i).im ≤ 0
  cut:∀ l ∈ P.S,abscissa n (P.gap i j)-0.016 ≤ (t*P.Xn l).re
  inside:z ∈ region p a
  px:project n t z = n-6
  nonzero:p.eval z ≠ 0
  inward:∃ A:ℝ,A ≤ 0 ∧ score p z = t*A
lemma pick (many:2 ≤ P.S.card):∃ i j z t,Vertical P i j z t:=by
  obtain ⟨i,hi,j,hj,ij,t,tu,c,h⟩:=P.axis many
  have q:=qBound P.geo (show 0 ≤ P.gap i j from norm_nonneg _) (P.normalized8 hi hj)
  obtain ⟨z,hz,e,nz,b⟩:=P.vertical tu (fun l hl => by linarith [h l hl])
  rcases le_total ((t*(n*z)).im * (t*P.tip i).im) 0 with s|s
  · exact ⟨i,j,z,t,hi,hj,ij,tu,c,s,h,hz,e,nz,b⟩
  refine ⟨j,i,z,t,hj,hi,ij.symm,tu,?_,?_,?_,hz,e,nz,b⟩
  · rw [P.gapSym j i]
    exact c.swap
  · rw [show (t*P.tip j).im = -(t*P.tip i).im by linarith [c.im],mul_neg]
    exact neg_nonpos.mpr s
  rw [P.gapSym j i]
  exact h
end Pack
end Tang
end
section
namespace Tang
namespace Axis
noncomputable def near (n d Y:ℝ) :=
  Real.sqrt ((abscissa n d - (n-6))^2 + (Y-d/2)^2)
noncomputable def far (n d Y:ℝ) :=
  Real.sqrt ((abscissa n d - (n-6))^2 + (Y+d/2)^2)
noncomputable def clearance (n Y:ℝ) :=
  (n-0.016)^2 - (n-6)^2 - Y^2
noncomputable def allowance (n d Y:ℝ) :=
  n + n * (near n d Y + 0.016)^2 / clearance n Y -
    (max (d-0.032) 0)^2 / (far n d Y+0.016)^2
noncomputable def budget (d:ℝ):=(4/3.14)*(3.031-d)
noncomputable def cap (d:ℝ):=min 1.123 (budget d)
noncomputable def slope (d:ℝ):=min 1.123 (budget d / 2)
noncomputable def pairBound (d:ℝ) :=
  (slope d + Real.sqrt (slope d^2+4*(d+0.032)^2))/2
noncomputable def ordinate (n:ℕ) (t z:ℂ):=|(t*(n*z)).im|
lemma distance (A B t:ℂ) (tu:‖t‖ = 1) :
    ‖A-B‖^2 = ((t*A).re-(t*B).re)^2 + ((t*A).im-(t*B).im)^2:=by
  have h:=eqNorm (show ‖t*A-t*B‖ = ‖A-B‖ by rw [← mul_sub,norm_mul,tu,one_mul])
  rwa [Complex.sub_re,Complex.sub_im,eq_comm] at h
end Axis
open scoped Classical
namespace Pack.Vertical
open Axis
variable {n:ℕ} {p:ℂ[X]} {a:ℂ} {P:Pack n p a} {i j:Fin n} {z t:ℂ}
lemma yPos (n:ℕ) (t z:ℂ):0 ≤ ordinate n t z:=abs_nonneg _
lemma left (v:Vertical P i j z t):(t*(n*z)).re = n-6:=v.px
lemma posH (v:Vertical P i j z t) {l:Fin n} (hl:l ∈ P.S):5.83 ≤ P.height z l:=by
  have h:=v.cut l hl
  have q:=qBound P.geo (show 0 ≤ P.gap i j from norm_nonneg _) (P.normalized8 v.first v.second)
  have b:=Complex.re_le_norm (t*P.Xn l - t*(n*z))
  rw [Complex.sub_re,v.left,← mul_sub,norm_mul,v.dir,one_mul] at b
  rw [P.hX]
  linarith
lemma verticalSq (v:Vertical P i j z t) :
    ‖(n:ℂ)*z‖^2 = ((n:ℝ)-6)^2 + ordinate n t z ^2:=by
  have d:=eqNorm (show ‖t*(n*z)‖ = ‖(n:ℂ)*z‖ by rw [norm_mul,v.dir,one_mul])
  rw [v.left] at d
  rw [ordinate,sq_abs]
  exact d.symm
lemma signed {u v:ℝ} (h:u*v ≤ 0) :
    (v-u)^2 = (|u|+|v|)^2 ∧ (-v-u)^2 = (|u|-|v|)^2:=by
  have e:|u| * |v| = -(u*v):=by rw [← abs_mul,abs_of_nonpos h]
  constructor <;> linarith [sq_abs u,sq_abs v]
lemma farEq (v:Vertical P i j z t) :
    ‖P.tip i-n*z‖ = far n (P.gap i j) (ordinate n t z):=by
  unfold far ordinate
  rw [← Real.sqrt_sq (norm_nonneg _),distance _ _ t v.dir,v.left,v.sym.a,
    (signed v.farSide).1,v.sym.mag]
lemma nearEq (v:Vertical P i j z t) :
    ‖P.tip j-n*z‖ = near n (P.gap i j) (ordinate n t z):=by
  unfold near ordinate
  rw [← Real.sqrt_sq (norm_nonneg _),distance _ _ t v.dir,v.left,v.sym.b,
    show (t*P.tip j).im = -(t*P.tip i).im by linarith [v.sym.im],(signed v.farSide).2,v.sym.mag]
lemma offset (P:Pack n p a) (z:ℂ) (l:Fin n) :
    |P.height z l - ‖P.tip l-n*z‖| ≤ 0.016:=by
  rw [P.hX]
  refine (abs_norm_sub_norm_le _ _).trans ?_
  rw [sub_sub_sub_cancel_right,norm_sub_rev]
  exact (P.loss8 _).le
lemma farDist (v:Vertical P i j z t) :
    |P.height z i - far n (P.gap i j) (ordinate n t z)| ≤ 0.016 :=
  v.farEq ▸ offset P z i
lemma nearDist (v:Vertical P i j z t) :
    |P.height z j - near n (P.gap i j) (ordinate n t z)| ≤ 0.016 :=
  v.nearEq ▸ offset P z j
end Pack.Vertical
end Tang
end
section
namespace Tang
open scoped Classical
namespace Pack.Vertical
open Axis
variable {n:ℕ} {p:ℂ[X]} {a:ℂ} {P:Pack n p a} {i j:Fin n} {z t:ℂ}
open scoped ComplexConjugate
lemma length (v:Vertical P i j z t) :
    ‖(n:ℂ)*z‖ + ‖P.tip i-n*z‖ ≤ n+2.962:=by
  have b:=Hull.triangle P.plain (P.actual v.first)
    (P.witness (subset_closure v.inside) le_rfl) le_rfl le_rfl
  have h:=P.loss8 i
  rw [P.loss] at h
  rw [P.xNorm] at b
  linarith [norm_sub_le_norm_sub_add_norm_sub (P.tip i) (P.Xn i) (n*z),P.loss8 i]
lemma boundY (v:Vertical P i j z t) (hi:n ≤ 15):ordinate n t z < 6:=by
  let A:=t * P.tip i
  let B:=t * (n*z)
  have k:‖conj B + (A-B)‖ ≤ n+2.962:=by
    refine (norm_add_le _ _).trans ?_
    unfold B A
    rw [RCLike.norm_conj,← mul_sub,norm_mul t,norm_mul t,v.dir,one_mul,one_mul]
    exact v.length
  have e:‖conj B+(A-B)‖^2 = A.re^2 + (A.im-2*B.im)^2:=by
    rw [Complex.sq_norm,Complex.normSq_apply,Complex.add_re,Complex.add_im,Complex.conj_re,
      Complex.conj_im,Complex.sub_re,Complex.sub_im]
    ring
  have d:(n:ℝ)-0.15 ≤ A.re:=by
    unfold A
    rw [v.sym.a]
    exact qBound P.geo (norm_nonneg _) (P.normalized8 v.first v.second)
  have f:B.im*A.im ≤ 0:=v.farSide
  have h:=pow_le_pow_left₀ (norm_nonneg _) k 2
  rw [e] at h
  have U:(n:ℝ) ≤ 15:=by exact_mod_cast hi
  by_contra! large
  have w:6 ≤ |B.im|:=large
  have g:=pow_le_pow_left₀ (by norm_num:(0:ℝ) ≤ 6) w 2
  rw [sq_abs] at g
  nlinarith [pow_le_pow_left₀ (by linarith [P.geo]:(0:ℝ) ≤ n-0.15) d 2,sq_nonneg A.im]
lemma box (v:Vertical P i j z t) (hi:n ≤ 15) :
    let N:=(n:ℝ)
    let d:=P.gap i j
    let Y:=ordinate n t z
    let I:=far n d Y
    let J:=near n d Y
    let T:=clearance n Y
    let M:=allowance n d Y
    0 < T ∧ (N-6)*(J+0.016)^2 < (abscissa N d-0.016-(N-6))*T ∧
      (cap d * pairBound d)^2 * M^(n-2) <
        ((J-0.016)*(I-0.016))^2 * (N-2)^(n-2):=by
  have d:0 ≤ P.gap i j:=norm_nonneg _
  apply Cert.vertical n _ _ P.high hi d (P.normalized8 v.first v.second)
    (yPos _ _ _) (v.boundY hi)
  have m:=v.length
  rw [v.farEq] at m
  rw [← v.verticalSq,Real.sqrt_sq (norm_nonneg _)]
  exact m
end Pack.Vertical
end Tang
end
section
namespace Tang
open scoped Classical
namespace Pack.Vertical
open Axis
variable {n:ℕ} {p:ℂ[X]} {a:ℂ} {P:Pack n p a} {i j:Fin n} {z t:ℂ}
lemma sign (v:Vertical P i j z t) (hi:n ≤ 15) :
    clearance n (ordinate n t z) * ((P.x j-z)*score p z).re ≤
      P.height z j^2 * (z*score p z).re:=by
  let T:=clearance n (ordinate n t z)
  let J:=near n (P.gap i j) (ordinate n t z)
  obtain ⟨a,b,_⟩:=v.box hi
  have m:0 < T:=a
  have degree:0 < (n:ℝ)-6:=by linarith [P.geo]
  have d:P.height z j ≤ J+0.016:=by
    unfold J
    linarith [(abs_le.mp v.nearDist).2]
  have k:P.height z j^2 * (n-6) ≤ T * ((t*P.Xn j).re - ((n:ℝ)-6)):=by
    have l:=mul_le_mul_of_nonneg_right (v.cut j v.second) m.le
    have u:=mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (P.hPos v.nonzero j).le d 2) degree.le
    unfold J T at *
    linarith
  obtain ⟨A,ap,e⟩:=v.inward
  have scale (x:ℂ):(n:ℝ)*(x*score p z).re = A * (t*(n*x)).re:=by
    rw [← Complex.re_ofReal_mul,← Complex.re_ofReal_mul,e,Complex.ofReal_natCast]
    congr 1
    ring
  have G:=scale (P.x j-z)
  rw [mul_sub (n:ℂ),mul_sub,Complex.sub_re,v.left] at G
  have Z:=scale z
  rw [v.left] at Z
  apply le_of_mul_le_mul_left _ P.np
  unfold Xn at k
  unfold T at k
  linarith [mul_le_mul_of_nonpos_right k ap,
    congrArg (fun x => clearance n (ordinate n t z) * x) G,
    congrArg (fun x => P.height z j^2 * x) Z]
lemma major (v:Vertical P i j z t) (hi:n ≤ 15) :
    (∑ l,P.ratio z j l ^ 2) ≤ n + n * (near n (P.gap i j) (ordinate n t z)+0.016)^2 /
      clearance n (ordinate n t z):=by
  have tpos:=(v.box hi).1
  have d (l:Fin n):clearance n (ordinate n t z) ≤ ‖P.Xn l‖^2 - ‖(n:ℂ)*z‖^2:=by
    have lo:=P.loss8 l
    rw [P.loss] at lo
    have cmp:(n:ℝ)-0.016 ≤ ‖P.Xn l‖:=by rw [P.xNorm];linarith
    unfold clearance
    rw [v.verticalSq]
    linarith [pow_le_pow_left₀ (by linarith [P.geo]:0 ≤ (n:ℝ)-0.016) cmp 2]
  refine (P.ratioMajor v.nonzero d tpos (v.sign hi)).trans ?_
  have l:P.height z j ≤ near n (P.gap i j) (ordinate n t z)+0.016:=by
    linarith [(abs_le.mp v.nearDist).2]
  exact add_le_add le_rfl (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (P.hPos v.nonzero j).le l 2) P.np.le) tpos.le)
end Pack.Vertical
end Tang
end
section
namespace Tang
open scoped Classical
namespace Pack.Vertical
open Axis
variable {n:ℕ} {p:ℂ[X]} {a:ℂ} {P:Pack n p a} {i j:Fin n} {z t:ℂ}
lemma cost (v:Vertical P i j z t) (hi:n ≤ 15) :
    (∑ l ∈ P.E,P.ratio z j l^2) ≤ allowance n (P.gap i j) (ordinate n t z):=by
  let d:=P.gap i j
  let I:=far n d (ordinate n t z)
  have low:max (d-0.032) 0 ≤ ‖P.Xn j-P.Xn i‖:=by
    rw [norm_sub_rev]
    apply max_le _ (norm_nonneg _)
    have g:=(abs_le.mp (P.transfer i j)).1
    unfold d
    linarith [P.loss8 i,P.loss8 j]
  have u:P.height z i ≤ I+0.016:=by
    unfold I d
    linarith [(abs_le.mp v.farDist).2]
  have r:max (d-0.032) 0 / (I+0.016) ≤ P.ratio z j i:=by
    rw [P.scaleRatio]
    exact div_le_div₀ (norm_nonneg _) low (P.hPos v.nonzero i) u
  have m:=pow_le_pow_left₀ (div_nonneg (le_max_right _ _) ((P.hPos v.nonzero i).le.trans u)) r 2
  rw [div_pow] at m
  unfold allowance
  rw [le_sub_iff_add_le]
  exact (add_le_add le_rfl m).trans ((P.secant v.first).trans (v.major hi))
lemma spare (v:Vertical P i j z t) (hi:n ≤ 15) :
    (n:ℝ)-2 ≤ allowance n (P.gap i j) (ordinate n t z):=by
  have lo:0 ≤ P.gap i j:=norm_nonneg _
  have up:max (P.gap i j-0.032) 0 ≤ 3:=max_le (by linarith [P.normalized8 v.first v.second])
    (by norm_num)
  have farLo:5 ≤ far n (P.gap i j) (ordinate n t z)+0.016:=by
    linarith [(abs_le.mp v.farDist).2,v.posH v.first]
  have sub:=div_le_one_of_le₀ (pow_le_pow_left₀ (le_max_right _ _) (up.trans
    (le_trans (by norm_num:(3:ℝ) ≤ 5) farLo)) 2) (sq_nonneg _)
  have dp:=(v.box hi).1
  unfold allowance
  linarith [div_nonneg (mul_nonneg P.np.le
    (sq_nonneg (near n (P.gap i j) (ordinate n t z)+0.016))) dp.le]
end Pack.Vertical
end Tang
end
section
namespace Tang
lemma powerLog {m:ℕ} {x y u v M:ℝ}
    (mp:0 < m) (xp:0 < x) (yp:0 < y)
    (up:0 < u) (vp:0 < v) (h:0 < M)
    (b:(u*v)^2 * M^m < (x*y)^2 * (m:ℝ)^m) :
    (m:ℝ)/2 * Real.log (M/m) <
      Real.log x - Real.log u + (Real.log y - Real.log v):=by
  have mk:0 < (m:ℝ):=by exact_mod_cast mp
  have l:=Real.log_lt_log (by positivity) b
  rw [Real.log_mul (by positivity) (by positivity),
    Real.log_mul (pow_pos (mul_pos xp yp) 2).ne' (by positivity),
    Real.log_pow,Real.log_pow,Real.log_pow,Real.log_pow,
    Real.log_mul up.ne' vp.ne',Real.log_mul xp.ne' yp.ne',Nat.cast_ofNat] at l
  rw [Real.log_div h.ne' mk.ne']
  linarith
open scoped Classical
namespace Pack.Vertical
open Axis
variable {n:ℕ} {p:ℂ[X]} {a:ℂ} {P:Pack n p a} {i j:Fin n} {z t:ℂ}
lemma extreme (v:Vertical P i j z t) :
    P.rad j ≤ cap (P.gap i j) ∧ P.pair j i ≤ pairBound (P.gap i j):=by
  have d:=P.gap8 v.first v.second
  have rj:=P.radPos v.second
  have ri:=P.radPos v.first
  have b:P.rad i+P.rad j ≤ Axis.budget (P.gap i j):=by
    unfold Axis.budget
    linarith
  have ui:=P.rad8 v.first
  have uj:=P.rad8 v.second
  have h:(P.rad i + P.rad j)/2 ≤ Axis.slope (P.gap i j):=by
    unfold Axis.slope
    exact le_min (by linarith) (by linarith)
  have sp:0 ≤ Axis.slope (P.gap i j):=(by positivity:0 ≤ (P.rad i+P.rad j)/2).trans h
  have m:P.rad j*P.rad i ≤ Axis.slope (P.gap i j)^2:=by
    apply le_trans _ (pow_le_pow_left₀ (by positivity) h 2)
    nlinarith [sq_nonneg (P.rad i-P.rad j)]
  have z:‖P.Xn i - P.Xn j‖ ≤ P.gap i j + 0.032 :=
    by linarith [(abs_le.mp (P.transfer i j)).2,P.loss8 i,P.loss8 j]
  exact ⟨le_min uj.le (by linarith),P.distBound v.first v.second m sp z⟩
lemma costly (v:Vertical P i j z t) (hi:n ≤ 15) :
    let M:=allowance n (P.gap i j) (ordinate n t z)
    ((n:ℝ)-2)/2 * Real.log (M/(n-2)) < P.charge z j j + P.charge z j i:=by
  let d:=P.gap i j
  let Y:=ordinate n t z
  let x:=near n d Y-0.016
  let y:=far n d Y-0.016
  have m:0 < n-2:=by have:=P.high;omega
  have xm:0 < x ∧ x ≤ P.height z j:=by
    unfold x d Y
    obtain ⟨l,h⟩:=abs_le.mp v.nearDist
    constructor <;> linarith [v.posH v.second]
  have ym:0 < y ∧ y ≤ P.height z i:=by
    unfold y d Y
    obtain ⟨l,h⟩:=abs_le.mp v.farDist
    constructor <;> linarith [v.posH v.first]
  have mp:0 < allowance n d Y:=(show (0:ℝ) < n-2 by linarith [P.geo]).trans_le (v.spare hi)
  obtain ⟨r,u⟩:=v.extreme
  have k:(cap d * pairBound d)^2 * allowance n d Y ^ (n-2) <
      (x*y)^2 * ((n-2:ℕ):ℝ)^(n-2):=by
    rw [Nat.cast_sub (by have:=P.high;omega),Nat.cast_ofNat]
    exact (v.box hi).2.2
  have h:=powerLog m xm.1 ym.1 ((P.radPos v.second).trans_le r)
    ((P.pairPos v.second i).trans_le u) mp k
  rw [Nat.cast_sub (by have:=P.high;omega),Nat.cast_ofNat] at h
  intro M
  apply lt_of_lt_of_le h
  rw [charge,charge,P.pairSelf v.second]
  exact add_le_add
    (sub_le_sub (Real.log_le_log xm.1 xm.2) (Real.log_le_log (P.radPos v.second) r))
    (sub_le_sub (Real.log_le_log ym.1 ym.2) (Real.log_le_log (P.pairPos v.second _) u))
end Pack.Vertical
end Tang
end
section
namespace Tang
open scoped Classical
namespace Pack.Vertical
open Axis
variable {n:ℕ} {p:ℂ[X]} {a:ℂ} {P:Pack n p a} {i j:Fin n} {z t:ℂ}
lemma extra (v:Vertical P i j z t) {l:Fin n} (hl:l ∈ P.S) :
    (1:ℝ)/2 ≤ P.charge z j l:=by
  have rp:=P.pairPos v.second l
  have hp:=P.hPos v.nonzero l
  have low:1.8 ≤ P.height z l/P.pair j l :=
    (le_div_iff₀ rp).mpr (by linarith [P.pair8 hl v.second,v.posH hl])
  have e:Real.exp 1 ≤ (P.height z l/P.pair j l)^2:=by
    have b:=pow_le_pow_left₀ (by norm_num) low 2
    linarith [Real.exp_one_lt_d9]
  have h:=Real.log_le_log (Real.exp_pos _) e
  rw [Real.log_exp,Real.log_pow,Nat.cast_ofNat,Real.log_div hp.ne' rp.ne'] at h
  unfold charge
  linarith
lemma impossible (v:Vertical P i j z t) (hi:n ≤ 15) (two:2 ≤ P.S.card) :
    False:=by
  have two':(2:ℝ) ≤ P.S.card:=by exact_mod_cast two
  have first:=v.first
  have next:j ∈ P.S.erase i:=Finset.mem_erase.mpr ⟨v.diff.symm,v.second⟩
  have E:=P.amgm v.nonzero v.inside v.second
    (show (P.E.card:ℝ) ≤ n-2 by rw [P.count];linarith) (v.spare hi) (v.cost hi)
  rw [P.count,← Finset.sum_erase_add _ _ first,← Finset.sum_erase_add _ _ next] at E
  have ex:=Finset.sum_le_sum (s:=(P.S.erase i).erase j)
    (f:=fun _ => (1:ℝ)/2) (g:=P.charge z j)
    (fun l hl => v.extra (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hl)))
  rw [Finset.sum_const,nsmul_eq_mul,Finset.cast_card_erase_of_mem next,
    Finset.cast_card_erase_of_mem first] at ex
  have b:=v.costly hi
  dsimp only at b
  linarith
end Pack.Vertical
lemma uniqueRoots:OMA.R_Erdos1044_erdos_1044_variants_fixed_degree_R2.H2:=by
  intro n lo p good deg a root U zero len
  have h:Short n p a:=⟨lo,good,deg,root,zero,len⟩
  obtain ⟨P⟩:=h.pack
  apply P.simpleUnique
  rcases le_or_gt 16 n with high|hi
  · exact P.highUnique high
  by_contra! many
  obtain ⟨i,j,z,t,v⟩:=P.pick many
  exact v.impossible (by omega) many
end Tang
end
end
section
/-
# Lemniscate isometries and the Vandermonde identity
The isometry and linear case are due to @koolkao. The derivative product
is the identity used in the accepted proof of the component lemma of Erdős 1041.
-/
open Set Polynomial Erdos1044
open scoped Matrix ComplexConjugate
namespace Tang.Small
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/121509022149bc1c0a65b8a47ece6de353cf11ae/proofs/Erdos1044.erdos_1044.variants.fixed_degree_of_le_two.lean#L29-L41 (via LTS Wiki)
noncomputable def rig (u c:ℂ) (hu:‖u‖ = 1):ℂ ≃ᵢ ℂ where
  toFun w:=c + u * w
  invFun w:=(w - c) / u
  left_inv w:=by
    have:u ≠ 0:=by rintro rfl; simp at hu
    simp only; field_simp; ring
  right_inv w:=by
    have:u ≠ 0:=by rintro rfl; simp at hu
    simp only; field_simp; ring
  isometry_toFun:=by
    refine Isometry.of_dist_eq fun x y => ?_
    simp only [dist_eq_norm]
    rw [show c + u * x - (c + u * y) = u * (x - y) by ring,norm_mul,hu,one_mul]
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/121509022149bc1c0a65b8a47ece6de353cf11ae/proofs/Erdos1044.erdos_1044.variants.fixed_degree_of_le_two.lean#L43-L43 (via LTS Wiki)
@[simp] lemma rig_apply (u c:ℂ) (hu:‖u‖ = 1) (w:ℂ):rig u c hu w = c + u * w:=rfl
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/121509022149bc1c0a65b8a47ece6de353cf11ae/proofs/Erdos1044.erdos_1044.variants.fixed_degree_of_le_two.lean#L46-L79 (via LTS Wiki)
lemma maxBoundaryLength_congr (e:ℂ ≃ᵢ ℂ) (f g:ℂ[X])
    (h:∀ v,‖f.eval (e v)‖ = ‖g.eval v‖) :
    Erdos1044.maxBoundaryLength f = Erdos1044.maxBoundaryLength g:=by
  set Uf:={w:ℂ | ‖f.eval w‖ < 1}
  set Ug:={w:ℂ | ‖g.eval w‖ < 1}
  have hpre:e ⁻¹' Uf = Ug:=by ext v; simp [Uf,Ug,h]
  have himg:e '' Ug = Uf:=by rw [← hpre]; exact Set.image_preimage_eq Uf e.surjective
  have key:∀ v ∈ Ug,Erdos1041.length (frontier (connectedComponentIn Uf (e v))) =
      Erdos1041.length (frontier (connectedComponentIn Ug v)):=by
    intro v hv
    have h1:=e.toHomeomorph.image_connectedComponentIn hv
    simp only [IsometryEquiv.coe_toHomeomorph] at h1
    rw [himg] at h1
    rw [← h1]
    have h2:=e.toHomeomorph.image_frontier (connectedComponentIn Ug v)
    simp only [IsometryEquiv.coe_toHomeomorph] at h2
    rw [← h2]
    exact e.hausdorffMeasure_image 1 _
  unfold Erdos1044.maxBoundaryLength
  apply le_antisymm
  · refine iSup₂_le fun z hz => ?_
    have hz':e.symm z ∈ Ug:=by
      rw [← hpre]; change e (e.symm z) ∈ Uf
      rw [e.apply_symm_apply]; exact hz
    have:=key _ hz'
    rw [e.apply_symm_apply] at this
    rw [this]
    exact le_iSup₂ (f:=fun w (_:w ∈ Ug) =>
      Erdos1041.length (frontier (connectedComponentIn Ug w))) _ hz'
  · refine iSup₂_le fun v hv => ?_
    rw [← key v hv]
    have hv':e v ∈ Uf:=by change v ∈ Ug at hv; rw [← hpre] at hv; exact hv
    exact le_iSup₂ (f:=fun w (_:w ∈ Uf) =>
      Erdos1041.length (frontier (connectedComponentIn Uf w))) _ hv'
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/121509022149bc1c0a65b8a47ece6de353cf11ae/proofs/Erdos1044.erdos_1044.variants.fixed_degree_of_le_two.lean#L390-L395 (via LTS Wiki)
lemma degree_one {f:ℂ[X]} (hf:Erdos1044.IsAdmissible f) (hdeg:f.natDegree = 1) :
    Erdos1044.maxBoundaryLength f = Erdos1044.maxBoundaryLength (X ^ 1 - 1):=by
  obtain ⟨z,-,rfl⟩:=Tang.factors hf hdeg
  refine maxBoundaryLength_congr (rig 1 (z 0 - 1) norm_one) _ _ fun v => ?_
  simp only [rig_apply,Fin.prod_univ_one,eval_sub,eval_X,eval_C,one_mul,pow_one,eval_one]
  congr 1; ring
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/121509022149bc1c0a65b8a47ece6de353cf11ae/proofs/Erdos1041.exists_connected_component_contains_two_roots.lean#L74-L99 (via LTS Wiki)
theorem prod_root_derivative_norm {n:ℕ} (r:Fin n → ℂ) :
    ∏ i,‖(∏ j,(X - C (r j))).derivative.eval (r i)‖ = ‖(Matrix.vandermonde r).det‖ ^ 2:=by
  classical
  have hderiv (i:Fin n):‖(∏ j,(X - C (r j))).derivative.eval (r i)‖ =
      ∏ j ∈ Finset.univ.erase i,‖r i - r j‖:=by
    rw [← Finset.mul_prod_erase Finset.univ (fun j => X - C (r j)) (Finset.mem_univ i)]
    simp [derivative_mul,eval_prod,norm_prod]
  have hsplit (i:Fin n):∏ j ∈ Finset.univ.erase i,‖r i - r j‖ =
      (∏ j ∈ Finset.Ioi i,‖r i - r j‖) * ∏ j ∈ Finset.Iio i,‖r i - r j‖:=by
    rw [← Finset.prod_union (by
      refine Finset.disjoint_left.mpr ?_
      intro j hj hk
      exact (not_lt_of_ge (Finset.mem_Ioi.mp hj).le) (Finset.mem_Iio.mp hk))]
    congr 1
    ext j
    simp only [Finset.mem_erase,Finset.mem_univ,and_true,Finset.mem_union,Finset.mem_Ioi,
      Finset.mem_Iio]
    exact ne_iff_lt_or_gt.trans or_comm
  have hswap:(∏ i,∏ j ∈ Finset.Iio i,‖r i - r j‖) =
      ∏ i,∏ j ∈ Finset.Ioi i,‖r j - r i‖:=by
    apply Finset.prod_comm'
    simp
  rw [Matrix.det_vandermonde,norm_prod,sq]
  simp_rw [norm_prod,hderiv,hsplit,Finset.prod_mul_distrib,hswap]
  congr 1
  exact Finset.prod_congr rfl (fun i _ => Finset.prod_congr rfl (fun j _ => norm_sub_rev _ _))
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/121509022149bc1c0a65b8a47ece6de353cf11ae/proofs/Erdos1041.exists_connected_component_contains_two_roots.lean#L101-L106 (via LTS Wiki)
theorem prod_index_roots {R M:Type*} [CommMonoid M] (s:Multiset R)
    (g:R → M):(s.map g).prod = ∏ i:Fin s.toList.length,g (s.toList.get i):=by
  rw [← List.prod_ofFn]
  change _ = (List.ofFn (g ∘ s.toList.get)).prod
  rw [← List.map_ofFn,List.ofFn_get]
  simp
end Tang.Small
open Polynomial Erdos1044
open scoped Matrix ComplexConjugate ComplexOrder
namespace Tang.Small
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/121509022149bc1c0a65b8a47ece6de353cf11ae/proofs/Erdos1041.exists_connected_component_contains_two_roots.lean#L16-L72 (via LTS Wiki)
theorem gramIdentity {n:ℕ} (hn:0 < n)
    (r:Fin n → ℂ) (hr:∀ i,‖r i‖ ≤ 1)
    (hd:(n:ℝ)^n ≤ ‖(Matrix.vandermonde r).det‖^2) :
    let V:=Matrix.vandermonde r
    V * Vᴴ = (n:ℂ) • (1:Matrix (Fin n) (Fin n) ℂ):=by
  intro V
  let G:=V * Vᴴ
  have hG:G.PosSemidef:=Matrix.posSemidef_self_mul_conjTranspose V
  let e:=hG.isHermitian.eigenvalues
  have he (i:Fin n):0 ≤ e i:=hG.eigenvalues_nonneg i
  have hnR:0 < (n:ℝ):=by exact_mod_cast hn
  have htrace:∑ i,e i ≤ (n:ℝ) * n:=by
    have ht:=congrArg Complex.re hG.isHermitian.trace_eq_sum_eigenvalues
    change (∑ i:Fin n,G i i).re = (∑ i,(e i:ℂ)).re at ht
    simp only [Complex.re_sum,Complex.ofReal_re] at ht
    rw [← ht]
    have hrow (i:Fin n):(G i i).re ≤ n:=by
      change (∑ j:Fin n,V i j * star (V i j)).re ≤ n
      simp only [Complex.re_sum,Complex.star_def,Complex.mul_conj,Complex.ofReal_re]
      have her (j:Fin n):Complex.normSq (V i j) ≤ 1:=by
        rw [← Complex.sq_norm]
        exact pow_le_one₀ (norm_nonneg _) (by
          rw [show V i j = r i ^ j.val by simp [V,Matrix.vandermonde_apply],norm_pow]
          exact pow_le_one₀ (norm_nonneg _) (hr i))
      simpa using Finset.sum_le_sum (s:=Finset.univ) (fun j _ => her j)
    simpa using Finset.sum_le_sum (s:=Finset.univ) (fun i _ => hrow i)
  have hdet:‖V.det‖ ^ 2 = ∏ i,e i:=by
    have hd':=congrArg Complex.re hG.isHermitian.det_eq_prod_eigenvalues
    change G.det.re = (∏ i,(e i:ℂ)).re at hd'
    rw [← Complex.ofReal_prod Finset.univ e,Complex.ofReal_re] at hd'
    rw [← hd']
    simp [G,Matrix.det_mul,Matrix.det_conjTranspose,Complex.mul_conj,Complex.sq_norm]
  let w:Fin n → ℝ:=fun _ => (n:ℝ)⁻¹
  have hwSum:∑ i,w i = 1:=by simp [w,hnR.ne']
  have hw (i:Fin n) (_:i ∈ Finset.univ):0 < w i:=inv_pos.mpr hnR
  have ham:=Real.geom_mean_le_arith_mean_weighted Finset.univ w e
    (fun i hi => (hw i hi).le) hwSum (fun i _ => he i)
  have hsum:∑ i,w i * e i ≤ (n:ℝ):=by
    simp only [w,← Finset.mul_sum]
    rw [← div_eq_inv_mul,div_le_iff₀ hnR]
    exact htrace
  have hgm:(n:ℝ) ≤ ∏ i,e i ^ w i:=by
    unfold w
    rw [Real.finsetProd_rpow Finset.univ e (fun i _ => he i),← hdet]
    have bound:=Real.rpow_le_rpow (by positivity) hd (inv_nonneg.mpr hnR.le)
    rw [Real.pow_rpow_inv_natCast hnR.le hn.ne'] at bound
    exact bound
  have same (i:Fin n):e i = n:=by
    have hh:=(Real.geom_mean_eq_arith_mean_weighted_iff_of_pos' Finset.univ w e
      hw hwSum (fun j _ => he j)).mp (ham.antisymm (hsum.trans hgm))
    exact (hh i (Finset.mem_univ _)).trans (hsum.antisymm (hgm.trans ham))
  have diag:Matrix.diagonal (RCLike.ofReal ∘ e:Fin n → ℂ) =
      (n:ℂ) • (1:Matrix (Fin n) (Fin n) ℂ):=by
    ext i j
    by_cases h:i = j <;> simp [h,same]
  change G = _
  rw [hG.isHermitian.spectral_theorem,show hG.isHermitian.eigenvalues = e from rfl,
    diag,map_smul,map_one]
end Tang.Small
/-
# The product over critical values
We use the critical-value comparison of Szegő. See also the separated-root
argument on the sibling step in https://github.com/lefttosolve2/open-math-agents/pull/263572.
Here the roots are indexed throughout,so repeated roots cannot be dropped.
-/
open Set Polynomial Erdos1044 Metric
open OMA.R_Erdos1044_erdos_1044_variants_fixed_degree_R2
namespace Tang.Small
variable {p:ℂ[X]} {n:ℕ} {a:Fin n → ℂ}
theorem atRoot (e:p = ∏ i,(X - C (a i))) (i:Fin n):p.eval (a i) = 0:=by
  rw [e,eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
theorem inOwn (e:p = ∏ i,(X - C (a i))) (i:Fin n):a i ∈ region p (a i) :=
  mem_connectedComponentIn (by change ‖p.eval (a i)‖ < 1; simp [atRoot e i])
theorem listExact (hn:0 < n) (hd:p.natDegree = n)
    (hj:Function.Injective a) (e:∀ i,p.eval (a i) = 0) :
    p.roots = (Finset.univ:Finset (Fin n)).val.map a:=by
  have hp:p ≠ 0:=ne_zero_of_natDegree_gt (hd.symm ▸ hn)
  symm
  apply Multiset.eq_of_le_of_card_le
  · apply (Multiset.le_iff_subset (Multiset.Nodup.map hj Finset.univ.nodup)).mpr
    intro z hz
    obtain ⟨i,_,rfl⟩:=Multiset.mem_map.mp hz
    exact (mem_roots hp).mpr (e i)
  · rw [← (IsAlgClosed.splits p).natDegree_eq_card_roots,hd]
    simp
theorem noSmallCritical (hn:0 < n) (hd:p.natDegree = n)
    (e:p = ∏ i,(X-C (a i)))
    (sep:∀ i j,a j ∈ region p (a i) → i = j)
    (c:ℂ) (hc:p.derivative.IsRoot c):1 ≤ ‖p.eval c‖:=by
  by_contra! h
  have deg:0 < p.natDegree:=by omega
  have pre (i:Fin n):∃ x ∈ region p (a i),p.eval x = p.eval c:=by
    change p.eval c ∈ p.eval '' (region p (a i))
    rw [region,polynomial_component_surj p deg (by simp [atRoot e i])]
    exact mem_ball_zero_iff.mpr h
  choose f hf eq using pre
  have finj:Function.Injective f:=by
    intro i j same
    have he:region p (a i) = region p (a j) :=
      (connectedComponentIn_eq (hf i)).trans ((congrArg (region p) same).trans
        (connectedComponentIn_eq (hf j)).symm)
    exact sep i j (he.symm ▸ inOwn e j)
  let q:=p-C (p.eval c)
  have hq:q.natDegree = n:=natDegree_sub_C.trans hd
  have nz:q ≠ 0:=ne_zero_of_natDegree_gt (hq.symm ▸ hn)
  have nd:q.roots.Nodup:=by
    rw [listExact hn hq finj (by intro i; simp [q,eq i])]
    exact Multiset.Nodup.map finj Finset.univ.nodup
  obtain ⟨u,v,hbez⟩:=(nodup_roots_iff_of_splits nz (IsAlgClosed.splits q)).mp nd
  have absurd:=congrArg (fun r:ℂ[X] => r.eval c) hbez
  simp [q,IsRoot.def.mp hc] at absurd
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/121509022149bc1c0a65b8a47ece6de353cf11ae/proofs/Erdos1041.exists_connected_component_contains_two_roots.lean#L108-L153 (via LTS Wiki)
theorem detFloor (hn:0 < n) (hd:p.natDegree = n)
    (e:p = ∏ i,(X-C (a i)))
    (sep:∀ i j,a j ∈ region p (a i) → i = j) :
    (n:ℝ)^n ≤ ‖(Matrix.vandermonde a).det‖^2:=by
  classical
  have inj:Function.Injective a:=by
    intro i j h
    exact sep i j (by rw [← h]; exact inOwn e i)
  have hp:p.Monic:=by rw [e]; exact monic_prod_X_sub_C _ _
  have hre:=resultant_eq_prod_eval p p.derivative p.derivative.natDegree le_rfl (IsAlgClosed.splits p)
  have hrd:=resultant_eq_prod_eval p.derivative p p.natDegree le_rfl (IsAlgClosed.splits p.derivative)
  have hid :
      (p.natDegree:ℝ) ^ p.natDegree * ‖(p.derivative.roots.map p.eval).prod‖ =
        ‖(p.roots.map p.derivative.eval).prod‖:=by
    calc
      _ = ‖resultant p.derivative p p.derivative.natDegree p.natDegree‖:=by
        rw [hrd,norm_mul,norm_pow,leadingCoeff_derivative,hp.leadingCoeff,one_mul,
          Complex.norm_natCast]
      _ = ‖resultant p p.derivative p.natDegree p.derivative.natDegree‖:=by
        rw [resultant_comm p.derivative p]
        simp [norm_pow]
      _ = _:=by rw [hre,hp.leadingCoeff,one_pow,one_mul]
  have hprod:1 ≤ ‖(p.derivative.roots.map p.eval).prod‖:=by
    rw [prod_index_roots,norm_prod]
    apply Finset.one_le_prod₀
    intro i _
    exact noSmallCritical hn hd e sep _
      (isRoot_of_mem_roots (Multiset.mem_toList.mp (List.get_mem _ i)))
  rw [hd,listExact hn hd inj (atRoot e),Multiset.map_map] at hid
  refine (le_mul_of_one_le_right (by positivity) hprod).trans_eq (hid.trans ?_)
  change ‖∏ i,p.derivative.eval (a i)‖ = _
  rw [norm_prod,e,prod_root_derivative_norm]
end Tang.Small
/-
# Separated roots form a rotated regular polygon
For the off-diagonal entry calculation,compare the sibling proof
https://github.com/lefttosolve2/open-math-agents/pull/263572 and
GreatL's separated-root result at https://github.com/itzGreatL/erdos-1044-cubic.
-/
namespace Tang.Small
variable {p:ℂ[X]} {n:ℕ} {a:Fin n → ℂ}
theorem orbit (hn:2 ≤ n) (ha:∀ i,‖a i‖ ≤ 1)
    (hd:(n:ℝ)^n ≤ ‖(Matrix.vandermonde a).det‖^2) :
    ∃ u:ℂ,‖u‖ = 1 ∧ ∀ i,(a i)^n = u^n:=by
  have G:=gramIdentity (by omega:0 < n) a ha hd
  let i:Fin n:=⟨0,by omega⟩
  have ratio (j:Fin n) (h:j ≠ i):(a j * conj (a i))^n = 1:=by
    have hji:=congrArg (fun A:Matrix (Fin n) (Fin n) ℂ => A j i) G
    have gz:∑ k ∈ Finset.range n,(a j * conj (a i)) ^ k = 0:=by
      rw [← Fin.sum_univ_eq_sum_range]
      simpa [Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.vandermonde_apply,
        Matrix.one_apply,h,mul_pow,Complex.star_def] using hji
    exact sub_eq_zero.mp ((geom_sum_mul _ _).symm.trans (by rw [gz,zero_mul]))
  let j:Fin n:=⟨1,by omega⟩
  have ne:j ≠ i:=by simp [i,j]
  have eq:=Complex.norm_eq_one_of_pow_eq_one (ratio j ne) (by omega)
  rw [norm_mul,Complex.norm_conj] at eq
  have hu:‖a i‖ = 1 :=
    (ha i).antisymm (eq.ge.trans (mul_le_of_le_one_left (norm_nonneg _) (ha j)))
  have inv:conj (a i)*a i = 1:=by
    rw [mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq,hu]
    simp
  refine ⟨a i,hu,?_⟩
  intro k
  rcases eq_or_ne k i with h|h
  · rw [h]
  calc
    _ = (a k * conj (a i) * a i)^n:=by rw [mul_assoc,inv,mul_one]
    _ = _:=by rw [mul_pow,ratio k h,one_mul]
theorem separate (hn:2 ≤ n) (hd:p.natDegree = n) (ha:∀ i,‖a i‖ ≤ 1)
    (e:p = ∏ i,(X-C (a i)))
    (sep:∀ i j,a j ∈ region p (a i) → i = j) :
    maxBoundaryLength (X^n-1) ≤ maxBoundaryLength p:=by
  have hn':0 < n:=by omega
  have inj:Function.Injective a:=by
    intro i j h
    exact sep i j (by rw [← h]; exact inOwn e i)
  obtain ⟨u,hu,roots⟩:=orbit hn ha (detFloor hn' hd e sep)
  let q:ℂ[X]:=X^n-C (u^n)
  have hq:q.natDegree = n:=natDegree_X_pow_sub_C (u^n)
  have r:p.roots = q.roots:=by
    rw [listExact hn' hd inj (atRoot e),listExact hn' hq inj (by simp [q,roots])]
  have pm:p.Monic:=by rw [e]; exact monic_prod_X_sub_C _ _
  have qm:q.Monic:=monic_X_pow_sub_C _ hn'.ne'
  have same:p = q:=by
    rw [(IsAlgClosed.splits p).eq_prod_roots_of_monic pm,r]
    exact ((IsAlgClosed.splits q).eq_prod_roots_of_monic qm).symm
  rw [same]
  apply le_of_eq
  symm
  apply maxBoundaryLength_congr (rig u 0 hu)
  intro v
  simp only [q,rig_apply,zero_add,eval_sub,eval_pow,eval_X,eval_C,eval_one,mul_pow]
  rw [show u^n*v^n-u^n = u^n*(v^n-1) by ring,norm_mul,norm_pow,hu,one_pow,one_mul]
end Tang.Small
open Set MeasureTheory Polynomial Erdos1044 Metric
open scoped Real
namespace Tang.Small
open Hull
variable {p:ℂ[X]} {U:Set ℂ} {F G:ℂ → ℂ}
variable {L r:ℝ} {x y z:ℂ}
theorem diskPoint (t:ℝ) (x:ℂ) (hr:0 ≤ r) :
    ∃ w ∈ closedBall x r,pr t w = pr t x + r:=by
  have ne:un t ≠ 0:=norm_ne_zero_iff.mp (by rw [nc]; exact one_ne_zero)
  refine ⟨x+(r:ℂ)/un t,?_,?_⟩
  · rw [mem_closedBall,dist_eq_norm,add_sub_cancel_left,norm_div,nc,div_one,
      Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hr]
  · simp only [pr,mul_add,Complex.add_re,mul_div_cancel₀ _ ne,Complex.ofReal_re]
theorem widthBound (C:Full p U F G) (hp:0 < p.natDegree)
    (hl:Erdos1041.length (frontier U) ≤ ENNReal.ofReal L) (hL:0 ≤ L)
    {H W:ℝ → ℝ} (hh:Continuous H) (hw:Continuous W)
    (top:∀ t:ℝ,∃ v ∈ U,H t ≤ pr t v)
    (low:∀ t:ℝ,W t ≤ H t+H (t+π)) :
    (∫ t in (0:ℝ)..π,W t) ≤ L:=by
  have h:=Hull.supportBound C hp hl hL hh (n:=1) (η:=0) one_pos (by
    intro t
    obtain ⟨z,hz,hmax,_⟩:=maxPoint C.toChart t
    obtain ⟨v,hv,hv'⟩:=top t
    exact ⟨z,hz,by simpa using hv'.trans (hmax v (subset_closure hv))⟩)
  have hh':Continuous (fun t => H t+H (t+π)) :=
    hh.add (hh.comp (continuous_id.add continuous_const))
  refine (intervalIntegral.integral_mono (μ:=volume) Real.pi_pos.le
    (hw.intervalIntegrable _ _) (hh'.intervalIntegrable _ _) low).trans ?_
  rw [Hull.split hh]
  simpa using h
theorem diskTop (t:ℝ) (hr:0 ≤ r)
    (hx:closedBall x r ⊆ U) (hy:closedBall y r ⊆ U) :
    ∃ v ∈ U,max (pr t x) (pr t y)+r ≤ pr t v:=by
  rcases le_total (pr t x) (pr t y) with h | h
  · obtain ⟨v,hv,hv'⟩:=diskPoint t y hr
    exact ⟨v,hy hv,by rw [max_eq_right h,hv']⟩
  · obtain ⟨v,hv,hv'⟩:=diskPoint t x hr
    exact ⟨v,hx hv,by rw [max_eq_left h,hv']⟩
theorem capsule (C:Full p U F G) (hp:0 < p.natDegree)
    (hl:Erdos1041.length (frontier U) ≤ ENNReal.ofReal L) (hL:0 ≤ L)
    (hr:0 ≤ r) (hx:closedBall x r ⊆ U) (hy:closedBall y r ⊆ U) :
    2*‖x-y‖+2*π*r ≤ L:=by
  have H:Continuous (fun t => max (pr t x) (pr t y)+r) :=
    ((pc x).max (pc y)).add continuous_const
  have W:Continuous (fun t => |pr t (x-y)|+2*r):=(pc _).abs.add continuous_const
  have hw:=widthBound C hp hl hL H W (fun t => diskTop t hr hx hy) (by
    intro t
    rw [ps,ps,← pd]
    rcases le_total (pr t x) (pr t y) with h | h
    · rw [abs_of_nonpos (sub_nonpos.mpr h),max_eq_right h,max_eq_left (neg_le_neg h)]
      linarith
    · rw [abs_of_nonneg (sub_nonneg.mpr h),max_eq_left h,max_eq_right (neg_le_neg h)]
      linarith)
  rw [intervalIntegral.integral_add ((pc _).abs.intervalIntegrable _ _) intervalIntegrable_const,
    pa,intervalIntegral.integral_const,sub_zero,smul_eq_mul] at hw
  linarith only [hw]
end Tang.Small
namespace Tang.Small
structure PairData {n:ℕ} (p:ℂ[X]) (a:Fin n → ℂ) (i j:Fin n) (L:ℝ):Prop where
  deg:p.natDegree = n
  disk:∀ k,‖a k‖ ≤ 1
  prod:p = ∏ k,(X-C (a k))
  ne:j ≠ i
  joins:a j ∈ region p (a i)
  short:maxBoundaryLength p < ENNReal.ofReal L
variable {n:ℕ} {p:ℂ[X]} {a:Fin n → ℂ} {i j:Fin n} {L:ℝ}
theorem compareByPair (hn:2 ≤ n) (hp:IsAdmissible p) (hd:p.natDegree = n)
    (model:maxBoundaryLength (X^n-1) ≤ ENNReal.ofReal L)
    (reject:∀ (r:Fin n → ℂ) (u v:Fin n),PairData p r u v L → False) :
    maxBoundaryLength (X^n-1) ≤ maxBoundaryLength p:=by
  obtain ⟨r,ha,e⟩:=factors hp hd
  by_contra! h
  refine h.not_ge (separate hn hd ha e ?_)
  intro u v hu
  by_contra ne
  exact reject r u v ⟨hd,ha,e,Ne.symm ne,hu,h.trans_le model⟩
namespace PairData
theorem adm (c:PairData p a i j L):IsAdmissible p :=
  ⟨n,Nat.zero_lt_of_lt i.isLt,a,c.disk,c.prod⟩
theorem degPos (c:PairData p a i j L):0 < p.natDegree:=by
  rw [c.deg]
  exact Nat.zero_lt_of_lt i.isLt
theorem lengthCap (c:PairData p a i j L) (z:ℂ) (hz:‖p.eval z‖ < 1) :
    Erdos1041.length (frontier (region p z)) ≤ ENNReal.ofReal (maxBoundaryLength p).toReal:=by
  rw [ENNReal.ofReal_toReal (ne_top_of_lt c.short)]
  exact le_iSup₂ (f:=fun w (_:‖p.eval w‖ < 1) =>
    Erdos1041.length (frontier (region p w))) z hz
theorem realCap (c:PairData p a i j L):(maxBoundaryLength p).toReal < L:=by
  have h:0 < L:=ENNReal.ofReal_pos.mp (lt_of_le_of_lt bot_le c.short)
  have h':=(ENNReal.toReal_lt_toReal (ne_top_of_lt c.short) ENNReal.ofReal_ne_top).mpr c.short
  simpa only [ENNReal.toReal_ofReal h.le] using h'
theorem hull (c:PairData p a i j L) {x y:ℂ} {r:ℝ} (hr:0 ≤ r)
    (hx:closedBall x r ⊆ region p (a i)) (hy:closedBall y r ⊆ region p (a i)) :
    2*‖x-y‖+2*π*r < L:=by
  have hi:‖p.eval (a i)‖ < 1:=by simp [atRoot c.prod i]
  obtain ⟨F,G,B,_⟩:=fullExists c.degPos c.adm hi (a i) (inOwn c.prod i)
  exact lt_of_le_of_lt
    (capsule B c.degPos (c.lengthCap (a i) hi) ENNReal.toReal_nonneg hr hx hy) c.realCap
theorem apart (c:PairData p a i j L):2*‖a i-a j‖ < L:=by
  have h:=c.hull (x:=a i) (y:=a j) (r:=0) le_rfl
    (by simpa using inOwn c.prod i) (by simpa using c.joins)
  simpa using h
theorem joinBall {x z z₀:ℂ} {r:ℝ} (hz:z ∈ region p z₀)
    (hx:z ∈ closedBall x r) (hin:∀ w ∈ closedBall x r,‖p.eval w‖ < 1) :
    closedBall x r ⊆ region p z₀:=by
  rw [region,connectedComponentIn_eq hz]
  exact (convex_closedBall x r).isPreconnected.subset_connectedComponentIn hx hin
theorem size (c:PairData p a i j L):((Finset.univ.erase i).erase j).card = n-2:=by
  rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨c.ne,Finset.mem_univ _⟩),
    Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ,Fintype.card_fin]
  omega
theorem atPoint (c:PairData p a i j L) (z:ℂ) :
    ‖p.eval z‖ = ‖z-a i‖*‖z-a j‖*∏ k ∈ (Finset.univ.erase i).erase j,‖z-a k‖:=by
  rw [c.prod,eval_prod,norm_prod]
  simp only [eval_sub,eval_X,eval_C]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase (Finset.univ.erase i) _
      (Finset.mem_erase.mpr ⟨c.ne,Finset.mem_univ _⟩),mul_assoc]
theorem basic (c:PairData p a i j L) (z:ℂ) :
    ‖p.eval z‖ ≤ ‖z-a i‖*‖z-a j‖*(1+‖z‖)^(n-2):=by
  rw [c.atPoint z,← c.size]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [← Finset.prod_const]
  apply Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
  intro k _
  exact (norm_sub_le ..).trans (by linarith only [c.disk k])
end PairData
end Tang.Small
namespace Tang.Small
variable {n:ℕ} {p:ℂ[X]} {a:Fin n → ℂ} {i j:Fin n} {L:ℝ}
lemma modelCap (m:ℕ) (a u L:ℝ) (hm:0 < m)
    (ha:1 ≤ a) (hp:2 ≤ a^m)
    (hcoef:0.12235 ≤ (m:ℝ)*(a-1)*0.69315)
    (hlim:2*((m:ℝ)*(a-1)+0.69315+((m:ℝ)*(a-1)*0.69315-0.12235)*(m:ℝ)⁻¹) < u)
    (hu:0 ≤ u) (hl:2+u/m ≤ L) :
    maxBoundaryLength (X^m-1) ≤ ENNReal.ofReal L :=
  (shortModel hm le_rfl ha hp hcoef hlim hu).le.trans (ENNReal.ofReal_le_ofReal hl)
lemma capTwo:maxBoundaryLength (X^2-1) ≤ ENNReal.ofReal 4:=by
  apply modelCap 2 1.415 4 <;> norm_num
lemma capThree:maxBoundaryLength (X^3-1) ≤ ENNReal.ofReal 3.2:=by
  apply modelCap 3 1.26 3.6 <;> norm_num
lemma capFour:maxBoundaryLength (X^4-1) ≤ ENNReal.ofReal 2.78:=by
  apply modelCap 4 1.1893 3.12 <;> norm_num
lemma capFive:maxBoundaryLength (X^5-1) ≤ ENNReal.ofReal 2.61:=by
  apply modelCap 5 1.1487 3.05 <;> norm_num
lemma capSix:maxBoundaryLength (X^6-1) ≤ ENNReal.ofReal 2.5:=by
  apply modelCap 6 1.12247 3 <;> norm_num
lemma capSeven:maxBoundaryLength (X^7-1) ≤ ENNReal.ofReal 2.422:=by
  apply modelCap 7 1.104091 2.954 <;> norm_num
namespace PairData
theorem flip (c:PairData p a i j L):PairData p a j i L:=by
  have he:region p (a i) = region p (a j):=connectedComponentIn_eq c.joins
  exact ⟨c.deg,c.disk,c.prod,c.ne.symm,he ▸ inOwn c.prod i,c.short⟩
theorem rawDisk (c:PairData p a i j L) {r:ℝ} (hr:0 ≤ r)
    (small:r*(r+‖a i-a j‖)*(2+r)^(n-2) < 1) :
    closedBall (a i) r ⊆ region p (a i):=by
  apply joinBall (inOwn c.prod i) (mem_closedBall_self hr)
  intro z hz
  have hzi:‖z-a i‖ ≤ r:=by simpa only [mem_closedBall,dist_eq_norm] using hz
  have hzj:‖z-a j‖ ≤ r+‖a i-a j‖ :=
    (norm_sub_le_norm_sub_add_norm_sub z (a i) (a j)).trans (by gcongr)
  have hzu:1+‖z‖ ≤ 2+r:=by
    have q:=norm_le_norm_sub_add z (a i)
    linarith only [q,c.disk i,hzi]
  exact lt_of_le_of_lt ((c.basic z).trans (by gcongr)) small
theorem direct (c:PairData p a i j L) {r:ℝ} (hr:0 ≤ r)
    (hL:L ≤ 2*‖a i-a j‖+6.28*r)
    (small:r*(r+‖a i-a j‖)*(2+r)^(n-2) < 1):False:=by
  have hb:=c.rawDisk hr small
  have hc:=c.flip.rawDisk hr (by rw [norm_sub_rev]; exact small)
  rw [show region p (a j) = region p (a i) from (connectedComponentIn_eq c.joins).symm] at hc
  have lt:=c.hull hr hb hc
  linarith only [hr,hL,lt,mul_le_mul_of_nonneg_right Real.pi_gt_d4.le hr]
theorem two {a:Fin 2 → ℂ} {i j:Fin 2} (c:PairData p a i j 4):False:=by
  let r:=(4 - 2*‖a i-a j‖)/6.28
  have hr:0 ≤ r:=div_nonneg (sub_nonneg.mpr c.apart.le) (by norm_num)
  have e:r+‖a i-a j‖ = 2 - 2.14*r:=by unfold r; ring
  apply c.direct hr (by unfold r; exact le_of_eq (by ring))
  rw [e]
  norm_num
  linarith only [sq_nonneg (r-50/107)]
theorem three {a:Fin 3 → ℂ} {i j:Fin 3} (c:PairData p a i j 3.2):False:=by
  let r:=(3.2 - 2*‖a i-a j‖)/6.28
  have hr:0 ≤ r:=div_nonneg (sub_nonneg.mpr c.apart.le) (by norm_num)
  have e:r+‖a i-a j‖ = 1.6 - 2.14*r:=by unfold r; norm_num; ring
  have h:r*(r+‖a i-a j‖) ≤ 0.3:=by rw [e]; linarith only [sq_nonneg (r-40/107)]
  have u:2+r ≤ 3:=by linarith only [e,norm_nonneg (a i-a j)]
  apply c.direct hr (by unfold r; exact le_of_eq (by ring))
  exact lt_of_le_of_lt (show _ ≤ 0.3*(3:ℝ)^(3-2:ℕ) by gcongr) (by norm_num)
theorem farFour {a:Fin 4 → ℂ} {i j:Fin 4} (c:PairData p a i j 2.78)
    (hd:0.8 ≤ ‖a i-a j‖):False:=by
  let r:=(2.78 - 2*‖a i-a j‖)/6.28
  have hr:0 ≤ r:=div_nonneg (sub_nonneg.mpr c.apart.le) (by norm_num)
  have e:r+‖a i-a j‖ = 1.39 - 2.14*r:=by unfold r; norm_num; ring
  have u:r ≤ 0.19:=by linarith only [e,hd]
  have h:r*(r+‖a i-a j‖) ≤ 0.19:=by
    rw [e]
    linarith only [u,sq_nonneg (r-0.19)]
  apply c.direct hr (by unfold r; exact le_of_eq (by ring))
  exact lt_of_le_of_lt (show _ ≤ 0.19*((2:ℝ)+0.19)^(4-2:ℕ) by gcongr) (by norm_num)
end PairData
end Tang.Small
namespace Tang.Small
lemma shiftedIdentity (a z:ℂ) (b:ℝ) :
    ‖z-(1-b:ℝ)*a‖^2 + b*(1-b)*‖a‖^2 = (1-b)*‖z-a‖^2 + b*‖z‖^2:=by
  simp only [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
    Complex.re_ofReal_mul,Complex.im_ofReal_mul]
  ring
lemma shiftScalar {r d t u k b:ℝ} (hu:0 ≤ u)
    (hk:0 < k) (hb:0 < b) (he:1-b = 8*b*(1+k))
    (hs:r^2+8*b*(d^2/k) < b*(2+b))
    (hp:(1-b)*t^2+b*u^2 ≤ r^2+b*(1-b)) :
    t*(t+2*d)*(1+u)^2 < 1:=by
  have cross:t*(t+2*d) ≤ (1+k)*t^2 + d^2/k:=by
    field_simp
    linarith only [sq_nonneg (k*t-d)]
  have cap:(1+k)*t^2+d^2/k < (2-u)/4:=by
    apply lt_of_mul_lt_mul_left _ (show 0 ≤ 8*b by positivity)
    rw [he] at hp
    linarith only [hp,hs,mul_nonneg hb.le (sq_nonneg (u-1)),
      congrArg (fun x => b*x) he]
  refine (mul_lt_mul_of_pos_right (cross.trans_lt cap) (show 0 < (1+u)^2 by positivity)).trans_le ?_
  linarith only [mul_nonneg (sq_nonneg (u-1)) (show 0 ≤ u+2 by positivity)]
namespace PairData
variable {p:ℂ[X]} {a:Fin 4 → ℂ} {i j:Fin 4} {k b r d:ℝ}
theorem closeDisk (c:PairData p a i j 2.78) (hd:‖a i-a j‖ = 2*d)
    (hk:0 < k) (hb:0 < b) (hb₁:b ≤ 1) (he:1-b = 8*b*(1+k))
    (hr:b ≤ r) (hs:r^2+8*b*(d^2/k) < b*(2+b)) :
    closedBall ((1-b:ℝ)*a i) r ⊆ region p (a i):=by
  apply joinBall (inOwn c.prod i)
  · rw [mem_closedBall,dist_eq_norm,show a i-(1-b:ℝ)*a i = b*a i by push_cast; ring,
      norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hb]
    exact (mul_le_of_le_one_right hb.le (c.disk i)).trans hr
  intro z hz
  have hz':=mem_closedBall.mp hz
  rw [dist_eq_norm] at hz'
  have hp:(1-b)*‖z-a i‖^2 + b*‖z‖^2 ≤ r^2+b*(1-b):=by
    rw [← shiftedIdentity]
    exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) hz' 2)
      (mul_le_of_le_one_right (mul_nonneg hb.le (sub_nonneg.mpr hb₁))
        (pow_le_one₀ (norm_nonneg _) (c.disk i)))
  have h:‖z-a j‖ ≤ ‖z-a i‖+2*d:=by
    rw [← hd]
    exact norm_sub_le_norm_sub_add_norm_sub z _ _
  refine (c.basic z).trans_lt ?_
  exact lt_of_le_of_lt (by gcongr) (shiftScalar (norm_nonneg z) hk hb he hs hp)
theorem closeFour (c:PairData p a i j 2.78) (hd:‖a i-a j‖ = 2*d)
    (hk:0 < k) (hb:0 < b) (hb₁:b ≤ 1) (he:1-b = 8*b*(1+k))
    (hr:b ≤ r) (hs:r^2+8*b*(d^2/k) < b*(2+b)) (hl:2.78 ≤ 4*d*(1-b)+6.28*r) :
    False:=by
  have h₁:=c.closeDisk hd hk hb hb₁ he hr hs
  have h₂:=c.flip.closeDisk (by rw [norm_sub_rev]; exact hd) hk hb hb₁ he hr hs
  rw [show region p (a j) = region p (a i) from (connectedComponentIn_eq c.joins).symm] at h₂
  have hr₀:=hb.le.trans hr
  have h:=c.hull hr₀ h₁ h₂
  rw [← mul_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (sub_nonneg.mpr hb₁),hd] at h
  linarith only [hr₀,h,hl,mul_le_mul_of_nonneg_right Real.pi_gt_d4.le hr₀]
end PairData
end Tang.Small
namespace Tang.Small
theorem PairData.four {p:ℂ[X]} {a:Fin 4 → ℂ} {i j:Fin 4}
    (c:PairData p a i j 2.78):False:=by
  let d:=‖a i-a j‖/2
  have hd:‖a i-a j‖ = 2*d:=by unfold d; ring
  have pos:0 ≤ d:=by unfold d; positivity
  by_cases high:0.8 ≤ ‖a i-a j‖
  · exact c.farFour high
  have low:d ≤ 0.4:=by linarith only [hd,high]
  rcases le_total d 0.12 with h | h
  · refine c.closeFour (k:=1/5) (b:=5/53) (r:=(139-200*d*(1-5/53))/314)
      hd (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_ ?_ ?_
    · linarith only [h]
    · norm_num
      linarith only [pos,h,mul_nonneg pos (sub_nonneg.mpr h)]
    · exact le_of_eq (by ring)
  rcases le_total d 0.22 with g | g
  · refine c.closeFour (k:=1/2) (b:=1/13) (r:=(139-200*d*(1-1/13))/314)
      hd (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_ ?_ ?_
    · linarith only [g]
    · norm_num
      linarith only [h,g,mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr g)]
    · exact le_of_eq (by ring)
  refine c.closeFour (k:=1) (b:=1/17) (r:=(139-200*d*(1-1/17))/314)
    hd (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_ ?_ ?_
  · linarith only [low]
  · norm_num
    linarith only [g,low,mul_nonneg (sub_nonneg.mpr g) (sub_nonneg.mpr low)]
  · exact le_of_eq (by ring)
theorem throughFour (n:ℕ) (hn:0 < n) (hi:n ≤ 4)
    (p:ℂ[X]) (hp:IsAdmissible p) (hd:p.natDegree = n) :
    maxBoundaryLength (X^n-1) ≤ maxBoundaryLength p:=by
  interval_cases n
  · exact (degree_one hp hd).symm.le
  · exact compareByPair (by decide) hp hd capTwo (fun _ _ _ c => c.two)
  · exact compareByPair (by decide) hp hd capThree (fun _ _ _ c => c.three)
  · exact compareByPair (by decide) hp hd capFour (fun _ _ _ c => c.four)
end Tang.Small
open Set MeasureTheory
namespace Tang.Small.Trap
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/402bb1a3c5c9f6fc61e988e5aa4cf72cecb5eff4/reductions/Firoozbakht.firoozbakht_conjecture_consequence.R3.H1.R1.lean#L862-L897 (via LTS Wiki)
lemma integral_le_trapezoid {f:ℝ → ℝ} {a b:ℝ} (hab:a < b)
    (hf:ConvexOn ℝ (Set.Icc a b) f) (hc:ContinuousOn f (Set.Icc a b)) :
    ∫ t in a..b,f t ≤ (b - a) * (f a + f b) / 2:=by
  have hba:0 < b - a:=sub_pos.mpr hab
  have hchord:∀ t ∈ Set.Icc a b,f t ≤ f a + (f b - f a) / (b - a) * (t - a):=by
    intro t ht
    have h:=hf.2 (Set.left_mem_Icc.mpr hab.le) (Set.right_mem_Icc.mpr hab.le)
      (show 0 ≤ (b - t)/(b - a) from div_nonneg (by linarith [ht.2]) hba.le)
      (show 0 ≤ (t - a)/(b - a) from div_nonneg (by linarith [ht.1]) hba.le)
      (by field_simp; ring)
    have e:((b - t)/(b - a)) • a + ((t - a)/(b - a)) • b = t:=by
      simp only [smul_eq_mul]; field_simp; ring
    rw [e] at h
    simp only [smul_eq_mul] at h
    refine h.trans (le_of_eq ?_)
    field_simp
    ring
  have hF:∀ x ∈ Set.uIcc a b,
      HasDerivAt (fun t:ℝ => f a * t + (f b - f a) / (b - a) * (t*t/2 - a*t))
        (f a + (f b - f a) / (b - a) * (x - a)) x:=by
    intro x _
    have h0:HasDerivAt (fun t:ℝ => f a * t + (f b - f a) / (b - a) * (t*t/2 - a*t))
        (f a * 1 + (f b - f a) / (b - a) * ((1 * x + x * 1)/2 - a * 1)) x :=
      ((hasDerivAt_id' x).const_mul (f a)).add
        (((((hasDerivAt_id' x).mul (hasDerivAt_id' x)).div_const 2).sub
          ((hasDerivAt_id' x).const_mul a)).const_mul ((f b - f a) / (b - a)))
    exact h0.congr_deriv (by ring)
  have hci:IntervalIntegrable (fun t:ℝ => f a + (f b - f a) / (b - a) * (t - a))
      MeasureTheory.volume a b:=Continuous.intervalIntegrable (by fun_prop) _ _
  have h1:∫ t in a..b,f t ≤ ∫ t in a..b,(f a + (f b - f a) / (b - a) * (t - a)) :=
    intervalIntegral.integral_mono_on hab.le
      (ContinuousOn.intervalIntegrable (by rwa [Set.uIcc_of_le hab.le])) hci hchord
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hci] at h1
  refine h1.trans (le_of_eq ?_)
  field_simp
  ring
structure Nice (B:ℝ) (f:ℝ → ℝ):Prop where
  pos:∀ x ∈ Icc 0 B,0 < f x
  ct:ContinuousOn f (Icc 0 B)
  inc:MonotoneOn f (Icc 0 B)
  cvx:ConvexOn ℝ (Icc 0 B) f
variable {B c:ℝ} {f g:ℝ → ℝ}
lemma Nice.constant (B:ℝ) (hc:0 < c):Nice B (fun _ => c) :=
  ⟨fun _ _ => hc,continuousOn_const,fun _ _ _ _ _ => le_rfl,convexOn_const _ (convex_Icc ..)⟩
lemma Nice.plus (hf:Nice B f) (hg:Nice B g):Nice B (fun t => f t+g t) :=
  ⟨fun t ht => add_pos (hf.pos t ht) (hg.pos t ht),hf.ct.add hg.ct,
    fun _ ha _ hb h => add_le_add (hf.inc ha hb h) (hg.inc ha hb h),hf.cvx.add hg.cvx⟩
lemma Nice.times (hf:Nice B f) (hg:Nice B g):Nice B (fun t => f t*g t) :=
  ⟨fun t ht => mul_pos (hf.pos t ht) (hg.pos t ht),hf.ct.mul hg.ct,
    fun a ha b hb h => mul_le_mul (hf.inc ha hb h) (hg.inc ha hb h)
      (hg.pos a ha).le (hf.pos b hb).le,
    hf.cvx.mul hg.cvx (fun t ht => (hf.pos t ht).le) (fun t ht => (hg.pos t ht).le)
      (hf.inc.monovaryOn hg.inc)⟩
lemma positiveDen {x y:ℝ} (hb:B < 1) (hx:x ∈ Icc 0 B) (hy:y ∈ Icc 0 B) :
    0 < 1-x*y :=
  sub_pos.mpr ((mul_le_of_le_one_right hx.1 (hy.2.trans hb.le)).trans_lt (hx.2.trans_lt hb))
lemma pole {x:ℝ} (hb:B < 1) (hx:x ∈ Icc 0 B) :
    Nice B (fun y => (1-x*y)⁻¹):=by
  refine ⟨fun _ hy => inv_pos.mpr (positiveDen hb hx hy),
    (continuousOn_const.sub (continuousOn_const.mul continuousOn_id)).inv₀
      (fun _ hy => (positiveDen hb hx hy).ne'),?_,convex_Icc _ _,?_⟩
  · intro a _ b hbc hab
    exact inv_anti₀ (positiveDen hb hx hbc) (sub_le_sub_left (mul_le_mul_of_nonneg_left hab hx.1) _)
  intro a ha b hbc u v hu hv uv
  have cv:ConvexOn ℝ (Ioi 0) (fun t:ℝ => t⁻¹):=by
    simpa using (convexOn_zpow (-1):ConvexOn ℝ (Ioi 0) (fun t:ℝ => t ^ (-1:ℤ)))
  have h:=cv.2 (positiveDen hb hx ha) (positiveDen hb hx hbc) hu hv uv
  simp only [smul_eq_mul] at h ⊢
  rw [show u*(1-x*a)+v*(1-x*b) = 1-x*(u*a+v*b) by linarith only [uv]] at h
  exact h
lemma Nice.quotient (hf:Nice B f) {x:ℝ} (hb:B < 1) (hx:x ∈ Icc 0 B) :
    Nice B (fun y => f y/(1-x*y)):=by
  simpa only [div_eq_mul_inv] using hf.times (pole hb hx)
lemma Nice.step (hf:Nice B f) {a b:ℝ} (ha:0 ≤ a) (hb:b ≤ B) (hle:a < b) :
    (∫ t in a..b,f t) ≤ (b-a)*(f a+f b)/2:=by
  have sub:Icc a b ⊆ Icc 0 B:=Icc_subset_Icc ha hb
  exact integral_le_trapezoid hle (hf.cvx.subset sub (convex_Icc _ _)) (hf.ct.mono sub)
end Tang.Small.Trap
namespace Tang.Small.Trap
abbrev Knot:=ℕ × ℕ
def unit:ℕ:=1000000000
def charge (j d:ℕ) (p:Knot):ℕ :=
  d*p.2*unit^2/(unit^2-j*p.1) + 1
def row (j:ℕ):Knot → List Knot → ℕ
  | _,[] => 1
  | p,q::qs => charge j (q.1-p.1) p + charge j (q.1-p.1) q + row j q qs
def path (b:ℕ):Knot → List Knot → Bool
  | p,[] => decide (0 < p.2) && decide (p.1 = b)
  | p,q::qs => decide (0 < p.2) && decide (p.1 < q.1) && path b q qs
def rowOK (h:ℕ) (a:Knot) (as':List Knot) (p:Knot):Bool :=
  decide (1000*row p.1 a as' ≤ 2*unit*h*p.2)
def accepted (b h:ℕ) (a:Knot) (as':List Knot):Bool :=
  decide (0 < b) && decide (b < unit) && decide (a.1 = 0) &&
    path b a as' && (a::as').all (rowOK h a as')
end Tang.Small.Trap
/-
# From a rational list of knots to a continuous Schur function
The function is a positive sum of Cauchy kernels,including a constant term.
The same knot weights occur twice in the trapezoid formula,once from each side.
-/
namespace Tang.Small.Trap
noncomputable def point (j:ℕ):ℝ:=(j:ℝ)/unit
noncomputable def leg (p:Knot) (x:ℝ):ℝ:=(p.2:ℝ)*(1-point p.1*x)⁻¹
noncomputable def graph:Knot → List Knot → ℝ → ℝ
  | _,[] => fun _ => 1
  | p,q::qs => fun x =>
      ((q.1-p.1:ℕ):ℝ)*(leg p x+leg q x) + graph q qs x
theorem scalePos:0 < (unit:ℝ):=by norm_num [unit]
variable {b j k:ℕ} {p q:Knot} {ps:List Knot}
lemma pmono (h:j ≤ k):point j ≤ point k :=
  div_le_div_of_nonneg_right (Nat.cast_le.mpr h) scalePos.le
lemma pstrict (h:j < k):point j < point k :=
  div_lt_div_of_pos_right (Nat.cast_lt.mpr h) scalePos
lemma phigh (h:b < unit):point b < 1 :=
  (div_lt_one scalePos).mpr (Nat.cast_lt.mpr h)
lemma pnonneg (j:ℕ):0 ≤ point j:=div_nonneg (Nat.cast_nonneg _) scalePos.le
lemma headInfo (h:path b p ps = true):0 < p.2 ∧ p.1 ≤ b:=by
  induction ps generalizing p with
  | nil =>
    simp only [path,Bool.and_eq_true,decide_eq_true_eq] at h
    exact ⟨h.1,h.2.le⟩
  | cons q qs ih =>
    simp only [path,Bool.and_eq_true,decide_eq_true_eq] at h
    exact ⟨h.1.1,h.1.2.le.trans (ih h.2).2⟩
lemma legNice (hb:b < unit) (h:0 < p.2 ∧ p.1 ≤ b):Nice (point b) (leg p) :=
  (Nice.constant _ (Nat.cast_pos.mpr h.1:(0:ℝ)<p.2)).times
    (pole (phigh hb) ⟨pnonneg _,pmono h.2⟩)
lemma graphNice (hb:b < unit) (h:path b p ps = true) :
    Nice (point b) (graph p ps):=by
  induction ps generalizing p with
  | nil => exact Nice.constant _ one_pos
  | cons q qs ih =>
    have left:=legNice hb (headInfo h)
    simp only [path,Bool.and_eq_true,decide_eq_true_eq] at h
    have right:=legNice hb (headInfo h.2)
    have d:(0:ℝ) < ((q.1-p.1:ℕ):ℝ):=Nat.cast_pos.mpr (Nat.sub_pos_of_lt h.1.2)
    exact ((Nice.constant _ d).times (left.plus right)).plus (ih h.2)
lemma chargeBound (d:ℕ) (hj:j < unit) (hp:p.1 < unit) :
    (d:ℝ)*leg p (point j) ≤ charge j d p:=by
  have lt:j*p.1 < unit^2:=by
    rw [sq]
    exact Nat.mul_lt_mul_of_lt_of_lt hj hp
  let w:=unit^2-j*p.1
  let v:=d*p.2*unit^2
  have wp:0 < w:=Nat.sub_pos_of_lt lt
  have h:v ≤ (v/w+1)*w:=by
    rw [Nat.add_mul,Nat.one_mul,Nat.mul_comm (v/w)]
    have:=Nat.div_add_mod v w
    have:=Nat.mod_lt v wp
    omega
  have u:(0:ℝ) < unit:=scalePos
  calc
    _ = (v:ℝ)/w:=by
      unfold leg point v w
      rw [Nat.cast_sub lt.le]
      push_cast
      field_simp
    _ ≤ _:=(div_le_iff₀ (Nat.cast_pos.mpr wp:(0:ℝ) < w)).mpr
      (show (v:ℝ) ≤ ((v/w+1:ℕ):ℝ)*w by exact_mod_cast h)
lemma rowBound (hb:b < unit) (h:path b p ps = true) (hj:j ≤ b) :
    graph p ps (point j) ≤ (row j p ps:ℝ):=by
  induction ps generalizing p with
  | nil => simp [graph,row]
  | cons q qs ih =>
    have hp:=(headInfo h).2.trans_lt hb
    simp only [path,Bool.and_eq_true,decide_eq_true_eq] at h
    have hq:=(headInfo h.2).2.trans_lt hb
    simp only [graph,row,Nat.cast_add,mul_add]
    exact add_le_add (add_le_add (chargeBound _ (hj.trans_lt hb) hp)
      (chargeBound _ (hj.trans_lt hb) hq)) (ih h.2)
end Tang.Small.Trap
namespace Tang.Small.Trap
variable {b h:ℕ} {M x:ℝ} {a p:Knot} {ps as':List Knot}
lemma rowAtNode (hb:b < unit) (hx:x ∈ Icc 0 (point b))
    (ha:path b a as' = true) (hp:p.1 ≤ b) (test:rowOK h a as' p = true) :
    graph a as' (point p.1)/(1-x*point p.1) ≤ 2*(unit:ℝ)*(h/1000:ℝ)*leg p x:=by
  have val:(1000:ℝ)*row p.1 a as' ≤ 2*(unit:ℝ)*h*p.2:=by
    unfold rowOK at test
    exact_mod_cast of_decide_eq_true test
  have h₁:graph a as' (point p.1) ≤ 2*(unit:ℝ)*(h/1000:ℝ)*p.2:=by
    exact (rowBound hb ha hp).trans (by linarith only [val])
  have h₂:=positiveDen (phigh hb) hx ⟨pnonneg _,pmono hp⟩
  refine (div_le_div_of_nonneg_right h₁ h₂.le).trans_eq ?_
  unfold leg
  rw [mul_comm x]
  ring
lemma sumSteps {f:ℝ → ℝ} (hf:Nice (point b) f) (hm:0 ≤ M)
    (hpath:path b p ps = true)
    (dom:∀ q ∈ p::ps,q.1 ≤ b → f (point q.1) ≤ 2*(unit:ℝ)*M*leg q x) :
    (∫ t in point p.1..point b,f t) ≤ M*graph p ps x:=by
  induction ps generalizing p with
  | nil =>
    simp only [path,Bool.and_eq_true,decide_eq_true_eq] at hpath
    simpa [graph,hpath.2] using hm
  | cons q qs ih =>
    have hp:=(headInfo hpath).2
    simp only [path,Bool.and_eq_true,decide_eq_true_eq] at hpath
    have hq:=(headInfo hpath.2).2
    have lt:=hpath.1.2
    have inc:=pstrict lt
    have endp:=pmono hq
    have dp:=dom p (by simp) hp
    have dq:=dom q (by simp) hq
    have step:(∫ t in point p.1..point q.1,f t) ≤
        M*(((q.1-p.1:ℕ):ℝ)*(leg p x+leg q x)):=by
      have est:=mul_le_mul_of_nonneg_left (add_le_add dp dq) (sub_nonneg.mpr inc.le)
      refine (hf.step (pnonneg _) endp inc).trans
        ((div_le_div_of_nonneg_right est (by norm_num:(0:ℝ) ≤ 2)).trans_eq ?_)
      rw [Nat.cast_sub lt.le]
      unfold point
      have:=scalePos
      field_simp
    have next:=ih hpath.2 (fun v hv => dom v (List.mem_cons_of_mem _ hv))
    have s:=hf.ct.mono (Icc_subset_Icc (pnonneg p.1) endp)
    have t:=hf.ct.mono (Icc_subset_Icc (pnonneg q.1) (le_refl _))
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (s.intervalIntegrable_of_Icc inc.le) (t.intervalIntegrable_of_Icc endp)]
    exact (add_le_add step next).trans_eq (by simp only [graph,mul_add])
theorem proved (b h:ℕ) (p:Knot) (ps:List Knot)
    (test:accepted b h p ps = true):∃ w,Weight ((b:ℝ)/unit) 0 ((h:ℝ)/1000) w:=by
  simp only [accepted,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at test
  obtain ⟨⟨⟨⟨bp,bh⟩,start⟩,ord⟩,rows⟩:=test
  have nice:=graphNice bh ord
  refine ⟨graph p ps,div_pos (Nat.cast_pos.mpr bp) scalePos,phigh bh,le_rfl,nice.ct,
    nice.pos,?_⟩
  intro x hx
  have q:=nice.quotient (phigh bh) hx
  have val:=sumSteps (x:=x) q (show 0 ≤ (h:ℝ)/1000 by positivity) ord
    (fun r hr hu => rowAtNode bh hx ord hu (rows r hr))
  have z:point p.1 = 0:=by simp [point,start]
  rw [z] at val
  simpa only [sample,zero_mul,add_zero,point] using val
end Tang.Small.Trap
namespace Tang.Small.Trap
set_option maxRecDepth 4096 in
set_option maxHeartbeats 6000000 in
theorem zero5:∃ w,Weight 0.99963 0 2.399 w:=by
  have h:=proved 999630000 2399
    (0,26591536) [(142277625,29543570),(278909311,33231982),(405111093,37796541),(517557607,43391248),
      (614579521,50183966),(695998409,58356057),(762745191,68101942),(816423277,79628471),
      (858928794,93153877),(892176755,108906127),(917934697,127120400),(937741775,148035439),
      (952885702,171888498),(964413612,198908560),(973159644,229307511),(979778300,263268916),
      (984777430,300934057),(988547843,342385035),(991388431,387624842),(993526734,436554591),
      (995135381,488948974),(996345002,544431529),(997254257,602453178),(997937549,662278483),
      (998450933,722987472),(998836600,783498526),(999126290,842621069),(999343871,899138621),
      (999507280,951913233),(999630000,1000000000)] (by decide +kernel)
  norm_num [unit] at h ⊢
  exact h
set_option maxRecDepth 4096 in
set_option maxHeartbeats 6000000 in
theorem disc5:∃ w,Weight 0.99932 0 2.306 w:=by
  have h:=proved 999320000 2306
    (0,36659353) [(73812039,38617413),(146824148,40816700),(218270702,43280504),(287451606,46033335),
      (353757828,49100881),(416689444,52509960),(475865434,56288472),(531025418,60465347),
      (582024389,65070492),(628821980,70134735),(671468075,75689768),(710086503,81768077),
      (744858332,88402869),(776005943,95627981),(803778679,103477781),(828440547,111987047),
      (850260127,121190822),(869502671,131124246),(886424212,141822365),(901267424,153319896),
      (914258948,165650966),(925607896,178848807),(935505273,192945405),(944124079,207971111),
      (951619894,223954192),(958131794,240920333),(963783465,258892068),(968684434,277888186),
      (972931325,297923029),(976609113,319005778),(979792323,341139633),(982546163,364320969),
      (984927575,388538420),(986986198,413771953),(988765242,439991917),(990302270,467158049),
      (991629901,495218540),(992776439,524109300),(993766414,553752968),(994621082,584058693),
      (995358842,614921546),(995995615,646222639),(996545173,677829648),(997019424,709597744),
      (997428656,741370705),(997781764,772983755),(998086428,804265542),(998349282,835041890),
      (998576056,865139789),(998771695,894391175),(998940468,922637630),(999086063,949735348),
      (999211658,975557602),(999320000,1000000000)] (by decide +kernel)
  norm_num [unit] at h ⊢
  exact h
set_option maxRecDepth 4096 in
set_option maxHeartbeats 6000000 in
theorem zero6:∃ w,Weight 0.9999 0 2.509 w:=by
  have h:=proved 999900000 2509
    (0,13884938) [(123164458,15218530),(242648071,16840960),(355197240,18801583),(458311630,21154953),
      (550406884,23960976),(630808479,27285107),(699617431,31198585),(757508864,35778702),
      (805519800,41109076),(844864100,47279917),(876792011,54388220),(902496249,62537893),
      (923057792,71839741),(939421393,82411292),(952391039,94376403),(962637428,107864598),
      (970711673,123010079),(977061425,139950336),(982047083,158824288),(985956814,179769845),
      (989019812,202920819),(991417619,228403086),(993293568,256329783),(994760549,286795652),
      (995907297,319870082),(996803462,355589314),(997503641,393946924),(998050601,434884052),
      (998477812,478277995),(998811455,523930978),(999072002,571559803),(999275454,620787157),
      (999434314,671137043),(999558351,722037298),(999655196,772830730),(999730807,822796208),
      (999789839,871185982),(999835927,917270344),(999871909,960388949),(999900000,1000000000)] (by decide +kernel)
  norm_num [unit] at h ⊢
  exact h
set_option maxRecDepth 4096 in
set_option maxHeartbeats 6000000 in
theorem disc67:∃ w,Weight 0.999753 0 2.409 w:=by
  have h:=proved 999753000 2409
    (0,22144790) [(56185428,23046027),(112017239,24031989),(167150664,25109108),(221258161,26284122),
      (274036903,27564068),(325215033,28956282),(374556436,30468399),(421863901,32108354),
      (466980671,33884377),(509790466,35804999),(550216165,37879045),(588217364,40115640),
      (623787099,42524208),(656947982,45114471),(687748009,47896450),(716256280,50880467),
      (742558791,54077142),(766754468,57497391),(788951527,61152427),(809264230,65053752),
      (827810080,69213157),(844707435,73642708),(860073558,78354743),(874023045,83361860),
      (886666617,88676896),(898110221,94312920),(908454397,100283202),(917793882,106601199),
      (926217390,113280519),(933807547,120334892),(940640953,127778133),(946788320,135624098),
      (952314695,143886640),(957279714,152579547),(961737905,161716497),(965738993,171310973),
      (969328227,181376203),(972546699,191925073),(975431661,202970031),(978016832,214523002),
      (980332690,226595266),(982406750,239197354),(984263823,252338901),(985926262,266028524),
      (987414189,280273688),(988745697,295080480),(989937053,310453538),(991002865,326395776),
      (991956248,342908241),(992808971,359989921),(993571588,377637479),(994253561,395845060),
      (994863373,414604149),(995408620,433903133),(995896109,453727302),(996331934,474058463),
      (996721551,494874771),(997069844,516150544),(997381185,537856136),(997659482,559957392),
      (997908237,582416273),(998130578,605189921),(998329306,628231361),(998506923,651488867),
      (998665670,674906916),(998807549,698425710),(998934350,721981721),(999047674,745508255),
      (999148952,768935835),(999239463,792192845),(999320351,815206558),(999392639,837904007),
      (999457241,860212717),(999514973,882061474),(999566565,903381976),(999612671,924110414),
      (999653873,944186667),(999690693,963557297),(999723596,982174686),(999753000,1000000000)] (by decide +kernel)
  norm_num [unit] at h ⊢
  exact h
set_option maxRecDepth 4096 in
set_option maxHeartbeats 6000000 in
theorem zero7:∃ w,Weight 0.999972 0 2.593 w:=by
  have h:=proved 999972000 2593
    (0,7395553) [(96051580,7942215),(190347037,8580531),(281256370,9322984),(367383053,10183191),
      (447638491,11175949),(521277043,12317289),(587893118,13624537),(647387955,15116389),
      (699916860,16812988),(745827837,18736015),(785600606,20908785),(819792162,23356349),
      (848992122,26105595),(873788815,29185352),(894745484,32626489),(912385120,36462015),
      (927182136,40727162),(939559110,45459468),(949887053,50698835),(958487963,56487580),
      (965638707,62870453),(971575562,69894640),(976498927,77609723),(980577921,86067603),
      (983954688,95322392),(986748290,105430219),(989058188,116449009),(990967281,128438184),
      (992544529,141458224),(993847217,155570230),(994922868,170835302),(995810864,187313768),
      (996543819,205064439),(997148714,224143358),(997647867,244602884),(998059721,266489938),
      (998399519,289844795),(998679847,314698683),(998911102,341072301),(999101866,368973047),
      (999259222,398392353),(999389017,429303247),(999496076,461657238),(999584380,495381170),
      (999657212,530373427),(999717284,566503704),(999766829,603606283),(999807693,641483992),
      (999841395,679901461),(999869192,718594691),(999892117,757264590),(999911025,795592918),
      (999926619,833241636),(999939480,869870865),(999950087,905149300),(999958835,938768845),
      (999966050,970460150),(999972000,1000000000)] (by decide +kernel)
  norm_num [unit] at h ⊢
  exact h
set_option maxRecDepth 4096 in
set_option maxHeartbeats 6000000 in
theorem disc7:∃ w,Weight 0.999939 0 2.526 w:=by
  have h:=proved 999939000 2526
    (0,11008515) [(51941978,11428101),(103604435,11884504),(154713834,12380384),(205008336,12918533),
      (254242998,13501873),(302194235,14133456),(348663395,14816470),(393479357,15554241),
      (436500105,16350230),(477613310,17208041),(516736008,18131424),(553813472,19124275),
      (588817430,20190639),(621743784,21334720),(652609982,22560875),(681452194,23873628),
      (708322410,25277669),(733285589,26777856),(756416929,28379227),(777799334,30086997),
      (797521112,31906566),(815673940,33843522),(832351102,35903647),(847645985,38092919),
      (861650847,40417515),(874455813,42883818),(886148090,45498414),(896811379,48268100),
      (906525446,51199882),(915365845,54300980),(923403749,57578824),(930705892,61041056),
      (937334581,64695530),(943347774,68550310),(948799209,72613664),(953738559,76894062),
      (958211627,81400171),(962260543,86140845),(965923983,91125125),(969237381,96362217),
      (972233150,101861490),(974940893,107632458),(977387612,113684765),(979597906,120028167),
      (981594162,126672518),(983396731,133627733),(985024100,140903777),(986493049,148510631),
      (987818796,156458253),(989015137,164756563),(990094569,173415384),(991068406,182444397),
      (991946889,191853117),(992739282,201650822),(993453964,211846525),(994098506,222448839),
      (994679755,233466045),(995203893,244905865),(995676506,256775497),(996102638,269081488),
      (996486844,281829679),(996833234,295025018),(997145520,308671619),(997427050,322772484),
      (997680846,337329515),(997909633,352343246),(998115872,367813001),(998301780,383736362),
      (998469358,400109340),(998620412,416926294),(998756568,434179340),(998879293,451858538),
      (998989912,469952044),(999089617,488445206),(999179485,507321266),(999260484,526560150),
      (999333491,546140055),(999399292,566035073),(999458598,586216953),(999512051,606654876),
      (999560227,627313927),(999603648,648157342),(999642783,669144747),(999678054,690232395),
      (999709843,711374782),(999738494,732523825),(999764315,753627575),(999787588,774635982),
      (999808562,795492937),(999827466,816145962),(999844503,836538619),(999859858,856617123),
      (999873697,876327767),(999886169,895617482),(999897410,914438272),(999907541,932742582),
      (999916671,950486220),(999924900,967632850),(999932316,984146450),(999939000,1000000000)] (by decide +kernel)
  norm_num [unit] at h ⊢
  exact h
end Tang.Small.Trap
open scoped Real Classical
namespace Tang.Small
theorem piScale {A L M:ℝ} (ha:0 ≤ A) (h:M*L < A*(2*3.1415)) :
    M*(L/(2*π)) < A:=by
  rw [← mul_div_assoc,div_lt_iff₀ (by positivity)]
  linarith only [h,mul_le_mul_of_nonneg_left Real.pi_gt_d4.le ha]
namespace PairData
variable {n:ℕ} {p:ℂ[X]} {a:Fin n → ℂ} {i j:Fin n}
variable {L b M A R:ℝ} {w:ℝ → ℝ}
theorem capLen (c:PairData p a i j L) {z:ℂ} (hz:‖p.eval z‖ < 1) :
    Erdos1041.length (frontier (region p z)) ≤ ENNReal.ofReal L :=
  (c.lengthCap z hz).trans (ENNReal.ofReal_le_ofReal c.realCap.le)
theorem capPos (c:PairData p a i j L):0 ≤ L :=
  ENNReal.toReal_nonneg.trans c.realCap.le
theorem unitFloor (c:PairData p a i j L) (hw:Weight b 0 M w) (hm:0 ≤ M)
    (tight:M*(L/(2*π)) < b^n):b^n ≤ ‖p.eval 0‖:=by
  rcases lt_or_ge ‖p.eval 0‖ 1 with h | h
  · obtain ⟨F,G,D,e⟩:=fullExists c.degPos c.adm h 0 (mem_connectedComponentIn h)
    exact D.rootBarrier c.degPos e a c.disk c.prod (c.capLen h) c.capPos hw hm tight
  exact (pow_le_one₀ hw.low.le hw.high.le).trans h
theorem rootNorm (c:PairData p a i j L) (k:Fin n):‖p.eval 0‖ ≤ ‖a k‖:=by
  rw [c.prod,eval_prod,norm_prod]
  simp only [eval_sub,eval_X,eval_C,zero_sub,norm_neg]
  exact oneFactor (fun _ => norm_nonneg _) c.disk k
theorem atBase (c:PairData p a i j L) (hw:Weight b 0 M w)
    (hm:0 ≤ M) (base:A ≤ ‖p.eval 0‖) (tight:M*(L/(2*π)) < A-R)
    {z:ℂ} (hz:‖z‖ ≤ R) (small:‖p.eval z‖ < 1) :
    ∃ v:Fin n → ℝ,(∀ k,b ≤ v k) ∧ (∀ k,a k ∉ region p z → v k = 1) ∧
      ‖p.eval z‖ = ∏ k,v k:=by
  obtain ⟨F,G,D,e⟩:=fullExists c.degPos c.adm small z (mem_connectedComponentIn small)
  refine ⟨fun k => ‖piece (region p z) G (a k) 0‖,?_,?_,?_⟩
  · intro k
    by_cases h:a k ∈ region p z
    · have lower:A-R ≤ ‖a k-z‖ :=
        by linarith only [norm_le_norm_sub_add (a k) z,hz,base,c.rootNorm k]
      have hg:b < ‖G (a k)‖:=by
        by_contra! bad
        have h₁:=D.slope c.degPos (c.capLen small) c.capPos hw hm bad
        have h₂:=congrArg norm (sub_smul_dslope F 0 (G (a k)))
        rw [sub_zero,norm_smul,D.fg h,e] at h₂
        have h₃:=mul_le_mul_of_nonneg_right bad (norm_nonneg (dslope F 0 (G (a k))))
        exact tight.not_ge (lower.trans (h₂.ge.trans (h₃.trans h₁)))
      simpa [piece,h,atom] using hg.le
    simpa [piece,h] using hw.high.le
  · intro k h
    simp [piece,h]
  · have hp:=D.product a c.prod 0 (mem_ball_self one_pos)
    rw [e] at hp
    rw [hp,norm_mul,(D.constantOuter a c.prod).1,one_mul,core,norm_prod]
theorem discFloor (c:PairData p a i j L) (hw:Weight b 0 M w)
    (hm:0 ≤ M) (base:A ≤ ‖p.eval 0‖) (tight:M*(L/(2*π)) < A-R)
    (z:ℂ) (hz:‖z‖ ≤ R):b^n ≤ ‖p.eval z‖:=by
  rcases lt_or_ge ‖p.eval z‖ 1 with small | large
  · obtain ⟨v,hv,_,e⟩:=c.atBase hw hm base tight hz small
    rw [e]
    simpa only [Finset.prod_const,Finset.card_univ,Fintype.card_fin] using
      Finset.prod_le_prod₀ (s:=Finset.univ) (fun (_:Fin n) _ => hw.low.le) (fun k _ => hv k)
  exact (pow_le_one₀ hw.low.le hw.high.le).trans large
theorem singleFloor (c:PairData p a i j L) (hw:Weight b 0 M w)
    (hm:0 ≤ M) (base:A ≤ ‖p.eval 0‖) (tight:M*(L/(2*π)) < A-R)
    (z:ℂ) (hz:‖z‖ ≤ R)
    (single:∀ k l,a k ∈ region p z → a l ∈ region p z → k = l) :
    b ≤ ‖p.eval z‖:=by
  rcases lt_or_ge ‖p.eval z‖ 1 with small | large
  · obtain ⟨v,hv,h1,e⟩:=c.atBase hw hm base tight hz small
    rw [e]
    by_cases some:∃ k,a k ∈ region p z
    · obtain ⟨k,hk⟩:=some
      rw [Finset.prod_eq_single_of_mem k (Finset.mem_univ _)
        (fun l _ ne => h1 l (fun hl => ne (single _ _ hl hk)))]
      exact hv k
    rw [Finset.prod_eq_one (fun k _ => h1 k (fun h => some ⟨k,h⟩))]
    exact hw.high.le
  exact hw.high.le.trans large
end PairData
end Tang.Small
open scoped Real ComplexConjugate
namespace Tang.Small
variable {n:ℕ} {p:ℂ[X]} {a:Fin n → ℂ} {R B:ℝ}
lemma reverseFactor {z x:ℂ} (hz:‖z‖ ≤ 1) (hx:‖x‖ ≤ 1) :
    ‖z-x‖ ≤ ‖1-conj x*z‖:=by
  have ht:=mul_nonneg
    (sub_nonneg.mpr (show ‖x‖^2 ≤ 1 from pow_le_one₀ (norm_nonneg _) hx))
    (sub_nonneg.mpr (show ‖z‖^2 ≤ 1 from pow_le_one₀ (norm_nonneg _) hz))
  rw [← atom_identity] at ht
  exact le_of_sq_le_sq (sub_nonneg.mp ht) (norm_nonneg _)
noncomputable def rev (a:Fin n → ℂ) (R:ℝ) (z:ℂ) :=
  ∏ i,(1-conj (a i)*((R:ℂ)*z))
lemma revAt:rev a R 0 = 1:=by simp [rev]
lemma revLower (e:p = ∏ i,(X-C (a i))) (ha:∀ i,‖a i‖ ≤ 1)
    (hr:R ∈ Ioo (0:ℝ) 1) (hh:∀ z:ℂ,‖z‖ ≤ R → B ≤ ‖p.eval z‖)
    (z:ℂ) (hz:z ∈ ball (0:ℂ) 1):B ≤ ‖rev a R z‖:=by
  have h:‖(R:ℂ)*z‖ ≤ R:=by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr.1]
    exact mul_le_of_le_one_right hr.1.le (mem_ball_zero_iff.mp hz).le
  refine (hh _ h).trans ?_
  rw [e,eval_prod,norm_prod,rev,norm_prod]
  simp only [eval_sub,eval_X,eval_C]
  exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun k _ =>
    reverseFactor (h.trans hr.2.le) (ha k))
lemma revDeriv (a:Fin n → ℂ) (R:ℝ) :
    HasDerivAt (rev a R) (-(conj (∑ i,a i)*(R:ℂ))) 0:=by
  have d (i:Fin n) (_:i ∈ Finset.univ):HasDerivAt (fun z:ℂ =>
      1-conj (a i)*((R:ℂ)*z)) (-(conj (a i)*(R:ℂ))) 0:=by
    simpa using (((hasDerivAt_id' (0:ℂ)).const_mul (R:ℂ)).const_mul
      (conj (a i))).const_sub 1
  unfold rev
  simpa [map_sum,Finset.sum_mul] using! HasDerivAt.fun_finsetProd d
lemma firstMoment (e:p = ∏ i,(X-C (a i))) (ha:∀ i,‖a i‖ ≤ 1)
    (hr:R ∈ Ioo (0:ℝ) 1) (hb:B ∈ Ioo (0:ℝ) 1)
    (hh:∀ z:ℂ,‖z‖ ≤ R → B ≤ ‖p.eval z‖) :
    R*‖∑ i,a i‖ ≤ 2*(B⁻¹-1):=by
  have ht:=revLower e ha hr hh
  have ne (z:ℂ) (hz:z ∈ ball (0:ℂ) 1):rev a R z ≠ 0 :=
    norm_pos_iff.mp (hb.1.trans_le (ht z hz))
  have hA:AnalyticOnNhd ℂ (rev a R) (ball 0 1):=by
    intro x _
    unfold rev
    apply Finset.analyticAt_fun_prod
    intro i _
    exact analyticAt_const.sub (analyticAt_const.mul (analyticAt_const.mul analyticAt_id))
  let f:=fun z => (rev a R z)⁻¹-1
  have hf:AnalyticOnNhd ℂ f (ball 0 1):=(hA.inv ne).sub analyticOnNhd_const
  have hf₀:f 0 = 0:=by simp [f,revAt]
  have hpos:0 < B⁻¹-1:=sub_pos.mpr (one_lt_inv₀ hb.1 |>.mpr hb.2)
  have bound:=Hull.diskReduce hf hf₀ hpos (by
    intro z hz
    have hp:=Complex.re_le_norm ((rev a R z)⁻¹)
    rw [norm_inv] at hp
    simp only [f,Complex.sub_re,Complex.one_re]
    exact sub_le_sub_right (hp.trans (inv_anti₀ hb.1 (ht z hz))) 1)
  have der:HasDerivAt f (conj (∑ i,a i)*(R:ℂ)) 0:=by
    simpa [revAt,f] using ((revDeriv a R).inv (ne _ (mem_ball_self one_pos))).sub_const (1:ℂ)
  rw [der.deriv,norm_mul,Complex.norm_conj,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr.1,
    mul_comm] at bound
  exact bound
end Tang.Small
namespace Tang.Small.PairData
variable {p:ℂ[X]}
section Five
variable {a:Fin 5 → ℂ} {i j:Fin 5}
lemma nearFive (c:PairData p a i j 2.61):0.998 ≤ ‖p.eval 0‖:=by
  obtain ⟨w,hw⟩:=Trap.zero5
  exact le_trans (by norm_num) (c.unitFloor hw (by norm_num) (piScale (by norm_num) (by norm_num)))
lemma sumFive (c:PairData p a i j 2.61):‖∑ k,a k‖ ≤ 0.171:=by
  obtain ⟨w,hw⟩:=Trap.disc5
  have low:=c.discFloor (R:=0.040) hw (by norm_num) c.nearFive
    (piScale (by norm_num) (by norm_num))
  have h:=firstMoment c.prod c.disk (by constructor <;> norm_num) (by constructor <;> norm_num) low
  norm_num at h
  linarith only [h]
end Five
section Six
variable {a:Fin 6 → ℂ} {i j:Fin 6}
lemma nearSix (c:PairData p a i j 2.5):0.999 ≤ ‖p.eval 0‖:=by
  obtain ⟨w,hw⟩:=Trap.zero6
  exact le_trans (by norm_num) (c.unitFloor hw (by norm_num) (piScale (by norm_num) (by norm_num)))
lemma sumSix (c:PairData p a i j 2.5):‖∑ k,a k‖ ≤ 0.075:=by
  obtain ⟨w,hw⟩:=Trap.disc67
  have low:=c.discFloor (R:=0.040) hw (by norm_num) c.nearSix
    (piScale (by norm_num) (by norm_num))
  have h:=firstMoment c.prod c.disk (by constructor <;> norm_num) (by constructor <;> norm_num) low
  norm_num at h
  linarith only [h]
end Six
section Seven
variable {a:Fin 7 → ℂ} {i j:Fin 7}
lemma nearSeven (c:PairData p a i j 2.422):0.9998 ≤ ‖p.eval 0‖:=by
  obtain ⟨w,hw⟩:=Trap.zero7
  exact le_trans (by norm_num) (c.unitFloor hw (by norm_num) (piScale (by norm_num) (by norm_num)))
lemma sumCoarse (c:PairData p a i j 2.422):‖∑ k,a k‖ ≤ 0.033:=by
  obtain ⟨w,hw⟩:=Trap.disc7
  have low:=c.discFloor (R:=0.026) hw (by norm_num) c.nearSeven
    (piScale (by norm_num) (by norm_num))
  have h:=firstMoment c.prod c.disk (by constructor <;> norm_num) (by constructor <;> norm_num) low
  norm_num at h
  linarith only [h]
end Seven
end Tang.Small.PairData
namespace Tang.Small
variable {n:ℕ} {p:ℂ[X]} {a:Fin n → ℂ} {s:Finset (Fin n)} {M:ℝ}
theorem finiteMean {f:Fin n → ℝ}
    (hf:∀ i ∈ s,0 ≤ f i) (hu:∑ i ∈ s,f i ≤ (s.card:ℝ)*M) :
    ∏ i ∈ s,f i ≤ M^s.card:=by
  by_cases em:s = ∅
  · simp [em]
  have hc:0 < (s.card:ℝ) :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr (Finset.ne_empty_iff_nonempty.mp em))
  have h:=Real.geom_mean_le_arith_mean_weighted s (fun _ => (s.card:ℝ)⁻¹) f
    (fun _ _ => inv_nonneg.mpr hc.le) (by simp [hc.ne']) hf
  rw [Real.finsetProd_rpow s f hf,← Finset.mul_sum,← div_eq_inv_mul] at h
  have t:=h.trans ((div_le_iff₀ hc).mpr (by rw [mul_comm M]; exact hu))
  have low:=Finset.prod_nonneg hf
  have upper:=Real.rpow_le_rpow (Real.rpow_nonneg low _) t hc.le
  rwa [Real.rpow_inv_rpow low hc.ne',Real.rpow_natCast] at upper
theorem sumDists (a:Fin n → ℂ) (ha:∀ k,‖a k‖ ≤ 1)
    (s:Finset (Fin n)) (z:ℂ) :
    ∑ k ∈ s,‖z-a k‖^2 ≤
      (s.card:ℝ)*(1+‖z‖^2) - 2*(z*conj (∑ k ∈ s,a k)).re:=by
  calc
    _ ≤ ∑ k ∈ s,(1+‖z‖^2-2*(z*conj (a k)).re):=by
      apply Finset.sum_le_sum
      intro k _
      rw [Complex.sq_norm,Complex.normSq_sub,← Complex.sq_norm,← Complex.sq_norm]
      linarith only [show ‖a k‖^2 ≤ 1 from pow_le_one₀ (norm_nonneg _) (ha k)]
    _ = _:=by
      rw [Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,← Finset.mul_sum,
        ← Complex.re_sum,← Finset.mul_sum,← map_sum]
theorem distProduct (a:Fin n → ℂ) (ha:∀ k,‖a k‖ ≤ 1)
    (s:Finset (Fin n)) (z:ℂ)
    (bound:(s.card:ℝ)*(1+‖z‖^2) - 2*(z*conj (∑ k ∈ s,a k)).re ≤ s.card*M) :
    (∏ k ∈ s,‖z-a k‖)^2 ≤ M^s.card:=by
  rw [← Finset.prod_pow]
  exact finiteMean (fun _ _ => sq_nonneg _) ((sumDists a ha s z).trans bound)
theorem opposite (e:p = ∏ i,(X-C (a i))) (z:ℂ) :
    ‖p.eval z‖ * ‖p.eval (-z)‖ = ∏ i,‖z^2-(a i)^2‖:=by
  rw [← norm_mul,e,eval_prod,eval_prod,← Finset.prod_mul_distrib,norm_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp only [eval_sub,eval_X,eval_C]
  rw [show (z-a i)*(-z-a i) = -(z^2-(a i)^2) by ring,norm_neg]
theorem alignSquare {v:ℂ} (hv:0 < ‖v‖) {R:ℝ} (hr:0 ≤ R) :
    ∃ z:ℂ,‖z‖ = R ∧ (z^2*conj v).re = R^2*‖v‖:=by
  obtain ⟨q,hq⟩:=IsAlgClosed.exists_pow_nat_eq (v/(‖v‖:ℂ)) (by decide:0 < 2)
  have eq:‖q‖^2 = 1:=by
    rw [← norm_pow,hq,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_norm,div_self hv.ne']
  have normq:‖q‖ = 1:=(pow_eq_one_iff_of_nonneg (norm_nonneg _) (by decide:2 ≠ 0)).mp eq
  refine ⟨R*q,by rw [norm_mul,normq,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hr],?_⟩
  have inv:v/(‖v‖:ℂ) * conj v = (‖v‖:ℂ):=by
    rw [div_mul_eq_mul_div,Complex.mul_conj,Complex.normSq_eq_norm_sq]
    push_cast
    field_simp
  rw [mul_pow,hq,mul_assoc,inv,← Complex.ofReal_pow,Complex.re_ofReal_mul,Complex.ofReal_re]
theorem secondSeven {a:Fin 7 → ℂ} (e:p = ∏ i,(X-C (a i))) (ha:∀ i,‖a i‖ ≤ 1)
    (low:∀ z:ℂ,‖z‖ ≤ 0.071 → 0.999753 ≤ ‖p.eval z‖) :
    ‖∑ i,(a i)^2‖ ≤ 0.117:=by
  by_contra! gt
  obtain ⟨z,hz,align⟩:=alignSquare (show 0 < ‖∑ i,(a i)^2‖ by linarith only [gt])
    (by norm_num:(0:ℝ) ≤ 0.071)
  have h:=distProduct (M:=0.999858) (fun i => (a i)^2)
    (fun i => by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (ha i))
    Finset.univ (z^2) (by
      rw [Finset.card_univ,Fintype.card_fin,norm_pow,hz,align]
      norm_num
      linarith only [gt])
  rw [← opposite e,Finset.card_univ,Fintype.card_fin] at h
  have l:=mul_le_mul (low z hz.le) (low (-z) (by rw [norm_neg,hz]))
    (by norm_num) (norm_nonneg _)
  have bad:=(pow_le_pow_left₀ (by norm_num) l 2).trans h
  norm_num at bad
end Tang.Small
namespace Tang.Small
open Hull
theorem triangleWidth (x y z r:ℝ) (hr:0 ≤ r) :
    (|x-y|+|x-z|+|y-z|)/2+r ≤
      max z (max x y+r) + max (-z) (max (-x) (-y)+r):=by
  simp only [abs_eq_max_neg]
  grind
theorem triangleCapsule {p:ℂ[X]} {U:Set ℂ} {F G:ℂ → ℂ} {L r:ℝ} {x y z:ℂ}
    (C:Full p U F G) (hp:0 < p.natDegree)
    (hl:Erdos1041.length (frontier U) ≤ ENNReal.ofReal L) (hL:0 ≤ L)
    (hr:0 ≤ r) (hx:closedBall x r ⊆ U) (hy:closedBall y r ⊆ U) (hz:z ∈ U) :
    ‖x-y‖+‖x-z‖+‖y-z‖+π*r ≤ L:=by
  have H:Continuous (fun t => max (pr t z) (max (pr t x) (pr t y)+r)) :=
    (pc z).max (((pc x).max (pc y)).add continuous_const)
  have k₀:Continuous (fun t => |pr t (x-y)|+|pr t (x-z)|) :=
    (pc (x-y)).abs.add (pc (x-z)).abs
  have k:Continuous (fun t => |pr t (x-y)|+|pr t (x-z)|+|pr t (y-z)|) :=
    k₀.add (pc (y-z)).abs
  have W:Continuous (fun t =>
      (|pr t (x-y)|+|pr t (x-z)|+|pr t (y-z)|)/2+r):=(k.div_const _).add continuous_const
  have hw:=widthBound C hp hl hL H W (by
    intro t
    rcases le_total (pr t z) (max (pr t x) (pr t y)+r) with h|h
    · rw [max_eq_right h]
      exact diskTop t hr hx hy
    · exact ⟨z,hz,max_le le_rfl h⟩) (by
      intro t
      rw [ps,ps,ps,← pd,← pd,← pd]
      exact triangleWidth _ _ _ _ hr)
  rw [intervalIntegral.integral_add ((k.div_const _).intervalIntegrable _ _) intervalIntegrable_const,
    intervalIntegral.integral_div,intervalIntegral.integral_add
      (k₀.intervalIntegrable _ _) ((pc _).abs.intervalIntegrable _ _),
    intervalIntegral.integral_add ((pc _).abs.intervalIntegrable _ _) ((pc _).abs.intervalIntegrable _ _),
    pa,pa,pa,intervalIntegral.integral_const,sub_zero,smul_eq_mul] at hw
  linarith only [hw]
end Tang.Small
namespace Tang.Small.PairData
variable {p:ℂ[X]}
theorem tailSum {n:ℕ} {a:Fin n → ℂ} {i j:Fin n} {L:ℝ}
    (c:PairData p a i j L) :
    ∑ k ∈ (Finset.univ.erase i).erase j,a k = (∑ k,a k) - a i - a j:=by
  rw [← Finset.add_sum_erase Finset.univ a (Finset.mem_univ i),
    ← Finset.add_sum_erase (Finset.univ.erase i) a (Finset.mem_erase.mpr ⟨c.ne,Finset.mem_univ _⟩)]
  abel
variable {a:Fin 7 → ℂ} {i j:Fin 7}
lemma smallDiskSeven (c:PairData p a i j 2.422)
    {r:ℝ} (hr:0 ≤ r) (h:3.14*r+‖a i-a j‖ = 0.57) :
    closedBall (a i) r ⊆ region p (a i):=by
  have ru:r ≤ 0.19:=by linarith only [h,norm_nonneg (a i-a j)]
  have t:r*(r+‖a i-a j‖) ≤ 0.038:=by
    rw [show ‖a i-a j‖ = 0.57-3.14*r by linarith only [h]]
    linarith only [sq_nonneg (r-57/428)]
  apply joinBall (inOwn c.prod i) (mem_closedBall_self hr)
  intro z hz
  have zi:‖z-a i‖ ≤ r:=by simpa only [mem_closedBall,dist_eq_norm] using hz
  have zj:‖z-a j‖ ≤ r+‖a i-a j‖ :=
    (norm_sub_le_norm_sub_add_norm_sub z (a i) (a j)).trans (by gcongr)
  have zu:‖z‖ ≤ 1.19:=by
    linarith only [norm_le_norm_sub_add z (a i),c.disk i,zi,ru]
  let s:=(Finset.univ.erase i).erase j
  have bound:‖∑ k ∈ s,a k‖ ≤ 2.033:=by
    unfold s
    rw [c.tailSum]
    refine (norm_sub_le _ _).trans ?_
    linarith only [norm_sub_le (∑ k,a k) (a i),c.disk i,c.disk j,c.sumCoarse]
  have low:-(1.19*2.033) ≤ (z*conj (∑ k ∈ s,a k)).re:=by
    apply neg_le.mpr
    refine (neg_le_abs _).trans ((Complex.abs_re_le_norm _).trans ?_)
    rw [norm_mul,Complex.norm_conj]
    gcongr
  have hsize:s.card = 5:=c.size
  have hprod:=distProduct (M:=3.4) a c.disk s z (by
    rw [hsize,Nat.cast_ofNat]
    linarith only [low,pow_le_pow_left₀ (norm_nonneg _) zu 2])
  rw [hsize] at hprod
  have hpair:‖z-a i‖ * ‖z-a j‖ ≤ 0.038:=(mul_le_mul zi zj (norm_nonneg _) hr).trans t
  rw [c.atPoint z]
  apply lt_of_pow_lt_pow_left₀ 2 (by norm_num)
  rw [mul_pow]
  exact lt_of_le_of_lt
    (mul_le_mul (pow_le_pow_left₀ (by positivity) hpair 2) hprod (sq_nonneg _) (by positivity))
    (by norm_num)
theorem isolated (c:PairData p a i j 2.422)
    {z:ℂ} (hz:‖z‖ ≤ 0.071) (hz':z ∈ region p (a i)):False:=by
  have hi:‖p.eval (a i)‖ < 1:=by simp [atRoot c.prod i]
  obtain ⟨F,G,B,_⟩:=fullExists c.degPos c.adm hi (a i) (inOwn c.prod i)
  have block {r:ℝ} (hr:0 ≤ r) (hd:0.57 ≤ 3.14*r+‖a i-a j‖)
      (ha:closedBall (a i) r ⊆ region p (a i))
      (hb:closedBall (a j) r ⊆ region p (a i)):False:=by
    have e:=triangleCapsule B c.degPos (c.capLen hi) c.capPos hr ha hb hz'
    linarith only [e,hz,hd,hr,mul_le_mul_of_nonneg_right Real.pi_gt_d4.le hr,
      c.nearSeven,c.rootNorm i,c.rootNorm j,norm_le_norm_sub_add (a i) z,norm_le_norm_sub_add (a j) z]
  rcases le_total 0.57 ‖a i-a j‖ with far | near
  · exact block (r:=0) le_rfl (by linarith only [far])
      (by simpa using inOwn c.prod i) (by simpa using c.joins)
  let r:=(0.57-‖a i-a j‖)/3.14
  have hr:0 ≤ r:=div_nonneg (sub_nonneg.mpr near) (by norm_num)
  have h:3.14*r+‖a i-a j‖ = 0.57:=by unfold r; ring
  have t:=c.flip.smallDiskSeven hr (by rw [norm_sub_rev]; exact h)
  rw [show region p (a j) = region p (a i) from (connectedComponentIn_eq c.joins).symm] at t
  exact block hr h.ge (c.smallDiskSeven hr h) t
lemma onlyOne (c:PairData p a i j 2.422)
    {z:ℂ} (hz:‖z‖ ≤ 0.071)
    (k l:Fin 7) (hk:a k ∈ region p z) (hl:a l ∈ region p z):k = l:=by
  by_contra ne
  have he:region p z = region p (a k):=connectedComponentIn_eq hk
  have hz0:z ∈ region p z:=mem_connectedComponentIn (connectedComponentIn_nonempty_iff.mp ⟨_,hk⟩)
  have q:PairData p a k l 2.422 :=
    ⟨c.deg,c.disk,c.prod,Ne.symm ne,he ▸ hl,c.short⟩
  exact q.isolated hz (he ▸ hz0)
lemma sumSeven (c:PairData p a i j 2.422):‖∑ k,a k‖ ≤ 0.0047:=by
  obtain ⟨w,hw⟩:=Trap.disc7
  have low (z:ℂ) (hz:‖z‖ ≤ 0.026):0.999939 ≤ ‖p.eval z‖ :=
    c.singleFloor hw (by norm_num) c.nearSeven (piScale (by norm_num) (by norm_num))
      z hz (c.onlyOne (hz.trans (by norm_num)))
  have h:=firstMoment c.prod c.disk (by constructor <;> norm_num) (by constructor <;> norm_num) low
  norm_num at h
  linarith only [h]
lemma squaresSeven (c:PairData p a i j 2.422):‖∑ k,(a k)^2‖ ≤ 0.117:=by
  obtain ⟨w,hw⟩:=Trap.disc67
  apply secondSeven c.prod c.disk
  intro z hz
  exact c.singleFloor hw (by norm_num) c.nearSeven (piScale (by norm_num) (by norm_num))
    z hz (c.onlyOne hz)
end Tang.Small.PairData
namespace Tang.Small.Guard
def scale:ℕ:=100000
def circle:ℕ:=48612265
structure Rule where
  n:ℕ
  radius:ℕ
  moment:ℕ
  gap:ℕ
  length:ℕ
def five:Rule:=⟨5,99800,17100,150,261000⟩
def six:Rule:=⟨6,99900,7500,75,250000⟩
def seven:Rule:=⟨7,99980,470,15,242200⟩
structure Probe where
  xp:ℕ
  xm:ℕ
  yp:ℕ
  ym:ℕ
  t:ℕ
  c:ℕ
  s:ℕ
  steps:ℕ
  cuts:ℕ
def sharper (n m p x v:ℕ):Bool :=
  let w:=min v (m*x/2)
  let s:=m*x-w
  let t:=x^2+w
  let d:=5*w*(30*s^2+21*s*t+t^2)
  let e:=s*(30*s^2+36*s*t+9*t^2)
  decide (n = 7) && decide (0 < w) && decide (d < 16*e) &&
    decide (p*s^5*(16*e+d)^8 < scale^(2*n)*x^5*(16*e-d)^8)
def test (A:Rule) (l u:ℕ) (g:Probe) (v w:ℕ):Bool :=
  let y:=l-A.gap
  let p:=(A.radius^2-u^2).sqrt
  let P:=(scale^2-l^2).sqrt + 1
  let a:=p+g.xp*v-(A.gap+g.xm*w)
  let b:=P+A.gap+g.xp*w-g.xm*v
  let B:=max (u+g.yp*w-g.ym*v) (g.ym*w-(y+g.yp*v))
  let D:=max (y+g.yp*v-g.ym*w) (g.ym*v-(u+g.yp*w))
  let H:=b^2+B^2
  let h:=a^2+D^2
  let r:=H.sqrt+1
  let C:=P*b
  let c:=p*a
  let m:=scale^2+H+(4*C+2*A.moment*r)/(A.n-2)+1
  let pair:=((g.xp+g.xm)^2+(g.yp+g.ym)^2)*w^2 *
    ((2*A.gap+(g.xp+g.xm)*w)^2 +
      (max (2*u+g.yp*w-g.ym*v) (g.ym*w-(2*y+g.yp*v)))^2)
  let X:=((10*scale+2*A.moment)*r-4*c)/5+1
  let V:=(20*34400000000*h - 40*(C^2+(A.gap*b+u*B)^2) - 4*(2*C+A.moment*r)^2)/25
  decide (A.gap+g.xm*w ≤ p+g.xp*v) &&
    (decide (pair*m^(A.n-2) < scale^(2*A.n)) || sharper A.n m pair X V)
def inc (d i:ℕ) :=
  let x:=i%10
  let z:=i/10
  if x<7 then d-x else if x=7 then d-(7+z%50) else
    if x=8 then d-(57+z%1000) else z%100000
def nextCode (i:ℕ) :=
  let x:=i%10
  if x<7 then i/10 else if x=7 then i/500 else if x=8 then i/10000 else i/1000000
def segment (A:Rule) (l u:ℕ) (g:Probe):ℕ → ℕ → ℕ → ℕ → Bool
  | 0,v,_,_ => test A l u g v g.t
  | k+1,v,code,d => test A l u g v (v+inc d code) &&
      segment A l u g k (v+inc d code) (nextCode code) (inc d code)
def admissible (A:Rule) (l u:ℕ):ℕ → List Probe → Bool
  | c,[] => decide (c = 2*circle)
  | c,g::gs => decide (c ≤ g.c) && decide (g.c ≤ 2*circle) &&
      decide (g.c^2+g.s^2 = 2*circle*g.c) &&
      segment A l u g g.steps 0 g.cuts 0 && admissible A l u g.c gs
def gain:ℕ → ℕ → List Probe → ℕ
  | _,_,[] => 0
  | c,s,g::gs =>
    g.t*(g.xp*g.s+g.xm*s+g.yp*g.c+g.ym*c)+gain g.c g.s gs
def loss:ℕ → ℕ → List Probe → ℕ
  | _,_,[] => 0
  | c,s,g::gs =>
    g.t*(g.xm*g.s+g.xp*s+g.ym*g.c+g.yp*c)+loss g.c g.s gs
def band (A:Rule) (l u:ℕ) (gs:List Probe):Bool :=
  decide (u ≤ A.radius) && admissible A l u 0 gs &&
    decide (A.length*circle + 2*loss 0 0 gs ≤ 4*(l-A.gap)*circle + 2*gain 0 0 gs)
def runBands (A:Rule) (top:ℕ):ℕ → List (ℕ × List Probe) → Bool
  | l,[] => decide (top ≤ l)
  | l,(u,gs)::tail => band A l u gs && runBands A top u tail
def Checked (A:Rule) (l u:ℕ):Prop:=∃ rows,runBands A u l rows = true
end Tang.Small.Guard
namespace Tang.Small.Guard
set_option maxRecDepth 4096 in
set_option maxHeartbeats 6000000 in
theorem fivePart0:Checked five 0 65250:=by
  exact ⟨[
    (8156,[
      ⟨6,0,0,1,5073,908905,9356375,1,49379⟩,
      ⟨6,0,1,0,4751,4333905,20064375,0,0⟩,
      ⟨2,0,1,0,12497,8938090,28091140,0,0⟩,
      ⟨6,0,5,0,3547,16443261,36445953,0,0⟩,
      ⟨1,0,2,0,12663,26595378,43340616,0,0⟩,
      ⟨1,0,6,0,4878,36884264,47176332,0,0⟩,
      ⟨0,1,6,0,5299,47526093,48600129,1,50849⟩,
      ⟨0,1,2,0,16024,59127781,47461313,3,2279017279140669⟩,
      ⟨0,6,5,0,5622,68531437,44343871,4,14286748010119042289⟩,
      ⟨0,2,1,0,22797,75327993,40613079,6,105834789848017189046399153459⟩,
      ⟨0,6,1,0,10673,80964914,36283032,11,59043639170228078818884278010689021929059779⟩,
      ⟨0,1,0,0,75998,97224530,0,21,893351709686913947008802980568094814782278347854288818030809046609076469144869376349⟩]),
    (12234,[
      ⟨1,0,0,0,27087,6991648,25117256,0,0⟩,
      ⟨5,0,6,0,3141,34318314,46463268,0,0⟩,
      ⟨0,1,2,0,14004,70769362,43269104,1,127489⟩,
      ⟨0,1,0,0,68655,97224530,0,8,328852488648028269043889073379140139357679⟩]),
    (16312,[
      ⟨2,0,1,0,10071,18422577,38101641,0,0⟩,
      ⟨1,0,6,0,3832,54728365,48225985,0,0⟩,
      ⟨0,2,1,0,17922,79316530,37688200,2,37789129519⟩,
      ⟨0,6,0,1,12130,97224530,0,10,16896701780528110822084528013729024629055109⟩]),
    (20390,[
      ⟨1,0,0,0,22671,8265641,27116457,0,0⟩,
      ⟨2,0,3,0,5639,36646169,47116503,0,0⟩,
      ⟨0,1,2,0,11342,73729521,41620617,1,105509⟩,
      ⟨0,6,0,1,11272,97224530,0,9,457016805081088213842989568023329050649⟩]),
    (24468,[
      ⟨6,0,5,0,2407,27113266,43599832,0,0⟩,
      ⟨0,1,6,0,3478,60340266,47176332,0,0⟩,
      ⟨0,2,1,0,14531,82022432,35311656,2,29319108059⟩,
      ⟨0,3,0,1,22934,97224530,0,11,1580348064811281848302850889028028359046479089489⟩]),
    (28546,[
      ⟨1,0,0,0,18738,7923496,26600308,0,0⟩,
      ⟨2,0,3,0,4734,37401125,47301825,0,0⟩,
      ⟨0,1,2,0,9332,77499090,39098640,1,89109⟩,
      ⟨0,3,0,1,20939,97224530,0,10,308059810181658270844687828025849041649081269⟩]),
    (32625,[
      ⟨1,0,0,0,17236,8938090,28091140,0,0⟩,
      ⟨1,0,2,0,7140,50452609,48577417,0,0⟩,
      ⟨0,3,2,0,6639,84243250,33069400,1,55189⟩,
      ⟨0,2,0,1,30168,97224530,0,11,598092813681988286841886318026989037659056709105289⟩]),
    (36703,[
      ⟨2,0,1,0,6516,21109465,40084265,0,0⟩,
      ⟨0,0,1,0,15442,58375144,47621828,0,0⟩,
      ⟨0,3,2,0,5901,84554546,32730792,1,51279⟩,
      ⟨0,2,0,1,26139,97224530,0,10,618096814282128319850188498031209048579096429⟩]),
    (40781,[
      ⟨1,0,0,0,14349,14341829,34477377,0,0⟩,
      ⟨0,0,1,0,14282,59283250,47426600,0,0⟩,
      ⟨0,3,2,0,5349,87805354,28758548,1,47959⟩,
      ⟨0,3,0,2,15572,97224530,0,11,49701280288052808781438239843389158027359055399⟩]),
    (48937,[
      ⟨6,0,1,0,2194,5918261,23245953,0,0⟩,
      ⟨6,0,5,0,1646,17587688,37424964,0,0⟩,
      ⟨1,0,2,0,5803,35596405,46837375,0,0⟩,
      ⟨0,1,6,0,2309,61628125,46837375,1,22809⟩,
      ⟨0,6,5,0,2175,82022432,35311656,2,2739018819⟩,
      ⟨0,6,1,0,3476,91838250,22241100,3,4028006329026509⟩,
      ⟨0,6,0,1,4127,96315625,9356375,4,13984768008659027529⟩,
      ⟨0,2,0,1,13274,97224530,0,7,418120826985908013849028619075049⟩]),
    (65250,[
      ⟨1,0,0,0,10090,6780722,24764376,0,0⟩,
      ⟨2,0,3,0,2672,49943858,48594024,0,0⟩,
      ⟨0,6,5,0,1519,86037229,31024577,1,14569⟩,
      ⟨0,6,1,0,2254,97224530,0,1,20089⟩])
  ],by decide +kernel⟩
end Tang.Small.Guard
namespace Tang.Small.Guard
set_option maxRecDepth 4096 in
set_option maxHeartbeats 6000000 in
theorem sixPart0:Checked six 0 40038:=by
  exact ⟨[
    (1953,[
      ⟨6,0,1,0,4087,11456640,31346640,0,0⟩,
      ⟨1,0,6,0,4617,49032104,48610452,0,0⟩,
      ⟨0,6,5,0,5476,73907496,41512692,3,6818010859039749⟩,
      ⟨0,1,0,0,77751,97224530,0,25,45810417804547345694897700780198035805680838120817282478359853788408035529050159076889135809327029⟩]),
    (3906,[
      ⟨1,0,0,0,24741,5012433,21498999,0,0⟩,
      ⟨5,0,6,0,3111,32515713,45869961,0,0⟩,
      ⟨0,1,2,0,14618,61628125,46837375,2,17899127779⟩,
      ⟨0,2,1,0,21372,75035125,40804225,4,8589019219046109136319⟩,
      ⟨0,1,0,0,75716,97224530,0,22,554484595443895700680178034805480828119817182468359853788418034939049559076249134929323559⟩]),
    (5859,[
      ⟨6,0,1,0,3904,9472000,28830400,0,0⟩,
      ⟨1,0,2,0,10629,36153472,46988624,0,0⟩,
      ⟨0,1,2,0,13875,61177576,46960252,2,16719120659⟩,
      ⟨0,2,1,0,20495,74478632,41159244,5,37789568018009043979130899⟩,
      ⟨0,1,0,0,73565,97224530,0,22,491796594692392700280158031805180808116816982448358853688408034059048679075289133519317959⟩]),
    (7812,[
      ⟨6,0,0,1,4063,1743625,12902825,1,39569⟩,
      ⟨3,0,1,0,7102,10383865,30029015,0,0⟩,
      ⟨2,0,3,0,6171,26595378,43340616,0,0⟩,
      ⟨0,0,1,0,24781,43324840,48323860,0,0⟩,
      ⟨0,1,2,0,13123,60730849,47077513,2,15579113939⟩,
      ⟨0,2,1,0,19531,74088040,41402140,5,34789058016829041799125219⟩,
      ⟨0,1,0,0,70858,96148000,10173800,22,16764804672019389870108025804780758112816582408354853488378032929047509073989131559310389⟩,
      ⟨0,6,0,1,12247,97224530,0,22,67511824508705851709684418967016804881008200840689328022989051339⟩]),
    (9765,[
      ⟨1,0,0,0,22859,4575272,20588724,0,0⟩,
      ⟨3,0,2,0,5807,13701137,33828471,0,0⟩,
      ⟨2,0,3,0,5845,26825000,43456500,0,0⟩,
      ⟨0,0,1,0,23385,43324840,48323860,0,0⟩,
      ⟨0,1,2,0,12370,60578361,47116503,2,14479107649⟩,
      ⟨0,2,1,0,18491,73653125,41666625,5,31888528015659039579119409⟩,
      ⟨0,1,0,0,67709,91306269,23245953,19,234369089170048019803980688105815882338349852888318031579046069072329128979301049⟩,
      ⟨0,6,0,1,12411,97224530,0,26,21811089877058961987414210936923977017804981028200840289098022929049779⟩]),
    (11718,[
      ⟨1,0,0,0,21842,7871905,26521225,0,0⟩,
      ⟨2,0,3,0,5527,27113266,43599832,0,0⟩,
      ⟨0,0,1,0,22037,43535336,48346428,0,0⟩,
      ⟨0,1,2,0,11634,60578361,47116503,2,13439101769⟩,
      ⟨0,2,1,0,17409,73376641,41831543,5,28987978014499037299113609⟩,
      ⟨0,1,0,0,64232,85962272,31114776,15,467011803080588095814882248338851888218030019044349070279125719290219⟩,
      ⟨0,6,0,1,12432,97224530,0,27,10909890631869246540112727335939423997017804881018198839588848022709047959⟩]),
    (13671,[
      ⟨6,0,0,1,3611,3223625,17407575,1,34759⟩,
      ⟨2,0,1,0,8505,17817165,37614015,0,0⟩,
      ⟨1,0,6,0,3290,41274221,48055233,0,0⟩,
      ⟨0,1,2,0,10957,60578361,47116503,2,12459096319⟩,
      ⟨0,2,1,0,16358,76440049,39859337,4,7418013349035009107909⟩,
      ⟨0,6,0,1,12296,97224530,0,28,2181000650443465212143665460936923987017804881008195838888528022309045959⟩]),
    (15625,[
      ⟨1,0,0,0,19821,4976690,21426360,0,0⟩,
      ⟨3,0,2,0,4976,14085493,34220671,0,0⟩,
      ⟨2,0,3,0,4984,27475349,43776513,0,0⟩,
      ⟨0,0,1,0,19767,46195240,48552140,0,0⟩,
      ⟨0,2,3,0,6817,60578361,47116503,2,9329057439⟩,
      ⟨0,3,2,0,8664,74908189,40886143,4,3148005589017349061629⟩,
      ⟨0,6,0,1,11930,97224530,0,29,597331277350619246462143664835939423977017804780998191837788138021709043829⟩]),
    (17578,[
      ⟨3,0,0,1,6756,908905,9356375,2,5899061189⟩,
      ⟨1,0,0,0,18943,4126240,19599640,0,0⟩,
      ⟨2,0,1,0,7760,11517597,31418751,0,0⟩,
      ⟨5,0,6,0,2192,23571405,41666625,0,0⟩,
      ⟨1,0,6,0,2991,36884264,47176332,0,0⟩,
      ⟨0,1,6,0,3252,50777753,48564009,1,31199⟩,
      ⟨0,5,6,0,3158,63980672,46119024,3,3268004839025559⟩,
      ⟨0,2,1,0,14533,73154965,41961985,6,43820386298011109030469097159⟩,
      ⟨0,1,0,0,53959,78548965,38300735,16,171794139970218053810181738281845387438024199037439061369111439252489⟩,
      ⟨0,6,0,1,11437,97224530,0,36,98741330295258267611433961987414834689418977016804680968185836287688020899041659⟩]),
    (18554,[
      ⟨1,0,0,0,18186,7923496,26600308,0,0⟩,
      ⟨2,0,3,0,4589,35596405,46837375,0,0⟩,
      ⟨0,1,2,0,9466,61515090,46868640,1,84719⟩,
      ⟨0,2,1,0,13891,74908189,40886143,3,10669029549094959⟩,
      ⟨0,6,0,1,11135,97224530,0,21,26862337996461987414835936918977015804680958182835287478020559040709⟩]),
    (19531,[
      ⟨1,0,0,0,17827,7871905,26521225,0,0⟩,
      ⟨2,0,3,0,4508,38096749,47461313,0,0⟩,
      ⟨0,2,3,0,6075,71996328,42618516,2,8039051989⟩,
      ⟨0,6,0,1,10839,94445608,16200524,22,4449252019899487414210934418967015804480938177834387238020049039639⟩,
      ⟨0,3,0,1,23124,97224530,0,20,446675227962184413907002801880398071811581808285846387978027579042969076869⟩]),
    (20507,[
      ⟨6,0,0,1,3005,7394473,25772969,1,29119⟩,
      ⟨1,0,2,0,7170,40064544,47854872,0,0⟩,
      ⟨0,2,3,0,5907,72211257,42499881,2,7739050729⟩,
      ⟨0,6,0,1,10452,91580173,22735681,20,54701277633706164208434418957014804280908172833387008019509038589⟩,
      ⟨0,3,0,1,23133,97224530,0,22,72449743706791712189418917003801980408071811081758277845087658027189041919074769⟩]),
    (21484,[
      ⟨6,0,0,1,2915,7344490,25692860,1,28389⟩,
      ⟨1,0,2,0,6980,40221405,47882625,0,0⟩,
      ⟨0,2,3,0,5727,72303989,42448257,2,7449049519⟩,
      ⟨0,6,0,1,10018,88696530,27502800,17,66696049601084681908947012804180878166832386778018939037549⟩,
      ⟨0,3,0,1,23008,97224530,0,22,72488884488354214691918937004801880388066810881718268843387348026689040779072729⟩]),
    (23437,[
      ⟨3,0,0,1,5707,547304,7274052,2,4449052369⟩,
      ⟨1,0,0,0,16262,3739405,18697025,0,0⟩,
      ⟨2,0,1,0,6736,11291306,31149612,0,0⟩,
      ⟨5,0,6,0,1908,19444906,38889812,0,0⟩,
      ⟨1,0,2,0,6764,29915240,44872860,0,0⟩,
      ⟨0,0,1,0,16323,47789569,48605303,0,0⟩,
      ⟨0,2,3,0,5500,62906216,46463268,3,5228006859047049⟩,
      ⟨0,3,2,0,6803,70769362,43269104,4,20088558012789050249⟩,
      ⟨0,3,1,0,9487,76493097,39822249,6,22813484118007979020339061149⟩,
      ⟨0,6,0,1,9174,84400969,32898647,23,258486355524017724829676893907007803580788153829986348017569035399⟩,
      ⟨0,3,0,1,22399,97224530,0,39,2578397513983888436061615457634332104213436913897001801580348061810081568247839686668025029037949068469⟩]),
    (25390,[
      ⟨3,0,0,1,5417,418609,6365833,2,3999049889⟩,
      ⟨1,0,0,0,15533,2711125,16007425,0,0⟩,
      ⟨3,0,1,0,4637,6909565,24980735,0,0⟩,
      ⟨3,0,2,0,3975,13982698,34116644,0,0⟩,
      ⟨2,0,3,0,3988,23136490,41402140,0,0⟩,
      ⟨1,0,3,0,4667,32515713,45869961,0,0⟩,
      ⟨0,0,1,0,15640,43535336,48346428,0,0⟩,
      ⟨0,1,3,0,5403,53393405,48376575,2,3769050029⟩,
      ⟨0,2,3,0,5236,63590098,46247344,3,4838006359044959⟩,
      ⟨0,3,2,0,6424,71772181,42740737,5,10817787968011819047919⟩,
      ⟨0,3,1,0,8875,77291816,39250932,7,207011811183718007119018789058189⟩,
      ⟨0,6,0,1,8363,81767530,35551100,24,876745750266786077166878867002802780698139827785958016289033539⟩,
      ⟨0,3,0,1,21373,97224530,0,49,6720648877699178128393640553079798268435355179359345193898701180298054808981428222835786038023279035239064799⟩]),
    (26366,[
      ⟨1,0,0,0,14854,7453021,25866367,0,0⟩,
      ⟨2,0,3,0,3823,39003624,47653188,0,0⟩,
      ⟨0,2,3,0,5004,76018280,40150500,1,44199⟩,
      ⟨0,3,0,1,20891,97224530,0,25,86110208704522341605210609220193897701080278050808481348211834085768022669034249063449⟩]),
    (27343,[
      ⟨2,0,1,0,6122,13908690,34041360,0,0⟩,
      ⟨1,0,2,0,6159,41177448,48040356,0,0⟩,
      ⟨0,2,3,0,4932,76228765,40006015,2,5959043269⟩,
      ⟨0,3,0,1,20195,97224530,0,28,3454675709329796319216589523046719692895700780238046807781258199832185508021649032889061809⟩]),
    (28319,[
      ⟨3,0,1,0,4298,10736978,30473184,0,0⟩,
      ⟨2,0,3,0,3706,39255890,47703360,0,0⟩,
      ⟨0,2,3,0,4814,76493097,39822249,2,5749042379⟩,
      ⟨0,3,0,1,19147,94147717,17019839,26,36706715188192799677511366733969191892700480198041807181168186830585278020609031549060239⟩,
      ⟨0,2,0,1,30928,97224530,0,21,4605467199428937003801580308048806680958130817982478344849587678034299048709085599⟩]),
    (29296,[
      ⟨3,0,1,0,4197,18458141,38129793,0,0⟩,
      ⟨0,0,1,0,14155,56549701,47959873,0,0⟩,
      ⟨0,3,2,0,5662,78801953,38101641,2,10249044089⟩,
      ⟨0,3,0,1,17959,90749728,24240184,23,832722088732183179108718940389700180158035806481088174828985068019539030239058739⟩,
      ⟨0,2,0,1,30554,97224530,0,23,838239606719701938947001801180248040805980848116816182228312845787238032599046609083439⟩]),
    (30273,[
      ⟨3,0,1,0,4096,10670890,30390860,0,0⟩,
      ⟨2,0,3,0,3537,39572008,47764276,0,0⟩,
      ⟨0,2,3,0,4558,69517265,43887735,1,40709⟩,
      ⟨0,3,1,0,7408,82832936,34526772,3,9588015579052139⟩,
      ⟨0,2,0,1,29979,97224530,0,24,20944255730335984846195398700880188033805080728102814281998283842486878030859044569081379⟩]),
    (31250,[
      ⟨1,0,0,0,13387,7210125,25475775,0,0⟩,
      ⟨2,0,3,0,3484,37287040,47274640,0,0⟩,
      ⟨0,1,2,0,6894,79727041,37350007,1,63609⟩,
      ⟨0,2,0,1,29388,97224530,0,28,453055036835397372917804609595693894700180138024804080618088812481788259839686598029119042609079419⟩]),
    (32226,[
      ⟨1,0,0,0,13121,13982698,34116644,0,0⟩,
      ⟨0,0,1,0,13326,57411193,47809321,0,0⟩,
      ⟨0,3,2,0,5223,82022432,35311656,2,9179041479⟩,
      ⟨0,2,0,1,28285,97224530,0,31,536659873714739146359516691199596092234569489670058017803180498074811081598240837486368027399040719077569⟩]),
    (33203,[
      ⟨2,0,1,0,5438,18066937,37817129,0,0⟩,
      ⟨1,0,6,0,2091,52935469,48419647,0,0⟩,
      ⟨0,6,5,0,2235,82022432,35311656,2,3549018449⟩,
      ⟨0,2,0,1,26740,97224530,0,33,125911766312471746473914635951669119959609223461953997009802280398063809681468223835786198025729038919075809⟩]),
    (34179,[
      ⟨2,0,1,0,5372,20521125,39674175,0,0⟩,
      ⟨0,0,1,0,12938,57968640,47703360,0,0⟩,
      ⟨0,3,2,0,5007,83139037,34220671,2,8549039919⟩,
      ⟨0,2,0,1,24764,94180690,16931360,33,42465317292300670677311693739197614918594696928937002801580318053808681348210834386078024139037219074139⟩,
      ⟨0,3,0,2,17863,97224530,0,26,2264052039655502528807772734850961953967003801280248042806681078179832787038024339046109⟩]),
    (35156,[
      ⟨1,0,0,0,12451,7042321,25201033,0,0⟩,
      ⟨2,0,3,0,3262,29012625,44486025,0,0⟩,
      ⟨0,0,1,0,12672,55995289,48048343,0,0⟩,
      ⟨0,6,5,0,2140,85437625,31733975,2,3319017779⟩,
      ⟨0,3,0,2,17330,97224530,0,30,1147092479056073573660996800245044824054672095443893700180148030805680988172832387028023229045109⟩]),
    (36132,[
      ⟨1,0,0,0,12190,6991648,25117256,0,0⟩,
      ⟨2,0,3,0,3198,40221405,47882625,0,0⟩,
      ⟨0,2,3,0,4033,71996328,42618516,1,36499⟩,
      ⟨0,3,1,0,6245,86913000,29936700,2,12429046209⟩,
      ⟨0,3,0,2,16463,97224530,0,35,84983177834095314658858782066183539736507399198434519289570068024804980928167832087038022199044169⟩]),
    (37109,[
      ⟨1,0,0,0,12129,6945640,25040860,0,0⟩,
      ⟨2,0,3,0,3187,29158506,44550012,0,0⟩,
      ⟨0,0,1,0,12356,56456530,47975200,0,0⟩,
      ⟨0,6,5,0,2066,86226280,30795100,2,3099017179⟩,
      ⟨0,3,0,2,15258,97224530,0,45,1849705860037758722841502096013364717913171657386667134394089070018019804680878164831887038021229043269⟩]),
    (38085,[
      ⟨1,0,0,0,11943,6945640,25040860,0,0⟩,
      ⟨2,0,3,0,3141,29158506,44550012,0,0⟩,
      ⟨0,0,1,0,12169,58786065,47535735,0,0⟩,
      ⟨0,3,2,0,4601,82285866,35060532,2,7469037199⟩,
      ⟨0,1,0,0,23381,90749728,24240184,4,8589020119050309152049⟩,
      ⟨0,6,0,5,7468,97224530,0,41,25893826089286431342358569679399815271183053795467187887700580398108828389418019619⟩]),
    (39062,[
      ⟨1,0,0,0,11802,6909565,24980735,0,0⟩,
      ⟨2,0,3,0,3108,29200082,44568144,0,0⟩,
      ⟨0,0,1,0,12029,51029290,48552140,0,0⟩,
      ⟨0,2,3,0,3880,68531437,44343871,2,3999034779⟩,
      ⟨0,3,2,0,4523,82728909,34629567,2,7229036599⟩,
      ⟨0,1,0,0,22731,91668906,22567188,4,7879018929048409149219⟩,
      ⟨0,6,0,5,6733,97224530,0,56,197285353730685763908441645160809266731647286792397420341937386700580398108828489468019249⟩]),
    (40038,[
      ⟨1,0,0,0,11707,3581577,18313641,0,0⟩,
      ⟨3,0,2,0,3070,13729064,33857268,0,0⟩,
      ⟨2,0,3,0,3086,29307661,44614847,0,0⟩,
      ⟨0,0,1,0,11934,51188377,48543959,0,0⟩,
      ⟨0,2,3,0,3841,68676640,44278360,2,3879034249⟩,
      ⟨0,3,2,0,4464,83241832,34116644,3,4928006999036019⟩,
      ⟨0,1,0,0,22200,91580173,22735681,5,3668007239017819046619146539⟩,
      ⟨0,3,0,1,8982,94482226,16096552,10,3436892702180738168836588568019039046419⟩,
      ⟨0,1,0,1,36686,97224530,0,78,6622738308436942829026718874832656714657903553727643045528694718844429584266208236825369803046097204443967007802180408067810781698271845788388030659049259104459⟩])
  ],by decide +kernel⟩
set_option maxRecDepth 4096 in
set_option maxHeartbeats 6000000 in
theorem sixPart1:Checked six 40038 62500:=by
  exact ⟨[
    (41015,[
      ⟨6,0,0,1,1963,596530,7592200,1,19139⟩,
      ⟨6,0,1,0,1862,3900497,19079049,0,0⟩,
      ⟨2,0,1,0,4932,8752928,27827784,0,0⟩,
      ⟨6,0,5,0,1402,17073576,36992748,0,0⟩,
      ⟨1,0,2,0,4973,28547890,44278360,0,0⟩,
      ⟨1,0,6,0,1891,40064544,47854872,0,0⟩,
      ⟨0,1,6,0,2007,51904229,48500673,1,19499⟩,
      ⟨0,1,2,0,5890,61628125,46837375,2,4689053849⟩,
      ⟨0,5,6,0,1816,68994666,44132868,3,1228002099015749⟩,
      ⟨0,6,5,0,1942,75425896,40548508,3,1668002739016119⟩,
      ⟨0,2,1,0,7500,82832936,34526772,4,17389048012679058379⟩,
      ⟨0,6,1,0,3219,87928129,28590473,5,39707983728006359022779⟩,
      ⟨0,1,0,0,21653,92299405,21321025,6,103833889588016799044929143989⟩,
      ⟨0,3,0,1,8621,95648490,12277860,12,37965184886701580648158835388458018339045599⟩,
      ⟨0,3,0,2,9527,96907690,5541140,25,828997875055267099204671883877004803180728149830586958017949040119⟩,
      ⟨0,6,0,5,4863,97224530,0,36,3945707465321185333989886053545091436384700380378107828589508018549⟩]),
    (41991,[
      ⟨1,0,0,0,11338,3546090,18226140,0,0⟩,
      ⟨3,0,2,0,2979,13876840,34008860,0,0⟩,
      ⟨2,0,3,0,2994,29446405,44674625,0,0⟩,
      ⟨0,0,1,0,11557,51490465,48526985,0,0⟩,
      ⟨0,2,3,0,3704,69289642,43995436,2,3659033269⟩,
      ⟨0,3,2,0,4281,84054528,33271584,2,6589034939⟩,
      ⟨0,1,0,0,20883,95075533,14293951,4,9168015849043349141559⟩,
      ⟨0,3,0,2,8762,97224530,0,14,42366233093441899702580678144829986918017259039429⟩]),
    (42968,[
      ⟨1,0,0,0,11043,8151840,26946360,0,0⟩,
      ⟨1,0,2,0,4744,31592426,45535452,0,0⟩,
      ⟨0,0,1,0,11256,59823405,47301825,0,0⟩,
      ⟨0,3,2,0,4150,84444841,32850857,2,6389034429⟩,
      ⟨0,1,0,0,20068,94627377,15676791,3,14959041849139249⟩,
      ⟨0,2,0,1,12094,97224530,0,7,538120824685078013569025759062439⟩]),
    (44921,[
      ⟨1,0,0,0,10651,2627690,15766140,0,0⟩,
      ⟨2,0,1,0,4547,13876840,34008860,0,0⟩,
      ⟨1,0,2,0,4583,31822601,45620823,0,0⟩,
      ⟨0,0,1,0,10852,60340266,47176332,0,0⟩,
      ⟨0,3,2,0,3954,85331250,31857000,2,5919033139⟩,
      ⟨0,1,0,0,18713,94551890,15896640,3,12859038139133409⟩,
      ⟨0,3,0,1,7052,97224530,0,5,114829887848015489042239⟩]),
    (46875,[
      ⟨1,0,0,0,10026,13908690,34041360,0,0⟩,
      ⟨0,0,1,0,10208,60730849,47077513,0,0⟩,
      ⟨0,3,2,0,3688,85933224,31149612,1,32269⟩,
      ⟨0,1,0,0,17218,97224530,0,2,35709129509⟩]),
    (54687,[
      ⟨1,0,0,0,9007,3223625,17407575,0,0⟩,
      ⟨3,0,2,0,2391,13908690,34041360,0,0⟩,
      ⟨2,0,3,0,2400,30386125,45066175,0,0⟩,
      ⟨0,0,1,0,9136,53899690,48323860,0,0⟩,
      ⟨0,2,3,0,2836,77906905,38794025,1,26339⟩,
      ⟨0,3,1,0,3914,93607961,18399447,2,5899032419⟩,
      ⟨0,6,0,1,2389,97224530,0,3,2628004549017779⟩]),
    (62500,[
      ⟨3,0,2,0,1477,59779265,47312265,0,0⟩,
      ⟨0,1,0,0,8075,97224530,0,0,0⟩])
  ],by decide +kernel⟩
end Tang.Small.Guard
namespace Tang.Small.Guard
set_option maxRecDepth 4096 in
set_option maxHeartbeats 6000000 in
theorem sevenPart0:Checked seven 0 16083:=by
  exact ⟨[
    (1892,[
      ⟨4,0,1,0,5126,10998250,30795100,1,50719⟩,
      ⟨1,0,4,0,5783,46701856,48574712,1,57229⟩,
      ⟨0,4,3,0,8213,70769362,43269104,5,118831488498016439052019⟩,
      ⟨0,1,0,0,80995,97224530,0,74,31623426560049242278105684454083651722316034819654606148637607859762503532494755292303985475961948967004801380248039805880828114815782188308844686718034779046099067979118039274319⟩]),
    (3784,[
      ⟨1,0,0,0,21216,3332849,17689737,1,207669⟩,
      ⟨4,0,3,0,4104,16614184,36596108,1,39979⟩,
      ⟨1,0,4,0,5471,33727609,46277417,1,53519⟩,
      ⟨0,1,4,0,6430,52818642,48429936,2,6439057269⟩,
      ⟨0,4,3,0,7845,70629152,43340616,6,258108829888138015639049409⟩,
      ⟨0,1,0,0,77829,97224530,0,76,668240316040648951133092901382187963368185536436222359422519967916795524682216229647735474711948967003801380258039805880828114815782198309844686738034359045699067289117029270419⟩]),
    (4730,[
      ⟨4,0,3,0,3969,24210090,42043860,1,38899⟩,
      ⟨0,1,4,0,6181,52574013,48450561,2,6309055439⟩,
      ⟨0,4,3,0,7594,69933290,43687140,5,105829087958015319048099⟩,
      ⟨0,1,0,0,77010,97224530,0,60,192716320959005097509266623036436222359422519966698533805932216229647734850959453957003801380258039805880828114815882198309844886748034409045789066949116449267719⟩]),
    (5676,[
      ⟨4,0,1,0,4769,8265641,27116457,1,46999⟩,
      ⟨3,0,4,0,3916,28170986,44105628,1,38279⟩,
      ⟨0,1,4,0,5966,52253065,48475735,1,53649⟩,
      ⟨0,4,3,0,7351,69749181,43776513,5,100828387768014929046769⟩,
      ⟨0,1,0,0,75136,97224530,0,50,25955174327732804791502102181199558542133104118412723964022734849709448967003801280258039805880828114815882208310844986768034249045639066409115589264349⟩]),
    (6622,[
      ⟨4,0,1,0,4666,8528000,27502800,1,45889⟩,
      ⟨3,0,4,0,3804,28315625,44172375,1,37099⟩,
      ⟨0,1,4,0,5777,52253065,48475735,1,51929⟩,
      ⟨0,4,3,0,7135,69517265,43887735,5,95827487588014539045439⟩,
      ⟨0,1,0,0,73495,93485125,18697025,46,1300970562464765613838914401680563279889897059901522422349709443957003801380248039805780828115815882208311845086778034059045489065779114569260449⟩,
      ⟨0,8,0,1,9692,97224530,0,55,49321338384326714414610455675461155567091225419636178858342689891700880378089822185628014889032419⟩]),
    (7568,[
      ⟨4,0,1,0,4551,8790016,27880832,1,44739⟩,
      ⟨3,0,4,0,3689,28441125,44229825,1,35989⟩,
      ⟨0,1,4,0,5586,52253065,48475735,1,50289⟩,
      ⟨0,4,3,0,6910,69289642,43995436,5,91826687398014149044119⟩,
      ⟨0,1,0,0,71669,89498408,26295924,41,15738970789058891862399727435833600834520838866171724706948947003801280248038805880828114815882218311845186808033859045309065029113369256039⟩,
      ⟨0,8,0,1,9740,97224530,0,58,4931689990728081109429302842887370340137403725419636210108218189890700880388089821885568014839031869⟩]),
    (8514,[
      ⟨4,0,1,0,4426,8938090,28091140,1,43559⟩,
      ⟨3,0,4,0,3571,28547890,44278360,1,34929⟩,
      ⟨0,1,4,0,5395,52066474,48489388,1,48719⟩,
      ⟨0,4,3,0,6675,69183441,44045193,4,25687228013769042809⟩,
      ⟨0,1,0,0,69677,85631026,31508152,35,206559359566300579684799364588709921722209438957002801180238038805780828113815982208311845086798033549044979064629111979251169⟩,
      ⟨0,8,0,1,9747,97224530,0,57,4887744634282768609429746690587570534675393959794636210108342939890700980378090821585488014759031259⟩]),
    (9460,[
      ⟨4,0,1,0,4320,9084137,28296279,1,42379⟩,
      ⟨3,0,4,0,3475,28693093,44343871,1,33909⟩,
      ⟨0,1,4,0,5235,52253065,48475735,1,47229⟩,
      ⟨0,4,3,0,6475,72303989,42448257,5,82824887048013389041529⟩,
      ⟨0,8,0,1,9778,97224530,0,63,48877441943852593315488824278384879557884082718174638386210108342939891700980378090821185388014639030599⟩]),
    (10406,[
      ⟨4,0,1,0,4185,9172265,28418985,1,41189⟩,
      ⟨3,0,4,0,3359,28693093,44343871,1,32939⟩,
      ⟨0,1,4,0,5048,52253065,48475735,1,45799⟩,
      ⟨0,4,3,0,6235,71632000,42816400,4,24186848012999040279⟩,
      ⟨0,8,0,1,9702,97224530,0,62,244387231691921633572048855523003743516968115921299646183085108342940391700980388090820485298014499029889⟩]),
    (11352,[
      ⟨1,0,0,0,17786,5012433,21498999,1,174649⟩,
      ⟨4,0,3,0,3246,25145465,42573015,1,31659⟩,
      ⟨0,1,4,0,4907,52253065,48475735,1,44439⟩,
      ⟨0,4,3,0,6050,71347946,42967908,4,23186688012629039059⟩,
      ⟨0,8,0,1,9574,97224530,0,62,48877446338383843311089458599717931320534961624424646198710108343189891700980398090819685178014309029149⟩]),
    (12298,[
      ⟨1,0,0,0,17389,5043488,21561864,1,169669⟩,
      ⟨4,0,3,0,3171,25145465,42573015,1,30749⟩,
      ⟨0,1,4,0,4781,52574013,48450561,1,43139⟩,
      ⟨0,4,3,0,5878,71081761,43107703,4,22386508012259037869⟩,
      ⟨0,8,0,1,9429,97224530,0,63,488770024463384282768609429302842931320534961624428544636210170842940391701080388089819085018014079028379⟩]),
    (13244,[
      ⟨1,0,0,0,17019,8646125,27674175,1,164729⟩,
      ⟨1,0,2,0,7136,38507040,47550360,1,69299⟩,
      ⟨0,3,4,0,4694,63011538,46430736,3,5488008689034989⟩,
      ⟨0,4,1,0,10328,73593000,41702700,11,41873897008804080928187837788388020459049419⟩,
      ⟨0,8,0,1,9274,97224530,0,67,48833012700200244634282764214458599717887374783008499424646198710170842940391700980388089818684808013809027589⟩]),
    (14190,[
      ⟨1,0,0,0,16605,5012433,21498999,1,159869⟩,
      ⟨4,0,3,0,3032,18139081,37875287,1,29079⟩,
      ⟨1,0,4,0,3926,34906865,46640265,1,38279⟩,
      ⟨0,1,4,0,4550,52818642,48429936,2,4529040739⟩,
      ⟨0,4,3,0,5550,70769362,43269104,5,59820786158011539035609⟩,
      ⟨0,8,0,1,9066,97224530,0,67,48833012700244633843267144097715880045090066211624428552433116358342940391700980378088818384568013499026789⟩]),
    (15137,[
      ⟨1,0,0,0,16200,4925125,21321025,1,155119⟩,
      ⟨4,0,3,0,2963,18139081,37875287,1,28319⟩,
      ⟨1,0,4,0,3834,34906865,46640265,1,37259⟩,
      ⟨0,1,4,0,4436,53072929,48407177,2,4389039619⟩,
      ⟨0,4,3,0,5386,70629152,43340616,6,437054819986008011199034549⟩,
      ⟨0,8,0,1,8842,94987240,14577860,69,4882861333012700200249072808110942974717886930886524124428552433085170842940390700980368086817984328013159025989⟩,
      ⟨0,4,0,1,18436,97224530,0,64,3085360751681857944403754374189592181439416920755577569216589522983969692393700580228046808481448245843389648027869051099⟩]),
    (16083,[
      ⟨1,0,0,0,15750,4883794,21236128,1,150529⟩,
      ⟨4,0,3,0,2887,18139081,37875287,1,27589⟩,
      ⟨1,0,4,0,3734,41991530,48159300,1,36289⟩,
      ⟨0,3,4,0,4304,63590098,46247344,4,10184958007829032179⟩,
      ⟨0,4,1,0,9331,72756837,42192321,12,9654358827001803180808168834887808018819045089⟩,
      ⟨0,8,0,1,8571,91428665,23019735,63,4887700200244634282769097271592886886941211624424646198710108342939891700880358083817584068012779025199⟩,
      ⟨0,4,0,1,18475,97224530,0,68,154129182588363817004565753513066611396125814862268726908899834841589523046469191893700480228046808381428240842189078027149049509⟩])
  ],by decide +kernel⟩
set_option maxRecDepth 4096 in
set_option maxHeartbeats 6000000 in
theorem sevenPart1:Checked seven 16083 27436:=by
  exact ⟨[
    (17029,[
      ⟨1,0,0,0,15276,4793269,21048703,1,146099⟩,
      ⟨4,0,3,0,2807,18221405,37941375,1,26899⟩,
      ⟨1,0,4,0,3629,42201322,48187676,1,35369⟩,
      ⟨0,3,4,0,4165,63896040,46147140,3,4778007559031329⟩,
      ⟨0,4,1,0,8959,72654976,42250448,11,1467190399702780768162833787628018269043719⟩,
      ⟨0,8,0,1,8260,87560744,29088972,52,4931694390142144586046007491921680374424646198710108217939890700780358080817083798012369024409⟩,
      ⟨0,4,0,1,18418,97224530,0,66,154130571153428820972017398564672019433615155359547708702569208777022921469441893700480218046808281388233840888498026349047939⟩]),
    (17975,[
      ⟨4,0,1,0,3430,9084137,28296279,1,32749⟩,
      ⟨3,0,4,0,2762,29618482,44748056,1,26599⟩,
      ⟨0,1,4,0,4073,49329405,48606975,2,3999036599⟩,
      ⟨0,3,4,0,4043,69200989,44036993,3,4618007299030529⟩,
      ⟨0,8,0,1,7960,84054528,33271584,48,4932134331109429791129513406055374424638386210108217939389700680338077816583578011979023639⟩,
      ⟨0,4,0,1,18364,97224530,0,70,1541291963365327775758685641820256566550531027264490407083704518435323897983969191892700580208045807981358226839487898025479046409⟩]),
    (18921,[
      ⟨4,0,1,0,3328,8938090,28091140,1,31929⟩,
      ⟨3,0,4,0,2684,29768297,44811351,1,25969⟩,
      ⟨0,1,4,0,3949,49581184,48602608,1,35689⟩,
      ⟨0,3,4,0,3908,69289642,43995436,3,4468007059029759⟩,
      ⟨0,8,0,1,7614,81161128,36107116,39,108419063693587240777933018388370585108092689389700480318074815783458011639022899⟩,
      ⟨0,4,0,1,18153,97224530,0,71,308258392672763400610693732065500590315110980328455250833704518435323897983969191891700480208043807681308219837887308024549044919⟩]),
    (19867,[
      ⟨4,0,1,0,3260,8938090,28091140,1,31149⟩,
      ⟨3,0,4,0,2632,29768297,44811351,1,25379⟩,
      ⟨0,1,4,0,3865,61177576,46960252,2,3769034829⟩,
      ⟨0,4,1,0,7969,75212573,40688769,9,12391701780618143830887088016649039899⟩,
      ⟨0,4,0,1,17866,97224530,0,78,3054840118744205047946506076697150031501261701829730267542164896202569208776991733968941891700280198040807381248209836286928023739043489⟩]),
    (20813,[
      ⟨4,0,1,0,3189,8938090,28091140,1,30409⟩,
      ⟨3,0,4,0,2579,29915240,44872860,1,24809⟩,
      ⟨0,1,4,0,3778,54978098,48193656,2,3659034009⟩,
      ⟨0,4,3,0,4429,73292338,41881336,5,29815285098009269029229⟩,
      ⟨0,4,0,1,17438,97224530,0,80,30548401187167389255069308813818732062754008009200030560510670756552178583776991671344190890700180178037807081178198834586658022969042109⟩]),
    (21759,[
      ⟨4,0,0,1,3490,1150952,10515516,2,3499031199⟩,
      ⟨4,0,1,0,3123,8790016,27880832,1,29719⟩,
      ⟨3,0,4,0,2530,29915240,44872860,1,24279⟩,
      ⟨0,1,4,0,3699,50522674,48574712,2,3569033229⟩,
      ⟨0,3,4,0,3629,65871013,45445439,3,4058006409027679⟩,
      ⟨0,4,1,0,7404,74785066,40965068,10,2935385701080528130828986778015639037609⟩,
      ⟨0,4,0,1,16923,97224530,0,83,15274063125625764482133500840928820985751682011923896112083750643376646065765125568333567184544489970148035806481118188832886428022199040799⟩]),
    (22706,[
      ⟨4,0,0,1,3407,1076530,10173800,2,3349030459⟩,
      ⟨4,0,1,0,3061,8752928,27827784,1,29049⟩,
      ⟨3,0,4,0,2483,22189405,40804225,1,23769⟩,
      ⟨1,0,4,0,3175,36244765,47012735,1,30739⟩,
      ⟨0,1,4,0,3622,50777753,48564009,2,3469032499⟩,
      ⟨0,3,4,0,3543,66320042,45272364,3,3928006209027049⟩,
      ⟨0,4,1,0,7140,74785066,40965068,10,2683883700680488124827986638015159036549⟩,
      ⟨0,4,0,1,16309,95011453,14500609,85,15260316468826309372102523973253039722003514439902411735557871724919614815765124785521060922019389870118031806081048177831486218021429039539⟩,
      ⟨0,8,0,3,8515,97224530,0,63,61096253057928534613715894850606283237061403084499095887243550540462186913927006802880638124825987588019149⟩]),
    (23652,[
      ⟨4,0,1,0,2997,8696961,27747447,1,28429⟩,
      ⟨3,0,4,0,2435,22217778,40822584,1,23279⟩,
      ⟨1,0,4,0,3112,36334405,47036225,1,30109⟩,
      ⟨0,1,4,0,3545,51188377,48543959,2,3379031799⟩,
      ⟨0,3,4,0,3457,66883882,45047756,3,3808006019026459⟩,
      ⟨0,4,1,0,6879,74908189,40886143,10,2182881700280448117827086498014689035559⟩,
      ⟨0,4,0,1,15596,90983592,23829036,81,1526031646882644807588365327775758685641835379554070436710836247739718108484160514804671969289670098027805580978168830086038020669038349⟩,
      ⟨0,8,0,3,8492,97224530,0,70,1220825207531860485963270277357326809365642510443849368678783387165425539835931903907003802380568116824887408018559⟩]),
    (24598,[
      ⟨4,0,1,0,2929,8646125,27674175,1,27839⟩,
      ⟨3,0,4,0,2383,30298624,45030688,1,22829⟩,
      ⟨0,1,4,0,3463,56340765,47993985,2,3299031139⟩,
      ⟨0,4,3,0,3957,74088040,41402140,5,14812584528008129026649⟩,
      ⟨0,4,0,1,14779,86840665,30029015,69,30548403961517673038363989630805152415297108768941692075557951843532389798396944239370068024804980918159828985888019939037209⟩,
      ⟨0,8,0,3,8422,97224530,0,73,12208252076428345960706922743067774929471720391182446461281942795763448866671469693899701980508108824087258018009⟩]),
    (25544,[
      ⟨1,0,0,0,12239,4062253,19453759,1,116669⟩,
      ⟨4,0,3,0,2303,18221405,37941375,1,22059⟩,
      ⟨1,0,4,0,2974,36646169,47116503,1,28919⟩,
      ⟨0,1,4,0,3376,56658433,47941751,2,3219030509⟩,
      ⟨0,4,3,0,3833,76908544,39528128,4,11984398007879026079⟩,
      ⟨0,8,0,3,8290,97224530,0,77,6104126037659302374334778510138678657356092671712918426599292824909592638417585358719192396701580448102823587098017479⟩]),
    (26490,[
      ⟨1,0,0,0,11968,3997418,19304604,1,114289⟩,
      ⟨4,0,3,0,2258,18221405,37941375,1,21649⟩,
      ⟨1,0,4,0,2915,36884264,47176332,1,28379⟩,
      ⟨0,1,4,0,3303,57003125,47882625,1,29909⟩,
      ⟨0,4,3,0,3728,76908544,39528128,4,11384278007639025549⟩,
      ⟨0,8,0,3,8052,97224530,0,80,12207153442505006104748669568006727431777492948282878961987475930378338716542522796093690893701080408096822987058017049⟩]),
    (27436,[
      ⟨1,0,0,0,11778,3937640,19165860,1,112039⟩,
      ⟨4,0,3,0,2226,18221405,37941375,1,21259⟩,
      ⟨1,0,4,0,2874,44499965,48438015,1,27859⟩,
      ⟨0,3,4,0,3137,68994666,44132868,3,3378005359024389⟩,
      ⟨0,4,1,0,5937,79085449,37875287,8,1039070268091823485898012839032469⟩,
      ⟨0,17,0,7,3748,97224530,0,83,1953125019531269531445332050800978535353732638889086371549481554714976985848575914368867011807282918007749⟩])
  ],by decide +kernel⟩
set_option maxRecDepth 4096 in
set_option maxHeartbeats 6000000 in
theorem sevenPart2:Checked seven 27436 34532:=by
  exact ⟨[
    (28382,[
      ⟨4,0,1,0,2713,8461765,27406015,1,25779⟩,
      ⟨3,0,4,0,2218,22439464,40965068,1,21219⟩,
      ⟨1,0,4,0,2830,37140178,47239216,1,27369⟩,
      ⟨0,1,4,0,3198,57652522,47764276,2,3009028809⟩,
      ⟨0,4,3,0,3568,78110240,38639640,4,10384058007209024559⟩,
      ⟨0,17,0,7,3621,97224530,0,92,39062500039062539062539066410160160195707426211371566883293880252171930110847324661863847010806982908007569⟩]),
    (29328,[
      ⟨4,0,1,0,2667,8408608,27327976,1,25329⟩,
      ⟨3,0,4,0,2182,30776018,45221904,1,20869⟩,
      ⟨0,1,4,0,3141,57968640,47703360,2,2949028299⟩,
      ⟨0,4,3,0,3485,78365482,38443444,4,9783958007009024109⟩,
      ⟨0,17,0,7,3435,90493601,24680073,95,78125000000000078125000078125078125781328132820320391414852352430563447049472223172141784823409353837008806982888007399⟩,
      ⟨0,17,0,8,3599,97224530,0,86,390625003906253906640664101601601957074262152777781727430950916234430110222948406853817006806382768007259⟩]),
    (30275,[
      ⟨4,0,1,0,2622,8408608,27327976,1,24909⟩,
      ⟨3,0,4,0,2147,22439464,40965068,1,20529⟩,
      ⟨1,0,4,0,2739,37401125,47301825,1,26459⟩,
      ⟨0,1,4,0,3085,58220906,47653188,2,2889027819⟩,
      ⟨0,4,3,0,3405,79003125,37941375,4,9283858006819023679⟩,
      ⟨0,17,0,7,3188,87710905,28886825,90,39062500000000390625003906250390628906641016016019570742621527781727430993574273547721697156853827007806782888007249⟩,
      ⟨0,2,0,1,29910,97224530,0,90,150665806384550215470971483323309307282318837129409104794681910761391691349388994053782614066042260380292303985475964458987008802180378062809981568256845489378031959059679⟩]),
    (31221,[
      ⟨1,0,0,0,11007,3739405,18697025,1,104269⟩,
      ⟨4,0,3,0,2096,18350001,38044023,1,19909⟩,
      ⟨1,0,4,0,2703,37493024,47323512,1,26039⟩,
      ⟨0,1,4,0,3041,58467625,47602775,2,2839027359⟩,
      ⟨0,4,3,0,3340,74305125,41267775,5,46708983768006649023269⟩,
      ⟨0,4,1,0,5257,81767530,35551100,8,688070108071820285398011339030009⟩,
      ⟨0,2,0,1,28708,97224530,0,110,59664846068680889016992456383175320155150962604416747291287388471040467382313493268045528694718844429584271091029794119959295470951933947002801580328056809181498249844789328030759058469⟩]),
    (32167,[
      ⟨1,0,0,0,10862,1435933,11728001,2,5889102609⟩,
      ⟨4,0,1,0,2555,5644357,22735681,2,1389024139⟩,
      ⟨4,0,3,0,2071,12823561,32898647,2,1099019609⟩,
      ⟨3,0,4,0,2096,22439464,40965068,2,1039019919⟩,
      ⟨1,0,4,0,2670,37600362,47348604,1,25649⟩,
      ⟨0,1,4,0,3000,53393405,48376575,2,2789026929⟩,
      ⟨0,3,4,0,2861,64812789,45833343,4,3282968004739022339⟩,
      ⟨0,4,3,0,3280,74785066,40965068,5,43708583688006489022879⟩,
      ⟨0,4,1,0,5126,82370353,34979191,9,93137770088066819585288011019029479⟩,
      ⟨0,2,0,1,26775,89072690,26946360,124,238420963526010537171602489972355392003324058320787217884331038527780347641070707903970615053511334807225840872479945487166720163005730304609720695399701080278051808781438244844289278029649057329⟩,
      ⟨0,17,0,9,3245,96315625,9356375,122,781250000000007812500000781250078125078132813281328203907039141485243047821188454869792617297407945901833777001805782628006669⟩,
      ⟨0,17,0,10,3287,97224530,0,93,390625000390625390628906641019535195351957426211371527781723524309505646489854803482466438398705382528006519⟩]),
    (32640,[
      ⟨4,0,3,0,1967,26371165,43225985,1,19579⟩,
      ⟨0,1,4,0,2853,58717490,47550360,1,26899⟩,
      ⟨0,4,3,0,3122,80964914,36283032,2,6519022849⟩,
      ⟨0,17,0,9,3318,97224530,0,73,1562515626562656406407814078282829704859548767519097239602438032945899333777000805682638006659⟩]),
    (33113,[
      ⟨4,0,3,0,1965,26455168,43269104,1,19449⟩,
      ⟨0,1,4,0,2847,58786065,47535735,1,26699⟩,
      ⟨0,4,3,0,3109,81161128,36107116,2,6439022669⟩,
      ⟨0,17,0,9,3226,97224530,0,81,15625001562515625156265640640640640782828297048609564251909724118062721069649328787000805682618006589⟩]),
    (33586,[
      ⟨4,0,3,0,1962,26455168,43269104,1,19319⟩,
      ⟨0,1,4,0,2841,58968936,47496228,1,26509⟩,
      ⟨0,4,3,0,3096,82621125,34735425,2,6369022499⟩,
      ⟨0,17,0,10,3240,97224530,0,76,78125781257813282031328203907039141485164922743055563447049401918761022169841438397705282518006379⟩]),
    (34059,[
      ⟨4,0,3,0,1950,26455168,43269104,1,19189⟩,
      ⟨0,1,4,0,2821,59032168,47482396,1,26319⟩,
      ⟨0,4,3,0,3067,82728909,34629567,2,6299022329⟩,
      ⟨0,17,0,10,3157,97224530,0,85,78125007812578125781328203132890703907039148516493048524314236198011729772169841437898705182528006329⟩]),
    (34532,[
      ⟨4,0,3,0,1949,26455168,43269104,1,19059⟩,
      ⟨0,1,4,0,2819,59283250,47426600,1,26129⟩,
      ⟨0,4,3,0,3058,83604904,33744148,3,3538006229022169⟩,
      ⟨0,8,0,5,6626,97224530,0,87,1955078320509767597853517775412129123068576388888890843988521920573135859649769861610771668738770108056816885868013119⟩])
  ],by decide +kernel⟩
set_option maxRecDepth 4096 in
set_option maxHeartbeats 6000000 in
theorem sevenPart3:Checked seven 34532 37843:=by
  exact ⟨[
    (35005,[
      ⟨1,0,0,0,10211,9972625,29497975,1,98829⟩,
      ⟨1,0,4,0,2520,55631905,48102775,1,24749⟩,
      ⟨0,2,1,0,7548,84475477,32817409,3,9178016119050329⟩,
      ⟨0,8,0,5,6417,97224530,0,102,195312695332031445332050783205080097675978535353535371310568576388889086176217252821406524769858485771668738770098056816985858013009⟩]),
    (35478,[
      ⟨1,0,0,0,10140,3581577,18313641,1,98169⟩,
      ⟨4,0,3,0,1942,26559621,43322433,1,18819⟩,
      ⟨0,1,4,0,2803,59528781,47370687,1,25779⟩,
      ⟨0,4,3,0,3030,84554546,32730792,3,3458006089021859⟩,
      ⟨0,17,0,11,2900,97224530,0,106,15625000000015625000001562500156250015625015626562515626564064078140782970486111112847396181303419715937395704882428006019⟩]),
    (35951,[
      ⟨1,0,0,0,10147,3579602,18308784,1,97539⟩,
      ⟨4,0,3,0,1944,26559621,43322433,1,18709⟩,
      ⟨0,1,4,0,2805,67456233,44811351,1,25609⟩,
      ⟨0,4,1,0,4632,87055709,29753217,5,54817584948010119027869⟩,
      ⟨0,17,0,12,2871,97224530,0,112,15625000000156250001562500015625015625015625156265626562656406406407828297048455017534881962522169590686894704482338005819⟩]),
    (36424,[
      ⟨1,0,0,0,10139,3564509,18271617,1,96929⟩,
      ⟨4,0,3,0,1944,26595378,43340616,1,18599⟩,
      ⟨0,1,4,0,2802,59624168,47348604,1,25439⟩,
      ⟨0,4,3,0,3016,76440049,39859337,3,3388005969021559⟩,
      ⟨0,4,1,0,4606,88099538,28353264,5,52817284918010009027669⟩,
      ⟨0,4,0,3,11772,97224530,0,116,4887695801270020024418994633837939990727592822803272026421440483940972271099224717882438156472490400724106026127273359369239970238067815183648011979024019⟩]),
    (36897,[
      ⟨1,0,0,0,10168,3546090,18226140,1,96329⟩,
      ⟨4,0,3,0,1951,18422577,38101641,1,18489⟩,
      ⟨1,0,4,0,2513,38096749,47461313,1,24129⟩,
      ⟨0,1,4,0,2809,59779265,47312265,2,2659025279⟩,
      ⟨0,4,3,0,3018,80346240,36825360,4,7183358005909021419⟩,
      ⟨0,1,0,0,22609,89577333,26172801,9,1680618136826685078013989024659047969118989⟩,
      ⟨0,17,0,13,2581,94482226,16096552,139,156250000000000000001562500000000001562500000001562500000156250015625001562515626564064078142204704862690989759428294590686391704282238005569⟩,
      ⟨0,17,0,14,2656,97224530,0,134,156250000000000156250000000001562500000015625000015625000156250001562500156250156251562515626564064064078297048611269114617209606965435890703882178005429⟩]),
    (37133,[
      ⟨4,0,3,0,1917,26595378,43340616,1,18499⟩,
      ⟨0,1,4,0,2762,67606048,44748056,1,25299⟩,
      ⟨0,4,1,0,4531,88286440,28091140,5,52817084878009939027499⟩,
      ⟨0,4,0,3,11368,97224530,0,117,244165041504150634790063479006350100100100122094973146997317141140163821072048635549858941243516738315498380355246436648346869239970238065815283638011819023849⟩]),
    (37370,[
      ⟨4,0,3,0,1916,26595378,43340616,1,18449⟩,
      ⟨0,1,4,0,2761,59731506,47323512,1,25229⟩,
      ⟨0,4,3,0,2967,80346240,36825360,3,3358005919021369⟩,
      ⟨0,1,0,0,22223,90014405,25475775,7,136826685068014019024659047889118659⟩,
      ⟨0,17,0,14,2648,97224530,0,121,15625000000001562500000015625000000156250000156250000156250001562500156251562656265640782828298611269114617209544590435390703982168005409⟩]),
    (37606,[
      ⟨2,0,1,0,4280,14341829,34477377,1,41169⟩,
      ⟨3,0,8,0,1167,36046954,46960252,1,11349⟩,
      ⟨0,1,4,0,2752,59779265,47312265,1,25149⟩,
      ⟨0,4,3,0,2955,80346240,36825360,3,3338005889021299⟩,
      ⟨0,1,0,0,22073,90493601,24680073,7,134826385028013859024459047619118259⟩,
      ⟨0,17,0,14,2518,97224530,0,126,15625000000000000000156250000000000015625000000000156250000001562500015625015625156406406407829704861269114617209544590435889703982168005389⟩]),
    (37843,[
      ⟨1,0,0,0,10007,3546090,18226140,1,95559⟩,
      ⟨4,0,3,0,1921,18350001,38044023,1,18349⟩,
      ⟨1,0,4,0,2475,38096749,47461313,1,23949⟩,
      ⟨0,1,4,0,2767,59823405,47301825,1,25079⟩,
      ⟨0,4,3,0,2967,80536573,36660481,3,3328005859021239⟩,
      ⟨0,1,0,0,22105,91505440,22876360,7,1328259850089968024239047339117859⟩,
      ⟨0,8,0,7,5166,97224530,0,129,7812500000781250000078125000078125000078125000781250078125781250781328203132890703914149227431337673690902813602216984068438070018040814085108011129⟩])
  ],by decide +kernel⟩
set_option maxRecDepth 4096 in
set_option maxHeartbeats 6000000 in
theorem sevenPart4:Checked seven 37843 38670:=by
  exact ⟨[
    (38079,[
      ⟨1,0,0,0,10089,3546090,18226140,1,95289⟩,
      ⟨4,0,3,0,1937,12779689,32850857,1,18299⟩,
      ⟨3,0,4,0,1961,22745898,41159244,1,18589⟩,
      ⟨1,0,4,0,2496,38096749,47461313,1,23879⟩,
      ⟨0,1,4,0,2789,54408857,48265431,2,2669024999⟩,
      ⟨0,3,4,0,2636,66302002,45279416,3,2688004329020719⟩,
      ⟨0,4,3,0,2989,76908544,39528128,5,37706983318005839021169⟩,
      ⟨0,4,1,0,4537,84895297,32352649,7,103947049816684798009729027149⟩,
      ⟨0,1,0,0,22207,89577333,26172801,10,377012805781298257849689928024049047069117469⟩,
      ⟨0,4,0,1,6601,93360321,18993783,18,2621886053545091937886700780378093820384798012779028349⟩,
      ⟨0,17,0,16,2309,97224530,0,146,3125000000000000000000000000031250000000000000000031250000000003125000003125003125312812815656597222538513925169340184887703482018005059⟩]),
    (38197,[
      ⟨1,0,0,0,9949,3485365,18075265,1,95329⟩,
      ⟨4,0,3,0,1911,18350001,38044023,1,18309⟩,
      ⟨1,0,4,0,2462,38096749,47461313,1,23889⟩,
      ⟨0,1,4,0,2751,59823405,47301825,1,25019⟩,
      ⟨0,4,3,0,2950,76908544,39528128,3,3328005859021179⟩,
      ⟨0,4,1,0,4482,91230781,23384063,5,49816684808009759027159⟩,
      ⟨0,17,0,15,2329,97224530,0,137,15625000000000000000000000000000156250000000000000015625000000015625000156251562656265781422047050175349132834544465185389703582098005209⟩]),
    (38316,[
      ⟨1,0,0,0,10001,3546090,18226140,1,95199⟩,
      ⟨4,0,3,0,1920,18350001,38044023,1,18279⟩,
      ⟨1,0,4,0,2475,38096749,47461313,1,23859⟩,
      ⟨0,1,4,0,2765,59823405,47301825,2,2679024979⟩,
      ⟨0,4,3,0,2965,76908544,39528128,4,6983308005839021149⟩,
      ⟨0,4,1,0,4499,87710905,28886825,6,457048816784788009729027119⟩,
      ⟨0,4,0,1,6549,93485125,18697025,14,26678545091937387700680378093820384778012759028319⟩,
      ⟨0,17,0,16,2262,97224530,0,140,31250000000000000000000000000000000003125000000000000000000312500000000312500031250031281281281565969100381979550169465184887703382018005049⟩]),
    (38434,[
      ⟨1,0,0,0,10061,3546090,18226140,1,95069⟩,
      ⟨4,0,3,0,1932,12779689,32850857,1,18259⟩,
      ⟨3,0,4,0,1956,22745898,41159244,1,18549⟩,
      ⟨1,0,4,0,2490,38096749,47461313,1,23829⟩,
      ⟨0,1,4,0,2782,54408857,48265431,2,2669024949⟩,
      ⟨0,3,4,0,2628,66210769,45314953,3,2678004329020669⟩,
      ⟨0,4,3,0,2980,76908544,39528128,4,6883308005829021119⟩,
      ⟨0,4,1,0,4522,87752530,28830400,7,98967047816684788009709027079⟩,
      ⟨0,4,0,1,6566,94180690,16931360,17,270339178545091687886700680378092820384778012729028269⟩,
      ⟨0,17,0,16,2155,97224530,0,150,1562500000000000000000000000000000000000000000015625000000000000000156250000000156250001562515626564064078298470487848976584481965184887703382018005039⟩]),
    (38552,[
      ⟨1,0,0,0,10091,1288753,11119241,2,5699094939⟩,
      ⟨4,0,1,0,2383,5418405,22303425,2,1369022399⟩,
      ⟨4,0,3,0,1939,12779689,32850857,2,1099018239⟩,
      ⟨3,0,4,0,1963,22745898,41159244,2,1069018519⟩,
      ⟨1,0,4,0,2497,33482965,46198015,2,1169023789⟩,
      ⟨0,0,1,0,10804,42496165,48225985,2,3979104039⟩,
      ⟨0,1,4,0,2791,51029290,48552140,3,1768002669024909⟩,
      ⟨0,1,2,0,5514,58220906,47653188,3,5508007539045869⟩,
      ⟨0,3,4,0,2636,66302002,45279416,4,2382668004319020639⟩,
      ⟨0,4,3,0,2988,73593000,41702700,6,4387706883308005819021089⟩,
      ⟨0,2,1,0,7337,79316530,37688200,7,1870038082828688708015149048179⟩,
      ⟨0,4,1,0,4531,84995665,32239735,9,894348957047816684778009689027029⟩,
      ⟨0,1,0,0,22149,89830057,25772969,12,26853877012805581288254849289868023869046799116969⟩,
      ⟨0,4,0,1,6563,93180409,19412183,22,16502621886053545091687387700580378091820384768012689028219⟩,
      ⟨0,2,0,1,14947,95225821,13795967,46,123303358291164823418525407749287834263843324160896944289670118034806781228219841288938024829052079⟩,
      ⟨0,8,0,7,4294,97224530,0,144,78125000000000000000000078125000000000007812500000078125000781250781257813281328203914141414922743837673619887188602216971568488070008040814085108011039⟩]),
    (38611,[
      ⟨1,0,0,0,10035,3485365,18075265,1,94969⟩,
      ⟨4,0,3,0,1928,18350001,38044023,1,18239⟩,
      ⟨1,0,4,0,2484,38096749,47461313,1,23799⟩,
      ⟨0,1,4,0,2776,54408857,48265431,2,2679024919⟩,
      ⟨0,3,4,0,2622,66302002,45279416,3,2688004339020639⟩,
      ⟨0,4,3,0,2973,76965529,39487273,4,6983308005829021099⟩,
      ⟨0,4,1,0,4509,87752530,28830400,6,447049816584778009699027039⟩,
      ⟨0,4,0,1,6542,94233088,16789664,16,35964178545091687387700680368092820284778012709028229⟩,
      ⟨0,8,0,7,4376,97224530,0,139,78125000000000000000078125000000000781250000781250007812507812578203132820391414148524305634471276129377661598221568438070008041814085098011039⟩]),
    (38670,[
      ⟨1,0,0,0,10048,3485365,18075265,1,94909⟩,
      ⟨4,0,3,0,1930,12749053,32817409,1,18229⟩,
      ⟨3,0,4,0,1955,22745898,41159244,1,18509⟩,
      ⟨1,0,4,0,2487,38096749,47461313,1,23789⟩,
      ⟨0,1,4,0,2779,54408857,48265431,2,2679024899⟩,
      ⟨0,3,4,0,2625,66302002,45279416,3,2678004329020629⟩,
      ⟨0,4,3,0,2976,76965529,39487273,4,6883298005819021079⟩,
      ⟨0,4,1,0,4514,84995665,32239735,7,98957048816584778009689027019⟩,
      ⟨0,1,0,0,22067,91742625,22425975,10,367013805681278255849289868023889046799116919⟩,
      ⟨0,2,0,1,14893,95323865,13460265,36,25783975029853532798018498325563633542146944239670128033806781228218841388918024809052049⟩,
      ⟨0,8,0,7,4264,97224530,0,138,390625000000000000000000390625000000000039062500003906250039062503906289066410160160195742617621531727430993968883079911078421908997041814085098011029⟩])
  ],by decide +kernel⟩
set_option maxRecDepth 4096 in
set_option maxHeartbeats 6000000 in
theorem sevenPart5:Checked seven 38670 39084:=by
  exact ⟨[
    (38729,[
      ⟨1,0,0,0,10054,3485365,18075265,2,5709094839⟩,
      ⟨4,0,3,0,1931,12779689,32850857,1,18219⟩,
      ⟨3,0,4,0,1955,22745898,41159244,1,18499⟩,
      ⟨1,0,4,0,2489,38096749,47461313,1,23769⟩,
      ⟨0,1,4,0,2781,54408857,48265431,2,2679024879⟩,
      ⟨0,3,4,0,2626,66210769,45314953,3,2678004329020609⟩,
      ⟨0,4,3,0,2978,77031250,39440000,5,37706983288005809021069⟩,
      ⟨0,4,1,0,4514,84995665,32239735,7,98957047816584778009679026999⟩,
      ⟨0,1,0,0,22062,89880040,25692860,10,377012805581278255849189858023849046739116819⟩,
      ⟨0,4,0,1,6534,93286890,19165860,18,1839870428545091437886700680368091820284768012669028189⟩,
      ⟨0,2,0,1,14850,95689778,12118584,37,135768107097845476157393303013843321042146944239670118033806781228218841288918024769052009⟩,
      ⟨0,8,0,7,4175,97224530,0,136,7812500000000000000078125000000078125000078125007812578125782032032039141414929782118923619880080789716971568438170008040814085098011019⟩]),
    (38789,[
      ⟨1,0,0,0,10057,1288753,11119241,2,5699094779⟩,
      ⟨4,0,1,0,2375,5418405,22303425,2,1379022359⟩,
      ⟨4,0,3,0,1932,12779689,32850857,2,1109018209⟩,
      ⟨3,0,4,0,1956,22745898,41159244,2,1079018489⟩,
      ⟨1,0,4,0,2489,38096749,47461313,1,23749⟩,
      ⟨0,1,4,0,2781,54408857,48265431,2,2669024869⟩,
      ⟨0,3,4,0,2627,66302002,45279416,4,2282678004319020599⟩,
      ⟨0,4,3,0,2978,77031250,39440000,5,37706883298005809021049⟩,
      ⟨0,4,1,0,4512,84995665,32239735,8,16853957047816584758009659026979⟩,
      ⟨0,1,0,0,22047,89941905,25593225,11,103867012805481278254849089848023799046669116729⟩,
      ⟨0,4,0,1,6524,93360321,18993783,19,18246120397295091687386700580378091820284758012649028159⟩,
      ⟨0,2,0,1,14797,96038865,10670985,39,12354885526531318376499287834263062071042146919289670108033806781228217841388918024739051959⟩,
      ⟨0,8,0,7,4088,97224530,0,143,781250000000000000000000007812500000000000781250000078125000781250781257820313289070391485243055563454940895782352216971568488070008040814085098011009⟩]),
    (38848,[
      ⟨1,0,0,0,10054,1263661,11011903,2,5699094719⟩,
      ⟨4,0,1,0,2375,5418405,22303425,2,1379022339⟩,
      ⟨4,0,3,0,1932,12779689,32850857,2,1109018199⟩,
      ⟨3,0,4,0,1956,22745898,41159244,2,1069018479⟩,
      ⟨1,0,4,0,2489,38096749,47461313,1,23739⟩,
      ⟨0,1,4,0,2780,54408857,48265431,2,2669024849⟩,
      ⟨0,3,4,0,2626,66320042,45272364,4,2282668004309020589⟩,
      ⟨0,4,3,0,2976,77031250,39440000,5,37706883288005799021039⟩,
      ⟨0,4,1,0,4509,84995665,32239735,8,16853957046816584758009649026959⟩,
      ⟨0,1,0,0,22024,89941905,25593225,11,98867012805481268253849089828023749046609116639⟩,
      ⟨0,4,0,1,6512,93485125,18697025,19,18239073553545091437386700680368091820184758012629028139⟩,
      ⟨0,2,0,1,14742,95788597,11728001,39,1356471230877021501499287638951343321035896919289570118033806681228217841288918024699051919⟩,
      ⟨0,4,0,3,7939,97224530,0,94,48828125000048828125488281738286137695805668994678228081597271104601188693681709317464619871023346844189870228065815083628011319023319⟩]),
    (38907,[
      ⟨1,0,0,0,10048,1288753,11119241,2,5689094659⟩,
      ⟨4,0,1,0,2373,5418405,22303425,2,1379022329⟩,
      ⟨4,0,3,0,1931,12779689,32850857,2,1109018179⟩,
      ⟨3,0,4,0,1955,22745898,41159244,2,1069018469⟩,
      ⟨1,0,4,0,2487,38096749,47461313,1,23719⟩,
      ⟨0,1,4,0,2778,54408857,48265431,2,2669024829⟩,
      ⟨0,3,4,0,2624,66320042,45272364,4,2282668004309020569⟩,
      ⟨0,4,3,0,2974,77031250,39440000,5,37706883288005799021019⟩,
      ⟨0,4,1,0,4504,85058218,32169004,8,16853947047816484758009639026939⟩,
      ⟨0,1,0,0,21992,90014405,25475775,11,103857012805481258252848989828023709046549116549⟩,
      ⟨0,4,0,1,6498,93607961,18399447,19,17535948553482591686886700680368090820284748012609028119⟩,
      ⟨0,2,0,1,14682,95967157,10984831,39,271267632403407119223799553013062071035896919239670108033806781218217841288908024659051879⟩,
      ⟨0,4,0,3,7855,97224530,0,90,97656250000976562509765634766602539161142676768565538195422092023772994785489729463624142096844239870228064815083628011299023299⟩]),
    (38966,[
      ⟨1,0,0,0,10040,1288753,11119241,2,5699094589⟩,
      ⟨4,0,1,0,2371,5418405,22303425,2,1369022319⟩,
      ⟨4,0,3,0,1930,12779689,32850857,2,1109018169⟩,
      ⟨3,0,4,0,1954,22745898,41159244,2,1069018459⟩,
      ⟨1,0,4,0,2486,38192362,47482396,1,23709⟩,
      ⟨0,1,4,0,2776,54408857,48265431,2,2659024819⟩,
      ⟨0,3,4,0,2622,66411189,45236607,4,2382668004309020559⟩,
      ⟨0,4,3,0,2970,77031250,39440000,5,37706783288005789021009⟩,
      ⟨0,4,1,0,4498,85058218,32169004,8,16848957047816384758009629026919⟩,
      ⟨0,1,0,0,21956,90014405,25475775,11,98857012805381258252848889808023659046489116459⟩,
      ⟨0,4,0,1,6483,93644928,18308784,19,17535182897294966687386700580368090820184748012589028099⟩,
      ⟨0,2,0,1,14620,96162625,10105225,38,2737114827479384848799552623216758542134419239570118033806681218217841188918024629051829⟩,
      ⟨0,4,0,3,7773,97224530,0,84,48828129882817383301270024418999077202691021104600749192168037442464619874142084369189870228065814983628011279023279⟩]),
    (39025,[
      ⟨1,0,0,0,10032,1288753,11119241,2,5699094529⟩,
      ⟨4,0,1,0,2369,5481905,22425975,2,1379022299⟩,
      ⟨4,0,3,0,1927,12749053,32817409,2,1109018159⟩,
      ⟨3,0,4,0,1952,22745898,41159244,2,1079018439⟩,
      ⟨1,0,4,0,2483,38096749,47461313,1,23689⟩,
      ⟨0,1,4,0,2773,54408857,48265431,2,2659024799⟩,
      ⟨0,3,4,0,2619,66411189,45236607,4,2382668004309020539⟩,
      ⟨0,4,3,0,2967,77117290,39377860,5,37706883268005779020989⟩,
      ⟨0,4,1,0,4492,85135721,32080983,8,16848947047816484748009619026899⟩,
      ⟨0,1,0,0,21918,90097664,25339968,11,103857010805481258250848789798023609046429116369⟩,
      ⟨0,4,0,1,6466,93739165,18075265,18,1910167303482591437386700580358091820184748012579028069⟩,
      ⟨0,2,0,1,14557,96315625,9356375,37,2712942683946669956319083872437067917134419239570108033806681218217841188908024589051789⟩,
      ⟨0,4,0,3,7695,97224530,0,80,48828173828173833012700244633843267144146104600748752714912442464619871017096844239770228065815083618011259023259⟩]),
    (39084,[
      ⟨1,0,0,0,10021,1263661,11011903,2,5689094469⟩,
      ⟨4,0,1,0,2367,5481905,22425975,2,1369022289⟩,
      ⟨4,0,3,0,1925,12779689,32850857,2,1109018149⟩,
      ⟨3,0,4,0,1949,22745898,41159244,1,18429⟩,
      ⟨1,0,4,0,2480,38096749,47461313,1,23679⟩,
      ⟨0,1,4,0,2770,54408857,48265431,2,2669024779⟩,
      ⟨0,3,4,0,2616,66320042,45272364,4,2382658004299020529⟩,
      ⟨0,4,3,0,2964,77117290,39377860,5,37706783268005769020979⟩,
      ⟨0,4,1,0,4485,85135721,32080983,7,98947047816384738009599026879⟩,
      ⟨0,1,0,0,21876,90148617,25256361,10,357011805281248251848689788023569046359116279⟩,
      ⟨0,4,0,1,6450,93834169,17836247,18,1839854772294966686886700580358091820084748012559028049⟩,
      ⟨0,2,0,1,14493,96467137,8547721,36,271514239122451206318888560716758535884419239570108032806681218217841188898024549051749⟩,
      ⟨0,4,0,3,7620,97224530,0,75,48828173828613769580571338384331109429307725748752275459122152119874142084369189870228064815083618011239023239⟩])
  ],by decide +kernel⟩
set_option maxRecDepth 4096 in
set_option maxHeartbeats 6000000 in
theorem sevenPart6:Checked seven 39084 60550:=by
  exact ⟨[
    (39143,[
      ⟨1,0,0,0,10020,3485365,18075265,2,5689094409⟩,
      ⟨4,0,3,0,1925,12779689,32850857,2,1109018139⟩,
      ⟨3,0,4,0,1949,22745898,41159244,2,1079018419⟩,
      ⟨1,0,4,0,2481,38192362,47482396,1,23659⟩,
      ⟨0,1,4,0,2770,54408857,48265431,2,2669024759⟩,
      ⟨0,3,4,0,2615,66411189,45236607,4,2382658004299020509⟩,
      ⟨0,4,3,0,2962,77117290,39377860,5,36706883268005769020959⟩,
      ⟨0,4,1,0,4482,85208373,31998081,8,16848947046816384738009589026859⟩,
      ⟨0,1,0,0,21855,90182209,25201033,11,98847010805381248249848689768023519046299116189⟩,
      ⟨0,4,0,1,6438,93884629,17707777,18,2614073522232591437385700580358090820184738012539028029⟩,
      ⟨0,2,0,1,14443,96606250,7728500,37,273733479820693393721427622437067910884419239570108032806581218217841088898024509051709⟩,
      ⟨0,4,0,3,7555,97224530,0,73,9765634766601660254883799815537315548068577475045566739339619871017096844189870228064815083628011229023219⟩]),
    (39262,[
      ⟨1,0,0,0,10018,1288753,11119241,2,5669094189⟩,
      ⟨4,0,1,0,2366,5418405,22303425,2,1369022219⟩,
      ⟨4,0,3,0,1926,12779689,32850857,2,1099018099⟩,
      ⟨3,0,4,0,1950,19317625,38794025,2,1069018379⟩,
      ⟨1,0,2,0,4435,25592530,42816400,2,2299041939⟩,
      ⟨1,0,4,0,2480,33634432,46247344,2,1169023599⟩,
      ⟨0,0,1,0,10726,42496165,48225985,2,4009103169⟩,
      ⟨0,1,4,0,2769,51188377,48543959,3,1748002649024699⟩,
      ⟨0,1,2,0,5468,58375144,47621828,4,5985458007469045479⟩,
      ⟨0,3,4,0,2613,66448512,45221904,5,13702282648004279020459⟩,
      ⟨0,4,3,0,2958,73813298,41569944,6,4387706683258005739020909⟩,
      ⟨0,2,1,0,7254,79636842,37424964,7,1770018080828188618014949047759⟩,
      ⟨0,4,1,0,4470,85331250,31857000,9,766848937045816384718009539026789⟩,
      ⟨0,1,0,0,21763,90443808,24764376,13,4649343847008805181218246848289738023319046039115869⟩,
      ⟨0,4,0,1,6392,94180690,16931360,22,173786665709732591186885700480358090820084728012469027949⟩,
      ⟨0,2,0,1,14238,96467137,8547721,43,49321343316465983127763838419809935505410871894239470108031806581208216841088888024369051559⟩,
      ⟨0,8,0,5,3649,97224530,0,53,39062539066445707074653172747400586487042848246618638570088053816585818012249⟩]),
    (39380,[
      ⟨1,0,0,0,9996,1288753,11119241,2,5659094069⟩,
      ⟨4,0,1,0,2361,5418405,22303425,2,1369022199⟩,
      ⟨4,0,3,0,1921,12779689,32850857,2,1099018079⟩,
      ⟨3,0,4,0,1945,22745898,41159244,2,1069018359⟩,
      ⟨1,0,4,0,2475,33634432,46247344,2,1169023569⟩,
      ⟨0,0,1,0,10701,42496165,48225985,1,103029⟩,
      ⟨0,1,4,0,2762,54612000,48240600,2,2649024669⟩,
      ⟨0,3,4,0,2607,66448512,45221904,4,2282638004269020429⟩,
      ⟨0,4,3,0,2950,77291816,39250932,5,36706783248005729020879⟩,
      ⟨0,4,1,0,4455,85331250,31857000,8,16848927046816184718009519026749⟩,
      ⟨0,1,0,0,21677,90493601,24680073,12,21843837008805081208245848089718023229045919115689⟩,
      ⟨0,4,0,1,6358,94323434,16542108,20,166675792240982466436885700480348089819984738012439027909⟩,
      ⟨0,2,0,1,14115,96606250,7728500,38,537656841955246904463419809154255404621894189570098031806581198216840988888024299051479⟩,
      ⟨0,8,0,5,3607,97224530,0,48,390628906644570746176219622400234924539729496618638570078053816585818012229⟩]),
    (39498,[
      ⟨1,0,0,0,9966,1263661,11011903,2,5659093949⟩,
      ⟨4,0,1,0,2354,5418405,22303425,2,1369022169⟩,
      ⟨4,0,3,0,1916,12823561,32898647,2,1109018049⟩,
      ⟨3,0,4,0,1939,22745898,41159244,2,1069018329⟩,
      ⟨1,0,4,0,2468,38255594,47496228,1,23539⟩,
      ⟨0,1,4,0,2753,54612000,48240600,2,2649024629⟩,
      ⟨0,3,4,0,2598,66448512,45221904,4,2182638004259020409⟩,
      ⟨0,4,3,0,2940,77291816,39250932,5,36706683248005719020849⟩,
      ⟨0,4,1,0,4437,85437625,31733975,7,93937045816184708009499026709⟩,
      ⟨0,1,0,0,21578,90573289,24544343,10,337007804981208243847989688023139045799115519⟩,
      ⟨0,4,0,1,6320,94460704,16157752,17,261729772169966436884700480348088820084718012399027869⟩,
      ⟨0,2,0,1,13989,96750757,6770369,32,29597740368686592325669308942904621894189370098031806581188216840988878024229051399⟩,
      ⟨0,8,0,5,3565,97224530,0,41,391016019926215317278650586485480354496618638470088052816585818012209⟩]),
    (39616,[
      ⟨1,0,0,0,9946,3485365,18075265,1,93829⟩,
      ⟨4,0,3,0,1912,12776146,32846992,1,18029⟩,
      ⟨3,0,4,0,1936,22745898,41159244,1,18309⟩,
      ⟨1,0,4,0,2463,38211282,47486544,1,23509⟩,
      ⟨0,1,4,0,2748,54612000,48240600,2,2639024599⟩,
      ⟨0,3,4,0,2592,66448512,45221904,3,2628004249020379⟩,
      ⟨0,4,3,0,2933,77370813,39193089,5,36706683238005709020819⟩,
      ⟨0,4,1,0,4425,85541416,31613132,7,93927045816084708009479026669⟩,
      ⟨0,1,0,0,21500,90656125,24402175,10,327007804981188243847689668023049045689115339⟩,
      ⟨0,4,0,1,6289,94596840,15766140,17,5400084732341436385700380348088819984718012369027819⟩,
      ⟨0,2,0,1,13880,97224530,0,30,520591906772529825668527692904621869189370098030806581188215840888878024159051319⟩]),
    (39735,[
      ⟨1,0,0,0,9921,3468465,18033015,1,93709⟩,
      ⟨4,0,3,0,1908,12823561,32898647,1,18009⟩,
      ⟨3,0,4,0,1931,22745898,41159244,1,18289⟩,
      ⟨1,0,4,0,2457,38211282,47486544,1,23479⟩,
      ⟨0,1,4,0,2741,54612000,48240600,2,2639024569⟩,
      ⟨0,3,4,0,2585,66645280,45143800,3,2618004239020349⟩,
      ⟨0,4,3,0,2924,77370813,39193089,4,6683238005699020789⟩,
      ⟨0,4,1,0,4409,88578405,27674175,7,93937044816084688009449026629⟩,
      ⟨0,4,0,1,6253,94731289,15368407,16,34385990982341436384700380338089819884708012329027779⟩,
      ⟨0,2,0,1,13759,97224530,0,28,109055009834512777904252279609369189370088031806381188215840788868024079051239⟩]),
    (39971,[
      ⟨1,0,0,0,9905,1241578,10916516,2,5599093289⟩,
      ⟨4,0,1,0,2341,5418405,22303425,2,1349022019⟩,
      ⟨4,0,3,0,1905,12823561,32898647,2,1099017929⟩,
      ⟨3,0,4,0,1928,22745898,41159244,2,1059018209⟩,
      ⟨1,0,4,0,2452,33634432,46247344,2,1159023369⟩,
      ⟨0,0,1,0,10600,42612530,48240600,1,102099⟩,
      ⟨0,1,4,0,2735,54728365,48225985,2,2609024449⟩,
      ⟨0,3,4,0,2576,66687530,45126900,4,2182588004199020249⟩,
      ⟨0,4,3,0,2911,77499090,39098640,5,35706483208005639020689⟩,
      ⟨0,4,1,0,4381,85813065,31293015,8,14343917042815884658009349026499⟩,
      ⟨0,1,0,0,21211,91060522,23691724,11,83797004804481128236846789568022569045069114549⟩,
      ⟨0,4,0,1,6162,95160744,14013972,18,35085990919840936383700280328087819784698012199027629⟩,
      ⟨0,2,0,1,13413,97224530,0,31,2062718207676114339621436648346844139270078029806281178213840688858023819050959⟩]),
    (40208,[
      ⟨1,0,0,0,9852,3468465,18033015,1,93059⟩,
      ⟨4,0,3,0,1895,18422577,38101641,1,17889⟩,
      ⟨1,0,4,0,2439,38255594,47496228,1,23309⟩,
      ⟨0,1,4,0,2719,54728365,48225985,2,2609024379⟩,
      ⟨0,3,4,0,2562,66838405,45066175,3,2578004179020199⟩,
      ⟨0,4,3,0,2893,77701237,38948479,4,6383198005619020629⟩,
      ⟨0,4,1,0,4348,85901765,31187265,7,83927042815684648009309026419⟩,
      ⟨0,1,0,0,21028,91230781,23384063,9,3804281108233846589508022389044839114199⟩,
      ⟨0,4,0,1,6094,95367722,13307124,15,71928419715935883700280318087819584688012129027549⟩,
      ⟨0,2,0,1,13199,97224530,0,25,2290586270198994874142096844089170068029806281158212840688838023679050799⟩]),
    (40444,[
      ⟨1,0,0,0,9797,3485365,18075265,1,92829⟩,
      ⟨4,0,3,0,1884,18422577,38101641,1,17849⟩,
      ⟨1,0,4,0,2425,38255594,47496228,1,23249⟩,
      ⟨0,1,4,0,2704,60340266,47176332,2,2599024319⟩,
      ⟨0,4,3,0,2874,77701237,38948479,4,6383178005589020579⟩,
      ⟨0,4,1,0,4316,89160773,26813631,6,417041815584638009269026349⟩,
      ⟨0,4,0,1,6028,95547114,12659868,13,53357340685883700080328085819584678012069027459⟩,
      ⟨0,2,0,1,12996,97224530,0,22,5332363948213621017084344039170068028806081158212840488818023539050649⟩]),
    (40681,[
      ⟨1,0,0,0,9709,3468465,18033015,1,92609⟩,
      ⟨4,0,3,0,1868,18422577,38101641,1,17799⟩,
      ⟨1,0,4,0,2404,38346152,47515884,1,23189⟩,
      ⟨0,1,4,0,2679,60340266,47176332,1,24249⟩,
      ⟨0,4,3,0,2846,77779624,38889812,3,3168005569020519⟩,
      ⟨0,4,1,0,4269,89301034,26600308,5,40815584608009219026279⟩,
      ⟨0,4,0,1,5942,95689778,12118584,11,965685882700080318084819584668012009027379⟩,
      ⟨0,2,0,1,12756,97224530,0,18,1057587058510834319039070058027806081158210840388808023409050489⟩]),
    (41154,[
      ⟨1,0,0,0,9687,3468465,18033015,1,91789⟩,
      ⟨4,0,3,0,1864,18458141,38129793,1,17649⟩,
      ⟨1,0,4,0,2398,38438465,47535735,1,22979⟩,
      ⟨0,1,4,0,2669,55023208,48187676,2,2549024019⟩,
      ⟨0,3,4,0,2508,67011712,44995696,3,2518004079019899⟩,
      ⟨0,4,3,0,2825,78110240,38639640,4,6083108005459020319⟩,
      ⟨0,4,1,0,4218,89771509,25866367,6,387037815184558009039026009⟩,
      ⟨0,4,0,1,5786,96234093,9762879,12,8479521719039870288083819184638011749027089⟩,
      ⟨0,2,0,1,12231,97224530,0,19,97931022989748309243938770038024805781118208839988778022899049949⟩]),
    (41627,[
      ⟨1,0,0,0,9530,3468465,18033015,1,91359⟩,
      ⟨4,0,3,0,1834,18458141,38129793,1,17569⟩,
      ⟨1,0,4,0,2359,38507040,47550360,1,22869⟩,
      ⟨0,1,4,0,2624,60730849,47077513,1,23899⟩,
      ⟨0,4,3,0,2774,82253138,35091936,3,3088005419020219⟩,
      ⟨0,1,0,0,19803,93642953,18313641,6,211843789178020999043009111729⟩,
      ⟨0,8,0,3,2921,97224530,0,11,2216971568638570118062819086618012989⟩]),
    (42573,[
      ⟨1,0,0,0,9439,3468465,18033015,1,89779⟩,
      ⟨4,0,3,0,1818,18583250,38228400,1,17269⟩,
      ⟨1,0,4,0,2335,38756905,47602775,1,22449⟩,
      ⟨0,1,4,0,2591,61071058,46988624,2,2439023439⟩,
      ⟨0,4,3,0,2721,78874529,38044023,3,2988005209019829⟩,
      ⟨0,4,1,0,4020,87560744,29088972,5,29814184408008589025359⟩,
      ⟨0,1,0,0,19075,94513405,16007425,7,778189840888828019569041169109409⟩,
      ⟨0,8,0,3,2743,97224530,0,12,17516946543488470098059818786598012719⟩]),
    (43519,[
      ⟨1,0,0,0,9186,3390361,17836247,1,89009⟩,
      ⟨4,0,3,0,1770,27050401,43568777,1,17129⟩,
      ⟨0,1,4,0,2519,61228193,46946679,1,23219⟩,
      ⟨0,4,3,0,2638,87251905,29497975,3,2938005129019639⟩,
      ⟨0,4,0,1,5121,97224530,0,7,4170198073818084518010929026109⟩]),
    (45412,[
      ⟨1,0,0,0,8861,3390361,17836247,1,86019⟩,
      ⟨4,0,3,0,1709,27185905,43635575,1,16559⟩,
      ⟨0,1,4,0,2415,62070701,46712127,1,22349⟩,
      ⟨0,4,3,0,2496,80346240,36825360,2,4739018909⟩,
      ⟨0,4,1,0,3621,92500000,20905000,3,4138007779024129⟩,
      ⟨0,4,0,1,4598,97224530,0,6,108060816784368010029025059⟩]),
    (49196,[
      ⟨1,0,0,0,8201,3375658,17798924,1,80419⟩,
      ⟨4,0,3,0,1583,27707265,43887735,1,15489⟩,
      ⟨0,1,4,0,2207,63458728,46289684,1,20719⟩,
      ⟨0,4,3,0,2228,82253138,35091936,2,4039017529⟩,
      ⟨0,4,1,0,3151,94147717,17019839,3,3668006559022329⟩,
      ⟨0,4,0,1,3801,97224530,0,4,13684028008429023129⟩]),
    (52981,[
      ⟨4,0,3,0,1356,42815673,48265431,0,0⟩,
      ⟨0,4,3,0,1883,97224530,0,1,17009⟩]),
    (60550,[
      ⟨4,0,1,0,1088,21665905,40460425,0,0⟩,
      ⟨0,1,4,0,1195,79799530,37289500,0,0⟩,
      ⟨0,1,0,0,6900,97224530,0,0,0⟩])
  ],by decide +kernel⟩
end Tang.Small.Guard
namespace Tang.Small.Guard
def Witness (A:Rule) (d:ℝ):Prop :=
  ∃ (l u:ℕ) (gs:List Probe),(l:ℝ) ≤ d ∧ d ≤ u ∧ band A l u gs = true
def Covers (A:Rule) (l u:ℕ):Prop :=
  ∀ d:ℝ,(l:ℝ) ≤ d → d < u → Witness A d
def Catalog (A:Rule):Prop :=
  ∀ d:ℝ,0 ≤ d → 4*d < A.length → Witness A d
variable {A:Rule} {l m u:ℕ}
theorem Checked.covers (h:Checked A l u):Covers A l u:=by
  obtain ⟨rows,ok⟩:=h
  intro d lo hi
  induction rows generalizing l with
  | nil =>
    simp only [runBands,decide_eq_true_eq] at ok
    exact False.elim (not_lt_of_ge ((Nat.cast_le.mpr ok).trans lo) hi)
  | cons row rows ih =>
    obtain ⟨r,gs⟩:=row
    rw [runBands,Bool.and_eq_true] at ok
    rcases le_total d (r:ℝ) with h|h
    · exact ⟨l,r,gs,lo,h,ok.1⟩
    · exact ih ok.2 h
theorem Covers.glue (a:Covers A l m) (b:Covers A m u):Covers A l u:=by
  intro d lo hi
  rcases lt_or_ge d (m:ℝ) with h|h
  · exact a d lo h
  exact b d h hi
theorem Covers.finish (a:Covers A 0 u) (size:A.length = 4*u):Catalog A:=by
  intro d lo hi
  rw [size,Nat.cast_mul,Nat.cast_ofNat] at hi
  exact a d (by simpa using lo) (by linarith)
theorem bookFive:Catalog five:=fivePart0.covers.finish (by decide)
theorem bookSix:Catalog six :=
  (sixPart0.covers.glue sixPart1.covers).finish (by decide)
theorem bookSeven:Catalog seven :=
  ((((((sevenPart0.covers.glue sevenPart1.covers).glue sevenPart2.covers).glue
    sevenPart3.covers).glue sevenPart4.covers).glue sevenPart5.covers).glue
    sevenPart6.covers).finish (by decide)
end Tang.Small.Guard
open Set
namespace Tang.Small
noncomputable def costCoef (t:ℝ):=(15+8*t)/(30+36*t+9*t^2)
noncomputable def errorLog (t:ℝ):=t - t^2*costCoef t - Real.log (1+t)
lemma costDen {t:ℝ} (h:-1 < t):0 < 30+36*t+9*t^2:=by
  linarith only [h,sq_nonneg (1+t)]
lemma costDeriv {t:ℝ} (h:-1 < t) :
    HasDerivAt errorLog (9*t^5/((1+t)*(30+36*t+9*t^2)^2)) t:=by
  have dt:=hasDerivAt_id' t
  have lo:0 < 1+t:=by linarith only [h]
  have hq:=costDen h
  have p:=(dt.const_mul 8).const_add 15
  have q:=((dt.const_mul 36).const_add 30).add ((dt.pow 2).const_mul 9)
  convert! ((dt.sub ((dt.pow 2).mul (p.div q hq.ne'))).sub
    ((dt.const_add 1).log lo.ne')) using 1
  simp only [Pi.div_apply,Pi.pow_apply,Pi.add_apply]
  field_simp
  linear_combination t * mul_inv_cancel₀ (pow_ne_zero 2 hq.ne')
lemma costLog {t:ℝ} (h:-1 < t) :
    Real.log (1+t) ≤ t-t^2*costCoef t:=by
  have e:errorLog 0 = 0:=by simp [errorLog]
  have nonneg:errorLog 0 ≤ errorLog t:=by
    rcases le_total 0 t with low|high
    · have m:MonotoneOn errorLog (Icc 0 t):=by
        refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) ?_ ?_ ?_
        · exact fun _ hx => (costDeriv (lt_of_lt_of_le (by norm_num) hx.1)).continuousAt.continuousWithinAt
        · exact fun _ hx => (costDeriv (lt_of_lt_of_le (by norm_num)
            (interior_subset hx).1)).differentiableAt.differentiableWithinAt
        intro x hx
        have x0:=(interior_subset hx).1
        rw [(costDeriv (lt_of_lt_of_le (by norm_num) x0)).deriv]
        positivity
      exact m (left_mem_Icc.mpr low) (right_mem_Icc.mpr low) low
    have m:AntitoneOn errorLog (Icc t 0):=by
      refine antitoneOn_of_deriv_nonpos (convex_Icc _ _) ?_ ?_ ?_
      · exact fun _ hx => (costDeriv (h.trans_le hx.1)).continuousAt.continuousWithinAt
      · exact fun _ hx =>
          (costDeriv (h.trans_le (interior_subset hx).1)).differentiableAt.differentiableWithinAt
      intro x hx
      have xm:=h.trans_le (interior_subset hx).1
      have xh:0 < 1+x:=by linarith only [xm]
      rw [(costDeriv xm).deriv,pow_succ x 4]
      exact div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (by norm_num)
          (mul_nonpos_of_nonneg_of_nonpos (by positivity) (interior_subset hx).2)) (by positivity)
    exact m (left_mem_Icc.mpr high) (right_mem_Icc.mpr high) high
  exact sub_nonneg.mp (e ▸ nonneg:0 ≤ errorLog t)
lemma costLower {w t:ℝ} (hw:0 ≤ w) (ht:-1 < t) (hle:t ≤ w) :
    costCoef w ≤ costCoef t:=by
  unfold costCoef
  apply (div_le_div_iff₀ (costDen (by linarith only [hw])) (costDen ht)).mpr
  have h₀:0 ≤ t+1:=by linarith only [ht]
  have h₁:0 ≤ 165+135*(t+1)+63*w+72*(t+1)*w:=by positivity
  linarith only [mul_nonneg (sub_nonneg.mpr hle) h₁]
noncomputable def expDiff (t:ℝ):=Real.log (16+t) - Real.log (16-t) - t/8
lemma expDiffD {t:ℝ} (ht:t ∈ Ico (0:ℝ) 16) :
    HasDerivAt expDiff (t^2/(8*(16+t)*(16-t))) t:=by
  have ha:0 < 16+t:=by linarith only [ht.1]
  have hb:=sub_pos.mpr ht.2
  have d:=hasDerivAt_id' t
  convert! ((((d.const_add 16).log ha.ne').sub ((d.const_sub 16).log hb.ne')).sub
    (d.div_const 8)) using 1
  field_simp
  ring
lemma expRatio {t:ℝ} (ht:0 ≤ t) (hu:t < 16) :
    Real.exp t ≤ ((16+t)/(16-t))^8:=by
  have m:MonotoneOn expDiff (Ico (0:ℝ) 16):=by
    refine monotoneOn_of_deriv_nonneg (convex_Ico _ _)
      (fun x hx => (expDiffD hx).continuousAt.continuousWithinAt)
      (fun x hx => (expDiffD (interior_subset hx)).differentiableAt.differentiableWithinAt) ?_
    intro x hx
    have hy:=interior_subset hx
    have xp:=hy.1
    have xq:=sub_pos.mpr hy.2
    rw [(expDiffD hy).deriv]
    positivity
  have h:=m ⟨le_rfl,by norm_num⟩ ⟨ht,hu⟩ ht
  have hd:=sub_pos.mpr hu
  apply (Real.le_log_iff_exp_le (by positivity)).mp
  rw [Real.log_pow,Nat.cast_ofNat,Real.log_div (by positivity) hd.ne']
  simp only [expDiff,add_zero,sub_zero,sub_self,zero_div] at h
  linarith only [h]
end Tang.Small
namespace Tang.Small
variable {M X V S T:ℝ}
noncomputable def scoreTerm (X M V S T y:ℝ) :=
  let t:=(X*(y-M)+V)/S
  t-t^2*costCoef (T/S)
theorem scoreUpper (hx:0 < X) (hs:0 < S) (ht:0 ≤ T)
    (es:S = M*X-V) (et:T = X^2+V)
    {y:ℝ} (hy:0 ≤ y) (hu:y ≤ M+X) :
    y ≤ S/X * Real.exp (scoreTerm X M V S T y):=by
  rcases hy.eq_or_lt with rfl|yp
  · positivity
  let t:=(X*(y-M)+V)/S
  have eq:1+t = X*y/S:=by
    unfold t
    field_simp
    rw [es]
    ring
  have pos:0 < 1+t:=eq.symm ▸ (by positivity:0 < X*y/S)
  have lo:-1 < t:=by linarith only [pos]
  have hi:t ≤ T/S:=by
    apply div_le_div_of_nonneg_right _ hs.le
    rw [et]
    linarith only [mul_le_mul_of_nonneg_left hu hx.le]
  have pen:=costLower (div_nonneg ht hs.le) lo hi
  have l:Real.log (1+t) ≤ scoreTerm X M V S T y :=
    (costLog lo).trans (sub_le_sub_left (mul_le_mul_of_nonneg_left pen (sq_nonneg t)) _)
  calc
    _ = S/X*(1+t):=by rw [eq]; field_simp
    _ ≤ _:=mul_le_mul_of_nonneg_left ((Real.log_le_iff_le_exp pos).mp l) (by positivity)
theorem scoreFormula (hs:0 < S) (ht:0 ≤ T) (V:ℝ) :
    5*V/S-(5*V*T/S^2)*costCoef (T/S) =
      5*V*(30*S^2+21*S*T+T^2)/(S*(30*S^2+36*S*T+9*T^2)):=by
  have hq:0 < 30*S^2+36*S*T+9*T^2:=by positivity
  have h:costCoef (T/S) = S*(15*S+8*T)/(30*S^2+36*S*T+9*T^2):=by
    unfold costCoef
    have:=costDen (show -1 < T/S by linarith only [div_nonneg ht hs.le])
    field_simp
  rw [h]
  field_simp
  ring
theorem scoreTotal {ι:Type*} (I:Finset ι) (card:I.card = 5)
    (y:ι → ℝ) (hs:0 < S) (ht:0 ≤ T) (et:T = X^2+V)
    (mean:∑ i ∈ I,y i = 5*M) (var:5*V ≤ ∑ i ∈ I,(y i-M)^2) :
    ∑ i ∈ I,scoreTerm X M V S T (y i) ≤
      5*V*(30*S^2+21*S*T+T^2)/(S*(30*S^2+36*S*T+9*T^2)):=by
  have center:∑ i ∈ I,(y i-M) = 0:=by
    rw [Finset.sum_sub_distrib,mean,Finset.sum_const,card,nsmul_eq_mul,Nat.cast_ofNat,sub_self]
  let t:=fun i => (X*(y i-M)+V)/S
  have e:∑ i ∈ I,t i = 5*V/S:=by
    unfold t
    rw [← Finset.sum_div,Finset.sum_add_distrib,← Finset.mul_sum,center,
      mul_zero,zero_add,Finset.sum_const,card,nsmul_eq_mul,Nat.cast_ofNat]
  have v:5*V*T/S^2 ≤ ∑ i ∈ I,(t i)^2:=by
    have f (i:ι):(t i)^2 =
        (X^2*(y i-M)^2+(2*X*V)*(y i-M)+V^2)/S^2:=by
      unfold t
      rw [div_pow]
      ring
    simp_rw [f]
    rw [← Finset.sum_div,Finset.sum_add_distrib,Finset.sum_add_distrib,
      ← Finset.mul_sum,← Finset.mul_sum,center,Finset.sum_const,card,nsmul_eq_mul,
      Nat.cast_ofNat,et]
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    linarith only [mul_le_mul_of_nonneg_left var (sq_nonneg X)]
  have pos:0 ≤ costCoef (T/S):=by unfold costCoef; positivity
  change ∑ i ∈ I,(t i-(t i)^2*costCoef (T/S)) ≤ _
  rw [Finset.sum_sub_distrib,e,← Finset.sum_mul,← scoreFormula hs ht V]
  exact sub_le_sub_left (mul_le_mul_of_nonneg_right v pos) _
theorem productUpper {ι:Type*} (I:Finset ι) (card:I.card = 5)
    (y:ι → ℝ) (hx:0 < X) (hs:0 < S) (ht:0 ≤ T)
    (es:S = M*X-V) (et:T = X^2+V)
    (mean:∑ i ∈ I,y i = 5*M) (var:5*V ≤ ∑ i ∈ I,(y i-M)^2)
    (lo:∀ i ∈ I,0 ≤ y i) (hi:∀ i ∈ I,y i ≤ M+X) :
    ∏ i ∈ I,y i ≤
      (S/X)^5 * Real.exp (5*V*(30*S^2+21*S*T+T^2)/(S*(30*S^2+36*S*T+9*T^2))):=by
  have up:=Finset.prod_le_prod₀ lo (fun i h => scoreUpper hx hs ht es et (lo i h) (hi i h))
  rw [Finset.prod_mul_distrib,Finset.prod_const,card,← Real.exp_sum] at up
  exact up.trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (scoreTotal I card y hs ht et mean var)) (by positivity))
end Tang.Small
namespace Tang.Small.Guard
def Lift {n:ℕ} (I:Finset (Fin n)) (f:Fin n → ℝ) (M X V:ℝ):Prop :=
  ∃ y:Fin n → ℝ,(∀ i ∈ I,f i ≤ y i) ∧ (∀ i ∈ I,y i ≤ M+X) ∧
    (∑ i ∈ I,y i = 5*M) ∧ 5*V ≤ ∑ i ∈ I,(y i-M)^2
lemma ratioBound {P X S D E A:ℝ}
    (hp:0 ≤ P) (hx:0 < X) (hd:0 ≤ D) (he:0 < E) (hs:0 < S)
    (small:D < 16*E)
    (bound:P*S^5*(16*E+D)^8 < A*X^5*(16*E-D)^8) :
    P*((S/X)^5 * Real.exp (D/E)) < A:=by
  have low:=sub_pos.mpr small
  have h:=expRatio (div_nonneg hd he.le) ((div_lt_iff₀ he).mpr small)
  rw [show (16+D/E)/(16-D/E) = (16*E+D)/(16*E-D) by field_simp] at h
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left h (by positivity)) hp) ?_
  rw [div_pow,div_pow]
  field_simp
  linarith only [bound]
variable {n m p x v:ℕ} {I:Finset (Fin n)} {f:Fin n → ℝ}
theorem sharpBound (card:I.card = n-2) (hf:∀ i ∈ I,0 ≤ f i)
    (lift:n = 7 → 0 < v → Lift I f m x v)
    (ok:sharper n m p x v = true) :
    (p:ℝ)*(∏ i ∈ I,f i) < (scale:ℝ)^(2*n):=by
  let w:=min v (m*x/2)
  let s:=m*x-w
  let t:=x^2+w
  let d:=5*w*(30*s^2+21*s*t+t^2)
  let e:=s*(30*s^2+36*s*t+9*t^2)
  have valid:((n = 7 ∧ 0 < w) ∧ d < 16*e) ∧
      p*s^5*(16*e+d)^8 < scale^(2*n)*x^5*(16*e-d)^8:=by
    simpa only [sharper,Bool.and_eq_true,decide_eq_true_eq] using ok
  obtain ⟨⟨⟨hn,hw⟩,hd⟩,h⟩:=valid
  have size:I.card = 5:=by omega
  have wv:w ≤ v:=min_le_left _ _
  have wx:w ≤ m*x/2:=min_le_right _ _
  have xp:0 < x:=Nat.pos_of_ne_zero (by intro he; rw [he,mul_zero] at wx; omega)
  have sl:w < m*x:=by omega
  have sp:0 < s:=Nat.sub_pos_of_lt sl
  have ep:0 < e:=by omega
  obtain ⟨y,hy,cap,mean,var⟩:=lift hn (hw.trans_le wv)
  have var':5*(w:ℝ) ≤ ∑ i ∈ I,(y i-m)^2 :=
    le_trans (by gcongr) var
  have comp:∏ i ∈ I,y i ≤
      ((s:ℝ)/x)^5 * Real.exp ((d:ℝ)/e):=by
    have hs:(s:ℝ) = (m:ℝ)*x-w:=by rw [show s = m*x-w by rfl,Nat.cast_sub sl.le,Nat.cast_mul]
    have ht:(t:ℝ) = (x:ℝ)^2+w:=by unfold t; push_cast; rfl
    have prod:=productUpper I size y (Nat.cast_pos.mpr xp) (Nat.cast_pos.mpr sp)
      (Nat.cast_nonneg t) hs ht mean var' (fun i hi => (hf i hi).trans (hy i hi)) cap
    unfold d e
    push_cast
    exact prod
  have h₁:(d:ℝ) < 16*e:=by exact_mod_cast hd
  have h₂:(p:ℝ)*(s:ℝ)^5*(16*e+d)^8 < (scale:ℝ)^(2*n)*(x:ℝ)^5*(16*e-d)^8:=by
    have hc:=(Nat.cast_lt (α:=ℝ)).mpr h
    simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_add,Nat.cast_sub hd.le,Nat.cast_ofNat] at hc
    exact hc
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left
    ((Finset.prod_le_prod₀ hf hy).trans comp) (Nat.cast_nonneg _))
    (ratioBound (Nat.cast_nonneg _) (Nat.cast_pos.mpr xp) (Nat.cast_nonneg _)
      (Nat.cast_pos.mpr ep) (Nat.cast_pos.mpr sp) h₁ h₂)
theorem productPass (card:I.card = n-2) (hf:∀ i ∈ I,0 ≤ f i)
    (mean:∑ i ∈ I,f i ≤ I.card*(m:ℝ))
    (lift:n = 7 → 0 < v → Lift I f m x v)
    (ok:(decide (p*m^(n-2) < scale^(2*n)) || sharper n m p x v) = true) :
    (p:ℝ)*(∏ i ∈ I,f i) < (scale:ℝ)^(2*n):=by
  rw [Bool.or_eq_true] at ok
  rcases ok with direct|sharp
  · have h:(p:ℝ)*(m:ℝ)^(n-2) < (scale:ℝ)^(2*n):=by
      exact_mod_cast of_decide_eq_true direct
    rw [← card] at h
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (finiteMean hf mean) (Nat.cast_nonneg _)) h
  exact sharpBound card hf lift sharp
end Tang.Small.Guard
open scoped ComplexConjugate
namespace Tang.Small.Guard
noncomputable def dot (z w:ℂ):ℝ:=(z * conj w).re
lemma dotCart (z w:ℂ):dot z w = z.re*w.re+z.im*w.im:=by
  simp [dot,Complex.mul_re]
lemma dotLe (z w:ℂ):|dot z w| ≤ ‖z‖*‖w‖ :=
  (Complex.abs_re_le_norm _).trans_eq (by rw [norm_mul,Complex.norm_conj])
lemma dotSum {ι:Type*} (z:ℂ) (f:ι → ℂ) (s:Finset ι) :
    ∑ i ∈ s,dot z (f i) = dot z (∑ i ∈ s,f i):=by
  simp only [dot,map_sum,Finset.mul_sum,Complex.re_sum]
lemma dotSquare (z w:ℂ) :
    2*(dot z w)^2 = ‖z‖^2*‖w‖^2 + dot (z^2) (w^2):=by
  rw [Complex.sq_norm,Complex.sq_norm]
  simp only [dotCart,Complex.normSq_apply,pow_two,
    Complex.mul_re,Complex.mul_im]
  ring
lemma secondScaled {a:Fin 7 → ℂ} (ha:∀ i,99980 ≤ ‖a i‖)
    (hs:‖∑ i,(a i)^2‖ ≤ 1170000000) (z:ℂ) :
    34400000000*‖z‖^2 ≤ ∑ i,(dot z (a i))^2:=by
  have low:7*(99980:ℝ)^2 ≤ ∑ i,‖a i‖^2:=by
    have h:=Finset.sum_le_sum (s:=Finset.univ)
      (fun i _ => pow_le_pow_left₀ (by norm_num) (ha i) 2)
    simpa using h
  have ht:-(‖z‖^2*1170000000) ≤ dot (z^2) (∑ i,(a i)^2):=by
    apply neg_le.mpr
    refine (neg_le_abs _).trans ((dotLe ..).trans ?_)
    rw [norm_pow]
    gcongr
  have eq:=Finset.sum_congr (s₁:=Finset.univ) rfl (fun i _ => dotSquare z (a i))
  rw [← Finset.mul_sum,Finset.sum_add_distrib,← Finset.mul_sum,
    dotSum (f:=fun i => (a i)^2)] at eq
  linarith only [ht,eq,sq_nonneg ‖z‖,mul_le_mul_of_nonneg_left low (sq_nonneg ‖z‖)]
structure Cloud (A:Rule) (a:Fin A.n → ℂ):Prop where
  size:2 < A.n
  upper:∀ i,‖a i‖ ≤ scale
  lower:∀ i,(A.radius:ℝ) ≤ ‖a i‖
  first:‖∑ i,a i‖ ≤ A.moment
  second:A.n = 7 → ∀ z:ℂ,34400000000*‖z‖^2 ≤ ∑ i,(dot z (a i))^2
structure Pair (A:Rule) (a:Fin A.n → ℂ) (i j:Fin A.n) (c:ℝ) (v:ℂ):Prop where
  data:Cloud A a
  ne:j ≠ i
  left:a i = (c:ℂ) + v
  right:a j = (c:ℂ) - v
variable {A:Rule} {a:Fin A.n → ℂ} {i j:Fin A.n} {c:ℝ} {v:ℂ}
def rest {n:ℕ} (i j:Fin n):=(Finset.univ.erase i).erase j
lemma Pair.size (P:Pair A a i j c v):(rest i j).card = A.n-2:=by
  rw [rest,Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨P.ne,Finset.mem_univ _⟩),
    Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ,Fintype.card_fin]
  omega
lemma Pair.remaining (P:Pair A a i j c v) (z:ℂ) :
    ∑ k ∈ rest i j,dot z (a k) = dot z (∑ k,a k) - 2*c*z.re:=by
  rw [← dotSum,← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase (Finset.univ.erase i) _ (Finset.mem_erase.mpr ⟨P.ne,Finset.mem_univ _⟩)]
  unfold rest
  rw [P.left,P.right,dotCart,dotCart]
  simp only [Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im,
    Complex.ofReal_re,Complex.ofReal_im]
  ring
lemma Pair.remainingSq (P:Pair A a i j c v) (z:ℂ) :
    ∑ k ∈ rest i j,(dot z (a k))^2 =
      (∑ k,(dot z (a k))^2) - 2*((c*z.re)^2+(dot z v)^2):=by
  rw [← Finset.add_sum_erase Finset.univ (fun k => (dot z (a k))^2) (Finset.mem_univ i),
    ← Finset.add_sum_erase (Finset.univ.erase i) _ (Finset.mem_erase.mpr ⟨P.ne,Finset.mem_univ _⟩)]
  unfold rest
  rw [P.left,P.right,dotCart,dotCart,dotCart]
  simp only [Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im,
    Complex.ofReal_re,Complex.ofReal_im]
  ring
end Tang.Small.Guard
namespace Tang.Small.Guard
structure Envelope (c:ℝ) (v z:ℂ) (h H R l C δ:ℝ):Prop where
  floor:h ≤ ‖z‖^2
  upper:‖z‖^2 ≤ H
  radius:‖z‖ ≤ R
  nonneg:0 ≤ c*z.re
  below:l ≤ c*z.re
  above:c*z.re ≤ C
  angle:|dot z v| ≤ δ
variable {A:Rule} {a:Fin A.n → ℂ} {i j:Fin A.n} {c:ℝ} {v z:ℂ}
variable {h H R l C δ M X V:ℝ}
lemma Pair.sumLimits (P:Pair A a i j c v) (B:Envelope c v z h H R l C δ) :
    let D:=∑ k ∈ rest i j,dot z (a k)
    (-(A.moment:ℝ)*R-2*C ≤ D) ∧ D ≤ A.moment*R-2*l:=by
  rw [P.remaining z]
  have h₀:|dot z (∑ k,a k)| ≤ A.moment*R:=by
    rw [mul_comm]
    exact (dotLe ..).trans (mul_le_mul B.radius P.data.first (norm_nonneg _)
      ((norm_nonneg _).trans B.radius))
  obtain ⟨lo,hi⟩:=abs_le.mp h₀
  exact ⟨by linarith only [lo,B.above],by linarith only [hi,B.below]⟩
lemma Pair.factorCap (P:Pair A a i j c v) (B:Envelope c v z h H R l C δ)
    (k:Fin A.n) :
    ‖z-a k‖^2 ≤ (scale:ℝ)^2+H-2*dot z (a k):=by
  rw [Complex.sq_norm,Complex.normSq_sub,← Complex.sq_norm,← Complex.sq_norm]
  unfold dot
  linarith only [B.upper,pow_le_pow_left₀ (norm_nonneg _) (P.data.upper k) 2]
lemma Pair.meanBound (P:Pair A a i j c v) (B:Envelope c v z h H R l C δ)
    (avg:(((A.n-2:ℕ):ℝ))*((scale:ℝ)^2+H)+4*C+2*A.moment*R ≤ ((A.n-2:ℕ):ℝ)*M) :
    ∑ k ∈ rest i j,‖z-a k‖^2 ≤ (rest i j).card*M:=by
  refine (Finset.sum_le_sum (fun k _ => P.factorCap B k)).trans ?_
  rw [Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,← Finset.mul_sum,P.size]
  linarith only [avg,(P.sumLimits B).1]
lemma varianceIdentity {ι:Type*} {I:Finset ι} (card:I.card = 5)
    (f:ι → ℝ) (M:ℝ) :
    let D:=∑ k ∈ I,f k
    ∑ k ∈ I,(M+2*D/5-2*f k-M)^2 = 4*(∑ k ∈ I,(f k)^2)-4*D^2/5:=by
  intro D
  have eq (k:ι):(M+2*D/5-2*f k-M)^2 =
      4*(f k)^2-(8*D/5)*f k+4*D^2/25:=by ring
  simp_rw [eq]
  rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.mul_sum,
    Finset.sum_const,card,nsmul_eq_mul,Nat.cast_ofNat]
  unfold D
  ring
lemma Pair.liftBound (P:Pair A a i j c v) (B:Envelope c v z h H R l C δ)
    (hn:A.n = 7)
    (avg:5*((scale:ℝ)^2+H)+4*C+2*A.moment*R ≤ 5*M)
    (cap:(10*(scale:ℝ)+2*A.moment)*R-4*l ≤ 5*X)
    (var:25*V ≤ 20*34400000000*h-40*(C^2+δ^2)-4*(2*C+A.moment*R)^2) :
    Lift (rest i j) (fun k => ‖z-a k‖^2) M X V:=by
  have card:(rest i j).card = 5:=P.size.trans (by omega)
  let D:=∑ k ∈ rest i j,dot z (a k)
  obtain ⟨lo,hi⟩:=P.sumLimits B
  change -(A.moment:ℝ)*R-2*C ≤ D at lo
  change D ≤ A.moment*R-2*l at hi
  have Dcap:|D| ≤ 2*C+A.moment*R:=by
    apply abs_le.mpr
    constructor
    · linarith only [lo]
    · rw [show D = _ from P.remaining z]
      have h₀:|dot z (∑ k,a k)| ≤ R*A.moment :=
        (dotLe ..).trans (mul_le_mul B.radius P.data.first (norm_nonneg _)
          ((norm_nonneg _).trans B.radius))
      linarith only [(abs_le.mp h₀).2,B.nonneg,B.above]
  refine ⟨fun k => M+2*D/5-2*dot z (a k),?_,?_,?_,?_⟩
  · intro k _
    linarith only [lo,avg,P.factorCap B k]
  · intro k _
    have bd:|dot z (a k)| ≤ R*scale :=
      (dotLe ..).trans (mul_le_mul B.radius (P.data.upper k) (norm_nonneg _)
        ((norm_nonneg _).trans B.radius))
    linarith only [(abs_le.mp bd).1,hi,cap]
  · rw [Finset.sum_sub_distrib,Finset.sum_const,card,nsmul_eq_mul,Nat.cast_ofNat,
      ← Finset.mul_sum]
    unfold D
    ring
  · have q:=pow_le_pow_left₀ (abs_nonneg _) Dcap 2
    have r:=pow_le_pow_left₀ (abs_nonneg _) B.angle 2
    have u:=pow_le_pow_left₀ B.nonneg B.above 2
    rw [sq_abs] at q r
    rw [varianceIdentity card (fun k => dot z (a k)) M,P.remainingSq z]
    unfold D at q
    linarith only [q,r,u,B.floor,var,P.data.second hn z]
end Tang.Small.Guard
open Tang.Cert
namespace Tang.Small.Guard
theorem meanRound {N:ℕ} (hn:0 < N) (H C E R:ℕ) :
    (N:ℝ)*((scale:ℝ)^2+H)+4*C+2*E*R ≤
      (N:ℝ)*((scale^2+H+(4*C+2*E*R)/N+1:ℕ):ℝ):=by
  have h:=(div_le_iff₀ (Nat.cast_pos.mpr hn:(0:ℝ) < N)).mp (roundedUp (4*C+2*E*R) N hn)
  push_cast at h ⊢
  linarith only [h]
theorem capRound (E R l:ℕ) :
    (10*(scale:ℝ)+2*E)*R-4*l ≤ 5*((((10*scale+2*E)*R-4*l)/5+1:ℕ):ℝ):=by
  let z:=(10*scale+2*E)*R-4*l
  have h:=(div_le_iff₀ (by norm_num:(0:ℝ) < (↑(5:ℕ)))).mp (roundedUp z 5 (by decide))
  have k:=(gapUpper ((10*scale+2*E)*R) (4*l)).trans h
  unfold z at k
  push_cast at k ⊢
  linarith only [k]
theorem floorDiff (u v t:ℕ) (h:0 < (u-v-t)/25) :
    25*(((u-v-t)/25:ℕ):ℝ) ≤ (u:ℝ)-v-t:=by
  have hi:v ≤ u:=by omega
  have hj:t ≤ u-v:=by omega
  rw [← Nat.cast_sub hi,← Nat.cast_sub hj,mul_comm]
  exact_mod_cast Nat.div_mul_le_self (u-v-t) 25
variable {A:Rule} {a:Fin A.n → ℂ} {i j:Fin A.n} {c:ℝ} {v z:ℂ}
variable {h H R l C δ p:ℕ}
theorem Pair.box (P:Pair A a i j c v) (B:Envelope c v z h H R l C δ)
    (pair:‖z-a i‖^2 * ‖z-a j‖^2 ≤ p) :
    let m:=scale^2+H+(4*C+2*A.moment*R)/(A.n-2)+1
    let X:=((10*scale+2*A.moment)*R-4*l)/5+1
    let V:=(20*34400000000*h-40*(C^2+δ^2)-4*(2*C+A.moment*R)^2)/25
    (decide (p*m^(A.n-2) < scale^(2*A.n)) || sharper A.n m p X V) = true →
      (∏ k,‖z-a k‖^2) < (scale:ℝ)^(2*A.n):=by
  intro m X V ok
  have avg:=meanRound (Nat.sub_pos_of_lt P.data.size) H C A.moment R
  let f (k:Fin A.n):=‖z-a k‖^2
  have lift (hn:A.n = 7) (hv:0 < V):Lift (rest i j) f m X V:=by
    have card:A.n-2 = 5:=by omega
    have av:5*((scale:ℝ)^2+H)+4*C+2*A.moment*R ≤ 5*(m:ℝ):=by
      change ((A.n-2:ℕ):ℝ)*((scale:ℝ)^2+H)+4*C+2*A.moment*R ≤ ((A.n-2:ℕ):ℝ)*m at avg
      rwa [card,Nat.cast_ofNat] at avg
    have vv:=floorDiff (20*34400000000*h) (40*(C^2+δ^2)) (4*(2*C+A.moment*R)^2) hv
    simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_add,Nat.cast_ofNat] at vv
    exact P.liftBound B hn av (capRound A.moment R l) vv
  have pass:=productPass P.size (fun _ _ => sq_nonneg _) (P.meanBound B avg) lift ok
  have e:(∏ k,f k) = f i * f j * ∏ k ∈ rest i j,f k:=by
    rw [← Finset.mul_prod_erase Finset.univ f (Finset.mem_univ i),
      ← Finset.mul_prod_erase (Finset.univ.erase i) f
        (Finset.mem_erase.mpr ⟨P.ne,Finset.mem_univ _⟩),mul_assoc]
    rfl
  change (∏ k,f k) < _
  rw [e]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right pair
    (Finset.prod_nonneg (fun _ _ => sq_nonneg _))) pass
end Tang.Small.Guard
namespace Tang.Small.Guard
lemma normCoord (z:ℂ):‖z‖^2 = z.re^2+z.im^2:=by
  rw [Complex.sq_norm,Complex.normSq_apply]
  ring
structure Safe (A:Rule):Prop where
  height:(70000:ℝ)^2+((A.length:ℝ)/4)^2 ≤ (A.radius:ℝ)^2
  error:(scale:ℝ)^2-(A.radius:ℝ)^2 ≤ 4*70000*A.gap
structure Position (A:Rule) (l u:ℕ) (c:ℝ) (v:ℂ):Prop where
  low:((A.radius^2-u^2).sqrt:ℝ) ≤ c
  high:c ≤ (((scale^2-l^2).sqrt+1:ℕ):ℝ)
  horiz:|v.re| ≤ A.gap
  startY:((l-A.gap:ℕ):ℝ) ≤ v.im
  upto:v.im ≤ u
variable {A:Rule} {a:Fin A.n → ℂ} {i j:Fin A.n} {c:ℝ} {v:ℂ}
variable {l u:ℕ}
lemma Pair.coords (P:Pair A a i j c v) :
    (A.radius:ℝ)^2 ≤ c^2+‖v‖^2 ∧ c^2+‖v‖^2 ≤ (scale:ℝ)^2 ∧
      |4*c*v.re| ≤ (scale:ℝ)^2-(A.radius:ℝ)^2:=by
  have left:‖a i‖^2 = c^2+‖v‖^2+2*c*v.re:=by
    rw [P.left,normCoord,normCoord]
    simp only [Complex.add_re,Complex.add_im,Complex.ofReal_re,Complex.ofReal_im]
    ring
  have right:‖a j‖^2 = c^2+‖v‖^2-2*c*v.re:=by
    rw [P.right,normCoord,normCoord]
    simp only [Complex.sub_re,Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im]
    ring
  have hi:=pow_le_pow_left₀ (Nat.cast_nonneg _) (P.data.lower i) 2
  have hj:=pow_le_pow_left₀ (Nat.cast_nonneg _) (P.data.lower j) 2
  have ui:=pow_le_pow_left₀ (norm_nonneg _) (P.data.upper i) 2
  have uj:=pow_le_pow_left₀ (norm_nonneg _) (P.data.upper j) 2
  rw [abs_le]
  exact ⟨by linarith,by linarith,by linarith,by linarith⟩
lemma Pair.position (P:Pair A a i j c v) (safe:Safe A)
    (hc:0 ≤ c) (hv:0 ≤ v.im) (sep:4*‖v‖ ≤ A.length)
    (lo:(l:ℝ) ≤ ‖v‖) (hi:‖v‖ ≤ u):Position A l u c v:=by
  obtain ⟨lower,upper,xgap⟩:=P.coords
  have ch:70000 ≤ c:=by
    have cap:‖v‖ ≤ (A.length:ℝ)/4:=by linarith only [sep]
    apply le_of_sq_le_sq _ hc
    linarith only [pow_le_pow_left₀ (norm_nonneg _) cap 2,lower,safe.height]
  have hx:|v.re| ≤ A.gap:=by
    rw [abs_mul,abs_of_nonneg (show 0 ≤ 4*c by positivity)] at xgap
    linarith only [xgap,safe.error,mul_le_mul_of_nonneg_right ch (abs_nonneg v.re)]
  refine ⟨?_,?_,hx,?_,(Complex.im_le_norm _).trans hi⟩
  · rw [← Real.sqrt_sq hc]
    apply rootLower
    rw [castGap]
    push_cast
    exact max_le (by linarith only [lower,pow_le_pow_left₀ (norm_nonneg _) hi 2]) (sq_nonneg c)
  · rw [← Real.sqrt_sq hc]
    apply rootUpper
    refine le_trans ?_ (gapUpper _ _)
    push_cast
    linarith only [upper,pow_le_pow_left₀ (Nat.cast_nonneg _) lo 2]
  · have h:‖v‖ ≤ |v.re|+v.im:=by
      apply le_of_sq_le_sq _ (by positivity)
      rw [normCoord]
      linarith only [sq_abs v.re,mul_nonneg (abs_nonneg v.re) hv]
    rw [castGap]
    exact max_le (by linarith only [h,hx,lo]) hv
lemma Cloud.reflect (K:Cloud A a):Cloud A (fun k => conj (a k)):=by
  refine ⟨K.size,fun i => by simpa using K.upper i,fun i => by simpa using K.lower i,
    ?_,?_⟩
  · rw [← map_sum,Complex.norm_conj]
    exact K.first
  intro h z
  have eq (w:ℂ):dot z (conj w) = dot (conj z) w:=by simp [dotCart]
  simpa only [Complex.norm_conj,eq] using K.second h (conj z)
lemma Pair.reflect (P:Pair A a i j c v) :
    Pair A (fun k => conj (a k)) j i c (-conj v):=by
  refine ⟨P.data.reflect,P.ne.symm,?_,?_⟩
  · simp [P.right,sub_eq_add_neg]
  · simp [P.left]
lemma Position.reflect (Q:Position A l u c v):Position A l u c (-conj v) :=
  ⟨Q.low,Q.high,by simpa using Q.horiz,by simpa using Q.startY,by simpa using Q.upto⟩
end Tang.Small.Guard
namespace Tang.Small.Guard
noncomputable def Probe.dx (g:Probe):ℝ:=(g.xp:ℝ)-g.xm
noncomputable def Probe.dy (g:Probe):ℝ:=(g.yp:ℝ)-g.ym
noncomputable def Probe.move (g:Probe) (t:ℝ):ℂ:=⟨g.dx*t,g.dy*t⟩
variable {t:ℝ} {m w:ℕ}
lemma coordCap (p q:ℕ) (ht:0 ≤ t) (hw:t ≤ w) :
    |((p:ℝ)-q)*t| ≤ ((p:ℝ)+q)*w:=by
  rw [abs_mul,abs_of_nonneg ht]
  have h:|(p:ℝ)-q| ≤ (p:ℝ)+q :=
    abs_le.mpr ⟨by linarith only [Nat.cast_nonneg (α:=ℝ) p],
      by linarith only [Nat.cast_nonneg (α:=ℝ) q]⟩
  exact mul_le_mul h hw ht (by positivity)
lemma absBounds {l u:ℕ} {x:ℝ} (p q:ℕ) (hl:(l:ℝ) ≤ x) (hu:x ≤ u)
    (hm:(m:ℝ) ≤ t) (hw:t ≤ w) :
    ((max (l+p*m-q*w) (q*m-(u+p*w)):ℕ):ℝ) ≤ |x+((p:ℝ)-q)*t| ∧
      |x+((p:ℝ)-q)*t| ≤ ((max (u+p*w-q*m) (q*w-(l+p*m)):ℕ):ℝ):=by
  have pm:=mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg p)
  have pw:=mul_le_mul_of_nonneg_left hw (Nat.cast_nonneg p)
  have qm:=mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg q)
  have qw:=mul_le_mul_of_nonneg_left hw (Nat.cast_nonneg q)
  rw [Nat.cast_max,Nat.cast_max,castGap,castGap,castGap,castGap]
  push_cast
  constructor
  · refine max_le (max_le ?_ (abs_nonneg _)) (max_le ?_ (abs_nonneg _))
    · linarith only [hl,pm,qw,le_abs_self (x+((p:ℝ)-q)*t)]
    · linarith only [hu,pw,qm,neg_le_abs (x+((p:ℝ)-q)*t)]
  · apply abs_le.mpr
    constructor
    · apply neg_le.mpr
      exact le_trans (by linarith only [hl,pm,qw]) ((le_max_left _ _).trans (le_max_right _ _))
    · exact le_trans (by linarith only [hu,pw,qm]) ((le_max_left _ _).trans (le_max_left _ _))
lemma sideBounds {p P q:ℕ} {c x:ℝ} (g:Probe)
    (hp:(p:ℝ) ≤ c) (hP:c ≤ P) (hx:|x| ≤ q)
    (hm:(m:ℝ) ≤ t) (hw:t ≤ w) (guard:q+g.xm*w ≤ p+g.xp*m) :
    ((p+g.xp*m-(q+g.xm*w):ℕ):ℝ) ≤ c+x+g.dx*t ∧
      c+x+g.dx*t ≤ ((P+q+g.xp*w-g.xm*m:ℕ):ℝ):=by
  obtain ⟨xn,xp⟩:=abs_le.mp hx
  unfold Probe.dx
  constructor
  · rw [Nat.cast_sub guard]
    push_cast
    linarith only [hp,xn,mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg g.xp),
      mul_le_mul_of_nonneg_left hw (Nat.cast_nonneg g.xm)]
  · refine le_trans ?_ (gapUpper _ _)
    push_cast
    linarith only [hP,xp,mul_le_mul_of_nonneg_left hw (Nat.cast_nonneg g.xp),
      mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg g.xm)]
lemma makeEnvelope {p P a b D B q u:ℕ} {v z:ℂ} {c:ℝ}
    (pc:(p:ℝ) ≤ c) (cp:c ≤ P) (realLo:(a:ℝ) ≤ z.re) (realHi:z.re ≤ b)
    (imLo:(D:ℝ) ≤ |z.im|) (imHi:|z.im| ≤ B)
    (vx:|v.re| ≤ q) (vy:|v.im| ≤ u) :
    Envelope c v z (a^2+D^2:ℕ) (b^2+B^2:ℕ) ((b^2+B^2).sqrt+1:ℕ)
      (p*a:ℕ) (P*b:ℕ) (q*b+u*B:ℕ):=by
  have c₀:=(Nat.cast_nonneg _).trans pc
  have z₀:=(Nat.cast_nonneg _).trans realLo
  have high:‖z‖^2 ≤ ((b^2+B^2:ℕ):ℝ):=by
    rw [normCoord,← sq_abs z.im]
    push_cast
    gcongr
  refine ⟨?_,high,?_,mul_nonneg c₀ z₀,?_,?_,?_⟩
  · rw [normCoord,← sq_abs z.im]
    push_cast
    gcongr
  · exact (Real.sqrt_sq (norm_nonneg z)).symm.le.trans (rootUpper high)
  · rw [Nat.cast_mul]
    gcongr
  · rw [Nat.cast_mul]
    gcongr
  rw [dotCart]
  apply (abs_add_le ..).trans
  rw [abs_mul,abs_mul,abs_of_nonneg z₀]
  push_cast
  rw [mul_comm z.re,mul_comm |z.im|]
  gcongr
end Tang.Small.Guard
namespace Tang.Small.Guard
variable {A:Rule} {a:Fin A.n → ℂ} {i j:Fin A.n} {c:ℝ} {v:ℂ}
variable {l u m w:ℕ} {t:ℝ} {g:Probe}
lemma moveBound (g:Probe) (ht:0 ≤ t) (hw:t ≤ w) :
    ‖g.move t‖^2 ≤ ((((g.xp+g.xm)^2+(g.yp+g.ym)^2)*w^2:ℕ):ℝ):=by
  have x:=coordCap g.xp g.xm ht hw
  have y:=coordCap g.yp g.ym ht hw
  rw [normCoord,← sq_abs (g.move t).re,← sq_abs (g.move t).im]
  push_cast
  refine (add_le_add (pow_le_pow_left₀ (abs_nonneg _) x 2)
    (pow_le_pow_left₀ (abs_nonneg _) y 2)).trans_eq ?_
  ring
lemma acrossBound (Q:Position A l u c v) (g:Probe) (hm:(m:ℝ) ≤ t) (hw:t ≤ w) :
    ‖2*v+g.move t‖^2 ≤ (((2*A.gap+(g.xp+g.xm)*w)^2+
      (max (2*u+g.yp*w-g.ym*m) (g.ym*w-(2*(l-A.gap)+g.yp*m)))^2:ℕ):ℝ):=by
  have rx:|2*v.re+g.dx*t| ≤ 2*(A.gap:ℝ)+((g.xp:ℝ)+g.xm)*w:=by
    refine (abs_add_le ..).trans (add_le_add ?_ (coordCap _ _ ((Nat.cast_nonneg _).trans hm) hw))
    rw [abs_mul,abs_of_pos (by norm_num:(0:ℝ) < 2)]
    exact mul_le_mul_of_nonneg_left Q.horiz (by norm_num)
  have y₀:((2*(l-A.gap):ℕ):ℝ) ≤ 2*v.im:=by push_cast; linarith only [Q.startY]
  have y₁:2*v.im ≤ ((2*u:ℕ):ℝ):=by push_cast; linarith only [Q.upto]
  have ry:=(absBounds g.yp g.ym y₀ y₁ hm hw).2
  rw [normCoord]
  simp only [Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,
    Complex.re_ofNat,Complex.im_ofNat,zero_mul,sub_zero,add_zero]
  rw [Nat.cast_add,Nat.cast_pow,Nat.cast_pow]
  apply add_le_add
  · simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,sq_abs,Probe.move]
      using pow_le_pow_left₀ (abs_nonneg _) rx 2
  · simpa only [sq_abs,Probe.move,Probe.dy] using pow_le_pow_left₀ (abs_nonneg _) ry 2
lemma Pair.probeBound (P:Pair A a i j c v) (Q:Position A l u c v)
    (g:Probe) (hm:(m:ℝ) ≤ t) (hw:t ≤ w) :
    let z:=a i+g.move t
    ‖z-a i‖^2 * ‖z-a j‖^2 ≤
      ((((g.xp+g.xm)^2+(g.yp+g.ym)^2)*w^2 *
        ((2*A.gap+(g.xp+g.xm)*w)^2+
          (max (2*u+g.yp*w-g.ym*m) (g.ym*w-(2*(l-A.gap)+g.yp*m)))^2):ℕ):ℝ):=by
  intro z
  have eq:z-a j = 2*v+g.move t:=by unfold z; rw [P.left,P.right]; ring
  have ex:z-a i = g.move t:=add_sub_cancel_left _ _
  rw [eq,ex,Nat.cast_mul]
  exact mul_le_mul (moveBound g ((Nat.cast_nonneg _).trans hm) hw) (acrossBound Q g hm hw)
    (sq_nonneg _) (Nat.cast_nonneg _)
lemma Pair.singleCell (P:Pair A a i j c v) (Q:Position A l u c v)
    (ok:test A l u g m w = true) (hm:(m:ℝ) ≤ t) (hw:t ≤ w) :
    (∏ k,‖a i+g.move t-a k‖^2) < (scale:ℝ)^(2*A.n):=by
  simp only [test,Bool.and_eq_true] at ok
  obtain ⟨guard,pass⟩:=ok
  rw [decide_eq_true_eq] at guard
  obtain ⟨x₀,x₁⟩:=sideBounds g Q.low Q.high Q.horiz hm hw guard
  obtain ⟨y₀,y₁⟩:=absBounds g.yp g.ym Q.startY Q.upto hm hw
  have zr:(a i+g.move t).re = c+v.re+g.dx*t:=by simp [P.left,Probe.move]
  have zi:(a i+g.move t).im = v.im+((g.yp:ℝ)-g.ym)*t:=by
    simp [P.left,Probe.move,Probe.dy]
  rw [← zr] at x₀ x₁
  rw [← zi] at y₀ y₁
  have vy:|v.im| ≤ u:=by
    rw [abs_of_nonneg ((Nat.cast_nonneg _).trans Q.startY)]
    exact Q.upto
  have B:=makeEnvelope Q.low Q.high x₀ x₁ y₀ y₁ Q.horiz vy
  exact P.box B (P.probeBound Q g hm hw) pass
lemma Pair.wholeSegment (P:Pair A a i j c v) (Q:Position A l u c v)
    {fuel code d:ℕ} (ok:segment A l u g fuel m code d = true)
    (hm:(m:ℝ) ≤ t) (hw:t ≤ g.t) :
    (∏ k,‖a i+g.move t-a k‖^2) < (scale:ℝ)^(2*A.n):=by
  induction fuel generalizing m code d with
  | zero => exact P.singleCell Q ok hm hw
  | succ fuel ih =>
    rw [segment,Bool.and_eq_true] at ok
    rcases le_total t ((m+inc d code:ℕ):ℝ) with h|h
    · exact P.singleCell Q ok.1 hm h
    · exact ih ok.2 h
end Tang.Small.Guard
open MeasureTheory
namespace Tang.Small.Guard
noncomputable def angle (c:ℕ):ℝ:=Real.arccos (1-(c:ℝ)/circle)
structure Mark (c s:ℕ):Prop where
  cap:c ≤ 2*circle
  edge:c^2+s^2 = 2*circle*c
lemma circlePos:0 < (circle:ℝ):=by norm_num [circle]
variable {c s d:ℕ}
lemma angleStart:angle 0 = 0:=by simp [angle]
lemma angleEnd:angle (2*circle) = π:=by
  have eq:(1:ℝ)-((2*circle:ℕ):ℝ)/circle = -1:=by
    push_cast
    have:=circlePos
    field_simp
    ring
  rw [angle,eq,Real.arccos_neg_one]
lemma angleMono (h:c ≤ d):angle c ≤ angle d :=
  Real.arccos_le_arccos (sub_le_sub_left
    (div_le_div_of_nonneg_right (Nat.cast_le.mpr h) circlePos.le) _)
lemma Mark.cosine (h:Mark c s):Real.cos (angle c) = 1-(c:ℝ)/circle:=by
  have cap:(c:ℝ) ≤ 2*circle:=by exact_mod_cast h.cap
  have low:=(div_le_iff₀ circlePos).mpr cap
  exact Real.cos_arccos (by linarith only [low]) (sub_le_self _
    (div_nonneg (Nat.cast_nonneg _) circlePos.le))
lemma Mark.sine (h:Mark c s):Real.sin (angle c) = (s:ℝ)/circle:=by
  have eq:(c:ℝ)^2+(s:ℝ)^2 = 2*circle*c:=by exact_mod_cast h.edge
  have:=circlePos
  rw [angle,Real.sin_arccos]
  have sq:(1:ℝ)-(1-(c:ℝ)/circle)^2 = ((s:ℝ)/circle)^2:=by
    field_simp
    linarith only [eq]
  rw [sq,Real.sqrt_sq (by positivity)]
variable {H:ℝ → ℝ} {g:Probe}
theorem supportArc (hc:Mark c s) (hg:Mark g.c g.s) (hcd:c ≤ g.c)
    (ct:Continuous H)
    (sup:∀ t,g.dx*g.t*Real.cos t+g.dy*g.t*Real.sin t ≤ H t) :
    (g.t:ℝ)*(g.xp*(g.s:ℝ)+g.xm*(s:ℝ)+g.yp*(g.c:ℝ)+g.ym*(c:ℝ)) -
      g.t*(g.xm*(g.s:ℝ)+g.xp*(s:ℝ)+g.ym*(g.c:ℝ)+g.yp*(c:ℝ)) ≤
      circle*(∫ t in angle c..angle g.c,H t):=by
  have c₁:Continuous (fun t => g.dx*g.t*Real.cos t):=continuous_const.mul Real.continuous_cos
  have c₂:Continuous (fun t => g.dy*g.t*Real.sin t):=continuous_const.mul Real.continuous_sin
  have bound:=intervalIntegral.integral_mono (μ:=volume) (angleMono hcd)
    (show IntervalIntegrable (fun t => g.dx*g.t*Real.cos t+g.dy*g.t*Real.sin t)
      volume (angle c) (angle g.c) from (c₁.add c₂).intervalIntegrable _ _)
    (ct.intervalIntegrable _ _) sup
  rw [intervalIntegral.integral_add (c₁.intervalIntegrable _ _) (c₂.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
    integral_cos,integral_sin,hg.sine,hc.sine,hc.cosine,hg.cosine] at bound
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left bound circlePos.le)
  unfold Probe.dx Probe.dy
  have:=circlePos
  field_simp
  ring
theorem supportChain {A:Rule} {l u:ℕ} {gs:List Probe}
    (hc:Mark c s) (ct:Continuous H)
    (sup:∀ g:Probe,segment A l u g g.steps 0 g.cuts 0 = true →
      ∀ t,g.dx*g.t*Real.cos t+g.dy*g.t*Real.sin t ≤ H t)
    (ok:admissible A l u c gs = true) :
    (gain c s gs:ℝ)-loss c s gs ≤ circle*(∫ t in angle c..π,H t):=by
  induction gs generalizing c s with
  | nil =>
    simp only [admissible,decide_eq_true_eq] at ok
    simp [gain,loss,ok,angleEnd]
  | cons g gs ih =>
    simp only [admissible,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨⟨⟨⟨inc,lim⟩,sq⟩,valid⟩,more⟩:=ok
    have hg:Mark g.c g.s:=⟨lim,sq⟩
    have arc:=supportArc hc hg inc ct (sup g valid)
    have tail:=ih hg more
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (ct.intervalIntegrable (angle c) (angle g.c)) (ct.intervalIntegrable _ _)]
    simp only [gain,loss,Nat.cast_add,Nat.cast_mul]
    linarith only [arc,tail]
theorem supportTotal {A:Rule} {l u:ℕ} {gs:List Probe}
    (ct:Continuous H)
    (sup:∀ g:Probe,segment A l u g g.steps 0 g.cuts 0 = true →
      ∀ t,g.dx*g.t*Real.cos t+g.dy*g.t*Real.sin t ≤ H t)
    (ok:band A l u gs = true) :
    (A.length:ℝ) ≤ 4*((l-A.gap:ℕ):ℝ)+2*(∫ t in (0:ℝ)..π,H t):=by
  simp only [band,Bool.and_eq_true,decide_eq_true_eq] at ok
  have k:=supportChain (gs:=gs) (show Mark 0 0 from ⟨Nat.zero_le _,by simp⟩)
    ct sup ok.1.2
  rw [angleStart] at k
  have h:(A.length:ℝ)*circle+2*(loss 0 0 gs:ℝ) ≤
      4*((l-A.gap:ℕ):ℝ)*circle+2*(gain 0 0 gs:ℝ):=by exact_mod_cast ok.2
  apply le_of_mul_le_mul_left _ circlePos
  linarith only [h,k]
end Tang.Small.Guard
namespace Tang.Small.Guard
open Hull
noncomputable def zoom (φ:ℝ):ℂ:=(scale:ℂ)*un φ
lemma scalePos:0 < (scale:ℝ):=by norm_num [scale]
lemma zoomNorm (φ:ℝ):‖zoom φ‖ = (scale:ℝ):=by
  rw [zoom,norm_mul,nc,mul_one,Complex.norm_natCast]
lemma zoomNe (φ:ℝ):zoom φ ≠ 0 :=
  norm_pos_iff.mp ((zoomNorm φ).symm ▸ scalePos)
variable {n:ℕ} {p:ℂ[X]} {r:Fin n → ℂ}
theorem evalScaled (e:p = ∏ i,(X-C (r i))) (φ:ℝ) (z:ℂ) :
    ∏ k,‖z-zoom φ*r k‖^2 = (scale:ℝ)^(2*n)*‖p.eval (z/zoom φ)‖^2:=by
  have h (k:Fin n):‖z-zoom φ*r k‖^2 = (scale:ℝ)^2*‖z/zoom φ-r k‖^2:=by
    rw [show z-zoom φ*r k = zoom φ*(z/zoom φ-r k) by
      rw [mul_sub,mul_div_cancel₀ _ (zoomNe φ)],norm_mul,zoomNorm,mul_pow]
  simp only [h,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin,
    pow_mul,e,eval_prod,norm_prod,eval_sub,eval_X,eval_C,Finset.prod_pow]
theorem joinsSegment (e:p = ∏ i,(X-C (r i))) {φ:ℝ} {i:Fin n}
    {f:ℝ → ℂ} (ct:Continuous f) (zero:f 0 = 0) {t:ℝ} (ht:0 ≤ t)
    (test:∀ x ∈ Icc 0 t,(∏ k,‖zoom φ*r i+f x-zoom φ*r k‖^2) < (scale:ℝ)^(2*n)) :
    (zoom φ*r i+f t)/zoom φ ∈ region p (r i):=by
  let line (x:ℝ):=(zoom φ*r i+f x)/zoom φ
  have c:Continuous line:=(continuous_const.add ct).div_const _
  have pre:IsPreconnected (line '' Icc 0 t):=isPreconnected_Icc.image line c.continuousOn
  have a:r i ∈ line '' Icc 0 t :=
    ⟨0,left_mem_Icc.mpr ht,by simp [line,zero,zoomNe]⟩
  have b:line '' Icc 0 t ⊆ {z:ℂ | ‖p.eval z‖ < 1}:=by
    rintro _ ⟨x,hx,rfl⟩
    have h:=test x hx
    rw [evalScaled e] at h
    change ‖p.eval (line x)‖ < 1
    apply lt_of_pow_lt_pow_left₀ 2 zero_le_one
    have s:=scalePos
    apply lt_of_mul_lt_mul_left _ (pow_nonneg s.le (2*n))
    simpa only [one_pow,mul_one,line] using h
  exact pre.subset_connectedComponentIn a b ⟨t,right_mem_Icc.mpr ht,rfl⟩
lemma moveContinuous (g:Probe):Continuous g.move:=by
  unfold Probe.move
  simp only [Complex.mk_eq_add_mul_I]
  fun_prop
lemma moveZero (g:Probe):g.move 0 = 0:=by simp [Probe.move,Complex.mk_eq_add_mul_I]
variable {A:Rule} {a:Fin A.n → ℂ} {i j:Fin A.n} {c φ:ℝ} {v:ℂ}
variable {l u:ℕ} {g:Probe}
theorem Pair.ends (P:Pair A (fun k => zoom φ*a k) i j c v)
    (Q:Position A l u c v) (e:p = ∏ k,(X-C (a k)))
    (ok:segment A l u g g.steps 0 g.cuts 0 = true) :
    (zoom φ*a i+g.move g.t)/zoom φ ∈ region p (a i) ∧
      (zoom φ*a j+conj (g.move g.t))/zoom φ ∈ region p (a j):=by
  constructor
  · refine joinsSegment e (moveContinuous g) (moveZero g) (Nat.cast_nonneg _) ?_
    exact fun x hx => P.wholeSegment Q ok (by simpa using hx.1) hx.2
  · refine joinsSegment e (f:=fun x => conj (g.move x))
      (Complex.continuous_conj.comp (moveContinuous g)) (by simp [moveZero]) (Nat.cast_nonneg _) ?_
    intro x hx
    have h:=P.reflect.wholeSegment Q.reflect ok (t:=x) (by simpa using hx.1) hx.2
    have inv (k:Fin A.n) :
        ‖zoom φ*a j+conj (g.move x)-zoom φ*a k‖ =
          ‖conj (zoom φ*a j)+g.move x-conj (zoom φ*a k)‖:=by
      rw [← Complex.norm_conj (zoom φ*a j+conj (g.move x)-zoom φ*a k)]
      simp
    simp_rw [inv]
    exact h
end Tang.Small.Guard
open Set MeasureTheory Polynomial Erdos1044
namespace Tang.Small.Guard
open Hull
noncomputable def paired (H:ℝ → ℝ) (φ c y t:ℝ) :=
  (H (φ+t)+H (φ-t))/2-c*Real.cos t-y*Real.sin t
variable {H:ℝ → ℝ} {φ c y:ℝ}
lemma pairedContinuous (ct:Continuous H):Continuous (paired H φ c y):=by
  unfold paired
  fun_prop
lemma pairIntegral (ct:Continuous H) (per:Function.Periodic H (2*π)) (φ:ℝ) :
    (∫ t in (0:ℝ)..π,H (φ+t)+H (φ-t)) = ∫ t in (0:ℝ)..2*π,H t:=by
  have c₁:Continuous (fun t => H (φ+t)):=ct.comp (continuous_const.add continuous_id)
  have c₂:Continuous (fun t => H (φ-t)):=ct.comp (continuous_const.sub continuous_id)
  rw [intervalIntegral.integral_add (c₁.intervalIntegrable _ _) (c₂.intervalIntegrable _ _),
    intervalIntegral.integral_comp_add_left,intervalIntegral.integral_comp_sub_left,
    add_zero,sub_zero,add_comm (∫ t in φ..φ+π,H t),
    intervalIntegral.integral_add_adjacent_intervals (ct.intervalIntegrable _ _)
      (ct.intervalIntegrable _ _)]
  have h:=per.intervalIntegral_add_eq (φ-π) 0
  rwa [show φ-π+2*π = φ+π by ring,zero_add] at h
lemma pairedIntegral (ct:Continuous H) (per:Function.Periodic H (2*π)) (φ c y:ℝ) :
    (∫ t in (0:ℝ)..π,paired H φ c y t) = (∫ t in (0:ℝ)..2*π,H t)/2-2*y:=by
  have c₁:Continuous (fun t => (H (φ+t)+H (φ-t))/2-c*Real.cos t):=by fun_prop
  have c₂:Continuous (fun t => (H (φ+t)+H (φ-t))/2):=by fun_prop
  have c₃:Continuous (fun t => c*Real.cos t):=continuous_const.mul Real.continuous_cos
  have c₄:Continuous (fun t => y*Real.sin t):=continuous_const.mul Real.continuous_sin
  unfold paired
  rw [intervalIntegral.integral_sub (c₁.intervalIntegrable _ _) (c₄.intervalIntegrable _ _),
    intervalIntegral.integral_sub (c₂.intervalIntegrable _ _) (c₃.intervalIntegrable _ _),
    intervalIntegral.integral_div,pairIntegral ct per,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul,integral_sin,integral_cos,Real.cos_zero,Real.sin_zero,
    Real.cos_pi,Real.sin_pi]
  ring
lemma scaledPr (φ t:ℝ) (z:ℂ) :
    (scale:ℝ)*pr (φ+t) (z/zoom φ) = Real.cos t*z.re+Real.sin t*z.im:=by
  have h:un φ ≠ 0:=norm_ne_zero_iff.mp (by rw [nc]; exact one_ne_zero)
  have s:=scalePos
  have eq:un φ*(z/zoom φ) = z/((scale:ℝ):ℂ):=by
    unfold zoom
    push_cast
    field_simp
  rw [Hull.rotation,eq,Complex.div_ofReal_re,Complex.div_ofReal_im]
  field_simp
variable {A:Rule} {a:Fin A.n → ℂ} {i j:Fin A.n} {v:ℂ}
variable {l u:ℕ} {p:ℂ[X]}
lemma Pair.hit (P:Pair A (fun k => zoom φ*a k) i j c v)
    (Q:Position A l u c v) (e:p = ∏ k,(X-C (a k)))
    (cover:∀ z ∈ region p (a i),∀ t,(scale:ℝ)*pr t z ≤ H t)
    (join:a j ∈ region p (a i))
    (g:Probe) (ok:segment A l u g g.steps 0 g.cuts 0 = true) (t:ℝ) :
    g.dx*g.t*Real.cos t + g.dy*g.t*Real.sin t ≤ paired H φ c v.im t:=by
  obtain ⟨h₁,h₂⟩:=P.ends Q e ok
  have same:region p (a i) = region p (a j):=connectedComponentIn_eq join
  rw [← same] at h₂
  have up:=cover _ h₁ (φ+t)
  have down:=cover _ h₂ (φ+(-t))
  rw [scaledPr,P.left] at up
  rw [scaledPr,P.right,Real.cos_neg,Real.sin_neg,← sub_eq_add_neg] at down
  simp only [Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im,
    Complex.ofReal_re,Complex.ofReal_im,Complex.conj_re,Complex.conj_im,Probe.move] at up down
  unfold paired
  linarith only [up,down]
lemma Pair.integralFloor (P:Pair A (fun k => zoom φ*a k) i j c v)
    (Q:Position A l u c v) (e:p = ∏ k,(X-C (a k)))
    (ct:Continuous H) (per:Function.Periodic H (2*π))
    (cover:∀ z ∈ region p (a i),∀ t,(scale:ℝ)*pr t z ≤ H t)
    (join:a j ∈ region p (a i))
    {gs:List Probe} (ok:band A l u gs = true) :
    (A.length:ℝ) ≤ ∫ t in (0:ℝ)..2*π,H t:=by
  have h:=supportTotal (pairedContinuous ct) (P.hit Q e cover join) ok
  rw [pairedIntegral ct per] at h
  linarith only [h,Q.startY]
end Tang.Small.Guard
namespace Tang.Small.Guard
variable {A:Rule} {a:Fin A.n → ℂ} {i j:Fin A.n} {φ c L:ℝ} {v:ℂ} {p:ℂ[X]}
lemma sevenSq {n:ℕ} {b:Fin n → ℂ} (hn:n = 7) (lo:∀ k,99980 ≤ ‖b k‖)
    (hi:‖∑ k,(b k)^2‖ ≤ 1170000000) (z:ℂ) :
    34400000000*‖z‖^2 ≤ ∑ k,(dot z (b k))^2:=by
  subst n
  exact secondScaled lo hi z
lemma rotatedCloud (enough:2 < A.n) (disk:∀ k,‖a k‖ ≤ 1)
    (lower:∀ k,(A.radius:ℝ) ≤ scale*‖a k‖)
    (mean:(scale:ℝ)*‖∑ k,a k‖ ≤ A.moment)
    (square:A.n = 7 → (99980:ℝ) ≤ A.radius ∧
      (scale:ℝ)^2*‖∑ k,(a k)^2‖ ≤ 1170000000)
    (q:ℝ):Cloud A (fun k => zoom q*a k):=by
  refine ⟨enough,?_,?_,?_,?_⟩
  · intro k
    rw [norm_mul,zoomNorm]
    exact mul_le_of_le_one_right scalePos.le (disk k)
  · intro k
    rw [norm_mul,zoomNorm]
    exact lower k
  · rw [← Finset.mul_sum,norm_mul,zoomNorm]
    exact mean
  intro hn z
  apply sevenSq hn _ _ z
  · intro k
    rw [norm_mul,zoomNorm]
    exact (square hn).1.trans (lower k)
  simp only [mul_pow,← Finset.mul_sum,norm_mul,norm_pow,zoomNorm]
  exact (square hn).2
lemma rejectAbove (D:PairData p a i j L) (P:Pair A (fun k => zoom φ*a k) i j c v)
    (safe:Safe A) (catalog:Catalog A) (len:(scale:ℝ)*L = A.length)
    (hc:0 ≤ c) (hv:0 ≤ v.im) (sep:4*‖v‖ < A.length):False:=by
  obtain ⟨l,u,gs,lo,hi,ok⟩:=catalog _ (norm_nonneg _) sep
  have Q:=P.position safe hc hv sep.le lo hi
  have ha:‖p.eval (a i)‖ < 1:=by simp [atRoot D.prod i]
  obtain ⟨F,G,C,_⟩:=fullExists D.degPos D.adm ha (a i) (inOwn D.prod i)
  let H:=Hull.profile (region p (a i)) scale 0
  have ht:Continuous (Function.uncurry Hull.pr):=by
    unfold Function.uncurry Hull.pr Hull.un
    fun_prop
  have ct:Continuous H :=
    (continuous_const.mul (C.compactCl.continuous_sSup ht)).add continuous_const
  have per:Function.Periodic H (2*π):=by
    intro t
    have h:Hull.pr (t+2*π) = Hull.pr t:=funext fun w => Hull.pp w t
    unfold H Hull.profile
    rw [h]
  have point (z:ℂ) (hz:z ∈ region p (a i)) (t:ℝ):(scale:ℝ)*Hull.pr t z ≤ H t:=by
    obtain ⟨_,_,e,hz'⟩:=Hull.top C.toChart t
    unfold H Hull.profile
    rw [e,add_zero]
    exact mul_le_mul_of_nonneg_left (hz' z (subset_closure hz)) scalePos.le
  have low:=P.integralFloor Q D.prod ct per point D.joins ok
  have high:=Hull.supportBound C D.degPos (D.lengthCap _ ha) ENNReal.toReal_nonneg
    ct (η:=0) scalePos (by
      intro t
      obtain ⟨z,hz,hz',_⟩:=Hull.top C.toChart t
      exact ⟨z,hz,by unfold H Hull.profile; rw [hz']⟩)
  have strict:=mul_lt_mul_of_pos_left D.realCap scalePos
  linarith only [strict,len,high,low]
theorem reject (D:PairData p a i j L) (safe:Safe A) (catalog:Catalog A)
    (len:(scale:ℝ)*L = A.length)
    (cloud:∀ φ,Cloud A (fun k => zoom φ*a k)):False:=by
  let θ:=(a i+a j).arg
  let b:=fun k => zoom θ*a k
  let c:=(scale:ℝ)*‖a i+a j‖/2
  let v:=(b i-b j)/2
  have mid:b i+b j = (scale:ℂ)*(‖a i+a j‖:ℂ):=by
    unfold b zoom θ
    rw [← mul_add,mul_assoc,Hull.normalize]
  have P:Pair A b i j c v:=by
    refine ⟨cloud θ,D.ne,?_,?_⟩ <;> unfold c v <;> push_cast <;> rw [← mid] <;> ring
  have sep:4*‖v‖ < A.length:=by
    have e:‖b i-b j‖ = (scale:ℝ)*‖a i-a j‖:=by
      unfold b
      rw [← mul_sub,norm_mul,zoomNorm]
    unfold v
    rw [norm_div,e,show ‖(2:ℂ)‖ = 2 by norm_num]
    linarith only [mul_lt_mul_of_pos_left D.apart scalePos,len]
  have pos:0 ≤ c:=by unfold c; positivity
  rcases le_total 0 v.im with h|h
  · exact rejectAbove D P safe catalog len pos h sep
  have R:Pair A b j i c (-v) :=
    ⟨P.data,P.ne.symm,by rw [P.right,sub_eq_add_neg],by rw [P.left,sub_neg_eq_add]⟩
  exact rejectAbove D.flip R safe catalog len pos (by simpa using h)
    (by rwa [norm_neg])
end Tang.Small.Guard
namespace Tang.Small
open Guard
variable {p:ℂ[X]}
lemma PairData.fiveImpossible {a:Fin 5 → ℂ} {i j:Fin 5} (D:PairData p a i j 2.61) :
    False:=by
  refine reject (A:=five) D (by constructor <;> norm_num [five,scale])
    bookFive (by norm_num [five,scale]) ?_
  apply rotatedCloud (by decide) D.disk
  · intro k
    have h:=D.nearFive.trans (D.rootNorm k)
    norm_num only [five,scale,Nat.cast_ofNat]
    linarith only [h]
  · change (100000:ℝ)*‖∑ k,a k‖ ≤ 17100
    linarith only [D.sumFive]
  · intro h
    norm_num [five] at h
lemma PairData.sixImpossible {a:Fin 6 → ℂ} {i j:Fin 6} (D:PairData p a i j 2.5) :
    False:=by
  refine reject (A:=six) D (by constructor <;> norm_num [six,scale])
    bookSix (by norm_num [six,scale]) ?_
  apply rotatedCloud (by decide) D.disk
  · intro k
    have h:=D.nearSix.trans (D.rootNorm k)
    norm_num only [six,scale,Nat.cast_ofNat]
    linarith only [h]
  · change (100000:ℝ)*‖∑ k,a k‖ ≤ 7500
    linarith only [D.sumSix]
  · intro h
    norm_num [six] at h
lemma PairData.sevenImpossible {a:Fin 7 → ℂ} {i j:Fin 7}
    (D:PairData p a i j 2.422):False:=by
  refine reject (A:=seven) D (by constructor <;> norm_num [seven,scale])
    bookSeven (by norm_num [seven,scale]) ?_
  apply rotatedCloud (by decide) D.disk
  · intro k
    have h:=D.nearSeven.trans (D.rootNorm k)
    norm_num only [seven,scale,Nat.cast_ofNat]
    linarith only [h]
  · change (100000:ℝ)*‖∑ k,a k‖ ≤ 470
    linarith only [D.sumSeven]
  · intro _
    refine ⟨by norm_num [seven],?_⟩
    change (100000:ℝ)^2*‖∑ k,(a k)^2‖ ≤ 1170000000
    linarith only [D.squaresSeven]
theorem throughSeven (n:ℕ) (hn:0 < n) (hi:n ≤ 7)
    (p:ℂ[X]) (hp:IsAdmissible p) (hd:p.natDegree = n) :
    maxBoundaryLength (X^n-1) ≤ maxBoundaryLength p:=by
  rcases le_or_gt n 4 with low|high
  · exact throughFour n hn low p hp hd
  interval_cases n
  · exact compareByPair (by decide) hp hd capFive (fun _ _ _ D => D.fiveImpossible)
  · exact compareByPair (by decide) hp hd capSix (fun _ _ _ D => D.sixImpossible)
  · exact compareByPair (by decide) hp hd capSeven (fun _ _ _ D => D.sevenImpossible)
end Tang.Small
end
theorem Tang.provenSmallStep:OMA.R_Erdos1044_erdos_1044_variants_fixed_degree_R2.H1 :=
  Tang.Small.throughSeven
theorem Tang.fixed_of_analytic:OMA.R_Erdos1044_erdos_1044_variants_fixed_degree_R2.H3 →
    (∀ (n : ℕ) (_ : 0 < n),
      IsLeast {L : ℝ≥0∞ | ∃ f : ℂ[X], IsAdmissible f ∧ f.natDegree = n ∧ maxBoundaryLength f = L}
        (maxBoundaryLength (X ^ n - 1))) :=
  OMA.R_Erdos1044_erdos_1044_variants_fixed_degree_R2.main
    Tang.provenSmallStep Tang.uniqueRoots
end
