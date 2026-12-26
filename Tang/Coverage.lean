module

public import Tang.Variance

-- SPDX-License-Identifier: Apache-2.0
-- Adapted and split from Root.lean for Lean 4.37.1. See NOTICE.
@[expose] public section

section
section
section
/- # From small radial defect to a bound on the reflected product -/
open Set MeasureTheory MeasureTheory.Measure Polynomial ENNReal Metric Filter Topology Erdos1044
open scoped Real
namespace Tang
open Tang.Schur Tang.Path
namespace High
variable {n m:ℕ} {p:ℂ[X]} {F g:ℂ → ℂ} {u v q r d l h Y:ℝ}
lemma excess_bound {r:ℝ} (hr:0.998 ≤ r) (hu:r ≤ 1) :
    Mirror.excess r ≤ 2.01*(1-r):=by
  have q:0 < r:=by linarith
  rw [Mirror.excess,_root_.sub_le_iff_le_add,div_le_iff₀ (by positivity)]
  have h:=mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by norm_num:(0:ℝ) ≤ 0.998) hr 2) (sub_nonneg.mpr hu)
  nlinarith [sq_nonneg (1-r)]
lemma excess_tiny (S:Spin n p F g) (hn:100 ≤ n) :
    n*(1-‖p.eval 0‖) ≤ 1/10^15:=by
  have a:=high hn
  exact (mul_le_mul_of_nonneg_right (show (n:ℝ) ≤ n^2 by nlinarith)
    (sub_nonneg.mpr S.toInverse.pUpper)).trans (smallRadial S.toInverse hn)
lemma allowance_bound {r t:ℝ} (l:0.998 ≤ r) (v:0 ≤ t) (a:t ≤ 0.01) :
    Mirror.allowance r t ≤ t:=by
  rw [Mirror.allowance,div_mul_eq_mul_div,div_le_iff₀ (by linarith:0 < 1+r)]
  rw [one_mul,div_le_iff₀ (by linarith:0 < 1-t),mul_assoc]
  exact le_mul_of_one_le_right v (by nlinarith)
lemma node_margin (S:Spin n p F g) (hn:100 ≤ n)
    (hv:0 ≤ v) (hx:3 ≤ axis n p F v) :
    2.5 ≤ n*(‖p.eval 0‖-‖z p F v‖):=by
  have np:=S.toInverse.pos
  have nn:=high hn
  have r:=norm_pos_iff.mpr (S.pathNe hv)
  have b:3/(n:ℝ) ≤ Real.log ‖z p F v‖⁻¹:=by
    rw [Real.log_inv,div_le_iff₀ np];unfold axis at hx;linarith
  have a:=(Real.add_one_le_exp _).trans (Real.exp_le_exp.mpr b)
  rw [Real.exp_log (inv_pos.mpr r),← one_div,le_div_iff₀ r] at a
  have k:2.75 ≤ (n:ℝ)*(1-‖z p F v‖):=by
    field_simp at a
    by_contra! bad
    nlinarith
  linarith [excess_tiny S hn]
end High
end Tang
end
section
open Set MeasureTheory MeasureTheory.Measure Polynomial ENNReal Metric Filter Topology Erdos1044
open scoped Real
section
namespace Tang
open Tang.Schur Tang.Path
namespace High
variable {n m:ℕ} {p:ℂ[X]} {F g:ℂ → ℂ} {u v q r d l h Y:ℝ}
lemma node_excess {R:ℝ} (low:0.998 ≤ r) (max:r ≤ 1) (h:0 ≤ R)
    (q:2.5 ≤ (n:ℝ)*(r-R)) (hn:(100:ℝ) ≤ n) :
    R < r ∧ Mirror.errorTerm n r R ∈ Icc 0 ((n:ℝ)^2*(1-r)):=by
  have p:0 < r:=by linarith
  have l:=pos_of_mul_pos_right (by linarith:0 < (n:ℝ)*(r-R)) (Nat.cast_nonneg n)
  have a:=Mirror.excess_nn p max
  have k:=sub_pos.mpr ((div_lt_one p).mpr (sub_pos.mp l))
  have q₁:2.5 ≤ (n:ℝ)*(1-R/r):=by field_simp; nlinarith
  have v:(n:ℝ)-1 ≤ n:=by linarith
  have d:((n:ℝ)-1)/(1-R/r) ≤ (n:ℝ)^2/2.5:=by
    refine (div_le_div_of_nonneg_right v k.le).trans ?_
    rw [div_le_div_iff₀ k (by norm_num)]
    linarith [mul_le_mul_of_nonneg_left q₁ (Nat.cast_nonneg n)]
  have e:Mirror.excess r*R ≤ 2.01*(1-r) :=
    (mul_le_of_le_one_right a ((sub_pos.mp l).le.trans max)).trans (excess_bound low max)
  have u:0 ≤ (n:ℝ)-1:=by linarith
  refine ⟨sub_pos.mp l,?_,?_⟩
  · unfold Mirror.errorTerm
    positivity
  rw [Mirror.errorTerm]
  refine (mul_le_mul e d (by positivity) (by linarith)).trans ?_
  rw [show (2.5:ℝ)=5/2 by norm_num,div_div_eq_mul_div]
  linarith [mul_nonneg (sq_nonneg (n:ℝ)) (sub_nonneg.mpr max)]
lemma projected (M:Mirror.Data n p F g) (hn:100 ≤ n) (hv:0 < v)
    (hx:3 ≤ axis n p F v) :
    DiskPair.Crossing M (sample n p F v) v ((n:ℝ)^2*(1-‖p.eval 0‖)):=by
  have w:=M.S.toInverse.rootLow.le
  have d:=smallRadial M.S.toInverse hn
  refine ⟨sample_p M.S hv.le,?_⟩
  rw [sample_shift M.S hv.le]
  obtain ⟨h,u,k⟩:=node_excess w M.S.toInverse.pUpper (norm_nonneg _)
    (node_margin M.S hn hv.le hx) (high hn)
  have r:=M.S.pathEq hv.le
  have nz:=r.trans_ne (Complex.ofReal_ne_zero.mpr (tPos hv).ne')
  have m:‖Q p F (z p F v)‖ ≤ 1:=by
    rw [r,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (tPos hv)]
    exact (tLt _).le
  exact (M.projection_node nz m M.orig_pos le_rfl h (by linarith)).trans
    ((allowance_bound w u (by linarith)).trans k)
theorem crossing {T A:ℝ} (M:Mirror.Data n p F g) (hn:100 ≤ n) (hv:0 < v)
    (hx:3 ≤ axis n p F v) (d:Delay n g 400 T) (t:T ≤ 400) (h:fadeCap T ≤ A) :
    DiskPair.Crossing M (sample n p F v) v A :=
  ⟨sample_p M.S hv.le,(projected M hn hv hx).price.trans ((seal_bound M.S hn d t).trans h)⟩
end High
end Tang
end
section
namespace Tang
open Tang.Schur Tang.Path
namespace High
variable {n m:ℕ} {p:ℂ[X]} {F g:ℂ → ℂ} {u v q r d l h Y:ℝ}
structure Mesh (m:ℕ) where
  R:ℝ
  r:Fin m → ℝ
  d:Fin m → ℝ
  Y:Fin m → ℝ
  b:Fin m → Fin m → ℝ
open DiskPair
namespace Mesh
variable {U:Mesh m} {W:Range m} {s:Finset (Fin m)} {C ψ τ T A:ℝ}
structure Ready (U:Mesh m) (q:ℝ):Prop where
  rad:0 < U.R
  qp:0 ≤ q
  bound:∀ i,Band q (U.r i) (U.d i) (U.Y i)
  high:∀ i,3 ≤ U.r i-U.d i
  far:∀ i,U.r i < U.R
  inj:Function.Injective U.r
  tilt:∀ j i,U.b j i ∈ Ioc (0:ℝ) 1
  loss:∀ j i,2*(√(U.r i*U.d j)+√(U.r j*U.d i))^2 ≤ (1-U.b j i)*(U.r i+U.r j)^2
structure Net (U:Mesh m) (n:ℕ) (p:ℂ[X]) (F g:ℂ → ℂ) (q:ℝ) where
  S:Spin n p F g
  hn:100 ≤ n
  hq:2*lineSq (oddPart g) ≤ q
  ready:Ready U q
  t:Fin m → ℝ
  pos:∀ j,0 < t j
  rad:∀ j,‖sample n p F (t j)‖ = U.r j
lemma Ready.exists_net (B:Ready U q) (S:Spin n p F g) (hn:100 ≤ n)
    (h:2*lineSq (oddPart g) ≤ q):Nonempty (Net U n p F g q):=by
  choose t ht hr using fun j => arrival S (B.bound j).positive
  exact ⟨S,hn,h,B,t,ht,hr⟩
namespace Net
variable (N:Net U n p F g q)
noncomputable def nodes (i:Fin m):=sample n p F (N.t i)
lemma shade (i:Fin m) :
    U.r i-axis n p F (N.t i) ≤ U.d i ∧ |(N.nodes i).im| ≤ U.Y i :=
  (N.ready.bound i).bounds N.S N.hn N.hq (N.pos i).le (N.rad i)
lemma large (i:Fin m):3 ≤ axis n p F (N.t i):=by linarith [(N.shade i).1,N.ready.high i]
lemma scope:Scope U.R N.nodes U.r U.d U.b:=by
  refine ⟨⟨N.ready.rad,?_,?_,?_⟩,N.rad,N.ready.inj,?_,N.ready.tilt,N.ready.loss⟩
  · intro i
    rw [nodes,sample_re];linarith [N.large i]
  · intro i j h
    exact N.ready.inj ((N.rad i).symm.trans ((congrArg norm h).trans (N.rad j)))
  · exact fun i => (N.rad i).trans_lt (N.ready.far i)
  intro i
  rw [nodes,sample_re];exact (N.shade i).1
lemma seen (M:Mirror.Data n p F g) (d:Delay n g 400 T) (t:T ≤ 400)
    (h:fadeCap T ≤ A) (j:Fin m):Crossing M (N.nodes j) (N.t j) A :=
  crossing M N.hn (N.pos j) (N.large j) d t h
lemma paid (j:Fin m) (d:Delay n g (U.r j-U.d j) T):T ≤ N.t j :=
  d.floor N.S (N.pos j).le (by linarith [(N.shade j).1])
end Net
end Mesh
end High
end Tang
end
section
namespace Tang
open Tang.Schur Tang.Path
namespace High
variable {n m:ℕ} {p:ℂ[X]} {F g:ℂ → ℂ} {u v q r d l h Y:ℝ}
open DiskPair
namespace Mesh
variable {U:Mesh m} {W:Range m} {s:Finset (Fin m)} {C ψ τ T A:ℝ}
structure Pane (U:Mesh m) (q:ℝ) (s:Finset (Fin m)) (W:Range m):Prop where
  left:0 ≤ W.l
  inside:W.H < U.R
  gap:∀ i ∈ s,0 < gapN (U.r i) W.h (U.Y i) W.y
  spread:∀ i ∈ s,U.Y i+W.y ≤ W.E i ∨
    W.h ≤ U.r i-U.d i ∧ Spread q (U.r i) W.l W.h (U.Y i) W.y (W.E i)
structure Fits (n:ℕ) (p:ℂ[X]) (F:ℂ → ℂ) (v:ℝ) (W:Range m):Prop where
  time:0 ≤ v
  real:axis n p F v ∈ Icc W.l W.h
  imag:|(sample n p F v).im| ≤ W.y
  total:‖sample n p F v‖ ≤ W.H
lemma Fits.zero (S:Spin n p F g) (l:W.l = 0) (h:W.h = 0)
    (i:0 ≤ W.y) (t:0 ≤ W.H):Fits n p F 0 W:=by
  refine ⟨le_rfl,?_,?_,?_⟩
  · rw [← sample_re,sample_zero S,l,h,Complex.zero_re];exact ⟨le_rfl,le_rfl⟩
  · simpa only [sample_zero S,Complex.zero_im,abs_zero] using i
  simpa only [sample_zero S,norm_zero] using t
lemma Fits.place (S:Spin n p F g) (hn:100 ≤ n)
    (h:2*lineSq (oddPart g) ≤ q) (hp:0 ≤ q)
    (hv:0 ≤ v) (a:axis n p F v ∈ Icc W.l W.h)
    (l:0 ≤ W.l) (i:0 ≤ W.y) (t:0 ≤ W.H)
    (c:vertical q W.h W.y) (b:W.h^2+W.y^2 ≤ W.H^2) :
    Fits n p F v W:=by
  have x:=l.trans a.1
  have g:=sample_height S hn hp (x.trans a.2) i h hv a.2 c
  refine ⟨hv,a,g,(sq_le_sq₀ (norm_nonneg _) t).mp ?_⟩
  rw [sample_norm_sq]
  have k:=pow_le_pow_left₀ (abs_nonneg _) g 2
  rw [sq_abs] at k
  exact (add_le_add (pow_le_pow_left₀ x a.2 2) k).trans b
lemma Net.first (N:Net U n p F g q) (i:Fin m)
    (l:W.l ≤ U.r i-U.d i) (h:U.r i ≤ W.h)
    (y:U.Y i ≤ W.y) (w:U.r i ≤ W.H) :
    Fits n p F (N.t i) W:=by
  have a:=(Complex.re_le_norm _).trans_eq (N.rad i)
  rw [sample_re] at a
  exact ⟨(N.pos i).le,⟨by linarith [(N.shade i).1],a.trans h⟩,
    (N.shade i).2.trans y,(N.rad i).trans_le w⟩
lemma Pane.focus (P:Pane U q s W) (N:Net U n p F g q)
    (f:Fits n p F v W):Focus U.R N.nodes U.r U.Y s (sample n p F v) W:=by
  have g:=f.real
  rw [← sample_re] at g
  refine ⟨N.ready.rad,P.left.trans g.1,f.total.trans_lt P.inside,f.total,f.imag,?_⟩
  intro i hi
  refine ⟨P.left,g,f.imag,N.rad i,(N.shade i).2,?_,N.ready.far i,P.gap i hi⟩
  rcases P.spread i hi with a|⟨a,b⟩
  · exact (abs_sub _ _).trans ((add_le_add (N.shade i).2 f.imag).trans a)
  exact b.fit N.S N.hn N.ready.qp N.hq f.time (N.pos i).le
    (by linarith [f.real.2,(N.shade i).1]) P.left f.real
    (by rw [← sample_re];exact (Complex.re_le_norm _).trans_eq (N.rad i))
    f.imag (N.shade i).2
end Mesh
end High
end Tang
end
section
namespace Tang
open Tang.Schur Tang.Path
namespace High
variable {n m:ℕ} {p:ℂ[X]} {F g:ℂ → ℂ} {u v q r d l h Y:ℝ}
open DiskPair
namespace Mesh
variable {U:Mesh m} {W:Range m} {s:Finset (Fin m)} {C ψ τ T A:ℝ}
structure Clip (U:Mesh m) (q:ℝ) (W:Range m) (C ψ τ:ℝ) (j:Fin m)
    (V:Range m) (T:ℝ):Prop where
  den:0 < U.R^2-U.r j^2-2*U.Y j^2
  left:0 < leftCap (U.r j) (U.d j) (W.E j) W.h
  price:0 < tiltCap C (W.E j) W.h
  pane:Pane U q (Finset.univ.erase j) V
  low:V.l ≤ U.r j-U.d j
  high:U.r j ≤ V.h
  imag:U.Y j ≤ V.y
  total:U.r j ≤ V.H
  turn:tariff U.R U.r U.Y (Finset.univ.erase j) V ≤ T
  max:PairInterp.loss (turnCost U.R (U.r j) (U.d j) (U.Y j) (W.E j)
    C W.h T+(ψ+U.Y j/2)) ≤ τ
def Permit (U:Mesh m) (q:ℝ) (W:Range m) (C ψ τ:ℝ) (j:Fin m):Prop :=
  1 ≤ τ ∨ ∃ V T,Clip U q W C ψ τ j V T
lemma Permit.keep {j:Fin m} (D:Permit U q W C ψ τ j) (N:Net U n p F g q) :
    Retain U.R N.nodes U.r U.d U.Y W C j (ψ+U.Y j/2) τ:=by
  rcases D with t|⟨V,T,H⟩
  · exact Or.inl t
  have e:=N.first j H.low H.high H.imag H.total
  exact Or.inr ⟨T,⟨H.den,le_trans (by norm_num) (N.ready.high j),H.left,H.price,
    (H.pane.focus N e).phase_entry (N.rad j) H.turn⟩,H.max⟩
structure Gate (U:Mesh m) (q:ℝ) (W:Range m) (C ψ:ℝ) (τ:Fin m → ℝ):Prop where
  pane:Pane U q Finset.univ W
  small:∀ i,W.H < U.r i
  phase:tariff U.R U.r U.Y Finset.univ W ≤ C
  sign:∀ j,Permit U q W C ψ (τ j) j
end Mesh
end High
end Tang
end
section
namespace Tang
open Tang.Schur Tang.Path
namespace High
variable {n m:ℕ} {p:ℂ[X]} {F g:ℂ → ℂ} {u v q r d l h Y:ℝ}
open DiskPair
namespace Mesh
variable {U:Mesh m} {W:Range m} {s:Finset (Fin m)} {C ψ τ T A:ℝ}
structure Shell (n:ℕ) (g:ℂ → ℂ) (R E:ℝ):Prop where
  offer:∃ H q Z U₀ U₁ d s,Sector.Zone H q Z U₀ U₁ d s E ∧
    kappa n g-angular n g ≤ H ∧ 2*lineSq (oddPart g) ≤ q ∧ R ∈ Icc U₀ U₁
structure Valid (U:Mesh m) (n:ℕ) (g:ℂ → ℂ) (q E:ℝ)
    (L:Fin m → ℝ) (T A:ℝ):Prop where
  degree:100 ≤ n
  budget:2*lineSq (oddPart g) ≤ q
  ready:Ready U q
  shell:Shell n g U.R E
  delay:∀ j,Delay n g (U.r j-U.d j) (L j)
  witness:Delay n g 400 T
  bound:T ≤ 400
  error:fadeCap T ≤ A
noncomputable def score (U:Mesh m) (W:Range m) (C E:ℝ)
    (τ L:Fin m → ℝ) (A:ℝ) :=
  bill U.R U.r U.d U.b U.Y W C E τ L (fun _ => A)
variable {E B:ℝ} {τ L:Fin m → ℝ}
theorem Valid.trace (D:Valid U n g q E L T A) (M:Mirror.Data n p F g)
    (hψ:|M.β.arg| ≤ ψ) (H:U.Gate q W C ψ τ)
    (J:Fits n p F v W) (p₀:v = 0 ∨ 0 < axis n p F v) :
    value n M.body (sample n p F v) ≤ U.score W C E τ L A:=by
  obtain ⟨N⟩:=D.ready.exists_net M.S D.degree D.budget
  obtain ⟨_,_,_,_,_,_,_,z₀,hh,hq,hr⟩:=D.shell.offer
  exact estimate M D.degree z₀ hh hq hr N.scope (H.pane.focus N J) H.pane.inside
    (fun i => (J.total.trans_lt (H.small i)).trans_eq (N.rad i).symm)
    (p₀.imp (fun e => by rw [e,sample_zero M.S]) (fun h => by rwa [sample_re]))
    H.phase hψ τ L (fun _ => A) N.t (fun j => (H.sign j).keep N)
    (N.seen M D.witness D.bound D.error) (fun j => N.paid j (D.delay j))
lemma Valid.origin (D:Valid U n g q E L T A) (M:Mirror.Data n p F g)
    (hψ:|M.β.arg| ≤ ψ) (H:U.Gate q W C ψ τ)
    (l:W.l = 0) (h:W.h = 0) (i:0 ≤ W.y) (t:0 ≤ W.H)
    (b:U.score W C E τ L A ≤ B):PairInterp.target n M.body 0 ≤ B:=by
  have a:=(D.trace M hψ H (Fits.zero M.S l h i t) (Or.inl rfl)).trans b
  simpa only [sample_zero M.S,value,PairInterp.target,ite_true] using a
end Mesh
end High
end Tang
end
section
namespace Tang
open Tang.Schur Tang.Path
namespace High
variable {n m:ℕ} {p:ℂ[X]} {F g:ℂ → ℂ} {u v q r d l h Y:ℝ}
open DiskPair
namespace Mesh
variable {U:Mesh m} {W:Range m} {s:Finset (Fin m)} {C ψ τ T A:ℝ}
open Tang.Mirror
lemma sample_axis:axis n p F v = n*(logPoint p F v).re:=by
  rw [Schur.axis,log_real,mul_neg,neg_mul]
lemma target_le {P:ℂ[X]} {B:ℝ} (hn:100 ≤ n) (p₀:0 < (logPoint p F v).re)
    (k:0 ≤ B) (h:value n P (sample n p F v) ≤ B) :
    PairInterp.target n P (logPoint p F v) ≤ B:=by
  have np:=high hn
  have n₀:(0:ℝ) < n:=by linarith
  have t:sample n p F v/n = logPoint p F v:=by
    rw [sample,mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (by omega:n ≠ 0))]
  have b:0 < (sample n p F v).re:=by rw [sample_re,sample_axis];exact mul_pos n₀ p₀
  have w:sample n p F v ≠ 0:=fun e => by rw [e,Complex.zero_re] at b;exact b.false
  have u:logPoint p F v ≠ 0:=fun e => by rw [e,Complex.zero_re] at p₀;exact p₀.false
  rw [value,ite_eq_right w,PairInterp.shift (by omega:2 ≤ n),t,div_le_iff₀ b,
    sample_re,sample_axis] at h
  rw [PairInterp.target,ite_eq_right u,div_le_iff₀ (mul_pos n₀ (Real.sinh_pos_iff.mpr p₀))]
  exact h.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (Real.self_le_sinh_iff.mpr p₀.le) n₀.le) k)
noncomputable def cosine (W:Range m) (ψ:ℝ) :=
  1-(ψ+W.y/2)^2/2
lemma Fits.cos_bound (J:Fits n p F v W) (M:Data n p F g) (hψ:|M.β.arg| ≤ ψ) :
    cosine W ψ ≤ Real.cos (M.azimuth (logPoint p F v)):=by
  have t:=J.imag
  rw [sample_im] at t
  have k:|M.azimuth (logPoint p F v)| ≤ ψ+W.y/2:=by
    rw [Data.azimuth]
    refine (abs_add_le _ _).trans ?_
    rw [abs_neg,abs_div,abs_of_pos (by norm_num:(0:ℝ)<2)]
    gcongr
  have y:=pow_le_pow_left₀ (abs_nonneg _) k 2
  rw [sq_abs] at y
  exact le_trans (by unfold cosine;linarith) Real.one_sub_sq_div_two_le_cos
variable {E B:ℝ} {τ L:Fin m → ℝ}
lemma Valid.positive (D:Valid U n g q E L T A) (M:Data n p F g)
    (hψ:|M.β.arg| ≤ ψ) (H:U.Gate q W C ψ τ)
    (J:Fits n p F v W) (p₀:0 < (logPoint p F v).re)
    (c:0 ≤ cosine W ψ) (bp:0 ≤ B) (b:U.score W C E τ L A ≤ cosine W ψ*B) :
    PairInterp.target n M.body (logPoint p F v) ≤ Real.cos (M.azimuth (logPoint p F v))*B:=by
  have x:0 < axis n p F v:=by rw [sample_axis];exact mul_pos M.S.toInverse.pos p₀
  exact (target_le D.degree p₀ (mul_nonneg c bp)
    ((D.trace M hψ H J (Or.inr x)).trans b)).trans
    (mul_le_mul_of_nonneg_right (J.cos_bound M hψ) bp)
end Mesh
end High
end Tang
end
section
namespace Tang
open Tang.Schur Tang.Path
namespace High
variable {n m:ℕ} {p:ℂ[X]} {F g:ℂ → ℂ} {u v q r d l h Y:ℝ}
open DiskPair
namespace Mesh
variable {U:Mesh m} {W:Range m} {s:Finset (Fin m)} {C ψ τ T A:ℝ}
open Tang.ArcIntegral
def Sheet (U:Mesh m) (q ψ E A:ℝ) (L:Fin m → ℝ) (x D B:ℝ):Prop :=
  ∃ (W:Range m) (C:ℝ) (τ:Fin m → ℝ),
    U.Gate q W C ψ τ ∧ x ∈ Icc W.l W.h ∧
    0 ≤ W.y ∧ 0 ≤ W.H ∧ vertical q W.h W.y ∧ W.h^2+W.y^2 ≤ W.H^2 ∧
    D ≤ cosine W ψ ∧ U.score W C E τ L A ≤ cosine W ψ*B
variable {E B X D:ℝ} {L:Fin m → ℝ}
lemma Valid.read (G:Valid U n g q E L T A) (M:Mirror.Data n p F g)
    (hψ:|M.β.arg| ≤ ψ) (hv:0 ≤ v) (p₀:0 < (Mirror.logPoint p F v).re)
    (b:U.Sheet q ψ E A L (axis n p F v) D B) (dp:0 < D) (bp:0 ≤ B) :
    D ≤ Real.cos (M.azimuth (Mirror.logPoint p F v)) ∧
    PairInterp.target n M.body (Mirror.logPoint p F v) ≤
      Real.cos (M.azimuth (Mirror.logPoint p F v))*B:=by
  obtain ⟨W,C,τ,H,hs,y,t,c,k,l,e⟩:=b
  have j:=Fits.place M.S G.degree G.budget G.ready.qp hv hs H.pane.left y t c k
  exact ⟨l.trans (j.cos_bound M hψ),G.positive M hψ H j p₀ (dp.le.trans l) bp e⟩
variable {k:ℕ} {a₀ b₀ j₀ q₀:ℝ}
theorem Valid.integral (G:Valid U n g q E L T A)
    (M:ArcError.Test n p F g a₀ b₀ j₀ q₀ r)
    (e:ArcError.errorSize n a₀ b₀ j₀ q₀ r < 1) (hψ:|M.β.arg| ≤ ψ)
    (d:Schedule k X) (x:1 ≤ X) (dp:0 < D)
    (cover:∀ s ∈ Ioc (0:ℝ) X,U.Sheet q ψ E A L s D (d.value s)) :
    kappa n g ≤ d.result n (ArcError.relativeError n a₀ b₀ j₀ q₀ r/D):=by
  have u:0 ≤ ArcError.peak b₀ j₀:=add_nonneg (sq_nonneg _) M.nnJ
  refine d.energy_bound M.S (div_nonneg (M.error_nonneg e) dp.le) u x ?_
    (fun _ h => lower_velocity M h)
  intro v hv
  have b:=M.compare e hv.1 dp (d.nonneg v)
  have z:=M.log_positive hv.1
  have t:∀ l:(n:ℝ)*(Mirror.logPoint p F v).re ≤ v,
      D ≤ Real.cos (M.toData.azimuth (Mirror.logPoint p F v)) ∧
      PairInterp.target n M.body (Mirror.logPoint p F v) ≤
        Real.cos (M.toData.azimuth (Mirror.logPoint p F v))*d.value v:=by
    intro l
    have r:axis n p F v ≤ v:=by rwa [sample_axis]
    have k:axis n p F v ∈ Ioc (0:ℝ) X :=
      ⟨by rw [sample_axis];exact mul_pos M.np z,r.trans hv.2⟩
    obtain ⟨c,h⟩:=G.read M.toData hψ hv.1.le z (cover _ k) dp (d.nonneg _)
    exact ⟨c,h.trans (mul_le_mul_of_nonneg_left (d.mono r) (dp.le.trans c))⟩
  simpa only [phiCost,div_eq_mul_inv,mul_assoc] using b t
end Mesh
end High
end Tang
end
section
namespace Tang
open Tang.Schur Tang.Path
namespace High
variable {n m:ℕ} {p:ℂ[X]} {F g:ℂ → ℂ} {u v q r d l h Y:ℝ}
open Tang.Mirror
variable {G:ℝ}
lemma sineBound (S:Spin n p F g) (hn:100 ≤ n) (h:‖initial g‖ ≤ G)
    (hg:G ≤ 2) :
    errorSine n ‖p.eval 0‖ G ∈ Icc (0:ℝ) (1/10^13):=by
  have wp:0 ≤ 1-‖p.eval 0‖:=sub_nonneg.mpr S.toInverse.pUpper
  have lp:=S.toInverse.rootLow
  have nn:=high hn
  have s:=smallRadial S.toInverse hn
  have gn:=(norm_nonneg _).trans h
  have f:0 ≤ (n:ℝ)-2:=by linarith
  have l:0 ≤ (n:ℝ)-1:=by linarith
  unfold errorSine ratioBound
  refine ⟨by positivity,?_⟩
  refine (mul_le_mul_of_nonneg_left (min_le_right _ _) wp).trans ?_
  have y:4*n*(n-1)*G/‖p.eval 0‖ ≤ 9*(n:ℝ)^2:=by
    rw [div_le_iff₀ (by linarith:0 < ‖p.eval 0‖)]
    have a:=mul_le_mul (show 4*(n:ℝ)*(n-1) ≤ 4*(n:ℝ)^2 by nlinarith)
      hg gn (by positivity)
    linarith [mul_le_mul_of_nonneg_left lp.le (sq_nonneg (n:ℝ)),sq_nonneg (n:ℝ)]
  exact (mul_le_mul_of_nonneg_left y wp).trans (by linarith)
lemma phaseTiny (S:Spin n p F g) (hn:100 ≤ n) (h:‖initial g‖ ≤ G)
    (hg:G ≤ 2):errorSine n ‖p.eval 0‖ G < 1 ∧
    correctionAngle (errorSine n ‖p.eval 0‖ G) ≤ 1/10^12:=by
  obtain ⟨b,a⟩:=sineBound S hn h hg
  have t:0.5 ≤ Real.sqrt (1-(errorSine n ‖p.eval 0‖ G)^2) :=
    Real.le_sqrt_of_sq_le (by nlinarith)
  refine ⟨by linarith,?_⟩
  rw [correctionAngle,div_le_iff₀ (by linarith:0 < Real.sqrt (1-(errorSine n ‖p.eval 0‖ G)^2))]
  linarith
lemma discount_lower (S:Spin n p F g) (hn:100 ≤ n) :
    1-1/10^12 ≤ discount ‖p.eval 0‖ (1/10^12):=by
  have k:=excess_tiny S hn
  have p:=sub_nonneg.mpr S.toInverse.pUpper
  have b:=le_mul_of_one_le_left p (show (1:ℝ) ≤ n by linarith [high hn])
  have l:=norm_pos_iff.mpr S.toInverse.atZero
  rw [discount,le_div_iff₀ (by positivity)]
  field_simp
  linarith
end High
end Tang
end
section
namespace Tang
open Tang.Schur Tang.Path
namespace High
variable {n m:ℕ} {p:ℂ[X]} {F g:ℂ → ℂ} {u v q r d l h Y:ℝ}
open Tang.Mirror
variable {B G X I J s ψ:ℝ}
lemma boost (M:Data n p F g) (hn:100 ≤ n) (h:‖initial g‖ ≤ G) (hg:G ≤ 2)
    (b:PairInterp.target n M.body 0 ≤ B) (bp:B ∈ Icc (0:ℝ) 1) :
    Real.sqrt (1/(1+B))-1/10^10 ≤ (g 0).re:=by
  obtain ⟨s,e⟩:=phaseTiny M.S hn h hg
  have d:=discount_lower M.S hn
  have dp:=lt_of_lt_of_le (by norm_num:(0:ℝ) < 1-1/10^12) d
  have k:=(M.update M.orig_pos le_rfl h s e dp b bp.2).2
  have q:=bp.1
  have l:0 < 1+B:=by linarith
  have a:1/(1+B) ≤ (g 0).re^2+2/10^12:=by
    have v:1/(1+B)-1/10^12 ≤ discount ‖p.eval 0‖ (1/10^12)/(1+B):=by
      rw [sub_le_iff_le_add',← mul_le_mul_iff_left₀ l]
      field_simp
      linarith
    linarith
  have t:0.5 ≤ Real.sqrt (1/(1+B)):=Real.le_sqrt_of_sq_le
    (by rw [le_div_iff₀ l];linarith [bp.2])
  have p:=Real.sq_sqrt (show 0 ≤ 1/(1+B) by positivity)
  by_contra! bad
  linarith [mul_pos (sub_pos.mpr bad)
    (show 0 < Real.sqrt (1/(1+B))+(g 0).re by linarith [M.S.initial]),M.S.initial]
lemma entrance (M:Data n p F g) (hn:100 ≤ n) (h:‖initial g‖ ≤ G) (hg:G ≤ 2)
    (q:(g 0).im^2 ≤ J) (hs:G*J ≤ s) (st:s < 1)
    (v:2*Real.sqrt (s/(1-s))+1/10^12 ≤ ψ):|M.β.arg| ≤ ψ:=by
  obtain ⟨k,e⟩:=phaseTiny M.S hn h hg
  exact (M.tilt_price M.orig_pos le_rfl h k e
    ((mul_le_mul_of_nonneg_left q ((norm_nonneg _).trans h)).trans hs) st).trans v
end High
end Tang
end
section
namespace Tang
open Tang.Schur Tang.Path
namespace High
variable {n m:ℕ} {p:ℂ[X]} {F g:ℂ → ℂ} {u v q r d l h Y:ℝ}
lemma slow_exp (hn:100 ≤ n) (h:v ≤ 1):Real.exp (v/n) ≤ 1.02:=by
  have b:v/(n:ℝ) ≤ 0.01:=by
    rw [div_le_iff₀ (show (0:ℝ) < n by linarith [high hn])]
    linarith [high hn]
  exact (Real.exp_le_exp.mpr b).trans (by linarith [Mirror.exp_le (by norm_num:(0.01:ℝ)<1)])
lemma first_real (S:Spin n p F g) (hn:100 ≤ n) (h:kappa n g-angular n g ≤ 0.29)
    (a:0.90 ≤ (g 0).re) (hv:v ∈ Icc (0:ℝ) 1):x n g v ∈ Icc (0.50:ℝ) 1.50:=by
  have e:=S.pointXsq hv.1
  have l:π^2*(x n g v-(g 0).re)^2 ≤ 2*0.29*1.02*2.5:=by
    refine e.trans ?_
    have k:=hv.1
    gcongr <;> first | linarith [hv.2] | exact slow_exp hn hv.2
  have m:|x n g v-(g 0).re| ≤ 0.4:=by
    apply (sq_le_sq₀ (abs_nonneg _) (by norm_num:(0:ℝ) ≤ 0.4)).mp
    rw [sq_abs]
    linarith [mul_le_mul_of_nonneg_right piLow.le (sq_nonneg (x n g v-(g 0).re))]
  have r:‖g 0‖ ≤ 1.1:=by nlinarith [Mirror.root_upper S]
  exact ⟨by linarith [(abs_le.mp m).1],by linarith [(abs_le.mp m).2,Complex.re_le_norm (g 0)]⟩
lemma lateBound (hn:100 ≤ n):0.11 ≤ ArcError.late n 0.5 0.052 0.161:=by
  have nn:=high hn
  have np:0 < (n:ℝ):=by linarith
  have a:1/(2*(n:ℝ)) ≤ 0.005:=by rw [div_le_iff₀ (by positivity)];linarith
  have l:0.30 ≤ ArcError.start n 0.5 0.052+0.161:=by unfold ArcError.start;linarith
  have b:0.196 ≤ ArcError.start n 0.5 0.052:=by unfold ArcError.start;linarith
  have t:ArcError.start n 0.5 0.052 ≤ 0.2:=by
    unfold ArcError.start
    linarith [show 0 ≤ 1/(2*(n:ℝ)) by positivity]
  rw [ArcError.late,le_min_iff]
  constructor
  · have y:(ArcError.start n 0.5 0.052-0.161/2+0.161)^2/(2*n) ≤ 0.001:=by
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    rw [ArcError.gap];linarith
  rw [ArcError.gap]
  field_simp
  nlinarith
end High
end Tang
end
section
namespace Tang
open Tang.Schur Tang.Path
namespace High
variable {n m:ℕ} {p:ℂ[X]} {F g:ℂ → ℂ} {u v q r d l h Y:ℝ}
open ArcError
lemma earlyBound (hn:100 ≤ n) :
    (start n 0.5 0.052+2*0.052)^2/(2*n) < start n 0.5 0.052:=by
  have nn:=high hn
  have np:0 < (n:ℝ):=by linarith
  have a:1/(2*(n:ℝ)) ≤ 0.005:=by rw [div_le_iff₀ (by positivity)];linarith
  have b:0.196 ≤ start n 0.5 0.052:=by unfold start;linarith
  have t:start n 0.5 0.052 ≤ 0.2:=by
    unfold start
    linarith [show 0 ≤ 1/(2*(n:ℝ)) by positivity]
  rw [div_lt_iff₀ (by positivity)]
  nlinarith
structure Curtain (n:ℕ) (g:ℂ → ℂ):Prop where
  real:kappa n g-angular n g ≤ 0.29
  imag:angular n g ≤ 0.16
  origin:0.90 ≤ (g 0).re
lemma Curtain.conditions (B:Curtain n g) (S:Spin n p F g) (hn:100 ≤ n) :
    Conditions n g 0.5 1.5 0.052 0.161 ‖p.eval 0‖:=by
  have wp {t:ℝ} (u:t ∈ Icc (0:ℝ) 1):x n g t ∈ Icc (0.5:ℝ) 1.5:=by
    have q:=first_real S hn B.real B.origin u
    constructor <;> linarith [q.1,q.2]
  have pp:=thetaLow hn
  have w:=B.imag
  apply prepare S (fun t h => (wp h).1) (fun t h => (wp h).2) w
  · rw [div_le_iff₀ Real.pi_pos]
    linarith [Real.pi_gt_three,Real.pi_gt_d4]
  · rw [div_le_iff₀ (by linarith:0 < 1+sigma n)]
    linarith
  · norm_num
  · unfold peak;linarith [high hn]
  · exact earlyBound hn
  exact lt_of_le_of_lt (excess_tiny S hn) ((by norm_num:(1:ℝ)/10^15 < 0.11).trans_le (lateBound hn))
noncomputable def Curtain.test (B:Curtain n g) (M:Mirror.Data n p F g) (hn:100 ≤ n) :
    Test n p F g 0.5 1.5 0.052 0.161 ‖p.eval 0‖ :=
  ⟨M,B.conditions M.S hn,M.orig_pos,le_rfl⟩
end High
end Tang
end
section
namespace Tang
open Tang.Schur Tang.Path
namespace High
variable {n m:ℕ} {p:ℂ[X]} {F g:ℂ → ℂ} {u v q r d l h Y:ℝ}
open ArcError
lemma aggregate_small (S:Spin n p F g) (hn:100 ≤ n) :
    aggregate n 0.5 1.5 0.052 0.161 ‖p.eval 0‖ ≤ 20*(n:ℝ)^2:=by
  have pp:=S.toInverse.rootLow
  have k:=S.toInverse.pUpper
  have np:=high hn
  have mp:=S.toInverse.pos
  have d:(n:ℝ)*(n-1) ≤ (n:ℝ)^2:=by nlinarith
  have b:0 ≤ (n:ℝ)-1:=by linarith
  rw [aggregate,max_le_iff]
  constructor
  · apply le_trans (min_le_left _ _)
    rw [first_disk,div_le_iff₀ (by nlinarith:0 < ‖p.eval 0‖*0.5^2)]
    have e:=mul_le_mul_of_nonneg_left (slow_exp hn (le_refl 1)) (mul_nonneg mp.le b)
    linarith [mul_le_mul_of_nonneg_left pp.le (sq_nonneg (n:ℝ)),sq_nonneg (n:ℝ)]
  apply le_trans (min_le_left _ _)
  have l:0.10 ≤ late n 0.5 0.052 0.161-n*(1-‖p.eval 0‖):=by
    linarith [lateBound hn,excess_tiny S hn]
  rw [second_disk,div_le_iff₀
    (by linarith:0 < late n 0.5 0.052 0.161-n*(1-‖p.eval 0‖))]
  linarith [mul_le_mul_of_nonneg_left l (sq_nonneg (n:ℝ)),
    mul_le_of_le_one_right (mul_nonneg mp.le b) k,sq_nonneg (n:ℝ)]
lemma arc_size (S:Spin n p F g) (hn:100 ≤ n) :
    errorSize n 0.5 1.5 0.052 0.161 ‖p.eval 0‖ ≤ 1/10^13:=by
  have k:=excess_bound S.toInverse.rootLow.le S.toInverse.pUpper
  have p:=Mirror.excess_nn (norm_pos_iff.mpr S.toInverse.atZero) S.toInverse.pUpper
  rw [errorSize]
  refine (mul_le_mul_of_nonneg_left (aggregate_small S hn) p).trans ?_
  linarith [mul_le_mul_of_nonneg_right k (sq_nonneg (n:ℝ)),smallRadial S.toInverse hn]
lemma arc_error (S:Spin n p F g) (hn:100 ≤ n) :
    relativeError n 0.5 1.5 0.052 0.161 ‖p.eval 0‖ ≤ 1/10^13:=by
  have k:=arc_size S hn
  rcases le_total 0 (errorSize n 0.5 1.5 0.052 0.161 ‖p.eval 0‖) with a|a
  · exact (allowance_bound S.toInverse.rootLow.le a (by linarith)).trans k
  rw [relativeError,Mirror.allowance]
  refine le_trans ?_ (by norm_num:(0:ℝ) ≤ 1/10^13)
  exact mul_nonpos_of_nonneg_of_nonpos (by positivity)
    (div_nonpos_of_nonpos_of_nonneg a (by linarith))
end High
end Tang
end
section
namespace Tang
open Tang.Schur Tang.Path
namespace High
variable {n m:ℕ} {p:ℂ[X]} {F g:ℂ → ℂ} {u v q r d l h Y:ℝ}
open ArcIntegral
lemma factor_small (hn:100 ≤ n):factor n ≤ 1.014:=by
  have b:=reciprocal hn
  have e:Real.exp ((n:ℝ)⁻¹/4) ≤ 1.003:=by
    have x:=Real.exp_le_exp.mpr (show (n:ℝ)⁻¹/4 ≤ 0.0025 by linarith [b.2])
    exact x.trans (by linarith [Mirror.exp_le (by norm_num:(0.0025:ℝ)<1)])
  have m:sigma n ≤ 1:=Real.sin_le_one _
  have sp:0 < sigma n:=Mellin.sig (show 8 ≤ n by omega)
  unfold ArcIntegral.factor
  apply le_trans _ (by norm_num:(1:ℝ)*(1+0.01)*1.003 ≤ 1.014)
  have i:=b.2
  gcongr
lemma error_small {L:ℝ} (hn:100 ≤ n) (x:L ∈ Icc (1:ℝ) 100)
    (p:h ≤ 1/10^11):h*(1+sigma n*beta n*(L+2.12)) ≤ 1/10^9:=by
  have sp:0 < sigma n:=Mellin.sig (show 8 ≤ n by omega)
  have s:=(beta_bounds (show 8 ≤ n by omega)).2
  have d:sigma n ≤ 1:=Real.sin_le_one _
  have a:=beta_pos (show 8 ≤ n by omega)
  have b:=x.2
  have l:=x.1
  apply le_trans _ (by norm_num:(1:ℝ)/10^11*(1+1*(9/16)*(100+2.12)) ≤ 1/10^9)
  have k:0 ≤ L + 2.12:=by linarith
  gcongr
noncomputable def finalCost {L:ℝ} (d:Schedule m L) :=
  d.amount+d.total*(L*Real.exp (L/2)*half L-bottom L)+half L+0.0132*d.total
lemma result_bound {L:ℝ} {d:Schedule m L} (hn:100 ≤ n)
    (x:L ∈ Icc (1:ℝ) 100) (p:h ≤ 1/10^11)
    (c:finalCost d ≤ u) (k:0 ≤ u) :
    d.result n h ≤ 1.014*u+1/10^9:=by
  have nn:=high hn
  have t:=d.last_nn
  have s:1.3*d.total/(n-1) ≤ 0.0132*d.total:=by
    rw [div_le_iff₀ (by linarith:0 < (n:ℝ)-1)]
    linarith [mul_le_mul_of_nonneg_right nn t]
  rw [Schedule.result]
  exact add_le_add
    ((mul_le_mul_of_nonneg_left ((add_le_add_right s _).trans c)
      (factor_pos (show 8 ≤ n by omega)).le).trans (mul_le_mul_of_nonneg_right (factor_small hn) k))
    (error_small hn x p)
end High
end Tang
end
section
namespace Tang
open Tang.Schur Tang.Path
namespace High
variable {n m:ℕ} {p:ℂ[X]} {F g:ℂ → ℂ} {u v q r d l h Y:ℝ}
open DiskPair
namespace Mesh
variable {U:Mesh m} {W:Range m} {s:Finset (Fin m)} {C ψ τ T A:ℝ}
open ArcIntegral
variable {E X:ℝ} {L:Fin m → ℝ} {k:ℕ}
theorem Valid.finish (G:Valid U n g q E L T A) (M:Mirror.Data n p F g)
    (hψ:|M.β.arg| ≤ ψ) (B:Curtain n g)
    (d:Schedule k X) (x:X ∈ Icc (1:ℝ) 100)
    (cover:∀ s ∈ Ioc (0:ℝ) X,U.Sheet q ψ E A L s 0.01 (d.value s))
    (c:finalCost d ≤ u) (a:0 ≤ u) (j:1.014*u+1/10^9 < kappa n g):False:=by
  have l:=G.integral (B.test M G.degree)
    (lt_of_le_of_lt (arc_size M.S G.degree) (by norm_num)) hψ d x.1 (by norm_num) cover
  exact j.not_ge (l.trans (result_bound G.degree x (by
    rw [div_le_iff₀ (by norm_num:(0:ℝ)<0.01)]
    linarith [arc_error M.S G.degree]) c a))
end Mesh
end High
end Tang
end
section
namespace Tang
open Tang.Schur Tang.Path
namespace High
variable {n m:ℕ} {p:ℂ[X]} {F g:ℂ → ℂ} {u v q r d l h Y:ℝ}
open Tang.Logistic Tang.Mean
variable {X t₀ z H Q M Z a b m₁ j w D c b₀:ℝ}
noncomputable def priceRate (v h:ℝ):=v/(Real.exp (v*h)-1)
noncomputable def expSlope (h v:ℝ):=v/(2*Real.sinh (v*h/2))
lemma slope_pos (p:0 < v) (q:0 < h):0 < expSlope h v :=
  div_pos p (mul_pos zero_lt_two (Real.sinh_pos_iff.mpr (by positivity)))
lemma slope_le (p:0 < v) (q:0 < h):expSlope h v ≤ 1/h:=by
  have s:=Real.sinh_pos_iff.mpr (show 0 < v*h/2 by positivity)
  rw [expSlope,div_le_div_iff₀ (by positivity) q]
  linarith [Real.self_le_sinh_iff.mpr (show 0 ≤ v*h/2 by positivity)]
lemma slope_decrease (q:0 < h):AntitoneOn (expSlope h) (Ioi 0):=by
  have d (v:ℝ) (p:0 < v):HasDerivAt (expSlope h)
      ((2*Real.sinh (v*h/2)-v*(2*(Real.cosh (v*h/2)*(h/2)))) /
        (2*Real.sinh (v*h/2))^2) v:=by
    have s:=Real.sinh_pos_iff.mpr (show 0 < v*h/2 by positivity)
    have i:=(((hasDerivAt_id' v).mul_const h).div_const 2).sinh
    rw [one_mul] at i
    simpa only [one_mul] using! (hasDerivAt_id' v).div (i.const_mul (2:ℝ)) (by positivity)
  refine antitoneOn_of_deriv_nonpos (convex_Ioi _)
    (fun x m => (d x m).continuousAt.continuousWithinAt)
    (fun x m => (d x (interior_subset m)).differentiableAt.differentiableWithinAt) ?_
  intro x m
  have p:0 < x:=interior_subset m
  rw [(d x p).deriv]
  apply div_nonpos_of_nonpos_of_nonneg _ (sq_nonneg _)
  linarith [second (show 0 ≤ x*h/2 by positivity)]
lemma priceD (p:0 < v) (q:0 < h) :
    HasDerivAt (priceRate v) (-(expSlope h v)^2) h:=by
  have e:0 < Real.exp (v*h)-1:=sub_pos.mpr (Real.one_lt_exp_iff.mpr (by positivity))
  have d:=(hasDerivAt_const h v).div
    ((((hasDerivAt_id' h).const_mul v).exp).sub_const 1) e.ne'
  have b:Real.exp (v*h)-1 = 2*Real.sinh (v*h/2)*Real.exp (v*h/2):=by
    rw [Real.sinh_eq]
    have t:=Real.exp_add (v*h/2) (v*h/2)
    rw [add_halves] at t
    have y:=Real.exp_add (-(v*h/2)) (v*h/2)
    rw [neg_add_cancel,Real.exp_zero] at y
    linarith
  refine d.congr_deriv ?_
  simp only [zero_mul,zero_sub,mul_one]
  have c:Real.exp (v*h) = (Real.exp (v*h/2))^2:=by
    rw [← Real.exp_natCast_mul,show ((2:ℕ):ℝ)*(v*h/2)=v*h by norm_num;ring]
  rw [expSlope,b,c]
  have s:=Real.sinh_pos_iff.mpr (show 0 < v*h/2 by positivity)
  field_simp
end High
end Tang
end
section
namespace Tang
open Tang.Schur Tang.Path
namespace High
variable {n m:ℕ} {p:ℂ[X]} {F g:ℂ → ℂ} {u v q r d l h Y:ℝ}
open Tang.Logistic Tang.Mean
variable {X t₀ z H Q M Z a b m₁ j w D c b₀:ℝ}
lemma spread_mono (p:0 < v) (r:v ≤ X) :
    MonotoneOn (fun h => priceRate X h - priceRate v h) (Ioi 0):=by
  have d (x:ℝ) (m:0 < x):=(priceD (p.trans_le r) m).sub (priceD p m)
  refine monotoneOn_of_deriv_nonneg (convex_Ioi _)
    (fun x m => (d x m).continuousAt.continuousWithinAt)
    (fun x m => (d x (interior_subset m)).differentiableAt.differentiableWithinAt) ?_
  intro x m
  have b:0 < x:=interior_subset m
  change 0 ≤ deriv (priceRate X - priceRate v) x
  rw [(d x b).deriv]
  have e:=slope_decrease b p (p.trans_le r) r
  linarith [pow_le_pow_left₀ (slope_pos (p.trans_le r) b).le e 2]
lemma delay_mono (p:0 < v) :
    AntitoneOn (fun h => 1/h-priceRate v h) (Ioi 0):=by
  have d (x:ℝ) (m:0 < x):=((hasDerivAt_id' x).inv m.ne').sub (priceD p m)
  simp only [one_div]
  refine antitoneOn_of_deriv_nonpos (convex_Ioi _)
    (fun x m => (d x m).continuousAt.continuousWithinAt)
    (fun x m => (d x (interior_subset m)).differentiableAt.differentiableWithinAt) ?_
  intro x m
  have b:0 < x:=interior_subset m
  change deriv ((fun x => x)⁻¹ - priceRate v) x ≤ 0
  rw [(d x b).deriv]
  have e:=pow_le_pow_left₀ (slope_pos p b).le (slope_le p b) 2
  rw [div_pow,one_pow] at e
  rw [neg_div]
  exact sub_nonpos.mpr (neg_le_neg e)
lemma logD (p:0 < v) (q:0 < h) :
    HasDerivAt (fun h => Real.log (t (v*h))) (priceRate v h) h:=by
  have d:=(td (v*h)).comp h ((hasDerivAt_id' h).const_mul v)
  refine (d.log (tPos (mul_pos p q)).ne').congr_deriv ?_
  simp only [Function.comp_apply,t,priceRate,Real.exp_neg]
  have a:=Real.one_lt_exp_iff.mpr (mul_pos p q)
  have b:0 < 1-(Real.exp (v*h))⁻¹:=sub_pos.mpr (inv_lt_one_of_one_lt₀ a)
  have c:=sub_pos.mpr a
  field_simp
lemma support (p:0 < v) (r:v ≤ X) (q:0 < h) (u:h ≤ t₀) :
    Real.log (t (X*t₀))-Real.log (t (v*t₀))-t₀*(priceRate X t₀-priceRate v t₀) ≤
    Real.log (t (X*h))-Real.log (t (v*h))-h*(priceRate X t₀-priceRate v t₀):=by
  let f (x:ℝ):=Real.log (t (X*x))-Real.log (t (v*x))-x*(priceRate X t₀-priceRate v t₀)
  have d (x:ℝ) (m:x ∈ Icc h t₀):=((logD (p.trans_le r) (q.trans_le m.1)).sub
    (logD p (q.trans_le m.1))).sub ((hasDerivAt_id' x).mul_const (priceRate X t₀-priceRate v t₀))
  suffices AntitoneOn f (Icc h t₀) from this ⟨le_rfl,u⟩ ⟨u,le_rfl⟩ u
  refine antitoneOn_of_deriv_nonpos (convex_Icc _ _)
    (fun x m => (d x m).continuousAt.continuousWithinAt)
    (fun x m => (d x (interior_subset m)).differentiableAt.differentiableWithinAt) ?_
  intro x m
  have a:x ∈ Icc h t₀:=interior_subset m
  rw [show deriv f x = _ from (d x a).deriv,one_mul]
  exact sub_nonpos.mpr (spread_mono p r (q.trans_le a.1) (q.trans_le u) a.2)
end High
end Tang
end
section
namespace Tang
open Tang.Schur Tang.Path
namespace High
variable {n m:ℕ} {p:ℂ[X]} {F g:ℂ → ℂ} {u v q r d l h Y:ℝ}
open Tang.Logistic Tang.Mean
variable {X t₀ z H Q M Z a b m₁ j w D c b₀:ℝ}
noncomputable def fraction (n:ℕ):=100/(n:ℝ)
noncomputable def stepRatio (X v:ℝ):=dur 100 X/dur 100 v
noncomputable def tallRatio (X v:ℝ) :=
  stepRatio X v*(1+priceRate v 0.01/100-priceRate X 0.01/100)
lemma frac_mem (hn:100 ≤ n):fraction n ∈ Ioc (0:ℝ) 1:=by
  have a:=high hn
  have b:0 < (n:ℝ):=by linarith
  exact ⟨by unfold fraction;positivity,(div_le_one b).mpr a⟩
lemma duration_quot (hn:100 ≤ n) (X v:ℝ) :
    dur n X/dur n v = t (X*(n:ℝ)⁻¹)/t (v*(n:ℝ)⁻¹):=by
  have a:=high hn
  rw [dur,dur,slow,slow,t,t,mul_div_mul_left _ _ (show (n:ℝ) ≠ 0 by linarith)]
  simp only [div_eq_mul_inv,neg_mul]
lemma support_ratio (hn:100 ≤ n) (p:0 < v) (r:v ≤ X) :
    (1-fraction n)*tallRatio X v+fraction n*stepRatio X v ≤ dur n X/dur n v:=by
  obtain ⟨q,u⟩:=reciprocal hn
  have px:=p.trans_le r
  have s:=support p r q u
  have d:=Real.log_le_sub_one_of_pos
    (div_pos (div_pos (tPos (mul_pos px q)) (tPos (mul_pos p q)))
      (div_pos (tPos (mul_pos px (q.trans_le u))) (tPos (mul_pos p (q.trans_le u)))))
  rw [Real.log_div (by exact (div_pos (tPos (mul_pos px q)) (tPos (mul_pos p q))).ne')
    (by exact (div_pos (tPos (mul_pos px (q.trans_le u))) (tPos (mul_pos p (q.trans_le u)))).ne'),
    Real.log_div (tPos (mul_pos px q)).ne' (tPos (mul_pos p q)).ne',
    Real.log_div (tPos (mul_pos px (q.trans_le u))).ne' (tPos (mul_pos p (q.trans_le u))).ne'] at d
  have b:=div_pos (tPos (mul_pos px (q.trans_le u))) (tPos (mul_pos p (q.trans_le u)))
  rw [_root_.le_sub_iff_add_le,le_div_iff₀ b] at d
  rw [tallRatio,stepRatio,duration_quot hn,duration_quot (le_refl 100:(100:ℕ) ≤ 100),
    show ((100:ℕ):ℝ)⁻¹ = 0.01 by norm_num,fraction,div_eq_mul_inv (100:ℝ) (n:ℝ)]
  linarith [mul_le_mul_of_nonneg_right s b.le]
end High
end Tang
end
section
namespace Tang
open Tang.Schur Tang.Path
namespace High
variable {n m:ℕ} {p:ℂ[X]} {F g:ℂ → ℂ} {u v q r d l h Y:ℝ}
open Tang.Logistic Tang.Mean
variable {X t₀ z H Q M Z a b m₁ j w D c b₀:ℝ}
open Tang.Exposure
lemma dur₀:dur 100 v = 100*(1-Real.exp (-v/100)):=by rw [dur,slow]; norm_num
lemma dur_min (hn:100 ≤ n):dur 100 v ≤ dur n v:=by
  rw [dur₀,dur,slow]
  linarith [exp_dilute (U:=-v) (high hn)]
lemma end_duration (hn:100 ≤ n) (p:0 < v) :
    n*(dur n v-v*slow n v)/dur n v = 1/(n:ℝ)⁻¹-priceRate v (n:ℝ)⁻¹:=by
  have k:0 < (n:ℝ):=by linarith [high hn]
  rw [dur,slow,neg_div,Real.exp_neg,priceRate,← div_eq_mul_inv  v]
  have d:=Real.one_lt_exp_iff.mpr (div_pos p k)
  have a:=sub_pos.mpr d
  have b:=sub_pos.mpr (inv_lt_one_of_one_lt₀ d)
  field_simp
noncomputable def Lmin (v:ℝ) :=
  100-priceRate v 0.01+0.3862-0.5/dur 100 v-0.01
noncomputable def amax (v:ℝ):=0.39044+1.0000415*v/3
noncomputable def ell (v:ℝ):=0.703/dur 100 v
lemma end_cross (hn:100 ≤ n) (p:0 < v):Lmin v ≤ L n v:=by
  obtain ⟨j,k⟩:=reciprocal hn
  have d:=delay_mono p j (j.trans_le k) k
  have m:=div_le_div_of_nonneg_left (show (0:ℝ) ≤ 0.5 by norm_num)
    (durPos (by norm_num:8 ≤ 100) p) (dur_min hn)
  rw [L,end_duration hn p,Lmin,offset,one_div (n:ℝ)]
  dsimp only at d
  rw [show 1/(0.01:ℝ)=100 by norm_num] at d
  rw [show 1/(2*dur n v) = 0.5/dur n v by ring]
  linarith [Real.log_two_gt_d9]
lemma ell_upper (hn:100 ≤ n) (p:0 < v):loss n v ≤ ell v:=by
  rw [loss,ell]
  exact div_le_div₀ (by norm_num) (mul_le_of_le_one_right (by norm_num) (density hn))
    (durPos (by norm_num:8 ≤ 100) p) (dur_min hn)
lemma full_upper (hn:100 ≤ n) :
    nu (n:ℝ)⁻¹ *((n:ℝ)+offset) ≤ (n:ℝ)+1.021:=by
  obtain ⟨a,b⟩:=thetaUp hn
  have d:offset ≤ 0.39:=by rw [offset];linarith [Real.log_two_lt_d9]
  have e:=(nuRange (reciprocal hn)).1
  linarith [mul_le_mul_of_nonneg_left d (show 0 ≤ nu (n:ℝ)⁻¹ by linarith)]
end High
end Tang
end
section
namespace Tang
open Tang.Schur Tang.Path
namespace High
variable {n m:ℕ} {p:ℂ[X]} {F g:ℂ → ℂ} {u v q r d l h Y:ℝ}
open Tang.Logistic Tang.Mean
variable {X t₀ z H Q M Z a b m₁ j w D c b₀:ℝ}
noncomputable def neutral (v:ℝ):=amax v-1.021+2*ell v
noncomputable def intercept (v l:ℝ) :=
  neutral v + l*(0.149*l-2*(0.436-ell v))
noncomputable def gradient (v l b:ℝ) :=
  b*(2*(Lmin v-1.021+ell v-0.436*l)-100*b)
lemma endpoint0 (hn:100 ≤ n) (hb:b ∈ Icc (0:ℝ) 1) :
    fraction n * b ∈ Icc (0:ℝ) 1:=by
  obtain ⟨q,r⟩:=frac_mem hn
  exact ⟨mul_nonneg q.le hb.1,(mul_le_of_le_one_left hb.1 r).trans hb.2⟩
lemma kernel_major (hn:100 ≤ n) (p:0 < v) (hl:0 ≤ l)
    (hb:b ∈ Icc (0:ℝ) 1) :
    K n v l b ≤ amax v + (1+l-b)^2*0.149 + b^2 * ((n:ℝ)+1.021) -
      2*(1+l-b)*((1-b)*0.585-ell v) - 2*b*Lmin v:=by
  have j:0 ≤ 1+l-b:=by linarith [hb.2]
  have a:=hb.1
  have d:0 ≤ 1-b:=sub_nonneg.mpr hb.2
  rw [K]
  exact sub_le_sub (sub_le_sub (add_le_add (add_le_add (normUpper hn p)
    (mul_le_mul_of_nonneg_left (jBound hn) (sq_nonneg _)))
    (mul_le_mul_of_nonneg_left (full_upper hn) (sq_nonneg _)))
    (mul_le_mul_of_nonneg_left (sub_le_sub (mul_le_mul_of_nonneg_left (jLow hn) d)
      (ell_upper hn p)) (by positivity)))
    (mul_le_mul_of_nonneg_left (end_cross hn p) (by positivity))
lemma kernel_upper (hn:100 ≤ n) (p:0 < v) (hl:0 ≤ l)
    (hb:b ∈ Icc (0:ℝ) 1) :
    K n v l (fraction n*b) ≤ intercept v l - fraction n * gradient v l b:=by
  refine (kernel_major hn p hl (endpoint0 hn hb)).trans_eq ?_
  have w:fraction n*(n:ℝ) = 100 :=
    div_mul_cancel₀ _ (show (n:ℝ) ≠ 0 by linarith [high hn])
  unfold intercept gradient neutral
  linear_combination fraction n*b^2*w
lemma kernel_zero (hn:100 ≤ n) (p:0 < v):K n v 0 0 ≤ neutral v:=by
  have t:=kernel_upper hn p (le_refl 0) (show (0:ℝ) ∈ Icc (0:ℝ) 1 from ⟨le_rfl,zero_le_one⟩)
  simpa [intercept,gradient] using t
lemma kernel_nn (hn:100 ≤ n) (p:0 < v) (l₀:0 ≤ l) (hb:b ∈ Icc (0:ℝ) 1) :
    0 ≤ K n v l b :=
  (sq_nonneg _).trans (comboUpper (by omega) p l₀ hb.1 hb.2)
end High
end Tang
end
section
namespace Tang
open Tang.Schur Tang.Path
namespace High
variable {n m:ℕ} {p:ℂ[X]} {F g:ℂ → ℂ} {u v q r d l h Y:ℝ}
open Tang.Logistic Tang.Mean
variable {X t₀ z H Q M Z a b m₁ j w D c b₀:ℝ}
structure Frame (n:ℕ) (g:ℂ → ℂ) (h M Z d a:ℝ):Prop where
  charge:kappa n g - angular n g ≤ h
  start:a ≤ (g 0).re
  gap:d ≤ (g 0).re-baseMean n g
  endpoint:avg (endw n) (x n g) ≤ Z
  bound:|baseMean n g| ≤ M
noncomputable def rough (h v a:ℝ) :=
  √(h*0.20266*neutral v)+√(0.0304*h)-a
noncomputable def fitted (h v M Z d l b r z:ℝ) :=
  M-l*d+z*b*(Z-M)+(r^2+h*0.20266*(intercept v l-z*gradient v l b))/(2*r)
noncomputable def tall (h v M Z d a l b r z:ℝ) :=
  max (max 0 (rough h v a)) (fitted h v M Z d l b r z)
noncomputable def oscillation (h v:ℝ) :=
  h*0.20266*(v^2/9.8696+0.84)/dur 100 v
structure DelayTest (h M Z d a X v l b r:ℝ):Prop where
  pos:0 < v
  short:v ≤ X
  lpos:0 ≤ l
  blend:b ∈ Icc (0:ℝ) 1
  denom:0 < r
  zero:tall h v M Z d a l b r 0 ^ 2 + oscillation h v < tallRatio X v
  one:tall h v M Z d a l b r 1 ^ 2 + oscillation h v < stepRatio X v
lemma frame_charge (S:Spin n p F g) (e:kappa n g-angular n g ≤ h) :
    Mean.H n g ≤ h*0.20266:=by
  rw [Mean.H]
  exact mul_le_mul e Dlow (by unfold D0;positivity) ((sub_pos.mpr S.chargeUpper).le.trans e)
lemma frame_start (S:Spin n p F g) (hn:100 ≤ n) (e:kappa n g-angular n g ≤ h) :
    Mean.H n g*M2 n ≤ 0.0304*h:=by
  have l:=(sub_pos.mpr S.chargeUpper).le.trans e
  refine (mul_le_mul_of_nonneg_left (jBound hn) (Hpos S).le).trans ?_
  linarith [frame_charge S e]
lemma frame_kernel (S:Spin n p F g) (hn:100 ≤ n) (e:kappa n g-angular n g ≤ h)
    (p:0 < v) (l₀:0 ≤ l) (hb:b ∈ Icc (0:ℝ) 1) :
    Mean.H n g*K n v l (fraction n*b) ≤ h*0.20266*(intercept v l-fraction n*gradient v l b):=by
  have a:=frame_charge S e
  exact mul_le_mul a (kernel_upper hn p l₀ hb) (kernel_nn hn p l₀ (endpoint0 hn hb))
    ((Hpos S).le.trans a)
lemma frame_neutral (S:Spin n p F g) (hn:100 ≤ n) (e:kappa n g-angular n g ≤ h)
    (p:0 < v):Mean.H n g*K n v 0 0 ≤ h*0.20266*neutral v:=by
  simpa [intercept,gradient] using
    frame_kernel S hn e p (le_refl 0) (show (0:ℝ) ∈ Icc (0:ℝ) 1 from ⟨le_rfl,zero_le_one⟩)
end High
end Tang
end
section
namespace Tang
open Tang.Schur Tang.Path
namespace High
variable {n m:ℕ} {p:ℂ[X]} {F g:ℂ → ℂ} {u v q r d l h Y:ℝ}
open Tang.Logistic Tang.Mean
variable {X t₀ z H Q M Z a b m₁ j w D c b₀:ℝ}
lemma root_line {a t r:ℝ} (p:0 < r) (e:0 ≤ a) (f:a ≤ t) :
    √a ≤ (r^2+t)/(2*r):=by
  rw [le_div_iff₀ (by positivity)]
  linarith [sq_nonneg (r-√a),Real.sq_sqrt e]
lemma Frame.control (f:Frame n g h M Z d a) (S:Spin n p F g) (hn:100 ≤ n)
    (e:DelayTest h M Z d a X v l b r) :
    |xMean n g v| ≤ tall h v M Z d a l b r (fraction n):=by
  have b₁:=endpoint0 hn e.blend
  have u:=absoluteMean S e.pos e.lpos b₁ f.gap f.endpoint f.bound
  have m:=root_line e.denom
    (mul_nonneg (Hpos S).le (kernel_nn hn e.pos e.lpos b₁))
    (frame_kernel S hn f.charge e.pos e.lpos e.blend)
  rw [tall]
  refine u.trans (max_le ?_ ?_)
  · apply le_trans _ (le_max_right _ _)
    unfold fitted
    linarith
  apply le_trans _ ((le_max_right _ _).trans (le_max_left _ _))
  apply sub_le_sub (add_le_add (Real.sqrt_le_sqrt _) (Real.sqrt_le_sqrt _)) f.start
  · exact frame_neutral S hn f.charge e.pos
  exact frame_start S hn f.charge
lemma Frame.variance (f:Frame n g h M Z d a) (S:Spin n p F g) (hn:100 ≤ n)
    (p:0 < v):xSq n g v ≤ xMean n g v^2 + oscillation h v:=by
  have pn:=durPos S.high p
  have w:=(sub_pos.mpr S.chargeUpper).le.trans f.charge
  have b:=(sub_pos.mpr S.chargeUpper).le
  have t:=Mean.variance S (by omega) p
  rw [xSq,div_le_iff₀ pn,add_mul,mul_comm (xMean n g v ^ 2)]
  refine t.trans (add_le_add_right ?_ _)
  rw [← mul_assoc,Mean.H,mul_assoc (kappa n g-angular n g),oscillation]
  have d:=mul_le_mul f.charge (variance_const hn)
    (by unfold D0;positivity) w
  have e:v^2/(π^2+(v/(2*n))^2) ≤ v^2/9.8696 :=
    div_le_div_of_nonneg_left (sq_nonneg _) (by norm_num) (by linarith [piLow,sq_nonneg (v/(2*n))])
  have z:=mul_le_mul d (add_le_add_left e 0.84) (by positivity)
    (by positivity:0 ≤ h * 0.20266)
  refine z.trans ?_
  have i:=durPos (by norm_num:8 ≤ 100) p
  exact (div_mul_cancel₀ _ i.ne').symm.trans_le
    (mul_le_mul_of_nonneg_left (dur_min hn) (by positivity))
end High
end Tang
end
section
namespace Tang
open Tang.Schur Tang.Path
namespace High
variable {n m:ℕ} {p:ℂ[X]} {F g:ℂ → ℂ} {u v q r d l h Y:ℝ}
open Tang.Logistic Tang.Mean
variable {X t₀ z H Q M Z a b m₁ j w D c b₀:ℝ}
lemma tall_nonneg :
    0 ≤ tall h v M Z d a l b r z:=(le_max_left _ _).trans (le_max_left _ _)
lemma tall_lines (k:z ∈ Ioc (0:ℝ) 1) :
    tall h v M Z d a l b r z ≤ (1-z)*tall h v M Z d a l b r 0+z*tall h v M Z d a l b r 1:=by
  have b₀:=sub_nonneg.mpr k.2
  rw [tall]
  apply max_le
  · apply le_trans _ (add_le_add
      (mul_le_mul_of_nonneg_left (le_max_left _ _) b₀)
      (mul_le_mul_of_nonneg_left (le_max_left _ _) k.1.le))
    exact le_of_eq (by ring)
  apply le_trans _ (add_le_add
    (mul_le_mul_of_nonneg_left (le_max_right _ _) b₀)
    (mul_le_mul_of_nonneg_left (le_max_right _ _) k.1.le))
  exact le_of_eq (by unfold fitted;ring)
lemma weighted_squares {x y X Y q p:ℝ} (k:z ∈ Ioc (0:ℝ) 1)
    (e:0 ≤ q) (f:q ≤ (1-z)*x+z*y)
    (u:x^2+p < X) (v:y^2+p < Y):q^2+p < (1-z)*X+z*Y:=by
  have a:=sub_nonneg.mpr k.2
  have b:=mul_nonneg (mul_nonneg k.1.le a) (sq_nonneg (x-y))
  linarith [pow_le_pow_left₀ e f 2,mul_le_mul_of_nonneg_left u.le a,
    mul_lt_mul_of_pos_left v k.1]
theorem DelayTest.result (e:DelayTest h M Z d a X v l b r)
    (S:Spin n p F g) (hn:100 ≤ n) (f:Frame n g h M Z d a):Delay n g X v:=by
  have k:=frac_mem hn
  have t:=weighted_squares k (abs_nonneg _) ((f.control S hn e).trans (tall_lines k))
    e.zero e.one
  rw [sq_abs] at t
  have w:=(f.variance S hn e.pos).trans_lt (t.trans_le (support_ratio hn e.pos e.short))
  rw [xSq,div_lt_div_iff_of_pos_right (durPos S.high e.pos)] at w
  exact ⟨e.pos.le,w⟩
end High
end Tang
end
section
namespace Tang
open Tang.Schur Tang.Path
namespace High
variable {n m:ℕ} {p:ℂ[X]} {F g:ℂ → ℂ} {u v q r d l h Y:ℝ}
open Tang.Logistic Tang.Mean
variable {X t₀ z H Q M Z a b m₁ j w D c b₀:ℝ}
noncomputable def realCharge (n:ℕ) (g:ℂ → ℂ):=kappa n g-angular n g
noncomputable def theta (n:ℕ) (g:ℂ → ℂ):=3.999504*(g 0).im^2/angular n g
noncomputable def part (n:ℕ) (g:ℂ → ℂ):=angular n g * (1-theta n g/3)
lemma theta_raw (S:Spin n p F g) (hn:100 ≤ n) :
    3.999504*(g 0).im^2 ≤ angular n g:=by
  linarith [ArcError.odd_zero S,mul_le_mul_of_nonneg_right (thetaLow hn) (sq_nonneg (g 0).im),sq_nonneg (g 0).im]
lemma theta_ok (S:Spin n p F g) (hn:100 ≤ n):theta n g ∈ Icc (0:ℝ) 1:=by
  have a:=S.hardy.angularNN S.high
  unfold theta
  refine ⟨by positivity,?_⟩
  rcases eq_or_lt_of_le a with b|b
  · rw [← b,_root_.div_zero]
    norm_num
  exact (div_le_one b).mpr (theta_raw S hn)
lemma theta_total (S:Spin n p F g) (hn:100 ≤ n) :
    angular n g * theta n g = 3.999504*(g 0).im^2:=by
  have e:=S.hardy.angularNN S.high
  have b:=theta_raw S hn
  rw [theta]
  rcases eq_or_lt_of_le e with a|a
  · rw [← a,zero_mul]
    linarith [sq_nonneg (g 0).im]
  exact mul_div_cancel₀ _ a.ne'
lemma tilt_bound (S:Spin n p F g) (hn:100 ≤ n) (a:angular n g ≤ q) (b:theta n g ≤ h) :
    (g 0).im^2 ≤ 1.00025*q*h/4:=by
  have l:=S.hardy.angularNN S.high
  have t:=mul_le_mul a b (theta_ok S hn).1 (l.trans a)
  linarith [theta_total S hn,sq_nonneg (g 0).im]
lemma part_bound (S:Spin n p F g) (hn:100 ≤ n)
    (a:angular n g ≤ q) (b:h ≤ theta n g) :
    part n g ≤ q*(1-h/3):=by
  have l:=S.hardy.angularNN S.high
  rw [part]
  exact mul_le_mul a (by linarith) (by linarith [(theta_ok S hn).2]) (l.trans a)
lemma part_free (S:Spin n p F g) (hn:100 ≤ n) :
    Zoom.free n g ≤ part n g:=by
  rw [Zoom.free,part]
  linarith [theta_total S hn,sq_nonneg (g 0).im]
lemma part_cost (S:Spin n p F g) (hn:100 ≤ n)
    (a:part n g ≤ q):2*lineSq (oddPart g) ≤ 1.0001*q:=by
  have k:2/(1+sigma n) ≤ 1.0001:=by
    have m:=thetaLow hn
    rw [div_le_iff₀ (by linarith:0 < 1+sigma n)]
    linarith
  exact (Zoom.free_cost S k).trans
    (mul_le_mul_of_nonneg_left ((part_free S hn).trans a) (by norm_num))
lemma part_le (S:Spin n p F g) (hn:100 ≤ n) :
    part n g ≤ angular n g:=by
  simpa using part_bound S hn (le_refl _) (theta_ok S hn).1
end High
end Tang
end
section
namespace Tang
open Tang.Schur Tang.Path
namespace High
variable {n m:ℕ} {p:ℂ[X]} {F g:ℂ → ℂ} {u v q r d l h Y:ℝ}
open Tang.Logistic Tang.Mean
variable {X t₀ z H Q M Z a b m₁ j w D c b₀:ℝ}
noncomputable def gamma (q:ℝ) :=
  let b:=1.04*q+1/10^7
  Real.exp (1/2+GammaTest.scale b/4)/Real.sqrt (GammaTest.scale b*GammaTest.anchor b)
lemma gamma_initial (S:Spin n p F g) (hn:100 ≤ n)
    (p₀:part n g ≤ q) (u:q ≤ 1.406) :
    ‖Mirror.initial g‖ ≤ gamma q:=by
  have r:=((Zoom.free_nonneg S).trans (part_free S hn)).trans p₀
  rw [Mirror.initial_norm]
  exact GammaTest.large_gamma S hn r u (by linarith [excess_tiny S hn]) (part_cost S hn p₀)
lemma get_start {G J:ℝ} (S:Spin n p F g)
    (hi:‖Mirror.initial g‖ ≤ G) (q:(g 0).im^2 ≤ J) (h:G*(a^2+J) ≤ 1) :
    a ≤ (g 0).re:=by
  have p:=norm_pos_iff.mpr (Mirror.root_nonzero S)
  rw [Mirror.initial_norm,div_le_iff₀ (by positivity),Complex.sq_norm,Complex.normSq_apply] at hi
  have u:0 < G:=pos_of_mul_pos_left (zero_lt_one.trans_le hi)
    (by linarith [sq_nonneg (g 0).re,sq_nonneg (g 0).im])
  have k:a^2 ≤ (g 0).re^2:=by
    apply le_of_mul_le_mul_left _ u
    linarith [mul_le_mul_of_nonneg_left q u.le]
  exact le_of_sq_le_sq k S.initial
lemma start_gap (S:Spin n p F g) (hn:100 ≤ n) (hu:realCharge n g ≤ h) :
    (g 0).re ≤ baseMean n g+√(0.0304*h):=by
  have e:=Real.sqrt_le_sqrt (frame_start S hn hu)
  linarith [μLower S]
lemma mean_size (S:Spin n p F g) (hn:100 ≤ n) :
    kappa n g ≤ 1.406*(1-baseMean n g^2):=by
  have e:=initialSize S
  have p0:=constantPos S.high
  have u:=div_le_div_of_nonneg_left S.kPos.le p0 (show constantC n ≤ 1.406 by
    linarith [Constants.model_high hn])
  have t:=u.trans (show kappa n g / constantC n ≤ 1-baseMean n g^2 by linarith)
  rw [div_le_iff₀ (by norm_num:(0:ℝ)<1.406)] at t
  linarith
lemma mean_price (S:Spin n p F g) (hn:100 ≤ n) (hc:c ≤ kappa n g)
    (hp:0 ≤ M) (hm:1.406 ≤ c+1.406*M^2):|baseMean n g| ≤ M:=by
  apply (sq_le_sq₀ (abs_nonneg _) hp).mp
  rw [sq_abs]
  linarith [mean_size S hn]
end High
end Tang
end
section
namespace Tang
open Tang.Schur Tang.Path
namespace High
variable {n m:ℕ} {p:ℂ[X]} {F g:ℂ → ℂ} {u v q r d l h Y:ℝ}
open Tang.Logistic Tang.Mean
variable {X t₀ z H Q M Z a b m₁ j w D c b₀:ℝ}
def Domain (n:ℕ) (g:ℂ → ℂ):Prop :=
  angular n g ≤ 0.66 ∧ realCharge n g ≤ 0.45 ∧ kappa n g ≤ 0.71 ∧ 0.69 ≤ (g 0).re
lemma kappa_cap (S:Spin n p F g) (hn:100 ≤ n):kappa n g ≤ 1.406:=by
  linarith [mean_size S hn,sq_nonneg (baseMean n g)]
lemma global_cut {s:ℝ} (c:0 ≤ a) (t:a ≤ M+s)
    (m:h+l ≤ 1.406*(1-M^2)) (u:s^2 = 0.0304*h) :
    1.406*a^2 ≤ (1.406-l)*(1+1.406*0.0304):=by
  linarith [pow_le_pow_left₀ c t 2,sq_nonneg (1.406*0.0304*M-s)]
lemma local_cut {s:ℝ} (c:s ≤ a) (t:a ≤ M+s)
    (m:h+l ≤ 1.406*(1-M^2)) (u:s^2 = 0.0304*h)
    (e:r ≤ s) (b:1.406*0.0304*a ≤ (1+1.406*0.0304)*r) :
    r^2+1.406*0.0304*(a-r)^2 ≤ 0.0304*(1.406-l):=by
  have v:=pow_le_pow_left₀ (sub_nonneg.mpr c) (show a-s ≤ M by linarith) 2
  linarith [mul_nonneg (sub_nonneg.mpr e) (sub_nonneg.mpr b),sq_nonneg (s-r)]
def Cut (l u G a r:ℝ):Prop :=
  u ≤ 1.406 ∧ gamma u ≤ G ∧ 0 ≤ a ∧ G*(a^2+1.00025*u/4) ≤ 1 ∧
    ((1.406-l)*(1+1.406*0.0304) < 1.406*a^2 ∨
      u ≤ 0.66 ∧ 0.69 ≤ a ∧ r^2 ≤ 0.0304*0.45 ∧ r^2 ≤ 0.0304*(0.71-u) ∧
      1.406*0.0304*a ≤ (1+1.406*0.0304)*r ∧
      0.0304*(1.406-l) < r^2+1.406*0.0304*(a-r)^2)
lemma Cut.domain {G:ℝ} (C:Cut l u G a r)
    (S:Spin n p F g) (hn:100 ≤ n) (b:angular n g ∈ Icc l u):Domain n g:=by
  obtain ⟨cu,cg,ap,cp,k⟩:=C
  have w:=gamma_initial S hn ((part_le S hn).trans b.2) cu
  have y:=tilt_bound S hn b.2 (theta_ok S hn).2
  rw [mul_one] at y
  have j:=get_start S (w.trans cg) y cp
  have h:0 < realCharge n g:=sub_pos.mpr S.chargeUpper
  have t:=j.trans (start_gap S hn (le_refl _))
  have m:realCharge n g + l ≤ 1.406*(1-baseMean n g^2):=by
    unfold realCharge
    linarith [mean_size S hn,b.1]
  have e:=Real.sq_sqrt (show 0 ≤ 0.0304*realCharge n g by positivity)
  rcases k with d|⟨uq,au,v,x,f,w⟩
  · exact False.elim (d.not_ge (global_cut ap t m e))
  have cap:realCharge n g ≤ 1.406:=by
    unfold realCharge;linarith [kappa_cap S hn,S.hardy.angularNN S.high]
  have c:√(0.0304*realCharge n g) ≤ a:=by nlinarith
  have q:0.0304*realCharge n g < r^2:=by
    by_contra! bad
    exact w.not_ge (local_cut c t m e (Real.le_sqrt_of_sq_le bad) f)
  exact ⟨b.2.trans uq,by linarith,by unfold realCharge at q;linarith [b.2],au.trans j⟩
end High
end Tang
end
section
namespace Tang
open Tang.Schur Tang.Path
namespace High
variable {n m:ℕ} {p:ℂ[X]} {F g:ℂ → ℂ} {u v q r d l h Y:ℝ}
open Tang.FP Tang.FP.Frac
namespace Numeric
def shrink (q:Frac):=104*q/100+1/10^7
def level (q:Frac):=4+shrink q+(shrink q)^2/2
def argument (q:Frac):=1/2+level q/4
def gammaCheck (q G X:Frac) :=
  (0:Frac).lt G && (0:Frac).lt X && (0:Frac).lt (level q) &&
  ((2*X+2*shrink q-level q)^2).test (level q*(level q-4*shrink q)) &&
  (argument q).light && ((argument q).exu^2).test (G^2*level q*X)
lemma shrink_eq (q:Frac):(shrink q).val = 1.04*q.val+1/10^7:=by
  simp [shrink]
  ring
lemma level_eq (q:Frac):(level q).val = GammaTest.scale (shrink q).val:=by
  simp [level,GammaTest.scale]
lemma certifies_gamma {q G X:Frac} (h:gammaCheck q G X = true):gamma q.val ≤ G.val:=by
  simp [gammaCheck] at h
  obtain ⟨⟨⟨⟨⟨gp,xp⟩,lp⟩,t⟩,a⟩,b⟩:=h
  have u:=val_exu a
  have c:X.val ≤ GammaTest.anchor (shrink q).val:=by
    rw [GammaTest.anchor,← level_eq]
    linarith [Real.le_sqrt_of_sq_le t]
  have y:=xp.trans_le c
  have d:(argument q).val = 1/2 + (level q).val/4:=by simp [argument]
  rw [gamma,← shrink_eq]
  change Real.exp (1/2+GammaTest.scale (shrink q).val/4) /
    Real.sqrt (GammaTest.scale (shrink q).val*GammaTest.anchor (shrink q).val) ≤ _
  rw [← level_eq,← d,div_le_iff₀ (by positivity)]
  apply (sq_le_sq₀ (Real.exp_pos _).le (by positivity)).mp
  rw [mul_pow,Real.sq_sqrt (by positivity),← mul_assoc]
  exact ((pow_le_pow_left₀ (Real.exp_pos _).le u 2).trans b).trans
    (mul_le_mul_of_nonneg_left c (by positivity))
end Numeric
end High
end Tang
end
section
namespace Tang
open Tang.Schur Tang.Path
namespace High
variable {n m:ℕ} {p:ℂ[X]} {F g:ℂ → ℂ} {u v q r d l h Y:ℝ}
open Tang.FP Tang.FP.Frac
namespace Numeric
def million (i:ℕ):Frac:=whole i/1000000
structure Edge where
  endpt:ℕ
  G:ℕ
  X:ℕ
  a:ℕ
  r:ℕ
def zoneCheck (l u G a r:Frac) :=
  let c:Frac:=1406/1000
  let j:Frac:=304/10000
  u.test c && (0:Frac).test a && (G*(a^2+100025*u/400000)).test 1 &&
    (((c-l)*(1+c*j)).lt (c*a^2) ||
      (u.test (66/100) && (69/100:Frac).test a &&
      (r^2).test (j*(45/100)) && (r^2).test (j*(71/100-u)) &&
      (c*j*a).test ((1+c*j)*r) && (j*(c-l)).lt (r^2+c*j*(a-r)^2)))
def Edge.credit (i:ℕ) (e:Edge) :=
  gammaCheck (million e.endpt) (million e.G) (million e.X) &&
    zoneCheck (million i) (million e.endpt) (million e.G) (million e.a) (million e.r)
lemma zone {l u G a r:Frac} (h:zoneCheck l u G a r = true) (g:gamma u.val ≤ G.val) :
    Cut l.val u.val G.val a.val r.val:=by
  simp [zoneCheck] at h
  obtain ⟨⟨⟨hu,hp⟩,e⟩,f⟩:=h
  refine ⟨by linarith,g,hp,by linarith,?_⟩
  rcases f with b|⟨⟨⟨⟨⟨v,w⟩,m⟩,n⟩,k⟩,z⟩
  · exact Or.inl (by linarith)
  right
  exact ⟨by linarith,by linarith,by linarith,by linarith,by linarith,by linarith⟩
def chain:ℕ → List Edge → Bool
  | i,[] => (1406/1000:Frac).test (million i)
  | i,e::L => e.credit i && chain e.endpt L
lemma chain_test (S:Spin n p F g) (hn:100 ≤ n) {i:ℕ} {L:List Edge}
    (h:chain i L = true) (k:(million i).val ≤ angular n g):Domain n g:=by
  induction L generalizing i with
  | nil =>
    simp [chain] at h
    linarith [kappa_cap S hn,S.chargeUpper]
  | cons e L ih =>
    rw [chain,Edge.credit,Bool.and_eq_true,Bool.and_eq_true] at h
    rcases le_or_gt (angular n g) (million e.endpt).val with p₀|p₀
    · exact (zone h.1.2 (certifies_gamma h.1.1)).domain S hn ⟨k,p₀⟩
    exact ih h.2 p₀.le
end Numeric
end High
end Tang
end
section
namespace Tang
open Tang.Schur Tang.Path
namespace High
variable {n m:ℕ} {p:ℂ[X]} {F g:ℂ → ℂ} {u v q r d l h Y:ℝ}
open Tang.FP Tang.FP.Frac
namespace Numeric
def edges:List Edge:=[
   ⟨12443,1124065,3987100,941550,116961⟩,
   ⟨33351,1130266,3965613,936166,116961⟩,
   ⟨68400,1140894,3930106,927039,116961⟩,
   ⟨126919,1159316,3872216,911504,116961⟩,
   ⟨224005,1191892,3779812,884865,116961⟩,
   ⟨316749,1225589,3695474,858328,109338⟩,
   ⟨387207,1253047,3633759,837394,99060⟩,
   ⟨441375,1275342,3587591,820811,90367⟩,
   ⟨483610,1293487,3552316,807571,82959⟩,
   ⟨517073,1308363,3524792,796877,76583⟩,
   ⟨544065,1320696,3502852,788115,71024⟩,
   ⟨566267,1331071,3484974,780815,66102⟩,
   ⟨584930,1339958,3470059,774611,61661⟩,
   ⟨601000,1347735,3457297,769219,57563⟩,
   ⟨615220,1354713,3446064,764408,53677⟩,
   ⟨628214,1361172,3435849,759979,49862⟩,
   ⟨640569,1367385,3426178,755738,45942⟩,
   ⟨652961,1373691,3416518,751455,41641⟩,
   ⟨664851,1379810,3407287,747317,0⟩,
   ⟨681732,1388617,3394241,741394,0⟩,
   ⟨705651,1401340,3375874,732902,0⟩,
   ⟨739449,1419821,3350143,720698,0⟩,
   ⟨787023,1446875,3314333,703093,0⟩,
   ⟨853649,1486937,3264883,677538,0⟩,
   ⟨946357,1547285,3197144,640035,0⟩,
   ⟨1074347,1640573,3104791,583857,0⟩,
   ⟨1249500,1790767,2977756,495950,0⟩,
   ⟨1406000,1952863,2858956,400600,0⟩]
set_option maxHeartbeats 1500000 in
theorem verified:chain 0 edges = true:=by decide +kernel
theorem domain (S:Spin n p F g) (hn:100 ≤ n):Domain n g:=by
  have a:=S.hardy.angularNN S.high
  exact chain_test S hn verified (by simpa [million] using a)
end Numeric
end High
end Tang
end
section
namespace Tang
open Tang.Schur Tang.Path
namespace High
variable {n m:ℕ} {p:ℂ[X]} {F g:ℂ → ℂ} {u v q r d l h Y:ℝ}
open Tang.DiskPair
namespace Cardinal
variable {U r d Y t e y R:ℝ}
noncomputable def shield (r d Y t e y:ℝ):=(r+t)^2-2*(r*e+t*d+Y*y)
noncomputable def ratio (r d Y t e y:ℝ):=shield r d Y t e y/(r+t)^2
structure Edge (r d Y:ℝ):Prop where
  rad:0 < r
  shift:0 ≤ d
  above:0 ≤ Y
  delta:2*r*d ≤ Y^2
lemma ratio_pos (a:Edge r d Y) (b:Edge t e y)
    (h:0 < shield r d Y t e y) :
    ratio r d Y t e y ∈ Ioc (0:ℝ) 1:=by
  obtain ⟨pr,h₁,h₂,_⟩:=a
  obtain ⟨pt,h₃,h₄,_⟩:=b
  have v:0 < (r+t)^2:=by positivity
  exact ⟨div_pos h v,(div_le_one v).mpr (sub_le_self _ (by positivity))⟩
lemma ratio_loss (a:Edge r d Y) (b:Edge t e y) :
    2*(√(r*e)+√(t*d))^2 ≤ (1-ratio r d Y t e y)*(r+t)^2:=by
  obtain ⟨pr,h₁,h₂,p₁⟩:=a
  obtain ⟨pt,h₃,h₄,p₂⟩:=b
  have g:0 < (r+t)^2:=by positivity
  have z:=mul_le_mul p₁ p₂ (by positivity) (sq_nonneg _)
  have k:2*√(r*e)*√(t*d) ≤ Y*y:=by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,mul_pow,mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
    linarith
  rw [ratio,sub_mul,div_mul_cancel₀ _ g.ne',shield,add_sq (√(r*e)),
    Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
  linarith
lemma simplify (a:0 < r) (b:0 < t) :
    (1+r*t/R^2)/(r+t)/√(ratio r d Y t e y) =
    (1+r*t/R^2)/√(shield r d Y t e y):=by
  have p:0 < r+t:=by positivity
  rw [ratio,Real.sqrt_div' _ (sq_nonneg _),Real.sqrt_sq p.le,div_div_div_cancel_right₀ p.ne']
end Cardinal
end High
end Tang
end
section
namespace Tang
open Tang.Schur Tang.Path
namespace High
variable {n m:ℕ} {p:ℂ[X]} {F g:ℂ → ℂ} {u v q r d l h Y:ℝ}
open Tang.DiskPair
namespace Cardinal
variable {U r d Y t e y R:ℝ}
noncomputable def factor (R r d Y t e y:ℝ) :=
  ((R^4-(r*t)^2)/R^4)/√(shield r d Y t e y)*(if r=t then 1 else r^2/|t-r|)
lemma factor_ge (a:0 < r) (b:0 < t) (c:r < R) (f:t < R) :
    0 ≤ factor R r d Y t e y:=by
  have l:=a.trans c
  have m:(r*t)^2 ≤ R^4:=by
    rw [show R^4=(R*R)^2 by ring]
    gcongr
  unfold factor
  have k:=sub_nonneg.mpr m
  split <;> positivity
lemma factor_product (p:0 < R) (a:0 < r) (b:0 < t) :
    factor R r d Y t e y =
    (1+r*t/R^2)/(r+t)/√(ratio r d Y t e y) *
      (1-r*t/R^2)*(if r=t then 1 else r^2/|t-r|):=by
  have h:(R^4-(r*t)^2)/R^4 = (1+r*t/R^2)*(1-r*t/R^2):=by
    field_simp
    ring
  rw [factor,simplify a b,h]
  ring
lemma total_eq {r d Y:Fin m → ℝ} (p:0 < R) (a:∀ i,0 < r i)
    (b:Function.Injective r) (j:Fin m) :
    weight R r (fun i => ratio (r i) (d i) (Y i) (r j) (d j) (Y j)) j =
      (r j)^2 * ∏ i,factor R (r i) (d i) (Y i) (r j) (d j) (Y j):=by
  let f (i:Fin m):=(1+r i*r j/R^2)/(r i+r j)/√(ratio (r i) (d i) (Y i) (r j) (d j) (Y j))
  let g (i:Fin m):=(1-r i*r j/R^2)/|r j-r i|
  let h (i:Fin m):=factor R (r i) (d i) (Y i) (r j) (d j) (Y j)
  have e:h j = f j * (1-(r j)^2/R^2):=by
    unfold h f
    rw [factor_product p (a j) (a j),ite_eq_left rfl,mul_one,sq (r j)]
  have t:∏ i ∈ Finset.univ.erase j,h i =
      ∏ i ∈ Finset.univ.erase j,f i * ((r i)^2 * g i):=by
    refine Finset.prod_congr rfl fun i hi => ?_
    have ne:r i ≠ r j:=fun q => (Finset.mem_erase.mp hi).1 (b q)
    unfold h f g
    rw [factor_product p (a i) (a j),ite_eq_right ne];ring
  change (∏ i,r i ^ 2) * (∏ i,f i) * (1-r j^2/R^2) *
    (∏ i ∈ Finset.univ.erase j,g i) = (r j)^2 * ∏ i,h i
  rw [← Finset.mul_prod_erase _ h (Finset.mem_univ j),
    ← Finset.mul_prod_erase _ f (Finset.mem_univ j),
    ← Finset.mul_prod_erase _ (fun i => r i ^ 2) (Finset.mem_univ j),e,t,
    Finset.prod_mul_distrib,Finset.prod_mul_distrib]
  ring
end Cardinal
end High
end Tang
end
section
namespace Tang
open Tang.Schur Tang.Path
namespace High
variable {n m:ℕ} {p:ℂ[X]} {F g:ℂ → ℂ} {u v q r d l h Y:ℝ}
open Tang.DiskPair
namespace Cardinal
variable {U r d Y t e y R:ℝ}
open Tang.FP
structure Spot where
  r:ℕ
  d:ℕ
  y:ℕ
  P:ℕ
namespace Spot
def gap (i j:Spot) :=
  (i.r+j.r)^2-2*(j.r*i.d+i.r*j.d+j.y*i.y)
def dist (i j:Spot) :=
  if j.r == i.r then 1 else i.r-j.r+(j.r-i.r)
def piece (T:ℕ) (i j:Spot):ℕ × ℕ :=
  ((if j.r == i.r then M else i.r^2)*(T-(i.r*j.r)^2),(dist i j)^2*gap i j)
noncomputable def side (i j:Spot) :=
  shield (FP.R i.r) (FP.R i.d) (FP.R i.y) (FP.R j.r) (FP.R j.d) (FP.R j.y)
noncomputable def beta (i j:Spot) :=
  ratio (FP.R i.r) (FP.R i.d) (FP.R i.y) (FP.R j.r) (FP.R j.d) (FP.R j.y)
noncomputable def rate (T:ℕ) (i j:Spot) :=
  factor (FP.R T) (FP.R i.r) (FP.R i.d) (FP.R i.y) (FP.R j.r) (FP.R j.d) (FP.R j.y)
noncomputable def price (j:Spot):=(j.P:ℝ)/(M:ℝ)^3
lemma gap_eq {i j:Spot} (k:0 < gap i j) :
    side i j = (gap i j:ℝ)/(M:ℝ)^2:=by
  rw [side,shield,gap]
  unfold gap at k
  rw [Nat.cast_sub (show 2*(j.r*i.d+i.r*j.d+j.y*i.y) ≤ (i.r+j.r)^2 by omega)]
  push_cast
  simp only [FP.R]
  field_simp
  ring
lemma distance_pos (i j:Spot):0 < dist i j:=by
  rw [dist]
  split
  · norm_num
  next h =>
    simp at h
    omega
lemma distance_ne {i j:Spot} (h:j.r ≠ i.r) :
    |FP.R j.r-FP.R i.r| = (dist i j:ℝ)/M:=by
  rw [dist,ite_eq_right (by simpa using h),FP.R,FP.R,← sub_div,abs_div,abs_of_pos MR_pos]
  rcases le_total j.r i.r with a|a
  · rw [abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast a)),Nat.sub_eq_zero_of_le a,
      add_zero,Nat.cast_sub a,neg_sub]
  rw [abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast a)),Nat.sub_eq_zero_of_le a,
    zero_add,Nat.cast_sub a]
end Spot
end Cardinal
end High
end Tang
end
section
namespace Tang
open Tang.Schur Tang.Path
namespace High
variable {n m:ℕ} {p:ℂ[X]} {F g:ℂ → ℂ} {u v q r d l h Y:ℝ}
open Tang.DiskPair
namespace Cardinal
variable {U r d Y t e y R:ℝ}
open Tang.FP
namespace Spot
variable {i j:Spot} {T:ℕ}
lemma piece_gap (h:0 < (piece (T^4) i j).2):0 < gap i j :=
  Nat.pos_of_mul_pos_left h
lemma radial_eq (h:0 < T) (a:i.r < T) (b:j.r < T) :
    ((FP.R T)^4-(FP.R i.r*FP.R j.r)^2)/(FP.R T)^4 =
     ((T^4-(i.r*j.r)^2:ℕ):ℝ)/(T:ℝ)^4:=by
  have ha:(i.r*j.r)^2 ≤ T^4:=by
    rw [show T^4=(T*T)^2 by ring]
    gcongr
  rw [Nat.cast_sub ha]
  push_cast
  simp only [FP.R]
  have:=MR_pos
  field_simp
lemma rate_sq (h:0 < T) (a:i.r < T) (b:j.r < T) (q:0 < (piece (T^4) i j).2) :
    (rate T i j)^2 = ((piece (T^4) i j).1:ℝ)^2/((T:ℝ)^4)^2/((piece (T^4) i j).2:ℝ):=by
  have m:=MR_pos
  have d:0 < (dist i j:ℝ):=by exact_mod_cast distance_pos i j
  have k:=piece_gap q
  rw [rate,factor,radial_eq h a b,
    show shield (FP.R i.r) (FP.R i.d) (FP.R i.y) (FP.R j.r) (FP.R j.d) (FP.R j.y) =
      side i j from rfl,gap_eq k,mul_pow,div_pow,Real.sq_sqrt (by positivity),piece]
  simp only [Nat.cast_mul,Nat.cast_pow]
  by_cases e:j.r = i.r
  · rw [ite_eq_left (by rw [e]),ite_eq_left (by simpa using e),dist,ite_eq_left (by simpa using e)]
    push_cast
    field_simp
  rw [ite_eq_right (show FP.R i.r ≠ FP.R j.r from fun v => e (le_antisymm
      (R_le.mp v.ge) (R_le.mp v.le))),ite_eq_right (by simpa using e),distance_ne e]
  rw [FP.R,Nat.cast_pow]
  field_simp
end Spot
end Cardinal
end High
end Tang
end
section
namespace Tang
open Tang.Schur Tang.Path
namespace High
variable {n m:ℕ} {p:ℂ[X]} {F g:ℂ → ℂ} {u v q r d l h Y:ℝ}
open Tang.DiskPair
namespace Cardinal
variable {U r d Y t e y R:ℝ}
open Tang.FP
namespace Spot
variable {i j:Spot} {T:ℕ}
def loop (U:ℕ) (j:Spot):List Spot → ℕ × ℕ
  | [] => (1,1)
  | i::l => let c:=piece U i j; let d:=loop U j l; (c.1*d.1,c.2*d.2)
def accepted (T:ℕ) (l:List Spot) (j:Spot) :=
  let c:=loop (T^4) j l
  decide (0 < c.2) && decide ((2*M^3*c.1)^2 ≤ c.2*((T^4)^l.length*j.P)^2)
lemma each_piece {l:List Spot} (q:0 < (loop (T^4) j l).2) (e:i ∈ l) :
    0 < (piece (T^4) i j).2:=by
  induction l with
  | nil => simp at e
  | cons b l ih =>
    rw [loop] at q
    rcases List.mem_cons.mp e with rfl|e
    · exact Nat.pos_of_mul_pos_right q
    exact ih (Nat.pos_of_mul_pos_left q) e
lemma loop_sq {l:List Spot} (h:0 < T) (a:∀ i ∈ l,i.r < T)
    (b:j.r < T) (q:0 < (loop (T^4) j l).2) :
    (∏ i:Fin l.length,rate T (l.get i) j)^2 =
    ((loop (T^4) j l).1:ℝ)^2/(((T:ℝ)^4)^l.length)^2/((loop (T^4) j l).2:ℝ):=by
  induction l with
  | nil => simp [loop]
  | cons i l ih =>
    have f:=each_piece q (List.mem_cons_self)
    have e:=ih (fun k hk => a k (List.mem_cons_of_mem i hk))
      (Nat.pos_of_mul_pos_left (show 0 < (piece (T^4) i j).2*(loop (T^4) j l).2 from q))
    simp only [List.length_cons,Fin.prod_univ_succ,List.get_cons_zero,
      show ∀ k:Fin l.length,(i::l).get k.succ = l.get k from fun _ => rfl]
    rw [mul_pow,rate_sq h (a i List.mem_cons_self) b f,e,loop]
    simp only [Nat.cast_mul,pow_succ _ l.length,div_eq_mul_inv,mul_inv_rev]
    ring
theorem row_price {l:List Spot} (h:0 < T) (a:∀ i ∈ l,i.r < T)
    (b:j.r < T) (q:accepted T l j = true) :
    2 * ∏ i:Fin l.length,rate T (l.get i) j ≤ j.price:=by
  simp only [accepted,Bool.and_eq_true,decide_eq_true_eq] at q
  obtain ⟨e,k⟩:=q
  apply le_of_sq_le_sq _ (show 0 ≤ j.price by unfold price;positivity)
  rw [mul_pow,loop_sq h a b e,price]
  have g:0 < ((loop (T^4) j l).2:ℝ):=by exact_mod_cast e
  have y:(2*(M:ℝ)^3*((loop (T^4) j l).1:ℝ))^2 ≤
      ((loop (T^4) j l).2:ℝ)*(((T:ℝ)^4)^l.length*j.P)^2:=by exact_mod_cast k
  have:=MR_pos
  field_simp
  linarith
end Spot
end Cardinal
end High
end Tang
end
section
namespace Tang
open Tang.Schur Tang.Path
namespace High
variable {n m:ℕ} {p:ℂ[X]} {F g:ℂ → ℂ} {u v q r d l h Y:ℝ}
open Tang.DiskPair
namespace Cardinal
variable {U r d Y t e y R:ℝ}
open Tang.FP
namespace Spot
variable {i j:Spot} {T:ℕ}
variable {l:List Spot}
noncomputable def mesh (T:ℕ) (l:List Spot):Mesh l.length where
  R:=FP.R T
  r i:=FP.R (l.get i).r
  d i:=FP.R (l.get i).d
  Y i:=FP.R (l.get i).y
  b j i:=beta (l.get i) (l.get j)
structure Admissible (T:ℕ) (l:List Spot) (q:ℝ):Prop where
  positive:0 < T
  qp:0 ≤ q
  inj:Function.Injective fun i => (l.get i).r
  rad:∀ i ∈ l,i.r < T
  bound:∀ i ∈ l,Band q (FP.R i.r) (FP.R i.d) (FP.R i.y)
  high:∀ i ∈ l,3 ≤ FP.R i.r-FP.R i.d
  ang:∀ i ∈ l,2*FP.R i.r *FP.R i.d ≤ (FP.R i.y)^2
  price:∀ i ∈ l,accepted T l i = true
namespace Admissible
variable (A:Admissible T l q)
include A
lemma edge {i:Spot} (e:i ∈ l):Edge (FP.R i.r) (FP.R i.d) (FP.R i.y) :=
  ⟨(A.bound i e).positive,R_nonneg _,R_nonneg _,A.ang i e⟩
lemma side_pos (a:i ∈ l) (b:j ∈ l):0 < side i j:=by
  have k:=A.price j b
  simp only [accepted,Bool.and_eq_true,decide_eq_true_eq] at k
  have w:=piece_gap (each_piece k.1 a)
  rw [gap_eq w]
  have:=MR_pos
  positivity
lemma prepared:Mesh.Ready (mesh T l) q:=by
  refine ⟨R_pos.mpr A.positive,A.qp,fun i => A.bound _ (List.get_mem l i),
    fun i => A.high _ (List.get_mem l i),fun i => R_lt.mpr (A.rad _ (List.get_mem l i)),?_,?_,?_⟩
  · intro i j e
    exact A.inj (le_antisymm (R_le.mp e.le) (R_le.mp e.ge))
  · exact fun j i => ratio_pos (A.edge (List.get_mem l i)) (A.edge (List.get_mem l j))
      (A.side_pos (List.get_mem l i) (List.get_mem l j))
  exact fun j i => ratio_loss (A.edge (List.get_mem l i)) (A.edge (List.get_mem l j))
lemma weight_bound (j:Fin l.length) :
    2*weight (mesh T l).R (mesh T l).r ((mesh T l).b j) j/((mesh T l).r j)^2 ≤
      (l.get j).price:=by
  have r (i:Fin l.length):=(A.prepared.bound i).positive
  have p:=(sq_pos_of_pos (r j)).ne'
  change 2*weight (mesh T l).R (mesh T l).r
    (fun i => ratio ((mesh T l).r i) ((mesh T l).d i) ((mesh T l).Y i)
      ((mesh T l).r j) ((mesh T l).d j) ((mesh T l).Y j)) j/((mesh T l).r j)^2 ≤ _
  rw [total_eq A.prepared.rad r A.prepared.inj,mul_div_assoc,mul_div_cancel_left₀ _ p]
  exact row_price A.positive A.rad (A.rad _ (List.get_mem l j)) (A.price _ (List.get_mem l j))
end Admissible
end Spot
end Cardinal
end High
end Tang
end
section
namespace Tang
open Tang.Schur Tang.Path
namespace High
variable {n m:ℕ} {p:ℂ[X]} {F g:ℂ → ℂ} {u v q r d l h Y:ℝ}
open Tang.FP
namespace Quant
variable {a b c d₀ x₀ y z w e k L P:ℕ}
def upper100 (x:ℕ):=eu (x/100+1)
def light100 (x:ℕ):=decide (x/100+1 ≤ M*2^15)
lemma eu100 {x:ℕ} (a:light100 x = true) :
    Real.exp (R x/100) ≤ R (upper100 x):=by
  have h:=R_ceil x (by decide:0 < 100)
  norm_num at h
  exact (Real.exp_le_exp.mpr h).trans (R_eu (of_decide_eq_true a))
def arc (q x:ℕ) :=
  let w:=upper100 x
  200 * mu q (w-M) + mu (mu q q) w
lemma arc_up {Q x:ℕ} (l:light100 x = true) :
    arcCost (R Q) (R x) ≤ R (arc Q x):=by
  have a:=eu100 l
  have p:=R_nonneg Q
  have n:=(sub_le_sub_right a (R M)).trans (R_sub_le _ _)
  rw [R_M] at n
  rw [arcCost,arc,R_add,R_mul]
  norm_num
  rw [mul_assoc 200,sq]
  exact add_le_add
    (mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left n p).trans (R_mu _ _)) (by norm_num))
    ((mul_le_mul (R_mu _ _) a (Real.exp_pos _).le (R_nonneg _)).trans (R_mu _ _))
end Quant
end High
end Tang
end
section
namespace Tang
open Tang.Schur Tang.Path
namespace High
variable {n m:ℕ} {p:ℂ[X]} {F g:ℂ → ℂ} {u v q r d l h Y:ℝ}
open Tang.FP
namespace Quant
variable {a b c d₀ x₀ y z w e k L P:ℕ}
def checkHeight (A B:ℕ):Bool:=decide (A*(40000*M^2+B) ≤ 40000*B*M)
lemma height {u v:ℝ} (a:u ≤ R x₀) (e:v = (y:ℝ)/(M:ℝ)^2)
    (c:checkHeight x₀ y = true):u*(1+v/40000) ≤ v:=by
  have m:=MR_pos
  have b:(x₀:ℝ)*(40000*(M:ℝ)^2+y) ≤ 40000*y*(M:ℝ):=by
    exact_mod_cast (of_decide_eq_true c:x₀*(40000*M^2+y) ≤ 40000*y*M)
  rw [e]
  refine (mul_le_mul_of_nonneg_right a (by positivity)).trans ?_
  rw [R]
  field_simp
  linarith
lemma gap_sub (k:x₀ ≤ y) :
    R y ^2-R x₀ ^2 = ((y^2-x₀^2:ℕ):ℝ)/(M:ℝ)^2:=by
  rw [R,R,Nat.cast_sub (Nat.pow_le_pow_left k 2)]
  push_cast
  ring
lemma vertical_check {Q x y:ℕ} (l:light100 x = true)
    (c:checkHeight (arc Q x) (y^2) = true) :
    vertical (R Q) (R x) (R y) :=
  height (arc_up l) (by rw [R,div_pow,Nat.cast_pow]) c
open Tang.High.Cardinal
def visit (Q:ℕ) (i:Spot) :=
  let x:=i.r-i.d
  decide (i.d ≤ i.r) && decide (3*M ≤ x) && decide (Q < x) &&
  decide (2*i.r*i.d ≤ i.y^2) && light100 x &&
  checkHeight (arc Q x) (i.r^2-x^2)
lemma visited {Q:ℕ} {i:Spot} (v:visit Q i = true) :
    Band (R Q) (R i.r) (R i.d) (R i.y) ∧
    3 ≤ R i.r-R i.d ∧ 2*R i.r*R i.d ≤ R i.y^2:=by
  simp only [visit,Bool.and_eq_true,decide_eq_true_eq] at v
  obtain ⟨⟨⟨⟨⟨a,b⟩,c⟩,d⟩,e⟩,f⟩:=v
  have h:=R_lt.mpr c
  have t:=R_le.mpr b
  rw [R_mul_M] at t
  have g:2*R i.r*R i.d ≤ R i.y^2:=by
    rw [R,R,R]
    have:=MR_pos
    field_simp
    exact_mod_cast d
  rw [R_sub a] at h t
  norm_num at t
  refine ⟨⟨R_nonneg _,h,R_nonneg _,R_nonneg _,?_,?_⟩,t,g⟩
  · linarith [sq_nonneg (R i.d)]
  rw [← R_sub a]
  exact height (arc_up e) (gap_sub (Nat.sub_le i.r i.d)) f
end Quant
end High
end Tang
end
section
namespace Tang
open Tang.Schur Tang.Path
namespace High
variable {n m:ℕ} {p:ℂ[X]} {F g:ℂ → ℂ} {u v q r d l h Y:ℝ}
open Tang.FP
namespace Quant
variable {a b c d₀ x₀ y z w e k L P:ℕ}
open Tang.High.Cardinal
def rising:ℕ → List Spot → Bool
  | _,[] => true
  | u,x::xs => decide (u < x.r) && rising x.r xs
lemma rising_order {l:List Spot} (h:rising x₀ l = true) :
    (∀ i ∈ l,x₀ < i.r) ∧ l.Pairwise (fun a b => a.r < b.r):=by
  induction l generalizing x₀ with
  | nil => simp
  | cons i l ih =>
    rw [rising,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨r,q⟩:=ih h.2
    exact ⟨fun y hy => (List.mem_cons.mp hy).elim (fun e => e.symm ▸ h.1)
      (fun t => h.1.trans (r _ t)),List.pairwise_cons.mpr ⟨r,q⟩⟩
lemma rising_unique {l:List Spot} (h:rising x₀ l = true) :
    Function.Injective fun i => (l.get i).r:=by
  have c:StrictMono (fun i => (l.get i).r) :=
    fun i j hij => List.pairwise_iff_get.mp (rising_order h).2 i j hij
  exact c.injective
def meshCheck (T Q:ℕ) (l:List Spot) :=
  decide (0 < T) && rising 0 l &&
  l.all (fun i => decide (i.r < T) && visit Q i && Spot.accepted T l i)
lemma meshChecked {T Q:ℕ} {l:List Spot} (a:meshCheck T Q l = true) :
    Spot.Admissible T l (R Q):=by
  simp only [meshCheck,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at a
  obtain ⟨⟨p,h⟩,q⟩:=a
  exact ⟨p,R_nonneg _,rising_unique h,fun i hi => (q i hi).1.1,
    fun i hi => (visited (q i hi).1.2).1,fun i hi => (visited (q i hi).1.2).2.1,
    fun i hi => (visited (q i hi).1.2).2.2,fun i hi => (q i hi).2⟩
end Quant
end High
end Tang
end
section
namespace Tang
open Tang.Schur Tang.Path
namespace High
variable {n m:ℕ} {p:ℂ[X]} {F g:ℂ → ℂ} {u v q r d l h Y:ℝ}
open Tang.FP
namespace Quant
def lower100 (x:ℕ):=ed (x/100)
def bottom (x:ℕ):=100*(M-qu M (lower100 x))
def ceiling (x:ℕ):=100*(M-qd M (upper100 x))
def downRate (x:ℕ):=qd x (upper100 x-M)
def upRate (x:ℕ):=qu x (lower100 x-M)
def clockTest (x:ℕ) :=
  light100 x && decide (M < lower100 x) && decide (0 < bottom x)
lemma ed100 {x:ℕ} (a:light100 x = true) :
    R (lower100 x) ≤ Real.exp (R x/100):=by
  have h:=R_floor x (by decide:0 < 100)
  norm_num at h
  exact (R_ed ((Nat.le_succ _).trans (of_decide_eq_true a))).trans (Real.exp_le_exp.mpr h)
lemma price_exp {x:ℕ}:priceRate (R x) 0.01 = R x/(Real.exp (R x/100)-1):=by
  rw [priceRate,show R x*0.01=R x/100 by ring]
namespace Clock
variable {x:ℕ} (c:clockTest x = true)
include c
lemma bits:light100 x = true ∧ M < lower100 x ∧ 0 < bottom x:=by
  simpa [clockTest,and_assoc] using c
lemma order:M < upper100 x :=
  R_lt.mp ((R_lt.mpr (bits c).2.1).trans_le ((ed100 (bits c).1).trans (eu100 (bits c).1)))
lemma lower:R (bottom x) ≤ Mean.dur 100 (R x):=by
  have l:=(bits c).1
  have p:=M_pos.trans (bits c).2.1
  have h:=R_pos.mpr p
  have r:=(one_div_le_one_div_of_le h (ed100 l)).trans
    (by simpa using (R_qu M p):1/R (lower100 x) ≤ R (qu M (lower100 x)))
  have b:qu M (lower100 x) ≤ M:=by
    have v:=(bits c).2.2
    unfold bottom at v; omega
  rw [bottom,R_mul,R_sub b,R_M,dur₀,neg_div,Real.exp_neg,← one_div]
  norm_num at r ⊢
  linarith
lemma upper:Mean.dur 100 (R x) ≤ R (ceiling x):=by
  have p:=M_pos.trans (order c)
  have r:=(show R (qd M (upper100 x)) ≤ 1/R (upper100 x) by simpa using R_qd M p).trans
    (one_div_le_one_div_of_le (Real.exp_pos _) (eu100 (bits c).1))
  have v:=R_sub_le M (qd M (upper100 x))
  rw [R_M] at v
  rw [ceiling,R_mul,dur₀,neg_div,Real.exp_neg,← one_div]
  norm_num at r ⊢
  linarith
end Clock
end Quant
end High
end Tang
end
section
namespace Tang
open Tang.Schur Tang.Path
namespace High
variable {n m:ℕ} {p:ℂ[X]} {F g:ℂ → ℂ} {u v q r d l h Y:ℝ}
open Tang.FP
namespace Quant
namespace Clock
variable {x:ℕ} (c:clockTest x = true)
include c
lemma pos:0 < R x:=by
  have t:=(R_lt.mpr (bits c).2.1).trans_le (ed100 (bits c).1)
  rw [R_M,Real.one_lt_exp_iff] at t
  linarith
lemma ratio_hi:priceRate (R x) 0.01 ≤ R (upRate x):=by
  have a:=(bits c).2.1
  have e:=R_sub a.le
  rw [R_M] at e
  have b:0 < lower100 x-M:=Nat.sub_pos_of_lt a
  have m:=R_pos.mpr b
  rw [price_exp]
  exact (div_le_div_of_nonneg_left (R_nonneg _) m
    (e.trans_le (sub_le_sub_right (ed100 (bits c).1) 1))).trans (R_qu _ b)
lemma ratio_lo:R (downRate x) ≤ priceRate (R x) 0.01:=by
  have a:=order c
  have e:=R_sub a.le
  rw [R_M] at e
  have b:0 < upper100 x-M:=Nat.sub_pos_of_lt a
  have p:=pos c
  have d:0 < Real.exp (R x/100)-1:=sub_pos.mpr
    (Real.one_lt_exp_iff.mpr (div_pos p (by norm_num)))
  rw [price_exp]
  exact (R_qd _ b).trans (div_le_div_of_nonneg_left (R_nonneg _) d
    ((sub_le_sub_right (eu100 (bits c).1) 1).trans_eq e.symm))
lemma top_pos:0 < ceiling x:=R_pos.mp
  ((Mean.durPos (by decide:8 ≤ 100) (pos c)).trans_le (upper c))
end Clock
def price₁ (x v:ℕ):=qd (bottom x) (ceiling v)
def price₀ (x v:ℕ):=md (price₁ x v) (M+downRate v/100-(upRate x/100+1))
variable {x w:ℕ} (a:clockTest x = true) (b:clockTest w = true)
include a b
lemma lower_end:R (price₁ x w) ≤ stepRatio (R x) (R w):=by
  refine (R_qd _ (Clock.top_pos b)).trans ?_
  exact div_le_div₀ (Mean.durPos (by decide:8 ≤ 100) (Clock.pos a)).le
    (Clock.lower a) (Mean.durPos (by decide:8 ≤ 100) (Clock.pos b)) (Clock.upper b)
lemma lower_zero (s:upRate x/100+1 ≤ M+downRate w/100) :
    R (price₀ x w) ≤ tallRatio (R x) (R w):=by
  rw [price₀,tallRatio]
  refine (R_md _ _).trans (mul_le_mul (lower_end a b) ?_ (R_nonneg _)
    ((R_nonneg _).trans (lower_end a b)))
  rw [R_sub s,R_add,R_M]
  have d:=R_floor (downRate w) (by norm_num:0 < 100)
  have k:=R_ceil (upRate x) (by norm_num:0 < 100)
  norm_num at d k
  linarith [Clock.ratio_lo b,Clock.ratio_hi a]
end Quant
end High
end Tang
end
section
namespace Tang
open Tang.Schur Tang.Path
namespace High
variable {n m:ℕ} {p:ℂ[X]} {F g:ℂ → ℂ} {u v q r d l h Y:ℝ}
open Tang.FP
namespace Quant
def unit (x:ℕ):=x*10^22
lemma unit_eq (x:ℕ):R (unit x) = x/100000000:=by
  rw [unit,R,M]
  push_cast
  ring
lemma floor_up {x:ℝ} {a b:ℕ} (p:0 < b) (h:x ≤ R a) :
    x / b ≤ R (a/b+1) :=
  (div_le_div_of_nonneg_right h (Nat.cast_nonneg _)).trans (R_ceil _ p)
lemma scaled2 (a:ℕ):R (2*a) = 2*R a:=by rw [R_mul,Nat.cast_ofNat]
lemma scaled100 (a:ℕ):R (100*a) = 100*R a:=by rw [R_mul,Nat.cast_ofNat]
lemma sub_up {x y:ℝ} {a b:ℕ} (h:x ≤ R a) (s:R b ≤ y) :
    x-y ≤ R (a-b):=(sub_le_sub h s).trans (R_sub_le _ _)
lemma add_up {x y:ℝ} {a b:ℕ} (h:x ≤ R a) (s:y ≤ R b) :
    x+y ≤ R (a+b):=(add_le_add h s).trans_eq (R_add _ _).symm
lemma factor_up {x:ℝ} {a:ℕ} (b:ℕ) (h:x ≤ R a) :
    R b*x ≤ R (mu b a) :=
  (mul_le_mul_of_nonneg_left h (R_nonneg _)).trans (R_mu _ _)
lemma pos_down {x:ℝ} {a:ℕ} (b:ℕ) (h:R a ≤ x) :
    R (md b a) ≤ R b*x:=(R_md _ _).trans (mul_le_mul_of_nonneg_left h (R_nonneg _))
end Quant
end High
end Tang
end
section
namespace Tang
open Tang.Schur Tang.Path
namespace High
variable {n m:ℕ} {p:ℂ[X]} {F g:ℂ → ℂ} {u v q r d l h Y:ℝ}
open Tang.FP
namespace Quant
def HD (h:ℕ):=mu h (unit 20266000)
def loss (x:ℕ):=qu (unit 70300000) (bottom x)
def plain (x:ℕ):=mu x (unit 100004150)/3+1+2*loss x-unit 63056000
def inter (x l:ℕ) :=
  plain x + mu l (mu l (unit 14900000)+2*loss x) - md l (unit 87200000)
lemma hd_upper (x:ℕ):R x * 0.20266 ≤ R (HD x):=by
  apply factor_up
  norm_num [unit_eq]
variable {x:ℕ} (k:clockTest x = true)
include k
lemma loss_up:ell (R x) ≤ R (loss x) :=
  (div_le_div₀ (R_nonneg _) (by norm_num [unit_eq]) (R_pos.mpr (Clock.bits k).2.2)
    (Clock.lower k)).trans (R_qu _ (Clock.bits k).2.2)
lemma plain_up:neutral (R x) ≤ R (plain x):=by
  have p:=floor_up (by decide:0 < 3) (R_mu x (unit 100004150))
  have v:=R_sub_le (mu x (unit 100004150)/3+1+2*loss x) (unit 63056000)
  rw [R_add,scaled2] at v
  rw [neutral,amax,plain]
  norm_num only [unit_eq,Nat.cast_ofNat] at p v
  linarith [loss_up k]
lemma inter_up (l:ℕ):intercept (R x) (R l) ≤ R (inter x l):=by
  have d:0.149*R l+2*ell (R x) ≤ R (mu l (unit 14900000)+2*loss x):=by
    rw [R_add,scaled2]
    have w:=R_mu l (unit 14900000)
    norm_num only [unit_eq,Nat.cast_ofNat] at w
    linarith [loss_up k]
  have e:=sub_up (add_up (plain_up k) (factor_up l d)) (R_md l (unit 87200000))
  rw [intercept]
  norm_num only [unit_eq,Nat.cast_ofNat] at e
  exact le_trans (le_of_eq (by ring)) e
end Quant
end High
end Tang
end
section
namespace Tang
open Tang.Schur Tang.Path
namespace High
variable {n m:ℕ} {p:ℂ[X]} {F g:ℂ → ℂ} {u v q r d l h Y:ℝ}
open Tang.FP
namespace Quant
def law (x:ℕ):=unit 19871040000+qd (unit 40600000) (ceiling x)
def turn (x l b:ℕ):=100*b+2*upRate x+mu l (unit 87200000)
def leaned (x l b:ℕ):=inter x l + mu b (turn x l b) - md b (law x)
variable {x:ℕ} (k:clockTest x = true)
include k
lemma law_down:R (law x) ≤ 198.7104+0.406/Mean.dur 100 (R x):=by
  rw [law,R_add]
  apply add_le_add
  · norm_num [unit_eq]
  refine (R_qd _ (Clock.top_pos k)).trans
    (div_le_div₀ (by norm_num) (by norm_num [unit_eq]) ?_ (Clock.upper k))
  exact Mean.durPos (by norm_num) (Clock.pos k)
lemma turn_up (l b:ℕ) :
    100*R b+2*priceRate (R x) 0.01+0.872*R l ≤ R (turn x l b):=by
  rw [turn,R_add,R_add,scaled100,scaled2]
  have a:=R_mu l (unit 87200000)
  norm_num only [unit_eq,Nat.cast_ofNat] at a
  linarith [Clock.ratio_hi k]
lemma leaned_up (l b:ℕ) :
    intercept (R x) (R l)-gradient (R x) (R l) (R b) ≤ R (leaned x l b):=by
  have z:=sub_up (add_up (inter_up k l) (factor_up b (turn_up k l b))) (pos_down b (law_down k))
  exact le_trans (le_of_eq (by unfold gradient Lmin ell; ring)) z
end Quant
end High
end Tang
end
section
namespace Tang
open Tang.Schur Tang.Path
namespace High
variable {n m:ℕ} {p:ℂ[X]} {F g:ℂ → ℂ} {u v q r d l h Y:ℝ}
open Tang.FP
namespace Quant
lemma mul_up {x y:ℝ} {a b:ℕ} (p:0 ≤ x) (i:x ≤ R a) (j:y ≤ R b) :
    x*y ≤ R (mu a b) :=
  ((mul_le_mul_of_nonneg_left j p).trans
    (mul_le_mul_of_nonneg_right i (R_nonneg _))).trans (R_mu _ _)
lemma div_up {x y:ℝ} {a b:ℕ} (i:x ≤ R a) (p:0 < b) (j:R b ≤ y) :
    x/y ≤ R (qu a b):=(div_le_div₀ (R_nonneg a) i (R_pos.mpr p) j).trans (R_qu _ p)
lemma root_up {x:ℝ} {a:ℕ} (h:x ≤ R a):√x ≤ R (su2 a) :=
  (Real.sqrt_le_sqrt h).trans (R_su2 a)
def cap (h:ℕ):=mu h (unit 3040000)
def low (h x a:ℕ):=su2 (mu (HD h) (plain x)) + su2 (cap h) - a
def cost (h x:ℕ):=qu (mu (HD h) (qu (mu x x) (unit 986960000)+unit 84000000)) (bottom x)
lemma cap_up (h:ℕ):0.0304*R h ≤ R (cap h):=by
  rw [mul_comm]
  exact factor_up h (by norm_num [unit_eq]:(0.0304:ℝ) ≤ R (unit 3040000))
variable {x:ℕ} (k:clockTest x = true)
include k
lemma low_bound (h a:ℕ):rough (R h) (R x) (R a) ≤ R (low h x a) :=
  sub_up (add_up (root_up (mul_up (mul_nonneg (R_nonneg _) (by norm_num))
    (hd_upper h) (plain_up k))) (root_up (cap_up h))) le_rfl
lemma cost_bound (h:ℕ):oscillation (R h) (R x) ≤ R (cost h x):=by
  refine div_up (mul_up (mul_nonneg (R_nonneg _) (by norm_num)) (hd_upper _) ?_)
    (Clock.bits k).2.2 (Clock.lower k)
  rw [sq]
  refine add_up (div_up (R_mu _ _) ?_ ?_) ?_
  · norm_num [unit]
  · norm_num [unit_eq]
  norm_num [unit_eq]
end Quant
end High
end Tang
end
section
namespace Tang
open Tang.Schur Tang.Path
namespace High
variable {n m:ℕ} {p:ℂ[X]} {F g:ℂ → ℂ} {u v q r d l h Y:ℝ}
open Tang.FP
namespace Quant
def rootPart (h r K:ℕ):=qu (mu r r+mu (HD h) K) (2*r)
def major (h m Z a l b r K:ℕ) :=
  m+mu l m+mu b Z+rootPart h r K-(md l a+md b m)
lemma major_up {h m Z a l b r K:ℕ} {k:ℝ} (hr:0 < r) (e:k ≤ R K) :
    R m-R l*(R a-R m)+R b*(R Z-R m) + ((R r)^2+R h*0.20266*k)/(2*R r) ≤
      R (major h m Z a l b r K):=by
  have b₀:0 < 2*r:=by omega
  have b₁:=scaled2 r
  have c:((R r)^2+R h*0.20266*k)/(2*R r) ≤ R (rootPart h r K):=by
    rw [sq]
    exact div_up (add_up (R_mu _ _) (mul_up (mul_nonneg (R_nonneg _) (by norm_num))
      (hd_upper h) e)) b₀ b₁.le
  have u:=add_up (add_up (add_up (le_refl (R m)) (R_mu l m)) (R_mu b Z)) c
  have j:=(R_add (md l a) (md b m)).trans_le (add_le_add (R_md l a) (R_md b m))
  exact le_trans (le_of_eq (by ring)) (sub_up u j)
lemma tall_up {v M Z d a l b r z:ℝ} {x y:ℕ}
    (p:rough h v a ≤ R x) (e:fitted h v M Z d l b r z ≤ R y) :
    tall h v M Z d a l b r z ≤ R (max x y):=by
  have j:=R_le.mpr (le_max_left x y)
  have t:=R_le.mpr (le_max_right x y)
  exact max_le (max_le (R_nonneg _) (p.trans j)) (e.trans t)
variable {x r:ℕ} (k:clockTest x = true) (hr:0 < r)
include k hr
lemma endpoint₀ (h m Z a l b:ℕ) :
    tall (R h) (R x) (R m) (R Z) (R a-R m) (R a) (R l) (R b) (R r) 0 ≤
      R (max (low h x a) (major h m Z a l 0 r (inter x l))):=by
  refine tall_up (low_bound k h a) ?_
  simpa only [fitted,R_zero,zero_mul,sub_zero] using
    major_up (h:=h) (m:=m) (Z:=Z) (a:=a) (l:=l) (b:=0) hr (inter_up k l)
lemma endpoint₁ (h m Z a l b:ℕ) :
    tall (R h) (R x) (R m) (R Z) (R a-R m) (R a) (R l) (R b) (R r) 1 ≤
      R (max (low h x a) (major h m Z a l b r (leaned x l b))):=by
  refine tall_up (low_bound k h a) ?_
  simpa only [fitted,one_mul] using
    major_up (h:=h) (m:=m) (Z:=Z) (a:=a) (l:=l) (b:=b) hr (leaned_up k l b)
end Quant
end High
end Tang
end
section
namespace Tang
open Tang.Schur Tang.Path
namespace High
variable {n m:ℕ} {p:ℂ[X]} {F g:ℂ → ℂ} {u v q r d l h Y:ℝ}
open Tang.FP
namespace Quant
structure Tick where
  v:ℕ
  l:ℕ
  b:ℕ
  r:ℕ
def checkSum (a b c:ℕ):=decide (mu a a+b < c)
lemma checked {a b c:ℕ} {u v w:ℝ} (t:checkSum a b c = true)
    (p:0 ≤ u) (i:u ≤ R a) (j:v ≤ R b) (k:R c ≤ w):u^2+v < w:=by
  rw [sq]
  exact ((add_up (mul_up p i i) j).trans_lt (R_lt.mpr (of_decide_eq_true t))).trans_le k
def test (h m Z a X:ℕ) (t:Tick) :=
  let n:=low h t.v a
  let g:=cost h t.v
  let c:=major h m Z a t.l 0 t.r (inter t.v t.l)
  let d:=major h m Z a t.l t.b t.r (leaned t.v t.l t.b)
  clockTest X && clockTest t.v && decide (t.v ≤ X) && decide (t.b ≤ M) &&
  decide (0 < t.r) && decide (upRate X/100+1 ≤ M+downRate t.v/100) &&
  checkSum (max n c) g (price₀ X t.v) && checkSum (max n d) g (price₁ X t.v)
variable {H m₀ Z A X:ℕ} {t:Tick}
lemma test_sound (k:test H m₀ Z A X t = true) :
    DelayTest (R H) (R m₀) (R Z) (R A-R m₀) (R A) (R X) (R t.v) (R t.l) (R t.b) (R t.r):=by
  simp only [test,Bool.and_eq_true,decide_eq_true_eq] at k
  obtain ⟨⟨⟨⟨⟨⟨⟨pX,pv⟩,vx⟩,bp⟩,rp⟩,s⟩,a⟩,b⟩:=k
  exact ⟨Clock.pos pv,R_le.mpr vx,R_nonneg _,⟨R_nonneg _,(R_le.mpr bp).trans_eq R_M⟩,
    R_pos.mpr rp,
    checked a tall_nonneg (endpoint₀ pv rp H m₀ Z A t.l t.b) (cost_bound pv H) (lower_zero pX pv s),
    checked b tall_nonneg (endpoint₁ pv rp H m₀ Z A t.l t.b) (cost_bound pv H) (lower_end pX pv)⟩
def permitTick (h m Z a X:ℕ) (t:Tick) :=
  if t.v == 0 then decide (0 < X) else test h m Z a X t
theorem delayed (S:Spin n p F g) (hn:100 ≤ n)
    (f:Frame n g (R H) (R m₀) (R Z) (R A-R m₀) (R A))
    (c:permitTick H m₀ Z A X t = true):Delay n g (R X) (R t.v):=by
  rw [permitTick] at c
  split at c
  · next t₀ =>
    rw [beq_iff_eq.mp t₀,R_zero]
    exact immediate n g (R_pos.mpr (of_decide_eq_true c)) S.toInverse.pos
  exact (test_sound c).result S hn f
end Quant
end High
end Tang
end
section
namespace Tang
open Tang.Schur Tang.Path
namespace High
variable {n m:ℕ} {p:ℂ[X]} {F g:ℂ → ℂ} {u v q r d l h Y:ℝ}
open Tang.FP
namespace Quant
namespace Wave
def mass (k:ℕ) :=
  match k with
  | 0 => 417159600
  | 2 => 13652496
  | 4 => 618800
  | 6 => 8976
  | _ => 0
def charge (k:ℕ) :=
  match k with
  | 1 => 58402344
  | 3 => 3160300
  | 5 => 91800
  | 7 => 429
  | _ => 0
def base:ℕ:=2147483648
def grow (k:ℕ):=(k+1)*(mass k+charge k)
def twist (k:ℕ):=4*(k+1)^2*mass k
lemma coefficients {k:ℕ} (h:k < 8) :
    Sector.core k = ((mass k:ℝ)-(charge k:ℝ))/base ∧
    |Sector.core k| = ((mass k:ℝ)+(charge k:ℝ))/base ∧
    max 0 (Sector.core k) = (mass k:ℝ)/base:=by
  interval_cases k <;> norm_num [Sector.core,Sector.coeff,mass,charge,base]
def run (f:ℕ → ℕ) (T r:ℕ):ℕ → ℕ
  | 0 => 0
  | k+1 => run f T r k + f k*r^(2*k)*T^(14-2*k)
lemma run_eq (f:ℕ → ℕ) (T r k:ℕ) :
    run f T r k = ∑ i ∈ Finset.range k,f i*r^(2*i)*T^(14-2*i):=by
  induction k with
  | zero => simp [run]
  | succ k ih => rw [run,ih,Finset.sum_range_succ]
def denom (T:ℕ):=base*T^14
lemma den_pos {T:ℕ} (p:0 < T):0 < denom T:=by unfold denom base;positivity
lemma exact_run (f:ℕ → ℕ) {T:ℕ} (p:0 < T) (r:ℕ) :
    (run f T r 8:ℝ)/(denom T:ℝ) =
      ∑ i ∈ Finset.range 8,(f i:ℝ)/base*(R r/R T)^(2*i):=by
  rw [run_eq,Nat.cast_sum,Finset.sum_div]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [R,R,div_div_div_cancel_right₀ MR_pos.ne',denom]
  push_cast
  have b:0 < (base:ℝ):=by norm_num [base]
  have e:0 < (T:ℝ):=by exact_mod_cast p
  rw [div_pow]
  have u:=Finset.mem_range.mp hi
  have y:(T:ℝ)^14 = (T:ℝ)^(14-2*i)*(T:ℝ)^(2*i):=by
    rw [← pow_add,Nat.sub_add_cancel (by omega)]
  rw [y]
  field_simp
end Wave
end Quant
end High
end Tang
end
section
namespace Tang
open Tang.Schur Tang.Path
namespace High
variable {n m:ℕ} {p:ℂ[X]} {F g:ℂ → ℂ} {u v q r d l h Y:ℝ}
open Tang.FP
namespace Quant
namespace Wave
variable {T:ℕ}
def octet (f:ℕ → ℕ) (T r:ℕ) :=
  let s0 := Nat.add 0 (Nat.mul (Nat.mul (f 0) (Nat.pow r 0)) (Nat.pow T 14))
  let s1 := Nat.add s0 (Nat.mul (Nat.mul (f 1) (Nat.pow r 2)) (Nat.pow T 12))
  let s2 := Nat.add s1 (Nat.mul (Nat.mul (f 2) (Nat.pow r 4)) (Nat.pow T 10))
  let s3 := Nat.add s2 (Nat.mul (Nat.mul (f 3) (Nat.pow r 6)) (Nat.pow T 8))
  let s4 := Nat.add s3 (Nat.mul (Nat.mul (f 4) (Nat.pow r 8)) (Nat.pow T 6))
  let s5 := Nat.add s4 (Nat.mul (Nat.mul (f 5) (Nat.pow r 10)) (Nat.pow T 4))
  let s6 := Nat.add s5 (Nat.mul (Nat.mul (f 6) (Nat.pow r 12)) (Nat.pow T 2))
  let s7 := Nat.add s6 (Nat.mul (Nat.mul (f 7) (Nat.pow r 14)) (Nat.pow T 0))
  s7
lemma octet_eq (f:ℕ → ℕ) (T r:ℕ) : octet f T r = run f T r 8 := by rfl
def steep (T h:ℕ):=qu (octet grow T h) (denom T)
lemma slope_upper (p:0 < T) (h:ℕ):DiskPair.slope (R T) (R h) ≤ R (steep T h):=by
  have e:(run grow T h 8:ℝ)/(denom T:ℝ) = DiskPair.slope (R T) (R h):=by
    rw [exact_run _ p,DiskPair.slope]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [grow,(coefficients (Finset.mem_range.mp hi)).2.1,pow_mul]
    push_cast
    ring
  rw [← e,steep,octet_eq]
  refine le_trans ?_ (R_qu _ (den_pos p))
  rw [R,R,div_div_div_cancel_right₀ MR_pos.ne']
lemma radial_eq (p:0 < T) (r d:ℕ) :
    DiskPair.radial (R T) (R r) (R d) =
      R T * ((run mass T r 8:ℝ)/denom T-(run charge T r 8:ℝ)/denom T-
        (run twist T r 8:ℝ)/denom T*R d/R r) * (R r/R T)^2:=by
  rw [DiskPair.radial,exact_run _ p,exact_run _ p,exact_run _ p,mul_assoc,
    Finset.sum_mul,Finset.sum_div,← Finset.sum_sub_distrib,← Finset.sum_sub_distrib,Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun i hi => ?_
  have c:=coefficients (Finset.mem_range.mp hi)
  rw [twist,c.2.2,c.1]
  push_cast
  rw [mul_add 2 i,pow_add]
  ring
def stable (T r d:ℕ) :=
  decide (r*octet charge T r + d*octet twist T r ≤ r*octet mass T r)
def ground (T r d:ℕ) :=
  r*(r*octet mass T r-(r*octet charge T r+d*octet twist T r))/(T*denom T)
lemma ground_lower {r d:ℕ} (p:0 < T) (q:0 < r) (h:stable T r d = true) :
    R (ground T r d) ≤ DiskPair.radial (R T) (R r) (R d):=by
  rw [radial_eq p,ground,octet_eq,octet_eq,octet_eq]
  rw [stable,octet_eq,octet_eq,octet_eq] at h
  refine (R_floor _ (Nat.mul_pos p (den_pos p))).trans_eq ?_
  simp only [R]
  rw [Nat.cast_mul,Nat.cast_sub (show r*run charge T r 8+d*run twist T r 8 ≤
    r*run mass T r 8 from of_decide_eq_true h)]
  push_cast
  have u:=MR_pos
  have b:0 < (denom T:ℝ):=by exact_mod_cast den_pos p
  field_simp
  ring
end Wave
end Quant
end High
end Tang
end
section
namespace Tang
open Tang.Schur Tang.Path
namespace High
variable {n m:ℕ} {p:ℂ[X]} {F g:ℂ → ℂ} {u v q r d l h Y:ℝ}
open Tang.FP
namespace Quant
def ed0 (i:ℕ):=ed (min i (M*2^15))
def fade (T:ℕ):=max (31*M) (max (min (90*M) (T-13*M)) (T-19*M))
lemma ed_down (i:ℕ):R (ed0 i) ≤ Real.exp (R i) :=
  (R_ed (min_le_right _ _)).trans (Real.exp_le_exp.mpr (R_le.mpr (min_le_left _ _)))
lemma fade_up (T:ℕ):fadeCap (R T) ≤ Real.exp (-(R (fade T))):=by
  have b:R (fade T) = max 31 (max (min 90 (R T-13)) (R T-19)):=by
    unfold fade
    rcases le_total T (13*M) with e|e
    · have k:R T ≤ 13:=by simpa [R_mul_M] using R_le.mpr e
      rw [Nat.sub_eq_zero_of_le e,Nat.sub_eq_zero_of_le
        (show T ≤ 19*M by omega)]
      norm_num [R_mul_M]
      constructor <;> linarith
    rcases le_total T (19*M) with f|f
    · have k:R T ≤ 19:=by simpa [R_mul_M] using R_le.mpr f
      have w:T-13*M ≤ 31*M:=by omega
      rw [Nat.sub_eq_zero_of_le f,max_eq_left (Nat.zero_le _),
        max_eq_left ((min_le_right _ _).trans w),R_mul_M]
      norm_num
      constructor <;> linarith
    simp only [show ∀ i j,R (max i j) = max (R i) (R j) from
      (fun i j => (show Monotone R from fun _ _ h => R_le.mpr h).map_max),
      show ∀ i j,R (min i j) = min (R i) (R j) from
      (fun i j => (show Monotone R from fun _ _ h => R_le.mpr h).map_min),R_sub e,R_sub f,R_mul_M]
    norm_num
  have f:Antitone (fun x:ℝ => -x):=fun _ _ h => neg_le_neg h
  have m (x y:ℝ):-max x y = min (-x) (-y):=f.map_max
  have n (x y:ℝ):-min x y = max (-x) (-y):=f.map_min
  rw [b,fadeCap,m,m,n,neg_sub,neg_sub]
  have e:Monotone Real.exp:=Real.exp_monotone
  rw [e.map_min,e.map_min,e.map_max]
end Quant
end High
end Tang
end
section
namespace Tang
open Tang.Schur Tang.Path
namespace High
variable {n m:ℕ} {p:ℂ[X]} {F g:ℂ → ℂ} {u v q r d l h Y:ℝ}
open Tang.FP
namespace Quant
def charge (P g x e v t u:ℕ) :=
  P/(g*x)+1 + (P*e/(M*g*t)+1) + (P*e*u/(M^2*g*v)+1)
lemma charge_bound {P g₀ x₀ e v t u:ℕ} (p₀:0 < g₀) (p₁:0 < x₀)
    (p₂:0 < v) (p₃:0 < t) :
    ((P:ℝ)/(M:ℝ)^3)*(R g₀)⁻¹*
      ((R x₀)⁻¹+R e*(R t)⁻¹+R u*(R e*(R v)⁻¹)) ≤ R (charge P g₀ x₀ e v t u):=by
  rw [charge,R_add,R_add,mul_add,mul_add]
  have m:=M_pos
  refine add_le_add (add_le_add ?_ ?_) ?_
  · refine le_trans ?_ (R_ceil _ (Nat.mul_pos p₀ p₁))
    simp only [R,Nat.cast_mul]
    have:=MR_pos
    field_simp; exact le_rfl
  · refine le_trans ?_ (R_ceil _ (Nat.mul_pos (Nat.mul_pos m p₀) p₃))
    simp only [R,Nat.cast_mul]
    have:=MR_pos
    field_simp; exact le_rfl
  refine le_trans ?_ (R_ceil _ (Nat.mul_pos (Nat.mul_pos (pow_pos m 2) p₀) p₂))
  simp only [R,Nat.cast_mul,Nat.cast_pow]
  have:=MR_pos
  field_simp; exact le_rfl
lemma ed_neg {x:ℕ} {u:ℝ} (p:0 < ed0 x) (b:R x ≤ u) :
    Real.exp (-u) ≤ (R (ed0 x))⁻¹:=by
  rw [Real.exp_neg]
  simpa only [one_div] using one_div_le_one_div_of_le (R_pos.mpr p)
    ((ed_down x).trans (Real.exp_le_exp.mpr b))
end Quant
end High
end Tang
end
section
namespace Tang
open Tang.Schur Tang.Path
namespace High
variable {n m:ℕ} {p:ℂ[X]} {F g:ℂ → ℂ} {u v q r d l h Y:ℝ}
open Tang.FP
namespace Quant
open Tang.High.Cardinal Tang.DiskPair
def lowX (i:Spot):=ed0 ((i.r-i.d)/2)
def highX (i:Spot):=eu (i.r/2+1)
def consume (T:ℕ) (i:Spot):=ed0 (Wave.ground T i.r i.d)
def fees (T t v τ:ℕ) (i:Spot) :=
  charge i.P (consume T i) (lowX i) (highX i) (ed0 v) (ed0 (fade t)) τ
def safe (T t v:ℕ) (i:Spot) :=
  Wave.stable T i.r i.d && decide (i.r/2+1 ≤ M*2^15) &&
    decide (0 < consume T i) && decide (0 < lowX i) &&
    decide (0 < ed0 v) && decide (0 < ed0 (fade t))
lemma fade_pos (t:ℝ):0 ≤ fadeCap t:=by unfold fadeCap;positivity
variable {T t v τ:ℕ} {i:Spot}
lemma point_pos (i:Spot) (v t τ:ℕ) :
    0 ≤ pointPrice (R i.r) (R i.d) (R v) (fadeCap (R t)) (R τ):=by
  have z:=fade_pos (R t)
  have e:=R_nonneg τ
  unfold pointPrice
  positivity
lemma charged (h:safe T t v i = true) (p:0 < T) (b:0 < i.r) (d:i.d ≤ i.r) :
    i.price*Real.exp (-radial (R T) (R i.r) (R i.d)) *
      pointPrice (R i.r) (R i.d) (R v) (fadeCap (R t)) (R τ) ≤ R (fees T t v τ i):=by
  simp only [safe,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨g,e⟩,j⟩,x⟩,k⟩,f⟩:=h
  have a:=ed_neg j (Wave.ground_lower p b g)
  have y:Real.exp (R i.r/2) ≤ R (highX i):=by
    refine (Real.exp_le_exp.mpr ?_).trans (R_eu e)
    exact_mod_cast R_ceil i.r (by decide:0 < 2)
  have w:Real.exp (-(R i.r-R i.d)/2) ≤ (R (lowX i))⁻¹:=by
    rw [neg_div,← R_sub d]
    exact ed_neg x (by exact_mod_cast R_floor (i.r-i.d) (by decide:0 < 2))
  have m:=(fade_up t).trans (ed_neg f le_rfl)
  have n:=R_nonneg τ
  have r:0 ≤ i.price:=by unfold Spot.price;positivity
  refine le_trans ?_ (charge_bound j x k f)
  refine mul_le_mul (mul_le_mul_of_nonneg_left a r) ?_ (point_pos _ _ _ _)
    (mul_nonneg r (inv_nonneg.mpr (R_nonneg _)))
  rw [pointPrice,sub_eq_add_neg _ (R v),Real.exp_add]
  exact add_le_add (add_le_add w (mul_le_mul y m (fade_pos _) (R_nonneg _)))
    (mul_le_mul_of_nonneg_left
      (mul_le_mul y (ed_neg k le_rfl) (Real.exp_pos _).le (R_nonneg _)) n)
end Quant
end High
end Tang
end
section
namespace Tang
open Tang.Schur Tang.Path
namespace High
variable {n m:ℕ} {p:ℂ[X]} {F g:ℂ → ℂ} {u v q r d l h Y:ℝ}
open Tang.FP
namespace Quant
open Tang.High.Cardinal Tang.DiskPair
structure Screen where
  l:ℕ
  h:ℕ
  H:ℕ
  y:ℕ
def joint (Q:ℕ) (s:Screen) (i:Spot) :=
  mu (2*Q) (100*(upper100 i.r-M)-s.l) + mu (mu Q Q) (mu (upper100 i.r) (upper100 s.h))
lemma joint_up {s:Screen} {i:Spot} (Q:ℕ)
    (a:light100 i.r = true) (b:light100 s.h = true) :
    twoCost (R Q) (R i.r) (R s.l) (R s.h) ≤ R (joint Q s i):=by
  have n:=(sub_le_sub_right (eu100 a) (R M)).trans (R_sub_le _ _)
  rw [R_M] at n
  have k:100*(Real.exp (R i.r/100)-1) ≤ R (100*(upper100 i.r-M)):=by
    rw [scaled100];linarith
  rw [joint,twoCost,add_div,Real.exp_add,sq]
  apply add_up
  · rw [← scaled2]
    exact factor_up _ (sub_up k le_rfl)
  exact mul_up (mul_nonneg (R_nonneg _) (R_nonneg _)) (R_mu _ _)
    (mul_up (Real.exp_pos _).le (eu100 a) (eu100 b))
def angSq (B:ℕ):=qu (40000*B) (40000*M-B)
def angle (B:ℕ):=su2 (angSq B)
lemma angle_ok {B:ℕ} (h:B < 40000*M) :
    R B * (1 + R (angle B)^2/40000) ≤ R (angle B)^2:=by
  have k:=Nat.sub_pos_of_lt h
  have p:=R_pos.mpr k
  have r:=(R_qu (40000*B) k).trans (show R (angSq B) ≤ R (angle B)^2 by
    simpa [angle,Real.sq_sqrt (R_nonneg _)] using
      pow_le_pow_left₀ (Real.sqrt_nonneg _) (R_su2 (angSq B)) 2)
  rw [div_le_iff₀ p,R_sub h.le,R_mul_M,FP.R_mul] at r
  norm_num at r
  linarith
end Quant
end High
end Tang
end
section
namespace Tang
open Tang.Schur Tang.Path
namespace High
variable {n m:ℕ} {p:ℂ[X]} {F g:ℂ → ℂ} {u v q r d l h Y:ℝ}
open Tang.FP
namespace Quant
open Tang.High.Cardinal Tang.DiskPair
def pricing (Q:ℕ) (s:Screen) (i:Spot) :=
  s.y != 0 && decide (s.h+i.d ≤ i.r) && decide (i.y+s.y ≤ 300*M) &&
  light100 i.r && light100 s.h && decide (joint Q s i < 40000*M)
def diff (Q:ℕ) (s:Screen) (i:Spot) :=
  if pricing Q s i then min (i.y+s.y) (angle (joint Q s i)) else i.y+s.y
lemma spread (Q:ℕ) (s:Screen) (i:Spot) :
    R i.y+R s.y ≤ R (diff Q s i) ∨
    R s.h ≤ R i.r-R i.d ∧
    Spread (R Q) (R i.r) (R s.l) (R s.h) (R i.y) (R s.y) (R (diff Q s i)):=by
  rw [← R_add,diff]
  split
  · next h =>
    rcases le_total (i.y+s.y) (angle (joint Q s i)) with e|e
    · rw [min_eq_left e]
      exact Or.inl le_rfl
    simp only [pricing,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨⟨_,k⟩,j⟩,a⟩,b⟩,c⟩:=h
    have f:=R_le.mpr k
    have t:=R_le.mpr j
    rw [R_add] at f
    rw [R_add,R_mul_M] at t
    norm_num at t
    rw [min_eq_right e]
    exact Or.inr ⟨by linarith,⟨t,R_nonneg _,
      (mul_le_mul_of_nonneg_right (joint_up Q a b) (by positivity)).trans (angle_ok c)⟩⟩
  exact Or.inl le_rfl
noncomputable def panel (Q:ℕ) (s:Screen) (l:List Spot):Range l.length :=
  ⟨R s.l,R s.h,R s.H,R s.y,fun j => R (diff Q s (l.get j))⟩
def nGap (s:Screen) (i:Spot):=i.r^2-(s.h^2+2*i.y*s.y)
def dGap (T:ℕ) (s:Screen) (i:Spot) :=
  T^4-((i.r*s.h)^2+2*i.y*s.y*T^2)
lemma nGap_eq {s:Screen} {i:Spot} (q:0 < nGap s i) :
    gapN (R i.r) (R s.h) (R i.y) (R s.y) = (nGap s i:ℝ)/(M:ℝ)^2:=by
  have k:s.h^2+2*i.y*s.y < i.r^2:=by unfold nGap at q;omega
  rw [gapN,nGap,Nat.cast_sub k.le]
  push_cast
  simp only [R]
  ring
end Quant
end High
end Tang
end
section
namespace Tang
open Tang.Schur Tang.Path
namespace High
variable {n m:ℕ} {p:ℂ[X]} {F g:ℂ → ℂ} {u v q r d l h Y:ℝ}
open Tang.FP
namespace Quant
open Tang.High.Cardinal Tang.DiskPair
variable {T Q:ℕ} {s:Screen} {i:Spot}
lemma dGap_eq (p:0 < T) (q:0 < dGap T s i) :
    gapD (R T) (R i.r) (R s.h) (R i.y) (R s.y) =
      (dGap T s i:ℝ)/((T:ℝ)^2*M^2):=by
  have e:(i.r*s.h)^2+2*i.y*s.y*T^2 < T^4:=by unfold dGap at q;omega
  rw [gapD,dGap,Nat.cast_sub e.le]
  push_cast
  simp only [R]
  have:=MR_pos
  field_simp
  ring
def bend (T Q:ℕ) (s:Screen) (i:Spot) :=
  2*M^2*(T^2-i.r^2)*(s.y*nGap s i+(T^2+s.h^2)*diff Q s i)/
    (dGap T s i*nGap s i)+1
def reaches (T:ℕ) (s:Screen) (i:Spot) :=
  decide (0 < nGap s i) && decide (0 < dGap T s i)
lemma reaches.parts (h:reaches T s i = true):0 < nGap s i ∧ 0 < dGap T s i:=by
  simpa only [reaches,Bool.and_eq_true,decide_eq_true_eq] using h
lemma reaches.npos (h:reaches T s i = true):0 < gapN (R i.r) (R s.h) (R i.y) (R s.y):=by
  have a:=(parts h).1
  rw [nGap_eq a]
  have:=MR_pos
  positivity
lemma reaches.dpos (p:0 < T) (h:reaches T s i = true) :
    0 < gapD (R T) (R i.r) (R s.h) (R i.y) (R s.y):=by
  have a:=(parts h).2
  rw [dGap_eq p a]
  have:=MR_pos
  positivity
lemma bend_up {Q:ℕ} (p:0 < T) (a:i.r < T) (e:reaches T s i = true) :
    angleCap (R T) (R i.r) (R s.h) (R i.y) (R s.y) (R (diff Q s i)) ≤ R (bend T Q s i):=by
  obtain ⟨n,d⟩:=reaches.parts e
  rw [angleCap,nGap_eq n,dGap_eq p d,bend]
  refine le_trans (le_of_eq ?_) (R_ceil _ (Nat.mul_pos d n))
  simp only [R]
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub (Nat.pow_le_pow_left a.le 2)]
  push_cast
  have:=MR_pos
  field_simp
end Quant
end High
end Tang
end
section
namespace Tang
open Tang.Schur Tang.Path
namespace High
variable {n m:ℕ} {p:ℂ[X]} {F g:ℂ → ℂ} {u v q r d l h Y:ℝ}
open Tang.FP
namespace Quant
open Tang.High.Cardinal Tang.DiskPair
def gap (u v:ℕ):=(u-v)+(v-u)
def hyp (a b d:ℕ):=su2 (qu (a^2+b^2) (d^2)) + 1
lemma gap_sq (u v:ℕ):(gap u v:ℝ)^2 = ((u:ℝ)-v)^2:=by
  rw [gap]
  rcases le_total u v with k|k
  · rw [Nat.sub_eq_zero_of_le k,zero_add,Nat.cast_sub k]
    ring
  rw [Nat.sub_eq_zero_of_le k,add_zero,Nat.cast_sub k]
lemma hyp_ge (a b:ℕ) {d:ℕ} (p:0 < d) :
    √(((a:ℝ)^2+b^2)/d^2) ≤ R (hyp a b d):=by
  have t:=R_qu (a^2+b^2) (pow_pos p 2)
  rw [R,R,div_div_div_cancel_right₀ MR_pos.ne',Nat.cast_add,Nat.cast_pow,
    Nat.cast_pow,Nat.cast_pow] at t
  exact (root_up t).trans (R_le.mpr (Nat.le_succ _))
def reachCap (Q:ℕ) (s:Screen) (i:Spot) :=
  hyp (gap (i.r^2+s.y^2+2*s.y*i.y) (s.l^2)) (2*s.h*diff Q s i) (i.r^2)
def tag (C x y:ℕ):=hyp (M^2+C*y) (C*x) (M^2)
lemma tag_up (C x y:ℕ):mark (R C) (R x) (R y) ≤ R (tag C x y):=by
  rw [tag,mark]
  refine le_trans (le_of_eq ?_) (hyp_ge _ _ (pow_pos M_pos 2))
  simp only [R]
  push_cast
  congr 1
  have:=MR_pos
  field_simp
lemma reachCap_up (Q:ℕ) (s:Screen) {i:Spot} (p:0 < i.r) :
    capN (R i.r) (R s.l) (R s.h) (R i.y) (R s.y) (R (diff Q s i)) ≤ R (reachCap Q s i):=by
  rw [reachCap,capN]
  refine le_trans (le_of_eq ?_) (hyp_ge _ _ (pow_pos p 2))
  rw [gap_sq]
  push_cast
  have b:=R_pos.mpr p
  apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
  rw [div_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
  simp only [R]
  have:=MR_pos
  field_simp
end Quant
end High
end Tang
end
section
namespace Tang
open Tang.Schur Tang.Path
namespace High
variable {n m:ℕ} {p:ℂ[X]} {F g:ℂ → ℂ} {u v q r d l h Y:ℝ}
open Tang.FP
namespace Quant
open Tang.High.Cardinal Tang.DiskPair
def gain (T Q:ℕ) (s:Screen) (i:Spot) :=
  reachCap Q s i * T^4/dGap T s i + 1
lemma gain_price {T Q:ℕ} {s:Screen} {i:Spot}
    (p:0 < T) (h:reaches T s i = true) :
    R (reachCap Q s i) * ((R T)^2/gapD (R T) (R i.r) (R s.h) (R i.y) (R s.y)) ≤
      R (gain T Q s i):=by
  have b:=(reaches.parts h).2
  refine le_trans (le_of_eq ?_) (R_ceil _ b)
  rw [dGap_eq p b]
  simp only [R,Nat.cast_mul,Nat.cast_pow]
  have:=MR_pos
  field_simp
lemma gain_bound {T Q:ℕ} {s:Screen} {i:Spot}
    (p:0 < T) (hi:0 < i.r) (h:reaches T s i = true) :
    capN (R i.r) (R s.l) (R s.h) (R i.y) (R s.y) (R (diff Q s i)) *
    ((R T)^2/gapD (R T) (R i.r) (R s.h) (R i.y) (R s.y)) ≤ R (gain T Q s i) :=
  (mul_le_mul_of_nonneg_right (reachCap_up Q s hi)
    (div_nonneg (sq_nonneg _) (reaches.dpos p h).le)).trans (gain_price p h)
variable {α:Type}
def times (f:α → ℕ):List α → ℕ
  | [] => M
  | i::l => md (f i) (times f l) + 1
def add (f:α → ℕ):List α → ℕ
  | [] => 0
  | i::l => f i + add f l
lemma add_exact (f:α → ℕ) (l:List α) :
    R (add f l) = ∑ i:Fin l.length,R (f (l.get i)):=by
  induction l with
  | nil => simp [add]
  | cons i l ih =>
    simp only [add,R_add,ih,List.length_cons,Fin.sum_univ_succ]
    rfl
lemma times_up (f:α → ℕ) (l:List α) :
    ∏ i:Fin l.length,R (f (l.get i)) ≤ R (times f l):=by
  induction l with
  | nil => simp [times]
  | cons i l ih =>
    simp only [times,List.length_cons,Fin.prod_univ_succ]
    exact factor_up (f i) ih
end Quant
end High
end Tang
end
section
namespace Tang
open Tang.Schur Tang.Path
namespace High
variable {n m:ℕ} {p:ℂ[X]} {F g:ℂ → ℂ} {u v q r d l h Y:ℝ}
open Tang.FP
namespace Quant
open Tang.High.Cardinal Tang.DiskPair
def turnTotal (T Q:ℕ) (s:Screen) (l:List Spot) :=
  qu (2*mu (Wave.steep T s.H) s.y) T + add (bend T Q s) l
def acceptedScreen (T:ℕ) (s:Screen) (l:List Spot) :=
  decide (s.H < T) && l.all (reaches T s)
variable {s:Screen} {T Q:ℕ} {l:List Spot}
lemma tip_bound (p:0 < T) (s:Screen) :
    2*DiskPair.slope (R T) (R s.H)*R s.y/R T ≤ R (qu (2*mu (Wave.steep T s.H) s.y) T):=by
  refine div_up ?_ p le_rfl
  rw [scaled2,mul_assoc]
  exact mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_right (Wave.slope_upper p _) (R_nonneg _)).trans (R_mu _ _)) zero_le_two
lemma portion (A:Spot.Admissible T l (R Q)) (h:s.H < T)
    {U:Finset (Fin l.length)} {l₀:List Spot}
    (k:∀ i ∈ U,reaches T s (l.get i) = true)
    (t:∑ i ∈ U,R (bend T Q s (l.get i)) = R (add (bend T Q s) l₀)) :
    Mesh.Pane (Spot.mesh T l) (R Q) U (panel Q s l) ∧
    tariff (R T) (Spot.mesh T l).r (Spot.mesh T l).Y U (panel Q s l) ≤
      R (turnTotal T Q s l₀):=by
  refine ⟨⟨R_nonneg _,R_lt.mpr h,fun i hi => reaches.npos (k i hi),
      fun i _ => spread Q s (l.get i)⟩,?_⟩
  exact add_up (tip_bound A.positive s)
    ((Finset.sum_le_sum fun i hi => bend_up A.positive (A.rad _ (List.get_mem l i))
      (k i hi)).trans_eq t)
lemma full (A:Spot.Admissible T l (R Q)) (h:acceptedScreen T s l = true) :
    Mesh.Pane (Spot.mesh T l) (R Q) Finset.univ (panel Q s l) ∧
    tariff (R T) (Spot.mesh T l).r (Spot.mesh T l).Y Finset.univ (panel Q s l) ≤
      R (turnTotal T Q s l):=by
  simp only [acceptedScreen,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at h
  exact portion A h.1 (fun i _ => h.2 _ (List.get_mem l i)) (add_exact _ l).symm
end Quant
end High
end Tang
end
section
namespace Tang
open Tang.Schur Tang.Path
namespace High
variable {n m:ℕ} {p:ℂ[X]} {F g:ℂ → ℂ} {u v q r d l h Y:ℝ}
open Tang.FP
namespace Quant
open Tang.High.Cardinal Tang.DiskPair
def front (i:Spot):Screen:=⟨i.r-i.d,i.r,i.r,i.y⟩
variable {T Q:ℕ} {s:Screen} {i:Spot} {l:List Spot}
lemma erase_add (f:Spot → ℕ) :
    ∑ j ∈ Finset.univ.erase (0:Fin (i::l).length),R (f ((i::l).get j)) =
      R (add f l):=by
  apply add_left_cancel (a:=R (f i))
  rw [show R (f i) = R (f ((i::l).get 0)) from rfl,
    Finset.add_sum_erase _ (fun j => R (f ((i::l).get j))) (Finset.mem_univ _),
    ← add_exact,add,R_add]
  rfl
lemma erase_mem {j:Fin (i::l).length}
    (h:j ∈ Finset.univ.erase (0:Fin (i::l).length)) :
    (i::l).get j ∈ l:=by
  have k:=(Finset.mem_erase.mp h).1
  obtain ⟨a,r⟩:=j
  cases a with
  | zero => exact False.elim (k rfl)
  | succ b => exact List.get_mem l ⟨b,Nat.lt_of_succ_lt_succ r⟩
lemma erase_phase (A:Spot.Admissible T (i::l) (R Q))
    (h:acceptedScreen T (front i) l = true) :
    Mesh.Pane (Spot.mesh T (i::l)) (R Q) (Finset.univ.erase 0) (panel Q (front i) (i::l)) ∧
    tariff (R T) (Spot.mesh T (i::l)).r (Spot.mesh T (i::l)).Y (Finset.univ.erase 0)
      (panel Q (front i) (i::l)) ≤ R (turnTotal T Q (front i) l):=by
  simp only [acceptedScreen,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at h
  exact portion A h.1 (fun j hj => h.2 _ (erase_mem hj)) (erase_add _)
lemma witness_front (A:Spot.Admissible T (i::l) (R Q)) :
    R (front i).l = R i.r - R i.d :=
  R_sub (R_le.mp (by linarith [A.high i List.mem_cons_self]))
end Quant
end High
end Tang
end
section
namespace Tang
open Tang.Schur Tang.Path
namespace High
variable {n m:ℕ} {p:ℂ[X]} {F g:ℂ → ℂ} {u v q r d l h Y:ℝ}
open Tang.FP
namespace Quant
open Tang.High.Cardinal Tang.DiskPair
def own (T:ℕ) (i:Spot):=T^2-(i.r^2+2*i.y^2)
def gap₁ (Q:ℕ) (s:Screen) (i:Spot) :=
  (i.r-i.d)^2-((diff Q s i)^2+s.h^2)
def gap₂ (Q C:ℕ) (s:Screen) (i:Spot) :=
  2*M^4-((C*s.h)^2+2*C*diff Q s i*M^2)
variable {T Q C:ℕ} {s:Screen} {i:Spot}
lemma own_value (h:0 < own T i) :
    R T^2-R i.r^2-2*R i.y^2 = (own T i:ℝ)/(M:ℝ)^2:=by
  have k:i.r^2+2*i.y^2 ≤ T^2:=by unfold own at h;omega
  rw [own,Nat.cast_sub k]
  simp only [R]
  push_cast
  ring
lemma gap₁_value (h:0 < gap₁ Q s i) (a:i.d ≤ i.r) :
    leftCap (R i.r) (R i.d) (R (diff Q s i)) (R s.h) = (gap₁ Q s i:ℝ)/(M:ℝ)^2:=by
  have k:(diff Q s i)^2+s.h^2 ≤ (i.r-i.d)^2:=by unfold gap₁ at h;omega
  rw [gap₁,Nat.cast_sub k,leftCap,← R_sub a]
  simp only [R]
  push_cast
  ring
lemma gap₂_value (h:0 < gap₂ Q C s i) :
    tiltCap (R C) (R (diff Q s i)) (R s.h) = (gap₂ Q C s i:ℝ)/(2*(M:ℝ)^4):=by
  have k:(C*s.h)^2+2*C*diff Q s i*M^2 ≤ 2*M^4:=by unfold gap₂ at h;omega
  rw [gap₂,Nat.cast_sub k,tiltCap]
  simp only [R]
  push_cast
  have:=MR_pos
  field_simp
  ring
end Quant
end High
end Tang
end
section
namespace Tang
open Tang.Schur Tang.Path
namespace High
variable {n m:ℕ} {p:ℂ[X]} {F g:ℂ → ℂ} {u v q r d l h Y:ℝ}
open Tang.FP
namespace Quant
open Tang.High.Cardinal Tang.DiskPair
def phaseTop (T Q C ψ:ℕ) (s:Screen) (i:Spot) (l:List Spot) :=
  qu (2*i.r*i.y) (own T i) + mu i.r (turnTotal T Q (front i) l) +
  qu (2*C*i.r*M^2) (gap₂ Q C s i) + qu (2*i.r*diff Q s i) (gap₁ Q s i) +
  (ψ+(i.y/2+1))
def canLean (T Q C:ℕ) (s:Screen) (i:Spot) (l:List Spot) :=
  decide (0 < own T i) && decide (0 < gap₁ Q s i) && decide (0 < gap₂ Q C s i) &&
  acceptedScreen T (front i) l
variable {T Q C ψ:ℕ} {s:Screen} {i:Spot} {l:List Spot}
lemma cone_ratio {x y d:ℕ} (p:0 < d) :
    2*R x*R y/((d:ℝ)/(M:ℝ)^2) ≤ R (qu (2*x*y) d):=by
  refine le_trans (le_of_eq ?_) (R_qu _ p)
  simp only [R]
  push_cast
  have:=MR_pos
  field_simp
lemma tilt_ratio {x y d:ℕ} (p:0 < d) :
    R x*R y/((d:ℝ)/(2*(M:ℝ)^4)) ≤ R (qu (2*x*y*M^2) d):=by
  refine le_trans (le_of_eq ?_) (R_qu _ p)
  simp only [R]
  push_cast
  have:=MR_pos
  field_simp
lemma phase_upper (a:canLean T Q C s i l = true) (e:i.d ≤ i.r) :
    turnCost (R T) (R i.r) (R i.d) (R i.y) (R (diff Q s i)) (R C) (R s.h)
      (R (turnTotal T Q (front i) l)) + (R ψ+R i.y/2) ≤
    R (phaseTop T Q C ψ s i l):=by
  simp only [canLean,Bool.and_eq_true,decide_eq_true_eq] at a
  obtain ⟨⟨⟨u,v⟩,w⟩,_⟩:=a
  rw [turnCost,own_value u,gap₁_value v e,gap₂_value w]
  exact add_up (add_up (add_up (add_up (cone_ratio u) (R_mu _ _)) (tilt_ratio w)) (cone_ratio v))
    (add_up le_rfl (by exact_mod_cast R_ceil i.y (by decide:0 < 2)))
end Quant
end High
end Tang
end
section
namespace Tang
open Tang.Schur Tang.Path
namespace High
variable {n m:ℕ} {p:ℂ[X]} {F g:ℂ → ℂ} {u v q r d l h Y:ℝ}
open Tang.FP
namespace Quant
open Tang.High.Cardinal Tang.DiskPair
def penalty (T Q C ψ:ℕ) (s:Screen) (i:Spot) (l:List Spot) :=
  if canLean T Q C s i l then min M (phaseTop T Q C ψ s i l-unit 157000000) else M
lemma clipped {x:ℝ} {y:ℕ} (p:x ≤ R y) :
    PairInterp.loss x ≤ R (min M (y-unit 157000000)):=by
  have m:Monotone R:=fun _ _ h => R_le.mpr h
  rw [PairInterp.loss,m.map_min,R_M]
  apply min_le_min le_rfl
  refine max_le (R_nonneg _) (sub_up p ?_)
  rw [unit_eq]
  norm_num
  linarith [Real.pi_gt_d4]
variable {T Q C ψ:ℕ} {s:Screen} {i:Spot} {l:List Spot}
lemma first_price (A:Spot.Admissible T (i::l) (R Q)) :
    Mesh.Permit (Spot.mesh T (i::l)) (R Q) (panel Q s (i::l)) (R C) (R ψ)
      (R (penalty T Q C ψ s i l)) 0:=by
  rw [penalty]
  split
  · next b =>
    have h:=A.high i List.mem_cons_self
    have d:=R_le.mp (show R i.d ≤ R i.r by linarith)
    have p:=clipped (phase_upper (ψ:=ψ) b d)
    simp only [canLean,Bool.and_eq_true,decide_eq_true_eq] at b
    obtain ⟨⟨⟨e,f⟩,g⟩,k⟩:=b
    obtain ⟨u,v⟩:=erase_phase A k
    have:=MR_pos
    have r:0 < R T^2-R i.r^2-2*R i.y^2:=by rw [own_value e];positivity
    have t:0 < leftCap (R i.r) (R i.d) (R (diff Q s i)) (R s.h):=by
      rw [gap₁_value f d];positivity
    have a:0 < tiltCap (R C) (R (diff Q s i)) (R s.h):=by
      rw [gap₂_value g];positivity
    exact Or.inr ⟨panel Q (front i) (i::l),R (turnTotal T Q (front i) l),
      ⟨r,t,a,u,(witness_front A).le,le_rfl,le_rfl,le_rfl,v,p⟩⟩
  exact Or.inl R_M.ge
end Quant
end High
end Tang
end
section
namespace Tang
open Tang.Schur Tang.Path
namespace High
variable {n m:ℕ} {p:ℂ[X]} {F g:ℂ → ℂ} {u v q r d l h Y:ℝ}
open Tang.FP
namespace Quant
open Tang.High.Cardinal Tang.DiskPair
def tiltAt (T Q ψ:ℕ) (s:Screen) (l:List Spot) (x:Spot) :=
  match l with
  | [] => M
  | i::xs => if i.r == x.r then penalty T Q (turnTotal T Q s l) ψ s i xs else M
noncomputable def penalties (T Q ψ:ℕ) (s:Screen) (l:List Spot) (j:Fin l.length) :=
  R (tiltAt T Q ψ s l (l.get j))
def separated (s:Screen) (l:List Spot) :=
  l.all fun i => decide (s.H < i.r)
variable {T Q ψ:ℕ} {s:Screen} {l:List Spot}
lemma angular_credit (A:Spot.Admissible T l (R Q)) (j:Fin l.length) :
    Mesh.Permit (Spot.mesh T l) (R Q) (panel Q s l) (R (turnTotal T Q s l)) (R ψ)
      (penalties T Q ψ s l j) j:=by
  cases l with
  | nil => exact Fin.elim0 j
  | cons i l =>
    by_cases e:i.r = ((i::l).get j).r
    · have u:(0:Fin (i::l).length) = j:=A.inj e
      subst j
      unfold penalties
      rw [tiltAt,ite_eq_left (beq_iff_eq.mpr e)]
      exact first_price A
    left
    rw [penalties,tiltAt,ite_eq_right (by simpa using e),R_M]
lemma gated (A:Spot.Admissible T l (R Q)) (h:acceptedScreen T s l = true)
    (f:separated s l = true) :
    Mesh.Gate (Spot.mesh T l) (R Q) (panel Q s l) (R (turnTotal T Q s l)) (R ψ)
      (penalties T Q ψ s l):=by
  simp only [separated,List.all_eq_true,decide_eq_true_eq] at f
  obtain ⟨u,v⟩:=full A h
  exact ⟨u,fun i => R_lt.mpr (f _ (List.get_mem l i)),v,angular_credit A⟩
end Quant
end High
end Tang
end
section
namespace Tang
open Tang.Schur Tang.Path
namespace High
variable {n m:ℕ} {p:ℂ[X]} {F g:ℂ → ℂ} {u v q r d l h Y:ℝ}
open Tang.FP
namespace Quant
open Tang.High.Cardinal Tang.DiskPair
def rise (T:ℕ) (s:Screen) :=
  qu (mu (Wave.steep T s.H) (mu s.H s.H)) T
def common (T Q:ℕ) (s:Screen) (l:List Spot) :=
  mu (eu (rise T s)) (times (gain T Q s) l)
def light (T:ℕ) (s:Screen):=decide (rise T s ≤ M*2^15)
variable {T Q:ℕ} {s:Screen} {i:Spot} {l:List Spot}
lemma top_price (p:0 < T) (k:light T s = true) :
    Real.exp (DiskPair.slope (R T) (R s.H)*R s.H^2/R T) ≤ R (eu (rise T s)):=by
  refine (Real.exp_le_exp.mpr ?_).trans (R_eu (of_decide_eq_true k))
  rw [sq]
  exact div_up (mul_up (DiskPair.slope_pos _ _) (Wave.slope_upper p s.H) (R_mu _ _)) p le_rfl
noncomputable def term (T Q:ℕ) (s:Screen) (i:Spot) :=
  capN (R i.r) (R s.l) (R s.h) (R i.y) (R s.y) (R (diff Q s i)) *
    ((R T)^2/gapD (R T) (R i.r) (R s.h) (R i.y) (R s.y))
lemma term_pos (Q:ℕ) (p:0 < T) (h:reaches T s i = true) :
    0 ≤ term T Q s i:=by
  rw [term,capN]
  have a:=reaches.dpos p h
  positivity
lemma checked_panel (h:acceptedScreen T s l = true) (i:Fin l.length) :
    reaches T s (l.get i) = true:=by
  simp only [acceptedScreen,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at h
  exact h.2 _ (List.get_mem l i)
lemma charge_product (A:Spot.Admissible T l (R Q)) (h:acceptedScreen T s l = true)
    (U:Finset (Fin l.length)) :
    ∏ i ∈ U,term T Q s (l.get i) ≤ ∏ i ∈ U,R (gain T Q s (l.get i)) :=
  Finset.prod_le_prod₀ (fun i _ => term_pos Q A.positive (checked_panel h i)) (fun i _ =>
    gain_bound A.positive
      (R_pos.mp ((A.bound _ (List.get_mem l i)).positive)) (checked_panel h i))
lemma full_height (A:Spot.Admissible T l (R Q)) (h:acceptedScreen T s l = true)
    (k:light T s = true) :
    heightCost (R T) (Spot.mesh T l).r (Spot.mesh T l).Y Finset.univ (panel Q s l) ≤
    R (common T Q s l) :=
  mul_up (Real.exp_pos _).le (top_price A.positive k)
    ((charge_product A h Finset.univ).trans (times_up (gain T Q s) l))
end Quant
end High
end Tang
end
section
namespace Tang
open Tang.Schur Tang.Path
namespace High
variable {n m:ℕ} {p:ℂ[X]} {F g:ℂ → ℂ} {u v q r d l h Y:ℝ}
open Tang.FP
namespace Quant
open Tang.High.Cardinal Tang.DiskPair
variable {T Q:ℕ} {s:Screen} {l:List Spot}
noncomputable def shortened (T Q:ℕ) (s:Screen) (l:List Spot) (i:Fin l.length) :=
  erasedCost (R T) (Spot.mesh T l).r (Spot.mesh T l).Y (panel Q s l) i
lemma short_formula (T Q:ℕ) (s:Screen) (l:List Spot) (i:Fin l.length) :
    shortened T Q s l i =
    Real.exp (DiskPair.slope (R T) (R s.H)*R s.H^2/R T) *
      (∏ j ∈ Finset.univ.erase i,term T Q s (l.get j)) *
      ((R T)^2/gapD (R T) (R (l.get i).r) (R s.h) (R (l.get i).y) (R s.y)):=rfl
lemma short_pos (A:Spot.Admissible T l (R Q)) (h:acceptedScreen T s l = true)
    (i:Fin l.length):0 ≤ shortened T Q s l i:=by
  rw [short_formula]
  exact mul_nonneg (mul_nonneg (Real.exp_pos _).le
    (Finset.prod_nonneg fun j _ => term_pos Q A.positive (checked_panel h j)))
    (div_nonneg (sq_nonneg _) (reaches.dpos A.positive (checked_panel h i)).le)
lemma erased_height (A:Spot.Admissible T l (R Q)) (h:acceptedScreen T s l = true)
    (k:light T s = true) (i:Fin l.length) :
    shortened T Q s l i * R (reachCap Q s (l.get i)) ≤ R (common T Q s l):=by
  rw [short_formula]
  have b:=charge_product A h (Finset.univ.erase i)
  have c:=gain_price (Q:=Q) A.positive (checked_panel h i)
  have d:=mul_le_mul c b (Finset.prod_nonneg fun j _ =>
    term_pos Q A.positive (checked_panel h j)) (R_nonneg _)
  rw [Finset.mul_prod_erase _ (fun j => R (gain T Q s (l.get j))) (Finset.mem_univ i)] at d
  refine le_trans (le_of_eq ?_) (mul_up (Real.exp_pos _).le (top_price A.positive k)
    (d.trans (times_up (gain T Q s) l)))
  ring
def cell (Q C:ℕ) (s:Screen) (i:Spot) (p:ℕ) :=
  ((p*tag C i.r (diff Q s i)) / reachCap Q s i)+1
lemma cell_bound (Q C:ℕ) (s:Screen) (i:Spot) (p:ℕ) :
    R p * mark (R C) (R i.r) (R (diff Q s i)) / R (reachCap Q s i) ≤
    R (cell Q C s i p):=by
  have h:0 < reachCap Q s i:=Nat.succ_pos _
  have g:=(mul_le_mul_of_nonneg_left (tag_up C i.r (diff Q s i)) (R_nonneg p))
  refine (div_le_div_of_nonneg_right g (R_nonneg _)).trans ?_
  refine le_trans (le_of_eq ?_) (R_ceil _ h)
  simp only [R,Nat.cast_mul]
  have:=MR_pos
  field_simp
end Quant
end High
end Tang
end
section
namespace Tang
open Tang.Schur Tang.Path
namespace High
variable {n m:ℕ} {p:ℂ[X]} {F g:ℂ → ℂ} {u v q r d l h Y:ℝ}
open Tang.FP
namespace Quant
open Tang.High.Cardinal Tang.DiskPair
variable {T Q C t v τ:ℕ} {s:Screen} {l:List Spot}
lemma individual (A:Spot.Admissible T l (R Q)) (h:acceptedScreen T s l = true)
    (k:light T s = true) (i:Fin l.length) (c:safe T t v (l.get i) = true) :
    scalarFee (R T) (Spot.mesh T l).r (Spot.mesh T l).d (Spot.mesh T l).b (Spot.mesh T l).Y
        (panel Q s l) (R C) i *
        pointPrice (R (l.get i).r) (R (l.get i).d) (R v) (fadeCap (R t)) (R τ) ≤
      R (common T Q s l)*R (cell Q C s (l.get i) (fees T t v τ (l.get i))):=by
  let j:=l.get i
  have a:=(A.bound j (List.get_mem l i)).positive
  have b:j.d ≤ j.r:=R_le.mp (by linarith [A.high j (List.get_mem l i)])
  have m:=charged (τ:=τ) c A.positive (R_pos.mp a) b
  have q:=(mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (A.weight_bound i) (Real.exp_pos _).le) (point_pos (l.get i) v t τ)).trans m
  let z:=mark (R C) (R j.r) (R (diff Q s j))
  have u:0 ≤ z:=mark_nonneg _ _ _
  have y:=mul_le_mul_of_nonneg_left q (mul_nonneg (short_pos A h i) u)
  refine le_trans (le_of_eq ?_) (le_trans y ?_)
  · simp only [scalarFee,Spot.mesh,panel,shortened,z,j]
    ring
  have T₁:=cell_bound Q C s j (fees T t v τ j)
  have U₁:=erased_height A h k i
  have B:0 ≤ R (fees T t v τ j)*z / R (reachCap Q s j) :=
    div_nonneg (mul_nonneg (R_nonneg _) u) (R_nonneg _)
  refine le_trans (le_of_eq ?_) (mul_le_mul U₁ T₁ B (R_nonneg _))
  have p₀:R (reachCap Q s j) ≠ 0:=(R_pos.mpr (show 0 < reachCap Q s j from Nat.succ_pos _)).ne'
  change shortened T Q s l i*z*R (fees T t v τ j) =
    shortened T Q s l i*R (reachCap Q s j) * (R (fees T t v τ j)*z/R (reachCap Q s j))
  field_simp
end Quant
end High
end Tang
end
section
namespace Tang
open Tang.Schur Tang.Path
namespace High
variable {n m:ℕ} {p:ℂ[X]} {F g:ℂ → ℂ} {u v q r d l h Y:ℝ}
open Tang.FP
namespace Quant
open Tang.High.Cardinal Tang.DiskPair
def raw:List Spot → ℕ
  | [] => 1
  | i::l => i.r*raw l
def expo (T E:ℕ):=mu T (unit 32780545+E)
def lightRing (T E:ℕ):=decide (expo T E ≤ M*2^15)
def outer (T E:ℕ) (l:List Spot) :=
  (3001*eu (expo T E)*(raw l)^2)/(1000*(T^l.length)^2)+1
def rent (T E Q:ℕ) (s:Screen) (l:List Spot) :=
  (T*outer T E l*tag (turnTotal T Q s l) T s.y)/(T-s.H)^2+1
lemma product_eq {T:ℕ} (l:List Spot) :
    (∏ i:Fin l.length,(R (l.get i).r/R T)^2) =
      ((raw l:ℝ)/((T:ℝ)^l.length))^2:=by
  induction l with
  | nil => simp [raw]
  | cons i l ih =>
    simp only [List.length_cons,Fin.prod_univ_succ,List.get_cons_zero,
      show ∀ k:Fin l.length,(i::l).get k.succ = l.get k from fun _ => rfl,
      raw,Nat.cast_mul,ih,pow_succ (T:ℝ)]
    rw [R,R,div_div_div_cancel_right₀ MR_pos.ne']
    simp only [div_eq_mul_inv,mul_inv_rev]
    ring
variable {T E:ℕ}
lemma expo_up (h:lightRing T E = true) :
    Real.exp (R T*(Sector.base+R E)) ≤ R (eu (expo T E)):=by
  refine (Real.exp_le_exp.mpr (factor_up T (add_up ?_ le_rfl))).trans (R_eu (of_decide_eq_true h))
  norm_num [Sector.base,Sector.coeff,unit_eq]
lemma outer_bound (p:0 < T) (h:lightRing T E = true) (l:List Spot) :
    3.001*Real.exp (R T*(Sector.base+R E)) * (∏ i:Fin l.length,(R (l.get i).r/R T)^2) ≤
      R (outer T E l):=by
  rw [product_eq]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (expo_up h)
    (by norm_num:(0:ℝ) ≤ 3.001)) (sq_nonneg _)).trans ?_
  have k:0 < 1000*(T^l.length)^2:=by positivity
  refine le_trans (le_of_eq ?_) (R_ceil _ k)
  simp only [R]
  push_cast
  have:=MR_pos
  field_simp
  ring
end Quant
end High
end Tang
end
section
namespace Tang
open Tang.Schur Tang.Path
namespace High
variable {n m:ℕ} {p:ℂ[X]} {F g:ℂ → ℂ} {u v q r d l h Y:ℝ}
open Tang.FP
namespace Quant
open Tang.High.Cardinal Tang.DiskPair
variable {T E Q:ℕ} {s:Screen} {l:List Spot}
lemma rent_math {x y:ℕ} (h:s.H < T) :
    R T*(R x/(R T-R s.H)^2)*R y ≤ R (T*x*y/(T-s.H)^2+1):=by
  refine le_trans (le_of_eq ?_) (R_ceil _ (pow_pos (Nat.sub_pos_of_lt h) 2))
  rw [← R_sub h.le]
  simp only [R,Nat.cast_pow,Nat.cast_mul]
  have:=MR_pos
  field_simp
lemma ring_bound (A:Spot.Admissible T l (R Q)) (h:acceptedScreen T s l = true)
    (k:light T s = true) (e:lightRing T E = true) :
    ringFee (R T) (R E) (Spot.mesh T l).r (Spot.mesh T l).Y (panel Q s l)
      (R (turnTotal T Q s l)) ≤ R (common T Q s l) * R (rent T E Q s l):=by
  have b:s.H < T:=of_decide_eq_true (Bool.and_eq_true _ _ |>.mp h).1
  have j:=mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (outer_bound A.positive e l) (sq_nonneg (R T-R s.H)))
    (R_nonneg T)
  have d:=mul_le_mul j (tag_up (turnTotal T Q s l) T s.y)
    (mark_nonneg _ _ _)
    (mul_nonneg (R_nonneg _) (div_nonneg (R_nonneg _) (sq_nonneg _)))
  have y:=d.trans (rent_math (x:=outer T E l) (y:=tag (turnTotal T Q s l) T s.y) b)
  have u:=full_height A h k
  have q₁:0 ≤ 3.001*Real.exp (R T*(Sector.base+R E)) *
      (∏ i:Fin l.length,(R (l.get i).r/R T)^2):=by positivity
  refine le_trans (le_of_eq ?_) (mul_le_mul u y
    (mul_nonneg (mul_nonneg (R_nonneg _) (div_nonneg q₁ (sq_nonneg _)))
      (mark_nonneg _ _ _)) (R_nonneg _))
  unfold ringFee
  simp only [Spot.mesh,panel]
  ring
end Quant
end High
end Tang
end
section
namespace Tang
open Tang.Schur Tang.Path
namespace High
variable {n m:ℕ} {p:ℂ[X]} {F g:ℂ → ℂ} {u v q r d l h Y:ℝ}
open Tang.FP
namespace Quant
open Tang.High.Cardinal Tang.DiskPair
def join (f:Spot → Tick → Bool):List Spot → List Tick → Bool
  | [],[] => true
  | i::l,t::ts => f i t && join f l ts
  | _,_ => false
def joined (f:Spot → Tick → ℕ):List Spot → List Tick → ℕ
  | i::l,t::ts => f i t + joined f l ts
  | _,_ => 0
def atTime:List Tick → ℕ → Tick
  | [],_ => ⟨0,0,0,0⟩
  | t::_,0 => t
  | _::l,i+1 => atTime l i
noncomputable def timesOf (l:List Spot) (t:List Tick) (i:Fin l.length) :=
  R (atTime t i).v
variable {l:List Spot} {t:List Tick} {f:Spot → Tick → Bool}
    (hJoin:join f l t = true)
include hJoin
lemma atIndex:∀ i:Fin l.length,f (l.get i) (atTime t i) = true:=by
  have h:=hJoin
  clear hJoin
  induction l generalizing t with
  | nil => exact fun i => Fin.elim0 i
  | cons i l ih =>
    cases t with
    | nil => simp [join] at h
    | cons j t =>
      rw [join,Bool.and_eq_true] at h
      intro k
      exact Fin.cases h.1 (fun k => ih h.2 k) k
lemma sumAt (g:Spot → Tick → ℕ) :
    (∑ i:Fin l.length,R (g (l.get i) (atTime t i))) = R (joined g l t):=by
  have h:=hJoin
  clear hJoin
  induction l generalizing t with
  | nil => cases t <;> simp [joined]
  | cons i l ih =>
    cases t with
    | nil => simp [join] at h
    | cons j t =>
      rw [join,Bool.and_eq_true] at h
      simp only [List.length_cons,Fin.sum_univ_succ,joined,R_add]
      exact congrArg (R (g i j)+·) (ih h.2)
end Quant
end High
end Tang
end
end
section
/- # From individual residue witnesses to a bound for the full scalar bill -/
open Set MeasureTheory MeasureTheory.Measure Polynomial ENNReal Metric Filter Topology Erdos1044
open scoped Real
namespace Tang
open Tang.Schur Tang.Path
namespace High
variable {n m:ℕ} {p:ℂ[X]} {F g:ℂ → ℂ} {u v q r d l h Y:ℝ}
open Tang.FP
namespace Quant
open Tang.High.Cardinal Tang.DiskPair
def item (T Q ψ t:ℕ) (s:Screen) (l:List Spot) (i:Spot) (v:Tick) :=
  cell Q (turnTotal T Q s l) s i (fees T t v.v (tiltAt T Q ψ s l i) i)
def due (T Q E ψ t:ℕ) (s:Screen) (l:List Spot) (vs:List Tick) :=
  mu (common T Q s l)
    (rent T E Q s l + joined (item T Q ψ t s l) l vs)
def localTest (T t:ℕ) (i:Spot) (v:Tick):=safe T t v.v i
def pass (T:ℕ) (s:Screen) (l:List Spot) :=
  acceptedScreen T s l && separated s l && light T s
variable {T Q E ψ t:ℕ} {s:Screen} {l:List Spot} {vs:List Tick}
lemma score_bound (A:Spot.Admissible T l (R Q)) (e:lightRing T E = true)
    (h:pass T s l = true) (k:join (localTest T t) l vs = true) :
    (Spot.mesh T l).score (panel Q s l) (R (turnTotal T Q s l)) (R E)
      (penalties T Q ψ s l) (timesOf l vs) (fadeCap (R t)) ≤ R (due T Q E ψ t s l vs):=by
  simp only [pass,Bool.and_eq_true] at h
  obtain ⟨⟨j,_⟩,a⟩:=h
  rw [Mesh.score,bill,due]
  refine le_trans ?_ (R_mu _ _)
  rw [R_add,mul_add,← sumAt k,Finset.mul_sum]
  refine add_le_add (ring_bound A j a e) (Finset.sum_le_sum ?_)
  intro i _
  exact individual (C:=turnTotal T Q s l) (τ:=tiltAt T Q ψ s l (l.get i)) A j a i
    (show safe T t (atTime vs i).v (l.get i) = true from atIndex k i)
end Quant
end High
end Tang
end
section
open Set MeasureTheory MeasureTheory.Measure Polynomial ENNReal Metric Filter Topology Erdos1044
open scoped Real
section
namespace Tang
open Tang.Schur Tang.Path
namespace High
variable {n m:ℕ} {p:ℂ[X]} {F g:ℂ → ℂ} {u v q r d l h Y:ℝ}
open Tang.FP
namespace Quant
open Tang.High.Cardinal Tang.DiskPair
structure Packet where
  h:ℕ
  q:ℕ
  Q:ℕ
  k:ℕ
  m:ℕ
  Z:ℕ
  psi:ℕ
structure Bounds (J:Mirror.Data n p F g) (B:Packet):Prop where
  large:100 ≤ n
  h:kappa n g-angular n g ≤ R B.h
  q:angular n g ≤ R B.q
  Q:2*lineSq (oddPart g) ≤ R B.Q
  k:R B.k ≤ kappa n g
  mean:|Mean.baseMean n g| ≤ R B.m
  endw:Mean.avg (Mean.endw n) (x n g) ≤ R B.Z
  psi:|J.β.arg| ≤ R B.psi
  gamma:‖Mirror.initial g‖ ≤ 2
variable {J:Mirror.Data n p F g} {B:Packet} {a:ℕ}
lemma Bounds.frame (D:Bounds J B) (h:R a ≤ (g 0).re) :
    Frame n g (R B.h) (R B.m) (R B.Z) (R a-R B.m) (R a) :=
  ⟨D.h,h,sub_le_sub h ((le_abs_self _).trans D.mean),D.endw,D.mean⟩
lemma Bounds.impossible (D:Bounds J B) (h:R a ≤ (g 0).re)
    (c:R B.m < R a) (w:0.03019634*R B.h < (R a-R B.m)^2):False:=by
  have t:=Mean.μLower J.S
  have k:=(le_abs_self _).trans D.mean
  have v:R a-R B.m ≤ √(Mean.H n g*Mean.M2 n):=by linarith
  have y:=(mul_le_mul_of_nonneg_left (jBound D.large) (Mean.Hpos J.S).le).trans
    (mul_le_mul_of_nonneg_right (frame_charge J.S D.h) (by norm_num))
  have e:=pow_le_pow_left₀ (sub_nonneg.mpr c.le) v 2
  have m:0 ≤ Mean.M2 n:=(sq_nonneg _).trans (Mean.normJ J.S.high)
  rw [Real.sq_sqrt (mul_nonneg (Mean.Hpos J.S).le m)] at e
  linarith
lemma end_bound (S:Spin n p F g) (hn:100 ≤ n)
    (q:2*lineSq (oddPart g) ≤ R B.Q) (z:1+R B.Q/200 ≤ R B.Z^2) :
    Mean.avg (Mean.endw n) (x n g) ≤ R B.Z:=by
  refine (Mean.endUpper S).trans (Real.sqrt_le_iff.mpr ⟨R_nonneg _,?_⟩)
  have t:=div_le_div₀ (R_nonneg _) q (by norm_num:(0:ℝ)<200)
    (by linarith [high hn]:(200:ℝ) ≤ 2*n)
  rw [mul_div_mul_left _ _ (by norm_num:(2:ℝ) ≠ 0)] at t
  linarith
end Quant
end High
end Tang
end
section
namespace Tang
open Tang.Schur Tang.Path
namespace High
variable {n m:ℕ} {p:ℂ[X]} {F g:ℂ → ℂ} {u v q r d l h Y:ℝ}
open Tang.FP
namespace Quant
open Tang.High.Cardinal Tang.DiskPair
def region (B:Packet) (T E h q a b e:ℕ) :=
  decide (B.h ≤ unit h) && decide (B.Q ≤ unit q) && decide (a*M ≤ T) &&
    decide (T ≤ b*M) && decide (E = unit e)
def zone (B:Packet) (T E:ℕ) :=
  region B T E 45000000 66010000 74 133 1160000 ||
  region B T E 45000000 66010000 100 168 650000 ||
  region B T E 25000000 25010000 78 197 320000 ||
  region B T E 8000000 8001000 105 282 180000 ||
  region B T E 1200000 1200200 200 450 180000
variable {J:Mirror.Data n p F g} {B:Packet} {T E:ℕ}
lemma region_ok {h q a b e:ℕ} {L d s:ℝ} (D:Bounds J B)
    (h₀:Sector.Zone (R (unit h)) (R (unit q)) L (R (a*M)) (R (b*M)) d s (R (unit e)))
    (k:region B T E h q a b e = true):Mesh.Shell n g (R T) (R E):=by
  simp only [region,Bool.and_eq_true,decide_eq_true_eq] at k
  obtain ⟨⟨⟨⟨x,y⟩,u⟩,v⟩,rfl⟩:=k
  exact ⟨_,_,_,_,_,_,_,h₀,D.h.trans (R_le.mpr x),D.Q.trans (R_le.mpr y),
    R_le.mpr u,R_le.mpr v⟩
lemma zone_ok (D:Bounds J B) (k:zone B T E = true) :
    Mesh.Shell n g (R T) (R E):=by
  simp only [zone,Bool.or_eq_true] at k
  rcases k with (((k|k)|k)|k)|k
  · exact region_ok D (by convert Sector.zone0 using 1 <;> norm_num [unit_eq,R_mul_M]) k
  · exact region_ok D (by convert Sector.zone1 using 1 <;> norm_num [unit_eq,R_mul_M]) k
  · exact region_ok D (by convert Sector.zone2 using 1 <;> norm_num [unit_eq,R_mul_M]) k
  · exact region_ok D (by convert Sector.zone3 using 1 <;> norm_num [unit_eq,R_mul_M]) k
  · exact region_ok D (by convert Sector.zone4 using 1 <;> norm_num [unit_eq,R_mul_M]) k
end Quant
end High
end Tang
end
section
namespace Tang
open Tang.Schur Tang.Path
namespace High
variable {n m:ℕ} {p:ℂ[X]} {F g:ℂ → ℂ} {u v q r d l h Y:ℝ}
open Tang.FP
namespace Quant
open Tang.High.Cardinal Tang.DiskPair
structure Stage where
  T:ℕ
  E:ℕ
  l:List Spot
  ts:List Tick
  t:Tick
namespace Stage
def tickOK (B:Packet) (a:ℕ) (i:Spot) (v:Tick) :=
  permitTick B.h B.m B.Z a (i.r-i.d) v
def valid (S:Stage) (B:Packet) (a:ℕ) :=
  zone B S.T S.E && lightRing S.T S.E && meshCheck S.T B.Q S.l &&
  join (tickOK B a) S.l S.ts &&
  permitTick B.h B.m B.Z a (400*M) S.t && decide (S.t.v ≤ 400*M) &&
  join (localTest S.T S.t.v) S.l S.ts
def value (S:Stage) (B:Packet) (s:Screen) :=
  due S.T B.Q S.E B.psi S.t.v s S.l S.ts
noncomputable def ready (S:Stage) (n:ℕ) (g:ℂ → ℂ) (B:Packet):Prop :=
  Mesh.Valid (Spot.mesh S.T S.l) n g (R B.Q) (R S.E) (timesOf S.l S.ts) (R S.t.v)
    (fadeCap (R S.t.v))
variable {J:Mirror.Data n p F g} {B:Packet} {a:ℕ} {S:Stage}
lemma accepted (D:Bounds J B) (x:R a ≤ (g 0).re) (h:S.valid B a = true) :
    S.ready n g B ∧ Spot.Admissible S.T S.l (R B.Q) ∧ lightRing S.T S.E = true ∧
      join (localTest S.T S.t.v) S.l S.ts = true:=by
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨b,e⟩,m⟩,t⟩,u⟩,v⟩,q⟩:=h
  have w:=meshChecked m
  have r:=D.frame x
  have k:=delayed J.S D.large r u
  have j:=R_le.mpr v
  rw [R_mul_M,Nat.cast_ofNat] at k j
  refine ⟨⟨D.large,D.Q,w.prepared,zone_ok D b,?_,k,j,le_rfl⟩,w,e,q⟩
  intro i
  have l:=delayed J.S D.large r (show permitTick B.h B.m B.Z a
    ((S.l.get i).r-(S.l.get i).d) (atTime S.ts i) = true from atIndex t i)
  have d:=w.high _ (List.get_mem S.l i)
  rw [R_sub (R_le.mp (show R (S.l.get i).d ≤ R (S.l.get i).r by linarith))] at l
  exact l
end Stage
end Quant
end High
end Tang
end
section
namespace Tang
open Tang.Schur Tang.Path
namespace High
variable {n m:ℕ} {p:ℂ[X]} {F g:ℂ → ℂ} {u v q r d l h Y:ℝ}
open Tang.FP
namespace Quant
open Tang.High.Cardinal Tang.DiskPair
def zero:Screen:=⟨0,0,0,0⟩
def raise (b:ℕ):=sd2 (qd M (M+b))-10^20
def advance (B:Packet) (a:ℕ) (S:Stage):=max a (raise (S.value B zero))
def permits (B:Packet) (a:ℕ) (S:Stage) :=
  S.valid B a && pass S.T zero S.l && decide (S.value B zero ≤ M)
lemma subtract_lower {a b:ℕ} {x:ℝ} (h:0 ≤ x) (e:R a - R b ≤ x) :
    R (a-b) ≤ x:=by
  rcases le_total a b with y|y
  · rw [Nat.sub_eq_zero_of_le y,R_zero];exact h
  rw [R_sub y];exact e
lemma raised {b:ℕ} {x:ℝ} (h:0 ≤ x)
    (k:√(1/(1+R b))-1/10^10 ≤ x):R (raise b) ≤ x:=by
  have q:=R_qd M (Nat.add_pos_left M_pos b)
  rw [R_add,R_M] at q
  have r:=(R_sd2 _).trans (Real.sqrt_le_sqrt q)
  exact subtract_lower h (by
    rw [show R (10^20) = 1/10^10 by norm_num [R,M]]
    exact (sub_le_sub_right r _).trans k)
variable {J:Mirror.Data n p F g} {B:Packet} {a:ℕ} {S:Stage}
lemma derivative (D:Bounds J B) (x:R a ≤ (g 0).re)
    (s:S.valid B a = true) (k:pass S.T zero S.l = true) :
    PairInterp.target n J.body 0 ≤ R (S.value B zero):=by
  obtain ⟨t,j,e,u⟩:=Stage.accepted D x s
  have h:=score_bound (ψ:=B.psi) j e k u
  simp only [pass,Bool.and_eq_true] at k
  unfold Stage.ready at t
  exact t.origin J D.psi (gated j k.1.1 k.1.2)
    R_zero R_zero (R_nonneg _) (R_nonneg _) h
lemma advance_ok (D:Bounds J B) (x:R a ≤ (g 0).re) (c:permits B a S = true) :
    R (advance B a S) ≤ (g 0).re:=by
  simp only [permits,Bool.and_eq_true,decide_eq_true_eq] at c
  have h:=derivative D x c.1.1 c.1.2
  have b:=boost J D.large D.gamma (le_refl 2) h
    ⟨R_nonneg _,(R_le.mpr c.2).trans_eq R_M⟩
  rw [advance,(show Monotone R from fun _ _ l => R_le.mpr l).map_max]
  exact max_le x (raised J.S.initial b)
end Quant
end High
end Tang
end
section
namespace Tang
open Tang.Schur Tang.Path
namespace High
variable {n m:ℕ} {p:ℂ[X]} {F g:ℂ → ℂ} {u v q r d l h Y:ℝ}
open Tang.FP
namespace Quant
open Tang.High.Cardinal Tang.DiskPair
namespace Stage
def debit (ψ y:ℕ):=(2*ψ+y)^2/(8*M)+1
def margin (ψ y:ℕ):=M - debit ψ y
def fee (S:Stage) (B:Packet) (s:Screen) :=
  qu (S.value B s) (margin B.psi s.y)
def tile (S:Stage) (B:Packet) (s:Screen) :=
  pass S.T s S.l && light100 s.h && checkHeight (arc B.Q s.h) (s.y^2) &&
  decide (s.h^2+s.y^2 ≤ s.H^2) && decide (unit 1000000 ≤ margin B.psi s.y)
lemma margin_pos {ψ y:ℕ} (h:unit 1000000 ≤ margin ψ y) :
    0.01 ≤ R (margin ψ y):=le_trans (by norm_num [unit_eq]) (R_le.mpr h)
lemma margin_up {ψ y:ℕ} (h:unit 1000000 ≤ margin ψ y) :
    R (margin ψ y) ≤ 1-(R ψ + R y/2)^2/2:=by
  have k:debit ψ y ≤ M:=by
    have q:0 < unit 1000000:=by norm_num [unit]
    unfold margin at h
    omega
  rw [margin,R_sub k,R_M]
  apply sub_le_sub_left
  refine le_trans (le_of_eq ?_) (R_ceil _ (Nat.mul_pos (by decide:0 < 8) M_pos))
  simp only [R]
  push_cast
  have:=MR_pos
  field_simp
  ring
variable {S:Stage} {B:Packet} {s:Screen}
lemma dims (e:S.tile B s = true) :
    pass S.T s S.l = true ∧ vertical (R B.Q) (R s.h) (R s.y) ∧
      (R s.h)^2+(R s.y)^2 ≤ (R s.H)^2 ∧ unit 1000000 ≤ margin B.psi s.y:=by
  simp only [tile,Bool.and_eq_true,decide_eq_true_eq] at e
  obtain ⟨⟨⟨⟨a,b⟩,c⟩,d⟩,f⟩:=e
  refine ⟨a,vertical_check b c,?_,f⟩
  simp only [R]
  have:=MR_pos
  field_simp
  exact_mod_cast d
end Stage
end Quant
end High
end Tang
end
section
namespace Tang
open Tang.Schur Tang.Path
namespace High
variable {n m:ℕ} {p:ℂ[X]} {F g:ℂ → ℂ} {u v q r d l h Y:ℝ}
open Tang.FP
namespace Quant
open Tang.High.Cardinal Tang.DiskPair
namespace Stage
variable {S:Stage} {B:Packet} {s:Screen} {J:Mirror.Data n p F g} {a:ℕ} {x y:ℝ}
noncomputable def covers (S:Stage) (B:Packet) (x y:ℝ):Prop :=
  Mesh.Sheet (Spot.mesh S.T S.l) (R B.Q) (R B.psi) (R S.E) (fadeCap (R S.t.v))
    (timesOf S.l S.ts) x 0.01 y
lemma sheet (D:Bounds J B) (a₀:R a ≤ (g 0).re)
    (h:S.valid B a = true) (e:S.tile B s = true)
    (v:x ∈ Icc (R s.l) (R s.h)) (c:R (S.fee B s) ≤ y) :
    S.covers B x y:=by
  obtain ⟨_,A,l,j⟩:=accepted D a₀ h
  obtain ⟨p,k,q,w⟩:=dims e
  have f:=score_bound (ψ:=B.psi) A l p j
  simp only [pass,Bool.and_eq_true] at p
  have m:=margin_pos w
  have r:=margin_up w
  refine ⟨panel B.Q s S.l,_,_,gated A p.1.1 p.1.2,v,R_nonneg _,R_nonneg _,k,q,
    m.trans r,f.trans ?_⟩
  have d:=lt_of_lt_of_le (by norm_num:(0:ℝ) < 0.01) m
  have u:=(R_qu (S.value B s) (R_pos.mp d)).trans c
  rw [div_le_iff₀ d,mul_comm] at u
  exact u.trans (mul_le_mul_of_nonneg_right r ((R_nonneg _).trans c))
end Stage
end Quant
end High
end Tang
end
section
namespace Tang
open Tang.Schur Tang.Path
namespace High
variable {n m:ℕ} {p:ℂ[X]} {F g:ℂ → ℂ} {u v q r d l h Y:ℝ}
open Tang.FP
namespace Quant
open Tang.High.Cardinal Tang.DiskPair
open Tang.ArcIntegral
def interval (x L:ℕ):=decide (0 < x) && decide (x < L)
noncomputable def pairSchedule (x L a b:ℕ) (p:interval x L = true):Schedule 2 (R L) where
  knots:=![0,R x]
  jumps:=![R a,R b]
  domain:=by
    simp only [interval,Bool.and_eq_true,decide_eq_true_eq] at p
    have l:=R_pos.mpr p.1
    have u:=R_lt.mpr p.2
    intro i
    fin_cases i
    · exact ⟨le_rfl,l.trans u⟩
    exact ⟨l.le,u⟩
  positive:=by
    intro i
    fin_cases i
    · exact R_nonneg _
    exact R_nonneg _
variable {x L a b:ℕ} {p₀:interval x L = true}
lemma schedule_value (hv:0 < v) :
    (pairSchedule x L a b p₀).value v = R a + if R x < v then R b else 0:=by
  rw [Schedule.value,Fin.sum_univ_two]
  simp [pairSchedule,hv]
lemma schedule_cost :
    finalCost (pairSchedule x L a b p₀) =
      R a*π+R b*top (R x)+(R a+R b)*(R L*Real.exp (R L/2)*half (R L)-ArcIntegral.bottom (R L))+
        half (R L)+0.0132*(R a+R b):=by
  simp [finalCost,Schedule.amount,Schedule.total,Fin.sum_univ_two,pairSchedule,top]
end Quant
end High
end Tang
end
section
namespace Tang
open Tang.Schur Tang.Path
namespace High
variable {n m:ℕ} {p:ℂ[X]} {F g:ℂ → ℂ} {u v q r d l h Y:ℝ}
open Tang.FP
namespace Quant
open Tang.High.Cardinal Tang.DiskPair
open Tang.ArcIntegral
def sideHi (x:ℕ):=qu M (ed0 (x/2))
def topExp (x:ℕ):=eu (x/2+1)
def denLo (x:ℕ):=sd2 (M-qu M (ed0 x))
def sideLo (x:ℕ):=qd M (topExp x)
def halfHi (x:ℕ):=qu M (denLo x) - M
def priceOK (x:ℕ) :=
  decide (0 < ed0 (x/2)) && decide (0 < ed0 x) && decide (qu M (ed0 x) ≤ M) &&
    decide (0 < denLo x) && decide (x/2+1 ≤ M*2^15)
lemma exp_top {x:ℕ} (h:x/2+1 ≤ M*2^15) :
    Real.exp (R x/2) ≤ R (topExp x):=by
  refine (Real.exp_le_exp.mpr ?_).trans (R_eu h)
  exact_mod_cast R_ceil x (by norm_num:0 < 2)
variable {x:ℕ} (h₀:priceOK x = true)
include h₀
lemma unpack:0 < ed0 (x/2) ∧ 0 < ed0 x ∧ qu M (ed0 x) ≤ M ∧ 0 < denLo x ∧
    x/2+1 ≤ M*2^15:=by simpa [priceOK,and_assoc] using h₀
lemma upper_side:side (R x) ≤ R (sideHi x):=by
  rw [side,neg_div]
  have p:=(unpack h₀).1
  refine (ed_neg p (by exact_mod_cast R_floor x (by norm_num:0 < 2))).trans ?_
  simpa only [sideHi,R_M,one_div] using R_qu M p
lemma lower_side:R (sideLo x) ≤ side (R x):=by
  have m:=exp_top (unpack h₀).2.2.2.2
  have d:=(Real.exp_pos _).trans_le m
  rw [side,neg_div,Real.exp_neg,← one_div]
  exact (R_qd M (R_pos.mp d)).trans (by
    rw [R_M];exact one_div_le_one_div_of_le (Real.exp_pos _) m)
lemma lower_den:R (denLo x) ≤ den (R x):=by
  obtain ⟨_,p,k,_⟩:=unpack h₀
  have a:=(ed_neg p le_rfl).trans
    (show (R (ed0 x))⁻¹ ≤ R (qu M (ed0 x)) by simpa only [R_M,one_div] using R_qu M p)
  apply (R_sd2 _).trans (Real.sqrt_le_sqrt ?_)
  rw [R_sub k,R_M,Path.t]
  exact sub_le_sub_left a _
lemma upper_half (p:0 < x):half (R x) ≤ R (halfHi x):=by
  rw [half_eq (R_pos.mpr p),halfHi]
  exact sub_up (div_up R_M.ge (unpack h₀).2.2.2.1 (lower_den h₀)) R_M.le
end Quant
end High
end Tang
end
section
namespace Tang
open Tang.Schur Tang.Path
namespace High
variable {n m:ℕ} {p:ℂ[X]} {F g:ℂ → ℂ} {u v q r d l h Y:ℝ}
open Tang.FP
namespace Quant
open Tang.High.Cardinal Tang.DiskPair
open Tang.ArcIntegral
def piBound:=unit 314159300
def topHi (x:ℕ):=min piBound (qu (mu (x+2*M) (sideHi x)) (denLo x))
def bottomLo (L:ℕ):=md (L+2*M) (sideLo L)
def above (L:ℕ):=mu (mu L (topExp L)) (halfHi L)
lemma pi_le:π ≤ R piBound:=by
  rw [piBound,unit_eq]
  norm_num
  linarith [Real.pi_lt_d6]
variable {x:ℕ} (h₀:priceOK x = true)
include h₀
lemma top_bound (p:0 < x):top (R x) ≤ R (topHi x):=by
  have m:Monotone R:=fun _ _ h => R_le.mpr h
  have e:R (x+2*M) = R x + 2:=by rw [R_add,R_mul_M,Nat.cast_ofNat]
  rw [top,ite_eq_right (R_pos.mpr p).ne',topHi,m.map_min]
  refine min_le_min pi_le (div_up ?_ (unpack h₀).2.2.2.1 (lower_den h₀))
  rw [← e]
  exact factor_up _ (upper_side h₀)
lemma bottom_bound:R (bottomLo x) ≤ ArcIntegral.bottom (R x):=by
  have q:=pos_down (x+2*M) (lower_side h₀)
  rw [R_add,R_mul_M,Nat.cast_ofNat] at q
  exact q
lemma above_bound (p:0 < x) :
    R x*Real.exp (R x/2)*half (R x) ≤ R (above x) :=
  mul_up (mul_nonneg (R_nonneg _) (Real.exp_pos _).le)
    (factor_up x (exp_top (unpack h₀).2.2.2.2)) (upper_half h₀ p)
end Quant
end High
end Tang
end
section
namespace Tang
open Tang.Schur Tang.Path
namespace High
variable {n m:ℕ} {p:ℂ[X]} {F g:ℂ → ℂ} {u v q r d l h Y:ℝ}
open Tang.FP
namespace Quant
open Tang.High.Cardinal Tang.DiskPair
def total (x L a b:ℕ) :=
  mu a piBound + mu b (topHi x) + mu (a+b) (above L+unit 1320000) +
    halfHi L - md (a+b) (bottomLo L)
variable {x L a b:ℕ}
lemma total_bound (p:interval x L = true) (xok:priceOK x = true)
    (lok:priceOK L = true) :
    finalCost (pairSchedule x L a b p) ≤ R (total x L a b):=by
  have u:0 < x ∧ x < L:=by simpa [interval] using p
  have y:=u.1.trans u.2
  have k:(0.0132:ℝ) ≤ R (unit 1320000):=by norm_num [unit_eq]
  have e:=sub_up (add_up (add_up (add_up (factor_up a pi_le)
    (factor_up b (top_bound xok u.1)))
      (factor_up (a+b) (add_up (above_bound lok y) k))) (upper_half lok y))
      (pos_down (a+b) (bottom_bound lok))
  rw [R_add a b] at e
  rw [schedule_cost]
  exact le_trans (le_of_eq (by ring)) e
def beaten (x L a b k:ℕ) :=
  decide (mu (total x L a b) (unit 101400000)+10^21 < k)
lemma beaten_real {k:ℕ} (b₀:beaten x L a b k = true) :
    1.014*R (total x L a b)+1/10^9 < R k:=by
  refine lt_of_le_of_lt ?_ (R_lt.mpr (show _ < k from of_decide_eq_true b₀))
  rw [mul_comm]
  apply add_up
  · exact factor_up _ (by norm_num [unit_eq])
  norm_num [R,M]
end Quant
end High
end Tang
end
section
namespace Tang
open Tang.Schur Tang.Path
namespace High
variable {n m:ℕ} {p:ℂ[X]} {F g:ℂ → ℂ} {u v q r d l h Y:ℝ}
open Tang.FP
namespace Quant
open Tang.High.Cardinal Tang.DiskPair
structure Ending where
  x:ℕ
  L:ℕ
  left:Screen
  right:Screen
namespace Ending
def edges (Y:Ending) :=
  interval Y.x Y.L && decide (M ≤ Y.L) && decide (Y.L ≤ 100*M) &&
  decide (Y.left.l = 0) && decide (Y.x ≤ Y.left.h) &&
  decide (Y.right.l ≤ Y.x) && decide (Y.L ≤ Y.right.h) &&
  priceOK Y.x && priceOK Y.L
def check (Y:Ending) (B:Packet) (S:Stage) :=
  let a:=S.fee B Y.left
  let b:=S.fee B Y.right - a
  Y.edges && S.tile B Y.left && S.tile B Y.right && beaten Y.x Y.L a b B.k
variable {Y:Ending} {S:Stage} {B:Packet} {J:Mirror.Data n p F g} {a:ℕ}
lemma layout (u:Y.edges = true) :
    interval Y.x Y.L = true ∧ R Y.L ∈ Icc (1:ℝ) 100 ∧
      R Y.left.l = 0 ∧ R Y.x ≤ R Y.left.h ∧
      R Y.right.l ≤ R Y.x ∧ R Y.L ≤ R Y.right.h ∧
      priceOK Y.x = true ∧ priceOK Y.L = true:=by
  simp only [edges,Bool.and_eq_true,decide_eq_true_eq] at u
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨p,c⟩,h⟩,m⟩,d⟩,b⟩,w⟩,q⟩,t⟩:=u
  have i:=R_le.mpr h
  rw [R_mul_M,Nat.cast_ofNat] at i
  exact ⟨p,⟨R_M.symm.trans_le (R_le.mpr c),i⟩,by rw [m,R_zero],
    R_le.mpr d,R_le.mpr b,R_le.mpr w,q,t⟩
lemma screen_cover (D:Bounds J B) (h:R a ≤ (g 0).re)
    (u:S.valid B a = true) (v:Y.check B S = true)
    (p:interval Y.x Y.L = true) :
    ∀ t ∈ Ioc (0:ℝ) (R Y.L),
      S.covers B t ((pairSchedule Y.x Y.L (S.fee B Y.left)
        (S.fee B Y.right-S.fee B Y.left) p).value t):=by
  simp only [check,Bool.and_eq_true] at v
  obtain ⟨⟨⟨e,m⟩,r⟩,_⟩:=v
  obtain ⟨_,_,l,x,y,z,_⟩:=layout e
  intro t ht
  rw [schedule_value ht.1]
  rcases lt_or_ge (R Y.x) t with k|k
  · rw [ite_eq_left k]
    refine Stage.sheet D h u r ⟨y.trans k.le,ht.2.trans z⟩ ?_
    exact (sub_le_iff_le_add'.mp (R_sub_le _ _))
  rw [ite_eq_right (not_lt_of_ge k),add_zero]
  exact Stage.sheet D h u m ⟨l.trans_le ht.1.le,k.trans x⟩ le_rfl
end Ending
end Quant
end High
end Tang
end
section
namespace Tang
open Tang.Schur Tang.Path
namespace High
variable {n m:ℕ} {p:ℂ[X]} {F g:ℂ → ℂ} {u v q r d l h Y:ℝ}
open Tang.FP
namespace Quant
open Tang.High.Cardinal Tang.DiskPair
def closeable (B:Packet) (a:ℕ) :=
  decide (B.h ≤ unit 29000000) && decide (B.q ≤ unit 16000000) &&
  decide (unit 90000000 ≤ a)
def dismissed (B:Packet) (a:ℕ) :=
  decide (B.m < a) && decide (B.h*unit 3019634 < (a-B.m)^2)
variable {Y:Ending} {S:Stage} {B:Packet} {J:Mirror.Data n p F g} {a:ℕ}
lemma curtain_ok (D:Bounds J B) (h:R a ≤ (g 0).re)
    (u:closeable B a = true):Curtain n g:=by
  simp only [closeable,Bool.and_eq_true,decide_eq_true_eq] at u
  exact ⟨(D.h.trans (R_le.mpr u.1.1)).trans (by norm_num [unit_eq]),
    (D.q.trans (R_le.mpr u.1.2)).trans (by norm_num [unit_eq]),
    le_trans (by norm_num [unit_eq]) ((R_le.mpr u.2).trans h)⟩
lemma discharge (D:Bounds J B) (h:R a ≤ (g 0).re)
    (u:closeable B a = true) (w:S.valid B a = true) (v:Y.check B S = true):False:=by
  have l:=Ending.screen_cover D h w v
  simp only [Ending.check,Bool.and_eq_true] at v
  obtain ⟨⟨⟨e,_⟩,_⟩,b⟩:=v
  obtain ⟨k,m,_,_,_,_,x,d⟩:=Ending.layout e
  have t:=(Stage.accepted D h w).1
  unfold Stage.ready at t
  exact t.finish J D.psi (curtain_ok D h u) _ m (l k) (total_bound k x d)
    (R_nonneg _) ((beaten_real b).trans_le D.k)
lemma dismiss (D:Bounds J B) (h:R a ≤ (g 0).re) (v:dismissed B a = true):False:=by
  simp only [dismissed,Bool.and_eq_true,decide_eq_true_eq] at v
  apply D.impossible h (R_lt.mpr v.1)
  rw [← R_sub v.1.le,show (0.03019634:ℝ) = R (unit 3019634) by norm_num [unit_eq],mul_comm]
  simp only [R]
  have:=MR_pos
  field_simp
  exact_mod_cast v.2
end Quant
end High
end Tang
end
section
namespace Tang
open Tang.Schur Tang.Path
namespace High
variable {n m:ℕ} {p:ℂ[X]} {F g:ℂ → ℂ} {u v q r d l h Y:ℝ}
open Tang.FP
namespace Quant
open Tang.High.Cardinal Tang.DiskPair
def conclude (B:Packet) (a:ℕ):Option (Stage × Ending) → Bool
  | none => dismissed B a
  | some (S,Y) => closeable B a && S.valid B a && Y.check B S
def iterate (B:Packet) (goal:Option (Stage × Ending)):ℕ → List Stage → Bool
  | a,[] => conclude B a goal
  | a,S::w => permits B a S && iterate B goal (advance B a S) w
variable {J:Mirror.Data n p F g} {B:Packet} {a:ℕ}
lemma conclude_done (D:Bounds J B) (h:R a ≤ (g 0).re)
    {goal:Option (Stage × Ending)} (v:conclude B a goal = true):False:=by
  rcases goal with _|⟨S,Y⟩
  · exact dismiss D h v
  rw [conclude,Bool.and_eq_true,Bool.and_eq_true] at v
  exact discharge D h v.1.1 v.1.2 v.2
theorem iterate_done (D:Bounds J B) (h:R a ≤ (g 0).re)
    {goal:Option (Stage × Ending)} {w:List Stage} (v:iterate B goal a w = true):False:=by
  induction w generalizing a with
  | nil => exact conclude_done D h v
  | cons S w ih =>
    rw [iterate,Bool.and_eq_true] at v
    exact ih (advance_ok D h v.1) v.2
end Quant
end High
end Tang
end
section
namespace Tang
open Tang.Schur Tang.Path
namespace High
variable {n m:ℕ} {p:ℂ[X]} {F g:ℂ → ℂ} {u v q r d l h Y:ℝ}
open Tang.FP
namespace Quant
open Tang.High.Cardinal Tang.DiskPair
structure Block where
  h₀:ℕ
  h₁:ℕ
  a₀:ℕ
  a₁:ℕ
  t₀:ℕ
  t₁:ℕ
namespace Block
def root:Block:=⟨0,45000000,0,66000000,0,100000000⟩
noncomputable def grid (a:ℕ):=R (unit a)
structure Here (b:Block) (n:ℕ) (g:ℂ → ℂ):Prop where
  large:100 ≤ n
  gap:1/10^7 < kappa n g
  domain:Domain n g
  re:realCharge n g ∈ Icc (grid b.h₀) (grid b.h₁)
  im:angular n g ∈ Icc (grid b.a₀) (grid b.a₁)
  width:theta n g ∈ Icc (grid b.t₀) (grid b.t₁)
lemma start (S:Spin n p F g) (hn:100 ≤ n) (gap:1/10^7 < kappa n g) :
    root.Here n g:=by
  have h:=Numeric.domain S hn
  have m:=S.chargeUpper
  have u:=S.hardy.angularNN S.high
  have w:=theta_ok S hn
  refine ⟨hn,gap,h,?_,?_,?_⟩
  · norm_num [root,grid,unit_eq];exact ⟨(sub_pos.mpr m).le,by linarith [h.2.1]⟩
  · norm_num [root,grid,unit_eq];exact ⟨u,by linarith [h.1]⟩
  simpa [root,grid,unit_eq] using w
def prices (b:Block) (B:Packet) :=
  (decide (unit b.h₁ ≤ B.h) || decide (unit 71000000 ≤ B.h + unit b.a₀)) &&
  (decide (unit b.a₁ ≤ B.q) || decide (unit 71000000 ≤ B.q + unit b.h₀)) &&
  (decide (B.k ≤ unit 10) || decide (B.k ≤ unit b.h₀ + unit b.a₀))
variable {b:Block} {B:Packet}
lemma costs (H:Here b n g) (e:b.prices B = true) :
    kappa n g-angular n g ≤ R B.h ∧ angular n g ≤ R B.q ∧ R B.k ≤ kappa n g:=by
  simp only [prices,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at e
  obtain ⟨⟨h,a⟩,k⟩:=e
  have re:=H.re
  have im:=H.im
  unfold grid realCharge at re
  unfold grid at im
  have c:R (unit 71000000) = 0.71:=by norm_num [unit_eq]
  have m:=H.domain.2.2.1
  refine ⟨?_,?_,?_⟩
  · rcases h with x|x
    · exact re.2.trans (R_le.mpr x)
    have t:=R_le.mpr x
    rw [R_add,c] at t
    linarith [im.1]
  · rcases a with x|x
    · exact im.2.trans (R_le.mpr x)
    have t:=R_le.mpr x
    rw [R_add,c] at t
    linarith [re.1]
  rcases k with x|x
  · exact (R_le.mpr x).trans ((by norm_num [unit_eq]:R (unit 10) ≤ 1/10^7).trans H.gap.le)
  have t:=R_le.mpr x
  rw [R_add] at t
  linarith [re.1,im.1]
end Block
end Quant
end High
end Tang
end
section
namespace Tang
open Tang.Schur Tang.Path
namespace High
variable {n m:ℕ} {p:ℂ[X]} {F g:ℂ → ℂ} {u v q r d l h Y:ℝ}
open Tang.FP
namespace Quant
open Tang.High.Cardinal Tang.DiskPair
open Tang.FP.Frac
structure Seed where
  B:Packet
  A:ℕ
  G:ℕ
  X:ℕ
namespace Seed
def geometry (b:Block) (S:Seed):Frac :=
  fixed S.B.q*(1-fixed (unit b.t₀)/3)
def depth (b:Block) (S:Seed):Frac :=
  100025*fixed S.B.q*fixed (unit b.t₁)/400000
def basis (S:Seed) (b:Block) :=
  let q:=geometry b S
  let B:=S.B
  b.prices B && q.test (1406/1000) && (10001*q/10000).test (fixed B.Q) &&
    (1406/1000:Frac).test (fixed B.k+1406*(fixed B.m)^2/1000) &&
    (1+fixed B.Q/200).test ((fixed B.Z)^2) &&
    (fixed S.G).test 2 && Numeric.gammaCheck q (fixed S.G) (fixed S.X)
def head (S:Seed) (b:Block) :=
  let j:=depth b S
  let u:=fixed S.G*j
  let d:=fixed S.B.psi - 1/10^12
  (fixed S.G*((fixed S.A)^2+j)).test 1 && u.lt 1 &&
    (0:Frac).test d && (4*u).test (d^2*(1-u))
variable {S:Seed} {b:Block} {J:Mirror.Data n p F g}
structure Setup (J:Mirror.Data n p F g) (S:Seed) (b:Block):Prop where
  real:kappa n g-angular n g ≤ R S.B.h
  imag:angular n g ≤ R S.B.q
  line:2*lineSq (oddPart g) ≤ R S.B.Q
  k:R S.B.k ≤ kappa n g
  mean:|Mean.baseMean n g| ≤ R S.B.m
  endw:Mean.avg (Mean.endw n) (x n g) ≤ R S.B.Z
  gamma:‖Mirror.initial g‖ ≤ R S.G
  limit:R S.G ≤ 2
  angle:(g 0).im^2 ≤ (depth b S).val
lemma prepare (J:Mirror.Data n p F g) (h:b.Here n g) (c:S.basis b = true) :
    Setup J S b:=by
  simp only [basis,Bool.and_eq_true] at c
  obtain ⟨⟨⟨⟨⟨⟨e,d⟩,k⟩,m⟩,w⟩,g₀⟩,t⟩:=c
  obtain ⟨a,q,u⟩:=Block.costs h e
  have z:=Numeric.certifies_gamma t
  rw [val_fixed] at z
  have y:part n g ≤ (geometry b S).val:=by
    simpa [geometry,Block.grid] using part_bound J.S h.large q h.width.1
  simp at d k m w g₀
  have i:=gamma_initial J.S h.large y (by linarith)
  have j:=(part_cost J.S h.large y).trans (show 1.0001*(geometry b S).val ≤ R S.B.Q by linarith)
  refine ⟨a,q,j,u,mean_price J.S h.large u (R_nonneg _) (by linarith),
    end_bound J.S h.large j w,i.trans z,g₀,?_⟩
  have p:=tilt_bound J.S h.large q h.width.2
  unfold Block.grid at p
  simp [depth]
  linarith
end Seed
end Quant
end High
end Tang
end
section
namespace Tang
open Tang.Schur Tang.Path
namespace High
variable {n m:ℕ} {p:ℂ[X]} {F g:ℂ → ℂ} {u v q r d l h Y:ℝ}
open Tang.FP
namespace Quant
open Tang.High.Cardinal Tang.DiskPair
namespace Seed
lemma angle_bound {psi s:ℝ} (r:0 ≤ s) (h:s < 1)
    (m:0 ≤ psi-1/10^12)
    (n:4*s ≤ (psi-1/10^12)^2*(1-s)) :
    2*√(s/(1-s))+1/10^12 ≤ psi:=by
  rw [← _root_.le_sub_iff_add_le]
  apply (sq_le_sq₀ (by positivity) m).mp
  have p:=sub_pos.mpr h
  rw [mul_pow,Real.sq_sqrt (div_nonneg r p.le),← mul_div_assoc,div_le_iff₀ p]
  linarith
lemma obtain_bounds (J:Mirror.Data n p F g) {b:Block} (h:b.Here n g) {S:Seed}
    (c:S.basis b = true) (r:S.head b = true) :
    Bounds J S.B ∧ R S.A ≤ (g 0).re:=by
  have k:=prepare J h c
  simp [head] at r
  obtain ⟨⟨⟨x,s⟩,m⟩,y⟩:=r
  have a:=k.angle
  have p:=mul_nonneg (R_nonneg S.G) ((sq_nonneg _).trans a)
  have d:=entrance J h.large k.gamma k.limit a le_rfl s (angle_bound (psi:=R S.B.psi) p s
    (by simpa [one_div] using m) (by simpa only [one_div] using y))
  exact ⟨⟨h.large,k.real,k.imag,k.line,k.k,k.mean,k.endw,d,k.gamma.trans k.limit⟩,
    get_start J.S k.gamma a x⟩
end Seed
end Quant
end High
end Tang
end
section
namespace Tang
open Tang.Schur Tang.Path
namespace High
variable {n m:ℕ} {p:ℂ[X]} {F g:ℂ → ℂ} {u v q r d l h Y:ℝ}
open Tang.FP
namespace Quant
open Tang.High.Cardinal Tang.DiskPair
structure Evidence where
  init:Seed
  rows:List Stage
  last:Option (Stage × Ending)
def Evidence.verified (e:Evidence) (b:Block) :=
  e.init.basis b && e.init.head b && iterate e.init.B e.last e.init.A e.rows
def Settled (b:Block):Prop :=
  ∀ {n:ℕ} {p:ℂ[X]} {F g:ℂ → ℂ},Mirror.Data n p F g → b.Here n g → False
theorem certify {b:Block} (e:Evidence) (h:e.verified b = true):Settled b:=by
  intro n p F g J x
  rw [Evidence.verified,Bool.and_eq_true,Bool.and_eq_true] at h
  obtain ⟨d,k⟩:=Seed.obtain_bounds J x h.1.1 h.1.2
  exact iterate_done d k h.2
theorem outside {b:Block} (h:71000000 < b.h₀+b.a₀):Settled b:=by
  intro n p F g J x
  have e:=x.re.1
  have l:=x.im.1
  have k:(71000000:ℝ) < b.h₀+b.a₀:=by exact_mod_cast h
  rw [Block.grid,unit_eq,realCharge] at e
  rw [Block.grid,unit_eq] at l
  linarith [x.domain.2.2.1]
theorem high_reject (a:Settled Block.root) (S:Spin n p F g)
    (hn:100 ≤ n) (k:1/10^7 < kappa n g):False:=by
  obtain ⟨J⟩:=Mirror.data S
  exact a J (Block.start S hn k)
end Quant
end High
end Tang
end
section
namespace Tang
open Tang.Schur Tang.Path
namespace High
variable {n m:ℕ} {p:ℂ[X]} {F g:ℂ → ℂ} {u v q r d l h Y:ℝ}
open Tang.FP
namespace Quant
open Tang.High.Cardinal Tang.DiskPair
variable {b:Block}
theorem byH (x:ℕ) (e:Settled {b with h₁:=x}) (f:Settled {b with h₀:=x}) :
    Settled b:=by
  intro n p F g J m
  rcases le_total (realCharge n g) (Block.grid x) with k|k
  · exact e J {m with re:=⟨m.re.1,k⟩}
  exact f J {m with re:=⟨k,m.re.2⟩}
theorem byQ (x:ℕ) (e:Settled {b with a₁:=x}) (f:Settled {b with a₀:=x}) :
    Settled b:=by
  intro n p F g J m
  rcases le_total (angular n g) (Block.grid x) with k|k
  · exact e J {m with im:=⟨m.im.1,k⟩}
  exact f J {m with im:=⟨k,m.im.2⟩}
theorem byT (x:ℕ) (e:Settled {b with t₁:=x}) (f:Settled {b with t₀:=x}) :
    Settled b:=by
  intro n p F g J m
  rcases le_total (theta n g) (Block.grid x) with k|k
  · exact e J {m with width:=⟨m.width.1,k⟩}
  exact f J {m with width:=⟨k,m.width.2⟩}
end Quant
end High
end Tang
end
end
end
section
open Set MeasureTheory MeasureTheory.Measure Polynomial ENNReal Metric Filter Topology Erdos1044
open scoped Real
section
namespace Tang
open Tang.Schur Tang.Path
namespace High
variable {n m:ℕ} {p:ℂ[X]} {F g:ℂ → ℂ} {u v q r d l h Y:ℝ}
open Tang.FP
namespace Quant
open Tang.High.Cardinal Tang.DiskPair
def separate (S:Stage) (B:Packet) (a:ℕ) :=
  zone B S.T S.E && lightRing S.T S.E &&
  join (Stage.tickOK B a) S.l S.ts &&
  permitTick B.h B.m B.Z a (400*M) S.t && decide (S.t.v ≤ 400*M) &&
  join (localTest S.T S.t.v) S.l S.ts
def succeeds (S:Stage) (B:Packet) (a c:ℕ) :=
  separate S B a && pass S.T zero S.l && decide (S.value B zero ≤ M) &&
    decide (c ≤ advance B a S)
def finishes (S:Stage) (Y:Ending) (B:Packet) (a:ℕ) :=
  separate S B a && closeable B a && Y.check B S
def Step (B:Packet) (a c:ℕ):Prop :=
  ∀ {n:ℕ} {p:ℂ[X]} {F g:ℂ → ℂ} {J:Mirror.Data n p F g},
    Bounds J B → R a ≤ (g 0).re → R c ≤ (g 0).re
def Achieves (B:Packet) (a:ℕ):Prop :=
  ∀ {n:ℕ} {p:ℂ[X]} {F g:ℂ → ℂ} {J:Mirror.Data n p F g},
    Bounds J B → R a ≤ (g 0).re → False
variable {B:Packet} {a c:ℕ} {S:Stage}
lemma combined (m:meshCheck S.T B.Q S.l = true)
    (h:separate S B a = true):S.valid B a = true:=by
  simp only [Stage.valid,separate,m,Bool.and_eq_true,and_true] at h ⊢
  exact h
theorem shifted (S:Stage) (m:meshCheck S.T B.Q S.l = true)
    (h:succeeds S B a c = true):Step B a c:=by
  intro n p F g J D t
  simp only [succeeds,Bool.and_eq_true,decide_eq_true_eq] at h
  apply (R_le.mpr h.2).trans
  apply advance_ok D t (S:=S)
  rw [permits,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨⟨combined m h.1.1.1,h.1.1.2⟩,h.1.2⟩
theorem finished (S:Stage) (Y:Ending) (m:meshCheck S.T B.Q S.l = true)
    (h:finishes S Y B a = true):Achieves B a:=by
  intro n p F g J D t
  simp only [finishes,Bool.and_eq_true] at h
  exact discharge D t h.1.2 (combined m h.1.1) h.2
theorem directly (h:dismissed B a = true):Achieves B a :=
  fun D t => dismiss D t h
theorem Step.next (h:Step B a c) (d:Achieves B c):Achieves B a :=
  fun D t => d D (h D t)
theorem Seed.done {b:Block} (S:Seed) (h:S.basis b = true)
    (e:S.head b = true) (q:Achieves S.B S.A):Settled b:=by
  intro n p F g J x
  obtain ⟨d,k⟩:=Seed.obtain_bounds J x h e
  exact q d k
end Quant
end High
end Tang
end
section
namespace Tang
open Tang.Schur Tang.Path
namespace High
variable {n m:ℕ} {p:ℂ[X]} {F g:ℂ → ℂ} {u v q r d l h Y:ℝ}
open Tang.FP
namespace Quant
open Tang.High.Cardinal Tang.DiskPair
def decodeSpot (x:ℕ):Spot :=
  ⟨(x % 10^6)*10^27,(x/10^6 % 10^32),(x/10^38 % 10^32),
    (x/10^73)*2^(x/10^70 % 1000)⟩
def decodeTick (x:ℕ):Tick :=
  ⟨(x % 10^19)*10^14,(x/10^19 % 10^19)*10^14,(x/10^38 % 10^19)*10^14,
    (x/10^57)*10^14⟩
structure Layout where
  T:ℕ
  Q:ℕ
  code:List ℕ
def Layout.wire (L:Layout):=L.code.map decodeSpot
def Layout.cert (L:Layout):=meshCheck L.T L.Q L.wire
def Layout.stage (L:Layout) (e t:ℕ) (l:List ℕ):Stage :=
  ⟨L.T,e,L.wire,l.map decodeTick,decodeTick t⟩
theorem pivot {B:Packet} {a c:ℕ} {L:Layout} (m:L.cert = true) (e t:ℕ)
    (l:List ℕ) (eq:L.Q = B.Q) (h:succeeds (L.stage e t l) B a c = true) :
    Step B a c:=by
  refine shifted _ ?_ h
  change meshCheck L.T B.Q L.wire = true
  rw [← eq]
  exact m
theorem land {B:Packet} {a:ℕ} {L:Layout} (m:L.cert = true) (e t:ℕ)
    (l:List ℕ) (Y:Ending) (eq:L.Q = B.Q)
    (h:finishes (L.stage e t l) Y B a = true):Achieves B a:=by
  refine finished _ _ ?_ h
  change meshCheck L.T B.Q L.wire = true
  rw [← eq]
  exact m
end Quant
end High
end Tang
end
end
end

section
section
open Set MeasureTheory MeasureTheory.Measure Metric Filter Topology Polynomial Erdos1044
open scoped Real
section
namespace Tang.Pass
open Tang.Path Tang.Mellin
open scoped ComplexConjugate
variable {h H u a b T R S x z:ℝ}
lemma segment (h₀:h ≤ u) (h₁:u ≤ H) (p:0 ≤ T)
    (l:T*(max 0 (a+b*h))^2 + R*h ≤ S) (r:T*(max 0 (a+b*H))^2 + R*H ≤ S) :
    T*(max 0 (a+b*u))^2 + R*u ≤ S:=by
  rcases h₀.eq_or_lt with e|e
  · rwa [← e]
  have k:=sub_pos.mpr (e.trans_le h₁)
  have u₀:=sub_nonneg.mpr h₀
  have u₁:=sub_nonneg.mpr h₁
  let f (v:ℝ):=max 0 (a+b*v)
  have fp (v:ℝ):0 ≤ f v:=le_max_left _ _
  have fg (v:ℝ):a+b*v ≤ f v:=le_max_right _ _
  have major:f u*(H-h) ≤ f h*(H-u)+f H*(u-h):=by
    change max 0 _ * _ ≤ _
    rw [max_mul_of_nonneg _ _ k.le,zero_mul]
    refine max_le (add_nonneg (mul_nonneg (fp _) u₁) (mul_nonneg (fp _) u₀)) ?_
    linear_combination (H-u)*(fg h) + (u-h)*(fg H)
  have sqr:f u^2*(H-h) ≤ f h^2*(H-u)+f H^2*(u-h):=by
    have:=fp u
    linear_combination 2*f u*major + (H-u)*sq_nonneg (f h-f u) + (u-h)*sq_nonneg (f H-f u)
  change T*f h^2 + R*h ≤ S at l
  change T*f H^2 + R*H ≤ S at r
  change T*f u^2 + R*u ≤ S
  apply le_of_mul_le_mul_left _ k
  linear_combination (H-u)*l + (u-h)*r + T*sqr
lemma strictLine (h₀:h ≤ u) (h₁:u ≤ H) (l:a+b*h < 0) (r:a+b*H < 0) :
    a+b*u < 0:=by
  rcases le_total 0 b with p|p
  · linarith [mul_le_mul_of_nonneg_left h₁ p]
  linarith [mul_le_mul_of_nonpos_left h₀ p]
lemma tangent (xp:0 ≤ x) (p:0 < z) :
    Real.sqrt x ≤ z+x/(4*z):=by
  have h:0 < 4*z:=by positivity
  apply le_of_mul_le_mul_left _ h
  rw [mul_add,mul_div_cancel₀ _ h.ne']
  linarith [sq_nonneg (Real.sqrt x-2*z),Real.sq_sqrt xp]
lemma squareCost (p:0 ≤ T) {y:ℝ}
    (lo:-a ≤ y) (hi:y ≤ b)
    (l:T*a^2+R ≤ S) (r:T*b^2+R ≤ S) :
    T*y^2+R ≤ S:=by
  rcases le_total 0 y with pos|neg
  · exact (add_le_add_left (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ pos hi 2) p) R).trans r
  have h:=pow_le_pow_left₀ (neg_nonneg.mpr neg) (neg_le.mp lo) 2
  rw [neg_sq] at h
  exact (add_le_add_left (mul_le_mul_of_nonneg_left h p) R).trans l
lemma affineMean {c M e k μ:ℝ}
    (cp:0 < c) (mp:0 < M) (p:h ≤ k) (b:μ^2 ≤ 1-k/c)
    (init:1-h/c ≤ M^2) (slope:2*M*e*c ≤ 1) :
    μ ≤ M-e*(k-h):=by
  have a:=(le_div_iff₀ cp).mpr slope
  have t:=mul_le_mul_of_nonneg_right a (sub_nonneg.mpr p)
  rw [div_mul_eq_mul_div,one_mul,sub_div] at t
  apply le_of_mul_le_mul_left _ mp
  linarith [sq_nonneg (M-μ)]
end Tang.Pass
namespace Tang.Pass
open Tang.Path Tang.Mellin
open scoped ComplexConjugate
open Tang.Mean Tang.Logistic
structure Box where
  h:ℝ
  H:ℝ
  q:ℝ
  Q:ℝ
  J:ℝ
  M:ℝ
  e:ℝ
  W:ℝ
  Z:ℝ
noncomputable def realCost (n:ℕ) (g:ℂ → ℂ):=kappa n g - angular n g
structure Here (n:ℕ) (g:ℂ → ℂ) (B:Box):Prop where
  charge:realCost n g ∈ Icc B.h B.H
  angle:angular n g ∈ Icc B.q B.Q
structure Ready (n:ℕ) (B:Box):Prop where
  hlo:0 ≤ B.h
  qlo:0 ≤ B.q
  raw:D0 ≤ B.J
  variance:D0*M2 n ≤ B.W
  varianceNN:0 ≤ B.W
  positive:0 < B.M
  slope:0 ≤ B.e
  price:1-(B.h+B.q)/constantC n ≤ B.M^2
  scale:2*B.M*B.e*constantC n ≤ 1
  endPos:0 ≤ B.Z
  endCap:1+B.Q/((1+sigma n)*n) ≤ B.Z^2
noncomputable def Floor (n:ℕ) (g:ℂ → ℂ) (B:Box) (d:ℝ) :=
  d-B.e*(angular n g-B.q) ≤ (g 0).re
variable {n:ℕ} {p:ℂ[X]} {F g:ℂ → ℂ} {B:Box} {d:ℝ}
lemma start (a:Ready n B) (b:Here n g B) (x:d ≤ (g 0).re):Floor n g B d :=
  (sub_le_self _ (mul_nonneg a.slope (sub_nonneg.mpr b.angle.1))).trans x
lemma firstMean (S:Spin n p F g) (a:Ready n B) (b:Here n g B) :
    baseMean n g ≤ B.M-B.e*(kappa n g-(B.h+B.q)):=by
  have h:=b.charge.1
  unfold realCost at h
  exact affineMean (constantPos S.high) a.positive (by linarith [b.angle.1])
    (initialSize S) a.price a.scale
lemma localMean (S:Spin n p F g) (a:Ready n B) (b:Here n g B) :
    baseMean n g ≤ B.M-B.e*(realCost n g-B.h):=by
  rw [realCost]
  linarith [firstMean S a b,mul_le_mul_of_nonneg_left b.angle.1 a.slope]
lemma lowerShift (S:Spin n p F g) (a:Ready n B) (b:Here n g B)
    (f:Floor n g B d) :
    d-B.M + B.e*(realCost n g-B.h) ≤ (g 0).re - baseMean n g:=by
  unfold Floor at f
  rw [realCost]
  linarith [firstMean S a b]
lemma boxEnd (S:Spin n p F g) (a:Ready n B) (b:Here n g B) :
    avg (endw n) (x n g) ≤ B.Z:=by
  refine (endUpper S).trans (Real.sqrt_le_iff.mpr ⟨a.endPos,le_trans ?_ a.endCap⟩)
  have p:0 < sigma n:=sig S.high
  have c:=(S.hardy.angularCharges S.high).2
  have q:=mul_nonneg (by norm_num:(0:ℝ) ≤ 4/3) (sq_nonneg (g 0).im)
  have z:lineSq (oddPart g) ≤ B.Q/(1+sigma n):=by
    rw [le_div_iff₀ (by positivity)]
    linarith [b.angle.2]
  rw [← div_div]
  exact add_le_add_right (div_le_div_of_nonneg_right z S.toInverse.pos.le) 1
lemma spread (S:Spin n p F g) (a:Ready n B) :
    (g 0).re-baseMean n g ≤ Real.sqrt (realCost n g*B.W):=by
  have p:0 ≤ realCost n g:=Scalar.quarter S
  apply (sub_le_comm.mp (μLower S)).trans
  apply Real.sqrt_le_sqrt
  rw [H,mul_assoc]
  exact mul_le_mul_of_nonneg_left a.variance p
lemma cap (a:Ready n B) (b:Here n g B) (f:Floor n g B d) :
    d-B.e*(B.Q-B.q) ≤ (g 0).re :=
  (sub_le_sub_left (mul_le_mul_of_nonneg_left
    (sub_le_sub_right b.angle.2 B.q) a.slope) d).trans f
end Tang.Pass
namespace Tang.Pass
open Tang.Path Tang.Mellin
open scoped ComplexConjugate
open Tang.Mean Tang.Logistic Tang.Mirror
variable {n m:ℕ} {p:ℂ[X]} {F g:ℂ → ℂ}
    {B:Box} {d z:ℝ}
lemma exclude (S:Spin n p F g) (a:Ready n B) (b:Here n g B)
    (f:Floor n g B d) (pos:0 < z)
    (lo:z+B.W*B.h/(4*z) < d-B.M)
    (hi:z+B.W*B.H/(4*z) < d-B.M+B.e*(B.H-B.h)) :
    False:=by
  have k:=(lowerShift S a b f).trans (spread S a)
  have h:=tangent (mul_nonneg (a.hlo.trans b.charge.1) a.varianceNN) pos
  have u:=strictLine (a:=z-d+B.M+B.e*B.h) (b:=B.W/(4*z)-B.e)
    b.charge.1 b.charge.2 (by rw [sub_mul,div_mul_eq_mul_div];linarith)
    (by rw [sub_mul,div_mul_eq_mul_div];linarith)
  rw [sub_mul,div_mul_eq_mul_div,mul_comm B.W] at u
  linarith
end Tang.Pass
namespace Tang.Pass
open Tang.Path Tang.Mellin
open scoped ComplexConjugate
open Tang.Mean Tang.Logistic Tang.Vary
structure Coefficients where
  l:ℝ
  b:ℝ
  z:ℝ
  P:ℝ
  U:ℝ
  Y:ℝ
  W:ℝ
  R:ℝ
noncomputable def shape (n:ℕ) (v:ℝ) :=
  D0*(nu ((n:ℝ)⁻¹/2)^2 * (v^2/(π^2+(v/(2*n))^2)+0.95))
noncomputable def offset (B:Box) (A:Coefficients) (d u:ℝ) :=
  (1-A.b)*(B.M-B.e*(u-B.h)) + (A.z+u*B.J*A.P/(4*A.z)) -
    A.l*(d-B.M+B.e*(u-B.h)) + A.b*B.Z
structure Prefix (n:ℕ) (B:Box) (A:Coefficients) (d v s:ℝ):Prop where
  pos:0 < v
  lpos:0 ≤ A.l
  part:A.b ∈ Icc (0:ℝ) 1
  zpos:0 < A.z
  projNN:0 ≤ A.P
  proj:K n v A.l A.b ≤ A.P
  rawNN:0 ≤ A.U
  raw:K n v 0 0 ≤ A.U
  width:0 ≤ A.W
  widthCap:B.H*B.W ≤ A.W^2
  yy:0 ≤ A.Y
  reach:0 ≤ A.Y + (d-B.e*(B.Q-B.q)) - A.W
  negative:B.H*B.J*A.U ≤ (A.Y + (d-B.e*(B.Q-B.q)) - A.W)^2
  taxNN:0 ≤ A.R
  tax:shape n v ≤ A.R
  early:dur n v * (max 0 (offset B A d B.h)) ^ 2 + A.R*B.h ≤ s
  late:dur n v * (max 0 (offset B A d B.H)) ^ 2 + A.R*B.H ≤ s
  lower:dur n v * A.Y^2 + A.R*B.H ≤ s
variable {n:ℕ} {p:ℂ[X]} {F g:ℂ → ℂ} {B:Box} {A:Coefficients} {d v s:ℝ}
lemma scaleCost (a:Ready n B) (b:Here n g B) :
    H n g ≤ realCost n g*B.J :=
  mul_le_mul_of_nonneg_left a.raw (a.hlo.trans b.charge.1)
lemma boundPos (S:Spin n p F g) (a:Ready n B) (b:Here n g B)
    (f:Floor n g B d) (h:Prefix n B A d v s) :
    xMean n g v ≤ offset B A d (realCost n g):=by
  have c:=lowerShift S a b f
  have h₀:=Hpos S
  have e:=(mul_le_mul_of_nonneg_left h.proj h₀.le).trans
    (mul_le_mul_of_nonneg_right (scaleCost a b) h.projNN)
  have t:=(Real.sqrt_le_sqrt e).trans
    (tangent (mul_nonneg (h₀.le.trans (scaleCost a b)) h.projNN) h.zpos)
  rw [offset]
  exact (meanSigned S h.pos h.lpos h.part c (boxEnd S a b)).trans
    (by linarith [mul_le_mul_of_nonneg_left (localMean S a b) (sub_nonneg.mpr h.part.2)])
lemma boundNeg (S:Spin n p F g) (a:Ready n B) (b:Here n g B)
    (f:Floor n g B d) (h:Prefix n B A d v s) :
    -A.Y ≤ xMean n g v:=by
  have jp:0 ≤ B.J:=(show 0 ≤ D0 by unfold D0;positivity).trans a.raw
  have e:=(mul_le_mul_of_nonneg_left h.raw (Hpos S).le).trans
    (mul_le_mul_of_nonneg_right ((scaleCost a b).trans
      (mul_le_mul_of_nonneg_right b.charge.2 jp)) h.rawNN)
  have j:=Real.sqrt_le_iff.mpr ⟨h.reach,e.trans h.negative⟩
  have l:=(spread S a).trans (Real.sqrt_le_iff.mpr ⟨h.width,
    (mul_le_mul_of_nonneg_right b.charge.2 a.varianceNN).trans h.widthCap⟩)
  linarith [(abs_le.mp (meanDistance S h.pos)).1,cap a b f]
lemma boundLine (S:Spin n p F g) (b:Here n g B) (h:Prefix n B A d v s) :
    dur n v * (max 0 (offset B A d (realCost n g)))^2 + A.R*realCost n g ≤ s:=by
  let f:=(1-A.b)*(B.M+B.e*B.h)+A.z-A.l*(d-B.M-B.e*B.h)+A.b*B.Z
  let g₁:=B.J*A.P/(4*A.z) - (1-A.b+A.l)*B.e
  have e (u:ℝ):offset B A d u = f+g₁*u:=by unfold offset f g₁;ring
  have l:=h.early
  have r:=h.late
  rw [e] at l r ⊢
  exact segment b.charge.1 b.charge.2 (durPos S.high h.pos).le l r
theorem locate (S:Spin n p F g) (a:Ready n B) (b:Here n g B)
    (f:Floor n g B d) (h:Prefix n B A d v s) :
    pay n (x n g) 0 v ≤ s:=by
  have t:=(Mean.varianceFinite S S.high h.pos)
  have shapeBound:=mul_le_mul_of_nonneg_right h.tax (a.hlo.trans b.charge.1)
  have k:dur n v * A.Y^2 + A.R*realCost n g ≤ s :=
    (add_le_add_right (mul_le_mul_of_nonneg_left b.charge.2 h.taxNN) _).trans h.lower
  have l:=squareCost (durPos S.high h.pos).le (boundNeg S a b f h) ((boundPos S a b f h).trans (le_max_right 0 _))
    k (boundLine S b h)
  unfold H at t
  unfold shape realCost at shapeBound
  unfold realCost at l
  linarith
end Tang.Pass
namespace Tang.Pass
open Tang.Path Tang.Mellin
open scoped ComplexConjugate
variable {n:ℕ} {p:ℂ[X]} {F g:ℂ → ℂ}
    {B:Box} {A:Coefficients} {d v r s w:ℝ}
lemma crossing (S:Spin n p F g) (a:Ready n B) (b:Here n g B)
    (f:Floor n g B d) (h:Prefix n B A d v (n*(1-r))) :
    r ≤ ‖Path.z p F v‖:=by
  have l:=locate S a b f h
  have e:=S.location h.pos.le
  have q:n * (1-(z p F v).re) ≤ n*(1-r) :=
    e.trans_le ((sub_le_self _ (payNN h.pos.le _ _)).trans l)
  have u:=le_of_mul_le_mul_left q S.toInverse.pos
  exact (by linarith:r ≤ (z p F v).re).trans (Complex.re_le_norm _)
theorem radius (S:Spin n p F g) (a:Ready n B) (b:Here n g B)
    (f:Floor n g B d) (h:Prefix n B A d v (n*(1-s)))
    (p₀:0 < s) (u:w ≤ ‖p.eval 0‖)
    (e:1.9*(1-w) + 0.20*B.H/n*(v+1) ≤ (1-r)*s*Real.exp v) :
    r ≤ ‖p.eval 0‖:=by
  have pPos:=sub_nonneg.mpr S.toInverse.pUpper
  have l:=(mul_le_mul_of_nonneg_left (crossing S a b f h) pPos).trans
    (Scalar.radiusGain S h.pos.le)
  have hi:=mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left b.charge.2
      (by norm_num:(0:ℝ) ≤ 0.20)) S.toInverse.pos.le) (by linarith [h.pos]:0 ≤ v+1)
  unfold realCost at hi
  have z:=l.trans (mul_le_mul_of_nonneg_left (by linarith:1.9*(1-‖p.eval 0‖)+
    0.20*(kappa n g-angular n g)/n*(v+1) ≤ (1-r)*s*Real.exp v)
    (Real.exp_pos _).le)
  rw [mul_left_comm,← Real.exp_add,neg_add_cancel,Real.exp_zero,mul_one] at z
  linarith [le_of_mul_le_mul_right z p₀]
end Tang.Pass
namespace Tang.Pass
open Tang.Path Tang.Mellin
open scoped ComplexConjugate
noncomputable def logarithm (x:ℝ):=2*(x+x^3/3+x^5/5+x^7/7)
lemma logarithmD (x:ℝ) :
    HasDerivAt logarithm (2*(1+x^2+x^4+x^6)) x:=by
  have h:=hasDerivAt_id' x
  refine (((h.add ((h.pow 3).div_const 3)).add ((h.pow 5).div_const 5)).add
    ((h.pow 7).div_const 7) |>.const_mul 2).congr_deriv ?_
  simp only [Nat.cast_ofNat,show 3-1=2 from rfl,show 5-1=4 from rfl,show 7-1=6 from rfl]
  ring
lemma increasing {f df:ℝ → ℝ} {x:ℝ} (hx:0 ≤ x)
    (h:∀ y ∈ Icc 0 x,HasDerivAt f (df y) y)
    (p:∀ y ∈ Icc 0 x,0 ≤ df y):f 0 ≤ f x:=by
  have m:=monotoneOn_of_deriv_nonneg (convex_Icc 0 x)
    (fun y hy => (h y hy).continuousAt.continuousWithinAt)
    (fun y hy => (h y (interior_subset hy)).differentiableAt.differentiableWithinAt)
    (by intro y hy;rw [(h y (interior_subset hy)).deriv];exact p y (interior_subset hy))
  exact m (left_mem_Icc.mpr hx) (right_mem_Icc.mpr hx) hx
lemma logDeriv {x:ℝ} (h:x ∈ Icc (0:ℝ) (1/3)) :
    HasDerivAt (fun x => Real.log (1+x) - Real.log (1-x) - logarithm x)
      (2*x^8/(1-x^2)) x:=by
  have a:0 < 1+x:=by linarith [h.1]
  have b:0 < 1-x:=by linarith [h.2]
  have t:=hasDerivAt_id' x
  refine ((((t.const_add 1).log a.ne').sub ((t.const_sub 1).log b.ne')).sub
    (logarithmD x)).congr_deriv ?_
  rw [show 1-x^2=(1+x)*(1-x) by ring]
  field_simp
  ring
lemma logBounds {x:ℝ} (lo:0 ≤ x) (hi:x ≤ 1/3) :
    logarithm x ≤ Real.log ((1+x)/(1-x)) ∧
    Real.log ((1+x)/(1-x)) ≤ logarithm x+x^9/4:=by
  let f (t:ℝ):=Real.log (1+t)-Real.log (1-t)-logarithm t
  let d (t:ℝ):=2*t^8/(1-t^2)
  have i (t:ℝ) (ht:t ∈ Icc (0:ℝ) x):HasDerivAt f (d t) t :=
    logDeriv ⟨ht.1,ht.2.trans hi⟩
  have m (t:ℝ) (ht:t ∈ Icc (0:ℝ) x):d t ∈ Icc (0:ℝ) (9*t^8/4):=by
    have k:=pow_le_pow_left₀ ht.1 (ht.2.trans hi) 2
    have w:0 < 1-t^2:=by linarith
    unfold d
    refine ⟨by positivity,(div_le_iff₀ w).mpr ?_⟩
    linarith [mul_le_mul_of_nonneg_left k (show 0 ≤ t^8 by positivity)]
  have j (t:ℝ) (ht:t ∈ Icc (0:ℝ) x) :
      HasDerivAt (fun y => y^9/4-f y) (9*t^8/4-d t) t:=by
    refine ((((hasDerivAt_id' t).pow 9).div_const 4).sub (i t ht)).congr_deriv ?_
    norm_num
  have a:=increasing lo i (fun t ht => (m t ht).1)
  have b:=increasing lo j (fun t ht => sub_nonneg.mpr (m t ht).2)
  have z:f 0 = 0:=by norm_num [f,logarithm]
  rw [z] at a b
  rw [Real.log_div (by linarith) (by linarith)]
  unfold f at a b
  constructor <;> linarith
end Tang.Pass
namespace Tang.Pass
open Tang.Path Tang.Mellin
open scoped ComplexConjugate
open Tang.FP
noncomputable def speed (j u:ℕ):=2^j*(M+u)
noncomputable def logPair (u:ℕ):=2*M+u
noncomputable def logPrice (u:ℕ) :=
  let s:=logPair u
  2*u*(105*s^6+35*u^2*s^4+21*u^4*s^2+15*u^6)
noncomputable def timeLo (j u:ℕ) :=
  j*(6931471803*10^20)+qd (logPrice u) (105*logPair u^7)
noncomputable def timeHi (j u:ℕ) :=
  j*(6931471808*10^20)+qu (logPrice u) (105*logPair u^7)+qu (u^9) (4*logPair u^9)
lemma speed_val (j u:ℕ):R (speed j u) = 2^j*(1+R u):=by
  rw [speed,R_mul,R_add,R_M]
  push_cast
  rfl
lemma speed_pos (j u:ℕ):0 < R (speed j u):=by
  rw [speed_val]
  have:=R_nonneg u
  positivity
lemma qd_nat (a:ℕ) {b:ℕ} (h:0 < b):R (qd a b) ≤ a/(b:ℝ):=by
  refine (R_qd _ h).trans_eq ?_
  rw [R,R,div_div_div_cancel_right₀ MR_pos.ne']
lemma qu_nat (a:ℕ) {b:ℕ} (h:0 < b):(a:ℝ)/b ≤ R (qu a b):=by
  refine le_trans ?_ (R_qu _ h)
  rw [R,R,div_div_div_cancel_right₀ MR_pos.ne']
lemma pair_pos (u:ℕ):0 < logPair u:=by
  unfold logPair
  have:=M_pos
  positivity
lemma log_price (u:ℕ) :
    (logPrice u:ℝ)/(↑(105*logPair u^7:ℕ):ℝ) = logarithm (u/(logPair u:ℝ)):=by
  change (↑(2*u*(105*logPair u^6+35*u^2*logPair u^4+
    21*u^4*logPair u^2+15*u^6):ℕ):ℝ)/_ = _
  have p:0 < (logPair u:ℝ):=by exact_mod_cast pair_pos u
  rw [logarithm]
  push_cast
  field_simp
  ring
lemma price_range {u:ℕ} (h:u ≤ M) :
    Real.log (1+R u) ∈ Set.Icc
      (R (qd (logPrice u) (105*logPair u^7)))
      (R (qu (logPrice u) (105*logPair u^7))+R (qu (u^9) (4*logPair u^9))):=by
  let t:=(u:ℝ)/(logPair u:ℝ)
  have p:=pair_pos u
  have hp:0 < (logPair u:ℝ):=by exact_mod_cast p
  have t₀:0 ≤ t:=by unfold t; positivity
  have t₁:t ≤ 1/3:=by
    rw [show t = (u:ℝ)/(logPair u:ℝ) by rfl,div_le_iff₀ hp,logPair]
    push_cast
    linarith [Nat.cast_le (α:=ℝ) |>.mpr h]
  have r:(1+t)/(1-t) = 1+R u:=by
    rw [div_eq_iff (by linarith:1-t ≠ 0)]
    unfold t
    rw [R]
    have:=MR_pos
    field_simp
    rw [logPair]
    push_cast
    ring
  obtain ⟨l,k⟩:=logBounds t₀ t₁
  rw [r] at l k
  constructor
  · exact (qd_nat _ (by positivity)).trans ((log_price u).trans_le l)
  refine k.trans (add_le_add ((log_price u).symm.trans_le (qu_nat _
    (by positivity))) (le_trans ?_ (qu_nat _ (by positivity))))
  unfold t
  push_cast
  rw [div_pow,div_div,mul_comm]
lemma clock (j:ℕ) {u:ℕ} (h:u ≤ M) :
    R (timeLo j u) ≤ Real.log (R (speed j u)) ∧
    Real.log (R (speed j u)) ≤ R (timeHi j u):=by
  have t:=R_nonneg u
  rw [speed_val,Real.log_mul (by positivity) (by positivity),Real.log_pow,
    timeLo,timeHi,R_add,R_add,R_add,R_mul j,R_mul j,add_assoc]
  have l:R (6931471803*10^20) ≤ Real.log 2:=by
    exact (by norm_num [R,M]:R (6931471803*10^20) ≤ 0.6931471803).trans Real.log_two_gt_d9.le
  have k:Real.log 2 ≤ R (6931471808*10^20):=by
    exact Real.log_two_lt_d9.le.trans (by norm_num [R,M])
  have e:=price_range h
  exact ⟨add_le_add (mul_le_mul_of_nonneg_left l (Nat.cast_nonneg _)) e.1,
    add_le_add (mul_le_mul_of_nonneg_left k (Nat.cast_nonneg _)) e.2⟩
end Tang.Pass
namespace Tang.Pass
open Tang.Path Tang.Mellin
open scoped ComplexConjugate
open Tang.Mean Tang.Logistic
lemma lowNu {h:ℝ} (p:0 < h) (u:h ≤ 1/8) :
    nu h ≤ 1+0.42*h^2:=by
  let x:=π*h/2
  have a:0 < x:=by unfold x; positivity
  have b:h^2 ≤ 1/64:=by nlinarith
  have c:x^2/6 ≤ 0.412*h^2:=by
    unfold x
    rw [div_pow,mul_pow]
    linarith [mul_le_mul_of_nonneg_right Constants.pi_square.2 (sq_nonneg h),sq_nonneg h]
  have w:0 < 1-x^2/6:=by linarith
  have v:x*(1-x^2/6) ≤ Real.sin x:=by linarith [Real.sin_gt_sub_cube a]
  rw [nu,div_le_iff₀ ((mul_pos a w).trans_le v)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left v (by positivity))
  change x ≤ (1+0.42*h^2)*(x*(1-x^2/6))
  rw [mul_left_comm]
  apply le_mul_of_one_le_right a.le
  have z:1 ≤ (1+0.42*h^2)*(1-0.412*h^2):=by
    nlinarith [mul_le_mul_of_nonneg_right b (sq_nonneg h)]
  exact z.trans (mul_le_mul_of_nonneg_left (sub_le_sub_left c _) (by positivity))
lemma lowNuHalf {h:ℝ} (p:0 < h) (u:h ≤ 1/8) :
    nu (h/2)^2 ≤ 1+0.211*h^2:=by
  have g:=lowNu (half_pos p) (by linarith:h/2 ≤ 1/8)
  have a:=Exposure.nuPos (half_pos p) (by linarith)
  refine (pow_le_pow_left₀ a.le g 2).trans ?_
  have b:h^2 ≤ 1/64:=by nlinarith
  nlinarith [mul_le_mul_of_nonneg_right b (sq_nonneg h)]
lemma reciprocal_bounds {n:ℕ} (hi:8 ≤ n) :
    0 < (n:ℝ)⁻¹ ∧ (n:ℝ)⁻¹ ≤ 1/8:=by
  have p:(8:ℝ) ≤ n:=by exact_mod_cast hi
  exact ⟨inv_pos.mpr (by linarith),by rw [← one_div]; exact one_div_le_one_div_of_le (by norm_num) p⟩
lemma priceKappa {n:ℕ} (hi:8 ≤ n) :
    constantC n ≤ 1.3863+1.844/n:=by
  obtain ⟨p,e⟩:=reciprocal_bounds hi
  apply (Constants.model_envelope hi).2.trans
  rw [div_eq_mul_inv]
  nlinarith [mul_le_mul_of_nonneg_left e p.le]
lemma ratioTop {n:ℕ} (hi:8 ≤ n):Bose.rho n ≤ 1:=by
  rw [Bose.rho,div_le_one (constantPos hi),← one_div]
  exact Constants.model_lower hi
lemma ratioBottom {n:ℕ} (hi:8 ≤ n) :
    1.3862*((n:ℝ)+1)/(1.3863*n+1.844) ≤ Bose.rho n:=by
  have p:(0:ℝ) < n:=by exact_mod_cast (by omega:0<n)
  rw [show 1.3862*((n:ℝ)+1)/(1.3863*n+1.844) =
      1.3862*(1+(n:ℝ)⁻¹)/(1.3863+1.844/n) by field_simp]
  exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right Constants.log_decimal.1
    (by positivity)) (constantPos hi) (priceKappa hi)
noncomputable def mLow (x:ℝ) :=
  0.593*(1-1.234/x^2)*(1.3862*(x+1)/(1.3863*x+1.844))*(1-0.76/x)
lemma sigmaLow {n:ℕ} (hi:8 ≤ n) :
    1-1.234/(n:ℝ)^2 ≤ sigma n:=by
  obtain ⟨p,e⟩:=reciprocal_bounds hi
  rw [Constants.sigma_cos,div_eq_mul_inv,← inv_pow]
  exact (Constants.cos_decimal p e).1
lemma momentLow {n:ℕ} (hi:8 ≤ n):mLow n ≤ M1 n:=by
  have h:(8:ℝ) ≤ n:=by exact_mod_cast hi
  have p:0 < (n:ℝ):=by linarith
  have l:0 ≤ 1 - 1.234/(n:ℝ)^2:=by
    rw [sub_nonneg,div_le_iff₀ (by positivity)]
    nlinarith
  have r:0 ≤ 1-0.76/(n:ℝ):=by
    rw [sub_nonneg,div_le_iff₀ p]
    linarith
  have t:1-0.76/(n:ℝ) ≤ Real.exp (-0.76*(n:ℝ)⁻¹):=by
    rw [div_eq_mul_inv]
    linarith [Real.add_one_le_exp (-0.76*(n:ℝ)⁻¹)]
  rw [M1,mLow]
  have a:0.593 ≤ Profile.mStar:=by linarith [Profile.mStarBounds.1]
  have j:=mul_le_mul a (sigmaLow hi) l (by linarith)
  have b:=mul_le_mul j (ratioBottom hi) (by positivity) (le_trans (by positivity) j)
  exact mul_le_mul b t r (le_trans (by positivity) b)
lemma momentHigh {n:ℕ} (hi:8 ≤ n):M2 n ≤ 0.149:=by
  rw [M2]
  exact mul_le_of_le_one_right (by norm_num) (ratioTop hi)
end Tang.Pass
namespace Tang.Pass
open Tang.Path Tang.Mellin
open scoped ComplexConjugate
open Tang.FP
variable {a b c n d:ℕ} {x y:ℝ}
noncomputable def scaled (i:ℕ):=i*10^25
lemma hmul (h:x ≤ R a) (g:y ≤ R b) (p:0 ≤ y):x*y ≤ R (mu a b) :=
  (mul_le_mul h g p (R_nonneg _)).trans (R_mu _ _)
lemma lmul (h:R a ≤ x) (g:R b ≤ y):R (md a b) ≤ x*y :=
  (R_md _ _).trans (mul_le_mul h g (R_nonneg _) ((R_nonneg _).trans h))
lemma hsub (h:x ≤ R a) (g:R b ≤ y):x-y ≤ R (a-b) :=
  (sub_le_sub h g).trans (R_sub_le _ _)
lemma lsub (h:R a ≤ x) (g:y ≤ R b) (p:y ≤ x):R (a-b) ≤ x-y:=by
  rcases le_total a b with h'|h'
  · rw [Nat.sub_eq_zero_of_le h',R_zero]
    exact sub_nonneg.mpr p
  rw [R_sub h']
  exact sub_le_sub h g
lemma hadd (h:x ≤ R a) (g:y ≤ R b):x+y ≤ R (a+b):=by
  rw [R_add]
  exact add_le_add h g
lemma ladd (h:R a ≤ x) (g:R b ≤ y):R (a+b) ≤ x+y:=by
  rw [R_add]
  exact add_le_add h g
lemma hquot (h:x ≤ R a) (g:R b ≤ y) (p:0 < b):x/y ≤ R (qu a b):=by
  have q:=R_pos.mpr p
  exact ((div_le_div_of_nonneg_right h (q.le.trans g)).trans
    (div_le_div_of_nonneg_left (R_nonneg _) q g)).trans (R_qu _ p)
lemma lquot (h:R a ≤ x) (g:y ≤ R b) (p:0 < y):R (qd a b) ≤ x/y:=by
  refine (R_qd _ (R_pos.mp (p.trans_le g))).trans ?_
  exact div_le_div₀ ((R_nonneg _).trans h) h p g
lemma hscale (n:ℕ) (h:x ≤ R a):n*x ≤ R (n*a):=by
  rw [R_mul]
  exact mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)
lemma lscale (n:ℕ) (h:R a ≤ x):R (n*a) ≤ n*x:=by
  rw [R_mul]
  exact mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)
lemma hsquare (h:x ≤ R a) (p:0 ≤ x):x^2 ≤ R (mu a a):=by
  rw [sq]
  exact hmul h h p
lemma lsquare (h:R a ≤ x):R (md a a) ≤ x^2:=by
  rw [sq]
  exact lmul h h
lemma hmratio (a b:ℕ) (g:0 < c) (f:0 < d) :
    R a * R b / (R c * R d) ≤ R (qu (a*b) (c*d)):=by
  refine le_trans ?_ (qu_nat _ (mul_pos g f))
  have:=MR_pos
  unfold R
  rw [Nat.cast_mul,Nat.cast_mul,div_mul_div_comm,div_mul_div_comm,
    div_div_div_cancel_right₀ (by positivity:(M:ℝ)*M ≠ 0)]
lemma hconstant (i:ℕ):R (scaled i) = i/100000:=by
  rw [scaled,R_mul]
  norm_num [R,M]
  ring
end Tang.Pass
namespace Tang.Pass
open Tang.Path Tang.Mellin
open scoped ComplexConjugate
open Tang.FP Tang.Mean Tang.Logistic
noncomputable def nuTop (n:ℕ):=M + qu (scaled 42000) (n^2 * M)
noncomputable def halfTop (n:ℕ):=M + qu (scaled 21100) (n^2 * M)
noncomputable def sigLow (n:ℕ):=M - qu (scaled 123400) (n^2*M)
noncomputable def rhoLow (n:ℕ):=qd (13862*(n+1)) (13863*n+18440)
noncomputable def mOneLow (n:ℕ) :=
  md (md (md (scaled 59300) (sigLow n)) (rhoLow n)) (M-qu (scaled 76000) (n*M))
variable {n:ℕ}
lemma rNatPow (n:ℕ):R (n^2*M) = (n:ℝ)^2:=by
  rw [R_mul_M,Nat.cast_pow]
lemma sigDownReal (hi:8 ≤ n):R (sigLow n) ≤ 1-1.234/(n:ℝ)^2:=by
  have p:(8:ℝ) ≤ n:=by exact_mod_cast hi
  refine lsub R_M.le (hquot (by norm_num [hconstant]) (rNatPow n).le
    (mul_pos (pow_pos (show 0 < n by omega) _) M_pos)) ?_
  rw [div_le_iff₀ (by nlinarith:0 < (n:ℝ)^2)]
  nlinarith
lemma sigDown (hi:8 ≤ n):R (sigLow n) ≤ sigma n :=
  (sigDownReal hi).trans (sigmaLow hi)
lemma rhoDown (n:ℕ):R (rhoLow n) ≤ 1.3862*((n:ℝ)+1)/(1.3863*n+1.844):=by
  rw [rhoLow]
  refine (qd_nat _ (by positivity)).trans_eq ?_
  push_cast
  field_simp
  ring
end Tang.Pass
namespace Tang.Pass
open Tang.Path Tang.Mellin
open scoped ComplexConjugate
open Tang.FP Tang.Mean Tang.Logistic
noncomputable def instant (n j u:ℕ):=n * Real.log (R (speed j u))
noncomputable def gap (j u:ℕ):=speed j u-M
variable {n j u:ℕ}
lemma openClock (hy:M < speed j u) :
    1 < R (speed j u):=by simpa using R_lt.mpr hy
lemma timePos (hi:8 ≤ n) (hy:M < speed j u) :
    0 < instant n j u :=
  mul_pos (by exact_mod_cast (by omega:0 < n)) (Real.log_pos (openClock hy))
lemma gapR (hy:M < speed j u):R (gap j u) = R (speed j u)-1:=by
  rw [gap,R_sub hy.le,R_M]
lemma distance (hy:M < speed j u):0 < gap j u :=
  Nat.sub_pos_of_lt hy
lemma expInstant (n j u:ℕ) :
    Real.exp (instant n j u) = R (speed j u)^n:=by
  rw [instant,Real.exp_natCast_mul,Real.exp_log (speed_pos j u)]
lemma capClock (hy:M < speed j u) :
    Real.log (R (speed j u)) ≤ R (gap j u):=by
  rw [gapR hy]
  exact Real.log_le_sub_one_of_pos (speed_pos j u)
end Tang.Pass
namespace Tang.Pass
open Tang.Path Tang.Mellin
open scoped ComplexConjugate
open Tang.FP Tang.Mean Tang.Logistic
noncomputable def lPlus (n j u:ℕ) :=
  n * qd (gap j u-timeHi j u) (gap j u) + scaled 38620
variable {n j u:ℕ}
lemma offWindow:R (scaled 38620) ≤ Exposure.offset ∧
    Exposure.offset ≤ R (scaled 38630):=by
  rw [Exposure.offset,hconstant,hconstant]
  push_cast
  constructor <;> linarith [Constants.log_decimal.1,Constants.log_decimal.2]
end Tang.Pass
namespace Tang.Pass
open Tang.Path Tang.Mellin
open scoped ComplexConjugate
open Tang.FP Tang.Mean Tang.Logistic
variable {n j u l b:ℕ}
lemma partSquare (n a:ℕ) (hi:8 ≤ n) :
    R a ^ 2 * M2 n ≤ R (mu (mu a a) (scaled 14900)):=by
  have h:0 ≤ M2 n:=mul_nonneg (by norm_num:(0:ℝ) ≤ 0.149) (Bose.rhoPos hi).le
  exact hmul (hsquare le_rfl (R_nonneg _)) ((momentHigh hi).trans (by norm_num [hconstant])) h
lemma htwice {x:ℝ} {a:ℕ} (h:x ≤ R a):2*x ≤ R (2*a):=by
  simpa only [Nat.cast_ofNat] using hscale 2 h
lemma ltwice {x:ℝ} {a:ℕ} (h:R a ≤ x):R (2*a) ≤ 2*x:=by
  simpa only [Nat.cast_ofNat] using lscale 2 h
end Tang.Pass
namespace Tang.Pass
open Tang.Path Tang.Mellin
open scoped ComplexConjugate
open Tang.FP Tang.Mean Tang.Logistic
noncomputable def inverseSize:=scaled 20270
noncomputable def taxBase (j u:ℕ):=scaled 986900+md (timeLo j u) (timeLo j u)/4
variable {n j u:ℕ}
lemma inverseUp:D0 ≤ R inverseSize:=by
  rw [D0,div_le_iff₀ (by positivity),inverseSize,hconstant]
  push_cast
  linarith [Constants.pi_square.1]
lemma taxFloor (hi:8 ≤ n) (hu:u ≤ M) (j:ℕ) :
    R (taxBase j u) ≤ π^2+(instant n j u/(2*n))^2:=by
  have p:(n:ℝ) ≠ 0:=by exact_mod_cast (by omega:n ≠ 0)
  have e:=lsquare (clock j hu).1
  have r:=(R_floor _ (by decide:0 < 4)).trans
    (div_le_div_of_nonneg_right e (Nat.cast_nonneg _))
  have h:R (scaled 986900) ≤ π^2:=by
    exact le_trans (by norm_num [hconstant]:R (scaled 986900) ≤ 9.869) Constants.pi_square.1
  refine ladd h (r.trans_eq ?_)
  rw [instant]
  push_cast
  field_simp
  ring
end Tang.Pass
namespace Tang.Pass
open Tang.Path Tang.Mellin
open scoped ComplexConjugate
open Tang.FP Tang.Mean
noncomputable def kTop (n:ℕ):=scaled 138630+qu (scaled 184400) (n*M)
noncomputable def widthUnit:=scaled 3021
structure Tile where
  h:ℕ
  H:ℕ
  q:ℕ
  Q:ℕ
noncomputable def Tile.m (B:Tile) (n:ℕ):=su2 (M-qd (B.h+B.q) (kTop n)+1)
noncomputable def Tile.e (B:Tile) (n:ℕ):=qd M (2*mu (B.m n) (kTop n))
noncomputable def Tile.z (B:Tile) (n:ℕ):=su2 (M+qu B.Q (n*(M+sigLow n)))
noncomputable def Tile.w (B:Tile):=su2 (mu B.H widthUnit)
noncomputable def Tile.box (B:Tile) (n:ℕ):Box :=
  ⟨R B.h,R B.H,R B.q,R B.Q,R inverseSize,R (B.m n),R (B.e n),R widthUnit,R (B.z n)⟩
variable {n:ℕ} (B:Tile)
lemma rootCost (a:ℕ):R a ≤ R (su2 a)^2 :=
  (Real.sqrt_le_iff.mp (R_su2 a)).2
lemma kPrice (hi:8 ≤ n):constantC n ≤ R (kTop n):=by
  have t:0 < n:=by omega
  exact (priceKappa hi).trans (hadd (by norm_num [hconstant])
    (hquot (by norm_num [hconstant]) (R_mul_M _).le (mul_pos t M_pos)))
lemma widthPrice (hi:8 ≤ n):D0*M2 n ≤ R widthUnit:=by
  have p:0 ≤ D0:=by unfold D0;positivity
  have e:=inverseUp
  rw [inverseSize,hconstant] at e
  rw [widthUnit,hconstant]
  push_cast at e ⊢
  linarith [mul_le_mul_of_nonneg_left (momentHigh hi) p]
lemma Tile.widthPrice:R B.H*R widthUnit ≤ R B.w^2 :=
  (R_mu _ _).trans (rootCost _)
lemma Tile.mPos (n:ℕ):0 < R (B.m n) :=
  (Real.sqrt_pos.mpr (R_pos.mpr (Nat.succ_pos _))).trans_le (R_su2 _)
lemma Tile.price (hi:8 ≤ n) :
    1-(R B.h+R B.q)/constantC n ≤ R (B.m n)^2:=by
  refine le_trans ?_ (rootCost _)
  refine le_trans ?_ (R_le.mpr (Nat.le_succ _))
  exact hsub R_M.ge (lquot (R_add _ _).le (kPrice hi) (constantPos hi))
lemma Tile.scale (hi:8 ≤ n) :
    2*R (B.m n)*R (B.e n)*constantC n ≤ 1:=by
  have p:=B.mPos n
  have y:=constantPos hi
  have e:=lquot R_M.le (htwice (hmul (le_refl (R (B.m n))) (kPrice hi) y.le))
    (by positivity)
  rw [le_div_iff₀ (by positivity)] at e
  rw [Tile.e]
  linarith
lemma Tile.endCap (hi:8 ≤ n) :
    1+R B.Q/((1+sigma n)*n) ≤ R (B.z n)^2:=by
  have p:0 < n:=by omega
  have v:=Nat.add_pos_left M_pos (sigLow n)
  refine le_trans ?_ (rootCost _)
  exact hadd R_M.ge (hquot le_rfl ((lscale n (ladd R_M.le (sigDown hi))).trans_eq
    (mul_comm _ _)) (mul_pos p v))
lemma Tile.ready (hi:8 ≤ n):Ready n (B.box n) :=
  ⟨R_nonneg _,R_nonneg _,inverseUp,Pass.widthPrice hi,R_nonneg _,
   B.mPos _,R_nonneg _,B.price hi,B.scale hi,R_nonneg _,B.endCap hi⟩
end Tang.Pass
namespace Tang.Pass
open Tang.Path Tang.Mellin
open scoped ComplexConjugate
open Tang.FP Tang.Mean
structure Choice where
  j:ℕ
  u:ℕ
  l:ℕ
  b:ℕ
  z:ℕ
  reserve:ℕ
noncomputable def Choice.drop (n:ℕ) (B:Tile):=mu (B.e n) (B.Q-B.q)+B.w
variable (A:Choice) {n d u:ℕ} {B:Tile}
lemma Choice.downLine (n:ℕ) (B:Tile) :
    R (B.e n)*(R B.Q-R B.q)+R B.w ≤ R (Choice.drop n B):=by
  exact hadd ((mul_le_mul_of_nonneg_left (R_sub_le _ _) (R_nonneg _)).trans (R_mu _ _)) le_rfl
end Tang.Pass
namespace Tang.Pass
open Tang.Path Tang.Mellin
open scoped ComplexConjugate
open Tang.FP
noncomputable def decayBase (n:ℕ) :=
  min (md (scaled 552000) (sd2 (n*M))-scaled 660000) (M*2^15)
noncomputable def prior (n:ℕ):=qu (2*M) (max M (ed (decayBase n)))
variable {n:ℕ} {p:ℂ[X]} {F g:ℂ → ℂ}
lemma scalePos (hi:8 ≤ n):0 ≤ Pulse.width n:=by
  have h:(8:ℝ) ≤ n:=by exact_mod_cast hi
  have t:2 ≤ Real.sqrt (n:ℝ):=Real.le_sqrt_of_sq_le (by linarith)
  rw [Pulse.width]
  linarith
lemma decayPrice (hi:8 ≤ n):R (decayBase n) ≤ 2*Pulse.width n:=by
  have b:(6.6:ℝ) ≤ 5.52*Real.sqrt (n:ℝ):=by
    have:=scalePos hi
    rw [Pulse.width] at this
    linarith
  have l:=R_sd2 (n*M)
  rw [R_mul_M] at l
  refine (R_le.mpr (min_le_left _ _)).trans ?_
  refine (lsub (lmul (by norm_num [hconstant]) l) (by norm_num [hconstant]) b).trans_eq ?_
  rw [Pulse.width]
  ring
lemma maxR (a b:ℕ):R (max a b) = max (R a) (R b):=by
  rcases le_total a b with h|h
  · rw [max_eq_right h,max_eq_right (R_le.mpr h)]
  · rw [max_eq_left h,max_eq_left (R_le.mpr h)]
lemma priorPrice (hi:8 ≤ n):2/Real.exp (2*Pulse.width n) ≤ R (prior n):=by
  have p:0 < max M (ed (decayBase n)):=M_pos.trans_le (le_max_left _ _)
  refine hquot (by norm_num [FP.R_mul]) ?_ p
  rw [maxR,R_M]
  exact max_le (Real.one_le_exp (by linarith [scalePos hi]))
    ((R_ed (min_le_right _ _)).trans (Real.exp_le_exp.mpr (decayPrice hi)))
lemma priorInitial (S:Spin n p F g):1-R (prior n) ≤ ‖p.eval 0‖ :=
  (sub_le_sub_left (priorPrice S.high) _).trans
    ((Pulse.atanLower _).trans S.toInverse.terminal.le)
lemma priorDisk (S:Spin n p F g) :
    n*(1-‖p.eval 0‖^2) ≤ 2*R (n*prior n):=by
  rw [FP.R_mul]
  have h:1-‖p.eval 0‖^2 ≤ 2*R (prior n):=by
    linarith [priorInitial S,sq_nonneg (1-‖p.eval 0‖)]
  linarith [mul_le_mul_of_nonneg_left h S.toInverse.pos.le]
end Tang.Pass
namespace Tang.Pass
open Tang.Path Tang.Mellin
open scoped ComplexConjugate
open Tang.FP Tang.GammaTest
structure Gate where
  L:ℕ
  X:ℕ
noncomputable def Tile.k (n:ℕ):=qu (2*M) (M+sigLow n)
noncomputable def Tile.arc (B:Tile) (n:ℕ):=mu (Tile.k n) B.Q
noncomputable def Gate.point (A:Gate) (n:ℕ) (B:Tile) :=
  let q:=B.arc n
  qu (2*n*A.X + mu q (2*n*M+q)) (2*(n*M+q))
noncomputable def Gate.weight (A:Gate) (n:ℕ):=md A.L (A.X-n*prior n)
noncomputable def Gate.ratio (A:Gate) (n:ℕ):=qu (2*n^2*M) ((n-1)*(2*n*M-A.L))
noncomputable def Gate.G (A:Gate) (n:ℕ):=su2 (qu (pu (A.ratio n) (n-1)) (A.weight n))
noncomputable def Gate.tests (A:Gate) (n:ℕ) (B:Tile):Bool :=
  let t:=A.point n B
  decide (2*(n*prior n) < A.X ∧ A.X < n*M ∧ 0 < A.L ∧ A.L < n*M ∧
    0 < A.weight n ∧ mu t t ≤ A.weight n)
variable {n:ℕ} {p:ℂ[X]} {F g:ℂ → ℂ} (A:Gate) {B:Tile}
lemma htwiceN (n:ℕ) {x:ℝ} {a:ℕ} (h:x ≤ R a):2*n*x ≤ R (2*n*a):=by
  simpa only [Nat.cast_mul,Nat.cast_ofNat] using hscale (2*n) h
lemma eqTwice (a:ℕ):R (2*a) = 2*R a:=by
  rw [FP.R_mul 2,Nat.cast_ofNat]
lemma Tile.highK (hi:8 ≤ n):2/(1+sigma n) ≤ R (Tile.k n) :=
  hquot (by norm_num [eqTwice]) (ladd R_M.le (sigDown hi)) (Nat.add_pos_left M_pos _)
lemma Tile.arcCost (S:Spin n p F g) (b:Here n g (B.box n)) :
    2*lineSq (oddPart g) ≤ R (B.arc n):=by
  have t:=Zoom.free_cost S (Tile.highK S.high)
  have e:Zoom.free n g ≤ R B.Q:=(Zoom.free_le _ _).trans b.angle.2
  exact t.trans ((mul_le_mul_of_nonneg_left e (R_nonneg _)).trans (R_mu _ _))
lemma Gate.highPoint (hi:8 ≤ n) (B:Tile) :
    testPoint n (R (B.arc n)) (R A.X) ≤ R (A.point n B):=by
  have np:0 < n:=by omega
  have b:=Nat.add_pos_left (mul_pos np M_pos) (B.arc n)
  have e:=hadd (htwiceN n (le_refl (R A.X))) (hmul (le_refl (R (B.arc n)))
    (hadd (by simpa only [mul_one] using htwiceN n R_M.ge) (le_refl (R (B.arc n))))
    (add_nonneg (by positivity) (R_nonneg _)))
  refine hquot e ?_ (mul_pos (by decide:0 < 2) b)
  rw [eqTwice,R_add,R_mul_M]
lemma Gate.weightBound (n:ℕ) (hx:2*(n*prior n) < A.X) :
    R (A.weight n) ≤ R A.L*(R A.X-2*R (n*prior n)/2):=by
  rw [Gate.weight]
  apply (R_md _ _).trans
  rw [R_sub (by omega:n*prior n ≤ A.X),mul_div_cancel_left₀ _ (by norm_num:(2:ℝ) ≠ 0)]
end Tang.Pass
namespace Tang.Pass
open Tang.Path Tang.Mellin
open scoped ComplexConjugate
open Tang.FP Tang.GammaTest
variable {n:ℕ} {p:ℂ[X]} {F g:ℂ → ℂ} {L:ℝ}
lemma powerBase (hi:8 ≤ n) (hl:L < n) :
    ((n:ℝ)+L/(2-L/n))/(n-1) = 2*(n:ℝ)^2/((n-1)*(2*n-L)):=by
  have h:1 < (n:ℝ):=by exact_mod_cast (by omega:1<n)
  have a:0 < (n:ℝ):=by linarith
  have k:0 < 2*(n:ℝ)-L:=by linarith
  have t:=sub_pos.mpr h
  rw [show 2-L/n=(2*n-L)/n by field_simp,div_div_eq_mul_div]
  rw [eq_div_iff (mul_pos t k).ne',← mul_assoc,div_mul_cancel₀ _ t.ne',
    add_mul,div_mul_cancel₀ _ k.ne']
  ring
lemma expSquare (hi:8 ≤ n) (hl:L < n) :
    Real.exp (power n L)^2 = (2*(n:ℝ)^2/((n-1)*(2*n-L)))^(n-1):=by
  have h:1 < (n:ℝ):=by exact_mod_cast (by omega:1<n)
  have a:0 < (n:ℝ):=by linarith
  have k:0 < 2*(n:ℝ)-L:=by linarith
  have t:=sub_pos.mpr h
  let z:=2*(n:ℝ)^2/((n-1)*(2*n-L))
  have b:0 < z:=by unfold z; positivity
  have p:power n L + power n L = ((n-1:ℕ):ℝ) * Real.log z:=by
    rw [power,powerBase hi hl,Nat.cast_sub (by omega:1 ≤ n),Nat.cast_one]
    unfold z
    ring
  rw [sq,← Real.exp_add,p,Real.exp_natCast_mul,Real.exp_log b]
lemma fracNat (x n:ℕ) (h:x < n*M):R x < n:=by
  simpa only [R_mul_M] using R_lt.mpr h
variable (A:Gate)
lemma Gate.ratio_up (hi:8 ≤ n) (hl:A.L < n*M) :
    2*(n:ℝ)^2/((n-1)*(2*n-R A.L)) ≤ R (A.ratio n):=by
  have a:0 < n-1:=by omega
  have b:0 < 2*n*M-A.L:=Nat.sub_pos_of_lt (by rw [mul_assoc];omega)
  have e:=R_qu (2*n^2*M) (mul_pos a b)
  rw [R_mul_M,FP.R_mul (n-1),Nat.cast_sub (by omega:1 ≤ n),Nat.cast_one,
    R_sub (Nat.le_of_lt (Nat.sub_pos_iff_lt.mp b)),R_mul_M] at e
  push_cast at e
  exact e
lemma Gate.power_up (hi:8 ≤ n) (hl:A.L < n*M) :
    Real.exp (power n (R A.L))^2 ≤ R (pu (A.ratio n) (n-1)):=by
  have l:=fracNat _ _ hl
  have h:1 < (n:ℝ):=by exact_mod_cast (by omega:1<n)
  have k:0 < 2*(n:ℝ)-R A.L:=by linarith
  have t:=sub_pos.mpr h
  rw [expSquare hi l]
  exact (pow_le_pow_left₀ (by positivity) (A.ratio_up hi hl) _).trans (R_pu _ _)
end Tang.Pass
namespace Tang.Pass
open Tang.Path Tang.Mellin
open scoped ComplexConjugate
open Tang.FP Tang.GammaTest Tang.Mirror
variable {n:ℕ} {p:ℂ[X]} {F g:ℂ → ℂ} {B:Tile} (A:Gate)
lemma Gate.check (S:Spin n p F g) (H:Here n g (B.box n))
    (h:A.tests n B = true):‖initial g‖ ≤ R (A.G n):=by
  rw [Gate.tests] at h
  obtain ⟨hx,xn,lp,ln,wt,price⟩:=of_decide_eq_true h
  have x:=R_lt.mpr hx
  rw [eqTwice] at x
  have w:=A.weightBound n hx
  have e:0 ≤ testPoint n (R (B.arc n)) (R A.X):=by
    have:=R_nonneg (B.arc n)
    have s:=R_nonneg A.X
    unfold testPoint
    positivity
  have p₀:=(hsquare (A.highPoint S.high B) e).trans ((R_le.mpr price).trans w)
  have v:=exact_test S (priorDisk S) x (fracNat _ _ xn) (R_pos.mpr lp)
    (fracNat _ _ ln) (R_nonneg _) (Tile.arcCost S H) p₀
  rw [← initial_norm] at v
  have q:=(R_pos.mpr wt).le.trans w
  have t:=(pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)) v 2).trans
    (A.power_up S.high ln)
  rw [mul_pow,Real.sq_sqrt q] at t
  apply le_of_sq_le_sq _ (R_nonneg _)
  refine le_trans ?_ (rootCost _)
  refine le_trans ?_ (R_qu _ wt)
  rw [le_div_iff₀ (R_pos.mpr wt)]
  exact (mul_le_mul_of_nonneg_left w (sq_nonneg _)).trans t
end Tang.Pass
namespace Tang.Pass
open Tang.Path Tang.Mellin
open scoped ComplexConjugate
open Tang.FP Tang.Mirror
noncomputable def Tile.imaginary (B:Tile) (n:ℕ):=qu B.Q (3*M+sigLow n)
noncomputable def Tile.initialBound (B:Tile) (n G:ℕ) :=
  sd2 (qd M G-B.imaginary n)
variable {n G:ℕ} {p:ℂ[X]} {F g:ℂ → ℂ} {B:Tile}
lemma Tile.imaginaryPrice (S:Spin n p F g) (H:Here n g (B.box n)) :
    (g 0).im^2 ≤ R (B.imaginary n):=by
  have p:=sig S.high
  have l:=(S.hardy.angularCharges S.high).1.trans H.angle.2
  rw [mul_comm] at l
  refine ((le_div_iff₀ (by unfold sigma; linarith:(0:ℝ) < 3+sigma n)).mpr l).trans ?_
  refine hquot (le_refl (R B.Q)) (ladd ?_ (sigDown S.high))
    (Nat.add_pos_left (mul_pos (by decide:0 < 3) M_pos) _)
  norm_num [R_mul_M]
lemma initialPos (S:Spin n p F g):0 < ‖initial g‖:=by
  linarith [initial_lower S]
lemma inverseCharge (S:Spin n p F g) (e:‖initial g‖ ≤ R G) :
    R (qd M G) ≤ (g 0).re^2+(g 0).im^2:=by
  refine (lquot R_M.le e (initialPos S)).trans ?_
  rw [div_le_iff₀ (initialPos S),mul_comm,Zoom.reciprocal S]
lemma Tile.atZero (S:Spin n p F g) (H:Here n g (B.box n))
    (e:‖initial g‖ ≤ R G) :
    R (B.initialBound n G) ≤ (g 0).re:=by
  have r:=lsub (inverseCharge S e) (Tile.imaginaryPrice S H) (by nlinarith)
  rw [add_sub_cancel_right] at r
  exact (R_sd2 _).trans ((Real.sqrt_le_sqrt r).trans_eq
    (Real.sqrt_sq S.initial))
theorem Gate.floor (A:Gate) (S:Spin n p F g) (H:Here n g (B.box n))
    (h:A.tests n B = true):Floor n g (B.box n) (R (B.initialBound n (A.G n))) :=
  start (B.ready S.high) H (Tile.atZero S H (A.check S H h))
end Tang.Pass
namespace Tang.Pass
open Tang.Path Tang.Mellin
open scoped ComplexConjugate
open Tang.FP
noncomputable def Tile.rate (B:Tile) (n:ℕ) :=
  min (B.w/2) (max (su2 (mu B.h widthUnit)/2) (qu widthUnit (4*B.e n)))+1
noncomputable def chargeLine (z m u:ℕ):=z+qu (mu widthUnit u) (4*z)+m
noncomputable def Tile.reject (B:Tile) (n d:ℕ):Bool :=
  let z:=B.rate n
  let m:=B.m n
  decide (chargeLine z m B.h < d ∧
    chargeLine z m B.H < d+md (B.e n) (B.H-B.h))
variable {n d z:ℕ} {p:ℂ[X]} {F g:ℂ → ℂ} {B:Tile}
lemma chargePrice (p:0 < z) (m u:ℕ) :
    R z + R widthUnit*R u/(4*R z) + R m ≤ R (chargeLine z m u):=by
  have h:=(R_mu widthUnit u)
  have a:=hquot h (le_refl (R (4*z))) (mul_pos (by decide:0 < 4) p)
  rw [FP.R_mul 4,Nat.cast_ofNat] at a
  exact hadd (hadd le_rfl a) le_rfl
lemma Tile.sorted (H:Here n g (B.box n)):B.h ≤ B.H ∧ B.q ≤ B.Q :=
  ⟨R_le.mp (H.charge.1.trans H.charge.2),R_le.mp (H.angle.1.trans H.angle.2)⟩
theorem Tile.finish (S:Spin n p F g) (H:Here n g (B.box n))
    (f:Floor n g (B.box n) (R d)) (h:B.reject n d = true):False:=by
  rw [Tile.reject] at h
  obtain ⟨l,r⟩:=of_decide_eq_true h
  have zp:0 < B.rate n:=Nat.succ_pos _
  have a:=(chargePrice zp (B.m n) B.h).trans_lt (R_lt.mpr l)
  have b:=((chargePrice zp (B.m n) B.H).trans_lt (R_lt.mpr r)).trans_le
    (ladd (le_refl (R d)) (lmul (le_refl (R (B.e n))) (R_sub (Tile.sorted H).1).le))
  apply exclude S (B.ready S.high) H f (R_pos.mpr zp)
  · exact lt_sub_iff_add_lt.mpr a
  change R (B.rate n) + R widthUnit*R B.H/(4*R (B.rate n)) <
    R d-R (B.m n)+R (B.e n)*(R B.H-R B.h)
  linarith
end Tang.Pass
namespace Tang.Pass
open Tang.Path Tang.Mellin
open scoped ComplexConjugate
open Tang.FP
noncomputable def lineLimit:=scaled 162000
noncomputable def realLimit:=scaled 50000
noncomputable def angularLimit:=scaled 96000
noncomputable def Gate.read (z:ℕ):Gate :=
  ⟨(z/10^13)*10^29,(z%10^13)*10^18⟩
noncomputable def Gate.over (A:Gate) (n:ℕ) (B:Tile):Bool :=
  A.tests n B && B.reject n (B.initialBound n (A.G n))
noncomputable def band (n h q:ℕ):ℕ → List ℕ → ℕ → Bool
 | a,[],_ => decide (q ≤ a)
 | a,b::v,z =>
   (Gate.read (z%10^15)).over n ⟨h,lineLimit,a,b⟩ &&
     band n h q b v (z/10^15)
variable {n:ℕ} {p:ℂ[X]} {F g:ℂ → ℂ}
lemma realLow (S:Spin n p F g):0 ≤ realCost n g:=Scalar.quarter S
lemma angleLow (S:Spin n p F g):0 ≤ angular n g :=
  (Zoom.free_nonneg S).trans (Zoom.free_le _ _)
lemma priceLimit (S:Spin n p F g):kappa n g < R lineLimit:=by
  have h:(8:ℝ) ≤ n:=by exact_mod_cast S.high
  have l:1.844/(n:ℝ) ≤ 1.844/8 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) h
  exact S.kBound.trans_lt ((priceKappa S.high).trans_lt (by
    rw [lineLimit,hconstant];push_cast;linarith))
lemma realHigh (S:Spin n p F g):realCost n g ≤ R lineLimit :=
  (sub_le_self _ (angleLow S)).trans (priceLimit S).le
lemma bandLimit (S:Spin n p F g) {h q:ℕ} (v:List ℕ)
    (e:R h ≤ realCost n g) {a z:ℕ} (f:R a ≤ angular n g)
    (r:band n h q a v z = true):R q ≤ angular n g:=by
  induction v generalizing a z with
  | nil =>
    rw [band] at r
    exact (R_le.mpr (of_decide_eq_true r)).trans f
  | cons b v ih =>
    rw [band,Gate.over,Bool.and_eq_true,Bool.and_eq_true] at r
    rcases le_total (R b) (angular n g) with p|p
    · exact ih p r.2
    let B:Tile:=⟨h,lineLimit,a,b⟩
    have u:Here n g (B.box n):=⟨⟨e,realHigh S⟩,⟨f,p⟩⟩
    exact (Tile.finish S u ((Gate.read _).floor S u r.1.1) r.1.2).elim
noncomputable def wall (n z:ℕ):Bool :=
  band n 0 lineLimit angularLimit [scaled 113000,scaled 138000,lineLimit] z &&
  band n realLimit angularLimit 0
    [scaled 3000,scaled 8000,scaled 17000,scaled 33000,scaled 60000,angularLimit] (z/10^45)
lemma wallCheck (S:Spin n p F g) {z:ℕ} (h:wall n z = true) :
    realCost n g < R realLimit ∧ angular n g < R angularLimit:=by
  rw [wall,Bool.and_eq_true] at h
  have p:R 0 ≤ realCost n g:=by rw [R_zero];exact realLow S
  have q:R 0 ≤ angular n g:=by rw [R_zero];exact angleLow S
  have r:angular n g < R angularLimit:=by
    by_contra! b
    exact (S.chargeUpper.trans (priceLimit S)).not_ge (bandLimit S _ p b h.1)
  exact ⟨lt_of_not_ge fun b => r.not_ge (bandLimit S _ b q h.2),r⟩
end Tang.Pass
namespace Tang.Pass
open Tang.FP
noncomputable def batch (ok:ℕ → ℕ → Bool) (u:ℕ):ℕ → List ℕ → Bool
  | a,[] => decide (u ≤ a)
  | a,z::v => ok a z && batch ok u (a+1) v
lemma batchCheck {ok:ℕ → ℕ → Bool} {u n a:ℕ} {v:List ℕ}
    (lo:a ≤ n) (hi:n < u) (h:batch ok u a v = true) :
    ∃ z,ok n z = true:=by
  induction v generalizing a with
  | nil =>
    rw [batch] at h
    have p:=of_decide_eq_true h
    omega
  | cons z v ih =>
    rw [batch,Bool.and_eq_true] at h
    rcases lo.eq_or_lt with e|e
    · exact ⟨z,e ▸ h.1⟩
    exact ih e h.2
noncomputable def highRows:List ℕ:=[
  463413174180685423486543465190393516091753525373502749491857363506773529896363564373627690573804588256318533643906623074493525280064335,
  473420753046310423417981420591393482203272119373486806484889373601919491030363562540086722583667659998713543571548212463503503946227701,
  483448929953132433479262791420393454726738005383577333380362373595946054999373661265990573603762922261472553539786022355513510331882219,
  493492049447335433433127752378403539235493091383566062480339373590880795887373659489675042613719263663284563537254710472513398592977931,
  493418970934854443508695672480403519825733307383556597986544383687975146549373657931350378623706098930301573556243343834523442507502501,
  503483490763088443475498572443403503393298052393651434930381383684197292198373656577095449633715927617699583591377123762533497208551001,
  503429876321114443447106579521413595041752288393644339078743383680942518256383755836457944633583563899942583494033133069533428279319695,
  503383539744302443422550159674413582519874998393638183722129383678113566381383754778632060643628184901296593553852028422543499717139280,
  513465896562682453512255658007413571570158189393632795405179383675634048987383753848848276653683246715470593479482720325543446938399241,
  513429653872251453492916499732413561914675025393628040031059393774436421884383753026229792653593647293872603554817399630543400447649953,
  513397499330267453475751464133413553336996022403725935601420393772435502357383752293774926663666660848616603496067760399553487039857601,
  513368776786916453460413225924413545666235017403722052230474393770644417996383751637688931663594976459304603443479071517553449667518989,
  523462849062875453446624664720423642995997453403718557233251393769031908625383751046750449663530226175502613533888272657553416071786600,
  523439123426951453434162012401423636595686704403715395129943393767572581176383750511781009673621317958797613490769198176553385705670444,
  523417580657038463531718718512423630779438611403712520509175393766245615125393850304758814673567856255477613451555860230553358123205038,
  523397932236628463521155840821423625470732640403709895852433393765033787842393849848421080673518903143325613415735658907563457565099871,
  523379938413911463511480521769423620605859608403707489895197393763922734827393849429980426683620666614731623517592829763563434212894892,
  523363398308364463502585307869423616131349413403705276378114393762900383113393849044907112683579278895267623487185049878563412743343611,
  523348142332819463494379429721423612001993737403703233084900393761956513190393848689363675683540992583543623459108426212563392937014530,
  533450991772391463486785683576423608179309526403701341093442393761082417153393848360078386683505465006916623433102956513563374607370242,
  533437673321444463479737987174423604630332943403699584187162393760270629511393848054245152693616184477132623408946103041563357594816822,
  533425281272139463473179445752423601326663815403697948388127393759514713390393847769443761693585428025162633518324545556573463716717398,
  533413722109573463467060808177423598243701971403696421583566393758809089326393847503575884693556676944741633497198894463573448756497891,
  533402914507435463461339224377423595360031976403694993224724403858710577364393847254813347693529738519194633477432437396573434767308870,
  533392787403265463455977237632423592656923689413794930220077403858075363925393847021556042693504444178639633458897458708573421657419592,
  533383278427522463450941961493423590117923978413793639788446403857478575783393846802397453693480645811310633441481815615573409346317191,
  533374332612789463446204403033433690534856761413792425221547403856916826947393846596096241703599160534183633425086628330573397763040689,
  533365901326504463441738902939433688226440820413791280017067403856387118071393846401552688703578038833834633409624370354573386844803641,
  533357941383286473544090205454433686046472640413790198395457403855886782779393846217789059703558068764183633395017280176573376535848665,
  533350414302547473540014373653433683984516923413789175202191403855413442694393846043933142703539157700424643510314966191573366786489517,
  533343285684367473536154047739433682031239400413788205825460403854964969560393845879204384703521222759682643497144614410573357552305800,
  543450899592629473532492569138433680178265296413787286126555403854539453193393845722902153703504189546897643484648088761573348793462669,
  543444373410494473529014953729433678418059084413786412380692403854135174243393845574395763703487991090237643472774807365573340474133420,
  543438167404033473525707686541433676743821896413785581226513403853750580929393845433115958703472566933377643461479139990583451761109618,
  543432258562113473522558545947433675149403618413784789622801403853384269108393845298547604713596051119034643450719815395583444132949314,
  543426626028246473519556452512433673629227290413784034811239403853034965119393845170223405713582052703277643440459411943583436861026442,
  543421250854053473516691338571433672178223838413783314284258403852701510965393845047718480713568681032165643430663918131583429920932713,
  543416115785833473513954035274433670791775525413782625757162403852382851472393844930645648713555894656772643421302352072583423290441707,
  543411205079162473511336174451433669465666804413781967143902403852078023119393844818651342713543655722362643412346430896583416949270227,
  543406504337328473508830103047433668196041447413781336535941403851786144300393844711412036713531929585613643403770282579583410878870327,
  543402000370087473506428808314433666979365054413780732183757403851506406793393844608631118713520684479888643395550193979583405062247507,
  543397681069826473504125852204433665812392155413780152480618403851238068280393844510036150713509891221629643387664389870583399483801308,
  543393535302680473501915313658433664692137272413779595948303403850980445764403944541391010713499522952097643380092838609583394129185157,
  543389552812534473499791737728433663615849387413779061224501403850732909755403944448079446713489554909567643372817080760583388985182791,
  543385724136162473497750090583433662580989366413778547051666403850494879133403944358349510713479964227882653492238383891583384039599029,
  543382040528039473495785719632433661585209942413778052267134403850265816584403944271998829713470729757837653485467740525583379281162968,
  543378493893538473493894318097433660626337919413777575794342403850045224554403944188839996713461831908456653478947369281583374699442002,
  543375076729466473492071893461433659702358333413777116634994403849832641631403944108699213713453252505593653472663622082583370284765262,
  543371782070999473490314739316433658811400302413776673862081403849627639326403944031415079723580540964570653466603826909583366028155302,
  543368603444230473488619410177433657951724372413776246613623403849429819186403943956837501723572569050119653460756201975583361921267013,
  543365534823654473486982698916433657121711172413775834087066403849238810205403943884826721723564868838442653455109778805583357956332883,
  543362570593997473485401616497433656319851229413775435534250403849054266503403943815252444723557426617814653449654333162583354126113850,
  543359705515874473483873373742433655544735795413775050256871403848875865235403943747993046723550229586778653444380322907583350423855094,
  543356934694850473482395364905433654795048585413774677602398403848703304699403943682934869723543265779650653439278831984583346843246190,
  543354253553503473480965152825433654069558312413774316960385403848536302639403943619971576723536523999234653434341519848583343378385140,
  543351657806158473479580455517433653367111932413773967759127403848374594699403943559003571723529993755953653429560575714583340023745842,
  543349143436006473478239134006433652686628529413773629462638403848217933028403943499937476723523665212684653424928677112583336774148617,
  543346706674334473476939181297433652027093756413773301567901403848066085010403943442685647723517529134683653420438952273583333624733473,
  543344343981666473475678712353433651387554792413772983602373403847918832112403943387165749723511576844064653416084945942583330570935807,
  543342052030582473474455954962433650767115745413772675121711403847775968835403943333300353723505800178354653411860588266593444226961440,
  543339827690074473473269241426433650164933461413772375707700403847637301753403943281016577723500191452694653407760166418593441316579980,
  553449553685443473472117000961433649580213699413772084966355403847502648641403943230245762723494743425338653403778298713593438490755558,
  553447422313061473470997752762433649012207637413771802526200403847371837679403943180923164723489449266090653399909910925593435745854537,
  553445351165911473469910099648433648460208667413771528036675403847244706713403943132987683723484302527423653396150214626593433078448608,
  553443337726415473468852722241433647923549465413771261166689403847121102591403943086381606723479297117985653392494687324593430485300485,
  553441379615416473467824373624433647401599297413771001603282403847000880542403943041050382723474427278290653388939054237593427963350774,
  553439474582789473466823874434433646893761542413770749050408403846883903614403942996942403723469687558375653385479271549593425509705923,
  553437620498812473465850108347433646399471419413770503227798403846770042149403942954008810723465072797238653382111511007593423121627126,
  553435815346215473464902017920433645918193892413770263869933403846659173310403942912203310723460578103899653378832145730593420796520115,
  553434057212859473463978600763433645449421733413770030725076403846551180632403942871482016723456198839935653375637737134593418531925743,
  553432344284965473463078905998433644992673742413769803554398403846445953617403942831803285723451930603351653372525022857593416325511302,
  553430674840879473462202030991433644547493098413769582131153403846343387356403942793127581723447769213680653369490905603593414175062494,
  553429047245287473461347118336433644113445831413769366239932403846243382180403942755417342723443710698191653366532442828593412078476013,
  553427459943874473460513353051433643690119415413769155675956403846145843338403942718636860733572775275874653363646837184593410033752672,
  553425911458369473459699959989433643277121456413768950244430403846050680697403942682752166733568920343181663484714665715593408038991039,
  553424400381946473458906201432433642874078483413768749759944403845957808461403942647730923733565157542585663481952027882593406092381533,
  553422925374965473458131374861433642480634816413768554045913403845867144917403942613542337733561483603845663479255077727593404192200942,
  553421485161003473457374810878433642096451520413768362934059403845778612194403942580157058733557895409938663476621498318593402336807329,
  553420078523171483561113606570433641721205434413768176263925403845692136039403942547547100733554389988174663474049080490593400524635297,
  553418704300679483560376092055433641354588261413767993882429403845607645610403942515685763733550964501930663471535716647593398754191576,
  553417361385645483559655368108433640996305725413767815643446403845525073281403942484547559733547616242939663469079394991593397024050921,
  553416048720110483558950867748433640646076780413767641407414403845444354463403942454108142733544342624102663466678194131593395332852274,
  553414765293258483558262049239433640303632877413767471040969403845365427436403942424344250733541141172778663464330278066593393679295197,
  553413510138819483557588394697433639968717276413767304416611403845288233189403942395233641733538009524514663462033891484593392062136526,
  553412282332642483556929408800433639641084406413767141412378403845212715275403942366755038733534945417184663459787355380593390480187260,
  553411080990425483556284617565433639320499261413766981911551403845138819672403942338888080733531946685507663457589062947593388932309637,
  553409905265586483555653567213433639006736840413766825802378403845066494656403942311613269733529011255912663455437475742593387417414402,
  553408754347278483555035823107433638699581617413766672977807403844995690677403942284911928733526137141727663453331120079593385934458252,
  553407627458521483554430968749433638398827054413766523335248403844926360250403942258766159733523322438667663451268583659593384482441438,
  553406523854451483553838604844433638104275130413766376776338403844858457844403942233158800733520565320605663449248512405593383060405511,
  553405442820677483553258348425433637815735911413766233206726403844791939786403942208073387733517864035594663447269607491593381667431215,
  553404383671740483552689832020433637533027138413766092535873403844726764167403942183494123733515216902139663445330622551593380302636500]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma highCheck:batch wall 100 8 highRows = true:=by decide +kernel
open Polynomial
theorem smallBox {n:ℕ} {p:ℂ[X]} {F g:ℂ → ℂ} (S:Spin n p F g)
    (up:n < 100):realCost n g < R realLimit ∧ angular n g < R angularLimit:=by
  obtain ⟨z,h⟩:=batchCheck S.high up highCheck
  exact wallCheck S h
end Tang.Pass
namespace Tang.Pass
open Tang.Path Tang.Mellin
open scoped ComplexConjugate
open Tang.FP
noncomputable def protect (P:ℕ):=1-1/(P:ℝ)
variable {n d P:ℕ} {p:ℂ[X]} {F g:ℂ → ℂ} {B:Tile}
lemma protectPos (h:1 < P):0 < protect P:=by
  have p:1 < (P:ℝ):=by exact_mod_cast h
  rw [protect,sub_pos,one_div]
  exact inv_lt_one_of_one_lt₀ p
lemma protectHigh (P:ℕ):protect P ≤ 1:=sub_le_self _ (by positivity)
lemma precisionScale {x y w P n:ℕ} (h:0 < P)
    (p:P*(M^n*w) ≤ x*y^n) :
    R w ≤ (1-protect P)*R x*R y^n:=by
  have t:0 < (P:ℝ):=by exact_mod_cast h
  have:=MR_pos
  have q:(P:ℝ)*((M:ℝ)^n*(w:ℝ)) ≤ x*(y:ℝ)^n:=by exact_mod_cast p
  rw [protect,sub_sub_cancel,R,R,R,div_pow]
  field_simp
  linarith
end Tang.Pass
end
section
namespace Tang.Node
open Tang.Path Tang.Mellin Tang.FP Tang.Pass
open scoped ComplexConjugate
noncomputable def base:ℕ:=10^6
noncomputable def baseSquare:ℕ:=base^2
noncomputable def coord (a:ℕ):=2*Real.log ((a:ℝ)/base)
lemma base_pos:0 < base:=by decide
lemma base_real:0 < (base:ℝ):=by exact_mod_cast base_pos
lemma sq_pos:0 < baseSquare:=pow_pos base_pos _
lemma sq_real:0 < (baseSquare:ℝ):=by exact_mod_cast sq_pos
variable {a b:ℕ}
lemma real_hi (h:base < a):(base:ℝ) < a:=by exact_mod_cast h
lemma coord_pos (h:base < a):0 < coord a:=by
  have x:=Real.log_pos ((one_lt_div base_real).mpr (real_hi h))
  unfold coord
  positivity
lemma expHalf (h:base < a):Real.exp (coord a / 2) = (a:ℝ)/base:=by
  rw [coord,mul_div_cancel_left₀ _ (by norm_num:(2:ℝ) ≠ 0),
    Real.exp_log (div_pos (base_real.trans (real_hi h)) base_real)]
lemma expCoord (h:base < a) :
    Real.exp (coord a) = (a:ℝ)^2/baseSquare:=by
  rw [show coord a = coord a/2+coord a/2 by ring,Real.exp_add,expHalf h,
    ← sq,div_pow,baseSquare,Nat.cast_pow]
lemma expRad (h:base < a) :
    Real.exp (-coord a) = (baseSquare:ℝ)/a^2:=by
  rw [Real.exp_neg,expCoord h,inv_div]
lemma expGrowth (h:base < a) (n:ℕ) :
    Real.exp (n*coord a/2) = (a:ℝ)^n/(base:ℝ)^n:=by
  rw [mul_div_assoc,Real.exp_natCast_mul,expHalf h,div_pow]
lemma coshCoord (h:base < a) :
    Real.cosh (coord a) =
      (((a:ℝ)^2)^2+(baseSquare:ℝ)^2)/(2*a^2*baseSquare):=by
  have p:=base_real.trans (real_hi h)
  have:=sq_real
  rw [Real.cosh_eq,expCoord h,expRad h]
  field_simp
lemma coshGap (h:base < a) :
    Real.cosh (coord a)-1 = ((a:ℝ)^2-baseSquare)^2/(2*a^2*baseSquare):=by
  have p:=base_real.trans (real_hi h)
  have:=sq_real
  rw [coshCoord h]
  field_simp
  ring
end Tang.Node
namespace Tang.Node
open Tang.Path Tang.Mellin Tang.FP Tang.Pass
open scoped ComplexConjugate
noncomputable def distanceSquare (x y:ℕ):=x-y+(y-x)
variable {x y a b:ℕ}
lemma distanceValue (x y:ℕ) :
    (distanceSquare x y:ℝ) = |(x:ℝ)-y|:=by
  rw [distanceSquare]
  rcases le_total x y with h|h
  · rw [Nat.sub_eq_zero_of_le h,zero_add,Nat.cast_sub h,abs_sub_comm,
      abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr h))]
  rw [Nat.sub_eq_zero_of_le h,add_zero,Nat.cast_sub h,
    abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr h))]
lemma squareAbove (h:base < a):baseSquare < a^2 :=
  Nat.pow_lt_pow_left h (by decide:2 ≠ 0)
end Tang.Node
namespace Tang.Node
open Tang.Path Tang.Mellin Tang.FP Tang.Pass
open scoped ComplexConjugate
variable {α:Type}
noncomputable def chargeSum (f:α → ℕ):List α → ℕ
  | [] => 0
  | x::l => f x + chargeSum f l
noncomputable def productCost (f:α → ℕ):List α → ℕ
  | [] => 1
  | x::l => f x * productCost f l
noncomputable def allChecks (f:α → Bool):List α → Bool
  | [] => true
  | x::l => f x && allChecks f l
lemma sumPrice (f:α → ℕ) (l:List α) :
    R (chargeSum f l) = ∑ i:Fin l.length,R (f (l.get i)):=by
  induction l with
  | nil => simp [chargeSum]
  | cons x l ih => simp [chargeSum,R_add,Fin.sum_univ_succ,ih]
lemma productPrice (f:α → ℕ) (l:List α) :
    (productCost f l:ℝ) = ∏ i:Fin l.length,(f (l.get i):ℝ):=by
  induction l with
  | nil => simp [productCost]
  | cons x l ih => simp [productCost,Fin.prod_univ_succ,ih]
lemma checkPrice {f:α → Bool} {l:List α} (h:allChecks f l = true)
    (i:Fin l.length):f (l.get i) = true:=by
  induction l with
  | nil => exact Fin.elim0 i
  | cons x l ih =>
    rw [allChecks,Bool.and_eq_true] at h
    refine Fin.cases ?_ (fun j => ?_) i
    · exact h.1
    · exact ih h.2 j
noncomputable def increasing (f:α → ℕ):ℕ → List α → Bool
  | _,[] => true
  | a,x::l => decide (a < f x) && increasing f (f x) l
lemma increased {f:α → ℕ} {l:List α} {a:ℕ} (h:increasing f a l = true) :
    (∀ i,a < f (l.get i)) ∧ StrictMono (fun i => f (l.get i)):=by
  induction l generalizing a with
  | nil =>
    exact ⟨fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩
  | cons x l ih =>
    rw [increasing,Bool.and_eq_true] at h
    have p:=of_decide_eq_true h.1
    obtain ⟨u,v⟩:=ih h.2
    constructor
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · exact p
      · exact p.trans (u j)
    intro i j
    refine Fin.cases ?_ (fun k => ?_) i <;>
      refine Fin.cases ?_ (fun m => ?_) j
    · intro w
      exact (lt_irrefl _ w).elim
    · exact fun _ => u _
    · intro w
      exact (not_lt_of_ge (Fin.zero_le _) w).elim
    · exact fun w => v (Fin.succ_lt_succ_iff.mp w)
end Tang.Node
namespace Tang.Node
open Tang.Path Tang.Mellin Tang.FP Tang.Pass
open scoped ComplexConjugate
open Finset
structure Spot where
  a:ℕ
  y:ℕ
variable {l:List Spot}
end Tang.Node
namespace Tang.Node
open Tang.Path Tang.Mellin Tang.FP Tang.Pass
open scoped ComplexConjugate
variable {n:ℕ} {l:List Spot}
noncomputable def Spot.time (z:Spot) (n:ℕ):=n*Real.log (R z.y)
lemma Spot.time_eval {z:Spot} (p:M ≤ z.y) (n:ℕ) :
    Real.exp (-z.time n) = (M:ℝ)^n/(z.y:ℝ)^n:=by
  rw [Spot.time,Real.exp_neg,Real.exp_natCast_mul,Real.exp_log (R_pos.mpr (M_pos.trans_le p)),
    R,div_pow,inv_div]
noncomputable def withTime (n A y:ℕ):=A*M^n/y^n+1
lemma ceilScale (a x:ℕ) {y:ℕ} (p:0 < y) :
    R a * ((x:ℝ)/y) ≤ R (a*x/y+1):=by
  refine le_trans ?_ (R_ceil _ p)
  rw [R,R,Nat.cast_mul]
  exact le_of_eq (by ring)
lemma withTime_up {z:Spot} (p:M ≤ z.y) (n A:ℕ) :
    R A * Real.exp (-z.time n) ≤ R (withTime n A z.y):=by
  rw [Spot.time_eval p]
  simpa only [withTime,Nat.cast_pow] using ceilScale A (M^n) (pow_pos (M_pos.trans_le p) n)
end Tang.Node
namespace Tang.Node
open Tang.Path Tang.Mellin Tang.FP Tang.Pass
open scoped ComplexConjugate
open Tang.Mirror
variable {s y P t:ℝ}
lemma errorReal (p:1 < P) (v:0 < y)
    (b:P*s < (P-1)*y) (n:ℕ) :
    errorTerm n (1-1/P) (s/y) =
      (2*P-1)*(n-1)*s/((P-1)*((P-1)*y-P*s)):=by
  have h:0 < P:=by linarith
  have a:=sub_pos.mpr p
  have z:=sub_pos.mpr b
  have r:1-1/P = (P-1)/P:=by rw [sub_div,div_self h.ne']
  have d:1-s/y/((P-1)/P) = ((P-1)*y-P*s)/((P-1)*y):=by
    field_simp
  have e:1/((P-1)/P)^2-1 = (2*P-1)/(P-1)^2:=by
    field_simp
    ring
  rw [errorTerm,excess,r,d,e]
  field_simp
lemma allowanceReal (p:1 < P) {w:ℝ} (q:0 < w) (b:(2*P-1)*t*s < w) :
    allowance (1-1/P) ((2*P-1)*t*s/w) = P*t*s/(w-(2*P-1)*t*s):=by
  have a:0 < 2*P-1:=by linarith
  have h:0 < P:=by linarith
  have z:=sub_pos.mpr b
  rw [allowance,show 1+(1-1/P) = (2*P-1)/P by field_simp;ring,
    show 1-(2*P-1)*t*s/w = (w-(2*P-1)*t*s)/w by rw [sub_div,div_self q.ne']]
  field_simp
lemma allowedReal (p:1 < P) (v:0 < y)
    (b:P*s < (P-1)*y):s/y < 1-1/P:=by
  have h:0 < P:=by linarith
  rw [show 1-1/P = (P-1)/P by rw [sub_div,div_self h.ne'],div_lt_div_iff₀ v h]
  rwa [mul_comm]
end Tang.Node
namespace Tang.Node
open Tang.Path Tang.Mellin Tang.FP Tang.Pass
open scoped ComplexConjugate
open Tang.Mirror
noncomputable def errCore (P a:ℕ):=(P-1)*((P-1)*a^2-P*baseSquare)
noncomputable def errPart (n P:ℕ):=(2*P-1)*(n-1)*baseSquare
noncomputable def errTop (n P:ℕ):=P*(n-1)*baseSquare
noncomputable def errBottom (n P a:ℕ):=errCore P a-errPart n P
variable {n P a:ℕ}
lemma corePos (h:0 < errBottom n P a):0 < errCore P a :=
  lt_of_le_of_lt (Nat.zero_le _) (Nat.sub_pos_iff_lt.mp h)
lemma coreGap (h:0 < errBottom n P a) :
    P*baseSquare < (P-1)*a^2:=by
  have e:=corePos h
  by_contra! b
  rw [errCore,Nat.sub_eq_zero_of_le b,mul_zero] at e
  exact lt_irrefl _ e
lemma gapReal (hp:1 < P) (h:0 < errBottom n P a) :
    (P:ℝ)*baseSquare < (P-1)*(a:ℝ)^2:=by
  have v:=Nat.cast_lt (α:=ℝ) |>.mpr (coreGap h)
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub hp.le,Nat.cast_one,Nat.cast_pow] at v
  exact v
lemma radiusGap (hp:1 < P) (ha:base < a) (h:0 < errBottom n P a) :
    Real.exp (-coord a) < protect P:=by
  rw [expRad ha,protect]
  exact allowedReal (by exact_mod_cast hp) (sq_pos_of_pos (base_real.trans (real_hi ha))) (gapReal hp h)
lemma partVal (hi:8 ≤ n) (hp:1 < P) :
    (errPart n P:ℝ) = (2*P-1)*((n:ℝ)-1)*baseSquare:=by
  rw [errPart,Nat.cast_mul,Nat.cast_mul,Nat.cast_sub (by omega:1 ≤ 2*P),
    Nat.cast_sub (by omega:1 ≤ n),Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat]
lemma coreVal (hp:1 < P) (h:0 < errBottom n P a) :
    (errCore P a:ℝ) = (P-1)*((P-1)*(a:ℝ)^2-P*baseSquare):=by
  rw [errCore,Nat.cast_mul,Nat.cast_sub (coreGap h).le,Nat.cast_mul,
    Nat.cast_mul,Nat.cast_sub hp.le,Nat.cast_one,Nat.cast_pow]
lemma termVal (hi:8 ≤ n) (hp:1 < P) (ha:base < a) (h:0 < errBottom n P a) :
    errorTerm n (protect P) (Real.exp (-coord a)) = (errPart n P:ℝ)/errCore P a:=by
  rw [expRad ha,protect,partVal hi hp,coreVal hp h]
  exact errorReal (by exact_mod_cast hp) (sq_pos_of_pos (base_real.trans (real_hi ha))) (gapReal hp h) _
lemma safe (hi:8 ≤ n) (hp:1 < P) (ha:base < a) (h:0 < errBottom n P a) :
    errorTerm n (protect P) (Real.exp (-coord a)) < 1:=by
  rw [termVal hi hp ha h,div_lt_one (by exact_mod_cast corePos h:0 < (errCore P a:ℝ))]
  exact_mod_cast Nat.sub_pos_iff_lt.mp h
lemma errVal (hi:8 ≤ n) (hp:1 < P) (ha:base < a) (h:0 < errBottom n P a) :
    allowance (protect P) (errorTerm n (protect P) (Real.exp (-coord a))) =
      (errTop n P:ℝ)/errBottom n P a:=by
  have p:(errPart n P:ℝ) < errCore P a:=by exact_mod_cast Nat.sub_pos_iff_lt.mp h
  rw [termVal hi hp ha h,protect,errTop,errBottom,Nat.cast_sub (Nat.sub_pos_iff_lt.mp h).le,
    Nat.cast_mul,Nat.cast_mul,Nat.cast_sub (by omega:1 ≤ n),Nat.cast_one]
  rw [partVal hi hp] at p ⊢
  exact allowanceReal (by exact_mod_cast hp) (by exact_mod_cast corePos h) p
end Tang.Node
namespace Tang.Node
open Tang.Path Tang.Mellin Tang.FP Tang.Pass
open scoped ComplexConjugate
variable {n d:ℕ} {p:ℂ[X]} {F g:ℂ → ℂ} {B:Tile}
  {l:List ℕ} {a:ℕ}
lemma onList {α:Type} {l:List α} {x:α} {f:α → Bool}
    (h:allChecks f l = true) (v:x ∈ l):f x = true:=by
  obtain ⟨i,rfl⟩:=List.mem_iff_get.mp v
  exact checkPrice h i
end Tang.Node
namespace Tang.Node
open Tang.Path Tang.Mellin Tang.FP Tang.Pass
open scoped ComplexConjugate
open Tang.Mirror
noncomputable def radiusLow (P:ℕ):=qd (P-1) P
noncomputable def correctionBase (n P:ℕ):=md (n*scaled 90000) (radiusLow P)
noncomputable def correctionOne (n P:ℕ) :=
  (n-2)*scaled 50000+qu (2^(n-2)*M) (correctionBase n P)
noncomputable def correctionTwo (n P G:ℕ):=qu (4*n*(n-1)*G) (radiusLow P)
noncomputable def sineTop (n P G:ℕ) :=
  min (correctionOne n P) (correctionTwo n P G)/P+1
noncomputable def radialRoot (x:ℕ):=sd2 (M-mu x x)
noncomputable def turn (n P G:ℕ):=qu (sineTop n P G) (radialRoot (sineTop n P G))
noncomputable def discLow (P δ:ℕ) :=
  qd (2*M-mu δ δ) (M+qu M (radiusLow P))
noncomputable def correctionCheck (n P G:ℕ):Bool :=
  let s:=sineTop n P G
  decide (0 < radiusLow P ∧ 0 < correctionBase n P ∧ s < M ∧
    0 < radialRoot s ∧ turn n P G ≤ M)
variable {n P G δ:ℕ}
lemma lowRadius (hp:1 < P):R (radiusLow P) ≤ protect P:=by
  have p:0 < P:=by omega
  have h:(P:ℝ) ≠ 0:=by exact_mod_cast p.ne'
  refine (qd_nat _ p).trans_eq ?_
  rw [protect,Nat.cast_sub hp.le,Nat.cast_one,sub_div,div_self h]
lemma correctionOneUp (hi:8 ≤ n) (hp:1 < P) (b:0 < correctionBase n P) :
    ((n:ℝ)-2)/2 + 2^(n-2)/(0.90*n*protect P) ≤ R (correctionOne n P):=by
  refine hadd ?_ (hquot ?_ ?_ b)
  · rw [FP.R_mul (n-2),Nat.cast_sub (by omega:2 ≤ n),hconstant]
    push_cast
    exact le_of_eq (by ring)
  · rw [R_mul_M,Nat.cast_pow,Nat.cast_ofNat]
  · exact lmul (by rw [FP.R_mul n,hconstant];push_cast;exact le_of_eq (by ring)) (lowRadius hp)
lemma correctionTwoUp (hi:8 ≤ n) (hp:1 < P) (p:0 < radiusLow P) (G:ℕ) :
    4*n*((n:ℝ)-1)*R G/protect P ≤ R (correctionTwo n P G):=by
  refine hquot ?_ (lowRadius hp) p
  rw [FP.R_mul (4*n*(n-1)),Nat.cast_mul,Nat.cast_sub (by omega:1 ≤ n)]
  push_cast
  exact le_rfl
lemma minR (a b:ℕ):R (min a b) = min (R a) (R b):=by
  rcases le_total a b with h|h
  · rw [min_eq_left h,min_eq_left (R_le.mpr h)]
  · rw [min_eq_right h,min_eq_right (R_le.mpr h)]
lemma sineUp (hi:8 ≤ n) (hp:1 < P) (p:0 < radiusLow P)
    (b:0 < correctionBase n P) (G:ℕ) :
    errorSine n (protect P) (R G) ≤ R (sineTop n P G):=by
  have r:0 < P:=by omega
  refine le_trans ?_ (R_ceil _ r)
  rw [errorSine,ratioBound,minR]
  rw [show 1-protect P=1/(P:ℝ) by rw [protect,sub_sub_cancel],one_div,inv_mul_eq_div]
  exact div_le_div_of_nonneg_right
    (min_le_min (correctionOneUp hi hp b) (correctionTwoUp hi hp p G)) (Nat.cast_nonneg _)
end Tang.Node
namespace Tang.Node
open Tang.Path Tang.Mellin Tang.FP Tang.Pass
open scoped ComplexConjugate
open Tang.Mirror
variable {n P G δ:ℕ}
lemma sinePos (hi:8 ≤ n) (hp:1 < P) (G:ℕ) :
    0 ≤ errorSine n (protect P) (R G):=by
  have p:(8:ℝ) ≤ n:=by exact_mod_cast hi
  have h:=protectPos hp
  unfold errorSine ratioBound
  refine mul_nonneg (sub_nonneg.mpr (protectHigh _)) (le_min ?_ ?_)
  · exact add_nonneg (by linarith) (by positivity)
  have b:(0:ℝ) ≤ n-1:=by linarith
  have:=R_nonneg G
  positivity
lemma discBound (hp:1 < P) (p:0 < radiusLow P) (h:δ ≤ M) :
    R (discLow P δ) ≤ discount (protect P) (R δ):=by
  have a:=R_le.mpr h
  rw [R_M] at a
  have b:R δ^2 ≤ 2:=by nlinarith [R_nonneg δ]
  have q:=protectPos hp
  rw [discount,show 2*(1-R δ^2/2) = 2-R δ^2 by ring]
  exact lquot (lsub (by norm_num [eqTwice]) (hsquare le_rfl (R_nonneg _)) b)
    (hadd R_M.ge (hquot R_M.ge (lowRadius hp) p)) (by positivity)
structure Correct (n P G:ℕ):Prop where
  miss:errorSine n (protect P) (R G) < 1
  angle:correctionAngle (errorSine n (protect P) (R G)) ≤ R (turn n P G)
  lower:R (discLow P (turn n P G)) ≤ discount (protect P) (R (turn n P G))
  radPos:0 < radiusLow P
lemma correction (hi:8 ≤ n) (hp:1 < P) (c:correctionCheck n P G = true) :
    Correct n P G:=by
  rw [correctionCheck] at c
  obtain ⟨p,b,u,w,y⟩:=of_decide_eq_true c
  have t:=sineUp hi hp p b G
  have v:=R_lt.mpr u
  rw [R_M] at v
  have h:=t.trans_lt v
  have e:=sinePos hi hp G
  refine ⟨h,?_,discBound hp p y,p⟩
  have k:=lsub R_M.le (hsquare t e) (show errorSine n (protect P) (R G)^2 ≤ 1 by nlinarith)
  exact hquot t ((R_sd2 _).trans (Real.sqrt_le_sqrt k)) w
end Tang.Node
namespace Tang.Node
open Tang.Path Tang.Mellin Tang.FP Tang.Pass
open scoped ComplexConjugate
open Tang.Mirror
noncomputable def imagTop (n G:ℕ) (B:Tile):=mu G (B.imaginary n)
variable {n P G:ℕ} {p:ℂ[X]} {F g:ℂ → ℂ} {B:Tile}
lemma hsqrt {x:ℝ} {a:ℕ} (h:x ≤ R a):Real.sqrt x ≤ R (su2 a) :=
  (Real.sqrt_le_sqrt h).trans (R_su2 _)
lemma lsqrt {x:ℝ} {a:ℕ} (h:R a ≤ x):R (sd2 a) ≤ Real.sqrt x :=
  (R_sd2 _).trans (Real.sqrt_le_sqrt h)
lemma le_unit {a:ℕ} (h:a ≤ M):R a ≤ 1:=(R_le.mpr h).trans_eq R_M
lemma lt_unit {a:ℕ} (h:a < M):R a < 1:=(R_lt.mpr h).trans_eq R_M
lemma ratioUnit {a:ℕ} (h:a < M):R a / (1-R a) ≤ R (qu a (M-a)):=by
  refine hquot le_rfl ?_ (Nat.sub_pos_of_lt h)
  rw [R_sub h.le,R_M]
end Tang.Node
namespace Tang.Node
open Tang.Path Tang.Mellin Tang.FP Tang.Pass
open scoped ComplexConjugate
noncomputable def riseLo (a:ℕ):=qd ((a^2-baseSquare)^2) (2*a^2*baseSquare)
noncomputable def riseHi (a:ℕ):=riseLo a+1
noncomputable def cosHi (a:ℕ):=M+riseHi a
noncomputable def halfCosHi (a:ℕ):=qu (a^2+baseSquare) (2*a*base)
noncomputable def halfSinHi (a:ℕ):=qu (a^2-baseSquare) (2*a*base)
variable {a:ℕ}
lemma riseHigh (h:base < a):Real.cosh (coord a)-1 ≤ R (riseHi a):=by
  have p:=base_pos.trans h
  have d:0 < 2*a^2*baseSquare:=mul_pos (by positivity) sq_pos
  refine le_trans ?_ (qu_nat _ d)
  rw [coshGap h,Nat.cast_pow,Nat.cast_sub (squareAbove h).le]
  push_cast
  exact le_rfl
lemma cosHigh (h:base < a):Real.cosh (coord a) ≤ R (cosHi a) :=
  le_trans (by exact le_of_eq (show Real.cosh (coord a) = 1+(Real.cosh (coord a)-1) by ring))
    (hadd R_M.ge (riseHigh h))
end Tang.Node
namespace Tang.Node
open Tang.Path Tang.Mellin Tang.FP Tang.Pass
open scoped ComplexConjugate
variable {a:ℕ}
lemma coshHalf (h:base < a) :
    Real.cosh (coord a/2) = ((a:ℝ)^2+baseSquare)/(2*a*base):=by
  have p:=base_real.trans (real_hi h)
  have:=base_real
  rw [Real.cosh_eq,Real.exp_neg,expHalf h,baseSquare,Nat.cast_pow]
  field_simp
lemma sinhHalf (h:base < a) :
    Real.sinh (coord a/2) = ((a:ℝ)^2-baseSquare)/(2*a*base):=by
  have p:=base_real.trans (real_hi h)
  have:=base_real
  rw [Real.sinh_eq,Real.exp_neg,expHalf h,baseSquare,Nat.cast_pow]
  field_simp
lemma halfCosHigh (h:base < a):Real.cosh (coord a/2) ≤ R (halfCosHi a):=by
  have p:=base_pos.trans h
  have d:0 < 2*a*base:=mul_pos (by positivity) base_pos
  refine le_trans ?_ (qu_nat _ d)
  rw [coshHalf h]
  push_cast
  exact le_rfl
lemma halfSinHigh (h:base < a):Real.sinh (coord a/2) ≤ R (halfSinHi a):=by
  have p:=base_pos.trans h
  have d:0 < 2*a*base:=mul_pos (by positivity) base_pos
  refine le_trans ?_ (qu_nat _ d)
  rw [sinhHalf h,Nat.cast_sub (squareAbove h).le]
  push_cast
  exact le_rfl
end Tang.Node
namespace Tang.Node
open Tang.Path Tang.Mellin Tang.FP Tang.Pass
open scoped ComplexConjugate
variable {α:Type}
noncomputable def roundProd (f:α → ℕ):List α → ℕ
  | [] => M
  | x::l => mu (f x) (roundProd f l)
lemma prodPrice (f:α → ℕ) (l:List α) :
    ∏ i:Fin l.length,R (f (l.get i)) ≤ R (roundProd f l):=by
  induction l with
  | nil => simp [roundProd]
  | cons x l ih =>
    simp only [List.length_cons,Fin.prod_univ_succ,roundProd]
    exact (mul_le_mul_of_nonneg_left ih (R_nonneg _)).trans (R_mu _ _)
variable {n:ℕ} {l:List Spot}
end Tang.Node
namespace Tang.Node
open Tang.Path Tang.Mellin Tang.FP Tang.Pass
open scoped ComplexConjugate
variable {n q a b c:ℕ} {u:ℝ}
lemma baseZero:coord base = 0:=by
  rw [coord,div_self base_real.ne',Real.log_one,mul_zero]
end Tang.Node
namespace Tang.Node
open Tang.Path Tang.Mellin Tang.FP Tang.Pass
open scoped ComplexConjugate
open Tang.PairInterp
noncomputable def lossCap (a:ℕ):=min M (a-scaled 157079)
variable {a b d:ℕ} {x:ℝ}
lemma fourR:R (4*M) = 4:=by norm_num [R_mul_M]
lemma ltAngle (h:d < scaled 390000):R d < 3.9 :=
  (R_lt.mpr h).trans_eq (by norm_num [hconstant])
lemma lossHigh (u:x ≤ R a):loss x ≤ R (lossCap a):=by
  rw [loss,lossCap,minR,R_M]
  refine min_le_min le_rfl (max_le (R_nonneg _) (hsub u ?_))
  rw [hconstant]
  push_cast
  linarith [Real.pi_gt_d6]
lemma fracHigh (h:x ≤ R a) (p:0 < b):x/(b:ℝ) ≤ R (a/b+1) :=
  (div_le_div_of_nonneg_right h (Nat.cast_nonneg _)).trans (R_ceil _ p)
lemma fracLow (h:R a ≤ x) (p:0 < b):R (a/b) ≤ x/b :=
  (R_floor _ p).trans (div_le_div_of_nonneg_right h (Nat.cast_nonneg _))
lemma halfHigh (h:x ≤ R a):x/2 ≤ R (a/2+1):=by
  simpa only [Nat.cast_ofNat] using fracHigh h (by decide:0 < 2)
lemma quarterHigh (h:x ≤ R a):x/4 ≤ R (a/4+1):=by
  simpa only [Nat.cast_ofNat] using fracHigh h (by decide:0 < 4)
end Tang.Node
namespace Tang.Node
open Tang.Path Tang.Mellin Tang.FP Tang.Pass
open scoped ComplexConjugate
noncomputable def smallCos (d:ℕ):=M-(d/2+1)
noncomputable def smallRoot (d:ℕ):=sd2 (M-(d/4+1))
variable {a b d:ℕ} {x y:ℝ}
lemma downSub (h:R a ≤ x) (g:y ≤ R b) (l:b ≤ a):R (a-b) ≤ x-y:=by
  rw [R_sub l]
  exact sub_le_sub h g
lemma twoLow (h:d ≤ 2*M):R d ≤ 2:=(R_le.mpr h).trans_eq (by rw [eqTwice,R_M,mul_one])
lemma smallCosLow (h:d ≤ 2*M):R (smallCos d) ≤ 1-R d/2 :=
  lsub R_M.le (halfHigh le_rfl) (by linarith [twoLow h])
lemma smallRootLow (h:d ≤ 2*M):R (smallRoot d) ≤ Real.sqrt (1-R d/4) :=
  lsqrt (lsub R_M.le (quarterHigh le_rfl) (by linarith [twoLow h]))
end Tang.Node
namespace Tang.Node
open Tang.Path Tang.Mellin Tang.FP Tang.Pass
open scoped ComplexConjugate
structure Deal where
  G:ℕ
  Q:ℕ
  δ:ℕ
  b:ℕ
  T:ℕ
  L:ℕ
  A:ℕ
  w:ℕ
namespace Deal
variable (D:Deal)
noncomputable def u:=qd M D.G
noncomputable def err:=mu (M+2*mu D.b (su2 D.Q)) D.δ
noncomputable def g:=M+D.err+max D.T (mu D.L D.T+mu D.A D.Q-md D.w D.Q)+1
noncomputable def c:=D.g + mu D.w D.Q
noncomputable def extra:=4*md D.u D.A/3
noncomputable def startD (P:ℕ):=sd2 (qd (discLow P D.δ) D.g)
noncomputable def slope (P:ℕ):=qu (mu D.w (D.startD P)) (2*D.g)
noncomputable def guard (P:ℕ):Bool :=
  decide (0 < D.G ∧ 0 < D.Q ∧ 0 < D.A ∧ D.c < 2*M ∧
    4*mu D.b D.b ≤ md D.A (2*M-D.c+D.extra) ∧ 0 < D.startD P)
noncomputable def offer (n P:ℕ):Zoom.Offer :=
  ⟨R (Tile.k n),R D.Q,protect P,R D.G,R D.δ,R D.b,R D.u,R D.A,R D.g,
    R D.w,R D.T,R (D.startD P),R (D.slope P)⟩
lemma gPos:0 < D.g:=Nat.succ_pos _
lemma errCap (n P:ℕ):(D.offer n P).err ≤ R D.err :=
  hmul (hadd R_M.ge (htwice (hmul le_rfl (R_su2 _) (Real.sqrt_nonneg _))))
    le_rfl (R_nonneg _)
lemma gCap:R D.g + R D.w*R D.Q ≤ R D.c :=
  hadd le_rfl (R_mu _ _)
lemma allowed (k:0 < D.G):R D.G*R D.u ≤ 1:=by
  have p:=(R_qd M k)
  rw [R_M,le_div_iff₀ (R_pos.mpr k),mul_comm] at p
  exact p
lemma extraCap:R D.extra ≤ 4*R D.u*R D.A/3:=by
  have f:=fracLow (lscale 4 (R_md D.u D.A)) (by decide:0 < 3)
  rw [Nat.cast_ofNat,Nat.cast_ofNat,← mul_assoc] at f
  exact f
lemma priceCap (c:D.c < 2*M) (h:4*mu D.b D.b ≤ md D.A (2*M-D.c+D.extra)) :
    4*R D.b^2 ≤ R D.A * (2-(R D.g+R D.w*R D.Q)+4*R D.u*R D.A/3):=by
  have w:=hscale 4 (hsquare (le_refl (R D.b)) (R_nonneg _))
  rw [Nat.cast_ofNat] at w
  refine w.trans ((R_le.mpr h).trans (lmul le_rfl (ladd ?_ D.extraCap)))
  exact downSub (by norm_num [eqTwice]) D.gCap c.le
end Deal
end Tang.Node
namespace Tang.Node
open Tang.Path Tang.Mellin Tang.FP Tang.Pass
open scoped ComplexConjugate
namespace Deal
variable (D:Deal) {n P:ℕ} {l:List Spot}
lemma gLeft:M+D.err+D.T < D.g:=by
  rw [g]
  omega
lemma gRight:M+D.err+(mu D.L D.T+mu D.A D.Q-md D.w D.Q) < D.g:=by
  rw [g]
  omega
lemma firstCost (n P:ℕ):R D.T+1+(D.offer n P).err < R D.g:=by
  have a:=R_lt.mpr D.gLeft
  rw [R_add,R_add,R_M] at a
  linarith [D.errCap n P]
lemma lastCost (n P:ℕ) {z:ℝ} (e:z ≤ R D.L) :
    z*R D.T+1+(D.offer n P).err < R D.g + (R D.w - R D.A)*R D.Q:=by
  have a:=R_lt.mpr D.gRight
  rw [R_add,R_add,R_M] at a
  have k:=hsub (hadd (hmul e (le_refl (R D.T)) (R_nonneg _)) (R_mu D.A D.Q)) (R_md D.w D.Q)
  linarith [D.errCap n P]
lemma rate (P:ℕ):R D.w * R (D.startD P) ≤ 2*R D.g*R (D.slope P):=by
  have h:=R_qu (mu D.w (D.startD P)) (mul_pos (by decide:0 < 2) D.gPos)
  rw [div_le_iff₀ (R_pos.mpr (mul_pos (by decide:0 < 2) D.gPos)),eqTwice,mul_comm] at h
  exact (R_mu _ _).trans h
lemma startup (P:ℕ):R D.g * R (D.startD P)^2 ≤ R (discLow P D.δ):=by
  have xp:=R_nonneg (qd (discLow P D.δ) D.g)
  have v:=(pow_le_pow_left₀ (R_nonneg _) (R_sd2 _) 2).trans_eq (Real.sq_sqrt xp)
  have a:=v.trans (R_qd _ D.gPos)
  rw [le_div_iff₀ (R_pos.mpr D.gPos),mul_comm] at a
  exact a
end Deal
end Tang.Node
namespace Tang.Node
open Tang.Path Tang.Mellin Tang.FP Tang.Pass
open scoped ComplexConjugate
noncomputable def oldRadius (n:ℕ):=M/prior n
variable {n P G d:ℕ} {p:ℂ[X]} {F g:ℂ → ℂ} {B:Tile} {l:List Spot}
end Tang.Node
end
section
namespace Tang.Node
open Tang.Path Tang.Mellin Tang.FP Tang.Pass
open scoped ComplexConjugate
variable {b:ℕ}
lemma coord_nonneg (h:base ≤ b):0 ≤ coord b:=by
  rcases h.eq_or_lt with rfl|p
  · rw [baseZero]
  exact (coord_pos p).le
lemma cosUpper (h:base ≤ b):Real.cosh (coord b) ≤ R (cosHi b):=by
  rcases h.eq_or_lt with rfl|p
  · rw [baseZero,Real.cosh_zero]
    exact R_M.ge.trans (R_le.mpr (Nat.le_add_right _ _))
  exact cosHigh p
lemma halfUpper (h:base ≤ b):Real.cosh (coord b/2) ≤ R (halfCosHi b):=by
  rcases h.eq_or_lt with rfl|p
  · rw [baseZero,zero_div,Real.cosh_zero]
    exact R_M.ge.trans (R_le.mpr (by decide:M ≤ halfCosHi base))
  exact halfCosHigh p
end Tang.Node
namespace Tang.Node
open Tang.Path Tang.Mellin Tang.FP Tang.Pass
open scoped ComplexConjugate
open Tang.PairInterp
noncomputable def upSq (x:ℕ):=mu x x
variable {a b d t:ℕ} {y:ℝ}
lemma capNN (n:ℕ) (x u d b:ℝ):0 ≤ PairInterp.cap n x u d b:=by
  unfold PairInterp.cap
  split <;> exact Real.sqrt_nonneg _
end Tang.Node
namespace Tang.Node
open Tang.Path Tang.Mellin Tang.FP Tang.Pass
open scoped ComplexConjugate
open Tang.Mirror Tang.PairInterp
noncomputable def plainBound (n P G T:ℕ) :=
  let δ:=turn n P G
  sd2 (qd (discLow P δ) (M+T)-mu (scaled 56000) δ)
variable {n d P G T:ℕ} {p:ℂ[X]} {F g:ℂ → ℂ} {B:Tile} {l:List Spot}
    {D:Tang.Mirror.Data n p F g}
end Tang.Node
namespace Tang.Node
open Tang.Path Tang.Mellin Tang.FP Tang.Pass
open scoped ComplexConjugate
open Tang.Logistic Tang.Mean
lemma smallExponential {h x:ℝ} (u:h < 1) (v:x ≤ h) :
    Real.exp x ≤ 1/(1-h):=by
  refine (Real.exp_le_exp.mpr v).trans ?_
  have t:=Real.add_one_le_exp (-h)
  rw [Real.exp_neg,← one_div,le_div_iff₀ (Real.exp_pos _)] at t
  rw [le_div_iff₀ (sub_pos.mpr u)]
  linarith
lemma shortComparison {h:ℝ} (p:0 < h) (u:h ≤ 1/8) :
    (1+0.42*h^2)*((h⁻¹+h/4)*(1/(1-h)))+(0.3863-h⁻¹) ≤ 1.64:=by
  have v:0 < 1-h:=by linarith
  have l:h^2 ≤ 1/64:=by nlinarith
  have r:h^4 ≤ h^2/64:=by nlinarith [mul_le_mul_of_nonneg_left l (sq_nonneg h)]
  field_simp
  nlinarith
lemma shortDiagonal {n:ℕ} {v:ℝ} (hi:8 ≤ n) (p:0 < v) (u:v ≤ 1) :
    ‖Logistic.I (n:ℝ)⁻¹ (Path.t v)‖^2 ≤ 1.64:=by
  have m:(8:ℝ) ≤ n:=by exact_mod_cast hi
  obtain ⟨q,a⟩:=reciprocal_bounds hi
  have j:=mul_le_of_le_one_right q.le u
  have f:=smallExponential (by linarith:(n:ℝ)⁻¹ < 1) j
  have e:Mean.diag n v ≤ ((n:ℝ)+(n:ℝ)⁻¹/4)*(1/(1-(n:ℝ)⁻¹)):=by
    rw [Mean.diag,Mean.fast]
    refine mul_le_mul ?_ f (Real.exp_pos _).le (by positivity)
    linarith [mul_le_of_le_one_right
      (by positivity:(0:ℝ) ≤ (1+(n:ℝ)⁻¹/2)/2)
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr p.le))]
  have vp:=Exposure.nuPos q (by linarith)
  have v₀:0 ≤ 1-(n:ℝ)⁻¹:=by linarith
  have w:=(mul_le_mul_of_nonneg_left e vp.le).trans
    (mul_le_mul_of_nonneg_right (lowNu q a) (by positivity))
  have y:=shortComparison q a
  rw [inv_inv] at y
  have z:Exposure.offset ≤ 0.3863:=by rw [Exposure.offset];linarith [Constants.log_decimal.2]
  exact (Mean.diagBound hi p).trans ((add_le_add w (sub_le_sub_right z _)).trans y)
end Tang.Node
namespace Tang.Node
open Tang.Path Tang.Mellin Tang.FP Tang.Pass
open scoped ComplexConjugate
open Tang.Mean
noncomputable def osc (B:Tile):=su2 (mu (mu B.H inverseSize) (scaled 164000))
noncomputable def baseline (n d G:ℕ) (B:Tile) :=
  max (B.initialBound n G) (d - mu (B.e n) (B.Q-B.q))
noncomputable def arcLow (n d G:ℕ) (B:Tile):=baseline n d G B - osc B
noncomputable def arcHigh (n:ℕ) (B:Tile):=B.m n + B.w + osc B
variable {n d G:ℕ} {p:ℂ[X]} {F g:ℂ → ℂ} {B:Tile} {v:ℝ}
end Tang.Node
namespace Tang.Node
open Tang.Path Tang.Mellin Tang.FP Tang.Pass
open scoped ComplexConjugate
structure ArcSetup where
  A:ℕ
  U:ℕ
  J:ℕ
  Q:ℕ
noncomputable def arcJ (B:Tile):=qu B.Q (scaled 314150)
noncomputable def makeArc (n d G:ℕ) (B:Tile):ArcSetup :=
  ⟨arcLow n d G B,arcHigh n B,arcJ B,B.arc n⟩
namespace ArcSetup
variable (V:ArcSetup) {n P:ℕ}
noncomputable def high:=upSq V.U+V.J
noncomputable def beginLo (n:ℕ):=md V.A V.A - (V.J + (upSq V.A/(2*n)+1))
noncomputable def early (n:ℕ):=upSq (upSq V.A+2*V.J)/(2*n)+1
noncomputable def firstFee (n:ℕ):=V.Q/2+1+(upSq (upSq V.A+(V.Q/2+1))/(2*n)+1)
noncomputable def lastFee (n:ℕ):=upSq (n*M+(V.Q/2+1)+V.Q)/(2*n)+1
noncomputable def depthLo (n:ℕ):=min (V.beginLo n-V.firstFee n) (n*M-V.lastFee n)
noncomputable def coreLo (n P:ℕ):=V.depthLo n-n*qu 1 P
noncomputable def check (n P:ℕ):Bool :=
  decide (0 < V.A ∧ V.high+2*V.J < n*M ∧ V.early n < V.beginLo n ∧ 0 < V.coreLo n P)
lemma peak:ArcError.peak (R V.U) (R V.J) ≤ R V.high :=
  hadd (hsquare le_rfl (R_nonneg _)) le_rfl
lemma peakLt (h:V.high+2*V.J < n*M) :
    ArcError.peak (R V.U) (R V.J)+2*R V.J < n :=
  (hadd V.peak (htwice le_rfl)).trans_lt (fracNat _ _ h)
lemma upQuarter {x:ℝ} {a:ℕ} (hi:8 ≤ n) (h:x ≤ R a) :
    x/(2*n) ≤ R (a/(2*n)+1):=by
  have z:=fracHigh h (by omega:0 < 2*n)
  rwa [Nat.cast_mul,Nat.cast_ofNat] at z
lemma beginLow (hi:8 ≤ n) (p:0 < V.beginLo n) :
    R (V.beginLo n) ≤ ArcError.start n (R V.A) (R V.J):=by
  have u:=upQuarter hi (hsquare (le_refl (R V.A)) (R_nonneg _))
  have s:=downSub (lsquare (le_refl (R V.A))) (hadd (le_refl (R V.J)) u)
    (Nat.sub_pos_iff_lt.mp p).le
  apply s.trans
  rw [ArcError.start]
  have j:=R_nonneg V.J
  have t:0 < (n:ℝ):=by exact_mod_cast (by omega:0 < n)
  field_simp
  linarith
lemma beginHigh (hi:8 ≤ n) :
    ArcError.start n (R V.A) (R V.J) ≤ R V.A^2:=by
  have t:(8:ℝ) ≤ n:=by exact_mod_cast hi
  have p:0 ≤ 1-1/(2*(n:ℝ)):=sub_nonneg.mpr
    ((div_le_one (by linarith)).mpr (by linarith))
  rw [ArcError.start]
  exact (mul_le_mul_of_nonneg_left (sub_le_self _ (R_nonneg _)) p).trans
    (mul_le_of_le_one_left (sq_nonneg _) (sub_le_self _ (by positivity)))
lemma earlyLt (hi:8 ≤ n) (h:V.early n < V.beginLo n) :
    (ArcError.start n (R V.A) (R V.J)+2*R V.J)^2/(2*n) < ArcError.start n (R V.A) (R V.J):=by
  have low:=V.beginLow hi ((Nat.zero_le _).trans_lt h)
  have pos:=(R_nonneg _).trans low
  have h₁:=(V.beginHigh hi).trans (hsquare le_rfl (R_nonneg _))
  have up:=upQuarter hi (hsquare (hadd h₁ (htwice (le_refl (R V.J))))
    (add_nonneg pos (mul_nonneg (by norm_num) (R_nonneg _))))
  exact up.trans_lt ((R_lt.mpr h).trans_le low)
end ArcSetup
end Tang.Node
namespace Tang.Node
open Tang.Path Tang.Mellin Tang.FP Tang.Pass
open scoped ComplexConjugate
lemma epsRadius {P:ℕ} (hp:1 < P) :
    1-protect P ≤ R (qu 1 P):=by
  rw [protect,sub_sub_cancel]
  exact le_trans (by rw [Nat.cast_one]) (qu_nat 1 (by omega:0 < P))
namespace ArcSetup
variable (V:ArcSetup) {n P:ℕ}
lemma firstDepth (hi:8 ≤ n) (p:0 < V.beginLo n - V.firstFee n) :
    R (V.beginLo n-V.firstFee n) ≤
      ArcError.gap n (R V.Q) (ArcError.start n (R V.A) (R V.J)-R V.Q/2):=by
  have b:=V.beginLow hi ((Nat.zero_le _).trans_lt (Nat.sub_pos_iff_lt.mp p))
  have a:=(V.beginHigh hi).trans (hsquare le_rfl (R_nonneg _))
  have q:=halfHigh (le_refl (R V.Q))
  have r:=upQuarter hi (hsquare (hadd a q) (add_nonneg
    ((R_nonneg _).trans b) (div_nonneg (R_nonneg _) zero_le_two)))
  have u:=downSub b (hadd q r) (Nat.sub_pos_iff_lt.mp p).le
  rw [ArcError.gap]
  exact u.trans_eq (by ring)
lemma lastDepth (hi:8 ≤ n) (p:0 < n*M - V.lastFee n) :
    R (n*M-V.lastFee n) ≤ ArcError.gap n (R V.Q) (n+R V.Q/2):=by
  have q:=R_nonneg V.Q
  have u:=upQuarter hi (hsquare (hadd
    (hadd (R_mul_M n).ge (halfHigh (le_refl (R V.Q)))) (le_refl (R V.Q))) (by positivity))
  have r:=downSub (R_mul_M n).le u (Nat.sub_pos_iff_lt.mp p).le
  exact r.trans (sub_le_sub_right (le_add_of_nonneg_right (div_nonneg q zero_le_two)) _)
lemma minDepth (hi:8 ≤ n) (p:0 < V.depthLo n) :
    R (V.depthLo n) ≤ ArcError.late n (R V.A) (R V.J) (R V.Q):=by
  rw [depthLo,minR]
  exact min_le_min (V.firstDepth hi (p.trans_le (min_le_left _ _)))
    (V.lastDepth hi (p.trans_le (min_le_right _ _)))
lemma safeDepth (hi:8 ≤ n) (hp:1 < P) (p:0 < V.coreLo n P) :
    R (V.coreLo n P) ≤ ArcError.late n (R V.A) (R V.J) (R V.Q)-n*(1-protect P) :=
  downSub (V.minDepth hi ((Nat.zero_le _).trans_lt (Nat.sub_pos_iff_lt.mp p)))
    (hscale n (epsRadius hp)) (Nat.sub_pos_iff_lt.mp p).le
lemma lateGt (hi:8 ≤ n) (hp:1 < P) (p:0 < V.coreLo n P) :
    n*(1-protect P) < ArcError.late n (R V.A) (R V.J) (R V.Q) :=
  sub_pos.mp ((R_pos.mpr p).trans_le (V.safeDepth hi hp p))
end ArcSetup
end Tang.Node
namespace Tang.Node
open Tang.Path Tang.Mellin Tang.FP Tang.Pass
open scoped ComplexConjugate
variable {n P d G:ℕ} {p:ℂ[X]} {F g:ℂ → ℂ} {B:Tile} {l:List Spot}
    {D:Tang.Mirror.Data n p F g}
lemma arcJ_high (B:Tile):R B.Q/π ≤ R (arcJ B):=by
  refine hquot le_rfl ?_ (by decide:0 < scaled 314150)
  exact le_trans (by norm_num [hconstant]) Real.pi_gt_d4.le
end Tang.Node
namespace Tang.Node
open Tang.Path Tang.Mellin Tang.FP Tang.Pass
open scoped ComplexConjugate
noncomputable def excessTop (P:ℕ):=qu (2*P-1) ((P-1)^2)
noncomputable def finiteTop (n P C:ℕ) :=
  (n-2)*scaled 50000 + mu (pu (M+qu M (radiusLow P)) (n-2)) (mu (scaled 159000) C/n+1)
variable {n P C:ℕ}
lemma expAtOne (hi:8 ≤ n):Real.exp (1/(n:ℝ)) ≤ R (scaled 114300):=by
  have p:(8:ℝ) ≤ n:=by exact_mod_cast hi
  have v:=one_div_le_one_div_of_le (by norm_num:(0:ℝ) < 8) p
  exact (smallExponential (by norm_num) v).trans (by norm_num [hconstant])
lemma excessHigh (hp:1 < P):Mirror.excess (protect P) ≤ R (excessTop P):=by
  have t:(1:ℝ) < P:=by exact_mod_cast hp
  have p:(0:ℝ) < P:=by linarith
  have q:=sub_pos.mpr t
  have d:=pow_pos (Nat.sub_pos_of_lt hp) 2
  refine le_trans ?_ (qu_nat _ d)
  rw [Mirror.excess,protect,Nat.cast_sub (by omega:1 ≤ 2*P),Nat.cast_mul,
    Nat.cast_pow,Nat.cast_sub hp.le,Nat.cast_one,Nat.cast_ofNat,
    show 1-1/(P:ℝ)=(P-1)/P by rw [sub_div,div_self p.ne']]
  exact le_of_eq (by field_simp;ring)
end Tang.Node
namespace Tang.Node
open Tang.Path Tang.Mellin Tang.FP Tang.Pass
open scoped ComplexConjugate
namespace ArcSetup
variable (V:ArcSetup) {n P:ℕ}
noncomputable def floorDisk (P:ℕ):=md (radiusLow P) (md V.A V.A)
noncomputable def topFirst (n P:ℕ):=qu (4*n*(n-1)*scaled 114300) (V.floorDisk P)
noncomputable def topLast (n P:ℕ):=qu ((n-1)*n*M) (V.coreLo n P)
noncomputable def aggregateTop (n P:ℕ) :=
  max (min (V.topFirst n P) (finiteTop n P V.high))
    (min (V.topLast n P) (finiteTop n P (scaled 73600+V.Q)))
noncomputable def errorTop (n P:ℕ):=mu (V.aggregateTop n P) (excessTop P)
noncomputable def relativeTop (n P:ℕ) :=
  let e:=V.errorTop n P
  mu (qu e (M-e)) (qu M (M+radiusLow P))
noncomputable def errorCheck (n P:ℕ) :=
  decide (0 < radiusLow P ∧ 0 < V.floorDisk P ∧ V.errorTop n P < M)
end ArcSetup
end Tang.Node
namespace Tang.Node
open Tang.Path Tang.Mellin Tang.FP Tang.Pass
open scoped ComplexConjugate
structure Stop where
  j:ℕ
  y:ℕ
namespace Stop
variable (V:Stop) {n:ℕ}
noncomputable def b:=2^V.j*(base+V.y)
noncomputable def mantissa:=V.y*10^24
noncomputable def lo (n:ℕ):=2*n*timeLo V.j V.mantissa
noncomputable def hi (n:ℕ):=2*n*timeHi V.j V.mantissa
noncomputable def expCost (n:ℕ):=qu (V.b^n) (base^n)
noncomputable def botSide (n:ℕ):=qd (base^n) (V.b^n)
noncomputable def topSide (n:ℕ):=qu (base^n) (V.b^n)
noncomputable def root (n:ℕ):=sd2 (M-upSq (V.topSide n))
noncomputable def halfPrice (n:ℕ):=qu M (V.root n)-M
noncomputable def botPrice (n:ℕ):=md (V.lo n + 2*M) (V.botSide n)
noncomputable def guard (n:ℕ) :=
  decide (V.y ≤ base ∧ base < V.b ∧ M ≤ V.lo n ∧ 0 < V.root n)
noncomputable def last (n:ℕ):=n*coord V.b
lemma speedB:R (Pass.speed V.j V.mantissa) = (V.b:ℝ)/base:=by
  rw [speed_val,b,mantissa,FP.R_mul V.y]
  push_cast
  norm_num [R,M,base]
  ring
lemma mantissaOK (h:V.y ≤ base):V.mantissa ≤ M :=
  (Nat.mul_le_mul_right (10^24) h).trans (by decide:base * 10^24 ≤ M)
lemma timeRange (h:V.guard n = true):R (V.lo n) ≤ V.last n ∧ V.last n ≤ R (V.hi n):=by
  rw [guard] at h
  have e:=clock V.j (V.mantissaOK (of_decide_eq_true h).1)
  rw [V.speedB] at e
  rw [lo,hi,FP.R_mul (2*n),FP.R_mul (2*n),Nat.cast_mul,Nat.cast_ofNat,last,coord,
    ← mul_assoc,mul_comm (n:ℝ) 2]
  exact ⟨mul_le_mul_of_nonneg_left e.1 (by positivity),
    mul_le_mul_of_nonneg_left e.2 (by positivity)⟩
lemma long (h:V.guard n = true):1 ≤ V.last n:=by
  refine le_trans ?_ (V.timeRange h).1
  rw [guard] at h
  exact R_M.ge.trans (R_le.mpr (of_decide_eq_true h).2.2.1)
lemma aboveBase (h:V.guard n = true):base < V.b:=by
  rw [guard] at h
  exact (of_decide_eq_true h).2.1
lemma expBound (h:V.guard n = true):Real.exp (V.last n/2) ≤ R (V.expCost n):=by
  rw [last,expGrowth (V.aboveBase h)]
  refine le_trans ?_ (qu_nat (V.b^n) (pow_pos base_pos n))
  rw [Nat.cast_pow,Nat.cast_pow]
lemma sides (h:V.guard n = true) :
    R (V.botSide n) ≤ ArcIntegral.side (V.last n) ∧
      ArcIntegral.side (V.last n) ≤ R (V.topSide n):=by
  rw [ArcIntegral.side,neg_div,Real.exp_neg,last,expGrowth (V.aboveBase h),inv_div]
  have p:=pow_pos (base_pos.trans (V.aboveBase h)) n
  have u:=qd_nat (base^n) p
  have t:=qu_nat (base^n) p
  rw [Nat.cast_pow,Nat.cast_pow] at u t
  exact ⟨u,t⟩
end Stop
end Tang.Node
namespace Tang.Node
open Tang.Path Tang.Mellin Tang.FP Tang.Pass
open scoped ComplexConjugate
namespace Stop
variable (V:Stop) {n:ℕ}
lemma rootTop (h:V.guard n = true) :
    R (V.root n) ≤ ArcIntegral.den (V.last n):=by
  have p:=zero_lt_one.trans_le (V.long h)
  have s:=hsquare (V.sides h).2 (ArcIntegral.side_pos _).le
  rw [ArcIntegral.side_sq] at s
  exact lsqrt (lsub R_M.le s (Real.exp_le_one_iff.mpr (neg_nonpos.mpr p.le)))
lemma halfTop (h:V.guard n = true) :
    ArcIntegral.half (V.last n) ≤ R (V.halfPrice n):=by
  have p:=zero_lt_one.trans_le (V.long h)
  have r:0 < V.root n:=by
    rw [guard] at h
    exact (of_decide_eq_true h).2.2.2
  rw [ArcIntegral.half_eq p]
  exact hsub (hquot R_M.ge (V.rootTop h) r) R_M.le
lemma bottomLow (h:V.guard n = true) :
    R (V.botPrice n) ≤ ArcIntegral.bottom (V.last n) :=
  lmul (ladd (V.timeRange h).1 (by norm_num [eqTwice])) (V.sides h).1
noncomputable def halfTerm (n:ℕ):=mu (mu (V.hi n) (V.expCost n)) (V.halfPrice n)
lemma halfTermTop (h:V.guard n = true) :
    V.last n*Real.exp (V.last n/2)*ArcIntegral.half (V.last n) ≤ R (V.halfTerm n) :=
  hmul (hmul (V.timeRange h).2 (V.expBound h) (Real.exp_pos _).le)
    (V.halfTop h) (ArcIntegral.half_ge (zero_lt_one.trans_le (V.long h)))
end Stop
noncomputable def sigmaTop (n:ℕ):=M-qd (scaled 122000) (n^2*M)
noncomputable def betaTerm (n:ℕ):=M+qu 1 n
noncomputable def factorCost (n:ℕ):=mu (mu (sigmaTop n) (betaTerm n)) (qu (4*n) (4*n-1))
noncomputable def betaCost (n:ℕ):=mu (sigmaTop n) (betaTerm n/2+1)
variable {n:ℕ}
lemma sigmaHigh (hi:8 ≤ n):sigma n ≤ R (sigmaTop n):=by
  obtain ⟨p,u⟩:=reciprocal_bounds hi
  rw [Constants.sigma_cos]
  refine (Constants.cos_decimal p u).2.trans (hsub R_M.ge ?_)
  rw [inv_pow,← div_eq_mul_inv]
  exact lquot (by norm_num [hconstant]) (rNatPow n).ge
    (by have:0 < n:=by omega
        positivity)
lemma betaOne (hi:8 ≤ n):1+(n:ℝ)⁻¹ ≤ R (betaTerm n):=by
  have u:=qu_nat 1 (by omega:0 < n)
  rw [Nat.cast_one,one_div] at u
  exact hadd R_M.ge u
lemma betaPrice (hi:8 ≤ n):sigma n * ArcIntegral.beta n ≤ R (betaCost n):=by
  exact hmul (sigmaHigh hi) ((ArcIntegral.beta_eq n).le.trans (halfHigh (betaOne hi)))
    (ArcIntegral.beta_pos hi).le
lemma factorExp (hi:8 ≤ n):Real.exp ((n:ℝ)⁻¹/4) ≤ R (qu (4*n) (4*n-1)):=by
  obtain ⟨p,u⟩:=reciprocal_bounds hi
  have m:(8:ℝ) ≤ n:=by exact_mod_cast hi
  have z:0 < (n:ℝ):=by linarith
  have b:0 < 4*(n:ℝ)-1:=by linarith
  have t:0 < 1-(n:ℝ)⁻¹/4:=by linarith
  refine (smallExponential (sub_pos.mp t) le_rfl).trans (le_trans ?_
    (qu_nat _ (by omega:0 < 4*n-1)))
  rw [Nat.cast_sub (by omega:1 ≤ 4*n),Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one]
  exact le_of_eq (by field_simp)
lemma factorHigh (hi:8 ≤ n):ArcIntegral.factor n ≤ R (factorCost n) :=
  hmul (hmul (sigmaHigh hi) (betaOne hi) (by positivity)) (factorExp hi) (Real.exp_pos _).le
end Tang.Node
namespace Tang.Node
open Tang.Path Tang.Mellin Tang.FP Tang.Pass
open scoped ComplexConjugate
open Tang.ArcIntegral
noncomputable def singleSchedule (L c:ℝ) (l:0 < L) (p:0 ≤ c):Schedule 1 L :=
  ⟨fun _ => 0,fun _ => c,fun _ => ⟨le_rfl,l⟩,fun _ => p⟩
lemma singleValue {L c s:ℝ} (l:0 < L) (p:0 ≤ c) (h:0 < s) :
    (singleSchedule L c l p).value s = c:=by
  simp [singleSchedule,Schedule.value,h]
lemma singleResult {L c:ℝ} (l:0 < L) (p:0 ≤ c) (n:ℕ) (e:ℝ) :
    (singleSchedule L c l p).result n e =
      ((π+L*Real.exp (L/2)*half L+1.3/(n-1)-bottom L)*c+half L)*factor n +
        (1+sigma n*ArcIntegral.beta n*(L+2.12))*e:=by
  simp [Schedule.result,Schedule.amount,Schedule.total,singleSchedule,top]
  ring
namespace Stop
variable (V:Stop) {n:ℕ}
noncomputable def extraTime (n:ℕ):=qu (scaled 130000) ((n-1)*M)
lemma extraUp (hi:8 ≤ n):1.3/((n:ℝ)-1) ≤ R (extraTime n):=by
  have r:0 < n-1:=by omega
  refine hquot (by norm_num [hconstant]) ?_ (mul_pos r M_pos)
  rw [R_mul_M,Nat.cast_sub (by omega:1 ≤ n),Nat.cast_one]
end Stop
end Tang.Node
namespace Tang.Node
open Tang.Path Tang.Mellin Tang.FP Tang.Pass
open scoped ComplexConjugate
noncomputable def minEnergy (B:Tile):=max (B.h+B.q) (10^23)
variable {n d P G:ℕ} {p:ℂ[X]} {F g:ℂ → ℂ} {B:Tile} {l:List Spot}
    {D:Tang.Mirror.Data n p F g}
end Tang.Node
end
section
namespace Tang.Span
open Tang.Path Tang.Mellin Tang.FP Tang.Pass Tang.Node
open scoped ComplexConjugate
noncomputable def flat (n r:ℝ) :=
  2*n*(n+r)*(r-n*Real.log (1+r/n))/r^2-n
noncomputable def pair (n r:ℝ) :=
  n*(r-n*Real.log (1+r/n))/r
noncomputable def raw (n r b:ℝ) :=
  flat n r - 2*b*pair n r + n*b^2
noncomputable def kernel (n r b u:ℝ) :=
  (1-u/r-b)^2/(1+u/n)^2
noncomputable def anti (n r b u:ℝ) :=
  let z:=1-b+n/r
  z^2 * (u/(1+u/n)) - 2*n*z*(n/r) * Real.log (1+u/n) + (n/r)^2 * u
variable {n N r b u:ℝ}
lemma antiDeriv (hn:0 < n) (hr:0 < r) (hu:0 ≤ u) (b:ℝ) :
    HasDerivAt (anti n r b) (kernel n r b u) u:=by
  let z:=1-b+n/r
  have l:0 < 1+u/n:=by positivity
  have d:HasDerivAt (fun x => 1+x/n) (1/n) u :=
    ((hasDerivAt_id' u).div_const n).const_add 1
  have a:=((hasDerivAt_id' u).div d l.ne').const_mul (z^2)
  have c:=(d.log l.ne').const_mul (2*n*z*(n/r))
  have f:=(hasDerivAt_id' u).const_mul ((n/r)^2)
  refine ((a.sub c).add f).congr_deriv ?_
  simp only [kernel,z]
  field_simp
  ring
lemma kernelIntegrable (hn:0 < n) (hr:0 < r) (b:ℝ) :
    IntervalIntegrable (kernel n r b) volume 0 r:=by
  apply ContinuousOn.intervalIntegrable_of_Icc hr.le
  unfold kernel
  refine ContinuousOn.div (by fun_prop) (by fun_prop) fun x h => ?_
  have:=h.1
  positivity
lemma rawIntegral (hn:0 < n) (hr:0 < r) (b:ℝ) :
    raw n r b = (∫ u in (0:ℝ)..r,kernel n r b u) + b^2*n/(1+r/n):=by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f:=anti n r b)
    (fun x h => antiDeriv hn hr (by rw [uIcc_of_le hr.le] at h;exact h.1) b)
    (kernelIntegrable hn hr b)]
  have h:0 < 1+r/n:=by positivity
  simp only [raw,flat,pair,anti,zero_div,add_zero,Real.log_one,mul_zero,sub_zero]
  field_simp
  ring
end Tang.Span
namespace Tang.Span
open Tang.Path Tang.Mellin Tang.FP Tang.Pass Tang.Node
open scoped ComplexConjugate
variable {n N r b a:ℝ}
lemma rawNonneg (hn:0 < n) (hr:0 < r) (b:ℝ):0 ≤ raw n r b:=by
  rw [rawIntegral hn hr]
  refine add_nonneg (intervalIntegral.integral_nonneg hr.le ?_) (by positivity)
  exact fun _ _ => div_nonneg (sq_nonneg _) (sq_nonneg _)
lemma rawMono (hn:0 < n) (hN:n ≤ N) (hr:0 < r) (b:ℝ) :
    raw n r b ≤ raw N r b:=by
  have p:=hn.trans_le hN
  rw [rawIntegral hn hr,rawIntegral p hr]
  refine add_le_add (intervalIntegral.integral_mono_on hr.le
    (kernelIntegrable hn hr b) (kernelIntegrable p hr b) ?_) ?_
  · intro x hx
    have q:=hx.1
    refine div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) ?_
    exact pow_le_pow_left₀ (by positivity)
      (add_le_add_right (div_le_div_of_nonneg_left q hn hN) 1) _
  exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hN (sq_nonneg _))
    (by positivity) (add_le_add_right (div_le_div_of_nonneg_left hr.le hn hN) 1)
lemma rawHomogeneous (hn:0 < n) (ha:0 < a) (b:ℝ) :
    raw n (n*a) b = n*raw 1 a b:=by
  rw [raw,flat,pair,raw,flat,pair,mul_div_cancel_left₀ _ hn.ne',div_one]
  field_simp
noncomputable def reach (fix:Bool) (n N a:ℝ) :=
  (if fix then N else n)*a
lemma reachPos (hn:0 < n) (hN:n ≤ N) (ha:0 < a) (fix:Bool) :
    0 < reach fix n N a:=by
  have p:=hn.trans_le hN
  unfold reach
  split <;> positivity
lemma rawRange (hn:0 < n) (hN:n ≤ N) (ha:0 < a) (b:ℝ) (fix:Bool) :
    raw n (reach fix n N a) b ≤ raw N (N*a) b:=by
  have p:=hn.trans_le hN
  unfold reach
  split
  · exact rawMono hn hN (mul_pos p ha) b
  rw [rawHomogeneous hn ha,rawHomogeneous p ha]
  exact mul_le_mul_of_nonneg_right hN (rawNonneg one_pos ha _)
lemma flatRange (hn:0 < n) (hN:n ≤ N) (ha:0 < a) (fix:Bool) :
    0 ≤ flat n (reach fix n N a) ∧ flat n (reach fix n N a) ≤ flat N (N*a):=by
  simpa [raw] using And.intro (rawNonneg hn (reachPos hn hN ha fix) 0)
    (rawRange hn hN ha 0 fix)
end Tang.Span
namespace Tang.Span
open Tang.Path Tang.Mellin Tang.FP Tang.Pass Tang.Node
open scoped ComplexConjugate
noncomputable def law (u:ℝ):=(1+u)*Real.log (1+u)^2/u^2
lemma lowerLog {u:ℝ} (hu:0 ≤ u) :
    2*u ≤ (2+u)*Real.log (1+u):=by
  let f (x:ℝ):=Real.log (1+x)-2*x/(2+x)
  let g (x:ℝ):=x^2/((1+x)*(2+x)^2)
  have d (x:ℝ) (p:x ∈ Icc (0:ℝ) u):HasDerivAt f (g x) x:=by
    have y:=hasDerivAt_id' x
    have a:0 < 1+x:=by linarith [p.1]
    have b:0 < 2+x:=by linarith [p.1]
    refine (((y.const_add 1).log a.ne').sub
      ((y.const_mul 2).div (y.const_add 2) b.ne')).congr_deriv ?_
    simp only [g]
    field_simp
    ring
  have v:=Pass.increasing hu d (fun x h => by unfold g;have:=h.1;positivity)
  have a:f 0 = 0:=by norm_num [f]
  rw [a] at v
  change 0 ≤ Real.log (1+u)-2*u/(2+u) at v
  rw [mul_comm (2+u)]
  exact (div_le_iff₀ (by positivity:0 < 2+u)).mp (sub_nonneg.mp v)
lemma lawDeriv {x:ℝ} (p:0 < x) :
    HasDerivAt law
      (Real.log (1+x)*(2*x-(2+x)*Real.log (1+x))/x^3) x:=by
  have z:0 < 1+x:=by positivity
  have y:=hasDerivAt_id' x
  have a:=y.const_add 1
  refine ((a.mul ((a.log z.ne').pow 2)).div (y.pow 2) (pow_ne_zero 2 p.ne')).congr_deriv ?_
  simp only [Pi.pow_apply,Pi.mul_apply,Nat.cast_ofNat,show 2-1=1 from rfl,pow_one]
  field_simp
  ring
lemma lawAntitone:AntitoneOn law (Ioi (0:ℝ)):=by
  refine antitoneOn_of_deriv_nonpos (convex_Ioi _)
    (fun _ h => (lawDeriv h).continuousAt.continuousWithinAt)
    (fun _ h => (lawDeriv (interior_subset h)).differentiableAt.differentiableWithinAt) ?_
  intro x h
  have p:0 < x:=interior_subset h
  rw [(lawDeriv p).deriv]
  exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos
    (Real.log_pos (by linarith)).le (sub_nonpos.mpr (lowerLog p.le))) (by positivity)
end Tang.Span
namespace Tang.Span
open Tang.Path Tang.Mellin Tang.FP Tang.Pass Tang.Node
open scoped ComplexConjugate
noncomputable def speedAt (fix:Bool) (n N a:ℝ):=1+reach fix n N a/n
noncomputable def clockAt (fix:Bool) (n N a:ℝ):=n*Real.log (speedAt fix n N a)
noncomputable def period (fix:Bool) (n N a:ℝ):=reach fix n N a/speedAt fix n N a
variable {n m N a:ℝ}
lemma speedEnd (p:0 < N) (a:ℝ) (fix:Bool):speedAt fix N N a = 1+a:=by
  rw [speedAt,reach,ite_self,mul_div_cancel_left₀ _ p.ne']
lemma speedGt (hn:0 < n) (hN:n ≤ N) (ha:0 < a) (fix:Bool) :
    1 < speedAt fix n N a:=lt_add_of_pos_right _ (div_pos (reachPos hn hN ha fix) hn)
lemma clockPositive (hn:0 < n) (hN:n ≤ N) (ha:0 < a) (fix:Bool) :
    0 < clockAt fix n N a:=mul_pos hn (Real.log_pos (speedGt hn hN ha fix))
lemma periodPositive (hn:0 < n) (hN:n ≤ N) (ha:0 < a) (fix:Bool) :
    0 < period fix n N a :=
  div_pos (reachPos hn hN ha fix) (zero_lt_one.trans (speedGt hn hN ha fix))
lemma reachLe (h:n ≤ m) (ha:0 < a) (fix:Bool) (N:ℝ) :
    reach fix n N a ≤ reach fix m N a:=by
  unfold reach
  split
  · exact le_rfl
  exact mul_le_mul_of_nonneg_right h ha.le
lemma speedLess (hn:0 < n) (hm:n ≤ m) (hN:m ≤ N) (ha:0 < a) (fix:Bool) :
    speedAt fix m N a ≤ speedAt fix n N a:=by
  have p:=hn.trans_le hm
  unfold speedAt reach
  split
  · exact add_le_add_right (div_le_div_of_nonneg_left
      (mul_nonneg (p.le.trans hN) ha.le) hn hm) 1
  rw [mul_div_cancel_left₀ _ hn.ne',mul_div_cancel_left₀ _ p.ne']
lemma periodMono (hn:0 < n) (hm:n ≤ m) (hN:m ≤ N) (ha:0 < a) (fix:Bool) :
    period fix n N a ≤ period fix m N a :=
  div_le_div₀ (reachPos (hn.trans_le hm) hN ha fix).le (reachLe hm ha fix N)
    (zero_lt_one.trans (speedGt (hn.trans_le hm) hN ha fix)) (speedLess hn hm hN ha fix)
lemma timeLaw (hn:0 < n) (hN:n ≤ N) (ha:0 < a) (fix:Bool) :
    clockAt fix n N a ^ 2 / period fix n N a =
      reach fix n N a * law (speedAt fix n N a-1):=by
  have p:=reachPos hn hN ha fix
  have b:=zero_lt_one.trans (speedGt hn hN ha fix)
  rw [clockAt,period,law,add_sub_cancel]
  rw [show speedAt fix n N a - 1 = reach fix n N a/n by rw [speedAt,add_sub_cancel_left]]
  field_simp
lemma timeEnd (hn:0 < n) (hN:n ≤ N) (ha:0 < a) (fix:Bool) :
    clockAt fix n N a ^ 2 / period fix n N a ≤
      clockAt fix N N a ^ 2 / period fix N N a:=by
  have p:=hn.trans_le hN
  have x:=sub_pos.mpr (speedGt hn hN ha fix)
  have y:=sub_pos.mpr (speedGt p le_rfl ha fix)
  rw [timeLaw hn hN ha,timeLaw p le_rfl ha]
  exact mul_le_mul (reachLe hN ha fix N)
    (lawAntitone y x (sub_le_sub_right (speedLess hn hN le_rfl ha fix) 1))
    (by unfold law;positivity) (reachPos p le_rfl ha fix).le
end Tang.Span
namespace Tang.Span
open Tang.Path Tang.Mellin Tang.FP Tang.Pass Tang.Node
open scoped ComplexConjugate
variable {e n N a:ℝ}
lemma logTangent {x y:ℝ} (p:0 < x) (q:0 < y) :
    y*Real.log x ≤ y*Real.log y+x-y:=by
  have z:=Real.log_le_sub_one_of_pos (div_pos p q)
  rw [Real.log_div p.ne' q.ne'] at z
  have h:=mul_le_mul_of_nonneg_left z q.le
  rw [mul_sub y (x/y),mul_div_cancel₀ _ q.ne'] at h
  linarith
lemma speedMass (hn:0 < n) (N a:ℝ) (fix:Bool) :
    n*speedAt fix n N a = n+reach fix n N a:=by
  rw [speedAt,mul_add,mul_one,mul_div_cancel₀ _ hn.ne']
lemma affineMass (p:0 < e) (l:e ≤ n) (u:n ≤ N) (fix:Bool) (a:ℝ) :
    (N-n)*(e*speedAt fix e N a)+(n-e)*(N*speedAt fix N N a) =
      (N-e)*(n*speedAt fix n N a):=by
  have q:=p.trans_le l
  rw [speedMass p,speedMass q,speedMass (q.trans_le u)]
  unfold reach
  split <;> ring
lemma clockChord (p:0 < e) (l:e ≤ n) (u:n ≤ N) (h:0 < a) (fix:Bool) :
    (N-n)*clockAt fix e N a+(n-e)*clockAt fix N N a ≤ (N-e)*clockAt fix n N a:=by
  have q:=p.trans_le l
  have t:=q.trans_le u
  have y:=zero_lt_one.trans (speedGt q u h fix)
  have x:=logTangent (zero_lt_one.trans (speedGt p (l.trans u) h fix)) y
  have z:=logTangent (zero_lt_one.trans (speedGt t le_rfl h fix)) y
  have k:=affineMass p l u fix a
  have j:=sub_nonneg.mpr l
  have b:=sub_nonneg.mpr u
  apply le_of_mul_le_mul_left _ y
  rw [clockAt,clockAt,clockAt]
  linear_combination (N-n)*e*x + (n-e)*N*z + k
end Tang.Span
namespace Tang.Span
open Tang.Path Tang.Mellin Tang.FP Tang.Pass Tang.Node
open scoped ComplexConjugate
noncomputable def arc (n t:ℝ):=Real.arsinh (t/(2*n))
noncomputable def curve (n t:ℝ):=2*arc n t
noncomputable def stretch (n t:ℝ):=Real.exp (arc n t)
noncomputable def speedRadius (n t:ℝ):=n*(1-Real.exp (-curve n t))
variable {n N t u:ℝ}
lemma arcPositive (p:0 < n) (h:0 < t):0 < arc n t :=
  Real.arsinh_pos_iff.mpr (by positivity)
lemma curvePositive (p:0 < n) (h:0 < t):0 < curve n t :=
  mul_pos zero_lt_two (arcPositive p h)
lemma arcNonneg (p:0 < n) (h:0 ≤ t):0 ≤ arc n t :=
  Real.arsinh_nonneg_iff.mpr (by positivity)
lemma curveNonneg (p:0 < n) (h:0 ≤ t):0 ≤ curve n t :=
  mul_nonneg zero_le_two (arcNonneg p h)
lemma curveZero (n:ℝ):curve n 0 = 0:=by simp [curve,arc]
lemma curveStrict (p:0 < n):StrictMono (curve n) :=
  fun _ _ h => mul_lt_mul_of_pos_left
    (Real.arsinh_lt_arsinh.mpr (div_lt_div_of_pos_right h (by positivity))) zero_lt_two
lemma arcAnti (p:0 < n) (h:n ≤ N) (u:0 ≤ t):arc N t ≤ arc n t :=
  Real.arsinh_le_arsinh.mpr (div_le_div_of_nonneg_left u (by positivity)
    (mul_le_mul_of_nonneg_left h zero_le_two))
lemma stretchPos (n t:ℝ):0 < stretch n t:=Real.exp_pos _
lemma stretchAnti (p:0 < n) (h:n ≤ N) (u:0 ≤ t):stretch N t ≤ stretch n t :=
  Real.exp_le_exp.mpr (arcAnti p h u)
lemma curveHalf (n t:ℝ):curve n t/2 = arc n t:=by rw [curve];ring
lemma arcSinh (n t:ℝ):Real.sinh (arc n t) = t/(2*n):=Real.sinh_arsinh _
lemma curveSinh (p:0 < n) (t:ℝ) :
    n*Real.sinh (curve n t) = t*Real.cosh (arc n t):=by
  rw [curve,Real.sinh_two_mul,arcSinh]
  field_simp
lemma curveGap (p:0 < n) (t:ℝ) :
    Real.cosh (curve n t)-1 = t^2/(2*n^2):=by
  have h:=Real.cosh_sq_sub_sinh_sq (arc n t)
  rw [arcSinh] at h
  rw [curve,Real.cosh_two_mul,arcSinh]
  calc
    _ = 2*(t/(2*n))^2:=by linarith
    _ = _:=by field_simp
lemma curveRadius (p:0 < n) (t:ℝ) :
    speedRadius n t = t/stretch n t:=by
  have k:=arcSinh n t
  rw [Real.sinh_eq,Real.exp_neg,show Real.exp (arc n t) = stretch n t from rfl] at k
  have v:=stretchPos n t
  rw [speedRadius,curve,Real.exp_neg,show 2*arc n t=arc n t+arc n t by ring,Real.exp_add]
  change n*(1-(stretch n t*stretch n t)⁻¹) = t/stretch n t
  field_simp at k ⊢
  linarith
end Tang.Span
namespace Tang.Span
open Tang.Path Tang.Mellin Tang.FP Tang.Pass Tang.Node
open scoped ComplexConjugate
variable {x y e n N t:ℝ}
lemma tangentSinh (p:0 ≤ y) (e:y ≤ x) :
    (x-y)*Real.cosh y ≤ Real.sinh x-Real.sinh y:=by
  have v:=mul_le_mul_of_nonneg_right (Real.self_le_sinh_iff.mpr (sub_nonneg.mpr e))
    (Real.cosh_pos y).le
  have w:=le_mul_of_one_le_left (Real.sinh_nonneg_iff.mpr p) (Real.one_le_cosh (x-y))
  have k:=Real.sinh_add (x-y) y
  rw [sub_add_cancel] at k
  linarith
lemma tanhSmall (p:0 ≤ y):Real.tanh y ≤ y:=by
  let f (z:ℝ):=z*Real.cosh z-Real.sinh z
  let g (z:ℝ):=z*Real.sinh z
  have a (z:ℝ) (_:z ∈ Icc (0:ℝ) y):HasDerivAt f (g z) z:=by
    refine (((hasDerivAt_id' z).mul (Real.hasDerivAt_cosh z)).sub
      (Real.hasDerivAt_sinh z)).congr_deriv ?_
    unfold g
    ring
  have b:=Pass.increasing p a (fun _ h =>
    mul_nonneg h.1 (Real.sinh_nonneg_iff.mpr h.1))
  rw [Real.tanh_eq_sinh_div_cosh,div_le_iff₀ (Real.cosh_pos _)]
  simpa [f] using b
lemma momentScale (p:0 < n) (t:ℝ):n*Real.sinh (arc n t) = t/2:=by
  rw [arcSinh]
  field_simp
lemma curveTangent (p:0 < n) (h:n ≤ N) (u:0 ≤ t) :
    n*arc n t ≤ n*arc N t + (N-n)*Real.tanh (arc N t):=by
  have v:=tangentSinh (arcNonneg (p.trans_le h) u) (arcAnti p h u)
  have w:=mul_le_mul_of_nonneg_left v p.le
  rw [mul_sub n (Real.sinh _),momentScale p,← momentScale (p.trans_le h)] at w
  rw [Real.tanh_eq_sinh_div_cosh]
  apply le_of_mul_le_mul_right _ (Real.cosh_pos (arc N t))
  rw [add_mul,mul_assoc (N-n),div_mul_cancel₀ _ (Real.cosh_pos _).ne']
  linarith
lemma arcMono (p:0 < n) (h:n ≤ N) (u:0 ≤ t) :
    n*arc n t ≤ N*arc N t:=by
  have v:=mul_le_mul_of_nonneg_left (tanhSmall (arcNonneg (p.trans_le h) u))
    (sub_nonneg.mpr h)
  linarith [curveTangent p h u]
end Tang.Span
namespace Tang.Span
open Tang.Path Tang.Mellin Tang.FP Tang.Pass Tang.Node
open scoped ComplexConjugate
noncomputable def hyp (x t:ℝ):=x*Real.cosh (arc x t)
variable {x e n N t:ℝ}
lemma hypPositive (p:0 < n) (t:ℝ):0 < hyp n t:=mul_pos p (Real.cosh_pos _)
lemma hypSquare (p:0 < n) (t:ℝ):hyp n t ^ 2 = n^2+(t/2)^2:=by
  rw [hyp,← momentScale p,mul_pow,mul_pow]
  linear_combination n^2*Real.cosh_sq_sub_sinh_sq (arc n t)
lemma hypOrder (p:0 < n) (h:n ≤ N) (t:ℝ):hyp n t ≤ hyp N t:=by
  apply le_of_sq_le_sq _ (hypPositive (p.trans_le h) _).le
  rw [hypSquare p,hypSquare (p.trans_le h)]
  exact add_le_add_left (pow_le_pow_left₀ p.le h 2) _
lemma hypSupport (p:0 < n) (l:0 < x) (t:ℝ) :
    n*x+(t/2)^2 ≤ hyp n t * hyp x t:=by
  have f:=Real.one_le_cosh (arc n t-arc x t)
  rw [Real.cosh_sub] at f
  have b:=mul_le_mul_of_nonneg_left f (mul_pos p l).le
  rw [hyp,hyp,sq (t/2),← momentScale p]
  conv_lhs => rhs;rhs; rw [momentScale p,← momentScale l]
  linarith
lemma weightedStretch (p:0 < n) (t:ℝ) :
    n*stretch n t = hyp n t + t/2:=by
  rw [stretch,← Real.cosh_add_sinh,mul_add,momentScale p,hyp]
lemma weightedMono (p:0 < n) (h:n ≤ N) (t:ℝ) :
    n*stretch n t ≤ N*stretch N t:=by
  rw [weightedStretch p,weightedStretch (p.trans_le h)]
  exact add_le_add_left (hypOrder p h t) _
lemma stretchChord (p:0 < e) (l:e ≤ n) (u:n ≤ N) (t:ℝ) :
    (N-e)*(n*stretch n t) ≤ (N-n)*(e*stretch e t)+(n-e)*(N*stretch N t):=by
  have q:=p.trans_le l
  have h:=q.trans_le u
  have a:=sub_nonneg.mpr u
  have b:=sub_nonneg.mpr l
  rw [weightedStretch p,weightedStretch q,weightedStretch h]
  apply le_of_mul_le_mul_left _ (hypPositive q t)
  linear_combination (N-n)*hypSupport q p t + (n-e)*hypSupport q h t +
    (N-e)*hypSquare q t
end Tang.Span
namespace Tang.Span
open Tang.Path Tang.Mellin Tang.FP Tang.Pass Tang.Node
open scoped ComplexConjugate
variable {e n N a t C:ℝ} {fix:Bool}
lemma ratioIff (p:0 < n) (u:n ≤ N) (h:0 < a) (fix:Bool) (C t:ℝ) :
    period fix n N a*C ≤ speedRadius n t ↔
      reach fix n N a*C*(n*stretch n t) ≤ t*(n+reach fix n N a):=by
  have v:=zero_lt_one.trans (speedGt p u h fix)
  rw [period,curveRadius p,div_mul_eq_mul_div,div_le_div_iff₀ v (stretchPos _ _),
    ← speedMass p N a fix]
  constructor
  · intro k
    linear_combination n*k
  intro k
  apply le_of_mul_le_mul_left _ p
  linarith
lemma ratioBound (p:0 < e) (l:e ≤ n) (u:n ≤ N)
    (ha:0 < a) (t:ℝ) (hc:0 ≤ C)
    (r:period fix e N a*C ≤ speedRadius e t)
    (s:period fix N N a*C ≤ speedRadius N t) :
    period fix n N a*C ≤ speedRadius n t:=by
  have q:=p.trans_le l
  have h:=q.trans_le u
  rcases (l.trans u).eq_or_lt with v|v
  · exact (le_antisymm l (u.trans_eq v.symm)) ▸ r
  rw [ratioIff p (l.trans u) ha] at r
  rw [ratioIff h le_rfl ha] at s
  rw [ratioIff q u ha]
  have j:=sub_nonneg.mpr u
  have k:=sub_nonneg.mpr l
  unfold reach at r s ⊢
  split at r <;> rename_i f
  · rw [ite_eq_left f] at s ⊢
    apply le_of_mul_le_mul_left _ (sub_pos.mpr v)
    linear_combination (N*a*C)*stretchChord p l u t + (N-n)*r + (n-e)*s
  rw [ite_eq_right f] at s ⊢
  have d:a*C*(N*stretch N t) ≤ t*(1+a):=by
    apply le_of_mul_le_mul_left _ h
    linarith
  linear_combination n*d + n*a*C*weightedMono q u t
end Tang.Span
namespace Tang.Span
open Tang.Path Tang.Mellin Tang.FP Tang.Pass Tang.Node
open scoped ComplexConjugate
variable {e n N t u v w x:ℝ}
noncomputable def Through (e n N u v w:ℝ):=(N-n)*u+(n-e)*w ≤ (N-e)*v
lemma tangentRange (p:0 < e) (l:e ≤ n) (h:n ≤ N)
    (s:0 ≤ t) (y:Through e n N u v w) (k:e < N) :
    n*arc n t-v ≤ max (N*arc N t-w) (e*arc N t+(N-e)*Real.tanh (arc N t)-u):=by
  have q:=p.trans_le l
  have b:=le_max_left (N*arc N t-w) (e*arc N t+(N-e)*Real.tanh (arc N t)-u)
  have a:=le_max_right (N*arc N t-w) (e*arc N t+(N-e)*Real.tanh (arc N t)-u)
  have v₀:=sub_nonneg.mpr h
  have v₁:=sub_nonneg.mpr l
  apply le_of_mul_le_mul_left _ (sub_pos.mpr k)
  unfold Through at y
  linear_combination (N-n)*a + (n-e)*b + y + (N-e)*curveTangent q h s
lemma expRange (p:0 < e) (l:e ≤ n) (h:n ≤ N) (s:0 ≤ t)
    (f:ℝ → ℝ) (y:Through e n N (f e) (f n) (f N)) :
    Real.exp (n*arc n t-f n) ≤
      max (Real.exp (N*arc N t-f N))
        (Real.exp (e*arc N t+(N-e)*Real.tanh (arc N t)-f e)):=by
  rcases (l.trans h).eq_or_lt with z|z
  · rw [le_antisymm h (z.symm.le.trans l)]
    exact le_max_left _ _
  refine (Real.exp_le_exp.mpr (tangentRange p l h s y z)).trans ?_
  rcases le_total (N*arc N t-f N) (e*arc N t+(N-e)*Real.tanh (arc N t)-f e) with a|a
  · rw [max_eq_right a]
    exact le_max_right _ _
  rw [max_eq_left a]
  exact le_max_left _ _
lemma sqrtThrough (p:0 < e) (l:e ≤ n) (h:n ≤ N) :
    Through e n N (Real.sqrt e) (Real.sqrt n) (Real.sqrt N):=by
  have q:=p.trans_le l
  have r:=q.trans_le h
  have a:=mul_nonneg (sub_nonneg.mpr h) (sq_nonneg (Real.sqrt n-Real.sqrt e))
  have b:=mul_nonneg (sub_nonneg.mpr l) (sq_nonneg (Real.sqrt n-Real.sqrt N))
  rw [sub_sq,Real.sq_sqrt q.le,Real.sq_sqrt p.le] at a
  rw [sub_sq,Real.sq_sqrt q.le,Real.sq_sqrt r.le] at b
  unfold Through
  apply le_of_mul_le_mul_left _ (Real.sqrt_pos.mpr q)
  rw [mul_left_comm (Real.sqrt n) (N-e),Real.mul_self_sqrt q.le]
  linarith
lemma widthThrough (p:0 < e) (l:e ≤ n) (h:n ≤ N) :
    Through e n N (2*Pulse.width e) (2*Pulse.width n) (2*Pulse.width N):=by
  have r:=sqrtThrough p l h
  unfold Through at *
  unfold Pulse.width
  linarith
end Tang.Span
namespace Tang.Span
open Tang.Path Tang.Mellin Tang.FP Tang.Pass Tang.Node
open scoped ComplexConjugate
open Tang.Mean Tang.Logistic
structure Band (e n N:ℕ):Prop where
  start:8 ≤ e
  lo:e ≤ n
  hi:n ≤ N
namespace Band
variable {e n N:ℕ} (I:Band e n N)
include I
lemma high:8 ≤ n:=I.start.trans I.lo
lemma highEnd:8 ≤ N:=I.high.trans I.hi
lemma l:(e:ℝ) ≤ n:=by exact_mod_cast I.lo
lemma u:(n:ℝ) ≤ N:=by exact_mod_cast I.hi
lemma p:(8:ℝ) ≤ e:=by exact_mod_cast I.start
lemma low:0 < e:=lt_of_lt_of_le (by decide:0 < 8) I.start
lemma pos:0 < (e:ℝ):=by exact_mod_cast I.low
lemma np:0 < (n:ℝ):=I.pos.trans_le I.l
lemma top:0 < (N:ℝ):=I.np.trans_le I.u
lemma denominator:R (e^2*M) ≤ (n:ℝ)^2 :=
  (rNatPow e).le.trans (pow_le_pow_left₀ (Nat.cast_nonneg _) I.l _)
lemma nuBound:nu (n:ℝ)⁻¹ ≤ R (nuTop e):=by
  obtain ⟨p,h⟩:=reciprocal_bounds I.high
  refine (lowNu p h).trans ?_
  rw [inv_pow,← div_eq_mul_inv]
  exact hadd R_M.ge (hquot (by norm_num [hconstant]) I.denominator
    (mul_pos (pow_pos I.low _) M_pos))
lemma halfBound:nu ((n:ℝ)⁻¹/2)^2 ≤ R (halfTop e):=by
  obtain ⟨p,h⟩:=reciprocal_bounds I.high
  refine (lowNuHalf p h).trans ?_
  rw [inv_pow,← div_eq_mul_inv]
  exact hadd R_M.ge (hquot (by norm_num [hconstant]) I.denominator
    (mul_pos (pow_pos I.low _) M_pos))
lemma sigPrice:R (sigLow e) ≤ 1-1.234/(n:ℝ)^2:=by
  refine (sigDownReal I.start).trans (sub_le_sub_left ?_ _)
  exact div_le_div_of_nonneg_left (by norm_num) (sq_pos_of_pos I.pos)
    (pow_le_pow_left₀ I.pos.le I.l 2)
lemma sigBound:R (sigLow e) ≤ sigma n :=
  I.sigPrice.trans (sigmaLow I.high)
lemma rhoPrice:R (rhoLow e) ≤ 1.3862*((n:ℝ)+1)/(1.3863*n+1.844):=by
  refine (rhoDown e).trans ?_
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith [I.l]
lemma mOneBound:R (mOneLow e) ≤ M1 n:=by
  refine le_trans ?_ (momentLow I.high)
  rw [mLow,mOneLow]
  refine lmul (lmul (lmul (by norm_num [hconstant]) I.sigPrice) I.rhoPrice)
    (lsub R_M.le (hquot (by norm_num [hconstant]) ((R_mul_M e).le.trans I.l)
      (mul_pos I.low M_pos)) ?_)
  rw [div_le_iff₀ I.np]
  linarith [I.p,I.l]
lemma kBound:constantC n ≤ R (kTop e) :=
  (priceKappa I.high).trans (hadd (by norm_num [hconstant])
    (hquot (by norm_num [hconstant]) ((R_mul_M e).le.trans I.l) (mul_pos I.low M_pos)))
end Band
end Tang.Span
namespace Tang.Span
open Tang.Path Tang.Mellin Tang.FP Tang.Pass Tang.Node
open scoped ComplexConjugate
namespace Band
variable {e n N:ℕ} (I:Band e n N)
include I
lemma price (B:Tile):1-(R B.h+R B.q)/constantC n ≤ R (B.m e)^2:=by
  refine le_trans ?_ (rootCost _)
  refine le_trans ?_ (R_le.mpr (Nat.le_succ _))
  exact hsub R_M.ge (lquot (R_add _ _).le I.kBound (Mean.constantPos I.high))
lemma scale (B:Tile):2*R (B.m e)*R (B.e e)*constantC n ≤ 1:=by
  have p:=B.mPos e
  have y:=Mean.constantPos I.high
  have v:=lquot R_M.le (htwice (hmul (le_refl (R (B.m e))) I.kBound y.le)) (by positivity)
  rw [le_div_iff₀ (by positivity)] at v
  rw [Tile.e]
  linarith
lemma endCap (B:Tile):1+R B.Q/((1+sigma n)*n) ≤ R (B.z e)^2:=by
  have v:=Nat.add_pos_left M_pos (sigLow e)
  have h:=(lscale e (ladd R_M.le I.sigBound)).trans
    (mul_le_mul_of_nonneg_right I.l (add_nonneg zero_le_one (sig I.high).le))
  refine le_trans ?_ (rootCost _)
  exact hadd R_M.ge (hquot le_rfl (h.trans_eq (mul_comm _ _)) (mul_pos I.low v))
lemma ready (B:Tile):Ready n (B.box e) :=
  ⟨R_nonneg _,R_nonneg _,inverseUp,Pass.widthPrice I.high,R_nonneg _,
    B.mPos _,R_nonneg _,I.price B,I.scale B,R_nonneg _,I.endCap B⟩
lemma contactRate:2/(1+sigma n) ≤ R (Tile.k e) :=
  hquot (by norm_num [eqTwice]) (ladd R_M.le I.sigBound) (Nat.add_pos_left M_pos _)
lemma arcPrice (B:Tile):2*R B.Q/(1+sigma n) ≤ R (B.arc e):=by
  rw [mul_div_right_comm]
  exact (mul_le_mul_of_nonneg_right I.contactRate (R_nonneg _)).trans (R_mu _ _)
variable {p:ℂ[X]} {F g:ℂ → ℂ} {B:Tile} {G:ℕ}
lemma imaginary (S:Spin n p F g) (h:Here n g (B.box e)) :
    (g 0).im^2 ≤ R (B.imaginary e):=by
  have t:=sig I.high
  have l:=(S.hardy.angularCharges I.high).1.trans h.angle.2
  rw [mul_comm] at l
  refine ((le_div_iff₀ (by unfold sigma; linarith:(0:ℝ) < 3+sigma n)).mpr l).trans ?_
  refine hquot (le_refl (R B.Q)) (ladd ?_ I.sigBound)
    (Nat.add_pos_left (mul_pos (by decide:0 < 3) M_pos) _)
  norm_num [R_mul_M]
lemma firstFloor (S:Spin n p F g) (h:Here n g (B.box e))
    (i:‖Mirror.initial g‖ ≤ R G):R (B.initialBound e G) ≤ (g 0).re:=by
  have r:=lsub (inverseCharge S i) (I.imaginary S h) (by nlinarith)
  rw [add_sub_cancel_right] at r
  exact (lsqrt r).trans_eq (Real.sqrt_sq S.initial)
end Band
end Tang.Span
namespace Tang.Span
open Tang.Path Tang.Mellin Tang.FP Tang.Pass Tang.Node
open scoped ComplexConjugate
open Tang.Mean Tang.Logistic
variable {n N:ℕ} {a:ℝ}
lemma slowAt (hn:0 < (n:ℝ)) (hN:(n:ℝ) ≤ N) (ha:0 < a) (fix:Bool) :
    slow n (clockAt fix n N a) = (speedAt fix n N a)⁻¹:=by
  rw [slow,clockAt,neg_div,mul_div_cancel_left₀ _ hn.ne',Real.exp_neg,
    Real.exp_log (zero_lt_one.trans (speedGt hn hN ha fix))]
lemma periodAt (hn:0 < (n:ℝ)) (hN:(n:ℝ) ≤ N) (ha:0 < a) (fix:Bool) :
    dur n (clockAt fix n N a) = period fix n N a:=by
  have p:=reachPos hn hN ha fix
  rw [dur,slowAt hn hN ha,period,speedAt]
  field_simp
  ring
lemma priceU (hn:0 < (n:ℝ)) (hN:(n:ℝ) ≤ N) (ha:0 < a) (fix:Bool) :
    U n (clockAt fix n N a) = nu (n:ℝ)⁻¹ * (flat n (reach fix n N a)+n)
      + (Exposure.offset-n):=by
  have p:=reachPos hn hN ha fix
  rw [U,slowAt hn hN ha,periodAt hn hN ha,period,clockAt,speedAt,flat,sub_add_cancel]
  congr 1
  field_simp
lemma priceL (hn:0 < (n:ℝ)) (hN:(n:ℝ) ≤ N) (ha:0 < a) (fix:Bool) :
    L n (clockAt fix n N a) = pair n (reach fix n N a)
      + Exposure.offset - (1/(2*period fix n N a)+1/n):=by
  have p:=reachPos hn hN ha fix
  rw [L,slowAt hn hN ha,periodAt hn hN ha,period,clockAt,speedAt,pair,← sub_add_eq_sub_sub]
  congr 2
  field_simp
lemma lossBound (hi:8 ≤ n) (hn:0 < (n:ℝ)) (hN:(n:ℝ) ≤ N) (ha:0 < a) (fix:Bool) :
    loss n (clockAt fix n N a) ≤ 0.703 / period fix n N a:=by
  rw [loss,periodAt hn hN ha]
  exact div_le_div_of_nonneg_right (mul_le_of_le_one_right (by norm_num) (ratioTop hi))
    (periodPositive hn hN ha fix).le
end Tang.Span
namespace Tang.Span
open Tang.Path Tang.Mellin Tang.FP Tang.Pass Tang.Node
open scoped ComplexConjugate
open Tang.Mean Tang.Logistic
variable {e n N j u:ℕ} {a:ℝ}
noncomputable def uMax (e N j u:ℕ) :=
  let x:=gap j u
  2*N * mu (nuTop e) (qu (Pass.speed j u*(x-timeLo j u)) (x*x)) + scaled 38630 - N*M
noncomputable def endMax (e N:ℕ):=mu (nuTop e) (N*M + scaled 38630)
lemma uBound (e:ℕ) (p:0 < (N:ℝ)) (hu:u ≤ M) (hy:M < Pass.speed j u) :
    R (nuTop e) * (flat N (N*R (gap j u))+N) + (Exposure.offset-N) ≤
      R (uMax e N j u):=by
  have b:=distance hy
  have g:=R_pos.mpr b
  have t:=speed_pos j u
  have d:=sub_nonneg.mpr (capClock hy)
  have h:=hsub (le_refl (R (gap j u))) (clock j hu).1
  have r:=((div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h t.le)
    (mul_nonneg g.le g.le)).trans (hmratio _ _ b b))
  have l:=hmul (le_refl (R (nuTop e))) r (div_nonneg (mul_nonneg t.le d)
    (mul_nonneg g.le g.le))
  rw [← add_sub_assoc]
  refine hsub (hadd ?_ offWindow.2) (R_mul_M N).le
  refine le_trans (le_of_eq ?_) (hscale (2*N) l)
  rw [flat,sub_add_cancel,mul_div_cancel_left₀ _ p.ne',
    show 1+R (gap j u)=R (Pass.speed j u) by rw [gapR hy,add_sub_cancel],Nat.cast_mul,
    Nat.cast_ofNat]
  field_simp
  rw [gapR hy]
  ring
lemma pairBound (p:0 < (N:ℝ)) (hu:u ≤ M) (hy:M < Pass.speed j u) :
    R (lPlus N j u) ≤ pair N (N*R (gap j u))+Exposure.offset:=by
  have h:=R_pos.mpr (distance hy)
  refine ladd ((lscale N (lquot (lsub le_rfl (clock j hu).2 (capClock hy))
    le_rfl h)).trans_eq ?_) offWindow.1
  rw [pair,mul_div_cancel_left₀ _ p.ne',
    show 1+R (gap j u)=R (Pass.speed j u) by rw [gapR hy,add_sub_cancel]]
  field_simp
lemma nuMin (e:ℕ):1 ≤ R (nuTop e):=by
  rw [nuTop,R_add,R_M]
  exact le_add_of_nonneg_right (R_nonneg _)
lemma mainBound (I:Band e n N) (ha:0 < a) (b:ℝ) (fix:Bool) :
    U n (clockAt fix n N a) + b^2 * (nu (n:ℝ)⁻¹ * (n+Exposure.offset)) -
      2*b*(pair n (reach fix n N a)+Exposure.offset) ≤
    R (nuTop e) * (flat N (N*a)+N) + (Exposure.offset-N) +
      b^2 * (R (nuTop e) * (N+Exposure.offset)) - 2*b*(pair N (N*a)+Exposure.offset):=by
  have f:=flatRange I.np I.u ha fix
  have h:=add_nonneg f.1 I.np.le
  have k:=add_nonneg I.np.le ((R_nonneg _).trans offWindow.1)
  have y:=mul_le_mul_of_nonneg_right I.nuBound (add_nonneg h (mul_nonneg (sq_nonneg b) k))
  have z:=mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add f.2 I.u) (mul_le_mul_of_nonneg_left I.u (sq_nonneg b)))
    (sub_nonneg.mpr (nuMin e))
  have r:=rawRange I.np I.u ha b fix
  unfold raw at r
  rw [priceU I.np I.u ha]
  linarith only [r,y,z]
end Tang.Span
namespace Tang.Span
open Tang.Path Tang.Mellin Tang.FP Tang.Pass Tang.Node
open scoped ComplexConjugate
open Tang.Mean Tang.Logistic
noncomputable def runAt (n N j u:ℕ) (fix:Bool):=(if fix then N else n)*gap j u
noncomputable def invAt (n N j u:ℕ) (fix:Bool) :=
  let r:=runAt n N j u fix
  qu (n*M+r) (n*r)
noncomputable def topAt (n N j u:ℕ) (fix:Bool) :=
  let r:=runAt n N j u fix
  qu (n*r) (n*M+r)
noncomputable def penalty (e N j u:ℕ) (fix:Bool) :=
  mu (scaled 50000) (invAt e N j u fix) + qu M (e*M)
noncomputable def drain (e N j u:ℕ) (fix:Bool) :=
  mu (scaled 70300) (invAt e N j u fix)
variable {e n N j u:ℕ} {fix:Bool}
lemma runPrice (n N j u:ℕ) (fix:Bool) :
    R (runAt n N j u fix) = reach fix n N (R (gap j u)):=by
  rw [runAt,R_mul,reach]
  split <;> rfl
lemma invPrice (p:0 < (n:ℝ)) (h:(n:ℝ) ≤ N) (hy:M < Pass.speed j u) (fix:Bool) :
    1/period fix n N (R (gap j u)) ≤ R (invAt n N j u fix):=by
  have a:=R_pos.mpr (distance hy)
  have r:=reachPos p h a fix
  have w:=mul_pos (show 0 < n by exact_mod_cast p)
    (R_pos.mp ((runPrice n N j u fix).symm ▸ r:0 < R (runAt n N j u fix)))
  have z:=R_qu (n*M+runAt n N j u fix) w
  rw [R_add,R_mul_M,R_mul n,runPrice] at z
  refine le_trans (le_of_eq ?_) z
  rw [period,speedAt]
  field_simp
lemma topPrice (p:0 < (n:ℝ)) (h:(n:ℝ) ≤ N) (hy:M < Pass.speed j u) (fix:Bool) :
    period fix n N (R (gap j u)) ≤ R (topAt n N j u fix):=by
  have a:=R_pos.mpr (distance hy)
  have r:=reachPos p h a fix
  have w:=Nat.add_pos_left (mul_pos (show 0 < n by exact_mod_cast p) M_pos)
    (runAt n N j u fix)
  have z:=R_qu (n*runAt n N j u fix) w
  rw [R_add,R_mul_M,R_mul n,runPrice] at z
  refine le_trans (le_of_eq ?_) z
  rw [period,speedAt]
  field_simp
namespace Band
variable (I:Band e n N)
include I
lemma invBound (hy:M < Pass.speed j u) (fix:Bool) :
    1/period fix n N (R (gap j u)) ≤ R (invAt e N j u fix):=by
  have a:=R_pos.mpr (distance hy)
  exact (div_le_div_of_nonneg_left zero_le_one (periodPositive I.pos (I.l.trans I.u) a fix)
    (periodMono I.pos I.l I.u a fix)).trans (invPrice I.pos (I.l.trans I.u) hy fix)
lemma penaltyBound (hy:M < Pass.speed j u) (fix:Bool) :
    1/(2*period fix n N (R (gap j u)))+1/n ≤ R (penalty e N j u fix):=by
  have p:=periodPositive I.np I.u (R_pos.mpr (distance hy)) fix
  refine hadd (le_trans (le_of_eq ?_) (hmul (by norm_num [hconstant] :
    (0.5:ℝ) ≤ R (scaled 50000)) (I.invBound hy fix) (by positivity)))
    (hquot R_M.ge ((R_mul_M e).le.trans I.l) (mul_pos I.low M_pos))
  ring
lemma drainBound (hy:M < Pass.speed j u) (fix:Bool) :
    loss n (clockAt fix n N (R (gap j u))) ≤ R (drain e N j u fix):=by
  have a:=R_pos.mpr (distance hy)
  have p:=periodPositive I.np I.u a fix
  exact (lossBound I.high I.np I.u a fix).trans (le_trans (le_of_eq (by ring))
    (hmul (by norm_num [hconstant]:(0.703:ℝ) ≤ R (scaled 70300))
      (I.invBound hy fix) (by positivity)))
end Band
end Tang.Span
namespace Tang.Span
open Tang.Path Tang.Mellin Tang.FP Tang.Pass Tang.Node
open scoped ComplexConjugate
open Tang.Mean Tang.Logistic
noncomputable def projection (e N j u l b:ℕ) (fix:Bool) :=
  let a:=M+l-b
  uMax e N j u + mu (mu a a) (scaled 14900) + mu (mu b b) (endMax e N) +
    2*mu a (drain e N j u fix) + 2*mu b (penalty e N j u fix) -
    (2*md a (md (M-b) (mOneLow e)) + 2*md b (lPlus N j u))
lemma endBound (e N b:ℕ) :
    R b ^ 2 * (R (nuTop e) * (N+Exposure.offset)) ≤ R (mu (mu b b) (endMax e N)):=by
  have k:=add_nonneg (Nat.cast_nonneg (α:=ℝ) N) ((R_nonneg _).trans offWindow.1)
  exact hmul (hsquare le_rfl (R_nonneg _)) (hmul le_rfl (hadd (R_mul_M N).ge offWindow.2) k)
    (mul_nonneg (R_nonneg _) k)
namespace Band
variable {e n N j u b:ℕ} (I:Band e n N)
include I
lemma proj (l:ℕ) (hu:u ≤ M) (hy:M < Pass.speed j u) (hb:b ≤ M) (fix:Bool) :
    K n (clockAt fix n N (R (gap j u))) (R l) (R b) ≤ R (projection e N j u l b fix):=by
  let a:=M+l-b
  have v:=R_pos.mpr (distance hy)
  have ra:R a = 1+R l-R b:=by
    rw [show a=M+l-b by rfl,R_sub (by omega),R_add,R_M]
  have rb:R (M-b) = 1-R b:=by rw [R_sub hb,R_M]
  have g:=(mul_le_mul_of_nonneg_left (I.drainBound hy fix) (R_nonneg a)).trans (R_mu _ _)
  have m:=(mul_le_mul_of_nonneg_left (I.penaltyBound hy fix) (R_nonneg b)).trans (R_mu _ _)
  have h:=hadd (hadd (hadd (hadd (uBound e I.top hu hy) (partSquare n a I.high))
    (endBound e N b)) (htwice g)) (htwice m)
  have d:=ladd (ltwice (lmul (le_refl (R a)) (lmul rb.le I.mOneBound)))
    (ltwice (lmul (le_refl (R b)) (pairBound I.top hu hy)))
  refine le_trans ?_ (hsub h d)
  rw [K,← ra,priceL I.np I.u v]
  linarith only [mainBound I v (R b) fix]
lemma plain (hu:u ≤ M) (hy:M < Pass.speed j u) (fix:Bool) :
    K n (clockAt fix n N (R (gap j u))) 0 0 ≤ R (projection e N j u 0 0 fix):=by
  simpa only [R_zero] using I.proj 0 hu hy (Nat.zero_le M) fix
end Band
end Tang.Span
namespace Tang.Span
open Tang.Path Tang.Mellin Tang.FP Tang.Pass Tang.Node
open scoped ComplexConjugate
open Tang.Mean Tang.Logistic
noncomputable def surcharge (e N j u:ℕ) (fix:Bool) :=
  let v:=N*timeHi j u
  let y:=mu (mu v v) (invAt N N j u fix)
  let z:=mu (scaled 95000) (invAt e N j u fix)
  mu inverseSize (mu (halfTop e) (qu y (taxBase j u)+z))
variable {e n N j u:ℕ}
lemma clockEnd (p:0 < (N:ℝ)) (hy:M < Pass.speed j u) (fix:Bool) :
    clockAt fix N N (R (gap j u)) = instant N j u:=by
  rw [clockAt,speedEnd p,gapR hy,add_sub_cancel,instant]
namespace Band
variable (I:Band e n N)
include I
lemma clockUp (hu:u ≤ M) (hy:M < Pass.speed j u) (fix:Bool) :
    clockAt fix n N (R (gap j u))^2 / period fix n N (R (gap j u)) ≤
      R (mu (mu (N*timeHi j u) (N*timeHi j u)) (invAt N N j u fix)):=by
  have a:=R_pos.mpr (distance hy)
  have k:=periodPositive I.top le_rfl a fix
  have v:instant N j u ≤ R (N*timeHi j u):=hscale N (clock j hu).2
  refine (timeEnd I.np I.u a fix).trans ?_
  rw [clockEnd I.top hy,← mul_one_div]
  exact hmul (hsquare v (timePos I.highEnd hy).le)
    (invPrice I.top le_rfl hy fix) (by positivity)
lemma clockTax (hu:u ≤ M) (hy:M < Pass.speed j u) (fix:Bool) :
    R (taxBase j u) ≤ π^2+(clockAt fix n N (R (gap j u))/(2*n))^2:=by
  have a:=R_pos.mpr (distance hy)
  have p:=I.np
  have q:=I.top
  refine (taxFloor I.highEnd hu j).trans (add_le_add_right
    (pow_le_pow_left₀ (div_nonneg (timePos I.highEnd hy).le (by positivity)) ?_ 2) _)
  rw [← clockEnd q hy fix,clockAt,clockAt,mul_comm 2,mul_comm 2 (n:ℝ),
    mul_div_mul_left _ _ q.ne',mul_div_mul_left _ _ p.ne']
  exact div_le_div_of_nonneg_right (Real.log_le_log
    (zero_lt_one.trans (speedGt q le_rfl a fix)) (speedLess p I.u le_rfl a fix)) (by norm_num)
lemma shapeBound (hu:u ≤ M) (hy:M < Pass.speed j u) (fix:Bool) :
    Pass.shape n (clockAt fix n N (R (gap j u))) ≤
      period fix n N (R (gap j u)) * R (surcharge e N j u fix):=by
  have a:=R_pos.mpr (distance hy)
  have p:=periodPositive I.np I.u a fix
  have t:0 < taxBase j u :=
    Nat.add_pos_left (by decide:0 < scaled 986900) _
  have y:=hquot (I.clockUp hu hy fix) (I.clockTax hu hy fix) t
  have z:=hmul (by norm_num [hconstant]:(0.95:ℝ) ≤ R (scaled 95000))
    (I.invBound hy fix) (by positivity)
  have nn:=add_nonneg
    (div_nonneg (div_nonneg (sq_nonneg (clockAt fix n N (R (gap j u)))) p.le)
      (add_nonneg (sq_nonneg π) (sq_nonneg (clockAt fix n N (R (gap j u))/(2*n)))))
    (mul_nonneg (by norm_num:(0:ℝ) ≤ 0.95) (div_nonneg zero_le_one p.le))
  have h:=hmul inverseUp (hmul I.halfBound (hadd y z) nn) (mul_nonneg (sq_nonneg _) nn)
  rw [mul_comm,← div_le_iff₀ p,Pass.shape]
  refine le_trans (le_of_eq ?_) h
  ring
end Band
end Tang.Span
namespace Tang.Span
open Tang.Path Tang.Mellin Tang.FP Tang.Pass Tang.Node
open scoped ComplexConjugate
structure Probe where
  fix:Bool
  j:ℕ
  u:ℕ
  l:ℕ
  b:ℕ
  z:ℕ
  reserve:ℕ
namespace Probe
variable (A:Probe) {e n N d u:ℕ} {B:Tile}
noncomputable def P (e N:ℕ):=projection e N A.j A.u A.l A.b A.fix
noncomputable def U (e N:ℕ):=projection e N A.j A.u 0 0 A.fix
noncomputable def tax (e N:ℕ):=surcharge e N A.j A.u A.fix
noncomputable def sample (n N:ℕ):=clockAt A.fix n N (R (gap A.j A.u))
noncomputable def time (n N:ℕ):=period A.fix n N (R (gap A.j A.u))
noncomputable def line (e N:ℕ) (B:Tile) (d u:ℕ) :=
  let a:=M-A.b+A.l
  mu a (B.m e) + A.z + qu (mu (mu u inverseSize) (A.P e N)) (4*A.z) + mu A.b (B.z e) -
    (md (md a (B.e e)) (u-B.h) + md A.l d)
noncomputable def Y (e N:ℕ) (B:Tile) (d:ℕ):=max (A.line e N B d B.H) A.reserve
noncomputable def prices (e n N:ℕ) (B:Tile) (d:ℕ):Coefficients :=
  ⟨R A.l,R A.b,R A.z,R (A.P e N),R (A.U e N),R (A.Y e N B d),R B.w,
    A.time n N * R (A.tax e N)⟩
noncomputable def cost (e N u y:ℕ):=mu y y + mu (A.tax e N) u
noncomputable def total (e N:ℕ) (B:Tile) (d:ℕ):=max
  (A.cost e N B.h (A.line e N B d B.h))
  (A.cost e N B.H (A.Y e N B d))
noncomputable def tests (e N:ℕ) (B:Tile) (d:ℕ):Bool :=
  let D:=Choice.drop e B
  let y:=A.Y e N B d
  let t:=y+d-D
  decide (A.u ≤ M ∧ M < Pass.speed A.j A.u ∧ A.b ≤ M ∧ 0 < A.z ∧
    B.h ≤ B.H ∧ D ≤ y+d ∧ mu (mu B.H inverseSize) (A.U e N) ≤ md t t)
lemma clock (h:A.tests e N B d = true):A.u ≤ M ∧ M < Pass.speed A.j A.u:=by
  rw [tests] at h
  exact ⟨(of_decide_eq_true h).1,(of_decide_eq_true h).2.1⟩
lemma quoteLine (p:0 < A.z) (e N u:ℕ) :
    R u * R inverseSize * R (A.P e N) / (4 * R A.z) ≤
      R (qu (mu (mu u inverseSize) (A.P e N)) (4*A.z)):=by
  have h:=R_mu u inverseSize
  have a:=hmul h (le_refl (R (A.P e N))) (R_nonneg _)
  have q:=hquot a (le_refl (R (4*A.z))) (mul_pos (by decide:0 < 4) p)
  rwa [FP.R_mul 4,Nat.cast_ofNat] at q
lemma upLine (p:0 < A.z) (b:A.b ≤ M) (h:B.h ≤ u) (e n N d:ℕ) :
    max 0 (offset (B.box e) (A.prices e n N B d) (R d) (R u)) ≤ R (A.line e N B d u):=by
  let a:=M-A.b+A.l
  have r:R a = 1-R A.b+R A.l:=by rw [show a=M-A.b+A.l by rfl,R_add,R_sub b,R_M]
  have plus:=hadd (hadd (hadd (R_mu a (B.m e)) (le_refl (R A.z)))
    (A.quoteLine p e N u)) (R_mu A.b (B.z e))
  have minus:=ladd (lmul (R_md a (B.e e)) (R_sub h).le) (R_md A.l d)
  refine max_le (R_nonneg _) (le_trans ?_ (hsub plus minus))
  rw [r]
  simp only [offset,Tile.box,prices]
  exact le_of_eq (by ring)
lemma downPrice (lo:Choice.drop e B ≤ A.Y e N B d + d)
    (neg:mu (mu B.H inverseSize) (A.U e N) ≤
      md (A.Y e N B d+d-Choice.drop e B) (A.Y e N B d+d-Choice.drop e B)) :
    0 ≤ R (A.Y e N B d) + (R d-R (B.e e)*(R B.Q-R B.q))-R B.w ∧
    R B.H*R inverseSize*R (A.U e N) ≤
      (R (A.Y e N B d) + (R d-R (B.e e)*(R B.Q-R B.q))-R B.w)^2:=by
  have r:R (A.Y e N B d+d-Choice.drop e B) ≤
      R (A.Y e N B d) + (R d-R (B.e e)*(R B.Q-R B.q))-R B.w:=by
    rw [R_sub lo,R_add]
    linarith [Choice.downLine e B]
  exact ⟨(R_nonneg _).trans r,(hmul (R_mu _ _) le_rfl
    (R_nonneg _)).trans ((R_le.mpr neg).trans (lsquare r))⟩
end Probe
end Tang.Span
namespace Tang.Span
open Tang.Path Tang.Mellin Tang.FP Tang.Pass Tang.Node
open scoped ComplexConjugate
namespace Probe
variable (A:Probe) {e n N d:ℕ} {s t:ℝ} {B:Tile}
lemma priceBound (I:Band e n N) (hy:M < Pass.speed A.j A.u)
    {u y:ℕ} {a:ℝ} (p:0 ≤ a) (l:a ≤ R y)
    (h:A.cost e N u y ≤ A.total e N B d) (g:A.time n N * R (A.total e N B d) ≤ s) :
    Mean.dur n (A.sample n N)*a^2 + A.time n N * R (A.tax e N)*R u ≤ s:=by
  have k:=R_pos.mpr (distance hy)
  have v:=(hadd (hsquare l p) (R_mu (A.tax e N) u)).trans (R_le.mpr h)
  have w:Mean.dur n (A.sample n N) = A.time n N:=periodAt I.np I.u k A.fix
  rw [w,mul_assoc (A.time n N),← mul_add]
  exact (mul_le_mul_of_nonneg_left v (periodPositive I.np I.u k A.fix).le).trans g
lemma checked (I:Band e n N) (h:A.tests e N B d = true)
    (g:A.time n N * R (A.total e N B d) ≤ s) :
    Prefix n (B.box e) (A.prices e n N B d) (R d) (A.sample n N) s:=by
  rw [tests] at h
  obtain ⟨hu,hy,hb,hz,hh,lo,neg⟩:=of_decide_eq_true h
  have v:=A.downPrice lo neg
  have b:=R_le.mpr hb
  rw [R_M] at b
  have k:=R_pos.mpr (distance hy)
  have y:=periodPositive I.np I.u k A.fix
  refine ⟨clockPositive I.np I.u k A.fix,R_nonneg _,⟨R_nonneg _,b⟩,R_pos.mpr hz,R_nonneg _,
    I.proj _ hu hy hb A.fix,R_nonneg _,I.plain hu hy A.fix,R_nonneg _,B.widthPrice,
    R_nonneg _,v.1,v.2,mul_nonneg y.le (R_nonneg _),I.shapeBound hu hy A.fix,?_,?_,?_⟩
  · exact A.priceBound I hy (le_max_left _ _) (A.upLine hz hb le_rfl e n N d)
      (le_max_left _ _) g
  · exact A.priceBound I hy (le_max_left _ _) ((A.upLine hz hb hh e n N d).trans
      (R_le.mpr (le_max_left _ _))) (le_max_right _ _) g
  · exact A.priceBound I hy (R_nonneg _) le_rfl (le_max_right _ _) g
noncomputable def bill (e n N:ℕ) (B:Tile) (d:ℕ) :=
  mu (topAt n N A.j A.u A.fix) (A.total e N B d)
lemma billBound (p:0 < (n:ℝ)) (u:(n:ℝ) ≤ N) (h:A.tests e N B d = true) :
    A.time n N * R (A.total e N B d) ≤ R (A.bill e n N B d) :=
  hmul (topPrice p u (A.clock h).2 A.fix) le_rfl (R_nonneg _)
lemma chord (I:Band e n N) (h:A.tests e N B d = true)
    (l:R (A.bill e e N B d) ≤ speedRadius e t)
    (r:R (A.bill e N N B d) ≤ speedRadius N t) :
    Prefix n (B.box e) (A.prices e n N B d) (R d) (A.sample n N)
      (n * (1-Real.exp (-curve n t))) :=
  A.checked I h (ratioBound I.pos I.l I.u (R_pos.mpr (distance (A.clock h).2)) t
    (R_nonneg _) ((A.billBound I.pos (I.l.trans I.u) h).trans l)
    ((A.billBound I.top le_rfl h).trans r))
end Probe
end Tang.Span
namespace Tang.Span
open Tang.Path Tang.Mellin Tang.FP Tang.Pass Tang.Node
open scoped ComplexConjugate
variable {e n N j u:ℕ} {fix:Bool}
lemma unitSpeed (p:0 < (n:ℝ)) (hy:M < Pass.speed j u) (f:fix = false) :
    speedAt fix n N (R (gap j u)) = R (Pass.speed j u):=by
  rw [speedAt,reach,ite_eq_right (by simp [f]),mul_div_cancel_left₀ _ p.ne',gapR hy,add_sub_cancel]
lemma unitPeriod (p:0 < (n:ℝ)) (hy:M < Pass.speed j u) (f:fix = false) :
    period fix n N (R (gap j u)) = n*(R (gap j u)/R (Pass.speed j u)):=by
  rw [period,unitSpeed p hy f,reach,ite_eq_right (by simp [f]),mul_div_assoc]
lemma unitPrefix (A:Probe) (I:Band e n N) {B:Tile} {d x:ℕ}
    (h:A.tests e N B d = true) (w:A.fix = false) (z:x ≤ M)
    (y:A.bill e N N B d ≤ N*(M-x)) :
    Prefix n (B.box e) (A.prices e n N B d) (R d) (instant n A.j A.u) (n*(1-R x)):=by
  have t:=(A.clock h).2
  have g:=(A.billBound I.top le_rfl h).trans (R_le.mpr y)
  rw [Probe.time,unitPeriod I.top t w,R_mul N,R_sub z,R_M,mul_assoc] at g
  have v:instant n A.j A.u = A.sample n N:=by
    rw [instant,Probe.sample,clockAt,unitSpeed I.np t w]
  rw [v]
  apply A.checked I h
  rw [Probe.time,unitPeriod I.np t w,mul_assoc]
  exact mul_le_mul_of_nonneg_left (le_of_mul_le_mul_left g I.top) I.np.le
namespace Band
variable (I:Band e n N) {p:ℂ[X]} {F g:ℂ → ℂ}
include I
omit I in
lemma priorBound (S:Spin n p F g):1-‖p.eval 0‖ ≤ 2/Real.exp (2*Pulse.width n) :=
  sub_le_comm.mp ((Pulse.atanLower _).trans S.toInverse.terminal.le)
lemma priorLow (S:Spin n p F g):1-R (prior e) ≤ ‖p.eval 0‖:=by
  have v:Pulse.width e ≤ Pulse.width n:=by
    rw [Pulse.width,Pulse.width]
    gcongr
    exact I.lo
  exact sub_le_comm.mp ((priorBound S).trans
    ((div_le_div_of_nonneg_left zero_le_two (Real.exp_pos _)
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left v zero_le_two))).trans
        (priorPrice I.start)))
end Band
end Tang.Span
namespace Tang.Span
open Tang.Path Tang.Mellin Tang.FP Tang.Pass Tang.Node
open scoped ComplexConjugate
structure Climb where
  A:Probe
  x:ℕ
namespace Climb
variable (V:Climb) {e n N d:ℕ} {B:Tile} {p:ℂ[X]} {F g:ℂ → ℂ}
noncomputable def y:=Pass.speed V.A.j V.A.u
noncomputable def pre (e:ℕ) (B:Tile) :=
  mu (scaled 190000) (prior e) +
    mu (mu (scaled 20000) B.H) (timeHi V.A.j V.A.u+qu M (e*M))
noncomputable def fee (e:ℕ) (B:Tile):=if V.x = 0 then M else qu (V.pre e B) V.x
noncomputable def tests (e N:ℕ) (B:Tile) (d:ℕ):Bool :=
  if V.x = 0 then decide (V.y = M) else
  V.A.tests e N B d && decide (V.A.fix = false ∧ V.x ≤ M ∧ V.A.bill e N N B d ≤ N*(M-V.x))
lemma yMin:1 ≤ R V.y:=by
  refine R_M.ge.trans (R_le.mpr ?_)
  exact (Nat.le_add_right M V.A.u).trans
    (Nat.le_mul_of_pos_left _ (pow_pos (by decide:0 < 2) V.A.j))
lemma yPos:0 < R V.y:=zero_lt_one.trans_le V.yMin
lemma feePrice (I:Band e n N) (hu:V.A.u ≤ M) (px:0 < V.x) (B:Tile) :
    1.9*(1-(1-R (prior e))) + 0.20*R B.H/n*(instant n V.A.j V.A.u+1) ≤
      R (V.fee e B) * R V.x:=by
  have k:=I.np
  have h:=hadd (clock V.A.j hu).2
    (hquot R_M.ge ((R_mul_M e).le.trans I.l) (mul_pos I.low M_pos))
  have a:0 ≤ Real.log (R (Pass.speed V.A.j V.A.u))+1/n :=
    add_nonneg ((R_nonneg _).trans (clock V.A.j hu).1) (by positivity)
  rw [fee,ite_eq_right px.ne',sub_sub_cancel]
  refine le_trans ?_ ((div_le_iff₀ (R_pos.mpr px)).mp (R_qu (V.pre e B) px))
  refine hadd (hmul (by norm_num [hconstant]) le_rfl (R_nonneg _))
    (le_trans (le_of_eq ?_) (hmul (hmul (by norm_num [hconstant] :
      (0.2:ℝ) ≤ R (scaled 20000)) le_rfl (R_nonneg B.H)) h a))
  rw [instant]
  field_simp
  ring
theorem improve (I:Band e n N) (S:Spin n p F g) (b:Here n g (B.box e))
    (f:Floor n g (B.box e) (R d)) (h:V.tests e N B d = true) :
    1 - ‖p.eval 0‖ ≤ R (V.fee e B) / R V.y ^ n:=by
  rw [tests] at h
  split at h
  · next z =>
    rw [fee,ite_eq_left z,of_decide_eq_true h,R_M,one_pow,div_one]
    exact sub_le_self _ (norm_nonneg _)
  next z =>
    rw [Bool.and_eq_true] at h
    obtain ⟨a,x,w⟩:=of_decide_eq_true h.2
    have t:=unitPrefix _ I h.1 a x w
    have px:=Nat.pos_of_ne_zero z
    have y:=V.yPos
    refine sub_le_comm.mp (Pass.radius S (I.ready B) b f t (R_pos.mpr px) (I.priorLow S) ?_)
    refine (V.feePrice I (V.A.clock h.1).1 px B).trans_eq ?_
    rw [sub_sub_cancel,expInstant]
    change _ = R (V.fee e B)/R V.y^n * R V.x * R V.y^n
    field_simp
end Climb
end Tang.Span
namespace Tang.Span
open Tang.Path Tang.Mellin Tang.FP Tang.Pass Tang.Node
open scoped ComplexConjugate
structure Shield (e n N:ℕ) (V:Climb) (B:Tile) (P:ℕ) (r:ℝ):Prop where
  band:Band e n N
  price:1-r ≤ R (V.fee e B) / R V.y ^ n
  prior:1-r ≤ 2/Real.exp (2*Pulse.width n)
  hp:1 < P
  guard:protect P ≤ r
  upper:r ≤ 1
namespace Shield
variable {e n N P:ℕ} {V:Climb} {B:Tile} {r:ℝ}
lemma pos (D:Shield e n N V B P r):0 < r:=(protectPos D.hp).trans_le D.guard
end Shield
namespace Climb
noncomputable def precision (V:Climb) (e:ℕ) (B:Tile):=M*V.y^e/(M^e*V.fee e B)
noncomputable def P (V:Climb) (e:ℕ) (B:Tile):=max (oldRadius e) (V.precision e B)
variable (V:Climb) {e n N d:ℕ} {B:Tile} {p:ℂ[X]} {F g:ℂ → ℂ}
lemma old (I:Band e n N) (S:Spin n p F g) (hp:1 < oldRadius e) :
    protect (oldRadius e) ≤ ‖p.eval 0‖:=by
  refine le_trans ?_ (I.priorLow S)
  have r:1 < (oldRadius e:ℝ):=by exact_mod_cast hp
  rw [protect,sub_le_sub_iff_left,R,div_le_div_iff₀ MR_pos (by linarith),one_mul,mul_comm]
  exact_mod_cast Nat.div_mul_le_self M (prior e)
theorem shield (I:Band e n N) (S:Spin n p F g) (b:Here n g (B.box e))
    (f:Floor n g (B.box e) (R d)) (h:V.tests e N B d = true)
    (hp:1 < V.P e B):Shield e n N V B (V.P e B) ‖p.eval 0‖:=by
  have k:=V.improve I S b f h
  refine ⟨I,k,Band.priorBound S,hp,?_,S.toInverse.pUpper⟩
  unfold P at hp ⊢
  rcases le_total (V.precision e B) (oldRadius e) with v|v
  · rw [max_eq_left v] at hp ⊢
    exact old I S hp
  rw [max_eq_right v] at hp ⊢
  have w:=precisionScale (x:=M) (n:=e) (y:=V.y) (w:=V.fee e B)
    (zero_lt_one.trans hp) (Nat.div_mul_le_self _ _)
  rw [R_M,mul_one] at w
  refine sub_le_comm.mp (k.trans ?_)
  refine (div_le_iff₀ (pow_pos V.yPos _)).mpr (w.trans ?_)
  rw [protect,sub_sub_cancel]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ V.yMin I.lo) (by positivity)
end Climb
end Tang.Span
namespace Tang.Span
open Tang.Path Tang.Mellin Tang.FP Tang.Pass Tang.Node
open scoped ComplexConjugate
open Tang.Mirror
lemma scaledPowers {n N:ℕ} (lo:8 ≤ n) (h:n ≤ N) :
    (2:ℝ)^(n-2)*N ≤ (2:ℝ)^(N-2)*n:=by
  induction N,h using Nat.le_induction with
  | base => exact le_rfl
  | succ m l ih =>
    have k:(1:ℝ) ≤ m:=by exact_mod_cast (show 1 ≤ m by omega)
    rw [show m+1-2=m-2+1 by omega,pow_succ,Nat.cast_add,Nat.cast_one]
    linarith [mul_le_mul_of_nonneg_left k (by positivity:0 ≤ (2:ℝ)^(n-2))]
namespace Shield
variable {e n N P:ℕ} {V:Climb} {B:Tile} {r:ℝ} (D:Shield e n N V B P r)
include D
lemma powerBound:(2:ℝ)^(n-2)/(0.90*n*r) ≤ (2:ℝ)^(N-2)/(0.90*N*protect P):=by
  have p:=D.pos
  have a:=D.band.np
  have b:=D.band.top
  have g:=protectPos D.hp
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have h:=mul_le_mul (scaledPowers D.band.high D.band.hi) D.guard g.le (by positivity)
  linarith
lemma ratioHigh (G:ℕ):Mirror.ratioBound n r (R G) ≤ Mirror.ratioBound N (protect P) (R G):=by
  have a:(8:ℝ) ≤ n:=by exact_mod_cast D.band.high
  have b:=D.band.u
  refine min_le_min (add_le_add (by linarith) D.powerBound) ?_
  have l:0 ≤ (n:ℝ)-1:=by linarith
  have h:0 ≤ (N:ℝ)-1:=by linarith
  have t:=R_nonneg G
  refine div_le_div₀ (by positivity) ?_ (protectPos D.hp) D.guard
  exact mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left b (by norm_num))
    (sub_le_sub_right b 1) l (by positivity)) t
lemma ratioPos (G:ℕ):0 ≤ Mirror.ratioBound n r (R G):=by
  have a:(8:ℝ) ≤ n:=by exact_mod_cast D.band.high
  have h:=D.pos
  unfold Mirror.ratioBound
  refine le_min (add_nonneg (by linarith) (by positivity)) ?_
  have b:(0:ℝ) ≤ n-1:=by linarith
  have:=R_nonneg G
  positivity
lemma sineBound (G:ℕ):errorSine n r (R G) ≤ errorSine N (protect P) (R G) :=
  mul_le_mul (sub_le_sub_left D.guard 1) (D.ratioHigh G) (D.ratioPos G)
    (sub_nonneg.mpr (protectHigh _))
lemma sineNonneg (G:ℕ):0 ≤ errorSine n r (R G) :=
  mul_nonneg (sub_nonneg.mpr D.upper) (D.ratioPos G)
end Shield
end Tang.Span
namespace Tang.Span
open Tang.Path Tang.Mellin Tang.FP Tang.Pass Tang.Node
open scoped ComplexConjugate
open Tang.Mirror
structure Safety (n N P G:ℕ) (r:ℝ):Prop where
  miss:errorSine n r (R G) < 1
  angle:correctionAngle (errorSine n r (R G)) ≤ R (Node.turn N P G)
  lower:R (discLow P (Node.turn N P G)) ≤ discount r (R (Node.turn N P G))
  rad:0 < radiusLow P
  small:Node.turn N P G ≤ M
noncomputable def phase (e N P G:ℕ) (B:Tile) :=
  let s:=imagTop e G B
  2*su2 (qu s (M-s)) + Node.turn N P G
variable {e n N P G:ℕ} {V:Climb} {B:Tile} {r:ℝ} {p:ℂ[X]} {F g:ℂ → ℂ}
lemma Shield.safety (D:Shield e n N V B P r) (c:correctionCheck N P G = true) :
    Safety n N P G r:=by
  have t:=correction D.band.highEnd D.hp c
  have h:=D.sineBound G
  have u:=D.sineNonneg G
  have y:Node.turn N P G ≤ M:=by
    rw [correctionCheck] at c
    exact (of_decide_eq_true c).2.2.2.2
  refine ⟨h.trans_lt t.miss,le_trans ?_ t.angle,t.lower.trans ?_,t.radPos,y⟩
  · have v:=t.miss
    have k:=u.trans h
    exact div_le_div₀ k h (Real.sqrt_pos.mpr (by nlinarith))
      (Real.sqrt_le_sqrt (sub_le_sub_left (pow_le_pow_left₀ u h 2) _))
  have k:=protectPos D.hp
  have z:=D.pos
  exact div_le_div_of_nonneg_left (by nlinarith [R_nonneg (Node.turn N P G),le_unit y])
    (by positivity) (add_le_add_right (one_div_le_one_div_of_le k D.guard) _)
lemma Shield.phasePrice (T:Tang.Mirror.Data n p F g) (h:Here n g (B.box e))
    (D:Shield e n N V B P ‖p.eval 0‖) (c:Safety n N P G ‖p.eval 0‖)
    (i:‖initial g‖ ≤ R G) (u:imagTop e G B < M):|T.β.arg| ≤ R (phase e N P G B):=by
  have k:R G*(g 0).im^2 ≤ R (imagTop e G B) :=
    hmul le_rfl (D.band.imaginary T.S h) (sq_nonneg _)
  exact (T.tilt_price D.pos le_rfl i c.miss c.angle k (lt_unit u)).trans
    (hadd (htwice (hsqrt (ratioUnit u))) le_rfl)
end Tang.Span
end
section
namespace Tang.Chord
open Tang.Path Tang.Mellin Tang.FP Tang.Pass Tang.Node Tang.Span
open scoped ComplexConjugate
noncomputable def W:ℕ:=10^8
lemma wPos:0 < W:=by decide
lemma wReal:0 < (W:ℝ):=by exact_mod_cast wPos
lemma stretchEq {d:ℝ} (p:0 < d) (t:ℝ) :
    d*stretch d t^2 = t*stretch d t+d:=by
  have h:=momentScale p t
  rw [Real.sinh_eq,Real.exp_neg,show Real.exp (arc d t) = stretch d t from rfl] at h
  have r:=stretchPos d t
  field_simp at h
  linarith
lemma rootTest {d x:ℝ} (p:0 < d) (k:0 ≤ x) (t:ℝ) :
    (d*x^2 ≤ t*x+d ↔ x ≤ stretch d t) ∧
    (t*x+d ≤ d*x^2 ↔ stretch d t ≤ x):=by
  have q:=stretchEq p t
  have r:=stretchPos d t
  have a:(d*x^2-t*x-d)*stretch d t = (x-stretch d t)*(d*(x*stretch d t+1)):=by
    linear_combination x*q
  have h:0 < d*(x*stretch d t+1):=by positivity
  constructor
  · constructor
    · intro b
      apply le_of_sub_nonpos
      apply nonpos_of_mul_nonpos_left _ h
      rw [← a]
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith) r.le
    intro b
    have z:=mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr b) h.le
    rw [← a] at z
    linarith [nonpos_of_mul_nonpos_left z r]
  constructor
  · intro b
    apply sub_nonneg.mp
    apply nonneg_of_mul_nonneg_left _ h
    rw [← a]
    exact mul_nonneg (by linarith) r.le
  intro b
  have z:=mul_nonneg (sub_nonneg.mpr b) h.le
  rw [← a] at z
  linarith [nonneg_of_mul_nonneg_left z r]
noncomputable def testStretch (d c v:ℕ):Bool :=
  decide (W ≤ v ∧ d*v^2 ≤ c*v+d*W^2 ∧ c*(v+1)+d*W^2 ≤ d*(v+1)^2)
lemma testPrice {d c v:ℕ} (p:0 < (d:ℝ)) (h:testStretch d c v = true) :
    W ≤ v ∧ (v:ℝ)/W ≤ stretch d (c/W) ∧ stretch d (c/W) ≤ ((v:ℝ)+1)/W:=by
  rw [testStretch] at h
  obtain ⟨l,a,b⟩:=of_decide_eq_true h
  have:=wReal
  refine ⟨l,(rootTest p (by positivity) _).1.mp ?_,(rootTest p (by positivity) _).2.mp ?_⟩
  · have k:(d:ℝ)*v^2 ≤ c*v+d*(W:ℝ)^2:=by exact_mod_cast a
    field_simp
    linarith
  have k:(c:ℝ)*(v+1)+d*(W:ℝ)^2 ≤ d*((v:ℝ)+1)^2:=by exact_mod_cast b
  field_simp
  linarith
end Tang.Chord
namespace Tang.Chord
open Tang.Path Tang.Mellin Tang.FP Tang.Pass Tang.Node Tang.Span
open scoped ComplexConjugate
structure Coord where
  c:ℕ
  a:ℕ
  b:ℕ
namespace Coord
noncomputable def ok (z:Coord) (e N:ℕ):Bool :=
  decide (0 < z.c) && testStretch N z.c z.a && testStretch e z.c z.b
noncomputable def t (z:Coord):=(z.c:ℝ)/W
noncomputable def X (z:Coord) (n:ℕ):=curve n z.t
noncomputable def tick (z:Coord):=z.c * 10^22
noncomputable def sLo (z:Coord):=qd z.c (z.b+1)
noncomputable def sMid (z:Coord):=qd z.c (z.a+1)
noncomputable def sHi (z:Coord):=qu z.c z.a
noncomputable def cosLo (z:Coord):=qd (z.a^2+W^2) (2*W*z.a)
noncomputable def cosHi (z:Coord):=qu ((z.b+1)^2+W^2) (2*W*(z.b+1))
lemma tickVal (z:Coord):R z.tick = z.t:=by
  rw [tick,R_mul,t,W]
  norm_num [R,M]
  ring
lemma tickOrd {x y:Coord} (h:x.c < y.c):x.t < y.t :=
  div_lt_div_of_pos_right (by exact_mod_cast h) wReal
end Coord
structure Frame (e n N:ℕ) (z:Coord):Prop where
  I:Band e n N
  c:0 < z.c
  a:W ≤ z.a
  b:W ≤ z.b
  lo:(z.a:ℝ)/W ≤ stretch N z.t
  hi:stretch N z.t ≤ ((z.a:ℝ)+1)/W
  low:(z.b:ℝ)/W ≤ stretch e z.t
  high:stretch e z.t ≤ ((z.b:ℝ)+1)/W
namespace Frame
variable {e n N:ℕ} {z:Coord}
lemma build (I:Band e n N) (h:z.ok e N = true):Frame e n N z:=by
  simp only [Coord.ok,Bool.and_eq_true] at h
  obtain ⟨a,l,u⟩:=testPrice I.top h.1.2
  obtain ⟨b,p,v⟩:=testPrice I.pos h.2
  exact ⟨I,of_decide_eq_true h.1.1,a,b,l,u,p,v⟩
variable (h:Frame e n N z)
include h
lemma ap:0 < z.a:=wPos.trans_le h.a
lemma bp:0 < z.b:=wPos.trans_le h.b
lemma tp:0 < z.t:=div_pos (by exact_mod_cast h.c) wReal
lemma xp:0 < z.X n:=curvePositive h.I.np h.tp
lemma fa:(z.a:ℝ)/W ≤ stretch n z.t :=
  h.lo.trans (stretchAnti h.I.np h.I.u h.tp.le)
lemma fb:stretch n z.t ≤ ((z.b:ℝ)+1)/W :=
  (stretchAnti h.I.pos h.I.l h.tp.le).trans h.high
lemma sampleLow:R z.sLo ≤ speedRadius e z.t:=by
  rw [curveRadius h.I.pos]
  refine (qd_nat _ (Nat.succ_pos _)).trans (le_trans (le_of_eq ?_)
    (div_le_div_of_nonneg_left h.tp.le (stretchPos _ _) h.high))
  rw [Coord.t,Nat.cast_succ,div_div_div_cancel_right₀ wReal.ne']
lemma sampleMid:R z.sMid ≤ speedRadius N z.t:=by
  rw [curveRadius h.I.top]
  refine (qd_nat _ (Nat.succ_pos _)).trans (le_trans (le_of_eq ?_)
    (div_le_div_of_nonneg_left h.tp.le (stretchPos _ _) h.hi))
  rw [Coord.t,Nat.cast_succ,div_div_div_cancel_right₀ wReal.ne']
end Frame
end Tang.Chord
namespace Tang.Chord
open Tang.Path Tang.Mellin Tang.FP Tang.Pass Tang.Node Tang.Span
open scoped ComplexConjugate
variable {e n N:ℕ} {z:Coord}
lemma expArc (n t:ℝ):Real.exp (-curve n t) = 1/stretch n t^2:=by
  rw [curve,Real.exp_neg,show 2*arc n t=arc n t+arc n t by ring,
    Real.exp_add,stretch,one_div,sq]
namespace Frame
variable (h:Frame e n N z)
include h
lemma sLow:R z.sLo ≤ n*(1-Real.exp (-z.X n)):=by
  change _ ≤ speedRadius n z.t
  rw [curveRadius h.I.np]
  refine (qd_nat _ (Nat.succ_pos _)).trans (le_trans (le_of_eq ?_)
    (div_le_div_of_nonneg_left h.tp.le (stretchPos _ _) h.fb))
  rw [Coord.t,Nat.cast_succ,div_div_div_cancel_right₀ wReal.ne']
lemma sHigh:n*(1-Real.exp (-z.X n)) ≤ R z.sHi:=by
  have p:(0:ℝ) < z.a:=by exact_mod_cast h.ap
  change speedRadius n z.t ≤ _
  rw [curveRadius h.I.np]
  have k:=div_le_div_of_nonneg_left h.tp.le (div_pos p wReal) h.fa
  rw [Coord.t,div_div_div_cancel_right₀ wReal.ne'] at k
  exact k.trans (qu_nat _ h.ap)
lemma sTime:n*(1-Real.exp (-z.X n)) = z.t/stretch n z.t :=
  curveRadius h.I.np _
end Frame
end Tang.Chord
namespace Tang.Chord
open Tang.Path Tang.Mellin Tang.FP Tang.Pass Tang.Node Tang.Span
open scoped ComplexConjugate
variable {e n N v:ℕ} {z:Coord}
lemma heightFormula (p:0 < v) :
    Real.cosh (Real.log ((v:ℝ)/W)) = ((v:ℝ)^2+W^2)/(2*W*v):=by
  have k:0 < (v:ℝ):=by exact_mod_cast p
  have u:=wReal
  rw [Real.cosh_log (div_pos k u)]
  field_simp
lemma heightLow (l:W ≤ v):1 ≤ (v:ℝ)/W:=by
  rw [one_le_div wReal]
  exact_mod_cast l
lemma heightMono {x y:ℝ} (p:0 ≤ x) (h:x ≤ y):Real.cosh x ≤ Real.cosh y :=
  Real.cosh_le_cosh.mpr (by rw [abs_of_nonneg p,abs_of_nonneg (p.trans h)]; exact h)
lemma twistPrice {x:ℝ} (p:0 < (v:ℝ)) (h:Real.exp x ≤ (v:ℝ)/W) :
    Real.tanh x ≤ ((v:ℝ)^2-W^2)/((v:ℝ)^2+W^2):=by
  have q:=Real.exp_pos x
  have k:=wReal
  rw [Real.tanh_eq,Real.exp_neg]
  field_simp
  have a:=(le_div_iff₀ k).mp h
  nlinarith [pow_le_pow_left₀ (by positivity) a 2]
noncomputable def Coord.bump (z:Coord) :=
  let u:=(z.a+1)^2
  supExp (u-W^2) (u+W^2)
namespace Frame
variable (h:Frame e n N z)
include h
lemma cosMin:M ≤ z.cosLo:=by
  rw [Coord.cosLo,qd]
  have g:=mul_pos (mul_pos (by decide:0 < 2) wPos) h.ap
  rw [Nat.le_div_iff_mul_le g]
  have s:2*W*z.a ≤ z.a^2+W^2:=by nlinarith [sq_nonneg ((z.a:ℤ)-W)]
  rw [mul_comm M]
  exact Nat.mul_le_mul_right _ s
lemma cosLow:R z.cosLo ≤ Real.cosh (arc n z.t):=by
  have q:=qd_nat (z.a^2+W^2) (mul_pos (mul_pos (by decide:0 < 2) wPos) h.ap)
  push_cast at q
  rw [← heightFormula h.ap] at q
  exact q.trans (heightMono (Real.log_nonneg (heightLow h.a))
    ((Real.log_le_iff_le_exp (zero_lt_one.trans_le (heightLow h.a))).mpr h.fa))
lemma cosHigh:Real.cosh (arc n z.t) ≤ R z.cosHi:=by
  have p:0 < z.b+1:=by omega
  have q:=qu_nat ((z.b+1)^2+W^2) (mul_pos (mul_pos (by decide:0 < 2) wPos) p)
  simp only [Nat.cast_add ((z.b+1)^2) (W^2),Nat.cast_pow,Nat.cast_mul,Nat.cast_ofNat] at q
  rw [← heightFormula p] at q
  refine le_trans (heightMono (arcNonneg h.I.np h.tp.le) ?_) q
  rw [Real.le_log_iff_exp_le (div_pos (by positivity) wReal),Nat.cast_add,Nat.cast_one]
  exact h.fb
lemma bumpHigh:Real.exp (Real.tanh (arc N z.t)) ≤ R z.bump:=by
  have p:0 < (z.a:ℝ)+1:=by positivity
  have g:=twistPrice (v:=z.a+1) (by positivity) (x:=arc N z.t)
    (by rw [Nat.cast_add,Nat.cast_one];exact h.hi)
  have r:W ≤ z.a+1:=h.a.trans (Nat.le_succ _)
  have q:=R_supExp (Nat.add_pos_right ((z.a+1)^2) (pow_pos wPos 2))
    (Nat.sub_le _ (W^2) |>.trans (Nat.le_add_right _ _))
  rw [Nat.cast_sub (Nat.pow_le_pow_left r 2),Nat.cast_add ((z.a+1)^2),Nat.cast_pow,Nat.cast_pow] at q
  exact (Real.exp_le_exp.mpr g).trans q
end Frame
end Tang.Chord
namespace Tang.Chord
open Tang.Path Tang.Mellin Tang.FP Tang.Pass Tang.Node Tang.Span
open scoped ComplexConjugate
namespace Coord
noncomputable def high (z:Coord):=(z.b+1)*10^22
noncomputable def dist (z:Coord):=z.c^2*10^14
noncomputable def tax (z:Coord) (k q:ℕ) :=
  let x:=mu k z.high
  mu x (2*z.tick+mu x q)
noncomputable def rate (z:Coord) (k q:ℕ):=qu (2*su2 (z.tax k q)) z.dist
noncomputable def gain (z:Coord) (k q:ℕ):=qu (z.tax k q) z.dist
noncomputable def rise (z:Coord) (k q:ℕ):=M + mu (z.gain k q) q
lemma highVal (z:Coord):R z.high = ((z.b:ℝ)+1)/W:=by
  rw [high,R_mul,W,Nat.cast_add,Nat.cast_one]
  norm_num [R,M]
  ring
lemma distVal (z:Coord):R z.dist = z.t^2:=by
  rw [dist,R_mul,t,W,Nat.cast_pow]
  norm_num [R,M]
  ring
end Coord
namespace Frame
variable {e n N:ℕ} {z:Coord} (h:Frame e n N z)
include h
lemma stretchHigh:stretch n z.t ≤ R z.high:=h.fb.trans_eq z.highVal.symm
lemma distPos:0 < z.dist:=R_pos.mp (z.distVal.symm ▸ sq_pos_of_pos h.tp)
lemma taxEq (k q:ℝ):(n:ℝ)^2 * Zoom.tax n k q (z.X n) =
    k * stretch n z.t * (2*z.t + k * stretch n z.t * q):=by
  have p:=h.I.np
  have u:=stretchPos n z.t
  rw [Zoom.tax,h.sTime,Coord.X,expArc]
  field_simp
lemma taxBound (k q:ℕ):(n:ℝ)^2 * Zoom.tax n (R k) (R q) (z.X n) ≤ R (z.tax k q):=by
  have x:=hmul (le_refl (R k)) h.stretchHigh (stretchPos _ _).le
  rw [h.taxEq]
  refine hmul x (hadd (htwice z.tickVal.ge) (hmul x le_rfl (R_nonneg q))) ?_
  exact add_nonneg (mul_nonneg zero_le_two h.tp.le)
    (mul_nonneg (mul_nonneg (R_nonneg _) (stretchPos _ _).le) (R_nonneg _))
lemma rateBound (k q:ℕ):Zoom.turnRate n (R k) (R q) (z.X n) ≤ R (z.rate k q):=by
  have p:=h.I.np
  have t:=h.tp
  refine le_trans (le_of_eq ?_) (hquot (htwice (hsqrt (h.taxBound k q))) z.distVal.le h.distPos)
  rw [Zoom.turnRate,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq p.le,
    show Real.cosh (z.X n)-1=z.t^2/(2*(n:ℝ)^2) from curveGap p _]
  field_simp
lemma gainBound (k q:ℕ):Zoom.gain n (R k) (R q) (z.X n) ≤ R (z.gain k q):=by
  have p:=h.I.np
  have t:=h.tp
  refine le_trans (le_of_eq ?_) (hquot (h.taxBound k q) z.distVal.le h.distPos)
  rw [Zoom.gain,show Real.cosh (z.X n)-1=z.t^2/(2*(n:ℝ)^2) from curveGap p _]
  field_simp
lemma riseBound (k q:ℕ):1+Zoom.gain n (R k) (R q) (z.X n)*R q ≤ R (z.rise k q) :=
  hadd R_M.ge (hmul (h.gainBound k q) le_rfl (R_nonneg _))
end Frame
end Tang.Chord
namespace Tang.Chord
open Tang.Path Tang.Mellin Tang.FP Tang.Pass Tang.Node Tang.Span
open scoped ComplexConjugate
open Finset
variable {m r:ℕ}
lemma castInjective (h:m ≤ r):Function.Injective (Fin.castLE h) :=
  fun _ _ e => Fin.ext (congrArg (fun x:Fin r => x.val) e)
lemma sumShort (h:m ≤ r) (f:Fin r → ℝ) (p:∀ i,0 ≤ f i) :
    ∑ i:Fin m,f (i.castLE h) ≤ ∑ i,f i:=by
  have u:(Finset.univ.image (Fin.castLE h)) ⊆ Finset.univ:=Finset.subset_univ _
  have k:=sum_le_sum_of_subset_of_nonneg (f:=f) u (fun i _ _ => p i)
  rwa [sum_image (castInjective h).injOn] at k
lemma prodShort (h:m ≤ r) (f:Fin r → ℝ) (p:∀ i,0 ≤ f i)
    (u:∀ i,m ≤ i.val → 1 ≤ f i) :
    ∏ i:Fin m,f (i.castLE h) ≤ ∏ i,f i:=by
  have b:(Finset.univ.image (Fin.castLE h)) ⊆ Finset.univ:=Finset.subset_univ _
  have k:∀ i:Fin r,i ∈ Finset.univ → i ∉ Finset.univ.image (Fin.castLE h) → 1 ≤ f i:=by
    intro i _ y
    refine u i (le_of_not_gt fun v => y ?_)
    exact Finset.mem_image.mpr ⟨⟨i.val,v⟩,Finset.mem_univ _,Fin.ext rfl⟩
  have w:=prod_le_prod_of_subset_of_one_le₀ b (fun i _ => p i) k
  rwa [prod_image (castInjective h).injOn] at w
variable {α:Type}
lemma shortUpper (l:List α) (h:m ≤ l.length) (f:α → ℕ) {g:Fin m → ℝ}
    (a:∀ i,g i ≤ R (f (l.get (i.castLE h)))) :
    ∑ i,g i ≤ R (chargeSum f l):=by
  rw [sumPrice]
  exact (Finset.sum_le_sum (fun i _ => a i)).trans
    (sumShort h (fun i => R (f (l.get i))) (fun _ => R_nonneg _))
lemma shortProduct (l:List α) (h:m ≤ l.length) (f:α → ℕ) {g:Fin m → ℝ}
    (p:∀ i,0 ≤ g i) (a:∀ i,g i ≤ R (f (l.get (i.castLE h))))
    (u:∀ x,M ≤ f x):∏ i,g i ≤ R (roundProd f l):=by
  have q:=prodShort h (fun i => R (f (l.get i))) (fun _ => R_nonneg _)
    (fun _ _ => R_M.ge.trans (R_le.mpr (u _)))
  exact (Finset.prod_le_prod₀ (fun i _ => p i) (fun i _ => a i)).trans (q.trans (prodPrice _ _))
end Tang.Chord
namespace Tang.Chord
open Tang.Path Tang.Mellin Tang.FP Tang.Pass Tang.Node Tang.Span
open scoped ComplexConjugate
structure Sample where
  z:Coord
  fix:Bool
  y:ℕ
noncomputable def Sample.ord (s:Sample):=s.z.c
noncomputable def Sample.time (s:Sample) (n N:ℕ) :=
  clockAt s.fix n N (R (s.y-M))
noncomputable def rates (k q:ℕ) (l:List Sample) :=
  chargeSum (fun s => s.z.rate k q) l
noncomputable def growths (k q:ℕ) (l:List Sample) :=
  roundProd (fun s => s.z.rise k q) l
structure Layer (e n N:ℕ) (l:List Sample):Prop where
  band:Band e n N
  count:n/2 ≤ l.length
  order:StrictMono fun i => (l.get i).z.c
  frames:∀ i,Frame e n N (l.get i).z
noncomputable def layout (e N:ℕ) (l:List Sample):Bool :=
  decide (N/2 ≤ l.length) && Node.increasing Sample.ord 0 l &&
  allChecks (fun s => s.z.ok e N) l
namespace Layer
variable {e n N:ℕ} {l:List Sample}
lemma build (I:Band e n N) (h:layout e N l = true):Layer e n N l:=by
  simp only [layout,Bool.and_eq_true] at h
  exact ⟨I,(Nat.div_le_div_right I.hi).trans (of_decide_eq_true h.1.1),
    (increased h.1.2).2,fun i => Frame.build I (checkPrice h.2 i)⟩
variable (D:Layer e n N l)
noncomputable def idx (i:Fin (n/2)):=i.castLE D.count
noncomputable def get (i:Fin (n/2)):=l.get (D.idx i)
noncomputable def X (i:Fin (n/2)):=(D.get i).z.X n
noncomputable def times (i:Fin (n/2)):=(D.get i).time n N
lemma frame (i:Fin (n/2)):Frame e n N (D.get i).z:=D.frames (D.idx i)
lemma pos (i:Fin (n/2)):0 < D.X i:=(D.frame i).xp
lemma sorted:StrictMono (fun i => (D.get i).z.c):=by
  intro i j v
  exact D.order (show D.idx i < D.idx j from v)
lemma strict:StrictMono D.X :=
  fun _ _ h => curveStrict D.band.np (Coord.tickOrd (D.sorted h))
lemma unique:Function.Injective D.X:=D.strict.injective
lemma shift (k q:ℕ):∑ i,Zoom.turnRate n (R k) (R q) (D.X i) ≤ R (rates k q l) :=
  shortUpper l D.count _ (fun i => (D.frame i).rateBound k q)
lemma boost (k q:ℕ):Zoom.boost n (R k) (R q) (R q) D.X ≤ R (growths k q l):=by
  refine shortProduct l D.count (fun s => s.z.rise k q) ?_
    (fun i => (D.frame i).riseBound k q) (fun _ => Nat.le_add_right _ _)
  intro i
  refine add_nonneg zero_le_one (mul_nonneg ?_ (R_nonneg _))
  exact div_nonneg (Zoom.tax_nn _ (D.pos i) (R_nonneg _) (R_nonneg _))
    (mul_nonneg zero_le_two (sub_nonneg.mpr (Real.one_le_cosh _)))
end Layer
end Tang.Chord
namespace Tang.Chord
open Tang.Path Tang.Mellin Tang.FP Tang.Pass Tang.Node Tang.Span
open scoped ComplexConjugate
structure Batch where
  A:Probe
  nodes:List Coord
noncomputable def Batch.expand (u:Batch) :=
  u.nodes.map (fun x => Sample.mk x u.A.fix (Pass.speed u.A.j u.A.u))
noncomputable def unpack (v:List Batch):=v.flatMap Batch.expand
noncomputable def Batch.tests (u:Batch) (e N:ℕ) (B:Tile) (d:ℕ):Bool :=
  let A:=u.A
  decide (Pass.speed A.j A.u = M) || (A.tests e N B d &&
    allChecks (fun x => decide (A.bill e e N B d ≤ x.sLo ∧ A.bill e N N B d ≤ x.sMid)) u.nodes)
variable {e n N d:ℕ} {B:Tile} {u:Batch} {v:List Batch}
  {p:ℂ[X]} {F g:ℂ → ℂ}
lemma Batch.position (S:Spin n p F g) (b:Here n g (B.box e))
    (f:Floor n g (B.box e) (R d)) (h:u.tests e N B d = true)
    {x:Coord} (l:x ∈ u.nodes) (k:Frame e n N x) :
    Real.exp (-x.X n) ≤ ‖Path.z p F (u.A.sample n N)‖:=by
  rw [Batch.tests,Bool.or_eq_true,Bool.and_eq_true] at h
  rcases h with z|⟨y,w⟩
  · have v:=of_decide_eq_true z
    simp only [Probe.sample,gap,v,Nat.sub_self,R_zero,clockAt,speedAt,reach,mul_zero,
      zero_div,add_zero,Real.log_one,S.pathZero,norm_one]
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr k.xp.le)
  have m:=onList w l
  obtain ⟨r,s⟩:=of_decide_eq_true m
  exact crossing S (k.I.ready B) b f (u.A.chord k.I y
    ((R_le.mpr r).trans k.sampleLow) ((R_le.mpr s).trans k.sampleMid))
lemma checkedSamples (S:Spin n p F g) (b:Here n g (B.box e))
    (f:Floor n g (B.box e) (R d))
    (a:allChecks (fun u => u.tests e N B d) v = true)
    (D:Layer e n N (unpack v)) (i:Fin (n/2)) :
    Real.exp (-D.X i) ≤ ‖Path.z p F (D.times i)‖:=by
  have m:D.get i ∈ unpack v:=List.get_mem _ _
  obtain ⟨u,h,k⟩:=List.mem_flatMap.mp m
  obtain ⟨x,bx,r⟩:=List.mem_map.mp k
  have j:=D.frame i
  rw [← r] at j
  rw [Layer.X,Layer.times,← r]
  have m':=onList a h
  exact Batch.position (u:=u) S b f m' bx j
lemma sampleNonneg {l:List Sample} (D:Layer e n N l) (i:Fin (n/2)):0 ≤ D.times i:=by
  let s:=D.get i
  have v:0 ≤ R (s.y-M):=R_nonneg _
  rcases v.eq_or_lt with v|v
  · change 0 ≤ clockAt s.fix n N (R (s.y-M))
    simp [← v,clockAt,speedAt,reach]
  exact (clockPositive D.band.np D.band.u v s.fix).le
end Tang.Chord
namespace Tang.Chord
open Tang.Path Tang.Mellin Tang.FP Tang.Pass Tang.Node Tang.Span
open scoped ComplexConjugate
noncomputable def gapPrice (x y:ℕ):=if x = y then x^2 else distanceSquare (x^2) (y^2)
noncomputable def numerator (l:List Sample):=productCost (fun s => s.z.c^2) l
noncomputable def denominator (l:List Sample) (z:Coord) :=
  productCost (fun s => gapPrice s.z.c z.c) l
noncomputable def piece (x y:ℕ):=((x^2:ℕ):ℝ)/(gapPrice x y:ℝ)
lemma gapPositive {x:ℕ} (p:0 < x) (y:ℕ):0 < gapPrice x y:=by
  rw [gapPrice]
  split
  · exact pow_pos p _
  next h =>
    rw [distanceSquare]
    rcases lt_or_gt_of_ne h with v|v
    · exact Nat.add_pos_right _
        (Nat.sub_pos_of_lt (Nat.pow_lt_pow_left v (by decide:2 ≠ 0)))
    exact Nat.add_pos_left
      (Nat.sub_pos_of_lt (Nat.pow_lt_pow_left v (by decide:2 ≠ 0))) _
lemma pieceOne {x:ℕ} (p:0 < x):piece x x = 1:=by
  rw [piece,gapPrice,ite_eq_left rfl,div_self (by positivity)]
lemma pieceLarge {x y:ℕ} (h:y < x):1 ≤ piece x y:=by
  rw [piece,one_le_div (by exact_mod_cast gapPositive (Nat.zero_le y |>.trans_lt h) y)]
  rw [gapPrice,ite_eq_right h.ne',distanceSquare,
    Nat.sub_eq_zero_of_le (Nat.pow_le_pow_left h.le _),add_zero]
  exact_mod_cast Nat.sub_le (x^2) (y^2)
lemma pieceEq {n:ℕ} {x y:Coord} (p:0 < (n:ℝ)) (h:x.c ≠ y.c) :
    (Real.cosh (x.X n)-1)/|Real.cosh (x.X n)-Real.cosh (y.X n)| = piece x.c y.c:=by
  have w:=wReal
  rw [Coord.X,Coord.X,
    show Real.cosh (curve n x.t)-Real.cosh (curve n y.t) =
      (Real.cosh (curve n x.t)-1)-(Real.cosh (curve n y.t)-1) by ring,
    curveGap p,curveGap p,← sub_div,abs_div,abs_of_pos (by positivity:0 < 2*(n:ℝ)^2),
    div_div_div_cancel_right₀ (by positivity:2*(n:ℝ)^2 ≠ 0)]
  rw [Coord.t,Coord.t,div_pow,div_pow,← sub_div,abs_div,abs_of_pos (by positivity:0 < (W:ℝ)^2),
    div_div_div_cancel_right₀ (by positivity:(W:ℝ)^2 ≠ 0),piece,gapPrice,ite_eq_right h,distanceValue]
  push_cast
  rfl
namespace Layer
variable {e n N:ℕ} {l:List Sample} (D:Layer e n N l)
include D
lemma denPos (z:Coord):0 < denominator l z:=by
  have p:0 < (denominator l z:ℝ):=by
    rw [denominator,productPrice]
    exact Finset.prod_pos fun i _ => by exact_mod_cast gapPositive (D.frames i).c z.c
  exact_mod_cast p
lemma cardBound (j:Fin (n/2)) :
    Zoom.separation D.X j ≤ (numerator l:ℝ) / denominator l (D.get j).z:=by
  let r:=(D.get j).z.c
  let f (i:Fin l.length):=piece (l.get i).z.c r
  have a (i:Fin l.length) (w:n/2 ≤ i.val):1 ≤ f i:=by
    exact pieceLarge (D.order (show D.idx j < i from j.isLt.trans_le w))
  have h:=prodShort D.count f (fun _ => by unfold f piece; positivity) a
  refine le_trans ?_ (h.trans_eq ?_)
  · rw [← Finset.prod_erase_mul _ (fun i => f (i.castLE D.count)) (Finset.mem_univ j)]
    have k:f (j.castLE D.count) = 1:=pieceOne (D.frame j).c
    rw [k,mul_one]
    exact le_of_eq (Finset.prod_congr rfl fun i w => pieceEq D.band.np
      (D.sorted.injective.ne (Finset.mem_erase.mp w).1))
  unfold f piece r
  rw [Finset.prod_div_distrib,numerator,denominator,productPrice,productPrice]
end Layer
end Tang.Chord
namespace Tang.Chord
open Tang.Path Tang.Mellin Tang.FP Tang.Pass Tang.Node Tang.Span
open scoped ComplexConjugate
noncomputable def priceNum (l:List Sample):=numerator l * W
noncomputable def priceDen (l:List Sample) (z:Coord):=denominator l z * z.c
noncomputable def tailPrice (e:ℕ) (l:List Sample) (z:Coord) :=
  qu (priceNum l * W^e) (priceDen l z * z.b^e)
noncomputable def powerPrice (d:ℕ) (l:List Sample) (z:Coord) :=
  qu (priceNum l * (z.a+1)^d) (priceDen l z * W^d)
noncomputable def bumpPrice (e N:ℕ) (l:List Sample) (z:Coord) :=
  mu (powerPrice e l z) (pu z.bump (N-e))
namespace Layer
variable {e n N:ℕ} {l:List Sample} (D:Layer e n N l)
noncomputable def weight (i:Fin (n/2)) :=
  Zoom.separation D.X i / (D.get i).z.t
lemma nonneg (i:Fin (n/2)):0 ≤ D.weight i :=
  div_nonneg (Zoom.separation_nn _ _) (D.frame i).tp.le
lemma weightBound (i:Fin (n/2)) :
    D.weight i ≤ (priceNum l:ℝ)/(priceDen l (D.get i).z:ℝ):=by
  refine (div_le_div_of_nonneg_right (D.cardBound i) (D.frame i).tp.le).trans_eq ?_
  rw [priceNum,priceDen,Coord.t,Nat.cast_mul,Nat.cast_mul,div_div_eq_mul_div,div_mul_eq_mul_div,div_div]
lemma weighted (i:Fin (n/2)) (u:ℕ) {v:ℕ} (p:0 < v) (m:ℕ) {x:ℝ}
    (h:x ≤ ((u:ℝ)/v)^m) :
    D.weight i*x ≤ R (qu (priceNum l*u^m) (priceDen l (D.get i).z*v^m)):=by
  have g:=mul_pos (D.denPos (D.get i).z) (D.frame i).c
  have k:=qu_nat (priceNum l*u^m) (mul_pos g (pow_pos p m))
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,← div_mul_div_comm,← div_pow] at k
  exact (mul_le_mul_of_nonneg_left h (D.nonneg i)).trans
    ((mul_le_mul_of_nonneg_right (D.weightBound i) (by positivity)).trans k)
lemma tailBound (i:Fin (n/2)):D.weight i * Real.exp (-(n*arc n (D.get i).z.t)) ≤
    R (tailPrice e l (D.get i).z):=by
  let z:=(D.get i).z
  have h:=D.frame i
  have b:0 < (z.b:ℝ):=by exact_mod_cast h.bp
  have w:=wReal
  refine D.weighted i W h.bp e ?_
  refine (Real.exp_le_exp.mpr (neg_le_neg (arcMono D.band.pos D.band.l h.tp.le))).trans ?_
  rw [Real.exp_neg,Real.exp_natCast_mul,← inv_pow]
  exact pow_le_pow_left₀ (inv_nonneg.mpr (stretchPos _ _).le)
    ((inv_anti₀ (div_pos b w) h.low).trans_eq (inv_div _ _)) _
lemma powerBound (i:Fin (n/2)) (d:ℕ) :
    D.weight i * Real.exp (d*arc N (D.get i).z.t) ≤ R (powerPrice d l (D.get i).z):=by
  refine D.weighted i _ wPos d ?_
  rw [Real.exp_natCast_mul,Nat.cast_add,Nat.cast_one]
  exact pow_le_pow_left₀ (Real.exp_pos _).le (D.frame i).hi _
lemma bumpBound (i:Fin (n/2)) :
    D.weight i * Real.exp (e*arc N (D.get i).z.t+
      (N-e)*Real.tanh (arc N (D.get i).z.t)) ≤ R (bumpPrice e N l (D.get i).z):=by
  rw [Real.exp_add,← mul_assoc]
  refine hmul (D.powerBound i e) ?_ (Real.exp_pos _).le
  refine le_trans ?_ (R_pu _ (N-e))
  have p:=D.band.lo.trans D.band.hi
  rw [← Nat.cast_sub p,Real.exp_natCast_mul]
  exact pow_le_pow_left₀ (Real.exp_pos _).le (D.frame i).bumpHigh _
end Layer
end Tang.Chord
namespace Tang.Chord
open Tang.Path Tang.Mellin Tang.FP Tang.Pass Tang.Node Tang.Span
open scoped ComplexConjugate
namespace Sample
noncomputable def mass (s:Sample) (d N:ℕ):=d*M+(if s.fix then N else d)*(s.y-M)
noncomputable def divide (s:Sample) (d N A:ℕ):=A*(d*M)^d/(s.mass d N)^d + 1
variable {e n N d:ℕ} (s:Sample)
lemma massEq (N:ℕ) (p:0 < (d:ℝ)) :
    R (s.mass d N) = d*speedAt s.fix d N (R (s.y-M)):=by
  rw [mass,R_add,R_mul_M,R_mul,speedMass p,reach]
  split <;> rfl
lemma unit (d N:ℕ):1 ≤ speedAt s.fix d N (R (s.y-M)):=by
  have p:=R_nonneg (s.y-M)
  rw [speedAt,reach]
  refine le_add_of_nonneg_right ?_
  split <;> exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) p) (Nat.cast_nonneg _)
lemma divideUp (N A:ℕ) (p:0 < (d:ℝ)) :
    R A * Real.exp (-s.time d N) ≤ R (s.divide d N A):=by
  have w:=zero_lt_one.trans_le (s.unit d N)
  have m:0 < s.mass d N:=R_pos.mp ((s.massEq N p).symm ▸ mul_pos p w)
  rw [time,clockAt,Real.exp_neg,Real.exp_natCast_mul,Real.exp_log w]
  refine le_trans (le_of_eq ?_) (ceilScale A ((d*M)^d) (pow_pos m d))
  have k:speedAt s.fix d N (R (s.y-M)) = (s.mass d N:ℝ)/((d*M:ℕ):ℝ):=by
    rw [← div_div_div_cancel_right₀ MR_pos.ne']
    change _ = R (s.mass d N) / R (d*M)
    rw [s.massEq N p,R_mul_M,mul_div_cancel_left₀ _ p.ne']
  rw [Nat.cast_pow,Nat.cast_pow,k,div_pow,inv_div]
lemma through (I:Band e n N) :
    Through e n N (s.time e N) (s.time n N) (s.time N N):=by
  rcases (R_nonneg (s.y-M)).eq_or_lt with v|v
  · simp [Through,time,clockAt,speedAt,reach,← v]
  exact clockChord I.pos I.l I.u v s.fix
end Sample
noncomputable def debit (e N:ℕ) (l:List Sample) (s:Sample):=max
  (s.divide N N (powerPrice N l s.z))
  (s.divide e N (bumpPrice e N l s.z))
namespace Layer
variable {e n N:ℕ} {l:List Sample} (D:Layer e n N l)
lemma throughBound (i:Fin (n/2)) (f:ℝ → ℝ) (y:Through e n N (f e) (f n) (f N)) :
    D.weight i * Real.exp (n*arc n (D.get i).z.t) * Real.exp (-f n) ≤
      max (R (powerPrice N l (D.get i).z) * Real.exp (-f N))
        (R (bumpPrice e N l (D.get i).z) * Real.exp (-f e)):=by
  rw [mul_assoc,← Real.exp_add,← sub_eq_add_neg]
  have r:=expRange D.band.pos D.band.l D.band.u (D.frame i).tp.le f y
  refine (mul_le_mul_of_nonneg_left r (D.nonneg i)).trans ?_
  rw [mul_max_of_nonneg _ _ (D.nonneg i),sub_eq_add_neg,sub_eq_add_neg,
    Real.exp_add,Real.exp_add (_+_),← mul_assoc,← mul_assoc]
  exact max_le_max (mul_le_mul_of_nonneg_right (D.powerBound i N) (Real.exp_pos _).le)
    (mul_le_mul_of_nonneg_right (D.bumpBound i) (Real.exp_pos _).le)
lemma debitBound (i:Fin (n/2)):D.weight i * Real.exp (n*arc n (D.get i).z.t) *
    Real.exp (-D.times i) ≤ R (debit e N l (D.get i)):=by
  let s:=D.get i
  rw [debit,maxR]
  refine (D.throughBound i (fun d => clockAt s.fix d N (R (s.y-M)))
    (s.through D.band)).trans ?_
  exact max_le_max (s.divideUp N _ D.band.top) (s.divideUp N _ D.band.pos)
end Layer
end Tang.Chord
namespace Tang.Chord
open Tang.Path Tang.Mellin Tang.FP Tang.Pass Tang.Node Tang.Span
open scoped ComplexConjugate
noncomputable def coarse (e N:ℕ) (l:List Sample) (z:Coord) :=
  max (mu (powerPrice N l z) (prior N)) (mu (bumpPrice e N l z) (prior e))
noncomputable def fine (e N:ℕ) (V:Climb) (B:Tile) (l:List Sample) (z:Coord) :=
  max (withTime N (mu (powerPrice N l z) (V.fee e B)) V.y)
    (withTime e (mu (bumpPrice e N l z) (V.fee e B)) V.y)
noncomputable def reserve (e N:ℕ) (V:Climb) (B:Tile) (l:List Sample) (z:Coord) :=
  min (coarse e N l z) (fine e N V B l z)
variable {e n N P:ℕ} {l:List Sample} {V:Climb} {B:Tile} {r:ℝ}
lemma coarseScalar (A:ℕ) (h:8 ≤ n) :
    R A * Real.exp (-(2*Pulse.width n)) * 2 ≤ R (mu A (prior n)):=by
  rw [Real.exp_neg,mul_assoc,inv_mul_eq_div]
  exact hmul le_rfl (priorPrice h) (div_nonneg zero_le_two (Real.exp_pos _).le)
lemma fineScalar (A F n:ℕ) (V:Climb) :
    R A * Real.exp (-(n * Real.log (R V.y))) * R F ≤ R (withTime n (mu A F) V.y):=by
  have u:M ≤ V.y:=R_le.mp (R_M.le.trans V.yMin)
  rw [mul_right_comm]
  exact (mul_le_mul_of_nonneg_right (R_mu A F) (Real.exp_pos _).le).trans
    (withTime_up (z:=⟨0,V.y⟩) u n _)
namespace Layer
variable (D:Layer e n N l) (H:Shield e n N V B P r)
include H
lemma coarseBound (i:Fin (n/2)) :
    D.weight i * Real.exp (n*arc n (D.get i).z.t) * (1-r) ≤ R (coarse e N l (D.get i).z):=by
  have h:=mul_le_mul_of_nonneg_left H.prior (mul_nonneg (D.nonneg i) (Real.exp_pos (n*arc n (D.get i).z.t)).le)
  rw [div_eq_mul_inv,← Real.exp_neg,mul_comm 2 (Real.exp _),← mul_assoc] at h
  have y:=D.throughBound i (fun d => 2 * Pulse.width d)
    (widthThrough D.band.pos D.band.l D.band.u)
  refine h.trans ((mul_le_mul_of_nonneg_right y zero_le_two).trans ?_)
  rw [max_mul_of_nonneg _ _ zero_le_two,coarse,maxR]
  exact max_le_max (coarseScalar _ D.band.highEnd) (coarseScalar _ D.band.start)
lemma fineBound (i:Fin (n/2)) :
    D.weight i * Real.exp (n*arc n (D.get i).z.t) * (1-r) ≤
      R (fine e N V B l (D.get i).z):=by
  have h:=mul_le_mul_of_nonneg_left H.price (mul_nonneg (D.nonneg i) (Real.exp_pos (n*arc n (D.get i).z.t)).le)
  have k:R V.y^n = Real.exp (n*Real.log (R V.y)):=by
    rw [Real.exp_natCast_mul,Real.exp_log V.yPos]
  rw [k,div_eq_mul_inv,← Real.exp_neg,mul_comm (R (V.fee e B)),← mul_assoc] at h
  have y:=D.throughBound i (fun d => d*Real.log (R V.y)) (by unfold Through;ring_nf;exact le_rfl)
  refine h.trans ((mul_le_mul_of_nonneg_right y (R_nonneg _)).trans ?_)
  rw [max_mul_of_nonneg _ _ (R_nonneg _),fine,maxR]
  exact max_le_max (fineScalar _ _ _ V) (fineScalar _ _ _ V)
lemma reserveBound (i:Fin (n/2)) :
    D.weight i * Real.exp (n*arc n (D.get i).z.t) * (1-r) ≤
      R (reserve e N V B l (D.get i).z):=by
  rw [reserve,minR]
  exact le_min (D.coarseBound H i) (D.fineBound H i)
end Layer
end Tang.Chord
namespace Tang.Chord
open Tang.Path Tang.Mellin Tang.FP Tang.Pass Tang.Node Tang.Span
open scoped ComplexConjugate
open Tang.Mirror
noncomputable def strain (d:ℕ) (r u:ℝ) :=
  ((d:ℝ)-1)*u/(r*(r-u))
variable {e n N P:ℕ} {s r u v:ℝ}
lemma strainPos (hi:8 ≤ n) (p:0 ≤ u) (g:u < r):0 ≤ strain n r u:=by
  have t:(1:ℝ) ≤ n:=by exact_mod_cast (by omega:1 ≤ n)
  exact div_nonneg (mul_nonneg (sub_nonneg.mpr t) p)
    (mul_nonneg (p.trans g.le) (sub_nonneg.mpr g.le))
lemma strainTerm (p:0 ≤ u) (g:u < r) (n:ℕ) :
    errorTerm n r u = (1-r^2)*strain n r u:=by
  have x:=p.trans_lt g
  have y:=sub_pos.mpr g
  rw [errorTerm,excess,strain,show 1-u/r=(r-u)/r by rw [sub_div,div_self x.ne']]
  field_simp
lemma strainAllowance (p:0 ≤ u) (g:u < r) (n:ℕ) :
    allowance r (errorTerm n r u) =
      (1-r)*(strain n r u/(1-errorTerm n r u)):=by
  have x:=p.trans_lt g
  rw [allowance,← mul_div_assoc]
  have a:1/(1+r)*errorTerm n r u = (1-r)*strain n r u:=by
    rw [strainTerm p g n,show 1-r^2=(1+r)*(1-r) by ring]
    field_simp
  rw [a,mul_div_assoc]
lemma strainDominates (I:Band e n N) (p:0 ≤ u) (y:u ≤ v) (g:v < s)
    (l:s ≤ r) (w:r ≤ 1):strain n r u ≤ strain N s v ∧ errorTerm n r u ≤ errorTerm N s v:=by
  have a:=p.trans y
  have b:=a.trans_lt g
  have c:=y.trans_lt (g.trans_le l)
  have f:(1:ℝ) ≤ n:=by exact_mod_cast (show 1 ≤ n from (by have:=I.high;omega))
  have m:strain n r u ≤ strain N s v:=by
    refine div_le_div₀ (mul_nonneg (sub_nonneg.mpr (f.trans I.u)) a)
      (mul_le_mul (sub_le_sub_right I.u 1) y p (sub_nonneg.mpr (f.trans I.u)))
      (mul_pos b (sub_pos.mpr g)) ?_
    exact mul_le_mul l (sub_le_sub l y) (sub_nonneg.mpr g.le) (b.le.trans l)
  refine ⟨m,?_⟩
  rw [strainTerm p c n,strainTerm a g N]
  exact mul_le_mul (sub_le_sub_left (pow_le_pow_left₀ b.le l 2) _) m
    (strainPos I.high p c) (sub_nonneg.mpr (pow_le_one₀ b.le (l.trans w)))
end Tang.Chord
namespace Tang.Chord
open Tang.Path Tang.Mellin Tang.FP Tang.Pass Tang.Node Tang.Span
open scoped ComplexConjugate
open Tang.Mirror
noncomputable def Coord.basic (z:Coord):=z.a / 100
noncomputable def Coord.safe (z:Coord) (N P:ℕ):Bool :=
  decide (Node.base < z.basic ∧ 0 < errBottom N P z.basic)
variable {e n N P:ℕ} {V:Climb} {B:Tile} {r u v:ℝ} {z:Coord}
lemma errorCompare (H:Shield e n N V B P r) (p:0 ≤ u) (y:u ≤ v)
    (g:v < protect P) (a:errorTerm N (protect P) v < 1) :
    allowance r (errorTerm n r u) ≤
      (1-r)*(P*allowance (protect P) (errorTerm N (protect P) v)):=by
  have w:=strainDominates H.band p y g H.guard H.upper
  have t:=y.trans_lt (g.trans_le H.guard)
  have q:0 < (P:ℝ):=by exact_mod_cast zero_lt_one.trans H.hp
  rw [strainAllowance p t n,strainAllowance (p.trans y) g N,← mul_assoc (P:ℝ),
    show (P:ℝ)*(1-protect P)=1 by rw [protect,sub_sub_cancel,mul_div_cancel₀ _ q.ne'],one_mul]
  refine mul_le_mul_of_nonneg_left ?_ (sub_nonneg.mpr H.upper)
  exact div_le_div₀ (strainPos H.band.highEnd (p.trans y) g) w.1 (sub_pos.mpr a)
    (sub_le_sub_left w.2 1)
namespace Frame
variable (h:Frame e n N z) (H:Shield e n N V B P r) (g:z.safe N P = true)
include h g in
lemma easyRadius:Real.exp (-z.X n) ≤ Real.exp (-coord z.basic):=by
  rw [Coord.safe] at g
  have a:=(of_decide_eq_true g).1
  have u:(z.basic:ℝ)/Node.base ≤ (z.a:ℝ)/W:=by
    have q:(z.basic:ℝ)*100 ≤ z.a:=by exact_mod_cast Nat.div_mul_le_self z.a 100
    norm_num [Node.base,W]
    linarith
  have v:coord z.basic/2 ≤ arc n z.t:=Real.exp_le_exp.mp
    ((expHalf a).le.trans (u.trans h.fa))
  rw [Coord.X,curve]
  exact Real.exp_le_exp.mpr (by linarith)
include h H g in
lemma safe :
    Real.exp (-z.X n) < r ∧ errorTerm n r (Real.exp (-z.X n)) < 1 ∧
      allowance r (errorTerm n r (Real.exp (-z.X n))) ≤
        (1-r) * ((P:ℝ) * ((errTop N P:ℝ)/errBottom N P z.basic)):=by
  have k:=h.easyRadius g
  rw [Coord.safe] at g
  obtain ⟨p,u⟩:=of_decide_eq_true g
  have t:=radiusGap H.hp p u
  have b:=Node.safe h.I.highEnd H.hp p u
  have j:=strainDominates h.I (Real.exp_pos _).le k t H.guard H.upper
  refine ⟨k.trans_lt (t.trans_le H.guard),j.2.trans_lt b,?_⟩
  rw [← errVal h.I.highEnd H.hp p u]
  exact errorCompare H (Real.exp_pos _).le k t b
end Frame
end Tang.Chord
namespace Tang.Chord
open Tang.Path Tang.Mellin Tang.FP Tang.Pass Tang.Node Tang.Span
open scoped ComplexConjugate
open Tang.Mirror Tang.PairInterp
noncomputable def adjusted (e N P:ℕ) (V:Climb) (B:Tile) (l:List Sample) (z:Coord) :=
  reserve e N V B l z * (P*errTop N P)/errBottom N P z.basic + 1
noncomputable def amount (e N P:ℕ) (V:Climb) (B:Tile) (l:List Sample) (s:Sample) (a:ℕ) :=
  tailPrice e l s.z + adjusted e N P V B l s.z + mu a (debit e N l s)
namespace Layer
variable {e n N P a:ℕ} {V:Climb} {B:Tile} {r τ:ℝ} {l:List Sample}
  (D:Layer e n N l) (H:Shield e n N V B P r) (i:Fin (n/2))
  (g:(D.get i).z.safe N P = true)
include H g
lemma priceNonneg (p:0 ≤ τ):0 ≤ nodePrice n r (D.X i) (D.times i) τ:=by
  obtain ⟨u,v,_⟩:=(D.frame i).safe H g
  have h:(1:ℝ) ≤ n:=by exact_mod_cast (show 1 ≤ n by have:=D.band.high;omega)
  have k:=H.pos
  have x:=Real.exp_pos (-(D.get i).z.X n)
  have y:=excess_nn H.pos H.upper
  have b:=sub_pos.mpr ((div_lt_one k).mpr u)
  have q:=sub_nonneg.mpr h
  have a:0 ≤ errorTerm n r (Real.exp (-(D.get i).z.X n)):=by
    exact mul_nonneg (mul_nonneg y x.le) (div_nonneg q b.le)
  have w:=sub_pos.mpr v
  have z:=mul_nonneg (div_nonneg zero_le_one (add_nonneg zero_le_one k.le))
    (div_nonneg a w.le)
  rw [nodePrice,rho,Complex.ofReal_re,growth]
  exact mul_nonneg (Real.exp_pos _).le
    (add_nonneg (add_nonneg (Real.exp_pos _).le z) (mul_nonneg p (Real.exp_pos _).le))
lemma adjustedBound:D.weight i * Real.exp (n*arc n (D.get i).z.t) *
    allowance r (errorTerm n r (Real.exp (-D.X i))) ≤ R (adjusted e N P V B l (D.get i).z):=by
  have w:=((D.frame i).safe H g).2.2
  have t:=g
  rw [Coord.safe] at t
  have k:=ceilScale (reserve e N V B l (D.get i).z) (P*errTop N P) (of_decide_eq_true t).2
  rw [Nat.cast_mul,mul_div_assoc] at k
  refine (mul_le_mul_of_nonneg_left w (mul_nonneg (D.nonneg i) (Real.exp_pos _).le)).trans ?_
  rw [← mul_assoc]
  exact (mul_le_mul_of_nonneg_right (D.reserveBound H i) (by positivity)).trans k
lemma amountBound (u:τ ≤ R a):D.weight i * nodePrice n r (D.X i) (D.times i) τ ≤
    R (amount e N P V B l (D.get i) a):=by
  rw [nodePrice,growth,rho,Complex.ofReal_re,
    show (n:ℝ)*D.X i/2 = n*arc n (D.get i).z.t by rw [mul_div_assoc];exact congrArg _ (curveHalf _ _),
    ← mul_assoc,mul_add,mul_add,amount,R_add,R_add]
  refine add_le_add (add_le_add ?_ (D.adjustedBound H i g)) ?_
  · rw [mul_assoc,← Real.exp_add,
      show (n:ℝ)*arc n (D.get i).z.t+ -(n*D.X i)= -(n*arc n (D.get i).z.t) by
        rw [Layer.X,Coord.X,curve];ring]
    exact D.tailBound i
  rw [mul_left_comm]
  exact hmul u (D.debitBound i) (mul_nonneg
    (mul_nonneg (D.nonneg i) (Real.exp_pos _).le) (Real.exp_pos _).le)
end Layer
end Tang.Chord
namespace Tang.Chord
open Tang.Path Tang.Mellin Tang.FP Tang.Pass Tang.Node Tang.Span
open scoped ComplexConjugate
open Tang.Mirror
noncomputable def choose (j t:ℕ) (s:Sample):=if s.z.c=j then t else M
noncomputable def sumCharge (e N P:ℕ) (V:Climb) (B:Tile) (l:List Sample) (j t:ℕ) :=
  chargeSum (fun s => amount e N P V B l s (choose j t s)) l
namespace Layer
variable {e n N P a:ℕ} {V:Climb} {B:Tile} {r τ:ℝ} {l:List Sample}
  (D:Layer e n N l)
lemma chosen (i j:Fin (n/2)) (u:τ ≤ R a) :
    (if i=j then τ else 1) ≤ R (choose (D.get j).z.c a (D.get i)):=by
  by_cases p:i=j
  · subst i
    simpa [choose] using u
  have r:(D.get i).z.c ≠ (D.get j).z.c:=D.sorted.injective.ne p
  simp only [choose,ite_eq_right r,ite_eq_right p,R_M,le_refl]
lemma radiusFactor (i:Fin (n/2)):Zoom.radialWeight n D.X i ≤ D.weight i:=by
  have p:=(D.frame i).tp
  have k:=Real.cosh_pos (arc n (D.get i).z.t)
  have h:Zoom.radialK n (D.X i) ≤ Real.cosh (arc n (D.get i).z.t):=by
    rw [Zoom.radialK]
    split
    · exact Real.one_le_cosh _
    rw [X,Coord.X,curveHalf]
  rw [Zoom.radialWeight,weight,
    show n*Real.sinh (D.X i) = (D.get i).z.t*Real.cosh (arc n (D.get i).z.t) from
      curveSinh D.band.np _]
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h
    (Zoom.separation_nn _ _)) (mul_nonneg p.le k.le)).trans_eq ?_
  exact mul_div_mul_right _ _ k.ne'
lemma total (H:Shield e n N V B P r) (g:∀ i,(D.get i).z.safe N P = true)
    (j:Fin (n/2)) (p:0 ≤ τ) (u:τ ≤ R a) :
    Zoom.radialSum n r D.X D.times j τ ≤ R (sumCharge e N P V B l (D.get j).z.c a):=by
  refine shortUpper l D.count (fun s => amount e N P V B l s (choose (D.get j).z.c a s)) ?_
  intro i
  have z:0 ≤ (if i=j then τ else 1):=by split <;> first | assumption | exact zero_le_one
  exact (mul_le_mul_of_nonneg_right (D.radiusFactor i) (D.priceNonneg H i (g i) z)).trans
    (D.amountBound H i (g i) (D.chosen i j u))
noncomputable def start:Fin (n/2) :=
  ⟨0,by have:=D.band.high;omega⟩
lemma first (i:Fin (n/2)) (p:i ≠ D.start):D.start < i :=
  lt_of_le_of_ne (show D.start ≤ i from Nat.zero_le _) p.symm
lemma least (i:Fin (n/2)) (p:i ≠ D.start):D.X D.start < D.X i :=
  D.strict (D.first i p)
lemma head:(D.get D.start).z = (l.headD ⟨⟨0,0,0⟩,false,0⟩).z:=by
  cases l with
  | nil => exact Fin.elim0 (D.idx D.start)
  | cons x l => rfl
end Layer
end Tang.Chord
namespace Tang.Chord
open Tang.Path Tang.Mellin Tang.FP Tang.Pass Tang.Node Tang.Span
open scoped ComplexConjugate
open Tang.Mirror
namespace Coord
noncomputable def edge (z:Coord) (q:ℕ) :=
  let v:=mu q z.high
  mu v (2*z.tick + v)
noncomputable def twist (z y:Coord) (q:ℕ) :=
  let v:=mu z.high y.high
  mu (mu q (2*(z.sHi-y.sLo)+q)) (mu v v)
end Coord
noncomputable def angle (n x:ℕ):=R x/(n:ℝ)^2
namespace Frame
variable {e n N:ℕ} {z y:Coord} {v:ℝ} {q:ℕ} (h:Frame e n N z)
include h
lemma edgeBound (p:0 ≤ v) (u:v ≤ R q) :
    (2*v*(n*(1-Real.exp (-z.X n)))+v^2)/Real.exp (-z.X n) ≤ R (z.edge q):=by
  have k:=hmul u h.stretchHigh (stretchPos _ _).le
  have a:=mul_nonneg p (stretchPos n z.t).le
  refine le_trans (le_of_eq ?_) (hmul k (hadd (htwice z.tickVal.ge) k)
    (add_nonneg (mul_nonneg zero_le_two h.tp.le) a))
  have r:=stretchPos n z.t
  rw [h.sTime,Coord.X,expArc]
  field_simp
lemma fromOrigin (p:0 ≤ v) (u:v ≤ R q) :
    angleBudget n v (z.X n) 0 ≤ angle n (z.edge q):=by
  rw [angleBudget,neg_zero,Real.exp_zero,mul_one,angle,mul_comm ((n:ℝ)^2),← div_div]
  exact (min_le_right _ _).trans (div_le_div_of_nonneg_right (h.edgeBound p u) (sq_nonneg _))
lemma twistBound (f:Frame e n N y) (p:0 ≤ v) (u:v ≤ R q) :
    angleBudget n v (z.X n) (y.X n) ≤ angle n (z.twist y q):=by
  have b:n*(Real.exp (-y.X n)-Real.exp (-z.X n)) ≤ R (z.sHi-y.sLo):=by
    linarith [hsub h.sHigh f.sLow]
  have x:=hadd (htwice b) u
  have y₀:=(mul_le_mul_of_nonneg_left x p).trans
    ((mul_le_mul_of_nonneg_right u (R_nonneg _)).trans (R_mu _ _))
  have z₀:=hmul h.stretchHigh f.stretchHigh (stretchPos _ _).le
  have k:=hmul y₀ (hsquare z₀ (mul_nonneg (stretchPos _ _).le (stretchPos _ _).le))
    (sq_nonneg _)
  rw [angleBudget,angle]
  refine (min_le_right _ _).trans (le_trans (le_of_eq ?_)
    (div_le_div_of_nonneg_right k (sq_nonneg (n:ℝ))))
  have a:=h.I.np
  have w:=stretchPos n z.t
  have s:=stretchPos n y.t
  rw [Coord.X,Coord.X,expArc,expArc]
  field_simp
lemma gap:Real.cosh (z.X n)-1 = z.t^2/(2*(n:ℝ)^2) :=
  curveGap h.I.np _
lemma sinh:n*Real.sinh (z.X n) = z.t*Real.cosh (arc n z.t) :=
  curveSinh h.I.np _
end Frame
end Tang.Chord
namespace Tang.Chord
open Tang.Path Tang.Mellin Tang.FP Tang.Pass Tang.Node Tang.Span
open scoped ComplexConjugate
open Tang.PairInterp
noncomputable def angleHigh (e Z:ℕ):=Z/e^2+1
noncomputable def tiltRoot (N Z:ℕ):=min (N*M) (su2 Z)
noncomputable def swing (e Z:ℕ):=su2 (qu Z (4*M-angleHigh e Z))
variable {e n N Z:ℕ}
lemma angleNN (n Z:ℕ):0 ≤ angle n Z:=div_nonneg (R_nonneg _) (sq_nonneg _)
namespace Scale
lemma angleBound (I:Band e n N) (Z:ℕ):angle n Z ≤ R (angleHigh e Z):=by
  have h:=R_ceil Z (pow_pos I.low 2)
  rw [Nat.cast_pow] at h
  exact (div_le_div_of_nonneg_left (R_nonneg _)
    (sq_pos_of_pos I.pos) (pow_le_pow_left₀ I.pos.le I.l _)).trans h
lemma sqrtEq (p:0 < (n:ℝ)) (Z:ℕ):n*Real.sqrt (angle n Z) = Real.sqrt (R Z):=by
  rw [angle,Real.sqrt_div (R_nonneg _),Real.sqrt_sq p.le,mul_div_cancel₀ _ p.ne']
lemma sqrtBound (p:0 < (n:ℝ)) (Z:ℕ):n*Real.sqrt (angle n Z) ≤ R (su2 Z) :=
  (sqrtEq p Z).le.trans (R_su2 _)
lemma tiltBound (I:Band e n N) (Z:ℕ) :
    n*min 1 (Real.sqrt (angle n Z)) ≤ R (tiltRoot N Z):=by
  rw [tiltRoot,minR,R_mul_M,mul_min_of_nonneg _ _ I.np.le,mul_one]
  exact min_le_min I.u (sqrtBound I.np _)
lemma swingBound (I:Band e n N) (h:angleHigh e Z < scaled 390000) :
    n*absangle (angle n Z) ≤ R (swing e Z):=by
  have d:=angleBound I Z
  have a:=d.trans_lt (ltAngle h)
  have p:angleHigh e Z < 4*M:=h.trans (by decide)
  rw [absangle,ite_eq_left a,Real.sqrt_div (angleNN _ _),← mul_div_assoc,sqrtEq I.np,
    ← Real.sqrt_div (R_nonneg _)]
  refine hsqrt (hquot le_rfl ?_ (Nat.sub_pos_of_lt p))
  rw [R_sub p.le,fourR]
  exact sub_le_sub_left d _
end Scale
end Tang.Chord
namespace Tang.Chord
open Tang.Path Tang.Mellin Tang.FP Tang.Pass Tang.Node Tang.Span
open scoped ComplexConjugate
noncomputable def tilt (N P Z:ℕ) (z:Coord):=qu (2*tiltRoot N Z) (z.dist-P)
noncomputable def tiltFull (N P:ℕ) (F:Coord → ℕ) (l:List Sample) :=
  chargeSum (fun s => tilt N P (F s.z) s.z) l
noncomputable def tiltRest (N P:ℕ) (F:Coord → ℕ) (l:List Sample) (z:Coord) :=
  tiltFull N P F l - tilt N P (F z) z
variable {e n N P:ℕ} {x:ℝ} {z:Coord} {l:List Sample}
lemma Frame.gapPrice (h:Frame e n N z)
    (a:2*(n:ℝ)^2*(Real.cosh x-1) ≤ R P) (b:P < z.dist) :
    R (z.dist-P) ≤ 2*(n:ℝ)^2*(Real.cosh (z.X n)-Real.cosh x):=by
  have r:=h.I.np
  have k:2*(n:ℝ)^2*(Real.cosh (z.X n)-1) = z.t^2:=by
    rw [h.gap,mul_div_cancel₀ _ (by positivity:2*(n:ℝ)^2 ≠ 0)]
  rw [R_sub b.le,z.distVal]
  linarith
lemma Frame.tiltPrice (h:Frame e n N z)
    (a:2*(n:ℝ)^2*(Real.cosh x-1) ≤ R P) (b:P < z.dist) (Z:ℕ) :
    min 1 (Real.sqrt (angle n Z))/(Real.cosh (z.X n)-Real.cosh x) ≤
      n*R (tilt N P Z z):=by
  have d:=h.I.np
  have γ:=h.gapPrice a b
  have v:=Nat.sub_pos_of_lt b
  have g:=pos_of_mul_pos_right ((R_pos.mpr v).trans_le γ)
    (by positivity:0 ≤ 2*(n:ℝ)^2)
  have k:=hquot (htwice (Scale.tiltBound h.I Z)) γ v
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left k d.le)
  field_simp
namespace Layer
variable (D:Layer e n N l)
noncomputable def angles (F:Coord → ℕ) (i:Fin (n/2)) :=
  angle n (F (D.get i).z)
lemma tiltPrice (F:Coord → ℕ) (j:Fin (n/2))
    (a:2*(n:ℝ)^2*(Real.cosh x-1) ≤ R P) (b:∀ i,i ≠ j → P < (D.get i).z.dist) :
    Bin.tiltSum D.X x (D.angles F) j ≤ n*R (tiltRest N P F l (D.get j).z):=by
  let u (s:Sample):=tilt N P (F s.z) s.z
  have k:∑ i,R (u (D.get i)) ≤ R (tiltFull N P F l) :=
    shortUpper l D.count u (fun _ => le_rfl)
  have t:∑ i ∈ Finset.univ.erase j,R (u (D.get i)) ≤ R (tiltRest N P F l (D.get j).z):=by
    rw [← Finset.sum_erase_add _ (fun i => R (u (D.get i))) (Finset.mem_univ j)] at k
    exact (le_sub_iff_add_le.mpr k).trans (R_sub_le _ _)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left t D.band.np.le)
  rw [Bin.tilt_expansion,Finset.mul_sum]
  exact Finset.sum_le_sum fun i w =>
    (D.frame i).tiltPrice a (b i (Finset.mem_erase.mp w).1) _
end Layer
end Tang.Chord
namespace Tang.Chord
open Tang.Path Tang.Mellin Tang.FP Tang.Pass Tang.Node Tang.Span
open scoped ComplexConjugate
open Tang.Mirror Tang.PairInterp
noncomputable def twists (q:ℕ) (y z:Coord):=z.twist y q
noncomputable def Coord.axisTop (z:Coord):=mu z.tick z.cosHi
noncomputable def phaseDrift (q N:ℕ) (l:List Sample) (z:Coord) :=
  mu z.axisTop (tiltRest N z.dist (twists q z) l z)
variable {e n N q:ℕ} {x:ℝ} {z:Coord} {l:List Sample}
lemma Frame.axisBound (h:Frame e n N z):n * Real.sinh (z.X n) ≤ R z.axisTop :=
  h.sinh.le.trans (hmul z.tickVal.ge h.cosHigh (Real.cosh_pos _).le)
lemma Frame.gapEq (h:Frame e n N z) :
    2*(n:ℝ)^2*(Real.cosh (z.X n)-1) = R z.dist:=by
  have k:=h.I.np
  rw [h.gap,z.distVal,mul_div_cancel₀ _ (by positivity:2*(n:ℝ)^2 ≠ 0)]
namespace Layer
variable (D:Layer e n N l)
noncomputable def pivot:=(D.get D.start).z
lemma pivotOrd (i:Fin (n/2)) (w:i ≠ D.start):D.pivot.dist < (D.get i).z.dist :=
  Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_left (D.sorted (D.first i w)) (by decide:2 ≠ 0))
    (by decide:0 < 10^14)
lemma pivotAngles (p:0 ≤ x) (b:x ≤ R q) (i:Fin (n/2)) :
    angleBudget n x (D.X i) (D.X D.start) ≤ D.angles (twists q D.pivot) i :=
  (D.frame i).twistBound (D.frame D.start) p b
lemma pivotAngle (p:0 ≤ x) (b:x ≤ R q) :
    angleBudget n x (D.X D.start) 0 ≤ angle n (D.pivot.edge q) :=
  (D.frame D.start).fromOrigin p b
lemma shiftPrice (q:ℕ) :
    Real.sinh (D.X D.start) * Bin.tiltSum D.X (D.X D.start) (D.angles (twists q D.pivot)) D.start ≤
      R (phaseDrift q N l D.pivot):=by
  have h:=D.frame D.start
  have k:=D.tiltPrice (twists q D.pivot) D.start h.gapEq.le D.pivotOrd
  refine (mul_le_mul_of_nonneg_left k (Real.sinh_pos_iff.mpr h.xp).le).trans ?_
  rw [← mul_assoc,mul_comm _ (n:ℝ)]
  exact hmul h.axisBound le_rfl (R_nonneg _)
end Layer
end Tang.Chord
namespace Tang.Chord
open Tang.Path Tang.Mellin Tang.FP Tang.Pass Tang.Node Tang.Span
open scoped ComplexConjugate
open Tang.PairInterp
noncomputable def Coord.fullHigh (z:Coord) (e:ℕ):=M+(z.dist/(2*e^2)+1)
noncomputable def Coord.lead (z:Coord) (e Z:ℕ):=z.dist - mu (z.fullHigh e) Z
noncomputable def Coord.major (z:Coord) (e Z:ℕ):=qu (2*mu z.axisTop (su2 Z)) (z.lead e Z)
noncomputable def Coord.minor (z:Coord) (e Z:ℕ):=qu (mu (swing e Z) z.tick) (2*e^2*z.cosLo)
namespace Frame
variable {e n N Z:ℕ} {z:Coord} (h:Frame e n N z)
include h
lemma cosFull:Real.cosh (z.X n) ≤ R (z.fullHigh e):=by
  have k:=fracHigh z.distVal.ge (mul_pos (by decide:0 < 2) (pow_pos h.I.low 2))
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] at k
  have a:=div_le_div_of_nonneg_left (sq_nonneg z.t)
    (mul_pos zero_lt_two (sq_pos_of_pos h.I.pos))
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h.I.pos.le h.I.l 2) zero_le_two)
  exact le_trans (le_of_eq (by linarith [h.gap])) (hadd R_M.ge (a.trans k))
lemma leadPrice (w:0 < z.lead e Z) :
    R (z.lead e Z) ≤ 2*(n:ℝ)^2*Zoom.leadingRe (z.X n) (angle n Z):=by
  have k:=h.gapEq
  refine (downSub (le_refl (R z.dist)) (hmul h.cosFull le_rfl (R_nonneg Z))
    (Nat.sub_pos_iff_lt.mp w).le).trans_eq ?_
  have p:=h.I.np
  rw [Zoom.leadingRe,angle,← k]
  field_simp
  ring
lemma leadPos (w:0 < z.lead e Z):0 < Zoom.leadingRe (z.X n) (angle n Z) :=
  pos_of_mul_pos_right ((R_pos.mpr w).trans_le (h.leadPrice w)) (by positivity)
lemma majorPrice (w:0 < z.lead e Z) :
    Real.sinh (z.X n) * Real.sqrt (angle n Z) / Zoom.leadingRe (z.X n) (angle n Z) ≤
      R (z.major e Z):=by
  have p:=h.I.np
  have k:=h.leadPos w
  refine le_trans (le_of_eq ?_) (hquot (htwice (hmul h.axisBound (Scale.sqrtBound p Z)
    (mul_nonneg p.le (Real.sqrt_nonneg _)))) (h.leadPrice w) w)
  field_simp
lemma minorPrice (w:angleHigh e Z < scaled 390000) :
    Real.sinh (z.X n/2) * (Real.sqrt (angle n Z)/2) /
      (Real.cosh (z.X n/2)*Real.sqrt (1-angle n Z/4)) ≤ R (z.minor e Z):=by
  have p:=h.I.np
  have k:=(Scale.angleBound h.I Z).trans_lt (ltAngle w)
  have u:0 < 4-angle n Z:=by linarith
  have eq:Real.sqrt (1-angle n Z/4) = Real.sqrt (4-angle n Z)/2:=by
    rw [show 1-angle n Z/4=(4-angle n Z)/4 by ring,Real.sqrt_div u.le]
    norm_num
  have b:=lscale (2*e^2) h.cosLow
  rw [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow] at b
  have c:=b.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h.I.pos.le h.I.l 2) zero_le_two)
    (Real.cosh_pos _).le)
  have g:=mul_pos (mul_pos (by decide:0 < 2) (pow_pos h.I.low 2)) (M_pos.trans_le h.cosMin)
  refine le_trans (le_of_eq ?_) (hquot (hmul (Scale.swingBound h.I w) z.tickVal.ge h.tp.le) c g)
  rw [Coord.X,curveHalf,arcSinh,eq,absangle,ite_eq_left k,Real.sqrt_div (angleNN _ _)]
  have q:=Real.sqrt_pos.mpr u
  have y:=Real.cosh_pos (arc n z.t)
  field_simp
end Frame
end Tang.Chord
namespace Tang.Chord
open Tang.Path Tang.Mellin Tang.FP Tang.Pass Tang.Node Tang.Span
open scoped ComplexConjugate
open Tang.PairInterp
noncomputable def Coord.phaseFee (z:Coord) (e N q A:ℕ) (l:List Sample) :=
  let Z:=z.edge q
  A+swing e Z+phaseDrift q N l z + (z.major e Z+z.minor e Z)
noncomputable def Coord.phasePass (z:Coord) (e q:ℕ) :=
  decide (angleHigh e (z.edge q) < scaled 390000 ∧ 0 < z.lead e (z.edge q))
noncomputable def Coord.coeff (z:Coord) (e N q A:ℕ) (l:List Sample) :=
  if z.phasePass e q then lossCap (z.phaseFee e N q A l) else M
variable {e n N q:ℕ} {l:List Sample}
lemma Frame.phaseCap {z:Coord} (h:Frame e n N z) (u:z.phasePass e q = true) :
    Zoom.kernelPhase n (z.X n) (angle n (z.edge q)) ≤
      R (z.major e (z.edge q)+z.minor e (z.edge q)):=by
  rw [Coord.phasePass] at u
  obtain ⟨a,b⟩:=of_decide_eq_true u
  rw [Zoom.kernelPhase]
  refine hadd (h.majorPrice b) ?_
  split
  · exact R_nonneg _
  exact h.minorPrice a
namespace Layer
variable (D:Layer e n N l)
lemma flag (A q:ℕ) :
    ∃ τ,Zoom.Flag n (R A) D.X (D.angles (twists q D.pivot)) D.start
      (angle n (D.pivot.edge q)) τ ∧ τ ≤ R (D.pivot.coeff e N q A l):=by
  rw [Coord.coeff]
  split
  · next u =>
    have k:=D.frame D.start
    have v:=u
    rw [Coord.phasePass] at v
    obtain ⟨a,b⟩:=of_decide_eq_true v
    refine ⟨loss (R (D.pivot.phaseFee e N q A l)),?_,lossHigh le_rfl⟩
    refine Or.inr ⟨?_,k.leadPos b,_,?_,rfl⟩
    · linarith [(Scale.angleBound D.band (D.pivot.edge q)).trans_lt (ltAngle a)]
    exact hadd (hadd (hadd le_rfl (Scale.swingBound D.band a)) (D.shiftPrice q))
      (k.phaseCap u)
  exact ⟨1,Or.inl rfl,R_M.ge⟩
end Layer
end Tang.Chord
namespace Tang.Chord
open Tang.Path Tang.Mellin Tang.FP Tang.Pass Tang.Node Tang.Span
open scoped ComplexConjugate
structure Panel where
  V:Climb
  blocks:List Batch
namespace Panel
noncomputable def nodes (T:Panel):=unpack T.blocks
noncomputable def pivot (T:Panel):=(T.nodes.headD ⟨⟨0,0,0⟩,false,0⟩).z
noncomputable def prec (T:Panel) (e:ℕ) (B:Tile):=T.V.P e B
noncomputable def beta (T:Panel) (e N G:ℕ) (B:Tile):=phase e N (T.prec e B) G B
noncomputable def tests (T:Panel) (e N d G:ℕ) (B:Tile):Bool :=
  let P:=T.prec e B
  T.V.tests e N B d && decide (1 < P) && correctionCheck N P G &&
    decide (imagTop e G B < M) && layout e N T.nodes &&
    allChecks (fun s => s.z.safe N P) T.nodes &&
    allChecks (fun u => u.tests e N B d) T.blocks
end Panel
structure Accepted {n:ℕ} {p:ℂ[X]} {F g:ℂ → ℂ} (D:Tang.Mirror.Data n p F g)
    (B:Tile) (e N G:ℕ) (T:Panel):Prop where
  region:Here n g (B.box e)
  initial:‖Mirror.initial g‖ ≤ R G
  grid:Layer e n N T.nodes
  shield:Shield e n N T.V B (T.prec e B) ‖p.eval 0‖
  correction:Safety n N (T.prec e B) G ‖p.eval 0‖
  beta:|D.β.arg| ≤ R (T.beta e N G B)
  guard:∀ i,(grid.get i).z.safe N (T.prec e B) = true
  samples:∀ i,Real.exp (-grid.X i) ≤ ‖Path.z p F (grid.times i)‖
variable {e n N d G:ℕ} {B:Tile} {p:ℂ[X]} {F g:ℂ → ℂ}
theorem Panel.accept (T:Panel) (D:Tang.Mirror.Data n p F g) (I:Band e n N)
    (b:Here n g (B.box e)) (u:‖Mirror.initial g‖ ≤ R G)
    (f:Floor n g (B.box e) (R d)) (h:T.tests e N d G B = true) :
    Accepted D B e N G T:=by
  simp only [tests,Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨v,k⟩,c⟩,i⟩,l⟩,a⟩,z⟩:=h
  have x:=T.V.shield I D.S b f v (of_decide_eq_true k)
  have y:=x.safety c
  have w:=Layer.build I l
  refine ⟨b,u,w,x,y,x.phasePrice D b y u (of_decide_eq_true i),?_,?_⟩
  · exact fun j => checkPrice a (w.idx j)
  exact checkedSamples D.S b f z w
end Tang.Chord
namespace Tang.Chord
open Tang.Path Tang.Mellin Tang.FP Tang.Pass Tang.Node Tang.Span
open scoped ComplexConjugate
noncomputable def Panel.deal (T:Panel) (e N G:ℕ) (B:Tile) (A w:ℕ):Deal :=
  let k:=Tile.k e
  let P:=T.prec e B
  let c:=T.pivot.coeff e N (B.arc e) (T.beta e N G B) T.nodes
  let t:=sumCharge e N P T.V B T.nodes T.pivot.c c
  ⟨G,B.Q,Node.turn N P G,rates k B.Q T.nodes,t,growths k B.Q T.nodes,A,w⟩
noncomputable def current (U:Deal) (e P:ℕ) (r:ℝ):Zoom.Offer :=
  {U.offer e P with r:=r}
namespace Accepted
variable {e n N G:ℕ} {T:Panel} {B:Tile}
  {p:ℂ[X]} {F g:ℂ → ℂ} {D:Tang.Mirror.Data n p F g} (a:Accepted D B e N G T)
lemma good {A w:ℕ} (h:(T.deal e N G B A w).guard (T.prec e B) = true) :
    Zoom.Good n a.grid.X (current (T.deal e N G B A w) e (T.prec e B) ‖p.eval 0‖):=by
  let U:=T.deal e N G B A w
  let P:=T.prec e B
  change U.guard P = true at h
  rw [Deal.guard] at h
  obtain ⟨g,q,v,c,k,u⟩:=of_decide_eq_true h
  have m:=a.correction
  have I:=a.grid.band
  refine ⟨a.shield.pos,R_pos.mpr q,R_nonneg _,I.contactRate,m.miss,m.angle,R_nonneg _,
    R_nonneg _,U.allowed g,a.grid.shift (Tile.k e) B.Q,
    R_nonneg _,R_pos.mpr v,R_nonneg _,R_nonneg _,U.gCap.trans_lt ?_,U.priceCap c k,
    R_nonneg _,U.firstCost e P,U.lastCost e P (a.grid.boost (Tile.k e) B.Q),
    R_pos.mpr u,R_nonneg _,U.rate P,(U.startup P).trans m.lower⟩
  exact (R_lt.mpr c).trans_eq (by norm_num [eqTwice])
lemma test (A w:ℕ) :
    ∃ τ,Zoom.Test n (current (T.deal e N G B A w) e (T.prec e B) ‖p.eval 0‖)
      a.grid.X a.grid.times (a.grid.angles (twists (B.arc e) a.grid.pivot))
      a.grid.start (R (T.beta e N G B)) (angle n (a.grid.pivot.edge (B.arc e))) τ:=by
  let I:=a.grid
  obtain ⟨τ,f,u⟩:=I.flag (T.beta e N G B) (B.arc e)
  have m:0 ≤ R (Tile.k e)*R B.Q:=mul_nonneg (R_nonneg _) (R_nonneg _)
  have h:R (Tile.k e)*R B.Q ≤ R (B.arc e):=R_mu _ _
  refine ⟨τ,rfl,I.pos,I.unique,I.least,fun i _ => I.pivotAngles m h i,I.pivotAngle m h,f,
    fun i => ((I.frame i).safe a.shield (a.guard i)).1,
    fun i => ((I.frame i).safe a.shield (a.guard i)).2.1,
    sampleNonneg I,?_⟩
  have b:=I.total a.shield a.guard I.start f.pos u
  have v:I.pivot = T.pivot:=I.head
  change _ ≤ R (sumCharge e N (T.prec e B) T.V B T.nodes I.pivot.c
    (I.pivot.coeff e N (B.arc e) (T.beta e N G B) T.nodes)) at b
  rw [v] at b
  exact b
include a in
lemma derivative {A w:ℕ} (h:(T.deal e N G B A w).guard (T.prec e B) = true) :
    let U:=T.deal e N G B A w
    R (U.startD (T.prec e B))-R (U.slope (T.prec e B))*angular n g ≤ (g 0).re:=by
  obtain ⟨τ,u⟩:=a.test A w
  exact (Zoom.uniform D (a.good h) le_rfl a.initial a.region.angle.2 a.beta u a.samples).le
end Accepted
end Tang.Chord
namespace Tang.Chord
open Tang.Path Tang.Mellin Tang.FP Tang.Pass Tang.Node Tang.Span
open scoped ComplexConjugate
structure Step where
  panel:Panel
  A:ℕ
  w:ℕ
namespace Step
noncomputable def check (U:Step) (e N G d:ℕ) (B:Tile):Bool :=
  let J:=U.panel.deal e N G B U.A U.w
  let P:=U.panel.prec e B
  U.panel.tests e N d G B && J.guard P && decide (J.slope P ≤ B.e e)
noncomputable def out (U:Step) (e N G:ℕ) (B:Tile) :=
  let J:=U.panel.deal e N G B U.A U.w
  let P:=U.panel.prec e B
  J.startD P - mu (J.slope P) B.q
variable {e n N a s G d:ℕ} {p:ℂ[X]} {F g:ℂ → ℂ} {B:Tile}
lemma shiftFloor (S:Spin n p F g) (h:Here n g (B.box e))
    (l:s ≤ B.e e) (f:R a - R s * angular n g ≤ (g 0).re) :
    Floor n g (B.box e) (R (a-mu s B.q)):=by
  have t:R B.q ≤ angular n g:=h.angle.1
  have y:=mul_le_mul_of_nonneg_right (R_le.mpr l) (sub_nonneg.mpr t)
  change R (a-mu s B.q) - R (B.e e)*(angular n g-R B.q) ≤ (g 0).re
  rcases le_total (mu s B.q) a with z|z
  · rw [R_sub z]
    linarith [R_mu s B.q]
  rw [Nat.sub_eq_zero_of_le z,R_zero]
  linarith [mul_nonneg (R_nonneg (B.e e)) (sub_nonneg.mpr t),S.initial]
theorem apply (U:Step) (D:Tang.Mirror.Data n p F g) (I:Band e n N)
    (b:Here n g (B.box e)) (u:‖Mirror.initial g‖ ≤ R G)
    (f:Floor n g (B.box e) (R d)) (h:U.check e N G d B = true) :
    Floor n g (B.box e) (R (U.out e N G B)):=by
  simp only [check,Bool.and_eq_true] at h
  have v:=U.panel.accept D I b u f h.1.1
  exact shiftFloor D.S b (of_decide_eq_true h.2) (v.derivative h.1.2)
end Step
end Tang.Chord
end
end
section
section
open Set MeasureTheory MeasureTheory.Measure Metric Filter Topology Polynomial Erdos1044
open scoped Real
section
namespace Tang.Parcel
open Tang.Path Tang.Mellin Tang.FP Tang.Pass
open scoped ComplexConjugate
open Tang.Mean
open Tang.Node Tang.Span Tang.Chord
variable {e n N d G:ℕ} {p:ℂ[X]} {F g:ℂ → ℂ} {B:Tile} {v:ℝ}
lemma oscillation (S:Spin n p F g) (h:Here n g (B.box e)) (hv:v ∈ Icc (0:ℝ) 1) :
    |x n g v - (g 0).re| ≤ R (osc B):=by
  rcases hv.1.eq_or_lt with r|r
  · subst v
    simp only [x,drift,t,neg_zero,Real.exp_zero,sub_self,sub_zero,Real.one_rpow,
      Complex.ofReal_one,Complex.ofReal_zero,one_mul,abs_zero]
    exact R_nonneg _
  obtain ⟨u,b,e⟩:=existsControl S
  have i:=testBound (b.le.trans h.charge.2) (r:=Logistic.I (n:ℝ)⁻¹ (Path.t v))
  have q:R B.H*D0 ≤ R (mu B.H inverseSize) :=
    hmul le_rfl inverseUp (by unfold D0;positivity)
  have a:=hmul q ((shortDiagonal S.high r hv.2).trans
    (by norm_num [hconstant]:(1.64:ℝ) ≤ R (scaled 164000))) (sq_nonneg _)
  rw [e v r.le,add_sub_cancel_left,← Real.sqrt_sq_eq_abs]
  exact hsqrt (i.trans a)
lemma baseLow (I:Band e n N) (S:Spin n p F g) (h:Here n g (B.box e))
    (i:‖Mirror.initial g‖ ≤ R G) (f:Floor n g (B.box e) (R d)) :
    R (baseline e d G B) ≤ (g 0).re:=by
  rw [baseline,maxR]
  refine max_le (I.firstFloor S h i) ?_
  rcases le_total d (mu (B.e e) (B.Q-B.q)) with j|j
  · rw [Nat.sub_eq_zero_of_le j,R_zero]
    exact S.initial
  have b:B.q ≤ B.Q:=R_le.mp (h.angle.1.trans h.angle.2)
  refine le_trans ?_ (Pass.cap (I.ready B) h f)
  exact downSub le_rfl (hmul le_rfl (R_sub b).ge (sub_nonneg.mpr (R_le.mpr b))) j
lemma baseHigh (I:Band e n N) (S:Spin n p F g) (h:Here n g (B.box e)) :
    (g 0).re ≤ R (B.m e+B.w):=by
  have b:=I.ready B
  have l:=localMean S b h
  have z:=mul_nonneg b.slope (sub_nonneg.mpr h.charge.1)
  have w:=Real.sqrt_le_iff.mpr ⟨R_nonneg B.w,
    (mul_le_mul_of_nonneg_right h.charge.2 b.varianceNN).trans B.widthPrice⟩
  rw [R_add]
  change (g 0).re ≤ (B.box e).M+R B.w
  linarith [(spread S b).trans w]
lemma lowerArc (I:Band e n N) (S:Spin n p F g) (h:Here n g (B.box e))
    (i:‖Mirror.initial g‖ ≤ R G) (f:Floor n g (B.box e) (R d))
    (p:0 < arcLow e d G B) (v:ℝ) (hv:v ∈ Icc (0:ℝ) 1) :
    R (arcLow e d G B) ≤ x n g v:=by
  rw [arcLow,R_sub (Nat.sub_pos_iff_lt.mp p).le]
  linarith [baseLow I S h i f,(abs_le.mp (oscillation S h hv)).1]
lemma upperArc (I:Band e n N) (S:Spin n p F g) (h:Here n g (B.box e))
    (v:ℝ) (hv:v ∈ Icc (0:ℝ) 1) :
    x n g v ≤ R (arcHigh e B):=by
  rw [arcHigh,R_add]
  linarith [baseHigh I S h,(abs_le.mp (oscillation S h hv)).2]
end Tang.Parcel
end
section
namespace Tang.Parcel
open Tang.Path Tang.Mellin Tang.FP Tang.Pass Tang.Node Tang.Span Tang.Chord
open scoped ComplexConjugate
variable {e n N d G:ℕ} {B:Tile} {T:Panel} {p:ℂ[X]} {F g:ℂ → ℂ}
    {D:Tang.Mirror.Data n p F g}
lemma conditions (a:Accepted D B e N G T) (f:Floor n g (B.box e) (R d))
    (v:(makeArc e d G B).check n (T.prec e B) = true) :
    ArcError.Conditions n g (R (arcLow e d G B)) (R (arcHigh e B))
      (R (arcJ B)) (R (B.arc e)) ‖p.eval 0‖:=by
  rw [ArcSetup.check] at v
  obtain ⟨u,b,c,j⟩:=of_decide_eq_true v
  let V:=makeArc e d G B
  have I:=a.grid.band
  have t:=mul_le_mul_of_nonneg_left (sub_le_sub_left a.shield.guard 1)
    (Nat.cast_nonneg (α:=ℝ) n)
  exact ArcError.prepare D.S (lowerArc I D.S a.region a.initial f u)
    (upperArc I D.S a.region) a.region.angle.2 (arcJ_high B) (I.arcPrice B)
    (R_pos.mpr u) (V.peakLt b) (V.earlyLt I.high c)
    (t.trans_lt (V.lateGt I.high a.shield.hp j))
noncomputable def testArc (a:Accepted D B e N G T) (f:Floor n g (B.box e) (R d))
    (v:(makeArc e d G B).check n (T.prec e B) = true) :
    ArcError.Test n p F g (R (arcLow e d G B)) (R (arcHigh e B))
      (R (arcJ B)) (R (B.arc e)) ‖p.eval 0‖ :=
  ⟨D,conditions a f v,a.shield.pos,le_rfl⟩
end Tang.Parcel
end
section
namespace Tang.Parcel
open Tang.Path Tang.Mellin Tang.FP Tang.Pass Tang.Node Tang.Span Tang.Chord
open scoped ComplexConjugate
variable {n P C:ℕ} {r:ℝ}
lemma excessUp (hp:1 < P) (g:protect P ≤ r) :
    Mirror.excess r ≤ R (excessTop P) :=
  (sub_le_sub_right (one_div_le_one_div_of_le (pow_pos (protectPos hp) 2) (pow_le_pow_left₀ (protectPos hp).le g 2)) 1).trans (excessHigh hp)
lemma finiteUp (hi:8 ≤ n) (hp:1 < P) (a:0 < radiusLow P)
    (g:protect P ≤ r) (u:r ≤ 1) {x:ℝ} (p:0 ≤ x) (h:x ≤ R C) :
    ArcError.finite_cap n r x ≤ R (finiteTop n P C):=by
  have v:0 < n:=by omega
  have b:=(protectPos hp).trans_le g
  have k:=hadd R_M.ge (hquot R_M.ge ((lowRadius hp).trans g) a)
  have t:=(pow_le_pow_left₀ (by positivity) k (n-2)).trans (R_pu _ _)
  have low:((n:ℝ)-2)/(1+1/r) ≤ R ((n-2)*scaled 50000):=by
    have z:=(one_le_div b).mpr u
    have m:(8:ℝ) ≤ n:=by exact_mod_cast hi
    rw [FP.R_mul (n-2),Nat.cast_sub (by omega:2 ≤ n),hconstant]
    push_cast
    exact (div_le_div_of_nonneg_left (by linarith) (by norm_num:(0:ℝ) < 2)
      (by linarith:2 ≤ 1+1/r)).trans_eq (by ring)
  exact hadd low (hmul t (fracHigh (hmul (by norm_num [hconstant]) h p) v) (by positivity))
variable (V:ArcSetup)
lemma firstBound (hi:8 ≤ n) (hp:1 < P) (g:protect P ≤ r)
    (h:0 < V.floorDisk P) :
    ArcError.first_disk n (R V.A) r ≤ R (V.topFirst n P):=by
  have e:=hscale (4*n*(n-1)) (expAtOne hi)
  rw [Nat.cast_mul,Nat.cast_sub (by omega:1 ≤ n),Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat] at e
  exact hquot e (lmul ((lowRadius hp).trans g) (lsquare le_rfl)) h
lemma secondBound (hi:8 ≤ n) (hp:1 < P) (g:protect P ≤ r)
    (u:r ≤ 1) (h:0 < V.coreLo n P) :
    ArcError.second_disk n (R V.A) (R V.J) (R V.Q) r ≤ R (V.topLast n P):=by
  have m:(8:ℝ) ≤ n:=by exact_mod_cast hi
  have e:=mul_le_mul_of_nonneg_left (sub_le_sub_left g 1) (Nat.cast_nonneg (α:=ℝ) n)
  refine hquot ?_ ((V.safeDepth hi hp h).trans (sub_le_sub_left e _)) h
  rw [R_mul_M,Nat.cast_mul,Nat.cast_sub (by omega:1 ≤ n),Nat.cast_one]
  exact mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_right (by linarith) u) (Nat.cast_nonneg _)
end Tang.Parcel
end
section
namespace Tang.Parcel
open Tang.Path Tang.Mellin Tang.FP Tang.Pass Tang.Node Tang.Span Tang.Chord
open scoped ComplexConjugate
variable (V:ArcSetup) {n P:ℕ} {r:ℝ}
lemma aggregateBound (hi:8 ≤ n) (hp:1 < P) (g:protect P ≤ r) (u:r ≤ 1)
    (h:V.check n P = true) (k:V.errorCheck n P = true) :
    ArcError.aggregate n (R V.A) (R V.U) (R V.J) (R V.Q) r ≤
      R (V.aggregateTop n P):=by
  rw [ArcSetup.check] at h
  rw [ArcSetup.errorCheck] at k
  obtain ⟨a,b,_⟩:=of_decide_eq_true k
  have t:=(of_decide_eq_true h).2.2.2
  rw [ArcError.aggregate,ArcSetup.aggregateTop,maxR,minR,minR]
  refine max_le_max (min_le_min (firstBound V hi hp g b) (finiteUp hi hp a g u ?_ V.peak))
    (min_le_min (secondBound V hi hp g u t) (finiteUp hi hp a g u ?_ ?_))
  · exact add_nonneg (sq_nonneg _) (R_nonneg _)
  · exact add_nonneg (by norm_num) (R_nonneg _)
  exact hadd (by norm_num [hconstant]) le_rfl
lemma errorBound (hi:8 ≤ n) (hp:1 < P) (g:protect P ≤ r) (u:r ≤ 1)
    (h:V.check n P = true) (k:V.errorCheck n P = true) :
    ArcError.errorSize n (R V.A) (R V.U) (R V.J) (R V.Q) r ≤ R (V.errorTop n P):=by
  rw [ArcError.errorSize,mul_comm]
  exact hmul (aggregateBound V hi hp g u h k) (excessUp hp g)
    (Mirror.excess_nn ((protectPos hp).trans_le g) u)
lemma prices (hi:8 ≤ n) (hp:1 < P) (g:protect P ≤ r) (u:r ≤ 1)
    (h:V.check n P = true) (k:V.errorCheck n P = true) :
    ArcError.errorSize n (R V.A) (R V.U) (R V.J) (R V.Q) r < 1 ∧
    ArcError.relativeError n (R V.A) (R V.U) (R V.J) (R V.Q) r ≤
      R (V.relativeTop n P):=by
  have a:=errorBound V hi hp g u h k
  rw [ArcSetup.errorCheck] at k
  have t:=(of_decide_eq_true k).2.2
  have b:=hquot a (downSub R_M.le a t.le) (Nat.sub_pos_of_lt t)
  have d:=hquot R_M.ge (ladd R_M.le ((lowRadius hp).trans g)) (Nat.add_pos_left M_pos _)
  refine ⟨a.trans_lt (lt_unit t),?_⟩
  rw [ArcError.relativeError,Mirror.allowance,mul_comm]
  exact hmul b d (div_nonneg zero_le_one (add_nonneg zero_le_one ((protectPos hp).trans_le g).le))
end Tang.Parcel
end
section
namespace Tang.Parcel
open Tang.Path Tang.Mellin Tang.FP Tang.Pass Tang.Node Tang.Span Tang.Chord
open scoped ComplexConjugate
open Tang.ArcIntegral
noncomputable def first (e n:ℕ) (V:Stop) :=
  scaled 314160 + V.halfTerm e + Stop.extraTime n - V.botPrice e
noncomputable def second (e n:ℕ) (V:Stop) :=
  M + mu (betaCost n) (V.hi e + scaled 212000)
noncomputable def total (e n J E:ℕ) (V:Stop) :=
  mu (mu (first e n V) J + V.halfPrice e) (factorCost n) + mu (second e n V) E
variable (V:Stop) {e n:ℕ}
lemma feeUp (hi:8 ≤ n) (h:V.guard e = true) :
    π+V.last e*Real.exp (V.last e/2)*half (V.last e)+1.3/(n-1)-bottom (V.last e)
      ≤ R (first e n V):=by
  refine hsub (hadd (hadd ?_ (V.halfTermTop h)) (Stop.extraUp hi)) (V.bottomLow h)
  exact Real.pi_lt_d6.le.trans (by norm_num [hconstant])
lemma timeUp (hi:8 ≤ n) (h:V.guard e = true) :
    1+sigma n*ArcIntegral.beta n*(V.last e+2.12) ≤ R (second e n V) :=
  hadd R_M.ge (hmul (betaPrice hi)
    (hadd (V.timeRange h).2 (by norm_num [hconstant])) (by linarith [V.long h]))
lemma totalUp (hi:8 ≤ n) (h:V.guard e = true)
    (J:ℕ) {E:ℕ} {x:ℝ} (he:0 ≤ x) (u:x ≤ R E) :
    (singleSchedule (V.last e) (R J) (zero_lt_one.trans_le (V.long h)) (R_nonneg J)).result n x
      ≤ R (total e n J E V):=by
  rw [singleResult]
  exact hadd (hmul (hadd (hmul (feeUp V hi h) le_rfl (R_nonneg _)) (V.halfTop h))
    (factorHigh hi) (factor_pos hi).le) (hmul (timeUp V hi h) u he)
end Tang.Parcel
end
section
namespace Tang.Parcel
open Tang.Path Tang.Mellin Tang.FP Tang.Pass Tang.Node Tang.Span Tang.Chord
open scoped ComplexConjugate
noncomputable def paidOne (e n d G P C J:ℕ) (B:Tile) (V:Stop):Bool :=
  let Z:=makeArc e d G B
  Z.check n P && Z.errorCheck n P &&
    decide (total e n J (qu (Z.relativeTop n P) C) V < minEnergy B)
noncomputable def paid (e N d G P C J:ℕ) (B:Tile) (V:Stop):Bool :=
  (List.range (N-e+1)).all fun i => paidOne e (e+i) d G P C J B V
variable {e n N d G C J:ℕ} {B:Tile} {T:Panel} {V:Stop} {p:ℂ[X]} {F g:ℂ → ℂ}
    {D:Tang.Mirror.Data n p F g}
lemma energyLow (h:Here n g (B.box e)) (k:1/10^7 < kappa n g) :
    R (minEnergy B) ≤ kappa n g:=by
  rw [minEnergy,maxR,R_add]
  have a:R B.h ≤ kappa n g - angular n g:=h.charge.1
  have q:R B.q ≤ angular n g:=h.angle.1
  exact max_le (by linarith) (le_trans (by norm_num [R,M]) k.le)
theorem finish (a:Accepted D B e N G T) (f:Floor n g (B.box e) (R d))
    (w:V.guard e = true) (c:0 < C)
    (h:∀ s ∈ Ioc (0:ℝ) (V.last e),Bin.Reading n p F
      (R (B.arc e)) (R (T.beta e N G B)) ‖p.eval 0‖ (s/n) (R C) (R J))
    (k:1/10^7 < kappa n g) (good:paid e N d G (T.prec e B) C J B V = true):False:=by
  have I:=a.grid.band
  have i:n-e ∈ List.range (N-e+1):=List.mem_range.mpr (by have:=I.hi; omega)
  have v:=List.all_eq_true.mp good _ i
  rw [Nat.add_sub_of_le I.lo] at v
  simp only [paidOne,Bool.and_eq_true,decide_eq_true_eq] at v
  obtain ⟨⟨u,z⟩,x⟩:=v
  let S:=singleSchedule (V.last e) (R J) (zero_lt_one.trans_le (V.long w)) (R_nonneg J)
  have b:∀ t ∈ Ioc (0:ℝ) (V.last e),Bin.Reading n p F
      (R (B.arc e)) (R (T.beta e N G B)) ‖p.eval 0‖ (t/n) (R C) (S.value t):=by
    intro t ht
    unfold S
    rw [singleValue _ _ ht.1]
    exact h t ht
  let U:=testArc a f u
  obtain ⟨r,l⟩:=prices (makeArc e d G B) I.high a.shield.hp a.shield.guard a.shield.upper u z
  have y:=S.estimate U (V.long w) r a.beta (R_pos.mpr c) b
  have t:=hquot l (le_refl (R C)) c
  have g₀:=totalUp V I.high w J (div_nonneg (U.error_nonneg r) (R_nonneg C)) t
  exact (R_lt.mpr x).not_ge ((energyLow a.region k).trans (y.trans g₀))
end Tang.Parcel
end
end
end
section
open Set MeasureTheory MeasureTheory.Measure Metric Filter Topology Polynomial Erdos1044
open scoped Real
namespace Tang.FiniteRow
open Tang.Path Tang.Mellin Tang.FP Tang.Pass Tang.Node Tang.Span Tang.Chord
open scoped ComplexConjugate
noncomputable def lengthChord (e b:ℕ):=2*e*Real.sinh (coord b/2)
noncomputable def endpoint (e n b:ℕ):=curve n (lengthChord e b)
noncomputable def chordUp (e b:ℕ):=2*e*halfSinHi b
noncomputable def limitSq (e b:ℕ):=upSq (chordUp e b)
noncomputable def speedUp (b:ℕ):=qu b Node.base
variable {e n N b:ℕ}
lemma lengthNN (e:ℕ) (hb:Node.base ≤ b):0 ≤ lengthChord e b :=
  mul_nonneg (by positivity) (Real.sinh_nonneg_iff.mpr
    (div_nonneg (coord_nonneg hb) zero_le_two))
lemma halfSinUp (hb:Node.base ≤ b):Real.sinh (coord b/2) ≤ R (halfSinHi b):=by
  rcases hb.eq_or_lt with rfl|h
  · rw [baseZero,zero_div,Real.sinh_zero]
    exact R_nonneg _
  exact halfSinHigh h
lemma chordBound (e:ℕ) (hb:Node.base ≤ b) :
    lengthChord e b ≤ R (chordUp e b):=htwiceN e (halfSinUp hb)
lemma squareBound (e:ℕ) (hb:Node.base ≤ b) :
    lengthChord e b ^ 2 ≤ R (limitSq e b):=hsquare (chordBound e hb) (lengthNN e hb)
lemma lengthArc (p:0 < (e:ℝ)) (b:ℕ) :
    arc e (lengthChord e b) = coord b/2:=by
  rw [arc,lengthChord,mul_div_cancel_left₀ _ (by positivity:2*(e:ℝ) ≠ 0),Real.arsinh_sinh]
lemma endpointZero (e n:ℕ):endpoint e n Node.base = 0:=by
  rw [endpoint,lengthChord,baseZero,zero_div,Real.sinh_zero,mul_zero,curveZero]
namespace Window
variable (I:Band e n N) (hb:Node.base ≤ b)
include I hb
lemma height:endpoint e n b ≤ coord b:=by
  have h:=arcAnti I.pos I.l (lengthNN e hb)
  rw [lengthArc I.pos] at h
  rw [endpoint,curve]
  linarith
lemma span:e * coord b ≤ n * endpoint e n b:=by
  have h:=arcMono I.pos I.l (lengthNN e hb)
  rw [lengthArc I.pos] at h
  rw [endpoint,curve]
  linarith
lemma pos:0 ≤ endpoint e n b:=curveNonneg I.np (lengthNN e hb)
lemma gap:2*(n:ℝ)^2*(Real.cosh (endpoint e n b)-1) ≤ R (limitSq e b):=by
  have p:=I.np
  rw [endpoint,curveGap p,mul_div_cancel₀ _ (by positivity:2*(n:ℝ)^2 ≠ 0)]
  exact squareBound e hb
lemma full:Real.cosh (endpoint e n b) ≤ R (Node.cosHi b) :=
  (Bin.cosh_mono (pos I hb) (height I hb)).trans (cosUpper hb)
lemma half:Real.cosh (endpoint e n b/2) ≤ R (halfCosHi b) :=
  (Bin.cosh_mono (div_nonneg (pos I hb) zero_le_two)
    (div_le_div_of_nonneg_right (height I hb) zero_le_two)).trans (halfUpper hb)
lemma sine:n * Real.sinh (endpoint e n b) ≤ R (mu (chordUp e b) (halfCosHi b)):=by
  rw [endpoint,curveSinh I.np]
  have h:=half I hb
  rw [endpoint,curveHalf] at h
  exact hmul (chordBound e hb) h (Real.cosh_pos _).le
lemma speed:stretch n (lengthChord e b) ≤ R (speedUp b):=by
  have h:=stretchAnti I.pos I.l (lengthNN e hb)
  rw [stretch,stretch,lengthArc I.pos] at h
  refine h.trans (le_trans (le_of_eq ?_) (qu_nat _ base_pos))
  rcases hb.eq_or_lt with w|w
  · rw [← w,baseZero,zero_div,Real.exp_zero,div_self base_real.ne']
  exact expHalf w
end Window
end Tang.FiniteRow
namespace Tang.FiniteRow
open Tang.Path Tang.Mellin Tang.FP Tang.Pass Tang.Node Tang.Span Tang.Chord
open scoped ComplexConjugate
open Tang.Mirror
noncomputable def edgeFee (e q b:ℕ) :=
  let a:=mu q (speedUp b)
  mu a (2*chordUp e b + a)
noncomputable def spread (N q b:ℕ) (z:Coord) :=
  min (4*(N^2*M)) (mu (z.edge q) (upSq (speedUp b)))
variable {e n N b:ℕ} {z:Coord}
lemma spreadBound (h:Frame e n N z) (hb:Node.base ≤ b) (q:ℕ) :
    Bin.ceiling n (R q) (z.X n) 0 (endpoint e n b) ≤ angle n (spread N q b z):=by
  have a:=h.I.np
  have p:=h.edgeBound (R_nonneg q) le_rfl
  have u:=Window.speed h.I hb
  have v:=hsquare u (stretchPos _ _).le
  have w:=hmul p v (sq_nonneg _)
  rw [Bin.ceiling,Chord.angle,spread,minR,div_eq_mul_inv (min _ _),min_mul_of_nonneg _ _ (inv_nonneg.mpr (sq_nonneg (n:ℝ))),← div_eq_mul_inv,← div_eq_mul_inv]
  refine min_le_min ?_ ?_
  · rw [R_mul 4,rNatPow,Nat.cast_ofNat,le_div_iff₀ (sq_pos_of_pos a)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ a.le h.I.u 2) (by norm_num)
  have k:=stretchPos n (lengthChord e b)
  refine le_trans (le_of_eq ?_) (div_le_div_of_nonneg_right w (sq_nonneg _))
  rw [neg_zero,Real.exp_zero,endpoint,expArc]
  have t:=Real.exp_pos (-z.X n)
  field_simp
lemma edgeBound (I:Band e n N) (hb:Node.base ≤ b) (q:ℕ) :
    angleBudget n (R q) (endpoint e n b) 0 ≤ angle n (edgeFee e q b):=by
  have a:=I.np
  have p:=stretchPos n (lengthChord e b)
  have k:=hmul (le_refl (R q)) (Window.speed I hb) p.le
  have h:=hmul k (hadd (htwice (chordBound e hb)) k)
    (add_nonneg (mul_nonneg zero_le_two (lengthNN e hb)) (mul_nonneg (R_nonneg _) p.le))
  rw [angleBudget,Chord.angle,neg_zero,Real.exp_zero,mul_one]
  refine (min_le_right _ _).trans (le_trans (le_of_eq ?_)
    (div_le_div_of_nonneg_right h (sq_nonneg (n:ℝ))))
  have v:n*(1-Real.exp (-endpoint e n b)) = lengthChord e b/stretch n (lengthChord e b) :=
    curveRadius a _
  rw [v,endpoint,expArc]
  field_simp
lemma scaledAngle (I:Band e n N) {q Z:ℕ} {x:ℝ}
    (a:angleBudget n (R q) x 0 ≤ angle n Z)
    (k:angleHigh e Z < scaled 390000) :
    n * Bin.fromZero n (R q) x ≤ R (Chord.swing e Z):=by
  have v:=(Scale.angleBound I Z).trans_lt (ltAngle k)
  refine le_trans (mul_le_mul_of_nonneg_left ?_ I.np.le) (Scale.swingBound I k)
  rw [Bin.fromZero,PairInterp.absangle,ite_eq_left (a.trans_lt v),PairInterp.absangle,ite_eq_left v]
  exact Real.sqrt_le_sqrt ((div_le_div_iff₀ (by linarith) (by linarith)).mpr (by linarith))
lemma windowAngle (I:Band e n N) {q:ℕ} (hb:Node.base ≤ b)
    (k:angleHigh e (edgeFee e q b) < scaled 390000) :
    n*Bin.fromZero n (R q) (endpoint e n b) ≤ R (Chord.swing e (edgeFee e q b)) :=
  scaledAngle I (edgeBound I hb q) k
end Tang.FiniteRow
namespace Tang.FiniteRow
open Tang.Path Tang.Mellin Tang.FP Tang.Pass Tang.Node Tang.Span Tang.Chord
open scoped ComplexConjugate
noncomputable def sumTilt (e N q b:ℕ) (l:List Sample) (z:Coord) :=
  tiltRest N (limitSq e b) (spread N q b) l z
structure SpanOk {e n N:ℕ} {l:List Sample} (D:Layer e n N l) (b:ℕ):Prop where
  base:Node.base ≤ b
  first:limitSq e b < D.pivot.dist
variable {e n N b:ℕ} {l:List Sample} {D:Layer e n N l}
noncomputable def tiltAt (D:Layer e n N l) (q b:ℕ) (i:Fin (n/2)) :=
  Bin.tiltSum D.X (endpoint e n b) (D.angles (spread N q b)) i
namespace SpanOk
variable (h:SpanOk D b)
include h
lemma price (i:Fin (n/2)):limitSq e b < (D.get i).z.dist:=by
  rcases eq_or_ne i D.start with rfl|g
  · exact h.first
  exact h.first.trans (D.pivotOrd i g)
lemma above (i:Fin (n/2)):endpoint e n b < D.X i:=by
  by_contra! k
  have a:=Bin.cosh_mono (D.pos i).le k
  have w:=mul_le_mul_of_nonneg_left (sub_le_sub_right a 1)
    (by positivity:0 ≤ 2*(n:ℝ)^2)
  have y:=w.trans (Window.gap D.band h.base)
  exact (R_lt.mpr (h.price i)).not_ge ((D.frame i).gapEq.ge.trans y)
lemma nonnegative (q:ℕ) (i:Fin (n/2)):0 ≤ tiltAt D q b i :=
  Bin.tilt_nonneg (Window.pos D.band h.base) h.above _ _
lemma upper (q:ℕ) (i:Fin (n/2)) :
    tiltAt D q b i ≤ n*R (sumTilt e N q b l (D.get i).z) :=
  D.tiltPrice _ i (Window.gap D.band h.base) (fun j _ => h.price j)
lemma ceiling (q:ℕ) (i:Fin (n/2)) :
    Bin.ceiling n (R q) (D.X i) 0 (endpoint e n b) ≤ D.angles (spread N q b) i :=
  spreadBound (D.frame i) h.base q
end SpanOk
end Tang.FiniteRow
namespace Tang.FiniteRow
open Tang.Path Tang.Mellin Tang.FP Tang.Pass Tang.Node Tang.Span Tang.Chord
open scoped ComplexConjugate
noncomputable def evenFee (N b Z T:ℕ):=mu (mu T (Node.cosHi b)) (tiltRoot N Z)
noncomputable def oddFee (b Z T:ℕ):=mu (mu T (halfCosHi b)) (su2 Z)
noncomputable def thin (e:ℕ) (z:Coord):=z.tick/(2*e)+1
noncomputable def wideFee (b T:ℕ) (z:Coord):=mu (mu T (halfCosHi b)) z.tick
structure LocalBound (e n N b T:ℕ) (u:ℝ):Prop where
  band:Band e n N
  base:Node.base ≤ b
  nn:0 ≤ u
  cap:u ≤ n*R T
variable {e n N b T:ℕ} {u:ℝ} {z:Coord}
namespace LocalBound
variable (H:LocalBound e n N b T u)
include H
lemma unit:u/n ≤ R T:=by
  rw [div_le_iff₀ H.band.np,mul_comm]
  exact H.cap
lemma even (Z:ℕ) :
    u * Real.cosh (endpoint e n b) * min 1 (Real.sqrt (Chord.angle n Z)) ≤
      R (evenFee N b Z T):=by
  have p:=H.band.np
  have k:=hmul H.unit (Window.full H.band H.base) (Real.cosh_pos _).le
  refine le_trans (le_of_eq ?_) (hmul k (Scale.tiltBound H.band Z)
    (mul_nonneg p.le (le_min zero_le_one (Real.sqrt_nonneg _))))
  field_simp
lemma odd (Z:ℕ) :
    2*u * Real.cosh (endpoint e n b/2) * (Real.sqrt (Chord.angle n Z)/2) ≤
      R (oddFee b Z T):=by
  have p:=H.band.np
  have k:=hmul H.unit (Window.half H.band H.base) (Real.cosh_pos _).le
  refine le_trans (le_of_eq ?_) (hmul k (Scale.sqrtBound p Z)
    (mul_nonneg p.le (Real.sqrt_nonneg _)))
  field_simp
lemma wide (f:Frame e n N z) :
    (2*u*Real.cosh (endpoint e n b/2))*Real.sinh (z.X n/2) ≤ R (wideFee b T z):=by
  have p:=H.band.np
  have k:=hmul H.unit (Window.half H.band H.base) (Real.cosh_pos _).le
  refine le_trans (le_of_eq ?_) (hmul k z.tickVal.ge f.tp.le)
  rw [Coord.X,curveHalf,arcSinh]
  field_simp
lemma narrow (f:Frame e n N z):Real.sinh (z.X n/2) ≤ R (thin e z):=by
  have r:=fracHigh z.tickVal.ge (mul_pos (by decide:0 < 2) H.band.low)
  rw [Nat.cast_mul,Nat.cast_ofNat] at r
  rw [Coord.X,curveHalf,arcSinh]
  exact (div_le_div_of_nonneg_left f.tp.le (mul_pos zero_lt_two H.band.pos)
    (mul_le_mul_of_nonneg_left H.band.l zero_le_two)).trans r
lemma evenImag (f:Frame e n N z) :
    u*Real.sinh (z.X n)/Real.cosh (arc n z.t) ≤ R (mu T z.tick):=by
  have p:=H.band.np
  have q:=Real.cosh_pos (arc n z.t)
  refine le_trans (le_of_eq ?_) (hmul H.unit z.tickVal.ge f.tp.le)
  field_simp
  linear_combination u*f.sinh
end LocalBound
end Tang.FiniteRow
namespace Tang.FiniteRow
open Tang.Path Tang.Mellin Tang.FP Tang.Pass Tang.Node Tang.Span Tang.Chord
open scoped ComplexConjugate
noncomputable def evenSquare (N b Z T:ℕ) (z:Coord) :=
  upSq (qu (M+evenFee N b Z T) z.cosLo) + upSq (mu T z.tick)
noncomputable def oddSquare (e b Z T:ℕ) (z:Coord) :=
  upSq (qu (M+oddFee b Z T) z.cosLo) +
  (upSq (qu (thin e z) z.cosLo) + upSq (qu (wideFee b T z) z.cosLo))
noncomputable def capCharge (e N b Z T:ℕ) (z:Coord) :=
  su2 (max (evenSquare N b Z T z) (oddSquare e b Z T z))
variable {e n N b T:ℕ} {u:ℝ} {z:Coord}
lemma normalizedSquare {x:ℝ} {A:ℕ} (f:Frame e n N z) (p:0 ≤ x)
    (h:x ≤ R A):(x/Real.cosh (arc n z.t))^2 ≤ R (upSq (qu A z.cosLo)) :=
  hsquare (hquot h f.cosLow (M_pos.trans_le f.cosMin))
    (div_nonneg p (Real.cosh_pos _).le)
lemma doubleSquare {a b c d:ℝ} {x y z:ℕ} (h:0 < d)
    (p:(a/d)^2 ≤ R x) (u:(b/d)^2 ≤ R y) (v:(c*b/d)^2 ≤ R z) :
    (Real.sqrt (a^2+(1+c^2)*b^2)/d)^2 ≤ R (x+(y+z)):=by
  rw [div_pow,Real.sq_sqrt (by positivity)]
  refine le_trans (le_of_eq ?_) (hadd p (hadd u v))
  field_simp
lemma singleSquare {a b c:ℝ} {x y:ℕ}
    (p:(a/c)^2 ≤ R x) (u:(b/c)^2 ≤ R y) :
    (Real.sqrt (a^2+b^2)/c)^2 ≤ R (x+y):=by
  rw [div_pow,Real.sq_sqrt (by positivity),add_div,← div_pow,← div_pow]
  exact hadd p u
lemma LocalBound.capPrice (H:LocalBound e n N b T u) (f:Frame e n N z) (Z:ℕ) :
    PairInterp.cap n (z.X n) (endpoint e n b) (Chord.angle n Z) u /
      Real.cosh (arc n z.t) ≤ R (capCharge e N b Z T z):=by
  refine le_trans ?_ (R_su2 _)
  apply Real.le_sqrt_of_sq_le
  rw [maxR,PairInterp.cap]
  have p:=H.nn
  split
  · refine le_trans ?_ (le_max_left _ _)
    refine singleSquare (normalizedSquare f (by positivity) (hadd R_M.ge (H.even Z)))
      (hsquare (H.evenImag f) ?_)
    exact div_nonneg (mul_nonneg p (Real.sinh_pos_iff.mpr f.xp).le) (Real.cosh_pos _).le
  refine le_trans ?_ (le_max_right _ _)
  have w:=Real.sinh_nonneg_iff.mpr (div_nonneg f.xp.le zero_le_two)
  exact doubleSquare (Real.cosh_pos _)
    (normalizedSquare f (by positivity) (hadd R_M.ge (H.odd Z)))
    (normalizedSquare f w (H.narrow f))
    (normalizedSquare f (mul_nonneg (by positivity) w) (H.wide f))
end Tang.FiniteRow
namespace Tang.FiniteRow
open Tang.Path Tang.Mellin Tang.FP Tang.Pass Tang.Node Tang.Span Tang.Chord
open scoped ComplexConjugate
noncomputable def rawSquare (e b Z:ℕ) (z:Coord) :=
  upSq z.dist + mu (2*(mu z.dist (Node.cosHi b) + limitSq e b)+Z) Z
noncomputable def factor (e b Z:ℕ) (z:Coord) :=
  max M (qu (su2 (rawSquare e b Z z)) z.dist)
noncomputable def enlarge (e n b Z:ℕ) (z:Coord) :=
  Real.sqrt (Bin.square (z.X n) 0 (endpoint e n b) (Chord.angle n Z)) /
    (Real.cosh (z.X n)-1)
variable {e n N b:ℕ} {z:Coord}
lemma squareEq (f:Frame e n N z) (b Z:ℕ) :
    (2*(n:ℝ)^2)^2 * Bin.square (z.X n) 0 (endpoint e n b) (Chord.angle n Z) =
    (z.t^2)^2 + (2*(z.t^2*Real.cosh (endpoint e n b)+lengthChord e b^2)+R Z)*R Z:=by
  have p:=f.I.np
  have y:Real.cosh (z.X n)*Real.cosh (endpoint e n b)-1 =
      (z.t^2*Real.cosh (endpoint e n b)+lengthChord e b^2)/(2*(n:ℝ)^2):=by
    have g:Real.cosh (endpoint e n b)-1 = lengthChord e b^2/(2*(n:ℝ)^2) :=
      curveGap p _
    rw [add_div,mul_div_right_comm,← f.gap,← g]
    ring
  rw [Bin.square,Real.cosh_zero,f.gap,y,Chord.angle]
  field_simp
  ring
lemma squarePrice (f:Frame e n N z) (hb:Node.base ≤ b) (Z:ℕ) :
    (2*(n:ℝ)^2)^2 * Bin.square (z.X n) 0 (endpoint e n b) (Chord.angle n Z) ≤
      R (rawSquare e b Z z):=by
  rw [squareEq f]
  exact hadd (hsquare z.distVal.ge (sq_nonneg _))
    (hmul (hadd (htwice (hadd (hmul z.distVal.ge (Window.full f.I hb) (Real.cosh_pos _).le)
      (squareBound e hb))) le_rfl) le_rfl (R_nonneg _))
lemma enlargeNN (e n b Z:ℕ) (z:Coord):0 ≤ enlarge e n b Z z :=
  div_nonneg (Real.sqrt_nonneg _) (sub_nonneg.mpr (Real.one_le_cosh _))
lemma enlargePrice (f:Frame e n N z) (hb:Node.base ≤ b) (Z:ℕ) :
    enlarge e n b Z z ≤ R (factor e b Z z):=by
  have p:=f.I.np
  have t:=f.tp
  have y:=hsqrt (squarePrice f hb Z)
  rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (by positivity:0 ≤ 2*(n:ℝ)^2)] at y
  refine le_trans (le_of_eq ?_) ((hquot y z.distVal.le f.distPos).trans
    (R_le.mpr (le_max_right M _)))
  rw [enlarge,f.gap]
  field_simp
end Tang.FiniteRow
namespace Tang.FiniteRow
open Tang.Path Tang.Mellin Tang.FP Tang.Pass Tang.Node Tang.Span Tang.Chord
open scoped ComplexConjugate
noncomputable def productFee (e N q b:ℕ) (l:List Sample) :=
  roundProd (fun s => factor e b (spread N q b s.z) s.z) l
noncomputable def otherFee (e N q b:ℕ) (l:List Sample) (z:Coord) :=
  qu (productFee e N q b l) (factor e b (spread N q b z) z)
variable {e n N b:ℕ} {z:Coord} {l:List Sample}
noncomputable def other (D:Layer e n N l) (q b:ℕ) (j:Fin (n/2)) :=
  ∏ i ∈ Finset.univ.erase j,enlarge e n b (spread N q b (D.get i).z) (D.get i).z
lemma otherPrice (D:Layer e n N l) (hb:Node.base ≤ b) (q:ℕ) (j:Fin (n/2)) :
    other D q b j ≤ R (otherFee e N q b l (D.get j).z):=by
  let f (s:Sample):=factor e b (spread N q b s.z) s.z
  have h:∀ s,M ≤ f s:=fun s => le_max_left _ _
  have t:∏ i,R (f (D.get i)) ≤ R (productFee e N q b l) :=
    shortProduct l D.count f (fun _ => R_nonneg _) (fun _ => le_rfl) h
  have k:=M_pos.trans_le (h (D.get j))
  refine (Finset.prod_le_prod₀ (fun i _ => enlargeNN _ _ _ _ _)
    (fun i _ => enlargePrice (D.frame i) hb _)).trans ?_
  refine le_trans ?_ (R_qu _ k)
  rw [le_div_iff₀ (R_pos.mpr k)]
  exact (Finset.prod_erase_mul _ (fun i => R (f (D.get i))) (Finset.mem_univ j)).le.trans t
lemma quotientEq (f:Frame e n N z) (b Z:ℕ) (x:ℝ) :
    Real.sqrt (Bin.square (z.X n) 0 (endpoint e n b) (Chord.angle n Z)) /
      |Real.cosh (z.X n)-x| =
      (Real.cosh (z.X n)-1)/|Real.cosh (z.X n)-x| * enlarge e n b Z z:=by
  have p:=f.I.np
  have t:=f.tp
  have k:0 < Real.cosh (z.X n)-1:=by rw [f.gap];positivity
  rw [enlarge,div_mul_div_comm,mul_comm (Real.cosh (z.X n)-1),
    mul_div_mul_right _ _ k.ne']
lemma productEq (D:Layer e n N l) (b q:ℕ) (j:Fin (n/2)) :
    Bin.row D.X 0 (endpoint e n b) (D.angles (spread N q b)) j =
    Zoom.separation D.X j * other D q b j:=by
  rw [Bin.row,Zoom.separation,other,← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => quotientEq (D.frame i) b _ _
lemma rowEq (D:Layer e n N l) (b q:ℕ) (j:Fin (n/2)) (x:ℝ) :
    Bin.weight n D.X 0 (endpoint e n b) (D.angles (spread N q b)) j * x =
      other D q b j * ((PairInterp.cap n (D.X j) (endpoint e n b)
        (D.angles (spread N q b) j) (tiltAt D q b j) / Real.cosh (arc n (D.get j).z.t))
          * (D.weight j*x)):=by
  rw [Bin.weight,productEq,Layer.weight,tiltAt,
    show n*Real.sinh (D.X j)=(D.get j).z.t*Real.cosh (arc n (D.get j).z.t) from
      (D.frame j).sinh]
  simp only [div_eq_mul_inv,mul_inv]
  ring
end Tang.FiniteRow
namespace Tang.FiniteRow
open Tang.Path Tang.Mellin Tang.FP Tang.Pass Tang.Node Tang.Span Tang.Chord
open scoped ComplexConjugate
noncomputable def term (e N P q b a j:ℕ) (V:Climb) (B:Tile) (l:List Sample) (s:Sample) :=
  let z:=s.z
  let t:=sumTilt e N q b l z
  let Z:=spread N q b z
  let y:=amount e N P V B l s (choose j a s)
  mu (otherFee e N q b l z) (mu (capCharge e N b Z t z) y)
noncomputable def total (e N P q b a j:ℕ) (V:Climb) (B:Tile) (l:List Sample) :=
  chargeSum (term e N P q b a j V B l) l
variable {e n N P b a:ℕ} {l:List Sample} {z:Coord} {B:Tile} {V:Climb} {r τ:ℝ}
  {D:Layer e n N l}
lemma SpanOk.localBound (h:SpanOk D b) (q:ℕ) (j:Fin (n/2)) :
    LocalBound e n N b (sumTilt e N q b l (D.get j).z) (tiltAt D q b j) :=
  ⟨D.band,h.base,h.nonnegative q j,h.upper q j⟩
lemma totalBound (H:Shield e n N V B P r) (g:∀ i,(D.get i).z.safe N P = true)
    (h:SpanOk D b) (q:ℕ) (j:Fin (n/2)) (p:0 ≤ τ) (a₀:τ ≤ R a) :
    Bin.price n r D.X 0 (endpoint e n b) D.times (D.angles (spread N q b)) j τ ≤
      R (total e N P q b a (D.get j).z.c V B l):=by
  refine shortUpper l D.count (term e N P q b a (D.get j).z.c V B l) ?_
  intro i
  rw [rowEq D b q]
  have v:0 ≤ (if i=j then τ else 1):=by split <;> first | assumption | exact zero_le_one
  have t:=mul_nonneg (D.nonneg i) (D.priceNonneg H i (g i) v)
  have k:=D.amountBound H i (g i) (D.chosen i j a₀)
  have m:=(h.localBound q i).capPrice (D.frame i) (spread N q b (D.get i).z)
  exact hmul (otherPrice D h.base q i) (hmul m k t)
    (mul_nonneg (div_nonneg (capNN _ _ _ _ _) (Real.cosh_pos _).le) t)
end Tang.FiniteRow
namespace Tang.FiniteRow
open Tang.Path Tang.Mellin Tang.FP Tang.Pass Tang.Node Tang.Span Tang.Chord
open scoped ComplexConjugate
open Tang.PairInterp
noncomputable def chiFee (e b T:ℕ) :=
  upSq (mu T (mu (chordUp e b) (halfCosHi b)))/2+1
noncomputable def chiMin (e b T:ℕ):=M-chiFee e b T
noncomputable def evenRe (e N b Z T:ℕ) :=
  md (chiMin e b T) (smallCos (angleHigh e Z)) - evenFee N b Z T
noncomputable def oddRe (e b Z T:ℕ) :=
  md (qd (chiMin e b T) (halfCosHi b)) (smallRoot (angleHigh e Z)) - oddFee b Z T
noncomputable def lowRe (e N b Z T:ℕ):=min (evenRe e N b Z T) (oddRe e b Z T)
variable {e n N b T Z:ℕ} {u:ℝ}
namespace LocalBound
variable (H:LocalBound e n N b T u)
include H
lemma chiPrice (h:chiFee e b T ≤ M) :
    R (chiMin e b T) ≤ chi (endpoint e n b) u:=by
  have p:=Real.sinh_nonneg_iff.mpr (Window.pos H.band H.base)
  have a:=mul_le_mul_of_nonneg_left H.cap p
  rw [mul_comm _ (n*R T),mul_comm (n:ℝ),mul_assoc] at a
  have k:=hmul (le_refl (R T)) (Window.sine H.band H.base)
    (mul_nonneg H.band.np.le p)
  exact downSub R_M.le (halfHigh (hsquare (a.trans k) (mul_nonneg p H.nn))) h
lemma angleSmall (h:angleHigh e Z ≤ 2*M):Chord.angle n Z ≤ 2 :=
  (Scale.angleBound H.band Z).trans (twoLow h)
lemma realLow (h:chiFee e b T ≤ M) (u₀:angleHigh e Z ≤ 2*M)
    (v:0 < lowRe e N b Z T) :
    R (lowRe e N b Z T) ≤ floorRe n (endpoint e n b) (Chord.angle n Z) u:=by
  have k:=H.chiPrice h
  have t:=Scale.angleBound H.band Z
  have w:=lt_min_iff.mp v
  rw [floorRe,lowRe,minR]
  split
  · refine min_le_of_left_le (downSub (lmul k ?_) (H.even Z) (Nat.sub_pos_iff_lt.mp w.1).le)
    exact (smallCosLow u₀).trans (sub_le_sub_left
      (div_le_div_of_nonneg_right t zero_le_two) _)
  refine min_le_of_right_le (downSub (lmul (lquot k (Window.half H.band H.base)
    (Real.cosh_pos _)) ?_) (H.odd Z) (Nat.sub_pos_iff_lt.mp w.2).le)
  exact (smallRootLow u₀).trans (Real.sqrt_le_sqrt
    (sub_le_sub_left (div_le_div_of_nonneg_right t (by norm_num)) _))
end LocalBound
end Tang.FiniteRow
namespace Tang.FiniteRow
open Tang.Path Tang.Mellin Tang.FP Tang.Pass Tang.Node Tang.Span Tang.Chord
open scoped ComplexConjugate
open Tang.PairInterp
noncomputable def oddIm (e b Z T:ℕ) (z:Coord) :=
  let t:=su2 Z/(4*e^2)+1 + mu T (halfCosHi b)
  qu (mu t z.tick) z.cosLo
noncomputable def highIm (e b Z T:ℕ) (z:Coord):=max (mu T z.axisTop) (oddIm e b Z T z)
noncomputable def argument (e N b Z T:ℕ) (z:Coord):=qu (highIm e b Z T z) (lowRe e N b Z T)
variable {e n N b T Z:ℕ} {u:ℝ} {z:Coord}
namespace LocalBound
variable (H:LocalBound e n N b T u)
include H
lemma oddTop (f:Frame e n N z) (Z:ℕ) :
    (Real.sqrt (Chord.angle n Z)/2+2*u*Real.cosh (endpoint e n b/2))*
      Real.sinh (z.X n/2)/Real.cosh (z.X n/2) ≤ R (oddIm e b Z T z):=by
  have p:=H.band.np
  have t:=fracHigh (R_su2 Z) (mul_pos (by decide:0 < 4) (pow_pos H.band.low 2))
  rw [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow] at t
  have a:=(div_le_div_of_nonneg_left (Real.sqrt_nonneg (R Z))
    (mul_pos (by norm_num:(0:ℝ) < 4) (sq_pos_of_pos H.band.pos))
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ H.band.pos.le H.band.l 2) (by norm_num))).trans t
  have v:=hadd a (hmul H.unit (Window.half H.band H.base) (Real.cosh_pos _).le)
  refine le_trans (le_of_eq ?_) (hquot (hmul v z.tickVal.ge f.tp.le) f.cosLow
    (M_pos.trans_le f.cosMin))
  have k:=Real.cosh_pos (arc n z.t)
  rw [Coord.X,curveHalf,arcSinh,← Scale.sqrtEq p Z]
  field_simp
  ring
lemma imagPrice (f:Frame e n N z) (Z:ℕ) :
    ceilIm n (z.X n) (endpoint e n b) (Chord.angle n Z) u ≤ R (highIm e b Z T z):=by
  rw [highIm,maxR,ceilIm]
  split
  · have k:=Real.sinh_nonneg_iff.mpr f.xp.le
    have a:=(mul_le_mul_of_nonneg_right H.cap k)
    rw [mul_comm (n:ℝ),mul_assoc] at a
    exact le_max_of_le_left (a.trans
      (hmul le_rfl f.axisBound (mul_nonneg f.I.np.le k)))
  exact le_max_of_le_right (H.oddTop f Z)
lemma argPrice (f:Frame e n N z) (h:chiFee e b T ≤ M) (u₀:angleHigh e Z ≤ 2*M)
    (v:0 < lowRe e N b Z T) :
    ceilIm n (z.X n) (endpoint e n b) (Chord.angle n Z) u /
      floorRe n (endpoint e n b) (Chord.angle n Z) u ≤ R (argument e N b Z T z) :=
  hquot (H.imagPrice f Z) (H.realLow h u₀ v) v
end LocalBound
end Tang.FiniteRow
namespace Tang.FiniteRow
open Tang.Path Tang.Mellin Tang.FP Tang.Pass Tang.Node Tang.Span Tang.Chord
open scoped ComplexConjugate
open Tang.PairInterp Tang.Mirror
noncomputable def chooseSign (e N q b:ℕ) (l:List Sample) (z:Coord):Bool :=
  let T:=sumTilt e N q b l z
  let Z:=spread N q b z
  let X:=z.edge q
  let Y:=edgeFee e q b
  decide (angleHigh e X < scaled 390000 ∧ angleHigh e Y < scaled 390000 ∧
    Chord.swing e X+Chord.swing e Y ≤ e*scaled 157079 ∧
    angleHigh e Z ≤ 2*M ∧ chiFee e b T ≤ M ∧ 0 < lowRe e N b Z T)
noncomputable def fees (e N q A b:ℕ) (l:List Sample) (z:Coord) :=
  let T:=sumTilt e N q b l z
  let Z:=spread N q b z
  A+Chord.swing e (z.edge q)+phaseDrift q N l z+argument e N b Z T z
noncomputable def signFee (e N q A b:ℕ) (l:List Sample) (z:Coord) :=
  if chooseSign e N q b l z then lossCap (fees e N q A b l z) else M
variable {e n N b q:ℕ} {l:List Sample} {D:Layer e n N l}
lemma phaseGap (I:Band e n N) {x y:ℝ} {a c:ℕ}
    (p:0 ≤ x) (u:n*x ≤ R a) (v:n*y ≤ R c) (h:a+c ≤ e*scaled 157079) :
    x+y ≤ π/2 ∧ y < π/2:=by
  have k:=(hadd u v).trans (R_le.mpr h)
  rw [← mul_add,R_mul] at k
  have s:R (scaled 157079) < π/2:=by
    rw [hconstant];push_cast;linarith [Real.pi_gt_d6]
  have w:=k.trans_lt (mul_lt_mul_of_le_of_lt_of_nonneg_of_pos I.l s
    (R_nonneg _) I.np)
  have a:=lt_of_mul_lt_mul_left w I.np.le
  exact ⟨a.le,by linarith⟩
namespace SpanOk
variable (h:SpanOk D b)
include h
lemma signedTest (A:ℕ) (u:chooseSign e N q b l D.pivot = true) :
    Bin.Approved n (R q) (R A) D.X (endpoint e n b) (D.angles (spread N q b))
      (D.angles (twists q D.pivot)) D.start (loss (R (fees e N q A b l D.pivot))):=by
  rw [chooseSign] at u
  obtain ⟨a,c,t,l₀,m,p⟩:=of_decide_eq_true u
  have x:=scaledAngle D.band (D.pivotAngle (R_nonneg q) le_rfl) a
  have y:=windowAngle D.band h.base c
  have w:=phaseGap D.band (Bin.absangle_pos _) x y t
  have K:=h.localBound q D.start
  have v:=K.realLow m l₀ p
  have j:=K.argPrice (D.frame D.start) m l₀ p
  refine ⟨⟨Or.inr ⟨?_,K.angleSmall l₀,?_,?_,_,?_,rfl⟩,Or.inr w.1⟩,Or.inr w.2⟩
  · exact (R_nonneg _).trans (K.chiPrice m)
  · simp only [Mirror.axis,Complex.ofReal_im,sub_zero,abs_zero]
    exact Real.pi_pos.le
  · exact (R_pos.mpr p).trans_le v
  exact hadd (hadd (hadd (le_refl (R A)) x) (D.shiftPrice q)) j
lemma approved (q A:ℕ) :
    ∃ τ,Bin.Approved n (R q) (R A) D.X (endpoint e n b) (D.angles (spread N q b))
      (D.angles (twists q D.pivot)) D.start τ ∧ τ ≤ R (signFee e N q A b l D.pivot):=by
  rw [signFee]
  split
  · next z => exact ⟨_,h.signedTest A z,lossHigh le_rfl⟩
  exact ⟨1,Bin.ticket_one _ _ _ _ _ _ _ _,R_M.ge⟩
end SpanOk
end Tang.FiniteRow
namespace Tang.FiniteRow
open Tang.Path Tang.Mellin Tang.FP Tang.Pass Tang.Node Tang.Span Tang.Chord
open scoped ComplexConjugate
noncomputable def charge (T:Panel) (e N G b:ℕ) (B:Tile) :=
  let a:=signFee e N (B.arc e) (T.beta e N G B) b T.nodes T.pivot
  total e N (T.prec e B) (B.arc e) b a T.pivot.c T.V B T.nodes
variable {e n N G b:ℕ} {B:Tile} {T:Panel}
  {p:ℂ[X]} {F g:ℂ → ℂ} {D:Tang.Mirror.Data n p F g}
lemma checked (a:Accepted D B e N G T) (w:SpanOk a.grid b) :
    let q:=B.arc e
    let A:=T.beta e N G B
    let L:=a.grid
    ∃ τ,Bin.Rows n (R q) (R A) ‖p.eval 0‖ L.X 0 (endpoint e n b)
      L.times (L.angles (spread N q b)) (L.angles (twists q L.pivot)) L.start τ ∧
      Bin.price n ‖p.eval 0‖ L.X 0 (endpoint e n b) L.times
        (L.angles (spread N q b)) L.start τ ≤ R (charge T e N G b B):=by
  let q:=B.arc e
  let A:=T.beta e N G B
  let L:=a.grid
  obtain ⟨τ,c,h⟩:=w.approved q A
  have r:Bin.Rows n (R q) (R A) ‖p.eval 0‖ L.X 0 (endpoint e n b)
      L.times (L.angles (spread N q b)) (L.angles (twists q L.pivot)) L.start τ :=
    ⟨rfl,le_rfl,Window.pos L.band w.base,w.above,L.unique,L.least,w.ceiling q,
      fun i _ => L.pivotAngles (R_nonneg q) le_rfl i,
      fun i => ((L.frame i).safe a.shield (a.guard i)).1,
      fun i => ((L.frame i).safe a.shield (a.guard i)).2.1,sampleNonneg L,c⟩
  refine ⟨τ,r,?_⟩
  have u:L.pivot = T.pivot:=L.head
  simp only [charge,← u]
  exact totalBound a.shield a.guard w q L.start r.penalty_nn h
noncomputable def cosCost (e q A b:ℕ):=upSq (A+Chord.swing e (edgeFee e q b))/2+1
noncomputable def floorCos (T:Panel) (e N G b:ℕ) (B:Tile) :=
  M-cosCost e (B.arc e) (T.beta e N G B) b
noncomputable def invoice (T:Panel) (e N G b:ℕ) (B:Tile) :=
  qu (charge T e N G b B) (floorCos T e N G b B)
noncomputable def usable (T:Panel) (e N G b:ℕ) (B:Tile):Bool :=
  decide (Node.base ≤ b ∧ limitSq e b < T.pivot.dist ∧
    angleHigh e (edgeFee e (B.arc e) b) < scaled 390000 ∧ 0 < floorCos T e N G b B)
lemma read (a:Accepted D B e N G T) (v:usable T e N G b B = true)
    {s:ℝ} (h:s ∈ Ioc (0:ℝ) (e*coord b)) :
    Bin.Reading n p F (R (B.arc e)) (R (T.beta e N G B)) ‖p.eval 0‖
      (s/n) (R (floorCos T e N G b B)) (R (invoice T e N G b B)):=by
  rw [usable] at v
  obtain ⟨k,f,y,z⟩:=of_decide_eq_true v
  have p₀:a.grid.pivot = T.pivot:=a.grid.head
  have w:SpanOk a.grid b:=⟨k,by rw [p₀];exact f⟩
  obtain ⟨τ,r,t⟩:=checked a w
  have I:=a.grid.band
  have d:=hadd (le_refl (R (T.beta e N G B))) (windowAngle I k y)
  have c:R (floorCos T e N G b B) ≤
      Bin.cosine n (R (B.arc e)) (R (T.beta e N G B)) (endpoint e n b) :=
    downSub R_M.le (halfHigh (hsquare d
      (add_nonneg (R_nonneg _) (mul_nonneg I.np.le (Bin.absangle_pos _))))) (Nat.sub_pos_iff_lt.mp z).le
  have m:s/n ≤ endpoint e n b:=by
    rw [div_le_iff₀ I.np,mul_comm]
    exact h.2.trans (Window.span I k)
  refine ⟨_,_,_,_,_,_,_,_,τ,r,a.samples,⟨div_nonneg h.1.le I.np.le,m⟩,c,t.trans ?_⟩
  have u:=R_qu (charge T e N G b B) z
  rw [div_le_iff₀ (R_pos.mpr z),mul_comm] at u
  exact u.trans (mul_le_mul_of_nonneg_right c (R_nonneg _))
end Tang.FiniteRow
namespace Tang.FiniteRow
open Tang.Path Tang.Mellin Tang.FP Tang.Pass Tang.Node Tang.Span Tang.Chord
open scoped ComplexConjugate
open Tang.Mirror Tang.PairInterp
noncomputable def firstBill (T:Panel) (e N G:ℕ) (B:Tile):=charge T e N G Node.base B
noncomputable def plainCheck (T:Panel) (e N G d:ℕ) (B:Tile):Bool :=
  let P:=T.prec e B
  T.tests e N d G B &&
    decide (limitSq e Node.base < T.pivot.dist ∧ 0 < discLow P (Node.turn N P G) ∧
      firstBill T e N G B ≤ M)
noncomputable def plainOut (T:Panel) (e N G:ℕ) (B:Tile) :=
  plainBound N (T.prec e B) G (firstBill T e N G B)
variable {e n N P G J d:ℕ} {B:Tile} {T:Panel}
  {p:ℂ[X]} {F g:ℂ → ℂ} {D:Tang.Mirror.Data n p F g}
lemma arcCharge (a:Accepted D B e N G T):2*lineSq (oddPart g) ≤ R (B.arc e):=by
  have h:=Zoom.free_cost D.S a.grid.band.contactRate
  have z:Zoom.free n g ≤ R B.Q:=(Zoom.free_le _ _).trans a.region.angle.2
  exact h.trans ((mul_le_mul_of_nonneg_left z (R_nonneg _)).trans (R_mu _ _))
lemma origin (a:Accepted D B e N G T) (h:limitSq e Node.base < T.pivot.dist) :
    target n D.body 0 ≤ R (firstBill T e N G B):=by
  have u:a.grid.pivot = T.pivot:=a.grid.head
  have w:SpanOk a.grid Node.base:=⟨le_rfl,by rw [u];exact h⟩
  obtain ⟨τ,r,c⟩:=checked a w
  have x:(logPoint p F 0).re = 0:=by rw [log_zero D.S,Complex.zero_re]
  have t:=r.read D (arcCharge a) a.beta a.shield.pos le_rfl a.samples
    le_rfl x (Or.inl rfl) ⟨le_rfl,(endpointZero e n).ge⟩
  rw [log_zero D.S] at t
  exact t.trans c
lemma lower (S:Spin n p F g) (c:Safety n N P G ‖p.eval 0‖)
    (a:discount ‖p.eval 0‖ (R (Node.turn N P G))/(1+R J)-0.56*R (Node.turn N P G) ≤
      (g 0).re^2):R (plainBound N P G J) ≤ (g 0).re:=by
  let v:=qd (discLow P (Node.turn N P G)) (M+J)
  let w:=mu (scaled 56000) (Node.turn N P G)
  have z:R (v-w) ≤ (g 0).re^2:=by
    rcases le_total v w with u|u
    · rw [Nat.sub_eq_zero_of_le u,R_zero]
      exact sq_nonneg _
    exact (downSub (lquot c.lower (hadd R_M.ge le_rfl) (by
      have:=R_nonneg J; positivity))
      (hmul (by norm_num [hconstant]) le_rfl (R_nonneg _)) u).trans a
  exact (lsqrt z).trans_eq (Real.sqrt_sq S.initial)
theorem plain (D:Tang.Mirror.Data n p F g) (I:Band e n N)
    (r:Here n g (B.box e)) (i:‖initial g‖ ≤ R G)
    (f:Floor n g (B.box e) (R d)) (h:plainCheck T e N G d B = true) :
    Floor n g (B.box e) (R (plainOut T e N G B)):=by
  simp only [plainCheck,Bool.and_eq_true] at h
  have t:=T.accept D I r i f h.1
  obtain ⟨m,a,z⟩:=of_decide_eq_true h.2
  have c:=t.correction
  have g₀:=D.update t.shield.pos le_rfl i c.miss c.angle
    ((R_pos.mpr a).trans_le c.lower) (origin t m) (le_unit z)
  exact start (I.ready B) r (lower D.S c g₀.2)
end Tang.FiniteRow
end
section
section
open Set MeasureTheory MeasureTheory.Measure Metric Filter Topology Polynomial Erdos1044
open scoped Real
section
namespace Tang.FiniteRow
open Tang.Path Tang.Mellin Tang.FP Tang.Pass Tang.Node Tang.Span Tang.Chord
open scoped ComplexConjugate
structure Terminal where
  panel:Panel
  stop:Stop
namespace Terminal
variable (U:Terminal) {e n N G d:ℕ} {B:Tile}
  {p:ℂ[X]} {F g:ℂ → ℂ}
noncomputable def check (e N G d:ℕ) (B:Tile):Bool :=
  let b:=U.stop.b
  U.panel.tests e N d G B && U.stop.guard e && usable U.panel e N G b B &&
    Parcel.paid e N d G (U.panel.prec e B) (floorCos U.panel e N G b B)
      (invoice U.panel e N G b B) B U.stop
theorem finish (D:Tang.Mirror.Data n p F g) (I:Band e n N)
    (r:Here n g (B.box e)) (i:‖Mirror.initial g‖ ≤ R G)
    (f:Floor n g (B.box e) (R d)) (k:1/10^7 < kappa n g)
    (h:U.check e N G d B = true):False:=by
  simp only [check,Bool.and_eq_true] at h
  obtain ⟨⟨⟨u,w⟩,a⟩,q⟩:=h
  have z:=a
  rw [usable] at z
  have c:=(of_decide_eq_true z).2.2.2
  have v:=U.panel.accept D I r i f u
  exact Parcel.finish v f w c (fun _ t => read v a t) k q
end Terminal
end Tang.FiniteRow
end
section
namespace Tang.Domain
open Tang.Path Tang.Mellin Tang.FP Tang.Pass Tang.Node Tang.Span Tang.Chord Tang.FiniteRow
open scoped ComplexConjugate
namespace Code
noncomputable def probe (z:ℕ):Probe :=
  ⟨decide (z%10=1),z/10%100,z/10^3%10^12*10^19,z/10^15%10^12*10^21,
    z/10^27%10^10*10^21,z/10^37%10^14*10^19,z/10^51⟩
noncomputable def climb (z:ℕ):Climb:=⟨probe (z/10^31),z%10^31⟩
noncomputable def coord (z:ℕ):Coord:=⟨z%10^13,z/10^13%10^11,z/10^24%10^11⟩
noncomputable def points:ℕ → ℕ → List Coord
  | 0,_ => []
  | n+1,z => coord z :: points n (z/10^35)
noncomputable def batches:ℕ → ℕ → List Batch
  | 0,_ => []
  | n+1,z =>
    if z = 0 then [] else
    let m:=z%100
    let p:=z/100%10
    let b:=if p = 0 then 1 else if p = 1 then 10^51 else 10^82
    let w:=z/1000
    let y:=w/b
    ⟨probe (w%b),points m y⟩ :: batches n (y/10^(35*m))
noncomputable def panel (z:ℕ):Panel :=
  ⟨climb (z%10^113),batches 50 (z/10^113)⟩
noncomputable def step (z:ℕ):Step :=
  ⟨panel (z/10^35),z/10%10^17*10^16,z/10^18%10^17*10^16⟩
noncomputable def plain (z:ℕ):Panel:=panel (z/10)
noncomputable def final (z:ℕ):Terminal:=⟨panel (z/10^9),⟨z/10%10,z/100%10^7⟩⟩
noncomputable def gate (z:ℕ):Gate:=⟨z/10^13%100*10^29,z%10^13*10^18⟩
end Code
noncomputable def perform (e N:ℕ) (B:Tile) (G:ℕ):ℕ → List ℕ → Bool
  | d,[] => B.reject e d
  | d,z::s =>
    if z%10 = 0 then
      let U:=Code.step z
      U.check e N G d B && perform e N B G (U.out e N G B) s
    else if z%10 = 1 then
      let T:=Code.plain z
      plainCheck T e N G d B && perform e N B G (plainOut T e N G B) s
    else (Code.final z).check e N G d B
noncomputable def contacts (e N v G:ℕ) (B:Tile):Bool :=
  (List.range (N-e+1)).all fun i =>
    let J:=Code.gate (v/10^(15*i))
    J.tests (e+i) B && decide (J.G (e+i) ≤ G)
noncomputable def test (e N:ℕ) (B:Tile) (v G:ℕ) (s:List ℕ):Bool :=
  contacts e N v G B && perform e N B G (B.initialBound e G) s
end Tang.Domain
end
section
namespace Tang.Domain
open Tang.Path Tang.Mellin Tang.FP Tang.Pass Tang.Node Tang.Span Tang.Chord Tang.FiniteRow
open scoped ComplexConjugate
variable {e n N G d v:ℕ} {B:Tile} {s:List ℕ} {p:ℂ[X]} {F g:ℂ → ℂ}
lemma contactBound (S:Spin n p F g) (I:Band e n N)
    (r:Here n g (B.box e)) (h:contacts e N v G B = true) :
    ‖Mirror.initial g‖ ≤ R G:=by
  have i:n-e ∈ List.range (N-e+1):=List.mem_range.mpr (by have:=I.hi;omega)
  have a:=List.all_eq_true.mp h _ i
  rw [Nat.add_sub_of_le I.lo] at a
  rw [Bool.and_eq_true] at a
  have k:Here n g (B.box n):=⟨r.charge,r.angle⟩
  exact ((Code.gate _).check S k a.1).trans (R_le.mpr (of_decide_eq_true a.2))
lemma reject (S:Spin n p F g) (I:Band e n N) (H:Here n g (B.box e))
    (f:Floor n g (B.box e) (R d)) (h:B.reject e d = true):False:=by
  rw [Tile.reject] at h
  obtain ⟨l,r⟩:=of_decide_eq_true h
  have zp:0 < B.rate e:=Nat.succ_pos _
  have hh:B.h ≤ B.H:=R_le.mp (H.charge.1.trans H.charge.2)
  have a:=(chargePrice zp (B.m e) B.h).trans_lt (R_lt.mpr l)
  have b:=((chargePrice zp (B.m e) B.H).trans_lt (R_lt.mpr r)).trans_le
    (ladd (le_refl (R d)) (lmul (le_refl (R (B.e e))) (R_sub hh).le))
  apply exclude S (I.ready B) H f (R_pos.mpr zp)
  · exact lt_sub_iff_add_lt.mpr a
  change R (B.rate e) + R widthUnit*R B.H/(4*R (B.rate e)) <
    R d-R (B.m e)+R (B.e e)*(R B.H-R B.h)
  linarith
theorem performSound (D:Tang.Mirror.Data n p F g) (I:Band e n N)
    (r:Here n g (B.box e)) (i:‖Mirror.initial g‖ ≤ R G)
    (f:Floor n g (B.box e) (R d)) (k:1/10^7 < kappa n g)
    (h:perform e N B G d s = true):False:=by
  induction s generalizing d with
  | nil => exact reject D.S I r f h
  | cons z s ih =>
    rw [perform] at h
    split at h
    · rw [Bool.and_eq_true] at h
      exact ih ((Code.step z).apply D I r i f h.1) h.2
    split at h
    · rw [Bool.and_eq_true] at h
      exact ih (FiniteRow.plain D I r i f h.1) h.2
    exact (Code.final z).finish D I r i f k h
noncomputable def Certified (e N:ℕ) (B:Tile):Prop :=
  ∀ {n:ℕ} {p:ℂ[X]} {F g:ℂ → ℂ},Tang.Mirror.Data n p F g →
    Band e n N → Here n g (B.box e) → 1/10^7 < kappa n g → False
theorem valid (v G:ℕ) (s:List ℕ) (h:test e N B v G s = true):Certified e N B:=by
  intro n p F g D I H k
  rw [test,Bool.and_eq_true] at h
  have i:=contactBound D.S I H h.1
  exact performSound D I H i (start (I.ready B) H (I.firstFloor D.S H i)) k h.2
end Tang.Domain
end
section
namespace Tang.Domain
open Tang.Path Tang.Mellin Tang.FP Tang.Pass Tang.Node Tang.Span Tang.Chord Tang.FiniteRow
open scoped ComplexConjugate
variable {e n N:ℕ} {B:Tile}
lemma cutReal (v:ℕ)
    (l:Certified e N {B with H:=v})
    (r:Certified e N {B with h:=v}):Certified e N B:=by
  intro n p F g D I H k
  rcases le_total (realCost n g) (R v) with a|a
  · exact l D I ⟨⟨H.charge.1,a⟩,H.angle⟩ k
  exact r D I ⟨⟨a,H.charge.2⟩,H.angle⟩ k
lemma cutAngle (v:ℕ)
    (l:Certified e N {B with Q:=v})
    (r:Certified e N {B with q:=v}):Certified e N B:=by
  intro n p F g D I H k
  rcases le_total (angular n g) (R v) with a|a
  · exact l D I ⟨H.charge,⟨H.angle.1,a⟩⟩ k
  exact r D I ⟨H.charge,⟨a,H.angle.2⟩⟩ k
lemma cutDegree (m:ℕ) (v:e ≤ m) (l:Certified e m B)
    (r:Certified (m+1) N B):Certified e N B:=by
  intro n p F g D I H k
  rcases le_or_gt n m with a|a
  · exact l D ⟨I.start,I.lo,a⟩ H k
  have b:8 ≤ m+1:=(I.start.trans v).trans (Nat.le_succ _)
  exact r D ⟨b,a,I.hi⟩ ⟨H.charge,H.angle⟩ k
noncomputable def window:Tile:=⟨0,realLimit,0,angularLimit⟩
lemma finish {p:ℂ[X]} {F g:ℂ → ℂ} (S:Spin n p F g)
    (hi:n ≤ 99) (k:1/10^7 < kappa n g) (u:Certified 8 99 window):False:=by
  obtain ⟨D⟩:=Mirror.data S
  obtain ⟨c,a⟩:=smallBox S (by omega)
  exact u D ⟨le_rfl,S.high,hi⟩ ⟨⟨R_zero.le.trans (realLow S),c.le⟩,
    ⟨R_zero.le.trans (angleLow S),a.le⟩⟩ k
end Tang.Domain
end
end
end
end
