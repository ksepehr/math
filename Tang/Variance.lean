module

public import Tang.Interpolation

-- SPDX-License-Identifier: Apache-2.0
-- Adapted and split from Root.lean for Lean 4.37.1. See NOTICE.
@[expose] public section

section
section
open Set MeasureTheory MeasureTheory.Measure Metric Filter Topology Polynomial Erdos1044
open scoped Real
section
/- # From the projection product to a rational error test -/
namespace Tang.Mirror
open Tang.GammaTest Tang.PairInterp
open scoped ComplexConjugate
variable {n:ℕ} {p:ℂ[X]} {F g:ℂ → ℂ} {z:ℂ} {r t:ℝ}
noncomputable def errorTerm (n:ℕ) (r R:ℝ) :=
  excess r * R * (((n:ℝ)-1)/(1-R/r))
noncomputable def allowance (r t:ℝ):=1/(1+r)*(t/(1-t))
lemma exp_le (h:t < 1):Real.exp t - 1 ≤ t/(1-t):=by
  have q:=Real.add_one_le_exp (-t)
  rw [Real.exp_neg,← one_div,le_div_iff₀ (Real.exp_pos _)] at q
  rw [le_div_iff₀ (sub_pos.mpr h)]
  linarith
namespace Data
variable (M:Data n p F g)
lemma normalized_size (h:r ≤ ‖p.eval 0‖) :
    M.size*r ≤ 1:=by
  calc
    _ ≤ M.size*‖p.eval 0‖:=mul_le_mul_of_nonneg_left h M.size_pos.le
    _ = ‖F 0‖^n:=by rw [M.size_eq,div_mul_cancel₀ _ M.orig_pos.ne']
    _ ≤ 1:=pow_le_one₀ (norm_nonneg _) M.S.toInverse.leOne
lemma correction (hp:0 < r) (h:r ≤ ‖p.eval 0‖) (l:‖Q p F z‖ ≤ 1) :
    M.size*‖Q p F z‖/(1+M.size) ≤ 1/(1+r):=by
  have b:=M.size_pos
  have a:=M.normalized_size h
  apply (div_le_div_of_nonneg_right (mul_le_of_le_one_right b.le l)
    (by positivity:0 ≤ 1+M.size)).trans
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith
lemma projection_cap (nz:Q p F z ≠ 0) (lz:‖Q p F z‖ ≤ 1)
    (hp:0 < r) (h:r ≤ ‖p.eval 0‖)
    (k:excess r * ‖z‖ * M.reciprocals z ≤ t) (l:t < 1) :
    ‖M.average.eval z-Q p F z‖ ≤ allowance r t:=by
  have q:=excess_nn hp (h.trans M.S.toInverse.pUpper)
  have y:0 ≤ M.reciprocals z:=Finset.sum_nonneg fun _ _ => by positivity
  have w:0 ≤ excess r*‖z‖*M.reciprocals z:=by positivity
  refine (M.projection nz hp h).trans (mul_le_mul (M.correction hp h lz)
    ((sub_le_sub_right (Real.exp_le_exp.mpr k) 1).trans (exp_le l))
    (sub_nonneg.mpr (Real.one_le_exp_iff.mpr w)) (by positivity))
lemma projection_node (nz:Q p F z ≠ 0) (lz:‖Q p F z‖ ≤ 1)
    (hp:0 < r) (h:r ≤ ‖p.eval 0‖) (hz:‖z‖ < r)
    (l:errorTerm n r ‖z‖ < 1) :
    ‖M.average.eval z-Q p F z‖ ≤ allowance r (errorTerm n r ‖z‖):=by
  apply M.projection_cap nz lz hp h _ l
  exact mul_le_mul_of_nonneg_left (M.node_sum hp h hz)
    (mul_nonneg (excess_nn hp (h.trans M.S.toInverse.pUpper)) (norm_nonneg _))
end Data
end Tang.Mirror
namespace Tang.Mirror
open Tang.GammaTest Tang.PairInterp
open scoped ComplexConjugate
open Complex (exp I)
variable {n:ℕ} {p:ℂ[X]} {F g:ℂ → ℂ} {w:ℂ} {v r:ℝ}
noncomputable def growth (n:ℕ) (w:ℂ):=Real.exp (n*w.re/2)
lemma growth_eq (n:ℕ) (w:ℂ):‖exp (n*w/2)‖ = growth n w:=by
  rw [Complex.norm_exp,growth]
  simp [Complex.mul_re]
lemma growth_inv (n:ℕ) (w:ℂ) :
    ‖exp (-(n*w/2))‖ = growth n w * Real.exp (-((n:ℝ)*w.re)):=by
  rw [Complex.norm_exp,growth,← Real.exp_add,Complex.neg_re]
  simp only [Complex.div_ofNat_re,Complex.mul_re,Complex.natCast_re,Complex.natCast_im,
    zero_mul,sub_zero]
  congr 1
  ring
lemma polar_exp (u:ℂ):Polar (exp u) u.im:=by
  rw [Polar,Complex.norm_exp,Complex.ofReal_exp,← Complex.exp_add,Complex.re_add_im]
lemma polar_bar (u:ℂ):Polar (conj u) (-u.arg):=by
  have h:=congrArg (conj:ℂ → ℂ) (Complex.norm_mul_exp_arg_mul_I u)
  rw [map_mul,Complex.conj_ofReal,← Complex.exp_conj,map_mul,Complex.conj_ofReal,
    Complex.conj_I,mul_neg] at h
  rw [Polar,RCLike.norm_conj,Complex.ofReal_neg,neg_mul]
  exact h
namespace Data
variable (M:Data n p F g)
noncomputable def gain (w:ℂ) :=
  conj M.β * exp (n*w/2) * (M.average.eval (exp (-w))-Q p F (exp (-w))) +
    M.β * exp (-(n*w/2))
noncomputable def debit (w:ℂ) (v:ℝ) :=
  conj M.β * exp (n*w/2) * Real.exp (-v)
lemma value (w:ℂ) :
    V n M.body w = conj M.β * exp (n*w/2)*(M.average.eval (exp (-w))-1) +
      M.β*exp (-(n*w/2)):=by
  have e:exp (n*w/2)*exp (-w)^n = exp (-(n*w/2)):=by
    rw [← Complex.exp_natCast_mul,← Complex.exp_add]
    congr 1
    ring
  rw [V,M.body_eq,← e]
  linear_combination exp (n*w/2)*exp (-w)^n*M.beta_cube
lemma split (h:Q p F (exp (-w)) = Path.t v) :
    V n M.body w = M.gain w-M.debit w v:=by
  rw [M.value,gain,debit,h,Path.t,Complex.ofReal_sub,Complex.ofReal_one]
  ring
lemma debit_norm (w:ℂ) (v:ℝ) :
    ‖M.debit w v‖ = growth n w * Real.exp (-v):=by
  rw [debit,norm_mul,norm_mul,RCLike.norm_conj,M.norm,one_mul,growth_eq,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
lemma debit_phase (w:ℂ) (v:ℝ) :
    Polar (M.debit w v) (-M.β.arg+n*w.im/2):=by
  have h:=((polar_bar M.β).mul (polar_exp (n*w/2))).mul
    (polar_ofReal (Real.exp_pos (-v)).le)
  rw [add_zero] at h
  have e:(n*w/2).im = n*w.im/2:=by simp [Complex.mul_im]
  rw [e] at h
  exact h
lemma gain_bound {t:ℝ} (h:‖M.average.eval (exp (-w))-Q p F (exp (-w))‖ ≤ t) :
    ‖M.gain w‖ ≤ growth n w * (Real.exp (-(n*w.re))+t):=by
  rw [gain]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul,norm_mul,RCLike.norm_conj,M.norm,one_mul,one_mul,
    growth_eq,growth_inv,mul_add,add_comm]
  exact add_le_add_right (mul_le_mul_of_nonneg_left h (Real.exp_pos _).le) _
lemma node_bound (hv:0 < v) (h:Q p F (exp (-w)) = Path.t v)
    (hp:0 < r) (hr:r ≤ ‖p.eval 0‖) (hw:rho w < r) (l:errorTerm n r (rho w) < 1) :
    ‖M.gain w‖ ≤ growth n w * (Real.exp (-(n*w.re))+allowance r (errorTerm n r (rho w))):=by
  have nz:=h.trans_ne (Complex.ofReal_ne_zero.mpr (Path.tPos hv).ne')
  have b:‖Q p F (exp (-w))‖ ≤ 1:=by
    rw [h,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Path.tPos hv)]
    exact (Path.tLt _).le
  have g:‖exp (-w)‖ = rho w:=by rw [Complex.norm_exp,Complex.neg_re,rho]
  rw [← g] at hw l ⊢
  exact M.gain_bound (M.projection_node nz b hp hr hw l)
end Data
end Tang.Mirror
namespace Tang.Mirror
open Tang.GammaTest Tang.PairInterp
open scoped ComplexConjugate
open Complex (exp I)
variable {m n:ℕ} {p:ℂ[X]} {F g:ℂ → ℂ} {z:Fin m → ℂ} {w:ℂ}
    {v t D E:Fin m → ℝ} {j:Fin m} {r τ:ℝ}
noncomputable def nodePrice (n:ℕ) (r:ℝ) (z:ℂ) (t τ:ℝ) :=
  growth n z * (Real.exp (-(n*z.re)) + allowance r (errorTerm n r (rho z)) + τ*Real.exp (-t))
noncomputable def table (n:ℕ) (r:ℝ) (z:Fin m → ℂ) (w:ℂ) (t D:Fin m → ℝ)
    (j:Fin m) (τ:ℝ) :=
  ∑ i,envelope n z w D i * nodePrice n r (z i) (t i) (if i = j then τ else 1)
def Penalty (n:ℕ) (z:Fin m → ℂ) (w:ℂ) (D E:Fin m → ℝ) (j:Fin m)
    (A τ:ℝ):Prop :=
  τ = 1 ∨
    (0 ≤ chi w.re (PairInterp.budget z w D j) ∧ D j ≤ 2 ∧ |(z j).im-w.im| ≤ π ∧
    0 < floorRe n w.re (D j) (PairInterp.budget z w D j) ∧
    ∃ B,A+Real.sinh (z j).re*PairInterp.budget z (z j) E j+errorArg n z w D j ≤ B ∧
      τ = loss B)
namespace Data
variable (M:Data n p F g)
lemma corrected {A:ℝ} (ok:Penalty n z w D E j A τ)
    (h:|-M.β.arg+n*(z j).im/2| ≤ A) (u:ℝ) :
    Corrected n z w D E j (M.debit (z j) u) τ:=by
  rcases ok with r|⟨c,b,p,a,B,d,l⟩
  · exact Or.inl r
  exact Or.inr ⟨c,b,p,a,_,B,M.debit_phase (z j) u,by linarith,l⟩
lemma term_price {x t:ℝ}
    (hv:0 < x) (h:Q p F (exp (-w)) = Path.t x)
    (hp:0 < r) (hr:r ≤ ‖p.eval 0‖) (hw:rho w < r) (l:errorTerm n r (rho w) < 1)
    (ht:t ≤ x) (tp:0 ≤ τ) :
    ‖M.gain w‖ + τ*‖M.debit w x‖ ≤ nodePrice n r w t τ:=by
  rw [nodePrice,mul_add,M.debit_norm,mul_left_comm τ]
  have q:=Real.exp_le_exp.mpr (neg_le_neg ht)
  exact add_le_add (M.node_bound hv h hp hr hw l)
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left q tp) (Real.exp_pos _).le)
lemma sum_test {A:ℝ} (mn:n/2 = m)
    (h:w = 0 ∨ 0 < w.re) (a:∀ i,w.re < (z i).re)
    (d:Function.Injective (fun i => (z i).re))
    (e:∀ i,delta (z i) w ≤ D i)
    (first:∀ i,i ≠ j → (z j).re < (z i).re)
    (s:∀ i,i ≠ j → delta (z i) (z j) ≤ E i)
    (ok:Penalty n z w D E j A τ) (ang:|-M.β.arg+n*(z j).im/2| ≤ A)
    (hp:0 < r) (hr:r ≤ ‖p.eval 0‖)
    (hw:∀ i,rho (z i) < r) (l:∀ i,errorTerm n r (rho (z i)) < 1)
    (pos:∀ i,0 < v i) (low:∀ i,t i ≤ v i)
    (path:∀ i,Q p F (exp (-z i)) = Path.t (v i)) :
    target n M.body w ≤ table n r z w t D j τ:=by
  have np:2 ≤ n:=by have:=M.S.high; omega
  have tp:0 ≤ τ:=by
    rcases ok with rfl|⟨_,_,_,_,B,_,rfl⟩
    · norm_num
    exact loss_nn B
  have k:=signed_sum np mn h a d M.body_zero M.body_degree
    (fun i => M.reflection (z i)) e first s (fun i => M.gain (z i))
    (fun i => M.debit (z i) (v i)) (fun i => M.split (path i))
    (M.corrected ok ang (v j))
  refine k.trans (Finset.sum_le_sum fun i _ => ?_)
  exact mul_le_mul_of_nonneg_left
    (M.term_price (pos i) (path i) hp hr (hw i) (l i) (low i)
      (by split_ifs <;> simp [tp]))
    ((norm_nonneg _).trans (multiplier_bound n h a d e i))
end Data
end Tang.Mirror
namespace Tang.Mirror
open Tang.GammaTest Tang.PairInterp
open scoped ComplexConjugate
open Complex (exp)
variable {m n:ℕ} {p:ℂ[X]} {F g:ℂ → ℂ} {r v x u q:ℝ}
lemma radius_time {f:ℝ → ℝ} (a:ContinuousOn f (Ici 0)) (b:f 0 = 1)
    (c:Tendsto f atTop (𝓝 0)) (l:0 < r) (k:r < 1) :
    ∃ t,0 < t ∧ f t = r ∧ ∀ s,0 ≤ s → r ≤ f s → s ≤ t:=by
  obtain ⟨T,h⟩:=eventually_atTop.mp
    ((eventually_gt_atTop (0:ℝ)).and (c.eventually (gt_mem_nhds l)))
  have tp:=(h T le_rfl).1
  have e:f T < r:=(h T le_rfl).2
  have d:ContinuousOn f (Icc 0 T):=a.mono Icc_subset_Ici_self
  let C:=Icc 0 T ∩ f ⁻¹' {r}
  have cc:IsCompact C:=isCompact_Icc.of_isClosed_subset
    (d.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton) inter_subset_left
  obtain ⟨y,hy,ey⟩:=intermediate_value_Icc' tp.le d
    (show r ∈ Icc (f T) (f 0) from ⟨e.le,by rw [b]; exact k.le⟩)
  obtain ⟨t,ht,z⟩:=cc.exists_isMaxOn ⟨y,hy,ey⟩ continuousOn_id
  have a0:f t = r:=ht.2
  have t0:0 < t:=ht.1.1.lt_of_ne (by intro i;rw [← i,b] at a0;exact k.ne' a0)
  refine ⟨t,t0,a0,?_⟩
  intro s sp v
  have st:s ≤ T:=le_of_not_gt fun h' => (show f s < r from (h s h'.le).2).not_ge v
  have j:=Icc_subset_Icc sp (le_refl T)
  obtain ⟨w,hw,ew⟩:=intermediate_value_Icc' st (d.mono j)
    (show r ∈ Icc (f T) (f s) from ⟨e.le,v⟩)
  exact hw.1.trans (z (show w ∈ C from ⟨j hw,ew⟩))
noncomputable def logPoint (p:ℂ[X]) (F:ℂ → ℂ) (v:ℝ):=-Complex.log (Path.z p F v)
lemma log_angle (p:ℂ[X]) (F:ℂ → ℂ) (v:ℝ) :
    |(logPoint p F v).im| ≤ π:=by
  rw [logPoint,Complex.neg_im,abs_neg,Complex.log_im]
  exact abs_le.mpr ⟨(Complex.neg_pi_lt_arg _).le,Complex.arg_le_pi _⟩
lemma log_real (p:ℂ[X]) (F:ℂ → ℂ) (v:ℝ) :
    (logPoint p F v).re = -Real.log ‖Path.z p F v‖:=by
  rw [logPoint,Complex.neg_re,Complex.log_re]
lemma log_zero (S:Spin n p F g):logPoint p F 0 = 0:=by
  rw [logPoint,S.pathZero,Complex.log_one,neg_zero]
lemma log_eval (S:Spin n p F g) (hv:0 ≤ v) :
    exp (-logPoint p F v) = Path.z p F v:=by
  rw [logPoint,neg_neg,Complex.exp_log (S.pathNe hv)]
lemma log_norm (S:Spin n p F g) (hv:0 ≤ v) :
    rho (logPoint p F v) = ‖Path.z p F v‖:=by
  rw [rho,log_real,neg_neg,Real.exp_log (norm_pos_iff.mpr (S.pathNe hv))]
noncomputable def angleBudget (n:ℕ) (q X x:ℝ) :=
  min 4 ((2*q*(n*(Real.exp (-x)-Real.exp (-X)))+q^2)/
    ((n:ℝ)^2 * Real.exp (-x) * Real.exp (-X)))
lemma log_chord (S:Spin n p F g) (h:2*lineSq (oddPart g) ≤ q)
    (hu:0 ≤ u) (hv:u ≤ v) :
    delta (logPoint p F v) (logPoint p F u) ≤
      angleBudget n q (logPoint p F v).re (logPoint p F u).re:=by
  apply chord_delta S.toInverse.pos
  rw [log_eval S hu,log_eval S (hu.trans hv),log_norm S hu,log_norm S (hu.trans hv)]
  linarith [S.chordCost hu hv]
structure Samples (p:ℂ[X]) (F:ℂ → ℂ) (x:Fin m → ℝ) where
  v:Fin m → ℝ
  pos:∀ j,0 < v j
  radius:∀ j,‖Path.z p F (v j)‖ = Real.exp (-x j)
  last:∀ j t,0 ≤ t → Real.exp (-x j) ≤ ‖Path.z p F t‖ → t ≤ v j
lemma samples (S:Spin n p F g) {X:Fin m → ℝ} (a:∀ i,0 < X i) :
    Nonempty (Samples p F X):=by
  have b:‖Path.z p F 0‖ = 1:=by rw [S.pathZero,norm_one]
  have c:=S.pathLimit.norm
  rw [norm_zero] at c
  have h (i:Fin m):=radius_time S.pathC.norm b c (Real.exp_pos (-X i))
    (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (a i)))
  choose v hv e l using h
  exact ⟨v,hv,e,l⟩
end Tang.Mirror
namespace Tang.Mirror
open Tang.GammaTest Tang.PairInterp
open scoped ComplexConjugate
open Complex (exp)
variable {m n:ℕ} {p:ℂ[X]} {F g:ℂ → ℂ} {u x v r q:ℝ}
    {X D E t:Fin m → ℝ} {j:Fin m}
noncomputable def axis (X:Fin m → ℝ) (i:Fin m):=(X i:ℂ)
lemma table_axis (n:ℕ) (r:ℝ) (z:Fin m → ℂ) (w:ℂ)
    (t D:Fin m → ℝ) (j:Fin m) (τ:ℝ) :
    table n r z w t D j τ = table n r (axis (fun i => (z i).re)) w.re t D j τ:=by
  simp only [table,envelope,cost,squareBound,height,PairInterp.budget,tilt,nodePrice,
    rho,growth,axis,Complex.ofReal_re]
lemma from_zero (S:Spin n p F g) (h:2*lineSq (oddPart g) ≤ q)
    (hv:0 ≤ v) (e:(logPoint p F v).re = x) :
    delta (logPoint p F v) 0 ≤ angleBudget n q x 0:=by
  have c:=log_chord S h le_rfl hv
  rwa [log_zero S,Complex.zero_re,e] at c
lemma sample_lower (S:Spin n p F g) (h:n*(1-(Path.z p F v).re) ≤ n*(1-Real.exp (-x))) :
    Real.exp (-x) ≤ ‖Path.z p F v‖:=by
  have r:=le_of_mul_le_mul_left h S.toInverse.pos
  linarith [Complex.re_le_norm (Path.z p F v)]
namespace Samples
variable (N:Samples p F X)
noncomputable def nodes (i:Fin m):=logPoint p F (N.v i)
lemma real (i:Fin m):(N.nodes i).re = X i:=by
  rw [nodes,log_real,N.radius,Real.log_exp,neg_neg]
lemma rad (i:Fin m):rho (N.nodes i) = Real.exp (-X i):=by rw [rho,N.real]
lemma values (S:Spin n p F g) (i:Fin m) :
    Q p F (exp (-N.nodes i)) = Path.t (N.v i):=by
  rw [nodes,log_eval S (N.pos i).le,S.pathEq (N.pos i).le]
lemma distinct (d:Function.Injective X):Function.Injective (fun i => (N.nodes i).re):=by
  simpa only [N.real] using d
lemma ordered (a:∀ i,i ≠ j → X j < X i) :
    ∀ i,i ≠ j → (N.nodes j).re < (N.nodes i).re:=by
  intro i hi
  rw [N.real,N.real]
  exact a i hi
lemma to_first (S:Spin n p F g) (h:2*lineSq (oddPart g) ≤ q)
    (a:∀ i,i ≠ j → X j < X i)
    (k:∀ i,i ≠ j → angleBudget n q (X i) (X j) ≤ E i) :
    ∀ i,i ≠ j → delta (N.nodes i) (N.nodes j) ≤ E i:=by
  intro i hi
  have l:N.v j ≤ N.v i:=N.last i _ (N.pos j).le (by
    rw [N.radius,Real.exp_le_exp];exact neg_le_neg (a i hi).le)
  refine (log_chord S h (N.pos j).le l).trans ?_
  change angleBudget n q (N.nodes i).re (N.nodes j).re ≤ E i
  rw [N.real,N.real]
  exact k i hi
lemma to_target (S:Spin n p F g) (h:2*lineSq (oddPart g) ≤ q) (hv:0 ≤ v)
    (ex:(logPoint p F v).re = x) (a:∀ i,x < X i)
    (k:∀ i,angleBudget n q (X i) x ≤ D i) :
    ∀ i,delta (N.nodes i) (logPoint p F v) ≤ D i:=by
  intro i
  have l:v ≤ N.v i:=N.last i _ hv (by
    rw [← log_norm S hv,rho,ex,Real.exp_le_exp];exact neg_le_neg (a i).le)
  refine (log_chord S h hv l).trans ?_
  change angleBudget n q (N.nodes i).re _ ≤ D i
  rw [N.real,ex]
  exact k i
end Samples
end Tang.Mirror
namespace Tang.Mirror
open Tang.GammaTest Tang.PairInterp
open scoped ComplexConjugate
variable {m n:ℕ} {p:ℂ[X]} {F g:ℂ → ℂ} {u x v r q τ A:ℝ}
    {X D E t:Fin m → ℝ} {j:Fin m}
def Ticket (n:ℕ) (q A:ℝ) (X:Fin m → ℝ) (x:ℝ) (D E:Fin m → ℝ)
    (j:Fin m) (τ:ℝ) :=
  Penalty n (axis X) x D E j (A+n*absangle (angleBudget n q (X j) 0)) τ ∧
    (τ = 1 ∨ absangle (angleBudget n q (X j) 0) + absangle (angleBudget n q x 0) ≤ π/2)
lemma authorize (S:Spin n p F g) (N:Samples p F X) (h:2*lineSq (oddPart g) ≤ q)
    (hv:0 ≤ v) (ex:(logPoint p F v).re = x)
    (ok:Ticket n q A X x D E j τ) :
    Penalty n N.nodes (logPoint p F v) D E j
      (A+n*absangle (angleBudget n q (X j) 0)) τ:=by
  rcases ok with ⟨r,b⟩
  rcases b with k|b
  · exact Or.inl k
  have p:=phase_range (log_angle _ _ _) (from_zero S h (N.pos j).le (N.real j))
    (log_angle _ _ _) (from_zero S h hv ex) b
  rcases r with k|⟨c,d,_,s,B,l,z⟩
  · exact Or.inl k
  refine Or.inr ⟨?_,d,p,?_,B,?_,z⟩
  · simpa only [PairInterp.budget,tilt,height,N.real,ex,axis,Complex.ofReal_re] using c
  · simpa only [PairInterp.budget,tilt,height,N.real,ex,axis,Complex.ofReal_re] using s
  simpa only [errorArg,PairInterp.budget,tilt,height,N.real,ex,axis,Complex.ofReal_re] using l
namespace Data
variable (M:Data n p F g)
lemma lookup (mn:n/2 = m) (h:2*lineSq (oddPart g) ≤ q) (hA:|M.β.arg| ≤ A)
    (hv:0 ≤ v) (ex:(logPoint p F v).re = x) (hx:v = 0 ∨ 0 < x)
    (a:∀ i,x < X i) (d:Function.Injective X)
    (first:∀ i,i ≠ j → X j < X i)
    (e:∀ i,angleBudget n q (X i) x ≤ D i)
    (s:∀ i,i ≠ j → angleBudget n q (X i) (X j) ≤ E i)
    (hp:0 < r) (hr:r ≤ ‖p.eval 0‖)
    (hw:∀ i,Real.exp (-X i) < r)
    (l:∀ i,errorTerm n r (Real.exp (-X i)) < 1)
    (pos:∀ i,0 ≤ t i)
    (sample:∀ i,Real.exp (-X i) ≤ ‖Path.z p F (t i)‖)
    (ok:Ticket n q A X x D E j τ) :
    target n M.body (logPoint p F v) ≤ table n r (axis X) x t D j τ:=by
  have h0:logPoint p F v = 0 ∨ 0 < (logPoint p F v).re:=by
    rcases hx with rfl|k
    · exact Or.inl (log_zero M.S)
    exact Or.inr (k.trans_eq ex.symm)
  have x0:0 ≤ x:=by
    rw [← ex]
    rcases h0 with b|b
    · rw [b,Complex.zero_re]
    exact b.le
  obtain ⟨N⟩:=samples M.S (fun i => x0.trans_lt (a i))
  have u:=authorize M.S N h hv ex ok
  have b:=(phase_size n (log_angle _ _ _) (from_zero M.S h (N.pos j).le (N.real j)) M.β.arg).trans
    (add_le_add_left hA _)
  have k:=M.sum_test mn h0 (fun i => by rw [ex,N.real]; exact a i) (N.distinct d)
    (N.to_target M.S h hv ex a e) (N.ordered first) (N.to_first M.S h first s) u b hp hr
    (fun i => by rw [N.rad];exact hw i) (fun i => by rw [N.rad];exact l i)
    N.pos (fun i => N.last i _ (pos i) (sample i)) (N.values M.S)
  rw [table_axis] at k
  simpa only [N.real,ex] using k
end Data
end Tang.Mirror
end
end
section
open Set MeasureTheory MeasureTheory.Measure Polynomial ENNReal Metric Filter Topology Erdos1044
open scoped Real
section
namespace Tang
namespace Schur
noncomputable def margin:ℝ:=1/10^12
lemma margin_pos:0 < margin:=by unfold margin; norm_num
lemma smallRadial {n:ℕ} {p:ℂ[X]} {F:ℂ → ℂ} (S:Inverse n p F)
    (hn:100 ≤ n):(n:ℝ)^2*(1-‖p.eval 0‖) ≤ 1/10^15:=by
  have v:(100:ℝ) ≤ n:=by exact_mod_cast hn
  have s:10 ≤ Real.sqrt (n:ℝ):=(Real.le_sqrt (by norm_num) (by linarith)).mpr (by linarith)
  have E:2.7^48 ≤ Real.exp (2*(2.76*10-3.30)):=by
    apply (pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]:2.7 ≤ Real.exp 1)
      48).trans
    rw [← Real.exp_natCast_mul]
    exact Real.exp_le_exp.mpr (by norm_num)
  have t:=Pulse.tail (by norm_num:(2:ℝ) ≤ 10) s
    (by norm_num:(0:ℝ) ≤ 1/10^15) (by linarith)
  rw [show (4:ℕ) = 2*2 from rfl,pow_mul,Real.sq_sqrt (by linarith:(0:ℝ) ≤ n)] at t
  have d:2*(n:ℝ)^2 < 1/10^15 * Real.exp (2*Pulse.width n):=t
  have b:1-‖p.eval 0‖ ≤ 2/Real.exp (2*Pulse.width n):=by
    linarith [Pulse.atanLower (Pulse.width n),S.terminal]
  refine (mul_le_mul_of_nonneg_left b (sq_nonneg _)).trans ?_
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
  linarith
lemma smallLog {n:ℕ} {p:ℂ[X]} {F:ℂ → ℂ} (S:Inverse n p F)
    (hn:100 ≤ n):-margin/n ≤ Real.log ‖p.eval 0‖:=by
  have q:(100:ℝ) ≤ n:=by exact_mod_cast hn
  have v:=S.pos
  have d:=smallRadial S hn
  have s:=S.pUpper
  have k:=mul_le_mul_of_nonneg_right (show (n:ℝ) ≤ (n:ℝ)^2 by nlinarith)
    (sub_nonneg.mpr s)
  have r:(1:ℝ)/2 ≤ ‖p.eval 0‖:=by nlinarith
  have z:0 < ‖p.eval 0‖:=norm_pos_iff.mpr S.atZero
  have l:=Real.log_le_sub_one_of_pos (inv_pos.mpr z)
  rw [Real.log_inv,inv_eq_one_div,le_sub_iff_add_le,le_div_iff₀ z] at l
  rw [div_le_iff₀ v]
  apply le_of_mul_le_mul_right _ z
  unfold margin
  nlinarith [mul_le_mul_of_nonneg_right l v.le]
end Schur
open scoped Classical ComplexConjugate
open Tang.Schur
namespace Mirror.Data
variable {n:ℕ} {p:ℂ[X]} {F g:ℂ → ℂ} (M:Data n p F g)
include M
lemma logRoots (hn:100 ≤ n) (i:Fin n) :
    |Real.log ‖M.A.a i‖| ≤ margin/n:=by
  have b:=smallLog M.S.toInverse hn
  have r:=norm_pos_iff.mpr M.S.toInverse.atZero
  have z:=norm_pos_iff.mpr (M.root_ne i)
  have h:=Real.log_nonpos (mul_pos z r).le (M.root_hi i)
  rw [Real.log_mul z.ne' r.ne'] at h
  rw [neg_div] at b
  exact abs_le.mpr ⟨b.trans (Real.log_le_log r (M.A.bound i)),by linarith⟩
end Mirror.Data
end Tang
end
section
namespace Tang
namespace Schur
noncomputable def off (w:ℂ):=w + 2*margin
noncomputable def point (n:ℕ) (w:ℂ):=Complex.exp (-w/n)
noncomputable def raw (n:ℕ) (p:ℂ[X]) (F:ℂ → ℂ) (w:ℂ) :=
  Q p F (point n w)
noncomputable def rate (n:ℕ) (p:ℂ[X]) (F:ℂ → ℂ) (w:ℂ) :=
  logDeriv (raw n p F) (off w)
noncomputable def pick (n:ℕ) (p:ℂ[X]) (F:ℂ → ℂ) (w:ℂ) :=
  rate n p F w/(1+rate n p F w)
lemma point_abs (n:ℕ) (w:ℂ) :
    ‖point n w‖ = Real.exp (-w.re/n):=by
  rw [point,Complex.norm_exp,Complex.div_natCast_re,Complex.neg_re]
lemma Qdiff (p:ℂ[X]) (F:ℂ → ℂ):Differentiable ℂ (Q p F) :=
  fun _ => (p.differentiable.differentiableAt.comp _
    (differentiableAt_id.const_mul (F 0))).div_const _
lemma pointD (n:ℕ) (w:ℂ):HasDerivAt (point n) (-point n w/n) w:=by
  convert (((hasDerivAt_id' w).neg).div_const (n:ℂ)).cexp using 1
  all_goals first | rfl | (simp only [point,Pi.neg_apply];ring)
lemma rawD (n:ℕ) (p:ℂ[X]) (F:ℂ → ℂ) (w:ℂ) :
    HasDerivAt (raw n p F) (deriv (Q p F) (point n w)*(-point n w/n)) w :=
  (Qdiff p F (point n w)).hasDerivAt.comp w (pointD n w)
lemma raw_log (n:ℕ) (p:ℂ[X]) (F:ℂ → ℂ) (w:ℂ) :
    logDeriv (raw n p F) w = logDeriv (Q p F) (point n w)*(-point n w/n):=by
  rw [logDeriv_apply,logDeriv_apply,(rawD n p F w).deriv,raw]
  ring
lemma fractional {z a:ℂ} (h:‖z‖ < ‖a‖):-1/2 < ((z-a)⁻¹ * (-z)).re:=by
  have q:z-a ≠ 0:=sub_ne_zero.mpr (fun e => h.ne (congrArg _ e))
  have v:=(sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr h
  rw [Complex.sq_norm,Complex.sq_norm,Complex.normSq_apply,Complex.normSq_apply] at v
  rw [mul_comm,← div_eq_mul_inv,Complex.div_re,← add_div,
    lt_div_iff₀ (Complex.normSq_pos.mpr q)]
  simp only [Complex.normSq_apply,Complex.sub_re,Complex.sub_im,Complex.neg_re,Complex.neg_im]
  linarith
lemma rate_bound {z:ℂ} (h:-1/2 < z.re):‖z‖ < ‖1+z‖:=by
  rw [← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)]
  simp only [Complex.sq_norm,Complex.normSq_apply,Complex.add_re,Complex.add_im,
    Complex.one_re,Complex.one_im]
  linarith
end Schur
open scoped Classical ComplexConjugate
open Tang.Schur
namespace Mirror.Data
variable {n:ℕ} {p:ℂ[X]} {F g:ℂ → ℂ} (M:Data n p F g)
variable {w:ℂ}
include M
lemma offNorm (hn:100 ≤ n) (hw:0 ≤ w.re) (i:Fin n) :
    ‖point n (off w)‖ < ‖M.A.a i‖:=by
  rw [point_abs,← Real.lt_log_iff_exp_lt (norm_pos_iff.mpr (M.root_ne i))]
  refine lt_of_lt_of_le ?_ (neg_le_of_abs_le (M.logRoots hn i))
  rw [← neg_div,off,Complex.add_re,Complex.mul_re,Complex.re_ofNat,
    Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
  exact div_lt_div_of_pos_right (by linarith [margin_pos]) M.S.toInverse.pos
lemma raw_ne (hn:100 ≤ n) (hw:0 ≤ w.re):Schur.raw n p F (off w) ≠ 0:=by
  rw [Schur.raw,M.A.form]
  exact mul_ne_zero M.A.lead_ne (Finset.prod_ne_zero_iff.mpr
    (fun i _ => sub_ne_zero.mpr fun e => (M.offNorm hn hw i).ne (congrArg _ e)))
lemma positive (hn:100 ≤ n) (hw:0 ≤ w.re):-1/2 < (rate n p F w).re:=by
  have h:Q p F (point n (off w)) ≠ 0:=M.raw_ne hn hw
  rw [rate,raw_log,M.A.inverse_sum h,← mul_div_assoc,Complex.div_natCast_re,
    lt_div_iff₀ M.S.toInverse.pos,Finset.sum_mul,Complex.re_sum]
  have:NeZero n:=⟨by omega⟩
  have v:=Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
    (fun i _ => fractional (M.offNorm hn hw i))
  simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    mul_comm (n:ℝ)] using v
lemma picked (hn:100 ≤ n) (hw:w ∈ right):‖pick n p F w‖ ≤ 1:=by
  have q:=rate_bound (M.positive hn (show 0 < w.re from hw).le)
  rw [pick,norm_div,div_le_one ((norm_nonneg _).trans_lt q)]
  exact q.le
lemma pick_diff (hn:100 ≤ n):DifferentiableOn ℂ (pick n p F) right:=by
  have d:Differentiable ℂ (Schur.raw n p F):=fun w => (rawD n p F w).differentiableAt
  have u:DifferentiableOn ℂ off right:=differentiableOn_id.add_const _
  have a:DifferentiableOn ℂ (rate n p F) right:=by
    have j:=d.deriv
    exact (j.differentiableOn.comp u (mapsTo_univ _ _)).div
      (d.differentiableOn.comp u (mapsTo_univ _ _))
      (fun w hw => M.raw_ne hn (show 0 < w.re from hw).le)
  exact a.div ((differentiableOn_const 1).add a) fun w hw =>
    norm_pos_iff.mp ((norm_nonneg _).trans_lt
      (rate_bound (M.positive hn (show 0 < w.re from hw).le)))
end Mirror.Data
end Tang
end
section
namespace Tang
open Tang.Path Tang.GammaTest
open scoped ComplexConjugate
namespace Schur
variable {n:ℕ} {p:ℂ[X]} {F g:ℂ → ℂ} {v b:ℝ}
lemma norm_logD {h:ℝ → ℂ} {d:ℂ} (s:HasDerivAt h d v) (nz:h v ≠ 0) :
    HasDerivAt (fun t => Real.log ‖h t‖) (d/h v).re v:=by
  have r:=(s.norm_sq.log (pow_ne_zero 2 (norm_ne_zero_iff.mpr nz))).div_const 2
  have e:(fun t => Real.log ‖h t‖) = fun t => Real.log (‖h t‖^2)/2:=by
    funext t
    rw [Real.log_pow]
    push_cast
    ring
  rw [e]
  convert r using 1
  (rw [Complex.inner,Complex.mul_re,Complex.conj_re,Complex.conj_im,
    Complex.div_re,Complex.normSq_eq_norm_sq]; ring)
noncomputable def axis (n:ℕ) (p:ℂ[X]) (F:ℂ → ℂ) (v:ℝ) :=
  -(n:ℝ)*Real.log ‖z p F v‖
noncomputable def cross (n:ℕ) (p:ℂ[X]) (F:ℂ → ℂ) (v:ℝ) :=
  -(n:ℂ)*Complex.log (z p F v) - 2*margin
variable (S:Spin n p F g)
lemma cross_re (n:ℕ) (p:ℂ[X]) (F:ℂ → ℂ) (v:ℝ) :
    (cross n p F v).re = axis n p F v - 2*margin:=by
  simp [cross,axis,Complex.log_re]
include S
lemma point_cross (hv:0 ≤ v):point n (off (cross n p F v)) = z p F v:=by
  have np:=S.high
  have nz:(n:ℂ) ≠ 0:=by exact_mod_cast (by omega:n ≠ 0)
  rw [point,off,cross,sub_add_cancel,neg_mul,neg_neg,mul_div_cancel_left₀ _ nz,
    Complex.exp_log (S.pathNe hv)]
lemma axisD (hv:0 ≤ v) :
    HasDerivAt (axis n p F) (du n g v/z p F v).re v:=by
  have nz:(n:ℂ) ≠ 0:=Nat.cast_ne_zero.mpr (show n ≠ 0 by have:=S.high; omega)
  have d:HasDerivAt (z p F) (du n g v/(-(n:ℂ))) v:=by
    have q:=(S.pathD hv).div_const (-(n:ℂ))
    simpa only [du,Pi.div_apply,mul_div_cancel_left₀ _ (neg_ne_zero.mpr nz)] using! q
  have h:=(norm_logD d (S.pathNe hv)).const_mul (-(n:ℝ))
  rw [← Complex.re_ofReal_mul,Complex.ofReal_neg,Complex.ofReal_natCast,← mul_div_assoc,
    mul_div_cancel₀ _ (neg_ne_zero.mpr nz)] at h
  exact h
lemma rate_speed (hv:0 < v) :
    rate n p F (cross n p F v)*(du n g v / z p F v) = (Real.exp (-v):ℂ)/t v:=by
  have hz:=S.pathNe hv.le
  have nt:(t v:ℂ) ≠ 0:=Complex.ofReal_ne_zero.mpr (tPos hv).ne'
  have nz:(n:ℂ) ≠ 0:=Nat.cast_ne_zero.mpr (show n ≠ 0 by have:=S.high; omega)
  rw [rate,raw_log,point_cross S hv.le,logDeriv_apply,S.pathEq hv.le]
  have w:=deriv_arc S hv.le
  field_simp
  linear_combination -w
end Schur
end Tang
end
section
namespace Tang
open Tang.Path Tang.GammaTest
open scoped ComplexConjugate
namespace Schur
variable {n:ℕ} {p:ℂ[X]} {F g:ℂ → ℂ} {v b:ℝ}
lemma moving_strip {f h:ℝ → ℝ} {L T a:ℝ} (hT:a ≤ T)
    (df:∀ v,a ≤ v → HasDerivAt f (h v) v)
    (ha:f a ≤ L-1) (hh:L+1 ≤ f T) :
    ∃ v,a ≤ v ∧ |f v-L| ≤ 1 ∧ 2*Real.exp a*Real.exp (-v) ≤ h v:=by
  have cf:ContinuousOn f (Icc a T) :=
    fun s hs => (df s hs.1).continuousAt.continuousWithinAt
  let C:=Icc a T ∩ f ⁻¹' Ici (L+1)
  have cc:IsCompact C:=isCompact_Icc.of_isClosed_subset
    (cf.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici) inter_subset_left
  obtain ⟨b,hb,z⟩:=cc.exists_isMinOn ⟨T,right_mem_Icc.mpr hT,hh⟩ continuousOn_id
  let D:=Icc a b ∩ f ⁻¹' Iic (L-1)
  have cd:IsCompact D:=isCompact_Icc.of_isClosed_subset
    ((cf.mono (Icc_subset_Icc (le_refl a) hb.1.2)).preimage_isClosed_of_isClosed
      isClosed_Icc isClosed_Iic) inter_subset_left
  obtain ⟨r,hr,k⟩:=cd.exists_isMaxOn ⟨a,left_mem_Icc.mpr hb.1.1,ha⟩ continuousOn_id
  have u:f r ≤ L-1:=hr.2
  have l:L+1 ≤ f b:=hb.2
  have lt:r < b:=hr.1.2.lt_of_ne (fun h => by rw [h] at u;linarith)
  let F (v:ℝ):=f v - 2*Real.exp a * t v
  let H (v:ℝ):=h v - 2*Real.exp a * Real.exp (-v)
  have hd:∀ v ∈ Icc r b,HasDerivAt F (H v) v :=
    fun v hv => (df v (hr.1.1.trans hv.1)).sub ((td v).const_mul _)
  have hc:ContinuousOn F (Icc r b):=fun v hv => (hd v hv).continuousAt.continuousWithinAt
  obtain ⟨w,hw,q⟩:=exists_hasDerivAt_eq_slope F H lt hc fun v hv => hd v (Ioo_subset_Icc_self hv)
  have aw:=hr.1.1.trans hw.1.le
  have low:L-1 < f w:=by
    by_contra! h
    exact hw.1.not_ge (k (show w ∈ D from ⟨⟨aw,hw.2.le⟩,h⟩))
  have high:f w < L+1:=by
    by_contra! h
    exact hw.2.not_ge (z (show w ∈ C from ⟨⟨aw,hw.2.le.trans hb.1.2⟩,h⟩))
  refine ⟨w,aw,abs_le.mpr ⟨by linarith,by linarith⟩,?_⟩
  apply sub_nonneg.mp
  change 0 ≤ H w
  rw [q]
  refine div_nonneg ?_ (sub_nonneg.mpr lt.le)
  have s:Real.exp a*Real.exp (-r) ≤ 1:=by
    rw [← Real.exp_add,Real.exp_le_one_iff]
    linarith [hr.1.1]
  unfold F t
  linarith [mul_pos (Real.exp_pos a) (Real.exp_pos (-b))]
variable (S:Spin n p F g)
include S
lemma far {a X:ℝ}:∃ T,a ≤ T ∧ X ≤ axis n p F T:=by
  have c:Tendsto (fun t => ‖z p F t‖) atTop (𝓝 0):=by simpa using S.pathLimit.norm
  obtain ⟨T,u,v,h⟩:=((eventually_ge_atTop a).and ((eventually_ge_atTop (0:ℝ)).and
    (c.eventually (gt_mem_nhds (Real.exp_pos (-X/n)))))).exists
  have r:=Real.log_lt_iff_lt_exp (norm_pos_iff.mpr (S.pathNe v)) |>.mpr h
  rw [lt_div_iff₀ S.toInverse.pos] at r
  refine ⟨T,u,?_⟩
  unfold axis
  linarith
lemma quick {X a:ℝ} (pa:0 < a) (ha:axis n p F a ≤ X + 2*margin - 1) :
    ∃ v,a ≤ v ∧ |(cross n p F v).re-X| ≤ 1 ∧
      2*Real.exp a*Real.exp (-v) ≤ (du n g v/z p F v).re:=by
  obtain ⟨T,t,h⟩:=far (a:=a) (X:=X + 2*margin + 1) S
  obtain ⟨v,hv,s,r⟩:=moving_strip (h:=fun t => (du n g t/z p F t).re)
    t (fun v hv => axisD S (pa.le.trans hv)) ha h
  rw [show axis n p F v - (X+2*margin) = (cross n p F v).re-X by rw [cross_re]; ring] at s
  exact ⟨v,hv,s,r⟩
end Schur
end Tang
end
section
namespace Tang
open Tang.Path Tang.GammaTest
open scoped ComplexConjugate
namespace Schur
variable {n:ℕ} {p:ℂ[X]} {F g:ℂ → ℂ} {v b:ℝ}
lemma gain_bound {r:ℂ} {a:ℝ} (ha:3 < 2*Real.exp a)
    (hr:‖r‖*(2*Real.exp a-2) ≤ 1) :
    ‖r/(1+r)‖ ≤ 1/(2*Real.exp a-3):=by
  have h:=norm_sub_le (1+r) r
  rw [add_sub_cancel_right,norm_one] at h
  have q:‖r‖ < 1:=by nlinarith [norm_nonneg r]
  have t:0 < ‖1+r‖:=by linarith
  rw [norm_div,div_le_div_iff₀ t (by linarith)]
  linarith
variable (S:Spin n p F g)
include S
lemma small_rate {a:ℝ} (ha:0 < a) (hv:a ≤ v)
    (h:2*Real.exp a*Real.exp (-v) ≤ (du n g v/z p F v).re) :
    ‖rate n p F (cross n p F v)‖*(2*Real.exp a-2) ≤ 1:=by
  let r:=rate n p F (cross n p F v)
  have s:=tPos (ha.trans_le hv)
  have d:=congrArg norm (rate_speed S (ha.trans_le hv))
  rw [norm_div,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _),abs_of_pos s] at d
  have p:‖r‖*(2*Real.exp a*Real.exp (-v)) ≤ Real.exp (-v)/t v :=
    (mul_le_mul_of_nonneg_left (h.trans (Complex.re_le_norm _)) (norm_nonneg r)).trans_eq d
  rw [le_div_iff₀ s,show ‖r‖*(2*Real.exp a*Real.exp (-v))*t v =
    ‖r‖*(2*Real.exp a*t v)*Real.exp (-v) by ring] at p
  have q:=le_of_mul_le_mul_right (show ‖r‖*(2*Real.exp a*t v)*Real.exp (-v) ≤
    1*Real.exp (-v) by simpa using p) (Real.exp_pos _)
  refine (mul_le_mul_of_nonneg_left ?_ (norm_nonneg r)).trans q
  have x:Real.exp a*Real.exp (-v) ≤ 1:=by
    rw [← Real.exp_add,Real.exp_le_one_iff]
    linarith
  unfold t
  linarith
lemma test {X a:ℝ} (pa:2 ≤ a) (ha:axis n p F a ≤ X - 1) :
    ∃ v,a ≤ v ∧ |(cross n p F v).re-X| ≤ 1 ∧
      ‖pick n p F (cross n p F v)‖ ≤ 1/(2*Real.exp a-3):=by
  obtain ⟨v,hv,b,j⟩:=quick (X:=X) S (by linarith:0 < a) (by linarith [margin_pos])
  exact ⟨v,hv,b,gain_bound (by linarith [Real.add_one_le_exp a]) (small_rate S
    (by linarith:0 < a) hv j)⟩
end Schur
end Tang
end
section
namespace Tang
open Tang.Path Tang.GammaTest
open scoped ComplexConjugate
namespace Schur
variable {n:ℕ} {p:ℂ[X]} {F g:ℂ → ℂ} {v b:ℝ}
lemma chord_angle {x:ℝ} (hx:|x| ≤ π) :
    x^2 ≤ 2*(1-Real.cos x)*(1+x^2/4):=by
  let u:=|x|/2
  have a:0 ≤ u:=by unfold u; positivity
  have b:u ≤ π/2:=by unfold u;linarith
  have h:Real.sin u ^2 = (1-Real.cos x)/2:=by
    rw [Real.sin_sq_eq_half_sub,show 2*u=|x| by unfold u;ring,Real.cos_abs]
    ring
  have d:u^2*Real.cos u^2 ≤ Real.sin u^2:=by
    rcases b.eq_or_lt with e|e
    · rw [e,Real.cos_pi_div_two]
      simp
    have k:=pow_le_pow_left₀ a (Real.le_tan a e) 2
    have j:=Real.cos_pos_of_mem_Ioo (show u ∈ Ioo (-(π/2)) (π/2) from
      ⟨by linarith [Real.pi_pos],e⟩)
    rwa [Real.tan_eq_sin_div_cos,div_pow (Real.sin u),le_div_iff₀ (sq_pos_of_pos j)] at k
  have t:u^2=x^2/4:=by rw [show u=|x|/2 from rfl,div_pow,sq_abs];ring
  rw [t,show Real.cos u ^2 = 1 - Real.sin u^2 by linarith [Real.sin_sq_add_cos_sq u],h] at d
  linarith
lemma exp_dilute {n U:ℝ} (h:100 ≤ n) :
    n*(Real.exp (U/n)-1) ≤ 100*(Real.exp (U/100)-1):=by
  have p:0 < n:=by linarith
  have b:0 ≤ 1-100/n:=sub_nonneg.mpr ((div_le_one p).mpr h)
  have m:=convexOn_exp.2 (mem_univ (U/100)) (mem_univ 0) (by positivity:0 ≤ 100/n)
    b (by ring)
  simp only [smul_eq_mul,mul_zero,add_zero,Real.exp_zero,mul_one] at m
  rw [show 100/n*(U/100) = U/n by field_simp] at m
  have t:=mul_le_mul_of_nonneg_left m p.le
  field_simp at t
  linarith
noncomputable def arcCost (q U:ℝ) :=
  200*q*(Real.exp (U/100)-1)+q^2*Real.exp (U/100)
lemma arcBound {n q U X:ℝ} (hn:100 ≤ n) (hq:0 ≤ q) (hu:0 ≤ U) (hx:n*X ≤ U) :
    (2*q*(n*(1-Real.exp (-X)))+q^2)/Real.exp (-X) ≤ arcCost q U:=by
  have p:0 < n:=by linarith
  have ex:=Real.exp_le_exp.mpr ((le_div_iff₀ p).mpr (by rwa [mul_comm]:X*n ≤ U))
  have m:=Real.exp_le_exp.mpr (div_le_div_of_nonneg_left hu (by norm_num) hn)
  have l:n*(Real.exp X-1) ≤ 100*(Real.exp (U/100)-1) :=
    (mul_le_mul_of_nonneg_left (sub_le_sub_right ex 1) p.le).trans (exp_dilute hn)
  rw [Real.exp_neg,div_inv_eq_mul,arcCost]
  have h:=mul_le_mul_of_nonneg_left (ex.trans m) (sq_nonneg q)
  have e:0 < Real.exp X:=Real.exp_pos _
  calc
    _ = 2*q*(n*(Real.exp X-1))+q^2*Real.exp X:=by field_simp
    _ ≤ _:=by linarith [mul_le_mul_of_nonneg_left l hq]
end Schur
end Tang
end
section
namespace Tang
open Tang.Path Tang.GammaTest
open scoped ComplexConjugate
namespace Schur
variable {n:ℕ} {p:ℂ[X]} {F g:ℂ → ℂ} {v b:ℝ}
open Tang.Mirror Tang.PairInterp Tang.Mellin
lemma scale_angle {n x B Y:ℝ} (hn:100 ≤ n) (hx:|x| ≤ π) (hy:0 ≤ Y)
    (hb:n^2*(2*(1-Real.cos x)) ≤ B) (h:B*(1+Y^2/40000) ≤ Y^2) :
    |n*x| ≤ Y:=by
  have b:0 ≤ B:=(mul_nonneg (sq_nonneg _) (by linarith [Real.cos_le_one x])).trans hb
  have u:1+x^2/4 ≤ 1+(n*x)^2/40000:=by
    rw [mul_pow]
    linarith [mul_le_mul_of_nonneg_right (show (100:ℝ)^2 ≤ n^2 by nlinarith) (sq_nonneg x)]
  have a:(n*x)^2 ≤ B*(1+(n*x)^2/40000):=by
    conv_lhs => rw [mul_pow]
    refine (mul_le_mul_of_nonneg_left (chord_angle hx) (sq_nonneg n)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul hb u (by positivity) b
  have i:=mul_le_mul_of_nonneg_right a (show 0 ≤ 1+Y^2/40000 by positivity)
  have j:=mul_le_mul_of_nonneg_right h (show 0 ≤ 1+(n*x)^2/40000 by positivity)
  apply (sq_le_sq₀ (abs_nonneg _) hy).mp
  rw [sq_abs]
  linarith
lemma heightBound (S:Spin n p F g) (hn:100 ≤ n)
    {q U Y:ℝ} (hq:0 ≤ q) (hu:0 ≤ U) (hy:0 ≤ Y)
    (h:2*lineSq (oddPart g) ≤ q)
    (hv:0 ≤ v) (hl:axis n p F v ≤ U)
    (hs:arcCost q U*(1+Y^2/40000) ≤ Y^2) :
    |(cross n p F v).im| ≤ Y:=by
  have pn:(100:ℝ) ≤ n:=by exact_mod_cast hn
  have nn:=S.toInverse.pos
  have d:(cross n p F v).im = n*(logPoint p F v).im:=by
    simp [cross,logPoint]
  rw [d]
  refine scale_angle pn (log_angle p F v) hy ?_ hs
  have c:=log_chord S h le_rfl hv
  rw [log_zero S,delta,angleBudget,Complex.zero_im,Complex.zero_re,sub_zero,
    neg_zero,Real.exp_zero,mul_one] at c
  have t:=le_trans c (min_le_right _ _)
  have j:n*(logPoint p F v).re ≤ U:=by rw [log_real,mul_neg,← neg_mul];exact hl
  refine le_trans ?_ (arcBound pn hq hu j)
  apply (mul_le_mul_of_nonneg_left t (sq_nonneg (n:ℝ))).trans
  field_simp
  exact le_rfl
end Schur
end Tang
end
section
namespace Tang
open Tang.Path Tang.GammaTest
open scoped ComplexConjugate
namespace Schur
variable {n:ℕ} {p:ℂ[X]} {F g:ℂ → ℂ} {v b:ℝ}
open Tang.Mellin
noncomputable def probeError (v:ℝ):=1/(2*Real.exp v-3)
noncomputable def shade (A c:ℝ):=1/2000 + 1999/2000 * Real.exp (-(A*c))
structure Chart (q A R:ℝ) {ι:Type} [Fintype ι] (x v y:ι → ℝ):Prop where
  first:∀ i,2 < x i
  late:∀ i,2 ≤ v i
  spaced:∀ i j,j ≠ i → 2 < |x i-x j|
  above:∀ i,0 ≤ y i
  height:∀ i,arcCost q (x i+1.000001) * (1+y i^2/40000) ≤ y i^2
  price:budget x (probeError ∘ v) ≤ 1/5000
  power:A ≤ ∑ i,slope R (x i) (y i)
lemma point_estimate (S:Spin n p F g) (hn:100 ≤ n)
    {q X Y:ℝ} (hq:0 ≤ q) (h:2*lineSq (oddPart g) ≤ q)
    (hv:2 ≤ v) (hx:2 < X) (hy:0 ≤ Y)
    (hu:arcCost q (X+1.000001) * (1+Y^2/40000) ≤ Y^2)
    (hz:axis n p F v ≤ X-1) :
    ∃ a ∈ right,|a.re-X| ≤ 1 ∧ |a.im| ≤ Y ∧ ‖pick n p F a‖ ≤ probeError v:=by
  obtain ⟨w,b,l,d⟩:=test S hv hz
  have pos:0 < (cross n p F w).re:=by linarith [(abs_le.mp l).1]
  have t:axis n p F w ≤ X+1.000001:=by
    have r:=(abs_le.mp l).2
    rw [cross_re,margin] at r
    linarith
  exact ⟨_,pos,l,heightBound S hn hq (by linarith:0 ≤ X+1.000001)
    hy h (by linarith:0 ≤ w) t hu,d⟩
theorem Chart.shade_bound {ι:Type} [Fintype ι] (S:Spin n p F g) (hn:100 ≤ n)
    {q R A:ℝ} {x v y:ι → ℝ} (t:Chart q A R x v y)
    (hq:0 ≤ q) (h:2*lineSq (oddPart g) ≤ q)
    (hz:∀ i,axis n p F (v i) ≤ x i-1)
    {w:ℂ} (hw:w ∈ right) (hr:‖w‖ = R) :
    ‖pick n p F w‖ ≤ shade A (w.re/R):=by
  obtain ⟨M⟩:=Tang.Mirror.data S
  choose u hu hx hy hd using fun i => point_estimate S hn hq h (t.late i)
    (t.first i) (t.above i) (t.height i) (hz i)
  exact grid hu hx hy t.power t.spaced (M.pick_diff hn) (fun _ e => M.picked hn e)
    hd t.price hw hr
end Schur
end Tang
end
section
namespace Tang
open Tang.Path Logistic Mean Bose Profile Exposure
namespace High
variable {n:ℕ} {p:ℂ[X]} {F g:ℂ → ℂ} {v h:ℝ}
lemma high (hn:100 ≤ n):(100:ℝ) ≤ n:=by exact_mod_cast hn
lemma reciprocal (hn:100 ≤ n):(n:ℝ)⁻¹ ∈ Ioc (0:ℝ) 0.01 :=
  ⟨inv_pos.mpr (by linarith [high hn]),(inv_le_comm₀ (by linarith [high hn])
    (by norm_num)).mpr (by linarith [high hn])⟩
lemma piLow:9.8696 < π^2:=by nlinarith [Real.pi_gt_d6]
lemma Dlow:D0 ≤ 0.20266:=by
  rw [D0,div_le_iff₀ (by positivity)]
  linarith [piLow]
lemma thetaLow (hn:100 ≤ n):0.999876 ≤ sigma n:=by
  obtain ⟨p,h⟩:=reciprocal hn
  rw [Constants.sigma_cos]
  refine le_trans ?_ (Constants.cos_decimal p (by linarith)).1
  nlinarith
lemma density (hn:100 ≤ n):rho n ≤ 1:=by
  have b:8 ≤ n:=by omega
  rw [rho,div_le_one (constantPos b),← one_div]
  exact Constants.model_lower b
lemma jBound (hn:100 ≤ n):M2 n ≤ 0.149:=by
  rw [M2]
  linarith [density hn]
lemma expFloor (hh:h ∈ Ioc (0:ℝ) 0.01) :
    1 ≤ (1+h)*Real.exp (-0.76*h):=by
  have p:0 ≤ 1+h:=by linarith [hh.1]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-0.76*h)) p)
  nlinarith [hh.1,hh.2]
lemma jLow (hn:100 ≤ n):0.585 ≤ M1 n:=by
  have cp:=constantPos (show 8 ≤ n by omega)
  have j:=(Real.log_pos (by norm_num:(1:ℝ)<2)).ne'
  have e:M1 n = π^2 * sigma n * ((1+(n:ℝ)⁻¹)*Real.exp (-0.76*(n:ℝ)⁻¹)) /
      (12*constantC n):=by
    rw [M1,mStar,rho]
    field_simp
    ring
  rw [e,le_div_iff₀ (by positivity)]
  have p:0 ≤ π^2*sigma n:=by
    have:=thetaLow hn
    have hs:0 ≤ sigma n:=by linarith
    positivity
  refine le_trans ?_ (le_mul_of_one_le_right p (expFloor (reciprocal hn)))
  have r:=mul_le_mul piLow.le (thetaLow hn) (by norm_num) (sq_nonneg _)
  linarith [Constants.model_high hn]
lemma nuRange (hh:h ∈ Ioc (0:ℝ) 0.01):nu h ∈ Icc (1:ℝ) (1+0.414*h^2):=by
  have p:=hh.1
  have h2:h^2 ≤ 0.0001:=by nlinarith [hh.2]
  have z:0 < π*h/2:=by positivity
  have e:(π*h/2)^2 ≤ 2.4675*h^2 :=
    by linarith [mul_le_mul_of_nonneg_right Constants.pi_square.2 (sq_nonneg h)]
  have l:π*h/2*(1-0.41125*h^2) ≤ Real.sin (π*h/2):=by
    refine le_trans ?_ (Real.sin_ge_sub_cube z.le)
    linarith [mul_le_mul_of_nonneg_left e z.le]
  have r:0 < Real.sin (π*h/2):=lt_of_lt_of_le (mul_pos z (by linarith)) l
  rw [nu]
  refine ⟨(one_le_div r).mpr (Real.sin_le z.le),(div_le_iff₀ r).mpr ?_⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_left l (show 0 ≤ 1+0.414*h^2 by positivity))
  have b:1 ≤ (1+0.414*h^2)*(1-0.41125*h^2):=by
    linarith [mul_le_mul_of_nonneg_left h2 (sq_nonneg h),sq_nonneg h]
  linarith [mul_le_mul_of_nonneg_left b z.le]
end High
end Tang
end
section
namespace Tang
open Tang.Path Logistic Mean Bose Profile Exposure
namespace High
variable {n:ℕ} {p:ℂ[X]} {F g:ℂ → ℂ} {v h:ℝ}
lemma from_zero (f d:ℝ → ℝ) (hf:∀ x,HasDerivAt f (d x) x)
    (hz:f 0 = 0) (hp:∀ x,0 ≤ x → 0 ≤ d x) (hh:0 ≤ h):0 ≤ f h:=by
  have m:MonotoneOn f (Ici 0):=monotoneOn_of_deriv_nonneg (convex_Ici _)
    (fun x _ => (hf x).continuousAt.continuousWithinAt)
    (fun x _ => (hf x).differentiableAt.differentiableWithinAt) (by
      intro x hx
      rw [(hf x).deriv]
      exact hp x (interior_subset hx))
  exact hz.symm.trans_le (m (by simp:(0:ℝ) ∈ Ici 0) (mem_Ici.mpr hh) hh)
lemma second (p:0 ≤ h):0 ≤ h*Real.cosh h - Real.sinh h:=by
  refine from_zero (fun x => x*Real.cosh x-Real.sinh x) (fun x => x*Real.sinh x) ?_
    (by simp) (fun x hx => mul_nonneg hx (Real.sinh_nonneg_iff.mpr hx)) p
  intro x
  convert ((hasDerivAt_id' x).mul (Real.hasDerivAt_cosh x)).sub
    (Real.hasDerivAt_sinh x) using 1
  ring
lemma first (p:0 ≤ h):0 ≤ h*Real.sinh h - 2*Real.cosh h + 2:=by
  refine from_zero (fun x => x*Real.sinh x-2*Real.cosh x+2)
    (fun x => x*Real.cosh x-Real.sinh x) ?_ (by simp) (fun _ u => second u) p
  intro x
  convert (((hasDerivAt_id' x).mul (Real.hasDerivAt_sinh x)).sub
    ((Real.hasDerivAt_cosh x).const_mul 2)).add_const 2 using 1
  ring
lemma hyper (p:0 ≤ h):0 ≤ h*Real.cosh h + 2*h - 3*Real.sinh h:=by
  refine from_zero (fun x => x*Real.cosh x+2*x-3*Real.sinh x)
    (fun x => x*Real.sinh x-2*Real.cosh x+2) ?_ (by simp) (fun _ u => first u) p
  intro x
  convert (((hasDerivAt_id' x).mul (Real.hasDerivAt_cosh x)).add
    ((hasDerivAt_id' x).const_mul 2)).sub ((Real.hasDerivAt_sinh x).const_mul 3) using 1
  ring
lemma prefixShape (p:0 ≤ h) :
    2 * (1-Real.exp (-h)-h*Real.exp (-h)) ≤ (1+h/3)*(1-Real.exp (-h))^2:=by
  have r:=mul_nonneg (Real.exp_pos (-h)).le (hyper p)
  rw [Real.cosh_eq,Real.sinh_eq] at r
  have t:Real.exp (-h) * Real.exp h = 1:=by rw [← Real.exp_add,neg_add_cancel,Real.exp_zero]
  linear_combination (2/3)*r-(1-h/3)*t
lemma prefixFactor (hn:8 ≤ n) (p:0 < v) :
    2 * (n:ℝ) * (dur n v - v*slow n v) / dur n v ^ 2 ≤ 1+v/n/3:=by
  have t:=positiveN hn
  have d:=durPos hn p
  have h:=mul_le_mul_of_nonneg_left (prefixShape (div_nonneg p.le t.le)) (sq_nonneg (n:ℝ))
  rw [div_le_iff₀ (sq_pos_of_pos d),dur,slow,neg_div]
  field_simp at h ⊢
  linarith
lemma thetaUp (hn:100 ≤ n):nu (n:ℝ)⁻¹ ≤ 1.0000415 ∧
    nu (n:ℝ)⁻¹ * n ≤ n + 0.00414:=by
  obtain ⟨hp,b⟩:=reciprocal hn
  have j:=(nuRange ⟨hp,b⟩).2
  constructor
  · nlinarith
  have t:=high hn
  have s:((n:ℝ)⁻¹)^2*n = (n:ℝ)⁻¹:=by
    have:(0:ℝ)<n:=by linarith
    field_simp
  linarith [mul_le_mul_of_nonneg_right j (Nat.cast_nonneg n)]
lemma normUpper (hn:100 ≤ n) (p:0 < v) :
    U n v ≤ 0.39044 + 1.0000415*v/3:=by
  obtain ⟨r,j⟩:=thetaUp hn
  have e:=(nuRange (reciprocal hn)).1
  have npos:0 < (n:ℝ):=by linarith [high hn]
  have u:=mul_le_mul_of_nonneg_left (prefixFactor (by omega:8 ≤ n) p)
    (mul_nonneg (by linarith:0 ≤ nu (n:ℝ)⁻¹) npos.le)
  rw [mul_add,mul_one,show nu (n:ℝ)⁻¹*n*(v/n/3) = nu (n:ℝ)⁻¹*v/3 by field_simp] at u
  rw [U,offset]
  linarith [mul_le_mul_of_nonneg_right r p.le,Constants.log_decimal.2]
end High
end Tang
end
section
namespace Tang
open Tang.Path Logistic Mean Bose Profile Exposure
namespace High
variable {n:ℕ} {p:ℂ[X]} {F g:ℂ → ℂ} {v h:ℝ}
variable {X E:ℝ}
lemma secant (p:0 < v) (r:v ≤ X) (h:ℝ) :
    X * (Real.exp (v*h)-1) ≤ v * (Real.exp (X*h)-1):=by
  have x:=p.trans_le r
  have b:0 ≤ 1-v/X:=sub_nonneg.mpr ((div_le_one x).mpr r)
  have m:=convexOn_exp.2 (mem_univ (X*h)) (mem_univ 0) (div_nonneg p.le x.le)
    b (by ring)
  simp only [smul_eq_mul,mul_zero,add_zero,Real.exp_zero,mul_one] at m
  rw [show v/X*(X*h) = v*h by field_simp] at m
  have t:=mul_le_mul_of_nonneg_left m x.le
  field_simp at t
  linarith
lemma travel_mono (p:0 < v) (r:v ≤ X) :
    AntitoneOn (fun h => t (X*h)/t (v*h)) (Ioi 0):=by
  have d (h:ℝ) (hh:h ∈ Ioi 0) :
      HasDerivAt (fun k => t (X*k)/t (v*k))
      ((Real.exp (-(X*h))*X*t (v*h)-t (X*h)*(Real.exp (-(v*h))*v))/(t (v*h))^2) h:=by
    have a (Y:ℝ):HasDerivAt (fun k => t (Y*k)) (Real.exp (-(Y*h))*Y) h:=by
      simpa using! (td (Y*h)).comp h ((hasDerivAt_id' h).const_mul Y)
    exact (a X).div (a v) (tPos (mul_pos p hh)).ne'
  refine antitoneOn_of_deriv_nonpos (convex_Ioi _)
    (fun h m => (d h m).continuousAt.continuousWithinAt)
    (fun h m => (d h (interior_subset m)).differentiableAt.differentiableWithinAt) ?_
  intro h m
  rw [(d h (interior_subset m)).deriv]
  apply div_nonpos_of_nonpos_of_nonneg _ (sq_nonneg _)
  simp only [t,Real.exp_neg]
  field_simp
  rw [mul_comm h v]
  linarith [secant p r h]
lemma travel (hn:100 ≤ n) (p:0 < v) (r:v ≤ X)
    (h:E*(1-Real.exp (-v/100)) ≤ 1-Real.exp (-X/100)) :
    dur n v * E ≤ dur n X:=by
  have a:=reciprocal hn
  have b:=travel_mono p r a.1 (show (0.01:ℝ) ∈ Ioi 0 by norm_num) a.2
  have m:E ≤ t (X*0.01)/t (v*0.01):=by
    rw [le_div_iff₀ (tPos (by positivity:0<v*0.01)),t,t,
      show -(v*0.01) = -v/100 by ring,show -(X*0.01) = -X/100 by ring]
    exact h
  have d:=m.trans b
  rw [le_div_iff₀ (tPos (mul_pos p a.1)),t,t,← div_eq_mul_inv,
    ← div_eq_mul_inv,← neg_div,← neg_div] at d
  rw [dur,dur,slow,slow,mul_assoc,mul_comm _ E]
  exact mul_le_mul_of_nonneg_left d (Nat.cast_nonneg _)
lemma travel_axis (S:Spin n p F g) (hn:100 ≤ n) (hv:0 < v) (r:v ≤ X)
    (pe:pay n (x n g) 0 v ≤ dur n v * E)
    (h:E*(1-Real.exp (-v/100)) ≤ 1-Real.exp (-X/100)) :
    Schur.axis n p F v ≤ X:=by
  have t:=pe.trans (travel hn hv r h)
  have np:=S.toInverse.pos
  have u:1-‖z p F v‖ ≤ 1-Real.exp (-X/n):=by
    apply le_of_mul_le_mul_left _ np
    unfold dur slow at t
    linarith [S.location hv.le,payNN hv.le n (y n g),mul_le_mul_of_nonneg_left
      (Complex.re_le_norm (z p F v)) np.le]
  have j:=Real.log_le_log (Real.exp_pos (-X/n)) (show Real.exp (-X/n) ≤ ‖z p F v‖ by linarith)
  rw [Real.log_exp,div_le_iff₀ np] at j
  unfold Schur.axis
  linarith
end High
end Tang
end
section
namespace Tang
open Tang.Path Logistic Mean Bose Profile Exposure
namespace High
variable {n:ℕ} {p:ℂ[X]} {F g:ℂ → ℂ} {v h:ℝ}
lemma duration (hi:8 ≤ n) (p:0 < v) :
    1/dur n v ≤ 1/v + 1/n:=by
  have d:=durPos hi p
  have z:=positiveN hi
  have b:=Real.add_one_le_exp (v/n)
  unfold dur slow at d ⊢
  rw [neg_div,Real.exp_neg] at d ⊢
  rw [div_le_iff₀ d]
  field_simp at b ⊢
  nlinarith
noncomputable def smallK (v:ℝ):=v/3-0.46
lemma small_kernel (hn:100 ≤ n) (l:12 ≤ v) (u:v ≤ 200) :
    K n v 0 0 ≤ smallK v:=by
  have p:0 < v:=by linarith
  have i:8 ≤ n:=by omega
  have a:=duration i p
  have t:loss n v ≤ 0.703*(1/12+0.01):=by
    rw [loss]
    have m:1/v+(1:ℝ)/n ≤ 1/12+0.01 :=
      add_le_add (one_div_le_one_div_of_le (by norm_num) l)
        (by simpa only [one_div] using (reciprocal hn).2)
    have x:=div_le_div_of_nonneg_right
      (mul_le_of_le_one_right (by norm_num:(0:ℝ) ≤ 0.703) (density hn))
      (durPos i p).le
    rw [div_eq_mul_one_div 0.703] at x
    exact x.trans (mul_le_mul_of_nonneg_left (a.trans m) (by norm_num))
  rw [K,smallK]
  ring_nf
  linarith [normUpper hn p,jLow hn,jBound hn]
lemma variance_const (hn:100 ≤ n) :
    D0 * nu ((n:ℝ)⁻¹/2)^2 ≤ 0.20266:=by
  obtain ⟨p,h⟩:=reciprocal hn
  have e:=nuRange (show (n:ℝ)⁻¹/2 ∈ Ioc (0:ℝ) 0.01 from ⟨by positivity,by linarith⟩)
  have s:nu ((n:ℝ)⁻¹/2) ≤ 1.000011:=by nlinarith [e.2]
  have m:=pow_le_pow_left₀ (by linarith [e.1]:0 ≤ nu ((n:ℝ)⁻¹/2)) s 2
  rw [D0,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  linarith [piLow]
lemma mean_majorant (S:Spin n p F g) (hn:100 ≤ n) (l:12 ≤ v) (u:v ≤ 200)
    (hh:h = kappa n g-angular n g) :
    |xMean n g v| ≤ √(1-h/1.406) + √(0.203*h*smallK v):=by
  have p:0 < v:=by linarith
  have z:0 < h:=hh.symm ▸ sub_pos.mpr S.chargeUpper
  have q:=S.hardy.angularNN S.high
  have k:h ≤ kappa n g:=by linarith
  have c:=constantPos S.high
  have b:=Constants.model_high hn
  have a:=div_le_div₀ (by linarith:0 ≤ kappa n g) k c (by linarith:constantC n ≤ 1.406)
  have b0:=(initialUpper S).trans (Real.sqrt_le_sqrt (sub_le_sub_left a 1))
  have r:0 ≤ smallK v:=by unfold smallK;linarith
  have e:H n g * K n v 0 0 ≤ 0.203*h*smallK v:=by
    refine (mul_le_mul_of_nonneg_left (small_kernel hn l u) (Hpos S).le).trans ?_
    apply mul_le_mul_of_nonneg_right _ r
    rw [Mean.H,← hh]
    linarith [mul_le_mul_of_nonneg_left Dlow z.le]
  have d:=(meanDistance S p).trans (Real.sqrt_le_sqrt e)
  exact (abs_le.mpr (by constructor <;> linarith [(abs_le.mp b0).1,(abs_le.mp b0).2,
    (abs_le.mp d).1,(abs_le.mp d).2]))
end High
end Tang
end
section
namespace Tang
open Tang.Path Logistic Mean Bose Profile Exposure
namespace High
variable {n:ℕ} {p:ℂ[X]} {F g:ℂ → ℂ} {v h:ℝ}
noncomputable def avgCost (h v:ℝ) :=
  (1-h/1.406) + 0.203*h*smallK v + 2*√((1-h/1.406)*(0.203*h*smallK v))
noncomputable def spreadCost (v:ℝ):=(v^2/9.86+0.84)*(1/v+0.01)
noncomputable def totalCost (h v:ℝ):=avgCost h v + 0.203*h*spreadCost v
lemma avg_le {b:ℝ} (hv:12 ≤ v) (h0:0 ≤ h) (lh:h ≤ b) (bh:b ≤ 0.45) :
    (√(1-h/1.406) + √(0.203*h*smallK v))^2 ≤ avgCost b v:=by
  have e (w:ℝ):w/1.406 = 500*w/703:=by ring
  have pos:0 ≤ 1-h/1.406:=by rw [e];linarith
  have t:0 ≤ smallK v:=by unfold smallK; linarith
  rw [add_sq,Real.sq_sqrt pos,Real.sq_sqrt (by positivity),mul_assoc 2,
    ← Real.sqrt_mul pos,add_right_comm,avgCost]
  refine add_le_add ?_ (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (by norm_num))
  · unfold smallK
    rw [e,e]
    linarith [mul_nonneg (sub_nonneg.mpr lh) (sub_nonneg.mpr hv)]
  have j:(1-h/1.406)*h ≤ (1-b/1.406)*b:=by
    rw [e,e]
    nlinarith [mul_nonneg (sub_nonneg.mpr lh) (show 0 ≤ 1.406-b-h by linarith)]
  linarith [mul_le_mul_of_nonneg_right j t]
lemma variance_pay (S:Spin n p F g) (hn:100 ≤ n) (p:0 < v)
    (h0:kappa n g-angular n g ≤ h) :
    Mean.H n g * (nu ((n:ℝ)⁻¹/2)^2 * (v^2/(π^2+(v/(2*n))^2) + 0.84)) ≤
      dur n v * (0.203*h*spreadCost v):=by
  have i:=S.high
  have h1:=sub_pos.mpr S.chargeUpper
  have hp:=h1.trans_le h0
  have u:Mean.H n g * nu ((n:ℝ)⁻¹/2)^2 ≤ 0.203*h:=by
    rw [Mean.H,mul_assoc]
    linarith [mul_le_mul_of_nonneg_left (variance_const hn) h1.le]
  have b:v^2/(π^2+(v/(2*n))^2)+0.84 ≤ v^2/9.86+0.84 :=
    add_le_add_left (div_le_div_of_nonneg_left (sq_nonneg _) (by norm_num)
      (by linarith [piLow,sq_nonneg (v/(2*n:ℝ))])) _
  have m:1 ≤ dur n v*(1/v+0.01):=by
    have r:=(duration i p).trans (add_le_add_right
      (show (1:ℝ)/n ≤ 0.01 by simpa only [one_div] using (reciprocal hn).2) (1/v))
    rw [div_le_iff₀ (durPos i p),mul_comm] at r
    exact r
  rw [← mul_assoc]
  refine (mul_le_mul u b (by positivity) (by positivity)).trans ?_
  unfold spreadCost
  linarith [le_mul_of_one_le_right (by positivity:0 ≤ 0.203*h*(v^2/9.86+0.84)) m]
lemma travel_cost (S:Spin n p F g) (hn:100 ≤ n)
    (l:12 ≤ v) (u:v ≤ 200)
    (h0:kappa n g-angular n g ≤ h) (h1:h ≤ 0.45) :
    pay n (x n g) 0 v ≤ dur n v * totalCost h v:=by
  have p:0 < v:=by linarith
  have r:=pow_le_pow_left₀ (abs_nonneg _) (mean_majorant S hn l u rfl) 2
  rw [sq_abs] at r
  have j:=r.trans (avg_le l (sub_pos.mpr S.chargeUpper).le h0 h1)
  rw [totalCost,mul_add]
  exact (variance S (by omega) p).trans (add_le_add
    (mul_le_mul_of_nonneg_left j (durPos S.high p).le) (variance_pay S hn p h0))
lemma probe_reach (S:Spin n p F g) (hn:100 ≤ n) {X:ℝ}
    (l:12 ≤ v) (u:v ≤ 200) (x:v ≤ X-1)
    (h0:kappa n g-angular n g ≤ h) (h1:h ≤ 0.45)
    (c:totalCost h v * (1-Real.exp (-v/100)) ≤ 1-Real.exp (-(X-1)/100)) :
    Schur.axis n p F v ≤ X-1 :=
  travel_axis S hn (by linarith:0 < v) x (travel_cost S hn l u h0 h1) c
end High
end Tang
end
section
namespace Tang
open Tang.FP Tang.FP.Frac Tang.High Tang.Schur
@[simp] lemma FP.Frac.val_literal (n:ℕ) [n.AtLeastTwo]:val ofNat(n) = (ofNat(n):ℝ):=by
  rw [val_num]
  norm_cast
namespace Sample
variable {n:ℕ} {p:ℂ[X]} {F g:ℂ → ℂ}
def bias (h:Frac):=1-h*500/703
def swing (h v:Frac):=203/1000*h*(v/3-46/100)
def cost (h v:Frac) :=
  bias h + swing h v + 2*(bias h*swing h v).su +
  203/1000*h*((v^2*100/986+84/100)*(1/v+1/100))
lemma ceil_cost (h v:Frac):totalCost h.val v.val ≤ (cost h v).val:=by
  simp only [cost,bias,swing,val_add,val_sub,val_mul,val_div,val_pow,val_literal]
  norm_num
  unfold totalCost avgCost smallK spreadCost
  have u:=val_su (bias h*swing h v)
  simp only [bias,swing,val_sub,val_mul,val_div,val_literal] at u
  norm_num at u
  rw [show h.val/1.406 = h.val*500/703 by ring,
    show v.val^2/9.86 = v.val^2*100/986 by ring]
  norm_num
  linarith
def workTime (h v X:Frac):Bool :=
  (v/100).light && (0:Frac).test (cost h v) &&
  (0:Frac).lt ((X-1)/100).exd &&
  (cost h v*(1-1/(v/100).exu)).test (1-1/((X-1)/100).exd)
lemma travel_ok {h v X:Frac} (t:workTime h v X = true) (pv:12 ≤ v.val)
    (px:v.val ≤ X.val-1) :
    totalCost h.val v.val*(1-Real.exp (-v.val/100)) ≤ 1-Real.exp (-(X.val-1)/100):=by
  simp only [workTime,Bool.and_eq_true,test_iff,Frac.lt_iff,val_zero] at t
  obtain ⟨⟨⟨f,q⟩,d⟩,a⟩:=t
  have y:=val_exu f
  have j:0 ≤ ((X-1)/100).val:=by
    simp only [val_div,val_sub,val_literal]
    norm_num
    linarith
  have z:=val_exd j
  simp only [val_div,val_sub,val_literal] at z y
  norm_num at y z
  have p:=(Real.exp_pos _).trans_le y
  simp only [val_mul,val_div,val_sub,val_one,one_div] at a
  rw [neg_div,neg_div,Real.exp_neg,Real.exp_neg]
  have c:0 ≤ 1-(Real.exp (v.val/100))⁻¹:=by
    rw [← Real.exp_neg,sub_nonneg,Real.exp_le_one_iff];linarith
  have b:=one_div_le_one_div_of_le (Real.exp_pos _) y
  have w:=one_div_le_one_div_of_le d z
  rw [one_div,one_div] at b w
  refine (mul_le_mul (ceil_cost _ _) (sub_le_sub_left b 1) c q).trans (a.trans ?_)
  exact sub_le_sub_left w _
end Sample
end Tang
end
section
namespace Tang
open Tang.FP Tang.FP.Frac Tang.High Tang.Schur
namespace Sample
variable {n:ℕ} {p:ℂ[X]} {F g:ℂ → ℂ}
structure Probe where
  px:ℕ
  pv:ℕ
  py:ℕ
namespace Probe
def x (a:Probe):=whole a.px / 10
def v (a:Probe):=whole a.pv / 100
def y (a:Probe):=whole a.py / 10
def offset (a:Probe):=(a.x+1000001/1000000)/100
def highCost (a:Probe) (q:Frac) :=
  let b:=a.offset.exu
  (200*q*(b-1)+q^2*b)*(1+a.y^2/40000)
def charge (a:Probe):=1/(2*a.v.exd-3)
def passes (a:Probe) (h q:Frac) :=
  (12:Frac).test a.v && a.v.test 200 && a.v.test (a.x-1) &&
  workTime h a.v a.x && a.offset.light && (highCost a q).test (a.y^2) &&
  (3:Frac).lt (2*a.v.exd)
structure Safe (a:Probe) (h q:ℝ):Prop where
  pos:12 ≤ a.v.val
  low:2 < a.x.val
  altitude:0 ≤ a.y.val
  sample:∀ {n:ℕ} {p:ℂ[X]} {F g:ℂ → ℂ},Spin n p F g → 100 ≤ n →
    kappa n g-angular n g ≤ h → Schur.axis n p F a.v.val ≤ a.x.val-1
  arc:arcCost q (a.x.val + 1.000001) * (1+a.y.val^2/40000) ≤ a.y.val^2
  charged:probeError a.v.val ≤ a.charge.val
lemma safe (a:Probe) {h q:Frac} (hh:h.val ≤ 0.45) (hq:0 ≤ q.val)
    (b:a.passes h q = true):a.Safe h.val q.val:=by
  simp only [passes,Bool.and_eq_true,test_iff,Frac.lt_iff,val_one,val_literal,
    val_sub,val_mul,val_pow] at b
  obtain ⟨⟨⟨⟨⟨⟨lo,hi⟩,j⟩,t⟩,z⟩,u⟩,ed⟩:=b
  have x:2 < a.x.val:=by linarith
  refine ⟨lo,x,?_,?_,?_,?_⟩
  · simp only [y,val_div,val_whole,val_literal];positivity
  · intro n p F g S hn b
    exact probe_reach S hn lo hi j b hh (travel_ok t lo j)
  · have c:=val_exu z
    have d:a.offset.val = (a.x.val+1.000001)/100:=by
      simp only [offset,val_div,val_add,val_literal]
      norm_num
    rw [d] at c
    refine le_trans ?_ u
    simp only [highCost,val_div,val_add,val_sub,val_mul,val_pow,val_literal,val_one]
    unfold arcCost
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact add_le_add (mul_le_mul_of_nonneg_left (sub_le_sub_right c 1)
      (by positivity)) (mul_le_mul_of_nonneg_left c (sq_nonneg _))
  have p:=val_exd (show 0 ≤ a.v.val by linarith)
  rw [charge,val_div,val_one,val_sub,val_mul,val_literal,val_literal,probeError]
  refine one_div_le_one_div_of_le (by linarith) ?_
  linarith
end Probe
end Sample
end Tang
end
section
namespace Tang
open Tang.FP Tang.FP.Frac Tang.High Tang.Schur
namespace Sample
variable {n:ℕ} {p:ℂ[X]} {F g:ℂ → ℂ}
variable {α:Type}
def tot (f:α → Frac):List α → Frac
  | [] => 0
  | a :: t => f a + tot f t
def prod (f:α → Frac):List α → Frac
  | [] => 1
  | a :: t => f a * prod f t
lemma tot_sem (f:α → Frac) (l:List α) :
    (tot f l).val = ∑ i:Fin l.length,(f (l.get i)).val:=by
  have h:(tot f l).val = (l.map (val ∘ f)).sum:=by
    induction l <;> simp_all only [tot,List.map_cons,List.map_nil,List.sum_nil,
      List.sum_cons,val_zero,val_add,Function.comp_def]
  rw [h,show l.map (val ∘ f) = List.ofFn ((val ∘ f) ∘ l.get) by
    rw [← List.map_ofFn,List.ofFn_get],List.sum_ofFn]
  rfl
lemma prod_sem (f:α → Frac) (l:List α) :
    (prod f l).val = ∏ i:Fin l.length,(f (l.get i)).val:=by
  have h:(prod f l).val = (l.map (val ∘ f)).prod:=by
    induction l <;> simp_all only [prod,List.map_cons,List.map_nil,List.prod_nil,
      List.prod_cons,val_one,val_mul,Function.comp_def]
  rw [h,show l.map (val ∘ f) = List.ofFn ((val ∘ f) ∘ l.get) by
    rw [← List.map_ofFn,List.ofFn_get],List.prod_ofFn]
  rfl
def separate:List Probe → Bool
  | [] => true
  | a :: l => l.all (fun b => (a.x+2).lt b.x) && separate l
noncomputable def loc (l:List Probe) (i:Fin l.length):=(l.get i).x.val
noncomputable def time (l:List Probe) (i:Fin l.length):=(l.get i).v.val
noncomputable def alt (l:List Probe) (i:Fin l.length):=(l.get i).y.val
lemma separate_sem (l:List Probe) (e:separate l = true)
    (i j:Fin l.length) (h:j ≠ i):2 < |loc l i - loc l j|:=by
  have b:List.Pairwise (fun a b => a.x.val+2 < b.x.val) l:=by
    clear i j h
    induction l with
    | nil => exact List.Pairwise.nil
    | cons a l ih =>
      simp only [separate,Bool.and_eq_true,List.all_eq_true,Frac.lt_iff,val_add,val_literal] at e
      exact List.pairwise_cons.mpr ⟨e.1,ih e.2⟩
  rw [List.pairwise_iff_get] at b
  unfold loc
  rcases lt_or_gt_of_ne h with u|u
  · refine lt_of_lt_of_le ?_ (le_abs_self _)
    linarith [b j i u]
  refine lt_of_lt_of_le ?_ (neg_le_abs _)
  linarith [b i j u]
def ratAmp (a b:Probe) :=
  if a.x.test b.x && b.x.test a.x then (1:Frac) else
    (a.x+b.x+2)/((a.x-b.x).size-2)
lemma ratAmp_pos (a b:Probe):0 ≤ (ratAmp a b).val ∨
    |a.x.val-b.x.val| ≤ 2:=by
  by_cases h:|a.x.val-b.x.val| ≤ 2
  · exact Or.inr h
  left
  unfold ratAmp
  split
  · simp
  rw [val_div,val_add,val_add,val_sub,val_size,val_sub]
  norm_num
  apply div_nonneg _ (by linarith)
  have x (c:Probe):0 ≤ c.x.val:=by
    simp only [Probe.x,val_div,val_whole,val_literal]
    positivity
  linarith [x a,x b]
lemma exact_amp (l:List Probe) (e:separate l = true) (i:Fin l.length) :
    (prod (ratAmp (l.get i)) l).val =
      ∏ j ∈ Finset.univ.erase i,amp (loc l i) (loc l j):=by
  rw [prod_sem,← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  have h (a:Probe):ratAmp a a = 1:=by simp [ratAmp]
  rw [h,val_one,one_mul]
  refine Finset.prod_congr rfl ?_
  intro j hj
  have m:=separate_sem l e i j (Finset.mem_erase.mp hj).1
  unfold ratAmp
  split
  · next he =>
      simp only [Bool.and_eq_true,test_iff] at he
      rw [loc,loc,le_antisymm he.1 he.2,sub_self,abs_zero] at m
      linarith
  simp only [val_div,val_add,val_sub,val_size,val_literal,amp,loc]
end Sample
end Tang
end
section
namespace Tang
open Tang.FP Tang.FP.Frac Tang.High Tang.Schur
namespace Sample
variable {n:ℕ} {p:ℂ[X]} {F g:ℂ → ℂ}
def sl (t:Frac) (a:Probe) :=
  2*t*(a.x-1)/(t^2+(a.x+1)^2+a.y^2+2*t*a.y)
lemma sl_val (t:Frac) (a:Probe) :
    (sl t a).val = Schur.slope t.val a.x.val a.y.val:=by
  simp [sl,Schur.slope]
lemma slope_min {x y l r t:ℝ} (p:0 < l) (b:t ∈ Icc l r)
    (h:2 < x) (d:0 ≤ y) :
    min (Schur.slope l x y) (Schur.slope r x y) ≤ Schur.slope t x y:=by
  have u:=p.trans_le b.1
  have v:=u.trans_le b.2
  have z:0 < x-1:=by linarith
  unfold Schur.slope
  rcases le_total (l*t) ((x+1)^2+y^2) with e|e
  · apply le_trans (min_le_left _ _)
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith [mul_nonneg (mul_nonneg z.le (sub_nonneg.mpr b.1)) (sub_nonneg.mpr e)]
  apply le_trans (min_le_right _ _)
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have w:=e.trans (mul_le_mul_of_nonneg_right (b.1.trans b.2) u.le)
  linarith [mul_nonneg (mul_nonneg z.le (sub_nonneg.mpr b.2)) (sub_nonneg.mpr w)]
def funded (l:List Probe) :=
  (tot (fun a => a.charge * prod (ratAmp a) l) l).test (1/5000)
def sufficient (l:List Probe) (A L U:Frac):Bool :=
  A.test (tot (fun a => (sl L a).least (sl U a)) l)
structure Clear (l:List Probe) (h q:ℝ):Prop where
  safe:∀ i:Fin l.length,(l.get i).Safe h q
  sep:separate l = true
  pay:Schur.budget (loc l) (probeError ∘ time l) ≤ 1/5000
def pass (l:List Probe) (h q:Frac) :=
  l.all (fun a => a.passes h q) && separate l && funded l
lemma clear_of_pass (l:List Probe) {h q:Frac} (hh:h.val ≤ 0.45) (hq:0 ≤ q.val)
    (b:pass l h q = true):Clear l h.val q.val:=by
  simp only [pass,Bool.and_eq_true,List.all_eq_true,funded,test_iff,val_div,
    val_one,val_literal,tot_sem] at b
  obtain ⟨⟨w,s⟩,u⟩:=b
  have k (i:Fin l.length):=(l.get i).safe hh hq (w _ (List.get_mem _ _))
  refine ⟨k,s,le_trans ?_ u⟩
  apply Finset.sum_le_sum
  intro i _
  rw [val_mul,exact_amp l s i,Function.comp_apply,time]
  have B:0 ≤ (prod (ratAmp (l.get i)) l).val:=by
    rw [prod_sem]
    refine Finset.prod_nonneg ?_
    intro j _
    rcases eq_or_ne j i with rfl|ne
    · simp [ratAmp]
    exact (ratAmp_pos _ _).resolve_right (not_le.mpr (separate_sem l s i j ne))
  rw [exact_amp l s i] at B
  rw [Subsingleton.elim (α:=DecidableEq (Fin l.length))
    (fun a b => Classical.propDecidable (a=b)) inferInstance]
  exact mul_le_mul_of_nonneg_right (k i).charged B
lemma sufficient_chart {l:List Probe} {h q R:ℝ} {A L U:Frac}
    (k:Clear l h q) (p:0 < L.val) (b:R ∈ Icc L.val U.val)
    (s:sufficient l A L U = true) :
    Schur.Chart q A.val R (loc l) (time l) (alt l):=by
  refine ⟨fun i => (k.safe i).low,fun i => le_trans (by norm_num:(2:ℝ) ≤ 12)
    (k.safe i).pos,separate_sem l k.sep,fun i => (k.safe i).altitude,
    fun i => (k.safe i).arc,k.pay,?_⟩
  simp only [sufficient,test_iff,tot_sem,val_least,sl_val] at s
  exact s.trans (Finset.sum_le_sum fun i _ => slope_min p b (k.safe i).low (k.safe i).altitude)
end Sample
end Tang
end
end
section
open Tang.FP Tang.FP.Frac Tang.High Tang.Schur
namespace Tang.Sample
def verify (l:List Probe) (h q A L T U:Frac) :=
  (0:Frac).lt L && L.test T && h.test (45/100) && (0:Frac).test q &&
    pass l h q && sufficient l A L T && sufficient l A T U
def Attenuation (h q A L U:ℝ):Prop :=
  ∀ {n:ℕ} {p:Polynomial ℂ} {F g:ℂ → ℂ},Spin n p F g → 100 ≤ n →
    kappa n g-angular n g ≤ h → 2*lineSq (oddPart g) ≤ q →
    ∀ {w:ℂ},w ∈ right → ‖w‖ ∈ Set.Icc L U →
      ‖pick n p F w‖ ≤ shade A (w.re/‖w‖)
lemma verified {h q A L T U:Frac} {l:List Probe}
    (e:verify l h q A L T U = true) :
    Attenuation h.val q.val A.val L.val U.val:=by
  simp only [verify,Bool.and_eq_true,Frac.lt_iff,test_iff,val_zero,val_div,val_literal] at e
  obtain ⟨⟨⟨⟨⟨⟨a,b⟩,h1⟩,hq⟩,p⟩,s⟩,t⟩:=e
  have c:=clear_of_pass l (by linarith) hq p
  intro n P F g S hn dh dq w hw hr
  have k:Schur.Chart q.val A.val ‖w‖ (loc l) (time l) (alt l):=by
    rcases le_total ‖w‖ T.val with r|r
    · exact sufficient_chart c a ⟨hr.1,r⟩ s
    exact sufficient_chart c (a.trans_le b) ⟨r,hr.2⟩ t
  exact k.shade_bound S hn hq dq (fun i => (c.safe i).sample S hn dh) hw rfl
def data0:List Probe:=[
  ⟨484,1666,93⟩,
  ⟨733,2060,122⟩,
  ⟨971,2332,150⟩,
  ⟨1220,2543,180⟩,
  ⟨1486,2711,216⟩,
  ⟨1772,2844,259⟩,
  ⟨2081,2949,311⟩,
  ⟨2412,3030,376⟩,
  ⟨2759,3089,457⟩,
  ⟨3107,3131,555⟩,
  ⟨3430,3158,667⟩,
  ⟨3683,3174,773⟩,
  ⟨3800,3180,828⟩]
set_option maxHeartbeats 1800000 in
lemma checked0:verify data0 (45/100) (6601/10000) (29/4) 74 105 133 = true:=by
  decide +kernel
theorem chart0:Attenuation 0.45 0.6601 7.25 74 133:=by
  convert (@verified (45/100) (6601/10000) (29/4) 74 105 133 data0 checked0) using 1 <;> norm_num
def data1:List Probe:=[
  ⟨531,1752,98⟩,
  ⟨776,2115,127⟩,
  ⟨1013,2372,155⟩,
  ⟨1259,2571,185⟩,
  ⟨1522,2730,221⟩,
  ⟨1803,2857,263⟩,
  ⟨2106,2956,315⟩,
  ⟨2428,3033,379⟩,
  ⟨2765,3090,458⟩,
  ⟨3104,3130,554⟩,
  ⟨3422,3158,664⟩,
  ⟨3689,3175,775⟩,
  ⟨3870,3184,864⟩]
set_option maxHeartbeats 1800000 in
lemma checked1:verify data1 (45/100) (6601/10000) (8) 100 150 168 = true:=by
  decide +kernel
theorem chart1:Attenuation 0.45 0.6601 8 100 168:=by
  convert (@verified (45/100) (6601/10000) (8) 100 150 168 data1 checked1) using 1 <;> norm_num
def data2:List Probe:=[
  ⟨473,1843,56⟩,
  ⟨690,2277,72⟩,
  ⟨891,2582,86⟩,
  ⟨1095,2825,101⟩,
  ⟨1307,3024,118⟩,
  ⟨1531,3190,136⟩,
  ⟨1768,3326,158⟩,
  ⟨2021,3438,183⟩,
  ⟨2288,3529,213⟩,
  ⟨2568,3600,249⟩,
  ⟨2858,3656,292⟩,
  ⟨3150,3697,342⟩,
  ⟨3432,3727,397⟩,
  ⟨3685,3748,455⟩,
  ⟨3888,3761,508⟩,
  ⟨4000,3767,540⟩]
set_option maxHeartbeats 1800000 in
lemma checked2:verify data2 (25/100) (2501/10000) (94/10) 78 118 197 = true:=by
  decide +kernel
theorem chart2:Attenuation 0.25 0.2501 9.4 78 197:=by
  convert (@verified (25/100) (2501/10000) (94/10) 78 118 197 data2 checked2) using 1 <;> norm_num
def data3:List Probe:=[
  ⟨952,3548,51⟩,
  ⟨1023,3678,54⟩,
  ⟨1116,3835,58⟩,
  ⟨1222,3995,63⟩,
  ⟨1334,4146,68⟩,
  ⟨1451,4285,73⟩,
  ⟨1570,4411,79⟩,
  ⟨1689,4522,85⟩,
  ⟨1807,4620,91⟩,
  ⟨1922,4704,98⟩,
  ⟨2033,4776,104⟩,
  ⟨2137,4837,111⟩,
  ⟨2232,4888,117⟩,
  ⟨2315,4928,122⟩,
  ⟨2386,4960,127⟩,
  ⟨2441,4983,131⟩,
  ⟨2481,4999,134⟩]
set_option maxHeartbeats 1800000 in
lemma checked3:verify data3 (8/100) (8001/100000) (12) 105 105 282 = true:=by
  decide +kernel
theorem chart3:Attenuation 0.08 0.08001 12 105 282:=by
  convert (@verified (8/100) (8001/100000) (12) 105 105 282 data3 checked3) using 1 <;> norm_num
def data4:List Probe:=[
  ⟨2250,7500,46⟩,
  ⟨2350,7500,48⟩,
  ⟨2450,7500,51⟩,
  ⟨2550,7500,54⟩,
  ⟨2650,7500,57⟩,
  ⟨2750,7500,60⟩,
  ⟨2850,7500,63⟩,
  ⟨2950,7500,67⟩,
  ⟨3050,7500,70⟩,
  ⟨3150,7500,74⟩,
  ⟨3250,7500,78⟩,
  ⟨3350,7500,82⟩,
  ⟨3450,7500,87⟩,
  ⟨3550,7500,91⟩,
  ⟨3650,7500,96⟩]
set_option maxHeartbeats 1800000 in
lemma checked4:verify data4 (12/1000) (12002/1000000) (12) 200 200 450 = true:=by
  decide +kernel
theorem chart4:Attenuation 0.012 0.012002 12 200 450:=by
  convert (@verified (12/1000) (12002/1000000) (12) 200 200 450 data4 checked4) using 1 <;> norm_num
end Tang.Sample
end
section
open Set MeasureTheory MeasureTheory.Measure Polynomial ENNReal Metric Filter Topology Erdos1044
open scoped Real
section
namespace Tang
open Tang.FP Tang.FP.Frac Tang.Schur
namespace Sector
variable {A c s l h:ℝ}
noncomputable def B (x:ℝ) :=
  1+x/2+3*x^2/8+5*x^3/16+35*x^4/128+63*x^5/256+231*x^6/1024+429*x^7/2048
noncomputable def penalty (s:ℝ) :=
  s^2/4+s^4/16+s^6/32+5*s^8/256+7*s^10/512+21*s^12/2048+33*s^14/4096+429*s^16/65536
noncomputable def gap (s c:ℝ):=s/2*(1-c*B (s^2))
lemma B_nonneg (p:0 ≤ s):0 ≤ B s:=by unfold B;positivity
lemma B_monotone (p:0 ≤ l) (q:l ≤ h):B l ≤ B h:=by
  unfold B
  gcongr
lemma B_residual (p:0 ≤ l):(1-l)*B l^2 ≤ 1:=by
  have t:1-(1-l)*B l^2 =
      (1647360*l^8+732160*l^9+494208*l^10+374400*l^11+300300*l^12+
        249480*l^13+212355*l^14+184041*l^15)/4194304:=by
    unfold B
    ring
  rw [← sub_nonneg,t]
  positivity
lemma shape (hsc:s^2+c^2 = 1):0 ≤ 1-c*B (s^2):=by
  have k:=B_residual (sq_nonneg s)
  rw [show 1-s^2=c^2 by linarith,← mul_pow] at k
  nlinarith [sq_nonneg (1-c*B (s^2))]
lemma gap_nonneg (p:0 ≤ s) (hsc:s^2+c^2 = 1):0 ≤ gap s c :=
  mul_nonneg (by positivity) (shape hsc)
lemma gap_floor {y:ℝ} (p:0 ≤ y) (q:y ≤ s)
    (hl:0 ≤ l) (u:c ∈ Icc l h) (hsc:s^2+c^2 = 1) :
    y/2 * (1-h*B (1-l^2)) ≤ gap s c:=by
  have r:=hl.trans u.1
  have e:=mul_le_mul u.2 (B_monotone (sq_nonneg s) (show s^2 ≤ 1-l^2 by
    nlinarith [u.1])) (B_nonneg (sq_nonneg _)) (r.trans u.2)
  exact (mul_le_mul_of_nonneg_left (sub_le_sub_left e 1) (by positivity:0 ≤ y/2)).trans
    (mul_le_mul_of_nonneg_right (by linarith) (shape hsc))
end Sector
end Tang
end
section
namespace Tang
open Tang.FP Tang.FP.Frac Tang.Schur
namespace Sector
variable {A c s l h:ℝ}
noncomputable def tax (A c s:ℝ) :=
  shade A c*(1-s*shade A c)/(1-shade A c^2)
noncomputable def upper (l h W y:ℝ) :=
  (1+l*W/2000)/(2+2001/2000*l*W) *
    (1+h/(1+y)*(1/W+h/2000)/(1999/2000))
lemma shade_nonneg (A c:ℝ):0 < shade A c:=by unfold shade;positivity
lemma shade_lt (p:0 < A) (r:0 < c):shade A c < 1:=by
  have h:=Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (mul_pos p r))
  unfold shade
  linarith
lemma odds {W:ℝ} (p:0 < A) (hc:0 < c) (hw:0 < W)
    (b:1+c*W ≤ Real.exp (A*c)) :
    c * (shade A c/(1-shade A c)) ≤ (1/W+c/2000)/(1999/2000):=by
  have d:=sub_pos.mpr (shade_lt p hc)
  rw [← mul_div_assoc,div_le_div_iff₀ d (by norm_num)]
  unfold shade
  rw [Real.exp_neg]
  have u:=Real.exp_pos (A*c)
  field_simp
  linarith [show Real.exp (c*A) = Real.exp (A*c) by rw [mul_comm]]
lemma fraction {W:ℝ} (hl:0 ≤ l) (hc:l ≤ c) (hw:0 < W)
    (b:1+c*W ≤ Real.exp (A*c)) :
    shade A c/(1+shade A c) ≤ (1+l*W/2000)/(2+2001/2000*l*W):=by
  have d:=shade_nonneg A c
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  unfold shade
  rw [Real.exp_neg]
  have u:=Real.exp_pos (A*c)
  field_simp
  linarith [mul_le_mul_of_nonneg_right hc hw.le]
lemma arc_tax {W y:ℝ} (p:0 < A) (hc:0 < c)
    (hl:0 ≤ l) (u:c ∈ Icc l h) (hw:0 < W) (hy:0 ≤ y) (sy:y ≤ s)
    (e:s^2+c^2 = 1) (b:1+c*W ≤ Real.exp (A*c)) :
    tax A c s ≤ upper l h W y:=by
  have sr:=hy.trans sy
  have hr:=hc.trans_le u.2
  have d:=shade_nonneg A c
  have k:=shade_lt p hc
  have v:=sub_pos.mpr k
  have e1:0 < 1-shade A c^2:=by nlinarith
  have r:tax A c s =
      shade A c/(1+shade A c)*(1+c/(1+s)*(c*(shade A c/(1-shade A c)))):=by
    have t:1-s = c*c/(1+s):=by rw [_root_.eq_div_iff (by positivity)];linarith
    rw [tax,← mul_assoc (c/(1+s)),div_mul_eq_mul_div c,← t]
    field_simp
    ring
  rw [r,upper,mul_div_assoc _ (1/W+h/2000) (1999/2000)]
  refine mul_le_mul (fraction hl u.1 hw b)
    (add_le_add_right ?_ _) (by positivity) (by positivity)
  apply mul_le_mul (div_le_div₀ hr.le u.2 (by positivity) (by linarith))
    _ (by positivity) (by positivity)
  exact (odds p hc hw b).trans (by gcongr;exact u.2)
end Sector
end Tang
end
section
namespace Tang
open Tang.FP Tang.FP.Frac Tang.Schur
namespace Sector
variable {A c s l h:ℝ}
def poly (x:Frac) :=
  1+x/2+3*x^2/8+5*x^3/16+35*x^4/128+63*x^5/256+231*x^6/1024+429*x^7/2048
def weight (a l:Frac) :=
  if (0:Frac).lt l then ((a*l).exd-1)/l else a
def toll (l h w y:Frac) :=
  (1+l*w/2000)/(2+2001/2000*l*w) *
    (1+h/(1+y)*(1/w+h/2000)/(1999/2000))
def credit (l h y:Frac):=y/2 * (1-h*poly (1-l^2))
@[simp] lemma val_poly (x:Frac):val (poly x) = B x.val:=by
  simp [poly,B]
@[simp] lemma val_credit (l h y:Frac) :
    val (credit l h y) = y.val/2 * (1-h.val*B (1-l.val^2)):=by
  simp only [credit,val_div,val_sub,val_one,val_mul,val_literal,val_poly,val_pow]
@[simp] lemma val_toll (l h w y:Frac) :
    val (toll l h w y) = upper l.val h.val w.val y.val:=by
  simp [toll,upper]
lemma weight_ok {a l:Frac} (ha:0 < a.val) (hl:0 ≤ l.val) (u:l.val < c) :
    1+c*val (weight a l) ≤ Real.exp (a.val*c):=by
  unfold weight
  split
  · next x =>
      simp only [Frac.lt_iff,val_zero] at x
      have p:=x
      have b:=val_exd (x:=a*l) (by rw [val_mul];positivity)
      rw [val_mul] at b
      rw [val_div,val_sub,val_one,← mul_div_assoc,add_comm,← le_sub_iff_add_le,div_le_iff₀ p]
      have t:=High.secant p u.le a.val
      rw [mul_comm l.val a.val,mul_comm c a.val] at t
      linarith [mul_le_mul_of_nonneg_left b (hl.trans u.le)]
  rw [add_comm,mul_comm]
  exact Real.add_one_le_exp _
def cell (a d e l h y:Frac):Bool :=
  let w:=weight a l
  let k:=toll l h w y
  let j:=d + e*l*y^4
  (0:Frac).lt w && (0:Frac).test y && (y^2+h^2).test 1 &&
  (k.test j || k.test (credit l h y + j))
lemma cell_ok {a d e l h y:Frac} (ha:0 < a.val) (he:0 ≤ e.val)
    (hl:0 ≤ l.val) (hc:c ∈ Ioc l.val h.val)
    (hs:0 ≤ s) (hsc:s^2+c^2 = 1)
    (b:cell a d e l h y = true) :
    tax a.val c s ≤ gap s c + d.val + e.val*c*s^4:=by
  simp only [cell,Bool.and_eq_true,Bool.or_eq_true,test_iff,Frac.lt_iff,val_zero,val_one,
    val_pow,val_add,val_mul,val_toll,val_credit] at b
  obtain ⟨⟨⟨p,u⟩,z⟩,v⟩:=b
  have cp:=hl.trans_lt hc.1
  have sy:y.val ≤ s:=(sq_le_sq₀ u hs).mp (by nlinarith [hc.2])
  have t:=arc_tax ha cp hl (Ioc_subset_Icc_self hc) p u sy hsc (weight_ok ha hl hc.1)
  have r:e.val*l.val*y.val^4 ≤ e.val*c*s^4:=by gcongr;exact hc.1.le
  rcases v with k|k
  · linarith [gap_nonneg hs hsc]
  linarith [gap_floor u sy hl (Ioc_subset_Icc_self hc) hsc]
end Sector
end Tang
end
section
namespace Tang
open Tang.FP Tang.FP.Frac Tang.Schur
namespace Sector
variable {A c s l h:ℝ}
def coord (n:ℕ):=whole n / 65536
def sine (n:ℕ):=whole n / 10000000
def test (a d e:Frac):ℕ → List (ℕ × ℕ) → Bool
  | k,[] => decide (65536 ≤ k)
  | k,(m,y)::t => cell a d e (coord k) (coord m) (sine y) && test a d e m t
def Rule (a d e:ℝ):Prop :=
  ∀ s c:ℝ,0 ≤ s → 0 < c → s^2+c^2 = 1 →
    tax a c s ≤ gap s c + d + e*c*s^4
lemma test_ok {a d e:Frac} (ha:0 < a.val) (he:0 ≤ e.val)
    {k:ℕ} {t:List (ℕ × ℕ)} (b:test a d e k t = true)
    (hs:0 ≤ s) (hc:(coord k).val < c) (h:s^2+c^2 = 1) :
    tax a.val c s ≤ gap s c + d.val + e.val*c*s^4:=by
  induction t generalizing k with
  | nil =>
    simp only [test,decide_eq_true_eq] at b
    have p:(65536:ℝ) ≤ k:=by exact_mod_cast b
    simp only [coord,val_div,val_whole,val_literal] at hc
    nlinarith [sq_nonneg s]
  | cons r t ih =>
    rcases r with ⟨m,y⟩
    rw [test,Bool.and_eq_true] at b
    rcases le_or_gt c (coord m).val with q|q
    · have p:0 ≤ (coord k).val:=by simp [coord];positivity
      exact cell_ok ha he p ⟨hc,q⟩ hs h b.1
    exact ih b.2 q
lemma certified {a d e:Frac} {t:List (ℕ × ℕ)}
    (ha:0 < a.val) (he:0 ≤ e.val) (b:test a d e 0 t = true) :
    Rule a.val d.val e.val:=by
  intro s c hs hc h
  exact test_ok ha he b hs (by simpa [coord] using hc) h
end Sector
end Tang
end
end
section
open Tang.FP
namespace Tang.Sector
def grid0:List (ℕ × ℕ):=[
  ⟨65,9999995⟩,⟨140,9999977⟩,⟨226,9999940⟩,⟨325,9999877⟩,⟨439,9999775⟩,⟨571,9999620⟩,
  ⟨723,9999391⟩,⟨898,9999061⟩,⟨1100,9998591⟩,⟨1332,9997934⟩,⟨1599,9997023⟩,⟨1906,9995769⟩,
  ⟨2258,9994062⟩,⟨2661,9991753⟩,⟨3121,9988653⟩,⟨3645,9984521⟩,⟨4240,9979049⟩,⟨4911,9971883⟩,
  ⟨5664,9962582⟩,⟨6501,9950677⟩,⟨7422,9935664⟩,⟨8423,9917062⟩,⟨9496,9894466⟩,⟨10626,9867677⟩,
  ⟨11796,9836679⟩,⟨12985,9801746⟩,⟨14170,9763453⟩,⟨15331,9722528⟩,⟨16450,9679852⟩,⟨17514,9636293⟩,
  ⟨18515,9592624⟩,⟨19449,9549495⟩,⟨20315,9507423⟩,⟨21115,9466752⟩,⟨21853,9427676⟩,⟨22533,9390332⟩,
  ⟨23159,9354805⟩,⟨23737,9321012⟩,⟨24271,9288938⟩,⟨24765,9258529⟩,⟨25223,9229697⟩,⟨25649,9202322⟩,
  ⟨26045,9176389⟩,⟨26415,9151731⟩,⟨26762,9128228⟩,⟨27087,9105881⟩,⟨27393,9084543⟩,⟨27682,9064124⟩,
  ⟨27955,9044595⟩,⟨28213,9025923⟩,⟨28458,9007998⟩,⟨28691,8990772⟩,⟨28913,8974199⟩,⟨29125,8958223⟩,
  ⟨29327,8942866⟩,⟨29521,8927992⟩,⟨29707,8913616⟩,⟨29885,8899752⟩,⟨30057,8886255⟩,⟨30222,8873216⟩,
  ⟨30381,8860564⟩,⟨30535,8848230⟩,⟨30684,8836221⟩,⟨30828,8824544⟩,⟨30968,8813123⟩,⟨31104,8801965⟩,
  ⟨31236,8791075⟩,⟨31365,8780374⟩,⟨31490,8769951⟩,⟨31612,8759726⟩,⟨31731,8749702⟩,⟨31848,8739799⟩,
  ⟨31962,8730104⟩,⟨32074,8720535⟩,⟨32184,8711094⟩,⟨32291,8701870⟩,⟨32396,8692778⟩,⟨32500,8683735⟩,
  ⟨32602,8674828⟩,⟨32702,8666060⟩,⟨32801,8657344⟩,⟨32898,8648771⟩,⟨32994,8640252⟩,⟨33089,8631789⟩,
  ⟨33183,8623383⟩,⟨33276,8615035⟩,⟨33368,8606746⟩,⟨33459,8598517⟩,⟨33549,8590348⟩,⟨33638,8582241⟩,
  ⟨33727,8574104⟩,⟨33815,8566030⟩,⟨33902,8558020⟩,⟨33989,8549981⟩,⟨34075,8542008⟩,⟨34161,8534006⟩,
  ⟨34247,8525977⟩,⟨34332,8518014⟩,⟨34417,8510024⟩,⟨34502,8502006⟩,⟨34587,8493961⟩,⟨34672,8485889⟩,
  ⟨34757,8477789⟩,⟨34842,8469662⟩,⟨34927,8461506⟩,⟨35012,8453323⟩,⟨35097,8445113⟩,⟨35182,8436874⟩,
  ⟨35268,8428510⟩,⟨35354,8420117⟩,⟨35440,8411695⟩,⟨35527,8403146⟩,⟨35614,8394567⟩,⟨35702,8385859⟩,
  ⟨35790,8377121⟩,⟨35879,8368252⟩,⟨35969,8359252⟩,⟨36059,8350219⟩,⟨36150,8341053⟩,⟨36242,8331752⟩,
  ⟨36335,8322316⟩,⟨36429,8312743⟩,⟨36524,8303031⟩,⟨36620,8293180⟩,⟨36717,8283188⟩,⟨36815,8273054⟩,
  ⟨36914,8262777⟩,⟨37015,8252250⟩,⟨37117,8241576⟩,⟨37221,8230648⟩,⟨37326,8219569⟩,⟨37433,8208232⟩,
  ⟨37541,8196740⟩,⟨37651,8184984⟩,⟨37763,8172962⟩,⟨37877,8160671⟩,⟨37993,8148106⟩,⟨38111,8135265⟩,
  ⟨38231,8122145⟩,⟨38354,8108633⟩,⟨38479,8094832⟩,⟨38607,8080630⟩,⟨38737,8066131⟩,⟨38870,8051220⟩,
  ⟨39006,8035892⟩,⟨39145,8020139⟩,⟨39287,8003956⟩,⟨39432,7987337⟩,⟨39580,7970276⟩,⟨39732,7952648⟩,
  ⟨39888,7934445⟩,⟨40047,7915775⟩,⟨40210,7896512⟩,⟨40377,7876647⟩,⟨40549,7856047⟩,⟨40725,7834822⟩,
  ⟨40906,7812837⟩,⟨41091,7790201⟩,⟨41281,7766778⟩,⟨41476,7742551⟩,⟨41679,7717128⟩,⟨42132,7659641⟩,
  ⟨43104,7532670⟩,⟨45031,7265453⟩,⟨48324,6754937⟩,⟨52767,5930569⟩,⟨57245,4868432⟩,⟨60814,3727096⟩,
  ⟨63847,2255659⟩,⟨65536,0⟩]
set_option maxHeartbeats 2500000 in
lemma grid0_pass:test (725/100) (160/100000) (4000/100000) 0 grid0 = true:=by
  decide +kernel
lemma row0:Rule 7.25 0.0016 0.04:=by
  convert (@certified (725/100) (160/100000) (4000/100000) grid0 (by norm_num) (by norm_num) grid0_pass) using 1 <;> norm_num
def grid1:List (ℕ × ℕ):=[
  ⟨44,9999997⟩,⟨100,9999988⟩,⟨170,9999966⟩,⟨259,9999921⟩,⟨371,9999839⟩,⟨512,9999694⟩,
  ⟨689,9999447⟩,⟨912,9999031⟩,⟨1193,9998342⟩,⟨1545,9997220⟩,⟨1987,9995402⟩,⟨2539,9992492⟩,
  ⟨3227,9987869⟩,⟨4078,9980621⟩,⟨5120,9969435⟩,⟨6377,9952545⟩,⟨7863,9927763⟩,⟨9569,9892829⟩,
  ⟨11455,9846058⟩,⟨13448,9787200⟩,⟨15456,9717919⟩,⟨17390,9641520⟩,⟨19183,9562014⟩,⟨20802,9482872⟩,
  ⟨22240,9406582⟩,⟨23508,9334515⟩,⟨24623,9267343⟩,⟨25606,9205110⟩,⟨26476,9147626⟩,⟨27250,9094551⟩,
  ⟨27943,9045458⟩,⟨28566,9000035⟩,⟨29130,8957845⟩,⟨29643,8918576⟩,⟨30112,8881919⟩,⟨30543,8847588⟩,
  ⟨30941,8815331⟩,⟨31310,8784943⟩,⟨31653,8756278⟩,⟨31973,8729167⟩,⟨32273,8703424⟩,⟨32555,8678937⟩,
  ⟨32821,8655579⟩,⟨33072,8633306⟩,⟨33310,8611976⟩,⟨33536,8591530⟩,⟨33752,8571813⟩,⟨33958,8552849⟩,
  ⟨34155,8534565⟩,⟨34343,8516982⟩,⟨34524,8499927⟩,⟨34698,8483414⟩,⟨34865,8467458⟩,⟨35026,8451973⟩,
  ⟨35182,8436874⟩,⟨35333,8422169⟩,⟨35479,8407866⟩,⟨35620,8393974⟩,⟨35757,8380401⟩,⟨35891,8367054⟩,
  ⟨36021,8354037⟩,⟨36148,8341254⟩,⟨36271,8328813⟩,⟨36392,8316515⟩,⟨36510,8304464⟩,⟨36625,8292666⟩,
  ⟨36738,8281020⟩,⟨36849,8269529⟩,⟨36957,8258300⟩,⟨37063,8247232⟩,⟨37168,8236223⟩,⟨37271,8225378⟩,
  ⟨37372,8214701⟩,⟨37472,8204088⟩,⟨37570,8193646⟩,⟨37667,8183270⟩,⟨37762,8173070⟩,⟨37856,8162939⟩,
  ⟨37949,8152879⟩,⟨38041,8142890⟩,⟨38132,8132974⟩,⟨38222,8123132⟩,⟨38311,8113364⟩,⟨38399,8103672⟩,
  ⟨38487,8093947⟩,⟨38574,8084298⟩,⟨38660,8074728⟩,⟨38746,8065124⟩,⟨38831,8055601⟩,⟨38916,8046045⟩,
  ⟨39000,8036570⟩,⟨39084,8027063⟩,⟨39167,8017638⟩,⟨39250,8008182⟩,⟨39333,7998695⟩,⟨39415,7989291⟩,
  ⟨39497,7979856⟩,⟨39579,7970391⟩,⟨39661,7960895⟩,⟨39743,7951368⟩,⟨39825,7941810⟩,⟨39907,7932220⟩,
  ⟨39989,7922599⟩,⟨40071,7912947⟩,⟨40153,7903263⟩,⟨40235,7893547⟩,⟨40317,7883799⟩,⟨40399,7874020⟩,
  ⟨40481,7864208⟩,⟨40563,7854364⟩,⟨40646,7844368⟩,⟨40729,7834338⟩,⟨40812,7824274⟩,⟨40896,7814056⟩,
  ⟨40980,7803803⟩,⟨41064,7793515⟩,⟨41149,7783070⟩,⟨41234,7772588⟩,⟨41320,7761948⟩,⟨41406,7751270⟩,
  ⟨41492,7740555⟩,⟨41579,7729678⟩,⟨41667,7718637⟩,⟨41755,7707557⟩,⟨41844,7696311⟩,⟨41933,7685024⟩,
  ⟨42023,7673570⟩,⟨42114,7661945⟩,⟨42206,7650150⟩,⟨42298,7638310⟩,⟨42391,7626297⟩,⟨42485,7614108⟩,
  ⟨42580,7601742⟩,⟨42676,7589198⟩,⟨42773,7576473⟩,⟨42871,7563565⟩,⟨42970,7550474⟩,⟨43070,7537196⟩,
  ⟨43171,7523731⟩,⟨43273,7510075⟩,⟨43376,7496228⟩,⟨43480,7482187⟩,⟨43585,7467949⟩,⟨43691,7453514⟩,
  ⟨43798,7438878⟩,⟨43969,7415354⟩,⟨44337,7364160⟩,⟨45105,7254757⟩,⟨46609,7029928⟩,⟨49225,6601726⟩,
  ⟨52973,5887655⟩,⟨57145,4895708⟩,⟨60899,3694641⟩,⟨65536,0⟩]
set_option maxHeartbeats 2500000 in
lemma grid1_pass:test (800/100) (110/100000) (2050/100000) 0 grid1 = true:=by
  decide +kernel
lemma row1:Rule 8 0.0011 0.0205:=by
  convert (@certified (800/100) (110/100000) (2050/100000) grid1 (by norm_num) (by norm_num) grid1_pass) using 1 <;> norm_num
def grid2:List (ℕ × ℕ):=[
  ⟨31,9999998⟩,⟨77,9999993⟩,⟨145,9999975⟩,⟨245,9999930⟩,⟨392,9999821⟩,⟨608,9999569⟩,
  ⟨926,9999001⟩,⟨1393,9997740⟩,⟨2077,9994976⟩,⟨3071,9989014⟩,⟨4498,9976419⟩,⟨6494,9950784⟩,
  ⟨9152,9902011⟩,⟨12406,9819191⟩,⟨15932,9700004⟩,⟨19274,9557753⟩,⟨22137,9412237⟩,⟨24474,9276528⟩,
  ⟨26364,9155154⟩,⟨27907,9048045⟩,⟨29186,8953600⟩,⟨30264,8869882⟩,⟨31186,8795207⟩,⟨31986,8728058⟩,
  ⟨32688,8667290⟩,⟨33311,8611886⟩,⟨33868,8561154⟩,⟨34371,8514351⟩,⟨34828,8471002⟩,⟨35246,8430652⟩,
  ⟨35631,8392887⟩,⟨35987,8357448⟩,⟨36317,8324145⟩,⟨36625,8292666⟩,⟨36913,8262881⟩,⟨37184,8234541⟩,
  ⟨37439,8207595⟩,⟨37680,8181877⟩,⟨37908,8157318⟩,⟨38125,8133738⟩,⟨38331,8111164⟩,⟨38528,8089404⟩,
  ⟨38716,8068478⟩,⟨38896,8048296⟩,⟨39069,8028763⟩,⟨39235,8009893⟩,⟨39394,7991702⟩,⟨39548,7973973⟩,
  ⟨39696,7956832⟩,⟨39839,7940175⟩,⟨39977,7924009⟩,⟨40111,7908227⟩,⟨40241,7892835⟩,⟨40367,7877840⟩,
  ⟨40489,7863249⟩,⟨40608,7848949⟩,⟨40724,7834943⟩,⟨40837,7821237⟩,⟨40947,7807835⟩,⟨41054,7794742⟩,
  ⟨41159,7781838⟩,⟨41261,7769252⟩,⟨41361,7756862⟩,⟨41459,7744671⟩,⟨41555,7732682⟩,⟨41649,7720899⟩,
  ⟨41741,7709322⟩,⟨41831,7697956⟩,⟨41919,7686802⟩,⟨42006,7675737⟩,⟨42091,7664887⟩,⟨42175,7654129⟩,
  ⟨42257,7643592⟩,⟨42338,7633148⟩,⟨42418,7622800⟩,⟨42497,7612548⟩,⟨42574,7602525⟩,⟨42650,7592600⟩,
  ⟨42725,7582776⟩,⟨42799,7573053⟩,⟨42872,7563433⟩,⟨42944,7553917⟩,⟨43015,7544506⟩,⟨43085,7535200⟩,
  ⟨43155,7525868⟩,⟨43224,7516642⟩,⟨43292,7507525⟩,⟨43359,7498517⟩,⟨43425,7489620⟩,⟨43491,7480698⟩,
  ⟨43556,7471888⟩,⟨43620,7463190⟩,⟨43684,7454469⟩,⟨43747,7445862⟩,⟨43810,7437233⟩,⟨43872,7428719⟩,
  ⟨43934,7420182⟩,⟨43995,7411763⟩,⟨44056,7403321⟩,⟨44116,7394998⟩,⟨44176,7386654⟩,⟨44235,7378428⟩,
  ⟨44294,7370182⟩,⟨44353,7361916⟩,⟨44411,7353771⟩,⟨44469,7345605⟩,⟨44526,7337562⟩,⟨44583,7329499⟩,
  ⟨44640,7321417⟩,⟨44696,7313457⟩,⟨44752,7305480⟩,⟨44808,7297483⟩,⟨44864,7289468⟩,⟨44919,7281577⟩,
  ⟨44974,7273669⟩,⟨45029,7265741⟩,⟨45084,7257796⟩,⟨45138,7249977⟩,⟨45192,7242140⟩,⟨45246,7234286⟩,
  ⟨45300,7226413⟩,⟨45354,7218523⟩,⟨45407,7210761⟩,⟨45460,7202981⟩,⟨45513,7195185⟩,⟨45566,7187370⟩,
  ⟨45619,7179538⟩,⟨45672,7171688⟩,⟨45724,7163969⟩,⟨45776,7156233⟩,⟨45828,7148480⟩,⟨45880,7140710⟩,
  ⟨45932,7132922⟩,⟨45984,7125117⟩,⟨46036,7117295⟩,⟨46088,7109455⟩,⟨46141,7101446⟩,⟨46266,7082485⟩,
  ⟨46557,7037946⟩,⟨47217,6934816⟩,⟨48635,6702767⟩,⟨51365,6210540⟩,⟨55729,5262061⟩,⟨61658,3388888⟩,
  ⟨65536,0⟩]
set_option maxHeartbeats 2500000 in
lemma grid2_pass:test (940/100) (77/100000) (600/100000) 0 grid2 = true:=by
  decide +kernel
lemma row2:Rule 9.4 0.00077 0.006:=by
  convert (@certified (940/100) (77/100000) (600/100000) grid2 (by norm_num) (by norm_num) grid2_pass) using 1 <;> norm_num
def grid3:List (ℕ × ℕ):=[
  ⟨32,9999998⟩,⟨93,9999989⟩,⟨208,9999949⟩,⟨424,9999790⟩,⟨830,9999197⟩,⟨1591,9997052⟩,
  ⟨3004,9989489⟩,⟨5557,9963985⟩,⟨9803,9887493⟩,⟨15518,9715618⟩,⟨20919,9476878⟩,⟨24861,9252537⟩,
  ⟨27636,9067391⟩,⟨29677,8915942⟩,⟨31252,8789750⟩,⟨32515,8682428⟩,⟨33558,8589529⟩,⟨34440,8507857⟩,
  ⟨35199,8435223⟩,⟨35863,8369849⟩,⟨36451,8310497⟩,⟨36977,8256215⟩,⟨37452,8206214⟩,⟨37884,8159914⟩,
  ⟨38280,8116770⟩,⟨38644,8076511⟩,⟨38981,8038716⟩,⟨39295,8003042⟩,⟨39588,7969350⟩,⟨39863,7937369⟩,
  ⟨40122,7906927⟩,⟨40366,7877959⟩,⟨40597,7850273⟩,⟨40816,7823789⟩,⟨41024,7798418⟩,⟨41222,7774070⟩,
  ⟨41411,7750648⟩,⟨41592,7728049⟩,⟨41766,7706169⟩,⟨41933,7685024⟩,⟨42093,7664632⟩,⟨42247,7644879⟩,
  ⟨42396,7625649⟩,⟨42540,7606955⟩,⟨42679,7588805⟩,⟨42813,7571211⟩,⟨42943,7554050⟩,⟨43069,7537329⟩,
  ⟨43191,7521058⟩,⟨43310,7505108⟩,⟨43425,7489620⟩,⟨43537,7474465⟩,⟨43646,7459650⟩,⟨43753,7445041⟩,
  ⟨43857,7430780⟩,⟨43959,7416734⟩,⟨44058,7403044⟩,⟨44155,7389576⟩,⟨44250,7376334⟩,⟨44343,7363319⟩,
  ⟨65536,0⟩]
set_option maxHeartbeats 2500000 in
lemma grid3_pass:test (1200/100) (80/100000) (0/100000) 0 grid3 = true:=by
  decide +kernel
lemma row3:Rule 12 0.0008 0:=by
  convert (@certified (1200/100) (80/100000) (0/100000) grid3 (by norm_num) (by norm_num) grid3_pass) using 1 <;> norm_num
end Tang.Sector
end
section
open Set MeasureTheory MeasureTheory.Measure Polynomial ENNReal Metric Filter Topology Erdos1044
open scoped Real
section
namespace Tang
open Tang.FP Tang.FP.Frac Tang.Schur
namespace Sector
variable {A c s l h:ℝ}
open Tang.Path
variable {n:ℕ} {p:ℂ[X]} {F g:ℂ → ℂ} {r v q:ℝ}
lemma log_abs_arg (w:ℂ) (hw:w ≠ 0) :
    |w.arg| = Real.arccos (w.re/‖w‖):=by
  rw [← Complex.cos_arg hw,← Real.cos_abs,Real.arccos_cos (abs_nonneg _) (Complex.abs_arg_le_pi _)]
lemma crossNorm (S:Spin n p F g) (hv:0 ≤ v) :
    ‖cross n p F v‖ = Real.sqrt
      ((axis n p F v-2*margin)^2+(n*Real.arccos ((z p F v).re/‖z p F v‖))^2):=by
  have e:|(cross n p F v).im| = n*|(z p F v).arg|:=by
    simp [cross,abs_mul,Complex.log_im]
  rw [← log_abs_arg _ (S.pathNe hv),← e,sq_abs,← cross_re]
  rw [← Real.sqrt_sq (norm_nonneg _),Complex.sq_norm,Complex.normSq_apply]
  ring_nf
lemma crossC (S:Spin n p F g):ContinuousOn (fun t => ‖cross n p F t‖) (Ici 0):=by
  have ct:ContinuousOn (axis n p F) (Ici 0) :=
    continuousOn_const.mul (S.pathC.norm.log fun _ hv => norm_ne_zero_iff.mpr (S.pathNe hv))
  have cm:=(Complex.continuous_re.comp_continuousOn S.pathC).div S.pathC.norm
    (fun _ hv => norm_ne_zero_iff.mpr (S.pathNe hv))
  have h:=((ct.sub (continuousOn_const (c:=2*margin))).pow 2).add
    (((continuousOn_const (c:=(n:ℝ))).mul
      (Real.continuous_arccos.comp_continuousOn cm)).pow 2)
  exact h.sqrt.congr fun _ hv => crossNorm S hv
lemma toCircle (S:Spin n p F g) (h:74 ≤ r) :
    ∃ v,0 ≤ v ∧ ‖cross n p F v‖ = r:=by
  obtain ⟨u,pu,j⟩:=far (a:=0) (X:=r+2*margin) S
  have b:r ≤ ‖cross n p F u‖:=by
    apply le_trans _ (Complex.re_le_norm _)
    rw [cross_re]
    linarith
  have a:‖cross n p F 0‖ ≤ r:=by
    rw [cross,S.pathZero,Complex.log_one,mul_zero,zero_sub,norm_neg,norm_mul,
      show ‖(2:ℂ)‖ = (2:ℝ) by norm_num,
      Complex.norm_real,Real.norm_eq_abs,abs_of_pos margin_pos,margin]
    linarith
  obtain ⟨v,vh,z⟩:=intermediate_value_Icc pu ((crossC S).mono Icc_subset_Ici_self)
    (show r ∈ Icc _ _ from ⟨a,b⟩)
  exact ⟨v,vh.1,z⟩
lemma entry_re (S:Spin n p F g) (h:74 ≤ r) (hq:q ≤ 1)
    (hh:2*lineSq (oddPart g) ≤ q) (hv:0 ≤ v)
    (hz:‖cross n p F v‖ = r) (hm:|(cross n p F v).im| ≤ 0.3*r) :
    0.95*r ≤ (cross n p F v).re:=by
  have e:=S.ellipse hv
  have f:=S.toInverse.pos
  have x:=mul_le_mul_of_nonneg_left
    (Real.log_le_sub_one_of_pos (norm_pos_iff.mpr (S.pathNe hv))) f.le
  have b:-2 ≤ (cross n p F v).re:=by
    rw [cross_re,axis,margin]
    linarith [mul_nonneg f.le (norm_nonneg (1-z p F v))]
  have t:=pow_le_pow_left₀ (abs_nonneg _) hm 2
  rw [sq_abs] at t
  have k:=congrArg (· ^ 2) hz
  rw [Complex.sq_norm,Complex.normSq_apply] at k
  by_contra! bad
  linarith [mul_pos (sub_pos.mpr bad)
    (show 0 < 0.95*r+(cross n p F v).re by linarith),sq_nonneg r]
end Sector
end Tang
end
section
namespace Tang
open Tang.FP Tang.FP.Frac Tang.Schur
namespace Sector
variable {A c s l h:ℝ}
open Tang.Path
variable {n:ℕ} {p:ℂ[X]} {F g:ℂ → ℂ} {r v q L U:ℝ}
structure Window (q L U:ℝ):Prop where
  base:74 ≤ L
  low:0 ≤ q
  high:q ≤ 1
  toll:arcCost q (U+0.000001) * (1+(0.3*L)^2/40000) ≤ (0.3*L)^2
lemma height_shift (b:Window q L U) (l:L ≤ r) :
    arcCost q (U+0.000001) * (1+(0.3*r)^2/40000) ≤ (0.3*r)^2:=by
  let C:=arcCost q (U+0.000001)
  have a:C * (1+(0.3*L)^2/40000) ≤ (0.3*L)^2:=b.toll
  have e:C ≤ 40000:=by
    by_contra! h
    linarith [mul_lt_mul_of_pos_right h (by positivity:0 < 1+(0.3*L)^2/40000)]
  have m:=pow_le_pow_left₀ (by linarith [b.base]:0 ≤ 0.3*L) (by linarith:0.3*L ≤ 0.3*r) 2
  change C * _ ≤ _
  linarith [mul_nonneg (sub_nonneg.mpr e) (sub_nonneg.mpr m)]
lemma short_arg {w:ℂ} (p:0 < r) (h:0.95*r ≤ w.re)
    (m:|w.im| ≤ 0.3*r):|w.arg| ≤ 0.32:=by
  have u:0 < w.re:=by linarith
  have a:=Real.le_tan (abs_nonneg _) (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl u))
  refine a.trans ?_
  have k:|Real.tan w.arg| ≤ 0.32:=by
    rw [Complex.tan_arg,abs_div,abs_of_pos u,div_le_iff₀ u]
    linarith
  rcases le_total 0 w.arg with e|e
  · rw [abs_of_nonneg e]
    exact (le_abs_self _).trans k
  rw [abs_of_nonpos e,Real.tan_neg]
  exact (neg_le_abs _).trans k
lemma seed (S:Spin n p F g) (hn:100 ≤ n) (b:Window q L U)
    (t:2*lineSq (oddPart g) ≤ q) (j:r ∈ Icc L U) :
    ∃ w:ℂ,‖w‖ = r ∧ 0.95*r ≤ w.re ∧ |w.arg| ≤ 0.32 ∧
      ‖Schur.raw n p F (off w)‖ ≤ 1:=by
  have h:=b.base.trans j.1
  obtain ⟨v,hv,e⟩:=toCircle S h
  have a:=(Complex.re_le_norm _).trans_eq e
  rw [cross_re,margin] at a
  have p0:axis n p F v ≤ U+0.000001:=by linarith [j.2]
  have m:=heightBound S hn b.low (by linarith [j.2]:0 ≤ U+0.000001)
    (by linarith:0 ≤ 0.3*r) t hv p0 (height_shift b j.1)
  have x:=entry_re S h b.high t hv e m
  refine ⟨_,e,x,short_arg (by linarith:0 < r) x m,?_⟩
  rw [Schur.raw,point_cross S hv,S.pathEq hv,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (tMem hv).1]
  exact (tLt _).le
end Sector
end Tang
end
section
namespace Tang
open Tang.FP Tang.FP.Frac Tang.Schur
namespace Sector
variable {A c s l h:ℝ}
open Tang.Path
variable {n:ℕ} {p:ℂ[X]} {F g:ℂ → ℂ} {r v q L U:ℝ}
lemma logLower:900 ≤ Real.exp 6.815:=by
  have d:R (6815*(M/1000)) = 6.815:=by norm_num [R,M]
  have e:900*M ≤ ed (6815*(M/1000)):=by decide +kernel
  rw [← R_le,R_mul_M] at e
  have k:=e.trans (R_ed (by decide:6815*(M/1000) ≤ M*2^15))
  rw [d] at k
  norm_num at k ⊢
  exact k
lemma shade_small (h:7.25 ≤ A) (m:0.94 ≤ c):shade A c ≤ 0.001612:=by
  have z:=Real.exp_le_exp.mpr (show 6.815 ≤ A*c by nlinarith)
  have v:=one_div_le_one_div_of_le (by norm_num:(0:ℝ)<900) (logLower.trans z)
  rw [one_div,one_div] at v
  rw [shade,Real.exp_neg]
  linarith
lemma small_rate (M:Tang.Mirror.Data n p F g) (hn:100 ≤ n)
    (att:Tang.Sample.Attenuation h q A L U)
    (hh:kappa n g-angular n g ≤ h) (hq:2*lineSq (oddPart g) ≤ q)
    (ha:7.25 ≤ A) {w:ℂ} (hr:0 < ‖w‖) (hw:‖w‖ ∈ Icc L U)
    (hc:0.94 ≤ w.re/‖w‖) :
    ‖rate n p F w‖ ≤ 0.00162:=by
  have rw0:w ∈ right:=by
    rw [le_div_iff₀ hr] at hc
    exact (show 0 < w.re by linarith)
  have s:=(att M.S hn hh hq rw0 hw).trans (shade_small ha hc)
  have b:=rate_bound (M.positive hn (show 0 < w.re from rw0).le)
  rw [pick,norm_div,div_le_iff₀ ((norm_nonneg _).trans_lt b)] at s
  have e:=norm_add_le (1:ℂ) (rate n p F w)
  rw [norm_one] at e
  linarith
lemma window_guard (q L U:Frac)
    (p:74 ≤ L.val) (h0:0 ≤ q.val) (h1:q.val ≤ 1)
    (w:((U+1/1000000)/100).light = true)
    (j:(let t:=((U+1/1000000)/100).exu
      (200*q*(t-1)+q^2*t)*(1+(3*L/10)^2/40000)).test ((3*L/10)^2) = true) :
    Window q.val L.val U.val:=by
  have b:=val_exu w
  simp only [val_div,val_literal,val_add,val_one] at b
  norm_num at b
  simp only [test_iff,val_mul,val_add,val_div,val_sub,val_pow,val_literal,val_one] at j
  refine ⟨p,h0,h1,?_⟩
  rw [arcCost,show 0.3*L.val = 3*L.val/10 by ring]
  refine le_trans ?_ j
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  norm_num
  exact add_le_add (mul_le_mul_of_nonneg_left (sub_le_sub_right b 1)
    (by positivity)) (mul_le_mul_of_nonneg_left b (sq_nonneg _))
end Sector
end Tang
end
section
namespace Tang
open Tang.FP Tang.FP.Frac Tang.Schur
namespace Sector
variable {A c s l h:ℝ}
open Tang.Sample Tang.Path
variable {n:ℕ} {p:ℂ[X]} {F g:ℂ → ℂ} {r v q L U e d θ:ℝ}
noncomputable def rim (r e θ:ℝ):=circleMap 0 r (e*θ)
noncomputable def ray (e θ:ℝ):ℂ :=
  e * Complex.I * Complex.exp ((↑(e*θ):ℂ)*Complex.I)
noncomputable def height (n:ℕ) (p:ℂ[X]) (F:ℂ → ℂ) (r e θ:ℝ) :=
  Real.log ‖Schur.raw n p F (off (rim r e θ))‖ / r
noncomputable def swing (n:ℕ) (p:ℂ[X]) (F:ℂ → ℂ) (r e θ:ℝ) :=
  (ray e θ * rate n p F (rim r e θ)).re
def Sign (e:ℝ):Prop:=e = 1 ∨ e = -1
lemma ray_unit (a:Sign e) (θ:ℝ):‖ray e θ‖ = 1:=by
  rw [ray,norm_mul,norm_mul,Complex.norm_I,Complex.norm_exp_ofReal_mul_I,Complex.norm_real]
  rcases a with rfl|rfl <;> norm_num
lemma ray_re (a:Sign e) (θ:ℝ):(ray e θ).re = -Real.sin θ:=by
  rw [ray,Complex.mul_re,Complex.mul_re,Complex.mul_im,Complex.exp_ofReal_mul_I_im]
  rcases a with rfl|rfl <;> simp
lemma rim_re (a:Sign e) (θ r:ℝ):(rim r e θ).re = r * Real.cos θ:=by
  rw [rim,circleMap_zero,Complex.re_ofReal_mul,Complex.exp_ofReal_mul_I_re]
  rcases a with rfl|rfl <;> simp
lemma rim_norm (p:0 < r) (e θ:ℝ):‖rim r e θ‖ = r:=by
  rw [rim,norm_circleMap_zero,abs_of_pos p]
lemma rim_d (r e θ:ℝ) :
    HasDerivAt (fun x => off (rim r e x)) ((r:ℂ)*ray e θ) θ:=by
  have k:=((hasDerivAt_circleMap 0 r (e*θ)).scomp θ
    (h:=fun t:ℝ => e*t) ((hasDerivAt_id' θ).const_mul e)).add_const
      (2*(margin:ℂ))
  rw [Complex.real_smul,mul_one] at k
  refine k.congr_deriv ?_
  rw [circleMap_zero,ray]
  ring
lemma heightD (M:Tang.Mirror.Data n p F g) (hn:100 ≤ n)
    (a:Sign e) (rp:0 < r) (h:0 ≤ Real.cos θ) :
    HasDerivAt (height n p F r e) (swing n p F r e θ) θ:=by
  have u:0 ≤ (rim r e θ).re:=by rw [rim_re a];positivity
  have b:HasDerivAt (fun t => Schur.raw n p F (off (rim r e t)))
      ((r:ℂ)*ray e θ*deriv (Schur.raw n p F) (off (rim r e θ))) θ :=
    (rawD n p F _).differentiableAt.hasDerivAt.scomp θ (rim_d r e θ)
  have d:=(norm_logD b (M.raw_ne hn u)).div_const r
  rw [mul_assoc,mul_div_assoc,Complex.re_ofReal_mul,mul_div_cancel_left₀ _ rp.ne',
    mul_div_assoc] at d
  exact d
end Sector
end Tang
end
section
namespace Tang
open Tang.FP Tang.FP.Frac Tang.Schur
namespace Sector
variable {A c s l h:ℝ}
open Tang.Sample Tang.Path
variable {n:ℕ} {p:ℂ[X]} {F g:ℂ → ℂ} {r v q L U e d θ:ℝ}
lemma norm_disk {z:ℂ} (pz:0 < ‖1+z‖) (pd:0 < d) (hd:d < 1)
    (q:‖z/(1+z)‖ ≤ d) :
    ‖Complex.ofReal (1-d^2)*z-Complex.ofReal (d^2)‖ ≤ d:=by
  have t:0 ≤ 1-d^2:=by nlinarith
  rw [norm_div,div_le_iff₀ pz] at q
  have m:=mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) q 2) t
  rw [← sq_le_sq₀ (norm_nonneg _) pd.le]
  rw [mul_pow d] at m
  simp only [Complex.sq_norm,Complex.normSq_apply,Complex.mul_re,Complex.mul_im,
    Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im,
    Complex.one_re,Complex.one_im] at m ⊢
  linarith
lemma direction {z w:ℂ} (pz:0 < ‖1+z‖) (pd:0 < d) (hd:d < 1)
    (q:‖z/(1+z)‖ ≤ d) (hw:‖w‖ = 1) :
    (w*z).re ≤ d*(1+w.re*d)/(1-d^2):=by
  have u:0 < 1-d^2:=by nlinarith
  have e:=norm_disk pz pd hd q
  have h:(w*(Complex.ofReal (1-d^2)*z-Complex.ofReal (d^2))).re ≤ d:=by
    apply (Complex.re_le_norm _).trans
    rwa [norm_mul,hw,one_mul]
  rw [mul_sub,mul_left_comm,Complex.sub_re,Complex.re_ofReal_mul,Complex.mul_re w (Complex.ofReal (d^2)),
    Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero] at h
  rw [le_div_iff₀ u]
  linarith
lemma turn_estimate (M:Tang.Mirror.Data n p F g) (hn:100 ≤ n)
    (att:Attenuation h q A L U)
    (hh:kappa n g-angular n g ≤ h) (hq:2*lineSq (oddPart g) ≤ q)
    (ha:0 < A) (hr:0 < r) (b:r ∈ Icc L U)
    (sg:Sign e) (a:0 < Real.cos θ) :
    swing n p F r e θ ≤ tax A (Real.cos θ) (Real.sin θ):=by
  have t:0 < (rim r e θ).re:=by rw [rim_re sg];positivity
  have m:=att M.S hn hh hq (w:=rim r e θ) t (by rwa [rim_norm hr])
  rw [rim_re sg,rim_norm hr,mul_div_cancel_left₀ _ hr.ne'] at m
  have pz:=(norm_nonneg _).trans_lt (rate_bound (M.positive hn t.le))
  refine (direction pz (shade_nonneg _ _) (shade_lt ha a) m (ray_unit sg θ)).trans_eq ?_
  rw [tax,ray_re sg,neg_mul,← sub_eq_add_neg]
lemma turn_small (M:Tang.Mirror.Data n p F g) (hn:100 ≤ n)
    (att:Attenuation h q A L U)
    (hh:kappa n g-angular n g ≤ h) (hq:2*lineSq (oddPart g) ≤ q)
    (ha:7.25 ≤ A) (hr:0 < r) (b:r ∈ Icc L U)
    (sg:Sign e) (a:|θ| ≤ 0.32) :
    |swing n p F r e θ| ≤ 0.00162:=by
  have t:=rim_norm hr e θ
  have u:0.94 ≤ (rim r e θ).re / ‖rim r e θ‖:=by
    rw [rim_re sg,t,mul_div_cancel_left₀ _ hr.ne']
    have k:=pow_le_pow_left₀ (abs_nonneg _) a 2
    rw [sq_abs] at k
    linarith [Real.one_sub_sq_div_two_le_cos (x:=θ)]
  apply (Complex.abs_re_le_norm _).trans
  rw [norm_mul,ray_unit sg,one_mul]
  exact small_rate M hn att hh hq ha (t.symm ▸ hr) (t.symm ▸ b) u
end Sector
end Tang
end
section
namespace Tang
open Tang.FP Tang.FP.Frac Tang.Schur
namespace Sector
variable {A c s l h:ℝ}
open Tang.Sample Tang.Path
variable {n:ℕ} {p:ℂ[X]} {F g:ℂ → ℂ} {r v q L U e d θ:ℝ}
variable {j:ℝ}
noncomputable def primitive (d j θ:ℝ) :=
  (1-Real.cos θ)/2-penalty (Real.sin θ)+d*θ+j*(Real.sin θ)^5/5
lemma penaltyD (x:ℝ) :
    HasDerivAt penalty (x/2*B (x^2)) x:=by
  have t:=hasDerivAt_id' x
  have u:=((t.pow 2).div_const 4).add ((t.pow 4).div_const 16)
  have v:=u.add ((t.pow 6).div_const 32)
  have a:=v.add (((t.pow 8).const_mul 5).div_const 256)
  have b:=a.add (((t.pow 10).const_mul 7).div_const 512)
  have m:=b.add (((t.pow 12).const_mul 21).div_const 2048)
  have q:=m.add (((t.pow 14).const_mul 33).div_const 4096)
  convert q.add (((t.pow 16).const_mul 429).div_const 65536) using 1
  all_goals first | rfl | (unfold B;norm_num;ring)
lemma primitiveD (d j θ:ℝ):HasDerivAt (primitive d j)
    (gap (Real.sin θ) (Real.cos θ)+d+j*Real.cos θ*Real.sin θ^4) θ:=by
  have h:=Real.hasDerivAt_sin θ
  have g:=(((Real.hasDerivAt_cos θ).const_sub 1).div_const 2).sub
    ((penaltyD (Real.sin θ)).comp θ h)
  convert (g.add ((hasDerivAt_id' θ).const_mul d)).add
    (((h.pow 5).const_mul j).div_const 5) using 1
  all_goals first | rfl | (unfold gap;norm_num;ring)
lemma primitive_end (pd:0 ≤ d) (pj:0 ≤ j) (r:θ ≤ π/2) :
    primitive d j θ ≤ (1-Real.cos θ)/2 - penalty (Real.sin θ) + (d*(π/2)+j/5):=by
  have z:Real.sin θ^5 ≤ 1:=by
    apply le_trans (le_abs_self _)
    rw [abs_pow]
    exact pow_le_one₀ (abs_nonneg _) (Real.abs_sin_le_one _)
  unfold primitive
  linarith [mul_le_mul_of_nonneg_left r pd,mul_le_mul_of_nonneg_left z pj]
lemma compare {a b:ℝ → ℝ} (f g:ℝ → ℝ) (p:0 ≤ θ)
    (df:∀ x ∈ Icc 0 θ,HasDerivAt f (a x) x)
    (dg:∀ x ∈ Icc 0 θ,HasDerivAt g (b x) x)
    (u:∀ x ∈ Ioo 0 θ,a x ≤ b x) :
    f θ ≤ f 0 + g θ - g 0:=by
  have t (x:ℝ) (hx:x ∈ Icc 0 θ):HasDerivAt (fun y => g y - f y) (b x-a x) x :=
    (dg x hx).sub (df x hx)
  have m:MonotoneOn (fun y => g y - f y) (Icc 0 θ) :=
    monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun x hx => (t x hx).continuousAt.continuousWithinAt)
      (fun x hx => (t x (interior_subset hx)).differentiableAt.differentiableWithinAt) (by
        intro x hx
        rw [(t x (interior_subset hx)).deriv,sub_nonneg]
        rw [interior_Icc] at hx
        exact u x hx)
  have e:g 0 - f 0 ≤ g θ - f θ:=m (left_mem_Icc.mpr p) (right_mem_Icc.mpr p) p
  linarith
lemma first_half (M:Tang.Mirror.Data n p F g) (hn:100 ≤ n)
    (att:Attenuation h q A L U)
    (hh:kappa n g-angular n g ≤ h) (hq:2*lineSq (oddPart g) ≤ q)
    (ha:0 < A) (hr:0 < r) (b:r ∈ Icc L U)
    (sg:Sign e) (a:θ ∈ Icc (0:ℝ) (π/2)) (v:Rule A d j) :
    height n p F r e θ ≤ height n p F r e 0 + primitive d j θ:=by
  have f:∀ x ∈ Icc (0:ℝ) θ,
      HasDerivAt (height n p F r e) (swing n p F r e x) x:=by
    intro x hx
    exact heightD M hn sg hr (Real.cos_nonneg_of_mem_Icc
      ⟨by linarith [Real.pi_pos,hx.1],hx.2.trans a.2⟩)
  have u:=compare (b:=fun x => gap (Real.sin x) (Real.cos x)+d+j*Real.cos x*Real.sin x^4)
    _ _ a.1 f (fun x _ => primitiveD d j x) (fun x hx => by
      have u:0 < Real.cos x:=Real.cos_pos_of_mem_Ioo
        ⟨by linarith [Real.pi_pos,hx.1],hx.2.trans_le a.2⟩
      have k:=Real.sin_pos_of_pos_of_lt_pi hx.1 (by linarith [a.2,hx.2,Real.pi_pos])
      exact (turn_estimate M hn att hh hq ha hr b sg u).trans
        (v _ _ k.le u (Real.sin_sq_add_cos_sq _)))
  rwa [show primitive d j 0 = 0 by simp [primitive,penalty],sub_zero] at u
end Sector
end Tang
end
section
namespace Tang
open Tang.FP Tang.FP.Frac Tang.Schur
namespace Sector
variable {A c s l h:ℝ}
open Tang.Sample Tang.Path
variable {n:ℕ} {p:ℂ[X]} {F g:ℂ → ℂ} {r v q L U e d θ:ℝ}
variable {j:ℝ}
lemma start (M:Tang.Mirror.Data n p F g) (hn:100 ≤ n)
    (att:Attenuation h q A L U)
    (hh:kappa n g-angular n g ≤ h) (hq:2*lineSq (oddPart g) ≤ q)
    (ha:7.25 ≤ A) (hr:0 < r) (b:r ∈ Icc L U)
    (sg:Sign e) (a:θ ∈ Icc (0:ℝ) 0.32) :
    height n p F r e 0 ≤ 0.00052 + height n p F r e θ:=by
  have h (x:ℝ) (hx:x ∈ Icc 0 θ) :
      HasDerivAt (fun t => -height n p F r e t) (-swing n p F r e x) x :=
    (heightD M hn sg hr (Real.cos_nonneg_of_mem_Icc ⟨by linarith [hx.1,Real.pi_pos],
      by linarith [hx.2,a.2,Real.pi_gt_d2]⟩)).neg
  have w:=compare (b:=fun _ => 0.00162) _ (fun x => 0.00162*x) a.1 h
    (fun x _ => by simpa using ((hasDerivAt_id' x).const_mul (0.00162:ℝ))) (fun x hx =>
      (neg_le_abs _).trans (turn_small M hn att hh hq ha hr b sg
        (by rw [abs_of_pos hx.1];exact hx.2.le.trans a.2)))
  linarith [a.2]
lemma make_axis (w:ℂ) (hw:‖w‖ = r):∃ e,Sign e ∧ rim r e |w.arg| = w:=by
  have k:circleMap 0 r w.arg = w:=by
    rw [circleMap_zero,← hw]
    exact Complex.norm_mul_exp_arg_mul_I _
  rcases le_total 0 w.arg with j|j
  · exact ⟨1,Or.inl rfl,by rw [rim,one_mul,abs_of_nonneg j,k]⟩
  exact ⟨-1,Or.inr rfl,by rw [rim,neg_one_mul,abs_of_nonpos j,neg_neg,k]⟩
lemma start_value (M:Tang.Mirror.Data n p F g) (hn:100 ≤ n)
    (att:Attenuation h q A L U)
    (hh:kappa n g-angular n g ≤ h) (hq:2*lineSq (oddPart g) ≤ q)
    (ha:7.25 ≤ A) (b:r ∈ Icc L U) (t:Window q L U) (e:ℝ) :
    height n p F r e 0 ≤ 0.00052:=by
  obtain ⟨w,hw,_,k,y⟩:=seed M.S hn t hq b
  obtain ⟨j,u,v⟩:=make_axis w hw
  have z:0 < r:=by linarith [b.1,t.base]
  have m:=start M hn att hh hq ha z b u ⟨abs_nonneg _,k⟩
  have l:height n p F r j |w.arg| ≤ 0:=by
    rw [height,v]
    exact div_nonpos_of_nonpos_of_nonneg (Real.log_nonpos (norm_nonneg _) y) z.le
  rw [show height n p F r e 0 = height n p F r j 0 by simp [height,rim]]
  linarith
structure Zone (h q A L U d j E:ℝ):Prop where
  att:Attenuation h q A L U
  rule:Rule A d j
  window:Window q L U
  high:7.25 ≤ A
  pos:0 ≤ d
  floor:0 ≤ j
  price:0.00053 + d*(3.1416/2)+j/5 ≤ E
lemma right_height {E:ℝ} (M:Tang.Mirror.Data n p F g) (hn:100 ≤ n)
    (b:Zone h q A L U d j E)
    (hh:kappa n g-angular n g ≤ h) (hq:2*lineSq (oddPart g) ≤ q)
    (hr:r ∈ Icc L U) (sg:Sign e) (a:θ ∈ Icc (0:ℝ) (π/2)) :
    height n p F r e θ ≤ (1-Real.cos θ)/2 - penalty (Real.sin θ) + E - 0.00001:=by
  have z:0 < r:=by linarith [b.window.base,hr.1]
  have t:=first_half M hn b.att hh hq (by linarith [b.high]) z hr sg a b.rule
  linarith [start_value M hn b.att hh hq b.high hr b.window e,primitive_end b.pos b.floor a.2,
    b.price,mul_le_mul_of_nonneg_left Real.pi_lt_d4.le b.pos]
end Sector
end Tang
end
section
namespace Tang
open Tang.FP Tang.FP.Frac Tang.Schur
namespace Sector
variable {A c s l h:ℝ}
lemma window0:Window 0.6601 74 133:=by
  convert (window_guard (6601/10000) 74 133 (by norm_num)
    (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)) using 1 <;> norm_num
lemma zone0:Zone 0.45 0.6601 7.25 74 133 0.0016 0.04 0.0116 :=
  ⟨Sample.chart0,row0,window0,by norm_num,by norm_num,by norm_num,by norm_num⟩
lemma window1:Window 0.6601 100 168:=by
  convert (window_guard (6601/10000) 100 168 (by norm_num)
    (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)) using 1 <;> norm_num
lemma zone1:Zone 0.45 0.6601 8 100 168 0.0011 0.0205 0.0065 :=
  ⟨Sample.chart1,row1,window1,by norm_num,by norm_num,by norm_num,by norm_num⟩
lemma window2:Window 0.2501 78 197:=by
  convert (window_guard (2501/10000) 78 197 (by norm_num)
    (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)) using 1 <;> norm_num
lemma zone2:Zone 0.25 0.2501 9.4 78 197 0.00077 0.006 0.0032 :=
  ⟨Sample.chart2,row2,window2,by norm_num,by norm_num,by norm_num,by norm_num⟩
lemma window3:Window 0.08001 105 282:=by
  convert (window_guard (8001/100000) 105 282 (by norm_num)
    (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)) using 1 <;> norm_num
lemma zone3:Zone 0.08 0.08001 12 105 282 0.0008 0 0.0018 :=
  ⟨Sample.chart3,row3,window3,by norm_num,by norm_num,by norm_num,by norm_num⟩
lemma window4:Window 0.012002 200 450:=by
  convert (window_guard (12002/1000000) 200 450 (by norm_num)
    (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)) using 1 <;> norm_num
lemma zone4:Zone 0.012 0.012002 12 200 450 0.0008 0 0.0018 :=
  ⟨Sample.chart4,row3,window4,by norm_num,by norm_num,by norm_num,by norm_num⟩
end Sector
end Tang
end
section
namespace Tang
open Tang.FP Tang.FP.Frac Tang.Schur
namespace Sector
variable {A c s l h:ℝ}
open Tang.Sample Tang.Path
variable {n:ℕ} {p:ℂ[X]} {F g:ℂ → ℂ} {r v q L U e d θ:ℝ}
open scoped ComplexConjugate
variable {w z a:ℂ}
lemma balanced (x:ℝ) {t:ℝ} (ht:0 < t) :
    Real.exp x * (Real.exp (-x)^2 + t^2) = 2*t*Real.cosh (x+Real.log t):=by
  rw [Real.cosh_eq,Real.exp_neg,Real.exp_neg,Real.exp_add,Real.exp_log ht]
  have q:=Real.exp_pos x
  field_simp
  ring
lemma unit_phase (w:ℂ) (n:ℕ) :
    (Real.exp (w.re/n):ℂ)*point n w = Complex.exp (-((w.im:ℂ)*Complex.I)/n):=by
  rw [point,Complex.ofReal_exp,← Complex.exp_add,Complex.ofReal_div,Complex.ofReal_natCast,
    ← add_div,← sub_eq_add_neg]
  congr 2
  linear_combination Complex.re_add_im w
lemma balanced_point (w:ℂ) (n:ℕ) (ha:a ≠ 0) :
    Real.exp (w.re/n)*‖point n w-a‖^2 =
    2*‖a‖*Real.cosh (w.re/n+Real.log ‖a‖) -
      2*(Complex.exp (-((w.im:ℂ)*Complex.I)/n)*conj a).re:=by
  rw [Complex.sq_norm,Complex.normSq_sub,← Complex.sq_norm,← Complex.sq_norm,point_abs,
    neg_div,mul_sub,balanced _ (norm_pos_iff.mpr ha),← unit_phase,mul_assoc _ _ (conj a),
    Complex.re_ofReal_mul]
  ring
lemma progress (hn:0 < (n:ℝ)) (hi:w.im = z.im)
    (h:|w.re|+2*margin ≤ z.re) (ha:a ≠ 0) (hx:|Real.log ‖a‖| ≤ margin/n) :
    Real.exp (w.re/n)*‖point n w-a‖^2 ≤ Real.exp (z.re/n)*‖point n z-a‖^2:=by
  rw [balanced_point _ _ ha,balanced_point _ _ ha,hi]
  apply sub_le_sub_right
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [Real.cosh_le_cosh]
  have j:=div_le_div_of_nonneg_right h hn.le
  rw [add_div,mul_div_assoc] at j
  refine (abs_add_le _ _).trans ?_
  rw [abs_div,abs_of_pos hn]
  exact le_trans (by linarith [(abs_le.mp hx).1]) (le_abs_self _)
lemma normalized_scale (n:ℕ) (hn:0 < (n:ℝ)) (x:ℝ) :
    Real.exp (x/n)^n = Real.exp x:=by
  rw [← Real.exp_natCast_mul,mul_div_cancel₀ _ hn.ne']
lemma reflect_raw (M:Tang.Mirror.Data n p F g) (hn:100 ≤ n)
    (hi:w.im = z.im) (h:|w.re|+2*margin ≤ z.re) :
    Real.exp (w.re/2)*‖Schur.raw n p F w‖ ≤ Real.exp (z.re/2)*‖Schur.raw n p F z‖:=by
  have t:=M.S.toInverse.pos
  have a:=Finset.prod_le_prod₀ (s:=Finset.univ)
    (fun i _ => mul_nonneg (Real.exp_pos _).le (sq_nonneg _))
    (fun i _ => progress t hi h (M.root_ne i) (M.logRoots hn i))
  simp only [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin,
    normalized_scale _ t,Finset.prod_pow] at a
  rw [← sq_le_sq₀ (by positivity) (by positivity),mul_pow,mul_pow,
    show ∀ y,Real.exp (y/2)^2 = Real.exp y from fun y => by
      rw [sq,← Real.exp_add,add_halves],
    show Real.exp (z.re/2)^2 = Real.exp z.re by rw [sq,← Real.exp_add,add_halves]]
  simp only [Schur.raw,M.A.form,norm_mul,norm_prod,mul_pow]
  rw [mul_left_comm _ (‖M.A.lead‖^2),mul_left_comm _ (‖M.A.lead‖^2)]
  exact mul_le_mul_of_nonneg_left a (sq_nonneg _)
end Sector
end Tang
end
section
namespace Tang
open Tang.FP Tang.FP.Frac Tang.Schur
namespace Sector
variable {A c s l h:ℝ}
open Tang.Sample Tang.Path
variable {n:ℕ} {p:ℂ[X]} {F g:ℂ → ℂ} {r v q L U e d θ:ℝ}
variable {w z:ℂ} {j E:ℝ}
noncomputable def cap (E r:ℝ) (w:ℂ) :=
  r*(1/2-penalty (w.im/r)+E)
noncomputable def front (w:ℂ):ℂ:=⟨|w.re|,w.im⟩
lemma front_norm (w:ℂ):‖front w‖ = ‖w‖:=by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)]
  simp only [Complex.sq_norm,Complex.normSq_apply,front,← sq,sq_abs]
lemma penalty_even (s:ℝ):penalty (-s) = penalty s:=by
  unfold penalty
  ring
lemma rim_penalty (u:Sign e) (p:0 < r) (θ:ℝ) :
    penalty ((rim r e θ).im/r) = penalty (Real.sin θ):=by
  rw [rim,circleMap_zero,Complex.im_ofReal_mul,Complex.exp_ofReal_mul_I_im,mul_div_cancel_left₀ _ p.ne']
  rcases u with rfl|rfl
  · rw [one_mul]
  rw [neg_one_mul,Real.sin_neg,penalty_even]
lemma front_arc (e:‖w‖ = r) :
    ∃ d θ,Sign d ∧ θ ∈ Icc (0:ℝ) (π/2) ∧ rim r d θ = front w:=by
  have t:=(front_norm w).trans e
  obtain ⟨d,h,v⟩:=make_axis _ t
  exact ⟨d,_,h,⟨abs_nonneg _,Complex.abs_arg_le_pi_div_two_iff.mpr (abs_nonneg _)⟩,v⟩
lemma front_price (M:Tang.Mirror.Data n p F g) (hn:100 ≤ n)
    (b:Zone h q A L U d j E)
    (hh:kappa n g-angular n g ≤ h) (hq:2*lineSq (oddPart g) ≤ q)
    (hr:r ∈ Icc L U) (hw:‖w‖ = r) :
    Real.exp (w.re/2)*‖Schur.raw n p F w‖ ≤ Real.exp (cap E r w):=by
  have p0:=b.window.base.trans hr.1
  have rp:0 < r:=by linarith
  obtain ⟨u,t,hu,ht,z⟩:=front_arc hw
  have m:=right_height M hn b hh hq hr hu ht
  rw [height,z,div_le_iff₀ rp] at m
  have v:=rim_re hu t r
  rw [z] at v
  have a:penalty (Real.sin t) = penalty (w.im/r):=by
    rw [← rim_penalty hu rp,z];rfl
  rw [a] at m
  have d0:0 ≤ (front w).re:=abs_nonneg _
  have p1:=norm_pos_iff.mpr (M.raw_ne hn d0)
  have x:|w.re|+2*margin ≤ (off (front w)).re:=by
    simp [off,front]
  refine (reflect_raw M hn (show w.im = (off (front w)).im by simp [off,front]) x).trans ?_
  rw [← Real.log_le_log_iff (by positivity) (by positivity),
    Real.log_mul (Real.exp_pos _).ne' p1.ne',Real.log_exp,Real.log_exp,cap,off,
    Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,
    Complex.re_ofNat,v]
  unfold off at m
  unfold margin at *
  linarith
end Sector
end Tang
end
section
namespace Tang
open Tang.FP Tang.FP.Frac Tang.Schur
namespace Sector
variable {A c s l h:ℝ}
open Tang.Sample Tang.Path
variable {n:ℕ} {p:ℂ[X]} {F g:ℂ → ℂ} {r v q L U e d θ:ℝ}
open scoped ComplexConjugate
variable {w z:ℂ} {j E:ℝ}
lemma penalty_bound (θ:ℝ) (h:θ ∈ Icc (0:ℝ) (π/2)) :
    Real.cos θ/2 ≤ 1/2-penalty (Real.sin θ):=by
  have m:=compare (a:=fun _ => 0)
    (b:=fun t => gap (Real.sin t) (Real.cos t)+0+0*Real.cos t*Real.sin t^4)
    (fun _ => 0) (primitive 0 0) h.1 (fun t _ => hasDerivAt_const t 0)
    (fun t _ => primitiveD 0 0 t) (fun t ht => by
      have p:=Real.sin_pos_of_pos_of_lt_pi ht.1 (by linarith [ht.2,h.2,Real.pi_pos])
      simpa using gap_nonneg p.le (Real.sin_sq_add_cos_sq t))
  simp [primitive,penalty] at m
  unfold penalty
  linarith
lemma base_price (he:0 ≤ E) (hr:0 < r) (hw:‖w‖ = r) :
    |w.re|/2 ≤ cap E r w:=by
  obtain ⟨u,t,hu,ht,z⟩:=front_arc hw
  have v:=rim_re hu t r
  rw [z] at v
  have a:penalty (Real.sin t) = penalty (w.im/r):=by
    rw [← rim_penalty hu hr,z];rfl
  have b:=penalty_bound t ht
  rw [a] at b
  change (front w).re / 2 ≤ _
  rw [v,cap]
  linarith [mul_le_mul_of_nonneg_left b hr.le,mul_nonneg hr.le he]
lemma size_lower (M:Tang.Mirror.Data n p F g) (hn:100 ≤ n):0.999 ≤ M.size:=by
  have np:=M.S.toInverse.pos
  have h:=smallRadial M.S.toInverse hn
  have z:=M.S.toInverse.pUpper
  have e:=mul_le_mul_of_nonneg_right (show (n:ℝ) ≤ (n:ℝ)^2 by nlinarith [High.high hn])
    (sub_nonneg.mpr z)
  have b:=one_add_mul_le_pow (show -2 ≤ ‖p.eval 0‖ - 1 by linarith [norm_nonneg (p.eval 0)]) n
  rw [add_sub_cancel] at b
  rw [M.size_eq,le_div_iff₀ M.orig_pos]
  refine le_trans ?_ (pow_le_pow_left₀ (norm_nonneg _) M.S.toInverse.leRoot n)
  linarith
lemma power_abs (np:0 < (n:ℝ)) (w:ℂ):‖point n w‖^n = Real.exp (-w.re):=by
  rw [point_abs,normalized_scale n np]
lemma average_price (M:Tang.Mirror.Data n p F g) (hn:100 ≤ n)
    (b:Zone h q A L U d j E)
    (hh:kappa n g-angular n g ≤ h) (hq:2*lineSq (oddPart g) ≤ q)
    (hr:r ∈ Icc L U) (hw:‖w‖ = r) :
    Real.exp (w.re/2)*‖M.average.eval (point n w)‖ ≤ 1.001 * Real.exp (cap E r w):=by
  have x:=front_price M hn b hh hq hr hw
  have y:=front_price M hn b hh hq hr
    (show ‖-conj w‖ = r by rw [norm_neg,RingHomIsometric.norm_map,hw])
  have d0:(conj (point n w))⁻¹ = point n (-conj w):=by
    rw [point,point,← Complex.exp_conj,map_div₀,map_neg,map_natCast,← Complex.exp_neg]
    congr 1
    ring
  have k:=congrArg norm (M.raw_flip (z:=point n w) (Complex.exp_ne_zero _))
  rw [d0,norm_mul,norm_pow,RingHomIsometric.norm_map,norm_mul,RingHomIsometric.norm_map,
    power_abs M.S.toInverse.pos] at k
  have h:Real.exp (w.re/2)*(M.size*‖M.dual.eval (point n w)‖) ≤ Real.exp (cap E r w):=by
    rw [Tang.Mirror.Data.size,← k,← mul_assoc,← Real.exp_add]
    rw [Complex.neg_re,Complex.conj_re,
      show cap E r (-conj w) = cap E r w by simp [cap]] at y
    rw [show w.re/2 + -w.re = -w.re/2 by ring]
    exact y
  have s:=M.size_pos
  rw [M.average_eq,norm_div,← Complex.ofReal_one,← Complex.ofReal_add,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos (by positivity:0 < 1+M.size),← mul_div_assoc,
    div_le_iff₀ (by positivity)]
  have a:=norm_add_le (Q p F (point n w)) ((M.size:ℂ)*M.dual.eval (point n w))
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos s] at a
  rw [Schur.raw] at x
  linarith [Real.exp_pos (cap E r w),mul_le_mul_of_nonneg_left a (Real.exp_pos (w.re/2)).le,
    mul_le_mul_of_nonneg_left (size_lower M hn) (Real.exp_pos (cap E r w)).le]
end Sector
end Tang
end
section
namespace Tang
open Tang.FP Tang.FP.Frac Tang.Schur
namespace Sector
variable {A c s l h:ℝ}
open Tang.Sample Tang.Path
variable {n:ℕ} {p:ℂ[X]} {F g:ℂ → ℂ} {r v q L U e d θ:ℝ}
open scoped ComplexConjugate
open Tang.PairInterp
variable {w z:ℂ} {j E:ℝ}
noncomputable def response (n:ℕ) (P:ℂ[X]) (w:ℂ):=V n P (w/n)
lemma response_eq (np:0 < n) (P:ℂ[X]) (w:ℂ) :
    response n P w = Complex.exp (w/2) * P.eval (point n w):=by
  rw [response,V,mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr np.ne'),Schur.point,neg_div]
lemma response_sym (M:Tang.Mirror.Data n p F g) (w:ℂ) :
    response n M.body (-conj w) = -conj (response n M.body w):=by
  rw [response,response,← M.reflection,map_div₀,map_natCast,neg_div]
lemma cap_nn (b:Zone h q A L U d j E):0 ≤ E:=by
  linarith [b.price,b.pos,b.floor]
theorem response_bound (M:Tang.Mirror.Data n p F g) (hn:100 ≤ n)
    (b:Zone h q A L U d j E)
    (hh:kappa n g-angular n g ≤ h) (hq:2*lineSq (oddPart g) ≤ q)
    (hr:r ∈ Icc L U) (hw:‖w‖ = r) :
    ‖response n M.body w‖ ≤ 3.001 * Real.exp (cap E r w):=by
  have a:=average_price M hn b hh hq hr hw
  have x:=base_price (cap_nn b) (by linarith [b.window.base,hr.1]:0 < r) hw
  have c:=Real.exp_le_exp.mpr (show w.re/2 ≤ cap E r w by linarith [le_abs_self w.re])
  have m:=Real.exp_le_exp.mpr (show -(w.re/2) ≤ cap E r w by linarith [neg_le_abs w.re])
  rw [response_eq (by omega:0 < n),norm_mul,Complex.norm_exp,Complex.div_ofNat_re,M.body_eq,
    norm_mul,RingHomIsometric.norm_map,M.norm,one_mul]
  have e:=(norm_add_le (M.average.eval (point n w) - 1) (M.β^2 * (point n w)^n)).trans
    (add_le_add_left (norm_sub_le _ _) _)
  rw [norm_one,norm_mul,norm_pow,norm_pow,M.norm,one_pow,one_mul,power_abs M.S.toInverse.pos] at e
  have t:=mul_le_mul_of_nonneg_left e (Real.exp_pos (w.re/2)).le
  rw [mul_add,← Real.exp_add,show w.re/2 + -w.re = -(w.re/2) by ring] at t
  linarith
end Sector
end Tang
end
section
namespace Tang
open Tang.FP Tang.FP.Frac Tang.Schur
namespace Sector
variable {A c s l h:ℝ}
open Tang.Sample Tang.Path
variable {n:ℕ} {p:ℂ[X]} {F g:ℂ → ℂ} {r v q L U e d θ:ℝ}
open scoped ComplexConjugate
variable {w z:ℂ} {j E:ℝ}
def coeff:ℕ → Frac
  | 0 => 703956825/2147483648
  | 1 => 26072475/134217728
  | 2 => -7300293/268435456
  | 3 => 853281/134217728
  | 4 => -790075/536870912
  | 5 => 38675/134217728
  | 6 => -11475/268435456
  | 7 => 561/134217728
  | 8 => -429/2147483648
  | _ => 0
noncomputable def core (k:ℕ):=(coeff (k+1)).val
noncomputable def base:=(coeff 0).val
noncomputable def series (z:ℂ):=∑ k ∈ Finset.range 8,(core k:ℂ)*z^(k+1)
noncomputable def harmonic (r:ℝ) (w:ℂ):=(r:ℂ)*series ((w/r)^2)
noncomputable def cosine (b:ℝ):ℕ → ℝ
  | 0 => 1
  | 1 => b
  | k+2 => 2*b*cosine b (k+1)-cosine b k
lemma cosine_pow (hz:‖z‖ = 1) (n:ℕ):(z^n).re = cosine z.re n:=by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => simp [cosine]
    | 1 => simp [cosine]
    | n+2 =>
      have h:z*z = Complex.ofReal (2*z.re)*z-1:=by
        have e:conj z*z = 1:=by
          rw [mul_comm,Complex.mul_conj,← Complex.sq_norm,hz]
          norm_num
        rw [← Complex.add_conj,add_mul,e]
        ring
      have t:z^(n+2) = Complex.ofReal (2*z.re)*z^(n+1)-z^n:=by
        rw [pow_add,sq,h,pow_succ]
        ring
      rw [t,Complex.sub_re,Complex.re_ofReal_mul,ih (n+1) (by omega),ih n (by omega),cosine]
set_option maxHeartbeats 1000000 in
lemma series_value (hz:‖z‖ = 1) (b:z.re = 1-2*s^2) :
    (series z).re + base = 1/2 - penalty s:=by
  rw [series,Complex.re_sum]
  simp only [Complex.re_ofReal_mul,cosine_pow hz,b]
  norm_num [Finset.sum_range_succ,core,base,coeff,cosine,penalty]
  ring
lemma harmonic_value (hr:0 < r) (hw:‖w‖ = r) :
    (harmonic r w).re + r*base = r*(1/2 - penalty (w.im/r)):=by
  let z:ℂ:=w/r
  have b:‖z‖ = 1:=by
    rw [show z = w/r from rfl,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr,
      hw,div_self hr.ne']
  have h:‖z^2‖ = 1:=by rw [norm_pow,b,one_pow]
  have v:(z^2).re = 1-2*(w.im/r)^2:=by
    have e:z.im=w.im/r:=Complex.div_ofReal_im w r
    have m:=congrArg (· ^ 2) b
    rw [Complex.sq_norm,Complex.normSq_apply] at m
    rw [sq,Complex.mul_re,← e]
    linarith
  rw [harmonic,Complex.re_ofReal_mul,← mul_add]
  exact congrArg (r*·) (series_value h v)
end Sector
end Tang
end
section
namespace Tang
open Tang.FP Tang.FP.Frac Tang.Schur
namespace Sector
variable {A c s l h:ℝ}
open Tang.Sample Tang.Path
variable {n:ℕ} {p:ℂ[X]} {F g:ℂ → ℂ} {r v q L U e d θ:ℝ}
open scoped ComplexConjugate
variable {w z:ℂ} {j E:ℝ}
noncomputable def discounted (n:ℕ) (P:ℂ[X]) (r:ℝ) (w:ℂ) :=
  PairInterp.W n P w * Complex.exp (-harmonic r w)
lemma harmonic_reflect (r:ℝ) (w:ℂ):harmonic r (-conj w) = conj (harmonic r w):=by
  simp only [harmonic,series,map_mul,_root_.map_sum,map_pow,map_div₀,Complex.conj_ofReal,neg_div,neg_sq]
lemma harmonic_zero (r:ℝ):harmonic r 0 = 0:=by simp [harmonic,series]
lemma harmonic_diff (r:ℝ):Differentiable ℂ (harmonic r):=by
  unfold harmonic series
  fun_prop
lemma entire (n:ℕ) (P:ℂ[X]):Differentiable ℂ (PairInterp.W n P):=by
  have d:Differentiable ℂ (fun z => P.eval z):=P.differentiable
  unfold PairInterp.W
  exact Differentiable.mul (by fun_prop) (d.comp (f:=fun w => Complex.exp (-w/n)) (by fun_prop))
lemma discounted_diff (n:ℕ) (P:ℂ[X]) (r:ℝ) :
    Differentiable ℂ (discounted n P r) :=
  (entire n P).mul (harmonic_diff r).neg.cexp
lemma discounted_reflect (M:Tang.Mirror.Data n p F g) (r:ℝ) (w:ℂ) :
    discounted n M.body r (-conj w) = -conj (discounted n M.body r w):=by
  have k:2 ≤ n:=by have:=M.S.high;omega
  rw [discounted,discounted,PairInterp.shift k,PairInterp.shift k]
  change response n M.body _ * _ = -conj (response n M.body _ * _)
  rw [response_sym M,harmonic_reflect,map_mul,← Complex.exp_conj,map_neg,neg_mul]
lemma discounted_zero (M:Tang.Mirror.Data n p F g) (r:ℝ) :
    discounted n M.body r 0 = PairInterp.W n M.body 0:=by
  rw [discounted,harmonic_zero,neg_zero,Complex.exp_zero,mul_one]
lemma discounted_slope (M:Tang.Mirror.Data n p F g) (r:ℝ) :
    (deriv (discounted n M.body r) 0).re = 2*(Tang.Mirror.initial g*conj M.β).re/(1+M.size)-
      M.β.re:=by
  have e:deriv (fun w => Complex.exp (-harmonic r w)) 0 = 0:=by
    have h:deriv (harmonic r) 0 = 0:=by
      have d:Differentiable ℂ series:=by unfold series;fun_prop
      have y:=(d.differentiableAt (x:=((0:ℂ)/r)^2)).hasDerivAt.comp (0:ℂ)
        (((hasDerivAt_id' (0:ℂ)).div_const (r:ℂ)).pow 2)
      exact (((y.const_mul (r:ℂ)).deriv).trans (by simp))
    have k:=((harmonic_diff r 0).hasDerivAt.neg).cexp
    rw [h,neg_zero,mul_zero] at k
    exact k.deriv
  have p0:=M.price_zero
  rw [PairInterp.target,ite_eq_left rfl] at p0
  have di:DifferentiableAt ℂ (fun w => Complex.exp (-harmonic r w)) 0 :=
    (harmonic_diff r).neg.cexp 0
  unfold discounted
  rw [deriv_fun_mul (entire n M.body 0) di,
    harmonic_zero,neg_zero,Complex.exp_zero,mul_one,e,mul_zero,add_zero]
  exact p0
lemma discounted_bound (M:Tang.Mirror.Data n p F g) (hn:100 ≤ n)
    (b:Zone h q A L U d j E)
    (hh:kappa n g-angular n g ≤ h) (hq:2*lineSq (oddPart g) ≤ q)
    (hr:r ∈ Icc L U) (hw:‖w‖ = r) :
    ‖discounted n M.body r w‖ ≤ 3.001 * Real.exp (r*(base+E)):=by
  have t:=harmonic_value (by linarith [b.window.base,hr.1]:0 < r) hw
  rw [discounted,norm_mul,PairInterp.shift (by omega:2 ≤ n)]
  refine (mul_le_mul_of_nonneg_right (response_bound M hn b hh hq hr hw)
    (norm_nonneg _)).trans_eq ?_
  rw [Complex.norm_exp,Complex.neg_re,mul_assoc,← Real.exp_add]
  unfold cap
  congr 2
  linarith
end Sector
end Tang
end
end
end

section
section
section
open Set MeasureTheory MeasureTheory.Measure Polynomial ENNReal Metric Filter Topology Erdos1044
open scoped Real
section
namespace Tang
open scoped Classical ComplexConjugate
namespace Residue
open circleIntegral
variable {ι:Type*} {a:ι → ℂ} {s:Finset ι} {f g:ℂ → ℂ} {R C:ℝ} {z w:ℂ}
noncomputable def line (a:ι → ℂ) (s:Finset ι) (z:ℂ):=∏ i ∈ s,(z-a i)
noncomputable def fee (a:ι → ℂ) (s:Finset ι) (f:ℂ → ℂ) (i:ι) :=
  f (a i)/line a (s.erase i) (a i)
noncomputable def lagrangePart (a:ι → ℂ) (s:Finset ι) (f:ℂ → ℂ) (z:ℂ) :=
  ∑ i ∈ s,fee a s f i * line a (s.erase i) z
lemma lineD (a:ι → ℂ) (s:Finset ι):Differentiable ℂ (line a s):=by
  unfold line
  exact Differentiable.fun_finsetProd (f:=fun i w => w-a i)
    fun _ _ => differentiable_id.sub_const _
lemma lagrangePartD (a:ι → ℂ) (s:Finset ι) (f:ℂ → ℂ) :
    Differentiable ℂ (lagrangePart a s f):=by
  unfold lagrangePart
  apply Differentiable.fun_sum
  intro i _
  exact (lineD a _).const_mul _
lemma dSlope (hf:Differentiable ℂ f) (z:ℂ):Differentiable ℂ (dslope f z) :=
  differentiableOn_univ.mp ((Complex.differentiableOn_dslope
    (show (univ:Set ℂ) ∈ 𝓝 z from univ_mem)).mpr hf.differentiableOn)
lemma line_ne (h:∀ i ∈ s,z ≠ a i):line a s z ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun i hi => sub_ne_zero.mpr (h i hi)
lemma line_drop {i:ι} (hi:i ∈ s) (a:ι → ℂ) (z:ℂ) :
    line a s z = (z-a i)*line a (s.erase i) z :=
  (Finset.mul_prod_erase _ (fun j => z-a j) hi).symm
lemma line_vanish {i:ι} (hi:i ∈ s) (a:ι → ℂ):line a s (a i) = 0 :=
  Finset.prod_eq_zero hi (sub_self _)
lemma line_simple (ha:Function.Injective a) (s:Finset ι) (i:ι) :
    line a (s.erase i) (a i) ≠ 0:=by
  apply line_ne
  intro j hj h
  exact (Finset.mem_erase.mp hj).1 (ha h.symm)
lemma lagrangePart_eq (ha:Function.Injective a) {i:ι} (hi:i ∈ s) (f:ℂ → ℂ) :
    lagrangePart a s f (a i) = f (a i):=by
  rw [lagrangePart,Finset.sum_eq_single_of_mem _ hi]
  · rw [fee,div_mul_cancel₀ _ (line_simple ha s i)]
  intro j _ ne
  rw [line_vanish (Finset.mem_erase.mpr ⟨Ne.symm ne,hi⟩),mul_zero]
lemma factor (ha:Function.Injective a) (hf:Differentiable ℂ f)
    (h:∀ i ∈ s,f (a i) = 0) :
    ∃ g:ℂ → ℂ,Differentiable ℂ g ∧ ∀ z,f z = g z * line a s z:=by
  induction s using Finset.induction_on generalizing f with
  | empty => exact ⟨f,hf,by simp [line]⟩
  | @insert i s ne ih =>
    have z:=h i (Finset.mem_insert_self i s)
    have v:∀ j ∈ s,dslope f (a i) (a j) = 0:=by
      intro j hj
      have d:a j ≠ a i:=by intro e;exact ne (ha e ▸ hj)
      rw [dslope_of_ne _ d,slope_def_field,z,h j (Finset.mem_insert_of_mem hj)]
      simp
    obtain ⟨g,d,e⟩:=ih (dSlope hf (a i)) v
    refine ⟨g,d,fun w => ?_⟩
    have y:=sub_smul_dslope f (a i) w
    rw [smul_eq_mul,e,z,sub_zero] at y
    rw [← y,line,line,Finset.prod_insert ne]
    ring
lemma decompose (ha:Function.Injective a) (s:Finset ι) (hf:Differentiable ℂ f) :
    ∃ g:ℂ → ℂ,Differentiable ℂ g ∧ ∀ z,(∀ i ∈ s,z ≠ a i) →
      f z/line a s z = g z + ∑ i ∈ s,fee a s f i/(z-a i):=by
  have h:∀ i ∈ s,(f-lagrangePart a s f) (a i) = 0 :=
    fun i hi => by rw [Pi.sub_apply,lagrangePart_eq ha hi,sub_self]
  obtain ⟨g,d,e⟩:=factor ha (hf.sub (lagrangePartD a s f)) h
  refine ⟨g,d,fun z hz => ?_⟩
  rw [div_eq_iff (line_ne hz),add_mul,Finset.sum_mul]
  have b:=e z
  rw [Pi.sub_apply,lagrangePart] at b
  rw [← b]
  have u:(∑ i ∈ s,fee a s f i / (z-a i) * line a s z) =
      ∑ i ∈ s,fee a s f i * line a (s.erase i) z:=Finset.sum_congr rfl fun i hi => by
    rw [line_drop hi a z,← mul_assoc,div_mul_cancel₀ _ (sub_ne_zero.mpr (hz i hi))]
  rw [u,sub_add_cancel]
end Residue
end Tang
end
section
namespace Tang
open scoped Classical ComplexConjugate
namespace Residue
open circleIntegral
variable {ι:Type*} {a:ι → ℂ} {s:Finset ι} {f g:ℂ → ℂ} {R C:ℝ} {z w:ℂ}
noncomputable def contour (R:ℝ) (f:ℂ → ℂ) :=
  (2*π*Complex.I:ℂ)⁻¹ * ∮ w in C(0,R),f w
lemma contour_eq (p:0 < R) (h:∀ w,‖w‖ = R → f w = g w) :
    contour R f = contour R g:=by
  rw [contour,contour]
  congr 1
  exact circleIntegral.integral_congr p.le fun w hw => h w (mem_sphere_zero_iff_norm.mp hw)
lemma contour_le (p:0 < R) (h:∀ w,‖w‖ = R → ‖f w‖ ≤ C) :
    ‖contour R f‖ ≤ R*C :=
  norm_two_pi_i_inv_smul_integral_le_of_norm_le_const p.le
    fun w hw => h w (mem_sphere_zero_iff_norm.mp hw)
lemma contour_add (p:0 < R) (cf:ContinuousOn f (sphere 0 R))
    (cg:ContinuousOn g (sphere 0 R)) :
    contour R (fun w => f w+g w) = contour R f + contour R g:=by
  rw [contour,contour,contour,circleIntegral.integral_add
    (cf.circleIntegrable p.le) (cg.circleIntegrable p.le),mul_add]
lemma contour_sub (p:0 < R) (cf:ContinuousOn f (sphere 0 R))
    (cg:ContinuousOn g (sphere 0 R)) :
    contour R (fun w => f w-g w) = contour R f - contour R g:=by
  rw [contour,contour,contour,circleIntegral.integral_sub
    (cf.circleIntegrable p.le) (cg.circleIntegrable p.le),mul_sub]
lemma contour_const (z:ℂ) (f:ℂ → ℂ) (R:ℝ) :
    contour R (fun w => z*f w) = z*contour R f:=by
  rw [contour,contour,circleIntegral.integral_const_mul,mul_left_comm]
lemma pole (p:‖z‖ < R) (a:ℂ) :
    contour R (fun w => a/(w-z)) = a:=by
  simp only [div_eq_mul_inv]
  rw [contour_const,contour,integral_sub_inv_of_mem_ball (mem_ball_zero_iff.mpr p),
    inv_mul_cancel₀ (by simp [Real.pi_ne_zero]),mul_one]
lemma total (ha:Function.Injective a) (p:0 < R) (hu:∀ i ∈ s,‖a i‖ < R)
    (hf:Differentiable ℂ f) :
    contour R (fun w => f w/line a s w) = ∑ i ∈ s,fee a s f i:=by
  obtain ⟨g,d,e⟩:=decompose ha s hf
  let b (i:ι) (w:ℂ):=fee a s f i / (w - a i)
  have c (i:ι) (hi:i ∈ s):ContinuousOn (b i) (sphere 0 R):=by
    refine continuousOn_const.div (continuousOn_id.sub continuousOn_const) ?_
    intro w hw
    exact sub_ne_zero.mpr fun h => (hu i hi).ne
      (h ▸ mem_sphere_zero_iff_norm.mp hw)
  have k:ContinuousOn (fun w => ∑ i ∈ s,b i w) (sphere 0 R) :=
    continuousOn_finsetSum _ c
  have m:contour R (fun w => f w/line a s w) =
      contour R (fun w => g w + ∑ i ∈ s,b i w):=by
    apply contour_eq p
    intro w hw
    exact e w (fun i hi eq => (hu i hi).ne (eq ▸ hw))
  rw [m,contour_add p d.continuous.continuousOn k,contour,contour,
    DiffContOnCl.circleIntegral_eq_zero p.le d.diffContOnCl,mul_zero,zero_add,
    circleIntegral.integral_fun_sum (f:=b) (fun i hi => (c i hi).circleIntegrable p.le),
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun i hi => pole (hu i hi) (fee a s f i)
end Residue
end Tang
end
section
namespace Tang
open scoped Classical ComplexConjugate
namespace Residue
open circleIntegral
variable {ι:Type*} {a:ι → ℂ} {s:Finset ι} {f g:ℂ → ℂ} {R C:ℝ} {z w:ℂ}
noncomputable def omitPole (a:ι → ℂ) (s:Finset ι) (f:ℂ → ℂ) (z:ℂ) :=
  dslope (fun w => f w - f z/line a s z*line a s w) z
lemma omitD (a:ι → ℂ) (s:Finset ι) (hf:Differentiable ℂ f) (z:ℂ) :
    Differentiable ℂ (omitPole a s f z) :=
  dSlope (hf.sub ((lineD a s).const_mul _)) z
lemma omitted (f:ℂ → ℂ) (hz:line a s z ≠ 0) (w:ℂ) :
    (w-z) * omitPole a s f z w = f w - f z/line a s z*line a s w:=by
  rw [omitPole,← smul_eq_mul,sub_smul_dslope,div_mul_cancel₀ _ hz,sub_self,sub_zero]
lemma fee_omit (f:ℂ → ℂ) (hz:∀ i ∈ s,z ≠ a i) {i:ι} (hi:i ∈ s) :
    fee a s (omitPole a s f z) i = fee a s f i/(a i-z):=by
  have v:=omitted f (line_ne hz) (a i)
  rw [line_vanish hi,mul_zero,sub_zero] at v
  rw [fee,fee,← v,div_right_comm,mul_div_cancel_left₀ _ (sub_ne_zero.mpr (hz i hi).symm)]
lemma not_boundary (hz:‖z‖ < R) (hw:w ∈ sphere (0:ℂ) R):w ≠ z :=
  fun h => hz.ne (h ▸ mem_sphere_zero_iff_norm.mp hw)
lemma quotientC (hu:∀ i ∈ s,‖a i‖ < R) (hf:Differentiable ℂ f) :
    ContinuousOn (fun w => f w / line a s w) (sphere 0 R) :=
  hf.continuous.continuousOn.div (lineD a s).continuous.continuousOn
    (fun _ hw => line_ne fun i hi => not_boundary (hu i hi) hw)
lemma evaluate (ha:Function.Injective a) (hu:∀ i ∈ s,‖a i‖ < R)
    (hf:Differentiable ℂ f) (hz:∀ i ∈ s,z ≠ a i) (h:‖z‖ < R) :
    contour R (fun w => f w / line a s w / (w-z)) =
      f z/line a s z + ∑ i ∈ s,fee a s f i/(a i-z):=by
  have p:=(norm_nonneg _).trans_lt h
  have g:=omitD a s hf z
  have c:ContinuousOn (fun w => (f z/line a s z)/(w-z)) (sphere 0 R) :=
    continuousOn_const.div (continuousOn_id.sub continuousOn_const)
      (fun _ hw => sub_ne_zero.mpr (not_boundary h hw))
  have e:contour R (fun w => f w / line a s w / (w-z)) =
      contour R (fun w => f z/line a s z/(w-z) + omitPole a s f z w / line a s w):=by
    refine contour_eq p ?_
    intro w hw
    have x:=mem_sphere_zero_iff_norm.mpr hw
    have y:=line_ne (a:=a) (s:=s) (fun i hi => not_boundary (hu i hi) x)
    have b:=sub_ne_zero.mpr (not_boundary h x)
    have r:=line_ne hz
    have u:=omitted f r w
    rw [mul_comm,← _root_.eq_div_iff b] at u
    rw [u]
    field_simp
    ring
  rw [e,contour_add p c (quotientC hu g),pole h,total ha p hu g]
  exact congrArg (_+·) (Finset.sum_congr rfl fun i hi => fee_omit f hz hi)
end Residue
end Tang
end
section
namespace Tang
open scoped Classical ComplexConjugate
namespace Residue
open circleIntegral
variable {ι:Type*} {a:ι → ℂ} {s:Finset ι} {f g:ℂ → ℂ} {R C:ℝ} {z w:ℂ}
variable {u:ℂ}
lemma singleC (h:‖z‖ < R) (a:ℂ) :
    ContinuousOn (fun w => a/(w-z)) (sphere 0 R) :=
  continuousOn_const.div (continuousOn_id.sub continuousOn_const)
    (fun _ hw => sub_ne_zero.mpr (not_boundary h hw))
lemma twiceC (h:‖z‖ < R) (k:‖u‖ < R) (a:ℂ) :
    ContinuousOn (fun w => a/(w-z)/(w-u)) (sphere 0 R) :=
  (singleC h _).div (continuousOn_id.sub continuousOn_const)
    (fun _ hw => sub_ne_zero.mpr (not_boundary k hw))
lemma twice_nil (h:‖z‖ < R) (k:‖u‖ < R) (a:ℂ) :
    contour R (fun w => a/(w-z)/(w-u)) = 0:=by
  have p:=(norm_nonneg _).trans_lt h
  rcases eq_or_ne u z with rfl|ne
  · have e:=integral_sub_zpow_of_ne (by norm_num:(-2:ℤ) ≠ -1) 0 u R
    simp only [zpow_neg,zpow_ofNat] at e
    simp_rw [div_div,← sq,div_eq_mul_inv]
    rw [contour_const,contour,e,mul_zero,mul_zero]
  have t:contour R (fun w => a/(w-z)/(w-u)) =
      contour R (fun w => (z-u)⁻¹*(a/(w-z)-a/(w-u))):=by
    apply contour_eq p
    intro w hw
    have m:=mem_sphere_zero_iff_norm.mpr hw
    have l:=sub_ne_zero.mpr (not_boundary h m)
    have r:=sub_ne_zero.mpr (not_boundary k m)
    have d:=sub_ne_zero.mpr ne.symm
    field_simp
    ring
  rw [t,contour_const,contour_sub p (singleC h _) (singleC k _),pole h,pole k,sub_self,mul_zero]
lemma trace_dslope (hf:Differentiable ℂ f) (hz:line a s z ≠ 0) (hu:line a s u ≠ 0) :
    omitPole a s f z u / line a s u = dslope (fun w => f w / line a s w) z u:=by
  rcases eq_or_ne u z with rfl|ne
  · have t:=((hf u).hasDerivAt.div (lineD a s u).hasDerivAt hu).deriv
    have k:=((hf u).hasDerivAt.sub ((lineD a s u).hasDerivAt.const_mul
      (f u / line a s u))).deriv
    rw [omitPole,dslope_same,dslope_same]
    change deriv (fun w => f w - f u/line a s u*line a s w) u / line a s u =
      deriv (fun w => f w / line a s w) u
    rw [show deriv (fun w => f w - f u/line a s u*line a s w) u =
      deriv f u - f u/line a s u * deriv (line a s) u from k,
      show deriv (fun w => f w / line a s w) u =
        (deriv f u*line a s u - f u*deriv (line a s) u)/(line a s u)^2 from t]
    field_simp
  have b:=omitted f hz u
  rw [mul_comm,← _root_.eq_div_iff (sub_ne_zero.mpr ne)] at b
  rw [dslope_of_ne _ ne,slope_def_field,b]
  field_simp
theorem divided (ha:Function.Injective a) (haR:∀ i ∈ s,‖a i‖ < R)
    (hf:Differentiable ℂ f) (hz:∀ i ∈ s,z ≠ a i) (hu:∀ i ∈ s,u ≠ a i)
    (h:‖z‖ < R) (k:‖u‖ < R) :
    contour R (fun w => f w/line a s w/(w-z)/(w-u)) =
    dslope (fun w => f w/line a s w) z u + ∑ i ∈ s,fee a s f i/(a i-z)/(a i-u):=by
  have p:=(norm_nonneg _).trans_lt h
  have g:=omitD a s hf z
  have m:contour R (fun w => f w/line a s w/(w-z)/(w-u)) =
      contour R (fun w => f z/line a s z/(w-z)/(w-u) +
        omitPole a s f z w/line a s w/(w-u)):=by
    apply contour_eq p
    intro w hw
    have x:=mem_sphere_zero_iff_norm.mpr hw
    have y:=line_ne (a:=a) (s:=s) (fun i hi => not_boundary (haR i hi) x)
    have b:=sub_ne_zero.mpr (not_boundary h x)
    have o:=sub_ne_zero.mpr (not_boundary k x)
    have r:=line_ne hz
    have v:=omitted f r w
    rw [mul_comm,← _root_.eq_div_iff b] at v
    rw [v]
    field_simp
    ring
  have c:ContinuousOn (fun w => omitPole a s f z w/line a s w/(w-u)) (sphere 0 R) :=
    (quotientC haR g).div (continuousOn_id.sub continuousOn_const)
      fun _ hw => sub_ne_zero.mpr (not_boundary k hw)
  rw [m,contour_add p (twiceC h k _) c,twice_nil h k,zero_add,evaluate ha haR g hu k,
    trace_dslope hf (line_ne hz) (line_ne hu)]
  exact congrArg (_+·) (Finset.sum_congr rfl fun i hi => by rw [fee_omit f hz hi])
end Residue
end Tang
end
section
namespace Tang
open scoped Classical ComplexConjugate
namespace Residue
open circleIntegral
variable {ι:Type*} {a:ι → ℂ} {s:Finset ι} {f g:ℂ → ℂ} {R C:ℝ} {z w:ℂ}
variable {x y m:ℝ}
noncomputable def tilt (x y:ℝ) (w:ℂ):=(x:ℂ) + Complex.I * y * w
lemma tilt_sq (x y:ℝ) (w:ℂ) :
    ‖tilt x y w‖^2 = (x-y*w.im)^2 + (y*w.re)^2:=by
  simp only [tilt,Complex.sq_norm,Complex.normSq_apply,Complex.add_re,Complex.add_im,
    Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im]
  ring
lemma tilt_limit (hm:0 < m) (h:x^2 + (y*R)^2 ≤ m^2) (hw:‖w‖ = R) :
    ‖tilt x y w‖ ≤ m - x*y*w.im/m:=by
  have t:=sq_nonneg (‖tilt x y w‖ - m)
  rw [sub_sq,tilt_sq] at t
  have e:w.re^2 + w.im^2 = R^2:=by
    rw [← hw,Complex.sq_norm,Complex.normSq_apply];ring
  rw [le_sub_iff_add_le,← mul_div_cancel_right₀ ‖tilt x y w‖ hm.ne',← add_div,div_le_iff₀ hm]
  linarith [congrArg (y^2*·) e]
lemma linear_cost (hr:0 < R) (hc:0 ≤ C) (hm:0 < m)
    (h:x^2+(y*R)^2 ≤ m^2)
    (bnd:∀ z,‖z‖ = R → ‖f z‖ ≤ C*‖tilt x y z‖) :
    ‖contour R f‖ ≤ R*C*m:=by
  let T (t:ℝ):=R*C*m-(R*C*x*y*R/m)*Real.sin t
  have ct:Continuous T:=by unfold T;fun_prop
  have e:(∫ t in (0:ℝ)..2*π,T t) = 2*π*(R*C*m):=by
    rw [show T = (fun t => R*C*m-(R*C*x*y*R/m)*Real.sin t) from rfl,
      intervalIntegral.integral_sub (intervalIntegrable_const)
        ((Real.continuous_sin.const_mul _).intervalIntegrable _ _),
      intervalIntegral.integral_const,intervalIntegral.integral_const_mul,integral_sin]
    simp
  have b:‖∮ z in C(0,R),f z‖ ≤ 2*π*(R*C*m):=by
    rw [← e,circleIntegral]
    refine intervalIntegral.norm_integral_le_of_norm_le Real.two_pi_pos.le
      (Eventually.of_forall (fun t _ => ?_)) (ct.intervalIntegrable _ _)
    have s:‖circleMap 0 R t‖ = R:=by rw [norm_circleMap_zero,abs_of_pos hr]
    rw [norm_smul,deriv_circleMap,norm_mul,Complex.norm_I,s,mul_one]
    refine (mul_le_mul_of_nonneg_left ((bnd _ s).trans
      (mul_le_mul_of_nonneg_left (tilt_limit hm h s) hc)) hr.le).trans_eq ?_
    rw [circleMap_zero,Complex.im_ofReal_mul,Complex.exp_ofReal_mul_I_im]
    unfold T
    ring
  rw [contour,norm_mul,norm_inv]
  have e:‖(2*π*Complex.I:ℂ)‖ = 2*π:=by simp
  rw [e,inv_mul_le_iff₀ Real.two_pi_pos]
  exact b
end Residue
end Tang
end
section
namespace Tang
open scoped Classical ComplexConjugate
open Tang.Sector Tang.Residue
namespace DiskPair
variable {m n:ℕ} {a:Fin m → ℂ} {u z w:ℂ} {R:ℝ} {P:ℂ[X]}
structure Nodes (R:ℝ) (a:Fin m → ℂ):Prop where
  rad:0 < R
  pos:∀ i,0 < (a i).re
  distinct:Function.Injective a
  inside:∀ i,‖a i‖ < R
noncomputable def pole (a:Fin m → ℂ) (i:Fin m × Bool) :=
  if i.2 then a i.1 else -conj (a i.1)
noncomputable def pairN (u w:ℂ):=(w-u)*(w+conj u)/(-(‖u‖:ℂ)^2)
noncomputable def pairD (R:ℝ) (u w:ℂ) :=
  (1-conj u*w/(R:ℂ)^2)*(1+u*w/(R:ℂ)^2)
noncomputable def upper (a:Fin m → ℂ) (w:ℂ):=∏ i,pairN (a i) w
noncomputable def lower (R:ℝ) (a:Fin m → ℂ) (w:ℂ):=∏ i,pairD R (a i) w
noncomputable def divisor (a:Fin m → ℂ):=∏ i,(-(‖a i‖:ℂ)^2)
noncomputable def transfer (R:ℝ) (a:Fin m → ℂ) (w:ℂ) :=
  Complex.exp (harmonic R w)*upper a w/lower R a w
noncomputable def casted (n:ℕ) (P:ℂ[X]) (R:ℝ) (a:Fin m → ℂ) (w:ℂ) :=
  discounted n P R w * divisor a * lower R a w
lemma pole_ne {z:ℂ} (d:∀ i,z ≠ a i) (r:∀ i,z ≠ -conj (a i)) :
    ∀ i ∈ Finset.univ,z ≠ pole a i:=by
  rintro ⟨i,b⟩ _
  cases b <;> simp [pole,d i,r i]
lemma line_scale (a:Fin m → ℂ) (w:ℂ) :
    line (pole a) Finset.univ w = ∏ i,(w-a i)*(w+conj (a i)):=by
  rw [line,Fintype.prod_prod_type]
  simp [pole,sub_neg_eq_add]
lemma upper_eq (a:Fin m → ℂ) (w:ℂ) :
    upper a w = line (pole a) Finset.univ w / divisor a:=by
  rw [upper,line_scale,divisor]
  simp only [pairN,Finset.prod_div_distrib]
lemma pairN_zero (h:u ≠ 0):pairN u 0 = 1:=by
  rw [pairN,zero_sub,zero_add,neg_mul,Complex.mul_conj,← Complex.sq_norm,Complex.ofReal_pow,
    div_self (neg_ne_zero.mpr (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr
      (norm_ne_zero_iff.mpr h))))]
lemma pairN_reflect (u w:ℂ):pairN u (-conj w) = conj (pairN u w):=by
  rw [pairN,pairN,map_div₀,map_mul,map_add,map_sub,map_neg,map_pow,Complex.conj_ofReal,
    starRingEnd_self_apply]
  ring
lemma pairD_reflect (R:ℝ) (u w:ℂ):pairD R u (-conj w) = conj (pairD R u w):=by
  simp only [pairD,map_mul,map_sub,map_add,map_one,map_div₀,map_pow,Complex.conj_ofReal,
    starRingEnd_self_apply]
  ring
lemma pairD_zero (R:ℝ) (u:ℂ):pairD R u 0 = 1:=by simp [pairD]
lemma upperD (a:Fin m → ℂ):Differentiable ℂ (upper a):=by
  simp only [funext (upper_eq a)]
  exact (lineD (pole a) Finset.univ).div_const _
lemma lowerD (R:ℝ) (a:Fin m → ℂ):Differentiable ℂ (lower R a):=by
  unfold lower pairD
  fun_prop
lemma castedD (n:ℕ) (P:ℂ[X]) (R:ℝ) (a:Fin m → ℂ) :
    Differentiable ℂ (casted n P R a) :=
  ((discounted_diff n P R).mul_const _).mul (lowerD R a)
lemma transfer_sym (R:ℝ) (a:Fin m → ℂ) (w:ℂ) :
    transfer R a (-conj w) = conj (transfer R a w):=by
  simp only [transfer,upper,lower,pairN_reflect,pairD_reflect,harmonic_reflect,
    ← Complex.exp_conj,map_mul,map_div₀,_root_.map_prod]
end DiskPair
end Tang
end
section
namespace Tang
open scoped Classical ComplexConjugate
open Tang.Sector Tang.Residue
namespace DiskPair
variable {m n:ℕ} {a:Fin m → ℂ} {u z w:ℂ} {R:ℝ} {P:ℂ[X]}
lemma den_ne (hu:‖u‖ < R) (hw:‖w‖ ≤ R) :
    pairD R u w ≠ 0:=by
  have rp:=(norm_nonneg _).trans_lt hu
  have p:‖u‖*‖w‖/R^2 < 1:=by
    rw [div_lt_one (sq_pos_of_pos rp),sq]
    exact (mul_le_mul_of_nonneg_left hw (norm_nonneg u)).trans_lt (mul_lt_mul_of_pos_right hu rp)
  have d:‖conj u*w/(R:ℂ)^2‖ < 1:=by
    rw [norm_div,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos rp,
      RingHomIsometric.norm_map]
    exact p
  have e:‖u*w/(R:ℂ)^2‖ < 1:=by
    rw [norm_div,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos rp]
    exact p
  refine mul_ne_zero (sub_ne_zero.mpr ?_) ?_
  · intro h
    rw [← h,norm_one] at d
    exact lt_irrefl _ d
  intro h
  have t:u*w/(R:ℂ)^2 = -1:=by linear_combination h
  rw [t,norm_neg,norm_one] at e
  exact lt_irrefl _ e
lemma factor_circle (p:0 < R) (hw:‖w‖ = R) (u:ℂ) :
    ‖w-u‖ = R*‖1-conj u*w/(R:ℂ)^2‖:=by
  have x:(R:ℂ)^2 = w*conj w:=by
    rw [Complex.mul_conj,← Complex.sq_norm,hw,Complex.ofReal_pow]
  have d:w ≠ 0:=norm_pos_iff.mp (hw.symm ▸ p)
  have e:conj w - conj u = conj w * (1-conj u*w/(R:ℂ)^2):=by
    rw [x,mul_sub,mul_one,← mul_div_assoc]
    have d₁:conj w ≠ 0:=(_root_.map_ne_zero (conj:ℂ →+* ℂ)).mpr d
    field_simp
  rw [← Complex.norm_conj (w-u),map_sub,e,norm_mul,
    RingHomIsometric.norm_map,hw]
lemma pair_circle (p:0 < R) (hw:‖w‖ = R) (u:ℂ) :
    ‖(w-u)*(w+conj u)‖ = R^2 * ‖pairD R u w‖:=by
  have h:=factor_circle p hw (-conj u)
  rw [sub_neg_eq_add,map_neg,starRingEnd_self_apply,neg_mul,neg_div,sub_neg_eq_add] at h
  rw [norm_mul,h,factor_circle p hw,pairD,norm_mul]
  ring
namespace Nodes
variable (D:Nodes R a)
include D
lemma nonzero (i:Fin m):a i ≠ 0:=by
  intro h
  have d:=D.pos i
  simp [h] at d
omit D in
lemma polar (i:Fin m × Bool):‖pole a i‖ = ‖a i.1‖:=by
  rcases i with ⟨i,b⟩
  cases b <;> simp [pole]
lemma near:∀ i ∈ Finset.univ,‖pole a i‖ < R:=by
  intro i _
  rw [polar]
  exact D.inside _
lemma disjoint (i j:Fin m):a i ≠ -conj (a j):=by
  intro h
  have t:=congrArg Complex.re h
  rw [Complex.neg_re,Complex.conj_re] at t
  linarith [D.pos i,D.pos j]
lemma oneToOne:Function.Injective (pole a):=by
  rintro ⟨i,b⟩ ⟨j,c⟩ h
  cases b <;> cases c <;> simp only [pole,Bool.false_eq_true,ite_false,ite_true,
    Prod.mk.injEq] at h ⊢
  · exact ⟨D.distinct ((conj:ℂ →+* ℂ).injective (neg_inj.mp h)),trivial⟩
  · exact (D.disjoint j i h.symm).elim
  · exact (D.disjoint i j h).elim
  exact ⟨D.distinct h,trivial⟩
lemma divisor_ne:divisor a ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun i _ => neg_ne_zero.mpr
    (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (D.nonzero i))))
lemma lower_ne (hw:‖w‖ ≤ R):lower R a w ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun i _ => den_ne (D.inside i) hw
lemma boundary (hw:‖w‖ = R):line (pole a) Finset.univ w ≠ 0 :=
  line_ne fun i hi => not_boundary (D.near i hi) (mem_sphere_zero_iff_norm.mpr hw)
lemma line_radius (hw:‖w‖ = R):‖line (pole a) Finset.univ w‖ =
    (R^2)^m * ‖lower R a w‖:=by
  rw [line_scale,norm_prod,lower,norm_prod]
  simp_rw [pair_circle D.rad hw]
  rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
end Nodes
end DiskPair
end Tang
end
section
namespace Tang
open scoped Classical ComplexConjugate
open Tang.Sector Tang.Residue
namespace DiskPair
variable {m n:ℕ} {a:Fin m → ℂ} {u z w:ℂ} {R:ℝ} {P:ℂ[X]}
noncomputable def cost (R:ℝ) (a:Fin m → ℂ) (E:ℝ) :=
  3.001 * Real.exp (R*(base+E)) * ∏ i,(‖a i‖/R)^2
noncomputable def ratio (n:ℕ) (P:ℂ[X]) (R:ℝ) (a:Fin m → ℂ) (w:ℂ) :=
  casted n P R a w / line (pole a) Finset.univ w
namespace Nodes
variable (D:Nodes R a)
include D
lemma line_zero:line (pole a) Finset.univ 0 ≠ 0:=by
  apply line_ne
  intro i _
  apply Ne.symm
  rw [← norm_ne_zero_iff,polar]
  exact norm_ne_zero_iff.mpr (D.nonzero _)
lemma upper_zero:upper a 0 = 1 :=
  Finset.prod_eq_one fun i _ => pairN_zero (D.nonzero i)
lemma transfer_zero:transfer R a 0 = 1:=by
  rw [transfer,Sector.harmonic_zero,Complex.exp_zero,D.upper_zero]
  simp [lower,pairD_zero]
omit D in
lemma line_clear (h:∀ i,‖z‖ < ‖a i‖) :
    ∀ i ∈ Finset.univ,z ≠ pole a i:=by
  intro i _ e
  have k:=h i.1
  rw [e,polar] at k
  exact lt_irrefl _ k
lemma transfer_ne (hz:‖z‖ < R) (h:∀ i,‖z‖ < ‖a i‖) :
    transfer R a z ≠ 0:=by
  rw [transfer,upper_eq]
  exact div_ne_zero (mul_ne_zero (Complex.exp_ne_zero _)
    (div_ne_zero (line_ne (line_clear h)) D.divisor_ne)) (D.lower_ne hz.le)
lemma regular (hz:‖z‖ < R) :
    DifferentiableAt ℂ (transfer R a) z :=
  (((harmonic_diff R).cexp z).mul (upperD a z)).div (lowerD R a z) (D.lower_ne hz.le)
lemma original (n:ℕ) (P:ℂ[X]) (hz:‖z‖ < R)
    (h:line (pole a) Finset.univ z ≠ 0) :
    ratio n P R a z * transfer R a z = PairInterp.W n P z:=by
  have d:=D.divisor_ne
  have l:=D.lower_ne hz.le
  have e:=Complex.exp_ne_zero (harmonic R z)
  rw [ratio,casted,transfer,discounted,Complex.exp_neg,upper_eq]
  field_simp
lemma line_radius_eq (hw:‖w‖ = R) (n:ℕ) (P:ℂ[X]) :
    ‖ratio n P R a w‖ = ‖discounted n P R w‖ * ∏ i,(‖a i‖/R)^2:=by
  have l:=norm_ne_zero_iff.mpr (D.lower_ne hw.le)
  have d:‖divisor a‖ = ∏ i,‖a i‖^2:=by
    rw [divisor,norm_prod]
    simp only [norm_neg,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)]
  simp only [ratio,casted,norm_div,norm_mul,d,D.line_radius hw,div_pow,
    Finset.prod_div_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  rw [mul_div_mul_right _ _ l,mul_div_assoc]
lemma boundary_price {p:ℂ[X]} {F g:ℂ → ℂ}
    {h q A L U d j E:ℝ} (M:Tang.Mirror.Data n p F g)
    (hn:100 ≤ n) (b:Zone h q A L U d j E)
    (hh:kappa n g-angular n g ≤ h) (hq:2*lineSq (oddPart g) ≤ q)
    (hr:R ∈ Icc L U) (hw:‖w‖ = R) :
    ‖ratio n M.body R a w‖ ≤ cost R a E:=by
  rw [D.line_radius_eq hw,cost]
  exact mul_le_mul_of_nonneg_right (discounted_bound M hn b hh hq hr hw)
    (Finset.prod_nonneg fun _ _ => sq_nonneg _)
end Nodes
end DiskPair
end Tang
end
section
namespace Tang
open scoped Classical ComplexConjugate
open Tang.Sector Tang.Residue
namespace DiskPair
variable {m n:ℕ} {a:Fin m → ℂ} {u z w:ℂ} {R:ℝ} {P:ℂ[X]}
variable {x y C B:ℝ} {p:ℂ[X]} {F g:ℂ → ℂ}
structure Match (R:ℝ) (a:Fin m → ℂ) (z:ℂ) (x y:ℝ):Prop where
  inside:‖z‖ < R
  small:∀ i,‖z‖ < ‖a i‖
  right:z = 0 ∨ 0 < z.re
  exact:tilt x y z = transfer R a z
  slope:z = 0 → (Complex.I*y:ℂ) = deriv (transfer R a) 0
noncomputable def source (n:ℕ) (P:ℂ[X]) (R:ℝ) (a:Fin m → ℂ) (x y:ℝ) (w:ℂ) :=
  casted n P R a w * tilt x y w
noncomputable def value (n:ℕ) (P:ℂ[X]) (z:ℂ) :=
  if z = 0 then (deriv (PairInterp.W n P) 0).re else (PairInterp.W n P z).re/z.re
lemma tilt_sym (x y:ℝ) (w:ℂ):tilt x y (-conj w) = conj (tilt x y w):=by
  simp only [tilt,map_add,map_mul,Complex.conj_ofReal,Complex.conj_I]
  ring
lemma tiltD (x y:ℝ) (w:ℂ) :
    HasDerivAt (tilt x y) (Complex.I*y) w:=by
  have t:=(((hasDerivAt_id' w).const_mul (Complex.I*y)).const_add (x:ℂ))
  rw [mul_one] at t
  exact t
lemma sourceD (n:ℕ) (P:ℂ[X]) (R:ℝ) (a:Fin m → ℂ) (x y:ℝ) :
    Differentiable ℂ (source n P R a x y) :=
  (castedD n P R a).mul (fun w => (tiltD x y w).differentiableAt)
lemma source_eq (n:ℕ) (P:ℂ[X]) (R:ℝ) (a:Fin m → ℂ) (x y:ℝ) (w:ℂ) :
    source n P R a x y w / line (pole a) Finset.univ w =
      ratio n P R a w * tilt x y w:=by
  rw [source,ratio]
  ring
namespace Nodes
variable (D:Nodes R a)
include D
lemma source_match (n:ℕ) (P:ℂ[X]) (t:Match R a z x y) :
    source n P R a x y z / line (pole a) Finset.univ z = PairInterp.W n P z:=by
  rw [source_eq,t.exact]
  exact D.original _ _ t.inside (line_ne (line_clear t.small))
lemma source_flip (n:ℕ) (P:ℂ[X]) (t:Match R a z x y) :
    source n P R a x y (-conj z) / line (pole a) Finset.univ (-conj z) =
      PairInterp.W n P (-conj z):=by
  rw [source_eq,tilt_sym,t.exact,← transfer_sym]
  have n0:‖-conj z‖ = ‖z‖:=by simp
  exact D.original _ _ (n0.trans_lt t.inside) (line_ne (line_clear fun i =>
    n0.trans_lt (t.small i)))
lemma source_zero (n:ℕ) (P:ℂ[X]) (t:Match R a 0 x y) :
    deriv (fun w => source n P R a x y w/line (pole a) Finset.univ w) 0 =
      deriv (PairInterp.W n P) 0:=by
  have u:(fun w => ratio n P R a w * transfer R a w) =ᶠ[𝓝 0] PairInterp.W n P:=by
    filter_upwards [ball_mem_nhds (0:ℂ) D.rad,
      ((lineD (pole a) Finset.univ).continuous.continuousAt (x:=0)).eventually_ne D.line_zero]
      with w hw hv
    exact D.original _ _ (mem_ball_zero_iff.mp hw) hv
  rw [show (fun w => source n P R a x y w/line (pole a) Finset.univ w) =
    (fun w => ratio n P R a w*tilt x y w) from funext (source_eq _ _ _ _ _ _)]
  have d:DifferentiableAt ℂ (ratio n P R a) 0 :=
    (castedD n P R a 0).div (lineD (pole a) Finset.univ 0) D.line_zero
  rw [← u.deriv_eq,deriv_fun_mul d (tiltD x y 0).differentiableAt,deriv_fun_mul d (D.regular t.inside),
    t.exact,(tiltD x y 0).deriv,t.slope rfl]
lemma source_slope (M:Tang.Mirror.Data n p F g) (t:Match R a z x y) :
    (dslope (fun w => source n M.body R a x y w / line (pole a) Finset.univ w)
      z (-conj z)).re = value n M.body z:=by
  rcases eq_or_ne z 0 with e|e
  · subst z
    rw [map_zero,neg_zero,dslope_same,D.source_zero n M.body t,value,ite_eq_left rfl]
  have z0:=t.right.resolve_left e
  have b:-conj z ≠ z:=by
    intro u
    have d:=congrArg Complex.re u
    rw [Complex.neg_re,Complex.conj_re] at d
    linarith
  have k:2 ≤ n:=by have:=M.S.high; omega
  have r:PairInterp.W n M.body (-conj z) = -conj (PairInterp.W n M.body z):=by
    rw [PairInterp.shift k,PairInterp.shift k]
    exact response_sym M z
  have f (w:ℂ):-conj w - w = -Complex.ofReal (2*w.re):=by
    rw [← Complex.add_conj]; ring
  rw [dslope_of_ne _ b,slope_def_field,D.source_match _ _ t,D.source_flip _ _ t,r,
    f,f,neg_div_neg_eq,
    ← Complex.ofReal_div,Complex.ofReal_re,mul_div_mul_left _ _ (by norm_num:(2:ℝ) ≠ 0),
    value,ite_eq_right e]
end Nodes
end DiskPair
end Tang
end
section
namespace Tang
open scoped Classical ComplexConjugate
open Tang.Sector Tang.Residue
namespace DiskPair
variable {m n:ℕ} {a:Fin m → ℂ} {u z w:ℂ} {R:ℝ} {P:ℂ[X]}
variable {x y C B:ℝ} {p:ℂ[X]} {F g:ℂ → ℂ}
noncomputable def nodeFee (n:ℕ) (P:ℂ[X]) (R:ℝ) (a:Fin m → ℂ) (z:ℂ) (x y:ℝ)
    (j:Fin m) :=
  fee (pole a) Finset.univ (source n P R a x y) (j,true) / (a j-z) / (a j+conj z)
lemma source_sym (M:Tang.Mirror.Data n p F g) (R:ℝ) (a:Fin m → ℂ) (x y:ℝ) (w:ℂ) :
    source n M.body R a x y (-conj w) = -conj (source n M.body R a x y w):=by
  simp only [source,casted,tilt_sym,discounted_reflect M,divisor,lower,pairD_reflect,
    map_mul,map_neg,map_pow,Complex.conj_ofReal,_root_.map_prod,neg_mul]
lemma line_mirror (a:Fin m → ℂ) (j:Fin m) :
    line (pole a) (Finset.univ.erase (j,false)) (-conj (a j)) =
      -conj (line (pole a) (Finset.univ.erase (j,true)) (a j)):=by
  rw [line,line,PairInterp.split,PairInterp.split,map_mul,_root_.map_prod]
  simp only [pole,Bool.not_false,Bool.not_true,ite_true,Bool.false_eq_true,ite_false,
    map_sub,map_neg,starRingEnd_self_apply,map_mul]
  rw [← neg_mul]
  congr 1
  · ring
  apply Finset.prod_congr rfl
  intro i _
  ring
lemma both (M:Tang.Mirror.Data n p F g) (R:ℝ) (a:Fin m → ℂ) (z:ℂ) (x y:ℝ)
    (j:Fin m) :
    fee (pole a) Finset.univ (source n M.body R a x y) (j,false) /
      (pole a (j,false)-z) / (pole a (j,false)- -conj z) =
      conj (nodeFee n M.body R a z x y j):=by
  have f (k:Fin m):pole a (k,false) = -conj (a k):=rfl
  have t (k:Fin m):pole a (k,true) = a k:=rfl
  rw [nodeFee,fee,fee,f,t,source_sym M,
    Subsingleton.elim (α:=DecidableEq (Fin m × Bool))
      (fun a b => Classical.propDecidable (a=b)) inferInstance,
    line_mirror,neg_div_neg_eq,map_div₀,map_div₀,map_div₀,
    map_add,map_sub,starRingEnd_self_apply]
  rw [show -conj (a j)-z = -(conj (a j)+z) by ring,
    show -conj (a j) - -conj z = -(conj (a j)-conj z) by ring]
  rw [div_neg,div_neg,neg_div,neg_neg,div_right_comm]
lemma paired (M:Tang.Mirror.Data n p F g) (R:ℝ) (a:Fin m → ℂ) (z:ℂ) (x y:ℝ) :
    (∑ i,fee (pole a) Finset.univ (source n M.body R a x y) i /
      (pole a i-z)/(pole a i- -conj z)).re =
        ∑ j,2*(nodeFee n M.body R a z x y j).re:=by
  rw [Fintype.sum_prod_type,Complex.re_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [Fintype.sum_bool,both M,Complex.add_re,Complex.conj_re,two_mul,
    show pole a (j,true) = a j from rfl,sub_neg_eq_add]
  rfl
end DiskPair
end Tang
end
section
namespace Tang
open scoped Classical ComplexConjugate
open Tang.Sector Tang.Residue
namespace DiskPair
variable {m n:ℕ} {a:Fin m → ℂ} {u z w:ℂ} {R:ℝ} {P:ℂ[X]}
variable {x y C B:ℝ} {p:ℂ[X]} {F g:ℂ → ℂ}
noncomputable def integrand (n:ℕ) (P:ℂ[X]) (R:ℝ) (a:Fin m → ℂ) (z:ℂ) (x y:ℝ)
    (w:ℂ) :=
  source n P R a x y w / line (pole a) Finset.univ w / (w-z) / (w- -conj z)
lemma cost_nonneg (R:ℝ) (a:Fin m → ℂ) (E:ℝ):0 ≤ cost R a E :=
  mul_nonneg (by positivity) (Finset.prod_nonneg fun _ _ => sq_nonneg _)
namespace Nodes
variable (D:Nodes R a)
include D
lemma integral_eq (M:Tang.Mirror.Data n p F g) (t:Match R a z x y) :
    (contour R (integrand n M.body R a z x y)).re =
    value n M.body z + ∑ j,2*(nodeFee n M.body R a z x y j).re:=by
  have u:‖-conj z‖ = ‖z‖:=by simp
  have e:=divided D.oneToOne D.near (sourceD n M.body R a x y)
    (line_clear t.small) (line_clear (z:=-conj z) fun i => u.trans_lt (t.small i))
    t.inside (u.trans_lt t.inside)
  exact (congrArg Complex.re e).trans (by rw [Complex.add_re,D.source_slope M t,paired M])
lemma integral_bound (M:Tang.Mirror.Data n p F g) (t:Match R a z x y)
    (bound:∀ w,‖w‖ = R → ‖ratio n M.body R a w‖ ≤ C)
    (hc:0 ≤ C) (hb:0 < B) (hl:x^2 + (y*R)^2 ≤ B^2) :
    value n M.body z + ∑ j,2*(nodeFee n M.body R a z x y j).re ≤ R * (C/(R-‖z‖)^2) * B:=by
  rw [← D.integral_eq M t]
  refine (Complex.re_le_norm _).trans (linear_cost D.rad (by positivity) hb hl ?_)
  intro w hw
  have l:0 < R-‖z‖:=sub_pos.mpr t.inside
  have j:=(norm_sub_norm_le w z)
  have k:=norm_sub_norm_le w (-conj z)
  rw [hw] at j
  rw [hw,norm_neg,RingHomIsometric.norm_map] at k
  rw [integrand,source_eq,norm_div,norm_div,norm_mul,div_div,div_mul_eq_mul_div]
  exact div_le_div₀ (by positivity)
    (mul_le_mul_of_nonneg_right (bound w hw) (norm_nonneg _)) (sq_pos_of_pos l)
      (by rw [sq]; exact mul_le_mul j k l.le (norm_nonneg _))
variable {h q A L U d j E:ℝ}
theorem estimate (M:Tang.Mirror.Data n p F g) (hn:100 ≤ n)
    (b:Zone h q A L U d j E)
    (hh:kappa n g-angular n g ≤ h) (hq:2*lineSq (oddPart g) ≤ q)
    (hr:R ∈ Icc L U) (t:Match R a z x y)
    (hb:0 < B) (hl:x^2 + (y*R)^2 ≤ B^2) :
    value n M.body z ≤ R * (cost R a E/(R-‖z‖)^2) * B +
      ∑ i,-2*(nodeFee n M.body R a z x y i).re:=by
  have b:=D.integral_bound M t (fun w hw => D.boundary_price M hn b hh hq hr hw)
    (cost_nonneg R a E) hb hl
  simp_rw [neg_mul,Finset.sum_neg_distrib]
  linarith
end Nodes
end DiskPair
end Tang
end
section
namespace Tang
open scoped Classical ComplexConjugate
open Tang.Sector Tang.Residue
namespace DiskPair
variable {m n:ℕ} {a:Fin m → ℂ} {u z w:ℂ} {R:ℝ} {P:ℂ[X]}
lemma im_cost {X:ℝ} (h:‖u‖-u.re ≤ X):u.im^2 ≤ 2*‖u‖*X:=by
  have e:‖u‖^2 = u.re^2 + u.im^2:=by rw [Complex.sq_norm,Complex.normSq_apply];ring
  linarith [sq_nonneg (‖u‖-u.re),mul_le_mul_of_nonneg_left h (norm_nonneg u)]
lemma euclidean {X Y:ℝ} (hx:‖u‖-u.re ≤ X) (hy:‖w‖-w.re ≤ Y) :
    (‖u‖+‖w‖)^2 - ‖w+conj u‖^2 ≤ 2*(√(‖u‖*Y)+√(‖w‖*X))^2:=by
  have p:=sub_nonneg.mpr (Complex.re_le_norm u)
  have q:=sub_nonneg.mpr (Complex.re_le_norm w)
  have x:=p.trans hx
  have y:=q.trans hy
  have a:u.im*w.im ≤ 2*√(‖u‖*Y)*√(‖w‖*X):=by
    refine (le_abs_self _).trans ((sq_le_sq₀ (abs_nonneg _) (by positivity)).mp ?_)
    rw [sq_abs,mul_pow,mul_pow,mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
    exact (mul_le_mul (im_cost hx) (im_cost hy) (sq_nonneg _) (by positivity)).trans_eq (by ring)
  rw [Complex.sq_norm,Complex.normSq_add,starRingEnd_self_apply,
    ← Complex.sq_norm,← Complex.sq_norm,RingHomIsometric.norm_map,Complex.mul_re,
    add_sq (√(‖u‖*Y)),Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
  linarith [mul_nonneg p q,mul_le_mul_of_nonneg_left hx (norm_nonneg w),
    mul_le_mul_of_nonneg_left hy (norm_nonneg u)]
lemma corrected {X Y c:ℝ} (hx:‖u‖-u.re ≤ X) (hy:‖w‖-w.re ≤ Y)
    (h:2*(√(‖u‖*Y)+√(‖w‖*X))^2 ≤ (1-c)*(‖u‖+‖w‖)^2) :
    c*(‖u‖+‖w‖)^2 ≤ ‖w+conj u‖^2:=by
  linarith [euclidean hx hy]
end DiskPair
end Tang
end
section
namespace Tang
open scoped Classical ComplexConjugate
open Tang.Sector Tang.Residue
namespace DiskPair
variable {m n:ℕ} {a:Fin m → ℂ} {u z w:ℂ} {R:ℝ} {P:ℂ[X]}
noncomputable def distance (R:ℝ) (u w:ℂ):=‖1-conj u*w/(R:ℂ)^2‖
noncomputable def slack (R:ℝ) (u w:ℂ) :=
  (1-‖u‖^2/R^2)*(1-‖w‖^2/R^2)
lemma slack_pos (hu:‖u‖ < R) (hw:‖w‖ < R):0 < slack R u w:=by
  have r:=(norm_nonneg _).trans_lt hu
  exact mul_pos (sub_pos.mpr ((div_lt_one (sq_pos_of_pos r)).mpr
    (sq_lt_sq₀ (norm_nonneg _) r.le |>.mpr hu)))
    (sub_pos.mpr ((div_lt_one (sq_pos_of_pos r)).mpr
    (sq_lt_sq₀ (norm_nonneg _) r.le |>.mpr hw)))
lemma distance_sq (r:0 < R) (u w:ℂ) :
    distance R u w ^ 2 = slack R u w + ‖w-u‖^2/R^2:=by
  have e:((1:ℂ)*conj (conj u*w/(R:ℂ)^2)).re = (w*conj u).re/R^2:=by
    rw [one_mul,map_div₀,map_pow,Complex.conj_ofReal,← Complex.ofReal_pow,Complex.div_ofReal_re,
      Complex.conj_re,mul_comm]
  rw [distance,Complex.sq_norm,Complex.normSq_sub,e,← Complex.sq_norm,← Complex.sq_norm,
    norm_one,norm_div,norm_mul,RingHomIsometric.norm_map,norm_pow,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos r,Complex.sq_norm (w-u),Complex.normSq_sub,
    ← Complex.sq_norm,← Complex.sq_norm]
  unfold slack
  field_simp
  ring
lemma compare_distance {d t c:ℝ} (hu:‖u‖ < R) (hw:‖w‖ < R)
    (hc:c ∈ Ioc (0:ℝ) 1)
    (close:c*d^2 ≤ ‖w-u‖^2)
    (pv:0 < d) (pt:0 < t)
    (fixed:t^2 = slack R u w + d^2/R^2) :
    distance R u w / ‖w-u‖ ≤ t/d/√c:=by
  have r:=(norm_nonneg _).trans_lt hu
  have z:0 < ‖w-u‖^2:=(mul_pos hc.1 (sq_pos_of_pos pv)).trans_le close
  have q:=hc.1
  have f:=slack_pos hu hw
  have m:0 ≤ distance R u w:=norm_nonneg _
  rw [← sq_le_sq₀ (by positivity) (by positivity),div_pow,div_pow,div_pow,Real.sq_sqrt q.le,
    distance_sq r,fixed]
  rw [div_div,div_le_div_iff₀ z (by positivity)]
  have e:=mul_le_mul_of_nonneg_left close f.le
  have p:c*‖w-u‖^2 ≤ ‖w-u‖^2:=mul_le_of_le_one_left z.le hc.2
  have j:=mul_le_mul_of_nonneg_left p (show 0 ≤ d^2/R^2 by positivity)
  simp only [div_eq_mul_inv] at j ⊢
  linarith
lemma opposite {c:ℝ} (hu:‖u‖ < R) (hw:‖w‖ < R) (z:0 < ‖u‖)
    (hc:c ∈ Ioc (0:ℝ) 1) (close:c*(‖u‖+‖w‖)^2 ≤ ‖w+conj u‖^2) :
    ‖1+u*w/(R:ℂ)^2‖ / ‖w+conj u‖ ≤
      (1+‖u‖*‖w‖/R^2)/(‖u‖+‖w‖)/√c:=by
  have r:=z.trans hu
  have b:‖-conj u‖ < R:=by simpa using hu
  have i:w- -conj u = w+conj u:=sub_neg_eq_add _ _
  have h:=compare_distance (t:=1+‖u‖*‖w‖/R^2) b hw hc
    (d:=‖u‖+‖w‖) (by rwa [i]) (by positivity) (by positivity) (by
      rw [slack,norm_neg,RingHomIsometric.norm_map]
      field_simp
      ring)
  rwa [i,distance,map_neg,starRingEnd_self_apply,neg_mul,neg_div,sub_neg_eq_add] at h
lemma direct (hu:‖u‖ < R) (hw:‖w‖ < R) (h:‖u‖ ≠ ‖w‖) :
    distance R u w / ‖w-u‖ ≤ (1-‖u‖*‖w‖/R^2) / |‖w‖-‖u‖|:=by
  have r:=(norm_nonneg _).trans_lt hu
  have c:1*(|‖w‖-‖u‖|)^2 ≤ ‖w-u‖^2:=by
    rw [one_mul]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_norm_sub_norm_le _ _) _
  have p:‖u‖*‖w‖ < R^2:=by
    rw [sq]
    exact (mul_le_mul_of_nonneg_left hw.le (norm_nonneg u)).trans_lt (mul_lt_mul_of_pos_right hu r)
  have e:=compare_distance hu hw (show (1:ℝ) ∈ Ioc (0:ℝ) 1 from ⟨one_pos,le_rfl⟩)
    c (abs_pos.mpr (sub_ne_zero.mpr h.symm))
    (sub_pos.mpr ((div_lt_one (sq_pos_of_pos r)).mpr p)) (by
      rw [sq_abs,slack]; field_simp; ring)
  rwa [Real.sqrt_one,div_one] at e
end DiskPair
end Tang
end
section
namespace Tang
open scoped Classical ComplexConjugate
open Tang.Sector Tang.Residue
namespace DiskPair
variable {m n:ℕ} {a:Fin m → ℂ} {u z w:ℂ} {R:ℝ} {P:ℂ[X]}
variable {x y C B:ℝ} {p:ℂ[X]} {F g:ℂ → ℂ}
noncomputable def live (R:ℝ) (a:Fin m → ℂ) (j:Fin m) :=
  (∏ i,‖a i‖^2) *
    (∏ i,‖1+a i*a j/(R:ℂ)^2‖ / ‖a j+conj (a i)‖) *
    distance R (a j) (a j) *
    ∏ i ∈ Finset.univ.erase j,distance R (a i) (a j) / ‖a j-a i‖
lemma near_weight (R:ℝ) (a:Fin m → ℂ) (j:Fin m) :
    ‖lower R a (a j)‖ = (∏ i,distance R (a i) (a j)) *
      ∏ i,‖1+a i*a j/(R:ℂ)^2‖:=by
  simp only [lower,pairD,norm_prod,norm_mul,Finset.prod_mul_distrib,distance]
lemma erasure (a:Fin m → ℂ) (j:Fin m) :
    ‖line (pole a) (Finset.univ.erase (j,true)) (a j)‖ =
      (∏ i ∈ Finset.univ.erase j,‖a j-a i‖) * ∏ i,‖a j+conj (a i)‖:=by
  rw [line,PairInterp.split,← Finset.mul_prod_erase _
    (fun i => ‖a j+conj (a i)‖) (Finset.mem_univ j)]
  simp only [pole,Bool.not_true,Bool.false_eq_true,ite_false,ite_true,sub_neg_eq_add,
    norm_mul,norm_prod,Finset.prod_mul_distrib]
  ring
lemma live_fee (n:ℕ) (P:ℂ[X]) (R x y:ℝ) (a:Fin m → ℂ) (j:Fin m) :
    ‖fee (pole a) Finset.univ (source n P R a x y) (j,true)‖ =
      ‖discounted n P R (a j)‖ * ‖tilt x y (a j)‖ * live R a j:=by
  rw [fee,Subsingleton.elim (α:=DecidableEq (Fin m × Bool))
    (fun a b => Classical.propDecidable (a=b)) inferInstance,
    show pole a (j,true) = a j from rfl,norm_div,erasure,source,casted,
    norm_mul,norm_mul,norm_mul,near_weight]
  have d:‖divisor a‖ = ∏ i,‖a i‖^2:=by
    rw [divisor,norm_prod]
    simp only [norm_neg,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)]
  rw [d,← Finset.mul_prod_erase _ (fun i => distance R (a i) (a j)) (Finset.mem_univ j),
    live,Finset.prod_div_distrib,Finset.prod_div_distrib]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring
lemma distance_self (h:‖z‖ < R):distance R z z = 1-‖z‖^2/R^2:=by
  have r:=(norm_nonneg _).trans_lt h
  have m:=sq_lt_sq₀ (norm_nonneg z) r.le |>.mpr h
  have c:0 ≤ 1-‖z‖^2/R^2 :=
    (sub_pos.mpr ((div_lt_one (sq_pos_of_pos r)).mpr m)).le
  rw [distance,mul_comm (conj z),Complex.mul_conj,← Complex.sq_norm,← Complex.ofReal_pow,
    ← Complex.ofReal_div,← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,
    Real.norm_eq_abs,abs_of_nonneg c]
end DiskPair
end Tang
end
section
namespace Tang
open scoped Classical ComplexConjugate
open Tang.Sector Tang.Residue
namespace DiskPair
variable {m n:ℕ} {a:Fin m → ℂ} {u z w:ℂ} {R:ℝ} {P:ℂ[X]}
noncomputable def weight (R:ℝ) (r:Fin m → ℝ) (b:Fin m → ℝ) (j:Fin m) :=
  (∏ i,(r i)^2) *
    (∏ i,(1+r i*r j/R^2)/(r i+r j)/√(b i)) *
    (1-(r j)^2/R^2) *
    ∏ i ∈ Finset.univ.erase j,(1-r i*r j/R^2)/|r j-r i|
lemma live_nn (R:ℝ) (a:Fin m → ℂ) (j:Fin m):0 ≤ live R a j:=by
  unfold live distance
  positivity
structure Scope (R:ℝ) (a:Fin m → ℂ) (r D:Fin m → ℝ)
    (b:Fin m → Fin m → ℝ):Prop extends Nodes R a where
  radius:∀ i,‖a i‖ = r i
  diff:Function.Injective r
  shift:∀ i,r i-(a i).re ≤ D i
  tilt:∀ j i,b j i ∈ Ioc (0:ℝ) 1
  loss:∀ j i,2*(√(r i*D j)+√(r j*D i))^2 ≤ (1-b j i)*(r i+r j)^2
variable {r D:Fin m → ℝ} {b:Fin m → Fin m → ℝ}
namespace Scope
variable (S:Scope R a r D b)
include S
lemma positive (j:Fin m):0 < r j :=
  (norm_pos_iff.mpr (S.toNodes.nonzero j)).trans_eq (S.radius j)
lemma lift (j:Fin m):r j < R:=(S.radius j).symm.trans_lt (S.inside j)
lemma cost_bound (j:Fin m):live R a j ≤ weight R r (b j) j:=by
  have first (i:Fin m) :
      ‖1+a i*a j/(R:ℂ)^2‖/‖a j+conj (a i)‖ ≤
        (1+r i*r j/R^2)/(r i+r j)/√(b j i):=by
    simp only [← S.radius]
    have u (k:Fin m):‖a k‖-(a k).re ≤ D k:=by rw [S.radius];exact S.shift k
    refine opposite (S.inside i) (S.inside j) (norm_pos_iff.mpr (S.toNodes.nonzero i))
      (S.tilt j i) (corrected (u i) (u j) ?_)
    simp only [S.radius]
    exact S.loss j i
  have second (i:Fin m) (hi:i ∈ Finset.univ.erase j) :
      distance R (a i) (a j)/‖a j-a i‖ ≤ (1-r i*r j/R^2)/|r j-r i|:=by
    simp only [← S.radius]
    apply direct (S.inside i) (S.inside j)
    simp only [S.radius]
    exact fun e => (Finset.mem_erase.mp hi).1 (S.diff e)
  have f:=Finset.prod_le_prod₀ (s:=Finset.univ)
    (fun i _ => div_nonneg (norm_nonneg _) (norm_nonneg _)) (fun i _ => first i)
  have g:=Finset.prod_le_prod₀ (s:=Finset.univ.erase j)
    (fun i _ => div_nonneg (norm_nonneg _) (norm_nonneg _)) second
  rw [live,weight]
  have k:(∏ i,‖a i‖^2) = ∏ i,r i^2:=by simp only [S.radius]
  rw [k,← S.radius j,← distance_self (S.inside j)]
  conv_rhs => simp only [S.radius]
  have d:0 ≤ distance R (a j) (a j):=norm_nonneg _
  have w:=mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left f (Finset.prod_nonneg (s:=Finset.univ) fun i _ => sq_nonneg (r i))) d
  exact mul_le_mul w g (Finset.prod_nonneg fun _ _ => div_nonneg (norm_nonneg _) (norm_nonneg _))
    (le_trans (by unfold distance;positivity) w)
end Scope
end DiskPair
end Tang
end
section
namespace Tang
open scoped Classical ComplexConjugate
open Tang.Sector Tang.Residue
namespace DiskPair
variable {m n:ℕ} {a:Fin m → ℂ} {u z w:ℂ} {R:ℝ} {P:ℂ[X]}
lemma normalized (h:‖z‖ = R) (p:0 < R):‖z/R‖ = 1:=by
  rw [norm_div,h,Complex.norm_real,Real.norm_eq_abs,abs_of_pos p,div_self p.ne']
lemma walk (h:‖z‖ = 1) (n:ℕ):‖z^n-1‖ ≤ n*‖z-1‖:=by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,show z^n*z-1 = (z^n-1)*z+(z-1) by ring]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,h,Nat.cast_succ]
    linarith
lemma step_sq (h:‖z‖ = 1):‖z-1‖^2 = 2*(1-z.re):=by
  rw [Complex.sq_norm,Complex.normSq_sub,← Complex.sq_norm,← Complex.sq_norm,h,norm_one,
    map_one,mul_one]
  ring
lemma turn (h:‖z‖ = 1) (n:ℕ) :
    1-(z^n).re ≤ (n:ℝ)^2*(1-z.re):=by
  have e:=pow_le_pow_left₀ (norm_nonneg _) (walk h n) 2
  rw [step_sq (by rw [norm_pow,h,one_pow]:‖z^n‖=1),mul_pow,step_sq h] at e
  linarith
lemma turn_shift {r D c:ℝ} (hr:0 < r) (hx:‖z‖ = r) (d:r-z.re ≤ D) (k:ℕ) :
    c-4*max 0 c * D * ((k:ℝ)+1)^2/r ≤ c * ((z/r)^(2*(k+1))).re:=by
  have u:=normalized hx hr
  have a:=turn u (2*(k+1))
  rw [Complex.div_ofReal_re] at a
  push_cast at a
  have l:1-z.re/r ≤ D/r:=by
    field_simp
    linarith
  rcases le_total c 0 with h|h
  · have j:=Complex.re_le_norm ((z/r)^(2*(k+1)))
    rw [norm_pow,u,one_pow] at j
    simp only [max_eq_left h,mul_zero,zero_mul,zero_div,sub_zero]
    nlinarith
  rw [max_eq_right h]
  have e:=mul_le_mul_of_nonneg_left (a.trans
    (mul_le_mul_of_nonneg_left l (sq_nonneg _))) h
  simp only [div_eq_mul_inv] at e ⊢
  linarith
lemma imag_power (z:ℂ) (k:ℕ) :
    |(z^(k+1)).im| ≤ ((k:ℝ)+1) * ‖z‖^k * |z.im|:=by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ z (k+1),Complex.mul_im,Nat.cast_succ]
    have h:=abs_add_le ((z^(k+1)).re*z.im) ((z^(k+1)).im*z.re)
    rw [abs_mul,abs_mul] at h
    refine h.trans ?_
    have t:=Complex.abs_re_le_norm (z^(k+1))
    rw [norm_pow] at t
    have u:=mul_le_mul ih (Complex.abs_re_le_norm z) (abs_nonneg _) (by positivity)
    rw [pow_succ ‖z‖] at t ⊢
    linarith [mul_le_mul_of_nonneg_right t (abs_nonneg z.im)]
end DiskPair
end Tang
end
section
namespace Tang
open scoped Classical ComplexConjugate
open Tang.Sector Tang.Residue
namespace DiskPair
variable {m n:ℕ} {a:Fin m → ℂ} {u z w:ℂ} {R:ℝ} {P:ℂ[X]}
noncomputable def radial (R r D:ℝ) :=
  R * ∑ k ∈ Finset.range 8,(Sector.core k-4*max 0 (Sector.core k)*D*((k:ℝ)+1)^2/r)*(r/R)^(2*(k+1))
noncomputable def slope (R H:ℝ) :=
  ∑ k ∈ Finset.range 8,((k:ℝ)+1)*|Sector.core k| *((H/R)^2)^k
variable {r D H:ℝ}
lemma scale_pow (hr:0 < r) (n:ℕ) (w:ℂ) :
    ((w/R)^n).re = ((w/r)^n).re * (r/R)^n:=by
  have nz:=Complex.ofReal_ne_zero.mpr hr.ne'
  rw [show w/(R:ℂ) = Complex.ofReal (r/R)*(w/r) by
    rw [Complex.ofReal_div]; field_simp]
  rw [mul_pow,← Complex.ofReal_pow,Complex.re_ofReal_mul,mul_comm]
lemma node_harmonic (p:0 < R) (hr:0 < r) (h:‖z‖ = r) (d:r-z.re ≤ D) :
    radial R r D ≤ (Sector.harmonic R z).re:=by
  rw [radial,Sector.harmonic,series,Complex.re_ofReal_mul,Complex.re_sum]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => ?_) p.le
  rw [Complex.re_ofReal_mul,← pow_mul,scale_pow hr,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (turn_shift hr h d k) (by positivity)
lemma slope_pos (R H:ℝ):0 ≤ slope R H:=by unfold slope; positivity
end DiskPair
end Tang
end
section
namespace Tang
open scoped Classical ComplexConjugate
open Tang.Sector Tang.Residue
namespace DiskPair
variable {m n:ℕ} {a:Fin m → ℂ} {u z w:ℂ} {R:ℝ} {P:ℂ[X]}
variable {H:ℝ}
lemma series_bound (h:‖z‖ ≤ (H/R)^2) :
    ‖series z‖ ≤ slope R H*(H/R)^2 ∧ |(series z).im| ≤ slope R H* |z.im|:=by
  have t (k:ℕ):=pow_le_pow_left₀ (norm_nonneg z) h k
  rw [series,slope,Finset.sum_mul,Finset.sum_mul,Complex.im_sum]
  constructor
  · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,norm_pow]
    refine (mul_le_mul_of_nonneg_left (t (k+1)) (abs_nonneg _)).trans ?_
    rw [pow_succ]
    linarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) k)
      (show 0 ≤ |Sector.core k| * ((H/R)^2)^k*(H/R)^2 by positivity)]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [Complex.im_ofReal_mul,abs_mul]
  refine (mul_le_mul_of_nonneg_left (imag_power z k) (abs_nonneg _)).trans ?_
  have p:=mul_le_mul_of_nonneg_left (t k)
    (show 0 ≤ |Sector.core k| * ((k:ℝ)+1)* |z.im| by positivity)
  linarith
lemma harmonic_pair (p:0 < R) (h:‖z‖ ≤ H) :
    ‖Sector.harmonic R z‖ ≤ slope R H * H^2/R ∧
      |(Sector.harmonic R z).im| ≤ 2*slope R H* |z.re| * |z.im|/R:=by
  have e:‖(z/R)^2‖ ≤ (H/R)^2:=by
    rw [norm_pow,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos p]
    gcongr
  obtain ⟨w,k⟩:=series_bound e
  rw [Sector.harmonic,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos p,
    Complex.im_ofReal_mul,abs_mul,abs_of_pos p]
  constructor
  · refine (mul_le_mul_of_nonneg_left w p.le).trans_eq ?_
    field_simp
  refine (mul_le_mul_of_nonneg_left k p.le).trans_eq ?_
  rw [sq,Complex.mul_im,Complex.div_ofReal_im,Complex.div_ofReal_re,
    mul_comm (z.im/R),← two_mul,abs_mul,abs_mul,abs_div,abs_div,
    abs_of_pos p,abs_of_pos (by norm_num:(0:ℝ)<2)]
  field_simp
lemma harmonic_pay (p:0 < R) (h:‖z‖ ≤ H) :
    ‖Complex.exp (Sector.harmonic R z)‖ ≤ Real.exp (slope R H * H^2/R):=by
  rw [Complex.norm_exp]
  exact Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans (harmonic_pair p h).1)
end DiskPair
end Tang
end
section
namespace Tang
open scoped Classical ComplexConjugate
open Tang.Sector Tang.Residue
namespace DiskPair
variable {m n:ℕ} {a:Fin m → ℂ} {u z w:ℂ} {R:ℝ} {P:ℂ[X]}
lemma atan_diff (x y:ℝ):|Real.arctan x - Real.arctan y| ≤ |x-y|:=by
  have t:=fun z:ℝ => (Real.hasDerivAt_arctan z).sub (hasDerivAt_id' z)
  have h:Antitone (fun z => Real.arctan z-z) :=
    antitone_of_deriv_nonpos (fun z => (t z).differentiableAt) fun z => by
      change deriv (Real.arctan - (fun q:ℝ => q)) z ≤ 0
      rw [(t z).deriv,sub_nonpos]
      exact (div_le_one (by positivity)).mpr (by linarith [sq_nonneg z])
  rcases le_total x y with e|e
  · rw [abs_of_nonpos (sub_nonpos.mpr (Real.arctan_strictMono.monotone e)),
      abs_of_nonpos (sub_nonpos.mpr e)]
    linarith [show Real.arctan y-y ≤ Real.arctan x-x from h e]
  rw [abs_of_nonneg (sub_nonneg.mpr (Real.arctan_strictMono.monotone e)),
    abs_of_nonneg (sub_nonneg.mpr e)]
  linarith [show Real.arctan x-x ≤ Real.arctan y-y from h e]
lemma arg_diff (p:0 < z.re) (q:0 < w.re) :
    |z.arg-w.arg| ≤ |z.im/z.re-w.im/w.re|:=by
  have e (u:ℂ) (t:0 < u.re):u.arg = Real.arctan (u.im/u.re):=by
    have h:=abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl t))
    rw [← Complex.tan_arg,Real.arctan_tan h.1 h.2]
  rw [e z p,e w q]
  exact atan_diff _ _
lemma pairN_eq (hu:u ≠ 0) (w:ℂ) :
    pairN u w = 1+(2*Complex.I*u.im*w-w^2)/(‖u‖:ℂ)^2:=by
  have p:(‖u‖:ℂ) ≠ 0:=Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hu)
  have e:(‖u‖:ℂ)^2 = u*conj u:=by
    rw [Complex.mul_conj,← Complex.sq_norm,Complex.ofReal_pow]
  rw [pairN]
  field_simp
  rw [e]
  have t:u-conj u = 2*Complex.I*(u.im:ℂ):=by
    apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im]
    ring
  linear_combination w*t
lemma pairD_eq (R:ℝ) (u w:ℂ) :
    pairD R u w = 1+(2*Complex.I*u.im*w-((‖u‖/R:ℝ):ℂ)^2*w^2)/(R:ℂ)^2:=by
  have e:(‖u‖:ℂ)^2 = u*conj u:=by
    rw [Complex.mul_conj,← Complex.sq_norm,Complex.ofReal_pow]
  have t:u-conj u = 2*Complex.I*(u.im:ℂ):=by
    apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im]
    ring
  rw [pairD,Complex.ofReal_div,div_pow,e,← t]
  ring
end DiskPair
end Tang
end
section
namespace Tang
open scoped Classical ComplexConjugate
open Tang.Sector Tang.Residue
namespace DiskPair
variable {m n:ℕ} {a:Fin m → ℂ} {u z w:ℂ} {R:ℝ} {P:ℂ[X]}
noncomputable def numer (u w:ℂ) :=
  ‖u‖^2 + w.im^2 - w.re^2 - 2*u.im*w.im
noncomputable def denom (R:ℝ) (u w:ℂ) :=
  R^2 + (‖u‖/R)^2*(w.im^2-w.re^2) - 2*u.im*w.im
lemma realN (hu:u ≠ 0) (w:ℂ) :
    (pairN u w).re = numer u w / ‖u‖^2:=by
  have p:=norm_pos_iff.mpr hu
  rw [pairN_eq hu,← Complex.ofReal_pow,Complex.add_re,Complex.one_re,Complex.div_ofReal_re]
  simp only [Complex.mul_re,Complex.mul_im,Complex.re_ofNat,Complex.im_ofNat,Complex.ofReal_im,
    Complex.ofReal_re,Complex.I_im,Complex.I_re,Complex.sub_re,sq,numer]
  field_simp
  ring
lemma imagN (hu:u ≠ 0) (w:ℂ) :
    (pairN u w).im = 2*w.re*(u.im-w.im)/‖u‖^2:=by
  rw [pairN_eq hu,← Complex.ofReal_pow,Complex.add_im,Complex.one_im,Complex.div_ofReal_im]
  simp only [Complex.mul_re,Complex.mul_im,Complex.re_ofNat,Complex.im_ofNat,Complex.ofReal_im,
    Complex.ofReal_re,Complex.I_im,Complex.I_re,Complex.sub_im,sq]
  ring
lemma realD (p:0 < R) (u w:ℂ) :
    (pairD R u w).re = denom R u w/R^2:=by
  rw [pairD_eq,← Complex.ofReal_pow (‖u‖/R),← Complex.ofReal_pow R,
    Complex.add_re,Complex.one_re,Complex.div_ofReal_re,Complex.sub_re,
    Complex.re_ofReal_mul]
  simp only [Complex.mul_re,Complex.mul_im,Complex.re_ofNat,Complex.im_ofNat,Complex.ofReal_im,
    Complex.ofReal_re,Complex.I_im,Complex.I_re,sq,denom]
  field_simp
  ring
lemma imagD (R:ℝ) (u w:ℂ) :
    (pairD R u w).im = 2*w.re*(u.im-(‖u‖/R)^2*w.im)/R^2:=by
  rw [pairD_eq,← Complex.ofReal_pow (‖u‖/R),← Complex.ofReal_pow R,
    Complex.add_im,Complex.one_im,Complex.div_ofReal_im,Complex.sub_im,
    Complex.im_ofReal_mul]
  simp only [Complex.mul_re,Complex.mul_im,Complex.re_ofNat,Complex.im_ofNat,Complex.ofReal_im,
    Complex.ofReal_re,Complex.I_im,Complex.I_re,sq]
  ring
lemma gapND (p:0 < R) (u w:ℂ) :
    denom R u w - numer u w =
      (1-(‖u‖/R)^2)*(R^2+w.re^2-w.im^2):=by
  unfold denom numer
  field_simp
  ring
lemma tiltND (hu:u ≠ 0) (p:0 < R) (w:ℂ) :
    (pairN u w).im/(pairN u w).re-(pairD R u w).im/(pairD R u w).re =
      2*w.re*((u.im-w.im)*(1/numer u w-1/denom R u w)-
        (1-(‖u‖/R)^2)*w.im/denom R u w):=by
  rw [realN hu,realD p,imagN hu,imagD,
    div_div_div_cancel_right₀ (pow_ne_zero _ (norm_ne_zero_iff.mpr hu)),
    div_div_div_cancel_right₀ (pow_ne_zero _ p.ne')]
  ring
end DiskPair
end Tang
end
section
namespace Tang
open scoped Classical ComplexConjugate
open Tang.Sector Tang.Residue
namespace DiskPair
variable {m n:ℕ} {a:Fin m → ℂ} {u z w:ℂ} {R:ℝ} {P:ℂ[X]}
noncomputable def gapN (r h Y y:ℝ):=r^2-h^2-2*Y*y
noncomputable def gapD (R r h Y y:ℝ):=R^2-(r/R)^2*h^2-2*Y*y
noncomputable def capN (r l h Y y E:ℝ) :=
  √((r^2+y^2+2*y*Y-l^2)^2+(2*h*E)^2)/r^2
noncomputable def angleCap (R r h Y y E:ℝ) :=
  2*(1-(r/R)^2)/gapD R r h Y y * (y+(R^2+h^2)*E/gapN r h Y y)
structure Box (R:ℝ) (u w:ℂ) (r l h Y y E:ℝ):Prop where
  left:0 ≤ l
  real:w.re ∈ Icc l h
  imag:|w.im| ≤ y
  rad:‖u‖ = r
  above:|u.im| ≤ Y
  delta:|u.im-w.im| ≤ E
  far:r < R
  gap:0 < gapN r h Y y
namespace Box
variable {r l h Y y E:ℝ} (B:Box R u w r l h Y y E)
include B
lemma px:0 ≤ w.re:=B.left.trans B.real.1
lemma ph:0 ≤ h:=B.px.trans B.real.2
lemma py:0 ≤ y:=(abs_nonneg _).trans B.imag
lemma pY:0 ≤ Y:=(abs_nonneg _).trans B.above
lemma pE:0 ≤ E:=(abs_nonneg _).trans B.delta
lemma pr:0 < r:=by
  have b:=B.gap
  unfold gapN at b
  have t:=(norm_nonneg _).trans_eq B.rad
  nlinarith [sq_nonneg h,mul_nonneg B.pY B.py]
lemma nz:u ≠ 0:=norm_pos_iff.mp (B.pr.trans_eq B.rad.symm)
lemma pR:0 < R:=B.pr.trans B.far
lemma below:h < r:=by
  have k:=B.gap
  unfold gapN at k
  exact (sq_lt_sq₀ B.ph B.pr.le).mp (by linarith [mul_nonneg B.pY B.py])
lemma inside:0 ≤ 1-(r/R)^2:=by
  have t:=div_pos B.pr B.pR
  have s:=(div_lt_one B.pR).mpr B.far
  nlinarith
lemma cross:|u.im*w.im| ≤ Y*y:=by
  rw [abs_mul]
  exact mul_le_mul B.above B.imag (abs_nonneg _) B.pY
lemma nlow:gapN r h Y y ≤ numer u w:=by
  rw [numer,B.rad,gapN]
  linarith [pow_le_pow_left₀ B.px B.real.2 2,sq_nonneg w.im,
    (le_abs_self _).trans B.cross]
lemma dlow:gapD R r h Y y ≤ denom R u w:=by
  rw [denom,B.rad,gapD]
  have t:-h^2 ≤ w.im^2-w.re^2:=by linarith [pow_le_pow_left₀ B.px B.real.2 2,sq_nonneg w.im]
  linarith [mul_le_mul_of_nonneg_left t (sq_nonneg (r/R)),(le_abs_self _).trans B.cross]
lemma dpos:0 < gapD R r h Y y:=by
  apply lt_of_lt_of_le B.gap
  rw [gapD,gapN]
  linarith [pow_le_pow_left₀ B.pr.le B.far.le 2,mul_nonneg B.inside (sq_nonneg h)]
lemma rn:0 < (pairN u w).re:=by
  rw [realN B.nz,B.rad]
  exact div_pos (B.gap.trans_le B.nlow) (sq_pos_of_pos B.pr)
lemma rd:0 < (pairD R u w).re:=by
  rw [realD B.pR]
  exact div_pos (B.dpos.trans_le B.dlow) (sq_pos_of_pos B.pR)
lemma nf:‖pairN u w‖ ≤ capN r l h Y y E:=by
  have t:numer u w ≤ r^2+y^2+2*y*Y-l^2:=by
    rw [numer,B.rad]
    have z:=pow_le_pow_left₀ (abs_nonneg _) B.imag 2
    rw [sq_abs] at z
    linarith [pow_le_pow_left₀ B.left B.real.1 2,(neg_le_abs _).trans B.cross]
  have m:=pow_le_pow_left₀ (B.gap.trans_le B.nlow).le t 2
  have j:|2*w.re*(u.im-w.im)| ≤ 2*h*E:=by
    rw [abs_mul,abs_of_nonneg (by linarith [B.px]:0 ≤ 2*w.re)]
    exact mul_le_mul (by linarith [B.real.2]) B.delta (abs_nonneg _) (by linarith [B.ph])
  have k:=pow_le_pow_left₀ (abs_nonneg _) j 2
  rw [sq_abs] at k
  have p:=B.pr
  rw [capN,le_div_iff₀ (sq_pos_of_pos p)]
  apply Real.le_sqrt_of_sq_le
  rw [mul_pow,Complex.sq_norm,Complex.normSq_apply,realN B.nz,imagN B.nz,B.rad,← sq,← sq,
    div_pow,div_pow,← add_div,div_mul_cancel₀ _ (by positivity)]
  exact add_le_add m k
end Box
end DiskPair
end Tang
end
section
namespace Tang
open scoped Classical ComplexConjugate
open Tang.Sector Tang.Residue
namespace DiskPair
variable {m n:ℕ} {a:Fin m → ℂ} {u z w:ℂ} {R:ℝ} {P:ℂ[X]}
namespace Box
variable {r l h Y y E:ℝ} (B:Box R u w r l h Y y E)
include B
lemma diff_bound (hw:‖w‖ ≤ R) :
    |1/numer u w - 1/denom R u w| ≤
      (1-(r/R)^2)*(R^2+h^2)/(gapN r h Y y * gapD R r h Y y):=by
  have a:=B.gap.trans_le B.nlow
  have b:=B.dpos.trans_le B.dlow
  have t:0 ≤ R^2+w.re^2-w.im^2:=by
    have e:=pow_le_pow_left₀ (abs_nonneg _) ((Complex.abs_im_le_norm w).trans hw) 2
    rw [sq_abs] at e
    linarith [sq_nonneg w.re]
  rw [div_sub_div _ _ a.ne' b.ne',one_mul,mul_one,gapND B.pR,B.rad,abs_div,
    abs_of_pos (mul_pos a b),abs_of_nonneg (mul_nonneg B.inside t)]
  apply div_le_div₀ (mul_nonneg B.inside (add_nonneg (sq_nonneg _) (sq_nonneg _))) _
    (mul_pos B.gap B.dpos) (mul_le_mul B.nlow B.dlow B.dpos.le a.le)
  exact mul_le_mul_of_nonneg_left
    (by linarith [sq_nonneg w.im,pow_le_pow_left₀ B.px B.real.2 2]) B.inside
lemma angle (hw:‖w‖ ≤ R) :
    |(pairN u w).arg - (pairD R u w).arg| ≤ w.re*angleCap R r h Y y E:=by
  apply (arg_diff B.rn B.rd).trans
  rw [tiltND B.nz B.pR,B.rad,abs_mul,abs_of_nonneg
    (by linarith [B.px]:0 ≤ 2*w.re)]
  have d:=B.dpos.trans_le B.dlow
  have w1:|(u.im-w.im)*(1/numer u w-1/denom R u w)| ≤
      E*((1-(r/R)^2)*(R^2+h^2)/(gapN r h Y y*gapD R r h Y y)):=by
    rw [abs_mul]
    exact mul_le_mul B.delta (B.diff_bound hw) (abs_nonneg _) B.pE
  have w2:|(1-(r/R)^2)*w.im/denom R u w| ≤ (1-(r/R)^2)*y/gapD R r h Y y:=by
    rw [abs_div,abs_mul,abs_of_pos d,abs_of_nonneg B.inside]
    exact div_le_div₀ (mul_nonneg B.inside B.py)
      (mul_le_mul_of_nonneg_left B.imag B.inside) B.dpos B.dlow
  refine (mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add w1 w2))
    (by linarith [B.px]:0 ≤ 2*w.re)).trans_eq ?_
  unfold angleCap
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring
end Box
end DiskPair
end Tang
end
section
namespace Tang
open scoped Classical ComplexConjugate
open Tang.Sector Tang.Residue
namespace DiskPair
variable {m n:ℕ} {a:Fin m → ℂ} {u z w:ℂ} {R:ℝ} {P:ℂ[X]}
open Tang.PairInterp
structure Range (m:ℕ) where
  l:ℝ
  h:ℝ
  H:ℝ
  y:ℝ
  E:Fin m → ℝ
structure Focus (R:ℝ) (a:Fin m → ℂ) (r Y:Fin m → ℝ)
    (s:Finset (Fin m)) (z:ℂ) (w:Range m):Prop where
  positive:0 < R
  real:0 ≤ z.re
  inside:‖z‖ < R
  total:‖z‖ ≤ w.H
  imag:|z.im| ≤ w.y
  control:∀ i ∈ s,Box R (a i) z (r i) w.l w.h (Y i) w.y (w.E i)
noncomputable def action (R:ℝ) (a:Fin m → ℂ) (s:Finset (Fin m)) (w:ℂ) :=
  Complex.exp (Sector.harmonic R w) * (∏ i ∈ s,pairN (a i) w)/(∏ i ∈ s,pairD R (a i) w)
noncomputable def argList (R:ℝ) (a:Fin m → ℂ) (s:Finset (Fin m)) (w:ℂ) :=
  (Sector.harmonic R w).im + ∑ i ∈ s,((pairN (a i) w).arg-(pairD R (a i) w).arg)
lemma polar_action (R:ℝ) (a:Fin m → ℂ) (s:Finset (Fin m)) (w:ℂ) :
    Polar (action R a s w) (argList R a s w):=by
  rw [argList,Finset.sum_sub_distrib,← add_sub_assoc]
  exact ((Tang.Mirror.polar_exp _).mul (prod_polar (fun i => pairN (a i) w) s)).div
    (prod_polar (fun i => pairD R (a i) w) s)
noncomputable def tariff (R:ℝ) (r Y:Fin m → ℝ) (s:Finset (Fin m)) (w:Range m) :=
  2*slope R w.H*w.y/R + ∑ i ∈ s,angleCap R (r i) w.h (Y i) w.y (w.E i)
noncomputable def heightCost (R:ℝ) (r Y:Fin m → ℝ) (s:Finset (Fin m)) (w:Range m) :=
  Real.exp (slope R w.H*w.H^2/R) * ∏ i ∈ s,
    capN (r i) w.l w.h (Y i) w.y (w.E i) * (R^2/gapD R (r i) w.h (Y i) w.y)
namespace Focus
variable {r Y:Fin m → ℝ} {s:Finset (Fin m)} {W:Range m}
  (F:Focus R a r Y s z W)
include F
lemma turn:|argList R a s z| ≤ z.re*tariff R r Y s W:=by
  rw [argList,tariff,mul_add,Finset.mul_sum]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · refine (harmonic_pair F.positive F.total).2.trans ?_
    rw [abs_of_nonneg F.real,← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ F.positive.le
    linarith [mul_le_mul_of_nonneg_left F.imag
      (mul_nonneg (mul_nonneg (by norm_num:(0:ℝ) ≤ 2) (slope_pos R W.H)) F.real)]
  exact (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun i hi => (F.control i hi).angle F.inside.le)
lemma rate_nn:0 ≤ tariff R r Y s W:=by
  have t:=F.positive
  have y:=(abs_nonneg _).trans F.imag
  have b:=slope_pos R W.H
  refine add_nonneg (by positivity) (Finset.sum_nonneg ?_)
  intro i hi
  have k:=F.control i hi
  have c:=k.inside
  have d:=k.dpos
  have e:=k.gap
  have l:=k.pE
  unfold angleCap
  exact mul_nonneg (div_nonneg (mul_nonneg zero_le_two c) d.le)
    (add_nonneg y (div_nonneg (mul_nonneg (by positivity) l) e.le))
lemma pay:‖action R a s z‖ ≤ heightCost R r Y s W:=by
  rw [action,heightCost,norm_div,norm_mul,norm_prod,norm_prod,mul_div_assoc,
    ← Finset.prod_div_distrib]
  refine mul_le_mul (harmonic_pay F.positive F.total)
    (Finset.prod_le_prod₀ (fun i _ => div_nonneg (norm_nonneg _) (norm_nonneg _)) ?_)
    (by positivity) (by positivity)
  intro i hi
  have k:=F.control i hi
  have p:=F.positive
  have d:=k.dpos
  have b:gapD R (r i) W.h (Y i) W.y/R^2 ≤ ‖pairD R (a i) z‖:=by
    apply le_trans _ (Complex.re_le_norm _)
    rw [realD p]
    exact div_le_div_of_nonneg_right k.dlow (sq_nonneg _)
  have e:=div_le_div₀ ((norm_nonneg _).trans k.nf) k.nf (by positivity) b
  exact e.trans_eq (by rw [div_div_eq_mul_div,← mul_div_assoc])
end Focus
end DiskPair
end Tang
end
section
namespace Tang
open scoped Classical ComplexConjugate
open Tang.Sector Tang.Residue
namespace DiskPair
variable {m n:ℕ} {a:Fin m → ℂ} {u z w:ℂ} {R:ℝ} {P:ℂ[X]}
lemma pairN_D (h:u ≠ 0) :
    HasDerivAt (pairN u) (2*Complex.I*u.im/(‖u‖:ℂ)^2) 0:=by
  rw [funext (pairN_eq h)]
  have d:=hasDerivAt_id' (0:ℂ)
  convert ((((d.const_mul (2*Complex.I*u.im)).sub (d.pow 2)).div_const
    ((‖u‖:ℂ)^2)).const_add 1) using 1
  norm_num
lemma pairD_D (R:ℝ) (u:ℂ) :
    HasDerivAt (pairD R u) (2*Complex.I*u.im/(R:ℂ)^2) 0:=by
  rw [funext (pairD_eq R u)]
  have d:=hasDerivAt_id' (0:ℂ)
  convert ((((d.const_mul (2*Complex.I*u.im)).sub ((d.pow 2).const_mul
    (((‖u‖/R:ℝ):ℂ)^2))).div_const ((R:ℂ)^2)).const_add 1) using 1
  norm_num
lemma exponential_D (R:ℝ) :
    HasDerivAt (fun w => Complex.exp (Sector.harmonic R w)) 0 0:=by
  have d:Differentiable ℂ series:=by unfold series;fun_prop
  have y:=(d.differentiableAt (x:=((0:ℂ)/R)^2)).hasDerivAt.comp (0:ℂ)
    (((hasDerivAt_id' (0:ℂ)).div_const (R:ℂ)).pow 2)
  have q:HasDerivAt (Sector.harmonic R) 0 0 :=
    (y.const_mul (R:ℂ)).congr_deriv (by simp)
  simpa using! q.cexp
noncomputable def link (R:ℝ) (u:ℂ):=2*u.im*(1/‖u‖^2-1/R^2)
noncomputable def centerValue (R:ℝ) (a:Fin m → ℂ):=∑ i,link R (a i)
lemma chainD {m:ℕ} {u:Fin m → ℂ → ℂ} {d:Fin m → ℂ}
    (hz:∀ i,u i 0 = 1) (hh:∀ i,HasDerivAt (u i) (d i) 0) :
    HasDerivAt (fun w => ∏ i,u i w) (∑ i,d i) 0:=by
  have h:=logDeriv_prod (s:=Finset.univ) (x:=(0:ℂ)) (f:=u)
    (fun i _ => (hz i).trans_ne one_ne_zero) (fun i _ => (hh i).differentiableAt)
  rw [show (∏ i, u i) = (fun w => ∏ i, u i w) by funext w; rw [Finset.prod_apply]] at h
  simp only [logDeriv_apply,hz,Finset.prod_const_one,div_one,fun i => (hh i).deriv] at h
  exact (DifferentiableAt.fun_finsetProd (f:=u)
    (fun i _ => (hh i).differentiableAt)).hasDerivAt.congr_deriv h
namespace Nodes
variable (D:Nodes R a)
include D
lemma center:Complex.I * (centerValue R a:ℂ) = deriv (transfer R a) 0:=by
  have h:=chainD (fun i => pairN_zero (D.nonzero i)) (fun i => pairN_D (D.nonzero i))
  have j:=chainD (fun i => pairD_zero R (a i)) (fun i => pairD_D R (a i))
  have z:=((exponential_D R).mul h).div j (D.lower_ne
    (show ‖(0:ℂ)‖ ≤ R by rw [norm_zero];exact D.rad.le))
  rw [show deriv (transfer R a) 0 = _ from z.deriv]
  simp only [Sector.harmonic_zero,Complex.exp_zero,one_mul,zero_add,pairD_zero,
    Finset.prod_const_one,mul_one,one_pow,div_one,Pi.mul_apply,pairN_zero (D.nonzero _)]
  rw [centerValue,Complex.ofReal_sum,Finset.mul_sum,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  unfold link
  push_cast
  ring
end Nodes
end DiskPair
end Tang
end
section
namespace Tang
open scoped Classical ComplexConjugate
open Tang.Sector Tang.Residue
namespace DiskPair
variable {m n:ℕ} {a:Fin m → ℂ} {u z w:ℂ} {R:ℝ} {P:ℂ[X]}
variable {r Y:Fin m → ℝ} {W:Range m} {C x y:ℝ}
lemma link_bound {r l h Y y E:ℝ} (B:Box R u 0 r l h Y y E) :
    |link R u| ≤ angleCap R r h Y y E:=by
  have a:=B.inside
  have b:=B.gap
  have c:=B.dpos
  have f:=B.pr
  have g:=B.pR
  have m:gapN r h Y y ≤ r^2:=by unfold gapN;linarith [sq_nonneg h,mul_nonneg B.pY B.py]
  have d:gapD R r h Y y ≤ R^2:=by
    unfold gapD;linarith [mul_nonneg (sq_nonneg (r/R)) (sq_nonneg h),mul_nonneg B.pY B.py]
  have h0:|u.im| ≤ E:=by simpa using B.delta
  rw [link,B.rad,show 1/r^2-1/R^2 = (1-(r/R)^2)/r^2 by field_simp,
    abs_mul,abs_mul,abs_of_pos (by norm_num:(0:ℝ)<2),abs_of_nonneg (div_nonneg a (sq_nonneg _)),
    angleCap]
  have j:|u.im| / r^2 ≤ E / gapN r h Y y:=div_le_div₀ B.pE h0 b m
  have t:|u.im| / r^2 ≤ (y + (R^2+h^2)*E/gapN r h Y y)/gapD R r h Y y:=by
    rw [le_div_iff₀ c]
    refine (mul_le_mul_of_nonneg_left d (div_nonneg (abs_nonneg _) (sq_nonneg _))).trans ?_
    rw [mul_div_assoc]
    linarith [mul_le_mul_of_nonneg_right j (sq_nonneg R),B.py,
      mul_nonneg (sq_nonneg h) (div_nonneg B.pE b.le)]
  have u:=mul_le_mul_of_nonneg_left t (mul_nonneg zero_le_two a)
  simp only [div_eq_mul_inv] at u ⊢
  linarith
lemma transfer_parts (R:ℝ) (a:Fin m → ℂ) (z:ℂ) :
    (transfer R a z).im = ‖transfer R a z‖*Real.sin (argList R a Finset.univ z) ∧
    (transfer R a z).re = ‖transfer R a z‖*Real.cos (argList R a Finset.univ z):=by
  have h:(‖transfer R a z‖:ℂ)*Complex.exp ((argList R a Finset.univ z:ℝ)*Complex.I)
      = transfer R a z:=polar_action _ _ _ _
  constructor
  · simpa only [Complex.im_ofReal_mul,Complex.exp_ofReal_mul_I_im] using (congrArg Complex.im h).symm
  simpa only [Complex.re_ofReal_mul,Complex.exp_ofReal_mul_I_re] using (congrArg Complex.re h).symm
structure Scaled (R:ℝ) (a:Fin m → ℂ) (z:ℂ) (C x y:ℝ):Prop
    extends Match R a z x y where
  price:|y| ≤ ‖transfer R a z‖ * C
namespace Focus
variable (F:Focus R a r Y Finset.univ z W)
include F
lemma bounded_imag (B:tariff R r Y Finset.univ W ≤ C) :
    |(transfer R a z).im| ≤ ‖transfer R a z‖ * (z.re*C):=by
  rw [(transfer_parts R a z).1,abs_mul,abs_of_nonneg (norm_nonneg _)]
  exact mul_le_mul_of_nonneg_left
    (Real.abs_sin_le_abs.trans (F.turn.trans
      (mul_le_mul_of_nonneg_left B F.real))) (norm_nonneg _)
lemma bounded_real (B:tariff R r Y Finset.univ W ≤ C) :
    ‖transfer R a z‖*(1-(z.re*C)^2/2) ≤ (transfer R a z).re:=by
  rw [(transfer_parts R a z).2]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  have t:=pow_le_pow_left₀ (abs_nonneg _)
    (F.turn.trans (mul_le_mul_of_nonneg_left B F.real)) 2
  rw [sq_abs] at t
  linarith [Real.one_sub_sq_div_two_le_cos (x:=argList R a Finset.univ z)]
lemma choose_match (D:Nodes R a) (small:∀ i,‖z‖ < ‖a i‖)
    (right:z = 0 ∨ 0 < z.re) (B:tariff R r Y Finset.univ W ≤ C) :
    ∃ x y,Scaled R a z C x y:=by
  rcases right with e|p
  · subst z
    refine ⟨1,centerValue R a,⟨⟨F.inside,small,Or.inl rfl,?_,fun _ => D.center⟩,?_⟩⟩
    · rw [D.transfer_zero];simp [tilt]
    rw [D.transfer_zero,norm_one,one_mul,centerValue]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (le_trans ?_ B)
    unfold tariff
    have v:=F.positive
    have w:=(abs_nonneg _).trans F.imag
    have q:=slope_pos R W.H
    exact (Finset.sum_le_sum (fun i hi => link_bound (F.control i hi))).trans
      (le_add_of_nonneg_left (by positivity))
  let y:=(transfer R a z).im/z.re
  have h:y*z.re = (transfer R a z).im:=div_mul_cancel₀ _ p.ne'
  refine ⟨(transfer R a z).re+y*z.im,y,⟨⟨F.inside,small,Or.inr p,?_,?_⟩,?_⟩⟩
  · apply Complex.ext <;> simp [tilt,Complex.mul_re,Complex.mul_im,h]
  · intro e;rw [e,Complex.zero_re] at p;exact (lt_irrefl _ p).elim
  rw [show y=(transfer R a z).im/z.re from rfl,abs_div,abs_of_pos p,div_le_iff₀ p]
  linarith [F.bounded_imag B]
end Focus
end DiskPair
end Tang
end
section
namespace Tang
open scoped Classical ComplexConjugate
open Tang.Sector Tang.Residue
namespace DiskPair
variable {m n:ℕ} {a:Fin m → ℂ} {u z w:ℂ} {R:ℝ} {P:ℂ[X]}
variable {x y C B:ℝ} {p:ℂ[X]} {F g:ℂ → ℂ}
noncomputable def mark (C X Y:ℝ) :=
  √((1+C*Y)^2 + (C*X)^2)
lemma mark_nonneg (C X Y:ℝ):0 ≤ mark C X Y:=Real.sqrt_nonneg _
lemma mark_pos {X Y:ℝ} (c:0 ≤ C) (h:0 ≤ Y):0 < mark C X Y:=by
  unfold mark
  positivity
lemma mark_bound {D X Y:ℝ} (h:|x| ≤ D*(1+C*Y)) (k:|y| ≤ D*C*X) :
    x^2+y^2 ≤ (D*mark C X Y)^2:=by
  have a:=pow_le_pow_left₀ (abs_nonneg _) h 2
  have b:=pow_le_pow_left₀ (abs_nonneg _) k 2
  rw [sq_abs] at a b
  rw [mark,mul_pow,Real.sq_sqrt (by positivity)]
  linarith
namespace Scaled
variable (S:Scaled R a z C x y)
include S
lemma real_match:x-y*z.im = (transfer R a z).re:=by
  have t:=congrArg Complex.re S.exact
  simpa [tilt,Complex.mul_re,Complex.mul_im,sub_eq_add_neg] using t
lemma re_upper {t:ℝ}:|x-y*t| ≤ ‖transfer R a z‖*(1+C* |t-z.im|):=by
  rw [show x-y*t = (x-y*z.im)-y*(t-z.im) by ring,S.real_match]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul]
  have b:=mul_le_mul_of_nonneg_right S.price (abs_nonneg (t-z.im))
  linarith [Complex.abs_re_le_norm (transfer R a z)]
lemma contour_mark {Y:ℝ} (c:0 ≤ C) (h:|z.im| ≤ Y) (u:0 < R) :
    x^2+(y*R)^2 ≤ (‖transfer R a z‖*mark C R Y)^2:=by
  refine mark_bound ?_ ?_
  · have e:=S.re_upper (t:=0)
    rw [mul_zero,sub_zero,zero_sub,abs_neg] at e
    exact e.trans (by gcongr)
  rw [abs_mul,abs_of_pos u]
  exact mul_le_mul_of_nonneg_right S.price u.le
lemma node_mark {t E:ℝ} (c:0 ≤ C) (h:|u.im-z.im| ≤ E) (hw:‖u‖ = t) :
    ‖tilt x y u‖ ≤ ‖transfer R a z‖*mark C t E:=by
  have p:0 ≤ ‖transfer R a z‖*mark C t E:=mul_nonneg (norm_nonneg _) (mark_nonneg _ _ _)
  rw [← sq_le_sq₀ (norm_nonneg _) p,tilt_sq]
  apply mark_bound
  · exact S.re_upper.trans (by gcongr)
  rw [abs_mul]
  exact mul_le_mul S.price ((Complex.abs_re_le_norm u).trans_eq hw) (abs_nonneg _)
    (mul_nonneg (norm_nonneg _) c)
end Scaled
end DiskPair
end Tang
end
section
namespace Tang
open scoped Classical ComplexConjugate
open Tang.Sector Tang.Residue
namespace DiskPair
variable {m n:ℕ} {a:Fin m → ℂ} {u z w:ℂ} {R:ℝ} {P:ℂ[X]}
variable {x y C:ℝ} {r Y D:Fin m → ℝ} {b:Fin m → Fin m → ℝ}
    {W:Range m}
noncomputable def erasedCost (R:ℝ) (r Y:Fin m → ℝ) (W:Range m) (j:Fin m) :=
  heightCost R r Y (Finset.univ.erase j) W*(R^2/gapD R (r j) W.h (Y j) W.y)
lemma factor_action (R:ℝ) (a:Fin m → ℂ) (z:ℂ) (j:Fin m) :
    transfer R a z =
      action R a (Finset.univ.erase j) z * (pairN (a j) z / pairD R (a j) z):=by
  rw [transfer,action,upper,lower,← Finset.mul_prod_erase _ (fun i => pairN (a i) z)
    (Finset.mem_univ j),← Finset.mul_prod_erase _ (fun i => pairD R (a i) z)
    (Finset.mem_univ j)]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring
lemma norm_pair (u z:ℂ) :
    ‖pairN u z‖ = ‖u-z‖*‖u+conj z‖/‖u‖^2:=by
  have l:‖z+conj u‖ = ‖u+conj z‖:=by
    rw [← show ‖conj (z+conj u)‖ = ‖z+conj u‖ from RingHomIsometric.norm_map,map_add,
      starRingEnd_self_apply,add_comm]
  rw [pairN,norm_div,norm_mul,l,norm_sub_rev,norm_neg,norm_pow,Complex.norm_real,
    Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)]
namespace Focus
variable (F:Focus R a r Y Finset.univ z W)
include F
lemma sub (s:Finset (Fin m)):Focus R a r Y s z W :=
  ⟨F.positive,F.real,F.inside,F.total,F.imag,fun i _ => F.control i (Finset.mem_univ _)⟩
lemma pay_omit (j:Fin m) :
    ‖transfer R a z‖/‖pairN (a j) z‖ ≤ erasedCost R r Y W j:=by
  have k:=F.control j (Finset.mem_univ _)
  have p:=F.positive
  have q:=k.rn.trans_le (Complex.re_le_norm _)
  have d:=k.dpos
  rw [factor_action R a z j,norm_mul,norm_div,erasedCost]
  have h:gapD R (r j) W.h (Y j) W.y/R^2 ≤ ‖pairD R (a j) z‖:=by
    apply le_trans _ (Complex.re_le_norm _)
    rw [realD p]
    exact div_le_div_of_nonneg_right k.dlow (sq_nonneg _)
  rw [← mul_div_assoc,div_right_comm,mul_div_cancel_right₀ _ q.ne']
  have g:=(F.sub (Finset.univ.erase j)).pay
  exact (div_le_div₀ ((norm_nonneg _).trans g) g (by positivity) h).trans_eq
    (by rw [div_div_eq_mul_div,← mul_div_assoc])
lemma paired_mark (j:Fin m) (S:Scaled R a z C x y) (c:0 ≤ C) :
    ‖tilt x y (a j)‖/(‖a j-z‖*‖a j+conj z‖) ≤
      erasedCost R r Y W j*mark C (r j) (W.E j) / (r j)^2:=by
  have k:=F.control j (Finset.mem_univ _)
  have h:‖a j-z‖*‖a j+conj z‖ = ‖pairN (a j) z‖*(r j)^2:=by
    rw [norm_pair,k.rad,div_mul_cancel₀ _ (sq_pos_of_pos k.pr).ne']
  rw [h,← div_div]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  refine (div_le_div_of_nonneg_right (S.node_mark c k.delta k.rad)
    (norm_nonneg _)).trans ?_
  rw [mul_div_right_comm]
  exact mul_le_mul_of_nonneg_right (F.pay_omit j) (mark_nonneg _ _ _)
end Focus
end DiskPair
end Tang
end
section
namespace Tang
open scoped Classical ComplexConjugate
open Tang.Sector Tang.Residue
namespace DiskPair
variable {m n:ℕ} {a:Fin m → ℂ} {u z w:ℂ} {R:ℝ} {P:ℂ[X]}
variable {x y C:ℝ} {r Y D:Fin m → ℝ} {b:Fin m → Fin m → ℝ}
    {W:Range m}
noncomputable def nodeCoeff (R:ℝ) (a:Fin m → ℂ) (z:ℂ) (x y:ℝ) (j:Fin m) :=
  -(Complex.exp (-harmonic R (a j)) * divisor a * lower R a (a j) * tilt x y (a j)) /
    line (pole a) (Finset.univ.erase (j,true)) (a j) / (a j-z) / (a j+conj z)
lemma node_identity (n:ℕ) (P:ℂ[X]) (R x y:ℝ) (a:Fin m → ℂ) (z:ℂ) (j:Fin m) :
    nodeFee n P R a z x y j = -(nodeCoeff R a z x y j * PairInterp.W n P (a j)):=by
  rw [nodeFee,fee,Subsingleton.elim (α:=DecidableEq (Fin m × Bool))
    (fun a b => Classical.propDecidable (a=b)) inferInstance,
    show pole a (j,true) = a j from rfl,source,casted,discounted,nodeCoeff]
  ring
lemma node_norm (R x y:ℝ) (a:Fin m → ℂ) (z:ℂ) (j:Fin m) :
    ‖nodeCoeff R a z x y j‖ = Real.exp (-(harmonic R (a j)).re) * live R a j *
      (‖tilt x y (a j)‖/(‖a j-z‖*‖a j+conj z‖)):=by
  rw [nodeCoeff,norm_div,norm_div,norm_div,norm_neg,erasure,norm_mul,norm_mul,norm_mul,
    near_weight,Complex.norm_exp,Complex.neg_re]
  have d:‖divisor a‖ = ∏ i,‖a i‖^2:=by
    rw [divisor,norm_prod]
    simp only [norm_neg,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)]
  rw [d,← Finset.mul_prod_erase _ (fun i => distance R (a i) (a j)) (Finset.mem_univ j),
    live,Finset.prod_div_distrib,Finset.prod_div_distrib]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring
noncomputable def scalarFee (R:ℝ) (r D:Fin m → ℝ) (b:Fin m → Fin m → ℝ)
    (Y:Fin m → ℝ) (W:Range m) (C:ℝ) (j:Fin m) :=
  2 * (Real.exp (-(radial R (r j) (D j))) * weight R r (b j) j *
    (erasedCost R r Y W j*mark C (r j) (W.E j) / (r j)^2))
lemma Scope.priced (T:Scope R a r D b) (F:Focus R a r Y Finset.univ z W)
    (j:Fin m) (S:Scaled R a z C x y) (c:0 ≤ C) :
    2 * ‖nodeCoeff R a z x y j‖ ≤ scalarFee R r D b Y W C j:=by
  rw [node_norm,scalarFee]
  have e:=node_harmonic T.rad (T.positive j) (T.radius j) (T.shift j)
  apply mul_le_mul_of_nonneg_left _ zero_le_two
  have f:=mul_le_mul (Real.exp_le_exp.mpr (neg_le_neg e)) (T.cost_bound j)
    (live_nn _ _ _) (Real.exp_pos _).le
  exact mul_le_mul f (F.paired_mark j S c) (by positivity)
    ((mul_nonneg (Real.exp_pos _).le (live_nn _ _ _)).trans f)
end DiskPair
end Tang
end
section
namespace Tang
open scoped Classical ComplexConjugate
open Tang.Sector Tang.Residue
namespace DiskPair
variable {m n:ℕ} {a:Fin m → ℂ} {u z w:ℂ} {R:ℝ} {P:ℂ[X]}
variable {x y C:ℝ} {r Y D:Fin m → ℝ} {b:Fin m → Fin m → ℝ}
    {W:Range m}
lemma deleted_line (a:Fin m → ℂ) (j:Fin m) :
    line (pole a) (Finset.univ.erase (j,true)) (a j) =
    ((2*(a j).re:ℝ):ℂ) * ∏ i ∈ Finset.univ.erase j,(a j-a i)*(a j+conj (a i)):=by
  rw [line,PairInterp.split]
  simp only [pole,Bool.not_true,Bool.false_eq_true,ite_false,ite_true,sub_neg_eq_add,
    Complex.add_conj,Complex.ofReal_mul,Complex.ofReal_ofNat]
lemma coefficient_form (R:ℝ) (a:Fin m → ℂ) (z:ℂ) (x y:ℝ) (j:Fin m) :
    nodeCoeff R a z x y j =
    ((‖a j‖^2/(2*(a j).re):ℝ):ℂ) * pairD R (a j) (a j) /
      action R a (Finset.univ.erase j) (a j) *
      tilt x y (a j) / ((a j-z)*(a j+conj z)):=by
  rw [nodeCoeff,deleted_line,divisor,lower,
    ← Finset.mul_prod_erase _ (fun i => -(‖a i‖:ℂ)^2) (Finset.mem_univ j),
    ← Finset.mul_prod_erase _ (fun i => pairD R (a i) (a j)) (Finset.mem_univ j),
    Complex.ofReal_div,Complex.ofReal_pow,action,Complex.exp_neg]
  simp only [pairN,Finset.prod_div_distrib]
  simp only [div_eq_mul_inv,mul_inv_rev,inv_inv]
  ring
noncomputable def nodeAngle (R:ℝ) (a:Fin m → ℂ) (z:ℂ) (x y:ℝ) (j:Fin m) :=
  ((pairD R (a j) (a j)).arg - argList R a (Finset.univ.erase j) (a j)) +
    (tilt x y (a j)).arg - ((a j-z)*(a j+conj z)).arg
lemma Nodes.polar_coeff (T:Nodes R a) (z:ℂ) (x y:ℝ) (j:Fin m) :
    PairInterp.Polar (nodeCoeff R a z x y j) (nodeAngle R a z x y j):=by
  have q:=T.pos j
  rw [coefficient_form,nodeAngle]
  have h:=PairInterp.polar_ofReal (show 0 ≤ ‖a j‖^2/(2*(a j).re) by positivity)
  have t:=(((h.mul (PairInterp.polar_arg (pairD R (a j) (a j)))).div
    (polar_action R a (Finset.univ.erase j) (a j))).mul
    (PairInterp.polar_arg (tilt x y (a j)))).div (PairInterp.polar_arg ((a j-z)*(a j+conj z)))
  rwa [zero_add] at t
end DiskPair
end Tang
end
section
namespace Tang
open scoped Classical ComplexConjugate
open Tang.Sector Tang.Residue
namespace DiskPair
variable {m n:ℕ} {a:Fin m → ℂ} {u z w:ℂ} {R:ℝ} {P:ℂ[X]}
variable {x y C:ℝ} {r Y D:Fin m → ℝ} {b:Fin m → Fin m → ℝ}
    {W:Range m}
noncomputable def leftCap (r d E h:ℝ):=(r-d)^2-E^2-h^2
noncomputable def tiltCap (C E h:ℝ):=1-(C*h)^2/2-C*E
variable {t d l h Y₀ y₀ e:ℝ}
lemma own_angle (a:0 < u.re) (b:‖u‖ = t) (c:t < R) (f:|u.im| ≤ Y₀)
    (k:0 < R^2-t^2-2*Y₀^2) :
    |(pairD R u u).arg| ≤ 2*t*Y₀/(R^2-t^2-2*Y₀^2):=by
  have l:=(Complex.re_le_norm _).trans_eq b
  have p:=a.trans_le l
  have q:=p.trans c
  have i:=(abs_nonneg _).trans f
  have s:(t/R)^2 ≤ 1:=by
    have m:=div_pos p q
    have n:=(div_lt_one q).mpr c
    nlinarith
  have m:(R^2-t^2-2*Y₀^2)/R^2 ≤ (pairD R u u).re:=by
    rw [realD q,denom,b]
    refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
    have v:=pow_le_pow_left₀ (abs_nonneg _) f 2
    rw [sq_abs] at v
    linarith [mul_nonneg (sq_nonneg (t/R)) (sq_nonneg u.im),
      mul_le_mul s (pow_le_pow_left₀ a.le l 2) (sq_nonneg _) zero_le_one]
  have n:|(pairD R u u).im| ≤ 2*t*Y₀/R^2:=by
    rw [imagD,b,← one_sub_mul,abs_div,abs_of_nonneg (sq_nonneg R),abs_mul,
      abs_mul (1-(t/R)^2) u.im,
      abs_of_pos (by positivity:0 < 2*u.re),abs_of_nonneg (sub_nonneg.mpr s)]
    refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
    have v:(1-(t/R)^2)*|u.im| ≤ Y₀:=by
      linarith [mul_nonneg (sq_nonneg (t/R)) (abs_nonneg u.im)]
    gcongr
  exact (PairInterp.phase_box (div_pos k (sq_pos_of_pos q)) m n).trans_eq (by field_simp)
lemma target_angle (a:0 ≤ t-d) (b:t-u.re ≤ d)
    (c:‖u‖ = t) (e₁:|u.im-z.im| ≤ e)
    (f:0 ≤ z.re) (g:z.re ≤ h) (p:0 < leftCap t d e h) :
    |((u-z)*(u+conj z)).arg| ≤ 2*t*e/leftCap t d e h:=by
  have v:0 ≤ u.re:=by linarith
  have m:t-d ≤ u.re:=by linarith
  apply PairInterp.phase_box p
  · have q:=pow_le_pow_left₀ (abs_nonneg _) e₁ 2
    rw [sq_abs] at q
    simp only [Complex.mul_re,Complex.add_re,Complex.sub_re,Complex.conj_re,
      Complex.add_im,Complex.sub_im,Complex.conj_im,leftCap]
    linarith [pow_le_pow_left₀ a m 2,pow_le_pow_left₀ f g 2]
  have n:((u-z)*(u+conj z)).im = 2*u.re*(u.im-z.im):=by
    simp only [Complex.mul_im,Complex.add_re,Complex.sub_re,Complex.conj_re,
      Complex.add_im,Complex.sub_im,Complex.conj_im]
    ring
  rw [n,abs_mul,abs_of_nonneg (by positivity:0 ≤ 2*u.re)]
  have u₁:=(Complex.re_le_norm u).trans_eq c
  exact mul_le_mul (by linarith) e₁ (abs_nonneg _) (by linarith)
end DiskPair
end Tang
end
section
namespace Tang
open scoped Classical ComplexConjugate
open Tang.Sector Tang.Residue
namespace DiskPair
variable {m n:ℕ} {a:Fin m → ℂ} {u z w:ℂ} {R:ℝ} {P:ℂ[X]}
variable {x y C:ℝ} {r Y D:Fin m → ℝ} {b:Fin m → Fin m → ℝ}
    {W:Range m}
lemma tilt_real (x y:ℝ) (u:ℂ) :
    (tilt x y u).re = x-y*u.im ∧ (tilt x y u).im = y*u.re:=by
  simp [tilt,Complex.mul_re,Complex.mul_im,sub_eq_add_neg]
namespace Focus
variable (F:Focus R a r Y Finset.univ z W)
include F
lemma real_tilt (S:Scaled R a z C x y)
    (h:tariff R r Y Finset.univ W ≤ C) (j:Fin m) :
    ‖transfer R a z‖ * tiltCap C (W.E j) W.h ≤ (tilt x y (a j)).re:=by
  have k:=F.control j (Finset.mem_univ _)
  have c:=F.rate_nn.trans h
  rw [(tilt_real x y (a j)).1,show x-y*(a j).im = (x-y*z.im)-y*((a j).im-z.im) by ring,
    S.real_match,tiltCap,mul_sub]
  apply sub_le_sub
  · refine le_trans ?_ (F.bounded_real h)
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    have v:=pow_le_pow_left₀ (mul_nonneg k.px c)
      (mul_le_mul_of_nonneg_right k.real.2 c) 2
    rw [mul_comm W.h] at v
    linarith
  apply (le_abs_self _).trans
  rw [abs_mul,← mul_assoc]
  exact mul_le_mul S.price k.delta (abs_nonneg _) (by positivity)
lemma angle_tilt (T:Nodes R a) (S:Scaled R a z C x y)
    (h:tariff R r Y Finset.univ W ≤ C) (j:Fin m) (p:0 < tiltCap C (W.E j) W.h) :
    |(tilt x y (a j)).arg| ≤ C*r j/tiltCap C (W.E j) W.h:=by
  have k:=F.control j (Finset.mem_univ _)
  have c:=F.rate_nn.trans h
  have t:=norm_pos_iff.mpr (T.transfer_ne S.inside S.small)
  have m:|(tilt x y (a j)).im| ≤ ‖transfer R a z‖*(C*r j):=by
    rw [(tilt_real _ _ _).2,abs_mul,← mul_assoc]
    exact mul_le_mul S.price ((Complex.abs_re_le_norm _).trans_eq k.rad)
      (abs_nonneg _) (by positivity)
  exact (PairInterp.phase_box (mul_pos t p) (F.real_tilt S h j) m).trans_eq
    (mul_div_mul_left _ _ t.ne')
end Focus
end DiskPair
end Tang
end
section
namespace Tang
open scoped Classical ComplexConjugate
open Tang.Sector Tang.Residue
namespace DiskPair
variable {m n:ℕ} {a:Fin m → ℂ} {u z w:ℂ} {R:ℝ} {P:ℂ[X]}
variable {x y C:ℝ} {r Y D:Fin m → ℝ} {b:Fin m → Fin m → ℝ}
    {W:Range m}
noncomputable def turnCost (R r d Y E C h T:ℝ) :=
  2*r*Y/(R^2-r^2-2*Y^2) + r*T + C*r/tiltCap C E h + 2*r*E/leftCap r d E h
structure Beam (R:ℝ) (a:Fin m → ℂ) (r D Y:Fin m → ℝ) (W:Range m)
    (C:ℝ) (j:Fin m) (T:ℝ):Prop where
  den:0 < R^2-r j^2-2*Y j^2
  low:0 ≤ r j-D j
  left:0 < leftCap (r j) (D j) (W.E j) W.h
  price:0 < tiltCap C (W.E j) W.h
  phase:|argList R a (Finset.univ.erase j) (a j)| ≤ r j*T
lemma Focus.phase_entry {j:Fin m} {T:ℝ}
    (F:Focus R a r Y (Finset.univ.erase j) (a j) W)
    (k:‖a j‖ = r j) (t:tariff R r Y (Finset.univ.erase j) W ≤ T) :
    |argList R a (Finset.univ.erase j) (a j)| ≤ r j*T:=by
  exact F.turn.trans (mul_le_mul ((Complex.re_le_norm _).trans_eq k) t F.rate_nn
    ((norm_nonneg _).trans_eq k))
lemma Beam.angle {j:Fin m} {T:ℝ} (A:Beam R a r D Y W C j T)
    (G:Scope R a r D b) (F:Focus R a r Y Finset.univ z W)
    (S:Scaled R a z C x y) (c:tariff R r Y Finset.univ W ≤ C) :
    |nodeAngle R a z x y j| ≤ turnCost R (r j) (D j) (Y j) (W.E j) C W.h T:=by
  have k:=F.control j (Finset.mem_univ _)
  rw [nodeAngle,turnCost]
  refine (abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add
    ((abs_sub _ _).trans (add_le_add ?_ A.phase))
    (F.angle_tilt G.toNodes S c j A.price))) ?_)
  · exact own_angle (G.pos j) k.rad k.far k.above A.den
  exact target_angle A.low (G.shift j) k.rad k.delta k.px k.real.2 A.left
def Retain (R:ℝ) (a:Fin m → ℂ) (r D Y:Fin m → ℝ) (W:Range m)
    (C:ℝ) (j:Fin m) (A τ:ℝ):Prop :=
  1 ≤ τ ∨ ∃ T,Beam R a r D Y W C j T ∧
    PairInterp.loss (turnCost R (r j) (D j) (Y j) (W.E j) C W.h T + A) ≤ τ
namespace Retain
variable {j:Fin m} {A τ θ:ℝ}
    (H:Retain R a r D Y W C j A τ)
include H
lemma nonneg:0 ≤ τ :=
  H.elim (fun h => zero_le_one.trans h) fun ⟨_,_,e⟩ => (PairInterp.loss_nn _).trans e
lemma angle (G:Scope R a r D b) (F:Focus R a r Y Finset.univ z W)
    (S:Scaled R a z C x y) (c:tariff R r Y Finset.univ W ≤ C)
    (k:PairInterp.Polar u θ) (h:|θ| ≤ A) :
    -(nodeCoeff R a z x y j * u).re ≤ ‖nodeCoeff R a z x y j‖*(τ*‖u‖):=by
  rw [mul_left_comm,← norm_mul]
  rcases H with alt|⟨T,hT,p⟩
  · refine (neg_le_abs _).trans ((Complex.abs_re_le_norm _).trans ?_)
    exact le_mul_of_one_le_left (norm_nonneg _) alt
  have t:=hT.angle G F S c
  exact (((G.toNodes.polar_coeff z x y j).mul k).bound
    ((abs_add_le _ _).trans (add_le_add t h))).trans
      (mul_le_mul_of_nonneg_right p (norm_nonneg _))
end Retain
end DiskPair
end Tang
end
section
namespace Tang
open scoped Classical ComplexConjugate
open Tang.Sector Tang.Residue
namespace DiskPair
variable {m n:ℕ} {a:Fin m → ℂ} {u z w:ℂ} {R:ℝ} {P:ℂ[X]}
variable {x y C:ℝ} {r Y D:Fin m → ℝ} {b:Fin m → Fin m → ℝ}
    {W:Range m}
variable {p:ℂ[X]} {F g:ℂ → ℂ} {v L A ψ τ:ℝ}
noncomputable def pointPrice (r d L A τ:ℝ) :=
  Real.exp (-(r-d)/2)+Real.exp (r/2)*A+τ*Real.exp (r/2-L)
structure Crossing (M:Tang.Mirror.Data n p F g) (u:ℂ) (v A:ℝ):Prop where
  passage:Q p F (Complex.exp (-(u/n))) = Path.t v
  price:‖M.average.eval (Complex.exp (-(u/n)))-Q p F (Complex.exp (-(u/n)))‖ ≤ A
namespace Crossing
variable {M:Tang.Mirror.Data n p F g} (T:Crossing M u v A)
include T
lemma split (hn:2 ≤ n) :
    PairInterp.W n M.body u = M.gain (u/n) - M.debit (u/n) v :=
  (PairInterp.shift hn _ _).trans (M.split T.passage)
lemma prices {r d:ℝ} (hn:2 ≤ n) (hr:‖u‖ = r) (hd:r-u.re ≤ d)
    (h:L ≤ v) (t:0 ≤ τ) :
    ‖M.gain (u/n)‖ + τ*‖M.debit (u/n) v‖ ≤ pointPrice r d L A τ:=by
  have b:(n:ℝ) ≠ 0:=by positivity
  have c:n*(u/n).re = u.re:=by
    rw [Complex.div_natCast_re]
    field_simp
  have x:=(Complex.re_le_norm u).trans_eq hr
  have l:=(norm_nonneg _).trans T.price
  have e:=M.gain_bound T.price
  refine (add_le_add_left e _).trans ?_
  rw [M.debit_norm,Tang.Mirror.growth,c,mul_add,← Real.exp_add,← Real.exp_add,pointPrice]
  gcongr <;> linarith
end Crossing
end DiskPair
end Tang
end
section
namespace Tang
open scoped Classical ComplexConjugate
open Tang.Sector Tang.Residue
namespace DiskPair
variable {m n:ℕ} {a:Fin m → ℂ} {u z w:ℂ} {R:ℝ} {P:ℂ[X]}
variable {x y C:ℝ} {r Y D:Fin m → ℝ} {b:Fin m → Fin m → ℝ}
    {W:Range m}
variable {p:ℂ[X]} {F g:ℂ → ℂ} {v L A ψ τ:ℝ}
lemma phase_bound (M:Tang.Mirror.Data n p F g)
    {t:ℝ} (hn:2 ≤ n) (hψ:|M.β.arg| ≤ ψ) (hy:|u.im| ≤ t) :
    |(-M.β.arg+n*(u/n).im/2)| ≤ ψ+t/2:=by
  have b:(n:ℝ) ≠ 0:=by positivity
  have c:n*(u/n).im = u.im:=by
    rw [Complex.div_natCast_im]
    field_simp
  rw [c]
  refine (abs_add_le _ _).trans ?_
  rw [abs_neg,abs_div,abs_of_pos (by norm_num:(0:ℝ)<2)]
  gcongr
theorem Retain.priced {j:Fin m} (H:Retain R a r D Y W C j (ψ+Y j/2) τ)
    (M:Tang.Mirror.Data n p F g) (hn:2 ≤ n) (hψ:|M.β.arg| ≤ ψ)
    (G:Scope R a r D b) (F₀:Focus R a r Y Finset.univ z W)
    (S:Scaled R a z C x y) (c:tariff R r Y Finset.univ W ≤ C)
    (T:Crossing M (a j) v A) (hv:L ≤ v) :
    -2*(nodeFee n M.body R a z x y j).re ≤
      scalarFee R r D b Y W C j * pointPrice (r j) (D j) L A τ:=by
  have k:=F₀.control j (Finset.mem_univ _)
  have t:=H.angle G F₀ S c (M.debit_phase (a j/n) v) (phase_bound M hn hψ k.above)
  have h:=PairInterp.signed_term (U:=M.gain (a j/n)) H.nonneg le_rfl t
  have s:=G.priced F₀ j S (F₀.rate_nn.trans c)
  have l:=T.prices hn (G.radius j) (G.shift j) hv H.nonneg
  have q:=H.nonneg
  rw [node_identity,T.split hn,Complex.neg_re,neg_mul_neg]
  refine (mul_le_mul_of_nonneg_left h zero_le_two).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul s l (by positivity) ((by positivity:0 ≤ 2*‖nodeCoeff R a z x y j‖).trans s)
end DiskPair
end Tang
end
section
namespace Tang
open scoped Classical ComplexConjugate
open Tang.Sector Tang.Residue
namespace DiskPair
variable {m n:ℕ} {a:Fin m → ℂ} {u z w:ℂ} {R:ℝ} {P:ℂ[X]}
variable {x y C:ℝ} {r Y D:Fin m → ℝ} {b:Fin m → Fin m → ℝ}
    {W:Range m}
variable {p:ℂ[X]} {F g:ℂ → ℂ} {v L A ψ τ:ℝ}
noncomputable def ringFee (R E:ℝ) (r Y:Fin m → ℝ) (W:Range m) (C:ℝ) :=
  R * ((3.001 * Real.exp (R*(Sector.base+E)) * ∏ i,(r i/R)^2)/(R-W.H)^2) *
    (heightCost R r Y Finset.univ W * mark C R W.y)
noncomputable def bill (R:ℝ) (r D:Fin m → ℝ) (b:Fin m → Fin m → ℝ)
    (Y:Fin m → ℝ) (W:Range m) (C E:ℝ) (T L A:Fin m → ℝ) :=
  ringFee R E r Y W C +
    ∑ j,scalarFee R r D b Y W C j * pointPrice (r j) (D j) (L j) (A j) (T j)
lemma ringCharge (G:Scope R a r D b) (hG:Focus R a r Y Finset.univ z W)
    (E:ℝ) (w:W.H < R) :
    R * (cost R a E/(R-‖z‖)^2) * (‖transfer R a z‖*mark C R W.y) ≤
      ringFee R E r Y W C:=by
  have h:=hG.pay
  have p:=G.rad
  have t:=cost_nonneg R a E
  have l:=sq_pos_of_pos (sub_pos.mpr w)
  have b₀:(R-W.H)^2 ≤ (R-‖z‖)^2 :=
    pow_le_pow_left₀ (sub_nonneg.mpr w.le) (sub_le_sub_left hG.total _) 2
  have h₀:‖transfer R a z‖ ≤ heightCost R r Y Finset.univ W:=h
  have m:=mark_nonneg C R W.y
  have e:cost R a E = 3.001 * Real.exp (R*(Sector.base+E)) * ∏ i,(r i/R)^2:=by
    simp only [cost,G.radius]
  rw [ringFee,← e]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left t l b₀) p.le)
    (mul_le_mul_of_nonneg_right h₀ m) (by positivity) (by positivity)
variable {H q Z U₀ U₁ d s E:ℝ}
theorem estimate (M:Tang.Mirror.Data n p F g) (hn:100 ≤ n)
    (z₀:Zone H q Z U₀ U₁ d s E)
    (hh:kappa n g-angular n g ≤ H) (hq:2*lineSq (oddPart g) ≤ q)
    (hr:R ∈ Icc U₀ U₁) (G:Scope R a r D b)
    (hG:Focus R a r Y Finset.univ z W) (w:W.H < R)
    (small:∀ i,‖z‖ < ‖a i‖) (right:z = 0 ∨ 0 < z.re)
    (c:tariff R r Y Finset.univ W ≤ C)
    (hψ:|M.β.arg| ≤ ψ)
    (T L A v:Fin m → ℝ)
    (ht:∀ j,Retain R a r D Y W C j (ψ+Y j/2) (T j))
    (hv:∀ j,Crossing M (a j) (v j) (A j)) (hl:∀ j,L j ≤ v j) :
    value n M.body z ≤ bill R r D b Y W C E T L A:=by
  obtain ⟨x,y,S⟩:=hG.choose_match G.toNodes small right c
  have p:=hG.rate_nn.trans c
  have k:=norm_pos_iff.mpr (G.toNodes.transfer_ne hG.inside small)
  have m₀:=mark_pos (X:=R) p ((abs_nonneg _).trans hG.imag)
  have e:=G.toNodes.estimate M hn z₀ hh hq hr S.toMatch (mul_pos k m₀)
    (S.contour_mark p hG.imag hG.positive)
  exact e.trans (add_le_add (ringCharge G hG E w) (Finset.sum_le_sum fun j _ =>
    (ht j).priced M (by omega) hψ G hG S c (hv j) (hl j)))
end DiskPair
end Tang
end
section
namespace Tang
open Tang.Schur Tang.Path
namespace High
variable {n m:ℕ} {p:ℂ[X]} {F g:ℂ → ℂ} {u v q r d l h Y:ℝ}
noncomputable def sample (n:ℕ) (p:ℂ[X]) (F:ℂ → ℂ) (v:ℝ) :=
  (n:ℂ)*Mirror.logPoint p F v
lemma sample_re:(sample n p F v).re = axis n p F v:=by
  simp [sample,Mirror.log_real,axis]
lemma sample_im:(sample n p F v).im = n*(Mirror.logPoint p F v).im:=by simp [sample]
lemma sample_norm_sq:‖sample n p F v‖^2 =
    (axis n p F v)^2+((sample n p F v).im)^2:=by
  rw [Complex.sq_norm,Complex.normSq_apply,sample_re]; ring
variable (S:Spin n p F g)
include S
lemma sample_zero:sample n p F 0 = 0:=by rw [sample,Mirror.log_zero S,mul_zero]
lemma sample_shift (hv:0 ≤ v):Complex.exp (-(sample n p F v/n)) = z p F v:=by
  have np:=S.high
  rw [sample,mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (show n ≠ 0 by omega)),Mirror.log_eval S hv]
lemma sample_p (hv:0 ≤ v) :
    Q p F (Complex.exp (-(sample n p F v/n))) = t v:=by
  rw [sample_shift S hv,S.pathEq hv]
lemma sample_norm (hv:0 ≤ v) :
    ‖sample n p F v‖ = Real.sqrt
      ((axis n p F v)^2+(n*Real.arccos ((z p F v).re/‖z p F v‖))^2):=by
  have e:|(sample n p F v).im| = n*|(z p F v).arg|:=by
    simp [sample_im,Mirror.logPoint,abs_mul,Complex.log_im]
  rw [← Sector.log_abs_arg _ (S.pathNe hv),← e,sq_abs,← sample_norm_sq,
    Real.sqrt_sq (norm_nonneg _)]
lemma sampleC:ContinuousOn (fun t => ‖sample n p F t‖) (Ici 0):=by
  have ct:ContinuousOn (axis n p F) (Ici 0) :=
    continuousOn_const.mul (S.pathC.norm.log fun _ hv => norm_ne_zero_iff.mpr (S.pathNe hv))
  have cm:=(Complex.continuous_re.comp_continuousOn S.pathC).div S.pathC.norm
    (fun _ hv => norm_ne_zero_iff.mpr (S.pathNe hv))
  have h:=(ct.pow 2).add (((continuousOn_const (c:=(n:ℝ))).mul
      (Real.continuous_arccos.comp_continuousOn cm)).pow 2)
  exact h.sqrt.congr fun _ hv => sample_norm S hv
theorem arrival (hr:0 < r):∃ v,0 < v ∧ ‖sample n p F v‖ = r:=by
  obtain ⟨u,pu,j⟩:=far (a:=0) (X:=r) S
  have b:r ≤ ‖sample n p F u‖ :=
    (j.trans_eq sample_re.symm).trans (Complex.re_le_norm _)
  have a:‖sample n p F 0‖ < r:=by rw [sample_zero S,norm_zero];exact hr
  obtain ⟨v,vh,h⟩:=intermediate_value_Icc pu ((sampleC S).mono Icc_subset_Ici_self)
    (show r ∈ Icc _ _ from ⟨a.le,b⟩)
  refine ⟨v,vh.1.lt_of_ne ?_,h⟩
  exact fun e => a.ne ((congrArg (fun t => ‖sample n p F t‖) e).trans h)
lemma axis_lower (h:2*lineSq (oddPart g) ≤ q) (hv:0 ≤ v):-q ≤ axis n p F v:=by
  have k:=mul_le_mul_of_nonneg_left
    (Real.log_le_sub_one_of_pos (norm_pos_iff.mpr (S.pathNe hv))) S.toInverse.pos.le
  rw [axis]
  linarith [S.ellipse hv,mul_nonneg S.toInverse.pos.le (norm_nonneg (1-z p F v))]
end High
end Tang
end
section
namespace Tang
open Tang.Schur Tang.Path
namespace High
variable {n m:ℕ} {p:ℂ[X]} {F g:ℂ → ℂ} {u v q r d l h Y:ℝ}
def vertical (q h Y:ℝ):Prop :=
  arcCost q h*(1+Y^2/40000) ≤ Y^2
structure Band (q r d Y:ℝ):Prop where
  qnonneg:0 ≤ q
  left:q < r-d
  dpos:0 ≤ d
  ypos:0 ≤ Y
  square:r^2-(r-d)^2 ≤ Y^2
  control:arcCost q (r-d)*(1+(r^2-(r-d)^2)/40000) ≤ r^2-(r-d)^2
lemma sample_height (S:Spin n p F g) (hn:100 ≤ n) (hq:0 ≤ q) (hu:0 ≤ h) (hy:0 ≤ Y)
    (hx:2*lineSq (oddPart g) ≤ q) (hv:0 ≤ v) (hl:axis n p F v ≤ h)
    (hs:vertical q h Y):|(sample n p F v).im| ≤ Y:=by
  rw [show (sample n p F v).im = (cross n p F v).im by simp [sample,cross,Mirror.logPoint]]
  exact heightBound S hn hq hu hy hx hv hl hs
lemma Band.positive (B:Band q r d Y):0 < r:=by
  linarith [B.dpos,B.qnonneg,B.left]
theorem Band.bounds (B:Band q r d Y) (S:Spin n p F g) (hn:100 ≤ n)
    (h:2*lineSq (oddPart g) ≤ q) (hv:0 ≤ v) (hr:‖sample n p F v‖ = r) :
    r-axis n p F v ≤ d ∧ |(sample n p F v).im| ≤ Y:=by
  have pos:=B.qnonneg.trans_lt B.left
  have q:=sample_norm_sq (n:=n) (p:=p) (F:=F) (v:=v)
  rw [hr] at q
  have k:r-d ≤ axis n p F v:=by
    by_contra! bad
    have s:0 ≤ r^2-(r-d)^2 :=
      sub_nonneg.mpr (pow_le_pow_left₀ pos.le (sub_le_self _ B.dpos) 2)
    have l:=sample_height S hn B.qnonneg pos.le
      (Real.sqrt_nonneg (r^2-(r-d)^2)) h hv bad.le (by
        rw [vertical,Real.sq_sqrt s]
        exact B.control)
    have t:=pow_le_pow_left₀ (abs_nonneg _) l 2
    rw [sq_abs,Real.sq_sqrt s] at t
    linarith [mul_pos (sub_pos.mpr bad) (show 0 < r-d+axis n p F v by
      linarith [axis_lower S h hv,B.left])]
  refine ⟨by linarith,(sq_le_sq₀ (abs_nonneg _) B.ypos).mp ?_⟩
  rw [sq_abs]
  linarith [B.square,pow_le_pow_left₀ pos.le k 2]
end High
end Tang
end
section
namespace Tang
open Tang.Schur Tang.Path
namespace High
variable {n m:ℕ} {p:ℂ[X]} {F g:ℂ → ℂ} {u v q r d l h Y:ℝ}
lemma forward (S:Spin n p F g) (h:2*lineSq (oddPart g) ≤ q)
    (hu:0 ≤ u) (hv:0 ≤ v) (ha:axis n p F u ≤ axis n p F v) :
    PairInterp.delta (Mirror.logPoint p F v) (Mirror.logPoint p F u) ≤
    Mirror.angleBudget n q (Mirror.logPoint p F v).re (Mirror.logPoint p F u).re:=by
  rcases le_total u v with e|e
  · exact Mirror.log_chord S h hu e
  apply PairInterp.chord_delta S.toInverse.pos
  rw [Mirror.log_eval S hu,Mirror.log_eval S hv,Mirror.log_norm S hu,Mirror.log_norm S hv,
    norm_sub_rev]
  have k:=S.chordCost hv e
  have b:‖z p F v‖ ≤ ‖z p F u‖:=by
    rw [← Mirror.log_norm S hv,← Mirror.log_norm S hu,PairInterp.rho,PairInterp.rho,
      Real.exp_le_exp,neg_le_neg_iff,Mirror.log_real,Mirror.log_real,neg_le_neg_iff]
    exact le_of_mul_le_mul_left (by unfold axis at ha; linarith) S.toInverse.pos
  linarith [mul_le_mul_of_nonneg_left b S.toInverse.pos.le]
noncomputable def twoCost (q r l h:ℝ) :=
  2*q*(100*(Real.exp (r/100)-1)-l)+q^2*Real.exp ((r+h)/100)
lemma twoCalc {n q r l h X x:ℝ} (hn:100 ≤ n) (hq:0 ≤ q)
    (hr:0 ≤ r) (hh:0 ≤ h) (hx:n*X ≤ r) (hl:l ≤ n*x) (hk:n*x ≤ h) :
    n^2*((2*q*(n*(Real.exp (-x)-Real.exp (-X)))+q^2)/
      (n^2*Real.exp (-x)*Real.exp (-X))) ≤ twoCost q r l h:=by
  have p:0 < n:=by linarith
  have ex:=Real.exp_le_exp.mpr ((le_div_iff₀ p).mpr (by rwa [mul_comm]:X*n ≤ r))
  have a:n*(Real.exp X-1) ≤ 100*(Real.exp (r/100)-1) :=
    (mul_le_mul_of_nonneg_left (sub_le_sub_right ex 1) p.le).trans (exp_dilute hn)
  have b:=mul_le_mul_of_nonneg_left (Real.add_one_le_exp x) p.le
  have c:X+x ≤ (r+h)/100 :=
    (show X+x ≤ (r+h)/n by rw [le_div_iff₀ p];linarith).trans
      (div_le_div_of_nonneg_left (by positivity) (by norm_num) hn)
  rw [Real.exp_neg,Real.exp_neg,twoCost]
  calc
    _ = 2*q*(n*(Real.exp X-Real.exp x))+q^2*Real.exp (X+x):=by
      rw [Real.exp_add]
      field_simp
    _ ≤ _:=add_le_add (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr c) (sq_nonneg _))
end High
end Tang
end
section
namespace Tang
open Tang.Schur Tang.Path
namespace High
variable {n m:ℕ} {p:ℂ[X]} {F g:ℂ → ℂ} {u v q r d l h Y:ℝ}
structure Spread (q r l h Y y E:ℝ):Prop where
  close:Y+y ≤ 300
  nonneg:0 ≤ E
  cover:twoCost q r l h * (1+E^2/40000) ≤ E^2
variable {E y:ℝ}
theorem Spread.fit (B:Spread q r l h Y y E)
    (S:Spin n p F g) (hn:100 ≤ n) (hp:0 ≤ q) (hq:2*lineSq (oddPart g) ≤ q)
    (hu:0 ≤ u) (hv:0 ≤ v) (ha:axis n p F u ≤ axis n p F v)
    (h₀:0 ≤ l) (hi:axis n p F u ∈ Icc l h) (hr:axis n p F v ≤ r)
    (hy:|(sample n p F u).im| ≤ y) (hY:|(sample n p F v).im| ≤ Y) :
    |(sample n p F v).im - (sample n p F u).im| ≤ E:=by
  let X:=(Mirror.logPoint p F v).re
  let x:=(Mirror.logPoint p F u).re
  let K:=(Mirror.logPoint p F v).im-(Mirror.logPoint p F u).im
  have a:(sample n p F v).im - (sample n p F u).im = n*K:=by
    rw [sample_im,sample_im,← mul_sub]
  have pn:=high hn
  have k:|K| ≤ π:=by
    apply le_of_mul_le_mul_left _ S.toInverse.pos
    rw [← abs_of_pos S.toInverse.pos,← abs_mul,abs_of_pos S.toInverse.pos,← a]
    exact (abs_sub _ _).trans ((add_le_add hY hy).trans
      (B.close.trans (by nlinarith [Real.pi_gt_three])))
  have j:n*X = axis n p F v:=by simp [X,Mirror.log_real,axis]
  have i:n*x = axis n p F u:=by simp [x,Mirror.log_real,axis]
  have hu₀:=h₀.trans hi.1
  have t:=forward S hq hu hv ha
  rw [a]
  refine scale_angle pn k B.nonneg ?_ B.cover
  exact (mul_le_mul_of_nonneg_left (t.trans (min_le_right _ _)) (sq_nonneg (n:ℝ))).trans
    (twoCalc pn hp ((hu₀.trans ha).trans hr) (hu₀.trans hi.2) (j.trans_le hr)
      (hi.1.trans_eq i.symm) (i.trans_le hi.2))
end High
end Tang
end
section
namespace Tang
open Tang.Schur Tang.Path
namespace High
variable {n m:ℕ} {p:ℂ[X]} {F g:ℂ → ℂ} {u v q r d l h Y:ℝ}
open Tang.Mean
structure Delay (n:ℕ) (g:ℂ → ℂ) (X T:ℝ):Prop where
  valid:0 ≤ T
  test:pay n (x n g) 0 T < dur n X
variable {X T:ℝ}
lemma immediate (n:ℕ) (g:ℂ → ℂ) (h:0 < X) (p:0 < (n:ℝ)) :
    Delay n g X 0:=by
  refine ⟨le_rfl,?_⟩
  rw [pay,intervalIntegral.integral_same,dur,slow]
  exact mul_pos p (sub_pos.mpr (Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (neg_lt_zero.mpr h) p)))
lemma Delay.before (D:Delay n g X T) (S:Spin n p F g) (hv:v ∈ Icc (0:ℝ) T) :
    axis n p F v < X:=by
  have r:ContinuousOn (x n g) (Ici 0) :=
    Complex.continuous_re.comp_continuousOn (driftC S.hardy _)
  have k:pay n (x n g) 0 v + pay n (x n g) v T = pay n (x n g) 0 T :=
    intervalIntegral.integral_add_adjacent_intervals (payInt le_rfl hv.1 r _) (payInt hv.1 hv.2 r _)
  have b:=D.test
  rw [← k,dur,slow] at b
  have np:=S.toInverse.pos
  have e:Real.exp (-X/n) < ‖z p F v‖:=by
    apply lt_of_mul_lt_mul_left _ np.le
    linarith [S.location hv.1,payNN hv.1 n (y n g),payNN hv.2 n (x n g),
      mul_le_mul_of_nonneg_left (Complex.re_le_norm (z p F v)) np.le]
  have t:=Real.log_lt_log (Real.exp_pos _) e
  rw [Real.log_exp,div_lt_iff₀ np] at t
  unfold axis
  linarith
lemma Delay.floor (D:Delay n g X T) (S:Spin n p F g) (h:0 ≤ v)
    (q:X ≤ axis n p F v):T ≤ v :=
  le_of_not_gt fun k => q.not_gt (D.before S ⟨h,k.le⟩)
end High
end Tang
end
end
section
open Set MeasureTheory MeasureTheory.Measure Metric Filter Topology Polynomial Erdos1044
open scoped Real
section
namespace Tang.Mirror
open Tang.GammaTest Tang.PairInterp
open scoped ComplexConjugate
variable {n:ℕ} {x v a b R c B e:ℝ}
lemma sinh_dilate (n:ℕ) (h:0 ≤ x) :
    n*Real.sinh x ≤ Real.sinh (n*x):=by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_succ,add_mul,one_mul,add_mul,one_mul,Real.sinh_add]
    exact add_le_add (ih.trans (le_mul_of_one_le_right
      (Real.sinh_nonneg_iff.mpr (by positivity)) (Real.one_le_cosh _)))
      (le_mul_of_one_le_left (Real.sinh_nonneg_iff.mpr h) (Real.one_le_cosh _))
lemma exp_gap (a b:ℝ) :
    Real.exp a-Real.exp b = 2*Real.exp ((a+b)/2)*Real.sinh ((a-b)/2):=by
  rw [Real.sinh_eq,mul_assoc,← mul_div_assoc,mul_sub,← Real.exp_add,← Real.exp_add,
    show (a+b)/2+(a-b)/2 = a by ring,show (a+b)/2 + -((a-b)/2) = b by ring]
  ring
lemma radial_gap (np:0 < (n:ℝ)) (b:n*x ≤ v) :
    n*(Real.exp (-x)-Real.exp (-v/n)) ≤
      Real.exp (v/2-(v/n+x)/2)*(Real.exp (-(n*x)/2)-Real.exp (n*x/2-v)):=by
  have hx:x ≤ v/n:=(le_div_iff₀ np).mpr (by rwa [mul_comm])
  have a:=sinh_dilate n (by rw [neg_div];linarith:0 ≤ (-x - -v/n)/2)
  have y:=mul_le_mul_of_nonneg_left a
    (by positivity:0 ≤ 2*Real.exp ((-x + -v/n)/2))
  rw [exp_gap,exp_gap]
  rw [mul_left_comm (n:ℝ) (2*Real.exp _)]
  refine y.trans_eq ?_
  have u:(n:ℝ)*((-x - -v/n)/2) = (-(n*x)/2-(n*x/2-v))/2:=by
    field_simp
    ring
  rw [u,← mul_assoc,mul_left_comm (Real.exp _) 2,← Real.exp_add,
    show v/2-(v/n+x)/2+(-(n*x)/2+(n*x/2-v))/2 = (-x + -v/n)/2 by ring]
lemma radial_damping (np:0 < (n:ℝ)) (h:0 ≤ x) (b:n*x ≤ v) :
    n*Real.sinh x*Real.exp (-(v/n+x)/2) ≤ v:=by
  have hx:x ≤ v/n:=(le_div_iff₀ np).mpr (by rwa [mul_comm])
  have q:=Real.exp_le_exp.mpr (by linarith:-(v/n+x)/2 ≤ -x)
  have g:=Real.sinh_nonneg_iff.mpr h
  refine (mul_le_mul_of_nonneg_left q (by positivity:0 ≤ n*Real.sinh x)).trans ?_
  rw [mul_assoc]
  refine le_trans (mul_le_mul_of_nonneg_left ?_ np.le) b
  rw [Real.sinh_eq,div_mul_eq_mul_div,sub_mul,← Real.exp_add,← Real.exp_add,
    add_neg_cancel,Real.exp_zero]
  linarith [Real.add_one_le_exp (-x + -x)]
lemma transfer_cost (np:0 < (n:ℝ)) (h:0 ≤ x) (b:n*x ≤ v) (k:0 ≤ B)
    (hc:0 ≤ c) (l:R ≤ Real.exp (-x))
    (r:(Real.exp (-(n*x)/2)-Real.exp (n*x/2-v))*c ≤ n*Real.sinh x*B+Real.exp (n*x/2)*e) :
    n*(R-Real.exp (-v/n))*c ≤ v*Real.exp (v/2)*B+
      Real.exp ((v+n*x)*(1-1/n)/2)*e:=by
  have p:=(mul_le_mul_of_nonneg_left (sub_le_sub_right l _) np.le).trans (radial_gap np b)
  refine (mul_le_mul_of_nonneg_right p hc).trans ?_
  rw [mul_assoc]
  refine (mul_le_mul_of_nonneg_left r (Real.exp_pos _).le).trans ?_
  rw [mul_add,← mul_assoc _ (Real.exp _),← Real.exp_add]
  apply add_le_add
  · have q:=mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (radial_damping np h b) (Real.exp_pos (v/2)).le) k
    rw [sub_eq_add_neg,Real.exp_add]
    rw [neg_div] at q
    convert! q using 1
    ring
  apply le_of_eq
  congr 2
  field_simp
  ring
end Tang.Mirror
namespace Tang.Mirror
open Tang.GammaTest Tang.PairInterp
open scoped ComplexConjugate
open Complex (exp I)
variable {n:ℕ} {p:ℂ[X]} {F g:ℂ → ℂ} {v B d r θ:ℝ} {w:ℂ}
lemma polar_re (h:Polar w θ):w.re = ‖w‖*Real.cos θ:=by
  have e:=congrArg Complex.re h
  simp only [Complex.exp_re,Complex.mul_re,Complex.mul_im,Complex.I_re,Complex.I_im,
    Complex.ofReal_re,Complex.ofReal_im,mul_zero,zero_mul,sub_zero,Real.exp_zero,
    mul_one,add_zero,one_mul] at e
  exact e.symm
namespace Data
variable (M:Data n p F g)
noncomputable def azimuth (w:ℂ):=-M.β.arg+n*w.im/2
lemma reverse_polar (w:ℂ) :
    Polar (M.β * exp (-(n*w/2))) (-M.azimuth w):=by
  have a:=(polar_arg M.β).mul (polar_exp (-(n*w/2)))
  have e:(n*w/2).im = n*w.im/2:=by simp [Complex.mul_im]
  rw [Complex.neg_im,e] at a
  rw [azimuth,neg_add_rev,neg_neg,add_comm]
  exact a
lemma real_debit (w:ℂ) (v:ℝ) :
    (M.debit w v).re = Real.exp (n*w.re/2-v)*Real.cos (M.azimuth w):=by
  rw [polar_re (M.debit_phase w v),M.debit_norm,growth,sub_eq_add_neg (n*w.re/2),
    Real.exp_add,azimuth]
lemma real_gain (w:ℂ) :
    Real.exp (-(n*w.re)/2)*Real.cos (M.azimuth w) ≤
      (M.gain w).re + growth n w * ‖M.average.eval (exp (-w))-Q p F (exp (-w))‖:=by
  have h:=polar_re (M.reverse_polar w)
  rw [norm_mul,M.norm,one_mul,Complex.norm_exp,Complex.neg_re,
    show (n*w/2).re = n*w.re/2 by simp [Complex.mul_re],Real.cos_neg] at h
  rw [neg_div,gain,Complex.add_re,h]
  have b:=Complex.abs_re_le_norm (conj M.β * exp (n*w/2) *
    (M.average.eval (exp (-w))-Q p F (exp (-w))))
  rw [norm_mul,norm_mul,RCLike.norm_conj,M.norm,one_mul,growth_eq] at b
  linarith [neg_le_abs ((conj M.β * exp (n*w/2) *
    (M.average.eval (exp (-w))-Q p F (exp (-w)))).re)]
lemma physical (h:Q p F (exp (-w)) = Path.t v) (hw:0 < w.re) (l:n*w.re ≤ v)
    (cp:0 ≤ Real.cos (M.azimuth w)) (k:0 ≤ B) (b:target n M.body w ≤ B) :
    n*((exp (-w)).re-Real.exp (-v/n))*Real.cos (M.azimuth w) ≤
      v*Real.exp (v/2)*B+Real.exp ((v+n*w.re)*(1-1/n)/2)*
        ‖M.average.eval (exp (-w))-Q p F (exp (-w))‖:=by
  have w0:w ≠ 0:=by intro e;rw [e,Complex.zero_re] at hw; exact hw.false
  have np:=M.S.toInverse.pos
  have sp:=Real.sinh_pos_iff.mpr hw
  have r:(exp (-w)).re ≤ Real.exp (-w.re):=by
    simpa only [Complex.norm_exp,Complex.neg_re] using Complex.re_le_norm (exp (-w))
  apply transfer_cost np hw.le l k cp r
  rw [target,ite_eq_right w0,div_le_iff₀ (by positivity),M.split h,Complex.sub_re,M.real_debit] at b
  have e:=M.real_gain w
  unfold growth at e
  linarith
lemma cosine_bound {A:ℝ} (b:|M.β.arg| ≤ A)
    (w:ℂ) (hp:|w.im| ≤ π) (h:delta w 0 ≤ d) :
    1-(A+n*absangle d)^2/2 ≤ Real.cos (M.azimuth w):=by
  have t:=(phase_size n hp h M.β.arg).trans (add_le_add_left b _)
  apply le_trans _ Real.one_sub_sq_div_two_le_cos
  rw [azimuth]
  linarith [abs_sq t]
end Data
end Tang.Mirror
namespace Tang.Mirror
open Tang.GammaTest Tang.PairInterp
open scoped ComplexConjugate
open Complex (exp)
variable {n:ℕ} {p:ℂ[X]} {F g:ℂ → ℂ} {v B t r C E:ℝ} {w:ℂ}
lemma absorb {x y A R:ℝ} (cp:0 < C) (cl:C ≤ x) (e:0 ≤ E)
    (h:R*x ≤ A*(x*y)+E):R ≤ A*y+E/C:=by
  have xp:=cp.trans_le cl
  have l:=div_le_div_of_nonneg_left e cp cl
  refine le_trans ?_ (add_le_add_right l (A*y))
  apply le_of_mul_le_mul_right _ xp
  rw [add_mul,div_mul_cancel₀ _ xp.ne']
  linarith
namespace Data
variable (M:Data n p F g)
lemma projection_scaled (nz:Q p F w ≠ 0)
    (hp:0 < r) (h:r ≤ ‖p.eval 0‖)
    (k:excess r * ‖w‖ * M.reciprocals w ≤ t) (l:t < 1) :
    ‖M.average.eval w-Q p F w‖ ≤ ‖Q p F w‖ * allowance r t:=by
  have q:=excess_nn hp (h.trans M.S.toInverse.pUpper)
  have y:0 ≤ M.reciprocals w:=Finset.sum_nonneg fun _ _ => by positivity
  have g:0 ≤ excess r*‖w‖*M.reciprocals w:=by positivity
  have sp:=M.size_pos
  have u:M.size/(1+M.size) ≤ 1/(1+r):=by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith [M.normalized_size h]
  have b:=mul_le_mul u ((sub_le_sub_right (Real.exp_le_exp.mpr k) 1).trans (exp_le l))
      (sub_nonneg.mpr (Real.one_le_exp_iff.mpr g)) (by positivity)
  refine (M.projection nz hp h).trans (le_trans ?_
    (mul_le_mul_of_nonneg_left b (norm_nonneg (Q p F w))))
  exact le_of_eq (by ring)
lemma translate (h:Q p F (exp (-w)) = Path.t v) (hv:0 ≤ v) (hw:0 < w.re)
    (cp:0 < C) (ep:0 ≤ E) (bp:0 ≤ B)
    (error:‖M.average.eval (exp (-w))-Q p F (exp (-w))‖ ≤ Path.t v*E)
    (reading:n*w.re ≤ v → C ≤ Real.cos (M.azimuth w) ∧
      target n M.body w ≤ Real.cos (M.azimuth w)*B) :
    n*((exp (-w)).re-Path.slow n v) ≤ v*Real.exp (v/2)*B+Real.exp v*Path.t v*E/C:=by
  have np:=M.S.toInverse.pos
  have pos:=(Path.tMem hv).1
  rcases le_total (n*w.re) v with l|l
  · obtain ⟨co,b⟩:=reading l
    have cr:=cp.le.trans co
    refine absorb cp co (by positivity) ((M.physical h hw l cr (mul_nonneg cr bp) b).trans ?_)
    refine add_le_add_right ?_ _
    rw [mul_assoc (Real.exp v)]
    have k:(v+n*w.re)*(1-1/n)/2 ≤ v:=by
      have f:1-1/(n:ℝ) ≤ 1:=sub_le_self _ (by positivity)
      have d:0 ≤ v+n*w.re:=by positivity
      linarith [mul_le_mul_of_nonneg_left f d]
    exact mul_le_mul (Real.exp_le_exp.mpr k) error (norm_nonneg _) (Real.exp_pos _).le
  have r:(exp (-w)).re ≤ Path.slow n v:=by
    refine (Complex.re_le_norm _).trans ?_
    rw [Complex.norm_exp,Complex.neg_re,Path.slow,Real.exp_le_exp,neg_div,neg_le_neg_iff,
      div_le_iff₀ np,mul_comm]
    exact l
  exact (mul_nonpos_of_nonneg_of_nonpos np.le (sub_nonpos.mpr r)).trans (by positivity)
lemma displacement (hv:0 < v) (hw:0 < (logPoint p F v).re)
    (cp:0 < C) (ep:0 ≤ E) (bp:0 ≤ B)
    (error:‖M.average.eval (Path.z p F v)-Q p F (Path.z p F v)‖ ≤ Path.t v*E)
    (reading:n*(logPoint p F v).re ≤ v →
      C ≤ Real.cos (M.azimuth (logPoint p F v)) ∧
      target n M.body (logPoint p F v) ≤ Real.cos (M.azimuth (logPoint p F v))*B) :
    n*((Path.z p F v).re-Path.slow n v) ≤ v*Real.exp (v/2)*B+Real.exp v*Path.t v*E/C:=by
  rw [← log_eval M.S hv.le] at error ⊢
  exact M.translate (by rw [log_eval M.S hv.le];exact M.S.pathEq hv.le) hv.le hw cp ep bp error reading
end Data
end Tang.Mirror
end
section
namespace Tang.Mirror
open Tang.GammaTest Tang.PairInterp
open scoped ComplexConjugate
open Mellin
variable {n:ℕ} {p:ℂ[X]} {F g:ℂ → ℂ}
lemma initial_norm (g:ℂ → ℂ):‖initial g‖ = 1/‖g 0‖^2:=by
  rw [initial,norm_inv,norm_pow,one_div]
lemma root_nonzero (S:Spin n p F g):g 0 ≠ 0:=by
  have h:=S.rootD _ (mem_ball_self (x:=(0:ℂ)) one_pos)
  have n0:(n:ℂ) ≠ 0:=Nat.cast_ne_zero.mpr (by have:=S.high; omega)
  have nz:=S.toInverse.normalizedRegular _ (mem_ball_self (x:=(0:ℂ)) one_pos)
  intro e
  exact (h.trans_ne (mul_ne_zero (neg_ne_zero.mpr n0) nz)) (by rw [e]; norm_num)
lemma mass_up (a:8 ≤ n):π * mass (seed n) ≤ n+1.465:=by
  have nh:(8:ℝ) ≤ n:=by exact_mod_cast a
  have np:0 < (n:ℝ):=by linarith
  have h:=inv_pos.mpr np
  have e:(n:ℝ)⁻¹ ≤ 1/8:=by field_simp;linarith
  have b:=(Constants.model_envelope a).2
  have c:=(Constants.cos_decimal h e).2
  rw [← Constants.sigma_cos] at c
  have u:=mul_le_mul_of_nonneg_left c np.le
  rw [mul_sub,mul_one,mul_left_comm (n:ℝ) 1.22,
    show (n:ℝ)*((n:ℝ)⁻¹)^2 = (n:ℝ)⁻¹ by field_simp] at u
  rw [Hardy.modelEq a]
  rw [constantC] at b
  nlinarith
lemma ray_lower (S:Spin n p F g):(n:ℝ) ≤ lineSq g:=by
  have d:=S.ends
  have a:=Hardy.lineNN (oddPart g)
  refine (show (n:ℝ) ≤ lineSq (evenPart g) by linarith).trans ?_
  apply intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one S.hardy.even.radial S.hardy.radial
  intro x hx
  rw [Hardy.evenRay,Complex.norm_real,Real.norm_eq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) 2
lemma root_upper (S:Spin n p F g):‖g 0‖^2 < 1.1:=by
  have b:=Hilbert.sharpMinus S.hardy.analytic S.hardy.budget
  have l:=ray_lower S
  rw [lineSq] at l
  linarith [mass_up S.high,mul_lt_mul_of_pos_left S.better Real.pi_pos]
lemma initial_lower (S:Spin n p F g):0.90 ≤ ‖initial g‖:=by
  have p:=norm_pos_iff.mpr (root_nonzero S)
  rw [initial_norm,le_div_iff₀ (by positivity)]
  linarith [root_upper S]
end Tang.Mirror
namespace Tang.Mirror
open Tang.GammaTest Tang.PairInterp
open scoped ComplexConjugate
variable {n:ℕ} {p:ℂ[X]} {F g:ℂ → ℂ}
namespace Data
variable (M:Data n p F g)
noncomputable def derivativeProduct:=∏ i ∈ Finset.univ.erase M.A.j,(1-M.A.a i)
noncomputable def directionProduct:=∏ i ∈ Finset.univ.erase M.A.j,-M.A.a i
noncomputable def dist (i:Fin n):=‖F 0‖ * ‖1-M.A.a i‖
noncomputable def proximity:=∑ i ∈ Finset.univ.erase M.A.j,(M.dist i)⁻¹
noncomputable def relative:=initial g * conj M.β
lemma orientation:M.A.lead * M.directionProduct = -1:=by
  have h:=M.raw_zero
  rw [raw,eval_mul,eval_C,eval_prod] at h
  simp only [eval_sub,eval_X,eval_C,zero_sub] at h
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ M.A.j),M.A.root,neg_one_mul,mul_neg] at h
  rw [← neg_neg (M.A.lead * M.directionProduct)]
  exact congrArg Neg.neg h
lemma orient_unit:M.β * (∏ i ∈ Finset.univ.erase M.A.j,unit (-M.A.a i)) = conj M.β:=by
  have d:=M.orientation
  have e:=congrArg (‖·‖) d
  rw [norm_mul,norm_neg,norm_one] at e
  have v:M.β^2 * unit M.directionProduct = 1:=by
    rw [M.square,PairInterp.unit,div_mul_div_comm,neg_mul,d,neg_neg,← Complex.ofReal_mul,e,
      Complex.ofReal_one,div_one]
  have q:M.β*unit M.directionProduct = conj M.β:=by
    linear_combination (conj M.β)*v - M.β*unit M.directionProduct*M.beta_inv
  simpa only [directionProduct,PairInterp.unit,norm_prod,Complex.ofReal_prod,Finset.prod_div_distrib] using q
lemma derivative_prod :
    M.A.lead * M.derivativeProduct = -(n:ℂ)*initial g :=
  M.A.derivative_one.symm.trans M.signed_derivative
lemma relative_eq :
    M.relative = (M.size:ℂ)*M.β*M.derivativeProduct/n:=by
  have h:=M.derivative_prod
  rw [M.lead_eq] at h
  have np:(n:ℂ) ≠ 0:=Nat.cast_ne_zero.mpr (by have:=M.S.high;omega)
  rw [relative,eq_div_iff np]
  linear_combination (conj M.β)*h + M.size*M.derivativeProduct*M.beta_cube
lemma relative_norm:‖M.relative‖ = ‖initial g‖:=by
  rw [relative,norm_mul,RCLike.norm_conj,M.norm,mul_one]
lemma derivative_norm :
    M.size * ‖M.derivativeProduct‖ = n*‖initial g‖:=by
  have h:=congrArg (‖·‖) M.derivative_prod
  rw [norm_mul,norm_mul,norm_neg,Complex.norm_natCast] at h
  exact h
lemma separate {i:Fin n} (hi:i ∈ Finset.univ.erase M.A.j) :
    1-M.A.a i ≠ 0:=by
  have h:0 < ‖initial g‖:=by linarith [initial_lower M.S]
  have k:0 < ‖M.derivativeProduct‖ :=
    pos_of_mul_pos_right (M.derivative_norm.trans_gt (mul_pos M.S.toInverse.pos h)) M.size_pos.le
  exact Finset.prod_ne_zero_iff.mp (norm_pos_iff.mp k) _ hi
lemma dist_pos {i:Fin n} (hi:i ∈ Finset.univ.erase M.A.j):0 < M.dist i :=
  mul_pos (norm_pos_iff.mpr M.S.toInverse.centerPos) (norm_pos_iff.mpr (M.separate hi))
lemma dist_le (i:Fin n):M.dist i ≤ 2:=by
  have t:=mul_le_mul_of_nonneg_left (norm_sub_le (1:ℂ) (M.A.a i)) (norm_nonneg (F 0))
  rw [norm_one] at t
  unfold dist
  linarith [M.S.toInverse.leOne,M.upper i]
lemma dist_product :
    ‖F 0‖ * (∏ i ∈ Finset.univ.erase M.A.j,M.dist i) = n*‖p.eval 0‖*‖initial g‖:=by
  simp only [dist,Finset.prod_mul_distrib,Finset.prod_const,M.card,← norm_prod]
  rw [← mul_assoc,← pow_succ',Nat.sub_add_cancel (by have:=M.S.high;omega)]
  change ‖F 0‖^n * ‖M.derivativeProduct‖ = _
  have e:=M.size_eq
  rw [eq_div_iff M.orig_pos.ne'] at e
  rw [← e,mul_right_comm,M.derivative_norm]
  ring
end Data
end Tang.Mirror
namespace Tang.Mirror
open Tang.GammaTest Tang.PairInterp
open scoped ComplexConjugate
variable {n:ℕ} {p:ℂ[X]} {F g:ℂ → ℂ} {r G:ℝ}
noncomputable def ratioBound (n:ℕ) (r G:ℝ) :=
  min (((n:ℝ)-2)/2+2^(n-2)/(0.90*n*r)) (4*n*(n-1)*G/r)
namespace Data
variable (M:Data n p F g)
lemma proximity_product :
    M.proximity ≤ ((n:ℝ)-2)/2 + 2^(n-2)*‖F 0‖/(n*‖p.eval 0‖*‖initial g‖):=by
  have h:=sum_reciprocal _ M.dist M.plenty (by norm_num:(0:ℝ) < 2)
    (fun i hi => M.dist_pos hi) (fun i _ => M.dist_le i)
  rw [M.real_card,show (n:ℝ)-1-1 = n-2 by ring,M.card,Nat.sub_sub] at h
  refine h.trans_eq ?_
  rw [← M.dist_product,mul_comm ‖F 0‖,mul_div_mul_right _ _ (norm_ne_zero_iff.mpr M.S.toInverse.centerPos)]
lemma away {i:Fin n} (hi:i ∈ Finset.univ.erase M.A.j) :
    ‖deriv (phi p F) 0‖/4 ≤ ‖1-M.A.a i‖:=by
  have h:=Quarter.image M.S.toInverse.normalizedAnalytic M.S.normalizedInj
    (mem_ball_self (x:=(0:ℂ)) one_pos)
  rw [norm_zero,zero_pow (by decide:2 ≠ 0),sub_zero,one_mul,M.S.toInverse.zero] at h
  by_contra! bad
  obtain ⟨w,hw,e⟩:=h (show M.A.a i ∈ ball (1:ℂ) (‖deriv (phi p F) 0‖/4) by
    rw [mem_ball_iff_norm,norm_sub_rev]
    exact bad)
  have z:=M.S.toInverse.normalizedEq (ball_subset_closedBall hw)
  rw [e,M.A.form,Finset.prod_eq_zero (Finset.mem_univ i) (by rw [sub_self]),mul_zero] at z
  rw [← z,M.S.toInverse.zero] at e
  exact M.separate hi (sub_eq_zero.mpr e)
lemma koebe_term {i:Fin n} (hi:i ∈ Finset.univ.erase M.A.j) :
    (M.dist i)⁻¹ ≤ 4*n*‖initial g‖/‖F 0‖:=by
  have fp:=norm_pos_iff.mpr M.S.toInverse.centerPos
  have gp:=norm_pos_iff.mpr (root_nonzero M.S)
  have np:=M.S.toInverse.pos
  have h:=congrArg (‖·‖) (M.S.rootD _ (mem_ball_self (x:=(0:ℂ)) one_pos))
  rw [norm_pow,norm_mul,norm_neg,Complex.norm_natCast] at h
  have a:‖g 0‖^2/n/4 ≤ ‖1-M.A.a i‖:=by
    rw [h,mul_div_cancel_left₀ _ np.ne']
    exact M.away hi
  rw [dist,← one_div]
  refine (one_div_le_one_div_of_le (by positivity)
    (mul_le_mul_of_nonneg_left a fp.le)).trans_eq ?_
  rw [initial_norm]
  field_simp
lemma proximity_koebe :
    M.proximity ≤ 4*n*(n-1)*‖initial g‖/‖F 0‖:=by
  refine (Finset.sum_le_sum (fun i hi => M.koebe_term hi)).trans_eq ?_
  rw [Finset.sum_const,nsmul_eq_mul,M.real_card]
  ring
lemma ratio_bound (hp:0 < r) (hr:r ≤ ‖p.eval 0‖) (hG:‖initial g‖ ≤ G) :
    M.proximity ≤ ratioBound n r G:=by
  have np:=M.S.toInverse.pos
  have nr:=M.S.toInverse.nr
  have pn:(0:ℝ) ≤ n-1:=by linarith
  have gp:=initial_lower M.S
  have g0:0 ≤ G:=(norm_nonneg _).trans hG
  apply le_min
  · refine M.proximity_product.trans (add_le_add_right ?_ _)
    exact div_le_div₀ (by positivity) (mul_le_of_le_one_right (by positivity) M.S.toInverse.leOne)
      (by positivity) (by
        rw [mul_comm (0.90:ℝ),mul_right_comm (n:ℝ) _ r]
        exact mul_le_mul (mul_le_mul_of_nonneg_left hr np.le) gp (by norm_num)
          (by positivity))
  refine M.proximity_koebe.trans ?_
  exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hG (by positivity))
    hp (hr.trans M.S.toInverse.leRoot)
end Data
end Tang.Mirror
namespace Tang.Mirror
open Tang.GammaTest Tang.PairInterp
open scoped ComplexConjugate
variable {n:ℕ} {p:ℂ[X]} {F g:ℂ → ℂ} {a:ℂ}
noncomputable def offset (a:ℂ) :=
  (1-a) / (PairInterp.unit (-a)*conj (1-a))
lemma offset_den (ha:a ≠ 0) :
    ‖PairInterp.unit (-a)*conj (1-a)‖ = ‖1-a‖:=by
  rw [norm_mul,unit_norm (neg_ne_zero.mpr ha),one_mul,RCLike.norm_conj]
lemma offset_nz (ha:a ≠ 0) (h:1-a ≠ 0) :
    PairInterp.unit (-a)*conj (1-a) ≠ 0 :=
  norm_ne_zero_iff.mp ((offset_den ha).trans_ne (norm_ne_zero_iff.mpr h))
lemma offset_norm (ha:a ≠ 0) (h:1-a ≠ 0):‖offset a‖ = 1:=by
  rw [offset,norm_div,offset_den ha,div_self (norm_ne_zero_iff.mpr h)]
lemma offset_shift (ha:a ≠ 0) :
    1-a-PairInterp.unit (-a)*conj (1-a) =
      ((1-‖a‖:ℝ):ℂ)*(1-PairInterp.unit (-a)):=by
  have e:=unit_restore (-a)
  rw [norm_neg] at e
  have m:PairInterp.unit (-a)*conj a = -(‖a‖:ℂ):=by
    have ne:=Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr ha)
    rw [PairInterp.unit,norm_neg,div_mul_eq_mul_div,neg_mul,Complex.mul_conj,← Complex.sq_norm,
      Complex.ofReal_pow]
    field_simp
  rw [map_sub,map_one,Complex.ofReal_sub,Complex.ofReal_one]
  linear_combination m - e
lemma offset_error (ha:a ≠ 0) (h:1-a ≠ 0) :
    ‖offset a-1‖ ≤ 2*|1-‖a‖|/‖1-a‖:=by
  have u:=norm_sub_le (1:ℂ) (PairInterp.unit (-a))
  rw [norm_one,unit_norm (neg_ne_zero.mpr ha)] at u
  rw [offset,div_sub_one (offset_nz ha h),norm_div,offset_den ha,offset_shift ha,
    norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_comm 2]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (by linarith:‖1-PairInterp.unit (-a)‖ ≤ 2) (abs_nonneg _)) (norm_nonneg _)
namespace Data
variable (M:Data n p F g)
noncomputable def turn:=∏ i ∈ Finset.univ.erase M.A.j,offset (M.A.a i)
lemma turn_identity :
    M.turn * conj M.β * conj M.derivativeProduct = M.β*M.derivativeProduct:=by
  have h:M.turn *
      ((∏ i ∈ Finset.univ.erase M.A.j,PairInterp.unit (-M.A.a i))*conj M.derivativeProduct) =
        M.derivativeProduct:=by
    rw [turn,derivativeProduct,map_prod,← Finset.prod_mul_distrib,← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i hi => ?_
    exact div_mul_cancel₀ _ (offset_nz (M.root_ne i) (M.separate hi))
  rw [← M.orient_unit]
  linear_combination M.β*h
lemma turn_relative :
    M.turn * conj M.relative = M.relative:=by
  rw [M.relative_eq,map_div₀,map_mul,map_mul,Complex.conj_ofReal,map_natCast]
  linear_combination (M.size:ℂ)/n * M.turn_identity
lemma turn_norm:‖M.turn‖ = 1:=by
  rw [turn,norm_prod]
  exact Finset.prod_eq_one fun i hi => offset_norm (M.root_ne _) (M.separate hi)
lemma original_lower (i:Fin n):‖p.eval 0‖ ≤ ‖M.A.a i‖*‖F 0‖:=by
  have h:Q p F (M.A.a i) = 0:=by
    rw [M.A.form,Finset.prod_eq_zero (Finset.mem_univ i) (by rw [sub_self]),mul_zero]
  rw [Q,div_eq_zero_iff] at h
  have e:=h.resolve_right M.S.toInverse.atZero
  obtain ⟨v,b,k⟩:=factors M.S.good M.S.deg
  have evalk (w:ℂ):p.eval w = ∏ i,(w-v i):=by rw [k,eval_prod];simp
  rw [evalk,Finset.prod_eq_zero_iff] at e
  obtain ⟨j,_,hj⟩:=e
  rw [sub_eq_zero] at hj
  rw [mul_comm,← norm_mul,hj,evalk,← Finset.mul_prod_erase _ _ (Finset.mem_univ j),
    norm_mul,zero_sub,norm_neg]
  apply mul_le_of_le_one_right (norm_nonneg _)
  rw [norm_prod]
  exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun l _ => by simpa using b l)
lemma turn_index {i:Fin n} (hi:i ∈ Finset.univ.erase M.A.j) :
    ‖offset (M.A.a i)-1‖ ≤ 2*(1-‖p.eval 0‖)*(M.dist i)⁻¹:=by
  have fp:=norm_pos_iff.mpr M.S.toInverse.centerPos
  have h:|1-‖M.A.a i‖| *‖F 0‖ ≤ 1-‖p.eval 0‖:=by
    have a:|1-‖M.A.a i‖| *‖F 0‖ = |(1-‖M.A.a i‖)*‖F 0‖|:=by rw [abs_mul,abs_of_pos fp]
    rw [a,abs_le]
    have r:=M.S.toInverse.leRoot
    have t:=M.original_lower i
    constructor <;> linarith [M.upper i,M.S.toInverse.leOne]
  refine (offset_error (M.root_ne i) (M.separate hi)).trans ?_
  rw [dist,← div_eq_mul_inv,div_mul_eq_div_div]
  apply div_le_div_of_nonneg_right _ (norm_nonneg _)
  rw [le_div_iff₀ fp]
  linarith
end Data
end Tang.Mirror
namespace Tang.Mirror
open Tang.GammaTest Tang.PairInterp
open scoped ComplexConjugate
variable {n:ℕ} {p:ℂ[X]} {F g:ℂ → ℂ} {r G t:ℝ}
noncomputable def errorSine (n:ℕ) (r G:ℝ):=(1-r) * ratioBound n r G
noncomputable def correctionAngle (t:ℝ):=t/Real.sqrt (1-t^2)
namespace Data
variable (M:Data n p F g)
lemma turn_bound :
    ‖M.turn-1‖ ≤ 2*(1-‖p.eval 0‖)*M.proximity:=by
  have h:=unit_near (fun i => offset (M.A.a i)) (Finset.univ.erase M.A.j)
  have e:PairInterp.unit M.turn = M.turn:=by
    rw [PairInterp.unit,M.turn_norm,Complex.ofReal_one,div_one]
  rw [← turn,e] at h
  rw [proximity,Finset.mul_sum]
  refine h.trans (Finset.sum_le_sum fun i hi => ?_)
  rw [PairInterp.unit,offset_norm (M.root_ne i) (M.separate hi),Complex.ofReal_one,div_one]
  exact M.turn_index hi
lemma relative_sine :
    |M.relative.im| ≤ (1-‖p.eval 0‖)*M.proximity*‖initial g‖:=by
  have e:(M.turn-1)*conj M.relative = M.relative-conj M.relative:=by
    rw [sub_mul,M.turn_relative,one_mul]
  have b:=congrArg (‖·‖) e
  rw [norm_mul,RCLike.norm_conj,M.relative_norm,Complex.sub_conj,norm_mul,
    Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_mul,
    abs_of_pos (by norm_num:(0:ℝ) < 2)] at b
  linarith [mul_le_mul_of_nonneg_right M.turn_bound (norm_nonneg (initial g))]
lemma relative_limit (hp:0 < r) (hr:r ≤ ‖p.eval 0‖) (hG:‖initial g‖ ≤ G) :
    |M.relative.im| ≤ errorSine n r G*‖M.relative‖:=by
  rw [errorSine,M.relative_norm]
  have m:0 ≤ M.proximity:=Finset.sum_nonneg fun i hi => inv_nonneg.mpr (M.dist_pos hi).le
  exact M.relative_sine.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul (sub_le_sub_left hr _) (M.ratio_bound hp hr hG) m
      (sub_nonneg.mpr (hr.trans M.S.toInverse.pUpper))) (norm_nonneg _))
lemma relative_pos:0 < ‖M.relative‖:=by
  rw [M.relative_norm]
  linarith [initial_lower M.S]
lemma relative_control (s:|M.relative.im| ≤ t*‖M.relative‖) (l:t < 1) :
    0 < M.relative.re ∧ |M.relative.im|/M.relative.re ≤ correctionAngle t:=by
  have p:=M.relative_pos
  have tp:=nonneg_of_mul_nonneg_left ((abs_nonneg _).trans s) p
  have e:M.relative.re^2 + M.relative.im^2 = ‖M.relative‖^2:=by
    rw [Complex.sq_norm,Complex.normSq_apply];ring
  have k:=abs_sq s
  rw [mul_pow] at k
  have b:0 < 1-t^2:=by nlinarith
  have q:=Real.sqrt_pos_of_pos b
  have w:Real.sqrt (1-t^2)*‖M.relative‖ ≤ M.relative.re:=by
    apply le_of_pow_le_pow_left₀ (by decide:2 ≠ 0) (show 0 ≤ M.relative.re from M.facing)
    rw [mul_pow,Real.sq_sqrt b.le]
    linarith
  have z:=mul_pos q p
  refine ⟨z.trans_le w,(div_le_div₀ (by positivity) s z w).trans_eq ?_⟩
  rw [correctionAngle,mul_div_mul_right _ _ p.ne']
end Data
end Tang.Mirror
namespace Tang.Mirror
open Tang.GammaTest Tang.PairInterp
open scoped ComplexConjugate
variable {n:ℕ} {p:ℂ[X]} {F g:ℂ → ℂ} {t s δ:ℝ}
lemma polar_limit {z:ℂ} {θ:ℝ} (h:Polar z θ) (nz:z ≠ 0) :
    |z.arg| ≤ |θ|:=by
  rcases lt_or_ge |θ| π with l|l
  · have v:=abs_lt.mp l
    have e:=Complex.arg_mul_cos_add_sin_mul_I (norm_pos_iff.mpr nz)
      (show θ ∈ Ioc (-π) π from ⟨v.1,v.2.le⟩)
    rw [← Complex.exp_mul_I,h] at e
    rw [e]
  exact (abs_le.mpr ⟨(Complex.neg_pi_lt_arg z).le,Complex.arg_le_pi z⟩).trans l
lemma square_angle (S:Spin n p F g)
    (h:‖initial g‖*(g 0).im^2 ≤ s) (l:s < 1) :
    |(initial g).arg| ≤ 2*Real.sqrt (s/(1-s)):=by
  have p:=norm_pos_iff.mpr (root_nonzero S)
  rw [initial_norm,div_mul_eq_mul_div,one_mul,div_le_iff₀ (by positivity),
    Complex.sq_norm,Complex.normSq_apply] at h
  have x:0 < (g 0).re:=by
    refine S.initial.lt_of_ne fun e => ?_
    have a:0 < ‖g 0‖^2:=by positivity
    rw [Complex.sq_norm,Complex.normSq_apply] at a
    rw [← e] at h a
    nlinarith
  have b:|(g 0).arg| ≤ Real.sqrt (s/(1-s)):=by
    refine (arg_bound x).trans (Real.le_sqrt_of_sq_le ?_)
    rw [div_pow,sq_abs,div_le_div_iff₀ (by positivity) (sub_pos.mpr l)]
    linarith
  have q:=(polar_arg (g 0)).mul (polar_arg (g 0))
  rw [initial,Complex.abs_arg_inv,sq]
  refine (polar_limit q (mul_ne_zero (root_nonzero S) (root_nonzero S))).trans ?_
  linarith [abs_add_le (g 0).arg (g 0).arg]
namespace Data
variable (M:Data n p F g)
lemma beta_angle (k:|M.relative.im| ≤ t*‖M.relative‖) (l:t < 1)
    (h:‖initial g‖*(g 0).im^2 ≤ s) (hs:s < 1) :
    |M.β.arg| ≤ 2*Real.sqrt (s/(1-s)) + correctionAngle t:=by
  have e:initial g/M.relative = M.β:=by
    rw [div_eq_iff (norm_pos_iff.mp M.relative_pos),relative,mul_left_comm,M.beta_inv,mul_one]
  have b:=(polar_arg (initial g)).div (polar_arg M.relative)
  rw [e] at b
  have v:=M.relative_control k l
  refine (polar_limit b M.beta_ne).trans ((abs_sub _ _).trans ?_)
  exact add_le_add (square_angle M.S h hs) ((arg_bound v.1).trans v.2)
lemma alignment (k:|M.relative.im| ≤ t*‖M.relative‖) (l:t < 1)
    (d:correctionAngle t ≤ δ) :
    ‖initial g‖*(1-δ^2/2) ≤ M.relative.re:=by
  have v:=M.relative_control k l
  have w:=((arg_bound v.1).trans v.2).trans d
  have h:1-δ^2/2 ≤ Real.cos M.relative.arg:=by
    apply le_trans _ Real.one_sub_sq_div_two_le_cos
    linarith [abs_sq w]
  have a:=mul_le_mul_of_nonneg_left h (norm_nonneg M.relative)
  rwa [Complex.norm_mul_cos_arg,M.relative_norm] at a
lemma phase_distance (k:|M.relative.im| ≤ t*‖M.relative‖) (l:t < 1)
    (d:correctionAngle t ≤ δ) :
    ‖initial g - ‖initial g‖ * M.β‖ ≤ ‖initial g‖*δ:=by
  have v:=M.relative_control k l
  have b:=(unit_single v.1).trans (v.2.trans d)
  have e:(‖M.relative‖:ℂ)*(PairInterp.unit M.relative-1)*M.β =
      initial g - ‖initial g‖ * M.β:=by
    rw [mul_sub,unit_restore,mul_one,sub_mul,M.relative_norm,relative,mul_assoc,
      mul_comm (conj M.β),M.beta_inv,mul_one]
  rw [← e,norm_mul,M.norm,mul_one,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (norm_nonneg _),M.relative_norm]
  exact mul_le_mul_of_nonneg_left b (norm_nonneg _)
end Data
end Tang.Mirror
namespace Tang.Mirror
open Tang.GammaTest Tang.PairInterp
open scoped ComplexConjugate
variable {n:ℕ} {p:ℂ[X]} {F g:ℂ → ℂ} {r G t s δ B:ℝ}
noncomputable def discount (r δ:ℝ):=2*(1-δ^2/2)/(1+1/r)
lemma initial_real (S:Spin n p F g) :
    (initial g).re = ‖initial g‖*(2*‖initial g‖*(g 0).re^2-1):=by
  have gp:=norm_pos_iff.mpr (root_nonzero S)
  have h:‖initial g‖*‖g 0‖^2 = 1:=by
    rw [initial_norm,one_div,inv_mul_cancel₀ (by positivity)]
  have e:initial g = conj (g 0^2) * (‖initial g‖^2:ℂ):=by
    rw [initial_norm,initial,Complex.inv_def,← Complex.sq_norm,norm_pow,
      Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_inv]
    simp only [Complex.ofReal_pow]
    ring
  have v:=congrArg Complex.re e
  rw [← Complex.ofReal_pow,Complex.re_mul_ofReal,Complex.conj_re,sq (g 0),Complex.mul_re] at v
  rw [Complex.sq_norm,Complex.normSq_apply] at h
  linear_combination v - ‖initial g‖*h
lemma update_scalar {R k x y:ℝ}
    (rg:0.90 ≤ R) (kp:0 < k) (dp:0 ≤ δ) (yl:y ≤ 1) (bl:B ≤ 1)
    (l:R*k ≤ B+y) (m:y-δ ≤ 2*R*x-1) :
    R ≤ (1+B)/k ∧ k/(1+B)-0.56*δ ≤ x:=by
  have rp:0 < R:=by linarith
  have p:0 < 1+B:=by linarith [mul_pos rp kp]
  have w:2*(B+y) ≤ (1+B)*(1+y):=by
    nlinarith [mul_nonneg (sub_nonneg.mpr yl) (sub_nonneg.mpr bl)]
  have e:2*R*(k/(1+B)) ≤ 2*R*x+δ:=by
    rw [← mul_div_assoc,div_le_iff₀ p]
    linarith [mul_le_mul_of_nonneg_left m p.le]
  constructor
  · rw [le_div_iff₀ kp]
    linarith
  apply le_of_mul_le_mul_left _ (by positivity:0 < 2*R)
  rw [mul_sub]
  nlinarith
namespace Data
variable (M:Data n p F g)
lemma phase_price (hp:0 < r) (hr:r ≤ ‖p.eval 0‖)
    (k:|M.relative.im| ≤ t*‖M.relative‖) (l:t < 1)
    (d:correctionAngle t ≤ δ) (b:target n M.body 0 ≤ B) :
    ‖initial g‖*discount r δ ≤ B+M.β.re:=by
  have low:M.size ≤ 1/r:=(le_div_iff₀ hp).mpr (M.normalized_size hr)
  have p:=(M.relative_control k l).1
  have u:=M.alignment k l d
  rw [M.price_zero] at b
  have a:2*M.relative.re/(1+M.size) ≤ B+M.β.re:=sub_le_iff_le_add.mp b
  rw [discount,← mul_div_assoc]
  have sp:=M.size_pos
  exact (div_le_div₀ (by positivity) (by linarith) (by positivity)
    (add_le_add_right low (1:ℝ))).trans a
lemma phase_change (k:|M.relative.im| ≤ t*‖M.relative‖) (l:t < 1)
    (d:correctionAngle t ≤ δ) :
    M.β.re-δ ≤ 2*‖initial g‖*(g 0).re^2-1:=by
  have h:=M.phase_distance k l d
  have v:=((neg_le_abs _).trans (Complex.abs_re_le_norm _)).trans h
  rw [Complex.sub_re,Complex.re_ofReal_mul,initial_real M.S] at v
  apply le_of_mul_le_mul_left _ (by linarith [initial_lower M.S]:0 < ‖initial g‖)
  linarith
theorem update (hp:0 < r) (hr:r ≤ ‖p.eval 0‖) (hG:‖initial g‖ ≤ G)
    (l:errorSine n r G < 1) (d:correctionAngle (errorSine n r G) ≤ δ)
    (pr:0 < discount r δ) (b:target n M.body 0 ≤ B) (bl:B ≤ 1) :
    ‖initial g‖ ≤ (1+B)/discount r δ ∧ discount r δ/(1+B)-0.56*δ ≤ (g 0).re^2:=by
  have m:=M.relative_limit hp hr hG
  have v:=M.relative_control m l
  have dp:=(div_nonneg (abs_nonneg _) v.1.le).trans (v.2.trans d)
  exact update_scalar (initial_lower M.S) pr dp ((Complex.re_le_norm M.β).trans_eq M.norm) bl
    (M.phase_price hp hr m l d b) (M.phase_change m l d)
theorem tilt_price (hp:0 < r) (hr:r ≤ ‖p.eval 0‖) (hG:‖initial g‖ ≤ G)
    (l:errorSine n r G < 1) (d:correctionAngle (errorSine n r G) ≤ δ)
    (u:G*(g 0).im^2 ≤ s) (hs:s < 1) :
    |M.β.arg| ≤ 2*Real.sqrt (s/(1-s)) + δ :=
  (M.beta_angle (M.relative_limit hp hr hG) l
    ((mul_le_mul_of_nonneg_right hG (sq_nonneg _)).trans u) hs).trans (add_le_add_right d _)
end Data
end Tang.Mirror
end
section
namespace Tang.ArcError
open Tang.Mirror Tang.Path Tang.Mellin
open scoped ComplexConjugate
variable {n:ℕ} {p:ℂ[X]} {F g:ℂ → ℂ} {v q:ℝ}
lemma exp_one:Real.exp (-1) ≤ 0.368:=by
  rw [Real.exp_neg,← one_div,div_le_iff₀ (Real.exp_pos _)]
  linarith [Real.exp_one_gt_d9]
lemma time_small (hv:0 ≤ v) (lv:v ≤ 1):v ≤ 1.59*t v:=by
  have l:=convexOn_exp.2 (mem_univ (-1:ℝ)) (mem_univ (0:ℝ)) hv
    (sub_nonneg.mpr lv) (by ring)
  simp only [smul_eq_mul,mul_neg_one,mul_zero,add_zero,Real.exp_zero,mul_one] at l
  rw [t]
  linarith [mul_le_mul_of_nonneg_left exp_one hv]
lemma time_large (hv:1 ≤ v):1 ≤ 1.59*t v:=by
  rw [t]
  linarith [Real.exp_le_exp.mpr (neg_le_neg hv),exp_one]
lemma slow_lower (n:ℕ) (v:ℝ):1-v/n ≤ slow n v:=by
  rw [slow,neg_div]
  linarith [Real.add_one_le_exp (-(v/n))]
lemma slow_shield (h:(8:ℝ) ≤ n) (hv:0 ≤ v) (lv:v ≤ 1) :
    1 ≤ (1+t v)*slow n v:=by
  have s:v/n ≤ v/8:=div_le_div_of_nonneg_left hv (by norm_num) h
  have a:=time_small hv lv
  have q:1+v/2 ≤ 1+t v:=by linarith
  have b:1-v/8 ≤ slow n v:=le_trans (sub_le_sub_left s 1) (slow_lower _ _)
  exact (show 1 ≤ (1+v/2)*(1-v/8) by nlinarith).trans
    (mul_le_mul q b (by linarith) (by linarith))
lemma drift_imaginary (S:Spin n p F g) (hv:0 ≤ v) (lv:v ≤ 1) :
    π * y n g v ^ 2 ≤ angular n g:=by
  have h:=S.hardy.odd.angleEval _ (mem_ball_zero_iff.mp (tDisk hv))
  rw [Complex.norm_real,Real.norm_eq_abs,sq_abs,
    show 1-t v^2 = (1+t v)*Real.exp (-v) by unfold t;ring,mul_assoc,← (yy n g).norm,← mul_assoc] at h
  have b:=le_mul_of_one_le_left (sq_nonneg (y n g v)) (slow_shield S.toInverse.nr hv lv)
  rw [angular]
  exact (mul_le_mul_of_nonneg_left (b.trans h) Real.pi_pos.le).trans
    (le_add_of_nonneg_right (mul_nonneg (sig S.high).le (Hardy.lineNN _)))
lemma odd_zero (S:Spin n p F g) :
    (3+sigma n)*(g 0).im^2 ≤ angular n g:=by
  have p:=S.hardy.odd
  have h:=p.angleEval 0 (by simp)
  have a:=Hilbert.sharpPlus p.analytic p.budget
  have eq:‖oddPart g 0‖^2 = (g 0).im^2:=by
    have e:=Hardy.oddRay g 0
    rw [Complex.ofReal_zero] at e
    rw [e,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  rw [eq,norm_zero,zero_pow (by decide:2 ≠ 0),sub_zero,one_mul] at h
  rw [eq] at a
  have b:3*(g 0).im^2 ≤ π * mass (oddPart g) :=
    mul_le_mul (by linarith [Real.pi_gt_d4]) h (sq_nonneg _) Real.pi_pos.le
  have sn:0 ≤ 1-sigma n:=sub_nonneg.mpr (Real.sin_le_one _)
  have s:0 ≤ sigma n:=(sig S.high).le
  rw [angular,lineSq]
  linarith [mul_le_mul_of_nonneg_left b sn,mul_le_mul_of_nonneg_left a s]
lemma total_odd (S:Spin n p F g) (h:angular n g ≤ q) :
    2*lineSq (oddPart g) ≤ 2*q/(1+sigma n):=by
  have b:=Hilbert.sharpMinus S.hardy.odd.analytic S.hardy.odd.budget
  rw [angular,lineSq] at h
  have s:0 ≤ sigma n:=(sig S.high).le
  rw [lineSq,le_div_iff₀ (by positivity:0 < 1+sigma n)]
  linarith [sq_nonneg ‖oddPart g 0‖]
end Tang.ArcError
namespace Tang.ArcError
open Tang.Mirror Tang.Path Tang.Mellin
open scoped ComplexConjugate
noncomputable def start (n:ℕ) (A J:ℝ):=(1-1/(2*n))*(A^2-J)
noncomputable def peak (U J:ℝ):=U^2+J
noncomputable def gap (n:ℕ) (Q x:ℝ):=x-(x+Q)^2/(2*n)
noncomputable def late (n:ℕ) (A J Q:ℝ) :=
  min (gap n Q (start n A J-Q/2)) (gap n Q (n+Q/2))
noncomputable def xi (n:ℕ) (w:ℂ):=(n:ℝ)*(1-w.re)
noncomputable def span (n:ℕ) (w:ℂ):=(n:ℝ)*‖1-w‖
noncomputable def depth (n:ℕ) (w:ℂ):=(n:ℝ)*(1-‖w‖)
structure Conditions (n:ℕ) (g:ℂ → ℂ) (A U J Q r:ℝ):Prop where
  lower:∀ t ∈ Icc (0:ℝ) 1,A ≤ x n g t
  upper:∀ t ∈ Icc (0:ℝ) 1,x n g t ≤ U
  imag:∀ t ∈ Icc (0:ℝ) 1,y n g t ^ 2 ≤ J
  total:2*lineSq (oddPart g) ≤ Q
  pos:0 < A
  peak_bound:peak U J+2*J < n
  early_bound:(start n A J+2*J)^2/(2*n) < start n A J
  late_bound:n*(1-r) < late n A J Q
structure Test (n:ℕ) (p:ℂ[X]) (F g:ℂ → ℂ)
    (lo U J Q r:ℝ) extends Tang.Mirror.Data n p F g where
  valid:Conditions n g lo U J Q r
  rp:0 < r
  hr:r ≤ ‖p.eval 0‖
variable {n:ℕ} {p:ℂ[X]} {F g:ℂ → ℂ} {v q A U J Q r:ℝ}
lemma prepare (S:Spin n p F g)
    (a:∀ t ∈ Icc (0:ℝ) 1,A ≤ x n g t)
    (b:∀ t ∈ Icc (0:ℝ) 1,x n g t ≤ U)
    (qg:angular n g ≤ q)
    (j:q/π ≤ J)
    (y:2*q/(1+sigma n) ≤ Q)
    (ap:0 < A)
    (pk:peak U J+2*J < n)
    (eb:(start n A J+2*J)^2/(2*n) < start n A J)
    (lb:n*(1-r) < late n A J Q) :
    Conditions n g A U J Q r:=by
  refine ⟨a,b,?_,(total_odd S qg).trans y,ap,pk,eb,lb⟩
  intro t ht
  apply le_trans _ j
  rw [le_div_iff₀ Real.pi_pos,mul_comm]
  exact (drift_imaginary S ht.1 ht.2).trans qg
namespace Test
variable (T:Test n p F g A U J Q r)
include T
lemma np:0 < (n:ℝ):=T.S.toInverse.pos
lemma nh:(8:ℝ) ≤ n:=T.S.toInverse.nr
lemma rmax:r ≤ 1:=T.hr.trans T.S.toInverse.pUpper
lemma nnJ:0 ≤ J:=(sq_nonneg _).trans (T.valid.imag _ (left_mem_Icc.mpr zero_le_one))
lemma nnQ:0 ≤ Q:=(mul_nonneg (by norm_num:(0:ℝ) ≤ 2)
  (Hardy.lineNN _)).trans T.valid.total
lemma positive:0 < start n A J :=
  (div_nonneg (sq_nonneg _) (by positivity:(0:ℝ) ≤ 2*n)).trans_lt T.valid.early_bound
lemma speed_pos:0 < A^2-J:=by
  have p:1/(2*(n:ℝ)) < 1:=(div_lt_one (by linarith [T.nh])).mpr (by linarith [T.nh])
  exact pos_of_mul_pos_right T.positive (sub_nonneg.mpr p.le)
lemma late_pos:0 < late n A J Q :=
  (mul_nonneg T.np.le (sub_nonneg.mpr T.rmax)).trans_lt T.valid.late_bound
lemma xpay {a b:ℝ} (h:0 ≤ a) (l:a ≤ b) :
    IntervalIntegrable (fun v => slow n v * x n g v ^ 2) volume a b :=
  payInt h l (Complex.continuous_re.comp_continuousOn (driftC T.S.hardy _)) _
lemma ypay {a b:ℝ} (h:0 ≤ a) (l:a ≤ b) :
    IntervalIntegrable (fun v => slow n v * y n g v ^ 2) volume a b :=
  payInt h l (Complex.continuous_im.comp_continuousOn (driftC T.S.hardy _)) _
end Test
end Tang.ArcError
namespace Tang.ArcError
open Tang.Mirror Tang.Path Tang.Mellin
open scoped ComplexConjugate
variable {n:ℕ} {p:ℂ[X]} {F g:ℂ → ℂ} {v q A U J Q r:ℝ}
lemma integral_slow (np:0 < (n:ℝ)) (hv:0 ≤ v) (hu:v ≤ 1) :
    (1-1/(2*n))*v ≤ ∫ t in (0:ℝ)..v,slow n t:=by
  have c:IntervalIntegrable (fun t:ℝ => t/(n:ℝ)) volume 0 v :=
    (continuous_id.div_const _).intervalIntegrable _ _
  have a:IntervalIntegrable (fun t:ℝ => 1-t/(n:ℝ)) volume 0 v :=
    intervalIntegrable_const.sub c
  have b:IntervalIntegrable (slow n) volume 0 v :=
    (show Continuous (slow n) by unfold slow; fun_prop).intervalIntegrable _ _
  refine le_trans ?_ (intervalIntegral.integral_mono_on_of_le_Ioo hv a b (fun t _ => slow_lower n t))
  rw [intervalIntegral.integral_sub intervalIntegrable_const c,intervalIntegral.integral_const,
    intervalIntegral.integral_div,integral_id,smul_eq_mul]
  field_simp
  nlinarith
lemma slow_unit {v:ℝ} (n:ℕ) (h:0 ≤ v):slow n v ≤ 1:=by
  rw [slow,Real.exp_le_one_iff]
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr h) (Nat.cast_nonneg _)
namespace Test
variable (T:Test n p F g A U J Q r)
include T
lemma speed_pay (hv:0 ≤ v) (hu:v ≤ 1) :
    pay n (x n g) 0 v + pay n (y n g) 0 v ≤ peak U J*v:=by
  have e:peak U J*v = ∫ _ in (0:ℝ)..v,peak U J:=by
    rw [intervalIntegral.integral_const,smul_eq_mul,sub_zero,mul_comm]
  rw [e,pay,pay,← intervalIntegral.integral_add (T.xpay le_rfl hv) (T.ypay le_rfl hv)]
  apply intervalIntegral.integral_mono_on_of_le_Ioo hv
    ((T.xpay le_rfl hv).add (T.ypay le_rfl hv)) intervalIntegrable_const
  intro t ht
  have h:t ∈ Icc (0:ℝ) 1:=⟨ht.1.le,ht.2.le.trans hu⟩
  have k:=T.valid.lower _ h
  have w:=pow_le_pow_left₀ (T.valid.pos.le.trans k) (T.valid.upper _ h) 2
  rw [← mul_add]
  exact (mul_le_of_le_one_left (by positivity) (slow_unit n ht.1.le)).trans
    (add_le_add w (T.valid.imag _ h))
lemma imag_pay (hv:0 ≤ v) (hu:v ≤ 1) :
    pay n (y n g) 0 v ≤ J*v:=by
  have e:J*v = ∫ _ in (0:ℝ)..v,J:=by
    rw [intervalIntegral.integral_const,smul_eq_mul,sub_zero,mul_comm]
  rw [e,pay]
  apply intervalIntegral.integral_mono_on_of_le_Ioo hv
    (T.ypay le_rfl hv) intervalIntegrable_const
  intro t ht
  exact (mul_le_of_le_one_left (sq_nonneg _) (slow_unit n ht.1.le)).trans
    (T.valid.imag _ ⟨ht.1.le,ht.2.le.trans hu⟩)
lemma ascent (hv:0 ≤ v) (hu:v ≤ 1) :
    start n A J*v ≤ xi n (z p F v):=by
  have a:=integral_slow T.np hv hu
  have b:=mul_le_mul_of_nonneg_right a T.speed_pos.le
  rw [← intervalIntegral.integral_mul_const,mul_right_comm] at b
  rw [xi,T.S.location hv,pay,pay,← intervalIntegral.integral_sub (T.xpay le_rfl hv) (T.ypay le_rfl hv)]
  apply b.trans
  have c:IntervalIntegrable (fun t => slow n t*(A^2-J)) volume 0 v :=
    (show Continuous (fun t => slow n t*(A^2-J)) by unfold slow; fun_prop).intervalIntegrable _ _
  apply intervalIntegral.integral_mono_on_of_le_Ioo hv c
    ((T.xpay le_rfl hv).sub (T.ypay le_rfl hv))
  intro t ht
  have h:t ∈ Icc (0:ℝ) 1:=⟨ht.1.le,ht.2.le.trans hu⟩
  rw [← mul_sub]
  exact mul_le_mul_of_nonneg_left
    (sub_le_sub (pow_le_pow_left₀ T.valid.pos.le (T.valid.lower _ h) 2)
      (T.valid.imag _ h)) (slowPos _ _).le
lemma distance (hv:0 ≤ v) :
    span n (z p F v) ≤ xi n (z p F v) + 2*pay n (y n g) 0 v:=by
  have h:=T.S.segmentCost le_rfl hv
  rw [T.S.pathZero,Complex.one_re] at h
  rw [span,xi]
  linarith
lemma span_small (hv:0 ≤ v) (hu:v ≤ 1) :
    span n (z p F v) ≤ peak U J*v:=by
  have h:=(T.S.arcSegment le_rfl hv).1
  rw [T.S.pathZero] at h
  exact h.trans (T.speed_pay hv hu)
end Test
end Tang.ArcError
namespace Tang.ArcError
open Tang.Mirror Tang.Path Tang.Mellin
open scoped ComplexConjugate
variable {n:ℕ} {p:ℂ[X]} {F g:ℂ → ℂ} {v q A U J Q r:ℝ}
lemma depth_lower (np:0 < (n:ℝ)) (w:ℂ) :
    xi n w - span n w^2/(2*n) ≤ depth n w:=by
  have e:‖1-w‖^2 = 1+‖w‖^2 - 2*w.re:=by
    rw [Complex.sq_norm,Complex.normSq_sub,← Complex.sq_norm,← Complex.sq_norm,
      norm_one,one_pow,one_mul,Complex.conj_re]
  rw [xi,depth,span,mul_pow,e]
  field_simp
  nlinarith [sq_nonneg (1-‖w‖)]
lemma depth_gap (np:0 < (n:ℝ)) {w:ℂ} (h:span n w ≤ xi n w+q) :
    gap n q (xi n w) ≤ depth n w:=by
  refine le_trans (sub_le_sub_left ?_ _) (depth_lower np w)
  exact div_le_div_of_nonneg_right
    (pow_le_pow_left₀ (by unfold span; positivity) h 2) (by positivity)
lemma gap_mono {x y:ℝ} (np:0 < (n:ℝ)) (h:x ≤ y) (e:x+y+2*q ≤ 2*n) :
    gap n q x ≤ gap n q y:=by
  have p:0 < 2*(n:ℝ):=by positivity
  apply le_of_mul_le_mul_left _ p
  rw [gap,gap,mul_sub,mul_sub,mul_div_cancel₀ _ p.ne',mul_div_cancel₀ _ p.ne']
  linarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr e)]
lemma gap_min {l x u:ℝ} (np:0 < (n:ℝ)) (a:l ≤ x) (b:x ≤ u) (q:ℝ) :
    min (gap n q l) (gap n q u) ≤ gap n q x:=by
  rcases le_total (x+q) n with e|e
  · exact (min_le_left _ _).trans (gap_mono np a (by linarith))
  apply (min_le_right _ _).trans
  have p:0 < 2*(n:ℝ):=by positivity
  apply le_of_mul_le_mul_left _ p
  rw [gap,gap,mul_sub,mul_sub,mul_div_cancel₀ _ p.ne',mul_div_cancel₀ _ p.ne']
  linarith [mul_nonneg (sub_nonneg.mpr b) (show 0 ≤ x+u+2*q-2*n by linarith)]
lemma gap_scale {x:ℝ} (np:0 < (n:ℝ)) (hv:0 < v) (hu:v ≤ 1)
    (h:(x+2*J)^2/(2*n) < x):0 < gap n (2*J*v) (x*v):=by
  have t:=mul_lt_mul_of_pos_right h hv
  rw [gap,← add_mul,mul_pow,sub_pos]
  rw [div_mul_eq_mul_div] at t
  exact (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_of_le_one hv.le hu (by decide:2 ≠ 0)) (sq_nonneg _))
    (by positivity)).trans_lt t
namespace Test
variable (T:Test n p F g A U J Q r)
include T
lemma early_depth (hv:0 < v) (hu:v ≤ 1):0 < depth n (z p F v):=by
  have d:=T.span_small hv.le hu
  have e:=T.distance hv.le
  have q:xi n (z p F v) ≤ span n (z p F v):=by
    apply mul_le_mul_of_nonneg_left _ T.np.le
    have h:=Complex.re_le_norm (1-z p F v)
    rwa [Complex.sub_re,Complex.one_re] at h
  have b:xi n (z p F v)+2*J*v ≤ n:=by
    have w:=mul_le_mul_of_nonneg_right T.valid.peak_bound.le hv.le
    linarith [mul_le_of_le_one_right T.np.le hu]
  have a:=T.ascent hv.le hu
  have k:=gap_scale T.np hv hu T.valid.early_bound
  refine k.trans_le ((gap_mono T.np a (by linarith)).trans (depth_gap T.np ?_))
  linarith [T.imag_pay hv.le hu]
lemma imag_total (hv:0 ≤ v):2*pay n (y n g) 0 v ≤ Q:=by
  have h:=intervalIntegral_tendsto_integral_Ioi _ T.S.yPath.1 tendsto_id
  rw [T.S.yPath.2] at h
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (by norm_num:(0:ℝ) ≤ 2)) T.valid.total
  apply ge_of_tendsto h
  filter_upwards [eventually_ge_atTop v] with u hu
  change pay n (y n g) 0 v ≤ pay n (y n g) 0 u
  rw [← T.S.payYAdd hv hu]
  exact le_add_of_nonneg_right (payNN hu _ _)
lemma xi_high (hv:0 ≤ v):xi n (z p F v) ≤ n+Q/2:=by
  have h:=T.S.endCost hv
  have a:=(neg_le_abs _).trans (Complex.abs_re_le_norm (z p F v))
  rw [xi]
  linarith [mul_le_mul_of_nonneg_left a T.np.le,payNN hv n (y n g),T.valid.total]
lemma xi_low (hv:1 ≤ v):start n A J-Q/2 ≤ xi n (z p F v):=by
  have h:=(T.S.arcSegment zero_le_one hv).2
  have a:=T.ascent zero_le_one le_rfl
  rw [xi] at a ⊢
  linarith [payNN hv n (x n g),T.imag_total (zero_le_one.trans hv),
    T.S.payYAdd zero_le_one hv,payNN zero_le_one n (y n g)]
lemma late_depth (hv:1 ≤ v):late n A J Q ≤ depth n (z p F v):=by
  have h:=zero_le_one.trans hv
  refine (gap_min T.np (T.xi_low hv) (T.xi_high h) Q).trans (depth_gap T.np ?_)
  linarith [T.distance h,T.imag_total h]
lemma depth_positive (hv:0 < v):0 < depth n (z p F v):=by
  rcases le_total v 1 with h|h
  · exact T.early_depth hv h
  exact T.late_pos.trans_le (T.late_depth h)
lemma inside (hv:0 < v):‖z p F v‖ < 1 :=
  sub_pos.mp (pos_of_mul_pos_right (T.depth_positive hv) T.np.le)
lemma log_positive (hv:0 < v):0 < (logPoint p F v).re:=by
  rw [log_real,neg_pos]
  exact Real.log_neg (norm_pos_iff.mpr (T.S.pathNe hv.le)) (T.inside hv)
lemma total_length (hv:0 ≤ v):span n (z p F v) ≤ depth n (z p F v)+Q:=by
  have h:=T.S.chordCost le_rfl hv
  rw [T.S.pathZero,norm_one] at h
  rw [span,depth]
  linarith [T.valid.total]
end Test
end Tang.ArcError
namespace Tang.ArcError
open Tang.Mirror Tang.Path Tang.Mellin
open scoped ComplexConjugate
variable {n:ℕ} {p:ℂ[X]} {F g:ℂ → ℂ} {v q A U J Q r:ℝ}
noncomputable def first_disk (n:ℕ) (A r:ℝ) :=
  4*n*(n-1)*Real.exp (1/n)/(r*A^2)
noncomputable def second_disk (n:ℕ) (A J Q r:ℝ) :=
  ((n:ℝ)-1)*r*n/(late n A J Q-n*(1-r))
namespace Test
variable (T:Test n p F g A U J Q r)
include T
lemma avoids {i:Fin n} (hi:i ∈ Finset.univ.erase T.A.j) :
    T.A.a i ∉ phi p F '' ball 0 1:=by
  rintro ⟨w,hw,e⟩
  have k:=T.S.toInverse.normalizedEq (ball_subset_closedBall hw)
  rw [e,T.A.form,Finset.prod_eq_zero (Finset.mem_univ i) (by rw [sub_self]),mul_zero] at k
  rw [← k,T.S.toInverse.zero] at e
  exact T.toData.separate hi (sub_eq_zero.mpr e)
lemma koebe (hv:0 ≤ v) {i:Fin n} (hi:i ∈ Finset.univ.erase T.A.j) :
    (1+t v)*slow n v*‖drift n g v‖^2/4 ≤ n*‖T.A.a i-z p F v‖:=by
  have b:=Quarter.image T.S.toInverse.normalizedAnalytic T.S.normalizedInj (tDisk hv)
  have h:=mt (@b (T.A.a i)) (T.avoids hi)
  rw [mem_ball_iff_norm,not_lt,Complex.norm_real,Real.norm_eq_abs,sq_abs] at h
  rw [← T.S.credit hv]
  exact mul_le_mul_of_nonneg_left h T.np.le
lemma early_root (hv:0 ≤ v) (hu:v ≤ 1)
    {i:Fin n} (hi:i ∈ Finset.univ.erase T.A.j) :
    A^2 ≤ 4*n*Real.exp (1/n)*‖T.A.a i-z p F v‖:=by
  have k:=(T.valid.lower _ ⟨hv,hu⟩).trans (Complex.re_le_norm (drift n g v))
  have w:=pow_le_pow_left₀ T.valid.pos.le k 2
  have h:1 ≤ (1+t v)*slow n v:=slow_shield T.nh hv hu
  have u:=T.koebe hv hi
  have np:=T.np
  have a:=le_mul_of_one_le_left (sq_nonneg ‖drift n g v‖) h
  have f:1 ≤ Real.exp (1/(n:ℝ)):=Real.one_le_exp_iff.mpr (by positivity)
  have e:=le_mul_of_one_le_left (show 0 ≤ 4*n*‖T.A.a i-z p F v‖ by positivity) f
  linarith
lemma ray_nonzero (hv:0 < v):Tang.Q p F (z p F v) ≠ 0 :=
  (T.S.pathEq hv.le).trans_ne (Complex.ofReal_ne_zero.mpr (tPos hv).ne')
lemma early_term (hv:0 < v) (hu:v ≤ 1)
    {i:Fin n} (hi:i ∈ Finset.univ.erase T.A.j) :
    ‖T.toData.linear (z p F v) i‖⁻¹ ≤ 4*n*Real.exp (1/n)/(r*A^2):=by
  have rp:=T.rp
  have ap:=T.valid.pos
  have l:=norm_pos_iff.mpr (T.toData.nonzero (T.ray_nonzero hv) i)
  have ne:=T.toData.root_ne i
  have q:r*‖T.A.a i‖ ≤ 1:=by
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_left T.hr (norm_nonneg _)).trans (T.toData.root_hi i)
  have m:‖T.A.a i-z p F v‖ = ‖T.toData.linear (z p F v) i‖*‖T.A.a i‖:=by
    rw [← norm_mul,Data.linear,sub_mul,one_mul,div_mul_cancel₀ _ ne]
  have e:=T.early_root hv.le hu hi
  rw [m] at e
  rw [← one_div,div_le_div_iff₀ l (by positivity)]
  have u:=mul_le_mul_of_nonneg_left e rp.le
  have t:=mul_le_mul_of_nonneg_right q
    (show 0 ≤ 4*n*Real.exp (1/n)*‖T.toData.linear (z p F v) i‖ by positivity)
  linarith
lemma early_disk (hv:0 < v) (hu:v ≤ 1) :
    ‖z p F v‖*T.toData.reciprocals (z p F v) ≤ first_disk n A r:=by
  have e:=mul_le_of_le_one_left
    (show 0 ≤ T.toData.reciprocals (z p F v) from Finset.sum_nonneg fun _ _ => by positivity)
    (T.inside hv).le
  refine e.trans ((Finset.sum_le_sum (fun i hi => T.early_term hv hu hi)).trans_eq ?_)
  rw [Finset.sum_const,nsmul_eq_mul,T.toData.real_card,first_disk]
  ring
lemma deep (hv:1 ≤ v):‖z p F v‖ < r:=by
  have l:=T.valid.late_bound.trans_le (T.late_depth hv)
  rw [depth] at l
  linarith [lt_of_mul_lt_mul_left l T.np.le]
lemma late_disk (hv:1 ≤ v) :
    ‖z p F v‖*T.toData.reciprocals (z p F v) ≤ second_disk n A J Q r:=by
  have e:=mul_le_of_le_one_left
    (show 0 ≤ T.toData.reciprocals (z p F v) from Finset.sum_nonneg fun _ _ => by positivity)
    (T.inside (zero_lt_one.trans_le hv)).le
  refine e.trans ((T.toData.node_sum T.rp T.hr (T.deep hv)).trans ?_)
  have rp:=T.rp
  have a:=T.np
  have q:0 ≤ (n:ℝ)-1:=by linarith [T.nh]
  rw [second_disk,div_le_div_iff₀ (sub_pos.mpr ((div_lt_one rp).mpr (T.deep hv)))
    (sub_pos.mpr T.valid.late_bound)]
  have b:=mul_le_mul_of_nonneg_left (T.late_depth hv) q
  rw [depth] at b
  have k:((n:ℝ)-1)*r*n*(1-‖z p F v‖/r) =
      ((n:ℝ)-1)*(n*(1-‖z p F v‖)-n*(1-r)):=by field_simp;ring
  rw [k]
  linarith
end Test
end Tang.ArcError
namespace Tang.ArcError
open Tang.Mirror Tang.Path Tang.Mellin
open scoped ComplexConjugate
variable {n:ℕ} {r R s Q:ℝ}
noncomputable def finite_cap (n:ℕ) (r C:ℝ) :=
  ((n:ℝ)-2)/(1+1/r) + (1+1/r)^(n-2)*(1.59*C/n)
lemma pull_one (rp:0 < r) (a:0 ≤ R) (b:R ≤ 1) :
    R/(1+R/r) ≤ 1/(1+1/r):=by
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  field_simp
  nlinarith
lemma pull_product (h:2 ≤ n) (rp:0 < r) (ru:r ≤ 1) (a:0 ≤ R) (b:R ≤ 1) :
    R*(1+R/r)^(n-2) ≤ (1+1/r)^(n-2) * Real.exp (-(n*(1-R))/2):=by
  have k:1+R/r ≤ (1+1/r)*Real.exp (-(1-R)/2):=by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (by positivity))
    field_simp
    nlinarith [mul_nonneg (sub_nonneg.mpr ru) (sub_nonneg.mpr b)]
  have d:R ≤ Real.exp (-(1-R)):=by linarith [Real.add_one_le_exp (-(1-R))]
  refine (mul_le_mul d (pow_le_pow_left₀ (by positivity) k (n-2))
    (by positivity) (Real.exp_pos _).le).trans_eq ?_
  rw [mul_pow,mul_left_comm,← Real.exp_natCast_mul,← Real.exp_add,Nat.cast_sub h,Nat.cast_ofNat]
  congr 2
  ring
lemma max_damped (sp:0 ≤ s) (qp:0 ≤ Q) :
    Real.exp (-s/2)*(s+Q) ≤ 0.736+Q:=by
  have a:=mul_le_mul_of_nonneg_right (Real.add_one_le_exp (s/2-1)) (Real.exp_pos (-s/2)).le
  rw [← Real.exp_add,show s/2-1 + -s/2 = -1 by ring] at a
  have b:=mul_le_of_le_one_left qp
    (Real.exp_le_one_iff.mpr (by linarith:-s/2 ≤ 0))
  linarith [exp_one]
lemma scale_cap {m:ℝ} (h:2 ≤ n) (rp:0 < r) (ru:r ≤ 1) (a:0 ≤ R) (b:R ≤ 1)
    (non:0 ≤ m) (c:Real.exp (-(n*(1-R))/2)*m ≤ s) :
    R*(((n:ℝ)-2)/(1+R/r) + (1+R/r)^(n-2)*m) ≤
      ((n:ℝ)-2)/(1+1/r) + (1+1/r)^(n-2)*s:=by
  have nn:(0:ℝ) ≤ n-2:=sub_nonneg.mpr (by exact_mod_cast h)
  rw [mul_add]
  apply add_le_add
  · have v:=mul_le_mul_of_nonneg_left (pull_one rp a b) nn
    rw [← mul_div_assoc,← mul_div_assoc,mul_one,mul_comm ((n:ℝ)-2)] at v
    rwa [← mul_div_assoc]
  rw [← mul_assoc]
  refine (mul_le_mul_of_nonneg_right (pull_product h rp ru a b) non).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left c (by positivity)
end Tang.ArcError
namespace Tang.ArcError
open Tang.Mirror Tang.Path Tang.Mellin
open scoped ComplexConjugate
noncomputable def aggregate (n:ℕ) (A U J Q r:ℝ) :=
  max (min (first_disk n A r) (finite_cap n r (peak U J)))
    (min (second_disk n A J Q r) (finite_cap n r (0.736+Q)))
noncomputable def errorSize (n:ℕ) (A U J Q r:ℝ) :=
  excess r * aggregate n A U J Q r
noncomputable def relativeError (n:ℕ) (A U J Q r:ℝ) :=
  allowance r (errorSize n A U J Q r)
variable {n:ℕ} {p:ℂ[X]} {F g:ℂ → ℂ} {v A U J Q r L:ℝ}
namespace Test
variable (T:Test n p F g A U J Q r)
include T
lemma fixed (hv:0 < v)
    (b:Real.exp (-depth n (z p F v)/2)*span n (z p F v) ≤ 1.59*L*t v) :
    ‖z p F v‖*T.toData.reciprocals (z p F v) ≤ finite_cap n r L:=by
  have nz:=T.ray_nonzero hv
  have np:=T.np
  have p0:=norm_pos_iff.mpr nz
  have h:Real.exp (-depth n (z p F v)/2)*
      (‖1-z p F v‖/‖Tang.Q p F (z p F v)‖) ≤ 1.59*L/n:=by
    rw [← mul_div_assoc,div_le_div_iff₀ p0 np,T.S.pathEq hv.le,
      Complex.norm_real,Real.norm_eq_abs,abs_of_pos (tPos hv)]
    rw [span] at b
    linarith
  have k:=T.toData.arc_sum T.rp T.hr nz
  rw [mul_div_assoc] at k
  refine (mul_le_mul_of_nonneg_left k (norm_nonneg _)).trans ?_
  exact scale_cap (by have:=T.S.high;omega) T.rp T.rmax (norm_nonneg _) (T.inside hv).le
    (by positivity) h
lemma early_product (hv:0 < v) (hu:v ≤ 1) :
    ‖z p F v‖*T.toData.reciprocals (z p F v) ≤ finite_cap n r (peak U J):=by
  apply T.fixed hv
  have b:0 ≤ span n (z p F v):=by unfold span; positivity
  have l:=mul_le_of_le_one_left b (Real.exp_le_one_iff.mpr
    (by linarith [T.depth_positive hv]:-depth n (z p F v)/2 ≤ 0))
  have pk:0 ≤ peak U J:=add_nonneg (sq_nonneg _) T.nnJ
  linarith [T.span_small hv.le hu,mul_le_mul_of_nonneg_left (time_small hv.le hu) pk]
lemma late_product (hv:1 ≤ v) :
    ‖z p F v‖*T.toData.reciprocals (z p F v) ≤ finite_cap n r (0.736+Q):=by
  have h:=zero_lt_one.trans_le hv
  apply T.fixed h
  refine (mul_le_mul_of_nonneg_left (T.total_length h.le) (Real.exp_pos _).le).trans ?_
  refine (max_damped (T.depth_positive h).le T.nnQ).trans ?_
  linarith [le_mul_of_one_le_right (by linarith [T.nnQ]:0 ≤ 0.736+Q) (time_large hv)]
lemma aggregate_bound (hv:0 < v) :
    ‖z p F v‖*T.toData.reciprocals (z p F v) ≤ aggregate n A U J Q r:=by
  rcases le_total v 1 with h|h
  · exact (le_min (T.early_disk hv h) (T.early_product hv h)).trans (le_max_left _ _)
  exact (le_min (T.late_disk h) (T.late_product h)).trans (le_max_right _ _)
lemma error (l:errorSize n A U J Q r < 1) (hv:0 < v) :
    ‖T.toData.average.eval (z p F v)-Tang.Q p F (z p F v)‖ ≤ t v*relativeError n A U J Q r:=by
  have e:=mul_le_mul_of_nonneg_left (T.aggregate_bound hv) (excess_nn T.rp T.rmax)
  rw [← mul_assoc] at e
  have h:=T.toData.projection_scaled (T.ray_nonzero hv) T.rp T.hr e l
  rw [T.S.pathEq hv.le,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (tPos hv)] at h
  rw [T.S.pathEq hv.le]
  exact h
lemma error_nonneg (l:errorSize n A U J Q r < 1) :
    0 ≤ relativeError n A U J Q r :=
  nonneg_of_mul_nonneg_right ((norm_nonneg _).trans (T.error l zero_lt_one)) (tPos zero_lt_one)
lemma compare {C B:ℝ} (l:errorSize n A U J Q r < 1) (hv:0 < v)
    (cp:0 < C) (bp:0 ≤ B)
    (reading:n*(logPoint p F v).re ≤ v →
      C ≤ Real.cos (T.toData.azimuth (logPoint p F v)) ∧
      PairInterp.target n T.toData.body (logPoint p F v) ≤ Real.cos (T.toData.azimuth (logPoint p F v))*B) :
    n*((z p F v).re-slow n v) ≤ v*Real.exp (v/2)*B+Real.exp v*t v*relativeError n A U J Q r/C :=
  T.toData.displacement hv (T.log_positive hv) cp (T.error_nonneg l) bp (T.error l hv) reading
end Test
end Tang.ArcError
end
end
section
/- # From radius bounds at the endpoints to individual chord controls -/
open Set MeasureTheory MeasureTheory.Measure Metric Filter Topology Polynomial Erdos1044
open scoped Real
namespace Tang.Bin
open Tang.Mirror Tang.PairInterp Tang.Mellin
open scoped ComplexConjugate
variable {n m:ℕ} {q l x u y d e:ℝ} {X D:Fin m → ℝ}
noncomputable def ceiling (n:ℕ) (q y l u:ℝ) :=
  min 4 ((2*q*(n*(Real.exp (-l)-Real.exp (-y)))+q^2)/
    ((n:ℝ)^2 * Real.exp (-u) * Real.exp (-y)))
noncomputable def fromZero (n:ℕ) (q x:ℝ):=absangle (angleBudget n q x 0)
lemma decay (h:x ≤ y):Real.exp (-y) ≤ Real.exp (-x) :=
  Real.exp_le_exp.mpr (neg_le_neg h)
lemma cosh_mono (p:0 ≤ x) (h:x ≤ y):Real.cosh x ≤ Real.cosh y :=
  Real.cosh_strictMonoOn.monotoneOn p (p.trans h) h
lemma ceiling_bound (np:0 < (n:ℝ)) (qp:0 ≤ q)
    (a:l ≤ x) (b:x ≤ u) (k:u ≤ y) :
    angleBudget n q y x ≤ ceiling n q y l u:=by
  apply min_le_min_left
  have p:=sub_nonneg.mpr (decay (a.trans (b.trans k)))
  refine div_le_div₀ (by positivity) ?_ (by positivity) ?_
  · exact add_le_add_left (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (sub_le_sub_right (decay a) _) np.le) (by positivity)) _
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (decay b) (sq_nonneg _)) (Real.exp_pos _).le
lemma budget_pos (n:ℕ) (qp:0 ≤ q) (h:x ≤ y):0 ≤ angleBudget n q y x:=by
  have p:=sub_nonneg.mpr (decay h)
  unfold angleBudget
  positivity
lemma budget_radial (np:0 < (n:ℝ)) (qp:0 ≤ q) (p:0 ≤ x) (h:x ≤ u) :
    angleBudget n q x 0 ≤ angleBudget n q u 0:=by
  apply min_le_min_left
  have l:=sub_nonneg.mpr (decay (p.trans h))
  refine div_le_div₀ (by positivity) ?_ (by positivity) ?_
  · exact add_le_add_left (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (sub_le_sub_left (decay h) _) np.le) (by positivity)) _
  exact mul_le_mul_of_nonneg_left (decay h) (by positivity)
lemma absangle_pos (d:ℝ):0 ≤ absangle d:=by
  rw [absangle]
  split_ifs <;> positivity
lemma angle_mono (k:d ≤ e) (l:absangle e < π/2) :
    absangle d ≤ absangle e:=by
  have h:e < 3.9:=by
    by_contra! bad
    rw [absangle,ite_eq_right bad.not_gt] at l
    exact l.false
  rw [absangle,absangle,ite_eq_left h,ite_eq_left (k.trans_lt h)]
  apply Real.sqrt_le_sqrt
  rw [div_le_div_iff₀ (by linarith:0 < 4-d) (by linarith:0 < 4-e)]
  linarith
lemma zero_mono (np:0 < (n:ℝ)) (qp:0 ≤ q) (p:0 ≤ x) (h:x ≤ u)
    (k:fromZero n q u < π/2) :
    fromZero n q x ≤ fromZero n q u :=
  angle_mono (budget_radial np qp p h) k
noncomputable def tiltSum (X:Fin m → ℝ) (x:ℝ) (D:Fin m → ℝ) (j:Fin m) :=
  PairInterp.budget (axis X) (x:ℂ) D j
lemma tilt_expansion (X:Fin m → ℝ) (x:ℝ) (D:Fin m → ℝ) (j:Fin m) :
    tiltSum X x D j = ∑ i ∈ Finset.univ.erase j,
      min 1 (Real.sqrt (D i))/(Real.cosh (X i) - Real.cosh x):=by
  simp only [tiltSum,PairInterp.budget,tilt,height,axis,Complex.ofReal_re]
lemma tilt_nonneg (p:0 ≤ x) (a:∀ i,x < X i) (D:Fin m → ℝ) (j:Fin m) :
    0 ≤ tiltSum X x D j:=by
  rw [tilt_expansion]
  apply Finset.sum_nonneg
  intro i _
  exact div_nonneg (by positivity) (sub_nonneg.mpr (cosh_mono p (a i).le))
lemma tilt_mono (p:0 ≤ x) (h:x ≤ u) (a:∀ i,u < X i) (D:Fin m → ℝ) (j:Fin m) :
    tiltSum X x D j ≤ tiltSum X u D j:=by
  rw [tilt_expansion,tilt_expansion]
  apply Finset.sum_le_sum
  intro i _
  have t:=p.trans h
  exact div_le_div_of_nonneg_left (by positivity)
    (sub_pos.mpr (Real.cosh_strictMonoOn t (t.trans (a i).le) (a i)))
    (sub_le_sub_left (cosh_mono p h) _)
end Tang.Bin
namespace Tang.Bin
open Tang.Mirror Tang.PairInterp Tang.Mellin
open scoped ComplexConjugate
variable {n m:ℕ} {q l x u y b B d e:ℝ} {X D:Fin m → ℝ}
noncomputable def square (y l u d:ℝ) :=
  (Real.cosh y-Real.cosh l)^2+(Real.cosh y*Real.cosh u-1)*d+d^2/4
noncomputable def row (X:Fin m → ℝ) (l u:ℝ) (D:Fin m → ℝ) (j:Fin m) :=
  ∏ i ∈ Finset.univ.erase j,
    Real.sqrt (square (X i) l u (D i))/|Real.cosh (X i)-Real.cosh (X j)|
noncomputable def weight (n:ℕ) (X:Fin m → ℝ) (l u:ℝ) (D:Fin m → ℝ) (j:Fin m) :=
  row X l u D j * PairInterp.cap n (X j) u (D j) (tiltSum X u D j)/(n*Real.sinh (X j))
lemma square_mono (lp:0 ≤ l) (a:l ≤ x) (h:x ≤ u) (k:u ≤ y) (dp:0 ≤ d) :
    squareBound (y:ℂ) (x:ℂ) d ≤ square y l u d:=by
  simp only [squareBound,height,Complex.ofReal_re,square]
  have p:=lp.trans a
  refine add_le_add_left (add_le_add ?_ ?_) _
  · exact pow_le_pow_left₀ (sub_nonneg.mpr (cosh_mono p (h.trans k)))
      (sub_le_sub_left (cosh_mono lp a) _) 2
  exact mul_le_mul_of_nonneg_right
    (sub_le_sub_right (mul_le_mul_of_nonneg_left (cosh_mono p h) (Real.cosh_pos _).le) _) dp
lemma cost_bound (lp:0 ≤ l) (a:l ≤ x) (h:x ≤ u) (k:∀ i,u < X i)
    (dp:∀ i,0 ≤ D i) (j:Fin m) :
    cost (axis X) (x:ℂ) D j ≤ row X l u D j:=by
  rw [cost,row]
  refine Finset.prod_le_prod₀ (fun _ _ => by positivity) ?_
  intro i _
  rw [axis,axis,PairInterp.height,PairInterp.height,Complex.ofReal_re,Complex.ofReal_re]
  exact div_le_div_of_nonneg_right (Real.sqrt_le_sqrt (square_mono lp a h (k i).le (dp i)))
    (abs_nonneg _)
lemma tilt_growth (p:0 ≤ x) (h:x ≤ u) (bp:0 ≤ b) (t:b ≤ B) :
    2*b*Real.cosh (x/2) ≤ 2*B*Real.cosh (u/2):=by
  have q:=cosh_mono (show 0 ≤ x/2 by positivity)
    (div_le_div_of_nonneg_right h (by norm_num:(0:ℝ) ≤ 2))
  have r:=bp.trans t
  exact mul_le_mul (by linarith) q (Real.cosh_pos _).le (by positivity)
lemma cap_nn (n:ℕ) (y x d b:ℝ):0 ≤ PairInterp.cap n y x d b:=by
  rw [PairInterp.cap]
  split_ifs <;> exact Real.sqrt_nonneg _
lemma cap_mono (n:ℕ) (y d:ℝ) (p:0 ≤ x) (h:x ≤ u)
    (bp:0 ≤ b) (t:b ≤ B) :
    PairInterp.cap n y x d b ≤ PairInterp.cap n y u d B:=by
  unfold PairInterp.cap
  split_ifs
  · apply Real.sqrt_le_sqrt
    have q:=mul_le_mul t (cosh_mono p h) (Real.cosh_pos _).le (bp.trans t)
    have z:=mul_le_mul_of_nonneg_right q (show 0 ≤ min 1 (Real.sqrt d) by positivity)
    apply add_le_add
    · exact pow_le_pow_left₀ (by positivity) (add_le_add_right z _) _
    rw [mul_pow,mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ bp t _) (sq_nonneg _)
  have q:=tilt_growth p h bp t
  apply Real.sqrt_le_sqrt
  apply add_le_add
  · exact pow_le_pow_left₀ (by positivity)
      (add_le_add_right (mul_le_mul_of_nonneg_right q (by positivity:0 ≤ Real.sqrt d/2)) _) _
  exact mul_le_mul_of_nonneg_right
    (add_le_add_right (pow_le_pow_left₀ (by positivity) q 2) _) (sq_nonneg _)
lemma envelope_bound (n:ℕ) (lp:0 ≤ l) (a:l ≤ x) (h:x ≤ u) (k:∀ i,u < X i)
    (dp:∀ i,0 ≤ D i) (j:Fin m) :
    envelope n (axis X) (x:ℂ) D j ≤ weight n X l u D j:=by
  have p:=lp.trans a
  have q:=tilt_nonneg p (fun i => h.trans_lt (k i)) D j
  have s:=Real.sinh_nonneg_iff.mpr ((p.trans h).trans (k j).le)
  rw [envelope,weight,show (axis X j).re = X j by rfl,Complex.ofReal_re]
  have a1:0 ≤ row X l u D j:=Finset.prod_nonneg fun _ _ => by positivity
  exact div_le_div_of_nonneg_right
    (mul_le_mul (cost_bound lp a h k dp j)
      (cap_mono n (X j) (D j) p h q (tilt_mono p h k D j)) (cap_nn _ _ _ _ _) a1)
    (by positivity)
end Tang.Bin
namespace Tang.Bin
open Tang.Mirror Tang.PairInterp Tang.Mellin
open scoped ComplexConjugate
variable {m n:ℕ} {q x u y b B d A τ:ℝ} {X D E:Fin m → ℝ} {j:Fin m}
lemma chi_mono (p:0 ≤ x) (h:x ≤ u) (bp:0 ≤ b) (t:b ≤ B) :
    chi u B ≤ chi x b:=by
  have a:=Real.sinh_nonneg_iff.mpr p
  have l:=Real.sinh_le_sinh.mpr h
  have e:=mul_le_mul l t bp (a.trans l)
  exact sub_le_sub_left (div_le_div_of_nonneg_right
    (pow_le_pow_left₀ (mul_nonneg a bp) e 2) (by norm_num:(0:ℝ) ≤ 2)) _
lemma floor_mono (n:ℕ) (p:0 ≤ x) (h:x ≤ u) (bp:0 ≤ b) (t:b ≤ B)
    (q:0 ≤ chi u B) (dp:d ≤ 2) :
    floorRe n u d B ≤ floorRe n x d b:=by
  have m:=chi_mono p h bp t
  unfold floorRe
  split_ifs
  · refine sub_le_sub (mul_le_mul_of_nonneg_right m (by linarith)) ?_
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul t (cosh_mono p h) (Real.cosh_pos _).le (bp.trans t)) (by positivity)
  refine sub_le_sub (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _))
    (mul_le_mul_of_nonneg_right (tilt_growth p h bp t) (by positivity))
  exact div_le_div₀ (q.trans m) m (Real.cosh_pos _) (cosh_mono (by positivity) (by linarith))
lemma ceil_mono (n:ℕ) (d:ℝ) (p:0 ≤ x) (h:x ≤ u) (bp:0 ≤ b)
    (t:b ≤ B) (yp:0 ≤ y) :
    0 ≤ ceilIm n y x d b ∧ ceilIm n y x d b ≤ ceilIm n y u d B:=by
  have e:=Real.sinh_nonneg_iff.mpr yp
  have z:=Real.sinh_nonneg_iff.mpr (show 0 ≤ y/2 by positivity)
  unfold ceilIm
  split_ifs
  · exact ⟨by positivity,mul_le_mul_of_nonneg_right t e⟩
  exact ⟨by positivity,div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (add_le_add_right (tilt_growth p h bp t) _) z)
    (Real.cosh_pos _).le⟩
lemma error_mono (p:0 ≤ x) (h:x ≤ u) (a:∀ i,u < X i)
    (q:0 ≤ chi u (tiltSum X u D j)) (dp:D j ≤ 2)
    (r:0 < floorRe n u (D j) (tiltSum X u D j)) :
    errorArg n (axis X) (x:ℂ) D j ≤ errorArg n (axis X) (u:ℂ) D j:=by
  have bp:=tilt_nonneg p (fun i => h.trans_lt (a i)) D j
  have t:=tilt_mono p h a D j
  have e:=ceil_mono n (D j) p h bp t ((p.trans h).trans (a j).le)
  simp only [errorArg,Complex.ofReal_re,show (axis X j).re = X j by rfl]
  exact div_le_div₀ (e.1.trans e.2) e.2 r (floor_mono _ p h bp t q dp)
def Approved (n:ℕ) (q A:ℝ) (X:Fin m → ℝ) (u:ℝ) (D E:Fin m → ℝ)
    (j:Fin m) (τ:ℝ):Prop :=
  Ticket n q A X u D E j τ ∧ (τ = 1 ∨ fromZero n q u < π/2)
lemma ticket_one (n:ℕ) (q A:ℝ) (X:Fin m → ℝ) (u:ℝ) (D E:Fin m → ℝ)
    (j:Fin m):Approved n q A X u D E j 1 :=
  ⟨⟨Or.inl rfl,Or.inl rfl⟩,Or.inl rfl⟩
lemma inside_ticket (np:0 < (n:ℝ)) (qp:0 ≤ q)
    (p:0 ≤ x) (h:x ≤ u) (a:∀ i,u < X i)
    (ok:Approved n q A X u D E j τ):Ticket n q A X x D E j τ:=by
  by_cases k:τ = 1
  · rw [k]
    exact (ticket_one _ _ _ _ _ _ _ _).1
  have s:=ok.2.resolve_left k
  have z:=ok.1.2.resolve_left k
  have ph:=ok.1.1.resolve_left k
  rcases ph with ⟨c,d,_,r,B,l,w⟩
  simp only [Complex.ofReal_re] at c r
  have bp:=tilt_nonneg p (fun i => h.trans_lt (a i)) D j
  have t:=tilt_mono p h a D j
  have g:=chi_mono p h bp t
  have v:=floor_mono n p h bp t c d
  have e:=error_mono p h a c d r
  refine ⟨Or.inr ⟨?_,d,?_,?_,B,(add_le_add_right e _).trans l,w⟩,
    Or.inr ((add_le_add_right (zero_mono np qp p h s) _).trans z)⟩
  · rw [Complex.ofReal_re]
    exact c.trans g
  · simp [axis,Real.pi_pos.le]
  rw [Complex.ofReal_re]
  exact r.trans_le v
end Tang.Bin
namespace Tang.Bin
open Tang.Mirror Tang.PairInterp Tang.Mellin
open scoped ComplexConjugate
variable {m n:ℕ} {q l x u d A τ r:ℝ} {X D E t:Fin m → ℝ} {j:Fin m}
noncomputable def price (n:ℕ) (r:ℝ) (X:Fin m → ℝ) (l u:ℝ)
    (t D:Fin m → ℝ) (j:Fin m) (τ:ℝ) :=
  ∑ i,weight n X l u D i *
    nodePrice n r (X i:ℂ) (t i) (if i = j then τ else 1)
structure Rows (n:ℕ) (q A r:ℝ) (X:Fin m → ℝ) (l u:ℝ)
    (t D E:Fin m → ℝ) (j:Fin m) (τ:ℝ):Prop where
  count:n/2 = m
  pos:0 ≤ l
  ordered:l ≤ u
  above:∀ i,u < X i
  unique:Function.Injective X
  first:∀ i,i ≠ j → X j < X i
  chord:∀ i,ceiling n q (X i) l u ≤ D i
  twist:∀ i,i ≠ j → angleBudget n q (X i) (X j) ≤ E i
  radius:∀ i,Real.exp (-X i) < r
  safe:∀ i,errorTerm n r (Real.exp (-X i)) < 1
  times:∀ i,0 ≤ t i
  approved:Approved n q A X u D E j τ
namespace Rows
variable (R:Rows n q A r X l u t D E j τ)
include R
lemma chords (np:0 < (n:ℝ)) (qp:0 ≤ q) (h:x ∈ Icc l u) (i:Fin m) :
    angleBudget n q (X i) x ≤ D i :=
  (ceiling_bound np qp h.1 h.2 (R.above i).le).trans (R.chord i)
lemma dpos (np:0 < (n:ℝ)) (qp:0 ≤ q) (i:Fin m):0 ≤ D i :=
  (budget_pos n qp (R.ordered.trans (R.above i).le)).trans
    (R.chords np qp (left_mem_Icc.mpr R.ordered) i)
lemma penalty_nn:0 ≤ τ:=by
  rcases R.approved.1.1 with h|⟨_,_,_,_,B,_,h⟩
  · rw [h];norm_num
  rw [h]
  exact loss_nn _
lemma price_nonneg (np:(8:ℝ) ≤ n) (rp:0 < r) (rh:r ≤ 1) (i:Fin m) :
    0 ≤ nodePrice n r (axis X i) (t i) (if i = j then τ else 1):=by
  have e:rho (axis X i) = Real.exp (-X i):=rfl
  have m:=R.safe i
  have a:0 ≤ (n:ℝ)-1:=by linarith
  have b:=excess_nn rp rh
  have c:=sub_pos.mpr ((div_lt_one rp).mpr (R.radius i))
  have d:0 ≤ errorTerm n r (Real.exp (-X i)):=by unfold errorTerm;positivity
  have z:=sub_pos.mpr m
  have h:0 ≤ if i = j then τ else (1:ℝ):=by
    split_ifs
    · exact R.penalty_nn
    norm_num
  rw [nodePrice,e,allowance,growth]
  positivity
lemma interval_bound (np:(8:ℝ) ≤ n) (qp:0 ≤ q) (rp:0 < r) (rh:r ≤ 1)
    (h:x ∈ Icc l u) :
    table n r (axis X) x t D j τ ≤ price n r X l u t D j τ:=by
  rw [table,price]
  refine Finset.sum_le_sum fun i _ => ?_
  exact mul_le_mul_of_nonneg_right
    (envelope_bound n R.pos h.1 h.2 R.above (R.dpos (by linarith) qp) i)
    (R.price_nonneg np rp rh i)
variable {p:ℂ[X]} {F g:ℂ → ℂ} {v:ℝ}
theorem read (M:Data n p F g)
    (h:2*lineSq (oddPart g) ≤ q) (hA:|M.β.arg| ≤ A) (rp:0 < r) (hr:r ≤ ‖p.eval 0‖)
    (sample:∀ i,Real.exp (-X i) ≤ ‖Path.z p F (t i)‖)
    (hv:0 ≤ v) (ex:(logPoint p F v).re = x) (hx:v = 0 ∨ 0 < x) (k:x ∈ Icc l u) :
    target n M.body (logPoint p F v) ≤ price n r X l u t D j τ:=by
  have qp:=(mul_nonneg (by norm_num:(0:ℝ) ≤ 2) (Hardy.lineNN _)).trans h
  have np:=M.S.toInverse.pos
  have ph:=inside_ticket np qp (R.pos.trans k.1) k.2 R.above R.approved
  exact (M.lookup R.count h hA hv ex hx (fun i => k.2.trans_lt (R.above i)) R.unique
    R.first (R.chords np qp k) R.twist rp hr R.radius R.safe R.times sample ph).trans
    (R.interval_bound M.S.toInverse.nr qp rp (hr.trans M.S.toInverse.pUpper) k)
lemma zero (M:Data n p F g)
    (h:2*lineSq (oddPart g) ≤ q) (hA:|M.β.arg| ≤ A) (rp:0 < r) (hr:r ≤ ‖p.eval 0‖)
    (sample:∀ i,Real.exp (-X i) ≤ ‖Path.z p F (t i)‖)
    (k:0 ∈ Icc l u) :
    target n M.body 0 ≤ price n r X l u t D j τ:=by
  have b:=R.read M h hA rp hr sample (le_refl 0) (by rw [log_zero M.S,Complex.zero_re])
    (Or.inl rfl) k
  rwa [log_zero M.S] at b
end Rows
end Tang.Bin
namespace Tang.Bin
open Tang.Mirror Tang.PairInterp Tang.Mellin
open scoped ComplexConjugate
variable {m n:ℕ} {p:ℂ[X]} {F g:ℂ → ℂ}
    {A U J q Q r x l u C B τ a L v:ℝ} {X D E t:Fin m → ℝ} {j:Fin m}
noncomputable def cosine (n:ℕ) (q a x:ℝ) :=
  1-(a+n*fromZero n q x)^2/2
lemma at_cosine (M:Data n p F g)
    (h:2*lineSq (oddPart g) ≤ q) (ha:|M.β.arg| ≤ a) (hv:0 ≤ v)
    (p0:0 ≤ (logPoint p F v).re) (hu:(logPoint p F v).re ≤ u) :
    cosine n q a u ≤ Real.cos (M.azimuth (logPoint p F v)):=by
  have qp:=(mul_nonneg (by norm_num:(0:ℝ) ≤ 2) (Hardy.lineNN _)).trans h
  have e:=(from_zero M.S h hv rfl).trans (budget_radial M.S.toInverse.pos qp p0 hu)
  exact M.cosine_bound ha _ (log_angle _ _ _) e
lemma cos_branch (np:(8:ℝ) ≤ n) (ap:0 ≤ a) (cp:0 < cosine n q a u) :
    fromZero n q u < π/2:=by
  by_contra! k
  have y:1 ≤ fromZero n q u:=by linarith [Real.pi_gt_d4]
  have t:=mul_le_mul np y (by norm_num) (by linarith)
  rw [cosine] at cp
  nlinarith
lemma cos_floor (np:(8:ℝ) ≤ n) (qp:0 ≤ q) (ap:0 ≤ a) (cp:0 < cosine n q a u)
    (p0:0 ≤ x) (h:x ≤ u):cosine n q a u ≤ cosine n q a x:=by
  have e:=zero_mono (by linarith:0 < (n:ℝ)) qp p0 h (cos_branch np ap cp)
  have z:0 ≤ fromZero n q x:=absangle_pos _
  have b:=add_le_add_right (mul_le_mul_of_nonneg_left e (Nat.cast_nonneg n)) a
  exact sub_le_sub_left (div_le_div_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) b 2) (by norm_num:(0:ℝ) ≤ 2)) _
def Reading (n:ℕ) (p:ℂ[X]) (F:ℂ → ℂ) (q a r x C B:ℝ):Prop :=
  ∃ (m:ℕ) (X:Fin m → ℝ) (l u:ℝ) (t D E:Fin m → ℝ) (j:Fin m) (τ:ℝ),
    Rows n q a r X l u t D E j τ ∧ (∀ i,Real.exp (-X i) ≤ ‖Path.z p F (t i)‖) ∧
    x ∈ Icc l u ∧ C ≤ cosine n q a u ∧ price n r X l u t D j τ ≤ cosine n q a u*B
lemma read_cosine (M:Data n p F g)
    (h:2*lineSq (oddPart g) ≤ q) (ha:|M.β.arg| ≤ a)
    (rp:0 < r) (hr:r ≤ ‖p.eval 0‖) (hv:0 ≤ v) (p0:0 < (logPoint p F v).re)
    (k:Reading n p F q a r (logPoint p F v).re C B) (bp:0 ≤ B) :
    C ≤ Real.cos (M.azimuth (logPoint p F v)) ∧
      target n M.body (logPoint p F v) ≤ Real.cos (M.azimuth (logPoint p F v))*B:=by
  rcases k with ⟨m,x,l,u,t,D,E,j,τ,R,sample,b,co,cost⟩
  have q0:=at_cosine M h ha hv p0.le b.2
  exact ⟨co.trans q0,(R.read M h ha rp hr sample hv rfl (Or.inr p0) b).trans
    (cost.trans (mul_le_mul_of_nonneg_right q0 bp))⟩
theorem covered (T:ArcError.Test n p F g A U J Q r)
    (e:ArcError.errorSize n A U J Q r < 1) (ha:|T.β.arg| ≤ a) (cp:0 < C)
    {cost:ℝ → ℝ} (bp:∀ s ∈ Ioc (0:ℝ) L,0 ≤ cost s)
    (mono:MonotoneOn cost (Ioc 0 L))
    (cover:∀ s ∈ Ioc (0:ℝ) L,Reading n p F Q a r (s/n) C (cost s))
    (hv:v ∈ Ioc (0:ℝ) L) :
    n*((Path.z p F v).re-Path.slow n v) ≤ v*Real.exp (v/2)*cost v+
      Real.exp v*Path.t v*ArcError.relativeError n A U J Q r/C:=by
  apply T.compare e hv.1 cp (bp v hv)
  intro b
  have z:=T.log_positive hv.1
  have k:(n:ℝ)*(logPoint p F v).re ∈ Ioc (0:ℝ) L :=
    ⟨mul_pos T.np z,b.trans hv.2⟩
  have u:=cover _ k
  rw [mul_div_cancel_left₀ _ T.np.ne'] at u
  obtain ⟨c,d⟩:=read_cosine T.toData T.valid.total ha T.rp T.hr hv.1.le z u (bp _ k)
  exact ⟨c,d.trans (mul_le_mul_of_nonneg_left (mono k hv b) (cp.le.trans c))⟩
end Tang.Bin
end
section
open Set MeasureTheory MeasureTheory.Measure Metric Filter Topology Polynomial Erdos1044
open scoped Real
section
namespace Tang.ArcIntegral
open Tang.Path Tang.Mellin
open scoped ComplexConjugate
variable {n:ℕ} {x v a:ℝ}
noncomputable def beta (n:ℕ):=1-exponent n
noncomputable def factor (n:ℕ) :=
  sigma n * (1+(n:ℝ)⁻¹) * Real.exp ((n:ℝ)⁻¹/4)
noncomputable def wt (a v:ℝ):=t v ^ (-a)-1
noncomputable def rate (a v:ℝ):=a*Real.exp (-v)*(t v ^ (-a)/t v)
noncomputable def weight (n:ℕ) (v:ℝ):=sigma n * wt (beta n) v
noncomputable def slope (n:ℕ) (v:ℝ):=sigma n * rate (beta n) v
noncomputable def half (v:ℝ):=wt (1/2) v
noncomputable def rough (v:ℝ):=rate (1/2) v
noncomputable def kernel (v:ℝ):=rough v * (v*Real.exp (v/2))
noncomputable def phiCost (n:ℕ) (p:ℂ[X]) (F:ℂ → ℂ) (v:ℝ) :=
  n*((z p F v).re-slow n v)
lemma degree (hn:8 ≤ n):0 < (n:ℝ)⁻¹ ∧ (n:ℝ)⁻¹ ≤ 1/8:=by
  have l:(8:ℝ) ≤ n:=by exact_mod_cast hn
  have e:0 < (n:ℝ):=by linarith
  exact ⟨inv_pos.mpr e,by field_simp; linarith⟩
lemma beta_eq (n:ℕ):beta n = (1+(n:ℝ)⁻¹)/2:=by unfold beta exponent;ring
lemma beta_bounds (hn:8 ≤ n):1/2 ≤ beta n ∧ beta n ≤ 9/16:=by
  rw [beta_eq]
  obtain ⟨a,b⟩:=degree hn
  constructor <;> linarith
lemma beta_pos (hn:8 ≤ n):0 < beta n:=by linarith [(beta_bounds hn).1]
lemma factor_pos (hn:8 ≤ n):0 < factor n:=by
  have e:0 < sigma n:=sig hn
  unfold factor
  positivity
lemma factorization (n:ℕ) (v:ℝ):W n v = weight n v * slow n v:=by
  rw [W,weight,wt,beta,neg_sub,rayWeight]
lemma wtD (a:ℝ) (h:0 < v):HasDerivAt (wt a) (-rate a v) v:=by
  have d:=(td v).rpow_const (p:=-a) (Or.inl (tPos h).ne')
  refine (d.sub_const 1).congr_deriv ?_
  rw [rate,Real.rpow_sub_one (tPos h).ne']
  ring
lemma weightD (n:ℕ) (h:0 < v):HasDerivAt (weight n) (-slope n v) v:=by
  refine ((wtD (beta n) h).const_mul (sigma n)).congr_deriv ?_
  rw [slope,mul_neg]
lemma halfD (h:0 < v):HasDerivAt half (-rough v) v:=wtD (1/2) h
lemma wt_ge (ap:0 ≤ a) (h:0 < v):0 ≤ wt a v :=
  sub_nonneg.mpr (Real.one_le_rpow_of_pos_of_le_one_of_nonpos
    (tPos h) (tLt _).le (neg_nonpos.mpr ap))
lemma rate_ge (ap:0 ≤ a) (h:0 < v):0 ≤ rate a v:=by
  have b:=tPos h
  unfold rate
  positivity
lemma weight_ge (hn:8 ≤ n) (h:0 < v):0 ≤ weight n v :=
  mul_nonneg (sig hn).le (wt_ge (beta_pos hn).le h)
lemma slope_ge (hn:8 ≤ n) (h:0 < v):0 ≤ slope n v :=
  mul_nonneg (sig hn).le (rate_ge (beta_pos hn).le h)
lemma half_ge (h:0 < v):0 ≤ half v:=wt_ge (by norm_num) h
lemma rough_ge (h:0 < v):0 ≤ rough v:=rate_ge (by norm_num) h
lemma kernel_ge (h:0 < v):0 ≤ kernel v :=
  mul_nonneg (rough_ge h) (by positivity)
lemma rateC (a:ℝ):ContinuousOn (rate a) (Ioi 0):=by
  have t0 (x:ℝ) (hx:x ∈ Ioi 0):t x ≠ 0:=(tPos hx).ne'
  exact (continuous_const.mul (Real.continuous_exp.comp continuous_neg)).continuousOn.mul
    ((tc.continuousOn.rpow_const fun x hx => Or.inl (t0 _ hx)).div tc.continuousOn t0)
lemma slopeC (n:ℕ):ContinuousOn (slope n) (Ioi 0) :=
  continuousOn_const.mul (rateC _)
lemma roughC:ContinuousOn rough (Ioi 0):=rateC _
lemma kernelC:ContinuousOn kernel (Ioi 0) :=
  roughC.mul (show Continuous (fun v:ℝ => v*Real.exp (v/2)) by fun_prop).continuousOn
end Tang.ArcIntegral
namespace Tang.ArcIntegral
open Tang.Path Tang.Mellin
open scoped ComplexConjugate
variable {n:ℕ} {x v a h:ℝ}
lemma tangential (p:0 < x) (ap:0 ≤ a) :
    1-x^a ≤ a*(1/x-1):=by
  have e:=Real.add_one_le_exp (Real.log x*a)
  rw [← Real.rpow_def_of_pos p] at e
  rw [one_div]
  linarith [mul_le_mul_of_nonneg_right (Real.one_sub_inv_le_log_of_pos p) ap]
lemma wt_le_rate (ap:0 ≤ a) (hv:0 < v):wt a v ≤ rate a v:=by
  have p:=tPos hv
  have e:wt a v = t v^(-a)*(1-t v^a):=by
    rw [wt,mul_sub,mul_one,← Real.rpow_add p,neg_add_cancel,Real.rpow_zero]
  rw [e]
  refine (mul_le_mul_of_nonneg_left (tangential p ap) (by positivity:0 ≤ t v^(-a))).trans_eq ?_
  rw [rate,show Real.exp (-v) = 1-t v by unfold t; ring]
  field_simp
lemma tail_majorant (hn:8 ≤ n) (hv:0 < v) {y:ℝ} :
    W n v*(1-y^2) ≤ slope n v:=by
  have a:=weight_ge hn hv
  have b:=ArcError.slow_unit n hv.le
  rw [factorization]
  refine (mul_le_of_le_one_right (mul_nonneg a (slowPos _ _).le)
    (sub_le_self _ (sq_nonneg _))).trans ((mul_le_of_le_one_right a b).trans ?_)
  exact mul_le_mul_of_nonneg_left (wt_le_rate (beta_pos hn).le hv) (sig hn).le
lemma short_chord (hv:0 ≤ v):v*Real.exp (-v/2) ≤ t v:=by
  have h:=Real.self_le_sinh_iff.mpr (by positivity:0 ≤ v/2)
  have e:=Mirror.exp_gap 0 (-v)
  rw [Real.exp_zero,zero_add,zero_sub,neg_neg] at e
  rw [t,e]
  linarith [mul_le_mul_of_nonneg_left h (Real.exp_pos (-v/2)).le]
lemma long_chord (hv:1 ≤ v):Real.exp (-1/2) ≤ t v:=by
  have h:=short_chord zero_le_one
  rw [one_mul] at h
  rw [t] at h ⊢
  exact h.trans (sub_le_sub_left (Real.exp_le_exp.mpr (neg_le_neg hv)) _)
lemma upper_damping (hh:0 ≤ h) (hv:1 ≤ v) :
    t v ^ (-(h/2)) ≤ Real.exp (h/4):=by
  refine (Real.rpow_le_rpow_of_nonpos (Real.exp_pos _) (long_chord hv)
    (by linarith:-(h/2) ≤ 0)).trans_eq ?_
  rw [Real.rpow_def_of_pos (Real.exp_pos _),Real.log_exp]
  congr 1
  ring
lemma bernoulli (px:0 < x) (hp:0 ≤ h) :
    x^(-((1+h)/2))-1 ≤ (1+h)*x^(-(h/2))*(x^(-(1/2:ℝ))-1):=by
  have p:0 < x^(1/2:ℝ):=by positivity
  have q:0 < x^(h/2):=by positivity
  have e:=one_add_mul_self_le_rpow_one_add (show -1 ≤ x^(1/2:ℝ)-1 by linarith)
    (show 1 ≤ 1+h by linarith)
  rw [show 1+(x^(1/2:ℝ)-1) = x^(1/2:ℝ) by ring,
    ← Real.rpow_mul px.le,show (1/2:ℝ)*(1+h) = 1/2+h/2 by ring,Real.rpow_add px] at e
  rw [Real.rpow_neg px.le,Real.rpow_neg px.le,Real.rpow_neg px.le,
    show (1+h)/2 = 1/2+h/2 by ring,Real.rpow_add px]
  field_simp
  linarith
lemma terminal_bound (hn:8 ≤ n) (hv:1 ≤ v) :
    weight n v ≤ factor n * half v:=by
  have p:=zero_lt_one.trans_le hv
  have h:=(degree hn).1
  have e:=mul_le_mul_of_nonneg_left (upper_damping h.le hv)
    (show 0 ≤ 1+(n:ℝ)⁻¹ by positivity)
  rw [weight,wt,beta_eq]
  refine (mul_le_mul_of_nonneg_left ((bernoulli (tPos p) h.le).trans
    (mul_le_mul_of_nonneg_right e (half_ge p))) (sig hn).le).trans_eq ?_
  rw [factor,half,wt,sigma]
  ring
lemma terminal_error (hn:8 ≤ n) (hv:1 ≤ v) :
    weight n v * t v * Real.exp v ≤ 1:=by
  have h:=zero_lt_one.trans_le hv
  have p:=tPos h
  have a:=beta_pos hn
  have u:=(beta_bounds hn).2
  have cs:0 < sigma n:=sig hn
  have e:t v ^ (-beta n) ≤ (t v)⁻¹:=by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_ge p (tLt v).le (by linarith)
  have cap:t v ^ (-beta n) ≤ 1.59 :=
    e.trans (by rw [← one_div,div_le_iff₀ p]; exact ArcError.time_large hv)
  have b:=mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (wt_le_rate a.le h) cs.le) p.le
  refine (mul_le_mul_of_nonneg_right b (Real.exp_pos v).le).trans ?_
  have eq:(sigma n*rate (beta n) v)*t v*Real.exp v = sigma n*beta n*t v^(-beta n):=by
    rw [rate,Real.exp_neg]
    field_simp
  rw [eq]
  have c:=mul_le_of_le_one_left a.le (show sigma n ≤ 1 from Real.sin_le_one _)
  exact (mul_le_mul (c.trans u) cap (by positivity) (by norm_num)).trans (by norm_num)
end Tang.ArcIntegral
namespace Tang.ArcIntegral
open Tang.Path Tang.Mellin
open scoped ComplexConjugate
variable {n:ℕ} {a x v:ℝ}
lemma exp_limits (hn:8 ≤ n):7/16 ≤ exponent n ∧ exponent n ≤ 1/2:=by
  have h:=beta_bounds hn
  unfold beta at h
  constructor <;> linarith
lemma root_le_power (xp:0 < x) (hu:x ≤ 1) (au:a ≤ 1):x ≤ x^a:=by
  simpa using (Real.rpow_le_rpow_of_exponent_ge xp hu au)
lemma power_saving (xp:0 < x) (hu:x ≤ 1) (ap:0 ≤ a) (au:a ≤ 1) :
    a*x*(1-x) ≤ 1-x^a:=by
  have lo:=Real.add_one_le_exp (Real.log x * -a)
  rw [← Real.rpow_def_of_pos xp] at lo
  have l:=mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos xp) ap
  have b:1+a*(1-x) ≤ x^(-a):=by linarith
  have k:=mul_le_mul_of_nonneg_right b (Real.rpow_nonneg xp.le a)
  rw [← Real.rpow_add xp,neg_add_cancel,Real.rpow_zero] at k
  linarith [mul_le_mul_of_nonneg_left (root_le_power xp hu au) (mul_nonneg ap (sub_nonneg.mpr hu))]
noncomputable def augmented (a v:ℝ):=v + (t v)^a/a - (t v)^2/6
noncomputable def augmentation (a v:ℝ):=1+Real.exp (-v)*(t v^(a-1)-t v/3)
lemma augmentedD (ap:0 < a) (hv:0 < v) :
    HasDerivAt (augmented a) (augmentation a v) v:=by
  have p:=(td v).rpow_const (p:=a) (Or.inl (tPos hv).ne')
  have t2:=(td v).pow 2
  refine (((hasDerivAt_id' v).add (p.div_const a)).sub (t2.div_const 6)).congr_deriv ?_
  rw [augmentation]
  norm_num
  field_simp
  ring
lemma augmented_nonneg (ap:0 < a) (au:a ≤ 1) (hv:0 < v) :
    0 ≤ augmented a v:=by
  have p:=tPos hv
  have u:=(tLt v).le
  have b:t v ≤ t v^a/a:=by
    rw [le_div_iff₀ ap]
    exact (mul_le_of_le_one_right p.le au).trans (root_le_power p u au)
  rw [augmented]
  nlinarith
lemma augmented_high (al:7/16 ≤ a) (au:a ≤ 1) (hl:1 ≤ v) :
    augmented a v ≤ v + 2.12:=by
  have ap:0 < a:=by linarith
  have h:=tPos (zero_lt_one.trans_le hl)
  have k:1/5 ≤ t v:=by linarith [ArcError.time_large hl]
  have m:=power_saving h (tLt v).le ap.le au
  have b:t v^a/a ≤ 1/a-t v*(1-t v):=by
    rw [div_le_iff₀ ap,sub_mul,div_mul_cancel₀ _ ap.ne']
    linarith
  have l:1/a ≤ 16/7:=(div_le_iff₀ ap).mpr (by linarith)
  rw [augmented]
  nlinarith [tLt v]
lemma augmented_rate (ap:1/3 ≤ a) (au:a ≤ 1) (hv:0 < v) :
    t v^(a-1) ≤ augmentation a v:=by
  have p:=tPos hv
  have k:=power_saving p (tLt v).le (by linarith:0 ≤ a) au
  have e:t v^(a-1)*t v = t v^a:=by
    rw [Real.rpow_sub_one p.ne',div_mul_cancel₀ _ p.ne']
  rw [augmentation,show Real.exp (-v) = 1-t v by unfold t;ring]
  linarith [mul_le_mul_of_nonneg_right ap (mul_nonneg p.le (sub_nonneg.mpr (tLt v).le))]
lemma price_identity (n:ℕ) (hv:0 < v) :
    slope n v*(Real.exp v*t v) = sigma n*beta n*(t v^(exponent n-1)):=by
  have p:=tPos hv
  rw [slope,rate,beta,neg_sub,Real.exp_neg]
  field_simp
end Tang.ArcIntegral
namespace Tang.ArcIntegral
open Tang.Path Tang.Mellin
open scoped ComplexConjugate
variable {n:ℕ} {x v h:ℝ}
lemma short_damping (hh:0 ≤ h) (hv:0 < v) (lv:v ≤ 1) :
    t v ^ (-(h/2)) ≤ Real.exp (h/4)*v^(-(h/2)):=by
  have h0:Real.exp (-1/2)*v ≤ t v:=by
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (by linarith:-1/2 ≤ -v/2)) hv.le).trans (short_chord hv.le)
  refine (Real.rpow_le_rpow_of_nonpos (by positivity) h0 (by linarith:-(h/2) ≤ 0)).trans_eq ?_
  rw [Real.mul_rpow (Real.exp_pos _).le hv.le,Real.rpow_def_of_pos (Real.exp_pos _),Real.log_exp]
  congr 2
  ring
lemma slope_eq (n:ℕ) (hv:0 < v) :
    slope n v = sigma n*(1+(n:ℝ)⁻¹)*t v^(-((n:ℝ)⁻¹/2))*rough v:=by
  have p:=tPos hv
  rw [slope,rate,beta_eq,rough,rate,
    show -((1+(n:ℝ)⁻¹)/2) = -((n:ℝ)⁻¹/2) + -(1/2) by ring,Real.rpow_add p]
  ring
lemma rate_high (hn:8 ≤ n) (hv:1 ≤ v):slope n v ≤ factor n*rough v:=by
  have p:=zero_lt_one.trans_le hv
  have h:0 < sigma n:=sig hn
  rw [slope_eq n p,factor]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (upper_damping (degree hn).1.le hv) (by positivity)) (rough_ge p)
lemma rate_low (hn:8 ≤ n) (hv:0 < v) (lv:v ≤ 1) :
    slope n v ≤ factor n*v^(-((n:ℝ)⁻¹/2))*rough v:=by
  have h:0 < sigma n:=sig hn
  rw [slope_eq n hv,factor,mul_assoc (sigma n*(1+(n:ℝ)⁻¹)) (Real.exp _)]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (short_damping (degree hn).1.le hv lv) (by positivity)) (rough_ge hv)
lemma quarter_exp (lv:v ≤ 1):Real.exp (v/4) ≤ 1.3:=by
  apply le_of_pow_le_pow_left₀ (by decide:4 ≠ 0) (by norm_num)
  rw [← Real.exp_natCast_mul,show ((4:ℕ):ℝ)*(v/4) = v by norm_num;ring]
  exact (Real.exp_le_exp.mpr lv).trans (by linarith [Real.exp_one_lt_d9])
lemma kernel_eq (hv:0 < v) :
    kernel v = (1/2)*Real.exp (-v/2)*v*(t v)^(-(3/2:ℝ)):=by
  have p:=tPos hv
  have e:(t v)^(-(3/2:ℝ)) = (t v)^(-(1/2:ℝ))/t v:=by
    rw [show -(3/2:ℝ) = -(1/2)-1 by ring,Real.rpow_sub_one p.ne']
  rw [kernel,rough,rate,e,
    show Real.exp (-v/2) = Real.exp (-v)*Real.exp (v/2) by rw [← Real.exp_add]; congr 1; ring]
  ring
lemma kernel_bound (hv:0 < v) (lv:v ≤ 1) :
    kernel v ≤ 0.65*v^(-(1/2:ℝ)):=by
  have e:=short_chord hv.le
  have b:=Real.rpow_le_rpow_of_nonpos (by positivity) e (by norm_num:-(3/2:ℝ) ≤ 0)
  have u:v*v^(-(3/2:ℝ)) = v^(-(1/2:ℝ)):=by
    rw [mul_comm,← Real.rpow_add_one hv.ne']
    congr 1
    ring
  have w:Real.exp (-v/2)*Real.exp (-v/2)^(-(3/2:ℝ)) = Real.exp (v/4):=by
    rw [Real.rpow_def_of_pos (Real.exp_pos _),Real.log_exp,← Real.exp_add]
    congr 1
    ring
  rw [kernel_eq hv]
  refine (mul_le_mul_of_nonneg_left b (by positivity:0 ≤ (1/2)*Real.exp (-v/2)*v)).trans ?_
  rw [Real.mul_rpow hv.le (Real.exp_pos _).le]
  calc
    _ = (1/2)*(Real.exp (-v/2)*Real.exp (-v/2)^(-(3/2:ℝ)))*(v*v^(-(3/2:ℝ))):=by ring
    _ ≤ _:=by
      rw [u,w]
      exact mul_le_mul_of_nonneg_right (by linarith [quarter_exp lv]) (by positivity)
end Tang.ArcIntegral
namespace Tang.ArcIntegral
open Tang.Path Tang.Mellin
open scoped ComplexConjugate
variable {n:ℕ} {v a A:ℝ}
noncomputable def surplus (n:ℕ) (v:ℝ) :=
  v^(exponent n-1)-v^(-(1/2:ℝ))
noncomputable def spare (n:ℕ) (v:ℝ) :=
  v^(exponent n)/exponent n-2*v^(1/2:ℝ)
lemma spare_ge (hn:8 ≤ n) (hv:0 < v) (lv:v ≤ 1) :
    0 ≤ spare n v:=by
  obtain ⟨p,h⟩:=exp_limits hn
  have ap:0 < exponent n:=by linarith
  rw [spare,sub_nonneg,le_div_iff₀ ap]
  have a:=Real.rpow_le_rpow_of_exponent_ge hv lv h
  linarith [mul_le_mul_of_nonneg_right h (Real.rpow_nonneg hv.le (1/2:ℝ))]
lemma spare_one (hn:8 ≤ n):spare n 1 = 2/(n-1):=by
  have np:(8:ℝ) ≤ n:=by exact_mod_cast hn
  have c:0 < (n:ℝ)-1:=by linarith
  have p:0 < (n:ℝ):=by linarith
  rw [spare,Real.one_rpow,Real.one_rpow,exponent]
  field_simp
  ring
lemma spareD (hn:8 ≤ n) (hv:0 < v) :
    HasDerivAt (spare n) (surplus n v) v:=by
  have e:=(hasDerivAt_id' v).rpow_const (p:=exponent n) (Or.inl hv.ne')
  have k:=(hasDerivAt_id' v).rpow_const (p:=(1/2:ℝ)) (Or.inl hv.ne')
  have p:0 < exponent n:=by linarith [(exp_limits hn).1]
  refine ((e.div_const _).sub (k.const_mul 2)).congr_deriv ?_
  rw [surplus,show (1/2:ℝ)-1 = -(1/2) by ring]
  field_simp
lemma surplusC (n:ℕ):ContinuousOn (surplus n) (Ioi 0) :=
  (continuousOn_id.rpow_const (fun _ h => Or.inl (ne_of_gt h))).sub
    (continuousOn_id.rpow_const (fun _ h => Or.inl (ne_of_gt h)))
lemma high_main (hn:8 ≤ n) (hv:1 ≤ v) (ap:0 ≤ a) :
    slope n v*(v*Real.exp (v/2)*a) ≤ factor n*(kernel v*a):=by
  have h:=zero_lt_one.trans_le hv
  refine (mul_le_mul_of_nonneg_right (rate_high hn hv)
    (show 0 ≤ v*Real.exp (v/2)*a by positivity)).trans_eq ?_
  unfold kernel
  ring
lemma low_main (hn:8 ≤ n) (hv:0 < v) (lv:v ≤ 1) (ap:0 ≤ a) (ak:a ≤ A) :
    slope n v*(v*Real.exp (v/2)*a) ≤
      factor n*(kernel v*a+0.65*A*surplus n v):=by
  have h:=(degree hn).1
  let s:=v^(-((n:ℝ)⁻¹/2))
  have d:0 ≤ s-1:=sub_nonneg.mpr
    (Real.one_le_rpow_of_pos_of_le_one_of_nonpos hv lv (by linarith:-((n:ℝ)⁻¹/2) ≤ 0))
  have e:surplus n v = v^(-(1/2:ℝ))*(s-1):=by
    unfold surplus s
    rw [mul_sub,mul_one,← Real.rpow_add hv,exponent]
    congr 2
    ring
  refine (mul_le_mul_of_nonneg_right (rate_low hn hv lv)
    (show 0 ≤ v*Real.exp (v/2)*a by positivity)).trans ?_
  calc
    _ = factor n*(kernel v*a+kernel v*a*(s-1)):=by unfold kernel s;ring
    _ ≤ _:=by
      refine mul_le_mul_of_nonneg_left (add_le_add_right ?_ _) (factor_pos hn).le
      rw [e]
      refine (mul_le_mul_of_nonneg_right (mul_le_mul (kernel_bound hv lv) ak ap
        (by positivity)) d).trans_eq ?_
      ring
end Tang.ArcIntegral
namespace Tang.ArcIntegral
open Tang.Path Tang.Mellin
open scoped ComplexConjugate
variable {v x:ℝ}
noncomputable def side (v:ℝ):=Real.exp (-v/2)
noncomputable def den (v:ℝ):=Real.sqrt (t v)
noncomputable def primitive (v:ℝ):=v*side v/den v + 2*Real.arcsin (side v)
lemma side_pos (v:ℝ):0 < side v:=Real.exp_pos _
lemma side_lt (hv:0 < v):side v < 1:=Real.exp_lt_one_iff.mpr (by linarith)
lemma den_pos (hv:0 < v):0 < den v:=Real.sqrt_pos_of_pos (tPos hv)
lemma den_sq (hv:0 < v):den v^2 = t v:=Real.sq_sqrt (tPos hv).le
lemma side_sq (v:ℝ):side v^2 = Real.exp (-v):=by
  rw [side,sq,←Real.exp_add,show -v/2 + -v/2 = -v by ring]
lemma den_side (v:ℝ):Real.sqrt (1-side v^2) = den v:=by
  rw [den,t,side_sq]
lemma kernel_cube (hv:0 < v):kernel v = v*side v/(2*den v^3):=by
  have p:=tPos hv
  have h:(t v)^(3/2:ℝ) = den v^3:=by
    rw [den,Real.sqrt_eq_rpow,← Real.rpow_natCast,← Real.rpow_mul p.le]
    norm_num
  rw [kernel_eq hv,Real.rpow_neg p.le,h,side]
  ring
lemma sideD (v:ℝ):HasDerivAt side (-side v/2) v:=by
  refine ((hasDerivAt_id' v).neg.div_const 2).exp.congr_deriv ?_
  rw [side,Pi.neg_apply]
  ring
lemma denD (hv:0 < v):HasDerivAt den (side v^2/(2*den v)) v:=by
  rw [side_sq]
  exact (td v).sqrt (tPos hv).ne'
lemma primitiveD (hv:0 < v):HasDerivAt primitive (-kernel v) v:=by
  have p:=den_pos hv
  have hp:=side_pos v
  have a:=((Real.hasDerivAt_arcsin (by linarith:side v ≠ -1) (side_lt hv).ne).comp v
    (sideD v)).const_mul 2
  have b:=((hasDerivAt_id' v).mul (sideD v)).div (denD hv) p.ne'
  refine (b.add a).congr_deriv ?_
  rw [den_side,kernel_cube hv,Pi.mul_apply]
  have e:den v^2+side v^2 = 1:=by rw [den_sq hv,t,side_sq]; ring
  field_simp
  linear_combination -v*e
lemma primitive_zero:primitive 0 = π:=by
  simp [primitive,side]
  ring
lemma primitive_limit:Tendsto primitive (𝓝[>] 0) (𝓝 π):=by
  have c:Continuous den:=tc.sqrt
  have d:Tendsto den (𝓝[>] 0) (𝓝 0):=by
    simpa [den,t] using c.continuousWithinAt (x:=(0:ℝ)) (s:=Ioi 0) |>.tendsto
  have k:Tendsto (fun v => v*side v/den v) (𝓝[>] 0) (𝓝 0):=by
    apply squeeze_zero' _ _ d
    · filter_upwards [self_mem_nhdsWithin] with v (hv:0 < v)
      exact div_nonneg (mul_nonneg hv.le (side_pos _).le) (den_pos hv).le
    filter_upwards [self_mem_nhdsWithin] with v (hv:0 < v)
    rw [div_le_iff₀ (den_pos hv),← sq,den_sq hv]
    exact short_chord hv.le
  have a:Continuous (fun v => 2*Real.arcsin (side v)):=by unfold side;fun_prop
  have b:=k.add (a.continuousWithinAt (x:=(0:ℝ)) (s:=Ioi 0) |>.tendsto)
  have z:0 + 2*Real.arcsin (side 0) = π:=by simp [side];ring
  rw [z] at b
  exact b
lemma primitive_mono:AntitoneOn primitive (Ioi 0):=by
  apply antitoneOn_of_deriv_nonpos (convex_Ioi _)
  · exact fun v hv => (primitiveD hv).continuousAt.continuousWithinAt
  · exact fun v hv => (primitiveD (interior_subset hv)).differentiableAt.differentiableWithinAt
  intro v hv
  have p:0 < v:=interior_subset hv
  rw [(primitiveD p).deriv]
  exact neg_nonpos.mpr (kernel_ge p)
lemma primitive_pi (hv:0 < v):primitive v ≤ π:=by
  apply ge_of_tendsto primitive_limit
  filter_upwards [Ioo_mem_nhdsGT hv] with x hx
  exact primitive_mono hx.1 hv hx.2.le
end Tang.ArcIntegral
namespace Tang.ArcIntegral
open Tang.Path Tang.Mellin
open scoped ComplexConjugate
variable {v x:ℝ}
noncomputable def top (x:ℝ) :=
  if x = 0 then π else min π ((x+2)*side x/den x)
noncomputable def bottom (x:ℝ):=(x+2)*side x
lemma smaller (hv:0 < v):Real.arcsin (side v) ≤ side v/den v:=by
  have p:=side_pos v
  have l:=side_lt hv
  have h:=Real.le_tan (Real.arcsin_nonneg.mpr p.le) (Real.arcsin_lt_pi_div_two.mpr l)
  rwa [Real.tan_eq_sin_div_cos,Real.sin_arcsin (by linarith) l.le,Real.cos_arcsin,
    den_side] at h
lemma larger (hv:0 < v):side v ≤ Real.arcsin (side v):=by
  have p:=side_pos v
  have h:=Real.sin_le (Real.arcsin_nonneg.mpr p.le)
  rwa [Real.sin_arcsin (by linarith) (side_lt hv).le] at h
lemma top_ge (hv:0 ≤ v):primitive v ≤ top v:=by
  rcases hv.eq_or_lt with rfl|h
  · rw [top,ite_eq_left rfl,primitive_zero]
  rw [top,ite_eq_right h.ne']
  refine le_min (primitive_pi h) ?_
  rw [primitive,add_mul,add_div,mul_div_assoc 2]
  exact add_le_add_right (mul_le_mul_of_nonneg_left (smaller h) (by norm_num)) _
lemma bottom_le (hv:0 < v):bottom v ≤ primitive v:=by
  have d:den v ≤ 1:=Real.sqrt_le_iff.mpr ⟨zero_le_one,by linarith [tLt v]⟩
  have p:=side_pos v
  rw [bottom,primitive,add_mul]
  exact add_le_add ((le_div_iff₀ (den_pos hv)).mpr
    (mul_le_of_le_one_right (by positivity) d))
    (mul_le_mul_of_nonneg_left (larger hv) (by norm_num))
lemma half_eq (hv:0 < v):half v = 1/den v-1:=by
  rw [half,wt,Real.rpow_neg (tPos hv).le,one_div (den v),den,Real.sqrt_eq_rpow]
end Tang.ArcIntegral
namespace Tang.ArcIntegral
open Tang.Path Tang.Mellin
open scoped ComplexConjugate
variable {m:ℕ} {ε L u v:ℝ}
lemma intOn {f:ℝ → ℝ} (hf:ContinuousOn f (Ioi 0)) (p:0 < u) (k:u ≤ v) :
    IntervalIntegrable f volume u v :=
  (hf.mono (show Icc u v ⊆ Ioi 0 from fun _ h => p.trans_le h.1)).intervalIntegrable_of_Icc k
lemma primitive_integral (p:0 < u) (k:u ≤ v) :
    (∫ w in u..v,kernel w) = primitive u-primitive v:=by
  have h:=intervalIntegral.integral_eq_sub_of_hasDerivAt (f:=primitive) (f':=-kernel)
    (fun w hw => primitiveD (p.trans_le (show w ∈ Icc u v by rwa [uIcc_of_le k] at hw).1))
    (intOn kernelC p k).neg
  simp only [Pi.neg_apply,intervalIntegral.integral_neg] at h
  linarith
lemma point_bound (p:0 < ε) (k:ε ≤ L) (h:u ∈ Ico (0:ℝ) L) :
    (∫ w in ε..L,(Ioi u).indicator kernel w) ≤ top u-bottom L:=by
  have y:=max_le k h.2.le
  have x:=p.trans_le (le_max_left ε u)
  rw [intervalIntegral.integral_of_le k,setIntegral_indicator measurableSet_Ioi,Ioc_inter_Ioi,
    ← intervalIntegral.integral_of_le y,primitive_integral x y]
  apply sub_le_sub _ (bottom_le (p.trans_le k))
  rcases h.1.eq_or_lt with rfl|h
  · rw [top,ite_eq_left rfl]
    exact primitive_pi x
  exact (primitive_mono h x (le_max_right _ _)).trans (top_ge h.le)
structure Schedule (m:ℕ) (L:ℝ) where
  knots:Fin m → ℝ
  jumps:Fin m → ℝ
  domain:∀ i,knots i ∈ Ico (0:ℝ) L
  positive:∀ i,0 ≤ jumps i
namespace Schedule
variable (D:Schedule m L)
noncomputable def value (v:ℝ):=∑ i,if D.knots i < v then D.jumps i else 0
noncomputable def total:=∑ i,D.jumps i
noncomputable def amount:=∑ i,D.jumps i*top (D.knots i)
noncomputable def pay (v:ℝ):=kernel v * D.value v
noncomputable def piece (i:Fin m) (v:ℝ):=D.jumps i*(Ioi (D.knots i)).indicator kernel v
lemma nonneg (v:ℝ):0 ≤ D.value v:=by
  refine Finset.sum_nonneg fun i _ => ?_
  split_ifs
  · exact D.positive _
  exact le_rfl
lemma mono:Monotone D.value:=by
  intro x y h
  refine Finset.sum_le_sum fun i _ => ?_
  by_cases s:D.knots i < x
  · rw [ite_eq_left s,ite_eq_left (s.trans_le h)]
  rw [ite_eq_right s]
  split_ifs
  · exact D.positive _
  exact le_rfl
lemma last:D.value L = D.total :=
  Finset.sum_congr rfl fun i _ => ite_eq_left (D.domain i).2
lemma last_nn:0 ≤ D.total:=Finset.sum_nonneg fun i _ => D.positive i
lemma pay_eq (v:ℝ):D.pay v = ∑ i,D.piece i v:=by
  rw [pay,value,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h:D.knots i < v <;> simp [piece,indicator,mem_Ioi,h,mul_comm]
lemma intPiece (p:0 < u) (k:u ≤ v) (i:Fin m) :
    IntervalIntegrable (D.piece i) volume u v:=by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le k]
  exact ((intOn kernelC p k).1.indicator measurableSet_Ioi).const_mul _
lemma intPay (p:0 < u) (k:u ≤ v):IntervalIntegrable D.pay volume u v:=by
  have h:D.pay = ∑ i,D.piece i:=by
    funext w
    rw [D.pay_eq,Finset.sum_apply]
  rw [h]
  exact IntervalIntegrable.sum _ fun i _ => D.intPiece p k i
lemma bill (p:0 < ε) (k:ε ≤ L) :
    (∫ v in ε..L,D.pay v) ≤ D.amount - D.total * bottom L:=by
  simp_rw [D.pay_eq]
  rw [intervalIntegral.integral_finsetSum (f:=D.piece) (fun i _ => D.intPiece p k i),
    amount,total,Finset.sum_mul,← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro i _
  unfold piece
  rw [intervalIntegral.integral_const_mul,← mul_sub]
  exact mul_le_mul_of_nonneg_left (point_bound p k (D.domain i)) (D.positive i)
end Schedule
end Tang.ArcIntegral
namespace Tang.ArcIntegral
open Tang.Path Tang.Mellin
open scoped ComplexConjugate
variable {n m:ℕ} {v x A L ε E:ℝ}
lemma augmentationC (a:ℝ):ContinuousOn (augmentation a) (Ioi 0):=by
  apply continuousOn_const.add
  apply (Real.continuous_exp.comp continuous_neg).continuousOn.mul
  exact (tc.continuousOn.rpow_const fun u hu => Or.inl (tPos hu).ne').sub
    (tc.continuousOn.div_const 3)
lemma augmentation_price (hn:8 ≤ n) (p:0 < v) :
    slope n v*(Real.exp v*t v) ≤ sigma n*beta n*augmentation (exponent n) v:=by
  have a:=exp_limits hn
  rw [price_identity _ p]
  exact mul_le_mul_of_nonneg_left
    (augmented_rate (by linarith [a.1]) (by linarith [a.2]) p)
    (mul_nonneg (sig hn).le (beta_pos hn).le)
lemma integrate_price (hn:8 ≤ n) (p:0 < ε) (u:ε ≤ 1) (l:1 ≤ L) :
    (∫ v in ε..L,augmentation (exponent n) v) ≤ L+2.12:=by
  have a:=exp_limits hn
  have ap:0 < exponent n:=by linarith [a.1]
  have ah:exponent n ≤ 1:=by linarith [a.2]
  have e:=u.trans l
  have d (x:ℝ) (hx:x ∈ uIcc ε L) :
      HasDerivAt (augmented (exponent n)) (augmentation (exponent n) x) x:=by
    rw [uIcc_of_le e] at hx
    exact augmentedD ap (p.trans_le hx.1)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt d (intOn (augmentationC _) p e)]
  exact (sub_le_self _ (augmented_nonneg ap ah p)).trans (augmented_high a.1 ah l)
lemma integrate_spare (hn:8 ≤ n) (p:0 < ε) (u:ε ≤ 1) :
    (∫ v in ε..1,surplus n v) ≤ 2/(n-1):=by
  have d (x:ℝ) (hx:x ∈ uIcc ε 1):HasDerivAt (spare n) (surplus n x) x:=by
    rw [uIcc_of_le u] at hx
    exact spareD hn (p.trans_le hx.1)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt d (intOn (surplusC _) p u),spare_one hn]
  exact sub_le_self _ (spare_ge hn p u)
namespace Schedule
variable (D:Schedule m L)
noncomputable def basic (n:ℕ) (E v:ℝ) :=
  factor n*D.pay v + (sigma n*beta n*E)*augmentation (exponent n) v
noncomputable def fee (n:ℕ) (v:ℝ) :=
  (factor n*0.65*D.total)*surplus n v
lemma intBasic (n:ℕ) (E:ℝ) (p:0 < x) (h:x ≤ v) :
    IntervalIntegrable (D.basic n E) volume x v :=
  ((D.intPay p h).const_mul _).add ((intOn (augmentationC _) p h).const_mul _)
lemma intFee (n:ℕ) (p:0 < x) (h:x ≤ v) :
    IntervalIntegrable (D.fee n) volume x v :=
  (intOn (surplusC _) p h).const_mul _
lemma basic_bound (hn:8 ≤ n) (ep:0 ≤ E) (p:0 < ε) (u:ε ≤ 1) (l:1 ≤ L) :
    (∫ v in ε..L,D.basic n E v) ≤
      factor n*(D.amount-D.total*bottom L)+sigma n*beta n*E*(L+2.12):=by
  have k:=u.trans l
  have s:0 < sigma n:=sig hn
  have b:=beta_pos hn
  unfold basic
  rw [intervalIntegral.integral_add ((D.intPay p k).const_mul _)
    ((intOn (augmentationC _) p k).const_mul _),intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (D.bill p k) (factor_pos hn).le)
    (mul_le_mul_of_nonneg_left (integrate_price hn p u l) (by positivity))
lemma fee_bound (hn:8 ≤ n) (p:0 < ε) (u:ε ≤ 1) :
    (∫ v in ε..1,D.fee n v) ≤ factor n*(1.3*D.total/(n-1)):=by
  have a:=D.last_nn
  have c:=factor_pos hn
  unfold fee
  rw [intervalIntegral.integral_const_mul]
  refine (mul_le_mul_of_nonneg_left (integrate_spare hn p u) (by positivity)).trans_eq ?_
  ring
end Schedule
end Tang.ArcIntegral
namespace Tang.ArcIntegral
open Tang.Path Tang.Mellin
open scoped ComplexConjugate
variable {m n:ℕ} {v L ε E:ℝ} {f:ℝ → ℝ}
namespace Schedule
variable (D:Schedule m L)
def Controlled (E:ℝ) (f:ℝ → ℝ) :=
  ∀ v ∈ Ioc (0:ℝ) L,f v ≤ v*Real.exp (v/2)*D.value v+Real.exp v*t v*E
noncomputable def result (n:ℕ) (E:ℝ) :=
  factor n*(D.amount+D.total*(L*Real.exp (L/2)*half L-bottom L)+half L+
    1.3*D.total/(n-1))+E*(1+sigma n*beta n*(L+2.12))
lemma base_control (hn:8 ≤ n) (ep:0 ≤ E) (c:D.Controlled E f)
    (hv:v ∈ Ioc (0:ℝ) L) :
    slope n v*f v ≤ slope n v*(v*Real.exp (v/2)*D.value v)+
      (sigma n*beta n*E)*augmentation (exponent n) v:=by
  refine (mul_le_mul_of_nonneg_left (c v hv) (slope_ge hn hv.1)).trans ?_
  rw [mul_add,← mul_assoc (slope n v) (Real.exp v*t v),mul_right_comm (sigma n*beta n) E]
  exact add_le_add_right (mul_le_mul_of_nonneg_right (augmentation_price hn hv.1) ep) _
lemma low_control (hn:8 ≤ n) (ep:0 ≤ E) (c:D.Controlled E f)
    (hv:v ∈ Ioc (0:ℝ) L) (lv:v ≤ 1) :
    slope n v*f v ≤ D.basic n E v + D.fee n v:=by
  have a:=(D.mono hv.2).trans_eq D.last
  refine (D.base_control hn ep c hv).trans ?_
  unfold basic fee pay
  linarith only [low_main hn hv.1 lv (D.nonneg v) a]
lemma high_control (hn:8 ≤ n) (ep:0 ≤ E) (c:D.Controlled E f)
    (hv:v ∈ Ioc (0:ℝ) L) (lv:1 ≤ v) :
    slope n v*f v ≤ D.basic n E v :=
  (D.base_control hn ep c hv).trans (add_le_add_left (high_main hn lv (D.nonneg v)) _)
lemma end_control (hn:8 ≤ n) (ep:0 ≤ E) (c:D.Controlled E f) (l:1 ≤ L) :
    weight n L*f L ≤ factor n*half L*(L*Real.exp (L/2)*D.total)+E:=by
  have p:=zero_lt_one.trans_le l
  have h:=c L ⟨p,le_refl L⟩
  rw [D.last] at h
  refine (mul_le_mul_of_nonneg_left h (weight_ge hn p)).trans ?_
  rw [mul_add,← mul_assoc (weight n L) (Real.exp L*t L),mul_comm (Real.exp L),← mul_assoc (weight n L) (t L)]
  have z:=D.last_nn
  exact add_le_add (mul_le_mul_of_nonneg_right (terminal_bound hn l) (by positivity))
    (mul_le_of_le_one_left ep (terminal_error hn l))
lemma inner_control (hn:8 ≤ n) (ep:0 ≤ E) (c:D.Controlled E f) (fc:ContinuousOn f (Ioi 0))
    (p:0 < ε) (u:ε ≤ 1) (l:1 ≤ L) :
    (∫ v in ε..L,slope n v*f v) ≤
      (∫ v in ε..L,D.basic n E v) + ∫ v in ε..1,D.fee n v:=by
  have m:IntervalIntegrable (fun v => slope n v*f v) volume ε 1:=intOn ((slopeC n).mul fc) p u
  have k:IntervalIntegrable (fun v => slope n v*f v) volume 1 L:=intOn ((slopeC n).mul fc) zero_lt_one l
  have a:=D.intBasic n E p u
  have b:=D.intBasic n E zero_lt_one l
  have e:=D.intFee n p u
  have w:=intervalIntegral.integral_mono_on_of_le_Ioo u m (a.add e)
    (fun v hv => D.low_control hn ep c ⟨p.trans hv.1,hv.2.le.trans l⟩ hv.2.le)
  have y:=intervalIntegral.integral_mono_on_of_le_Ioo l k b
    (fun v hv => D.high_control hn ep c ⟨zero_lt_one.trans hv.1,hv.2.le⟩ hv.1.le)
  rw [intervalIntegral.integral_add a e] at w
  rw [← intervalIntegral.integral_add_adjacent_intervals m k,
    ← intervalIntegral.integral_add_adjacent_intervals a b]
  linarith
lemma region (hn:8 ≤ n) (ep:0 ≤ E) (c:D.Controlled E f) (fc:ContinuousOn f (Ioi 0))
    (p:0 < ε) (u:ε ≤ 1) (l:1 ≤ L) :
    weight n L*f L + (∫ v in ε..L,slope n v*f v) + weight n L ≤ D.result n E:=by
  rw [result]
  linarith only [D.end_control hn ep c l,D.inner_control hn ep c fc p u l,
    D.basic_bound hn ep p u l,D.fee_bound hn p u,terminal_bound hn l]
end Schedule
end Tang.ArcIntegral
namespace Tang.ArcIntegral
open Tang.Path Tang.Mellin
open scoped ComplexConjugate
variable {n:ℕ} {p:ℂ[X]} {F g:ℂ → ℂ} {v ε L u:ℝ}
noncomputable def velocity (n:ℕ) (g:ℂ → ℂ) (v:ℝ) :=
  slow n v*(1-x n g v^2+y n g v^2)
noncomputable def energy (n:ℕ) (g:ℂ → ℂ) (v:ℝ) :=
  W n v*(1-x n g v^2)
lemma slowdown (np:0 < (n:ℝ)) (v:ℝ) :
    HasDerivAt (fun v => -(n:ℝ)*slow n v) (slow n v) v:=by
  refine ((((hasDerivAt_id' v).neg.div_const n).exp).const_mul _).congr_deriv ?_
  rw [Pi.neg_apply,slow]
  field_simp
lemma pathD (S:Spin n p F g) (hv:0 ≤ v) :
    HasDerivAt (phiCost n p F) (velocity n g v) v:=by
  have d:=Complex.reCLM.hasFDerivAt.comp_hasDerivAt v (S.pathD hv)
  have e:=(slowdown S.toInverse.pos v).sub d
  have eq:phiCost n p F = (fun v => -(n:ℝ)*slow n v) -
      (Complex.reCLM ∘ fun v => -(n:ℂ)*z p F v):=by
    funext w
    simp only [phiCost,Pi.sub_apply,Function.comp_apply,Complex.reCLM_apply,
      Complex.mul_re,Complex.neg_re,Complex.natCast_re,Complex.neg_im,Complex.natCast_im]
    ring
  rw [eq]
  refine e.congr_deriv ?_
  rw [Complex.reCLM_apply,signedSpeed,velocity]
  ring
lemma phiC (S:Spin n p F g):ContinuousOn (phiCost n p F) (Ioi 0) :=
  fun _ hv => (pathD S (le_of_lt hv)).continuousAt.continuousWithinAt
lemma velocityC (S:Spin n p F g):ContinuousOn (velocity n g) (Ioi 0):=by
  have c:=(driftC S.hardy n).mono Ioi_subset_Ici_self
  have a:ContinuousOn (x n g) (Ioi 0):=Complex.continuous_re.comp_continuousOn c
  have b:ContinuousOn (y n g) (Ioi 0):=Complex.continuous_im.comp_continuousOn c
  have e:Continuous (slow n):=by unfold slow;fun_prop
  exact e.continuousOn.mul ((continuousOn_const.sub (a.pow 2)).add (b.pow 2))
lemma energyInt (S:Spin n p F g) (p0:0 ≤ ε) (k:ε ≤ L) :
    IntervalIntegrable (energy n g) volume ε L :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le k).mpr
    (S.chargeIdentity.1.mono_set fun _ h => p0.trans_lt h.1)
lemma energy_compare (hn:8 ≤ n) (g:ℂ → ℂ) (hv:0 < v) :
    energy n g v ≤ weight n v * velocity n g v:=by
  rw [energy,velocity,← mul_assoc,← factorization]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg _)) (Wpos hn hv)
lemma core (S:Spin n p F g) (p0:0 < ε) (k:ε ≤ L) :
    (∫ v in ε..L,energy n g v) ≤ weight n L*phiCost n p F L-
      weight n ε*phiCost n p F ε + ∫ v in ε..L,slope n v*phiCost n p F v:=by
  have w:ContinuousOn (weight n) (Ioi 0) :=
    fun _ h => (weightD _ h).continuousAt.continuousWithinAt
  have wi:=intOn (w.mul (velocityC S)) p0 k
  have b:=intervalIntegral.integral_mono_on_of_le_Ioo k (energyInt S p0.le k) wi
    (fun v hv => energy_compare S.high g (p0.trans hv.1))
  have c:=(show uIcc ε L ⊆ Ioi 0 from by
    rw [uIcc_of_le k]
    exact fun v h => p0.trans_le h.1)
  have r:Ioo (min ε L) (max ε L) ⊆ Ioi 0:=by
    rw [min_eq_left k]
    exact fun v h => p0.trans h.1
  have e:=intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (u':=-slope n) (v':=velocity n g) (w.mono c) ((phiC S).mono c)
    (fun v hv => weightD _ (r hv)) (fun v hv => pathD S (le_of_lt (r hv)))
    (intOn (slopeC _) p0 k).neg (intOn (velocityC S) p0 k)
  simp only [Pi.neg_apply,neg_mul,intervalIntegral.integral_neg,sub_neg_eq_add] at e
  exact b.trans_eq e
lemma tail (S:Spin n p F g) (p0:0 < L) (k:L ≤ u) :
    (∫ v in L..u,energy n g v) ≤ weight n L:=by
  have b:=intOn (slopeC n) p0 k
  have d:=intervalIntegral.integral_eq_sub_of_hasDerivAt (f:=weight n) (f':=-slope n)
    (fun v hv => weightD n (p0.trans_le (show v ∈ Icc L u by rwa [uIcc_of_le k] at hv).1)) b.neg
  simp only [Pi.neg_apply,intervalIntegral.integral_neg] at d
  refine (intervalIntegral.integral_mono_on_of_le_Ioo k (energyInt S p0.le k) b
    (fun v hv => tail_majorant S.high (p0.trans hv.1))).trans ?_
  linarith [weight_ge S.high (p0.trans_le k)]
end Tang.ArcIntegral
namespace Tang.ArcIntegral
open Tang.Path Tang.Mellin
open scoped ComplexConjugate
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e67064d28576734b65a5dde374985c7cf3a27db1/proofs/mo-97040.lean#L44-L49 (via LTS Wiki)
lemma continuousOn_primitive_right {a b:ℝ} (hab:a ≤ b) {f:ℝ → ℝ}
    (hf:IntervalIntegrable f volume a b) :
    ContinuousOn (fun x => ∫ y in x..b,f y) (Icc a b):=by
  have hp:=intervalIntegral.continuousOn_primitive_interval' hf right_mem_uIcc
  rw [uIcc_of_le hab] at hp
  exact hp.neg.congr fun x _ => by simp [intervalIntegral.integral_symm b x]
variable {m n:ℕ} {p:ℂ[X]} {F g:ℂ → ℂ} {v ε L u E R:ℝ}
lemma start_weight (hn:8 ≤ n) (hv:0 < v) (h:v ≤ 1) :
    weight n v*v ≤ 1.59*sigma n*t v^(exponent n):=by
  have p:=tPos hv
  have q:0 < sigma n:=sig hn
  rw [weight,wt,beta,neg_sub]
  have k:=mul_le_mul_of_nonneg_left (ArcError.time_small hv.le h)
    (by positivity:0 ≤ sigma n*t v^(exponent n-1))
  have e:t v^(exponent n-1)*t v = t v^(exponent n):=by
    rw [Real.rpow_sub_one p.ne',div_mul_cancel₀ _ p.ne']
  linarith [congrArg (fun x => 1.59*sigma n*x) e,mul_nonneg q.le hv.le]
lemma front_limit (hn:8 ≤ n) :
    Tendsto (fun ε => t ε^(exponent n)) (𝓝[>] 0) (𝓝 0):=by
  have h:Tendsto t (𝓝[>] 0) (𝓝 0):=by
    have a:=tc.continuousWithinAt (x:=(0:ℝ)) (s:=Ioi 0) |>.tendsto
    rwa [show t 0 = 0 by simp [t]] at a
  exact h.rpow_const_nhds_zero (by linarith [(exp_limits hn).1])
lemma energy_limit (S:Spin n p F g) (hu:0 < u) :
    Tendsto (fun ε => ∫ v in ε..u,energy n g v) (𝓝[>] 0)
      (𝓝 (∫ v in (0:ℝ)..u,energy n g v)):=by
  have e:=continuousOn_primitive_right hu.le (energyInt S le_rfl hu.le)
  have t:Tendsto (fun x => x) (𝓝[>] (0:ℝ)) (𝓝[Icc 0 u] 0):=by
    refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_id.mono_left nhdsWithin_le_nhds,?_⟩
    filter_upwards [Ioo_mem_nhdsGT hu] with x hx using ⟨hx.1.le,hx.2.le⟩
  exact (e _ (left_mem_Icc.mpr hu.le)).tendsto.comp t
namespace Schedule
variable (D:Schedule m L)
lemma truncated (S:Spin n p F g) (ep:0 ≤ E) (rp:0 ≤ R) (l:1 ≤ L)
    (c:D.Controlled E (phiCost n p F)) (p0:0 < ε) (e:ε ≤ 1) (h:L ≤ u)
    (lo:-phiCost n p F ε ≤ R*ε) :
    (∫ v in ε..u,energy n g v) ≤ D.result n E + (1.59*sigma n*R)*t ε^(exponent n):=by
  have b:=e.trans l
  have a:=zero_lt_one.trans_le l
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (energyInt S p0.le b) (energyInt S a.le h)]
  have j:=mul_le_mul_of_nonneg_right (start_weight S.high p0 e) rp
  have k:=mul_le_mul_of_nonneg_left lo (weight_ge S.high p0)
  linarith only [D.region S.high ep c (phiC S) p0 e l,core S p0 b,tail S a h,j,k]
theorem energy_bound (S:Spin n p F g) (ep:0 ≤ E) (rp:0 ≤ R) (l:1 ≤ L)
    (c:D.Controlled E (phiCost n p F))
    (lo:∀ ε ∈ Ioc (0:ℝ) 1,-phiCost n p F ε ≤ R*ε) :
    kappa n g ≤ D.result n E:=by
  have h:Tendsto (fun u => ∫ v in (0:ℝ)..u,energy n g v) atTop (𝓝 (kappa n g)):=by
    rw [← S.chargeIdentity.2]
    exact intervalIntegral_tendsto_integral_Ioi _ S.chargeIdentity.1 tendsto_id
  apply le_of_tendsto h
  filter_upwards [eventually_ge_atTop L] with u hu
  have p:=(zero_lt_one.trans_le l).trans_le hu
  have q:=((front_limit S.high).const_mul (1.59*sigma n*R)).const_add (D.result n E)
  rw [mul_zero,add_zero] at q
  apply le_of_tendsto_of_tendsto (energy_limit S p) q
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
  exact D.truncated S ep rp l c hε.1 hε.2.le hu (lo ε ⟨hε.1,hε.2.le⟩)
end Schedule
end Tang.ArcIntegral
namespace Tang.ArcIntegral
open Tang.Path Tang.Mellin
open scoped ComplexConjugate
variable {m n:ℕ} {p:ℂ[X]} {F g:ℂ → ℂ} {v L A U J Q r C a:ℝ}
lemma lower_velocity (T:ArcError.Test n p F g A U J Q r) (hv:v ∈ Ioc (0:ℝ) 1) :
    -phiCost n p F v ≤ ArcError.peak U J * v:=by
  have h:=T.span_small hv.1.le hv.2
  rw [ArcError.span] at h
  have e:=mul_le_mul_of_nonneg_left (Complex.re_le_norm (1-z p F v)) T.np.le
  rw [Complex.sub_re,Complex.one_re] at e
  rw [phiCost]
  linarith [mul_le_mul_of_nonneg_left (ArcError.slow_unit n hv.1.le) T.np.le]
namespace Schedule
variable (D:Schedule m L)
theorem estimate (T:ArcError.Test n p F g A U J Q r) (l:1 ≤ L)
    (e:ArcError.errorSize n A U J Q r < 1) (ha:|T.β.arg| ≤ a) (cp:0 < C)
    (cover:∀ s ∈ Ioc (0:ℝ) L,Bin.Reading n p F Q a r (s/n) C (D.value s)) :
    kappa n g ≤ D.result n (ArcError.relativeError n A U J Q r/C):=by
  have u:0 ≤ ArcError.peak U J:=add_nonneg (sq_nonneg _) T.nnJ
  refine D.energy_bound T.S (div_nonneg (T.error_nonneg e) cp.le) u l ?_
    (fun _ h => lower_velocity T h)
  intro v hv
  have c:=Bin.covered T e ha cp (fun x _ => D.nonneg x) (D.mono.monotoneOn _) cover hv
  simpa only [phiCost,div_eq_mul_inv,mul_assoc] using c
noncomputable def oldBound (n:ℕ) (Q E:ℝ) :=
  factor n*(D.amount+D.total*(L*Real.exp (L/2)*half L-bottom L)+(1+Q/2)*half L+
    1.3*D.total/(n-1))+E*(1+sigma n*beta n*(L+2.12))
lemma gain (n:ℕ) (Q E:ℝ) :
    D.oldBound n Q E = D.result n E + factor n*Q/2*half L:=by
  rw [oldBound,result]
  ring
theorem old_estimate (T:ArcError.Test n p F g A U J Q r) (l:1 ≤ L)
    (e:ArcError.errorSize n A U J Q r < 1) (ha:|T.β.arg| ≤ a) (cp:0 < C)
    (cover:∀ s ∈ Ioc (0:ℝ) L,Bin.Reading n p F Q a r (s/n) C (D.value s)) :
    kappa n g ≤ D.oldBound n Q (ArcError.relativeError n A U J Q r/C):=by
  rw [gain]
  refine (D.estimate T l e ha cp cover).trans (le_add_of_nonneg_right ?_)
  have h:=half_ge (zero_lt_one.trans_le l)
  have f:=factor_pos T.S.high
  have q:=T.nnQ
  positivity
theorem reject (T:ArcError.Test n p F g A U J Q r) (l:1 ≤ L)
    (e:ArcError.errorSize n A U J Q r < 1) (ha:|T.β.arg| ≤ a) (cp:0 < C)
    (cover:∀ s ∈ Ioc (0:ℝ) L,Bin.Reading n p F Q a r (s/n) C (D.value s))
    (k:D.result n (ArcError.relativeError n A U J Q r/C) < kappa n g):False :=
  k.not_ge (D.estimate T l e ha cp cover)
end Schedule
end Tang.ArcIntegral
end
section
namespace Tang.Zoom
open Tang.Path Tang.Mellin
open scoped ComplexConjugate
open Tang.PairInterp Finset
variable {m n:ℕ} {z:Fin m → ℂ} {P:ℂ[X]}
noncomputable def tilted (n:ℕ) (z:Fin m → ℂ) (j:Fin m) (v:ℂ) (r:ℝ) :=
  base z j / (n*Real.sinh (z j).re) *
    (originWeight n (z j) (slope z j-n*r)*v).re
lemma pair_im (n:ℕ) (z:Fin m → ℂ) (j:Fin m) (v:ℂ) :
    (pair n z j v 0).im = (base z j / Real.sinh (z j).re) *
      (2*(kernel n (radial (z j)) (-phase (z j))*v).im):=by
  have e:kernel n (radial (z j)) (phase (z j)) =
      conj (kernel n (radial (z j)) (-phase (z j))):=by
    rw [radial,conj_kernel,conj_phase]
  rw [pair,zero_sub,neg_neg,e,← map_mul,rest_zero,radial,← Complex.ofReal_sinh,
    ← Complex.ofReal_div,Complex.im_ofReal_mul,Complex.sub_im,Complex.conj_im]
  ring
lemma origin_shift (n:ℕ) (u v:ℂ) (r s:ℝ) :
    (originWeight n u (r-s)*v).re =
      (originWeight n u r*v).re + 2*s*(kernel n (radial u) (-phase u)*v).im:=by
  rw [origin_eq,origin_eq]
  simp only [Complex.mul_re,Complex.add_re,Complex.add_im,Complex.mul_im,
    Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,show Complex.re 2 = 2 by norm_num,
    show Complex.im 2 = 0 by norm_num]
  ring
lemma tilted_eq (np:2 ≤ n) (z:Fin m → ℂ) (j:Fin m) (v:ℂ) (r:ℝ) :
    tilted n z j v r =
      origin n z j v / n + r*(pair n z j v 0).im:=by
  have nz:(n:ℝ) ≠ 0:=Nat.cast_ne_zero.mpr (by omega)
  rw [tilted,origin_shift,pair_im,origin]
  field_simp
theorem pressure (np:2 ≤ n) (mn:n/2 = m)
    (a:∀ i,0 < (z i).re) (d:Function.Injective (fun i => (z i).re))
    (r:P.eval 0 = 0) (deg:P.natDegree < n)
    (reflect:∀ i,V n P (-conj (z i)) = -conj (V n P (z i))) (l:ℝ) :
    target n P 0 + l * (V n P 0).im =
      ∑ j,tilted n z j (quotient n P z j) l:=by
  rw [target,ite_eq_left rfl,(originalD np mn a d r deg reflect).deriv,Complex.ofReal_re,
    interpolate np mn a d r deg reflect 0,Complex.im_sum,Finset.mul_sum,Finset.sum_div,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => (tilted_eq np _ _ _ _).symm
open Tang.Mirror
variable {p:ℂ[X]} {F g:ℂ → ℂ}
theorem phasePressure (M:Tang.Mirror.Data n p F g) (mn:n/2 = m)
    (a:∀ i,0 < (z i).re) (d:Function.Injective (fun i => (z i).re)) (l:ℝ) :
    2*(initial g*conj M.β).re/(1+M.size)-M.β.re + 2*l*M.β.im =
      ∑ j,tilted n z j (quotient n M.body z j) l:=by
  have np:2 ≤ n:=by have:=M.S.high; omega
  have h:(V n M.body 0).im = 2*M.β.im:=by
    rw [V,mul_zero,zero_div,neg_zero,Complex.exp_zero,one_mul,
      M.body_one,Complex.sub_im,Complex.conj_im]
    ring
  rw [← pressure np mn a d M.body_zero M.body_degree (fun i => M.reflection _) l,
    h,M.price_zero]
  ring
end Tang.Zoom
namespace Tang.Zoom
open Tang.Path Tang.Mellin
open scoped ComplexConjugate
open Tang.PairInterp
open Complex (sinh cosh I)
variable {u:ℂ} {m n:ℕ}
noncomputable def turn (u:ℂ):=(cosh (conj u)-1)/(dist0 u:ℂ)
noncomputable def signKernel (n:ℕ) (u:ℂ) :=
  turn u * (if n%2 = 0 then 1 else cosh (u/2))
lemma cross (u:ℂ):2 * sinh (u/2) * sinh (conj u/2) = dist0 u:=by
  have left:u/2 + conj u/2 = radial u:=by
    linear_combination -(point_eq u)/2 - (mirror_eq u)/2
  have right:u/2 - conj u/2 = PairInterp.phase u:=by
    linear_combination -(point_eq u)/2 + (mirror_eq u)/2
  have a:=congrArg cosh left
  have b:=congrArg cosh right
  rw [Complex.cosh_add] at a
  rw [Complex.cosh_sub,PairInterp.phase,Complex.cosh_mul_I] at b
  rw [dist0,Complex.ofReal_sub,Complex.ofReal_cosh,Complex.ofReal_cos]
  unfold radial at a
  linear_combination a-b
lemma turn_half (h:0 < u.re):turn u * sinh (u/2) = sinh (conj u/2):=by
  have p:(dist0 u:ℂ) ≠ 0:=Complex.ofReal_ne_zero.mpr (dist_pos h).ne'
  have s:cosh (conj u)-1 = 2 * sinh (conj u/2)^2:=by
    have t:=Complex.cosh_two_mul (conj u/2)
    rw [mul_div_cancel₀ _ (by norm_num:(2:ℂ) ≠ 0)] at t
    linear_combination t + Complex.cosh_sq_sub_sinh_sq (conj u/2)
  rw [turn,s]
  field_simp
  linear_combination sinh (conj u/2)*cross u
lemma turn_odd (h:0 < u.re) :
    cosh (conj u/2) + 2*I*((-(Real.sin u.im/dist0 u):ℝ):ℂ)*sinh (conj u/2) =
      turn u * cosh (u/2):=by
  have p:(dist0 u:ℂ) ≠ 0:=Complex.ofReal_ne_zero.mpr (dist_pos h).ne'
  have nz:sinh (u/2) ≠ 0:=by
    intro e
    apply p
    rw [← cross,e,mul_zero,zero_mul]
  have right:u/2 - conj u/2 = PairInterp.phase u:=by
    linear_combination -(point_eq u)/2 + (mirror_eq u)/2
  have t:=congrArg sinh right
  rw [Complex.sinh_sub,PairInterp.phase,Complex.sinh_mul_I] at t
  apply mul_left_cancel₀ nz
  rw [← mul_assoc _ (turn u),mul_comm _ (turn u),turn_half h,
    Complex.ofReal_neg,Complex.ofReal_div,Complex.ofReal_sin]
  field_simp
  linear_combination (dist0 u:ℂ)*t - I*Complex.sin u.im*cross u
lemma clean_factor (n:ℕ) (h:0 < u.re) :
    originWeight n u (-(Real.sin u.im/dist0 u)) = signKernel n u:=by
  rw [originWeight,signKernel]
  split_ifs
  · have p:(dist0 u:ℂ) ≠ 0:=Complex.ofReal_ne_zero.mpr (dist_pos h).ne'
    rw [mul_one,turn,← mirror_eq,Complex.cosh_sub,PairInterp.phase,
      Complex.cosh_mul_I,Complex.sinh_mul_I,Complex.ofReal_neg,Complex.ofReal_div,
      Complex.ofReal_sin,Complex.ofReal_cos]
    field_simp
    rw [dist0,Complex.ofReal_sub,Complex.ofReal_cosh,Complex.ofReal_cos,radial]
    linear_combination -Complex.sin_sq_add_cos_sq (u.im:ℂ)
  exact turn_odd h
lemma turn_norm (h:0 < u.re):‖turn u‖ = 1:=by
  have nz:sinh (u/2) ≠ 0:=by
    intro e
    apply Complex.ofReal_ne_zero.mpr (dist_pos h).ne'
    rw [← cross,e,mul_zero,zero_mul]
  have t:=congrArg norm (turn_half h)
  rw [norm_mul,show conj u/2 = conj (u/2) by rw [map_div₀,map_ofNat],Complex.sinh_conj,Complex.norm_conj] at t
  exact mul_right_cancel₀ (norm_ne_zero_iff.mpr nz) (t.trans (one_mul _).symm)
lemma norm_half (u:ℂ):‖cosh (u/2)‖ ≤ Real.cosh (u.re/2):=by
  rw [Complex.cosh,Real.cosh_eq,norm_div,Complex.norm_ofNat]
  refine div_le_div_of_nonneg_right ((norm_add_le (Complex.exp (u/2)) (Complex.exp (-(u/2)))).trans_eq ?_) (by norm_num:(0:ℝ) ≤ 2)
  rw [Complex.norm_exp,Complex.norm_exp,Complex.neg_re,Complex.div_ofNat_re]
noncomputable def radialK (n:ℕ) (X:ℝ) :=
  if n%2 = 0 then (1:ℝ) else Real.cosh (X/2)
lemma clean_norm (n:ℕ) (h:0 < u.re) :
    ‖signKernel n u‖ ≤ radialK n u.re:=by
  rw [signKernel,norm_mul,turn_norm h,one_mul,radialK]
  split_ifs
  · exact (norm_one:‖(1:ℂ)‖ = 1).le
  exact norm_half u
noncomputable def angleShift (n:ℕ) (z:Fin m → ℂ) :=
  (∑ i,Real.sin (z i).im/dist0 (z i))/n
lemma angleShift_eq (np:2 ≤ n) (z:Fin m → ℂ) (j:Fin m) :
    slope z j-n*angleShift n z = -(Real.sin (z j).im/dist0 (z j)):=by
  have nz:(n:ℝ) ≠ 0:=Nat.cast_ne_zero.mpr (by omega)
  rw [angleShift,mul_div_cancel₀ _ nz,PairInterp.slope]
  linear_combination Finset.sum_erase_add _ (fun i => Real.sin (z i).im/dist0 (z i))
    (Finset.mem_univ j)
noncomputable def signedCard (n:ℕ) (z:Fin m → ℂ) (j:Fin m) :=
  (amplitude n z 0 j:ℂ)*signKernel n (z j)/rest z j (z j)
lemma shifted_card (np:2 ≤ n) {z:Fin m → ℂ} (a:∀ i,0 < (z i).re)
    (j:Fin m) (P:ℂ[X]) :
    tilted n z j (quotient n P z j) (angleShift n z) =
      (signedCard n z j * V n P (z j)).re:=by
  have k:signedCard n z j * V n P (z j) =
      (amplitude n z 0 j:ℂ) * (signKernel n (z j)*quotient n P z j):=by
    rw [signedCard,quotient]
    ring
  rw [tilted,angleShift_eq np,clean_factor n (a j),k,Complex.re_ofReal_mul,amplitude,
    rest_zero,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (base_pos a j)]
open Tang.Mirror
variable {p:ℂ[X]} {F g:ℂ → ℂ}
theorem common_pressure (M:Tang.Mirror.Data n p F g) (mn:n/2 = m)
    {z:Fin m → ℂ} (a:∀ i,0 < (z i).re)
    (d:Function.Injective (fun i => (z i).re)) :
    target n M.body 0 + 2*angleShift n z*M.β.im =
      ∑ j,(signedCard n z j * V n M.body (z j)).re:=by
  have np:2 ≤ n:=by have:=M.S.high; omega
  rw [M.price_zero,phasePressure M mn a d]
  exact Finset.sum_congr rfl fun j _ => shifted_card np a j M.body
end Tang.Zoom
namespace Tang.Zoom
open Tang.Path Tang.Mellin
open scoped ComplexConjugate
open Tang.PairInterp Tang.Mirror Finset
variable {m n:ℕ} {u:ℂ} {k q Q:ℝ} {z:Fin m → ℂ}
noncomputable def tax (n:ℕ) (k Q x:ℝ) :=
  (2*k*(n*(1-Real.exp (-x)))+k^2*Q)/((n:ℝ)^2*Real.exp (-x))
noncomputable def turnRate (n:ℕ) (k Q x:ℝ) :=
  Real.sqrt (tax n k Q x)/(Real.cosh x-1)/n
noncomputable def gain (n:ℕ) (k Q x:ℝ) :=
  tax n k Q x / (2*(Real.cosh x-1))
noncomputable def boost (n:ℕ) (k Q q:ℝ) (X:Fin m → ℝ) :=
  ∏ i,(1+gain n k Q (X i)*q)
lemma tax_nn (x:ℝ) (p:0 < x) (hk:0 ≤ k) (hQ:0 ≤ Q) :
    0 ≤ tax n k Q x:=by
  have h:0 ≤ 1-Real.exp (-x):=sub_nonneg.mpr
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr p.le))
  unfold tax
  positivity
lemma gain_nn (x:ℝ) (p:0 < x) (hk:0 ≤ k) (hQ:0 ≤ Q) :
    0 ≤ gain n k Q x :=
  div_nonneg (tax_nn _ p hk hQ) (mul_nonneg (by norm_num) (sub_nonneg.mpr (Real.one_le_cosh _)))
lemma chord_tax (np:0 < (n:ℝ)) (hq:0 ≤ q) (hl:q ≤ Q)
    (h:delta u 0 ≤ angleBudget n (k*q) u.re 0) :
    delta u 0 ≤ tax n k Q u.re * q:=by
  rw [angleBudget,neg_zero,Real.exp_zero,mul_one] at h
  refine h.trans ((min_le_right _ _).trans ?_)
  rw [tax,div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (by
    linear_combination k^2*q*hl) (by positivity)
lemma node_gain (np:0 < (n:ℝ)) (hu:0 < u.re) (hq:0 ≤ q) (hl:q ≤ Q)
    (h:delta u 0 ≤ angleBudget n (k*q) u.re 0) :
    dist0 u ≤ (Real.cosh u.re-1)*(1+gain n k Q u.re*q):=by
  have c:=chord_tax np hq hl h
  rw [delta,Complex.zero_im,sub_zero] at c
  have cp:=sub_pos.mpr (Real.one_lt_cosh.mpr hu.ne')
  rw [gain,dist0,mul_add,mul_one,← mul_assoc,mul_div_assoc',mul_comm (_-1)]
  field_simp
  linarith
lemma node_shift (np:0 < (n:ℝ)) (hu:0 < u.re) (hk:0 ≤ k)
    (hq:0 ≤ q) (hl:q ≤ Q)
    (h:delta u 0 ≤ angleBudget n (k*q) u.re 0) :
    |Real.sin u.im / dist0 u| / n ≤ turnRate n k Q u.re * Real.sqrt q:=by
  have c:=(delta_sin u 0).trans ((min_le_right _ _).trans
    (Real.sqrt_le_sqrt (chord_tax np hq hl h)))
  rw [Complex.zero_im,sub_zero,Real.sqrt_mul (tax_nn _ hu hk (hq.trans hl))] at c
  rw [abs_div,abs_of_pos (dist_pos hu),turnRate,div_mul_eq_mul_div,div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (div_le_div₀ (by positivity) c
    (sub_pos.mpr (Real.one_lt_cosh.mpr hu.ne'))
    (sub_le_sub_left (Real.cos_le_one _) _)) np.le
lemma total_shift (np:0 < (n:ℝ)) (a:∀ i,0 < (z i).re) (hk:0 ≤ k)
    (hq:0 ≤ q) (hl:q ≤ Q)
    (h:∀ i,delta (z i) 0 ≤ angleBudget n (k*q) (z i).re 0) :
    |angleShift n z| ≤ (∑ i,turnRate n k Q (z i).re) * Real.sqrt q:=by
  rw [angleShift,abs_div,abs_of_pos np,Finset.sum_mul]
  refine (div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) np.le).trans ?_
  rw [Finset.sum_div]
  exact Finset.sum_le_sum fun i _ => node_shift np (a i) hk hq hl (h i)
lemma product_line (s:Finset (Fin m)) (f:Fin m → ℝ) (h:∀ i,0 ≤ f i)
    (hq:0 ≤ q) (hl:q ≤ Q) :
    Q*(∏ i ∈ s,(1+f i*q)) ≤ Q-q+q*∏ i ∈ s,(1+f i*Q):=by
  have hQ:=hq.trans hl
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hs:1 ≤ ∏ i ∈ s,(1+f i*Q):=Finset.one_le_prod₀ fun j _ => le_add_of_nonneg_right (mul_nonneg (h j) hQ)
    have u:=h i
    rw [Finset.prod_insert hi,Finset.prod_insert hi]
    linear_combination (1+f i*q)*ih + f i*q*(Q-q)*hs
end Tang.Zoom
namespace Tang.Zoom
open Tang.Path Tang.Mellin
open scoped ComplexConjugate
open Tang.PairInterp Tang.Mirror Finset
variable {m n:ℕ} {k q Q:ℝ} {z:Fin m → ℂ} {X:Fin m → ℝ}
noncomputable def separation (X:Fin m → ℝ) (j:Fin m) :=
  ∏ i ∈ Finset.univ.erase j,(Real.cosh (X i)-1)/|Real.cosh (X i)-Real.cosh (X j)|
noncomputable def radialWeight (n:ℕ) (X:Fin m → ℝ) (j:Fin m) :=
  separation X j * radialK n (X j) / (n*Real.sinh (X j))
lemma separation_nn (X:Fin m → ℝ) (j:Fin m):0 ≤ separation X j :=
  Finset.prod_nonneg fun _ _ => div_nonneg (sub_nonneg.mpr (Real.one_le_cosh _)) (abs_nonneg _)
lemma radialK_nn (n:ℕ) (x:ℝ):0 ≤ radialK n x:=by
  rw [radialK]
  split
  · exact zero_le_one
  exact (Real.cosh_pos _).le
lemma radialWeight_nn (n:ℕ) (X:Fin m → ℝ) (j:Fin m) (hp:0 < X j) :
    0 ≤ radialWeight n X j :=
  div_nonneg (mul_nonneg (separation_nn X j) (radialK_nn _ _))
    (mul_nonneg (Nat.cast_nonneg _) (Real.sinh_pos_iff.mpr hp).le)
lemma prod_cut {f:Fin m → ℝ} (h:∀ i,1 ≤ f i) (j:Fin m) :
    (∏ i ∈ Finset.univ.erase j,f i) ≤ ∏ i,f i:=by
  have p:=Finset.one_le_prod₀ (s:=Finset.univ.erase j) (f:=f) fun i _ => h i
  conv_rhs => rw [← Finset.prod_erase_mul _ f (Finset.mem_univ j)]
  exact le_mul_of_one_le_right (zero_le_one.trans p) (h j)
lemma common_product (np:0 < (n:ℝ)) (a:∀ i,0 < (z i).re)
    (inj:Function.Injective (fun i => (z i).re)) (hk:0 ≤ k)
    (hq:0 ≤ q) (hl:q ≤ Q)
    (e:∀ i,delta (z i) 0 ≤ angleBudget n (k*q) (z i).re 0) (j:Fin m) :
    ‖rest z j 0‖/‖rest z j (z j)‖ ≤
      boost n k Q q (fun i => (z i).re) * separation (fun i => (z i).re) j:=by
  let X:=fun i => (z i).re
  let A:=fun i => 1 + gain n k Q (X i)*q
  have hA:∀ i,1 ≤ A i:=fun i =>
    le_add_of_nonneg_right (mul_nonneg (gain_nn _ (a i) hk (hq.trans hl)) hq)
  apply le_trans _ (mul_le_mul_of_nonneg_right (prod_cut hA j) (separation_nn X j))
  rw [rest,rest,norm_prod,norm_prod,← Finset.prod_div_distrib,separation,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod₀ (fun _ _ => by positivity) (fun i hi => ?_)
  rw [pole_zero,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (dist_pos (a i)),
    ← mul_div_assoc,mul_comm (A i)]
  exact div_le_div₀ ((dist_pos (a i)).le.trans (node_gain np (a i) hq hl (e i)))
    (node_gain np (a i) hq hl (e i))
    (abs_gap a inj (Finset.mem_erase.mp hi).1) (pole_lower _ _)
lemma card_norm (np:0 < (n:ℝ)) (a:∀ i,0 < (z i).re)
    (inj:Function.Injective (fun i => (z i).re)) (hk:0 ≤ k)
    (hq:0 ≤ q) (hl:q ≤ Q)
    (e:∀ i,delta (z i) 0 ≤ angleBudget n (k*q) (z i).re 0) (j:Fin m) :
    ‖signedCard n z j‖ ≤ boost n k Q q (fun i => (z i).re) *
      radialWeight n (fun i => (z i).re) j:=by
  have s:=Real.sinh_pos_iff.mpr (a j)
  have h:=common_product np a inj hk hq hl e j
  have pos:0 ≤ amplitude n z 0 j:=by unfold amplitude; positivity
  rw [signedCard,norm_div,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg pos,
    amplitude,radialWeight]
  calc
    _ = ‖rest z j 0‖/‖rest z j (z j)‖ * ‖signKernel n (z j)‖ /
        (n*Real.sinh (z j).re):=by ring
    _ ≤ _:=by
      rw [← mul_div_assoc,← mul_assoc]
      exact div_le_div_of_nonneg_right
        (mul_le_mul h (clean_norm n (a j)) (norm_nonneg _)
          ((by positivity:0 ≤ ‖rest z j 0‖/‖rest z j (z j)‖).trans h))
        (by positivity)
end Tang.Zoom
namespace Tang.Zoom
open Tang.Path Tang.Mellin
open scoped ComplexConjugate
open Tang.PairInterp
open Complex (cosh)
variable {m n:ℕ} {d:ℝ} {u:ℂ}
noncomputable def leadingRe (x d:ℝ):=Real.cosh x*(1-d/2)-1
noncomputable def kernelPhase (n:ℕ) (x d:ℝ) :=
  Real.sinh x*Real.sqrt d/leadingRe x d +
    if n%2 = 0 then 0 else
      Real.sinh (x/2)*(Real.sqrt d/2)/(Real.cosh (x/2)*Real.sqrt (1-d/4))
lemma cosh_xy (u:ℂ) :
    (cosh u).re = Real.cosh u.re*Real.cos u.im ∧
    (cosh u).im = Real.sinh u.re*Real.sin u.im:=by
  have e:cosh u = (Real.cosh u.re:ℂ)*Real.cos u.im+
      (Real.sinh u.re:ℂ)*(Real.sin u.im*Complex.I):=by
    conv_lhs => rw [← Complex.re_add_im u]
    rw [Complex.cosh_add,Complex.cosh_mul_I,Complex.sinh_mul_I,Complex.ofReal_cosh,
      Complex.ofReal_cos,Complex.ofReal_sinh,Complex.ofReal_sin]
  simp only [e,Complex.add_re,Complex.add_im,
    Complex.re_ofReal_mul,Complex.im_ofReal_mul,Complex.ofReal_re,Complex.ofReal_im,
    Complex.I_re,Complex.I_im]
  constructor <;> ring
lemma even_phase (hu:0 < u.re) (hd:delta u 0 ≤ d)
    (h:0 < leadingRe u.re d) :
    ∃ θ,Polar (turn u) θ ∧ |θ| ≤ Real.sinh u.re*Real.sqrt d/leadingRe u.re d:=by
  refine ⟨_,(polar_arg _).div (polar_ofReal (dist_pos hu).le),?_⟩
  rw [sub_zero]
  apply phase_box h
  · rw [Complex.sub_re,Complex.one_re,Complex.cosh_conj,Complex.conj_re,
      (cosh_xy u).1,leadingRe]
    rw [delta,Complex.zero_im,sub_zero] at hd
    linarith [mul_le_mul_of_nonneg_left (show 1-d/2 ≤ Real.cos u.im by linarith)
      (Real.cosh_pos u.re).le]
  · have s:=(delta_sin u 0).trans ((min_le_right _ _).trans (Real.sqrt_le_sqrt hd))
    rw [Complex.zero_im,sub_zero] at s
    rw [Complex.sub_im,Complex.one_im,sub_zero,Complex.cosh_conj,Complex.conj_im,
      (cosh_xy u).2,abs_neg,abs_mul,abs_of_pos (Real.sinh_pos_iff.mpr hu)]
    exact mul_le_mul_of_nonneg_left s (Real.sinh_pos_iff.mpr hu).le
lemma odd_phase (hu:0 < u.re) (hp:|u.im| ≤ π) (hd:delta u 0 ≤ d)
    (hl:d < 4) :
    |(cosh (u/2)).arg| ≤
      Real.sinh (u.re/2)*(Real.sqrt d/2)/(Real.cosh (u.re/2)*Real.sqrt (1-d/4)):=by
  have hs:=half_sin hd
  have hc:=half_cos hd (by simpa using hp)
  rw [Complex.zero_im,sub_zero] at hs hc
  have p:=Real.sinh_pos_iff.mpr (half_pos hu)
  have c:=Real.cosh_pos (u.re/2)
  refine phase_box (mul_pos c (Real.sqrt_pos.mpr (by linarith))) ?_ ?_
  · rw [(cosh_xy _).1,Complex.div_ofNat_re,Complex.div_ofNat_im]
    exact mul_le_mul_of_nonneg_left hc c.le
  rw [(cosh_xy _).2,Complex.div_ofNat_re,Complex.div_ofNat_im,abs_mul,abs_of_pos p]
  exact mul_le_mul_of_nonneg_left hs p.le
lemma kernel_phase (n:ℕ) (hu:0 < u.re) (hp:|u.im| ≤ π)
    (hd:delta u 0 ≤ d) (hl:d < 4) (h:0 < leadingRe u.re d) :
    ∃ θ,Polar (signKernel n u) θ ∧ |θ| ≤ kernelPhase n u.re d:=by
  obtain ⟨t,ht,a⟩:=even_phase hu hd h
  rw [signKernel,kernelPhase]
  split_ifs
  · rw [mul_one,add_zero]
    exact ⟨t,ht,a⟩
  exact ⟨_,ht.mul (polar_arg _),
    (abs_add_le _ _).trans (add_le_add a (odd_phase hu hp hd hl))⟩
end Tang.Zoom
namespace Tang.Zoom
open Tang.Path Tang.Mellin
open scoped ComplexConjugate
open Tang.PairInterp Tang.Mirror Finset
variable {m n:ℕ} {z:Fin m → ℂ} {j:Fin m} {E X t v:Fin m → ℝ}
    {p:ℂ[X]} {F g:ℂ → ℂ} {k q Q d A r τ:ℝ}
lemma card_loss {u:ℂ} {θ B:ℝ} (h:Polar u θ)
    (a:∀ i,i ≠ j → (z j).re < (z i).re)
    (b:∀ i,i ≠ j → delta (z i) (z j) ≤ E i)
    (hp:|(z j).im| ≤ π) (p:0 < (z j).re) (hd:delta (z j) 0 ≤ d)
    (l:d < 4) (c:0 < leadingRe (z j).re d)
    (e:|θ|+Real.sinh (z j).re*PairInterp.budget z (z j) E j+
      kernelPhase n (z j).re d ≤ B) :
    -(signedCard n z j*u).re ≤ ‖signedCard n z j‖*(loss B*‖u‖):=by
  obtain ⟨u₁,h₁,r₁⟩:=first_rest p a b
  obtain ⟨u₂,h₂,r₂⟩:=kernel_phase n p hp hd l c
  have hm:0 ≤ amplitude n z 0 j:=by
    have:=Real.sinh_pos_iff.mpr p
    unfold amplitude
    positivity
  have h₀:=(((polar_ofReal hm).mul h₂).div h₁).mul h
  have l₀:|0+u₂-u₁+θ| ≤ B:=by
    rw [zero_add]
    exact (abs_add_le _ _).trans (by linarith [abs_sub u₂ u₁])
  have h':=h₀.bound l₀
  change -(signedCard n z j*u).re ≤ loss B*‖signedCard n z j*u‖ at h'
  rwa [norm_mul,mul_left_comm] at h'
def Flag (n:ℕ) (A:ℝ) (X E:Fin m → ℝ) (j:Fin m) (d τ:ℝ):Prop :=
  τ = 1 ∨ d < 4 ∧ 0 < leadingRe (X j) d ∧ ∃ B,
    A+n*absangle d + Real.sinh (X j)*Bin.tiltSum X (X j) E j + kernelPhase n (X j) d ≤ B ∧
      τ = loss B
lemma Flag.pos (h:Flag n A X E j d τ):0 ≤ τ:=by
  rcases h with rfl|⟨_,_,_,_,rfl⟩
  · norm_num
  exact loss_nn _
lemma flag_loss (M:Tang.Mirror.Data n p F g)
    (h:Flag n A (fun i => (z i).re) E j d τ) (ha:|M.β.arg| ≤ A)
    (a:∀ i,i ≠ j → (z j).re < (z i).re)
    (b:∀ i,i ≠ j → delta (z i) (z j) ≤ E i)
    (hp:|(z j).im| ≤ π) (p:0 < (z j).re) (hd:delta (z j) 0 ≤ d)
    (v:ℝ) :
    -(signedCard n z j*M.debit (z j) v).re ≤
      ‖signedCard n z j‖*(τ*‖M.debit (z j) v‖):=by
  rcases h with rfl|⟨h,c,B,e,rfl⟩
  · rw [one_mul,← norm_mul]
    exact (neg_le_abs _).trans (Complex.abs_re_le_norm _)
  apply card_loss (M.debit_phase _ _) a b hp p hd h c
  have f:=phase_size n hp hd M.β.arg
  have g:PairInterp.budget z (z j) E j = Bin.tiltSum (fun i => (z i).re) (z j).re E j:=by
    simp only [PairInterp.budget,tilt,height,Bin.tiltSum,axis,Complex.ofReal_re]
  rw [g]
  linarith
noncomputable def radialSum (n:ℕ) (r:ℝ) (X t:Fin m → ℝ) (j:Fin m) (τ:ℝ) :=
  ∑ i,radialWeight n X i*nodePrice n r (X i) (t i) (if i = j then τ else 1)
theorem pressure_sum (M:Tang.Mirror.Data n p F g) (mn:n/2 = m)
    (hk:0 ≤ k) (hq:0 ≤ q) (hl:q ≤ Q)
    (a:∀ i,0 < (z i).re) (inj:Function.Injective (fun i => (z i).re))
    (e:∀ i,delta (z i) 0 ≤ angleBudget n (k*q) (z i).re 0)
    (first:∀ i,i ≠ j → (z j).re < (z i).re)
    (s:∀ i,i ≠ j → delta (z i) (z j) ≤ E i)
    (flag:Flag n A (fun i => (z i).re) E j d τ) (ha:|M.β.arg| ≤ A)
    (hj:|(z j).im| ≤ π) (hd:delta (z j) 0 ≤ d)
    (hp:0 < r) (hr:r ≤ ‖p.eval 0‖)
    (hw:∀ i,rho (z i) < r) (l:∀ i,errorTerm n r (rho (z i)) < 1)
    (pos:∀ i,0 < v i) (low:∀ i,t i ≤ v i)
    (path:∀ i,Tang.Q p F (Complex.exp (-z i)) = Path.t (v i)) :
    target n M.body 0 + 2*angleShift n z*M.β.im ≤
      boost n k Q q (fun i => (z i).re)*radialSum n r (fun i => (z i).re) t j τ:=by
  rw [common_pressure M mn a inj,radialSum,Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have c:=card_norm M.S.toInverse.pos a inj hk hq hl e i
  have tp:0 ≤ (if i = j then τ else 1):=by split <;> simp [flag.pos]
  have h:=M.term_price (pos i) (path i) hp hr (hw i) (l i) (low i) tp
  have hm:=mul_le_mul_of_nonneg_left h ((norm_nonneg _).trans c)
  have u:nodePrice n r (z i) (t i) (if i = j then τ else 1) =
      nodePrice n r ((z i).re:ℂ) (t i) (if i = j then τ else 1):=by
    simp only [nodePrice,growth,rho,Complex.ofReal_re]
  rw [u] at hm
  rw [M.split (path i),← mul_assoc]
  refine le_trans ?_ hm
  by_cases ij:i = j
  · subst i
    rw [ite_eq_left rfl]
    exact signed_term flag.pos c (flag_loss M flag ha first s hj (a j) hd _)
  rw [ite_eq_right ij]
  exact unsigned_term c
end Tang.Zoom
namespace Tang.Zoom
open Tang.Path Tang.Mellin
open scoped ComplexConjugate
open Tang.Mirror Tang.PairInterp
variable {n:ℕ} {p:ℂ[X]} {F g:ℂ → ℂ}
    {A G R b l q x y c r t δ:ℝ}
lemma reciprocal (S:Spin n p F g) :
    ‖initial g‖*((g 0).re^2+(g 0).im^2) = 1:=by
  have gp:=norm_pos_iff.mpr (root_nonzero S)
  have h:‖initial g‖*‖g 0‖^2 = 1:=by
    rw [initial_norm,one_div,inv_mul_cancel₀ (by positivity)]
  rw [Complex.sq_norm,Complex.normSq_apply] at h
  simpa only [sq] using h
lemma initial_im (g:ℂ → ℂ) :
    (initial g).im = -2*(g 0).re*(g 0).im*‖initial g‖^2:=by
  have e:initial g = conj (g 0^2) * (‖initial g‖^2:ℂ):=by
    rw [initial_norm,initial,Complex.inv_def,← Complex.sq_norm,norm_pow,
      Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_inv]
    simp only [Complex.ofReal_pow]
    ring
  have v:=congrArg Complex.im e
  rw [← Complex.ofReal_pow,Complex.im_mul_ofReal,Complex.conj_im,
    sq (g 0),Complex.mul_im] at v
  linear_combination v
lemma phase_im (M:Tang.Mirror.Data n p F g) (k:|M.relative.im| ≤ t*‖M.relative‖)
    (h:t < 1) (d:correctionAngle t ≤ δ) :
    |M.β.im+2*(g 0).re*(g 0).im*‖initial g‖| ≤ δ:=by
  have e:=(Complex.abs_im_le_norm _).trans (M.phase_distance k h d)
  rw [Complex.sub_im,Complex.im_ofReal_mul,initial_im] at e
  have b:0 < ‖initial g‖:=by linarith [initial_lower M.S]
  apply le_of_mul_le_mul_left _ b
  rw [show ‖initial g‖*|M.β.im+2*(g 0).re*(g 0).im*‖initial g‖| =
    |(-‖initial g‖)*(M.β.im+2*(g 0).re*(g 0).im*‖initial g‖)| by
      rw [abs_mul,abs_neg,abs_of_pos b]]
  convert e using 2
  ring
lemma floor_formula (M:Tang.Mirror.Data n p F g)
    (hp:0 < r) (hr:r ≤ ‖p.eval 0‖) (k:|M.relative.im| ≤ t*‖M.relative‖)
    (h:t < 1) (d:correctionAngle t ≤ δ) (l:ℝ) :
    ‖initial g‖*(discount r δ + 2*(g 0).im^2 - 4*l*(g 0).re*(g 0).im) ≤
      target n M.body 0 + 2*l*M.β.im + 1 + (1+2*|l|)*δ:=by
  have e:=M.phase_price hp hr k h d (le_refl _)
  have u:=M.phase_change k h d
  have w:=mul_le_mul_of_nonneg_left (phase_im M k h d) (abs_nonneg l)
  rw [← abs_mul] at w
  have v:=(neg_le_abs _).trans w
  linear_combination e + u + 2*v + 2*reciprocal M.S
lemma angle_square (a:0 < A) (h:G < 2) (hr:0 ≤ R)
    (r₀:R ≤ x^2+y^2)
    (a₁:4*b^2 ≤ A*(2-G+4*R*A/3))
    (l₀:l^2 ≤ b^2*(q-4*y^2/3))
    (q₀:0 ≤ q-4*y^2/3)
    (c₀:G*x^2 ≤ c) :
    (G-A*q)*(x^2+y^2) ≤ c+2*y^2-4*l*x*y:=by
  let C:=2-G+4*R*A/3
  have hp:0 < C:=add_pos_of_pos_of_nonneg (sub_pos.mpr h) (by positivity)
  have k:4*l*x*y ≤ A*(q-4*y^2/3)*x^2+C*y^2:=by
    apply le_of_mul_le_mul_left _ hp
    have v:4*l^2 ≤ A*C*(q-4*y^2/3):=by
      exact (by linarith:4*l^2 ≤ 4*b^2*(q-4*y^2/3)).trans
        (mul_le_mul_of_nonneg_right a₁ q₀)
    linear_combination x^2*v + sq_nonneg (C*y-2*l*x)
  unfold C at k
  linear_combination c₀ + k + (4*A/3*y^2)*r₀ + A*y^2*q₀
theorem lower_price (M:Tang.Mirror.Data n p F g)
    (hp:0 < r) (hr:r ≤ ‖p.eval 0‖) (k:|M.relative.im| ≤ t*‖M.relative‖)
    (h:t < 1) (d:correctionAngle t ≤ δ)
    (a:0 < A) (hg:G < 2) (rp:0 ≤ R)
    (low:R ≤ (g 0).re^2+(g 0).im^2)
    (price:4*b^2 ≤ A*(2-G+4*R*A/3))
    (shift:|l| ≤ b*Real.sqrt (q-4*(g 0).im^2/3))
    (qq:0 ≤ q-4*(g 0).im^2/3)
    (coeff:G*(g 0).re^2 ≤ discount r δ) :
    G-A*q ≤ target n M.body 0 + 2*l*M.β.im + 1 + (1+2*|l|)*δ:=by
  have s:=PairInterp.abs_sq shift
  rw [mul_pow,Real.sq_sqrt qq] at s
  have v:=angle_square a hg rp low price s qq coeff
  have w:=(mul_le_mul_of_nonneg_left v (norm_nonneg _)).trans (floor_formula M hp hr k h d l)
  rwa [mul_left_comm,reciprocal M.S,mul_one] at w
end Tang.Zoom
namespace Tang.Zoom
open Tang.Path Tang.Mellin
open scoped ComplexConjugate
open Tang.Mirror
variable {n m:ℕ} {k Q q u T g w E D x e:ℝ} {X:Fin m → ℝ}
lemma pressure_affine (h:0 ≤ x) (hg:0 ≤ g) (he:0 ≤ e) (hq:0 ≤ q)
    (hp:0 < D) (hl:x ≤ D-e*q) (hw:w*D ≤ 2*g*e) :
    (g+w*q)*x^2 ≤ g*D^2:=by
  have hd:x ≤ D:=hl.trans (sub_le_self _ (mul_nonneg he hq))
  apply le_of_mul_le_mul_left _ hp
  linear_combination q*x^2*hw + g*(D+x)*D*hl + g*e*q*(2*x+D)*hd
lemma linear_strict (hu:0 ≤ q) (hx:q ≤ Q) (hp:0 < Q)
    {V:ℝ} (h₀:T < g) (h₁:V < g+w*Q) :
    (Q-q)*T+q*V < Q*(g+w*q):=by
  rcases hx.eq_or_lt with a|a
  · subst q
    simpa using mul_lt_mul_of_pos_left h₁ hp
  linear_combination (Q-q)*h₀ + q*h₁.le
lemma boost_nn (a:∀ i,0 < X i) (hu:0 ≤ u) (hQ:0 ≤ Q) (hk:0 ≤ k) :
    0 ≤ boost n k Q u X :=
  Finset.prod_nonneg fun i _ =>
    add_nonneg zero_le_one (mul_nonneg (gain_nn _ (a i) hk hQ) hu)
lemma boost_linear (a:∀ i,0 < X i)
    (hu:0 ≤ u) (hq:u ≤ q) (hx:q ≤ Q) (hk:0 ≤ k) :
    Q*boost n k Q u X ≤ Q-q+q*boost n k Q Q X:=by
  have hQ:=(hu.trans hq).trans hx
  have p:∀ i,0 ≤ gain n k Q (X i):=fun i => gain_nn _ (a i) hk hQ
  have e:boost n k Q u X ≤ boost n k Q q X :=
    Finset.prod_le_prod₀ (fun i _ => add_nonneg zero_le_one (mul_nonneg (p i) hu))
      (fun i _ => add_le_add_right (mul_le_mul_of_nonneg_left hq (p i)) 1)
  exact (mul_le_mul_of_nonneg_left e hQ).trans
    (product_line Finset.univ _ p (hu.trans hq) hx)
lemma pressure_secant (a:∀ i,0 < X i)
    (hu:0 ≤ u) (hq:u ≤ q) (hx:q ≤ Q) (hk:0 ≤ k) (hp:0 < Q)
    (ht:0 ≤ T) (h₀:T+1+E < g) (h₁:boost n k Q Q X*T+1+E < g+w*Q) :
    boost n k Q u X*T+1+E < g+w*q:=by
  have l:=linear_strict (hu.trans hq) hx hp h₀ h₁
  have e:=boost_linear (n:=n) a hu hq hx hk
  apply lt_of_mul_lt_mul_left _ hp.le
  linear_combination l + T*e
end Tang.Zoom
namespace Tang.Zoom
open Tang.Path Tang.Mellin
open scoped ComplexConjugate
open Tang.Mirror Tang.PairInterp
variable {n m:ℕ} {p:ℂ[X]} {F g:ℂ → ℂ} {X:Fin m → ℝ}
noncomputable def free (n:ℕ) (g:ℂ → ℂ):=angular n g - 4*(g 0).im^2/3
lemma free_nonneg (S:Spin n p F g):0 ≤ free n g:=by
  have c:=(S.hardy.angularCharges S.high).2
  have e:0 ≤ (1+sigma n)*lineSq (oddPart g) :=
    mul_nonneg (by linarith [show 0 < sigma n from sig S.high]) (Hardy.lineNN _)
  rw [free]
  linarith
lemma free_le (n:ℕ) (g:ℂ → ℂ):free n g ≤ angular n g :=
  sub_le_self _ (by positivity)
lemma free_cost (S:Spin n p F g) {k:ℝ} (h:2/(1+sigma n) ≤ k) :
    2*lineSq (oddPart g) ≤ k*free n g:=by
  have c:=S.arcCost
  rw [S.rayCost] at c
  apply le_trans _ (mul_le_mul_of_nonneg_right h (free_nonneg S))
  rw [div_mul_eq_mul_div,free,show 4*(g 0).im^2/3 = 4/3*(g 0).im^2 by ring]
  linarith
structure Offer where
  k:ℝ
  Q:ℝ
  r:ℝ
  G:ℝ
  δ:ℝ
  b:ℝ
  R:ℝ
  A:ℝ
  g₀:ℝ
  g₁:ℝ
  T:ℝ
  D:ℝ
  e:ℝ
noncomputable def Offer.err (C:Offer):=(1+2*(C.b*Real.sqrt C.Q))*C.δ
structure Good (n:ℕ) (X:Fin m → ℝ) (C:Offer):Prop where
  radius:0 < C.r
  high:0 < C.Q
  positive:0 ≤ C.k
  budget:2/(1+sigma n) ≤ C.k
  mis:errorSine n C.r C.G < 1
  distance:correctionAngle (errorSine n C.r C.G) ≤ C.δ
  posδ:0 ≤ C.δ
  lower:0 ≤ C.R
  allowed:C.G*C.R ≤ 1
  shift:(∑ i,turnRate n C.k C.Q (X i)) ≤ C.b
  posB:0 ≤ C.b
  loss:0 < C.A
  gpos:0 ≤ C.g₀
  gmono:0 ≤ C.g₁
  cap:C.g₀+C.g₁*C.Q < 2
  cover:4*C.b^2 ≤ C.A*(2-(C.g₀+C.g₁*C.Q)+4*C.R*C.A/3)
  times:0 ≤ C.T
  initial:C.T+1+C.err < C.g₀
  terminal:boost n C.k C.Q C.Q X*C.T+1+C.err < C.g₀+(C.g₁-C.A)*C.Q
  start:0 < C.D
  late:0 ≤ C.e
  rate:C.g₁*C.D ≤ 2*C.g₀*C.e
  admissible:C.g₀*C.D^2 ≤ discount C.r C.δ
theorem Good.improve {C:Offer} (h:Good n X C) (a:∀ i,0 < X i)
    (M:Tang.Mirror.Data n p F g) (hr:C.r ≤ ‖p.eval 0‖)
    (hi:‖Tang.Mirror.initial g‖ ≤ C.G) (hq:angular n g ≤ C.Q)
    {l:ℝ} (hl:|l| ≤ C.b * Real.sqrt (free n g))
    (he:target n M.body 0 + 2*l*M.β.im ≤ boost n C.k C.Q (free n g) X * C.T) :
    C.D - C.e*angular n g < (g 0).re:=by
  by_contra! bad
  have u:=free_nonneg M.S
  have q:=u.trans (free_le _ _)
  have deal:=(pressure_affine M.S.initial h.gpos h.late q h.start bad h.rate).trans h.admissible
  have low:C.R ≤ (g 0).re^2+(g 0).im^2:=by
    apply le_of_mul_le_mul_left _ (show 0 < ‖Tang.Mirror.initial g‖ by linarith [initial_lower M.S])
    rw [reciprocal M.S]
    exact (mul_le_mul_of_nonneg_right hi h.lower).trans h.allowed
  have top:=add_le_add_right (mul_le_mul_of_nonneg_left hq h.gmono) C.g₀
  have price:4*C.b^2 ≤ C.A*(2-(C.g₀+C.g₁*angular n g)+4*C.R*C.A/3) :=
    h.cover.trans (mul_le_mul_of_nonneg_left (by linarith) h.loss.le)
  have b:=lower_price M h.radius hr (M.relative_limit h.radius hr hi) h.mis h.distance
    h.loss (top.trans_lt h.cap) h.lower low price hl u deal
  have add:(1+2*|l|)*C.δ ≤ C.err:=by
    have z:=hl.trans (mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt ((free_le _ _).trans hq)) h.posB)
    exact mul_le_mul_of_nonneg_right (by linarith) h.posδ
  have v:=pressure_secant a u (free_le _ _) hq h.positive h.high
    h.times h.initial h.terminal
  linarith
end Tang.Zoom
namespace Tang.Zoom
open Tang.Path Tang.Mellin
open scoped ComplexConjugate
open Tang.PairInterp Tang.Mirror
variable {n m:ℕ} {p:ℂ[X]} {F g:ℂ → ℂ}
    {X t E:Fin m → ℝ} {j:Fin m} {A d τ:ℝ} {C:Offer}
structure Test (n:ℕ) (C:Offer) (X t E:Fin m → ℝ) (j:Fin m) (A d τ:ℝ):Prop where
  count:n/2 = m
  pos:∀ i,0 < X i
  unique:Function.Injective X
  first:∀ i,i ≠ j → X j < X i
  twist:∀ i,i ≠ j → angleBudget n (C.k*C.Q) (X i) (X j) ≤ E i
  angle:angleBudget n (C.k*C.Q) (X j) 0 ≤ d
  flag:Flag n A X E j d τ
  radius:∀ i,Real.exp (-X i) < C.r
  safe:∀ i,errorTerm n C.r (Real.exp (-X i)) < 1
  times:∀ i,0 ≤ t i
  bound:radialSum n C.r X t j τ ≤ C.T
theorem uniform (M:Tang.Mirror.Data n p F g)
    (h:Good n X C) (p₀:C.r ≤ ‖p.eval 0‖) (pg:‖initial g‖ ≤ C.G)
    (q:angular n g ≤ C.Q) (a:|M.β.arg| ≤ A)
    (b:Test n C X t E j A d τ)
    (s:∀ i,Real.exp (-X i) ≤ ‖Path.z p F (t i)‖) :
    C.D - C.e*angular n g < (g 0).re:=by
  obtain ⟨N⟩:=samples M.S b.pos
  have u:=free_nonneg M.S
  have l:=(free_le _ _).trans q
  have k:=free_cost M.S h.budget
  have k₀:=k.trans (mul_le_mul_of_nonneg_left l h.positive)
  have eq:(fun i => (N.nodes i).re) = X:=funext N.real
  have pz:∀ i,0 < (N.nodes i).re:=fun i => (N.real i).symm ▸ b.pos i
  have z:∀ i,delta (N.nodes i) 0 ≤ angleBudget n (C.k*free n g) (N.nodes i).re 0 :=
    fun i => from_zero M.S k (N.pos i).le rfl
  have es:=total_shift M.S.toInverse.pos pz h.positive u l z
  have tr:(∑ i,turnRate n C.k C.Q (N.nodes i).re) ≤ C.b:=by
    simpa only [N.real] using h.shift
  apply h.improve b.pos M p₀ pg q
    (es.trans (mul_le_mul_of_nonneg_right tr (Real.sqrt_nonneg _)))
  have jj:delta (N.nodes j) 0 ≤ d :=
    (from_zero M.S k₀ (N.pos j).le (N.real j)).trans b.angle
  have ev:=pressure_sum M b.count h.positive u l pz (N.distinct b.unique) z
    (N.ordered b.first) (N.to_first M.S k₀ b.first b.twist) (eq.symm ▸ b.flag) a
    (log_angle _ _ _) jj h.radius p₀
    (fun i => by rw [N.rad]; exact b.radius i)
    (fun i => by rw [N.rad]; exact b.safe i)
    N.pos (fun i => N.last i _ (b.times i) (s i)) (N.values M.S)
  rw [eq] at ev
  exact ev.trans (mul_le_mul_of_nonneg_left b.bound
    (boost_nn b.pos u h.high.le h.positive))
end Tang.Zoom
end
section
namespace Tang.Scalar
open Tang.Path Tang.Mellin
open scoped ComplexConjugate
variable {n:ℕ} {p:ℂ[X]} {F:ℂ → ℂ} {v:ℝ}
lemma radialDeriv (S:Inverse n p F) (w:ℂ) (hw:‖w‖ < 1) :
    (1-‖w‖^2)*‖deriv F w‖ ≤ (2+2.93/n)/(2*π):=by
  obtain ⟨g,ad,eq⟩:=S.derivSqrt
  have e:∀ z ∈ ball (0:ℂ) 1,g z^2 = 1*((1:ℕ):ℂ)*deriv F z:=by
    intro z hz
    simpa only [Nat.cast_one,one_mul] using eq z hz
  have b (r:ℝ) (hr:r ∈ Ioo (0:ℝ) 1):meanSq g r ≤ (2+2.93/n)/(2*π):=by
    rw [rootScale (n:=1) 1 norm_one e hr,Nat.cast_one,one_mul]
    exact derivativeToMean S.price8 (by positivity) hr
  have gH:Hardy g:=⟨ad,_,b⟩
  have a:=(gH.angleEval w hw).trans (gH.limitBound b)
  rwa [← norm_pow (g w),eq _ (mem_ball_zero_iff.mpr hw)] at a
lemma rayConstant (S:Inverse n p F) :
    (2+2.93/n)/(2*π) ≤ 0.19*(1+‖p.eval 0‖):=by
  have h:2.93/(n:ℝ) ≤ 0.367:=by
    rw [div_le_iff₀ S.pos]
    linarith [S.nr]
  apply le_trans (b:=(2.367:ℝ)/(2*3.1415))
  · exact div_le_div₀ (by norm_num) (by linarith) (by norm_num)
      (by linarith [Real.pi_gt_d4])
  linarith [S.rootLow]
lemma derivDisk (S:Inverse n p F) (h:‖p.eval 0‖ < 1)
    (w:ℂ) (hw:w ∈ closedBall (0:ℂ) ‖p.eval 0‖) :
    ‖deriv F w‖ ≤ 0.19/(1-‖p.eval 0‖):=by
  rw [mem_closedBall_zero_iff] at hw
  have e:=(radialDeriv S w (hw.trans_lt h)).trans (rayConstant S)
  have a:=mul_le_mul_of_nonneg_right
    (sub_le_sub_left (pow_le_pow_left₀ (norm_nonneg _) hw 2) 1) (norm_nonneg (deriv F w))
  rw [le_div_iff₀ (sub_pos.mpr h)]
  apply le_of_mul_le_mul_left _ (show 0 < 1+‖p.eval 0‖ by positivity)
  linarith
theorem radialSlack (S:Inverse n p F) (hv:0 ≤ v) :
    (1-‖p.eval 0‖)*‖Path.z p F v‖ ≤ 0.19*Real.exp (-v):=by
  rcases eq_or_lt_of_le S.pUpper with e|h
  · rw [e,sub_self,zero_mul]
    positivity
  have a:∀ w ∈ closedBall (0:ℂ) ‖p.eval 0‖,DifferentiableAt ℂ F w :=
    fun w hw => (S.analytic w
      (mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp hw).trans_lt h))).differentiableAt
  have b:p.eval 0*(t v:ℂ) ∈ closedBall (0:ℂ) ‖p.eval 0‖:=by
    rw [mem_closedBall_zero_iff,norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (mem_ball_zero_iff.mp (tDisk hv)).le
  have k:=Convex.norm_image_sub_le_of_norm_deriv_le a (derivDisk S h)
    (convex_closedBall (0:ℂ) _) (mem_closedBall_zero_iff.mpr le_rfl) b
  have l:p.eval 0 * (t v:ℂ) - p.eval 0 = p.eval 0 * (-Real.exp (-v):ℝ):=by
    rw [t,Complex.ofReal_sub,Complex.ofReal_one,Complex.ofReal_neg]
    ring
  rw [S.endpoint,sub_zero,l,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_neg,
    abs_of_pos (Real.exp_pos _),div_mul_eq_mul_div,le_div_iff₀ (sub_pos.mpr h)] at k
  rw [Path.z,phi,norm_div,← mul_div_assoc,div_le_iff₀ (norm_pos_iff.mpr S.centerPos)]
  linarith [mul_le_mul_of_nonneg_right S.leRoot (Real.exp_pos (-v)).le]
end Tang.Scalar
namespace Tang.Scalar
open Tang.Path Tang.Mellin
open scoped ComplexConjugate
open Finset
variable {g:ℂ → ℂ} {r v:ℝ}
lemma geo (hr:r ∈ Ioo (0:ℝ) 1) (k:ℕ) :
    2*(1-r)*k*r^(2*k) ≤ 1-r^(2*k):=by
  have b:∑ _i ∈ Finset.range (2*k),r^(2*k) ≤
      ∑ i ∈ Finset.range (2*k),r^i:=by
    refine Finset.sum_le_sum fun i hi => ?_
    exact pow_le_pow_of_le_one hr.1.le hr.2.le (Finset.mem_range.mp hi).le
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul] at b
  push_cast at b
  rw [← mul_neg_geom_sum]
  linarith [mul_le_mul_of_nonneg_left b (sub_nonneg.mpr hr.2.le)]
lemma parseval (h:Hardy g) (hr:r ∈ Ioo (0:ℝ) 1) :
    HasSum (fun j:ℕ => ‖coeff g j‖^2*r^(2*j)) (meanSq g r) :=
  EHP.analytic_circle_parseval g r hr.1 (h.analytic.mono (closedBall_subset_ball hr.2))
lemma tail_cost (h:Hardy g) (hr:r ∈ Ioo (0:ℝ) 1) (N:ℕ) :
    2*(1-r)*∑ j ∈ Finset.range N,
      ((j:ℝ)+1)*(‖coeff g (j+1)‖*r^(j+1))^2 ≤ mass g - meanSq g r:=by
  let f (j:ℕ):=‖coeff g j‖^2-‖coeff g j‖^2*r^(2*j)
  have a:HasSum f (mass g-meanSq g r):=h.summable.hasSum.sub (parseval h hr)
  have c:∀ j,0 ≤ f j:=fun j =>
    sub_nonneg.mpr (mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ hr.1.le hr.2.le))
  have t:=a.summable.sum_le_tsum (Finset.range (N+1)) (fun j _ => c j)
  rw [a.tsum_eq,Finset.sum_range_succ'] at t
  apply le_trans _ ((le_add_of_nonneg_right (c 0)).trans t)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  have u:=mul_le_mul_of_nonneg_left (geo hr (j+1)) (sq_nonneg ‖coeff g (j+1)‖)
  push_cast at u
  rw [mul_pow,← pow_mul,Nat.mul_comm (j+1)]
  unfold f
  linarith
lemma harmonic_cost (hv:0 ≤ v) (N:ℕ) :
    ∑ j ∈ Finset.range N,(t v ^ (j+1))^2 / ((j:ℝ)+1) ≤ v:=by
  have hv':=tMem hv
  have a:=Real.hasSum_pow_div_log_of_abs_lt_one ((abs_of_nonneg hv'.1).trans_lt hv'.2)
  have f:0 ≤ t v:=hv'.1
  rw [show 1-t v=Real.exp (-v) by unfold t;ring,Real.log_exp,neg_neg] at a
  refine le_trans ?_ ((a.summable.sum_le_tsum (Finset.range N)
    (fun j _ => by positivity)).trans_eq a.tsum_eq)
  refine Finset.sum_le_sum fun j _ => div_le_div_of_nonneg_right ?_ (by positivity)
  rw [sq]
  exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ hv'.1 hv'.2.le)
end Tang.Scalar
namespace Tang.Scalar
open Tang.Path Tang.Mellin
open scoped ComplexConjugate
open Finset
variable {g:ℂ → ℂ} {r v:ℝ} {w:ℂ}
lemma tail_sum (h:Hardy g) (hr:r ∈ Ioo (0:ℝ) 1) (hv:0 ≤ v) (N:ℕ) :
    2*(1-r)*(∑ j ∈ Finset.range N,‖coeff g (j+1)‖*(r*t v)^(j+1))^2 ≤
      (mass g-meanSq g r)*v:=by
  let A (j:ℕ):=Real.sqrt ((j:ℝ)+1)*(‖coeff g (j+1)‖*r^(j+1))
  let B (j:ℕ):=t v ^ (j+1)/Real.sqrt ((j:ℝ)+1)
  have product (j:ℕ):A j*B j = ‖coeff g (j+1)‖*(r*t v)^(j+1):=by
    unfold A B
    rw [mul_pow]
    field_simp
  have cost (j:ℕ):A j^2 = ((j:ℝ)+1)*(‖coeff g (j+1)‖*r^(j+1))^2:=by
    unfold A
    rw [mul_pow,Real.sq_sqrt (by positivity)]
  have fee (j:ℕ):B j^2 = (t v ^ (j+1))^2/((j:ℝ)+1):=by
    unfold B
    rw [div_pow,Real.sq_sqrt (by positivity)]
  have b:=Finset.sum_mul_sq_le_sq_mul_sq (Finset.range N) A B
  simp only [product,cost,fee] at b
  refine (mul_le_mul_of_nonneg_left b (mul_nonneg (by norm_num)
    (sub_nonneg.mpr hr.2.le))).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul (tail_cost h hr N) (harmonic_cost hv N)
    (Finset.sum_nonneg (fun _ _ => by positivity)) (sub_nonneg.mpr (h.budget _ hr))
lemma analytic_sum (h:Hardy g) (hw:‖w‖ < 1) :
    HasSum (fun j => coeff g j * w^j) (g w):=by
  apply (Complex.hasSum_taylorSeries_on_ball h.analytic.differentiableOn
    (mem_ball_zero_iff.mpr hw)).congr
  intro S
  apply Finset.sum_congr rfl
  intro j _
  simp only [sub_zero,smul_eq_mul,coeff,div_eq_mul_inv]
  ring
lemma tail_point (h:Hardy g) (hr:r ∈ Ioo (0:ℝ) 1) (hv:0 ≤ v)
    (hw:‖w‖ = r*t v) :
    2*(1-r)*‖g w-g 0‖^2 ≤ (mass g-meanSq g r)*v:=by
  have W:‖w‖ < 1:=hw.trans_lt
    ((mul_le_of_le_one_right hr.1.le (tLt _).le).trans_lt hr.2)
  have z:=(analytic_sum h W).tendsto_sum_nat
  apply le_of_tendsto (tendsto_const_nhds.mul (((z.comp (tendsto_add_atTop_nat 1)).sub_const
    (g 0)).norm.pow 2))
  filter_upwards with N
  simp only [Function.comp_apply,Finset.sum_range_succ',pow_zero,mul_one]
  rw [show coeff g 0 = g 0 by simp [coeff],add_sub_cancel_right]
  have b:=norm_sum_le (Finset.range N)
    (fun j => coeff g (j+1)*w^(j+1))
  simp only [norm_mul,norm_pow,hw] at b
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) b 2)
    (mul_nonneg (by norm_num) (sub_nonneg.mpr hr.2.le))).trans (tail_sum h hr hv N)
end Tang.Scalar
namespace Tang.Scalar
open Tang.Path Tang.Mellin
open scoped ComplexConjugate
open ENNReal
variable {n:ℕ} {p:ℂ[X]} {F g h:ℂ → ℂ}
lemma simpleMean (e:∀ z ∈ ball (0:ℂ) 1,h z^2 = deriv F z)
    {r:ℝ} (hr:r ∈ Ioo (0:ℝ) 1):meanSq h r = meanD F r:=by
  have a:∀ z ∈ ball (0:ℂ) 1,h z^2 = 1*((1:ℕ):ℂ)*deriv F z:=by
    intro z hz
    simpa only [Nat.cast_one,one_mul] using e z hz
  rw [rootScale (n:=1) 1 norm_one a hr,Nat.cast_one,one_mul]
lemma originalRoot (S:Inverse n p F) :
    ∃ h:ℂ → ℂ,Hardy h ∧ (∀ z ∈ ball (0:ℂ) 1,h z^2 = deriv F z) ∧
      n * mass h ≤ mass (seed n):=by
  obtain ⟨h,ad,e⟩:=S.derivSqrt
  have c (r:ℝ) (hr:r ∈ Ioo (0:ℝ) 1) :
      meanSq h r ≤ (price F).toReal/(2*π):=by
    rw [simpleMean e hr]
    exact derivativeToMean (ENNReal.ofReal_toReal
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top S.price8)).ge ENNReal.toReal_nonneg hr
  have H:Hardy h:=⟨ad,_,c⟩
  refine ⟨h,H,e,?_⟩
  obtain ⟨R,hr,z⟩:=S.witness
  refine (mul_le_mul_of_nonneg_left ((H.limitBound c).trans z.le) S.pos.le).trans ?_
  rw [← seedScale (by have:=S.high; omega) hr]
  exact (Hardy.model S.high).budget _ hr
lemma originalInner (S:Spin n p F g) (w:Hardy h)
    (e:∀ z ∈ ball (0:ℂ) 1,h z^2 = deriv F z)
    (hp:‖p.eval 0‖ < 1):mass g ≤ n*meanSq h ‖p.eval 0‖:=by
  have pp:=norm_pos_iff.mpr S.toInverse.atZero
  have fp:=norm_pos_iff.mpr S.toInverse.centerPos
  have pa:=(div_le_one fp).mpr S.toInverse.leRoot
  apply S.hardy.limitBound
  intro r hr
  have hr':r*‖p.eval 0‖ ∈ Ioo (0:ℝ) 1 :=
    ⟨mul_pos hr.1 pp,(mul_le_of_le_one_left pp.le hr.2.le).trans_lt hp⟩
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (increase w.analytic ⟨pp,hp⟩ hr' (mul_le_of_le_one_left pp.le hr.2.le))
      S.toInverse.pos.le)
  have E:∀ z ∈ ball (0:ℂ) 1,g z^2 = (-1)*(n:ℂ)*deriv (phi p F) z:=by
    intro z hz
    simpa only [neg_mul,one_mul] using S.rootD z hz
  rw [rootScale (-1) (by simp) E hr,simpleMean e hr',meanD,S.toInverse.normalizedMean r hr]
  refine mul_le_mul_of_nonneg_left (mul_le_of_le_one_left ?_ pa) S.toInverse.pos.le
  change 0 ≤ meanD F (r*‖p.eval 0‖)
  rw [← simpleMean e hr']
  exact (parseval w hr').nonneg (fun _ => by have:=hr'.1; positivity)
lemma energySurplus (S:Spin n p F g) :
    π*(mass (seed n)-mass g) ≤ kappa n g-angular n g:=by
  have w:=S.hardy.even.lossNN S.high
  have b:=S.hardy.total
  have u:=S.ends
  have m:=Hardy.modelEq S.high
  unfold energyLoss at w
  unfold kappa angular constantC
  linarith [congrArg (π * ·) b,congrArg (sigma n * ·) u]
lemma tailBudget (S:Spin n p F g) (w:Hardy h)
    (e:∀ z ∈ ball (0:ℂ) 1,h z^2 = deriv F z)
    (hp:‖p.eval 0‖ < 1)
    (b:n * mass h ≤ mass (seed n)) :
    π*n*(mass h-meanSq h ‖p.eval 0‖) ≤ kappa n g-angular n g:=by
  refine le_trans ?_ (energySurplus S)
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (by linarith [originalInner S w e hp]) Real.pi_pos.le
end Tang.Scalar
namespace Tang.Scalar
open Tang.Path Tang.Mellin
open scoped ComplexConjugate
variable {n:ℕ} {p:ℂ[X]} {F g:ℂ → ℂ} {v:ℝ}
lemma quadratic (a b:ℂ) :
    ‖a‖^2 ≤ 5*‖b‖^2 + 5/4*‖a-b‖^2:=by
  have e:=pow_le_pow_left₀ (norm_nonneg _) (norm_le_norm_sub_add a b) 2
  linarith [sq_nonneg (‖a-b‖-4*‖b‖)]
lemma cost0 (S:Inverse n p F):‖deriv F 0‖ ≤ 0.38:=by
  have h:=(radialDeriv S 0 (by simp)).trans (rayConstant S)
  rw [norm_zero,zero_pow (by decide:2 ≠ 0),sub_zero,one_mul] at h
  linarith [S.pUpper]
lemma radiusScaled (S:Inverse n p F) (hv:0 ≤ v) :
    ‖deriv (phi p F) (t v)‖ ≤ ‖deriv F (p.eval 0*(t v:ℂ))‖:=by
  rw [S.normalizedDeriv (tDisk hv),norm_div,norm_mul,mul_div_assoc]
  exact mul_le_of_le_one_right (norm_nonneg _)
    ((div_le_one (norm_pos_iff.mpr S.centerPos)).mpr S.leRoot)
lemma quarter (S:Spin n p F g) :
    0 ≤ kappa n g-angular n g:=sub_nonneg.mpr S.chargeUpper.le
lemma tailDerivative (S:Spin n p F g) (hv:0 ≤ v) :
    (1-‖p.eval 0‖)*‖deriv (phi p F) (t v)‖ ≤
      1.9*(1-‖p.eval 0‖)+0.20*(kappa n g-angular n g)*v/n:=by
  obtain ⟨h,H,e,b⟩:=originalRoot S.toInverse
  have c0:‖h 0‖^2 ≤ 0.38:=by
    rw [← norm_pow,e _ (mem_ball_self one_pos)]
    exact cost0 S.toInverse
  rcases eq_or_lt_of_le S.toInverse.pUpper with eq|hp
  · rw [eq,sub_self,mul_zero,zero_mul]
    have p₀:=quarter S
    positivity
  have r:‖p.eval 0‖ ∈ Ioo (0:ℝ) 1:=⟨norm_pos_iff.mpr S.toInverse.atZero,hp⟩
  let w:=p.eval 0*(t v:ℂ)
  have l:=tail_point (w:=w) H r hv (by
    unfold w
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (tMem hv).1])
  have u:(5/8)*(mass h-meanSq h ‖p.eval 0‖) ≤
      0.20*(kappa n g-angular n g)/n:=by
    rw [le_div_iff₀ S.toInverse.pos]
    have pos:=mul_nonneg S.toInverse.pos.le (sub_nonneg.mpr (H.budget _ r))
    have pπ:5/8 ≤ 0.20*π:=by linarith [Real.pi_gt_d4]
    linarith [tailBudget S H e hp b,mul_le_mul_of_nonneg_right pπ pos]
  apply le_trans (mul_le_mul_of_nonneg_left (radiusScaled S.toInverse hv) (sub_nonneg.mpr hp.le))
  rw [← e _ (S.toInverse.scaledBall (tDisk hv)),norm_pow]
  change (1-‖p.eval 0‖)*‖h w‖^2 ≤ _
  rw [mul_div_right_comm (0.20*_) v]
  linarith [mul_le_mul_of_nonneg_left (quadratic (h w) (h 0)) (sub_nonneg.mpr hp.le),
    mul_le_mul_of_nonneg_left c0 (sub_nonneg.mpr hp.le),mul_le_mul_of_nonneg_right u hv]
end Tang.Scalar
namespace Tang.Scalar
open Tang.Path Tang.Mellin
open scoped ComplexConjugate
lemma norm_from_end {a b c v:ℝ} (ha:0 ≤ a) (hb:0 ≤ b) (hc:0 ≤ c)
    (f f':ℝ → ℂ) (h:∀ v,0 ≤ v → HasDerivAt f (f' v) v)
    (l:Tendsto f atTop (𝓝 0))
    (e:∀ v,0 ≤ v → a*‖f' v‖ ≤ Real.exp (-v)*(b+c*v))
    (hv:0 ≤ v) :
    a*‖f v‖ ≤ Real.exp (-v)*(b+c*(v+1)):=by
  let P (s:ℝ):=Real.exp (-s)*(b+c*(s+1))
  let H (s:ℝ):=a*(conj (f v)*f s).re - ‖f v‖*P s
  have dp (s:ℝ):HasDerivAt P (-(Real.exp (-s)*(b+c*s))) s:=by
    have d:=hasDerivAt_id' s
    refine (d.neg.exp.mul (((d.add_const 1).const_mul c).const_add b)).congr_deriv ?_
    simp only [Pi.neg_apply]
    ring
  have d (s:ℝ) (hs:0 ≤ s):HasDerivAt H
      (a*(conj (f v)*f' s).re - ‖f v‖*(-(Real.exp (-s)*(b+c*s)))) s:=by
    have q:=Complex.reCLM.hasFDerivAt.comp_hasDerivAt s ((h _ hs).const_mul (conj (f v)))
    exact (q.const_mul a).sub ((dp s).const_mul _)
  have m:MonotoneOn H (Ici 0):=monotoneOn_of_deriv_nonneg (convex_Ici _)
    (fun s hs => (d s hs).continuousAt.continuousWithinAt)
    (fun s hs => (d s (interior_subset hs)).differentiableAt.differentiableWithinAt) (by
      intro s hs
      have hs':0 ≤ s:=interior_subset hs
      rw [(d s hs').deriv]
      have g:=(neg_le_abs _).trans (Complex.abs_re_le_norm (conj (f v)*f' s))
      rw [norm_mul,Complex.norm_conj] at g
      linarith [mul_le_mul_of_nonneg_left g ha,mul_le_mul_of_nonneg_left (e s hs') (norm_nonneg (f v))])
  have neg:H v ≤ 0:=by
    have t:=(l.norm.const_mul ‖f v‖).const_mul a
    rw [norm_zero,mul_zero,mul_zero] at t
    apply ge_of_tendsto t
    filter_upwards [eventually_ge_atTop v] with s hs
    refine (m (mem_Ici.mpr hv) (mem_Ici.mpr (hv.trans hs)) hs).trans ?_
    have p:0 ≤ P s:=by
      have:=hv.trans hs
      unfold P
      positivity
    have g:=Complex.re_le_norm (conj (f v)*f s)
    rw [norm_mul,Complex.norm_conj] at g
    exact (sub_le_self _ (mul_nonneg (norm_nonneg (f v)) p)).trans
      (mul_le_mul_of_nonneg_left g ha)
  change a*‖f v‖ ≤ P v
  rcases eq_or_lt_of_le (norm_nonneg (f v)) with z|p
  · rw [← z,mul_zero]
    unfold P
    positivity
  apply le_of_mul_le_mul_left _ p
  have k:(conj (f v)*f v).re = ‖f v‖^2:=by
    rw [Complex.sq_norm,Complex.normSq_apply,Complex.mul_re,Complex.conj_re,Complex.conj_im]
    ring
  unfold H at neg
  rw [k] at neg
  linarith
theorem radiusGain {n:ℕ} {p:ℂ[X]} {F g:ℂ → ℂ} {v:ℝ}
    (S:Spin n p F g) (hv:0 ≤ v) :
    (1-‖p.eval 0‖)*‖z p F v‖ ≤ Real.exp (-v)*
      (1.9*(1-‖p.eval 0‖)+0.20*(kappa n g-angular n g)/n*(v+1)):=by
  have pp:=sub_nonneg.mpr S.toInverse.pUpper
  have bp:=quarter S
  let d (s:ℝ):=(Real.exp (-s):ℂ)*deriv (phi p F) (t s)
  apply norm_from_end pp (by positivity) (by positivity) (z p F) d _ S.pathLimit _ hv
  · intro s hs
    have h:=(((S.toInverse.normalizedAnalytic _ (tDisk hs)).differentiableAt.hasDerivAt.comp_ofReal
      ).scomp s (td s))
    rw [Complex.real_smul] at h
    exact h
  intro s hs
  unfold d
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),
    mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  rw [← mul_div_right_comm]
  exact tailDerivative S hs
end Tang.Scalar
open Set MeasureTheory MeasureTheory.Measure Polynomial ENNReal Metric Filter Topology Erdos1044
namespace Tang
open Tang.Path Logistic Exposure
namespace Vary
variable {V k h x y v s:ℝ} {g d:ℝ → ℝ}
open Mean
variable {n:ℕ}
noncomputable def giftFinite (h V:ℝ):=1 / ((π/V)^2+(h/2)^2) + 0.95
lemma chargeTotalFinite (hn:8 ≤ n) (V:ℝ) :
    IntegrableOn (tax (n:ℝ)⁻¹) (Ioc (0:ℝ) V) ∧
    (∫ v in Ioc (0:ℝ) V,tax (n:ℝ)⁻¹ v) ≤ 1.90:=by
  have hi:8 ≤ n:=by omega
  have k:=endLaw hi
  have t:=termInt k.low k.high
  refine ⟨t.1.mono_set Ioc_subset_Ioi_self,?_⟩
  have e:0 ≤ᵐ[volume.restrict (Ioi (0:ℝ))] tax (n:ℝ)⁻¹:=by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy using taxNN k.low hy
  refine (setIntegral_mono_set t.1 e (Eventually.of_forall (fun _ h => Ioc_subset_Ioi_self h))).trans
    (t.2.trans ?_)
  have q:=sub_pos.mpr k.high
  have j:(n:ℝ)⁻¹ ≤ 1/8:=by
    rw [← one_div]
    apply one_div_le_one_div_of_le (by norm_num)
    exact_mod_cast hn
  rw [div_le_iff₀ (by positivity)]
  linarith [Constants.pi_square.2]
lemma energyBudgetFinite (hn:8 ≤ n) (c:ContinuousOn d (Ici 0)) (z:0 < V)
    (e:gate n d V = 0) :
    IntegrableOn (energy n d) (Ioc (0:ℝ) V) ∧
    (∫ v in Ioc (0:ℝ) V,energy n d v) ≤ giftFinite (n:ℝ)⁻¹ V * pay n d 0 V:=by
  have hi:8 ≤ n:=by omega
  have w:=chargeTotalFinite hn V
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
  rw [giftFinite]
  linarith [mul_le_mul_of_nonneg_right w.2 (div_nonneg (payNN z.le n d) zero_le_two)]
lemma actEnergyFinite (hn:8 ≤ n) (c:ContinuousOn d (Ici 0)) (t:0 < V)
    (e:gate n d V=0) :
    Integrable (fun s => act n d V s ^ 2) (weight (n:ℝ)⁻¹) ∧
    (∫ s,act n d V s ^ 2 ∂weight (n:ℝ)⁻¹) ≤
      nu (tiltH n)^2 * (giftFinite (n:ℝ)⁻¹ V * pay n d 0 V):=by
  have hi:8 ≤ n:=by omega
  have w:=energyBudgetFinite hn c t e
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
open InnerProductSpace
open scoped RealInnerProductSpace
lemma rawVarianceFinite {a H:ℝ} {r:Space (n:ℝ)⁻¹} (hn:8 ≤ n) (c:ContinuousOn d (Ici 0))
    (z:0 < V) (e:gate n d V=0) (h:Represents (n:ℝ)⁻¹ a d r) (l:‖r‖^2 ≤ H) :
    pay n d 0 V ≤ H*D0 * (nu (tiltH n)^2*giftFinite (n:ℝ)⁻¹ V):=by
  have hi:8 ≤ n:=by omega
  have j:=actEnergyFinite hn c z e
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
  have t:0 ≤ giftFinite (n:ℝ)⁻¹ V:=by unfold giftFinite;positivity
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
namespace Tang
open InnerProductSpace Tang.Path Logistic
open scoped RealInnerProductSpace
namespace Mean
variable {n:ℕ} {p:ℂ[X]} {F g:ℂ → ℂ} {h b v:ℝ} {w:ℝ → ℝ}
open Vary
variable {V:ℝ}
lemma varianceFinite (S:Spin n p F g) (hn:8 ≤ n) (z:0 < V) :
    pay n (x n g) 0 V ≤ dur n V * (xMean n g V)^2 + H n g *
      (nu ((n:ℝ)⁻¹/2)^2 * (V^2/(π^2+(V/(2*n))^2) + 0.95)):=by
  obtain ⟨u,hu,r⟩:=existsControl S
  have w:Represents (n:ℝ)⁻¹ ((g 0).re-xMean n g V) (centered n g V) u:=by
    intro v hv
    rw [centered,r v hv]
    ring
  have b:=rawVarianceFinite hn (centerC S V) z (centerGate S z) w hu.le
  have h:giftFinite (n:ℝ)⁻¹ V = V^2/(π^2+(V/(2*n))^2)+0.95:=by
    have j:=positiveN S.high
    rw [giftFinite,show (π/V)^2+((n:ℝ)⁻¹/2)^2=(π^2+(V/(2*n))^2)/V^2 by field_simp]
    rw [div_div_eq_mul_div,one_mul]
  rw [centerPay S z,h,tiltH] at b
  rw [H]
  linarith
end Mean
end Tang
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
lemma exp_lower (k:ℕ):(2.7:ℝ)^k ≤ Real.exp k:=by
  have a:=pow_le_pow_left₀ (by norm_num:(0:ℝ) ≤ 2.7)
    (show 2.7 ≤ Real.exp 1 by linarith [Real.exp_one_gt_d9]) k
  rwa [← Real.exp_natCast_mul,mul_one] at a
lemma fade (S:Spin n p F g) {a b:ℝ} (k:ℕ) (ha:2 ≤ a)
    (hn:a^2 ≤ n) (h:2*a^4 < 2.7^k) (u:b+k ≤ 2*(2.76*a-3.30)) :
    (n:ℝ)^2*(1-‖p.eval 0‖) ≤ Real.exp (-b):=by
  have s:a ≤ Real.sqrt n:=(Real.le_sqrt (by linarith) (by positivity)).mpr hn
  have l:2*a^4 < Real.exp (-b)*Real.exp (2*(2.76*a-3.30)):=by
    rw [← Real.exp_add]
    exact (h.trans_le (exp_lower k)).trans_le (Real.exp_le_exp.mpr (by linarith))
  have t:=Pulse.tail ha s (Real.exp_pos _).le l
  rw [show (4:ℕ) = 2*2 from rfl,pow_mul,Real.sq_sqrt (Nat.cast_nonneg _)] at t
  have d:2*(n:ℝ)^2 < Real.exp (-b) * Real.exp (2*Pulse.width n):=t
  have w:1-‖p.eval 0‖ ≤ 2/Real.exp (2*Pulse.width n):=by
    linarith [Pulse.atanLower (Pulse.width n),S.toInverse.terminal]
  refine (mul_le_mul_of_nonneg_left w (sq_nonneg _)).trans ?_
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
  linarith
lemma timed {T:ℝ} (S:Spin n p F g) (D:Delay n g 400 T)
    {a b:ℝ} (k:ℕ) (hn:(n:ℝ) ≤ a) (h:a^2*0.19 ≤ 2.7^k)
    (u:400 ≤ (b-k)*n) :
    (n:ℝ)^2*(1-‖p.eval 0‖) ≤ Real.exp (b-T):=by
  have r:=D.before S (v:=T) ⟨D.valid,le_rfl⟩
  have np:=S.toInverse.pos
  have c:Real.exp ((k:ℝ)-b) ≤ ‖z p F T‖:=by
    apply (Real.le_log_iff_exp_le (norm_pos_iff.mpr (S.pathNe D.valid))).mp
    apply le_of_mul_le_mul_left _ np
    unfold axis at r
    linarith
  have e:=(mul_le_mul_of_nonneg_left c (sub_nonneg.mpr S.toInverse.pUpper)).trans
    (Scalar.radialSlack S.toInverse D.valid)
  rw [← mul_le_mul_iff_left₀ (Real.exp_pos (k-b)),mul_assoc,← Real.exp_add]
  have x:=mul_le_mul_of_nonneg_left e (sq_nonneg (n:ℝ))
  refine x.trans ?_
  rw [← mul_assoc]
  have t:=((mul_le_mul_of_nonneg_right (pow_le_pow_left₀ np.le hn 2)
    (by norm_num:(0:ℝ) ≤ 0.19)).trans h).trans (exp_lower k)
  exact (mul_le_mul_of_nonneg_right t (Real.exp_pos _).le).trans_eq (by
    rw [← Real.exp_add];congr 1;ring)
end High
end Tang
end
section
namespace Tang
open Tang.Schur Tang.Path
namespace High
variable {n m:ℕ} {p:ℂ[X]} {F g:ℂ → ℂ} {u v q r d l h Y:ℝ}
noncomputable def fadeCap (T:ℝ) :=
  min (Real.exp (-31)) (min (max (Real.exp (-90)) (Real.exp (13-T))) (Real.exp (19-T)))
theorem seal_bound {T:ℝ} (S:Spin n p F g) (hn:100 ≤ n) (h:Delay n g 400 T) (hT:T ≤ 400) :
    (n:ℝ)^2*(1-‖p.eval 0‖) ≤ fadeCap T:=by
  have a:=high hn
  refine le_min (fade S (a:=10) 11 (by norm_num) (by linarith) (by norm_num) (by norm_num)) ?_
  rcases le_total (n:ℝ) 500 with x|x
  · have u:(n:ℝ)^2*(1-‖p.eval 0‖) ≤ Real.exp (13-T):=by
      rcases le_total (n:ℝ) 200 with y|y
      · exact timed S h 9 y (by norm_num) (by norm_num;linarith)
      exact timed S h 11 x (by norm_num) (by norm_num;linarith)
    exact le_min (u.trans (le_max_right _ _)) (u.trans (Real.exp_le_exp.mpr (by linarith)))
  refine le_min ((fade S (a:=22) (b:=90) 16 (by norm_num) (by linarith)
    (by norm_num) (by norm_num)).trans (le_max_left _ _)) ?_
  rcases le_total (n:ℝ) 10000 with y|y
  · exact timed S h 18 y (by norm_num) (by norm_num; exact_mod_cast (show (400:ℝ) ≤ n by linarith))
  exact (fade S (a:=100) (b:=381) 20 (by norm_num) (by linarith)
    (by norm_num) (by norm_num)).trans (Real.exp_le_exp.mpr (by linarith))
end High
end Tang
end
end
end
end
