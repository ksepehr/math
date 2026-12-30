import Shift

/-!
# The moments in the Gaussian estimate

Continuous real increments, represented by finite lists on the unit
circle. The same pair estimates control the square of a single increment
and the error in the total sum of squares.

Research directed by Sepehr Karimi. Mathematics, Lean and drafting by
OpenAI Codex (GPT-6.3 Astra).
-/

namespace PositiveForms.Frequency
open MeasureTheory AddCircle
open scoped InnerProductSpace
noncomputable section

theorem realized_square {G : H} {g : Torus → ℝ}
    (h : ⇑G =ᵐ[μ] fun z => (g z : ℂ)) :
    (∫ z, g z ^ 2 ∂μ) = ‖G‖^2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [h] with z hz
  rw [hz, real_inner_self_eq_norm_sq, Complex.norm_real, Real.norm_eq_abs, sq_abs]

theorem continuous_product {f g : Torus → ℝ} (hf : Continuous f) (hg : Continuous g) :
    (∫ z, f z * g z ∂μ) ≤
      Real.sqrt (∫ z, f z ^ 2 ∂μ) * Real.sqrt (∫ z, g z ^ 2 ∂μ) := by
  let V := Lp ℝ 2 μ
  have hF := hf.memLp_of_hasCompactSupport (p := 2) (μ := μ) (HasCompactSupport.of_compactSpace _)
  have hG := hg.memLp_of_hasCompactSupport (p := 2) (μ := μ) (HasCompactSupport.of_compactSpace _)
  let F : V := hF.toLp f
  let G : V := hG.toLp g
  have h : ∀ (X Y : V) (a b : Torus → ℝ), ⇑X =ᵐ[μ] a → ⇑Y =ᵐ[μ] b →
      (∫ z, a z * b z ∂μ) = ⟪X, Y⟫_ℝ := by
    intro X Y a b ha hb
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [ha, hb] with z hz ht
    rw [hz, ht, Real.inner_apply]
  simp_rw [sq]
  rw [h F G f g hF.coeFn_toLp hG.coeFn_toLp, h F F f f hF.coeFn_toLp hF.coeFn_toLp,
    h G G g g hG.coeFn_toLp hG.coeFn_toLp, real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)]
  exact real_inner_le_norm _ _

theorem continuous_abs {f : Torus → ℝ} (hf : Continuous f) :
    (∫ z, |f z| ∂μ) ≤ Real.sqrt (∫ z, f z ^ 2 ∂μ) := by
  simpa using continuous_product hf.abs (continuous_const (y := (1:ℝ)))

variable {p x y L B : ℕ} {K : ℝ}

def Family.vector (F : Family p x y L K) (k : ℕ) : H :=
  ∑ i ∈ F.I, F.c i • fourierLp 2 (F.index k i)

theorem Family.realize (F : Family p x y L K) (k : ℕ) :
    ⇑(F.vector k) =ᵐ[μ] F.eval k := by
  apply sum_ae F.I _ (fun i z => F.c i * fourier (F.index k i) z)
  intro i
  filter_upwards [Lp.coeFn_smul (F.c i) (fourierLp 2 (F.index k i) : H),
    coeFn_fourierLp (T := 1) 2 (F.index k i)] with z hz ht
  rw [hz, Pi.smul_apply, ht, smul_eq_mul]

theorem Family.energy (F : Family p x y L K) (hp : p.Prime) (hxy : 2*y < x)
    (hy0 : 0 < y) (k : ℕ) : ‖F.vector k‖^2 ≤ (L+1 : ℝ) * K^2 := by
  have ht : Set.InjOn (F.index k) ↑F.I := by
    intro i hi j hj hij
    have hp' : (p:ℤ)^k ≠ 0 := pow_ne_zero _ (by exact_mod_cast hp.ne_zero)
    apply (F.hf.spaced hp hxy hy0).injective hi hj
    exact_mod_cast mul_left_cancel₀ hp' (mul_left_cancel₀ F.sign_ne hij)
  have hi : F.I.card ≤ L+1 := by
    rw [← Finset.card_range (L+1)]
    exact Finset.card_le_card fun i h => Finset.mem_range.mpr (Nat.lt_succ_of_le (F.hf.bound i h))
  rw [vector, parseval F.I (F.index k) F.c ht]
  refine (Finset.sum_le_sum (g := fun _ => K^2) (fun i h =>
    pow_le_pow_left₀ (norm_nonneg _) (F.hc i h) 2)).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hi) (sq_nonneg _)

variable {ι : Type} [Fintype ι] {R : ℕ → ι → Family p x y L K}
variable {u : Torus → ℕ → ℝ}

theorem Represents.second (hu : Represents R u)
    (hp : p.Prime) (hxy : 2*y < x) (hy0 : 0 < y) (k : ℕ) :
    (∫ z, (u z k)^2 ∂μ) ≤ (Fintype.card ι:ℝ)^2 * ((L+1 : ℝ) * K^2) := by
  let A := fun i => (R k i).vector k
  have ha : ⇑(∑ i, A i) =ᵐ[μ] fun z => (u z k : ℂ) := by
    simp_rw [show ∀ z, (u z k : ℂ) = X R k z from hu k]
    exact sum_ae Finset.univ A (fun i => (R k i).eval k) fun i => (R k i).realize k
  have ht : ‖∑ i, A i‖ ≤ (Fintype.card ι:ℝ) * Real.sqrt ((L+1 : ℝ) * K^2) := by
    refine (norm_sum_le _ _).trans ?_
    have h : ∀ i ∈ Finset.univ, ‖A i‖ ≤ Real.sqrt ((L+1 : ℝ) * K^2) :=
      fun i _ => Real.le_sqrt_of_sq_le ((R k i).energy hp hxy hy0 k)
    simpa only [Finset.card_univ, nsmul_eq_mul] using Finset.sum_le_card_nsmul _ _ _ h
  rw [realized_square (g := fun z => u z k) ha]
  refine (pow_le_pow_left₀ (norm_nonneg _) ht 2).trans ?_
  rw [mul_pow, Real.sq_sqrt (by positivity)]

def energy (u : Torus → ℕ → ℝ) (k : ℕ) : ℝ :=
  ∫ z, (u z k)^2 ∂μ

theorem energy_nonneg (u : Torus → ℕ → ℝ) (k : ℕ) : 0 ≤ energy u k :=
  integral_nonneg fun z => sq_nonneg (u z k)

theorem Represents.cast_center (hu : Represents R u) (k : ℕ) (z : Torus) :
    (X R k z)^2 - (∫ t, (X R k t)^2 ∂μ) =
      (↑((u z k)^2 - energy u k) : ℂ) := by
  simp_rw [← show ∀ z, (u z k : ℂ) = X R k z from hu k, ← Complex.ofReal_pow,
    integral_complex_ofReal, ← Complex.ofReal_sub, energy]

theorem Represents.norm_center (hu : Represents R u) (hp : p.Prime)
    (hxy : 2*y < x) (hy0 : 0 < y) (k : ℕ) :
    Real.sqrt (∫ z, ((u z k)^2 - energy u k)^2 ∂μ) ≤
      (Fintype.card ι:ℝ)^2 * Real.sqrt (2*((L:ℝ)+1)^2 * (K^2)^2) := by
  have ht := row_as_square R hp k
  simp_rw [hu.cast_center] at ht
  rw [realized_square (g := fun z => (u z k)^2 - energy u k) ht,
    Real.sqrt_sq (norm_nonneg _)]
  have hb := row_bound (products R) k 0 (fun P => P.before hp hxy hy0 k)
  simpa only [Fintype.card_prod, Nat.cast_mul,
      show (Fintype.card ι : ℝ)^2 = (Fintype.card ι : ℝ) * Fintype.card ι from sq _] using hb

theorem cubic_control {f : Torus → ℝ} (hc : Continuous f) (m : ℝ) (hm : 0 ≤ m) :
    (∫ z, |f z|^3 ∂μ) ≤ Real.sqrt (∫ z, (f z)^2 ∂μ) *
      (Real.sqrt (∫ z, ((f z)^2 - m)^2 ∂μ) + m) := by
  have h := continuous_product hc.abs ((hc.pow 2).sub (continuous_const (y := m)))
  change (∫ z, |f z| * ((f z)^2 - m) ∂μ) ≤
    Real.sqrt (∫ z, |f z|^2 ∂μ) * Real.sqrt (∫ z, ((f z)^2 - m)^2 ∂μ) at h
  have he : ∀ z, |f z| * ((f z)^2 - m) = |f z|^3 - |f z| * m := by
    intro z; rw [mul_sub, pow_succ |f z| 2, sq_abs, mul_comm]
  simp_rw [he, sq_abs] at h
  rw [integral_sub (f := fun z => |f z|^3) (g := fun z => |f z| * m)
      (continuous_L1 (hc.abs.pow 3)) (continuous_L1 (hc.abs.mul continuous_const)),
      integral_mul_const] at h
  rw [mul_add]
  linarith [mul_le_mul_of_nonneg_right (continuous_abs hc) hm]

theorem Represents.cubic (hu : Represents R u)
    (hp : p.Prime) (hxy : 2*y < x) (hy0 : 0 < y) (k : ℕ) :
    let D := (Fintype.card ι:ℝ)^2
    let M := D * (((L:ℝ)+1) * K^2)
    let V := D * Real.sqrt (2*((L:ℝ)+1)^2 * (K^2)^2)
    (∫ z, |u z k|^3 ∂μ) ≤ Real.sqrt M * (V + M) := by
  intro D M V
  have h2 : energy u k ≤ M := hu.second hp hxy hy0 k
  have ht : 0 ≤ energy u k := energy_nonneg u k
  exact (cubic_control (hu.cont k) (energy u k) ht).trans
    (mul_le_mul (Real.sqrt_le_sqrt h2) (add_le_add (hu.norm_center hp hxy hy0 k) h2)
      (add_nonneg (Real.sqrt_nonneg _) ht) (Real.sqrt_nonneg M))

def total (u : Torus → ℕ → ℝ) (s : ℕ) := ∑ k ∈ Finset.range s, energy u k

theorem Represents.violation (hu : Represents R u) (s : ℕ)
    (hp : p.Prime) (hxy : 2*y < x) (hy0 : 0 < y) (hx : p.Coprime x) (hy : p.Coprime y)
    (hB : liftCost p x y + Nat.log p (2*(2*L)) < B) :
    let D := (Fintype.card ι:ℝ)^2
    let V := D * Real.sqrt (2*((L:ℝ)+1)^2 * (K^2)^2)
    let U := D * Real.sqrt (((L:ℝ)+1)*(K^2)^2)
    (∫ z, |(∑ k ∈ Finset.range s, (u z k)^2) - total u s| ∂μ) ≤
      Real.sqrt ((s:ℝ) * ((2*B)*V^2 + s*(U*V))) := by
  intro D V U
  obtain ⟨G,hg,h⟩ := centered_square_bound R s hp hxy hy0 hx hy hB
  let f := fun z => (∑ k ∈ Finset.range s, (u z k)^2) - total u s
  have he : ⇑G =ᵐ[μ] fun z => (f z : ℂ) := by
    filter_upwards [hg] with z hz
    rw [hz]
    simp_rw [hu.cast_center, ← Complex.ofReal_sum, Finset.sum_sub_distrib, f, total]
  have hc : Continuous f := by
    have ht : ∀ k, Continuous fun z => u z k := hu.cont
    unfold f
    fun_prop
  refine (continuous_abs hc).trans ?_
  rw [realized_square he]
  exact Real.sqrt_le_sqrt h

/-- Finite Gaussian approximation for the represented real trigonometric
polynomials. For tests at t, scale the rows and coefficient bound by t
and |t| respectively. The bound is uniform over the supports. -/
theorem gaussian_bound (hu : Represents R u) (s : ℕ)
    (hp : p.Prime) (hxy : 2*y < x) (hy0 : 0 < y) (hx : p.Coprime x) (hy : p.Coprime y)
    (hB : liftCost p x y + Nat.log p (2*(2*L)) < B) :
    let D := (Fintype.card ι:ℝ)^2
    let M := D * (((L:ℝ)+1)*K^2)
    let V := D * Real.sqrt (2*((L:ℝ)+1)^2 * (K^2)^2)
    let U := D * Real.sqrt (((L:ℝ)+1)*(K^2)^2)
    ‖(∫ z, phase (∑ k ∈ Finset.range s, u z k) ∂μ) -
        (Real.exp (-(total u s/2)) : ℂ)‖ ≤
      3 * (s * (Real.sqrt M * (V + M))) +
        Real.sqrt ((s:ℝ) * ((2*B)*V^2 + s*(U*V))) / 2 := by
  intro D M V U
  have ht : 0 ≤ total u s := Finset.sum_nonneg fun k _ => energy_nonneg u k
  refine (hu.characteristic hp s ht).trans (add_le_add (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    (div_le_div_of_nonneg_right (hu.violation s hp hxy hy0 hx hy hB) (by norm_num)))
  have hs := Finset.sum_le_card_nsmul (Finset.range s)
    (fun k => ∫ z, |u z k|^3 ∂μ) (Real.sqrt M * (V + M)) fun k _ => hu.cubic hp hxy hy0 k
  simpa only [Finset.card_range, nsmul_eq_mul] using hs

end
end PositiveForms.Frequency
