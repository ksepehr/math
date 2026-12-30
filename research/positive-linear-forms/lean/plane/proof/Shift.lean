import Clipped

/-!
# The martingale cancellation from a circle translation

The suffix of the array is unchanged by a shift of length 1/p^(k+1).
Every frequency in row k has p-adic order exactly k. This proves the
required cancellation without a conditional expectation API.

Research directed by Sepehr Karimi. Mathematics, Lean and drafting by
OpenAI Codex (GPT-6.3 Astra).
-/

namespace PositiveForms.Frequency
open AddCircle MeasureTheory Complex
noncomputable section

variable {p x y L : ℕ} {K : ℝ}

theorem shifted_mode (n : ℕ) (m : ℤ) (z : Torus) :
    fourier m (z + step n) = fourier m z * fourier m (step n) := by
  simpa only [one_smul, pow_one] using translate_mode z n 1 m

theorem shifted_zero {n : ℕ} (hn : 0 < n) {m : ℤ} (hm : ¬(n:ℤ) ∣ m)
    {W : Torus → ℂ} (hw : ∀ z, W (z + step n) = W z) :
    ∫ z, W z * fourier m z ∂μ = 0 := by
  have h := integral_add_right_eq_self (μ := μ)
    (fun z => W z * fourier m z) (step n)
  simp_rw [hw, shifted_mode, ← mul_assoc] at h
  rw [integral_mul_const] at h
  have hs := mt (step_iff hn m).mp hm
  exact (mul_eq_zero.mp (show (∫ z, W z * fourier m z ∂μ) *
    (fourier m (step n) - 1) = 0 by rw [mul_sub, h, mul_one, sub_self])).resolve_right
      (sub_ne_zero.mpr hs)

theorem Family.low (F : Family p x y L K) (hp : p.Prime) {i : ℕ} (hi : i ∈ F.I)
    (k : ℕ) : ¬(↑(p^(k+1) : ℕ) : ℤ) ∣ F.index k i := by
  intro h
  have h' := dvd_mul_of_dvd_right h F.σ
  rw [Family.index, ← mul_assoc, F.unit, one_mul, pow_succ, Nat.cast_mul, Nat.cast_pow,
    mul_dvd_mul_iff_left (pow_ne_zero _ (show (p:ℤ) ≠ 0 by exact_mod_cast hp.ne_zero))] at h'
  apply hp.coprime_iff_not_dvd.mp (F.hf.unitAt i hi)
  exact_mod_cast h'

theorem Family.high (F : Family p x y L K) (hp : p.Prime) {k j : ℕ} (hj : k < j)
    (z : Torus) : F.eval j (z + step (p^(k+1))) = F.eval j z := by
  apply Finset.sum_congr rfl
  intro i _
  have h : (↑(p^(k+1) : ℕ) : ℤ) ∣ F.index j i := by
    rw [Family.index, Nat.cast_pow]
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (pow_dvd_pow _ hj) _) _
  rw [shifted_mode, (step_iff (pow_pos hp.pos _) _).mpr h, mul_one]

theorem Family.low_integral (F : Family p x y L K) (hp : p.Prime) (k : ℕ)
    {W : Torus → ℂ} (hc : Continuous W) (hw : ∀ z, W (z + step (p^(k+1))) = W z) :
    ∫ z, W z * F.eval k z ∂μ = 0 := by
  simp_rw [Family.eval, Finset.mul_sum, ← mul_assoc]
  rw [finite_integral F.I (fun i z => W z * F.c i * fourier (F.index k i) z) (by
    intro i
    fun_prop)]
  exact Finset.sum_eq_zero fun i hi =>
    shifted_zero (pow_pos hp.pos _) (F.low hp hi k) (W := fun z => W z * F.c i)
      (fun z => by rw [hw])

variable {ι : Type} [Fintype ι] {R : ℕ → ι → Family p x y L K}
variable {u : Torus → ℕ → ℝ}

/-- The mathematical application pairs opposite frequencies into cosines.
This condition says that the chosen real increments represent these rows. -/
def Represents (R : ℕ → ι → Family p x y L K) (u : Torus → ℕ → ℝ) :=
  ∀ k z, (u z k : ℂ) = X R k z

theorem Represents.cont (hu : Represents R u) (k : ℕ) :
    Continuous (fun z => u z k) := by
  have h : Continuous (fun z => X R k z) := by
    unfold X
    exact continuous_finsetSum _ (fun i _ => Family.cont _ _)
  simpa only [Function.comp_def, ← show ∀ z, (u z k : ℂ) = X R k z from hu k,
    Complex.ofReal_re] using Complex.continuous_re.comp h

theorem Represents.fixed (hu : Represents R u) (hp : p.Prime)
    {k j : ℕ} (hj : k < j) (z : Torus) :
    u (z + step (p^(k+1))) j = u z j := by
  apply Complex.ofReal_injective
  rw [hu j, hu j]
  exact Finset.sum_congr rfl (fun i _ => Family.high _ hp hj z)

theorem Represents.fixed_weight (hu : Represents R u) (hp : p.Prime)
    (s k : ℕ) (v : ℝ) (z : Torus) :
    weight s (u (z + step (p^(k+1)))) v (k+1) = weight s (u z) v (k+1) := by
  unfold weight squares suffix
  congr 1
  · exact Finset.sum_congr rfl (fun j hj => hu.fixed hp (Finset.mem_Ico.mp hj).1 z)
  · exact Finset.sum_congr rfl (fun j hj =>
      congrArg (fun x : ℝ => x^2) (hu.fixed hp (Finset.mem_Ico.mp hj).1 z))

theorem Represents.weight_cont (hu : Represents R u) (s k : ℕ) (v : ℝ) :
    Continuous (fun z => weight s (u z) v k) := by
  have h : ∀ j, Continuous (fun z => u z j) := hu.cont
  unfold weight damped phase reserve squares suffix
  fun_prop

theorem Represents.centered_step (hu : Represents R u) (hp : p.Prime)
    (s k : ℕ) (v : ℝ) :
    ∫ z, innovation s (u z) v k ∂μ = 0 := by
  let W := fun z => weight s (u z) v (k+1)
  have hc : Continuous W := hu.weight_cont _ _ _
  have hw : ∀ z, W (z + step (p^(k+1))) = W z := hu.fixed_weight hp s k v
  change (∫ z, W z * (u z k * I) ∂μ) = 0
  simp_rw [← mul_assoc, integral_mul_const, show ∀ z, (u z k : ℂ) = X R k z from hu k,
    X, Finset.mul_sum]
  rw [finite_integral Finset.univ (fun i z => W z * (R k i).eval k z)
      (fun i => hc.mul (Family.cont _ _)), Finset.sum_eq_zero
        (fun i _ => (R k i).low_integral hp k hc hw), zero_mul]

theorem continuous_L1 {E : Type*} [NormedAddCommGroup E] {f : Torus → E} (h : Continuous f) :
    Integrable f μ :=
  h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem Represents.continuous_innovation (hu : Represents R u) (s k : ℕ) (v : ℝ) :
    Continuous (fun z => innovation s (u z) v k) := by
  have hc := hu.cont k
  have hw := hu.weight_cont s (k+1) v
  unfold innovation
  fun_prop

/-- A finite characteristic-function bound for the geometric rows.
Absorb the scalar test parameter into the coefficients. -/
theorem Represents.characteristic (hu : Represents R u) (hp : p.Prime)
    (s : ℕ) {v : ℝ} (hv : 0 ≤ v) :
    ‖(∫ z, phase (∑ k ∈ Finset.range s, u z k) ∂μ) - (Real.exp (-(v/2)) : ℂ)‖ ≤
      3 * (∑ k ∈ Finset.range s, ∫ z, |u z k|^3 ∂μ) +
        (∫ z, |(∑ k ∈ Finset.range s, (u z k)^2) - v| ∂μ) / 2 := by
  let g := fun z => phase (∑ k ∈ Finset.range s, u z k)
  let c := (Real.exp (-(v/2)) : ℂ)
  let l := fun z => ∑ k ∈ Finset.range s, innovation s (u z) v k
  let r := fun z => ∑ k ∈ Finset.range s, |u z k|^3
  let a := fun z => |(∑ k ∈ Finset.range s, (u z k)^2) - v|
  have hc : ∀ k, Continuous (fun z => u z k) := hu.cont
  have hg : Continuous g := by unfold g phase; fun_prop
  have hl : Continuous l := continuous_finsetSum _ (fun k _ => hu.continuous_innovation _ k v)
  have hr : Continuous r := by unfold r; fun_prop
  have ha : Continuous a := by unfold a; fun_prop
  have hz : (∫ z, l z ∂μ) = 0 := by
    rw [show l = (fun z => ∑ k ∈ Finset.range s, innovation s (u z) v k) from rfl,
      finite_integral _ (fun k z => innovation s (u z) v k)
        (fun k => hu.continuous_innovation s k v)]
    exact Finset.sum_eq_zero fun k _ => hu.centered_step hp s k v
  have hdet : ∀ z, ‖g z - c - l z‖ ≤ 3 * r z + a z / 2 :=
    fun z => gaussian_deterministic s (u z) hv
  have hb := (norm_integral_le_integral_norm (μ := μ) (fun z => g z - c - l z)).trans
    (integral_mono (continuous_L1 (((hg.sub continuous_const).sub hl).norm))
      (continuous_L1 ((continuous_const.mul hr).add (ha.div_const 2))) hdet)
  change ‖∫ z, g z - c - l z ∂μ‖ ≤ ∫ z, 3 * r z + a z / 2 ∂μ at hb
  rw [integral_sub (f := fun z => g z - c) (continuous_L1 (hg.sub continuous_const)) (continuous_L1 hl),
    integral_sub (continuous_L1 hg) (integrable_const _), integral_const, probReal_univ,
    one_smul, hz, sub_zero, integral_add (f := fun z => 3 * r z) (continuous_L1 (continuous_const.mul hr))
      (continuous_L1 (ha.div_const _)), integral_const_mul, integral_div] at hb
  unfold r at hb
  rw [integral_finsetSum _ (f := fun k z => |u z k|^3)
    (fun i _ => continuous_L1 ((hc i).abs.pow 3))] at hb
  exact hb

end
end PositiveForms.Frequency
