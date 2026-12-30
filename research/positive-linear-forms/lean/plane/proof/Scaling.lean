import Gaussian
import Support
open Filter Topology MeasureTheory AddCircle

namespace PositiveForms.Frequency
noncomputable section

/-!
The finite Gaussian error tends to zero on square-length arrays. Shorter
rows and lists can be padded with zeros. The depth of projection can be
chosen of order the square root of the row count.

Research directed by Sepehr Karimi. Mathematics, Lean and drafting by
OpenAI Codex (GPT-6.3 Astra).
-/

def depth (c n : ℕ) := c + 2*(n+1)

theorem depth_ok {p : ℕ} (hp : p.Prime) (c n : ℕ) :
    c + Nat.log p (2*(2*(n^2-1))) < depth c n := by
  refine Nat.add_lt_add_left ?_ _
  by_cases hz : 2*(2*(n^2-1)) = 0
  · rw [hz, Nat.log_zero_right]
    omega
  apply Nat.log_lt_of_lt_pow hz
  calc
    2 * (2 * (n^2 - 1)) ≤ (2*n)^2 := by rw [mul_pow]; omega
    _ < (p^(n+1))^2 := by
      apply Nat.pow_lt_pow_left _ (by norm_num)
      rw [pow_succ, mul_comm 2 n]
      exact Nat.mul_lt_mul_of_lt_of_le (Nat.lt_pow_self hp.one_lt) hp.two_le hp.pos
    _ = p^(2*(n+1)) := by rw [← pow_mul, mul_comm]

def reducedError (c : ℕ) (D a z : ℝ) :=
  let m := D * a^2
  let v := D * Real.sqrt (2*(a^2)^2)
  let u := D * Real.sqrt ((a^2)^2)
  3 * Real.sqrt m * (v + m) * z +
    Real.sqrt (2 * (((c:ℝ)+2)*z^2+2*z) * v^2 + u*v*z) / 2

theorem reduced_tends (c : ℕ) (D a : ℝ) :
    Tendsto (fun n : ℕ => reducedError c D a (n:ℝ)⁻¹) atTop (𝓝 0) := by
  have hc : Continuous (reducedError c D a) := by unfold reducedError; fun_prop
  have hzero : reducedError c D a 0 = 0 := by simp [reducedError]
  rw [← hzero]
  exact (hc.tendsto 0).comp (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)

theorem reduce_error (c n : ℕ) (hn : 1 ≤ n) {D : ℝ} (hd : 0 ≤ D) (a : ℝ) :
    let L : ℕ := n^2 - 1
    let C := a / (n:ℝ)^2
    let M := D * (((L:ℝ)+1)*C^2)
    let V := D * Real.sqrt (2*((L:ℝ)+1)^2 * (C^2)^2)
    let U := D * Real.sqrt (((L:ℝ)+1)*(C^2)^2)
    3 * ((↑(n^2 : ℕ) : ℝ) * (Real.sqrt M * (V + M))) +
        Real.sqrt ((↑(n^2 : ℕ) : ℝ) *
          ((2*depth c n)*V^2 + (↑(n^2 : ℕ) : ℝ)*(U*V))) / 2 =
      reducedError c D a (n:ℝ)⁻¹ := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hL : ((↑(n^2-1 : ℕ) : ℝ)+1) = (n:ℝ)^2 := by
    have hl : 1 ≤ n^2 := Nat.one_le_pow 2 n hn
    rw [Nat.cast_sub hl, Nat.cast_one, sub_add_cancel, Nat.cast_pow]
  dsimp only
  rw [hL, Nat.cast_pow]
  let m := D * a^2
  let v := D * Real.sqrt (2*(a^2)^2)
  let u := D * Real.sqrt ((a^2)^2)
  have hm : D * ((n:ℝ)^2*(a/(n:ℝ)^2)^2) = m/(n:ℝ)^2 := by
    dsimp [m]; field_simp
  have hv : D * Real.sqrt (2*((n:ℝ)^2)^2 * ((a/(n:ℝ)^2)^2)^2) = v/(n:ℝ)^2 := by
    rw [show 2*((n:ℝ)^2)^2 * ((a/(n:ℝ)^2)^2)^2 =
        (2*(a^2)^2)/((n:ℝ)^2)^2 by field_simp,
      Real.sqrt_div (by positivity), Real.sqrt_sq (by positivity), ← mul_div_assoc]
  have hu : D * Real.sqrt ((n:ℝ)^2 * ((a/(n:ℝ)^2)^2)^2) = u/(n:ℝ)^3 := by
    rw [show (n:ℝ)^2 * ((a/(n:ℝ)^2)^2)^2 =
        (a^2)^2/((n:ℝ)^3)^2 by field_simp,
      Real.sqrt_div (by positivity), Real.sqrt_sq (x:=(n:ℝ)^3) (by positivity), ← mul_div_assoc]
  rw [hm, hv, hu, Real.sqrt_div (by dsimp [m]; positivity), Real.sqrt_sq hn'.le]
  unfold depth reducedError
  push_cast
  dsimp only [m,v,u]
  congr 1
  · field_simp
  · congr 2
    field_simp
    ring

def energy2 (Z : Torus → ℝ) := ∫ z, (Z z)^2 ∂μ

/-- Uniformity in the row coefficients, index sets and frequency numerators. -/
theorem scaled_normal {p x y n d : ℕ} {K : ℝ}
    {R : ℕ → Fin d → Family p x y (n^2-1) (K/(n:ℝ)^2)}
    {u : Torus → ℕ → ℝ} (hu : Represents R u) (t : ℝ) (hn : 1 ≤ n)
    (hp : p.Prime) (hxy : 2*y < x) (hy0 : 0 < y) (hx : p.Coprime x) (hy : p.Coprime y) :
    ‖torusCF (arraySum u (n^2)) t - normalCF (energy2 (arraySum u (n^2))) t‖ ≤
      reducedError (liftCost p x y) ((d:ℝ)^2) (|t| * K) (n:ℝ)⁻¹ := by
  have h := finite_normal hu (n^2) t hp hxy hy0 hx hy (depth_ok hp (liftCost p x y) n)
  simp only [Fintype.card_fin, ← mul_div_assoc] at h
  refine h.trans_eq ?_
  exact reduce_error _ _ hn (sq_nonneg (d:ℝ)) (|t| * K)

end
end PositiveForms.Frequency

