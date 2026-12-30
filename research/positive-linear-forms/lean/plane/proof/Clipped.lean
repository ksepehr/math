import Square

/-!
# A clipped exponential for the finite Gaussian approximation

A quantitative check on the normal approximation. A bounded multiplier
gives a finite inequality without stopping the array. The target variance
may be arbitrary and nonnegative. See also the stopping argument in the
manuscript, which is a different proof.

Research directed by Sepehr Karimi. Mathematics, Lean and drafting by
OpenAI Codex (GPT-6.3 Astra).
-/

namespace PositiveForms.Frequency
open Complex
noncomputable section

/-- Elementary bound on the oscillatory Taylor remainder at small arguments. -/
theorem phase_error {x : ℝ} (hx : |x| ≤ 1) :
    ‖exp (x * I) - (1 + x * I - (↑(x^2 / 2 : ℝ) : ℂ))‖ ≤ |x|^3 := by
  have hb : ‖x * I‖ ≤ 1 := by simpa [norm_mul] using hx
  have hc := Complex.exp_bound hb (n := 3) (by decide)
  have he : (∑ m ∈ Finset.range 3, (x * I)^m / (m.factorial : ℂ)) =
      1 + x * I - (↑(x^2 / 2 : ℝ) : ℂ) := by
    norm_num [Finset.sum_range_succ, Nat.factorial, mul_pow, Complex.I_sq]
    ring
  rw [he, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one] at hc
  apply hc.trans
  norm_num [Nat.factorial]
  nlinarith [show 0 ≤ |x|^3 by positivity]

theorem damp_bounds {d : ℝ} (hd : 0 ≤ d) :
    0 ≤ 1 - Real.exp (-d) ∧ 1 - Real.exp (-d) ≤ d := by
  constructor
  · simpa using Real.exp_le_one_iff.mpr (neg_nonpos.mpr hd)
  · linarith [Real.add_one_le_exp (-d)]

/-- The linear error measures only the amount clipped in this step. -/
theorem damped_phase {d x : ℝ} (hd : 0 ≤ d) (hu : d ≤ x^2 / 2) :
    ‖exp (x * I) - (Real.exp (-d) : ℂ) * (1 + x * I)‖ ≤
      3 * |x|^3 + (x^2 / 2 - d) := by
  have h := damp_bounds hd
  have hn : 0 ≤ |x| := abs_nonneg _
  have he : |x|^2 = x^2 := sq_abs _
  by_cases hx : |x| ≤ 1
  · have ht : d ≤ |x| := by nlinarith
    have hq : |Real.exp (-d) - 1 - (-d)| ≤ (-d)^2 :=
      Real.abs_exp_sub_one_sub_id_le (by rw [abs_neg, abs_of_nonneg hd]; exact ht.trans hx)
    have hdx : |x| * d ≤ |x|^3 := by
      have hh : d ≤ |x|^2 := by linarith
      nlinarith [mul_le_mul_of_nonneg_left hh hn]
    have r : |x^2 / 2 - (1 - Real.exp (-d))| ≤ (x^2 / 2 - d) + |x|^3 := by
      rw [abs_of_nonneg (by linarith : 0 ≤ x^2 / 2 - (1 - Real.exp (-d)))]
      nlinarith [(abs_le.mp hq).2, mul_le_mul_of_nonneg_right ht hd]
    have u : |x| * |1 - Real.exp (-d)| ≤ |x|^3 := by
      rw [abs_of_nonneg h.1]
      exact (mul_le_mul_of_nonneg_left h.2 hn).trans hdx
    have eq : exp (x * I) - (Real.exp (-d) : ℂ) * (1 + x * I) =
        exp (x * I) - (1 + x * I - (↑(x^2 / 2 : ℝ) : ℂ)) -
        (↑(x^2 / 2 - (1 - Real.exp (-d)) : ℝ) : ℂ) +
        x * I * (↑(1 - Real.exp (-d) : ℝ) : ℂ) := by push_cast; ring
    rw [eq]
    apply (norm_add_le _ _).trans
    apply (add_le_add_left (norm_sub_le _ _) _).trans
    rw [norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
      Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs]
    linarith [phase_error hx]
  · have hn1 : 1 ≤ |x| := le_of_not_ge hx
    have h3 : |x| ≤ |x|^3 := by nlinarith [mul_nonneg (sub_nonneg.mpr hn1) (sq_nonneg |x|)]
    apply (norm_sub_le _ _).trans
    rw [norm_exp_ofReal_mul_I, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _)]
    have hl := norm_add_le (1 : ℂ) (x * I)
    rw [norm_one, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one] at hl
    have hl' := mul_le_of_le_one_left (norm_nonneg (1 + x * I)) (sub_nonneg.mp h.1)
    linarith

/-- Unused part of the variance budget, with the Gaussian factor 1/2. -/
def reserve (v q : ℝ) := max (v - q) 0 / 2

def phase (s : ℝ) := exp (s * I)

def damped (v s q : ℝ) : ℂ := phase s * Real.exp (-reserve v q)

theorem reserve_step (v q x : ℝ) :
    0 ≤ reserve v q - reserve v (q + x^2) ∧
      reserve v q - reserve v (q + x^2) ≤ x^2 / 2 := by
  unfold reserve
  simp only [max_def]
  split_ifs <;> constructor <;> nlinarith [sq_nonneg x]

theorem damped_step (v s q x : ℝ) :
    ‖damped v (s + x) (q + x^2) - damped v s q - damped v s q * (x * I)‖ ≤
      3 * |x|^3 + (x^2 / 2 - (reserve v q - reserve v (q + x^2))) := by
  let d := reserve v q - reserve v (q + x^2)
  let c := damped v s (q + x^2)
  have hn : 0 ≤ reserve v (q + x^2) := by unfold reserve; positivity
  have hc : ‖c‖ ≤ 1 := by
    rw [show c = phase s * Real.exp (-reserve v (q + x^2)) from rfl]
    rw [norm_mul, phase, norm_exp_ofReal_mul_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.mpr (by linarith)
  have h0 : damped v s q = c * Real.exp (-d) := by
    change phase s * _ = phase s * _ * _
    rw [mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add,
      show -reserve v (q + x^2) + -d = -reserve v q by unfold d; ring]
  have h1 : damped v (s + x) (q + x^2) = c * exp (x * I) := by
    dsimp [c, damped, phase]
    rw [Complex.ofReal_add, add_mul, Complex.exp_add]
    ring
  rw [h0, h1,
      show c * exp (x * I) - c * Real.exp (-d) - c * Real.exp (-d) * (x * I) =
        c * (exp (x * I) - (Real.exp (-d) : ℂ) * (1 + x * I)) by ring, norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) hc).trans
    (damped_phase (reserve_step v q x).1 (reserve_step v q x).2)

/-- Rows are exposed from high to low index. -/
def suffix (s : ℕ) (u : ℕ → ℝ) (k : ℕ) := ∑ j ∈ Finset.Ico k s, u j

def squares (s : ℕ) (u : ℕ → ℝ) (k : ℕ) := suffix s (fun i => (u i)^2) k

def weight (s : ℕ) (u : ℕ → ℝ) (v : ℝ) (k : ℕ) :=
  damped v (suffix s u k) (squares s u k)

theorem suffix_split {k s : ℕ} (hk : k < s) (u : ℕ → ℝ) :
    suffix s u k = suffix s u (k+1) + u k := by
  unfold suffix
  rw [Finset.sum_eq_sum_Ico_succ_bot hk, add_comm]

theorem weight_step {k s : ℕ} (hk : k < s) (u : ℕ → ℝ) (v : ℝ) :
    ‖weight s u v k - weight s u v (k+1) - weight s u v (k+1) * (u k * I)‖ ≤
      3 * |u k|^3 + ((u k)^2 / 2 - (reserve v (squares s u (k+1)) -
        reserve v (squares s u k))) := by
  unfold weight squares
  rw [suffix_split hk u, suffix_split hk (fun i => (u i)^2)]
  exact damped_step _ _ _ _

theorem phase_terminal (v s q : ℝ) :
    ‖phase s - damped v s q‖ ≤ reserve v q := by
  have hn : 0 ≤ reserve v q := by unfold reserve; positivity
  have h := damp_bounds hn
  rw [damped, ← mul_one (phase s), mul_assoc, one_mul, ← mul_sub,
      norm_mul, phase, norm_exp_ofReal_mul_I, one_mul, ← Complex.ofReal_one,
      ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h.1]
  exact h.2

theorem variance_charge {v : ℝ} (hv : 0 ≤ v) (q : ℝ) :
    reserve v q + (q/2 - (reserve v 0 - reserve v q)) = |q - v| / 2 := by
  simp only [reserve, sub_zero, max_eq_left hv, abs_eq_max_neg, max_def]
  split_ifs <;> linarith

theorem suffix_zero (s : ℕ) (u : ℕ → ℝ) :
    suffix s u 0 = ∑ k ∈ Finset.range s, u k := by
  rw [suffix, Finset.sum_Ico_eq_add_neg u (Nat.zero_le s)]
  simp

theorem initial_weight (s : ℕ) (u : ℕ → ℝ) {v : ℝ} (hv : 0 ≤ v) :
    weight s u v s = ↑(Real.exp (-(v/2))) := by
  simp [weight, damped, phase, squares, suffix, reserve, max_eq_left hv]

def innovation (s : ℕ) (u : ℕ → ℝ) (v : ℝ) (k : ℕ) :=
  weight s u v (k+1) * (u k * I)

/-- Deterministic inequality. In the intended application the innovations
integrate to zero. No independence assumption enters this bound. -/
theorem gaussian_deterministic (s : ℕ) (u : ℕ → ℝ) {v : ℝ} (hv : 0 ≤ v) :
    ‖phase (∑ k ∈ Finset.range s, u k) - (Real.exp (-(v/2)) : ℂ) -
        ∑ k ∈ Finset.range s, innovation s u v k‖ ≤
      3 * (∑ k ∈ Finset.range s, |u k|^3) +
        |(∑ k ∈ Finset.range s, (u k)^2) - v| / 2 := by
  let net := fun k => reserve v (squares s u k)
  have hs := (norm_sum_le (Finset.range s)
    (fun k => weight s u v k - weight s u v (k+1) - innovation s u v k)).trans
    (Finset.sum_le_sum (g := fun k => 3 * |u k|^3 + ((u k)^2 / 2 - (net (k+1) - net k)))
      (fun k hk => weight_step (Finset.mem_range.mp hk) u v))
  rw [Finset.sum_sub_distrib, Finset.sum_range_sub', Finset.sum_add_distrib,
    ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.sum_div, Finset.sum_range_sub,
    initial_weight s u hv] at hs
  have e : net s = reserve v 0 := by simp [net, squares, suffix]
  have q : (∑ k ∈ Finset.range s, (u k)^2) = squares s u 0 :=
    (suffix_zero s (fun j => (u j)^2)).symm
  rw [e, q] at hs
  rw [q, ← suffix_zero, ← variance_charge hv, ← sub_add_cancel (phase (suffix s u 0))
      (weight s u v 0)]
  rw [add_sub_assoc, add_sub_assoc]
  apply (norm_add_le _ _).trans
  apply (add_le_add (phase_terminal v _ _) hs).trans
  dsimp [net]
  linarith

end
end PositiveForms.Frequency
