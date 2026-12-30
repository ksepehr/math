import Spectral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# A real, normalized cosecant matrix

Research directed by Sepehr Karimi. Mathematical argument and Lean by OpenAI
Codex (GPT-6.3 Astra). Orthogonality follows directly from the cotangent
difference identity and a periodic sum. No exact cosecant-square sum is needed.
-/

set_option autoImplicit false

noncomputable section
namespace Opposed
open Finset Matrix Real

variable {n m : ℕ}

theorem periodic_sum (f : ℤ → ℝ) (h : ∀ k, f (k + m) = f k) (a : ℕ) :
    (∑ i : Fin m, f ((i.val : ℤ) - a)) = ∑ i : Fin m, f i.val := by
  cases m with
  | zero => simp
  | succ m =>
    induction a with
    | zero => simp
    | succ a ih =>
      refine Eq.trans ?_ ih
      rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc (fun i => f ((i.val : ℤ) - a))]
      have he (i : Fin m) : (i.succ.val : ℤ) - (↑(a + 1) : ℤ) = i.castSucc.val - a := by
        simp
      simp only [he, Fin.val_zero, Fin.val_last, Nat.cast_zero]
      rw [add_comm]
      congr 1
      rw [← h (0 - ((a+1 : ℕ) : ℤ))]
      congr 1
      omega

def step (n : ℕ) : ℝ := π / (2 * (n : ℝ))
def angle (n : ℕ) (k : ℤ) := step n * k

def kernel (n : ℕ) (k : ℤ) : ℝ :=
  if k % 2 = 0 then 0 else (sin (angle n k))⁻¹

def cotOdd (n : ℕ) (k : ℤ) : ℝ :=
  if k % 2 = 0 then 0 else cos (angle n k) / sin (angle n k)

def rowMass (n : ℕ) : ℝ := ∑ k : Core n, kernel n k.val ^ 2

def amplitude (n : ℕ) : ℝ := (√(rowMass n))⁻¹

/-- Orthogonal real kernel. The normalization is defined by one column. -/
def hilbert (n : ℕ) : Mat (Core n) :=
  Matrix.of fun i j => amplitude n * kernel n ((i.val : ℤ) - j.val)

theorem kernel_odd (n : ℕ) (k : ℤ) : kernel n (-k) = -kernel n k := by
  by_cases hk : k % 2 = 0
  · simp [kernel, hk, show (-k) % 2 = 0 by omega]
  · simp [kernel, hk, angle, sin_neg]

theorem hilbert_skew (n : ℕ) : (hilbert n)ᵀ = -hilbert n := by
  ext i j
  simp only [transpose_apply, hilbert, Matrix.of_apply]
  rw [← neg_sub ((i.val : ℤ)) j.val, kernel_odd, mul_neg]
  rfl

section Positive

variable [NeZero n]

theorem step_pos (n : ℕ) [NeZero n] : 0 < step n := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  exact div_pos pi_pos (by positivity)

theorem step_full (n : ℕ) [NeZero n] : step n * ((2 * n : ℕ) : ℝ) = π := by
  have hn : (n : ℝ) ≠ 0 := NeZero.ne _
  unfold step
  push_cast
  field_simp

theorem step_half (n : ℕ) [NeZero n] : step n * n = π / 2 := by
  have hn : (n : ℝ) ≠ 0 := NeZero.ne _
  unfold step
  field_simp

theorem angle_full (k : ℤ) : angle n (k + (↑(2 * n) : ℤ)) = angle n k + π := by
  rw [angle, angle, Int.cast_add, Int.cast_natCast, mul_add, step_full]

theorem kernel_anti (k : ℤ) : kernel n (k + (↑(2 * n) : ℤ)) = -kernel n k := by
  have hh : (k + (↑(2 * n) : ℤ)) % 2 = k % 2 := by omega
  simp only [kernel, hh, angle_full, sin_add_pi]
  split_ifs <;> simp

theorem cot_periodic (k : ℤ) : cotOdd n (k + (↑(2 * n) : ℤ)) = cotOdd n k := by
  have hh : (k + (↑(2 * n) : ℤ)) % 2 = k % 2 := by omega
  simp only [cotOdd, hh, angle_full, sin_add_pi, cos_add_pi, neg_div_neg_eq]

theorem sin_pos_small {k : ℤ} (hk : 0 < k) (hk' : k < (↑(2*n) : ℤ)) :
    0 < sin (angle n k) := by
  apply sin_pos_of_pos_of_lt_pi
  · exact mul_pos (step_pos n) (by exact_mod_cast hk)
  unfold angle
  rw [← step_full n]
  exact mul_lt_mul_of_pos_left (by exact_mod_cast hk') (step_pos n)

theorem sin_ne_small {k : ℤ} (hlo : -(↑(2*n) : ℤ) < k)
    (hhi : k < (↑(2*n) : ℤ)) (h : k ≠ 0) : sin (angle n k) ≠ 0 := by
  rcases lt_or_gt_of_ne h with h | h
  · have hh := sin_pos_small (n := n) (k := -k) (by omega) (by omega)
    rw [angle, Int.cast_neg, mul_neg, sin_neg, neg_pos] at hh
    exact hh.ne
  · exact (sin_pos_small h hhi).ne'

theorem kernel_first (n : ℕ) : kernel n 1 = (sin (step n))⁻¹ := by
  simp [kernel, angle]

theorem kernel_first_pos (n : ℕ) [NeZero n] : 0 < kernel n 1 := by
  have h := sin_pos_small (n := n) (k := 1) (by decide) (by have := NeZero.pos n; omega)
  simp [angle] at h
  rw [kernel_first]
  exact inv_pos.mpr h

theorem first_sq_le (n : ℕ) [NeZero n] : kernel n 1 ^ 2 ≤ rowMass n := by
  let i : Core n := ⟨1, by have := NeZero.pos n; omega⟩
  have h := single_le_sum (f := fun j : Core n => kernel n j.val ^ 2)
    (fun _ _ => sq_nonneg _) (mem_univ i)
  simpa [rowMass, i] using h

theorem rowMass_pos (n : ℕ) [NeZero n] : 0 < rowMass n :=
  lt_of_lt_of_le (pow_pos (kernel_first_pos n) _) (first_sq_le n)

theorem amplitude_pos (n : ℕ) [NeZero n] : 0 < amplitude n :=
  inv_pos.mpr (Real.sqrt_pos.mpr (rowMass_pos n))

theorem amplitude_le (n : ℕ) [NeZero n] : amplitude n ≤ step n := by
  have h := inv_anti₀ (kernel_first_pos n) (Real.le_sqrt_of_sq_le (first_sq_le n))
  rw [kernel_first, inv_inv] at h
  exact h.trans (sin_le (step_pos n).le)

theorem columnMass (a : Core n) :
    ∑ i : Core n, kernel n ((i.val : ℤ) - a.val) ^ 2 = rowMass n := by
  exact periodic_sum (m := 2*n) (fun d => kernel n d ^ 2)
    (fun d => by rw [kernel_anti, neg_sq]) a.val

theorem kernel_product (a b i : Core n) (hab : a.val % 2 = b.val % 2) :
    kernel n ((i.val : ℤ) - a.val) * kernel n ((i.val : ℤ) - b.val) *
      sin (angle n ((a.val : ℤ) - b.val)) =
      cotOdd n ((i.val : ℤ) - a.val) - cotOdd n ((i.val : ℤ) - b.val) := by
  by_cases hi : ((i.val : ℤ) - a.val) % 2 = 0
  · simp [kernel, cotOdd, hi, show ((i.val : ℤ) - b.val) % 2 = 0 by omega]
  have hi' : ((i.val : ℤ) - b.val) % 2 ≠ 0 := by omega
  have ha := sin_ne_small (n := n) (k := ((i.val : ℤ) - a.val)) (by omega) (by omega) (by omega)
  have hb := sin_ne_small (n := n) (k := ((i.val : ℤ) - b.val)) (by omega) (by omega) (by omega)
  have he : angle n ((a.val : ℤ) - b.val) =
      angle n ((i.val : ℤ) - b.val) - angle n ((i.val : ℤ) - a.val) := by
    simp only [angle, Int.cast_sub]
    ring
  simp only [kernel, cotOdd, hi, hi', if_false, he, sin_sub]
  field_simp

theorem column_orthogonal (a b : Core n) (hab : a ≠ b) :
    ∑ i : Core n, kernel n ((i.val : ℤ) - a.val) * kernel n ((i.val : ℤ) - b.val) = 0 := by
  have hab' : a.val ≠ b.val := fun h => hab (Fin.ext h)
  by_cases hp : a.val % 2 = b.val % 2
  · have hz := sin_ne_small (n := n) (k := ((a.val : ℤ) - b.val)) (by omega) (by omega) (by omega)
    apply mul_right_cancel₀ hz
    rw [zero_mul, Finset.sum_mul]
    simp only [kernel_product a b _ hp, sum_sub_distrib,
      periodic_sum (m := 2*n) (cotOdd n) cot_periodic, sub_self]
  · refine sum_eq_zero fun i _ => ?_
    by_cases h : ((i.val : ℤ) - a.val) % 2 = 0
    · simp [kernel, h]
    · simp [kernel, show ((i.val : ℤ) - b.val) % 2 = 0 by omega]

theorem hilbert_orthogonal (n : ℕ) [NeZero n] : (hilbert n)ᵀ * hilbert n = 1 := by
  ext a b
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [transpose_apply, hilbert, Matrix.of_apply]
  simp_rw [show ∀ x y : ℝ, amplitude n * x * (amplitude n * y) =
    amplitude n ^ 2 * (x*y) by intros; ring, ← Finset.mul_sum]
  by_cases h : a = b
  · subst b
    simp only [if_true, ← sq, columnMass]
    rw [amplitude, inv_pow, Real.sq_sqrt (rowMass_pos n).le, inv_mul_cancel₀ (rowMass_pos n).ne']
  · rw [if_neg h, column_orthogonal a b h, mul_zero]

end Positive
end Opposed
