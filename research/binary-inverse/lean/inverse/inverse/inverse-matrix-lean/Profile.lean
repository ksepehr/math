import Cosecant
import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# Splitting the kernel into two convex corner profiles

Research directed by Sepehr Karimi. Mathematical argument and Lean by OpenAI
Codex (GPT-6.3 Astra). Clipping the sine at its midpoint leaves a decreasing,
convex reciprocal. Subtracting half the constant term from both ends gives
an exact decomposition with nonnegative coefficients.
-/

set_option autoImplicit false

noncomputable section
namespace Opposed
open Finset Real

variable {n : ℕ}

/-- Discrete decreasing convexity, in the form needed at a rectangular edge. -/
structure Corner (f : ℕ → ℝ) : Prop where
  nonneg : ∀ t, 0 ≤ f t
  decreasing : ∀ t, f (t+1) ≤ f t
  convex : ∀ t, 2 * f (t+1) ≤ f t + f (t+2)

def clippedSin (n t : ℕ) : ℝ := sin (step n * (min (t+1) n : ℕ))
def profile (n t : ℕ) : ℝ := amplitude n * ((clippedSin n t)⁻¹ - 1/2)

theorem inv_midpoint {x y z : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (h : x + z ≤ 2*y) : 2 * y⁻¹ ≤ x⁻¹ + z⁻¹ := by
  field_simp
  nlinarith [sq_nonneg (x-z), mul_le_mul_of_nonneg_left h (show 0 ≤ x+z by positivity)]

section Clipped

variable [NeZero n]

theorem clipped_angle_pos (t : ℕ) : 0 < step n * (min (t+1) n : ℕ) :=
  mul_pos (step_pos _) (Nat.cast_pos.mpr (lt_min (Nat.succ_pos _) (NeZero.pos _)))

theorem clipped_angle_le (t : ℕ) : step n * (min (t+1) n : ℕ) ≤ π/2 := by
  rw [← step_half n]
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (min_le_right _ _)) (step_pos n).le

theorem clipped_pos (t : ℕ) : 0 < clippedSin n t :=
  sin_pos_of_pos_of_lt_pi (clipped_angle_pos _)
    (lt_of_le_of_lt (clipped_angle_le _) (by linarith [pi_pos]))

theorem clipped_one {t : ℕ} (ht : n ≤ t+1) : clippedSin n t = 1 := by
  rw [clippedSin, min_eq_right ht, step_half, sin_pi_div_two]

theorem clipped_increasing (t : ℕ) : clippedSin n t ≤ clippedSin n (t+1) := by
  refine sin_le_sin_of_le_of_le_pi_div_two ?_ (clipped_angle_le _) ?_
  · linarith [clipped_angle_pos (n := n) t, pi_pos]
  · exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (by omega)) (step_pos n).le

theorem clipped_concave (t : ℕ) :
    clippedSin n t + clippedSin n (t+2) ≤ 2 * clippedSin n (t+1) := by
  by_cases h : n ≤ t+2
  · have hh := clipped_increasing (n := n) t
    rw [clipped_one (n := n) (t := t+1) (by omega),
      clipped_one (n := n) (t := t+2) (by omega)]
    exact (by rw [clipped_one (n := n) (t := t+1) (by omega)] at hh; linarith)
  have he : clippedSin n t + clippedSin n (t+2) =
      2 * clippedSin n (t+1) * cos (step n) := by
    have ha : step n * ((min (t+1) n : ℕ) : ℝ) =
        step n * ((min (t+1+1) n : ℕ) : ℝ) - step n := by
      rw [min_eq_left (by omega : t+1 ≤ n), min_eq_left (by omega : t+1+1 ≤ n)]
      push_cast
      ring
    have hb : step n * ((min (t+2+1) n : ℕ) : ℝ) =
        step n * ((min (t+1+1) n : ℕ) : ℝ) + step n := by
      rw [min_eq_left (by omega : t+2+1 ≤ n), min_eq_left (by omega : t+1+1 ≤ n)]
      push_cast
      ring
    unfold clippedSin
    rw [ha, hb, sin_sub, sin_add]
    ring
  rw [he]
  exact mul_le_of_le_one_right (by have := clipped_pos (n := n) (t+1); positivity) (cos_le_one _)

theorem profile_corner (n : ℕ) [NeZero n] : Corner (profile n) := by
  constructor
  · intro t
    have h := inv_anti₀ (clipped_pos (n := n) t) (show clippedSin n t ≤ 1 from sin_le_one _)
    rw [inv_one] at h
    exact mul_nonneg (amplitude_pos n).le (by linarith)
  · intro t
    exact mul_le_mul_of_nonneg_left
      (sub_le_sub (inv_anti₀ (clipped_pos _) (clipped_increasing _)) le_rfl) (amplitude_pos n).le
  · intro t
    have h := inv_midpoint (clipped_pos (n := n) t) (clipped_pos (t+1))
      (clipped_pos (t+2)) (clipped_concave t)
    unfold profile
    linarith [mul_le_mul_of_nonneg_left h (amplitude_pos n).le]

/-- The two distances are one less than d and N-d. -/
theorem profile_split {u v : ℕ} (h : u + v + 2 = 2 * n) :
    amplitude n * kernel n ((u : ℤ) + 1) =
      if u % 2 = 0 then profile n u + profile n v else 0 := by
  by_cases hp : u % 2 = 0
  · rw [if_pos hp, kernel, if_neg (show ((u : ℤ)+1) % 2 ≠ 0 by omega)]
    have hu : angle n ((u : ℤ) + 1) = step n * ((u+1 : ℕ) : ℝ) := by
      simp [angle]
    unfold profile
    rw [hu]
    by_cases h' : u+1 ≤ n
    · rw [clipped_one (n := n) (t := v) (by omega), clippedSin, min_eq_left h']
      ring
    · have ha : step n * ((u+1 : ℕ) : ℝ) = π - step n * ((v+1 : ℕ) : ℝ) := by
        rw [eq_sub_iff_add_eq, ← mul_add, ← Nat.cast_add,
          show u+1+(v+1) = 2*n by omega, step_full]
      rw [clipped_one (n := n) (t := u) (by omega), clippedSin,
        min_eq_left (by omega : v+1 ≤ n), ha, sin_pi_sub]
      ring
  · rw [if_neg hp, kernel, if_pos (show ((u : ℤ)+1) % 2 = 0 by omega), mul_zero]

theorem profile_le {t : ℕ} (ht : t < 2*n) :
    profile n t ≤ π * (((t+1 : ℕ) : ℝ))⁻¹ := by
  have h0 := clipped_angle_pos (n := n) t
  have hs : 2 / π * (step n * (min (t+1) n : ℕ)) ≤ clippedSin n t :=
    mul_le_sin h0.le (clipped_angle_le t)
  have hm : 0 < ((min (t+1) n : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (lt_min (Nat.succ_pos _) (NeZero.pos _))
  have ht' : (0 : ℝ) < ((t+1 : ℕ) : ℝ) := by positivity
  have hstep := step_pos n
  have hpi := pi_pos
  calc
    _ ≤ amplitude n * (clippedSin n t)⁻¹ :=
      mul_le_mul_of_nonneg_left (by linarith) (amplitude_pos n).le
    _ ≤ step n * (2 / π * (step n * (min (t+1) n : ℕ)))⁻¹ :=
      mul_le_mul (amplitude_le n) (inv_anti₀ (by positivity) hs) (inv_nonneg.mpr (clipped_pos _).le)
        hstep.le
    _ ≤ _ := by
      have ht'' : ((t+1 : ℕ) : ℝ) ≤ 2 * ((min (t+1) n : ℕ) : ℝ) := by
        exact_mod_cast (by omega : t+1 ≤ 2 * min (t+1) n)
      field_simp
      linarith

theorem profile_sum (n : ℕ) [NeZero n] :
    (∑ t ∈ range (2*n), profile n t) ≤ π * (1 + log ((2*n : ℕ) : ℝ)) := by
  refine le_trans (sum_le_sum (fun t ht => profile_le (mem_range.mp ht))) ?_
  rw [← Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ pi_pos.le
  simpa only [harmonic, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] using harmonic_le_one_add_log (2*n)

end Clipped
end Opposed
