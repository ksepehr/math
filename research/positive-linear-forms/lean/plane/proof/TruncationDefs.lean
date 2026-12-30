import Approximation
import Mathlib.NumberTheory.SmoothNumbers
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

/-!
# The logarithmic truncation on the circle

Definitions for the estimates in Section 5 of *Eventually constant representation
counts for positive linear forms*. The variable `z` belongs to the circle of period
one, so `fourier 1 z` is its unit complex phase. Haar measure is normalized.

Research directed by Sepehr Karimi. Mathematical development, formalization and
drafting by OpenAI Codex (GPT-6.3 Astra).
-/

namespace PositiveForms.Frequency.Truncation
open AddCircle Filter Topology
open scoped Classical
noncomputable section

def radius (T : ℝ) := Real.exp (-Real.exp (-T))

def window (f : ℕ → ℝ) (T : ℝ) :=
  (Finset.Ioc 0 ⌊Real.exp (2*T)⌋₊).filter fun n => f n ≠ 0

def coef (f : ℕ → ℝ) (T : ℝ) (n m : ℕ) : ℝ :=
  -f n * radius T ^ (m*n) / m / T

def truncated (f : ℕ → ℝ) (T : ℝ) (K : ℕ) (z : Torus) : ℝ :=
  ∑ n ∈ window f T, ∑ m ∈ Finset.Ioc 0 K,
    coef f T n m * (fourier (↑(m*n : ℕ)) z).re

/-- Original centered logarithmic observable at radius R, including every
positive index. Its convergence and continuity are proved separately. -/
def profile (f : ℕ → ℝ) (T : ℝ) (z : Torus) : ℝ :=
  (∑' n : ℕ, (f (n+1) : ℂ) * Complex.log
    (1 - ((radius T : ℂ) * fourier 1 z)^(n+1))).re / T

/-- Exact representation of the finite polynomial for every fixed cutoff.
There is no estimate involving `profile` in this hypothesis. -/
def FiniteRows (f : ℕ → ℝ) (T : ℕ → ℝ) : Prop :=
  ∀ K : ℕ, 1 ≤ K → ∃ (p x y d : ℕ) (C : ℝ),
    p.Prime ∧ 2*y < x ∧ 0 < y ∧ p.Coprime x ∧ p.Coprime y ∧ 0 ≤ C ∧
    ∀ M : ℕ, ∀ᶠ i in atTop, ∃ (n : ℕ) (_ : M ≤ n)
      (R : ℕ → Fin d → Family p x y (n^2-1) (C/(n:ℝ)^2)) (u : Torus → ℕ → ℝ),
      Represents R u ∧ arraySum u (n^2) = truncated f (T i) K

theorem radius_pos (T : ℝ) : 0 < radius T := Real.exp_pos _

theorem radius_lt_one (T : ℝ) : radius T < 1 :=
  Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (Real.exp_pos _))

theorem mem_window {f : ℕ → ℝ} {T : ℝ} {n : ℕ} :
    n ∈ window f T ↔ (0 < n ∧ n ≤ ⌊Real.exp (2*T)⌋₊) ∧ f n ≠ 0 := by
  simp only [window, Finset.mem_filter, Finset.mem_Ioc]

theorem coef_bound {f : ℕ → ℝ} {A T : ℝ} {n m : ℕ}
    (hb : ∀ n, |f n| ≤ A) (hT : 0 < T) :
    |coef f T n m| ≤ A / T / m := by
  have hr := radius_pos T
  rw [coef, abs_div, abs_div, abs_mul, abs_neg, abs_of_nonneg (pow_nonneg hr.le _),
    abs_of_nonneg (show (0:ℝ) ≤ m from Nat.cast_nonneg m), abs_of_pos hT, div_right_comm]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply div_le_div_of_nonneg_right _ hT.le
  exact (mul_le_of_le_one_right (abs_nonneg _)
    (pow_le_one₀ hr.le (radius_lt_one _).le)).trans (hb n)

theorem coef_le {f : ℕ → ℝ} {A T : ℝ} {n m : ℕ}
    (hb : ∀ n, |f n| ≤ A) (hT : 0 < T) (hm : 0 < m) :
    |coef f T n m| ≤ A / T := by
  refine (coef_bound hb hT).trans ?_
  have hA : 0 ≤ A := (abs_nonneg _).trans (hb n)
  exact div_le_self (by positivity) (by exact_mod_cast hm)

end
end PositiveForms.Frequency.Truncation
