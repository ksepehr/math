import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.SmoothNumbers
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Möbius inversion for the logarithmic coefficients

This file establishes the finite coefficient estimate in Section 5 of
*Eventually constant representation counts for positive linear forms*.
Only the support restriction on the prime factors of positive indices is used.

Research directed by Sepehr Karimi. Mathematical development, Lean formalization
and drafting by OpenAI Codex (GPT-6.3 Astra).
-/

namespace PositiveForms.Frequency.Lower
open ArithmeticFunction
noncomputable section

/-- The coefficient of degree j, with the minus sign from log(1-z). -/
def logCoeff (f : ℕ → ℝ) (j : ℕ) : ℝ :=
  (∑ n ∈ j.divisors, (n : ℝ) * (-f n)) / j

/-- All possible products of distinct allowed primes. No primality condition
is needed on extra members of S. -/
def products (S : Finset ℕ) : Finset ℕ :=
  S.powerset.image fun s => ∏ p ∈ s, p

variable {S : Finset ℕ} {n d : ℕ} {f : ℕ → ℝ}

theorem in_products (hs : n ∈ Nat.factoredNumbers S) (hd : d ∣ n)
    (hm : moebius d ≠ 0) : d ∈ products S := by
  have h := Nat.primeFactors_subset_of_mem_factoredNumbers
    (Nat.mem_factoredNumbers_of_dvd hs hd)
  exact Finset.mem_image.mpr ⟨d.primeFactors, Finset.mem_powerset.mpr h,
    Nat.prod_primeFactors_of_squarefree (moebius_ne_zero_iff_squarefree.mp hm)⟩

theorem inversion (f : ℕ → ℝ) (hn : 0 < n) :
    ∑ d ∈ n.divisors, ((moebius d : ℝ) / d) * logCoeff f (n / d) = -f n := by
  have h := (sum_eq_iff_sum_mul_moebius_eq
    (f := fun i => (i : ℝ) * (-f i))
    (g := fun j => (j : ℝ) * logCoeff f j)).mp (by
      intro j hj
      rw [logCoeff, mul_div_cancel₀ _ (by positivity : (j : ℝ) ≠ 0)]) n hn
  rw [Nat.sum_divisorsAntidiagonal
    (fun i j => (moebius i : ℝ) * ((j : ℝ) * logCoeff f j))] at h
  apply mul_left_cancel₀ (by positivity : (n : ℝ) ≠ 0)
  rw [← h, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : (i : ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_of_mem_divisors hi).ne'
  rw [Nat.cast_div (Nat.mem_divisors.mp hi).1 hi']
  ring

theorem inversion_finite (f : ℕ → ℝ) (hs : n ∈ Nat.factoredNumbers S) :
    ∑ d ∈ products S, (if d ∣ n then ((moebius d : ℝ) / d) * logCoeff f (n/d)
      else 0) = -f n := by
  have hn := Nat.ne_zero_of_mem_factoredNumbers hs
  rw [← inversion f (Nat.pos_of_ne_zero hn), ← Finset.sum_filter]
  refine Finset.sum_subset (fun d hd =>
    Nat.mem_divisors.mpr ⟨(Finset.mem_filter.mp hd).2, hn⟩) ?_
  intro d hd hmissing
  have hdiv := (Nat.mem_divisors.mp hd).1
  have hzero : moebius d = 0 := by
    by_contra hne
    exact hmissing (Finset.mem_filter.mpr ⟨in_products hs hdiv hne, hdiv⟩)
  simp [hzero]

theorem inv_weight_sq (hd : 0 < d) : ((moebius d : ℝ) / d) ^ 2 ≤ 1 := by
  have hm : |(moebius d : ℝ)| ≤ 1 := by exact_mod_cast (abs_moebius_le_one (n := d))
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have h : |(moebius d : ℝ) / d| ≤ 1 := by
    rw [abs_div, Nat.abs_cast, div_le_iff₀ (by positivity : (0 : ℝ) < d), one_mul]
    exact hm.trans hd'
  simpa only [sq_abs, one_pow] using pow_le_pow_left₀ (abs_nonneg _) h 2

theorem pointwise_bound (hs : ∀ n, f n ≠ 0 → n ∈ Nat.factoredNumbers S) (hn : 0 < n) :
    f n ^ 2 ≤ ((products S).card : ℝ) *
      ∑ d ∈ products S, if d ∣ n then logCoeff f (n/d) ^ 2 else 0 := by
  by_cases hf : f n = 0
  · rw [hf, zero_pow (by decide : 2 ≠ 0)]
    exact mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun d _ => by
      split <;> first | exact sq_nonneg _ | exact le_rfl)
  have h := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul (products S)
    (r := fun d => if d ∣ n then ((moebius d : ℝ) / d) * logCoeff f (n/d) else 0)
    (f := fun _ => (1 : ℝ))
    (g := fun d => if d ∣ n then logCoeff f (n/d) ^ 2 else 0)
    (fun _ _ => zero_le_one)
    (fun _ _ => by split <;> first | exact sq_nonneg _ | exact le_rfl)
    (by
      intro d _
      by_cases hd : d ∣ n
      · rw [if_pos hd, if_pos hd, mul_pow]
        exact mul_le_mul_of_nonneg_right
          (inv_weight_sq (Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero hn.ne' hd))) (sq_nonneg _)
      · simp [hd])
  rw [inversion_finite f (hs n hf), neg_sq, Finset.sum_const, nsmul_eq_mul, mul_one] at h
  exact h

/-- Each fixed divisor maps its multiples injectively into the original interval. -/
theorem divisor_bound (a : ℕ → ℝ) (N d : ℕ) :
    (∑ n ∈ Finset.Ioc 0 N, if d ∣ n then a (n/d)^2 else 0) ≤
      ∑ j ∈ Finset.Ioc 0 N, a j ^ 2 := by
  let s := (Finset.Ioc 0 N).filter fun n => d ∣ n
  have inj : Set.InjOn (fun n => n/d) ↑s := by
    intro i hi j hj he
    have hi' := (Finset.mem_filter.mp hi).2
    have hj' := (Finset.mem_filter.mp hj).2
    exact (Nat.div_mul_cancel hi').symm.trans
      ((congrArg (fun k => k*d) he).trans (Nat.div_mul_cancel hj'))
  have sub : s.image (fun n => n/d) ⊆ Finset.Ioc 0 N := by
    intro k hk
    obtain ⟨n,hn,rfl⟩ := Finset.mem_image.mp hk
    obtain ⟨hn,hdiv⟩ := Finset.mem_filter.mp hn
    obtain ⟨hn,hN⟩ := Finset.mem_Ioc.mp hn
    exact Finset.mem_Ioc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hn hdiv)
      (Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero hn.ne' hdiv)), (Nat.div_le_self n d).trans hN⟩
  rw [← Finset.sum_filter, ← Finset.sum_image (f := fun j => a j ^ 2) inj]
  exact Finset.sum_le_sum_of_subset_of_nonneg sub fun _ _ _ => sq_nonneg _

/-- The constant is independent of N and the coefficient sizes. -/
theorem moebius_bound (hs : ∀ n, f n ≠ 0 → n ∈ Nat.factoredNumbers S) (N : ℕ) :
    (∑ n ∈ Finset.Ioc 0 N, f n ^ 2) ≤ ((products S).card : ℝ) ^ 2 *
      ∑ j ∈ Finset.Ioc 0 N, logCoeff f j ^ 2 := by
  calc
    _ ≤ ∑ n ∈ Finset.Ioc 0 N, ((products S).card : ℝ) *
        ∑ d ∈ products S, if d ∣ n then logCoeff f (n/d) ^ 2 else 0 :=
      Finset.sum_le_sum fun _ hn => pointwise_bound hs (Finset.mem_Ioc.mp hn).1
    _ ≤ ((products S).card : ℝ) *
        ∑ _d ∈ products S, ∑ j ∈ Finset.Ioc 0 N, logCoeff f j ^ 2 := by
      rw [← Finset.mul_sum, Finset.sum_comm]
      exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun d _ =>
        divisor_bound (logCoeff f) N d) (Nat.cast_nonneg _)
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, sq, mul_assoc]

end
end PositiveForms.Frequency.Lower
