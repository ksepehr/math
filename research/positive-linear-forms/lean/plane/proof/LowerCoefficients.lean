import LowerInversion
import LowerParseval
import TruncationSeries

/-!
# Fourier coefficients of the logarithmic profile

The series in TruncationSeries converge uniformly at each fixed parameter.
Extracting a coefficient first in the outer sum and then in each column
leaves only divisors of that frequency. No tail or boundary limit is used.

Research directed by Sepehr Karimi. Mathematical development, Lean formalization
and drafting by OpenAI Codex (GPT-6.3 Astra).
-/

namespace PositiveForms.Frequency.Lower
open AddCircle Truncation
noncomputable section

variable {f : ℕ → ℝ} {T A : ℝ} {n j : ℕ}

theorem extract_atom (k : ℤ) (f : ℕ → ℝ) (T : ℝ) (n m : ℕ) :
    extract k (atom f T n m) =
      if k = ↑(m*n : ℕ) then (coef f T n m : ℂ) else 0 := by
  rw [atom, map_smul, extract_mode, smul_eq_mul]
  split <;> simp

theorem zero_series {g : ℕ → ℂ} (h : ∀ n, g n = 0) : ∑' n, g n = 0 := by
  simp only [h, tsum_zero]

theorem no_nonpositive (hb : ∀ n, |f n| ≤ A) (hT : 0 < T)
    (k : ℤ) (hk : k ≤ 0) : extract k (complexProfile f T) = 0 := by
  rw [complexProfile, (extract k).map_tsum (summable_column hb hT)]
  refine zero_series fun n => ?_
  rw [column, (extract k).map_tsum (summable_atom hb hT (Nat.succ_pos n))]
  refine zero_series fun m => ?_
  have hpos : (0 : ℤ) < ↑((m+1)*(n+1) : ℕ) := by positivity
  rw [extract_atom, if_neg (hk.trans_lt hpos).ne]

theorem extract_column (hb : ∀ n, |f n| ≤ A) (hT : 0 < T)
    (hn : 0 < n) (hj : 0 < j) :
    extract (j : ℤ) (column f T n) =
      if n ∣ j then (coef f T n (j/n) : ℂ) else 0 := by
  rw [column, (extract _).map_tsum (summable_atom hb hT hn)]
  split_ifs with h
  · have hp := Nat.div_pos (Nat.le_of_dvd hj h) hn
    rw [tsum_eq_single (j/n-1)]
    · rw [show j/n-1+1 = j/n by omega, extract_atom, if_pos (by rw [Nat.div_mul_cancel h])]
    · intro m hm
      rw [extract_atom, if_neg]
      intro he
      have he' : j = (m+1)*n := by exact_mod_cast he
      have hq := Nat.div_eq_of_eq_mul_left hn he'
      omega
  · refine zero_series fun m => ?_
    rw [extract_atom, if_neg]
    intro he
    have he' : j = (m+1)*n := by exact_mod_cast he
    exact h (he'.symm ▸ dvd_mul_left n (m+1))

theorem sum_over_divisors (g : ℕ → ℂ) (hj : 0 < j)
    (hg : ∀ n > 0, ¬n ∣ j → g n = 0) :
    (∑' n : ℕ, g (n+1)) = ∑ n ∈ j.divisors, g n := by
  have hi : Set.InjOn (fun n => n-1) ↑j.divisors := by
    intro a ha b hb he
    have := Nat.pos_of_mem_divisors ha
    have := Nat.pos_of_mem_divisors hb
    change a - 1 = b - 1 at he
    omega
  rw [tsum_eq_sum (s := j.divisors.image (fun n => n-1)), Finset.sum_image hi]
  · refine Finset.sum_congr rfl fun n hn => ?_
    have := Nat.pos_of_mem_divisors hn
    rw [show n-1+1 = n by omega]
  · intro n hn
    exact hg (n+1) (Nat.succ_pos _) fun h => hn
      (Finset.mem_image.mpr ⟨n+1, Nat.mem_divisors.mpr ⟨h, hj.ne'⟩, rfl⟩)

theorem coef_divisor (f : ℕ → ℝ) (T : ℝ) (hn : n ∈ j.divisors) :
    coef f T n (j/n) = ((n:ℝ) * (-f n)) / j * radius T ^ j / T := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_of_mem_divisors hn).ne'
  have hd := (Nat.mem_divisors.mp hn).1
  rw [coef, Nat.div_mul_cancel hd, Nat.cast_div hd hn']
  rw [div_div_eq_mul_div]
  ring

/-- In the complex series, frequency j has exactly the logarithmic coefficient
times the radial and normalization factors. -/
theorem extract_complexProfile (hb : ∀ n, |f n| ≤ A) (hT : 0 < T) (j : ℕ) :
    extract (j : ℤ) (complexProfile f T) = (↑(logCoeff f j * radius T ^ j / T) : ℂ) := by
  rcases Nat.eq_zero_or_pos j with hj | hj
  · subst j
    rw [no_nonpositive hb hT _ (by simp)]
    simp [logCoeff]
  rw [complexProfile, (extract _).map_tsum (summable_column hb hT),
    sum_over_divisors (fun n => extract (j : ℤ) (column f T n)) hj]
  · rw [logCoeff, Finset.sum_div, Finset.sum_mul, Finset.sum_div, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [extract_column hb hT (Nat.pos_of_mem_divisors hn) hj,
      if_pos (Nat.mem_divisors.mp hn).1, coef_divisor f T hn]
  · intro n hn hd
    rw [extract_column hb hT hn hj, if_neg hd]

/-- Parseval with the original real logarithmic profile. -/
theorem profile_parseval (hb : ∀ n, |f n| ≤ A) (hT : 0 < T) :
    HasSum (fun j : ℕ => (logCoeff f j * radius T ^ j / T) ^ 2)
      (2 * energy2 (profile f T)) := by
  have he := positive_parseval (complexProfile f T) (no_nonpositive hb hT)
  rw [show profile f T = fun z => (complexProfile f T z).re from funext (profile_eq hb hT)]
  refine he.congr_fun fun j => ?_
  rw [extract_complexProfile hb hT, Complex.norm_real, Real.norm_eq_abs, sq_abs]

end
end PositiveForms.Frequency.Lower
