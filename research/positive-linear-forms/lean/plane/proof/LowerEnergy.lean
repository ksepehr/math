import LowerCoefficients

/-!
# From vanishing logarithmic energy to subquadratic coefficient growth

This is the lower implication of the plane proposition in Section 5.
The plane geometry and disk growth hypothesis are needed only to establish
vanishing energy, which enters as an explicit premise of the limit theorems.

Research directed by Sepehr Karimi. Mathematical development, Lean formalization
and drafting by OpenAI Codex (GPT-6.3 Astra).
-/

namespace PositiveForms.Frequency.Lower
open Filter Topology Asymptotics Truncation
noncomputable section

variable {S : Finset ℕ} {f : ℕ → ℝ} {A T : ℝ} {j : ℕ}

theorem radius_lower (hj : j ≤ ⌊Real.exp T⌋₊) :
    1 ≤ Real.exp 1 * radius T ^ j := by
  have hj' := (Nat.le_floor_iff (Real.exp_pos T).le).mp hj
  have he : (j : ℝ) * Real.exp (-T) ≤ 1 := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos T), one_mul]
    exact hj'
  rw [radius, ← Real.exp_nat_mul, ← Real.exp_add, Real.one_le_exp_iff, mul_neg]
  linarith

theorem remove_radius (a : ℝ) (hj : j ≤ ⌊Real.exp T⌋₊) :
    a ^ 2 / T ^ 2 ≤ Real.exp 1 ^ 2 * (a * radius T ^ j / T) ^ 2 := by
  calc
    _ ≤ a ^ 2 / T ^ 2 * (Real.exp 1 * radius T ^ j) ^ 2 :=
      le_mul_of_one_le_right (by positivity) (one_le_pow₀ (radius_lower hj))
    _ = _ := by ring

/-- The entire low-frequency block is controlled by the energy, for each T. -/
theorem coefficients_bound (hb : ∀ n, |f n| ≤ A) (hT : 0 < T) :
    (∑ j ∈ Finset.Ioc 0 ⌊Real.exp T⌋₊, logCoeff f j ^ 2) / T ^ 2 ≤
      Real.exp 1 ^ 2 * (2 * energy2 (profile f T)) := by
  have h := profile_parseval hb hT
  rw [Finset.sum_div]
  calc
    _ ≤ ∑ j ∈ Finset.Ioc 0 ⌊Real.exp T⌋₊, Real.exp 1 ^ 2 *
        (logCoeff f j * radius T ^ j / T) ^ 2 :=
      Finset.sum_le_sum fun j hj => remove_radius (logCoeff f j) (Finset.mem_Ioc.mp hj).2
    _ ≤ _ := by
      rw [← Finset.mul_sum, ← h.tsum_eq]
      exact mul_le_mul_of_nonneg_left
        (h.summable.sum_le_tsum _ fun _ _ => sq_nonneg _) (sq_nonneg _)

/-- A uniform lower estimate. The constant depends on S alone. -/
theorem energy_bound (hs : ∀ n, f n ≠ 0 → n ∈ Nat.factoredNumbers S)
    (hb : ∀ n, |f n| ≤ A) (hT : 0 < T) :
    (∑ n ∈ Finset.Ioc 0 ⌊Real.exp T⌋₊, f n ^ 2) / T ^ 2 ≤
      (((products S).card : ℝ)^2 * Real.exp 1 ^ 2 * 2) * energy2 (profile f T) := by
  refine (div_le_div_of_nonneg_right (moebius_bound hs _) (sq_nonneg T)).trans ?_
  rw [mul_div_assoc, mul_assoc, mul_assoc]
  exact mul_le_mul_of_nonneg_left (coefficients_bound hb hT) (sq_nonneg _)

/-- Vanishing energy along any sequence, or more generally any filter,
forces the normalized sum of squared exponents to vanish along it. -/
theorem vanishing {ι : Type*} {l : Filter ι} {T : ι → ℝ}
    (hs : ∀ n, f n ≠ 0 → n ∈ Nat.factoredNumbers S)
    (hb : ∀ n, |f n| ≤ A) (hT : Tendsto T l atTop)
    (he : Tendsto (fun i => energy2 (profile f (T i))) l (𝓝 0)) :
    Tendsto (fun i => (∑ n ∈ Finset.Ioc 0 ⌊Real.exp (T i)⌋₊, f n ^ 2) / (T i)^2)
      l (𝓝 0) := by
  have h := he.const_mul (((products S).card : ℝ)^2 * Real.exp 1 ^ 2 * 2)
  rw [mul_zero] at h
  refine squeeze_zero' (Eventually.of_forall fun i => ?_) ?_ h
  · exact div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _)
  · filter_upwards [hT.eventually (eventually_gt_atTop 0)] with i hi
    exact energy_bound hs hb hi

/-- Little-o statement for the full real parameter. No subsequence is fixed. -/
theorem little_o (hs : ∀ n, f n ≠ 0 → n ∈ Nat.factoredNumbers S)
    (hb : ∀ n, |f n| ≤ A)
    (he : Tendsto (fun t : ℝ => energy2 (profile f t)) atTop (𝓝 0)) :
    (fun t : ℝ => ∑ n ∈ Finset.Ioc 0 ⌊Real.exp t⌋₊, f n ^ 2) =o[atTop]
      (fun t => t ^ 2) := by
  refine isLittleO_of_tendsto' ?_ (vanishing (T := id) hs hb tendsto_id he)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  exact fun h => (pow_ne_zero 2 ht.ne' h).elim

/-- It suffices to establish vanishing energy on all sequences tending to infinity. -/
theorem little_o_of_sequences (hs : ∀ n, f n ≠ 0 → n ∈ Nat.factoredNumbers S)
    (hb : ∀ n, |f n| ≤ A)
    (he : ∀ T : ℕ → ℝ, Tendsto T atTop atTop →
      Tendsto (fun i => energy2 (profile f (T i))) atTop (𝓝 0)) :
    (fun t : ℝ => ∑ n ∈ Finset.Ioc 0 ⌊Real.exp t⌋₊, f n ^ 2) =o[atTop]
      (fun t => t ^ 2) := by
  exact little_o hs hb (tendsto_iff_seq_tendsto.mpr he)

end
end PositiveForms.Frequency.Lower
