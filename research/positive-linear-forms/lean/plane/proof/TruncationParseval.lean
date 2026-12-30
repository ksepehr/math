import TruncationSeries
import TruncationArithmetic

/-!
# Uniform L² estimate for the multiplier cutoff

Parseval applies within each smooth-part fibre. Across different fibres we use
only the triangle inequality. This avoids assuming distinctness of the entire
frequency set, which can fail.

Research directed by Sepehr Karimi. Mathematical development, formalization and
drafting by OpenAI Codex (GPT-6.3 Astra).
-/

namespace PositiveForms.Frequency.Truncation
open AddCircle MeasureTheory Filter Topology
noncomputable section

def lp2 : C(Torus, ℂ) →L[ℂ] H := ContinuousMap.toLp 2 μ ℂ

def polynomial (f : ℕ → ℝ) (T : ℝ) (N I : Finset ℕ) : C(Torus, ℂ) :=
  ∑ n ∈ N, ∑ m ∈ I, atom f T n m

variable {S N I : Finset ℕ} {f : ℕ → ℝ} {A D T : ℝ} {K b : ℕ}

theorem fibre_parseval (hn : ∀ n ∈ N, n ∈ Nat.factoredNumbers S)
    (hm : ∀ m ∈ I, 0 < m) (hf : ∀ m ∈ I, smoothPart S m = b) (f : ℕ → ℝ) (T : ℝ) :
    ‖lp2 (polynomial f T N I)‖^2 =
      ∑ n ∈ N, ∑ m ∈ I, |coef f T n m|^2 := by
  let c := fun u : ℕ × ℕ => (coef f T u.1 u.2 : ℂ)
  have h := parseval _ _ c (fibre_injective hn hm hf)
  rw [Finset.sum_product, Finset.sum_product] at h
  unfold polynomial atom
  simp only [map_sum, map_smul]
  simpa only [c, Complex.norm_real, Real.norm_eq_abs, lp2, μ, fourierLp] using h

theorem fibre_sq_bound (hb : ∀ n, |f n| ≤ A) (hT : 0 < T) (hK : 0 < K)
    (hn : ∀ n ∈ N, n ∈ Nat.factoredNumbers S)
    (hm : ∀ m ∈ I, K < m) (hf : ∀ m ∈ I, smoothPart S m = b)
    (hpos : 0 < b) :
    ‖lp2 (polynomial f T N I)‖^2 ≤
      (N.card:ℝ) * ((A/T)^2 * (2 / ((b:ℝ)*K))) := by
  have hp : ∀ m ∈ I, 0 < m := fun m hi => hK.trans (hm m hi)
  have hd : ∀ m ∈ I, K ≤ m ∧ b ∣ m := by
    intro m hi
    exact ⟨(hm m hi).le, (hf m hi) ▸ smoothPart_dvd S (hp m hi)⟩
  rw [fibre_parseval hn hp hf, ← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_le_sum fun n _ => ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (reciprocal_tail hpos hK hd) (sq_nonneg _))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun m _ => ?_
  rw [← mul_div_assoc, mul_one, ← div_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) (coef_bound hb hT) _

theorem fibre_bound (hb : ∀ n, |f n| ≤ A) (hT : 0 < T) (hK : 0 < K)
    (hn : ∀ n ∈ N, n ∈ Nat.factoredNumbers S)
    (hm : ∀ m ∈ I, K < m) (hf : ∀ m ∈ I, smoothPart S m = b)
    (hpos : 0 < b) (hD : 0 ≤ D) (hc : (N.card:ℝ) ≤ D * T^2) :
    ‖lp2 (polynomial f T N I)‖ ≤ Real.sqrt (D*A^2*2/K) * (Real.sqrt b)⁻¹ := by
  have he := fibre_sq_bound hb hT hK hn hm hf hpos
  have he' : ‖lp2 (polynomial f T N I)‖^2 ≤ (D*A^2*2/K) * (b:ℝ)⁻¹ := by
    refine (he.trans (mul_le_mul_of_nonneg_right hc (by positivity))).trans_eq ?_
    field_simp
  have hu := Real.le_sqrt_of_sq_le he'
  rw [Real.sqrt_mul (by positivity : 0 ≤ D*A^2*2/K), Real.sqrt_inv] at hu
  exact hu

/-- Explicit uniform cost of discarding all multipliers larger than K. -/
def multiplierCost (S : Finset ℕ) (A D : ℝ) (K : ℕ) : ℝ :=
  Real.sqrt (D*A^2*2/K) * smoothCost S

theorem multiplierCost_nonneg (S : Finset ℕ) (A D : ℝ) (K : ℕ) :
    0 ≤ multiplierCost S A D K :=
  mul_nonneg (Real.sqrt_nonneg _) (smoothCost_nonneg S)

/-- The upper endpoint of the multiplier range is arbitrary. -/
theorem finite_tail (hb : ∀ n, |f n| ≤ A) (hT : 0 < T) (hK : 0 < K)
    (hn : ∀ n ∈ N, n ∈ Nat.factoredNumbers S) (hm : ∀ m ∈ I, K < m)
    (hD : 0 ≤ D) (hc : (N.card:ℝ) ≤ D * T^2) :
    ‖lp2 (polynomial f T N I)‖ ≤ multiplierCost S A D K := by
  let B := I.image (smoothPart S)
  let F := fun b => I.filter fun m => smoothPart S m = b
  have hB : ∀ b ∈ B, b ∈ Nat.factoredNumbers S := by
    intro b h
    obtain ⟨m, _, rfl⟩ := Finset.mem_image.mp h
    exact smoothPart_mem S m
  have hmap : ∀ m ∈ I, smoothPart S m ∈ B := fun m hi => Finset.mem_image_of_mem _ hi
  have decomp : polynomial f T N I = ∑ b ∈ B, polynomial f T N (F b) := by
    unfold polynomial
    rw [Finset.sum_comm (s := B)]
    exact Finset.sum_congr rfl fun n _ => (Finset.sum_fiberwise_of_maps_to hmap
      (atom f T n)).symm
  rw [decomp, map_sum]
  refine (norm_sum_le _ _).trans ?_
  unfold multiplierCost
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (smooth_sum_le hB) (Real.sqrt_nonneg _))
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro b hi
  exact fibre_bound hb hT hK hn (fun m h => hm m (Finset.mem_filter.mp h).1)
    (fun _ h => (Finset.mem_filter.mp h).2) (Nat.pos_of_ne_zero (hB _ hi).1) hD hc

theorem multiplierCost_tendsto (S : Finset ℕ) (A D : ℝ) :
    Tendsto (multiplierCost S A D) atTop (𝓝 0) := by
  have h : Tendsto (fun K : ℕ => (D*A^2*2)/(K:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  unfold multiplierCost
  simpa only [Real.sqrt_zero, zero_mul] using (h.sqrt.mul_const (smoothCost S))

end
end PositiveForms.Frequency.Truncation
