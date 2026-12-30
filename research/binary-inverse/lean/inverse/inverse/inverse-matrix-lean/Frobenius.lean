import Displacement

/-!
# Spectral size and signed partial permutations

Research directed by Sepehr Karimi. Mathematical argument and Lean by OpenAI
Codex (GPT-6.3 Astra). All estimates are quadratic tests or finite sums.
-/

set_option autoImplicit false

noncomputable section
namespace Opposed
open Finset Matrix

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem Thin.partial {A : Mat ι} {E : ℝ} (h : Thin A E)
    (s : Finset ι) (u : ι → ι) (hu : Set.InjOn u ↑s) :
    (∑ j ∈ s, |A (u j) j|) ≤ E := by
  let e (j : ι) : ℝ := if 0 ≤ A (u j) j then 1 else -1
  let X : Mat ι := Matrix.of fun j i => if j ∈ s ∧ i = u j then e j else 0
  have hX : Contract X := by
    intro z
    have he (j : ι) : (X *ᵥ z) j ^ 2 = if j ∈ s then z (u j)^2 else 0 := by
      by_cases hj : j ∈ s
      · simp only [X, Matrix.mulVec, dotProduct, Matrix.of_apply, hj, true_and, if_true,
          ite_mul, zero_mul, sum_ite_eq', mem_univ]
        unfold e
        split_ifs <;> ring
      · simp [X, Matrix.mulVec, dotProduct, hj]
    rw [q_one, q_one]
    simp only [he, ← sum_filter, show univ.filter (fun j => j ∈ s) = s by ext; simp]
    have hsum := sum_le_univ_sum_of_nonneg (s := s.image u) (fun i => sq_nonneg (z i))
    rwa [sum_image hu] at hsum
  have he : test Aᵀ X = ∑ j ∈ s, |A (u j) j| := by
    rw [test_sum, ← show univ.filter (fun j => j ∈ s) = s by ext; simp, sum_filter]
    refine sum_congr rfl fun j _ => ?_
    by_cases hj : j ∈ s
    · simp only [transpose_apply, X, Matrix.of_apply, hj, true_and, if_true, mul_ite, mul_zero,
        sum_ite_eq', mem_univ, e]
      split_ifs with h
      · rw [mul_one, abs_of_nonneg h]
      · rw [mul_neg_one, abs_of_neg (by linarith)]
    · simp [X, hj]
  rw [← he]
  exact (le_abs_self _).trans (h.transpose _ hX)

theorem q_orthogonal_vec {V : Mat ι} (hV : Vᵀ * V = 1) (x : ι → ℝ) :
    q 1 (V *ᵥ x) = q 1 x := by rw [q_rect, Matrix.mul_one, hV]

theorem spectral_pull {V : Mat ι} (hV : Vᵀ * V = 1) (v : ι → ℝ) :
    Vᵀ * spectral V v * V = diagonal v := by
  rw [spectral, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hV, Matrix.one_mul,
    Matrix.mul_assoc, hV, Matrix.mul_one]

theorem eig_le_one {H V : Mat ι} {v : ι → ℝ} (hV : Vᵀ * V = 1)
    (he : H = spectral V v) (h : ∀ x, |q H x| ≤ q 1 x) (i : ι) : |v i| ≤ 1 := by
  have hh := h (V *ᵥ Pi.single i 1)
  rwa [he, q_orthogonal_vec hV, q_single, q_rect, spectral_pull hV, q_diag, diagonal_apply_eq] at hh

theorem q_spectral_bound {V : Mat ι} {v : ι → ℝ} {B : ℝ} (hV : Vᵀ * V = 1)
    (hv : ∀ i, |v i| ≤ B) (x : ι → ℝ) :
    |q (spectral V v) x| ≤ B * q 1 x := by
  have h (y : ι → ℝ) : |q (diagonal v) y| ≤ B * q 1 y := by
    rw [q_one, q, dotProduct, Finset.mul_sum]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
    rw [mulVec_diagonal, show y i * (v i * y i) = v i * y i ^ 2 by ring,
      abs_mul, abs_of_nonneg (sq_nonneg (y i))]
    exact mul_le_mul_of_nonneg_right (hv i) (sq_nonneg _)
  have hV' : Vᵀᵀ * Vᵀ = 1 := by rw [transpose_transpose]; exact mul_eq_one_comm.mp hV
  rw [spectral, q_pull]
  exact (h _).trans (by rw [q_orthogonal_vec hV'])

theorem spectral_column_bound {V : Mat ι} {v : ι → ℝ} {B : ℝ} (hV : Vᵀ * V = 1)
    (hv : ∀ i, |v i| ≤ B) (x : ι → ℝ) :
    q 1 (spectral V v *ᵥ x) ≤ B ^ 2 * q 1 x := by
  have h (y : ι → ℝ) : q 1 (diagonal v *ᵥ y) ≤ B ^ 2 * q 1 y := by
    rw [q_one, q_one, Finset.mul_sum]
    refine sum_le_sum fun i _ => ?_
    rw [mulVec_diagonal, mul_pow]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    rw [← sq_abs (v i)]
    exact pow_le_pow_left₀ (abs_nonneg _) (hv i) _
  have hV' : Vᵀᵀ * Vᵀ = 1 := by rw [transpose_transpose]; exact mul_eq_one_comm.mp hV
  rw [spectral, ← mulVec_mulVec, ← mulVec_mulVec, q_orthogonal_vec hV]
  exact (h _).trans (by rw [q_orthogonal_vec hV'])

theorem spectral_frobenius {V : Mat ι} {v : ι → ℝ} {B : ℝ} (hV : Vᵀ * V = 1)
    (hv : ∀ i, |v i| ≤ B) :
    (∑ i, ∑ j, spectral V v i j ^ 2) ≤ Fintype.card ι * B ^ 2 := by
  rw [sum_comm]
  calc
    _ ≤ ∑ _ : ι, B^2 := by
      refine sum_le_sum fun j _ => ?_
      have h := spectral_column_bound hV hv (Pi.single j 1)
      rwa [q_single, mul_one, mulVec_single_one, q_one] at h
    _ = _ := by simp [nsmul_eq_mul]

theorem clipped_diag {V : Mat ι} {v : ι → ℝ} {L : ℝ} (hV : Vᵀ * V = 1)
    (hL : 0 ≤ L) (i : ι) : |spectral V (clip L ∘ v) i i| ≤ 2 * L := by
  have h := q_spectral_bound (v := clip L ∘ v) hV (fun j => clip_bound hL (v j)) (Pi.single i 1)
  rwa [q_single, mul_one, q_diag] at h

end Opposed
