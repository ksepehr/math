import Rectangles

/-!
# Parity and the two opposite corners

Research directed by Sepehr Karimi. Mathematical argument and Lean by OpenAI
Codex (GPT-6.3 Astra). An odd physical distance leaves two parity-compatible
rectangles for each of the two ends of the cosecant kernel.
-/

set_option autoImplicit false

noncomputable section
namespace Opposed
open Finset Matrix Real

variable {ι : Type} [DecidableEq ι] {m n : ℕ} {s t : Finset ι}
variable {p d p' d' : ι → ℕ} {f : ℕ → ℝ}

/-- Distances are p i + d j + 1. Retain just the odd distances. -/
def parityRect (s t : Finset ι) (p d : ι → ℕ) (f : ℕ → ℝ) : Mat ι :=
  Matrix.of fun i j =>
    if i ∈ s ∧ j ∈ t ∧ (p i + d j) % 2 = 0 then f (p i + d j) else 0

theorem parity_split (s t : Finset ι) (p d : ι → ℕ) (f : ℕ → ℝ) :
    parityRect s t p d f =
      rectangle (s.filter fun i => p i % 2 = 0) (t.filter fun j => d j % 2 = 0) p d f +
      rectangle (s.filter fun i => p i % 2 = 1) (t.filter fun j => d j % 2 = 1) p d f := by
  ext i j
  simp only [parityRect, rectangle, Matrix.of_apply, Matrix.add_apply, mem_filter]
  by_cases hi : i ∈ s
  · by_cases hj : j ∈ t
    · simp only [hi, hj, true_and]
      rcases (by omega : p i % 2 = 0 ∨ p i % 2 = 1) with h | h <;>
        rcases (by omega : d j % 2 = 0 ∨ d j % 2 = 1) with k | k <;>
        simp [h,k, Nat.add_mod]
    · simp [hj]
  · simp [hi]

theorem parity_thin [Fintype ι] (hp : Chart s p m) (hd : Chart t d m) (hf : Corner f) :
    Thin (parityRect s t p d f) (2 * ∑ u ∈ range m, f u) := by
  rw [parity_split, two_mul]
  exact (rectangle_thin (hp.restrict (filter_subset _ _)) (hd.restrict (filter_subset _ _)) hf).add
    (rectangle_thin (hp.restrict (filter_subset _ _)) (hd.restrict (filter_subset _ _)) hf)

def kernelBlock (n : ℕ) (s t : Finset ι) (p d : ι → ℕ) : Mat ι :=
  Matrix.of fun i j => if i ∈ s ∧ j ∈ t then
    amplitude n * kernel n (((p i + d j : ℕ) : ℤ) + 1) else 0

/-- Each distance and its reflection about the period contribute exactly
one clipped profile. The two parities agree at both ends because N is even. -/
theorem kernelBlock_split [NeZero n]
    (h : ∀ i ∈ s, ∀ j ∈ t, (p i + d j) + (p' i + d' j) + 2 = 2 * n) :
    kernelBlock n s t p d =
      parityRect s t p d (profile n) + parityRect s t p' d' (profile n) := by
  ext i j
  simp only [kernelBlock, parityRect, Matrix.of_apply, Matrix.add_apply]
  by_cases hi : i ∈ s
  · by_cases hj : j ∈ t
    · have he := h i hi j hj
      have hp : (p' i + d' j) % 2 = (p i + d j) % 2 := by omega
      simp only [hi, hj, true_and, if_true, hp, profile_split he]
      split_ifs <;> simp
    · simp [hj]
  · simp [hi]

/-- A log bound for an entire reflected off-diagonal block. -/
theorem kernelBlock_thin [NeZero n] [Fintype ι]
    (hp : Chart s p (2*n)) (hd : Chart t d (2*n))
    (hp' : Chart s p' (2*n)) (hd' : Chart t d' (2*n))
    (h : ∀ i ∈ s, ∀ j ∈ t, (p i + d j) + (p' i + d' j) + 2 = 2 * n) :
    Thin (kernelBlock n s t p d) (4 * (π * (1 + log ((2*n : ℕ) : ℝ)))) := by
  rw [kernelBlock_split h]
  refine ((parity_thin hp hd (profile_corner n)).add
    (parity_thin hp' hd' (profile_corner n))).mono ?_
  linarith [profile_sum n]

end Opposed
