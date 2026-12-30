import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Module
import Mathlib.Tactic.FieldSimp

/-!
# Opposite translations of finite Hankel forms

Finite covariance for the sharp binary inverse theorem. Research directed by
Sepehr Karimi. OpenAI Codex (GPT-6.3 Astra) developed the mathematics and Lean.

Write N = 2n. The physical coordinates in the reserve are numbered from 0, so
the original interval starts at 2n. The translation indexed by s : Fin n has
distance n + s. No addition in a Hankel form is modular.
-/

set_option autoImplicit false

noncomputable section
namespace Opposed
open Finset Matrix

abbrev Core (n : ℕ) := Fin (2 * n)
abbrev Site (n : ℕ) := Fin (6 * n)
abbrev Mat (ι : Type) := Matrix ι ι ℝ

variable {n : ℕ} {ι κ τ : Type}

/-- Ordinary Hankel matrix with a common offset in the coefficient sequence. -/
def hankel (m : ℕ) (c : ℕ → ℝ) (a : ℕ) : Mat (Fin m) :=
  Matrix.of fun i j => c (i.val + j.val + a)

/-- The zero-extension matrix for a map of coordinate sets. -/
def shift [DecidableEq κ] (u : ι → κ) : Matrix κ ι ℝ :=
  Matrix.of fun b i => if b = u i then 1 else 0

theorem pull_shift [Fintype κ] [DecidableEq κ] (u v : ι → κ) (H : Mat κ) :
    (shift u)ᵀ * H * shift v = H.submatrix u v := by
  ext i j
  simp [Matrix.mul_apply, shift]

theorem restrict_shift [Fintype κ] [DecidableEq κ] (u : ι → κ) (z : κ → ℝ) :
    (shift u)ᵀ *ᵥ z = z ∘ u := by
  funext i
  simp [Matrix.mulVec, dotProduct, shift]

theorem isometry_shift [Fintype κ] [DecidableEq κ] [DecidableEq ι] {u : ι → κ}
    (hu : Function.Injective u) :
    (shift u)ᵀ * shift u = 1 := by
  have h := pull_shift u u (1 : Mat κ)
  rw [Matrix.mul_one] at h
  rw [h]
  ext i j
  simp [Matrix.one_apply, hu.eq_iff]

theorem orthogonal_shift [Fintype κ] [DecidableEq κ] {u v : ι → κ}
    (huv : ∀ i j, u i ≠ v j) :
    (shift u)ᵀ * shift v = 0 := by
  have h := pull_shift u v (1 : Mat κ)
  rw [Matrix.mul_one] at h
  rw [h]
  ext i j
  simp [huv]

def plus (s : Fin n) (i : Core n) : Site n :=
  ⟨3 * n + s.val + i.val, by omega⟩

def minus (s : Fin n) (i : Core n) : Site n :=
  ⟨n - s.val + i.val, by omega⟩

theorem plus_inj (s : Fin n) : Function.Injective (plus s) := by
  intro i j h
  apply Fin.ext
  simp only [plus, Fin.mk.injEq] at h
  omega

theorem minus_inj (s : Fin n) : Function.Injective (minus s) := by
  intro i j h
  apply Fin.ext
  simp only [minus, Fin.mk.injEq] at h
  omega

/-- The two orientations have disjoint supports even for different shifts. -/
theorem separated (s t : Fin n) (i j : Core n) : plus s i ≠ minus t j := by
  simp only [plus, minus, ne_eq, Fin.mk.injEq]
  omega

theorem plus_shift_inj (i : Core n) : Function.Injective (fun s => plus s i) := by
  intro s t h
  apply Fin.ext
  simp only [plus, Fin.mk.injEq] at h
  omega

theorem minus_shift_inj (i : Core n) : Function.Injective (fun s => minus s i) := by
  intro s t h
  apply Fin.ext
  simp only [minus, Fin.mk.injEq] at h
  omega

def wide (n : ℕ) (c : ℕ → ℝ) : Mat (Site n) := hankel (6 * n) c 0
def central (n : ℕ) (c : ℕ → ℝ) : Mat (Core n) := hankel (2 * n) c (4 * n)
def rightSide (s : Fin n) (c : ℕ → ℝ) : Mat (Core n) :=
  hankel (2 * n) c (2 * (3 * n + s.val))
def leftSide (s : Fin n) (c : ℕ → ℝ) : Mat (Core n) :=
  hankel (2 * n) c (2 * (n - s.val))

/-- The two exact cross terms. Neither uses cyclic indices or a boundary error. -/
theorem cross_plus (s : Fin n) (c : ℕ → ℝ) :
    (shift (plus s))ᵀ * wide n c * shift (minus s) = central n c := by
  rw [pull_shift]
  ext i j
  simp only [wide, central, hankel, submatrix_apply, Matrix.of_apply, plus, minus]
  congr 1
  omega

theorem cross_minus (s : Fin n) (c : ℕ → ℝ) :
    (shift (minus s))ᵀ * wide n c * shift (plus s) = central n c := by
  rw [pull_shift]
  ext i j
  simp only [wide, central, hankel, submatrix_apply, Matrix.of_apply, plus, minus]
  congr 1
  omega

theorem same_plus (s : Fin n) (c : ℕ → ℝ) :
    (shift (plus s))ᵀ * wide n c * shift (plus s) = rightSide s c := by
  rw [pull_shift]
  ext i j
  simp only [wide, rightSide, hankel, submatrix_apply, Matrix.of_apply, plus]
  congr 1
  omega

theorem same_minus (s : Fin n) (c : ℕ → ℝ) :
    (shift (minus s))ᵀ * wide n c * shift (minus s) = leftSide s c := by
  rw [pull_shift]
  ext i j
  simp only [wide, leftSide, hankel, submatrix_apply, Matrix.of_apply, minus]
  congr 1
  omega

def F (s : Fin n) : Matrix (Site n) (Core n) ℝ :=
  (1/2 : ℝ) • (shift (plus s) + shift (minus s))

def D (s : Fin n) : Matrix (Site n) (Core n) ℝ :=
  (1/2 : ℝ) • (shift (plus s) - shift (minus s))

def G (s : Fin n) (J : Mat (Core n)) := D s * J

def defect [Fintype ι] (J H : Mat ι) : Mat ι := H + Jᵀ * H * J

theorem pull_F (s : Fin n) (c : ℕ → ℝ) :
    (F s)ᵀ * wide n c * F s =
      (1/4 : ℝ) • (rightSide s c + leftSide s c + (2 : ℝ) • central n c) := by
  simp only [F, transpose_smul, transpose_add, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.add_mul, Matrix.mul_add, cross_plus, cross_minus, same_plus, same_minus]
  module

theorem pull_D (s : Fin n) (c : ℕ → ℝ) :
    (D s)ᵀ * wide n c * D s =
      (1/4 : ℝ) • (rightSide s c + leftSide s c - (2 : ℝ) • central n c) := by
  simp only [D, transpose_smul, transpose_sub, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.sub_mul, Matrix.mul_sub, cross_plus, cross_minus, same_plus, same_minus]
  module

/-- The Hilbert-pair identity, valid for any real matrix J. Only the subsequent
estimates require the spectral properties of J. -/
theorem hilbert_pair (s : Fin n) (J : Mat (Core n)) (c : ℕ → ℝ) :
    (F s)ᵀ * wide n c * F s + (G s J)ᵀ * wide n c * G s J - central n c =
      (1/4 : ℝ) • (defect J (rightSide s c) + defect J (leftSide s c) -
        (2 : ℝ) • defect J (central n c)) := by
  have hG : (G s J)ᵀ * wide n c * G s J =
      Jᵀ * ((D s)ᵀ * wide n c * D s) * J := by
    simp only [G, transpose_mul, Matrix.mul_assoc]
  rw [hG, pull_F, pull_D]
  simp only [defect, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.mul_add,
    Matrix.add_mul, Matrix.sub_mul]
  module

theorem gram_F (s : Fin n) : (F s)ᵀ * F s = (1/2 : ℝ) • 1 := by
  simp only [F, transpose_smul, transpose_add, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.add_mul, Matrix.mul_add, isometry_shift (plus_inj s),
    isometry_shift (minus_inj s), orthogonal_shift (separated s s),
    orthogonal_shift (u := minus s) (v := plus s) (fun i j => (separated s s j i).symm)]
  module

theorem gram_D (s : Fin n) : (D s)ᵀ * D s = (1/2 : ℝ) • 1 := by
  simp only [D, transpose_smul, transpose_sub, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.sub_mul, Matrix.mul_sub, isometry_shift (plus_inj s),
    isometry_shift (minus_inj s), orthogonal_shift (separated s s),
    orthogonal_shift (u := minus s) (v := plus s) (fun i j => (separated s s j i).symm)]
  module

theorem gram_G (s : Fin n) {J : Mat (Core n)} (hJ : Jᵀ * J = 1) :
    (G s J)ᵀ * G s J = (1/2 : ℝ) • 1 := by
  rw [G, transpose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc Jᵀ, gram_D,
    Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hJ]

theorem orthogonal_FG (s : Fin n) (J : Mat (Core n)) : (F s)ᵀ * G s J = 0 := by
  rw [G, ← Matrix.mul_assoc]
  suffices h : (F s)ᵀ * D s = 0 by rw [h, Matrix.zero_mul]
  simp only [F, D, transpose_smul, transpose_add, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.add_mul, Matrix.mul_sub, isometry_shift (plus_inj s),
    isometry_shift (minus_inj s), orthogonal_shift (separated s s),
    orthogonal_shift (u := minus s) (v := plus s) (fun i j => (separated s s j i).symm)]
  module

/-- One translated covariance, allowing the small projector Q to vary with s. -/
def block (s : Fin n) (J Q : Mat (Core n)) : Mat (Site n) :=
  F s * Q * (F s)ᵀ + G s J * Q * (G s J)ᵀ

/-- Arithmetic mean, normalized by the exact number of shifts. -/
def reserve (J : Mat (Core n)) (Q : Fin n → Mat (Core n)) : Mat (Site n) :=
  (n : ℝ)⁻¹ • ∑ s, block s J (Q s)

theorem trace_block (s : Fin n) {J : Mat (Core n)} (hJ : Jᵀ * J = 1) (Q : Mat (Core n)) :
    trace (block s J Q) = trace Q := by
  rw [block, trace_add, trace_mul_cycle, trace_mul_cycle (G s J), gram_F, gram_G s hJ]
  simp only [Matrix.smul_mul, Matrix.one_mul, trace_smul, smul_eq_mul]
  ring

theorem trace_reserve {J : Mat (Core n)} (hJ : Jᵀ * J = 1) (Q : Fin n → Mat (Core n)) :
    trace (reserve J Q) = (n : ℝ)⁻¹ * ∑ s, trace (Q s) := by
  simp only [reserve, trace_smul, trace_sum, trace_block _ hJ, smul_eq_mul]

theorem pull_trace [Fintype ι] [Fintype κ] (H : Mat κ) (A : Matrix κ ι ℝ) (Q : Mat ι) :
    trace (H * (A * Q * Aᵀ)) = trace (Aᵀ * H * A * Q) := by
  rw [← Matrix.mul_assoc, trace_mul_comm]
  simp only [Matrix.mul_assoc]

theorem block_trace_error (s : Fin n) (J Q : Mat (Core n)) (c : ℕ → ℝ) :
    trace (wide n c * block s J Q) - trace (central n c * Q) =
      (trace (defect J (rightSide s c) * Q) + trace (defect J (leftSide s c) * Q) -
        2 * trace (defect J (central n c) * Q)) / 4 := by
  rw [block, Matrix.mul_add, trace_add, pull_trace, pull_trace,
    ← trace_add, ← Matrix.add_mul, ← trace_sub, ← Matrix.sub_mul, hilbert_pair]
  simp only [Matrix.smul_mul, Matrix.add_mul, Matrix.sub_mul,
    trace_smul, trace_add, trace_sub, smul_eq_mul]
  ring

/-- The error ceiling is unchanged by the two same-side terms and two
cross terms. The input is only a tested trace bound, weaker than trace norm. -/
theorem block_trace_bound (s : Fin n) (J Q : Mat (Core n)) (c : ℕ → ℝ) (E : ℝ)
    (h : ∀ a, |trace (defect J (hankel (2 * n) c a) * Q)| ≤ E) :
    |trace (wide n c * block s J Q) - trace (central n c * Q)| ≤ E := by
  rw [block_trace_error]
  have hp : |trace (defect J (rightSide s c) * Q)| ≤ E := h _
  have hm : |trace (defect J (leftSide s c) * Q)| ≤ E := h _
  have hc : |trace (defect J (central n c) * Q)| ≤ E := h _
  rw [abs_le] at hp hm hc ⊢
  constructor <;> linarith

theorem reserve_trace_bound [NeZero n] (J : Mat (Core n)) (Q : Fin n → Mat (Core n))
    (c : ℕ → ℝ) (E T : ℝ)
    (h : ∀ s a, |trace (defect J (hankel (2 * n) c a) * Q s)| ≤ E)
    (hT : ∀ s, trace (central n c * Q s) ≤ T) :
    trace (wide n c * reserve J Q) ≤ T + E := by
  rw [reserve, Matrix.mul_smul, trace_smul, smul_eq_mul, Matrix.mul_sum, trace_sum]
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  rw [inv_mul_le_iff₀ hn]
  calc
    _ ≤ ∑ _ : Fin n, (T + E) := by
      refine sum_le_sum fun s _ => ?_
      have hs := (abs_le.mp (block_trace_bound s J (Q s) c E (h s))).2
      linarith [hT s]
    _ = _ := by simp [nsmul_eq_mul, mul_add]

end Opposed
