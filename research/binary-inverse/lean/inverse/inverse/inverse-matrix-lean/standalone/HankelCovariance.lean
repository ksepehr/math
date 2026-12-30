import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Module
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.LinearAlgebra.Trace
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Analysis.LocallyConvex.Separation

/-!
# Ordinary Hankel covariance

Formalization dated 29 December 2026 UTC. Work directed by Sepehr Karimi. OpenAI Codex
(GPT-6.3 Astra) developed the mathematics and the Lean formalization.
The main results are Opposed.covariance and Opposed.ordinary_covariance.
The theorem concerns finite covariance matrices only.
-/

-- Opposed.lean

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
end

-- Delocalization.lean

/-!
# Quadratic forms and the delocalized reserve

Research directed by Sepehr Karimi. Mathematical argument and Lean by OpenAI
Codex (GPT-6.3 Astra). The averaged diagonal bound uses the common majorant P.
The restricted projectors may vary arbitrarily
with the shift subject to the stated positive semidefinite inequalities.
-/

set_option autoImplicit false

noncomputable section
namespace Opposed
open Finset Matrix

variable {n : ℕ} {ι κ τ : Type}

theorem sum_two_le [Fintype ι] [Fintype κ] [Fintype τ]
    {u : ι → τ} {v : κ → τ} (hu : Function.Injective u) (hv : Function.Injective v)
    (huv : ∀ i j, u i ≠ v j) (f : τ → ℝ) (hf : ∀ j, 0 ≤ f j) :
    (∑ i, f (u i)) + (∑ j, f (v j)) ≤ ∑ b, f b := by
  let e : (ι ⊕ κ) ↪ τ := ⟨Sum.elim u v, hu.sumElim hv huv⟩
  have h := sum_le_univ_sum_of_nonneg (s := univ.map e) hf
  rw [sum_map, Fintype.sum_sum_type] at h
  exact h

section Forms

variable [Fintype ι]

def q (A : Mat ι) (x : ι → ℝ) := x ⬝ᵥ A *ᵥ x

theorem q_add (A B : Mat ι) (x : ι → ℝ) : q (A + B) x = q A x + q B x := by
  simp only [q, add_mulVec, dotProduct_add]

theorem q_sub (A B : Mat ι) (x : ι → ℝ) : q (A - B) x = q A x - q B x := by
  simp only [q, sub_mulVec, dotProduct_sub]

theorem q_smul (a : ℝ) (A : Mat ι) (x : ι → ℝ) : q (a • A) x = a * q A x := by
  simp only [q, smul_mulVec, dotProduct_smul, smul_eq_mul]

theorem q_sum [Fintype τ] (A : τ → Mat ι) (x : ι → ℝ) :
    q (∑ j, A j) x = ∑ j, q (A j) x := by
  simp only [q, sum_mulVec, dotProduct_sum]

theorem q_scale (a : ℝ) (A : Mat ι) (x : ι → ℝ) : q A (a • x) = a^2 * q A x := by
  simp only [q, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  ring

theorem q_zero (A : Mat ι) : q A 0 = 0 := by simp [q]

theorem q_parallelogram (A : Mat ι) (x y : ι → ℝ) :
    q A (x + y) + q A (x - y) = 2 * (q A x + q A y) := by
  simp only [q, mulVec_add, mulVec_sub, add_dotProduct, sub_dotProduct,
    dotProduct_add, dotProduct_sub]
  ring

theorem q_one [DecidableEq ι] (x : ι → ℝ) : q 1 x = ∑ i, x i ^ 2 := by
  simp only [q, one_mulVec, dotProduct, sq]

theorem q_nonneg {A : Mat ι} (hA : A.PosSemidef) (x : ι → ℝ) : 0 ≤ q A x := by
  simpa only [q, star_trivial] using hA.dotProduct_mulVec_nonneg x

theorem q_le {A B : Mat ι} (h : (B - A).PosSemidef) (x : ι → ℝ) : q A x ≤ q B x := by
  have hh := q_nonneg h x
  rwa [q_sub, sub_nonneg] at hh

theorem q_diag [DecidableEq ι] (A : Mat ι) (i : ι) : q A (Pi.single i 1) = A i i := by
  simp [q, single_dotProduct]

theorem q_pull [Fintype κ] (A : Mat ι) (U : Matrix κ ι ℝ) (x : κ → ℝ) :
    q (U * A * Uᵀ) x = q A (Uᵀ *ᵥ x) := by
  rw [q, q, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, mulVec_transpose]

theorem psd_pull [Fintype κ] {A : Mat ι} (hA : A.PosSemidef) (U : Matrix κ ι ℝ) :
    (U * A * Uᵀ).PosSemidef := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using hA.mul_mul_conjTranspose_same U

theorem psd_bound [DecidableEq ι] {A : Mat ι} (hA : A.PosSemidef) (a : ℝ)
    (h : ∀ x, q A x ≤ a * q 1 x) : (a • 1 - A).PosSemidef := by
  apply PosSemidef.of_dotProduct_mulVec_nonneg
  · exact (isHermitian_one.smul (show IsSelfAdjoint a from star_trivial a)).sub hA.isHermitian
  intro x
  rw [star_trivial]
  change 0 ≤ q _ _
  rw [q_sub, q_smul]
  exact sub_nonneg.mpr (h x)

theorem q_restricted_delta [DecidableEq κ] {u : ι → κ}
    (hu : Function.Injective u) (A : Mat ι) (b : κ) :
    q A ((Pi.single b 1 : κ → ℝ) ∘ u) = ∑ i, if u i = b then A i i else 0 := by
  classical
  by_cases h : ∃ i, u i = b
  · obtain ⟨j, rfl⟩ := h
    have he : (Pi.single (u j) 1 : κ → ℝ) ∘ u = Pi.single j 1 := by
      funext i
      simp [Pi.single_apply, hu.eq_iff]
    rw [he, q_diag]
    simp [hu.eq_iff]
  · push Not at h
    have he : (Pi.single b 1 : κ → ℝ) ∘ u = 0 := by
      funext i
      simp [h]
    simp [he, q_zero, h]

end Forms

section Majorant

variable [Fintype ι]

/-- The two majorants added before averaging. -/
def pair (J P : Mat ι) : Mat ι := P + J * P * Jᵀ

theorem pair_psd (J : Mat ι) {P : Mat ι} (hP : P.PosSemidef) :
    (pair J P).PosSemidef := hP.add (psd_pull hP J)

theorem pair_trace [DecidableEq ι] {J : Mat ι} (hJ : Jᵀ * J = 1) (P : Mat ι) :
    trace (pair J P) = 2 * trace P := by
  rw [pair, trace_add, trace_mul_cycle, hJ, Matrix.one_mul, two_mul]

theorem pair_le_two [DecidableEq ι] {J P : Mat ι} (hJ : Jᵀ * J = 1)
    (hP : (1 - P).PosSemidef) (x : ι → ℝ) : q (pair J P) x ≤ 2 * q 1 x := by
  have hj : J * Jᵀ = 1 := mul_eq_one_comm.mp hJ
  have h := q_nonneg (psd_pull hP J) x
  rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, hj, q_sub] at h
  rw [pair, q_add]
  linarith [q_le hP x]

end Majorant

theorem block_psd (s : Fin n) (J : Mat (Core n)) {Q : Mat (Core n)} (hQ : Q.PosSemidef) :
    (block s J Q).PosSemidef :=
  (psd_pull hQ (F s)).add (psd_pull hQ (G s J))

theorem reserve_psd (J : Mat (Core n)) {Q : Fin n → Mat (Core n)}
    (hQ : ∀ s, (Q s).PosSemidef) : (reserve J Q).PosSemidef :=
  (posSemidef_sum univ (fun s _ => block_psd s J (hQ s))).smul (by positivity)

theorem block_le (s : Fin n) (J : Mat (Core n)) {P Q : Mat (Core n)}
    (h : (P - Q).PosSemidef) : (block s J P - block s J Q).PosSemidef := by
  have hs := block_psd s J h
  simp only [block, Matrix.mul_sub, Matrix.sub_mul] at hs
  rw [block, block, add_sub_add_comm]
  exact hs

/-- The plus and minus forms on the two restrictions, before any bounds. -/
theorem q_block (s : Fin n) (J P : Mat (Core n)) (z : Site n → ℝ) :
    q (block s J P) z =
      (q P (z ∘ plus s + z ∘ minus s) + q (J * P * Jᵀ) (z ∘ plus s - z ∘ minus s)) / 4 := by
  have hG : G s J * P * (G s J)ᵀ = D s * (J * P * Jᵀ) * (D s)ᵀ := by
    simp only [G, transpose_mul, Matrix.mul_assoc]
  rw [block, hG, q_add, q_pull, q_pull]
  simp only [F, D, transpose_smul, transpose_add, transpose_sub, smul_mulVec,
    add_mulVec, sub_mulVec, restrict_shift, q_scale]
  ring

/-- Uniform comparison to two ordinary translates of a single majorant. -/
theorem q_block_le (s : Fin n) (J : Mat (Core n)) {P Q : Mat (Core n)}
    (hP : P.PosSemidef) (h : (P - Q).PosSemidef) (z : Site n → ℝ) :
    q (block s J Q) z ≤
      (q (pair J P) (z ∘ plus s) + q (pair J P) (z ∘ minus s)) / 2 := by
  refine (q_le (block_le s J h) z).trans ?_
  rw [q_block, pair, q_add, q_add]
  let x := z ∘ plus s
  let y := z ∘ minus s
  linarith [q_parallelogram P x y, q_parallelogram (J * P * Jᵀ) x y,
    q_nonneg hP (x - y), q_nonneg (psd_pull hP J) (x + y)]

/-- At a single site the comparison improves by a factor of two, because
the two translates cannot both hit the same site. -/
theorem diag_block (s : Fin n) (J P : Mat (Core n)) (b : Site n) :
    block s J P b b =
      (q (pair J P) ((Pi.single b 1 : Site n → ℝ) ∘ plus s) +
       q (pair J P) ((Pi.single b 1 : Site n → ℝ) ∘ minus s)) / 4 := by
  rw [← q_diag (block s J P) b, q_block]
  let z : Site n → ℝ := Pi.single b 1
  have h : z ∘ plus s = 0 ∨ z ∘ minus s = 0 := by
    by_cases h : ∃ i, plus s i = b
    · obtain ⟨i, rfl⟩ := h
      right
      funext j
      simp [z, (separated s s i j).symm]
    · push Not at h
      left
      funext i
      simp [z, h]
  have hn (A : Mat (Core n)) (x : Core n → ℝ) : q A (-x) = q A x := by
    simp [q, mulVec_neg]
  change (q P (z ∘ plus s + z ∘ minus s) + q (J * P * Jᵀ) (z ∘ plus s - z ∘ minus s)) / 4 =
    (q (pair J P) (z ∘ plus s) + q (pair J P) (z ∘ minus s)) / 4
  rcases h with h | h <;> simp [h, pair, q_add, q_zero, hn]

/-- Summing over every shift and orientation visits any given preimage
at most once. The trace bound is independent of the site. -/
theorem sum_delta_le {A : Mat (Core n)} (hA : A.PosSemidef) (b : Site n) :
    (∑ s : Fin n, (q A ((Pi.single b 1 : Site n → ℝ) ∘ plus s) +
      q A ((Pi.single b 1 : Site n → ℝ) ∘ minus s))) ≤ trace A := by
  simp only [q_restricted_delta (plus_inj _), q_restricted_delta (minus_inj _),
    ← sum_add_distrib]
  rw [sum_comm]
  unfold Matrix.trace
  refine sum_le_sum fun i _ => ?_
  rw [sum_add_distrib]
  have h := sum_two_le (plus_shift_inj i) (minus_shift_inj i)
    (fun s t => separated s t i i) (fun t => if t = b then A i i else 0)
    (fun _ => ite_nonneg hA.diag_nonneg le_rfl)
  simpa using h

/-- The sharp averaged cap, with the actual trace of P in place of a rank
budget. N = 2n. -/
theorem diag_reserve [NeZero n] {J P : Mat (Core n)} (hJ : Jᵀ * J = 1)
    (hP : P.PosSemidef) {Q : Fin n → Mat (Core n)}
    (h : ∀ s, (P - Q s).PosSemidef) (b : Site n) :
    reserve J Q b b ≤ trace P / (2 * (n : ℝ)) := by
  rw [reserve, Matrix.smul_apply, smul_eq_mul, Matrix.sum_apply]
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  rw [inv_mul_le_iff₀ hn]
  calc
    _ ≤ ∑ s, block s J P b b := by
      refine sum_le_sum fun s _ => ?_
      exact sub_nonneg.mp ((block_le s J (h s)).diag_nonneg (i := b))
    _ ≤ _ := by
      simp only [diag_block, ← sum_div]
      have hsum := sum_delta_le (pair_psd J hP) b
      rw [pair_trace hJ] at hsum
      rw [show (n : ℝ) * (trace P / (2 * n)) = trace P / 2 by field_simp]
      linarith

theorem q_block_half (s : Fin n) {J Q : Mat (Core n)} (hJ : Jᵀ * J = 1)
    (hQ : (1 - Q).PosSemidef) (z : Site n → ℝ) :
    q (block s J Q) z ≤ (1/2 : ℝ) * q 1 z := by
  refine (q_le (block_le s J hQ) z).trans ?_
  have hj : J * Jᵀ = 1 := mul_eq_one_comm.mp hJ
  rw [q_block, Matrix.mul_one, hj, q_parallelogram, q_one, q_one, q_one]
  have h := sum_two_le (plus_inj s) (minus_inj s) (separated s s)
    (fun j => z j ^ 2) (fun j => sq_nonneg _)
  simp only [Function.comp_apply]
  linarith

/-- The averaged matrix is even bounded by half the identity. -/
theorem reserve_half [NeZero n] {J : Mat (Core n)} (hJ : Jᵀ * J = 1)
    {Q : Fin n → Mat (Core n)} (hQ : ∀ s, (Q s).PosSemidef)
    (h : ∀ s, (1 - Q s).PosSemidef) :
    ((1/2 : ℝ) • 1 - reserve J Q).PosSemidef := by
  refine psd_bound (reserve_psd J hQ) _ fun z => ?_
  rw [reserve, q_smul, q_sum, inv_mul_le_iff₀ (Nat.cast_pos.mpr (NeZero.pos n))]
  calc
    _ ≤ ∑ _ : Fin n, (1/2 : ℝ) * q 1 z := sum_le_sum fun s _ => q_block_half s hJ (h s) z
    _ = _ := by simp [nsmul_eq_mul]

end Opposed
end

-- Fourier.lean

/-!
# Averaging restrictions over cyclic translates

Research directed by Sepehr Karimi. Mathematical argument and Lean by OpenAI
Codex (GPT-6.3 Astra). The only cyclic indices are those of the Fourier transform.
The quadratic form in this file is real. The real and imaginary parts of a
character supply its two real test vectors.
-/

set_option autoImplicit false

noncomputable section
namespace Opposed
open Finset Matrix
open scoped ComplexConjugate

variable {m : ℕ} [NeZero m] {ι : Type}

/-- Standard character with positive phase. -/
def wave (a k : ZMod m) : ℂ := ZMod.stdAddChar (a * k)

/-- Unnormalized Fourier sum, using the negative phase. -/
def raw (z : ZMod m → ℝ) (k : ZMod m) : ℂ := ∑ a, conj (wave a k) * (z a : ℂ)

/-- Squared magnitude in the unitary normalization. -/
def power (z : ZMod m → ℝ) (k : ZMod m) : ℝ :=
  Complex.normSq (raw z k) / (m : ℝ)

theorem power_nonneg (z : ZMod m → ℝ) (k : ZMod m) : 0 ≤ power z k :=
  div_nonneg (Complex.normSq_nonneg _) (Nat.cast_nonneg _)

theorem power_unitary (z : ZMod m → ℝ) (k : ZMod m) :
    power z k = ‖(∑ a, ZMod.stdAddChar (-(a*k)) * (z a : ℂ)) /
        (Real.sqrt m : ℂ)‖ ^ 2 := by
  simp only [power, raw, wave, AddChar.map_neg_eq_conj,
    ← Complex.normSq_eq_norm_sq, Complex.normSq_div, Complex.normSq_ofReal,
    Real.mul_self_sqrt (Nat.cast_nonneg m)]

theorem wave_orthogonal (a b : ZMod m) :
    (∑ k, wave a k * conj (wave b k)) = if a = b then (m : ℂ) else 0 := by
  have h (x : ZMod m) : ∑ k, ZMod.stdAddChar (x * k) =
      if x = 0 then (m : ℂ) else 0 := by
    split_ifs with hx
    · simp [hx, ZMod.card, AddChar.map_zero_eq_one]
    · exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar m hx)
  simp only [wave, ← AddChar.map_neg_eq_conj, ← AddChar.map_add_eq_mul,
    ← sub_eq_add_neg, ← sub_mul, h, sub_eq_zero]

theorem wave_unit (a k : ZMod m) :
    (wave a k).re ^ 2 + (wave a k).im ^ 2 = 1 := by
  rw [sq, sq, ← Complex.normSq_apply, Complex.normSq_eq_norm_sq,
    wave, ZMod.stdAddChar_apply, Circle.norm_coe, one_pow]

theorem wave_orthogonal_real (a b : ZMod m) :
    (∑ k, ((wave a k).re * (wave b k).re + (wave a k).im * (wave b k).im)) =
      if a = b then (m : ℝ) else 0 := by
  have h := congrArg Complex.re (wave_orthogonal a b)
  simpa [Complex.re_sum, Complex.mul_re, apply_ite] using h

theorem raw_shift (z : ZMod m → ℝ) (a k : ZMod m) :
    raw (fun d => z (a+d)) k = wave a k * raw z k := by
  rw [raw, raw, Finset.mul_sum]
  refine Fintype.sum_equiv (Equiv.addLeft a) _ _ fun d => ?_
  change conj (wave d k) * (z (a+d) : ℂ) = wave a k * (conj (wave (a+d) k) * (z (a+d) : ℂ))
  rw [wave, wave, wave, ← AddChar.map_neg_eq_conj, ← AddChar.map_neg_eq_conj,
    ← mul_assoc, ← AddChar.map_add_eq_mul, add_mul, neg_add, add_neg_cancel_left]

theorem raw_parseval (z v : ZMod m → ℝ) :
    (∑ k, raw z k * conj (raw v k)) = (m : ℂ) * ∑ a, (z a : ℂ) * (v a : ℂ) := by
  simp only [raw, map_sum, map_mul, starRingEnd_self_apply, Complex.conj_ofReal,
    Finset.sum_mul, Finset.mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_comm]
  calc
    _ = ∑ b, (∑ k, wave a k * conj (wave b k)) * (z b : ℂ) * (v a : ℂ) := by
      simp only [Finset.sum_mul]
      refine sum_congr rfl fun b _ => sum_congr rfl fun k _ => ?_
      ring
    _ = _ := by
      simp [wave_orthogonal, ite_mul, mul_assoc]

/-- Real autocorrelation at two arbitrary offsets. -/
theorem autocorrelation (z : ZMod m → ℝ) (a b : ZMod m) :
    (∑ d, z (a+d) * z (b+d)) = ∑ k, power z k *
      ((wave a k).re * (wave b k).re + (wave a k).im * (wave b k).im) := by
  have hc (k : ZMod m) :
      raw (fun d => z (a+d)) k * conj (raw (fun d => z (b+d)) k) =
        (Complex.normSq (raw z k) : ℂ) * (wave a k * conj (wave b k)) := by
    rw [raw_shift, raw_shift, map_mul, ← Complex.mul_conj]
    ring
  have hp := raw_parseval (fun d => z (a+d)) (fun d => z (b+d))
  simp only [hc] at hp
  have hr := congrArg Complex.re hp
  simp only [Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.natCast_re, Complex.natCast_im, Complex.conj_re, Complex.conj_im, mul_neg,
    sub_neg_eq_add, zero_mul, sub_zero] at hr
  have hm : (m : ℝ) ≠ 0 := NeZero.ne _
  apply mul_left_cancel₀ hm
  rw [← hr, Finset.mul_sum]
  refine sum_congr rfl fun k _ => ?_
  unfold power
  field_simp

section Matrix

variable [Fintype ι]

def cosine (t : ι → ZMod m) (k : ZMod m) (i : ι) := (wave (t i) k).re
def sine   (t : ι → ZMod m) (k : ZMod m) (i : ι) := (wave (t i) k).im

def response (A : Mat ι) (t : ι → ZMod m) (k : ZMod m) :=
  q A (cosine t k) + q A (sine t k)

/-- The raw translates identity for every real matrix A. Positivity is
needed only when enlarging a subset of translates to the whole group. -/
theorem shift_parseval (A : Mat ι) (t : ι → ZMod m) (z : ZMod m → ℝ) :
    (∑ d, q A (fun i => z (t i + d))) = ∑ k, power z k * response A t k := by
  have expand (x : ι → ℝ) : q A x = ∑ i, ∑ j, A i j * (x i * x j) := by
    simp only [q, dotProduct, mulVec, Finset.mul_sum]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    ring
  simp only [response, expand, ← sum_add_distrib, Finset.mul_sum]
  rw [sum_comm, sum_comm (f := fun k i => ∑ j, power z k *
    (A i j * (cosine t k i * cosine t k j) + A i j * (sine t k i * sine t k j)))]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm, sum_comm (f := fun k j => power z k *
    (A i j * (cosine t k i * cosine t k j) + A i j * (sine t k i * sine t k j)))]
  refine sum_congr rfl fun j _ => ?_
  rw [← Finset.mul_sum, autocorrelation, Finset.mul_sum]
  refine sum_congr rfl fun k _ => ?_
  unfold cosine sine
  ring

theorem sum_response {t : ι → ZMod m} (ht : Function.Injective t) (A : Mat ι) :
    (∑ k, response A t k) = (m : ℝ) * trace A := by
  classical
  have hh (i j : ι) : (∑ k, (cosine t k i * cosine t k j + sine t k i * sine t k j)) =
      if i = j then (m : ℝ) else 0 := by
    simpa only [cosine, sine, ht.eq_iff] using wave_orthogonal_real (t i) (t j)
  have expand (k : ZMod m) : response A t k =
      ∑ i, ∑ j, A i j * (cosine t k i * cosine t k j + sine t k i * sine t k j) := by
    simp only [response, q, dotProduct, mulVec, Finset.mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    ring
  simp only [expand, Matrix.trace, diag_apply, Finset.mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  simp only [← Finset.mul_sum, hh]
  simp [mul_ite, mul_comm]

theorem response_nonneg {A : Mat ι} (hA : A.PosSemidef) (t : ι → ZMod m) (k : ZMod m) :
    0 ≤ response A t k := add_nonneg (q_nonneg hA _) (q_nonneg hA _)

theorem response_one [DecidableEq ι] (t : ι → ZMod m) (k : ZMod m) :
    response 1 t k = (Fintype.card ι : ℝ) := by
  simp only [response, q_one, ← sum_add_distrib, cosine, sine, wave_unit]
  simp

/-- One list of weights determined by P and J works for all tests and all
subordinate restricted projectors. -/
def weight (J P : Mat ι) (t : ι → ZMod m) (k : ZMod m) :=
  response (pair J P) t k / (2 * (m : ℝ))

theorem weight_nonneg {P : Mat ι} (J : Mat ι) (hP : P.PosSemidef)
    (t : ι → ZMod m) (k : ZMod m) : 0 ≤ weight J P t k :=
  div_nonneg (response_nonneg (pair_psd J hP) _ _) (by positivity)

theorem sum_weight [DecidableEq ι] {J : Mat ι} (hJ : Jᵀ * J = 1)
    (P : Mat ι) {t : ι → ZMod m} (ht : Function.Injective t) :
    (∑ k, weight J P t k) = trace P := by
  simp only [weight, ← Finset.sum_div, sum_response ht, pair_trace hJ]
  have hm : (m : ℝ) ≠ 0 := NeZero.ne _
  field_simp

theorem weight_le [DecidableEq ι] {J P : Mat ι} (hJ : Jᵀ * J = 1)
    (hP : (1 - P).PosSemidef) (t : ι → ZMod m) (k : ZMod m) :
    weight J P t k ≤ (Fintype.card ι : ℝ) / (m : ℝ) := by
  have hm : 0 < (m : ℝ) := Nat.cast_pos.mpr (NeZero.pos m)
  rw [weight, ← response_one t k, div_le_div_iff₀ (by positivity) hm]
  have h : response (pair J P) t k ≤ 2 * response 1 t k := by
    unfold response
    linarith [pair_le_two hJ hP (cosine t k), pair_le_two hJ hP (sine t k)]
  linarith [mul_le_mul_of_nonneg_right h hm.le]

end Matrix
end Opposed
end

-- Energy.lean

/-!
# Common Fourier weights and the largest-r energy estimate

Research directed by Sepehr Karimi. Mathematical argument and Lean by OpenAI
Codex (GPT-6.3 Astra). We allow any padding length m ≥ 6n and then specialize
to m = 8n = 4N. Here the reserve chart starts at 0.
-/

set_option autoImplicit false

noncomputable section
namespace Opposed
open Finset Matrix

variable {n m r : ℕ} {ι : Type}

section Largest

variable [Fintype ι]

/-- Sum of the r largest values for a nonnegative list, defined as the maximum
over subsets with at most r elements. -/
def largest (r : ℕ) (p : ι → ℝ) : ℝ :=
  (univ.powerset.filter fun E : Finset ι => E.card ≤ r).sup'
    ⟨∅, by simp⟩ (fun E => ∑ k ∈ E, p k)

theorem largest_le (r : ℕ) (p : ι → ℝ) (C : ℝ)
    (h : ∀ E : Finset ι, E.card ≤ r → (∑ k ∈ E, p k) ≤ C) : largest r p ≤ C := by
  unfold largest
  exact sup'_le _ _ fun E hE => h E (mem_filter.mp hE).2

theorem sum_le_largest (r : ℕ) (p : ι → ℝ) {E : Finset ι} (h : E.card ≤ r) :
    (∑ k ∈ E, p k) ≤ largest r p := by
  unfold largest
  exact le_sup' (fun E => ∑ k ∈ E, p k) (mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _), h⟩)

/-- A fractional allocation of total mass at most r and individual weights
at most one is dominated by some r-element subset. -/
theorem weighted_le_largest [DecidableEq ι] (p w : ι → ℝ) (hp : ∀ k, 0 ≤ p k)
    (hw : ∀ k, 0 ≤ w k) (hw' : ∀ k, w k ≤ 1) (hr : 0 < r) (hr' : r ≤ Fintype.card ι)
    (hs : ∑ k, w k ≤ (r : ℝ)) : ∑ k, w k * p k ≤ largest r p := by
  have hne : (univ.powersetCard r : Finset (Finset ι)).Nonempty := by
    obtain ⟨E, hE⟩ := exists_subset_card_eq (s := (univ : Finset ι)) (n := r) (by simpa)
    exact ⟨E, mem_powersetCard.mpr hE⟩
  obtain ⟨E, hE, hmax⟩ := (univ.powersetCard r).exists_max_image (fun S => ∑ k ∈ S, p k) hne
  have hcard := (mem_powersetCard.mp hE).2
  obtain ⟨a, ha, hmin⟩ := E.exists_min_image p (card_pos.mp (hcard.symm ▸ hr))
  have hout (b : ι) (hb : b ∉ E) : p b ≤ p a := by
    have hb' : b ∉ E.erase a := fun h => hb (erase_subset _ _ h)
    have hh := hmax (insert b (E.erase a)) (mem_powersetCard.mpr
      ⟨subset_univ _, by rw [card_insert_of_notMem hb', card_erase_of_mem ha, hcard]; omega⟩)
    rw [sum_insert hb', ← add_sum_erase E p ha] at hh
    exact le_of_add_le_add_right hh
  have hex : ∑ k, w k * (p k - p a) ≤ ∑ k ∈ E, (p k - p a) := by
    rw [← sum_add_sum_compl E]
    apply add_le_of_le_of_nonpos
    · refine sum_le_sum fun k hk => ?_
      exact mul_le_of_le_one_left (sub_nonneg.mpr (hmin k hk)) (hw' k)
    · refine sum_nonpos fun k hk => ?_
      exact mul_nonpos_of_nonneg_of_nonpos (hw k) (sub_nonpos.mpr (hout k (mem_compl.mp hk)))
  simp only [mul_sub, sum_sub_distrib, ← Finset.sum_mul, sum_const, hcard, nsmul_eq_mul] at hex
  exact le_trans (by linarith [mul_le_mul_of_nonneg_right hs (hp a)])
    (sum_le_largest r p hcard.le)

end Largest

section Cyclic

/-- Zero-extension in the reserve chart, padded at the right endpoint. -/
def pad (z : Site n → ℝ) (j : ZMod m) : ℝ :=
  if h : j.val < 6 * n then z ⟨j.val, h⟩ else 0

def positions (n m : ℕ) (i : Core n) : ZMod m := (i.val : ZMod m)

def dplus (m : ℕ) (s : Fin n) : ZMod m := ((3 * n + s.val : ℕ) : ZMod m)
def dminus (m : ℕ) (s : Fin n) : ZMod m := ((n - s.val : ℕ) : ZMod m)

theorem pad_apply (hm : 6 * n ≤ m) (z : Site n → ℝ) (j : Site n) :
    pad z (j.val : ZMod m) = z j := by
  simp only [pad, ZMod.val_natCast_of_lt (lt_of_lt_of_le j.isLt hm)]
  simp [j.isLt]

theorem positions_inj (hm : 6 * n ≤ m) : Function.Injective (positions n m) := by
  intro i j h
  have he := congrArg ZMod.val h
  simp only [positions, ZMod.val_natCast_of_lt (show i.val < m by omega),
    ZMod.val_natCast_of_lt (show j.val < m by omega)] at he
  exact Fin.ext he

theorem dplus_val (hm : 6 * n ≤ m) (s : Fin n) :
    (dplus m s).val = 3 * n + s.val :=
  ZMod.val_natCast_of_lt (by omega)

theorem dminus_val (hm : 6 * n ≤ m) (s : Fin n) :
    (dminus m s).val = n - s.val :=
  ZMod.val_natCast_of_lt (by omega)

theorem dplus_inj (hm : 6 * n ≤ m) : Function.Injective (dplus (n := n) m) := by
  intro s t h
  have he := congrArg ZMod.val h
  rw [dplus_val hm, dplus_val hm] at he
  exact Fin.ext (by omega)

theorem dminus_inj (hm : 6 * n ≤ m) : Function.Injective (dminus (n := n) m) := by
  intro s t h
  have he := congrArg ZMod.val h
  rw [dminus_val hm, dminus_val hm] at he
  exact Fin.ext (by omega)

theorem dseparated (hm : 6 * n ≤ m) (s t : Fin n) : dplus m s ≠ dminus m t := by
  intro h
  have he := congrArg ZMod.val h
  rw [dplus_val hm, dminus_val hm] at he
  omega

theorem translate_plus (hm : 6 * n ≤ m) (z : Site n → ℝ) (s : Fin n) :
    (fun i => pad z (positions n m i + dplus m s)) = z ∘ plus s := by
  funext i
  have h := pad_apply hm z (plus s i)
  simpa only [positions, plus, dplus, Nat.cast_add, Function.comp_apply,
    add_comm (i.val : ZMod m)] using h

theorem translate_minus (hm : 6 * n ≤ m) (z : Site n → ℝ) (s : Fin n) :
    (fun i => pad z (positions n m i + dminus m s)) = z ∘ minus s := by
  funext i
  have h := pad_apply hm z (minus s i)
  simpa only [positions, minus, dminus, Nat.cast_add, Function.comp_apply,
    add_comm (i.val : ZMod m)] using h

variable [NeZero m]

/-- All shifts in the two orientations are distinct modulo m. Enlarging the
sum to every cyclic translate therefore incurs no multiplicity factor. -/
theorem full_shifts (hm : 6 * n ≤ m) {A : Mat (Core n)} (hA : A.PosSemidef)
    (z : Site n → ℝ) :
    (∑ s : Fin n, (q A (z ∘ plus s) + q A (z ∘ minus s))) ≤
      ∑ k : ZMod m, power (pad z) k * response A (positions n m) k := by
  have h := sum_two_le (dplus_inj hm) (dminus_inj hm) (dseparated hm)
    (fun d => q A (fun i => pad z (positions n m i + d))) (fun _ => q_nonneg hA _)
  simp only [translate_plus hm, translate_minus hm, ← sum_add_distrib, shift_parseval] at h
  exact h

/-- The general envelope with its padding factor m/n = 2m/N. -/
theorem reserve_weighted (hm : 6 * n ≤ m) (J : Mat (Core n)) {P : Mat (Core n)}
    (hP : P.PosSemidef) {Q : Fin n → Mat (Core n)} (h : ∀ s, (P - Q s).PosSemidef)
    (z : Site n → ℝ) :
    q (reserve J Q) z ≤ (m : ℝ) / n *
      ∑ k : ZMod m, weight J P (positions n m) k * power (pad z) k := by
  rw [reserve, q_smul, q_sum]
  calc
    _ ≤ (n : ℝ)⁻¹ * ∑ s, (q (pair J P) (z ∘ plus s) +
          q (pair J P) (z ∘ minus s)) / 2 :=
      mul_le_mul_of_nonneg_left
        (sum_le_sum fun s _ => q_block_le s J hP (h s) z) (by positivity)
    _ ≤ (n : ℝ)⁻¹ * ((∑ k : ZMod m, power (pad z) k * response (pair J P) (positions n m) k) / 2) := by
      rw [← Finset.sum_div]
      exact mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right (full_shifts hm (pair_psd J hP) z) (by positivity)) (by positivity)
    _ = _ := by
      rw [Finset.sum_div, Finset.mul_sum, Finset.mul_sum]
      refine sum_congr rfl fun k _ => ?_
      have hm' : (m : ℝ) ≠ 0 := NeZero.ne _
      unfold weight
      rw [div_eq_mul_inv (m : ℝ)]
      field_simp

end Cyclic

section Standard

variable [NeZero n]

/-- The squared quantity Pᵣ(z) from the paper, with unitary Fourier transform
on 8n = 4N points. -/
def topEnergy (r : ℕ) (z : Site n → ℝ) := largest r (power (m := 8 * n) (pad z))

theorem reserve_weighted_eight (J : Mat (Core n)) {P : Mat (Core n)}
    (hP : P.PosSemidef) {Q : Fin n → Mat (Core n)} (h : ∀ s, (P - Q s).PosSemidef)
    (z : Site n → ℝ) :
    q (reserve J Q) z ≤ 8 *
      ∑ k : ZMod (8*n), weight J P (positions n (8*n)) k * power (pad z) k := by
  have h8 : (((8 * n : ℕ) : ℝ) / n) = 8 := by
    have hn : (n : ℝ) ≠ 0 := NeZero.ne _
    push_cast
    field_simp
  have hh := reserve_weighted (m := 8*n) (by omega) J hP h z
  rw [h8] at hh
  exact hh

theorem common_weights {J P : Mat (Core n)} (hJ : Jᵀ * J = 1)
    (hP : P.PosSemidef) (hP' : (1 - P).PosSemidef) :
    ∃ w : ZMod (8*n) → ℝ, (∀ k, 0 ≤ w k ∧ w k ≤ 1/4) ∧
      (∑ k, w k) = trace P ∧
      ∀ Q : Fin n → Mat (Core n), (∀ s, (P - Q s).PosSemidef) →
        ∀ z, q (reserve J Q) z ≤ 8 * ∑ k, w k * power (pad z) k := by
  refine ⟨weight J P (positions n (8*n)), fun k => ⟨weight_nonneg J hP _ _, ?_⟩,
    sum_weight hJ P (positions_inj (by omega)), fun _ h => reserve_weighted_eight J hP h⟩
  refine (weight_le hJ hP' _ k).trans ?_
  rw [Fintype.card_fin]
  have hn : 0 < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  push_cast
  exact le_of_eq (by field_simp; ring)

/-- One and the same reserve obeys the Fourier tests for all z. -/
theorem reserve_fourier {J P : Mat (Core n)} (hJ : Jᵀ * J = 1)
    (hP : P.PosSemidef) (hP' : (1 - P).PosSemidef)
    {Q : Fin n → Mat (Core n)} (h : ∀ s, (P - Q s).PosSemidef)
    (hr : 0 < r) (hr' : r ≤ 8*n) (htr : trace P ≤ (r : ℝ)) (z : Site n → ℝ) :
    q (reserve J Q) z ≤ 8 * topEnergy r z := by
  obtain ⟨w, hw, hw', hbound⟩ := common_weights hJ hP hP'
  refine (hbound Q h z).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  exact weighted_le_largest _ w (power_nonneg _) (fun k => (hw k).1)
    (fun k => (hw k).2.trans (by norm_num)) hr (by rwa [ZMod.card]) (hw'.le.trans htr)

end Standard
end Opposed
end

-- Projections.lean

/-!
# Orthogonal projections onto the two simultaneous inverse images

Research directed by Sepehr Karimi. Mathematical argument and Lean by OpenAI
Codex (GPT-6.3 Astra). The reserve space can be any linear subspace. Each of
its two pullbacks costs at most its codimension.
-/

set_option autoImplicit false

noncomputable section
namespace Opposed
open Finset Matrix Module

variable {ι κ τ : Type} {n : ℕ}

abbrev Vec (ι : Type) := EuclideanSpace ℝ ι
abbrev Space (ι : Type) := Submodule ℝ (Vec ι)

section Geometry

variable [Fintype ι] [Fintype κ]

def codim (V : Space ι) : ℕ := finrank ℝ (Vec ι ⧸ V)

theorem codim_add (V : Space ι) :
    codim V + finrank ℝ V = finrank ℝ (Vec ι) := V.finrank_quotient_add_finrank

theorem codim_comap (V : Space κ) (f : Vec ι →ₗ[ℝ] Vec κ) :
    codim (V.comap f) ≤ codim V := by
  have h := (V.mkQ.comp f).finrank_range_add_finrank_ker
  rw [LinearMap.ker_comp, Submodule.ker_mkQ] at h
  have hr : finrank ℝ (V.mkQ.comp f).range ≤ codim V := (V.mkQ.comp f).range.finrank_le
  have hc := codim_add (V.comap f)
  omega

theorem cost_intersection (U W : Space ι) :
    finrank ℝ U ≤ finrank ℝ (U ⊓ W : Space ι) + codim W := by
  have h := Submodule.finrank_sup_add_finrank_inf_eq U W
  have h' := (U ⊔ W : Space ι).finrank_le
  have hc := codim_add W
  omega

theorem cost_pullback (U : Space ι) (V : Space κ) (f : Vec ι →ₗ[ℝ] Vec κ) :
    finrank ℝ U ≤ finrank ℝ (U ⊓ V.comap f : Space ι) + codim V :=
  (cost_intersection U (V.comap f)).trans (Nat.add_le_add_left (codim_comap V f) _)

end Geometry

section Projectors

variable [Fintype ι] [DecidableEq ι]

/-- Matrix of the Euclidean orthogonal projector. -/
def proj (U : Space ι) : Mat ι := Matrix.toEuclideanLin.symm U.starProjection.toLinearMap

theorem lin_apply (A : Matrix κ ι ℝ) (x : Vec ι) :
    A.toEuclideanLin x = WithLp.toLp 2 (A *ᵥ x.ofLp) := rfl

theorem apply_product [Fintype κ] [DecidableEq κ] (A : Matrix τ κ ℝ) (B : Matrix κ ι ℝ)
    (x : Vec ι) : (A * B).toEuclideanLin x = A.toEuclideanLin (B.toEuclideanLin x) := by
  simp only [lin_apply, Matrix.mulVec_mulVec]

theorem proj_lin (U : Space ι) : (proj U).toEuclideanLin = U.starProjection.toLinearMap :=
  Matrix.toEuclideanLin.apply_symm_apply _

theorem proj_apply (U : Space ι) (x : Vec ι) :
    (proj U).toEuclideanLin x = U.starProjection x := by rw [proj_lin]; rfl

theorem proj_mem (U : Space ι) (x : Vec ι) : (proj U).toEuclideanLin x ∈ U := by
  rw [proj_apply]
  exact U.starProjection_apply_mem x

theorem proj_of_mem {U : Space ι} {x : Vec ι} (h : x ∈ U) : (proj U).toEuclideanLin x = x := by
  rw [proj_apply]
  exact Submodule.starProjection_eq_self_iff.mpr h

theorem proj_transpose (U : Space ι) : (proj U)ᵀ = proj U := by
  apply Matrix.toEuclideanLin.injective
  rw [← conjTranspose_eq_transpose_of_trivial, toEuclideanLin_conjTranspose_eq_adjoint,
    proj_lin]
  exact U.starProjection_isSymmetric.adjoint_eq

theorem proj_mul_of_le {U V : Space ι} (h : U ≤ V) : proj V * proj U = proj U := by
  apply Matrix.toEuclideanLin.injective
  ext1 x
  rw [apply_product, proj_of_mem (h (proj_mem U x))]

theorem mul_proj_of_le {U V : Space ι} (h : U ≤ V) : proj U * proj V = proj U := by
  have he := congrArg Matrix.transpose (proj_mul_of_le h)
  rwa [Matrix.transpose_mul, proj_transpose, proj_transpose] at he

theorem proj_mul (U : Space ι) : proj U * proj U = proj U := proj_mul_of_le le_rfl

theorem proj_trace (U : Space ι) : trace (proj U) = (finrank ℝ U : ℝ) := by
  have hp : LinearMap.IsProj U (proj U).toEuclideanLin :=
    ⟨proj_mem U, fun _ h => proj_of_mem h⟩
  have h := hp.trace
  rw [LinearMap.trace_eq_matrix_trace ℝ (EuclideanSpace.basisFun ι ℝ).toBasis,
    toEuclideanLin_eq_toLin_orthonormal, LinearMap.toMatrix_toLin] at h
  exact h

omit [DecidableEq ι] in
theorem psd_of_square {A : Mat ι} (h : Aᵀ * A = A) : A.PosSemidef := by
  have hh := posSemidef_conjTranspose_mul_self A
  rwa [conjTranspose_eq_transpose_of_trivial, h] at hh

theorem proj_psd (U : Space ι) : (proj U).PosSemidef :=
  psd_of_square (by rw [proj_transpose, proj_mul])

theorem proj_le_one (U : Space ι) : (1 - proj U).PosSemidef := by
  apply psd_of_square
  rw [transpose_sub, transpose_one, proj_transpose, Matrix.sub_mul, Matrix.one_mul,
    Matrix.mul_sub, Matrix.mul_one, proj_mul, sub_self, sub_zero]

theorem proj_mono {U V : Space ι} (h : U ≤ V) : (proj V - proj U).PosSemidef := by
  apply psd_of_square
  rw [transpose_sub, proj_transpose, proj_transpose, Matrix.sub_mul, Matrix.mul_sub,
    Matrix.mul_sub, proj_mul, proj_mul, proj_mul_of_le h, mul_proj_of_le h, sub_self, sub_zero]

theorem col_proj_mem (U : Space ι) (i : ι) : WithLp.toLp 2 ((proj U).col i) ∈ U := by
  have h := proj_mem U (WithLp.toLp 2 (Pi.single i 1))
  rwa [lin_apply, WithLp.ofLp_toLp, mulVec_single_one] at h

omit [DecidableEq ι] in
theorem trace_columns (H P : Mat ι) :
    trace (Pᵀ * H * P) = ∑ i, q H (P.col i) := by
  rw [Matrix.mul_assoc]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, transpose_apply, q, Matrix.mulVec,
    dotProduct, Matrix.col_apply]

/-- Trace against a projector is a sum of quadratic forms on its columns. -/
theorem trace_proj_columns (H : Mat ι) (U : Space ι) :
    trace (H * proj U) = ∑ i, q H ((proj U).col i) := by
  rw [← trace_columns, proj_transpose, trace_mul_cycle, proj_mul, trace_mul_comm]

theorem trace_proj_le {H K : Mat ι} (U : Space ι)
    (h : ∀ x : Vec ι, x ∈ U → q H x.ofLp ≤ q K x.ofLp) :
    trace (H * proj U) ≤ trace (K * proj U) := by
  rw [trace_proj_columns, trace_proj_columns]
  exact sum_le_sum fun i _ => h _ (col_proj_mem U i)

theorem trace_proj_lower {H : Mat ι} {L : ℝ} (U : Space ι)
    (h : ∀ x : Vec ι, x ∈ U → L * q 1 x.ofLp ≤ q H x.ofLp) :
    L * (finrank ℝ U : ℝ) ≤ trace (H * proj U) := by
  have ht := trace_proj_le (H := L • 1) (K := H) U (by simpa only [q_smul])
  rwa [Matrix.smul_mul, Matrix.one_mul, trace_smul, smul_eq_mul, proj_trace] at ht

theorem trace_proj_upper {H : Mat ι} {L : ℝ} (U : Space ι)
    (h : ∀ x : Vec ι, x ∈ U → q H x.ofLp ≤ L * q 1 x.ofLp) :
    trace (H * proj U) ≤ L * (finrank ℝ U : ℝ) := by
  have ht := trace_proj_le (H := H) (K := L • 1) U (by simpa only [q_smul])
  rwa [Matrix.smul_mul, Matrix.one_mul, trace_smul, smul_eq_mul, proj_trace] at ht

end Projectors

/-- Subspace for a single shift, satisfying both reserve constraints. -/
def cut (U : Space (Core n)) (V : Space (Site n)) (J : Mat (Core n)) (s : Fin n) :
    Space (Core n) :=
  (U ⊓ V.comap (F s).toEuclideanLin) ⊓ V.comap (G s J).toEuclideanLin

theorem cut_le (U : Space (Core n)) (V : Space (Site n)) (J : Mat (Core n)) (s : Fin n) :
    cut U V J s ≤ U := inf_le_left.trans inf_le_left

theorem cut_cost (U : Space (Core n)) (V : Space (Site n)) (J : Mat (Core n)) (s : Fin n) :
    finrank ℝ U ≤ finrank ℝ (cut U V J s) + 2 * codim V := by
  have h1 := cost_pullback U V (F s).toEuclideanLin
  have h2 := cost_pullback (U ⊓ V.comap (F s).toEuclideanLin) V (G s J).toEuclideanLin
  unfold cut
  omega

def restricted (U : Space (Core n)) (V : Space (Site n)) (J : Mat (Core n)) (s : Fin n) :=
  proj (cut U V J s)

theorem restricted_le (U : Space (Core n)) (V : Space (Site n)) (J : Mat (Core n)) (s : Fin n) :
    (proj U - restricted U V J s).PosSemidef := proj_mono (cut_le U V J s)

theorem block_mem (U : Space (Core n)) (V : Space (Site n)) (J : Mat (Core n))
    (s : Fin n) (x : Vec (Site n)) :
    (block s J (restricted U V J s)).toEuclideanLin x ∈ V := by
  rw [block, restricted, map_add, LinearMap.add_apply]
  simp only [apply_product]
  exact V.add_mem (proj_mem (cut U V J s) ((F s)ᵀ.toEuclideanLin x)).1.2
    (proj_mem (cut U V J s) ((G s J)ᵀ.toEuclideanLin x)).2

/-- The range condition is preserved under averaging. -/
theorem reserve_mem (U : Space (Core n)) (V : Space (Site n)) (J : Mat (Core n))
    (x : Vec (Site n)) : (reserve J (restricted U V J)).toEuclideanLin x ∈ V := by
  rw [reserve, map_smul, LinearMap.smul_apply, map_sum, LinearMap.sum_apply]
  exact V.smul_mem _ (V.sum_mem fun s _ => block_mem U V J s x)

end Opposed
end

-- Majority.lean

/-!
# A majority-sign subspace pays the reserve cost

Research directed by Sepehr Karimi. Mathematical argument and Lean by OpenAI
Codex (GPT-6.3 Astra). This proof bypasses comparison of the positive and
negative spectral sums. Pull the positive subspace back through J when it is
larger, then test the defect on the actual cut projector.
-/

set_option autoImplicit false

noncomputable section
namespace Opposed
open Finset Matrix Module

variable {ι : Type} {n r : ℕ}

section Transport

variable [Fintype ι] [DecidableEq ι]

theorem orthogonal_comap_rank {J : Mat ι} (hJ : Jᵀ * J = 1) (U : Space ι) :
    finrank ℝ (U.comap J.toEuclideanLin) = finrank ℝ U := by
  have hj : J * Jᵀ = 1 := mul_eq_one_comm.mp hJ
  have hh : (U.comap J.toEuclideanLin).comap Jᵀ.toEuclideanLin = U := by
    ext x
    simp only [Submodule.mem_comap, lin_apply, mulVec_mulVec, hj, one_mulVec,
      WithLp.toLp_ofLp]
  have h1 := codim_comap U J.toEuclideanLin
  have h2 := codim_comap (U.comap J.toEuclideanLin) Jᵀ.toEuclideanLin
  rw [hh] at h2
  have h3 := codim_add U
  have h4 := codim_add (U.comap J.toEuclideanLin)
  rw [le_antisymm h1 h2] at h4
  exact Nat.add_left_cancel (h4.trans h3.symm)

theorem q_conjugate (J H : Mat ι) (x : Vec ι) :
    q (Jᵀ * H * J) x.ofLp = q H (J.toEuclideanLin x).ofLp := by
  simpa only [transpose_transpose, lin_apply, WithLp.ofLp_toLp] using q_pull H Jᵀ x.ofLp

theorem q_orthogonal {J : Mat ι} (hJ : Jᵀ * J = 1) (x : Vec ι) :
    q 1 (J.toEuclideanLin x).ofLp = q 1 x.ofLp := by
  rw [← q_conjugate, Matrix.mul_one, hJ]

/-- A large subspace of one sign is enough. Its sign does not need to be
prescribed in advance. -/
def Majority (H : Mat ι) (r : ℕ) (L : ℝ) : Prop :=
  ∃ U : Space ι, r ≤ 2 * finrank ℝ U ∧ finrank ℝ U ≤ r ∧
    ((∀ x : Vec ι, x ∈ U → q H x.ofLp ≤ -L * q 1 x.ofLp) ∨
     (∀ x : Vec ι, x ∈ U → L * q 1 x.ofLp ≤ q H x.ofLp))

/-- Pulling back the positive subspace turns it into a negative trace bound
up to the cost of one tested defect. This works simultaneously for every cut. -/
theorem majority_transport {J H : Mat ι} {L E : ℝ} (hJ : Jᵀ * J = 1)
    (hE : 0 ≤ E) (h : ∀ W : Space ι, |trace (defect J H * proj W)| ≤ E)
    (hm : Majority H r L) :
    ∃ U : Space ι, r ≤ 2 * finrank ℝ U ∧ finrank ℝ U ≤ r ∧
      ∀ W : Space ι, W ≤ U → trace (H * proj W) ≤ -L * (finrank ℝ W : ℝ) + E := by
  obtain ⟨A, ha, hb, hsign⟩ := hm
  rcases hsign with hneg | hpos
  · refine ⟨A, ha, hb, fun W hw => ?_⟩
    exact (trace_proj_upper W (fun x hx => hneg x (hw hx))).trans (le_add_of_nonneg_right hE)
  · refine ⟨A.comap J.toEuclideanLin, by rwa [orthogonal_comap_rank hJ],
        by rwa [orthogonal_comap_rank hJ], fun W hw => ?_⟩
    have hp : L * (finrank ℝ W : ℝ) ≤ trace (Jᵀ * H * J * proj W) := by
      refine trace_proj_lower W fun x hx => ?_
      have hh := hpos (J.toEuclideanLin x) (hw hx)
      rwa [q_orthogonal hJ, ← q_conjugate] at hh
    have hd := (abs_le.mp (h W)).2
    rw [defect, Matrix.add_mul, trace_add] at hd
    linarith

end Transport

/-- Tested form of the sign-symmetry hypothesis. This is the only input
required from the anticommutator estimate. -/
def DefectBound (J : Mat (Core n)) (c : ℕ → ℝ) (E : ℝ) : Prop :=
  ∀ (a : ℕ) (W : Space (Core n)), |trace (defect J (hankel (2 * n) c a) * proj W)| ≤ E

section Reserve

variable [NeZero n]

/-- For every admissible padding length, the weights may depend on the
padding and the covariance but are fixed simultaneously for all real tests. -/
def Envelope (r : ℕ) (C : Mat (Site n)) : Prop :=
  ∀ (m : ℕ) [NeZero m], 6*n ≤ m →
    ∃ w : ZMod m → ℝ, (∀ k, 0 ≤ w k ∧ w k ≤ 2 * (n : ℝ) / m) ∧
      (∑ k, w k) ≤ r ∧
      ∀ z, q C z ≤ (m : ℝ) / n * ∑ k, w k * power (pad z) k

omit [NeZero n] in
theorem restricted_envelope {J : Mat (Core n)} (hJ : Jᵀ * J = 1)
    (U : Space (Core n)) (V : Space (Site n)) (hU : finrank ℝ U ≤ r) :
    Envelope r (reserve J (restricted U V J)) := by
  intro m _ hm
  refine ⟨weight J (proj U) (positions n m),
    fun k => ⟨weight_nonneg J (proj_psd U) _ k, ?_⟩, ?_,
    reserve_weighted hm J (proj_psd U) (restricted_le U V J)⟩
  · simpa only [Fintype.card_fin, Nat.cast_mul, Nat.cast_ofNat] using
      weight_le hJ (proj_le_one U) (positions n m) k
  · rw [sum_weight hJ _ (positions_inj hm), proj_trace]
    exact_mod_cast hU

/-- All reserve constraints, including the stronger half-identity bound.
The trace ceiling, while useful, is not needed in the main paper. -/
structure Admissible (V : Space (Site n)) (r : ℕ) (C : Mat (Site n)) : Prop where
  psd : C.PosSemidef
  half : ((1/2 : ℝ) • 1 - C).PosSemidef
  range : ∀ x : Vec (Site n), C.toEuclideanLin x ∈ V
  diagonal : ∀ b : Site n, C b b ≤ (r : ℝ) / (2 * (n : ℝ))
  tr : trace C ≤ (r : ℝ)
  fourier : ∀ z, q C z ≤ 8 * topEnergy r z
  common : Envelope r C

theorem restricted_admissible {J : Mat (Core n)} (hJ : Jᵀ * J = 1)
    (U : Space (Core n)) (V : Space (Site n)) (hr : 0 < r) (hr' : r ≤ 8*n)
    (hU : finrank ℝ U ≤ r) : Admissible V r (reserve J (restricted U V J)) := by
  have htr : trace (proj U) ≤ (r : ℝ) := by rw [proj_trace]; exact_mod_cast hU
  have hp (s : Fin n) : (restricted U V J s).PosSemidef := proj_psd _
  refine ⟨reserve_psd J hp, reserve_half hJ hp (fun _ => proj_le_one _),
    reserve_mem U V J, fun b => ?_, ?_,
    reserve_fourier hJ (proj_psd U) (proj_le_one U) (restricted_le U V J) hr hr' htr,
    restricted_envelope hJ U V hU⟩
  · exact (diag_reserve hJ (proj_psd U) (restricted_le U V J) b).trans
      (div_le_div_of_nonneg_right htr (by positivity))
  · rw [trace_reserve hJ, inv_mul_le_iff₀ (Nat.cast_pos.mpr (NeZero.pos n))]
    calc
      _ ≤ ∑ _ : Fin n, (r : ℝ) := by
        refine sum_le_sum fun s _ => ?_
        rw [restricted, proj_trace]
        exact_mod_cast (Submodule.finrank_mono (cut_le U V J s)).trans hU
      _ = _ := by simp [nsmul_eq_mul]

/-- Opposite translations, including two simultaneous inverse-image cuts,
the exact codimension cost and the trace gain for an arbitrary fixed dual c. -/
theorem reserve_from_majority (V : Space (Site n)) (c : ℕ → ℝ)
    {J : Mat (Core n)} {L E : ℝ} (hJ : Jᵀ * J = 1)
    (hL : 0 ≤ L) (hE : 0 ≤ E) (hr : 0 < r) (hr' : r ≤ 8*n)
    (hd : DefectBound J c E) (hm : Majority (central n c) r L) :
    ∃ C : Mat (Site n), Admissible V r C ∧
      trace (wide n c * C) ≤ -((r : ℝ) - 4 * codim V) * L / 2 + 2 * E := by
  obtain ⟨U, hu, hu', huT⟩ := majority_transport hJ hE (hd (4*n)) hm
  refine ⟨reserve J (restricted U V J), restricted_admissible hJ U V hr hr' hu', ?_⟩
  have ht (s : Fin n) :
      trace (central n c * restricted U V J s) ≤ -((r : ℝ) - 4 * codim V) * L / 2 + E := by
    have hb : r ≤ 2 * finrank ℝ (cut U V J s) + 4 * codim V := by
      have hc := cut_cost U V J s
      omega
    have hrank : (r : ℝ) ≤ 2 * finrank ℝ (cut U V J s) + 4 * codim V := by exact_mod_cast hb
    refine (huT _ (cut_le U V J s)).trans ?_
    linarith [mul_le_mul_of_nonneg_right hrank hL]
  refine (reserve_trace_bound J (restricted U V J) c E _ (fun s a => hd a (cut U V J s)) ht).trans ?_
  linarith

end Reserve
end Opposed
end

-- Spectral.lean

/-!
# Extracting the majority and the complementary spectral cutoff

Research directed by Sepehr Karimi. Mathematical argument and Lean by OpenAI
Codex (GPT-6.3 Astra). A single subset of eigenvectors gives the two inputs.
-/

set_option autoImplicit false

noncomputable section
namespace Opposed
open Finset Matrix Module

variable {ι κ : Type} {n r : ℕ}

section Eigenbasis

variable [Fintype ι] [DecidableEq ι]

def spectral (U : Mat ι) (v : ι → ℝ) : Mat ι :=
  U * diagonal v * Uᵀ

theorem spectral_basis (H : Mat ι) (hH : H.IsHermitian) :
    ∃ (U : Mat ι) (v : ι → ℝ), Uᵀ * U = 1 ∧ H = spectral U v := by
  refine ⟨hH.eigenvectorUnitary, hH.eigenvalues, ?_, ?_⟩
  · simpa only [Matrix.star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_star_mul_self hH.eigenvectorUnitary
  · have h := hH.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial] at h
    exact h

/-- Restrict columns of the chosen orthogonal basis. -/
def axes (U : Mat ι) (S : Finset ι) : Matrix ι S ℝ :=
  U * shift (fun i : S => i.val)

def band (U : Mat ι) (S : Finset ι) : Space ι :=
  (axes U S).toEuclideanLin.range

theorem axes_isometry {U : Mat ι} (hU : Uᵀ * U = 1) (S : Finset ι) :
    (axes U S)ᵀ * axes U S = 1 := by
  rw [axes, transpose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc _ Uᵀ, hU,
    Matrix.mul_one, isometry_shift (show Function.Injective (fun i : S => i.val) from Subtype.val_injective)]

theorem band_rank {U : Mat ι} (hU : Uᵀ * U = 1) (S : Finset ι) :
    finrank ℝ (band U S) = S.card := by
  have hi : Function.LeftInverse (axes U S)ᵀ.toEuclideanLin (axes U S).toEuclideanLin := by
    intro x
    rw [← apply_product, axes_isometry hU, lin_apply, one_mulVec, WithLp.toLp_ofLp]
  rw [band, LinearMap.finrank_range_of_inj hi.injective, finrank_euclideanSpace,
    Fintype.card_coe]

theorem band_codim_compl {U : Mat ι} (hU : Uᵀ * U = 1) (S : Finset ι) :
    codim (band U Sᶜ) = S.card := by
  have h := codim_add (band U Sᶜ)
  rw [band_rank hU, finrank_euclideanSpace, card_compl] at h
  have hh := card_le_univ S
  omega

theorem spectral_axes {U : Mat ι} (hU : Uᵀ * U = 1) (v : ι → ℝ) (S : Finset ι) :
    spectral U v * axes U S = axes U S * diagonal (fun i : S => v i.val) := by
  have hd : diagonal v * shift (fun i : S => i.val) =
      shift (fun i : S => i.val) * diagonal (fun i : S => v i.val) := by
    ext i j
    rw [diagonal_mul, mul_diagonal]
    simp only [shift, Matrix.of_apply]
    split_ifs with h
    · rw [h, one_mul, mul_one]
    · simp
  rw [spectral, axes, ← Matrix.mul_assoc, Matrix.mul_assoc _ Uᵀ, hU, Matrix.mul_one,
    Matrix.mul_assoc, hd, Matrix.mul_assoc]

theorem spectral_agree {U : Mat ι} (hU : Uᵀ * U = 1)
    {v w : ι → ℝ} {S : Finset ι} (h : ∀ i ∈ S, v i = w i)
    {x : Vec ι} (hx : x ∈ band U S) :
    (spectral U v).toEuclideanLin x = (spectral U w).toEuclideanLin x := by
  obtain ⟨y, rfl⟩ := hx
  change (spectral U v).toEuclideanLin ((axes U S).toEuclideanLin y) =
    (spectral U w).toEuclideanLin ((axes U S).toEuclideanLin y)
  rw [← apply_product, ← apply_product, spectral_axes hU, spectral_axes hU,
    show (fun i : S => v i.val) = (fun i : S => w i.val) from funext (fun i => h _ i.property)]

omit [DecidableEq ι] in
theorem q_rect [Fintype κ] (A : Matrix ι κ ℝ) (H : Mat ι) (x : κ → ℝ) :
    q H (A *ᵥ x) = q (Aᵀ * H * A) x := by
  simpa only [transpose_transpose] using (q_pull H Aᵀ x).symm

theorem q_axes {U : Mat ι} (hU : Uᵀ * U = 1) (v : ι → ℝ)
    (S : Finset ι) (x : Vec S) :
    q (spectral U v) ((axes U S).toEuclideanLin x).ofLp =
      ∑ i : S, v i.val * x.ofLp i ^ 2 := by
  rw [lin_apply, WithLp.ofLp_toLp, q_rect, Matrix.mul_assoc, spectral_axes hU,
    ← Matrix.mul_assoc, axes_isometry hU, Matrix.one_mul]
  simp only [q, dotProduct, Matrix.mulVec, diagonal_apply, ite_mul, zero_mul,
    sum_ite_eq, mem_univ, if_true]
  refine sum_congr rfl fun i _ => ?_
  ring

theorem q_axes_one {U : Mat ι} (hU : Uᵀ * U = 1)
    (S : Finset ι) (x : Vec S) :
    q 1 ((axes U S).toEuclideanLin x).ofLp = ∑ i, x.ofLp i ^ 2 := by
  rw [lin_apply, WithLp.ofLp_toLp, q_rect, Matrix.mul_one, axes_isometry hU, q_one]

/-- One exchange proves the cutoff property, including ties. -/
theorem top_subset (v : ι → ℝ) (hr : 0 < r) (hr' : r ≤ Fintype.card ι) :
    ∃ (S : Finset ι) (L : ℝ), S.card = r ∧ 0 ≤ L ∧
      (∀ i ∈ S, L ≤ |v i|) ∧ (∀ i ∉ S, |v i| ≤ L) := by
  have hne : (univ.powersetCard r : Finset (Finset ι)).Nonempty := by
    obtain ⟨S, hS⟩ := exists_subset_card_eq (s := (univ : Finset ι)) (n := r) (by simpa)
    exact ⟨S, mem_powersetCard.mpr hS⟩
  obtain ⟨S, hS, hmax⟩ := (univ.powersetCard r).exists_max_image (fun T => ∑ k ∈ T, |v k|) hne
  have hcard := (mem_powersetCard.mp hS).2
  obtain ⟨a, ha, hmin⟩ := S.exists_min_image (fun i => |v i|) (card_pos.mp (hcard.symm ▸ hr))
  refine ⟨S, |v a|, hcard, abs_nonneg _, hmin, fun b hb => ?_⟩
  have hb' : b ∉ S.erase a := fun h => hb (erase_subset _ _ h)
  have hh := hmax (insert b (S.erase a)) (mem_powersetCard.mpr
    ⟨subset_univ _, by rw [card_insert_of_notMem hb', card_erase_of_mem ha, hcard]; omega⟩)
  rw [sum_insert hb', ← add_sum_erase S (fun i => |v i|) ha] at hh
  exact le_of_add_le_add_right hh

theorem spectral_majority {U : Mat ι} (hU : Uᵀ * U = 1) (v : ι → ℝ)
    (S : Finset ι) {L : ℝ} (h : ∀ i ∈ S, L ≤ |v i|) : Majority (spectral U v) S.card L := by
  let A := S.filter (fun i => v i ≤ 0)
  let B := S.filter (fun i => ¬ v i ≤ 0)
  have hab : A.card + B.card = S.card := card_filter_add_card_filter_not (fun i => v i ≤ 0)
  by_cases hA : S.card ≤ 2 * A.card
  · refine ⟨band U A, by rwa [band_rank hU], by rw [band_rank hU]; omega, Or.inl ?_⟩
    intro x hx
    obtain ⟨y, rfl⟩ := hx
    change q _ ((axes U A).toEuclideanLin y).ofLp ≤ -L * q 1 ((axes U A).toEuclideanLin y).ofLp
    rw [q_axes hU, q_axes_one hU, Finset.mul_sum]
    refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    obtain ⟨hi, hi'⟩ := mem_filter.mp i.property
    have hh := h i.val hi
    rw [abs_of_nonpos hi'] at hh
    linarith
  · refine ⟨band U B, by rw [band_rank hU]; omega, by rw [band_rank hU]; omega, Or.inr ?_⟩
    intro x hx
    obtain ⟨y, rfl⟩ := hx
    change L * q 1 ((axes U B).toEuclideanLin y).ofLp ≤ q _ ((axes U B).toEuclideanLin y).ofLp
    rw [q_axes hU, q_axes_one hU, Finset.mul_sum]
    refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    obtain ⟨hi, hi'⟩ := mem_filter.mp i.property
    have hh := h i.val hi
    rwa [abs_of_pos (lt_of_not_ge hi')] at hh

/-- The cutoff can be taken at the r-th largest absolute eigenvalue. The
complement has codimension exactly r and agrees with any spectral function
that fixes the interval [-L,L]. -/
theorem spectral_selection (H : Mat ι) (hH : H.IsHermitian)
    (hr : 0 < r) (hr' : r ≤ Fintype.card ι) :
    ∃ (U : Mat ι) (v : ι → ℝ) (S : Finset ι) (L : ℝ),
      Uᵀ * U = 1 ∧ H = spectral U v ∧ S.card = r ∧ 0 ≤ L ∧
      (∀ i ∉ S, |v i| ≤ L) ∧ Majority H r L := by
  obtain ⟨U, v, hU, he⟩ := spectral_basis H hH
  obtain ⟨S, L, hs, hL, hin, hout⟩ := top_subset v hr hr'
  exact ⟨U, v, S, L, hU, he, hs, hL, hout, by rw [he, ← hs]; exact spectral_majority hU v S hin⟩

end Eigenbasis

theorem hankel_hermitian (m : ℕ) (c : ℕ → ℝ) (a : ℕ) : (hankel m c a).IsHermitian := by
  rw [isHermitian_iff_isSymm, Matrix.IsSymm]
  ext i j
  simp [hankel, Nat.add_comm i.val j.val]

end Opposed
end

-- Cosecant.lean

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
end

-- Profile.lean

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
end

-- Testing.lean

/-!
# Testing real matrices against Euclidean contractions

Research directed by Sepehr Karimi. Mathematical argument and Lean by OpenAI
Codex (GPT-6.3 Astra). The trace pairing lets us state every nuclear norm
estimate as an inequality against a single arbitrary contraction.
-/

set_option autoImplicit false

noncomputable section
namespace Opposed
open Finset Matrix

variable {ι κ : Type} [Fintype ι]

def test (A X : Mat ι) : ℝ := trace (A * Xᵀ)

theorem test_sum (A X : Mat ι) : test A X = ∑ i, ∑ j, A i j * X i j := by
  simp only [test, Matrix.trace, diag_apply, Matrix.mul_apply, transpose_apply]

theorem test_transpose (A X : Mat ι) : test Aᵀ X = test A Xᵀ := by
  simp only [test_sum, transpose_apply]
  rw [sum_comm]

theorem test_add (A B X : Mat ι) : test (A+B) X = test A X + test B X := by
  rw [test, test, test, Matrix.add_mul, trace_add]

theorem test_sub (A B X : Mat ι) : test (A-B) X = test A X - test B X := by
  rw [test, test, test, Matrix.sub_mul, trace_sub]

theorem test_smul (c : ℝ) (A X : Mat ι) : test (c • A) X = c * test A X := by
  rw [test, test, Matrix.smul_mul, trace_smul, smul_eq_mul]

theorem test_sum_left (s : Finset κ) (A : κ → Mat ι) (X : Mat ι) :
    test (∑ k ∈ s, A k) X = ∑ k ∈ s, test (A k) X := by
  simp only [test, Matrix.sum_mul, trace_sum]

theorem test_rank_one (x y : ι → ℝ) (X : Mat ι) :
    test (vecMulVec x y) X = x ⬝ᵥ X *ᵥ y := by
  simp only [test_sum, vecMulVec_apply, dotProduct, Matrix.mulVec, Finset.mul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  ring

theorem test_mul_left (A B X : Mat ι) : test (A * B) X = test B (Aᵀ * X) := by
  rw [test, test, transpose_mul, transpose_transpose, ← Matrix.mul_assoc, trace_mul_cycle,
    trace_mul_cycle Xᵀ, Matrix.mul_assoc]

theorem test_mul_right (A B X : Mat ι) : test (A * B) X = test A (X * Bᵀ) := by
  rw [test, test, transpose_mul, transpose_transpose, Matrix.mul_assoc]

variable [DecidableEq ι]

def Contract (X : Mat ι) : Prop := ∀ x, q 1 (X *ᵥ x) ≤ q 1 x

def Thin (A : Mat ι) (E : ℝ) : Prop := ∀ X : Mat ι, Contract X → |test A X| ≤ E

theorem q_one_dot (x : ι → ℝ) : q 1 x = x ⬝ᵥ x := by rw [q, one_mulVec]

theorem dot_bound (x y : ι → ℝ) : |x ⬝ᵥ y| ≤ (q 1 x + q 1 y) / 2 := by
  have h₁ := q_nonneg (A := (1 : Mat ι)) PosSemidef.one (x+y)
  have h₂ := q_nonneg (A := (1 : Mat ι)) PosSemidef.one (x-y)
  simp only [q_one_dot, add_dotProduct, dotProduct_add, sub_dotProduct,
    dotProduct_sub, dotProduct_comm y x] at h₁ h₂ ⊢
  rw [abs_le]
  constructor <;> linarith

theorem Contract.bilinear {X : Mat ι} (hX : Contract X) (x y : ι → ℝ) :
    |x ⬝ᵥ X *ᵥ y| ≤ (q 1 x + q 1 y) / 2 :=
  (dot_bound _ _).trans (by linarith [hX y])

theorem Contract.transpose {X : Mat ι} (hX : Contract X) : Contract Xᵀ := by
  intro z
  have h := (abs_le.mp (hX.bilinear z (Xᵀ *ᵥ z))).2
  rw [dotProduct_mulVec, ← mulVec_transpose, ← q_one_dot] at h
  linarith

theorem Contract.mul {X Y : Mat ι} (hX : Contract X) (hY : Contract Y) : Contract (X * Y) := by
  intro x
  rw [← mulVec_mulVec]
  exact (hX _).trans (hY _)

theorem orthogonal_contract {X : Mat ι} (hX : Xᵀ * X = 1) : Contract X := by
  intro x
  rw [q_rect, Matrix.mul_one, hX]

theorem proj_contract (W : Space ι) : Contract (proj W) := by
  intro x
  rw [q_rect, Matrix.mul_one, proj_transpose, proj_mul]
  exact q_le (proj_le_one W) _

theorem Thin.add {A B : Mat ι} {E F : ℝ} (ha : Thin A E) (hb : Thin B F) :
    Thin (A+B) (E+F) := by
  intro X hX
  rw [test_add]
  exact (abs_add_le _ _).trans (add_le_add (ha X hX) (hb X hX))

theorem Thin.sub {A B : Mat ι} {E F : ℝ} (ha : Thin A E) (hb : Thin B F) :
    Thin (A-B) (E+F) := by
  intro X hX
  rw [test_sub]
  exact (abs_sub _ _).trans (add_le_add (ha X hX) (hb X hX))

theorem Thin.transpose {A : Mat ι} {E : ℝ} (ha : Thin A E) : Thin Aᵀ E := by
  intro X hX
  rw [test_transpose]
  exact ha _ hX.transpose

theorem Thin.smul (c : ℝ) {A : Mat ι} {E : ℝ} (h : Thin A E) : Thin (c • A) (|c| * E) := by
  intro X hX
  rw [test_smul, abs_mul]
  exact mul_le_mul_of_nonneg_left (h X hX) (abs_nonneg c)

theorem Thin.mono {A : Mat ι} {E F : ℝ} (h : Thin A E) (hef : E ≤ F) : Thin A F :=
  fun X hX => (h X hX).trans hef

theorem Thin.sum (s : Finset κ) (A : κ → Mat ι) (E : κ → ℝ) (h : ∀ k ∈ s, Thin (A k) (E k)) :
    Thin (∑ k ∈ s, A k) (∑ k ∈ s, E k) := by
  intro X hX
  rw [test_sum_left]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum (fun k hk => h k hk X hX))

theorem Thin.mul_left {A B : Mat ι} {E : ℝ} (h : Thin B E) (ha : Contract A) : Thin (A * B) E := by
  intro X hX
  rw [test_mul_left]
  exact h _ (ha.transpose.mul hX)

theorem Thin.mul_right {A B : Mat ι} {E : ℝ} (h : Thin A E) (hb : Contract B) : Thin (A * B) E := by
  intro X hX
  rw [test_mul_right]
  exact h _ (hX.mul hb.transpose)

theorem Thin.rank_one (x y : ι → ℝ) : Thin (vecMulVec x y) ((q 1 x + q 1 y) / 2) := by
  intro X hX
  rw [test_rank_one]
  exact hX.bilinear x y

theorem Thin.test_proj {A : Mat ι} {E : ℝ} (h : Thin A E) (W : Space ι) :
    |trace (A * proj W)| ≤ E := by
  have hh := h _ (proj_contract W)
  rwa [test, proj_transpose] at hh

end Opposed
end

-- Rectangles.lean

/-!
# A finite trace estimate for a convex corner

Research directed by Sepehr Karimi. Mathematical argument and Lean by OpenAI
Codex (GPT-6.3 Astra). We use positive mixed differences of a truncated convex
kernel. This proof involves only finite sums and rank-one rectangles.
-/

set_option autoImplicit false

noncomputable section
namespace Opposed
open Finset Matrix

variable {m a b : ℕ} {f : ℕ → ℝ}

def box (m : ℕ) (f : ℕ → ℝ) (u v : ℕ) :=
  if u < m ∧ v < m then f (u+v) else 0

def mixed (m : ℕ) (f : ℕ → ℝ) (u v : ℕ) :=
  (box m f u v - box m f (u+1) v) - (box m f u (v+1) - box m f (u+1) (v+1))

theorem mixed_nonneg (hf : Corner f) (ha : a < m) (hb : b < m) :
    0 ≤ mixed m f a b := by
  have h₀ := hf.nonneg (a+b)
  have h₁ := hf.decreasing (a+b)
  have h₂ := hf.convex (a+b)
  by_cases h : a+1 < m <;> by_cases h' : b+1 < m <;>
    simp only [mixed, box, ha, hb, h, h', and_true, if_true, if_false,
      and_false, show a+1+b = a+b+1 by omega, show a+(b+1) = a+b+1 by omega,
      show a+1+(b+1) = a+b+2 by omega] <;> linarith

theorem sum_diff_tail (g : ℕ → ℝ) (ha : a ≤ m) :
    (∑ u ∈ range m, if a ≤ u then g u - g (u+1) else 0) = g a - g m := by
  rw [← sum_filter]
  have h : (range m).filter (fun u => a ≤ u) = Ico a m := by
    ext u
    simp [and_comm]
  rw [h, sum_Ico_eq_sub _ ha, sum_range_sub', sum_range_sub']
  ring

theorem box_right (m u : ℕ) (f : ℕ → ℝ) : box m f u m = 0 := by simp [box]
theorem box_bottom (m v : ℕ) (f : ℕ → ℝ) : box m f m v = 0 := by simp [box]

theorem mixed_tail (ha : a < m) (hb : b < m) (f : ℕ → ℝ) :
    (∑ u ∈ range m, ∑ v ∈ range m,
      if a ≤ u then (if b ≤ v then mixed m f u v else 0) else 0) = f (a+b) := by
  have hh (u : ℕ) : (∑ v ∈ range m, if b ≤ v then mixed m f u v else 0) =
      box m f u b - box m f (u+1) b := by
    have h := sum_diff_tail (fun v => box m f u v - box m f (u+1) v) hb.le
    simpa only [mixed, box_right, sub_zero] using h
  simp only [sum_ite_irrel, hh, sum_const_zero]
  have h := sum_diff_tail (fun u => box m f u b) ha.le
  rw [h, box_bottom, sub_zero, box, if_pos ⟨ha, hb⟩]

theorem weighted_differences (g : ℕ → ℝ) (m : ℕ) :
    (∑ u ∈ range m, ((u : ℝ)+1) * (g u - g (u+1))) =
      (∑ u ∈ range m, g u) - m * g m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, sum_range_succ, ih, Nat.cast_succ]
    ring

theorem mixed_symm (m : ℕ) (f : ℕ → ℝ) (a b : ℕ) :
    mixed m f a b = mixed m f b a := by
  have h (i j : ℕ) : box m f i j = box m f j i := by
    simp only [box, and_comm, add_comm]
  unfold mixed
  rw [h a b, h (a+1) b, h a (b+1), h (a+1) (b+1)]
  ring

theorem mixed_row_cost (m : ℕ) (f : ℕ → ℝ) :
    (∑ u ∈ range m, ∑ v ∈ range m, mixed m f u v * ((u : ℝ)+1)) =
      ∑ u ∈ range m, f u := by
  have h (u : ℕ) : ∑ v ∈ range m, mixed m f u v = box m f u 0 - box m f (u+1) 0 := by
    have hh := sum_range_sub' (fun v => box m f u v - box m f (u+1) v) m
    simpa only [mixed, box_right, sub_zero] using hh
  simp only [← Finset.sum_mul, h]
  have hh := weighted_differences (fun u => box m f u 0) m
  simp only [box_bottom, mul_zero, sub_zero] at hh
  calc
    _ = ∑ u ∈ range m, box m f u 0 := by
      refine Eq.trans (sum_congr rfl fun u _ => mul_comm _ _) hh
    _ = _ := by
      refine sum_congr rfl fun u hu => ?_
      have hu' := mem_range.mp hu
      simp [box, hu', show 0 < m by omega]

/-- The area cost of every prefix rectangle is charged to the two edges.
Because the two edges coincide, the total is just one ordinary sum. -/
theorem mixed_cost (m : ℕ) (f : ℕ → ℝ) :
    (∑ u ∈ range m, ∑ v ∈ range m,
      mixed m f u v * (((u : ℝ)+1 + ((v : ℝ)+1)) / 2)) = ∑ u ∈ range m, f u := by
  have hcol : (∑ u ∈ range m, ∑ v ∈ range m, mixed m f u v * ((v : ℝ)+1)) =
      ∑ u ∈ range m, f u := by
    rw [sum_comm]
    refine Eq.trans ?_ (mixed_row_cost m f)
    refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
    rw [mixed_symm]
  have hrow := mixed_row_cost m f
  simp only [← mul_div_assoc, mul_add, ← Finset.sum_div, sum_add_distrib] at hrow hcol ⊢
  linarith

section Rectangle

variable {ι : Type} [DecidableEq ι]

/-- A mask and a coordinate measured outwards from a chosen corner. -/
structure Chart (s : Finset ι) (p : ι → ℕ) (m : ℕ) : Prop where
  bound : ∀ i ∈ s, p i < m
  inj : Set.InjOn p ↑s

def spot (s : Finset ι) (p : ι → ℕ) (u : ℕ) (i : ι) : ℝ :=
  if i ∈ s ∧ p i ≤ u then 1 else 0

def rectangle (s t : Finset ι) (p q : ι → ℕ) (f : ℕ → ℝ) : Mat ι :=
  Matrix.of fun i j => if i ∈ s ∧ j ∈ t then f (p i + q j) else 0

variable {s t : Finset ι} {p d : ι → ℕ}

omit [DecidableEq ι] in
theorem Chart.restrict (h : Chart s p m) {s' : Finset ι} (hs : s' ⊆ s) : Chart s' p m :=
  ⟨fun i hi => h.bound i (hs hi), h.inj.mono hs⟩

theorem rectangle_expansion (hp : Chart s p m) (hd : Chart t d m) (f : ℕ → ℝ) :
    rectangle s t p d f = ∑ u ∈ range m, ∑ v ∈ range m,
      mixed m f u v • vecMulVec (spot s p u) (spot t d v) := by
  ext i j
  simp only [rectangle, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    vecMulVec_apply, spot]
  by_cases hi : i ∈ s
  · by_cases hj : j ∈ t
    · rw [if_pos ⟨hi,hj⟩, ← mixed_tail (hp.bound i hi) (hd.bound j hj) f]
      refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
      simp only [hi, hj, true_and]
      split_ifs <;> ring
    · simp [hj]
  · simp [hi]

variable [Fintype ι]

theorem Chart.spot_bound (h : Chart s p m) (u : ℕ) :
    q 1 (spot s p u) ≤ (u : ℝ) + 1 := by
  have hh : (univ.filter fun i => i ∈ s ∧ p i ≤ u).card ≤ (range (u+1)).card := by
    refine card_le_card_of_injOn p ?_ ?_
    · intro i hi
      exact mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp hi).2.2)
    · refine h.inj.mono ?_
      intro i hi
      exact (mem_filter.mp hi).2.1
  rw [card_range] at hh
  rw [q_one]
  simp only [spot, ite_pow, one_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, sum_boole]
  exact_mod_cast hh

/-- A convex corner has tested trace bounded by its one-dimensional sum.
No limiting argument or continuous integral enters. -/
theorem rectangle_thin (hp : Chart s p m) (hd : Chart t d m) (hf : Corner f) :
    Thin (rectangle s t p d f) (∑ u ∈ range m, f u) := by
  rw [rectangle_expansion hp hd, ← mixed_cost]
  refine Thin.sum _ _ _ fun u hu => Thin.sum _ _ _ fun v hv => ?_
  have h := mixed_nonneg hf (mem_range.mp hu) (mem_range.mp hv)
  have hrect := (Thin.rank_one (spot s p u) (spot t d v)).smul (mixed m f u v)
  rw [abs_of_nonneg h] at hrect
  exact hrect.mono (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (add_le_add (hp.spot_bound u) (hd.spot_bound v)) (by norm_num)) h)

end Rectangle
end Opposed
end

-- Corners.lean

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
end

-- Defects.lean

/-!
# Anticommutators for all ordinary Hankel forms

Research directed by Sepehr Karimi. Mathematical argument and Lean by OpenAI
Codex (GPT-6.3 Astra). A single real orthogonal matrix works for every shift
of every coefficient sequence with total absolute mass at most one.
-/

set_option autoImplicit false

noncomputable section
namespace Opposed
open Finset Matrix Real

variable {m n : ℕ}

/-- The ordinary sum relation, including the empty relation out of range. -/
def slice (m h : ℕ) : Mat (Fin m) :=
  Matrix.of fun i j => if i.val + j.val = h then 1 else 0

theorem slice_symm (m h : ℕ) : (slice m h)ᵀ = slice m h := by
  ext i j
  simp [slice, Nat.add_comm i.val j.val]

def inside (m h : ℕ) : Finset (Fin m) :=
  univ.filter fun i => i.val ≤ h ∧ h < i.val + m

theorem mem_inside {i : Fin m} {h : ℕ} :
    i ∈ inside m h ↔ i.val ≤ h ∧ h < i.val + m := by simp [inside]

theorem outside {i : Fin m} {h : ℕ} :
    i ∈ (inside m h)ᶜ ↔ ¬ (i.val ≤ h ∧ h < i.val + m) := by rw [mem_compl, mem_inside]

theorem mul_slice (A : Mat (Fin m)) (h : ℕ) (i j : Fin m) (hj : j ∈ inside m h) :
    (A * slice m h) i j = A i ⟨h-j.val, by rw [mem_inside] at hj; omega⟩ := by
  let k : Fin m := ⟨h-j.val, by rw [mem_inside] at hj; omega⟩
  rw [mem_inside] at hj
  have he (u : Fin m) : u.val + j.val = h ↔ u = k := by
    rw [Fin.ext_iff]
    simp only [k]
    omega
  simp [Matrix.mul_apply, slice, he, k]

theorem mul_slice_miss (A : Mat (Fin m)) (h : ℕ) (i j : Fin m) (hj : j ∉ inside m h) :
    (A * slice m h) i j = 0 := by
  rw [mem_inside] at hj
  have hh (u : Fin m) : u.val + j.val ≠ h := by omega
  simp [Matrix.mul_apply, slice, hh]

def boundary (n h : ℕ) : Mat (Core n) :=
  Matrix.of fun i j =>
    if i ∉ inside (2*n) h ∧ j ∈ inside (2*n) h then
      amplitude n * kernel n ((i.val : ℤ) + j.val - h) else 0

theorem hilbert_slice_entry (n h : ℕ) (i j : Core n) :
    (hilbert n * slice (2*n) h) i j =
      if j ∈ inside (2*n) h then amplitude n * kernel n ((i.val : ℤ) + j.val - h) else 0 := by
  by_cases hj : j ∈ inside (2*n) h
  · rw [if_pos hj, mul_slice _ _ _ _ hj]
    rw [mem_inside] at hj
    simp only [hilbert, Matrix.of_apply]
    rw [show (i.val : ℤ) - ((h-j.val : ℕ) : ℤ) = i.val + j.val - (h : ℤ) by omega]
  · rw [if_neg hj, mul_slice_miss _ _ _ _ hj]

/-- Entrywise cancellation in the interior leaves just a boundary rectangle
and its negative transpose. -/
theorem anticommutator_slice (n h : ℕ) :
    hilbert n * slice (2*n) h + slice (2*n) h * hilbert n =
      boundary n h - (boundary n h)ᵀ := by
  have ht : (hilbert n * slice (2*n) h)ᵀ = -(slice (2*n) h * hilbert n) := by
    rw [transpose_mul, slice_symm, hilbert_skew, Matrix.mul_neg]
  rw [← sub_neg_eq_add, ← ht]
  ext i j
  simp only [Matrix.sub_apply, transpose_apply, hilbert_slice_entry, boundary, Matrix.of_apply]
  rw [add_comm (j.val : ℤ) (i.val : ℤ)]
  by_cases hi : i ∈ inside (2*n) h <;> by_cases hj : j ∈ inside (2*n) h <;> simp [hi,hj]

section Cases

variable [NeZero n]

theorem boundary_low {h : ℕ} (hh : h < 2*n) :
    Thin (boundary n h) (4 * (π * (1 + log ((2*n : ℕ) : ℝ)))) := by
  let s := (inside (2*n) h)ᶜ
  let t := inside (2*n) h
  let p (i : Core n) := i.val - (h+1)
  let d (j : Core n) := j.val
  let p' (i : Core n) := 2*n-1-i.val
  let d' (j : Core n) := h-j.val
  have hs (i : Core n) (hi : i ∈ s) : h < i.val := by
    have := outside.mp hi
    omega
  have ht (j : Core n) (hj : j ∈ t) : j.val ≤ h := (mem_inside.mp hj).1
  have hp : Chart s p (2*n) := by
    refine ⟨fun i _ => ?_, ?_⟩
    · unfold p
      omega
    intro i hi j hj he
    have := hs i hi
    have := hs j hj
    apply Fin.ext
    unfold p at he
    omega
  have hd : Chart t d (2*n) := ⟨fun j _ => j.isLt, fun _ _ _ _ he => Fin.ext he⟩
  have hp' : Chart s p' (2*n) := by
    refine ⟨fun i _ => ?_, ?_⟩
    · unfold p'
      omega
    intro i _ j _ he
    apply Fin.ext
    unfold p' at he
    omega
  have hd' : Chart t d' (2*n) := by
    refine ⟨fun j _ => ?_, ?_⟩
    · unfold d'
      omega
    intro i hi j hj he
    have := ht i hi
    have := ht j hj
    apply Fin.ext
    unfold d' at he
    omega
  have he : boundary n h = kernelBlock n s t p d := by
    ext i j
    simp only [boundary, kernelBlock, Matrix.of_apply, s, t, mem_compl]
    split_ifs with hh'
    · have := hs i (mem_compl.mpr hh'.1)
      congr 2
      unfold p d
      omega
    · rfl
  rw [he]
  refine kernelBlock_thin hp hd hp' hd' fun i hi j hj => ?_
  have := hs i hi
  have := ht j hj
  unfold p d p' d'
  omega

theorem boundary_high {h : ℕ} (hh : 2*n ≤ h) (hm : h < 2*(2*n)) :
    Thin (boundary n h) (4 * (π * (1 + log ((2*n : ℕ) : ℝ)))) := by
  let s := (inside (2*n) h)ᶜ
  let t := inside (2*n) h
  let p (i : Core n) := h-2*n-i.val
  let d (j : Core n) := 2*n-1-j.val
  let p' (i : Core n) := i.val
  let d' (j : Core n) := j.val + 2*n - 1 - h
  have hs (i : Core n) (hi : i ∈ s) : i.val + 2*n ≤ h := by
    have := outside.mp hi
    omega
  have ht (j : Core n) (hj : j ∈ t) : h < j.val + 2*n := (mem_inside.mp hj).2
  have hp : Chart s p (2*n) := by
    refine ⟨fun i _ => ?_, ?_⟩
    · unfold p
      omega
    intro i hi j hj he
    have := hs i hi
    have := hs j hj
    apply Fin.ext
    unfold p at he
    omega
  have hd : Chart t d (2*n) := by
    refine ⟨fun j _ => ?_, ?_⟩
    · unfold d
      omega
    intro i _ j _ he
    apply Fin.ext
    unfold d at he
    omega
  have hp' : Chart s p' (2*n) := ⟨fun i _ => i.isLt, fun _ _ _ _ he => Fin.ext he⟩
  have hd' : Chart t d' (2*n) := by
    refine ⟨fun j _ => ?_, ?_⟩
    · unfold d'
      omega
    intro i hi j hj he
    have := ht i hi
    have := ht j hj
    apply Fin.ext
    unfold d' at he
    omega
  have he : boundary n h = (-1 : ℝ) • kernelBlock n s t p d := by
    ext i j
    simp only [boundary, kernelBlock, Matrix.of_apply, s, t, mem_compl, Matrix.smul_apply, smul_eq_mul]
    split_ifs with hh'
    · have := hs i (mem_compl.mpr hh'.1)
      have harg : (i.val : ℤ) + j.val - h = -(((p i + d j : ℕ) : ℤ) + 1) := by
        unfold p d
        omega
      rw [harg, kernel_odd, mul_neg, neg_one_mul]
    · rw [mul_zero]
  rw [he]
  have hsum : ∀ i ∈ s, ∀ j ∈ t, p i + d j + (p' i + d' j) + 2 = 2*n := by
    intro i hi j hj
    have := hs i hi
    have := ht j hj
    unfold p d p' d'
    omega
  simpa using (kernelBlock_thin hp hd hp' hd' hsum).smul (-1)

end Cases

def logCost (n : ℕ) := 8 * (π * (1 + log ((2*n : ℕ) : ℝ)))

theorem logCost_nonneg (n : ℕ) : 0 ≤ logCost n := by
  have hh := harmonic_le_one_add_log (2*n)
  have hh' : (0 : ℝ) ≤ (harmonic (2*n) : ℝ) := by
    simp only [harmonic, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
    exact sum_nonneg fun _ _ => by positivity
  exact mul_nonneg (by norm_num) (mul_nonneg pi_pos.le (hh'.trans hh))

theorem slice_thin [NeZero n] {h : ℕ} (hm : h < 2*(2*n)) :
    Thin (defect (hilbert n) (slice (2*n) h)) (logCost n) := by
  have hb : Thin (boundary n h) (4 * (π * (1 + log ((2*n : ℕ) : ℝ)))) := by
    rcases lt_or_ge h (2*n) with hl | hh
    · exact boundary_low hl
    · exact boundary_high hh hm
  have ha := hb.sub hb.transpose
  rw [← anticommutator_slice] at ha
  have hd := ha.mul_left (orthogonal_contract (hilbert_orthogonal n)).transpose
  rw [Matrix.mul_add, ← Matrix.mul_assoc, hilbert_orthogonal, Matrix.one_mul,
    ← Matrix.mul_assoc, ← defect] at hd
  exact hd.mono (by unfold logCost; linarith)

end Opposed
end

-- Reserve.lean

/-!
# Unconditional finite reserve theorem for ordinary Hankel matrices

Research directed by Sepehr Karimi. Mathematical argument and Lean by OpenAI
Codex (GPT-6.3 Astra). All spectral and anticommutator inputs to the reserve
construction are proved. The coefficient normalization is the ordinary ℓ¹ bound.
-/

set_option autoImplicit false

noncomputable section
namespace Opposed
open Finset Matrix Module

variable {n m r : ℕ}

/-- Total absolute mass at most one, in a form that also accepts infinite
coefficient sequences and implies the same estimate for every finite slice. -/
def UnitMass (c : ℕ → ℝ) : Prop := ∀ S : Finset ℕ, ∑ j ∈ S, |c j| ≤ 1

theorem UnitMass.segment {c : ℕ → ℝ} (hc : UnitMass c) (a m : ℕ) :
    (∑ j ∈ range m, |c (j+a)|) ≤ 1 := by
  have h := hc ((range m).image fun j => j+a)
  rwa [sum_image (by intro i _ j _ he; exact Nat.add_right_cancel he)] at h

theorem hankel_expansion (m : ℕ) (c : ℕ → ℝ) (a : ℕ) :
    hankel m c a = ∑ h ∈ range (2*m), c (h+a) • slice m h := by
  ext i j
  have h : i.val + j.val < 2*m := by omega
  simp [hankel, slice, Matrix.sum_apply, mul_ite, h]

theorem defect_expansion (J : Mat (Fin m)) (c : ℕ → ℝ) (a : ℕ) :
    defect J (hankel m c a) =
      ∑ h ∈ range (2*m), c (h+a) • defect J (slice m h) := by
  rw [hankel_expansion]
  simp only [defect, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul,
    ← sum_add_distrib, smul_add]

/-- Tested defect with an explicit logarithmic constant for every translated
Hankel form. The same J works for all c and a. -/
theorem hankel_defect_thin [NeZero n] {c : ℕ → ℝ} (hc : UnitMass c) (a : ℕ) :
    Thin (defect (hilbert n) (hankel (2*n) c a)) (logCost n) := by
  rw [defect_expansion]
  have hh := Thin.sum (range (2*(2*n)))
    (fun h => c (h+a) • defect (hilbert n) (slice (2*n) h))
    (fun h => |c (h+a)| * logCost n)
    (fun _ h => (slice_thin (mem_range.mp h)).smul _)
  rw [← Finset.sum_mul] at hh
  exact hh.mono (mul_le_of_le_one_left (logCost_nonneg n) (hc.segment a _))

theorem all_defects [NeZero n] {c : ℕ → ℝ} (hc : UnitMass c) :
    DefectBound (hilbert n) c (logCost n) :=
  fun a W => (hankel_defect_thin hc a).test_proj W

/-- One choice of spectral cutoff, an arbitrary prescribed reserve subspace,
and all reserve conclusions simultaneously. The same U, v and S identify
the complementary spectral band for an active-space argument. -/
theorem finite_reserve [NeZero n] (V : Space (Site n)) {c : ℕ → ℝ} (hc : UnitMass c)
    (hr : 0 < r) (hr' : r ≤ 2*n) :
    ∃ (U : Mat (Core n)) (v : Core n → ℝ) (S : Finset (Core n)) (L : ℝ) (C : Mat (Site n)),
      Uᵀ * U = 1 ∧ central n c = spectral U v ∧ S.card = r ∧ 0 ≤ L ∧
      (∀ i ∈ S, L ≤ |v i|) ∧ (∀ i ∉ S, |v i| ≤ L) ∧
      Admissible V r C ∧
      trace (wide n c * C) ≤ -((r : ℝ) - 4 * codim V) * L / 2 + 2 * logCost n := by
  obtain ⟨U, v, hu, he⟩ := spectral_basis (central n c) (hankel_hermitian _ _ _)
  obtain ⟨S, L, hs, hL, hin, hout⟩ :=
    top_subset v hr (by rwa [Fintype.card_fin])
  have hm : Majority (central n c) r L := by
    rw [he, ← hs]
    exact spectral_majority hu v S hin
  obtain ⟨C, hC, hT⟩ := reserve_from_majority V c (hilbert_orthogonal n) hL
    (logCost_nonneg n) hr (by omega) (all_defects hc) hm
  exact ⟨U, v, S, L, C, hu, he, hs, hL, hin, hout, hC, hT⟩

/-- Combining the reserve with the paper's active-cost estimate leaves no
term in the cutoff. This corollary records the exact arithmetic only. -/
theorem cancellation {d : ℕ} {L a b X Y : ℝ} (hL : 0 ≤ L) (hd : 8*d ≤ r)
    (ha : a ≤ (6/32 : ℝ) * r * L + X)
    (hb : b ≤ -((r : ℝ) - 4 * d) * L / 2 + 2 * Y) :
    a + b ≤ X + 2 * Y := by
  have h : 8 * (d : ℝ) ≤ r := by exact_mod_cast hd
  have h' : 0 ≤ (r : ℝ) * L := mul_nonneg (Nat.cast_nonneg _) hL
  linarith [mul_le_mul_of_nonneg_right h hL]

end Opposed
end

-- Schur.lean

/-!
# Finite factorization of normalized Cauchy multipliers

Research directed by Sepehr Karimi. Mathematical argument and Lean by OpenAI
Codex (GPT-6.3 Astra). The pivot identity reduces the number of active rows
by one, giving a contraction without any integration.
-/

set_option autoImplicit false

noncomputable section
namespace Opposed
open Finset Matrix Real

variable {ι : Type}

/-- Normalized Cauchy kernel. Division by zero gives zero at the origin. -/
def cauchy (x y : ℝ) := 2 * √x * √y / (x+y)
def residue (p x : ℝ) := (x-p)/(x+p)

theorem cauchy_pivot {p x y : ℝ} (hp : 0 < p) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    cauchy x y =
      cauchy p x * cauchy p y + residue p x * residue p y * cauchy x y := by
  rcases hx.eq_or_lt with hx | hx
  · subst x
    simp [cauchy]
  have hh : (√p)^2 = p := sq_sqrt hp.le
  unfold cauchy residue
  field_simp
  ring_nf
  rw [hh]
  ring

theorem cauchy_unit {p x : ℝ} (hp : 0 < p) (hx : 0 ≤ x) :
    cauchy p x ^ 2 + residue p x ^ 2 = 1 := by
  simp only [cauchy, residue, div_pow, mul_pow, sq_sqrt hp.le, sq_sqrt hx]
  field_simp
  ring

def cauchyMatrix (a b : ι → ℝ) : Mat ι := Matrix.of fun i j => cauchy (a i) (b j)

section Bilinear

variable [Fintype ι] [DecidableEq ι]

theorem cauchy_q_split {p : ℝ} (hp : 0 < p) {a : ι → ℝ} (ha : ∀ i, 0 ≤ a i) (x : ι → ℝ) :
    q 1 (fun i => cauchy p (a i) * x i) + q 1 (fun i => residue p (a i) * x i) = q 1 x := by
  rw [q_one, q_one, q_one, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_pow, mul_pow, ← add_mul, cauchy_unit hp (ha i), one_mul]

omit [DecidableEq ι] in
theorem cauchy_bilinear_split {p : ℝ} (hp : 0 < p) {a b : ι → ℝ}
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) (x y : ι → ℝ) (X : Mat ι) :
    x ⬝ᵥ ((cauchyMatrix a b ⊙ X) *ᵥ y) =
      (fun i => cauchy p (a i) * x i) ⬝ᵥ (X *ᵥ (fun j => cauchy p (b j) * y j)) +
      (fun i => residue p (a i) * x i) ⬝ᵥ ((cauchyMatrix a b ⊙ X) *ᵥ
        (fun j => residue p (b j) * y j)) := by
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, ← sum_add_distrib,
    hadamard_apply, cauchyMatrix, Matrix.of_apply]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  conv_lhs => rw [cauchy_pivot hp (ha i) (hb j)]
  ring

theorem cauchy_bilinear {a b : ι → ℝ} (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    {X : Mat ι} (hX : Contract X) (s : Finset ι) (x y : ι → ℝ)
    (hs : ∀ i ∉ s, a i = 0 ∨ x i = 0) :
    |x ⬝ᵥ ((cauchyMatrix a b ⊙ X) *ᵥ y)| ≤ (q 1 x + q 1 y) / 2 := by
  induction s using Finset.induction_on generalizing x y with
  | empty =>
    have he : x ⬝ᵥ ((cauchyMatrix a b ⊙ X) *ᵥ y) = 0 := by
      unfold dotProduct
      refine sum_eq_zero fun i _ => ?_
      rcases hs i (notMem_empty i) with h | h
      · simp [Matrix.mulVec, dotProduct, cauchyMatrix, cauchy, h]
      · simp [h]
    rw [he, abs_zero]
    exact div_nonneg (add_nonneg (q_nonneg PosSemidef.one _) (q_nonneg PosSemidef.one _))
      (by norm_num)
  | @insert k s _ ih =>
    rcases (ha k).eq_or_lt with hk | hk
    · refine ih x y fun i hi => ?_
      by_cases he : i = k
      · exact Or.inl (he.symm ▸ hk.symm)
      · exact hs i (by simp [hi,he])
    have htail := ih (fun i => residue (a k) (a i) * x i)
      (fun j => residue (a k) (b j) * y j) (by
        intro i hi
        by_cases he : i = k
        · subst i
          simp [residue]
        rcases hs i (by simp [hi,he]) with h | h
        · exact Or.inl h
        · simp [h])
    rw [cauchy_bilinear_split hk ha hb]
    refine (abs_add_le _ _).trans ((add_le_add (hX.bilinear _ _) htail).trans ?_)
    linarith [cauchy_q_split hk ha x, cauchy_q_split hk hb y]

theorem cauchy_contract {a b : ι → ℝ} (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    {X : Mat ι} (hX : Contract X) : Contract (cauchyMatrix a b ⊙ X) := by
  intro y
  have hh := (abs_le.mp (cauchy_bilinear ha hb hX univ ((cauchyMatrix a b ⊙ X) *ᵥ y) y
    (by simp))).2
  rw [← q_one_dot] at hh
  linarith

theorem bounded_diagonal {x : ι → ℝ} (hx : ∀ i, |x i| ≤ 1) : Contract (diagonal x) := by
  intro y
  rw [q_one, q_one]
  refine sum_le_sum fun i _ => ?_
  rw [mulVec_diagonal, mul_pow]
  have hh : x i ^ 2 ≤ 1 := by nlinarith [abs_le.mp (hx i)]
  exact mul_le_of_le_one_left (sq_nonneg _) hh

/-- Schur multiplication by K increases the tested trace bounds by at most c. -/
def Multiplier (K : Mat ι) (c : ℝ) : Prop :=
  ∀ (A : Mat ι) (E : ℝ), Thin A E → Thin (K ⊙ A) (c * E)

theorem cauchy_multiplier {a b : ι → ℝ} (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) :
    Multiplier (cauchyMatrix a b) 1 := by
  intro A E hA X hX
  have he : test (cauchyMatrix a b ⊙ A) X = test A (cauchyMatrix a b ⊙ X) := by
    simp only [test_sum, hadamard_apply]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    ring
  rw [one_mul, he]
  exact hA _ (cauchy_contract ha hb hX)

theorem rank_multiplier {x y : ι → ℝ} (hx : ∀ i, |x i| ≤ 1) (hy : ∀ i, |y i| ≤ 1) :
    Multiplier (vecMulVec x y) 1 := by
  intro A E hA
  have he : vecMulVec x y ⊙ A = diagonal x * A * diagonal y := by
    ext i j
    rw [hadamard_apply, vecMulVec_apply, mul_diagonal, diagonal_mul]
    ring
  rw [one_mul, he]
  exact (hA.mul_left (bounded_diagonal hx)).mul_right (bounded_diagonal hy)

theorem Multiplier.add {K M : Mat ι} {c d : ℝ} (hK : Multiplier K c) (hM : Multiplier M d) :
    Multiplier (K+M) (c+d) := by
  intro A E hA
  have he : (K+M) ⊙ A = K ⊙ A + M ⊙ A := by ext; simp [add_mul]
  rw [he, add_mul]
  exact (hK A E hA).add (hM A E hA)

theorem Multiplier.sub {K M : Mat ι} {c d : ℝ} (hK : Multiplier K c) (hM : Multiplier M d) :
    Multiplier (K-M) (c+d) := by
  intro A E hA
  have he : (K-M) ⊙ A = K ⊙ A - M ⊙ A := by ext; simp [sub_mul]
  rw [he, add_mul]
  exact (hK A E hA).sub (hM A E hA)

theorem Multiplier.smul {K : Mat ι} {c : ℝ} (a : ℝ) (hK : Multiplier K c) :
    Multiplier (a • K) (|a| * c) := by
  intro A E hA
  have he : (a • K) ⊙ A = a • (K ⊙ A) := by ext; simp [mul_assoc]
  rw [he, mul_assoc]
  exact (hK A E hA).smul _

theorem Multiplier.mul {K M : Mat ι} {c d : ℝ} (hK : Multiplier K c) (hM : Multiplier M d) :
    Multiplier (K ⊙ M) (c*d) := by
  intro A E hA
  rw [hadamard_assoc, mul_assoc]
  exact hK _ _ (hM A E hA)

theorem Multiplier.transpose {K : Mat ι} {c : ℝ} (hK : Multiplier K c) :
    Multiplier Kᵀ c := by
  intro A E hA
  have h := (hK _ _ hA.transpose).transpose
  rwa [transpose_hadamard, transpose_transpose] at h

end Bilinear
end Opposed
end

-- Clip.lean

/-!
# An elementary odd spectral cutoff with a bounded divided difference

Research directed by Sepehr Karimi. Mathematical argument and Lean by OpenAI
Codex (GPT-6.3 Astra). Use x on the middle interval and 2 - 1/x on the
positive tail, reflected oddly. The nine pieces of the divided difference are
products of uniformly bounded factors and normalized Cauchy kernels.
-/

set_option autoImplicit false

noncomputable section
namespace Opposed
open Finset Matrix Real

def cap (x : ℝ) := if |x| ≤ 1 then x else if 1 < x then 2 - x⁻¹ else -2 - x⁻¹

def clip (L x : ℝ) := L * cap (x/L)

theorem cap_mid {x : ℝ} (h : |x| ≤ 1) : cap x = x := if_pos h

theorem cap_hi {x : ℝ} (h : 1 < x) : cap x = 2 - x⁻¹ := by
  rw [cap, if_neg (by linarith [le_abs_self x]), if_pos h]

theorem cap_lo {x : ℝ} (h : 1 < -x) : cap x = -2 - x⁻¹ := by
  rw [cap, if_neg (by linarith [neg_le_abs x]), if_neg (by linarith)]

theorem regions (x : ℝ) : 1 < x ∨ 1 < -x ∨ |x| ≤ 1 := by
  rw [abs_le]
  by_cases h : 1 < x
  · exact Or.inl h
  by_cases h' : 1 < -x
  · exact Or.inr (Or.inl h')
  exact Or.inr (Or.inr ⟨by linarith, by linarith⟩)

theorem cap_odd (x : ℝ) : cap (-x) = -cap x := by
  rcases regions x with h | h | h
  · rw [cap_lo (by simpa : 1 < - -x), cap_hi h, inv_neg]
    ring
  · rw [cap_hi h, cap_lo h, inv_neg]
    ring
  · rw [cap_mid h, cap_mid (by rwa [abs_neg] : |-x| ≤ 1)]

theorem cap_bound (x : ℝ) : |cap x| ≤ 2 := by
  have hh {y : ℝ} (hy : 1 < y) : |cap y| ≤ 2 := by
    have h₁ := inv_anti₀ zero_lt_one hy.le
    rw [inv_one] at h₁
    have h₀ : 0 < y⁻¹ := inv_pos.mpr (by linarith)
    rw [cap_hi hy, abs_le]
    constructor <;> linarith
  rcases regions x with h | h | h
  · exact hh h
  · simpa only [cap_odd, abs_neg] using hh h
  · rw [cap_mid h]
    linarith

theorem clip_bound {L : ℝ} (hL : 0 ≤ L) (x : ℝ) : |clip L x| ≤ 2*L := by
  rw [clip, abs_mul, abs_of_nonneg hL, mul_comm (2 : ℝ)]
  exact mul_le_mul_of_nonneg_left (cap_bound _) hL

theorem clip_agree {x L : ℝ} (h : |x| ≤ L) : clip L x = x := by
  rcases (le_trans (abs_nonneg x) h).eq_or_lt with hL | hL
  · subst L
    have hx := abs_nonpos_iff.mp h
    simp [clip, hx]
  rw [clip, cap_mid (show |x/L| ≤ 1 by
    rw [abs_div, abs_of_pos hL, div_le_iff₀ hL, one_mul]; exact h)]
  field_simp

namespace Cutoff

/-- A uniform statement for all lists of spectral coordinates. -/
def Tame (f : ℝ → ℝ → ℝ) (b : ℝ) : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (v w : ι → ℝ),
    Multiplier (Matrix.of fun i j => f (v i) (w j)) b

variable {f g : ℝ → ℝ → ℝ} {c d : ℝ}

theorem Tame.add (h : Tame f c) (h' : Tame g d) : Tame (fun x y => f x y + g x y) (c+d) :=
  fun _ _ _ v w => (h _ v w).add (h' _ v w)

theorem Tame.sub (h : Tame f c) (h' : Tame g d) : Tame (fun x y => f x y - g x y) (c+d) :=
  fun _ _ _ v w => (h _ v w).sub (h' _ v w)

theorem Tame.smul (a : ℝ) (h : Tame f c) : Tame (fun x y => a * f x y) (|a| * c) :=
  fun _ _ _ v w => (h _ v w).smul a

theorem Tame.mul (h : Tame f c) (h' : Tame g d) : Tame (fun x y => f x y * g x y) (c*d) :=
  fun _ _ _ v w => (h _ v w).mul (h' _ v w)

theorem Tame.flip (h : Tame f c) : Tame (fun x y => f y x) c :=
  fun _ _ _ v w => (h _ w v).transpose

theorem Tame.comp (h : Tame f c) (a b : ℝ → ℝ) : Tame (fun x y => f (a x) (b y)) c :=
  fun _ _ _ v w => h _ (a ∘ v) (b ∘ w)

theorem tame_rank {x y : ℝ → ℝ} (hx : ∀ i, |x i| ≤ 1) (hy : ∀ i, |y i| ≤ 1) :
    Tame (fun i j => x i * y j) 1 :=
  fun _ _ _ v w => rank_multiplier (x := x ∘ v) (y := y ∘ w) (fun _ => hx _) (fun _ => hy _)

theorem tame_cauchy {a b : ℝ → ℝ} (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) :
    Tame (fun i j => cauchy (a i) (b j)) 1 :=
  fun _ _ _ v w => cauchy_multiplier (a := a ∘ v) (b := b ∘ w) (fun _ => ha _) (fun _ => hb _)

def mid (x : ℝ) := if |x| ≤ 1 then (1 : ℝ) else 0
def high (x : ℝ) := if 1 < x then x⁻¹ else 0
def highRoot (x : ℝ) := if 1 < x then (√x)⁻¹ else 0
def highExtra (x : ℝ) := high x * highRoot x
def highEdge (x : ℝ) := if 1 < x then √(x-1)/x else 0
def lowEdge (y : ℝ) := if |y| ≤ 1 then √(1-y)/2 else 0

theorem mid_le (x : ℝ) : |mid x| ≤ 1 := by
  unfold mid
  split_ifs <;> norm_num

theorem high_le (x : ℝ) : |high x| ≤ 1 := by
  unfold high
  split_ifs with h
  · rw [abs_of_pos (inv_pos.mpr (by linarith))]
    simpa using inv_anti₀ zero_lt_one h.le
  · norm_num

theorem highRoot_le (x : ℝ) : |highRoot x| ≤ 1 := by
  unfold highRoot
  split_ifs with h
  · have h' : 1 ≤ √x := by simpa using Real.sqrt_le_sqrt h.le
    rw [abs_of_pos (inv_pos.mpr (by linarith))]
    simpa using inv_anti₀ zero_lt_one h'
  · norm_num

theorem highExtra_le (x : ℝ) : |highExtra x| ≤ 1 := by
  rw [highExtra, abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (high_le _)).trans (highRoot_le _)

theorem highEdge_le (x : ℝ) : |highEdge x| ≤ 1 := by
  unfold highEdge
  split_ifs with h
  · have hx : 0 < x := by linarith
    rw [abs_of_nonneg (by positivity), div_le_iff₀ hx, one_mul, Real.sqrt_le_iff]
    exact ⟨hx.le, by nlinarith [sq_nonneg (x-1)]⟩
  · norm_num

theorem lowEdge_le (x : ℝ) : |lowEdge x| ≤ 1 := by
  unfold lowEdge
  split_ifs with h
  · rw [abs_of_nonneg (by positivity), div_le_iff₀ (by norm_num : (0:ℝ)<2), one_mul, Real.sqrt_le_iff]
    exact ⟨by norm_num, by linarith [abs_le.mp h]⟩
  · norm_num

/-- One point on the positive tail and one in the middle. -/
def mixedEdge (x y : ℝ) :=
  high x * mid y +
  cauchy (max (x-1) 0) (max (1-y) 0) * (highEdge x * lowEdge y)

theorem mixedEdge_tame : Tame mixedEdge 2 := by
  have h := (tame_rank high_le mid_le).add
    ((tame_cauchy (a := fun x => max (x-1) 0) (b := fun y => max (1-y) 0)
      (fun _ => le_max_right _ _) (fun _ => le_max_right _ _)).mul
      (tame_rank highEdge_le lowEdge_le))
  norm_num at h
  exact h

/-- Opposite tails after changing the sign of the second argument. -/
def opposite (x y : ℝ) :=
  cauchy (max x 0) (max y 0) *
    (2 * (highRoot x * highRoot y) - (1/2) * (highExtra x * highRoot y) -
      (1/2) * (highRoot x * highExtra y))

theorem opposite_tame : Tame opposite 3 := by
  have h := (tame_cauchy (a := fun x => max x 0) (b := fun x => max x 0)
    (fun _ => le_max_right _ _) (fun _ => le_max_right _ _)).mul
    ((((tame_rank highRoot_le highRoot_le).smul 2).sub
      ((tame_rank highExtra_le highRoot_le).smul (1/2))).sub
      ((tame_rank highRoot_le highExtra_le).smul (1/2)))
  norm_num at h
  exact h

theorem mixedEdge_zero_left {x : ℝ} (hx : ¬1 < x) (y : ℝ) : mixedEdge x y = 0 := by
  simp [mixedEdge, high, highEdge, hx]

theorem mixedEdge_zero_right (x : ℝ) {y : ℝ} (hy : ¬|y| ≤ 1) : mixedEdge x y = 0 := by
  simp [mixedEdge, mid, lowEdge, hy]

theorem mixedEdge_identity {x y : ℝ} (hx : 1 < x) (hy : |y| ≤ 1) :
    mixedEdge x y * (x-y) = cap x - cap y := by
  have h₁ : 0 < x := by linarith
  have h₂ : 0 < x-1 := by linarith
  have h₃ : 0 ≤ 1-y := by linarith [abs_le.mp hy]
  have h₄ : 0 < x-y := by linarith
  simp only [mixedEdge, high, mid, highEdge, lowEdge, hx, hy, if_true, max_eq_left h₂.le,
    max_eq_left h₃, cap_hi hx, cap_mid hy, cauchy, show x-1+(1-y) = x-y by ring]
  field_simp
  ring_nf
  rw [show -1+x = x-1 by ring, sq_sqrt h₂.le, sq_sqrt h₃]
  ring

theorem opposite_zero_left {x : ℝ} (hx : ¬1 < x) (y : ℝ) : opposite x y = 0 := by
  simp [opposite, highExtra, highRoot, hx]

theorem opposite_zero_right (x : ℝ) {y : ℝ} (hy : ¬1 < y) : opposite x y = 0 := by
  simp [opposite, highExtra, highRoot, hy]

theorem opposite_identity {x y : ℝ} (hx : 1 < x) (hy : 1 < y) :
    opposite x y * (x+y) = cap x + cap y := by
  have h₁ : 0 < x := by linarith
  have h₂ : 0 < y := by linarith
  have h₃ := Real.sqrt_pos.mpr h₁
  have h₄ := Real.sqrt_pos.mpr h₂
  simp only [opposite, highExtra, high, highRoot, hx, hy, if_true, cap_hi hx, cap_hi hy,
    max_eq_left h₁.le, max_eq_left h₂.le, cauchy]
  field_simp
  ring

end Cutoff
end Opposed
end

-- Divided.lean

/-!
# The divided difference and the two displacement equations

Research directed by Sepehr Karimi. Mathematical argument and Lean by OpenAI
Codex (GPT-6.3 Astra). The two equations are treated together by splitting
their sum and their difference. Oddness supplies the second divided difference.
-/

set_option autoImplicit false

noncomputable section
namespace Opposed
open Matrix

namespace Cutoff

def wing (x y : ℝ) := high x * high y + mixedEdge x y + opposite x (-y)
def middle (x y : ℝ) := mid x * mid y + mixedEdge y x + mixedEdge (-y) (-x)
def divided (x y : ℝ) := wing x y + wing (-x) (-y) + middle x y

theorem wing_tame : Tame wing 6 := by
  have h := ((tame_rank high_le high_le).add mixedEdge_tame).add
    (opposite_tame.comp id Neg.neg)
  norm_num at h
  exact h

theorem middle_tame : Tame middle 5 := by
  have h := ((tame_rank mid_le mid_le).add mixedEdge_tame.flip).add
    (mixedEdge_tame.flip.comp Neg.neg Neg.neg)
  norm_num at h
  exact h

theorem divided_tame : Tame divided 17 := by
  have h := (wing_tame.add (wing_tame.comp Neg.neg Neg.neg)).add middle_tame
  norm_num at h
  exact h

theorem wing_zero {x : ℝ} (hx : ¬1 < x) (y : ℝ) : wing x y = 0 := by
  simp [wing, high, hx, mixedEdge_zero_left hx, opposite_zero_left hx]

theorem middle_zero {x : ℝ} (hx : ¬|x| ≤ 1) (y : ℝ) : middle x y = 0 := by
  have h : ¬|-x| ≤ 1 := by rwa [abs_neg]
  simp [middle, mid, hx, mixedEdge_zero_right _ hx, mixedEdge_zero_right _ h]

theorem wing_identity {x : ℝ} (hx : 1 < x) (y : ℝ) :
    wing x y * (x-y) = cap x - cap y := by
  rcases regions y with hy | hy | hy
  · have hy' : ¬|y| ≤ 1 := by linarith [le_abs_self y]
    rw [wing, mixedEdge_zero_right _ hy', opposite_zero_right _ (by linarith : ¬1 < -y),
      cap_hi hx, cap_hi hy]
    simp only [high, hx, hy, if_true, add_zero]
    have hx0 : 0 < x := by linarith
    have hy0 : 0 < y := by linarith
    field_simp
    ring
  · have hy' : ¬|y| ≤ 1 := by linarith [neg_le_abs y]
    have hh : high y = 0 := by rw [high, if_neg (by linarith)]
    rw [wing, mixedEdge_zero_right _ hy', hh, mul_zero, zero_add, zero_add,
      sub_eq_add_neg x y, opposite_identity hx hy, cap_odd, sub_eq_add_neg]
  · have h₁ : ¬1 < -y := by linarith [abs_le.mp hy]
    have h₂ : high y = 0 := by rw [high, if_neg (by linarith [abs_le.mp hy])]
    rw [wing, h₂, mul_zero, zero_add, opposite_zero_right _ h₁, add_zero, mixedEdge_identity hx hy]

theorem middle_identity {x : ℝ} (hx : |x| ≤ 1) (y : ℝ) :
    middle x y * (x-y) = cap x - cap y := by
  rcases regions y with hy | hy | hy
  · have hh : mid y = 0 := by rw [mid, if_neg (by linarith [le_abs_self y])]
    rw [middle, hh, mul_zero, zero_add, mixedEdge_zero_left (by linarith : ¬1 < -y), add_zero]
    linarith [mixedEdge_identity hy hx]
  · have hh : mid y = 0 := by rw [mid, if_neg (by linarith [neg_le_abs y])]
    have h := mixedEdge_identity hy (show |-x| ≤ 1 by rwa [abs_neg])
    rw [cap_odd, cap_odd] at h
    rw [middle, hh, mul_zero, zero_add, mixedEdge_zero_left (by linarith : ¬1 < y), zero_add]
    linarith
  · rw [middle, mixedEdge_zero_left (by linarith [abs_le.mp hy] : ¬1 < y),
      mixedEdge_zero_left (by linarith [abs_le.mp hy] : ¬1 < -y), cap_mid hx, cap_mid hy]
    simp [mid, hx, hy]

theorem divided_identity (x y : ℝ) : divided x y * (x-y) = cap x - cap y := by
  rcases regions x with hx | hx | hx
  · rw [divided, wing_zero (by linarith : ¬1 < -x), add_zero,
      middle_zero (by linarith [le_abs_self x] : ¬|x| ≤ 1), add_zero, wing_identity hx]
  · rw [divided, wing_zero (by linarith : ¬1 < x), zero_add,
      middle_zero (by linarith [neg_le_abs x] : ¬|x| ≤ 1), add_zero]
    have h := wing_identity hx (-y)
    rw [cap_odd, cap_odd] at h
    linarith
  · rw [divided, wing_zero (by linarith [abs_le.mp hx] : ¬1 < x),
      wing_zero (by linarith [abs_le.mp hx] : ¬1 < -x), add_zero, zero_add, middle_identity hx]

theorem scaled_divided {L : ℝ} (hL : 0 < L) (x y : ℝ) :
    divided (x/L) (y/L) * (x-y) = clip L x - clip L y := by
  have h := divided_identity (x/L) (y/L)
  rw [← sub_div, ← mul_div_assoc, div_eq_iff hL.ne'] at h
  rw [h, clip, clip]
  ring

theorem scaled_plus {L : ℝ} (hL : 0 < L) (x y : ℝ) :
    divided (x/L) (-(y/L)) * (x+y) = clip L x + clip L y := by
  have h := scaled_divided hL x (-y)
  simp only [clip, neg_div, cap_odd, sub_neg_eq_add, mul_neg] at h
  exact h

end Cutoff

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def disp (H X : Mat ι) := H * X - Xᵀ * H

theorem disp_entry (v : ι → ℝ) (Y : Mat ι) (i j : ι) :
    disp (diagonal v) Y i j = v i * Y i j - Y j i * v j := by
  rw [disp, Matrix.sub_apply, diagonal_mul, mul_diagonal, transpose_apply]

theorem disp_divided {L : ℝ} (hL : 0 < L) (v : ι → ℝ) (Y : Mat ι) :
    disp (diagonal (clip L ∘ v)) Y =
      (1/2 : ℝ) •
        ((Matrix.of fun i j => Cutoff.divided (v i/L) (v j/L)) ⊙
          (disp (diagonal v) Y + disp (diagonal v) Yᵀ) +
         (Matrix.of fun i j => Cutoff.divided (v i/L) (-(v j/L))) ⊙
          (disp (diagonal v) Y - disp (diagonal v) Yᵀ)) := by
  ext i j
  simp only [disp_entry, Function.comp_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.add_apply, Matrix.sub_apply, Matrix.hadamard_apply, Matrix.of_apply, transpose_apply]
  have h₁ := congrArg (fun t => t * (Y i j + Y j i)) (Cutoff.scaled_divided hL (v i) (v j))
  have h₂ := congrArg (fun t => t * (Y i j - Y j i)) (Cutoff.scaled_plus hL (v i) (v j))
  linarith

theorem disp_diagonal_thin {v : ι → ℝ} {Y : Mat ι} {L E : ℝ} (hL : 0 ≤ L) (hE : 0 ≤ E)
    (h₁ : Thin (disp (diagonal v) Y) E) (h₂ : Thin (disp (diagonal v) Yᵀ) E) :
    Thin (disp (diagonal (clip L ∘ v)) Y) (34 * E) := by
  rcases hL.eq_or_lt with hL | hL
  · subst L
    intro X _
    have he : diagonal (clip 0 ∘ v) = 0 := by ext; simp [diagonal_apply, clip]
    simp only [he, disp, Matrix.zero_mul, Matrix.mul_zero, sub_zero,
      test, trace_zero, abs_zero]
    positivity
  rw [disp_divided hL]
  have hA := Cutoff.divided_tame ι (fun i => v i/L) (fun j => v j/L) _ _ (h₁.add h₂)
  have hB := Cutoff.divided_tame ι (fun i => v i/L) (fun j => -(v j/L)) _ _ (h₁.sub h₂)
  exact ((hA.add hB).smul (1/2)).mono (by rw [abs_of_pos (by norm_num)]; linarith)

omit [DecidableEq ι] in
theorem disp_conjugate (A V X : Mat ι) :
    Vᵀ * disp A X * V = Vᵀ * A * X * V - Vᵀ * Xᵀ * A * V := by
  simp only [disp, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]

theorem disp_spectral {V : Mat ι} (hV : Vᵀ * V = 1) (v : ι → ℝ) (X : Mat ι) :
    Vᵀ * disp (spectral V v) X * V = disp (diagonal v) (Vᵀ * X * V) := by
  rw [disp_conjugate, spectral]
  have hleft : Vᵀ * (V * diagonal v * Vᵀ) = diagonal v * Vᵀ := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hV, Matrix.one_mul]
  rw [hleft, disp]
  simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc, hV, Matrix.mul_one]

theorem Thin.conjugate {A V : Mat ι} {E : ℝ} (h : Thin A E) (hV : Vᵀ * V = 1) :
    Thin (Vᵀ * A * V) E :=
  (h.mul_left (orthogonal_contract hV).transpose).mul_right (orthogonal_contract hV)

theorem Thin.of_conjugate {A V : Mat ι} {E : ℝ} (h : Thin (Vᵀ * A * V) E)
    (hV : Vᵀ * V = 1) : Thin A E := by
  have hv : V * Vᵀ = 1 := mul_eq_one_comm.mp hV
  have hh := (h.mul_left (orthogonal_contract hV)).mul_right (orthogonal_contract hV).transpose
  rwa [← Matrix.mul_assoc V _ V, ← Matrix.mul_assoc V Vᵀ, hv, Matrix.one_mul,
    Matrix.mul_assoc, hv, Matrix.mul_one] at hh

/-- Finite substitute for the operator-smooth functional calculus in the
active-diagonal argument. Both original displacements are tested. -/
theorem clip_displacement {V : Mat ι} {v : ι → ℝ} {X : Mat ι} {L E : ℝ}
    (hV : Vᵀ * V = 1) (hL : 0 ≤ L) (hE : 0 ≤ E)
    (h₁ : Thin (disp (spectral V v) X) E)
    (h₂ : Thin (disp (spectral V v) Xᵀ) E) :
    Thin (disp (spectral V (clip L ∘ v)) X) (34 * E) := by
  have ha := h₁.conjugate hV
  have hb := h₂.conjugate hV
  rw [disp_spectral hV] at ha hb
  refine Thin.of_conjugate (V := V) ?_ hV
  rw [disp_spectral hV]
  refine disp_diagonal_thin hL hE ha ?_
  simpa only [transpose_mul, transpose_transpose, Matrix.mul_assoc] using hb

end Opposed
end

-- Displacement.lean

/-!
# Displacements of the ordinary Hankel matrix

Research directed by Sepehr Karimi. Mathematical argument and Lean by OpenAI
Codex (GPT-6.3 Astra). We work with the k-step shift directly. Its two
displacement matrices are controlled by at most k boundary rows and columns.
-/

set_option autoImplicit false

noncomputable section
namespace Opposed
open Finset Matrix

variable {ι : Type} {m k : ℕ}

section Rows

variable [Fintype ι] [DecidableEq ι]

theorem q_single (i : ι) : q 1 (Pi.single i 1) = 1 := by rw [q_diag, one_apply_eq]

theorem Contract.entry {X : Mat ι} (hX : Contract X) (i j : ι) : |X i j| ≤ 1 := by
  have h := hX.bilinear (Pi.single i 1) (Pi.single j 1)
  rw [q_single, q_single, single_dotProduct, mulVec_single_one, col_apply, one_mul] at h
  linarith

omit [Fintype ι] [DecidableEq ι] in
theorem UnitMass.map {c : ℕ → ℝ} (hc : UnitMass c) (s : Finset ι)
    (f : ι → ℕ) (hf : Set.InjOn f ↑s) : ∑ j ∈ s, |c (f j)| ≤ 1 := by
  have hh := hc (s.image f)
  rwa [sum_image hf] at hh

theorem masked_rows {c : ℕ → ℝ} (hc : UnitMass c) (s t : Finset ι)
    (f : ι → ι → ℕ) (hf : ∀ i, Set.InjOn (f i) ↑t) :
    Thin (Matrix.of fun i j => if i ∈ s ∧ j ∈ t then c (f i j) else 0) (s.card : ℝ) := by
  intro X hX
  rw [test_sum]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ i : ι, if i ∈ s then (1 : ℝ) else 0 := by
      refine sum_le_sum fun i _ => ?_
      by_cases hi : i ∈ s
      · simp only [Matrix.of_apply, hi, true_and, if_true, ite_mul, zero_mul, ← sum_filter]
        refine (abs_sum_le_sum_abs _ _).trans ?_
        rw [show univ.filter (fun j => j ∈ t) = t by ext; simp]
        refine (sum_le_sum ?_).trans (hc.map t (f i) (hf i))
        intro j _
        rw [abs_mul]
        exact mul_le_of_le_one_right (abs_nonneg _) (hX.entry i j)
      · simp [hi]
    _ = _ := by simp

/-- A quadratic test bound from absolute row sums. -/
theorem symmetric_rows {A : Mat ι} (hs : Aᵀ = A)
    (hr : ∀ i, ∑ j, |A i j| ≤ 1) (x : ι → ℝ) : |q A x| ≤ q 1 x := by
  have hh (i j : ι) : A j i = A i j := congrArg (fun B : Mat ι => B i j) hs
  have hab (i j : ι) :
      |x i * (A i j * x j)| ≤ (|A i j| * x i ^ 2 + |A j i| * x j ^ 2) / 2 := by
    rw [abs_mul, abs_mul, hh i j]
    have h := sq_nonneg (|x i| - |x j|)
    rw [sub_sq, sq_abs, sq_abs] at h
    linarith [mul_nonneg (abs_nonneg (A i j)) h]
  have hrow : (∑ i, ∑ j, |A i j| * x i ^ 2) ≤ q 1 x := by
    rw [q_one]
    refine sum_le_sum fun i _ => ?_
    rw [← Finset.sum_mul]
    exact mul_le_of_le_one_left (sq_nonneg _) (hr i)
  have hcol : (∑ i, ∑ j, |A j i| * x j ^ 2) ≤ q 1 x := by rw [sum_comm]; exact hrow
  conv_lhs => simp only [q, dotProduct, Matrix.mulVec, Finset.mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ i, ∑ j, (|A i j| * x i ^ 2 + |A j i| * x j ^ 2) / 2 := by
      refine sum_le_sum fun i _ => (abs_sum_le_sum_abs _ _).trans ?_
      exact sum_le_sum fun j _ => hab i j
    _ ≤ q 1 x := by
      simp only [← Finset.sum_div, sum_add_distrib]
      linarith

end Rows

theorem hankel_q {c : ℕ → ℝ} (hc : UnitMass c) (m a : ℕ) (x : Fin m → ℝ) :
    |q (hankel m c a) x| ≤ q 1 x := by
  apply symmetric_rows (isHermitian_iff_isSymm.mp (hankel_hermitian _ _ _))
  intro i
  exact hc.map univ (fun j : Fin m => i.val+j.val+a) (by
    intro j _ k _ h
    apply Fin.ext
    dsimp at h
    omega)

/-- Forward shift by k, truncated at the right edge. -/
def forward (m k : ℕ) : Mat (Fin m) :=
  Matrix.of fun i j => if i.val = j.val+k then 1 else 0

theorem mul_forward (A : Mat (Fin m)) (k : ℕ) (i j : Fin m) :
    (A * forward m k) i j =
      if h : j.val+k < m then A i ⟨j.val+k,h⟩ else 0 := by
  split_ifs with h
  · let l : Fin m := ⟨j.val+k,h⟩
    have he (t : Fin m) : t.val = j.val+k ↔ t = l := by rw [Fin.ext_iff]
    simp [Matrix.mul_apply, forward, he, l]
  · have he (t : Fin m) : t.val ≠ j.val+k := by omega
    simp [Matrix.mul_apply, forward, he]

theorem mul_backward (A : Mat (Fin m)) (k : ℕ) (i j : Fin m) :
    (A * (forward m k)ᵀ) i j =
      if k ≤ j.val then A i ⟨j.val-k, by omega⟩ else 0 := by
  split_ifs with h
  · let l : Fin m := ⟨j.val-k,by omega⟩
    have he (t : Fin m) : j.val = t.val+k ↔ t = l := by
      rw [Fin.ext_iff]
      simp only [l]
      omega
    simp [Matrix.mul_apply, forward, he, l]
  · have he (t : Fin m) : j.val ≠ t.val+k := by omega
    simp [Matrix.mul_apply, forward, he]

theorem forward_transpose_left (A : Mat (Fin m)) (k : ℕ) (i j : Fin m) :
    ((forward m k)ᵀ * A) i j =
      if h : i.val+k < m then A ⟨i.val+k,h⟩ j else 0 := by
  have h := mul_forward Aᵀ k j i
  rw [← transpose_apply ((forward m k)ᵀ * A), transpose_mul, transpose_transpose]
  exact h

theorem disp_skew_of_symm {A : Mat (Fin m)} (ha : Aᵀ = A) (X : Mat (Fin m)) :
    disp A X = A * X - (A * X)ᵀ := by
  rw [disp, transpose_mul, ha]

theorem card_left (m k : ℕ) : (univ.filter (fun i : Fin m => i.val < k)).card ≤ k := by
  simpa using (card_le_card_of_injOn Fin.val (s := univ.filter (fun i : Fin m => i.val < k))
    (t := range k) (fun _ hi => mem_range.mpr (mem_filter.mp hi).2) Fin.val_injective.injOn)

theorem card_right (m k : ℕ) :
    (univ.filter (fun i : Fin m => ¬ i.val+k < m)).card ≤ k := by
  have h : (univ.filter (fun i : Fin m => ¬ i.val+k < m)).card ≤ (range k).card := by
    refine card_le_card_of_injOn (fun i => m-1-i.val) ?_ ?_
    · intro i hi
      have := (mem_filter.mp hi).2
      exact mem_range.mpr (by dsimp; omega)
    intro i _ j _ he
    apply Fin.ext
    dsimp at he
    omega
  rwa [card_range] at h

theorem forward_thin {c : ℕ → ℝ} (hc : UnitMass c) (m a k : ℕ) :
    Thin (disp (hankel m c a) (forward m k)) (2 * (k : ℝ)) := by
  let s := univ.filter fun i : Fin m => ¬ i.val+k < m
  let f := fun i j : Fin m => i.val+j.val+k+a
  let A : Mat (Fin m) := Matrix.of fun i j => if i ∈ s ∧ j ∈ univ then c (f i j) else 0
  have ha : Thin A (s.card : ℝ) := masked_rows hc s univ f (by
    intro i j _ l _ h
    apply Fin.ext
    unfold f at h
    omega)
  have he : disp (hankel m c a) (forward m k) = A - Aᵀ := by
    rw [disp_skew_of_symm (isHermitian_iff_isSymm.mp (hankel_hermitian _ _ _))]
    ext i j
    simp only [Matrix.sub_apply, transpose_apply, mul_forward, hankel, Matrix.of_apply,
      A, s, f, mem_filter, mem_univ, true_and, and_true]
    split_ifs <;> ring_nf
  rw [he]
  have hs : (s.card : ℝ) ≤ k := by exact_mod_cast card_right m k
  exact (ha.sub ha.transpose).mono (by linarith)

theorem backward_thin {c : ℕ → ℝ} (hc : UnitMass c) (m a k : ℕ) :
    Thin (disp (hankel m c a) (forward m k)ᵀ) (2 * (k : ℝ)) := by
  let s := univ.filter fun i : Fin m => i.val < k
  let t := univ.filter fun i : Fin m => k ≤ i.val
  let f := fun i j : Fin m => i.val+(j.val-k)+a
  let A : Mat (Fin m) := Matrix.of fun i j => if i ∈ s ∧ j ∈ t then c (f i j) else 0
  have ha : Thin A (s.card : ℝ) := masked_rows hc s t f (by
    intro i j hj l hl h
    have := (mem_filter.mp hj).2
    have := (mem_filter.mp hl).2
    apply Fin.ext
    unfold f at h
    omega)
  have he : disp (hankel m c a) (forward m k)ᵀ = A - Aᵀ := by
    rw [disp_skew_of_symm (isHermitian_iff_isSymm.mp (hankel_hermitian _ _ _))]
    ext i j
    simp only [Matrix.sub_apply, transpose_apply, mul_backward, A, s, t, f, Matrix.of_apply,
      mem_filter, mem_univ, true_and, ← not_le]
    by_cases hi : k ≤ i.val <;> by_cases hj : k ≤ j.val <;> simp [hi, hj, hankel]
    rw [sub_eq_zero]
    congr 1
    omega
  rw [he]
  have hs : (s.card : ℝ) ≤ k := by exact_mod_cast card_left m k
  exact (ha.sub ha.transpose).mono (by linarith)

theorem cutoff_thin {c : ℕ → ℝ} (hc : UnitMass c) {a : ℕ}
    {V : Mat (Fin m)} {v : Fin m → ℝ} (hV : Vᵀ * V = 1) (he : hankel m c a = spectral V v)
    {L : ℝ} (hL : 0 ≤ L) (k : ℕ) :
    Thin (disp (spectral V (clip L ∘ v)) (forward m k)) (68 * (k : ℝ)) := by
  have h₁ := forward_thin hc m a k
  have h₂ := backward_thin hc m a k
  rw [he] at h₁ h₂
  exact (clip_displacement hV hL (by positivity) h₁ h₂).mono (by linarith)

end Opposed
end

-- Frobenius.lean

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
end

-- Diagonal.lean

/-!
# Averaging the displaced diagonal entries

Research directed by Sepehr Karimi. Mathematical argument and Lean by OpenAI
Codex (GPT-6.3 Astra). Invalid reflected pairs have value zero. Each valid
entry is counted at most once even if the averaging length exceeds the grid.
-/

set_option autoImplicit false

noncomputable section
namespace Opposed
open Finset Matrix

variable {m k w r : ℕ}

def back (k : ℕ) (i : Fin m) : Fin m := ⟨i.val-k, by omega⟩

def reflected (D : Mat (Fin m)) (k : ℕ) (i : Fin m) :=
  if k ≤ i.val then (if h : i.val+k < m then |D (back k i) ⟨i.val+k,h⟩| else 0) else 0

theorem reflected_of_disp (D : Mat (Fin m)) (k : ℕ) (i : Fin m) (h : k ≤ i.val) :
    |D i i| ≤ reflected D k i + |disp D (forward m k) (back k i) i| := by
  have hb : (back k i).val + k = i.val := Nat.sub_add_cancel h
  rw [disp, Matrix.sub_apply, mul_forward, forward_transpose_left, reflected, if_pos h]
  have ht : (back k i).val + k < m := by omega
  rw [dif_pos ht, show (⟨(back k i).val+k,ht⟩ : Fin m) = i from Fin.ext hb]
  split_ifs with hi
  · have htri (x y : ℝ) : |x| ≤ |y| + |y - x| := by
      simpa only [sub_sub_cancel] using abs_sub y (y-x)
    exact htri _ _
  · simp

theorem sum_diag_one (D : Mat (Fin m)) (k : ℕ)
    (hd : ∀ i, |D i i| ≤ 2) (ht : Thin (disp D (forward m k)) (68 * (k : ℝ))) :
    (∑ i, |D i i|) ≤ (∑ i, reflected D k i) + 70 * (k : ℝ) := by
  let s := univ.filter (fun i : Fin m => k ≤ i.val)
  let t := univ.filter (fun i : Fin m => ¬ k ≤ i.val)
  have hsplit (f : Fin m → ℝ) : (∑ i ∈ s, f i) + (∑ i ∈ t, f i) = ∑ i, f i :=
    sum_filter_add_sum_filter_not _ _ _
  have hu : Set.InjOn (back (m := m) k) ↑s := by
    intro i hi j hj h
    have hi' := (mem_filter.mp hi).2
    have hj' := (mem_filter.mp hj).2
    simp only [back, Fin.mk.injEq] at h
    exact Fin.ext (by omega)
  have h₁ : ∑ i ∈ s, |D i i| ≤ (∑ i, reflected D k i) + 68 * (k : ℝ) := by
    have h := sum_le_sum (s := s) (fun i hi => reflected_of_disp D k i (mem_filter.mp hi).2)
    rw [sum_add_distrib] at h
    exact h.trans (add_le_add
      (sum_le_univ_sum_of_nonneg fun i => by unfold reflected; split_ifs <;> simp)
      (ht.partial s (back k) hu))
  have h₂ : ∑ i ∈ t, |D i i| ≤ 2 * (k : ℝ) := by
    have ht' : t.card ≤ k := by simpa [t] using card_left m k
    have hh := sum_le_card_nsmul t (fun i => |D i i|) 2 (fun i _ => hd i)
    rw [nsmul_eq_mul] at hh
    linarith [show (t.card : ℝ) ≤ k by exact_mod_cast ht']
  rw [← hsplit]
  linarith

/-- Distinctness of every valid reflected entry, used before Cauchy–Schwarz. -/
theorem reflected_squares (D : Mat (Fin m)) (w : ℕ) :
    (∑ p : Fin w × Fin m, reflected D p.1.val p.2 ^ 2) ≤ ∑ i, ∑ j, D i j ^ 2 := by
  let S := univ.filter fun p : Fin w × Fin m =>
    p.1.val ≤ p.2.val ∧ p.2.val + p.1.val < m
  let e (p : Fin w × Fin m) : Fin m × Fin m :=
    (back p.1.val p.2, if h : p.2.val + p.1.val < m then ⟨p.2.val+p.1.val,h⟩ else p.2)
  have he : Set.InjOn e ↑S := by
    intro p hp q hq h
    obtain ⟨hp₁, hp₂⟩ := (mem_filter.mp hp).2
    obtain ⟨hq₁, hq₂⟩ := (mem_filter.mp hq).2
    simp only [e, back, hp₂, hq₂, dif_pos, Prod.mk.injEq, Fin.mk.injEq] at h
    apply Prod.ext <;> apply Fin.ext <;> omega
  have hs : (∑ p : Fin w × Fin m, reflected D p.1.val p.2 ^ 2) =
      ∑ p ∈ S.image e, D p.1 p.2 ^ 2 := by
    rw [sum_image he, show S = _ from rfl, sum_filter]
    refine sum_congr rfl fun p _ => ?_
    by_cases h : p.1.val ≤ p.2.val
    · by_cases hh : p.2.val+p.1.val < m <;> simp [reflected, e, h, hh]
    · simp [reflected, h]
  rw [hs, ← Fintype.sum_prod_type (fun p : Fin m × Fin m => D p.1 p.2 ^ 2)]
  exact sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _

theorem reflected_sum (D : Mat (Fin m)) {L : ℝ} (hL : 0 ≤ L)
    (hf : (∑ i, ∑ j, D i j ^ 2) ≤ m * (2*L)^2)
    (hw : m^2 ≤ w * r^2) :
    (∑ k : Fin w, ∑ i, reflected D k.val i) ≤ (w : ℝ) * (2*r*L) := by
  let f := fun p : Fin w × Fin m => reflected D p.1.val p.2
  have hcs := sum_mul_sq_le_sq_mul_sq univ (fun _ => (1 : ℝ)) f
  simp only [one_mul, one_pow, sum_const, card_univ, Fintype.card_prod, Fintype.card_fin,
    nsmul_eq_mul, mul_one, Nat.cast_mul] at hcs
  have hw' : (m : ℝ)^2 ≤ (w : ℝ) * (r : ℝ)^2 := by exact_mod_cast hw
  have hsq : (∑ p, f p)^2 ≤ ((w : ℝ) * (2*r*L))^2 := by
    refine hcs.trans ((mul_le_mul_of_nonneg_left ((reflected_squares D w).trans hf)
      (by positivity)).trans ?_)
    linarith [mul_le_mul_of_nonneg_right hw' (show 0 ≤ (w : ℝ)*(2*L)^2 by positivity)]
  rw [Fintype.sum_prod_type] at hsq
  exact le_of_sq_le_sq hsq (by positivity)

/-- Averaging gives the diagonal bound at any cutoff, with w r² ≥ m².
Here m denotes the input dimension and w the averaging length. -/
theorem sum_diag_average (D : Mat (Fin m)) {L : ℝ} (hL : 0 ≤ L)
    (hd : ∀ i, |D i i| ≤ 2)
    (hf : (∑ i, ∑ j, D i j ^ 2) ≤ m * (2*L)^2)
    (ht : ∀ k, Thin (disp D (forward m k)) (68 * (k : ℝ)))
    (hw : m^2 ≤ w * r^2) (hw' : 0 < w) :
    (∑ i, |D i i|) ≤ 2 * r * L + 70 * w := by
  have hh (k : Fin w) : (∑ i, |D i i|) ≤ (∑ i, reflected D k.val i) + 70 * (w : ℝ) := by
    refine (sum_diag_one D k.val hd (ht _)).trans (add_le_add le_rfl ?_)
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr k.isLt.le) (by norm_num)
  have h := sum_le_sum (s := univ) (fun k _ => hh k)
  rw [sum_const, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    nsmul_eq_mul] at h
  refine le_of_mul_le_mul_left ?_ (Nat.cast_pos.mpr hw' : 0 < (w : ℝ))
  linarith [reflected_sum D hL hf hw]

theorem clipped_diagonal {c : ℕ → ℝ} (hc : UnitMass c) {a : ℕ}
    {V : Mat (Fin m)} {v : Fin m → ℝ} (hV : Vᵀ * V = 1) (he : hankel m c a = spectral V v)
    {L : ℝ} (hL : 0 ≤ L) (hL' : L ≤ 1) (hw : m^2 ≤ w * r^2) (hw' : 0 < w) :
    (∑ i, |spectral V (clip L ∘ v) i i|) ≤ 2 * r * L + 70 * w := by
  refine sum_diag_average _ hL ?_ ?_ (cutoff_thin hc hV he hL) hw hw'
  · intro i
    exact (clipped_diag hV hL i).trans (by linarith)
  · simpa only [Fintype.card_fin] using
      spectral_frobenius (v := clip L ∘ v) hV (fun i => clip_bound hL (v i))

end Opposed
end

-- Active.lean

/-!
# The active projector, with arbitrary masks

Research directed by Sepehr Karimi. Mathematical argument and Lean by OpenAI
Codex (GPT-6.3 Astra). After removing the large spectral band, the clipped
matrix agrees with the original one. The removed dimensions are charged using
the uniform size bound for the clipped eigenvalues.
-/

set_option autoImplicit false

noncomputable section
namespace Opposed
open Finset Matrix Module

variable {ι : Type} {m r w : ℕ}

section Projected

variable [Fintype ι] [DecidableEq ι]

theorem trace_lower_idempotent {H P : Mat ι} {B : ℝ} (hp : Pᵀ = P) (hp' : P * P = P)
    (h : ∀ x, -B * q 1 x ≤ q H x) : -B * trace P ≤ trace (H * P) := by
  have ht (K : Mat ι) : trace (K * P) = ∑ i, q K (P.col i) := by
    rw [← trace_columns, hp, trace_mul_cycle, hp', trace_mul_comm]
  have h₁ := ht 1
  rw [Matrix.one_mul] at h₁
  rw [h₁, ht H, Finset.mul_sum]
  exact sum_le_sum fun _ _ => h _

theorem projection_cost (W : Space ι) {H : Mat ι} {B : ℝ}
    (h : ∀ x, |q H x| ≤ B * q 1 x) :
    trace (H * proj W) ≤ trace H + B * codim W := by
  have hp : (1 - proj W)ᵀ = 1 - proj W := by rw [transpose_sub, transpose_one, proj_transpose]
  have hp' : (1 - proj W) * (1 - proj W) = 1 - proj W := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, proj_mul, sub_self, sub_zero]
  have ht := trace_lower_idempotent (H := H) (B := B) hp hp'
    (fun x => by rw [neg_mul]; exact (abs_le.mp (h x)).1)
  have hw : trace (1 - proj W) = (codim W : ℝ) := by
    rw [trace_sub, trace_one, proj_trace, sub_eq_iff_eq_add]
    have hh := codim_add W
    rw [finrank_euclideanSpace] at hh
    exact_mod_cast hh.symm
  rw [hw, Matrix.mul_sub, Matrix.mul_one, trace_sub] at ht
  linarith

/-- The matrix of a quadratic form restricted to a set of coordinates. -/
def mask (S : Finset ι) (H : Mat ι) : Mat S := H.submatrix Subtype.val Subtype.val

def embed (S : Finset ι) : Matrix ι S ℝ := shift Subtype.val

theorem mask_eq (S : Finset ι) (H : Mat ι) : mask S H = (embed S)ᵀ * H * embed S :=
  (pull_shift _ _ H).symm

omit [DecidableEq ι] in
theorem mask_trace (S : Finset ι) (H : Mat ι) :
    trace (mask S H) ≤ ∑ i, |H i i| := by
  have ht : trace (mask S H) = ∑ i ∈ S, H i i :=
    (sum_subtype S (fun _ => Iff.rfl) (fun i => H i i)).symm
  rw [ht]
  exact (sum_le_sum fun _ _ => le_abs_self _).trans
    (sum_le_univ_sum_of_nonneg fun _ => abs_nonneg _)

theorem mask_size (S : Finset ι) {V : Mat ι} {v : ι → ℝ} {B : ℝ} (hV : Vᵀ * V = 1)
    (hv : ∀ i, |v i| ≤ B) (x : S → ℝ) :
    |q (mask S (spectral V v)) x| ≤ B * q 1 x := by
  have hi : (embed S)ᵀ * embed S = 1 := isometry_shift Subtype.val_injective
  rw [mask_eq, ← q_rect]
  exact (q_spectral_bound hV hv _).trans (by rw [q_rect, Matrix.mul_one, hi])

/-- The prescribed active subspace intersected with the retained spectral band. -/
def keep (S : Finset ι) (V : Space S) (U : Mat ι) (T : Finset ι) : Space S :=
  V ⊓ (band U Tᶜ).comap (embed S).toEuclideanLin

theorem keep_cost (S : Finset ι) (V : Space S) {U : Mat ι} (hU : Uᵀ * U = 1) (T : Finset ι) :
    codim (keep S V U T) ≤ codim V + T.card := by
  have h := cost_pullback V (band U Tᶜ) (embed S).toEuclideanLin
  rw [band_codim_compl hU] at h
  have h₁ := codim_add V
  have h₂ := codim_add (keep S V U T)
  change finrank ℝ V ≤ finrank ℝ (keep S V U T) + T.card at h
  omega

theorem keep_agree (S : Finset ι) (V : Space S) {U : Mat ι} (hU : Uᵀ * U = 1)
    {T : Finset ι} {v : ι → ℝ} {L : ℝ} (h : ∀ i ∉ T, |v i| ≤ L) :
    mask S (spectral U v) * proj (keep S V U T) =
      mask S (spectral U (clip L ∘ v)) * proj (keep S V U T) := by
  apply Matrix.toEuclideanLin.injective
  ext1 x
  have hx := (proj_mem (keep S V U T) x).2
  have hv : ∀ i ∈ Tᶜ, v i = (clip L ∘ v) i :=
    fun i hi => (clip_agree (h i (mem_compl.mp hi))).symm
  have he := spectral_agree hU hv (Submodule.mem_comap.mp hx)
  rw [mask_eq, mask_eq]
  simp only [apply_product, he]

structure Active (S : Finset ι) (V : Space S) (r : ℕ) (C : Mat S) : Prop where
  psd : C.PosSemidef
  upper : ((1/32 : ℝ) • 1 - C).PosSemidef
  range : ∀ x : Vec S, C.toEuclideanLin x ∈ V
  tr : ((S.card : ℝ) - 2*r) / 32 ≤ trace C

theorem active_scaled (S : Finset ι) (V : Space S) {U : Mat ι} (hU : Uᵀ * U = 1)
    {T : Finset ι} (ht : T.card = r) (hd : codim V ≤ r) :
    Active S V r ((1/32 : ℝ) • proj (keep S V U T)) := by
  have hw : codim (keep S V U T) ≤ 2 * r := by
    have := keep_cost S V hU T
    omega
  refine ⟨(proj_psd _).smul (by norm_num), ?_, ?_, ?_⟩
  · rw [← smul_sub]
    exact (proj_le_one _).smul (by norm_num)
  · intro x
    rw [map_smul, LinearMap.smul_apply]
    exact V.smul_mem _ (proj_mem (keep S V U T) x).1
  · rw [trace_smul, smul_eq_mul, proj_trace]
    have he := codim_add (keep S V U T)
    rw [finrank_euclideanSpace, Fintype.card_coe] at he
    have h : (S.card : ℝ) ≤ 2 * r + (finrank ℝ (keep S V U T) : ℝ) := by
      exact_mod_cast (by omega : S.card ≤ 2*r + finrank ℝ (keep S V U T))
    linarith

end Projected

/-- Complete active cost bound with the same spectral data as the reserve. -/
theorem finite_active (S : Finset (Fin m)) (V : Space S) (hd : codim V ≤ r)
    {c : ℕ → ℝ} (hc : UnitMass c) {a : ℕ}
    {U : Mat (Fin m)} {v : Fin m → ℝ} (hU : Uᵀ * U = 1) (he : hankel m c a = spectral U v)
    {T : Finset (Fin m)} {L : ℝ} (ht : T.card = r) (hL : 0 ≤ L) (hr : 0 < r)
    (hin : ∀ i ∈ T, L ≤ |v i|) (hout : ∀ i ∉ T, |v i| ≤ L)
    (hw : m^2 ≤ w * r^2) (hw' : 0 < w) :
    ∃ C : Mat S, Active S V r C ∧
      trace (mask S (hankel m c a) * C) ≤ (6/32 : ℝ) * r * L + (70/32 : ℝ) * w := by
  obtain ⟨i, hi⟩ := card_pos.mp (ht.symm ▸ hr : 0 < T.card)
  have hL' := (hin i hi).trans (eig_le_one hU he (hankel_q hc _ _) i)
  let D := spectral U (clip L ∘ v)
  let W := keep S V U T
  have hcod : (codim W : ℝ) ≤ 2 * r := by
    have h := keep_cost S V hU T
    exact_mod_cast (show codim W ≤ 2*r by unfold W; omega)
  have hdiag : trace (mask S D) ≤ 2 * r * L + 70 * w :=
    (mask_trace S D).trans (clipped_diagonal hc hU he hL hL' hw hw')
  have hcost : trace (mask S D * proj W) ≤ trace (mask S D) + 2 * L * codim W :=
    projection_cost W (mask_size S hU (fun j => clip_bound hL (v j)))
  refine ⟨(1/32 : ℝ) • proj W, active_scaled S V hU ht hd, ?_⟩
  rw [Matrix.mul_smul, trace_smul, smul_eq_mul, he]
  unfold W
  rw [keep_agree S V hU hout]
  change 1 / 32 * trace (mask S D * proj W) ≤ _
  linarith [mul_le_mul_of_nonneg_left hcod hL]

end Opposed
end

-- Separation.lean

/-!
# Separation and the ordinary antidiagonal map

Research directed by Sepehr Karimi. Mathematical argument and Lean by OpenAI
Codex (GPT-6.3 Astra). A unit of slack allows separation from an open cube.
No compactness or closure assumption is required on the feasible set.
-/

set_option autoImplicit false

noncomputable section
namespace Opposed
open Finset Matrix

variable {ι : Type} {m n r : ℕ}

section Duality

variable [Fintype ι] [DecidableEq ι]

theorem cube_separator (K : Set (ι → ℝ)) (hK : Convex ℝ K) (E : ℝ) (hE : 0 ≤ E)
    (h : ∀ c : ι → ℝ, (∑ i, |c i|) ≤ 1 → ∃ x ∈ K, ∑ i, c i * x i ≤ E) :
    ∃ x ∈ K, ∀ i, |x i| ≤ E + 1 := by
  by_contra hno
  have hd : Disjoint (Metric.ball (0 : ι → ℝ) (E+1)) K := by
    refine Set.disjoint_left.mpr fun x hx hk => hno ⟨x, hk, ?_⟩
    rw [Metric.mem_ball, dist_zero_right] at hx
    intro i
    rw [← Real.norm_eq_abs]
    exact (norm_le_pi_norm x i).trans hx.le
  obtain ⟨f, a, hlo, hhi⟩ := geometric_hahn_banach_open (convex_ball _ _) Metric.isOpen_ball hK hd
  let b (i : ι) := f (Pi.single i 1)
  have hf (x : ι → ℝ) : f x = ∑ i, b i * x i := by
    have hx : (∑ i, x i • (Pi.single i 1 : ι → ℝ)) = x := by
      funext i
      simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [← hx]
    simp only [map_sum, map_smul, smul_eq_mul]
    exact sum_congr rfl fun i _ => mul_comm _ _
  let z := fun i => if 0 ≤ b i then E else -E
  have hz : ‖z‖ ≤ E := by
    apply (pi_norm_le_iff_of_nonneg hE).mpr
    intro i
    simp [z, apply_ite, Real.norm_eq_abs, abs_of_nonneg hE]
  have hza : f z < a := hlo z (by rw [Metric.mem_ball, dist_zero_right]; linarith)
  let D := ∑ i, |b i|
  have hD : 0 ≤ D := sum_nonneg fun _ _ => abs_nonneg _
  have hfz : f z = D * E := by
    rw [hf]
    unfold D z
    rw [Finset.sum_mul]
    refine sum_congr rfl fun i _ => ?_
    split_ifs with h
    · rw [abs_of_nonneg h]
    · rw [abs_of_neg (by linarith : b i < 0)]
      ring
  let c := fun i => b i / D
  have hc : ∑ i, |c i| ≤ 1 := by
    simp only [c, abs_div, abs_of_nonneg hD, ← Finset.sum_div]
    change D / D ≤ 1
    rcases hD.eq_or_lt with hD | hD
    · rw [← hD]
      norm_num
    · exact le_of_eq (div_self hD.ne')
  obtain ⟨x, hx, hx'⟩ := h c hc
  have he (i : ι) : D * c i = b i := by
    rcases hD.eq_or_lt with hh | hh
    · have hle : |b i| ≤ D := single_le_sum (fun j _ => abs_nonneg (b j)) (mem_univ i)
      have hb : b i = 0 := abs_nonpos_iff.mp (by linarith)
      rw [← hh, zero_mul, hb]
    · unfold c
      field_simp
  have hfx : f x = D * ∑ i, c i * x i := by
    rw [hf, Finset.mul_sum]
    exact sum_congr rfl fun i _ => by rw [← mul_assoc, he]
  have hh := hhi x hx
  rw [hfz] at hza
  rw [hfx] at hh
  exact (not_lt.mpr (hh.trans (mul_le_mul_of_nonneg_left hx' hD))) hza

end Duality

section Ordinary

/-- Zero extension of a finite coefficient vector. -/
def extend (c : Fin m → ℝ) (t : ℕ) : ℝ := ∑ h : Fin m, if h.val = t then c h else 0

theorem extend_unit {c : Fin m → ℝ} (hc : ∑ h, |c h| ≤ 1) : UnitMass (extend c) := by
  intro S
  unfold extend
  refine (sum_le_sum fun _ _ => abs_sum_le_sum_abs _ _).trans ?_
  rw [sum_comm]
  refine (sum_le_sum ?_).trans hc
  intro h _
  simp only [apply_ite (f := abs), abs_zero, sum_ite_eq]
  split_ifs <;> simp

/-- Ordinary pair sums on a chart u, including diagonal entries. -/
def anti [Fintype ι] (u : ι → ℕ) (A : Mat ι) (h : ℕ) :=
  ∑ i, ∑ j, if u i + u j = h then A i j else 0

def dualMatrix (u : ι → ℕ) (c : ℕ → ℝ) : Mat ι :=
  Matrix.of fun i j => c (u i + u j)

theorem dualMatrix_trace [Fintype ι] (u : ι → ℕ) (c : Fin m → ℝ) (A : Mat ι) :
    trace (dualMatrix u (extend c) * A) = ∑ h : Fin m, c h * anti u A h.val := by
  simp only [Matrix.trace, diag_apply, Matrix.mul_apply, dualMatrix, Matrix.of_apply,
    extend, anti, Finset.sum_mul, Finset.mul_sum]
  conv_lhs =>
    rw [sum_comm]
    enter [2, j]
    rw [sum_comm]
  rw [sum_comm]
  refine sum_congr rfl fun h _ => sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [Nat.add_comm (u j) (u i)]
  by_cases he : u i + u j = h.val
  · simp [he]
  · simp [he, Ne.symm he]

theorem anti_blend [Fintype ι] (u : ι → ℕ) (A B : Mat ι) (a b : ℝ) (h : ℕ) :
    anti u (a • A + b • B) h = a * anti u A h + b * anti u B h := by
  simp only [anti, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum,
    ← sum_add_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  split_ifs <;> ring

def activeSite (S : Finset (Core n)) (i : S) : ℕ := 2*n+i.val.val

def combined (S : Finset (Core n)) (A : Mat S) (B : Mat (Site n)) (h : ℕ) :=
  anti (activeSite S) A h + anti Fin.val B h

theorem active_dual (S : Finset (Core n)) (c : ℕ → ℝ) :
    mask S (central n c) = dualMatrix (activeSite S) c := by
  ext i j
  simp only [mask, central, hankel, submatrix_apply, Matrix.of_apply, dualMatrix, activeSite]
  congr 1
  omega

theorem reserve_dual (n : ℕ) (c : ℕ → ℝ) : wide n c = dualMatrix Fin.val c := by
  ext i j
  simp [wide, hankel, dualMatrix]

theorem combined_trace (S : Finset (Core n)) (c : Fin (12*n) → ℝ)
    (A : Mat S) (B : Mat (Site n)) :
    trace (mask S (central n (extend c)) * A) + trace (wide n (extend c) * B) =
      ∑ h : Fin (12*n), c h * combined S A B h.val := by
  rw [active_dual, reserve_dual, dualMatrix_trace, dualMatrix_trace, ← sum_add_distrib]
  exact sum_congr rfl fun _ _ => (mul_add _ _ _).symm

theorem combined_outside (S : Finset (Core n)) (A : Mat S) (B : Mat (Site n))
    {h : ℕ} (hh : 12*n ≤ h) : combined S A B h = 0 := by
  have h₁ (i j : S) : activeSite S i + activeSite S j ≠ h := by
    unfold activeSite
    omega
  have h₂ (i j : Site n) : i.val + j.val ≠ h := by omega
  simp [combined, anti, h₁, h₂]

end Ordinary
end Opposed
end

-- Covariance.lean

/-!
# The finite ordinary Hankel covariance lemma

Research directed by Sepehr Karimi. Mathematical argument and Lean by OpenAI
Codex (GPT-6.3 Astra). This is a local formalization of a finite matrix lemma.
It makes no assertion about the rest of the inverse Erdős–Fuchs construction.
-/

set_option autoImplicit false

noncomputable section
namespace Opposed
open Finset Matrix Module

variable {ι : Type} {n r w : ℕ} {a b : ℝ}

section Feasibility

theorem blend_upper {x y z : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b=1)
    (hx : x ≤ z) (hy : y ≤ z) : a*x + b*y ≤ z := by
  have h := add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)
  rwa [← add_mul, hab, one_mul] at h

theorem blend_lower {x y z : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b=1)
    (hx : z ≤ x) (hy : z ≤ y) : z ≤ a*x + b*y := by
  have h := add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)
  rwa [← add_mul, hab, one_mul] at h

theorem blend_psd {P A B : Mat ι} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b=1)
    (hA : (P-A).PosSemidef) (hB : (P-B).PosSemidef) :
    (P - (a • A + b • B)).PosSemidef := by
  have h := (hA.smul ha).add (hB.smul hb)
  rwa [smul_sub, smul_sub, ← add_sub_add_comm, ← add_smul, hab, one_smul] at h

theorem blend_range [Fintype ι] [DecidableEq ι] {V : Space ι} {A B : Mat ι}
    (hA : ∀ x : Vec ι, A.toEuclideanLin x ∈ V) (hB : ∀ x : Vec ι, B.toEuclideanLin x ∈ V)
    (a b : ℝ) (x : Vec ι) : (a • A + b • B).toEuclideanLin x ∈ V := by
  rw [map_add, map_smul, map_smul, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply]
  exact V.add_mem (V.smul_mem _ (hA x)) (V.smul_mem _ (hB x))

theorem Active.blend [Fintype ι] [DecidableEq ι]
    {S : Finset ι} {V : Space S} {A B : Mat S} (hA : Active S V r A) (hB : Active S V r B)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b=1) : Active S V r (a • A + b • B) := by
  refine ⟨(hA.psd.smul ha).add (hB.psd.smul hb),
    blend_psd ha hb hab hA.upper hB.upper, blend_range hA.range hB.range _ _, ?_⟩
  rw [trace_add, trace_smul, trace_smul, smul_eq_mul, smul_eq_mul]
  exact blend_lower ha hb hab hA.tr hB.tr

theorem Envelope.blend {A B : Mat (Site n)} (hA : Envelope r A) (hB : Envelope r B)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b=1) : Envelope r (a • A + b • B) := by
  intro m hm h
  obtain ⟨u, hu, hu', h₁⟩ := hA m h
  obtain ⟨v, hv, hv', h₂⟩ := hB m h
  refine ⟨fun k => a * u k + b * v k, fun k => ?_, ?_, ?_⟩
  · exact ⟨add_nonneg (mul_nonneg ha (hu k).1) (mul_nonneg hb (hv k).1),
      blend_upper ha hb hab (hu k).2 (hv k).2⟩
  · rw [sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    exact blend_upper ha hb hab hu' hv'
  · intro z
    rw [q_add, q_smul, q_smul]
    refine (add_le_add (mul_le_mul_of_nonneg_left (h₁ z) ha)
      (mul_le_mul_of_nonneg_left (h₂ z) hb)).trans (le_of_eq ?_)
    simp only [Finset.mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun _ _ => by ring

theorem Admissible.blend [NeZero n] {V : Space (Site n)} {A B : Mat (Site n)}
    (hA : Admissible V r A) (hB : Admissible V r B)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b=1) : Admissible V r (a • A + b • B) := by
  refine ⟨(hA.psd.smul ha).add (hB.psd.smul hb),
    blend_psd ha hb hab hA.half hB.half, blend_range hA.range hB.range _ _, ?_, ?_, ?_,
    hA.common.blend hB.common ha hb hab⟩
  · intro i
    rw [Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul]
    exact blend_upper ha hb hab (hA.diagonal i) (hB.diagonal i)
  · rw [trace_add, trace_smul, trace_smul, smul_eq_mul, smul_eq_mul]
    exact blend_upper ha hb hab hA.tr hB.tr
  · intro z
    rw [q_add, q_smul, q_smul]
    exact blend_upper ha hb hab (hA.fourier z) (hB.fourier z)

end Feasibility

variable [NeZero n]

/-- Attainable combined antidiagonal lists, with all the Fourier tests already
imposed. The cube will be intersected with this particular convex set. -/
def attainable (S : Finset (Core n)) (V : Space S) (W : Space (Site n)) (r : ℕ) :
    Set (Fin (12*n) → ℝ) :=
  {x | ∃ (A : Mat S) (B : Mat (Site n)), Active S V r A ∧ Admissible W r B ∧
        x = fun h => combined S A B h.val}

theorem attainable_convex (S : Finset (Core n)) (V : Space S) (W : Space (Site n)) (r : ℕ) :
    Convex ℝ (attainable S V W r) := by
  intro x hx y hy a b ha hb hab
  obtain ⟨A, B, hA, hB, rfl⟩ := hx
  obtain ⟨C, D, hC, hD, rfl⟩ := hy
  refine ⟨a • A + b • C, a • B + b • D, hA.blend hC ha hb hab, hB.blend hD ha hb hab, ?_⟩
  funext h
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, combined, anti_blend]
  ring

def dualCost (n w : ℕ) := (70/32 : ℝ) * w + 2 * logCost n

omit [NeZero n] in
theorem dualCost_nonneg (n w : ℕ) : 0 ≤ dualCost n w :=
  add_nonneg (by positivity) (mul_nonneg (by norm_num) (logCost_nonneg _))

/-- A pair for one dual direction. There are no analytic or spectral
hypotheses on the chosen direction beyond the unit mass ceiling. -/
theorem dual_covariance (S : Finset (Core n)) (V : Space S) (W : Space (Site n))
    (hr : 0 < r) (hr' : r ≤ 2*n) (hd : codim V ≤ r) (he : 8 * codim W ≤ r)
    (hw : (2*n)^2 ≤ w * r^2) (hw' : 0 < w)
    {c : ℕ → ℝ} (hc : UnitMass c) :
    ∃ (A : Mat S) (B : Mat (Site n)), Active S V r A ∧ Admissible W r B ∧
      trace (mask S (central n c) * A) + trace (wide n c * B) ≤ dualCost n w := by
  obtain ⟨U, v, T, L, B, hU, hH, hT, hL, hin, hout, hB, hb⟩ := finite_reserve W hc hr hr'
  obtain ⟨A, hA, ha⟩ := finite_active S V hd hc hU (a := 4*n) hH hT hL hr hin hout hw hw'
  exact ⟨A, B, hA, hB, cancellation hL he ha hb⟩

/-- One pair, simultaneously for every ordinary antidiagonal. -/
theorem covariance_with_window (S : Finset (Core n)) (V : Space S) (W : Space (Site n))
    (hr : 0 < r) (hr' : r ≤ 2*n) (hd : codim V ≤ r) (he : 8 * codim W ≤ r)
    (hw : (2*n)^2 ≤ w * r^2) (hw' : 0 < w) :
    ∃ (A : Mat S) (B : Mat (Site n)), Active S V r A ∧ Admissible W r B ∧
      ∀ h : ℕ, |combined S A B h| ≤ dualCost n w + 1 := by
  have hh (c : Fin (12*n) → ℝ) (hc : ∑ h, |c h| ≤ 1) :
      ∃ x ∈ attainable S V W r, ∑ h, c h * x h ≤ dualCost n w := by
    obtain ⟨A, B, hA, hB, h⟩ := dual_covariance S V W hr hr' hd he hw hw' (extend_unit hc)
    rw [combined_trace] at h
    exact ⟨_, ⟨A, B, hA, hB, rfl⟩, h⟩
  obtain ⟨x, ⟨A, B, hA, hB, rfl⟩, hx⟩ := cube_separator _
    (attainable_convex S V W r) (dualCost n w) (dualCost_nonneg _ _) hh
  refine ⟨A, B, hA, hB, fun h => ?_⟩
  rcases lt_or_ge h (12*n) with h₁ | h₁
  · exact hx ⟨h,h₁⟩
  · rw [combined_outside S A B h₁, abs_zero]
    exact add_nonneg (dualCost_nonneg _ _) zero_le_one

def window (n r : ℕ) := ⌈((2 * (n : ℝ)) / r)^2⌉₊

theorem window_spec (hr : 0 < r) : (2*n)^2 ≤ window n r * r^2 ∧ 0 < window n r := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hr₀ : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  constructor
  · have h : ((2 * (n : ℝ)) / r)^2 ≤ (window n r : ℝ) := Nat.le_ceil _
    rw [div_pow, div_le_iff₀ (by positivity)] at h
    exact_mod_cast h
  · exact Nat.ceil_pos.mpr (by positivity)

/-- Finite ordinary Hankel covariance, with explicit constants and N = 2n.
The subspaces and the active mask are arbitrary. In particular no assumption
on the distribution of the missing sites enters the proof. -/
theorem covariance (S : Finset (Core n)) (V : Space S) (W : Space (Site n))
    (hr : 0 < r) (hr' : r ≤ 2*n) (hd : codim V ≤ r) (he : 8 * codim W ≤ r) :
    ∃ (A : Mat S) (B : Mat (Site n)), Active S V r A ∧ Admissible W r B ∧
      ∀ h : ℕ, |combined S A B h| ≤
        (70/32 : ℝ) * ⌈((2 * (n : ℝ)) / r)^2⌉₊ +
        16 * Real.pi * (1 + Real.log (2 * (n : ℝ))) + 1 := by
  obtain ⟨hw, hw'⟩ := window_spec (n := n) hr
  obtain ⟨A, B, hA, hB, h⟩ := covariance_with_window S V W hr hr' hd he hw hw'
  refine ⟨A, B, hA, hB, fun j => (h j).trans (le_of_eq ?_)⟩
  unfold dualCost window logCost
  push_cast
  ring

end Opposed
end

-- Ordinary.lean

/-!
# Physical integer coordinates

Research directed by Sepehr Karimi. Mathematical argument and Lean by OpenAI
Codex (GPT-6.3 Astra). This interface makes the common integer translation and
the normalization of the Fourier vectors explicit. It covers negative sites.
-/

set_option autoImplicit false

noncomputable section
namespace Opposed
open Finset Matrix
open scoped ComplexConjugate

variable {ι : Type} {n m r : ℕ}

/-- The reserve starts at t. The original interval starts at t + 2n. -/
def integerAnti [Fintype ι] (t : ℤ) (u : ι → ℕ) (A : Mat ι) (h : ℤ) : ℝ :=
  ∑ i, ∑ j, if (t + u i) + (t + u j) = h then A i j else 0

theorem integerAnti_eq [Fintype ι] (t : ℤ) (u : ι → ℕ) (A : Mat ι) (h : ℤ) :
    integerAnti t u A h = if 2*t ≤ h then anti u A (h-2*t).toNat else 0 := by
  by_cases hh : 2*t ≤ h
  · rw [if_pos hh, anti, integerAnti]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    simp only [show (t + u i) + (t + u j) = h ↔ u i + u j = (h-2*t).toNat by omega]
  · have he (i j : ι) : (t + u i) + (t + u j) ≠ h := by omega
    simp [integerAnti, hh, he]

section Transform

variable [NeZero m]

/-- Physical-coordinate Fourier transform. The value of stdAddChar at d
is exp(2π i d/m). Only the Fourier phase uses modular arithmetic. -/
def fourierAt (t : ℤ) (z : Site n → ℝ) (k : ZMod m) :=
  (∑ i : Site n, ZMod.stdAddChar (-(((t : ZMod m) + (i.val : ZMod m)) * k)) * (z i : ℂ)) /
    (Real.sqrt m : ℂ)

omit [NeZero m] in
theorem reserve_embedding (hm : 6*n ≤ m) :
    Function.Injective (fun i : Site n => (i.val : ZMod m)) := by
  intro i j h
  have hh := congrArg ZMod.val h
  dsimp at hh
  rw [ZMod.val_natCast_of_lt (i.isLt.trans_le hm), ZMod.val_natCast_of_lt (j.isLt.trans_le hm)] at hh
  exact Fin.ext hh

theorem raw_pad (hm : 6*n ≤ m) (z : Site n → ℝ) (k : ZMod m) :
    raw (pad z) k = ∑ i : Site n, ZMod.stdAddChar (-((i.val : ZMod m)*k)) * (z i : ℂ) := by
  let e := fun i : Site n => (i.val : ZMod m)
  have he : Set.InjOn e ↑(univ : Finset (Site n)) := (reserve_embedding hm).injOn
  unfold raw
  rw [← sum_subset (subset_univ (univ.image e)) (by
    intro x _ hx
    have h : ¬ x.val < 6*n := by
      intro h
      exact hx (mem_image.mpr ⟨⟨x.val,h⟩, mem_univ _, ZMod.natCast_zmod_val x⟩)
    simp [pad, h]), sum_image he]
  exact sum_congr rfl fun i _ => by
    simp only [e, pad_apply hm, wave, AddChar.map_neg_eq_conj]

theorem fourierAt_power (hm : 6*n ≤ m) (t : ℤ) (z : Site n → ℝ) (k : ZMod m) :
    ‖fourierAt t z k‖ ^ 2 = power (pad z) k := by
  have he : fourierAt t z k =
      ZMod.stdAddChar (-((t : ZMod m)*k)) * raw (pad z) k / (Real.sqrt m : ℂ) := by
    rw [fourierAt, raw_pad hm, Finset.mul_sum]
    congr 1
    refine sum_congr rfl fun i _ => ?_
    rw [add_mul, neg_add, AddChar.map_add_eq_mul, mul_assoc]
  rw [he, ← Complex.normSq_eq_norm_sq, Complex.normSq_div, Complex.normSq_mul,
    Complex.normSq_ofReal, Real.mul_self_sqrt (Nat.cast_nonneg _), power,
    Complex.normSq_eq_norm_sq, ZMod.stdAddChar_apply, Circle.norm_coe, one_pow, one_mul]

end Transform

variable [NeZero n]

/-- All ordinary sums in physical coordinates, including the norm and
trace bounds stated in the paper. The same pair works for every translation t. -/
theorem ordinary_covariance (S : Finset (Core n)) (V : Space S) (W : Space (Site n))
    (hr : 0 < r) (hr' : r ≤ 2*n) (hd : codim V ≤ r) (he : 8 * codim W ≤ r) :
    ∃ (A : Mat S) (B : Mat (Site n)),
      A.PosSemidef ∧ (1-A).PosSemidef ∧
      (∀ x, A.toEuclideanLin x ∈ V) ∧ ((S.card : ℝ) - 2*r)/32 ≤ trace A ∧
      B.PosSemidef ∧ (1-B).PosSemidef ∧
      (∀ x, B.toEuclideanLin x ∈ W) ∧ (∀ j, B j j ≤ (r : ℝ)/(2*n)) ∧
      (∀ (t : ℤ) z, q B z ≤ 8 * largest r (fun k : ZMod (8*n) => ‖fourierAt t z k‖^2)) ∧
      (∀ t h : ℤ, |integerAnti t (activeSite S) A h + integerAnti t Fin.val B h| ≤
        (70/32 : ℝ) * ⌈((2 * (n : ℝ)) / r)^2⌉₊ +
        16 * Real.pi * (1 + Real.log (2 * (n : ℝ))) + 1) := by
  obtain ⟨A, B, hA, hB, h⟩ := covariance S V W hr hr' hd he
  refine ⟨A, B, hA.psd, ?_, hA.range, hA.tr, hB.psd, ?_, hB.range, hB.diagonal, ?_, ?_⟩
  · have hp := hA.upper.add ((PosSemidef.one (n := S) (R := ℝ)).smul (by norm_num : (0:ℝ) ≤ 31/32))
    rwa [show (1/32 : ℝ) • 1 - A + (31/32 : ℝ) • 1 = 1-A by module] at hp
  · have hp := hB.half.add
      ((PosSemidef.one (n := Site n) (R := ℝ)).smul (by norm_num : (0:ℝ) ≤ 1/2))
    rwa [show (1/2 : ℝ) • 1 - B + (1/2 : ℝ) • 1 = 1-B by module] at hp
  · intro t z
    have hh : (fun k : ZMod (8*n) => ‖fourierAt t z k‖^2) = power (m := 8*n) (pad z) :=
      funext (fun _ => fourierAt_power (by omega) _ _ _)
    rw [hh]
    exact hB.fourier z
  · intro t h'
    rw [integerAnti_eq, integerAnti_eq]
    split_ifs
    · exact h _
    · rw [add_zero, abs_zero]
      exact (abs_nonneg _).trans (h 0)

end Opposed
end
