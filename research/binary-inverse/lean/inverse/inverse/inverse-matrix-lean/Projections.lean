import Energy
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.LinearAlgebra.Trace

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
