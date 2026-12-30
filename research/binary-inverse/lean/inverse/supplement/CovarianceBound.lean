/-
Formal supplement to the binary inverse manuscript, 29 December 2026.
Sepehr Karimi directed the research. OpenAI Codex (GPT-6.3 Astra)
developed the argument, Lean formalization and verification.
-/
import Ordinary

set_option autoImplicit false
open Opposed Matrix Finset
namespace InverseReview

/-- The covariance estimate in the paper's range. Write N = 2n.
The central sites start at t + N and the reserve starts at t.
Both sums run over the original integer positions. -/
theorem covariance_bound {n r : ℕ} [NeZero n]
    (S : Finset (Fin (2*n))) (V : Space S) (W : Space (Fin (6*n)))
    (hr : 1 ≤ r) (hr' : r < 2*n) (hv : 16 * codim V ≤ r) (hw : 16 * codim W ≤ r) :
    ∃ (A : Matrix S S ℝ) (B : Matrix (Fin (6*n)) (Fin (6*n)) ℝ),
      A.PosSemidef ∧ (1-A).PosSemidef ∧ (∀ x, A.toEuclideanLin x ∈ V) ∧
      ((S.card : ℝ) - 2*r)/32 ≤ trace A ∧
      B.PosSemidef ∧ (1-B).PosSemidef ∧ (∀ x, B.toEuclideanLin x ∈ W) ∧
      (∀ j, B j j ≤ (r : ℝ)/(2*n)) ∧
      (∀ (t : ℤ) (z : Fin (6*n) → ℝ),
        (∑ i, ∑ j, z i * (B i j * z j)) ≤
          8 * largest r (fun k : ZMod (8*n) => ‖fourierAt t z k‖^2)) ∧
      (∀ t h : ℤ,
        |(∑ i, ∑ j, if (t + (2*n + i.val.val : ℕ)) + (t + (2*n + j.val.val : ℕ)) = h
                      then A i j else 0) +
         (∑ i, ∑ j, if (t + i.val) + (t + j.val) = h then B i j else 0)| ≤
        (6 + 16 * Real.pi) * (((2 * (n : ℝ)) / r)^2 + Real.log (4 * (n : ℝ)))) := by
  obtain ⟨A,B,hA,hA',av,at',hB,hB',bw,diag,energy,anti⟩ :=
    ordinary_covariance S V W hr hr'.le (by omega) (by omega)
  refine ⟨A,B,hA,hA',av,at',hB,hB',bw,diag,?_,?_⟩
  · intro t z
    simpa only [q, dotProduct, mulVec, Finset.mul_sum] using energy t z
  · intro t h
    refine (anti t h).trans ?_
    let x : ℝ := ((2 * (n : ℝ)) / r)^2
    have nr : (r : ℝ) < 2 * n := by exact_mod_cast hr'
    have rp : (1 : ℝ) ≤ r := by exact_mod_cast hr
    have hx : 1 ≤ x := one_le_pow₀ ((one_le_div (by linarith : (0:ℝ) < r)).mpr nr.le)
    have hc : (⌈x⌉₊ : ℝ) < x + 1 := Nat.ceil_lt_add_one (by linarith)
    have hm : Real.log (2 * (n : ℝ)) ≤ Real.log (4 * (n : ℝ)) :=
      Real.log_le_log (by linarith) (by linarith)
    have hl : 0 ≤ Real.log (4 * (n : ℝ)) := Real.log_nonneg (by linarith)
    have hg := mul_le_mul_of_nonneg_left (add_le_add hx hm)
      (by positivity : 0 ≤ 16 * Real.pi)
    dsimp [x] at *
    linarith

end InverseReview
