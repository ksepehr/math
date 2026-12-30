import Opposed
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Algebra.BigOperators.Field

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
