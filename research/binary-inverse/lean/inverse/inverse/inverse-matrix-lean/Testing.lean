import Profile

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
