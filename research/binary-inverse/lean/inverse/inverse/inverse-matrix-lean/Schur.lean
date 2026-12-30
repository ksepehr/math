import Reserve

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
