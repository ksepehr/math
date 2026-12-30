import Divided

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
