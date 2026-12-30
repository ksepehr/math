import Corners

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
