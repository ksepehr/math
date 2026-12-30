import Defects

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
