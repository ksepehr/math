/-
Cyclic Fuglede, the later-column witness in the mixed-order argument.

Research direction: Sepehr Karimi.
Mathematics, formalization and explanatory text: OpenAI Codex (GPT-6.3 Astra).
-/
import PacketFourier

/-!
The prior cyclotomic and column-restriction arguments supply the comparisons
in `Masks`. We first invert *all* p-letter frequencies, so equality of
the open-arm sums and their vanishing need not be separate hypotheses.
-/

noncomputable section

open Finset
open scoped ComplexConjugate

namespace CF.Fourier

variable {p : ℕ}

/-- Fourier transform in the first p letter. -/
def transform (G : Fin p → ℂ) (t : ℕ) : ℂ :=
  ∑ i, G i * (root p ^ i.val) ^ t

theorem inverse (G : Fin p → ℂ) (r : Fin p) :
    (∑ t ∈ range p, transform G t * conj ((root p ^ r.val) ^ t)) =
      (p : ℂ) * G r := by
  have hp := Nat.zero_lt_of_lt r.isLt
  unfold transform
  simp_rw [sum_mul]
  rw [sum_comm]
  calc
    _ = ∑ i : Fin p, G i * (if r = i then (p : ℂ) else 0) := by
      apply sum_congr rfl
      intro i _
      simp_rw [mul_assoc, ← mul_sum]
      rw [letter_kernel hp i.isLt r.isLt]
      simp only [Fin.val_inj]
    _ = _ := by simp [mul_ite, mul_comm]

theorem nonzero_letters (r : Fin p) (hr : r.val ≠ 0) :
    (∑ t ∈ (range p).erase 0, conj ((root p ^ r.val) ^ t)) = -1 := by
  have hp := Nat.zero_lt_of_lt r.isLt
  have h : (∑ t ∈ range p, conj ((root p ^ r.val) ^ t)) = 0 := by
    simpa [hr] using letter_kernel hp hp r.isLt
  rw [← sum_erase_add _ _ (mem_range.mpr hp)] at h
  simpa only [pow_zero, map_one] using eq_neg_of_add_eq_zero_left h

/-- Inversion when the transform is constant off zero. -/
theorem open_value (G : Fin p → ℂ) (r : Fin p) (hr : r.val ≠ 0) (c : ℂ)
    (h : ∀ t < p, t ≠ 0 → transform G t = c) :
    (p : ℂ) * G r = (∑ i, G i) - c := by
  have hp := Nat.zero_lt_of_lt r.isLt
  rw [← inverse G r, ← sum_erase_add _ _ (mem_range.mpr hp)]
  have e : ∀ t ∈ (range p).erase 0, transform G t * conj ((root p ^ r.val) ^ t) =
      c * conj ((root p ^ r.val) ^ t) := by
    intro t ht
    rw [h t (mem_range.mp (mem_erase.mp ht).2) (mem_erase.mp ht).1]
  rw [sum_congr rfl e, ← mul_sum, nonzero_letters r hr]
  simp only [transform, pow_zero, mul_one, map_one]
  ring

/-- The later column has q-character sums S, O and O' at the other tags.
G encodes the first p letters of R. The sign of the mixed column is σ and
the sign of the later column is τ. The alternatives are distinct column
parities and equal column parities, respectively. All p multipliers are
needed, as supplied by independent unit conjugation in the paper. -/
structure Masks (G : Fin p → ℂ) (σ : ℂ) where
  S : ℂ
  O : ℂ
  O' : ℂ
  τ : ℂ
  total : (∑ i, G i) = S
  first : S = -τ * O
  second : S = -τ * O'
  comparison : (∀ t < p, t ≠ 0 → transform G t = S) ∨
    (∀ t < p, t ≠ 0 → transform G t + S + σ * τ * (O + O') = 0)

/-- Both parities in (witness), including the sign-sensitive coefficient. -/
theorem witness {G : Fin p → ℂ} {σ : ℂ} (M : Masks G σ)
    (r : Fin p) (hr : r.val ≠ 0) :
    G r = 0 ∨ (p : ℂ) * G r = 2 * (1 - σ) * M.S := by
  rcases M.comparison with hd | he
  · left
    have h := open_value G r hr M.S hd
    rw [M.total, sub_self] at h
    exact (mul_eq_zero.mp h).resolve_left
      (Nat.cast_ne_zero.mpr (Nat.zero_lt_of_lt r.isLt).ne')
  · right
    have hc : ∀ t < p, t ≠ 0 → transform G t = (2 * σ - 1) * M.S := by
      intro t ht h0
      have h := he t ht h0
      have hg : σ * M.τ * (M.O + M.O') = -(σ * (M.S + M.S)) := by
        calc
          _ = -(σ * ((-M.τ * M.O) + (-M.τ * M.O'))) := by ring
          _ = _ := by rw [← M.first, ← M.second]
      rw [hg, ← sub_eq_add_neg, sub_eq_zero] at h
      rw [eq_sub_of_add_eq h]
      ring
    rw [open_value G r hr _ hc, M.total]
    ring

theorem positive_witness {G : Fin p → ℂ} (M : Masks G 1)
    (r : Fin p) (hr : r.val ≠ 0) : G r = 0 := by
  rcases witness M r hr with h | h
  · exact h
  · rw [sub_self, mul_zero, zero_mul] at h
    exact (mul_eq_zero.mp h).resolve_left
      (Nat.cast_ne_zero.mpr (Nat.zero_lt_of_lt r.isLt).ne')

theorem negative_witness {G : Fin p → ℂ} (M : Masks G (-1))
    (r : Fin p) (hr : r.val ≠ 0) (h : G r ≠ 0) :
    (p : ℂ) * G r = 4 * M.S := by
  rw [(witness M r hr).resolve_left h]
  ring

variable {q : ℕ} {X Y : Type} [Fintype X] [Fintype Y]
  (a : X → ℕ → Fin q) (b : Y → ℕ → Fin q)

/-- Actual sums of the two chosen open arms occur among the p-letter
coefficients in the positive-sign comparisons. -/
def Later (r s : Fin p) (h : ℕ) : Prop :=
  ∀ t ∈ indices q h, ∃ G : Fin p → ℂ, Nonempty (Masks G 1) ∧
    G r = (∑ x, phase a h x ^ t) ∧ G s = (∑ y, phase b h y ^ t)

theorem witness_split {r s : Fin p} (hr : r.val ≠ 0) (hs : s.val ≠ 0)
    {h : ℕ} (H : Later a b r s h) :
    Tree.Uniform a h ∧ Tree.Uniform b h := by
  constructor
  · apply uniform_of_zero
    intro t ht
    obtain ⟨G, ⟨M⟩, hG, _⟩ := H t ht
    exact hG.symm.trans (positive_witness M r hr)
  · apply uniform_of_zero
    intro t ht
    obtain ⟨G, ⟨M⟩, _, hG⟩ := H t ht
    exact hG.symm.trans (positive_witness M s hs)

end CF.Fourier
