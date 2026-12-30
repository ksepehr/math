/-
Cyclic Fuglede, Fourier formulation of the positive-sign obstruction.

Research direction: Sepehr Karimi.
Mathematics, formalization and explanatory text: OpenAI Codex (GPT-6.3 Astra).
-/
import PacketWitness

/-!
Here the two kernel laws are derived from explicit sums of the complete
low-order frequency orbits. The remaining hypotheses are those on the
frozen frame, its comparison with a second arm, the individual column
comparisons and foreign rank on the first arm. This file does not assert
that an arbitrary spectral pair yields such data.
-/

noncomputable section

open Finset
open scoped ComplexConjugate

namespace CF.Fourier

variable {p q : ℕ} {X Y : Type}

/-- First p order, with the trivial character removed. -/
def firstOrbit (r s : Fin p) : ℂ :=
  ∑ i ∈ (range p).erase 0, (root p ^ r.val) ^ i * conj ((root p ^ s.val) ^ i)

def firstFactor (r s : Fin p) : ℝ :=
  if s = r then (p : ℝ) - 1 else -1

theorem firstOrbit_eq (r s : Fin p) : firstOrbit r s = (firstFactor r s : ℂ) := by
  have hp := Nat.zero_lt_of_lt r.isLt
  have h := letter_kernel hp r.isLt s.isLt
  rw [← sum_erase_add _ _ (mem_range.mpr hp)] at h
  unfold firstOrbit firstFactor
  rw [eq_sub_of_add_eq h]
  simp only [pow_zero, map_one, mul_one, Fin.val_inj]
  split <;> simp

variable (a : X → ℕ → Fin q) (b : Y → ℕ → Fin q)

/-- Two complete orbits at a given new q order. The two weights are per
frequency after the first common q letter has been removed. -/
def band (r s : Fin p) (α β : ℝ) (h : ℕ) (x : X) (y : Y) : ℂ :=
  ∑ t ∈ indices q h,
    ((α : ℂ) * phase a h x ^ t * conj (phase b h y ^ t) +
      ∑ i ∈ (range p).erase 0, (β : ℂ) * ((root p ^ r.val) ^ i * phase a h x ^ t) *
        conj ((root p ^ s.val) ^ i * phase b h y ^ t))

theorem band_eq (r s : Fin p) (α β : ℝ) (h : ℕ) (x : X) (y : Y) :
    band a b r s α β h x y =
      ((α : ℂ) + (β : ℂ) * firstOrbit r s) * orbit a b h x y := by
  unfold band orbit
  rw [mul_sum]
  apply sum_congr rfl
  intro t _
  rw [add_mul, ← mul_assoc (α : ℂ), firstOrbit, mul_sum, sum_mul]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [map_mul]
  ring

/-- Low-order contribution through h additional q letters. The constant
weight one and the first mixed packet of total weight z per nonzero
p-letter frequency already act as constants on each arm. -/
def low (r s : Fin p) (z : ℝ) (α β : ℕ → ℝ) (h : ℕ) (x : X) (y : Y) : ℂ :=
  1 + (z : ℂ) * firstOrbit r s + ∑ i ∈ range h, band a b r s (α i) (β i) i x y

def scaled (q : ℕ) (α : ℕ → ℝ) (h : ℕ) : ℝ := (q : ℝ) ^ h * α h

/-- Both the same-arm and the cross-arm formulas, with the respective
first factors p−1 and −1. -/
theorem low_eq (r s : Fin p) (z : ℝ) (α β : ℕ → ℝ) (h : ℕ) (x : X) (y : Y) :
    low a b r s z α β h x y =
      (Tree.kernel a b (1 + firstFactor r s * z)
        (fun i => scaled q α i + firstFactor r s * scaled q β i) h x y : ℂ) := by
  unfold low Tree.kernel
  simp_rw [band_eq, firstOrbit_eq, orbit_eq]
  push_cast
  congr 1
  · ring
  · apply sum_congr rfl
    intro i _
    unfold scaled
    push_cast
    ring

variable [Fintype X] [Fintype Y] {J : Type} [Fintype J] [DecidableEq X]

/-- Data left by the preceding comparison, restriction and averaging
arguments. Only unsigned information on two distinct nonzero p arms is
used here. For the witness, see `Later` and `Masks`. -/
structure Frozen (r s : Fin p) (F : Frame X J) where
  n : ℕ
  z : ℝ
  α : ℕ → ℝ
  β : ℕ → ℝ
  kept : ℕ → Finset J
  hr : r.val ≠ 0
  hs : s.val ≠ 0
  distinct : s ≠ r
  hq : 1 < q
  odd : Odd q
  even : Even (Fintype.card X)
  mass : F.mass = (p : ℝ) * Fintype.card X
  α0 : ∀ h < n, 0 ≤ α h
  β0 : ∀ h < n, 0 ≤ β h
  within : ∀ h ≤ n, ∀ x y, F.gram (kept h) x y = low a a r r z α β h x y
  across : ∀ x y, low a b r s z α β n x y = 0
  later : ∀ h < n, 0 < α h → Later a b r s h

namespace Frozen

variable {a b} {F : Frame X J} {r s : Fin p} (D : Frozen a b r s F)

/-- Supply every premise of the elementary tree descent. -/
def toCandidate : Tree.Candidate a b F where
  n := D.n
  p := p
  z := D.z
  u := scaled q D.α
  v := scaled q D.β
  kept := D.kept
  hp := by
    have hr := D.hr
    have hp := r.isLt
    exact_mod_cast (show 1 < p by omega)
  hq := D.hq
  odd := D.odd
  even := D.even
  mass := D.mass
  u0 := fun h hn => mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (D.α0 h hn)
  v0 := fun h hn => mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (D.β0 h hn)
  within := by
    intro h hn x y
    rw [Frame.K, D.within h hn x y, low_eq, Complex.ofReal_re]
    simp only [firstFactor, if_true]
  across := by
    intro x y
    have h := D.across x y
    rw [low_eq, Complex.ofReal_eq_zero] at h
    simpa only [firstFactor, if_neg D.distinct, neg_one_mul, ← sub_eq_add_neg] using h
  witness := fun h hn hu =>
    witness_split a b D.hr D.hs (D.later h hn
      (pos_of_mul_pos_right hu (pow_nonneg (Nat.cast_nonneg _) _)))

/-- The positive-sign frozen data cannot occur, conditional on foreign
rank at two. No claim is made here about the other sign or the full
cyclic Fuglede theorem. -/
theorem impossible [DecidableEq J] [Nonempty X] [Nonempty Y]
    {k : Type} [Field k] [CharP k 2] (R : F.AtTwo k) (data : Frozen a b r s F) :
    False :=
  Tree.Candidate.impossible R data.toCandidate

end Frozen
end CF.Fourier
