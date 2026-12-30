/-
Cyclic Fuglede, Fourier consequences used on the negative branch.

Research direction: Sepehr Karimi.
Mathematics, formalization and explanatory text: OpenAI Codex (GPT-6.3 Astra).
-/
import PacketWitness
import PacketLevel

noncomputable section

open Finset
open scoped ComplexConjugate

namespace CF.Negative

open Fourier

variable {p q : ℕ}

/-- Invert a real-valued population profile whose nonzero transforms vanish. -/
theorem uniform_counts (f : Fin q → ℝ)
    (h : ∀ t < q, t ≠ 0 → transform (fun i => (f i : ℂ)) t = 0) (i : Fin q) :
    (q : ℝ) * f i = ∑ j, f j := by
  have hq := Nat.zero_lt_of_lt i.isLt
  have he := Fourier.inverse (fun j => (f j : ℂ)) i
  rw [sum_eq_single_of_mem 0 (mem_range.mpr hq)
    (fun t ht ht0 => by rw [h t (mem_range.mp ht) ht0, zero_mul])] at he
  simp only [transform, pow_zero, map_one, mul_one] at he
  exact_mod_cast he.symm

/-- A transform constant away from the origin gives the same difference
between the central value and every open value. -/
theorem central_difference [NeZero p] (G : Fin p → ℂ) (c : ℂ)
    (h : ∀ t < p, t ≠ 0 → transform G t = c) (r : Fin p) (hr : r ≠ 0) :
    G 0 - G r = c := by
  have hp := Nat.zero_lt_of_lt r.isLt
  have hr' : r.val ≠ 0 := fun e => hr (Fin.ext e)
  have he := Fourier.inverse G 0
  simp only [Fin.val_zero, pow_zero, one_pow, map_one, mul_one] at he
  rw [← sum_erase_add _ _ (mem_range.mpr hp),
    sum_eq_card_nsmul (fun t ht => h t (mem_range.mp (mem_erase.mp ht).2) (mem_erase.mp ht).1),
    card_erase_of_mem (mem_range.mpr hp), card_range, nsmul_eq_mul, Nat.cast_sub hp,
    Nat.cast_one] at he
  simp only [transform, pow_zero, mul_one] at he
  apply mul_left_cancel₀ (Nat.cast_ne_zero (R := ℂ) |>.mpr hp.ne')
  rw [mul_sub, ← he, open_value G r hr' c h]
  ring

variable (Q : Fin q → Pop p)

/-- The q-character sum in one first p letter. -/
def rowSum (t : ℕ) (r : Fin p) : ℂ :=
  transform (fun i => ((Q i).r r : ℂ)) t

def oddSum (t : ℕ) : ℂ := transform (fun i => ((Q i).o : ℂ)) t

/-- Restricted character comparisons at a live prefix. The four
single-sign fields come from the local mask. `together` uses R = S at
both orders. `original` retains the earlier mixed column and compares it
to the negative later column at a single nonzero q frequency. -/
structure Comparisons (w : Weight) : Prop where
  up : 0 < w.up → ∀ t < q, t ≠ 0 →
    transform (fun i => ((Q i).size : ℂ)) t = 0
  um : 0 < w.um → ∀ t < q, t ≠ 0 →
    transform (fun i => ((Q i).diff : ℂ)) t = 0
  vp : 0 < w.vp → ∀ t < q, t ≠ 0 → ∀ l < p, l ≠ 0 →
    transform (rowSum Q t) l = -oddSum Q t
  vm : 0 < w.vm → ∀ t < q, t ≠ 0 → ∀ l < p, l ≠ 0 →
    transform (rowSum Q t) l = oddSum Q t
  together : 0 < w.u → 0 < w.v → ∀ t < q, t ≠ 0 → ∀ l < p, l ≠ 0 →
    transform (rowSum Q t) l = ∑ r, rowSum Q t r
  original : 0 < w.um → ∃ m : Masks (rowSum Q 1) (-1), m.S = oddSum Q 1

namespace Comparisons

variable {Q} {P : Pop p} {w : Weight} (C : Comparisons Q w)

include C

theorem size_split (D : Partition P Q) (hu : 0 < w.up) (i : Fin q) :
    (q : ℝ) * (Q i).size = P.size :=
  (uniform_counts (fun j => (Q j).size) (C.up hu) i).trans D.sizes

theorem diff_split (D : Partition P Q) (hu : 0 < w.um) (i : Fin q) :
    (q : ℝ) * (Q i).diff = P.diff :=
  (uniform_counts (fun j => (Q j).diff) (C.um hu) i).trans D.diffs

variable [NeZero p]

theorem arm_split (D : Partition P Q) (hu : 0 < w.u) (hv : 0 < w.v)
    (r : Fin p) (hr : r ≠ 0) (i : Fin q) :
    (q : ℝ) * (Q i).r r = P.r r := by
  have hz : ∀ t < q, t ≠ 0 → rowSum Q t r = 0 := by
    intro t ht ht0
    have e := open_value (rowSum Q t) r (fun e => hr (Fin.ext e)) _ (C.together hu hv t ht ht0)
    rw [sub_self] at e
    exact (mul_eq_zero.mp e).resolve_left
      (Nat.cast_ne_zero.mpr (Nat.zero_lt_of_lt r.isLt).ne')
  exact (uniform_counts (fun j => (Q j).r r) hz i).trans (D.rows r)

theorem plus_split (D : Partition P Q) (hv : 0 < w.vp)
    (r : Fin p) (hr : r ≠ 0) (i : Fin q) :
    (q : ℝ) * ((Q i).r 0 - (Q i).r r + (Q i).o) = P.r 0 - P.r r + P.o := by
  let f := fun j => (Q j).r 0 - (Q j).r r + (Q j).o
  have hz : ∀ t < q, t ≠ 0 → transform (fun j => (f j : ℂ)) t = 0 := by
    intro t ht ht0
    have h := central_difference (rowSum Q t) _ (C.vp hv t ht ht0) r hr
    have he : rowSum Q t 0 - rowSum Q t r + oddSum Q t = 0 := by rw [h, neg_add_cancel]
    simpa only [f, transform, rowSum, oddSum, Complex.ofReal_add, Complex.ofReal_sub,
      add_mul, sub_mul, sum_add_distrib, sum_sub_distrib] using he
  change (q : ℝ) * f i = _
  rw [uniform_counts f hz i]
  simp only [f, sum_add_distrib, sum_sub_distrib, D.rows, D.odds]

theorem minus_split (D : Partition P Q) (hv : 0 < w.vm)
    (r : Fin p) (hr : r ≠ 0) (i : Fin q) :
    (q : ℝ) * ((Q i).r 0 - (Q i).r r - (Q i).o) = P.r 0 - P.r r - P.o := by
  let f := fun j => (Q j).r 0 - (Q j).r r - (Q j).o
  have hz : ∀ t < q, t ≠ 0 → transform (fun j => (f j : ℂ)) t = 0 := by
    intro t ht ht0
    have h := central_difference (rowSum Q t) _ (C.vm hv t ht ht0) r hr
    have he : rowSum Q t 0 - rowSum Q t r - oddSum Q t = 0 := sub_eq_zero.mpr h
    simpa only [f, transform, rowSum, oddSum, Complex.ofReal_sub,
      sub_mul, sum_sub_distrib] using he
  change (q : ℝ) * f i = _
  rw [uniform_counts f hz i]
  simp only [f, sum_sub_distrib, D.rows, D.odds]

/-- If an open arm and all O take the same single letter, the nonzero
common phase cancels. This obtains pd = 4o without taking absolute values. -/
theorem exceptional_ratio (D : Partition P Q) (hu : 0 < w.um) (r : Fin p)
    (hr : r ≠ 0) (hpos : 0 < P.r r) (i : Fin q)
    (hrow : ∀ j ≠ i, (Q j).r r = 0) (hodd : ∀ j ≠ i, (Q j).o = 0) :
    (p : ℝ) * P.r r = 4 * P.o := by
  obtain ⟨m, hm⟩ := C.original hu
  let z := root q ^ i.val
  have hz : z ≠ 0 := by
    have h := root_phase (Nat.zero_lt_of_lt i.isLt) i.val
    intro h0
    change z ^ q = 1 at h
    rw [h0, zero_pow (Nat.zero_lt_of_lt i.isLt).ne'] at h
    exact zero_ne_one h
  have eR : rowSum Q 1 r = (P.r r : ℂ) * z := by
    unfold rowSum transform
    rw [sum_eq_single_of_mem i (mem_univ _) (fun j _ hji => by simp [hrow j hji])]
    simp only [D.row_single r i hrow, pow_one, z]
  have eO : oddSum Q 1 = (P.o : ℂ) * z := by
    unfold oddSum transform
    rw [sum_eq_single_of_mem i (mem_univ _) (fun j _ hji => by simp [hodd j hji])]
    simp only [D.odd_single i hodd, pow_one, z]
  have hne : rowSum Q 1 r ≠ 0 := by
    rw [eR]
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hpos.ne') hz
  have he := negative_witness m r (fun h => hr (Fin.ext h)) hne
  rw [eR, hm, eO, ← mul_assoc, ← mul_assoc] at he
  have h := mul_right_cancel₀ hz he
  exact_mod_cast h

end Comparisons
end CF.Negative
