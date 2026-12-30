/-
Cyclic Fuglede, finite descent for the negative-sign packet.

Research direction: Sepehr Karimi.
Mathematics, formalization and explanatory text: OpenAI Codex (GPT-6.3 Astra).
-/
import PacketMasks

/-!
The negative branch is a local descent. A digit step supplies populations
on all q children, two unsigned/signed comparisons for separated rows,
the local character masks and the earlier witness. We never assume a child
satisfies the next negative-sign state. We prove that fact in each viable
case and exclude a terminal state by the central bound.
-/

noncomputable section

open Finset

namespace CF.Negative

variable {p q : ℕ} [NeZero p] {M d : ℝ} {P : Pop p} {B w : Weight}
  {Q : Fin q → Pop p}

/-- Separated rows of R with different first p letters. -/
def Varies (Q : Fin q → Pop p) : Prop :=
  ∃ i j, i ≠ j ∧ ∃ r s, r ≠ s ∧ 0 < (Q i).r r ∧ 0 < (Q j).r s

/-- An open row and an odd row in different q children. -/
def Apart (Q : Fin q → Pop p) : Prop :=
  ∃ i j, i ≠ j ∧ ∃ r ≠ 0, 0 < (Q i).r r ∧ 0 < (Q j).o

/-- Consequences of the two row comparisons at the first disagreement. -/
structure Cross (Q : Fin q → Pop p) (B w : Weight) : Prop where
  rows : Varies Q → B.delta = w.delta
  odd : Apart Q → B.eta = w.eta

theorem open_letter (hp : 3 ≤ p) : ∃ r : Fin p, r ≠ 0 := by
  exact ⟨⟨1, by omega⟩, by simp⟩

/-- If the constant contribution is already at least the full test value,
equality holds and any negative-sign constant weight vanishes when the two
populations differ. -/
theorem saturation (cap : Capacity M P B) (hs : 0 < P.size) (hd : 0 < P.diff)
    (hle : M ≤ B.up * P.size) :
    B.up * P.size = M ∧ B.um = 0 := by
  have h := cap.signed
  have hv := mul_nonneg B.um0 (sq_nonneg P.diff)
  have he : B.up * P.size = M := by
    apply le_antisymm _ hle
    apply le_of_mul_le_mul_right _ hs
    linarith
  rw [← he] at h
  have hw : B.um * P.diff ^ 2 = 0 := le_antisymm (by linarith) hv
  exact ⟨he, (mul_eq_zero.mp hw).resolve_right (pow_ne_zero _ hd.ne')⟩

namespace Ready

variable (H : Ready M P B d)

include H

/-- If there is no separated R pair, every R row belongs to one child. -/
theorem one_child (hp : 3 ≤ p) (D : Partition P Q) (hf : ¬ Varies Q) :
    ∃ i, ∀ r, ∀ j ≠ i, (Q j).r r = 0 := by
  obtain ⟨r, hr⟩ := open_letter hp
  obtain ⟨i, hi⟩ := D.row_some (show 0 < P.r 0 by rw [H.middle]; exact add_pos H.pos H.oddRows)
  obtain ⟨k, hk⟩ := D.row_some (show 0 < P.r r by rw [H.arms r hr]; exact H.pos)
  have hki : k = i := by
    by_contra h
    exact hf ⟨k, i, h, r, 0, hr, hk, hi⟩
  subst k
  refine ⟨i, ?_⟩
  intro s j hji
  by_contra hne
  have hj := lt_of_le_of_ne ((Q j).rn s) (Ne.symm hne)
  by_cases hs : s = 0
  · subst s
    exact hf ⟨j, i, hji, 0, r, hr.symm, hj, hk⟩
  · exact hf ⟨j, i, hji, s, 0, hs, hj, hi⟩

/-- In the absence of an open/odd separation the open arms and O are
concentrated in the same child. -/
theorem distinguished (hp : 3 ≤ p) (D : Partition P Q) (hf : ¬ Apart Q) :
    ∃ i, (∀ r ≠ 0, ∀ j ≠ i, (Q j).r r = 0) ∧ (∀ j ≠ i, (Q j).o = 0) := by
  obtain ⟨i, hi⟩ := D.odd_some H.oddRows
  have ha : ∀ r ≠ 0, ∀ j ≠ i, (Q j).r r = 0 := by
    intro r hr j hji
    by_contra hne
    exact hf ⟨j, i, hji, r, hr, lt_of_le_of_ne ((Q j).rn r) (Ne.symm hne), hi⟩
  obtain ⟨r, hr⟩ := open_letter hp
  have hpos : 0 < (Q i).r r := by
    rw [D.row_single _ _ (ha r hr), H.arms r hr]
    exact H.pos
  refine ⟨i, ha, ?_⟩
  intro j hji
  by_contra hne
  exact hf ⟨i, j, hji.symm, r, hr, hpos, lt_of_le_of_ne (Q j).on (Ne.symm hne)⟩

theorem no_uniform (hp : 3 ≤ p) (hq : 3 ≤ q)
    (D : Partition P Q) (C : Comparisons Q w) (i : Fin q) (hR : (Q i).R = P.R) :
    w.up = 0 ∧ w.um = 0 := by
  have hq' : (3 : ℝ) ≤ q := by exact_mod_cast hq
  have hp' : (3 : ℝ) ≤ p := by exact_mod_cast hp
  have hpd : 0 < (p : ℝ) * d := mul_pos (by linarith) H.pos
  have h₁ := (Q i).on
  have h₂ := D.o_le i
  have h₃ := H.R_eq
  have h₄ := H.oddRows
  constructor
  · by_contra hne
    have h := C.size_split D (lt_of_le_of_ne w.up0 (Ne.symm hne)) i
    unfold Pop.size at h
    have hpos : 0 < (Q i).R + (Q i).o := by linarith
    linarith [mul_nonneg (sub_nonneg.mpr hq') hpos.le]
  · by_contra hne
    have h := C.diff_split D (lt_of_le_of_ne w.um0 (Ne.symm hne)) i
    unfold Pop.diff at h
    have hpos : 0 < (Q i).R - (Q i).o := by linarith
    linarith [mul_nonneg (sub_nonneg.mpr hq') hpos.le]

/-- The fixed-child branch. The central capacity in the next child rules
out an O row taking a different letter, before O totals are known there. -/
theorem fixed (hp : 3 ≤ p) (hq : 3 ≤ q)
    (D : Partition P Q) (C : Comparisons Q w) (T : Cross Q B w)
    (caps : ∀ i, Capacity M (Q i) (B.fold w hq)) (hf : ¬ Varies Q) :
    ∃ i, Ready M (Q i) (B.fold w hq) d := by
  obtain ⟨i, hh⟩ := H.one_child hp D hf
  have hrow : ∀ r, (Q i).r r = P.r r := fun r => D.row_single r i (hh r)
  have hR : (Q i).R = P.R := by
    unfold Pop.R
    exact sum_congr rfl fun r _ => hrow r
  obtain ⟨hup, hum⟩ := H.no_uniform hp hq D C i hR
  have hu : (B.fold w hq).u = B.up := by
    rw [Weight.fold_u]
    simp [Weight.u, H.other, hup, hum]
  have hlt : (B.fold w hq).v < B.up := by
    have h := (caps i).central
    rw [hu, hrow, H.middle, ← H.mass, H.size_eq] at h
    exact mixed_lt (by exact_mod_cast hp) H.base H.oddRows H.pos h
  obtain ⟨r, hr⟩ := open_letter hp
  have ho : (Q i).o = P.o := by
    apply D.odd_single
    intro j hji
    by_contra hne
    have hj : 0 < (Q j).o := lt_of_le_of_ne (Q j).on (Ne.symm hne)
    have hri : 0 < (Q i).r r := by rw [hrow, H.arms r hr]; exact H.pos
    have he := T.odd ⟨i, j, hji.symm, r, hr, hri, hj⟩
    rw [H.eta_eq, Weight.eta, hup, hum] at he
    have hv : B.up ≤ w.v := by
      unfold Weight.v
      linarith [H.mixed, w.vp0]
    have hq' : (3 : ℝ) ≤ q := by exact_mod_cast hq
    rw [Weight.fold_v] at hlt
    linarith [B.v0, w.v0, mul_nonneg (show 0 ≤ (q : ℝ) - 2 by linarith) w.v0]
  have hvp : w.vp = 0 := by
    by_contra hne
    have h := C.plus_split D (lt_of_le_of_ne w.vp0 (Ne.symm hne)) r hr i
    rw [hrow, hrow, ho, H.middle, H.arms r hr] at h
    linarith [mul_pos (Weight.factor_pos hq) H.oddRows]
  have hs : (Q i).size = P.size := by rw [Pop.size, hR, ho, Pop.size]
  have hbase : (B.fold w hq).up = B.up := by simp [Weight.fold, hup]
  refine ⟨i, ?_, ?_, ?_, ?_, H.pos, ?_, ?_, ?_, ?_⟩
  · rw [hbase]; exact H.base
  · simp [Weight.fold, H.other, hum]
  · simp [Weight.fold, H.plus, hvp]
  · exact add_pos_of_pos_of_nonneg H.mixed (mul_nonneg (Weight.factor_pos hq).le w.vm0)
  · rw [ho]; exact H.oddRows
  · rw [hrow, H.middle, ho]
  · intro s h; rw [hrow, H.arms s h]
  · rw [hbase, hs, H.mass]

/-- When both comparisons apply, the two positive terms they force
supply all the splitting relations needed in every child. -/
theorem separated (hp : 3 ≤ p) (hq : 3 ≤ q)
    (D : Partition P Q) (C : Comparisons Q w) (T : Cross Q B w)
    (caps : ∀ i, Capacity M (Q i) (B.fold w hq))
    (ha : Varies Q) (hb : Apart Q) (i : Fin q) :
    ∃ d', (q : ℝ) * d' = d ∧ (q : ℝ) * (Q i).o = P.o ∧
      (B.fold w hq).up = (q : ℝ) * B.up ∧ (B.fold w hq).vm = (q : ℝ) * B.vm ∧
      Ready M (Q i) (B.fold w hq) d' := by
  have hd := T.rows ha
  have he := T.odd hb
  rw [H.delta_eq, Weight.delta, Weight.u, Weight.v] at hd
  rw [H.eta_eq, Weight.eta] at he
  have hup : w.up - w.vp = B.up := by linarith
  have hvm : w.vm - w.um = B.vm := by linarith
  have hu : 0 < w.up := by linarith [H.base, w.vp0]
  have hv : 0 < w.vm := by linarith [H.mixed, w.um0]
  have hu' : 0 < w.u := add_pos_of_pos_of_nonneg hu w.um0
  have hv' : 0 < w.v := add_pos_of_nonneg_of_pos w.vp0 hv
  have hq0 : 0 < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
  have hp0 : 0 < (p : ℝ) := by exact_mod_cast (show 0 < p by omega)
  obtain ⟨r, hr⟩ := open_letter hp
  let d' := (Q i).r r
  have hqd : (q : ℝ) * d' = d := (C.arm_split D hu' hv' r hr i).trans (H.arms r hr)
  have hd' : 0 < d' := pos_of_mul_pos_right (hqd.symm ▸ H.pos) hq0.le
  have harms : ∀ s ≠ 0, (Q i).r s = d' := by
    intro s hs
    apply mul_left_cancel₀ hq0.ne'
    rw [C.arm_split D hu' hv' s hs i, H.arms s hs, hqd]
  have hmid : (Q i).r 0 = d' + (Q i).o := by
    have h := C.minus_split D hv r hr i
    rw [H.middle, H.arms r hr, harms r hr] at h
    apply mul_left_cancel₀ hq0.ne'
    linarith
  have hsize := C.size_split D hu i
  have hR : (Q i).R = p * d' + (Q i).o := by
    rw [(Q i).sum_open harms, hmid]
    ring
  have hqo : (q : ℝ) * (Q i).o = P.o := by
    have h := hsize
    rw [H.size_eq, Pop.size, hR] at h
    have hh : (p : ℝ) * (q * d') = p * d := by rw [hqd]
    linarith
  have ho' : 0 < (Q i).o := pos_of_mul_pos_right (hqo.symm ▸ H.oddRows) hq0.le
  have hs : 0 < (Q i).size := by
    rw [Pop.size, hR]
    exact add_pos (add_pos (mul_pos hp0 hd') ho') ho'
  have hdiff : 0 < (Q i).diff := by
    rw [Pop.diff, hR, add_sub_cancel_right]
    exact mul_pos hp0 hd'
  have hbound : q * B.up ≤ (B.fold w hq).up := by
    change (q : ℝ) * B.up ≤ B.up + ((q : ℝ) - 1) * w.up
    have hle : B.up ≤ w.up := by linarith [w.vp0]
    linarith [mul_nonneg (Weight.factor_pos hq).le (sub_nonneg.mpr hle)]
  have hscale : q * B.up * (Q i).size = M := by
    rw [mul_comm (q : ℝ), mul_assoc, hsize, H.mass]
  have hle : M ≤ (B.fold w hq).up * (Q i).size := by
    rw [← hscale]
    exact mul_le_mul_of_nonneg_right hbound hs.le
  obtain ⟨hmass, hzero⟩ := saturation (caps i) hs hdiff hle
  have hnew : (B.fold w hq).up = (q : ℝ) * B.up :=
    mul_right_cancel₀ hs.ne' (hmass.trans hscale.symm)
  have hvp : w.vp = 0 := by
    have hnew' := hnew
    change B.up + ((q : ℝ) - 1) * w.up = (q : ℝ) * B.up at hnew'
    have h : ((q : ℝ) - 1) * (w.up - B.up) = 0 := by linarith
    have hh := (mul_eq_zero.mp h).resolve_left (Weight.factor_pos hq).ne'
    linarith
  have hum : w.um = 0 := by
    have h := hzero
    change B.um + ((q : ℝ) - 1) * w.um = 0 at h
    rw [H.other, zero_add] at h
    exact (mul_eq_zero.mp h).resolve_left (Weight.factor_pos hq).ne'
  have hvm' : (B.fold w hq).vm = (q : ℝ) * B.vm := by
    rw [hum, sub_zero] at hvm
    change B.vm + ((q : ℝ) - 1) * w.vm = _
    rw [hvm]
    ring
  refine ⟨d', hqd, hqo, hnew, hvm', ?_, hzero, ?_, ?_, hd', ho', hmid, harms, hmass⟩
  · rw [hnew]; exact mul_pos hq0 H.base
  · simp [Weight.fold, H.plus, hvp]
  · rw [hvm']; exact mul_pos hq0 H.mixed

/-- The central bound gives positive contrast. If all open and odd rows
share one child, the later negative witness contradicts its size without
a separate calculation of the next mixed weight. -/
theorem exceptional (hp : 3 ≤ p) (hq : 3 ≤ q)
    (D : Partition P Q) (C : Comparisons Q w) (T : Cross Q B w)
    (cap : Capacity M P B) (ha : Varies Q) (hb : ¬ Apart Q) : False := by
  obtain ⟨i, hrow, hodd⟩ := H.distinguished hp D hb
  have ho := D.odd_single i hodd
  have harms : ∀ r ≠ 0, (Q i).r r = d :=
    fun r hr => (D.row_single _ _ (hrow r hr)).trans (H.arms r hr)
  have hR := (Q i).sum_open harms
  have hp' : (3 : ℝ) ≤ p := by exact_mod_cast hp
  have hq' : (3 : ℝ) ≤ q := by exact_mod_cast hq
  have hpm := mul_nonneg (sub_nonneg.mpr hp') H.pos.le
  have hcentral := (Q i).rn 0
  have hU : 0 < w.u := by
    have h := H.delta_pos hp cap
    rw [T.rows ha, Weight.delta] at h
    linarith [w.v0]
  have hup : w.up = 0 := by
    by_contra hne
    have h := C.size_split D (lt_of_le_of_ne w.up0 (Ne.symm hne)) i
    have hh := mul_nonneg (sub_nonneg.mpr hq') (add_nonneg (Q i).R0 (Q i).on)
    rw [H.size_eq, Pop.size, ho] at h
    rw [ho] at hh
    linarith [H.pos, H.oddRows]
  rw [Weight.u, hup, zero_add] at hU
  have hdiff := C.diff_split D hU i
  rw [H.diff_eq, Pop.diff, ho] at hdiff
  have hpos : 0 < (Q i).R - P.o := by
    apply pos_of_mul_pos_right _ (Nat.cast_nonneg q)
    rw [hdiff]
    exact mul_pos (by linarith) H.pos
  obtain ⟨r, hr⟩ := open_letter hp
  have hrp : 0 < P.r r := by rw [H.arms r hr]; exact H.pos
  have hratio := C.exceptional_ratio D hU r hr hrp i (hrow r hr) hodd
  rw [H.arms r hr] at hratio
  linarith [mul_nonneg (sub_nonneg.mpr hq') hpos.le, H.pos]

/-- One local step. Only the preceding character and capacity tests are
assumed. In particular a successor with the required populations and signs
is a conclusion. -/
theorem advance (hp : 3 ≤ p) (hq : 3 ≤ q)
    (D : Partition P Q) (C : Comparisons Q w) (T : Cross Q B w)
    (cap : Capacity M P B) (caps : ∀ i, Capacity M (Q i) (B.fold w hq)) :
    ∃ i d', Ready M (Q i) (B.fold w hq) d' := by
  by_cases ha : Varies Q
  · by_cases hb : Apart Q
    · let i : Fin q := ⟨0, by omega⟩
      obtain ⟨d', _, _, _, _, h⟩ := H.separated hp hq D C T caps ha hb i
      exact ⟨i, d', h⟩
    · exact (H.exceptional hp hq D C T cap ha hb).elim
  · obtain ⟨i, h⟩ := H.fixed hp hq D C T caps ha
    exact ⟨i, d, h⟩

end Ready

/-- A finite q-prefix tree. On each node all comparisons are imposed only
in their range of validity. In particular the local masks are available
when the parent has the anchored populations and weights in (neg). Nothing
is required of the successor signs and populations beyond additivity of
counts, folding, and the listed frame tests. -/
inductive Prefixes (hq : 3 ≤ q) (M : ℝ) : ℕ → Pop p → Weight → Prop
  | terminal {P : Pop p} {B : Weight}
      (cap : Capacity M P B)
      (test : ∀ r s, r ≠ s → 0 < P.r r → 0 < P.r s → B.delta = 0) :
      Prefixes hq M 0 P B
  | next {P : Pop p} {B : Weight} {n : ℕ} (Q : Fin q → Pop p) (w : Weight)
      (cap : Capacity M P B)
      (part : Partition P Q)
      (cross : Cross Q B w)
      (masks : ∀ d, Ready M P B d → Comparisons Q w)
      (below : ∀ i, Prefixes hq M n (Q i) (B.fold w hq)) :
      Prefixes hq M (n+1) P B

namespace Prefixes

variable {hq : 3 ≤ q} {n : ℕ}

theorem capacity (A : Prefixes hq M n P B) : Capacity M P B := by
  cases A with
  | terminal cap _ => exact cap
  | next _ _ cap _ _ _ _ => exact cap

/-- Exclusion of the negative-sign packet under the local prefix inputs.
This proof does not use foreign rank in characteristic two. -/
theorem impossible (hp : 3 ≤ p) (A : Prefixes hq M n P B)
    (H : Ready M P B d) : False := by
  induction n generalizing P B d with
  | zero =>
    cases A with
    | terminal cap test =>
      obtain ⟨r, hr⟩ := open_letter hp
      have hr' : 0 < P.r r := by rw [H.arms r hr]; exact H.pos
      have h0 : 0 < P.r 0 := by rw [H.middle]; exact add_pos H.pos H.oddRows
      exact (H.delta_pos hp cap).ne' (test r 0 hr hr' h0)
  | succ n ih =>
    cases A with
    | next Q w cap part cross masks below =>
      obtain ⟨i, d', h⟩ := H.advance hp hq part (masks d H) cross cap
        (fun i => (below i).capacity)
      exact ih (below i) h

end Prefixes
end CF.Negative
