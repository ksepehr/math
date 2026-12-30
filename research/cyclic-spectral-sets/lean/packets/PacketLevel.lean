/-
Cyclic Fuglede, population and weight bookkeeping in the negative case.

Research direction: Sepehr Karimi.
Mathematics, formalization and explanatory text: OpenAI Codex (GPT-6.3 Astra).
-/
import PacketGram

/-!
Use unnormalised folded weights on the original scale throughout.
At a live prefix the paper's z is B.vm / B.up and its N is M / B.up.
Folding a further digit is always addition, even in the branch where
the paper divides every weight and the frame constant by q afterwards.
-/

noncomputable section

open Finset

namespace CF.Negative

variable {p q : ℕ}

/-- Counts on one q prefix, relaxed to nonnegative reals. -/
structure Pop (p : ℕ) where
  r : Fin p → ℝ
  o : ℝ
  rn : ∀ i, 0 ≤ r i
  on : 0 ≤ o

/-- Four nonnegative weights. u is the trivial p order, v the first
nontrivial p order. The last character of each field denotes the sign. -/
structure Weight where
  up : ℝ
  um : ℝ
  vp : ℝ
  vm : ℝ
  up0 : 0 ≤ up
  um0 : 0 ≤ um
  vp0 : 0 ≤ vp
  vm0 : 0 ≤ vm

namespace Weight

variable (B : Weight)

def u := B.up + B.um
def v := B.vp + B.vm
def delta := B.u - B.v
def eta := (B.up - B.um) - (B.vp - B.vm)

theorem u0 : 0 ≤ B.u := add_nonneg B.up0 B.um0
theorem v0 : 0 ≤ B.v := add_nonneg B.vp0 B.vm0

theorem factor_pos (hq : 3 ≤ q) : 0 < (q : ℝ) - 1 :=
  sub_pos.mpr (by exact_mod_cast (show 1 < q by omega))

/-- q−1 characters at this level become constants on the next child. -/
def fold (w : Weight) (hq : 3 ≤ q) : Weight where
  up := B.up + ((q : ℝ) - 1) * w.up
  um := B.um + ((q : ℝ) - 1) * w.um
  vp := B.vp + ((q : ℝ) - 1) * w.vp
  vm := B.vm + ((q : ℝ) - 1) * w.vm
  up0 := add_nonneg B.up0 (mul_nonneg (factor_pos hq).le w.up0)
  um0 := add_nonneg B.um0 (mul_nonneg (factor_pos hq).le w.um0)
  vp0 := add_nonneg B.vp0 (mul_nonneg (factor_pos hq).le w.vp0)
  vm0 := add_nonneg B.vm0 (mul_nonneg (factor_pos hq).le w.vm0)

theorem fold_u (w : Weight) (hq : 3 ≤ q) :
    (B.fold w hq).u = B.u + ((q : ℝ) - 1) * w.u := by
  unfold u fold
  dsimp
  ring

theorem fold_v (w : Weight) (hq : 3 ≤ q) :
    (B.fold w hq).v = B.v + ((q : ℝ) - 1) * w.v := by
  unfold v fold
  dsimp
  ring

end Weight

namespace Pop

variable (P : Pop p)

def R : ℝ := ∑ r, P.r r
def size : ℝ := P.R + P.o
def diff : ℝ := P.R - P.o

theorem R0 : 0 ≤ P.R := sum_nonneg fun r _ => P.rn r

theorem r_le (r : Fin p) : P.r r ≤ P.R :=
  single_le_sum (f := P.r) (fun i _ => P.rn i) (mem_univ _)

/-- Sum the central count and p−1 equal open counts. -/
theorem sum_open [NeZero p] {d : ℝ} (h : ∀ r ≠ 0, P.r r = d) :
    P.R = P.r 0 + ((p : ℝ) - 1) * d := by
  have he : ∀ r, P.r r = d + if r = 0 then P.r 0 - d else 0 := by
    intro r
    by_cases hr : r = 0
    · subst r; simp
    · simp [hr, h r hr]
  unfold R
  rw [sum_congr rfl (fun r _ => he r), sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  simp
  ring

end Pop

section Live

variable [NeZero p]

/-- The two tests required on each retained prefix. The first is the
constant-column bound on its central R arm. The second tests the positive
and negative zero-order columns on the constant vector on all rows. -/
structure Capacity (M : ℝ) (P : Pop p) (B : Weight) : Prop where
  central : (B.u + ((p : ℝ) - 1) * B.v) * P.r 0 ≤ M
  signed : B.up * P.size ^ 2 + B.um * P.diff ^ 2 ≤ M * P.size

/-- The negative-sign local frame (neg), on the original weight scale. -/
structure Ready (M : ℝ) (P : Pop p) (B : Weight) (d : ℝ) : Prop where
  base : 0 < B.up
  other : B.um = 0
  plus : B.vp = 0
  mixed : 0 < B.vm
  pos : 0 < d
  oddRows : 0 < P.o
  middle : P.r 0 = d + P.o
  arms : ∀ r ≠ 0, P.r r = d
  mass : B.up * P.size = M

variable {M d : ℝ} {P : Pop p} {B : Weight}

omit [NeZero p] in
/-- A central block with p-normalised mixed weight at least one already
exceeds capacity, because its surplus is (p−2)o. -/
theorem mixed_lt (hp : (3 : ℝ) ≤ p) {A Z o : ℝ} (hA : 0 < A) (ho : 0 < o)
    (hd : 0 < d) (h : (A + ((p : ℝ) - 1) * Z) * (d + o) ≤ A * (p * d + 2 * o)) :
    Z < A := by
  by_contra! hge
  have h₁ := mul_nonneg (sub_nonneg.mpr hge)
    (mul_nonneg (show 0 ≤ (p : ℝ) - 1 by linarith) (add_pos hd ho).le)
  have h₂ := mul_pos (mul_pos hA ho) (show 0 < (p : ℝ) - 2 by linarith)
  linarith

namespace Ready

variable (H : Ready M P B d)

include H

theorem R_eq : P.R = p * d + P.o := by
  rw [P.sum_open H.arms, H.middle]
  ring

theorem size_eq : P.size = p * d + 2 * P.o := by
  rw [Pop.size, H.R_eq]
  ring

theorem diff_eq : P.diff = p * d := by
  rw [Pop.diff, H.R_eq, add_sub_cancel_right]

theorem delta_eq : B.delta = B.up - B.vm := by
  simp only [Weight.delta, Weight.u, Weight.v, H.other, H.plus, add_zero, zero_add]

theorem eta_eq : B.eta = B.up + B.vm := by
  simp only [Weight.eta, H.other, H.plus]
  ring

theorem mixed_bound (hp : 3 ≤ p) (cap : Capacity M P B) : B.vm < B.up := by
  have h := cap.central
  rw [← H.mass, H.size_eq, Weight.u, Weight.v, H.other, H.plus, add_zero, zero_add, H.middle] at h
  exact mixed_lt (by exact_mod_cast hp) H.base H.oddRows H.pos h

theorem delta_pos (hp : 3 ≤ p) (cap : Capacity M P B) : 0 < B.delta := by
  rw [H.delta_eq]
  exact sub_pos.mpr (H.mixed_bound hp cap)

end Ready

end Live

/-- Prefix populations are the sums of their child populations. -/
structure Partition (P : Pop p) (Q : Fin q → Pop p) : Prop where
  rows : ∀ r, (∑ i, (Q i).r r) = P.r r
  odds : (∑ i, (Q i).o) = P.o

namespace Partition

variable {P : Pop p} {Q : Fin q → Pop p} (D : Partition P Q)

include D

theorem total : (∑ i, (Q i).R) = P.R := by
  unfold Pop.R
  rw [sum_comm]
  exact sum_congr rfl fun r _ => D.rows r

theorem sizes : (∑ i, (Q i).size) = P.size := by
  simp only [Pop.size, sum_add_distrib, D.total, D.odds]

theorem diffs : (∑ i, (Q i).diff) = P.diff := by
  simp only [Pop.diff, sum_sub_distrib, D.total, D.odds]

theorem o_le (i : Fin q) : (Q i).o ≤ P.o := by
  rw [← D.odds]
  exact single_le_sum (f := fun j => (Q j).o) (fun j _ => (Q j).on) (mem_univ i)

theorem row_some {r : Fin p} (hr : 0 < P.r r) : ∃ i, 0 < (Q i).r r := by
  rw [← D.rows] at hr
  by_contra! h
  exact not_lt_of_ge (sum_nonpos (fun i _ => h i)) hr

theorem odd_some (ho : 0 < P.o) : ∃ i, 0 < (Q i).o := by
  rw [← D.odds] at ho
  by_contra! h
  exact not_lt_of_ge (sum_nonpos (fun i _ => h i)) ho

theorem row_single (r : Fin p) (i : Fin q) (h : ∀ j ≠ i, (Q j).r r = 0) :
    (Q i).r r = P.r r := by
  rw [← D.rows r, sum_eq_single_of_mem i (mem_univ i) (fun j _ => h j)]

theorem odd_single (i : Fin q) (h : ∀ j ≠ i, (Q j).o = 0) :
    (Q i).o = P.o := by
  rw [← D.odds, sum_eq_single_of_mem i (mem_univ i) (fun j _ => h j)]

end Partition

end CF.Negative
