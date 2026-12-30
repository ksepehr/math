/-
Cyclic Fuglede, derivation of the two capacity tests from weighted columns.

Research direction: Sepehr Karimi.
Mathematics, formalization and explanatory text: OpenAI Codex (GPT-6.3 Astra).
-/
import PacketNegative
import PacketObstruction

/-!
These auxiliary lemmas explain the two quantitative assumptions in the
negative descent. They start at one prefix with its actual weighted
frame and designated column families. Constructing those data by folding
an arbitrary spectral pair remains outside this development.
-/

noncomputable section

open Finset

namespace CF.Frame

variable {X J : Type} [DecidableEq X] [Fintype J] (F : Frame X J)

/-- A designated column family is proportional to the real profile g on
the selected rows a, with unit-modulus complex factors. -/
def Along (s : Finset J) (a : Finset X) (g : X → ℝ) : Prop :=
  ∀ j ∈ s, ∃ c : ℂ, Complex.normSq c = 1 ∧ ∀ x ∈ a, F.v x j = c * (g x : ℂ)

theorem form_along (s : Finset J) (a : Finset X) (g : X → ℝ) (h : F.Along s a g) :
    F.form s a (fun _ => 1) = (∑ j ∈ s, F.w j) * (∑ x ∈ a, g x) ^ 2 := by
  rw [F.form_eq, sum_mul]
  apply sum_congr rfl
  intro j hj
  obtain ⟨c, hc, hv⟩ := h j hj
  have he : (∑ x ∈ a, (1 : ℂ) * F.v x j) = c * ((∑ x ∈ a, g x : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum, mul_sum]
    apply sum_congr rfl
    intro x hx
    rw [one_mul, hv x hx]
  rw [he, map_mul, hc, one_mul, Complex.normSq_ofReal, sq]

theorem form_card [DecidableEq J] (s : Finset J) (a : Finset X) :
    F.form s a (fun _ => 1) ≤ F.mass * a.card := by
  simpa using F.form_le s a (fun _ => 1)

/-- The constant-column bound, valid for any nonempty selection of rows.
For an empty selection we use explicit nonnegativity of the frame mass. -/
theorem constant_bound [DecidableEq J] (s : Finset J) (a : Finset X)
    (hM : 0 ≤ F.mass) (h : F.Along s a (fun _ => 1)) :
    (∑ j ∈ s, F.w j) * (a.card : ℝ) ≤ F.mass := by
  by_cases ha : a.card = 0
  · simpa [ha] using hM
  have hp : 0 < (a.card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero ha)
  have he := F.form_card s a
  rw [F.form_along s a _ h, sum_const, nsmul_eq_mul, mul_one, sq, ← mul_assoc] at he
  exact le_of_mul_le_mul_right he hp

/-- The two zero-order signs can be counted separately even when other
columns on the same rows are omitted. -/
theorem signed_bound [DecidableEq J] (s t : Finset J) (a : Finset X) (g : X → ℝ)
    (hd : Disjoint s t) (hs : F.Along s a (fun _ => 1)) (ht : F.Along t a g) :
    (∑ j ∈ s, F.w j) * (a.card : ℝ) ^ 2 +
      (∑ j ∈ t, F.w j) * (∑ x ∈ a, g x) ^ 2 ≤ F.mass * a.card := by
  have hsum : F.form (s ∪ t) a (fun _ => 1) =
      F.form s a (fun _ => 1) + F.form t a (fun _ => 1) := by
    simp only [F.form_eq, sum_union hd]
  have he := F.form_card (s ∪ t) a
  rw [hsum, F.form_along s a _ hs, F.form_along t a _ ht,
    sum_const, nsmul_eq_mul, mul_one] at he
  exact he

/-- A saturated constant family exhausts the test on ones. This gives
the local mask in (10.6) whenever that family is the single anchor. -/
theorem anchor_mask [DecidableEq J] (s : Finset J) (a : Finset X)
    (h : F.Along s a (fun _ => 1))
    (hsat : (∑ j ∈ s, F.w j) * (a.card : ℝ) = F.mass) :
    ∀ j ∉ s, (∑ x ∈ a, F.v x j) = 0 := by
  have hfull := F.form_full a (fun _ => 1)
  rw [← F.form_split s, F.form_along s a _ h, sum_const, nsmul_eq_mul,
    mul_one, sq, ← mul_assoc, hsat] at hfull
  simp only [map_one, sum_const, nsmul_eq_mul, mul_one] at hfull
  intro j hj
  by_contra hn
  have hpos : 0 < F.form sᶜ a (fun _ => 1) := by
    rw [F.form_eq]
    simp only [one_mul]
    exact sum_pos' (fun i _ => mul_nonneg (F.pos i).le (Complex.normSq_nonneg _))
      ⟨j, mem_compl.mpr hj, mul_pos (F.pos j) (Complex.normSq_pos.mpr hn)⟩
  linarith

/-- Corollary 2.2 conditional on the rank input of Lemma 2.1. -/
theorem saturated_odd [Fintype X] [Nonempty X] [DecidableEq J]
    {k : Type} [Field k] [CharP k 2] (R : F.AtTwo k)
    (s : Finset J) (h : F.Along s univ (fun _ => 1))
    (hsat : (∑ j ∈ s, F.w j) * (Fintype.card X : ℝ) = F.mass) :
    Odd (Fintype.card X) := by
  apply Nat.not_even_iff_odd.mp
  intro he
  have hf : ∀ j ∈ s, ∀ x y, (fun _ : X => ()) x = (fun _ : X => ()) y →
      F.v x j = F.v y j := by
    intro j hj x y _
    obtain ⟨c, _, hv⟩ := h j hj
    rw [hv x (mem_univ _), hv y (mem_univ _)]
  have hev : ∀ x : X, Even #{y : X | (fun _ : X => ()) y = (fun _ : X => ()) x} := by
    simpa using he
  obtain ⟨j, hj, hn⟩ := F.omitted_sum_ne R s (fun _ => ()) hev hf
  exact hn (F.anchor_mask s univ h (by simpa using hsat) j hj)

end CF.Frame

namespace CF.Negative

variable {p : ℕ} [NeZero p] {X J : Type} [DecidableEq X] [Fintype J]
  (F : Frame X J) (P : Pop p) (B : Weight)

/-- Local bookkeeping for the Gram tests. The two constant-order families
are disjoint. Either may also occur among the columns constant on the
central arm. The intended sign profile is +1 on R and −1 on O. -/
structure Families where
  rows : Finset X
  central : Finset X
  sign : X → ℝ
  positive : Finset J
  negative : Finset J
  pure : Finset J
  size : (rows.card : ℝ) = P.size
  middle : (central.card : ℝ) = P.r 0
  difference : (∑ x ∈ rows, sign x) = P.diff
  wp : (∑ j ∈ positive, F.w j) = B.up
  wm : (∑ j ∈ negative, F.w j) = B.um
  wc : (∑ j ∈ pure, F.w j) = B.u + ((p : ℝ) - 1) * B.v
  disjoint : Disjoint positive negative
  pos : F.Along positive rows (fun _ => 1)
  neg : F.Along negative rows sign
  constant : F.Along pure central (fun _ => 1)

theorem capacity_of_frame [DecidableEq J] (hM : 0 ≤ F.mass)
    (A : Families F P B) : Capacity F.mass P B := by
  constructor
  · have h := F.constant_bound A.pure A.central hM A.constant
    rwa [A.wc, A.middle] at h
  · have h := F.signed_bound A.positive A.negative A.rows A.sign A.disjoint A.pos A.neg
    rwa [A.wp, A.wm, A.size, A.difference] at h

end CF.Negative
