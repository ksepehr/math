import Testing

/-!
# A finite trace estimate for a convex corner

Research directed by Sepehr Karimi. Mathematical argument and Lean by OpenAI
Codex (GPT-6.3 Astra). We use positive mixed differences of a truncated convex
kernel. This proof involves only finite sums and rank-one rectangles.
-/

set_option autoImplicit false

noncomputable section
namespace Opposed
open Finset Matrix

variable {m a b : ℕ} {f : ℕ → ℝ}

def box (m : ℕ) (f : ℕ → ℝ) (u v : ℕ) :=
  if u < m ∧ v < m then f (u+v) else 0

def mixed (m : ℕ) (f : ℕ → ℝ) (u v : ℕ) :=
  (box m f u v - box m f (u+1) v) - (box m f u (v+1) - box m f (u+1) (v+1))

theorem mixed_nonneg (hf : Corner f) (ha : a < m) (hb : b < m) :
    0 ≤ mixed m f a b := by
  have h₀ := hf.nonneg (a+b)
  have h₁ := hf.decreasing (a+b)
  have h₂ := hf.convex (a+b)
  by_cases h : a+1 < m <;> by_cases h' : b+1 < m <;>
    simp only [mixed, box, ha, hb, h, h', and_true, if_true, if_false,
      and_false, show a+1+b = a+b+1 by omega, show a+(b+1) = a+b+1 by omega,
      show a+1+(b+1) = a+b+2 by omega] <;> linarith

theorem sum_diff_tail (g : ℕ → ℝ) (ha : a ≤ m) :
    (∑ u ∈ range m, if a ≤ u then g u - g (u+1) else 0) = g a - g m := by
  rw [← sum_filter]
  have h : (range m).filter (fun u => a ≤ u) = Ico a m := by
    ext u
    simp [and_comm]
  rw [h, sum_Ico_eq_sub _ ha, sum_range_sub', sum_range_sub']
  ring

theorem box_right (m u : ℕ) (f : ℕ → ℝ) : box m f u m = 0 := by simp [box]
theorem box_bottom (m v : ℕ) (f : ℕ → ℝ) : box m f m v = 0 := by simp [box]

theorem mixed_tail (ha : a < m) (hb : b < m) (f : ℕ → ℝ) :
    (∑ u ∈ range m, ∑ v ∈ range m,
      if a ≤ u then (if b ≤ v then mixed m f u v else 0) else 0) = f (a+b) := by
  have hh (u : ℕ) : (∑ v ∈ range m, if b ≤ v then mixed m f u v else 0) =
      box m f u b - box m f (u+1) b := by
    have h := sum_diff_tail (fun v => box m f u v - box m f (u+1) v) hb.le
    simpa only [mixed, box_right, sub_zero] using h
  simp only [sum_ite_irrel, hh, sum_const_zero]
  have h := sum_diff_tail (fun u => box m f u b) ha.le
  rw [h, box_bottom, sub_zero, box, if_pos ⟨ha, hb⟩]

theorem weighted_differences (g : ℕ → ℝ) (m : ℕ) :
    (∑ u ∈ range m, ((u : ℝ)+1) * (g u - g (u+1))) =
      (∑ u ∈ range m, g u) - m * g m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, sum_range_succ, ih, Nat.cast_succ]
    ring

theorem mixed_symm (m : ℕ) (f : ℕ → ℝ) (a b : ℕ) :
    mixed m f a b = mixed m f b a := by
  have h (i j : ℕ) : box m f i j = box m f j i := by
    simp only [box, and_comm, add_comm]
  unfold mixed
  rw [h a b, h (a+1) b, h a (b+1), h (a+1) (b+1)]
  ring

theorem mixed_row_cost (m : ℕ) (f : ℕ → ℝ) :
    (∑ u ∈ range m, ∑ v ∈ range m, mixed m f u v * ((u : ℝ)+1)) =
      ∑ u ∈ range m, f u := by
  have h (u : ℕ) : ∑ v ∈ range m, mixed m f u v = box m f u 0 - box m f (u+1) 0 := by
    have hh := sum_range_sub' (fun v => box m f u v - box m f (u+1) v) m
    simpa only [mixed, box_right, sub_zero] using hh
  simp only [← Finset.sum_mul, h]
  have hh := weighted_differences (fun u => box m f u 0) m
  simp only [box_bottom, mul_zero, sub_zero] at hh
  calc
    _ = ∑ u ∈ range m, box m f u 0 := by
      refine Eq.trans (sum_congr rfl fun u _ => mul_comm _ _) hh
    _ = _ := by
      refine sum_congr rfl fun u hu => ?_
      have hu' := mem_range.mp hu
      simp [box, hu', show 0 < m by omega]

/-- The area cost of every prefix rectangle is charged to the two edges.
Because the two edges coincide, the total is just one ordinary sum. -/
theorem mixed_cost (m : ℕ) (f : ℕ → ℝ) :
    (∑ u ∈ range m, ∑ v ∈ range m,
      mixed m f u v * (((u : ℝ)+1 + ((v : ℝ)+1)) / 2)) = ∑ u ∈ range m, f u := by
  have hcol : (∑ u ∈ range m, ∑ v ∈ range m, mixed m f u v * ((v : ℝ)+1)) =
      ∑ u ∈ range m, f u := by
    rw [sum_comm]
    refine Eq.trans ?_ (mixed_row_cost m f)
    refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
    rw [mixed_symm]
  have hrow := mixed_row_cost m f
  simp only [← mul_div_assoc, mul_add, ← Finset.sum_div, sum_add_distrib] at hrow hcol ⊢
  linarith

section Rectangle

variable {ι : Type} [DecidableEq ι]

/-- A mask and a coordinate measured outwards from a chosen corner. -/
structure Chart (s : Finset ι) (p : ι → ℕ) (m : ℕ) : Prop where
  bound : ∀ i ∈ s, p i < m
  inj : Set.InjOn p ↑s

def spot (s : Finset ι) (p : ι → ℕ) (u : ℕ) (i : ι) : ℝ :=
  if i ∈ s ∧ p i ≤ u then 1 else 0

def rectangle (s t : Finset ι) (p q : ι → ℕ) (f : ℕ → ℝ) : Mat ι :=
  Matrix.of fun i j => if i ∈ s ∧ j ∈ t then f (p i + q j) else 0

variable {s t : Finset ι} {p d : ι → ℕ}

omit [DecidableEq ι] in
theorem Chart.restrict (h : Chart s p m) {s' : Finset ι} (hs : s' ⊆ s) : Chart s' p m :=
  ⟨fun i hi => h.bound i (hs hi), h.inj.mono hs⟩

theorem rectangle_expansion (hp : Chart s p m) (hd : Chart t d m) (f : ℕ → ℝ) :
    rectangle s t p d f = ∑ u ∈ range m, ∑ v ∈ range m,
      mixed m f u v • vecMulVec (spot s p u) (spot t d v) := by
  ext i j
  simp only [rectangle, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    vecMulVec_apply, spot]
  by_cases hi : i ∈ s
  · by_cases hj : j ∈ t
    · rw [if_pos ⟨hi,hj⟩, ← mixed_tail (hp.bound i hi) (hd.bound j hj) f]
      refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
      simp only [hi, hj, true_and]
      split_ifs <;> ring
    · simp [hj]
  · simp [hi]

variable [Fintype ι]

theorem Chart.spot_bound (h : Chart s p m) (u : ℕ) :
    q 1 (spot s p u) ≤ (u : ℝ) + 1 := by
  have hh : (univ.filter fun i => i ∈ s ∧ p i ≤ u).card ≤ (range (u+1)).card := by
    refine card_le_card_of_injOn p ?_ ?_
    · intro i hi
      exact mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp hi).2.2)
    · refine h.inj.mono ?_
      intro i hi
      exact (mem_filter.mp hi).2.1
  rw [card_range] at hh
  rw [q_one]
  simp only [spot, ite_pow, one_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, sum_boole]
  exact_mod_cast hh

/-- A convex corner has tested trace bounded by its one-dimensional sum.
No limiting argument or continuous integral enters. -/
theorem rectangle_thin (hp : Chart s p m) (hd : Chart t d m) (hf : Corner f) :
    Thin (rectangle s t p d f) (∑ u ∈ range m, f u) := by
  rw [rectangle_expansion hp hd, ← mixed_cost]
  refine Thin.sum _ _ _ fun u hu => Thin.sum _ _ _ fun v hv => ?_
  have h := mixed_nonneg hf (mem_range.mp hu) (mem_range.mp hv)
  have hrect := (Thin.rank_one (spot s p u) (spot t d v)).smul (mixed m f u v)
  rw [abs_of_nonneg h] at hrect
  exact hrect.mono (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (add_le_add (hp.spot_bound u) (hd.spot_bound v)) (by norm_num)) h)

end Rectangle
end Opposed
