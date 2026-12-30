import Schur

/-!
# An elementary odd spectral cutoff with a bounded divided difference

Research directed by Sepehr Karimi. Mathematical argument and Lean by OpenAI
Codex (GPT-6.3 Astra). Use x on the middle interval and 2 - 1/x on the
positive tail, reflected oddly. The nine pieces of the divided difference are
products of uniformly bounded factors and normalized Cauchy kernels.
-/

set_option autoImplicit false

noncomputable section
namespace Opposed
open Finset Matrix Real

def cap (x : ℝ) := if |x| ≤ 1 then x else if 1 < x then 2 - x⁻¹ else -2 - x⁻¹

def clip (L x : ℝ) := L * cap (x/L)

theorem cap_mid {x : ℝ} (h : |x| ≤ 1) : cap x = x := if_pos h

theorem cap_hi {x : ℝ} (h : 1 < x) : cap x = 2 - x⁻¹ := by
  rw [cap, if_neg (by linarith [le_abs_self x]), if_pos h]

theorem cap_lo {x : ℝ} (h : 1 < -x) : cap x = -2 - x⁻¹ := by
  rw [cap, if_neg (by linarith [neg_le_abs x]), if_neg (by linarith)]

theorem regions (x : ℝ) : 1 < x ∨ 1 < -x ∨ |x| ≤ 1 := by
  rw [abs_le]
  by_cases h : 1 < x
  · exact Or.inl h
  by_cases h' : 1 < -x
  · exact Or.inr (Or.inl h')
  exact Or.inr (Or.inr ⟨by linarith, by linarith⟩)

theorem cap_odd (x : ℝ) : cap (-x) = -cap x := by
  rcases regions x with h | h | h
  · rw [cap_lo (by simpa : 1 < - -x), cap_hi h, inv_neg]
    ring
  · rw [cap_hi h, cap_lo h, inv_neg]
    ring
  · rw [cap_mid h, cap_mid (by rwa [abs_neg] : |-x| ≤ 1)]

theorem cap_bound (x : ℝ) : |cap x| ≤ 2 := by
  have hh {y : ℝ} (hy : 1 < y) : |cap y| ≤ 2 := by
    have h₁ := inv_anti₀ zero_lt_one hy.le
    rw [inv_one] at h₁
    have h₀ : 0 < y⁻¹ := inv_pos.mpr (by linarith)
    rw [cap_hi hy, abs_le]
    constructor <;> linarith
  rcases regions x with h | h | h
  · exact hh h
  · simpa only [cap_odd, abs_neg] using hh h
  · rw [cap_mid h]
    linarith

theorem clip_bound {L : ℝ} (hL : 0 ≤ L) (x : ℝ) : |clip L x| ≤ 2*L := by
  rw [clip, abs_mul, abs_of_nonneg hL, mul_comm (2 : ℝ)]
  exact mul_le_mul_of_nonneg_left (cap_bound _) hL

theorem clip_agree {x L : ℝ} (h : |x| ≤ L) : clip L x = x := by
  rcases (le_trans (abs_nonneg x) h).eq_or_lt with hL | hL
  · subst L
    have hx := abs_nonpos_iff.mp h
    simp [clip, hx]
  rw [clip, cap_mid (show |x/L| ≤ 1 by
    rw [abs_div, abs_of_pos hL, div_le_iff₀ hL, one_mul]; exact h)]
  field_simp

namespace Cutoff

/-- A uniform statement for all lists of spectral coordinates. -/
def Tame (f : ℝ → ℝ → ℝ) (b : ℝ) : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (v w : ι → ℝ),
    Multiplier (Matrix.of fun i j => f (v i) (w j)) b

variable {f g : ℝ → ℝ → ℝ} {c d : ℝ}

theorem Tame.add (h : Tame f c) (h' : Tame g d) : Tame (fun x y => f x y + g x y) (c+d) :=
  fun _ _ _ v w => (h _ v w).add (h' _ v w)

theorem Tame.sub (h : Tame f c) (h' : Tame g d) : Tame (fun x y => f x y - g x y) (c+d) :=
  fun _ _ _ v w => (h _ v w).sub (h' _ v w)

theorem Tame.smul (a : ℝ) (h : Tame f c) : Tame (fun x y => a * f x y) (|a| * c) :=
  fun _ _ _ v w => (h _ v w).smul a

theorem Tame.mul (h : Tame f c) (h' : Tame g d) : Tame (fun x y => f x y * g x y) (c*d) :=
  fun _ _ _ v w => (h _ v w).mul (h' _ v w)

theorem Tame.flip (h : Tame f c) : Tame (fun x y => f y x) c :=
  fun _ _ _ v w => (h _ w v).transpose

theorem Tame.comp (h : Tame f c) (a b : ℝ → ℝ) : Tame (fun x y => f (a x) (b y)) c :=
  fun _ _ _ v w => h _ (a ∘ v) (b ∘ w)

theorem tame_rank {x y : ℝ → ℝ} (hx : ∀ i, |x i| ≤ 1) (hy : ∀ i, |y i| ≤ 1) :
    Tame (fun i j => x i * y j) 1 :=
  fun _ _ _ v w => rank_multiplier (x := x ∘ v) (y := y ∘ w) (fun _ => hx _) (fun _ => hy _)

theorem tame_cauchy {a b : ℝ → ℝ} (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) :
    Tame (fun i j => cauchy (a i) (b j)) 1 :=
  fun _ _ _ v w => cauchy_multiplier (a := a ∘ v) (b := b ∘ w) (fun _ => ha _) (fun _ => hb _)

def mid (x : ℝ) := if |x| ≤ 1 then (1 : ℝ) else 0
def high (x : ℝ) := if 1 < x then x⁻¹ else 0
def highRoot (x : ℝ) := if 1 < x then (√x)⁻¹ else 0
def highExtra (x : ℝ) := high x * highRoot x
def highEdge (x : ℝ) := if 1 < x then √(x-1)/x else 0
def lowEdge (y : ℝ) := if |y| ≤ 1 then √(1-y)/2 else 0

theorem mid_le (x : ℝ) : |mid x| ≤ 1 := by
  unfold mid
  split_ifs <;> norm_num

theorem high_le (x : ℝ) : |high x| ≤ 1 := by
  unfold high
  split_ifs with h
  · rw [abs_of_pos (inv_pos.mpr (by linarith))]
    simpa using inv_anti₀ zero_lt_one h.le
  · norm_num

theorem highRoot_le (x : ℝ) : |highRoot x| ≤ 1 := by
  unfold highRoot
  split_ifs with h
  · have h' : 1 ≤ √x := by simpa using Real.sqrt_le_sqrt h.le
    rw [abs_of_pos (inv_pos.mpr (by linarith))]
    simpa using inv_anti₀ zero_lt_one h'
  · norm_num

theorem highExtra_le (x : ℝ) : |highExtra x| ≤ 1 := by
  rw [highExtra, abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (high_le _)).trans (highRoot_le _)

theorem highEdge_le (x : ℝ) : |highEdge x| ≤ 1 := by
  unfold highEdge
  split_ifs with h
  · have hx : 0 < x := by linarith
    rw [abs_of_nonneg (by positivity), div_le_iff₀ hx, one_mul, Real.sqrt_le_iff]
    exact ⟨hx.le, by nlinarith [sq_nonneg (x-1)]⟩
  · norm_num

theorem lowEdge_le (x : ℝ) : |lowEdge x| ≤ 1 := by
  unfold lowEdge
  split_ifs with h
  · rw [abs_of_nonneg (by positivity), div_le_iff₀ (by norm_num : (0:ℝ)<2), one_mul, Real.sqrt_le_iff]
    exact ⟨by norm_num, by linarith [abs_le.mp h]⟩
  · norm_num

/-- One point on the positive tail and one in the middle. -/
def mixedEdge (x y : ℝ) :=
  high x * mid y +
  cauchy (max (x-1) 0) (max (1-y) 0) * (highEdge x * lowEdge y)

theorem mixedEdge_tame : Tame mixedEdge 2 := by
  have h := (tame_rank high_le mid_le).add
    ((tame_cauchy (a := fun x => max (x-1) 0) (b := fun y => max (1-y) 0)
      (fun _ => le_max_right _ _) (fun _ => le_max_right _ _)).mul
      (tame_rank highEdge_le lowEdge_le))
  norm_num at h
  exact h

/-- Opposite tails after changing the sign of the second argument. -/
def opposite (x y : ℝ) :=
  cauchy (max x 0) (max y 0) *
    (2 * (highRoot x * highRoot y) - (1/2) * (highExtra x * highRoot y) -
      (1/2) * (highRoot x * highExtra y))

theorem opposite_tame : Tame opposite 3 := by
  have h := (tame_cauchy (a := fun x => max x 0) (b := fun x => max x 0)
    (fun _ => le_max_right _ _) (fun _ => le_max_right _ _)).mul
    ((((tame_rank highRoot_le highRoot_le).smul 2).sub
      ((tame_rank highExtra_le highRoot_le).smul (1/2))).sub
      ((tame_rank highRoot_le highExtra_le).smul (1/2)))
  norm_num at h
  exact h

theorem mixedEdge_zero_left {x : ℝ} (hx : ¬1 < x) (y : ℝ) : mixedEdge x y = 0 := by
  simp [mixedEdge, high, highEdge, hx]

theorem mixedEdge_zero_right (x : ℝ) {y : ℝ} (hy : ¬|y| ≤ 1) : mixedEdge x y = 0 := by
  simp [mixedEdge, mid, lowEdge, hy]

theorem mixedEdge_identity {x y : ℝ} (hx : 1 < x) (hy : |y| ≤ 1) :
    mixedEdge x y * (x-y) = cap x - cap y := by
  have h₁ : 0 < x := by linarith
  have h₂ : 0 < x-1 := by linarith
  have h₃ : 0 ≤ 1-y := by linarith [abs_le.mp hy]
  have h₄ : 0 < x-y := by linarith
  simp only [mixedEdge, high, mid, highEdge, lowEdge, hx, hy, if_true, max_eq_left h₂.le,
    max_eq_left h₃, cap_hi hx, cap_mid hy, cauchy, show x-1+(1-y) = x-y by ring]
  field_simp
  ring_nf
  rw [show -1+x = x-1 by ring, sq_sqrt h₂.le, sq_sqrt h₃]
  ring

theorem opposite_zero_left {x : ℝ} (hx : ¬1 < x) (y : ℝ) : opposite x y = 0 := by
  simp [opposite, highExtra, highRoot, hx]

theorem opposite_zero_right (x : ℝ) {y : ℝ} (hy : ¬1 < y) : opposite x y = 0 := by
  simp [opposite, highExtra, highRoot, hy]

theorem opposite_identity {x y : ℝ} (hx : 1 < x) (hy : 1 < y) :
    opposite x y * (x+y) = cap x + cap y := by
  have h₁ : 0 < x := by linarith
  have h₂ : 0 < y := by linarith
  have h₃ := Real.sqrt_pos.mpr h₁
  have h₄ := Real.sqrt_pos.mpr h₂
  simp only [opposite, highExtra, high, highRoot, hx, hy, if_true, cap_hi hx, cap_hi hy,
    max_eq_left h₁.le, max_eq_left h₂.le, cauchy]
  field_simp
  ring

end Cutoff
end Opposed
