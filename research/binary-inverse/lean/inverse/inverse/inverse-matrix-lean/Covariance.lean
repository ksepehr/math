import Separation

/-!
# The finite ordinary Hankel covariance lemma

Research directed by Sepehr Karimi. Mathematical argument and Lean by OpenAI
Codex (GPT-6.3 Astra). This is a local formalization of a finite matrix lemma.
It makes no assertion about the rest of the inverse Erdős–Fuchs construction.
-/

set_option autoImplicit false

noncomputable section
namespace Opposed
open Finset Matrix Module

variable {ι : Type} {n r w : ℕ} {a b : ℝ}

section Feasibility

theorem blend_upper {x y z : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b=1)
    (hx : x ≤ z) (hy : y ≤ z) : a*x + b*y ≤ z := by
  have h := add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)
  rwa [← add_mul, hab, one_mul] at h

theorem blend_lower {x y z : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b=1)
    (hx : z ≤ x) (hy : z ≤ y) : z ≤ a*x + b*y := by
  have h := add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)
  rwa [← add_mul, hab, one_mul] at h

theorem blend_psd {P A B : Mat ι} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b=1)
    (hA : (P-A).PosSemidef) (hB : (P-B).PosSemidef) :
    (P - (a • A + b • B)).PosSemidef := by
  have h := (hA.smul ha).add (hB.smul hb)
  rwa [smul_sub, smul_sub, ← add_sub_add_comm, ← add_smul, hab, one_smul] at h

theorem blend_range [Fintype ι] [DecidableEq ι] {V : Space ι} {A B : Mat ι}
    (hA : ∀ x : Vec ι, A.toEuclideanLin x ∈ V) (hB : ∀ x : Vec ι, B.toEuclideanLin x ∈ V)
    (a b : ℝ) (x : Vec ι) : (a • A + b • B).toEuclideanLin x ∈ V := by
  rw [map_add, map_smul, map_smul, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply]
  exact V.add_mem (V.smul_mem _ (hA x)) (V.smul_mem _ (hB x))

theorem Active.blend [Fintype ι] [DecidableEq ι]
    {S : Finset ι} {V : Space S} {A B : Mat S} (hA : Active S V r A) (hB : Active S V r B)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b=1) : Active S V r (a • A + b • B) := by
  refine ⟨(hA.psd.smul ha).add (hB.psd.smul hb),
    blend_psd ha hb hab hA.upper hB.upper, blend_range hA.range hB.range _ _, ?_⟩
  rw [trace_add, trace_smul, trace_smul, smul_eq_mul, smul_eq_mul]
  exact blend_lower ha hb hab hA.tr hB.tr

theorem Envelope.blend {A B : Mat (Site n)} (hA : Envelope r A) (hB : Envelope r B)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b=1) : Envelope r (a • A + b • B) := by
  intro m hm h
  obtain ⟨u, hu, hu', h₁⟩ := hA m h
  obtain ⟨v, hv, hv', h₂⟩ := hB m h
  refine ⟨fun k => a * u k + b * v k, fun k => ?_, ?_, ?_⟩
  · exact ⟨add_nonneg (mul_nonneg ha (hu k).1) (mul_nonneg hb (hv k).1),
      blend_upper ha hb hab (hu k).2 (hv k).2⟩
  · rw [sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    exact blend_upper ha hb hab hu' hv'
  · intro z
    rw [q_add, q_smul, q_smul]
    refine (add_le_add (mul_le_mul_of_nonneg_left (h₁ z) ha)
      (mul_le_mul_of_nonneg_left (h₂ z) hb)).trans (le_of_eq ?_)
    simp only [Finset.mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun _ _ => by ring

theorem Admissible.blend [NeZero n] {V : Space (Site n)} {A B : Mat (Site n)}
    (hA : Admissible V r A) (hB : Admissible V r B)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b=1) : Admissible V r (a • A + b • B) := by
  refine ⟨(hA.psd.smul ha).add (hB.psd.smul hb),
    blend_psd ha hb hab hA.half hB.half, blend_range hA.range hB.range _ _, ?_, ?_, ?_,
    hA.common.blend hB.common ha hb hab⟩
  · intro i
    rw [Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul]
    exact blend_upper ha hb hab (hA.diagonal i) (hB.diagonal i)
  · rw [trace_add, trace_smul, trace_smul, smul_eq_mul, smul_eq_mul]
    exact blend_upper ha hb hab hA.tr hB.tr
  · intro z
    rw [q_add, q_smul, q_smul]
    exact blend_upper ha hb hab (hA.fourier z) (hB.fourier z)

end Feasibility

variable [NeZero n]

/-- Attainable combined antidiagonal lists, with all the Fourier tests already
imposed. The cube will be intersected with this particular convex set. -/
def attainable (S : Finset (Core n)) (V : Space S) (W : Space (Site n)) (r : ℕ) :
    Set (Fin (12*n) → ℝ) :=
  {x | ∃ (A : Mat S) (B : Mat (Site n)), Active S V r A ∧ Admissible W r B ∧
        x = fun h => combined S A B h.val}

theorem attainable_convex (S : Finset (Core n)) (V : Space S) (W : Space (Site n)) (r : ℕ) :
    Convex ℝ (attainable S V W r) := by
  intro x hx y hy a b ha hb hab
  obtain ⟨A, B, hA, hB, rfl⟩ := hx
  obtain ⟨C, D, hC, hD, rfl⟩ := hy
  refine ⟨a • A + b • C, a • B + b • D, hA.blend hC ha hb hab, hB.blend hD ha hb hab, ?_⟩
  funext h
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, combined, anti_blend]
  ring

def dualCost (n w : ℕ) := (70/32 : ℝ) * w + 2 * logCost n

omit [NeZero n] in
theorem dualCost_nonneg (n w : ℕ) : 0 ≤ dualCost n w :=
  add_nonneg (by positivity) (mul_nonneg (by norm_num) (logCost_nonneg _))

/-- A pair for one dual direction. There are no analytic or spectral
hypotheses on the chosen direction beyond the unit mass ceiling. -/
theorem dual_covariance (S : Finset (Core n)) (V : Space S) (W : Space (Site n))
    (hr : 0 < r) (hr' : r ≤ 2*n) (hd : codim V ≤ r) (he : 8 * codim W ≤ r)
    (hw : (2*n)^2 ≤ w * r^2) (hw' : 0 < w)
    {c : ℕ → ℝ} (hc : UnitMass c) :
    ∃ (A : Mat S) (B : Mat (Site n)), Active S V r A ∧ Admissible W r B ∧
      trace (mask S (central n c) * A) + trace (wide n c * B) ≤ dualCost n w := by
  obtain ⟨U, v, T, L, B, hU, hH, hT, hL, hin, hout, hB, hb⟩ := finite_reserve W hc hr hr'
  obtain ⟨A, hA, ha⟩ := finite_active S V hd hc hU (a := 4*n) hH hT hL hr hin hout hw hw'
  exact ⟨A, B, hA, hB, cancellation hL he ha hb⟩

/-- One pair, simultaneously for every ordinary antidiagonal. -/
theorem covariance_with_window (S : Finset (Core n)) (V : Space S) (W : Space (Site n))
    (hr : 0 < r) (hr' : r ≤ 2*n) (hd : codim V ≤ r) (he : 8 * codim W ≤ r)
    (hw : (2*n)^2 ≤ w * r^2) (hw' : 0 < w) :
    ∃ (A : Mat S) (B : Mat (Site n)), Active S V r A ∧ Admissible W r B ∧
      ∀ h : ℕ, |combined S A B h| ≤ dualCost n w + 1 := by
  have hh (c : Fin (12*n) → ℝ) (hc : ∑ h, |c h| ≤ 1) :
      ∃ x ∈ attainable S V W r, ∑ h, c h * x h ≤ dualCost n w := by
    obtain ⟨A, B, hA, hB, h⟩ := dual_covariance S V W hr hr' hd he hw hw' (extend_unit hc)
    rw [combined_trace] at h
    exact ⟨_, ⟨A, B, hA, hB, rfl⟩, h⟩
  obtain ⟨x, ⟨A, B, hA, hB, rfl⟩, hx⟩ := cube_separator _
    (attainable_convex S V W r) (dualCost n w) (dualCost_nonneg _ _) hh
  refine ⟨A, B, hA, hB, fun h => ?_⟩
  rcases lt_or_ge h (12*n) with h₁ | h₁
  · exact hx ⟨h,h₁⟩
  · rw [combined_outside S A B h₁, abs_zero]
    exact add_nonneg (dualCost_nonneg _ _) zero_le_one

def window (n r : ℕ) := ⌈((2 * (n : ℝ)) / r)^2⌉₊

theorem window_spec (hr : 0 < r) : (2*n)^2 ≤ window n r * r^2 ∧ 0 < window n r := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hr₀ : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  constructor
  · have h : ((2 * (n : ℝ)) / r)^2 ≤ (window n r : ℝ) := Nat.le_ceil _
    rw [div_pow, div_le_iff₀ (by positivity)] at h
    exact_mod_cast h
  · exact Nat.ceil_pos.mpr (by positivity)

/-- Finite ordinary Hankel covariance, with explicit constants and N = 2n.
The subspaces and the active mask are arbitrary. In particular no assumption
on the distribution of the missing sites enters the proof. -/
theorem covariance (S : Finset (Core n)) (V : Space S) (W : Space (Site n))
    (hr : 0 < r) (hr' : r ≤ 2*n) (hd : codim V ≤ r) (he : 8 * codim W ≤ r) :
    ∃ (A : Mat S) (B : Mat (Site n)), Active S V r A ∧ Admissible W r B ∧
      ∀ h : ℕ, |combined S A B h| ≤
        (70/32 : ℝ) * ⌈((2 * (n : ℝ)) / r)^2⌉₊ +
        16 * Real.pi * (1 + Real.log (2 * (n : ℝ))) + 1 := by
  obtain ⟨hw, hw'⟩ := window_spec (n := n) hr
  obtain ⟨A, B, hA, hB, h⟩ := covariance_with_window S V W hr hr' hd he hw hw'
  refine ⟨A, B, hA, hB, fun j => (h j).trans (le_of_eq ?_)⟩
  unfold dualCost window logCost
  push_cast
  ring

end Opposed
