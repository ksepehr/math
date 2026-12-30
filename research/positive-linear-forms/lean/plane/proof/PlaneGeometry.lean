import TruncationDefs
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Coordinate projection on a rational valuation plane

Section 5 of *Eventually constant representation counts for positive linear forms*.
The filter coordinate p is chosen to be nonconstant on the common direction
space. A second coordinate q detects the whole kernel on that space.

Research directed by Sepehr Karimi. Mathematical development, formalization and
drafting by OpenAI Codex (GPT-6.3 Astra).
-/

namespace PositiveForms.Frequency.Truncation
open Module
noncomputable section

variable {S : Finset ℕ} {W : Submodule ℚ (S → ℚ)}

/-- The valuation vector restricted to the primes of S. -/
def valVec (S : Finset ℕ) (a : ℕ) : S → ℚ := fun r => a.factorization r.val

/-- The two coordinates p, q suffice to identify each vector of W. -/
structure PlaneAxes (W : Submodule ℚ (S → ℚ)) where
  p : S
  q : S
  direction : S → ℚ
  member : direction ∈ W
  flat : direction p = 0
  varies : direction q ≠ 0
  detects : ∀ v ∈ W, v p = 0 → v q = 0 → v = 0

theorem plane_axes (hW : finrank ℚ W = 2) : Nonempty (PlaneAxes W) := by
  have : Nontrivial W := Module.finrank_pos_iff.mp (by omega : 0 < finrank ℚ W)
  obtain ⟨v, hv⟩ := exists_ne (0 : W)
  obtain ⟨p, hp⟩ : ∃ p, v.val p ≠ 0 := by
    by_contra! he
    exact hv (Subtype.ext (funext he))
  let e : W →ₗ[ℚ] ℚ := (LinearMap.proj p).comp W.subtype
  have hsur : Function.Surjective e := by
    intro y
    refine ⟨(y / v.val p) • v, ?_⟩
    rw [map_smul, smul_eq_mul]
    exact div_mul_cancel₀ y hp
  have hk : finrank ℚ (LinearMap.ker e) = 1 := by
    have h := e.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr hsur, finrank_top, finrank_self, hW] at h
    omega
  have : Nontrivial (LinearMap.ker e) :=
    Module.finrank_pos_iff.mp (by omega : 0 < finrank ℚ (LinearMap.ker e))
  obtain ⟨g, hg⟩ := exists_ne (0 : LinearMap.ker e)
  obtain ⟨q, hq⟩ : ∃ q, g.val.val q ≠ 0 := by
    by_contra! he
    exact hg (Subtype.ext (Subtype.ext (funext he)))
  refine ⟨⟨p, q, g.val.val, g.val.property, g.property, hq, ?_⟩⟩
  intro w hw hwp hwq
  let u : LinearMap.ker e := ⟨⟨w, hw⟩, hwp⟩
  obtain ⟨a, ha⟩ := exists_smul_eq_of_finrank_eq_one hk hg u
  have hq' := congrArg (fun l : LinearMap.ker e => l.val.val q) ha
  change a * g.val.val q = w q at hq'
  have ha0 := (mul_eq_zero.mp (hq'.trans hwq)).resolve_right hq
  rw [ha0, zero_smul] at ha
  exact congrArg (fun l : LinearMap.ker e => l.val.val) ha.symm

theorem valVec_outside {a r : ℕ} (ha : a ∈ Nat.factoredNumbers S) (hr : r ∉ S) :
    a.factorization r = 0 := by
  by_contra he
  exact hr (Nat.primeFactors_subset_of_mem_factoredNumbers ha
    (by rw [← Nat.support_factorization]; exact Finsupp.mem_support_iff.mpr he))

theorem valVec_inj {a b : ℕ} (ha : a ∈ Nat.factoredNumbers S)
    (hb : b ∈ Nat.factoredNumbers S) (he : valVec S a = valVec S b) : a = b := by
  apply Nat.factorization_inj ha.1 hb.1
  ext r
  by_cases hr : r ∈ S
  · exact Nat.cast_injective (R := ℚ) (congrFun he ⟨r, hr⟩)
  · rw [valVec_outside ha hr, valVec_outside hb hr]

theorem PlaneAxes.inject (P : PlaneAxes W) {a b : ℕ} (ha : a ∈ Nat.factoredNumbers S)
    (hb : b ∈ Nat.factoredNumbers S) (hw : valVec S a - valVec S b ∈ W)
    (hp : a.factorization P.p.val = b.factorization P.p.val)
    (hq : a.factorization P.q.val = b.factorization P.q.val) : a = b := by
  apply valVec_inj ha hb
  exact sub_eq_zero.mp (P.detects _ hw (by simp [valVec, hp]) (by simp [valVec, hq]))

theorem same_translate {a b : ℕ} {v : S → ℚ} (ha : valVec S a - v ∈ W)
    (hb : valVec S b - v ∈ W) : valVec S a - valVec S b ∈ W := by
  simpa only [sub_sub_sub_cancel_right] using W.sub_mem ha hb

end
end PositiveForms.Frequency.Truncation
