/-
Formal supplement to the positive-coefficient manuscript, 29 December 2026.
Sepehr Karimi directed the research. OpenAI Codex (GPT-6.3 Astra)
developed the argument, Lean formalization and verification.
-/
import Example
import Mathlib.Data.Set.Card

set_option autoImplicit false
namespace PositiveReview

/-- Translate the sufficiency result to the paper's data. The bijection
assigns each exponent to exactly one labelled position. The tiling hypothesis
uses unique pairs, and the output counts ordinary natural-number tuples. -/
theorem from_tiling {h q : ℕ} (hq : 2 ≤ q)
    (b : Fin h → ℕ) (E : Finset ℕ) (a : Fin h ≃ E)
    (hb : ∀ i, b i = q ^ (a i).val) (h0 : 0 ∈ E) (T : Set ℤ)
    (hT : ∀ x : ℤ, ∃! p : ↥E × ↥T, (p.1.val : ℤ) + p.2.val = x) :
    ∃ (A : Set ℕ) (K N : ℕ), A.Infinite ∧ 0 < K ∧ ∀ n ≥ N,
      let R : Set (Fin h → ℕ) := {x | (∀ i, x i ∈ A) ∧ ∑ i, b i * x i = n}
      R.Finite ∧ R.ncard = K := by
  let : NeZero q := ⟨by omega⟩
  let e : Fin h → ℕ := fun i => (a i).val
  have hz : ∃ i, e i = 0 := by
    refine ⟨a.symm ⟨0,h0⟩, ?_⟩
    simp [e]
  have ht : PositiveForms.Tiles e := by
    refine ⟨T, fun x => ?_⟩
    obtain ⟨⟨j,t⟩,hx,uniq⟩ := hT x
    change (j.val : ℤ) + t.val = x at hx
    refine ⟨a.symm j, ?_, ?_⟩
    · simp [e, ← hx]
    · intro i hi
      have hp := uniq (a i, ⟨x - e i, hi⟩)
        (show ((a i).val : ℤ) + (x - e i) = x by unfold e; omega)
      have hj : a i = j := congrArg Prod.fst hp
      exact a.injective (hj.trans (a.apply_symm_apply j).symm)
  obtain ⟨A,L,N,hA,stable⟩ := PositiveForms.sufficiency (q := q) hq e hz ht
  have hpos : 0 < q ^ L := pow_pos (by omega) L
  refine ⟨A, q ^ L, N, hA, hpos, ?_⟩
  intro n hn R
  have count : R.ncard = q ^ L := by
    rw [← stable n hn, ← Nat.card_coe_set_eq, PositiveForms.rep]
    apply Nat.card_congr
    exact
      { toFun := fun x => ⟨fun i => ⟨x.val i, x.property.1 i⟩,
          by simpa only [hb,e] using x.property.2⟩
        invFun := fun x => ⟨fun i => (x.val i).val,
          fun i => (x.val i).property, by simpa only [hb,e] using x.property⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  exact ⟨Set.finite_of_ncard_pos (count.symm ▸ hpos), count⟩

end PositiveReview
