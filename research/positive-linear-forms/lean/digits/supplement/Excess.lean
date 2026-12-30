/-
Formal supplement to the positive-coefficient manuscript, 29 December 2026.
Sepehr Karimi directed the research. OpenAI Codex (GPT-6.3 Astra)
developed the argument, Lean formalization and verification.
-/
import TilingStatement
import Mathlib.Data.Fintype.BigOperators

set_option autoImplicit false
namespace PositiveReview
open Function PositiveForms
noncomputable section

/-- Indices contributing a digit at j. The inequality excludes a negative
difference before natural-number subtraction. -/
def labels {I : Type} (a : I → ℕ) (D : Set ℕ) (j : ℕ) : Set I :=
  {i | a i ≤ j ∧ j - a i ∈ D}

private theorem fiber_count {I : Type} (a : I → ℕ) (D : Set ℕ) (j : ℕ) :
    {t : Slots I ↥D | place a Subtype.val t = j}.ncard = (labels a D j).ncard := by
  rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
  apply Nat.card_congr
  refine
    { toFun := fun t => ⟨t.val.1, ?_⟩
      invFun := fun i => ⟨⟨i.val, ⟨j - a i.val, i.property.2⟩⟩, ?_⟩
      left_inv := ?_
      right_inv := fun _ => rfl }
  · have h : a t.val.1 + t.val.2.val = j := t.property
    exact ⟨by omega, (show j - a t.val.1 = t.val.2.val by omega).symm ▸ t.val.2.property⟩
  · exact Nat.add_sub_of_le i.property.1
  · rintro ⟨⟨i, ⟨d,hd⟩⟩, h⟩
    change a i + d = j at h
    subst j
    apply Subtype.ext
    simp

/-- Index each unused slot by its place and remove the slot chosen there. -/
private theorem excess_card {S : Type} (p : S → ℕ) (s : ℕ → S)
    (hs : RightInverse s p) (N : ℕ)
    (hf : ∀ j, {t | p t = j}.Finite)
    (hu : ∀ t t', N ≤ p t → p t = p t' → t = t') :
    Nat.card (Unused s) = ∑ j : Fin N, ({t | p t = j.val}.ncard - 1) := by
  classical
  let U : Fin N → Set S := fun j => {t | p t = j.val} \ {s j.val}
  let f : (Σ j, ↥(U j)) → Unused s := fun ⟨j,t⟩ => ⟨t.val, by
    rintro ⟨k,hk⟩
    have he : k = j.val := (hs k).symm.trans ((congrArg p hk).trans t.property.1)
    exact t.property.2 ((congrArg s he.symm).trans hk).symm⟩
  have h : Bijective f := by
    constructor
    · rintro ⟨j,⟨x,hx⟩⟩ ⟨k,⟨y,hy⟩⟩ h
      have he : x = y := congrArg Subtype.val h
      subst y
      have hj : j = k := Fin.ext (hx.1.symm.trans hy.1)
      subst k
      rfl
    · rintro ⟨t,ht⟩
      have hb : p t < N := by
        by_contra! h
        exact ht ⟨p t, (hu t (s (p t)) h (hs (p t)).symm).symm⟩
      exact ⟨⟨⟨p t,hb⟩, ⟨t,rfl, fun he => ht ⟨p t, Eq.symm he⟩⟩⟩,rfl⟩
  let _ : ∀ j, Fintype (U j) := fun j => (hf j.val).sdiff.fintype
  rw [← Nat.card_congr (Equiv.ofBijective f h), Nat.card_eq_fintype_card, Fintype.card_sigma]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
  exact Set.ncard_sdiff_singleton_of_mem (show s j.val ∈ {t | p t = j.val} from hs j.val)

/-- The exponent in the construction is the sum of the excess multiplicities.
The cutoff N bounds exceptional digit positions. M bounds the exceptional targets. -/
theorem count_by_excess {I : Type} [Fintype I] {q : ℕ} [NeZero q] (hq : 2 ≤ q)
    (a : I → ℕ) (D : Set ℕ) (N : ℕ)
    (hc : ∀ j, (labels a D j).Nonempty)
    (hu : ∀ j, N ≤ j → (labels a D j).ncard = 1) :
    let A := digitSet q (fun d : ↥D => d.val)
    A.Infinite ∧ ∃ M, ∀ n ≥ M, rep q a A n = q ^ ∑ j : Fin N, ((labels a D j).ncard - 1) := by
  let p := place a (fun d : ↥D => d.val)
  have hp (j : ℕ) : 0 < {t | p t = j}.ncard :=
    (fiber_count a D j).symm ▸ (Set.ncard_pos (Set.toFinite _)).mpr (hc j)
  have hs : Surjective p := fun j => Set.nonempty_of_ncard_ne_zero (hp j).ne'
  let s := surjInv hs
  have h : RightInverse s p := rightInverse_surjInv hs
  have unique (t t') (hN : N ≤ p t) (he : p t = p t') : t = t' := by
    have ho : {x | p x = p t}.ncard = 1 := (fiber_count a D _).trans (hu _ hN)
    obtain ⟨x,hx⟩ := Set.ncard_eq_one.mp ho
    have ht : t ∈ ({x} : Set _) := hx ▸ (show t ∈ {y | p y = p t} from rfl)
    have ht' : t' ∈ ({x} : Set _) := hx ▸ (show t' ∈ {y | p y = p t} from he.symm)
    exact Eq.trans ht (Eq.symm ht')
  have hfin := finite_unused a _ Subtype.val_injective s h N unique
  have hcard := excess_card p s h N (fun j => Set.finite_of_ncard_pos (hp j)) unique
  obtain ⟨M,hM⟩ := rep_stable (q := q) hq a _ Subtype.val_injective s h
  refine ⟨infinite_of_stable a _ _ M (pow_ne_zero _ (NeZero.ne q)) hM, M, ?_⟩
  intro n hn
  rw [hM n hn, hcard]
  simp only [p,fiber_count]

end
end PositiveReview
