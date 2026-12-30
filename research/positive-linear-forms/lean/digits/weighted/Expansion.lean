/-
Research directed by Sepehr Karimi.
Mathematical argument and Lean implementation by OpenAI Codex (GPT-6.3 Astra).
29 December 2026 UTC.
-/
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finsupp.Basic
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

open Finset Function
noncomputable section
namespace PositiveForms

variable {q : ℕ} [NeZero q] {I J : Type}

abbrev Word (q : ℕ) [NeZero q] (I : Type) := I →₀ Fin q

/-- A positional expansion. Distinct slots may contribute at the same exponent. -/
def total (p : I → ℕ) (w : Word q I) : ℕ :=
  w.sum fun i d => q ^ p i * d.val

theorem total_embDomain (p : I → ℕ) (e : J ↪ I) (w : Word q J) :
    total p (Finsupp.embDomain e w) = total (p ∘ e) w :=
  Finsupp.sum_embDomain

theorem total_dom (p : I → ℕ) (e : J ≃ I) (w : Word q J) :
    total p (Finsupp.equivMapDomain e w) = total (p ∘ e) w :=
  by
    have he : Finsupp.equivMapDomain e w = Finsupp.embDomain e.toEmbedding w := by
      apply Finsupp.ext
      intro i
      obtain ⟨j,rfl⟩ := e.surjective i
      rw [Finsupp.equivMapDomain_apply, e.symm_apply_apply]
      exact (Finsupp.embDomain_apply_self e.toEmbedding w j).symm
    rw [he]
    exact total_embDomain p e.toEmbedding w

theorem total_range (w : Word q ℕ) {r : ℕ} (hw : w.support ⊆ range r) :
    total id w = ∑ i ∈ range r, q ^ i * (w i).val :=
  w.sum_of_support_subset hw _ (by simp)

theorem range_head (q : ℕ) [NeZero q] (r : ℕ) (f : ℕ → Fin q) :
    (∑ i ∈ range (r+1), q^i * (f i).val) =
      q * (∑ i ∈ range r, q^i * (f (i+1)).val) + (f 0).val := by
  simp only [sum_range_succ', mul_sum, pow_zero, one_mul, pow_succ', mul_assoc]

theorem digit_unique (r : ℕ) (f g : ℕ → Fin q)
    (h : ∑ i ∈ range r, q^i * (f i).val = ∑ i ∈ range r, q^i * (g i).val) :
    ∀ i < r, f i = g i := by
  induction r generalizing f g with
  | zero => simp
  | succ r ih =>
    rw [range_head, range_head] at h
    have h0 := congrArg (· % q) h
    simp only [Nat.mul_add_mod, Nat.mod_eq_of_lt (f 0).isLt, Nat.mod_eq_of_lt (g 0).isLt] at h0
    rw [h0] at h
    have ht := Nat.eq_of_mul_eq_mul_left (NeZero.pos q) (Nat.add_right_cancel h)
    intro i hi
    cases i with
    | zero => exact Fin.ext h0
    | succ j => exact ih (fun i => f (i+1)) (fun i => g (i+1)) ht j (by omega)

theorem bijective_total (hq : 1 < q) : Bijective (total (q := q) (id : ℕ → ℕ)) := by
  classical
  constructor
  · intro f g h
    let r := (f.support ∪ g.support).sup id + 1
    have hr : (f.support ∪ g.support) ⊆ range r := by
      intro i hi
      exact mem_range.mpr (Nat.lt_succ_of_le (le_sup (f := id) hi))
    have hf : f.support ⊆ range r := Subset.trans subset_union_left hr
    have hg : g.support ⊆ range r := Subset.trans subset_union_right hr
    rw [total_range f hf, total_range g hg] at h
    apply Finsupp.ext
    intro i
    by_cases hi : i < r
    · exact digit_unique r f g h i hi
    · have H : i ∉ range r := by simpa using hi
      rw [Finsupp.notMem_support_iff.mp (mt (@hf i) H),
          Finsupp.notMem_support_iff.mp (mt (@hg i) H)]
  · intro x
    have aux (r : ℕ) : ∀ x : ℕ, x < q^r →
        ∃ f : ℕ → Fin q, (∀ i ≥ r, f i = 0) ∧ ∑ i ∈ range r, q^i * (f i).val = x := by
      induction r with
      | zero =>
        intro x hx
        simp only [pow_zero] at hx
        exact ⟨fun _ => 0, by simp, by simp [show x = 0 by omega]⟩
      | succ r ih =>
        intro x hx
        rw [pow_succ] at hx
        obtain ⟨f,hf,h⟩ := ih (x/q) ((Nat.div_lt_iff_lt_mul (NeZero.pos q)).mpr hx)
        let a : Fin q := ⟨x % q, Nat.mod_lt _ (NeZero.pos q)⟩
        refine ⟨(fun i => Nat.casesOn i a f), ?_, ?_⟩
        · intro i hi
          cases i with
          | zero => omega
          | succ j => exact hf j (by omega)
        · rw [range_head]
          change q * (∑ i ∈ range r, q ^ i * (f i).val) + x % q = x
          rw [h, Nat.div_add_mod]
    obtain ⟨f,hf,h⟩ := aux x x (Nat.lt_pow_self hq)
    let w : Word q ℕ := Finsupp.onFinset (range x) f (by
      intro i hi
      exact mem_range.mpr (lt_of_not_ge fun he => hi (hf i he)))
    have hw : w.support ⊆ range x := by
      intro i hi
      exact mem_range.mpr (lt_of_not_ge fun he => Finsupp.mem_support_iff.mp hi (hf i he))
    exact ⟨w, (total_range w hw).trans h⟩

/-- Place values at different indices are distinct. -/
theorem total_injective (hq : 1 < q) (p : I → ℕ) (hp : Injective p) :
    Injective (total (q := q) p) := by
  intro f g h
  let e : I ↪ ℕ := ⟨p,hp⟩
  apply Finsupp.embDomain_injective e
  apply (bijective_total hq).injective
  rw [total_embDomain, total_embDomain]
  exact h

theorem total_split (p : I ⊕ J → ℕ) (f : Word q (I ⊕ J)) :
    total p f =
      total (p ∘ Sum.inl) (Finsupp.sumFinsuppEquivProdFinsupp f).1 +
      total (p ∘ Sum.inr) (Finsupp.sumFinsuppEquivProdFinsupp f).2 := by
  classical
  have hf : f.support = (Finsupp.sumFinsuppEquivProdFinsupp f).1.support.disjSum
      (Finsupp.sumFinsuppEquivProdFinsupp f).2.support := by
    ext i
    cases i <;> simp [Finsupp.mem_support_iff]
  simp only [total, Finsupp.sum, hf, sum_disjSum, comp_apply,
    Finsupp.fst_sumFinsuppEquivProdFinsupp, Finsupp.snd_sumFinsuppEquivProdFinsupp]

abbrev Slots (I J : Type) := Σ _ : I, J

def place (a : I → ℕ) (d : J → ℕ) (t : Slots I J) : ℕ := a t.1 + d t.2

def rows [Fintype I] :
    Word q (Slots I J) ≃ (I → Word q J) :=
  Finsupp.sigmaFinsuppEquivPiFinsupp

theorem rows_apply [Fintype I] (f : Word q (Slots I J)) (i : I) (j : J) :
    rows f i j = f ⟨i,j⟩ :=
  Finsupp.sigmaFinsuppEquivPiFinsupp_apply f i j

theorem total_rows [Fintype I] (a : I → ℕ) (d : J → ℕ) (f : Word q (Slots I J)) :
    total (place a d) f = ∑ i, q^(a i) * total d (rows f i) := by
  classical
  have hf : f.support = univ.sigma (fun i => (rows f i).support) := by
    ext ⟨i,j⟩
    simp only [mem_sigma, mem_univ, true_and, Finsupp.mem_support_iff, rows_apply]
  simp only [total, Finsupp.sum, hf, sum_sigma, place, pow_add, mul_sum, rows_apply, mul_assoc]

/-- Every free choice of a second parameter gives a unique representation
as soon as all of the second contributions fit under the target. -/
theorem stable_card {α β : Type} [Finite β] (f : α → ℕ) (g : β → ℕ)
    (hf : Bijective f) :
    ∃ N, ∀ n : ℕ, N ≤ n →
      Nat.card {x : α × β // f x.1 + g x.2 = n} = Nat.card β := by
  obtain ⟨N,hN⟩ := Finite.bddAbove_range g
  refine ⟨N, fun n hn => ?_⟩
  let t : {x : α × β // f x.1 + g x.2 = n} → β := fun x => x.val.2
  apply Nat.card_congr
  apply Equiv.ofBijective t
  constructor
  · rintro ⟨⟨a,b⟩,hab⟩ ⟨⟨c,d⟩,hcd⟩ rfl'
    change b = d at rfl'
    subst d
    change f a + g b = n at hab
    change f c + g b = n at hcd
    have : a = c := hf.injective (by omega)
    subst c
    rfl
  · intro b
    have hb : g b ≤ n := le_trans (hN ⟨b,rfl⟩) hn
    obtain ⟨a,ha⟩ := hf.surjective (n - g b)
    exact ⟨⟨⟨a,b⟩,ha ▸ Nat.sub_add_cancel hb⟩,rfl⟩

theorem card_Word [Finite J] : Nat.card (Word q J) = q ^ Nat.card J := by
  rw [Nat.card_congr Finsupp.equivFunOnFinite, Nat.card_fun, Nat.card_fin]

def splitWord (e : (ℕ ⊕ J) ≃ I) :
    Word q I ≃ (Word q ℕ × Word q J) :=
  (Finsupp.domCongr e).toEquiv.symm.trans Finsupp.sumFinsuppEquivProdFinsupp

theorem splitWord_sum (p : I → ℕ) (e : (ℕ ⊕ J) ≃ I)
    (he : ∀ i, p (e (.inl i)) = i) (w : Word q I) :
    total p w = total id (splitWord e w).1 +
      total (p ∘ e ∘ Sum.inr) (splitWord e w).2 := by
  obtain ⟨v,rfl⟩ := (Finsupp.domCongr (M := Fin q) e).surjective w
  have h : splitWord e ((Finsupp.domCongr e) v) = Finsupp.sumFinsuppEquivProdFinsupp v :=
    congrArg Finsupp.sumFinsuppEquivProdFinsupp ((Finsupp.domCongr e).symm_apply_apply v)
  rw [h, Finsupp.domCongr_apply, total_dom, total_split]
  have hi : (p ∘ e) ∘ Sum.inl = id := funext he
  rw [hi]
  rfl

theorem count_total [Finite J] (hq : 1 < q) (p : I → ℕ) (e : (ℕ ⊕ J) ≃ I)
    (he : ∀ i, p (e (.inl i)) = i) :
    ∃ N, ∀ n : ℕ, N ≤ n → Nat.card {w : Word q I // total p w = n} = q ^ Nat.card J := by
  let : Finite (Word q J) := Finite.of_equiv (J → Fin q) Finsupp.equivFunOnFinite.symm
  obtain ⟨N,hN⟩ := stable_card _ (total (q := q) (p ∘ e ∘ Sum.inr)) (bijective_total hq)
  refine ⟨N,fun n hn => ?_⟩
  rw [← card_Word, ← hN n hn]
  exact Nat.card_congr (Equiv.subtypeEquiv (splitWord e)
    (fun w => (congrArg (· = n) (splitWord_sum p e he w)).to_iff))

/-- Each unselected slot accounts for one unit of excess. -/
abbrev Unused (s : ℕ → I) := {x : I // x ∉ Set.range s}

def separate (s : ℕ → I) (hs : Injective s) : (ℕ ⊕ Unused s) ≃ I := by
  classical
  exact (Equiv.sumCongr (Equiv.ofInjective s hs) (Equiv.refl _)).trans
    (Equiv.sumCompl (· ∈ Set.range s))

theorem separate_left (s : ℕ → I) (hs : Injective s) (i : ℕ) :
    separate s hs (.inl i) = s i := rfl

/-- Ordered count, with each slot independently taking any value in A. -/
def rep [Fintype I] (q : ℕ) (a : I → ℕ) (A : Set ℕ) (n : ℕ) : ℕ :=
  Nat.card {x : I → A // ∑ i, q^(a i) * (x i).val = n}

def digitSet (q : ℕ) [NeZero q] (d : J → ℕ) : Set ℕ :=
  Set.range (total (q := q) d)

theorem rep_eq [Fintype I] (hq : 1 < q) (a : I → ℕ) (d : J → ℕ)
    (hd : Injective d) (n : ℕ) :
    rep q a (digitSet q d) n = Nat.card {w : Word q (Slots I J) // total (place a d) w = n} := by
  let e : Word q J ≃ digitSet q d := Equiv.ofInjective _ (total_injective hq d hd)
  let u : Word q (Slots I J) ≃ (I → digitSet q d) :=
    rows.trans (Equiv.arrowCongr (Equiv.refl I) e)
  symm
  exact Nat.card_congr (Equiv.subtypeEquiv u
    (fun w => (congrArg (· = n) (total_rows a d w)).to_iff))

theorem rep_stable [Fintype I] (hq : 1 < q) (a : I → ℕ) (d : J → ℕ)
    (hd : Injective d) (s : ℕ → Slots I J) (hs : RightInverse s (place a d))
    [Finite (Unused s)] :
    ∃ N, ∀ n, N ≤ n → rep q a (digitSet q d) n = q ^ Nat.card (Unused s) := by
  obtain ⟨N,hN⟩ := count_total hq (place a d) (separate s hs.injective) hs
  exact ⟨N,fun n hn => (rep_eq hq a d hd n).trans (hN n hn)⟩

theorem finite_unused [Fintype I] (a : I → ℕ) (d : J → ℕ) (hd : Injective d)
    (s : ℕ → Slots I J) (hs : RightInverse s (place a d)) (N : ℕ)
    (hu : ∀ t t', N ≤ place a d t → place a d t = place a d t' → t = t') :
    Finite (Unused s) := by
  have hb (x : Unused s) : d x.val.2 < N := by
    apply lt_of_not_ge
    intro h
    exact x.property ⟨place a d x.val, (hu x.val (s (place a d x.val))
      (le_trans h (Nat.le_add_left _ _)) (hs _).symm).symm⟩
  let f : Unused s → I × Fin N := fun x => (x.val.1, ⟨d x.val.2,hb x⟩)
  refine Finite.of_injective f ?_
  rintro ⟨⟨i,j⟩,hx⟩ ⟨⟨k,l⟩,hy⟩ h
  have hi : i = k := congrArg Prod.fst h
  have hj : j = l := hd (congrArg (fun t => t.2.val) h)
  subst k l
  rfl

omit [NeZero q] in
theorem infinite_of_stable [Fintype I] (a : I → ℕ) (A : Set ℕ) (K N : ℕ)
    (hK : K ≠ 0) (h : ∀ n, N ≤ n → rep q a A n = K) : A.Infinite := by
  intro hA
  let : Finite A := hA.to_subtype
  obtain ⟨M,hM⟩ := Finite.bddAbove_range (fun x : I → A => ∑ i, q^(a i) * (x i).val)
  let n := M+N+1
  have hi : IsEmpty {x : I → A // ∑ i, q^(a i) * (x i).val = n} := by
    constructor
    rintro ⟨x,hx⟩
    have hm : n ≤ M := hM ⟨x,hx⟩
    unfold n at hm
    omega
  apply hK
  rw [← h n (by unfold n; omega)]
  exact Nat.card_of_isEmpty

/-- A translation tiling with labels. At each site exactly one label works. -/
def Tiles (a : I → ℕ) : Prop :=
  ∃ T : Set ℤ, ∀ t : ℤ, ∃! i : I, t - a i ∈ T

/-- Filling the initial interval turns a tiling of all integers into a cover
of all natural numbers with only finitely many redundant digit slots. -/
theorem patch [Fintype I] (a : I → ℕ) (hz : ∃ i, a i = 0) (ht : Tiles a) :
    ∃ D : Set ℕ, let p := place a (fun d : D => d.val)
                 Surjective p ∧ ∃ N, ∀ t t', N ≤ p t → p t = p t' → t = t' := by
  obtain ⟨T,hT⟩ := ht
  obtain ⟨i0,hi0⟩ := hz
  obtain ⟨m,hm⟩ := Finite.bddAbove_range a
  have ha (i : I) : a i ≤ m := hm ⟨i,rfl⟩
  let D : Set ℕ := {j | j ≤ m ∨ (j : ℤ) ∈ T}
  refine ⟨D, ?_, 2*m+1, ?_⟩
  · intro n
    by_cases hn : n ≤ m
    · exact ⟨⟨i0,⟨n,Or.inl hn⟩⟩, by simp [place,hi0]⟩
    obtain ⟨i,hi,_⟩ := hT n
    have hb := ha i
    have hd : n - a i ∈ D := by
      right
      rw [Nat.cast_sub (by omega : a i ≤ n)]
      exact hi
    exact ⟨⟨i,⟨n-a i,hd⟩⟩, Nat.add_sub_of_le (by omega : a i ≤ n)⟩
  · rintro ⟨i,⟨u,hu⟩⟩ ⟨j,⟨v,hv⟩⟩ hx hy
    change 2*m+1 ≤ a i + u at hx
    change a i + u = a j + v at hy
    have hai := ha i
    have haj := ha j
    have huT : (u : ℤ) ∈ T := Or.resolve_left hu (by omega)
    have hvT : (v : ℤ) ∈ T := Or.resolve_left hv (by omega)
    have hij : i = j := (hT ((a i : ℤ) + u)).unique
      (show (a i : ℤ) + u - a i ∈ T by simpa using huT)
      (show (a i : ℤ) + u - a j ∈ T by
        rw [show (a i : ℤ) + u - a j = v by omega]
        exact hvT)
    subst j
    have huv : u = v := by omega
    subst v
    rfl

/-- Sufficiency direction of the positive classification in the preprint. -/
theorem sufficiency [Fintype I] (hq : 1 < q) (a : I → ℕ) (hz : ∃ i, a i = 0)
    (ht : Tiles a) :
    ∃ (A : Set ℕ) (L N : ℕ), A.Infinite ∧ ∀ n, N ≤ n → rep q a A n = q^L := by
  obtain ⟨D,hp,N,hN⟩ := patch a hz ht
  let d : D → ℕ := Subtype.val
  have hd : Injective d := Subtype.val_injective
  let s := surjInv hp
  have hs : RightInverse s (place a d) := rightInverse_surjInv hp
  have hfin := finite_unused a d hd s hs N hN
  obtain ⟨M,hM⟩ := rep_stable hq a d hd s hs
  exact ⟨digitSet q d, Nat.card (Unused s), M, infinite_of_stable a _ _ M
    (pow_ne_zero _ (NeZero.ne q)) hM, hM⟩

#print axioms PositiveForms.rep_stable
#print axioms PositiveForms.sufficiency
end PositiveForms
