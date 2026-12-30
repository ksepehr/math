/-
Research directed by Sepehr Karimi.
Mathematical argument and Lean implementation by OpenAI Codex (GPT-6.3 Astra).
29 December 2026 UTC.
-/
import Expansion
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.SplitIfs
open Finset Function
noncomputable section
namespace PositiveForms

variable {α β : Type}

theorem stable_card_at (f : α → ℕ) (g : β → ℕ)
    (hf : Bijective f) (n : ℕ) (h : ∀ b, g b ≤ n) :
    Nat.card {x : α × β // f x.1 + g x.2 = n} = Nat.card β := by
  let t : {x : α × β // f x.1 + g x.2 = n} → β := fun x => x.val.2
  apply Nat.card_congr
  apply Equiv.ofBijective t
  constructor
  · rintro ⟨⟨a,b⟩,hab⟩ ⟨⟨c,d⟩,hcd⟩ he
    change b = d at he
    subst d
    change f a + g b = n at hab
    change f c + g b = n at hcd
    have : a = c := hf.injective (by omega)
    subst c
    rfl
  · intro b
    obtain ⟨a,ha⟩ := hf.surjective (n - g b)
    exact ⟨⟨⟨a,b⟩,ha ▸ Nat.sub_add_cancel (h b)⟩,rfl⟩

theorem count_at {q : ℕ} [NeZero q] {I J : Type} [Finite J]
    (hq : 1 < q) (p : I → ℕ) (e : (ℕ ⊕ J) ≃ I)
    (he : ∀ i, p (e (.inl i)) = i) (n : ℕ)
    (h : ∀ x : Word q J, total (p ∘ e ∘ Sum.inr) x ≤ n) :
    Nat.card {w : Word q I // total p w = n} = q ^ Nat.card J := by
  rw [← card_Word, ← stable_card_at _ _ (bijective_total hq) n h]
  exact Nat.card_congr (Equiv.subtypeEquiv (splitWord e)
    (fun w => (congrArg (· = n) (splitWord_sum p e he w)).to_iff))

namespace Example
def exp (i : Fin 3) : ℕ := if i = 0 then 0 else if i = 1 then 1 else 5
def d (j : ℕ) : ℕ := if j = 0 then 2 else 3*(j-1)
def put : ℕ ⊕ Fin 2 → Slots (Fin 3) ℕ
  | .inl n =>
    if n % 3 = 0 then ⟨0,n/3+1⟩
    else if n % 3 = 1 then ⟨1,n/3+1⟩
    else if n = 2 then ⟨0,0⟩
    else ⟨2,n/3⟩
  | .inr j => ⟨if j = 0 then 1 else 2,0⟩

def get (s : Slots (Fin 3) ℕ) : ℕ ⊕ Fin 2 :=
  if s.2 = 0 ∧ s.1 ≠ 0 then .inr (if s.1 = 1 then 0 else 1)
  else .inl (place exp d s)

theorem put_left (n : ℕ) : place exp d (put (.inl n)) = n := by
  simp only [place,put]
  split_ifs <;> norm_num [exp,d] <;> (try split_ifs) <;> omega

def digitsEquiv : (ℕ ⊕ Fin 2) ≃ Slots (Fin 3) ℕ where
  toFun := put
  invFun := get
  left_inv := by
    rintro (n|j)
    · simp only [get,put_left]
      simp only [put]
      split_ifs <;> simp_all
      omega
    · fin_cases j <;> decide
  right_inv := by
    rintro ⟨i,j⟩
    rcases j with _|j
    · fin_cases i <;> decide
    · fin_cases i <;> norm_num [get,place,exp,d,put] <;> (try split_ifs) <;> (try simp_all) <;> omega

theorem hd : Injective d := by
  intro i j
  unfold d
  split_ifs <;> omega

/-- For coefficients 1, 2 and 32, use all binary positions divisible by
three and also position two. The two free slots have weights 8 and 128. -/
theorem four (n : ℕ) (hn : 136 ≤ n) : rep 2 exp (digitSet 2 d) n = 4 := by
  have hq : 1 < (2:ℕ) := by decide
  rw [rep_eq hq exp d hd, count_at hq _ digitsEquiv put_left n]
  · simp
  intro x
  unfold total
  rw [Finsupp.sum_of_support_subset x (subset_univ _) _ (by simp), Fin.sum_univ_two]
  change 8 * (x 0).val + 128 * (x 1).val ≤ n
  omega

#print axioms PositiveForms.Example.four
end Example
end PositiveForms
