/-
Cyclic Fuglede, two open arms in the positive-sign case.

Research direction: Sepehr Karimi.
Mathematics, formalization and explanatory text: OpenAI Codex (GPT-6.3 Astra).
-/
import PacketGram

/-!
The first common q letter is omitted. At depth h the tested prefix consists
of the first h *additional* letters. We use total digit functions and only
read positions strictly below the terminal depth.
-/

noncomputable section

open Finset

namespace CF.Tree

variable {q : ℕ} {X Y : Type} (a : X → ℕ → Fin q) (b : Y → ℕ → Fin q)

/-- Prefix after the first common digit. -/
def node (h : ℕ) (x : X) : Fin h → Fin q := fun i => a x i

theorem node_zero (x : X) (y : Y) : node a 0 x = node b 0 y := by
  funext i
  exact Fin.elim0 i

theorem node_succ (h : ℕ) (x : X) (y : Y) :
    node a (h + 1) x = node b (h + 1) y ↔
      node a h x = node b h y ∧ a x h = b y h := by
  constructor
  · intro e
    exact ⟨funext fun i => congrFun e i.castSucc, congrFun e (Fin.last h)⟩
  · rintro ⟨e, f⟩
    funext i
    induction i using Fin.lastCases with
    | last => exact f
    | cast i => exact congrFun e i

variable [Fintype X]

/-- The rows in the same depth-h cell as x. -/
def cell (h : ℕ) (x : X) : Finset X := univ.filter fun y => node a h y = node a h x

def children (h : ℕ) (x : X) (i : Fin q) : Finset X :=
  (cell a h x).filter fun y => a y h = i

/-- Every occupied current prefix splits into q equally populated children. -/
def Uniform (h : ℕ) : Prop :=
  ∀ x i j, #(children a h x i) = #(children a h x j)

theorem mem_cell (h : ℕ) (x : X) : x ∈ cell a h x := by simp [cell]

theorem cell_zero (x : X) : cell a 0 x = univ := by
  ext y
  simp [cell, node_zero a a y x]

theorem cell_succ (h : ℕ) (x : X) :
    cell a (h+1) x = children a h x (a x h) := by
  ext y
  simp [cell, children, node_succ]

theorem uniform_exists {h : ℕ} (hu : Uniform a h) (x : X) (i : Fin q) :
    ∃ y, node a h y = node a h x ∧ a y h = i := by
  have hpos : 0 < #(children a h x i) := by
    rw [hu x i (a x h), ← cell_succ]
    exact card_pos.mpr ⟨x, mem_cell a _ _⟩
  obtain ⟨y, hy⟩ := card_pos.mp hpos
  exact ⟨y, (mem_filter.mp (mem_filter.mp hy).1).2, (mem_filter.mp hy).2⟩

theorem uniform_card {h : ℕ} (hu : Uniform a h) (x : X) :
    #(cell a h x) = q * #(cell a (h+1) x) := by
  have ht : ∀ y ∈ cell a h x, a y h ∈ (univ : Finset (Fin q)) :=
    fun _ _ => mem_univ _
  rw [card_eq_sum_card_fiberwise (f := fun y => a y h)
    (s := cell a h x) (t := univ) ht]
  change (∑ i, #(children a h x i)) = _
  rw [sum_eq_card_nsmul (fun i _ => hu x i (a x h)), ← cell_succ, card_univ,
    Fintype.card_fin, smul_eq_mul]

/-- It suffices that each first-arm prefix also occurs on the second arm.
No occupancy assumption on the inner arm or on the odd row tags is used. -/
structure Matched (h d : ℕ) : Prop where
  even : Even d
  size : ∀ x, #(cell a h x) = d
  mate : ∀ x, ∃ y, node a h x = node b h y

theorem matched_zero [Nonempty Y] (he : Even (Fintype.card X)) :
    Matched a b 0 (Fintype.card X) := by
  obtain ⟨y⟩ := ‹Nonempty Y›
  exact ⟨he, fun x => by rw [cell_zero, card_univ], fun x => ⟨y, node_zero a b x y⟩⟩

/-- If no pair from the two arms separates at this step, every occupied
first-arm cell is unchanged and still has a mate. -/
theorem matched_fixed {h d : ℕ} (hm : Matched a b h d)
    (hf : ∀ x y, node a h x = node b h y → a x h = b y h) :
    Matched a b (h+1) d := by
  refine ⟨hm.even, ?_, ?_⟩
  · intro x
    obtain ⟨y, hy⟩ := hm.mate x
    have he : cell a (h+1) x = cell a h x := by
      ext t
      simp only [cell, mem_filter, mem_univ, true_and, node_succ]
      exact ⟨And.left, fun e => ⟨e, (hf t y (e.trans hy)).trans (hf x y hy).symm⟩⟩
    rw [he, hm.size]
  · intro x
    obtain ⟨y, hy⟩ := hm.mate x
    exact ⟨y, (node_succ _ _ _ _ _).mpr ⟨hy, hf x y hy⟩⟩

variable [Fintype Y]

/-- A split on both arms preserves matching and evenness. -/
theorem matched_split [Nonempty X] {h d : ℕ} (hq : Odd q)
    (hm : Matched a b h d) (ha : Uniform a h) (hb : Uniform b h) :
    ∃ d', d = q * d' ∧ Matched a b (h+1) d' := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  have hq0 : 0 < q := (a x₀ h).isLt.bot_lt
  have hs : ∀ x, d = q * #(cell a (h+1) x) := fun x =>
    (hm.size x).symm.trans (uniform_card a ha x)
  refine ⟨_, hs x₀, ?_, ?_, ?_⟩
  · have he := hm.even
    rw [hs x₀, Nat.even_mul] at he
    exact he.resolve_left (Nat.not_even_iff_odd.mpr hq)
  · intro x
    exact Nat.mul_left_cancel hq0 ((hs x).symm.trans (hs x₀))
  · intro x
    obtain ⟨y, hy⟩ := hm.mate x
    obtain ⟨w, hw, hd⟩ := uniform_exists b hb y (a x h)
    exact ⟨w, (node_succ _ _ _ _ _).mpr ⟨hy.trans hw.symm, hd.symm⟩⟩

/-- A split on the second arm supplies a separated pair for the Ramanujan
comparison. -/
theorem separation [Nonempty X] {h d : ℕ} (hq : 1 < q)
    (hm : Matched a b h d) (hb : Uniform b h) :
    ∃ x y, node a h x = node b h y ∧ a x h ≠ b y h := by
  have : Nontrivial (Fin q) :=
    ⟨⟨⟨0, by omega⟩, ⟨1, hq⟩, by simp⟩⟩
  obtain ⟨x⟩ := ‹Nonempty X›
  obtain ⟨y, hy⟩ := hm.mate x
  obtain ⟨k, hk⟩ := exists_ne (a x h)
  obtain ⟨w, hw, hd⟩ := uniform_exists b hb y k
  exact ⟨x, w, hy.trans hw.symm, fun e => hk (hd.symm.trans e.symm)⟩

end CF.Tree
