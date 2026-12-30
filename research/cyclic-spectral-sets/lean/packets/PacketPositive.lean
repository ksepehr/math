/-
Cyclic Fuglede, exclusion of the positive-sign packet by two open arms.

Research direction: Sepehr Karimi.
Mathematics, formalization and explanatory text: OpenAI Codex (GPT-6.3 Astra).
-/
import PacketTree

/-!
This is a conditional exclusion theorem. It starts with the two unsigned
Ramanujan kernel identities, uniform splitting furnished by the earlier
witness, and the rank input. In particular, there is no signed contrast,
no hypothesis about the next child of an O row, and no assumption that
future prefix populations are even.
-/

noncomputable section

open Finset

namespace CF.Tree

variable {q : ℕ} {X Y : Type} (a : X → ℕ → Fin q) (b : Y → ℕ → Fin q)

/-- Scaled Ramanujan kernel for the next digit. The factor q to the
current absolute depth is absorbed into the weight. -/
def shell (h : ℕ) (x : X) (y : Y) : ℝ :=
  (if node b (h+1) y = node a (h+1) x then (q : ℝ) else 0) -
  (if node b h y = node a h x then 1 else 0)

/-- Total kernel through h additional digits, with initial contribution c. -/
def kernel (c : ℝ) (w : ℕ → ℝ) (h : ℕ) (x : X) (y : Y) : ℝ :=
  c + ∑ i ∈ range h, w i * shell a b i x y

/-- Value at a pair agreeing through depth h. -/
def contrast (q : ℕ) (c : ℝ) (w : ℕ → ℝ) (h : ℕ) : ℝ :=
  c + ∑ i ∈ range h, w i * ((q : ℝ) - 1)

theorem node_mono {h l : ℕ} (hle : l ≤ h) {x : X} {y : Y}
    (e : node a h x = node b h y) : node a l x = node b l y := by
  funext i
  exact congrFun e ⟨i.val, lt_of_lt_of_le i.isLt hle⟩

theorem kernel_succ (c : ℝ) (w : ℕ → ℝ) (h : ℕ) (x : X) (y : Y) :
    kernel a b c w (h+1) x y =
      kernel a b c w h x y + w h * shell a b h x y := by
  simp only [kernel, sum_range_succ, add_assoc]

theorem contrast_succ (q : ℕ) (c : ℝ) (w : ℕ → ℝ) (h : ℕ) :
    contrast q c w (h+1) = contrast q c w h + w h * ((q : ℝ) - 1) := by
  simp only [contrast, sum_range_succ, add_assoc]

theorem kernel_of_agree (c : ℝ) (w : ℕ → ℝ) {h : ℕ} {x : X} {y : Y}
    (e : node a h x = node b h y) :
    kernel a b c w h x y = contrast q c w h := by
  unfold kernel contrast
  congr 1
  apply sum_congr rfl
  intro i hi
  have hi' := mem_range.mp hi
  rw [shell, if_pos (node_mono a b hi' e).symm, if_pos (node_mono a b hi'.le e).symm]

/-- If the first disagreement is the next digit, the entire tail after
that digit is zero. -/
theorem kernel_of_separate (c : ℝ) (w : ℕ → ℝ) {h n : ℕ} (hn : h < n)
    {x : X} {y : Y} (e : node a h x = node b h y) (f : a x h ≠ b y h) :
    kernel a b c w n x y = contrast q c w h - w h := by
  have hne : ∀ i, h + 1 ≤ i → node b i y ≠ node a i x := by
    intro i hi ei
    exact f ((node_succ _ _ _ _ _).mp (node_mono a b hi ei.symm)).2
  change h + 1 ≤ n at hn
  induction n, hn using Nat.le_induction with
  | base =>
    rw [kernel_succ, kernel_of_agree a b _ _ e, shell, if_neg (hne _ le_rfl), if_pos e.symm]
    ring
  | succ i hi ih =>
    rw [kernel_succ, ih, shell, if_neg (hne _ (Nat.le_succ_of_le hi)), if_neg (hne _ hi)]
    ring

variable [Fintype X]

/-- On one arm a shell sums to q times the new population minus the old
population. This covers both an equal split and an unchanged cell. -/
theorem shell_sum (h : ℕ) (x : X) :
    (∑ y, shell a a h x y) =
      (q : ℝ) * #(cell a (h+1) x) - #(cell a h x) := by
  unfold shell
  rw [sum_sub_distrib, ← sum_filter, ← sum_filter, sum_const, sum_const,
    nsmul_eq_mul, nsmul_eq_mul, mul_one, mul_comm]
  rfl

variable {J : Type} [Fintype J] [DecidableEq X] [Fintype Y]

/-- Hypotheses at the frozen frame. X and Y are two distinct open arms.
Only X needs its own Gram columns. The row labels in each type are
distinct even if some q words coincide. The first shared letter has
already been absorbed into z. -/
structure Candidate (F : Frame X J) where
  n : ℕ
  p : ℝ
  z : ℝ
  u : ℕ → ℝ
  v : ℕ → ℝ
  kept : ℕ → Finset J
  hp : 1 < p
  hq : 1 < q
  odd : Odd q
  even : Even (Fintype.card X)
  mass : F.mass = p * Fintype.card X
  u0 : ∀ h < n, 0 ≤ u h
  v0 : ∀ h < n, 0 ≤ v h
  within : ∀ h ≤ n, ∀ x y, F.K (kept h) x y =
    kernel a a (1 + (p - 1) * z) (fun i => u i + (p - 1) * v i) h x y
  across : ∀ x y, kernel a b (1 - z) (fun i => u i - v i) n x y = 0
  witness : ∀ h < n, 0 < u h → Uniform a h ∧ Uniform b h

namespace Candidate

variable {a b} {F : Frame X J} (C : Candidate a b F)

/-- Prefix constancy follows from the kernel and positivity of the actual
retained column weights. -/
theorem flat (h : ℕ) (hn : h ≤ C.n) (j : J) (hj : j ∈ C.kept h)
    (x y : X) (e : node a h x = node a h y) : F.v x j = F.v y j := by
  apply F.flat_of_gram (C.kept h) x y _ _ j hj
  · rw [C.within h hn, C.within h hn,
      kernel_of_agree a a _ _ (show node a h x = node a h x from rfl),
      kernel_of_agree a a _ _ e]
  · rw [C.within h hn, C.within h hn,
      kernel_of_agree a a _ _ (show node a h y = node a h y from rfl),
      kernel_of_agree a a _ _ e.symm]

/-- The unsigned cross-arm contrast. -/
def delta (h : ℕ) := contrast q (1 - C.z) (fun i => C.u i - C.v i) h

theorem delta_succ (h : ℕ) :
    C.delta (h+1) = C.delta h + (C.u h - C.v h) * ((q : ℝ) - 1) :=
  contrast_succ _ _ _ _

theorem cross {h : ℕ} (hn : h < C.n) {x : X} {y : Y}
    (he : node a h x = node b h y) (hf : a x h ≠ b y h) :
    C.delta h = C.u h - C.v h := by
  have hx := C.across x y
  rw [kernel_of_separate _ _ _ _ hn he hf, sub_eq_zero] at hx
  exact hx

theorem terminal {x : X} {y : Y} (he : node a C.n x = node b C.n y) :
    C.delta C.n = 0 := by
  have hx := C.across x y
  rw [kernel_of_agree _ _ _ _ he] at hx
  exact hx

theorem row_succ {h : ℕ} (hn : h < C.n) (x : X) :
    (∑ y, F.K (C.kept (h+1)) x y) =
      (∑ y, F.K (C.kept h) x y) +
        (C.u h + (C.p - 1) * C.v h) *
        ((q : ℝ) * #(cell a (h+1) x) - #(cell a h x)) := by
  simp_rw [C.within (h+1) hn x, kernel_succ, ← C.within h hn.le x]
  rw [sum_add_distrib, ← mul_sum, shell_sum]

/-- The only information propagated. The second line encodes both a common
row sum and the identity in (propagate). -/
structure Good (h d : ℕ) : Prop where
  matching : Matched a b h d
  balance : ∀ x, (∑ y, F.K (C.kept h) x y) + (C.p - 1) * d * C.delta h = F.mass

theorem start [Nonempty Y] : C.Good 0 (Fintype.card X) := by
  refine ⟨matched_zero a b C.even, ?_⟩
  intro x
  simp_rw [C.within 0 (Nat.zero_le _) x]
  simp only [kernel, delta, contrast, range_zero, sum_empty, add_zero, sum_const,
    card_univ, nsmul_eq_mul, C.mass]
  ring

theorem step_fixed {h d : ℕ} (hn : h < C.n) (H : C.Good h d)
    (hd : 0 < C.delta h) (hu : C.u h = 0) :
    C.Good (h+1) d := by
  have hf : ∀ x y, node a h x = node b h y → a x h = b y h := by
    intro x y he
    by_contra hne
    have hcross := C.cross hn he hne
    linarith [C.v0 h hn]
  have hm := matched_fixed a b H.matching hf
  refine ⟨hm, ?_⟩
  intro x
  rw [C.row_succ hn, hm.size, H.matching.size, C.delta_succ, hu, ← H.balance x]
  ring

theorem step_split [Nonempty X] {h d : ℕ} (hn : h < C.n) (H : C.Good h d)
    (hu : 0 < C.u h) : ∃ d', C.Good (h+1) d' := by
  obtain ⟨ha, hb⟩ := C.witness h hn hu
  obtain ⟨x, y, he, hf⟩ := separation a b C.hq H.matching hb
  have hcross := C.cross hn he hf
  obtain ⟨d', hs, hm⟩ := matched_split a b C.odd H.matching ha hb
  refine ⟨d', hm, ?_⟩
  intro t
  rw [C.row_succ hn, hm.size, H.matching.size, C.delta_succ, ← H.balance t, hs,
    Nat.cast_mul, hcross]
  ring

variable [DecidableEq J] [Nonempty X] {k : Type} [Field k] [CharP k 2]

/-- The strict Gram bound is used at each occupied depth, before deciding
whether the next letter splits. -/
theorem delta_pos (R : F.AtTwo k) {h d : ℕ} (hn : h ≤ C.n) (H : C.Good h d) :
    0 < C.delta h := by
  have he : ∀ x, Even #(cell a h x) := fun x => (H.matching.size x).symm ▸ H.matching.even
  have hr : ∀ x, (∑ y, F.K (C.kept h) x y) =
      F.mass - (C.p - 1) * d * C.delta h :=
    fun x => eq_sub_iff_add_eq.mpr (H.balance x)
  have hlt := F.row_lt_of_even R (C.kept h) (node a h) he (C.flat h hn) hr
  have hpos : 0 < (C.p - 1) * (d : ℝ) * C.delta h := by linarith
  exact pos_of_mul_pos_right hpos
    (mul_nonneg (sub_nonneg.mpr C.hp.le) (Nat.cast_nonneg _))

theorem propagate [Nonempty Y] (R : F.AtTwo k) (h : ℕ) (hn : h ≤ C.n) :
    ∃ d, C.Good h d := by
  induction h with
  | zero => exact ⟨_, C.start⟩
  | succ h ih =>
    obtain ⟨d, H⟩ := ih (Nat.le_of_succ_le hn)
    rcases (C.u0 h hn).eq_or_lt with hu | hu
    · exact ⟨d, C.step_fixed hn H (C.delta_pos R (Nat.le_of_succ_le hn) H) hu.symm⟩
    · exact C.step_split hn H hu

/-- Exclusion of the positive-sign packet from the displayed hypotheses.
At full depth the matched arms agree through every q digit, forcing the
strictly positive contrast to vanish. -/
theorem impossible [Nonempty Y] (R : F.AtTwo k) (data : Candidate a b F) :
    False := by
  obtain ⟨d, H⟩ := data.propagate R data.n le_rfl
  obtain ⟨x⟩ := ‹Nonempty X›
  obtain ⟨y, hy⟩ := H.matching.mate x
  exact (data.delta_pos R le_rfl H).ne' (data.terminal hy)

end Candidate
end CF.Tree
