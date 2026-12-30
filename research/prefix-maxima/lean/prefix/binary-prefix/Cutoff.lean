/-
Research directed by Sepehr Karimi.
Mathematical argument and Lean implementation by OpenAI Codex (GPT-6.3 Astra).
29 December 2026 UTC.
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Function
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
open Set Filter
noncomputable section

namespace PrefixMaximum

/-! Ordered pairs of labels include the diagonal. Different labels may have equal positions. -/

def pairs (s : Set ℕ) (y : ℕ → ℝ) (x : ℝ) : Set (ℕ × ℕ) :=
  {p ∈ s ×ˢ s | y p.1 + y p.2 ≤ x}

def total (s : Set ℕ) (y : ℕ → ℝ) (x : ℝ) : ℝ :=
  (pairs s y x).ncard

def ordered (A : Set ℕ) (x : ℝ) : ℝ := total A (fun i ↦ (i : ℝ)) x

variable {s t : Set ℕ} {y : ℕ → ℝ} {x z : ℝ}

theorem pairs_finite (hs : s.Finite) (y : ℕ → ℝ) (x : ℝ) : (pairs s y x).Finite :=
  (hs.prod hs).subset (fun _ h ↦ h.1)

theorem pairs_mono (s : Set ℕ) (y : ℕ → ℝ) (hx : x ≤ z) :
    pairs s y x ⊆ pairs s y z :=
  fun _ h ↦ ⟨h.1, le_trans h.2 hx⟩

theorem embed_set (hs : s.Finite) (ht : t.Finite) (h : s.ncard ≤ t.ncard) :
    ∃ f : ℕ → ℕ, MapsTo f s t ∧ InjOn f s := by
  classical
  let _ := hs.fintype
  let _ := ht.fintype
  have hc : Fintype.card s ≤ Fintype.card t := by simpa using h
  let e := ((Fintype.equivFin s).toEmbedding.trans (Fin.castLEEmb hc)).trans
    (Fintype.equivFin t).symm.toEmbedding
  refine ⟨fun i ↦ if hi : i ∈ s then (e ⟨i, hi⟩).val else 0, ?_, ?_⟩
  · intro i hi
    simp only [dif_pos hi]
    exact (e ⟨i, hi⟩).property
  · intro i hi j hj he
    simp only [dif_pos hi, dif_pos hj] at he
    exact congrArg Subtype.val (e.injective (Subtype.ext he))

/-- All estimates are through the fixed multiple 4 of the desired cutoff. -/
def Fits (s : Set ℕ) (y : ℕ → ℝ) (c N E : ℝ) : Prop :=
  s.Finite ∧ (∀ i ∈ s, 0 ≤ y i) ∧ 0 ≤ E ∧
    (∀ t, 0 ≤ t → t ≤ 4 * N → |total s y t - c * t| ≤ E)

variable {c N E : ℝ} {m : ℕ}

theorem Fits.lower (h : Fits s y c N E) (hc : 0 < c) (hx : x ≤ 4 * N) :
    c * x - E ≤ total s y x := by
  rcases le_total 0 x with hp | hn
  · linarith [(abs_le.mp (h.2.2.2 x hp hx)).1]
  · have h0 : 0 ≤ total s y x := Nat.cast_nonneg _
    linarith [mul_nonpos_of_nonneg_of_nonpos hc.le hn, h.2.2.1]

/-- If positions in a cluster have diameter at most m, the square of its size is
bounded by the number of sums in a slightly larger interval of length 2m + 1. -/
theorem Fits.cluster (h : Fits s y c N E) (hc : 0 < c) (hm : 4*c+4 ≤ (m:ℝ))
    (hE : E ≤ m) (ht : t ⊆ s) (hd : ∀ i ∈ t, x ≤ y i ∧ y i ≤ x + m)
    (h0 : 0 ≤ x) (hx : x + m ≤ 4*N/2) : t.ncard ≤ m := by
  let L := 2*x - 1
  let U := 2*(x+m)
  have hl : L ≤ U := by unfold L U; linarith [(Nat.cast_nonneg m : (0:ℝ) ≤ m)]
  have hu : U ≤ 4*N := by unfold U; linarith
  have hp : 0 ≤ U := by unfold U; positivity
  have sub : t ×ˢ t ⊆ pairs s y U \ pairs s y L := by
    rintro ⟨i,j⟩ ⟨hi,hj⟩
    obtain ⟨hi₀,hi₁⟩ := hd i hi
    obtain ⟨hj₀,hj₁⟩ := hd j hj
    refine ⟨⟨⟨ht hi,ht hj⟩, ?_⟩, fun h' ↦ ?_⟩
    · change y i + y j ≤ 2*(x+m)
      linarith
    · have hsum : y i + y j ≤ 2*x - 1 := h'.2
      linarith
  have hf := pairs_finite h.1 y U
  have hs := pairs_mono s y hl
  have hn := ncard_le_ncard sub (hf.subset sdiff_subset)
  rw [ncard_prod, ncard_sdiff hs (hf.subset hs)] at hn
  have hsq : (t.ncard : ℝ) * t.ncard ≤ total s y U - total s y L := by
    have ha : ((t.ncard * t.ncard : ℕ) : ℝ) ≤
        ((pairs s y U).ncard - (pairs s y L).ncard : ℕ) := Nat.cast_le.mpr hn
    rwa [Nat.cast_mul, Nat.cast_sub (ncard_le_ncard hs hf)] at ha
  have hbound : (t.ncard : ℝ) ^ 2 ≤ c*(2*m+1) + 2*E := by
    have hlow := h.lower hc (le_trans hl hu)
    have hupp := (abs_le.mp (h.2.2.2 U hp hu)).2
    unfold L at hlow hsq
    unfold U at hupp hsq
    linarith
  have hm0 := (Nat.cast_nonneg m : (0:ℝ) ≤ m)
  by_contra! hh
  have hs' : (m:ℝ) < t.ncard := by exact_mod_cast hh
  nlinarith [mul_le_mul_of_nonneg_right hm hm0]

/-- Any points through 3N/2 can be placed injectively above M.
Different bins have disjoint target intervals. -/
theorem Fits.spread (h : Fits s y c N E) (hc : 0 < c) (hm : 4*c+4 ≤ (m:ℝ))
    (hE : E ≤ m) (hmN : (m:ℝ) ≤ N/2) (ht : t ⊆ s) (hlimit : ∀ i ∈ t, y i ≤ 3*N/2)
    (M : ℕ) :
    ∃ g : ℕ → ℕ, InjOn g t ∧ ∀ i ∈ t, M < g i ∧ |(g i : ℝ) - y i| ≤ M + (m:ℝ) := by
  have hp : 0 < (m:ℝ) := by linarith
  let b (i : ℕ) := ⌊y i / m⌋₊
  have hbin (i : ℕ) (hi : i ∈ t) :
      (b i:ℝ) * m ≤ y i ∧ y i ≤ (b i:ℝ) * m + m := by
    constructor
    · exact (le_div_iff₀ hp).mp (Nat.floor_le (div_nonneg (h.2.1 i (ht hi)) hp.le))
    · have hu : y i < ((b i:ℝ) + 1) * m := (div_lt_iff₀ hp).mp (Nat.lt_floor_add_one _)
      linarith
  let a (k : ℕ) := {i ∈ t | b i = k}
  have hf (k : ℕ) : (a k).Finite := h.1.subset (fun _ hi ↦ ht hi.1)
  have hsize (k : ℕ) : (a k).ncard ≤ m := by
    rcases (a k).eq_empty_or_nonempty with hk | ⟨i,hi,hk⟩
    · simp [hk]
    subst k
    refine h.cluster (x := (b i:ℝ)*m) hc hm hE (fun _ ha ↦ ht ha.1) ?_ (by positivity) ?_
    · rintro j ⟨hj,hj'⟩
      rw [← hj']
      exact hbin j hj
    · linarith [(hbin i hi).1, hlimit i hi]
  have htag (k : ℕ) : ∃ f : ℕ → ℕ, MapsTo f (a k) (Iio m) ∧ InjOn f (a k) := by
    apply embed_set (hf k) (finite_Iio _)
    rw [← Finset.coe_Iio, ncard_coe_finset, Nat.card_Iio]
    exact hsize k
  choose f hf₀ hf₁ using htag
  have hfi (i : ℕ) (hi : i ∈ t) : f (b i) i < m := hf₀ _ ⟨hi,rfl⟩
  refine ⟨fun i ↦ M + 1 + b i * m + f (b i) i, ?_, ?_⟩
  · intro i hi j hj he
    dsimp only at he
    have fi := hfi i hi
    have fj := hfi j hj
    have hbij : b i = b j := by
      rcases lt_trichotomy (b i) (b j) with hij | heq | hji
      · have hh := Nat.mul_le_mul_right m hij
        rw [Nat.succ_mul] at hh
        omega
      · exact heq
      · have hh := Nat.mul_le_mul_right m hji
        rw [Nat.succ_mul] at hh
        omega
    rw [hbij] at he
    exact hf₁ (b j) ⟨hi,hbij⟩ ⟨hj,rfl⟩ (by omega)
  · intro i hi
    refine ⟨by dsimp only; omega, ?_⟩
    have ht₁ : (f (b i) i:ℝ) + 1 ≤ m := by exact_mod_cast (hfi i hi)
    push_cast
    apply abs_le.mpr
    constructor <;> linarith [(hbin i hi).1, (hbin i hi).2,
      (Nat.cast_nonneg M : (0:ℝ) ≤ M), (Nat.cast_nonneg (f (b i) i) : (0:ℝ) ≤ _)]

/-- A lower bound at one small argument supplies the labels which will be
reassigned to a prescribed prefix, with at least one further label to spare. -/
theorem Fits.abundance (h : Fits s y c N E) (hc : 0 < c) {u : ℝ}
    (hu : u ≤ 4*N) {q : ℕ} (hq : (q:ℝ)^2 < c*u - E) :
    q < {i ∈ s | y i ≤ u}.ncard := by
  let p := {i ∈ s | y i ≤ u}
  have hf : p.Finite := h.1.subset fun _ hi ↦ hi.1
  have ha : pairs s y u ⊆ p ×ˢ p := by
    rintro ⟨i,j⟩ ⟨⟨hi,hj⟩,hs⟩
    change y i + y j ≤ u at hs
    exact ⟨⟨hi, by linarith [h.2.1 j hj]⟩,⟨hj, by linarith [h.2.1 i hi]⟩⟩
  have hb := ncard_le_ncard ha (hf.prod hf)
  rw [ncard_prod] at hb
  have hsq : total s y u ≤ (p.ncard : ℝ)^2 := by
    rw [total, pow_two]
    exact_mod_cast hb
  have hl := h.lower hc hu
  change q < p.ncard
  by_contra! h'
  have ht : (p.ncard:ℝ) ≤ q := Nat.cast_le.mpr h'
  nlinarith [(Nat.cast_nonneg p.ncard : (0:ℝ) ≤ p.ncard)]

/-- A prefix lists all selected positive integers through M. -/
def IsPrefix (A : Set ℕ) (M : ℕ) : Prop := ∀ i ∈ A, 0 < i ∧ i ≤ M

/-- Real labels that can affect the final pair counts after small moves. -/
def keep (s : Set ℕ) (y : ℕ → ℝ) (N : ℝ) : Set ℕ := {i ∈ s | y i ≤ 3*N/2}

variable {A : Set ℕ} {M : ℕ}

theorem IsPrefix.finite (hA : IsPrefix A M) : A.Finite :=
  (finite_Iic M).subset fun i hi ↦ (hA i hi).2

theorem Fits.assign (h : Fits s y c N E) (hc : 0 < c) (hm : 4*c+4 ≤ (m:ℝ))
    (hE : E ≤ m) (hM : M ≤ m) (hA : IsPrefix A M) {u : ℝ} (hu : 0 ≤ u)
    (hN : 4*(2*(m:ℝ)+u) ≤ N) (hq : (A.ncard:ℝ)^2 < c*u - E) :
    ∃ a : ℕ → ℕ, InjOn a (keep s y N) ∧
      (∀ i ∈ keep s y N, 0 < a i ∧ |(a i : ℝ) - y i| ≤ 2*m+u) ∧
      (∀ i ≤ M, i ∈ a '' keep s y N ↔ i ∈ A) ∧
      ∃ i ∈ a '' keep s y N, M < i ∧ (i:ℝ) ≤ N := by
  classical
  let t := keep s y N
  let p := {i ∈ s | y i ≤ u}
  have hm' : (M:ℝ) ≤ m := Nat.cast_le.mpr hM
  have hp : p ⊆ t := fun i hi ↦ ⟨hi.1, by linarith [hi.2]⟩
  have ht : t ⊆ s := fun _ hi ↦ hi.1
  have hf : p.Finite := h.1.subset (hp.trans ht)
  have hab : A.ncard < p.ncard := h.abundance hc (by linarith) hq
  obtain ⟨f,hf₀,hf₁⟩ := embed_set hA.finite hf hab.le
  let S := f '' A
  have hsp : S ⊆ p := image_subset_iff.mpr hf₀
  have hst := hsp.trans hp
  have hss : S ⊂ p := by
    refine ssubset_iff_subset_ne.mpr ⟨hsp, fun he ↦ ?_⟩
    have hs : S.ncard = A.ncard := hf₁.ncard_image
    rw [he] at hs
    exact hab.ne hs.symm
  obtain ⟨k,hk,hks⟩ := exists_of_ssubset hss
  let g := Function.invFunOn f A
  have hg : BijOn g S A := hf₁.bijOn_image.symm hf₁.bijOn_image.invOn_invFunOn.symm
  obtain ⟨b,hb,hb'⟩ := h.spread hc hm hE (by linarith) ht (fun _ hi ↦ hi.2) M
  let a := fun i ↦ if i ∈ S then g i else b i
  have ha (i : ℕ) (hi : i ∈ S) : a i ∈ A := by
    simp only [a, if_pos hi]
    exact hg.mapsTo hi
  have ha' (i : ℕ) (hi : i ∈ t) (hj : i ∉ S) : M < a i := by
    simp only [a, if_neg hj]
    exact (hb' i hi).1
  have hd (i : ℕ) (hi : i ∈ t) : 0 < a i ∧ |(a i : ℝ) - y i| ≤ 2*m+u := by
    by_cases hj : i ∈ S
    · have hi' := hA _ (ha i hj)
      have hu' := (hsp hj).2
      have hm'' : (a i:ℝ) ≤ M := Nat.cast_le.mpr hi'.2
      refine ⟨hi'.1, abs_le.mpr ⟨?_,?_⟩⟩ <;>
        linarith [h.2.1 i (ht hi), (Nat.cast_nonneg (a i) : (0:ℝ) ≤ _)]
    · refine ⟨lt_of_le_of_lt (Nat.zero_le _) (ha' i hi hj), ?_⟩
      simp only [a, if_neg hj]
      linarith [(hb' i hi).2]
  refine ⟨a, ?_, hd, ?_, ?_⟩

  · intro i hi j hj he
    by_cases hsi : i ∈ S
    · by_cases hsj : j ∈ S
      · exact hg.injOn hsi hsj (by simpa only [a, if_pos hsi, if_pos hsj] using he)
      · exact ((ha' _ hj hsj).not_ge (he ▸ (hA _ (ha _ hsi)).2)).elim
    · by_cases hsj : j ∈ S
      · exact ((ha' _ hi hsi).not_ge (he.symm ▸ (hA _ (ha _ hsj)).2)).elim
      · exact hb hi hj (by simpa only [a, if_neg hsi, if_neg hsj] using he)
  · intro j hj
    constructor
    · rintro ⟨i,hi,rfl⟩
      exact ha i (by by_contra he; exact (ha' _ hi he).not_ge hj)
    · intro hh
      obtain ⟨i,hi,he⟩ := hg.surjOn hh
      exact ⟨i,hst hi,by simpa only [a, if_pos hi] using he⟩
  · refine ⟨a k, ⟨k,hp hk,rfl⟩, ha' k (hp hk) hks, ?_⟩
    linarith [(abs_le.mp (hd _ (hp hk)).2).2, hk.2]

/-- Reindexing a finite labelled count by injective integer positions. -/
theorem reindex {a : ℕ → ℕ} (ha : InjOn a t) (x : ℝ) :
    ordered (a '' t) x = total t (fun i ↦ (a i:ℝ)) x := by
  let f (p : ℕ × ℕ) := (a p.1, a p.2)
  have he : pairs (a '' t) (fun i ↦ (i : ℝ)) x =
      f '' pairs t (fun i ↦ (a i:ℝ)) x := by
    ext ⟨i,j⟩
    constructor
    · rintro ⟨⟨⟨i',hi,rfl⟩,⟨j',hj,rfl⟩⟩,hs⟩
      exact ⟨(i',j'), ⟨⟨hi,hj⟩,hs⟩, rfl⟩
    · rintro ⟨⟨i',j'⟩,⟨⟨hi,hj⟩,hs⟩,he⟩
      simp only [f, Prod.mk.injEq] at he
      obtain ⟨rfl,rfl⟩ := he
      exact ⟨⟨⟨_,hi,rfl⟩, ⟨_,hj,rfl⟩⟩, hs⟩
  have hinj : InjOn f (pairs t (fun i ↦ (a i:ℝ)) x) :=
    (ha.prodMap ha).mono (fun _ h ↦ h.1)
  rw [ordered, total, he, hinj.ncard_image, total]

/-- Positive summands ensure that changing a prefix past N has no effect below N. -/
theorem ordered_agree {A B : Set ℕ} {N : ℕ} (hh : ∀ i ≤ N, i ∈ A ↔ i ∈ B)
    {x : ℝ} (hx : x ≤ N) : ordered A x = ordered B x := by
  have he : pairs A (fun i ↦ (i:ℝ)) x = pairs B (fun i ↦ (i:ℝ)) x := by
    ext ⟨i,j⟩
    change ((i ∈ A ∧ j ∈ A) ∧ (i:ℝ) + j ≤ x) ↔ ((i ∈ B ∧ j ∈ B) ∧ (i:ℝ) + j ≤ x)
    by_cases hs : (i:ℝ) + j ≤ x
    · have hi : i ≤ N := Nat.cast_le (α := ℝ) |>.mp (by linarith [(Nat.cast_nonneg j : (0:ℝ) ≤ j)])
      have hj : j ≤ N := Nat.cast_le (α := ℝ) |>.mp (by linarith [(Nat.cast_nonneg i : (0:ℝ) ≤ i)])
      rw [hh i hi, hh j hj]
    · simp [hs]
  rw [ordered, total, he]
  rfl

theorem Fits.sandwich (h : Fits s y c N E) (hc : 0 < c) {a : ℕ → ℕ}
    (ha : InjOn a (keep s y N)) {B : ℝ} (hb : 0 ≤ B) (hB : 4*B ≤ N)
    (hd : ∀ i ∈ keep s y N, |(a i:ℝ) - y i| ≤ B) (hx : 0 ≤ x) (hx' : x ≤ N) :
    |ordered (a '' keep s y N) x - c*x| ≤ E + 2*c*B := by
  rw [reindex ha]
  let z (i : ℕ) := (a i:ℝ)
  let t := keep s y N
  have ht : t.Finite := h.1.subset (fun _ hi ↦ hi.1)
  have h₁ : pairs s y (x - 2*B) ⊆ pairs t z x := by
    rintro ⟨i,j⟩ ⟨⟨hi,hj⟩,he⟩
    change y i + y j ≤ x - 2*B at he
    have hi' : i ∈ t := ⟨hi, by linarith [h.2.1 j hj]⟩
    have hj' : j ∈ t := ⟨hj, by linarith [h.2.1 i hi]⟩
    refine ⟨⟨hi',hj'⟩, ?_⟩
    change (a i:ℝ) + a j ≤ x
    linarith [(abs_le.mp (hd i hi')).2, (abs_le.mp (hd j hj')).2]
  have h₂ : pairs t z x ⊆ pairs s y (x + 2*B) := by
    rintro ⟨i,j⟩ ⟨⟨hi,hj⟩,he⟩
    change (a i:ℝ) + a j ≤ x at he
    refine ⟨⟨hi.1,hj.1⟩, ?_⟩
    change y i + y j ≤ x + 2*B
    linarith [(abs_le.mp (hd i hi)).1, (abs_le.mp (hd j hj)).1]
  have hlo : total s y (x - 2*B) ≤ total t z x :=
    Nat.cast_le.mpr (ncard_le_ncard h₁ (pairs_finite ht _ _))
  have hhi : total t z x ≤ total s y (x + 2*B) :=
    Nat.cast_le.mpr (ncard_le_ncard h₂ (pairs_finite h.1 _ _))
  change |total t z x - c*x| ≤ _
  apply abs_le.mpr
  constructor
  · linarith [h.lower (x := x - 2*B) hc (by linarith)]
  · linarith [(abs_le.mp (h.2.2.2 (x + 2*B) (by linarith) (by linarith))).2]

/-- A finite stage can extend a fixed prefix through N, and the extension
contains an additional element. -/
def Extends (A : Set ℕ) (M : ℕ) (C : Set ℕ) (N : ℕ) : Prop :=
  IsPrefix C N ∧ M < N ∧ (∀ i ≤ M, i ∈ C ↔ i ∈ A) ∧ ∃ i ∈ C, M < i

theorem Fits.stage {N : ℕ} (h : Fits s y c N E) (hc : 0 < c)
    (hm : 4*c+4 ≤ (m:ℝ)) (hE : E ≤ m) (hM : M ≤ m) (hA : IsPrefix A M)
    {u : ℝ} (hu : 0 ≤ u) (hN : 4*(2*(m:ℝ)+u) ≤ N)
    (hq : (A.ncard:ℝ)^2 < c*u - E) :
    ∃ C : Set ℕ, Extends A M C N ∧
      ∀ x : ℝ, 0 ≤ x → x ≤ N → |ordered C x - c*x| ≤ E + 2*c*(2*m+u) := by
  obtain ⟨a,ha,hd,hpre,k,hk,hk₁,hk₂⟩ := h.assign hc hm hE hM hA hu hN hq
  let B := a '' keep s y N
  let C := B ∩ Iic N
  have hk' : k ≤ N := Nat.cast_le.mp hk₂
  have hMN := lt_of_lt_of_le hk₁ hk'
  have he (i : ℕ) (hi : i ≤ N) : i ∈ C ↔ i ∈ B := and_iff_left hi
  refine ⟨C, ⟨?_, hMN, fun i hi ↦ (he i (le_trans hi hMN.le)).trans (hpre i hi),
    k, ⟨hk,hk'⟩, hk₁⟩, ?_⟩
  · rintro _ ⟨⟨i,hi,rfl⟩,hh⟩
    exact ⟨(hd i hi).1,hh⟩
  · intro x hx hx'
    rw [ordered_agree he hx']
    exact h.sandwich hc ha (by positivity) hN (fun _ hi ↦ (hd _ hi).2) hx hx'

/-- A convenient threshold scale. This is N to the one-fourth power. -/
def quarter (N : ℕ) : ℝ := √(√(N:ℝ))

theorem quarter_le {n : ℕ} (hn : 1 ≤ quarter n) : quarter n ≤ (n:ℝ) := by
  unfold quarter at *
  have hs := Real.sq_sqrt (Real.sqrt_nonneg (n:ℝ))
  have hu := Real.sq_sqrt (show (0:ℝ) ≤ n by positivity)
  have hp : √(√(n:ℝ)) ≤ √(n:ℝ) := by nlinarith
  nlinarith

/-- Small uniform errors for a sequence of finite real configurations.
The same constants need not work across different configurations. -/
def FiniteModels (c : ℝ) : Prop :=
  ∀ e : ℝ, 0 < e → ∀ H : ℝ, ∃ (N : ℕ) (s : Set ℕ) (y : ℕ → ℝ) (E : ℝ),
    H ≤ quarter N ∧ E ≤ e * quarter N ∧ Fits s y c N E

/-- A uniform error bound for a single integer prefix. -/
def Good (A : Set ℕ) (c e : ℝ) (N : ℕ) : Prop :=
  ∀ x : ℝ, 0 ≤ x → x ≤ N → |ordered A x - c*x| ≤ e * quarter N

theorem FiniteModels.extend (h : FiniteModels c) (hc : 0 < c) (hA : IsPrefix A M)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (N : ℕ) (C : Set ℕ), Extends A M C N ∧ Good C c ε N := by
  let K := 8 + 12/c
  let d := min (1/K) (ε / (7+4*c))
  have hK : 0 < K := by unfold K; positivity
  have hd : 0 < d := by unfold d; positivity
  have hdK : d*K ≤ 1 := (le_div_iff₀ hK).mp (min_le_left _ _)
  have hde : d*(7+4*c) ≤ ε := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  let X := 10 + 4*c + (M:ℝ) + (A.ncard:ℝ)^2
  obtain ⟨n,S,Y,E₀,hn,hE,hfit⟩ := h (d/2) (by positivity) (max 1 (2*X/d))
  have hn₁ : 1 ≤ quarter n := (le_max_left _ _).trans hn
  have hn₂ : 2*X ≤ quarter n * d := (div_le_iff₀ hd).mp ((le_max_right _ _).trans hn)
  let m := ⌊quarter n * d⌋₊
  have hm : (m:ℝ) ≤ quarter n * d := Nat.floor_le (mul_nonneg (by linarith) hd.le)
  have hm' : quarter n * d < (m:ℝ) + 1 := Nat.lt_floor_add_one _
  have hx₁ : (M:ℝ) ≤ m := by unfold X at hn₂; nlinarith
  have hx₂ : (A.ncard:ℝ)^2 < m := by unfold X at hn₂; linarith [(Nat.cast_nonneg M : (0:ℝ) ≤ M)]
  have hx₃ : 4*c+4 ≤ (m:ℝ) := by unfold X at hn₂; nlinarith
  have hx₄ : E₀ ≤ m := by unfold X at hn₂; nlinarith
  let u := 3*(m:ℝ)/c
  have hu : 0 ≤ u := by unfold u; positivity
  have hcum : c * u = 3 * m := by unfold u; field_simp
  have hn₃ : 4*(2*(m:ℝ)+u) ≤ n := by
    calc
      _ = m*K := by unfold K u; ring
      _ ≤ quarter n * d * K := mul_le_mul_of_nonneg_right hm hK.le
      _ ≤ quarter n := by rw [mul_assoc]; nlinarith
      _ ≤ n := quarter_le hn₁
  obtain ⟨C,hC,he⟩ := hfit.stage hc hx₃ hx₄ (Nat.cast_le.mp hx₁) hA hu hn₃ (by linarith)
  refine ⟨n,C,hC,fun x hx hx' ↦ le_trans (he x hx hx') ?_⟩
  calc
    E₀ + 2*c*(2*m+u) ≤ (m:ℝ) * (7+4*c) := by linarith
    _ ≤ quarter n*d*(7+4*c) := mul_le_mul_of_nonneg_right hm (by positivity)
    _ ≤ ε * quarter n := by rw [mul_assoc, mul_comm ε]; gcongr

/-- The discrete prefixes can be fixed compatibly at an unbounded sequence
of improving cutoffs. -/
theorem FiniteModels.stream (h : FiniteModels c) (hc : 0 < c) :
    ∃ (B : ℕ → Set ℕ) (M : ℕ → ℕ), (∀ j, IsPrefix (B j) (M j)) ∧
      ∀ j, Extends (B j) (M j) (B (j+1)) (M (j+1)) ∧
        Good (B (j+1)) c (1 / ((j:ℝ)+1)) (M (j+1)) := by
  let X := {p : Set ℕ × ℕ // IsPrefix p.1 p.2}
  have H (j : ℕ) (p : X) :
      ∃ q : X, Extends p.val.1 p.val.2 q.val.1 q.val.2 ∧
        Good q.val.1 c (1 / ((j:ℝ)+1)) q.val.2 := by
    obtain ⟨N,B,hB,hG⟩ := h.extend hc p.property (ε := 1 / ((j:ℝ)+1)) (by positivity)
    exact ⟨⟨(B,N),hB.1⟩,hB,hG⟩
  choose nextPair hnext using H
  let init : X := ⟨(∅,0),fun _ hi ↦ hi.elim⟩
  let b : ℕ → X := Nat.rec init nextPair
  exact ⟨fun j ↦ (b j).val.1, fun j ↦ (b j).val.2, fun j ↦ (b j).property,
    fun j ↦ hnext j (b j)⟩

variable {B : ℕ → Set ℕ} {L : ℕ → ℕ}

theorem prefix_union (hb : ∀ j, IsPrefix (B j) (L j))
    (he : ∀ j, Extends (B j) (L j) (B (j+1)) (L (j+1))) :
    (⋃ j, B j).Infinite ∧ (∀ i ∈ ⋃ j, B j, 0 < i) ∧
    (∀ j, j ≤ L j) ∧ (∀ j i, i ≤ L j → (i ∈ ⋃ k, B k ↔ i ∈ B j)) := by
  have hm : StrictMono L := strictMono_nat_of_lt_succ fun j ↦ (he j).2.1
  have hle : ∀ j, j ≤ L j := fun j ↦ hm.id_le j
  have hb' : Monotone B := by
    apply monotone_nat_of_le_succ
    intro j i hi
    exact ((he j).2.2.1 i (hb j i hi).2).mpr hi
  refine ⟨?_, ?_, hle, ?_⟩
  · intro hf
    obtain ⟨m,hm'⟩ := hf.bddAbove
    obtain ⟨i,hi,hi'⟩ := (he m).2.2.2
    exact (lt_of_le_of_lt (hle m) hi').not_ge (hm' (mem_iUnion.mpr ⟨m+1,hi⟩))
  · intro i hi
    obtain ⟨j,hj⟩ := mem_iUnion.mp hi
    exact (hb j i hj).1
  · intro j i hi
    refine ⟨fun h ↦ ?_,fun hj ↦ mem_iUnion.mpr ⟨j,hj⟩⟩
    obtain ⟨k,hk⟩ := mem_iUnion.mp h
    rcases le_total k j with hkj | hjk
    · exact hb' hkj hk
    · induction k, hjk using Nat.le_induction with
      | base => exact hk
      | succ k hjk ih =>
        exact ih (((he k).2.2.1 i (hi.trans (hm.monotone hjk))).mp hk)

/-- A single infinite set with arbitrarily small normalized prefix errors. -/
def SmallPrefixes (c : ℝ) : Prop :=
  ∃ A : Set ℕ, A.Infinite ∧ (∀ i ∈ A, 0 < i) ∧
    ∀ ε : ℝ, 0 < ε → ∃ᶠ N : ℕ in atTop, Good A c ε N

theorem FiniteModels.to_infinite (h : FiniteModels c) (hc : 0 < c) :
    SmallPrefixes c := by
  obtain ⟨b,l,hb,he⟩ := h.stream hc
  obtain ⟨hi,hp,hle,ha⟩ := prefix_union hb fun j ↦ (he j).1
  refine ⟨⋃ j, b j,hi,hp,fun ε hε ↦ frequently_atTop.mpr ?_⟩
  intro n
  obtain ⟨m,hm⟩ := exists_nat_ge (1 / ε)
  let j := max n m
  have hj : n ≤ j+1 := le_trans (le_max_left _ _) (Nat.le_succ _)
  have hj' : (m:ℝ) ≤ j := Nat.cast_le.mpr (le_max_right _ _)
  have heps : 1 / ((j:ℝ)+1) ≤ ε := by
    rw [div_le_iff₀ (by positivity)]
    linarith [(div_le_iff₀ hε).mp hm, mul_le_mul_of_nonneg_right hj' hε.le]
  refine ⟨l (j+1), hj.trans (hle _), fun x hx hx' ↦ ?_⟩
  rw [ordered_agree (ha (j+1)) hx']
  exact ((he j).2 x hx hx').trans
    (mul_le_mul_of_nonneg_right heps (Real.sqrt_nonneg _))

/-- This is the finite analytic hypothesis before any discretization or
rescaling. Only ordered sums are controlled. The individual count is free. -/
def RealConfigurations : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ Z : ℝ, ∃ (T : ℝ) (s : Set ℕ) (y : ℕ → ℝ),
    Z ≤ T ∧ s.Finite ∧ (∀ i ∈ s, 0 ≤ y i) ∧
    ∀ t : ℝ, 0 ≤ t → t ≤ T/5 → |total s y t - T*t| ≤ δ * √T

theorem scale_total (s : Set ℕ) (y : ℕ → ℝ) {T c : ℝ} (hT : 0 < T) (hc : 0 < c)
    (x : ℝ) :
    total s (fun i ↦ T*y i/c) x = total s y (c*x/T) := by
  have he : pairs s (fun i ↦ T*y i/c) x = pairs s y (c*x/T) := by
    ext ⟨i,j⟩
    change ((i,j) ∈ s ×ˢ s ∧ T*y i/c + T*y j/c ≤ x) ↔
      ((i,j) ∈ s ×ˢ s ∧ y i + y j ≤ c*x/T)
    rw [← add_div, ← mul_add, div_le_iff₀ hc, le_div_iff₀ hT, mul_comm x, mul_comm T]
  rw [total, he, total]

theorem RealConfigurations.dilate (h : RealConfigurations) (hc : 0 < c) : FiniteModels c := by
  intro ε hε H
  let D := √(√(40*c))
  have hd : 0 < D := by unfold D; positivity
  obtain ⟨T,S,Y,hT,hfin,hp,hfit⟩ := h (ε / D) (by positivity)
    (max ((D*H)^2) (40*c+1))
  have ht₀ : 40*c+1 ≤ T := le_trans (le_max_right _ _) hT
  have ht₁ : 0 < T := by linarith
  have ht₂ : (D*H)^2 ≤ T := le_trans (le_max_left _ _) hT
  let n := ⌊T^2 / (20*c)⌋₊
  have hn : (n:ℝ)*(20*c) ≤ T^2 :=
    (le_div_iff₀ (by positivity)).mp (Nat.floor_le (by positivity))
  have hn' : T^2 < ((n:ℝ)+1)*(20*c) :=
    (div_lt_iff₀ (by positivity)).mp (Nat.lt_floor_add_one _)
  have hsize : T^2 ≤ 40*c*n := by nlinarith
  have hq : √T ≤ D * quarter n := by
    unfold D quarter
    rw [Real.sqrt_le_iff, mul_pow, Real.sq_sqrt (Real.sqrt_nonneg _),
      Real.sq_sqrt (Real.sqrt_nonneg _)]
    refine ⟨by positivity, ?_⟩
    rw [← Real.sqrt_mul (by positivity)]
    exact (Real.le_sqrt (by positivity) (by positivity)).mpr hsize
  refine ⟨n,S,fun i ↦ T*Y i/c, ε/D*√T, ?_, ?_, hfin, ?_, by positivity, ?_⟩
  · have hlo : D*H ≤ √T := le_trans (le_abs_self _) (by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt ht₂)
    exact le_of_mul_le_mul_left (hlo.trans hq) hd
  · calc
      _ ≤ ε/D*(D * quarter n) := mul_le_mul_of_nonneg_left hq (by positivity)
      _ = _ := by field_simp
  · exact fun _ hi ↦ div_nonneg (mul_nonneg ht₁.le (hp _ hi)) hc.le
  · intro x hx hx'
    have hlim : c*x/T ≤ T/5 := by
      rw [div_le_iff₀ ht₁]
      linarith [mul_le_mul_of_nonneg_left hx' hc.le]
    have hnew := hfit _ (show 0 ≤ c*x/T by positivity) hlim
    rw [show T*(c*x/T) = c*x by field_simp] at hnew
    rw [scale_total S Y ht₁ hc]
    exact hnew

theorem quarter_rpow (N : ℕ) : quarter N = (N:ℝ) ^ (1/4 : ℝ) := by
  rw [quarter, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul (Nat.cast_nonneg N)]
  norm_num

/-- The conditional conclusion. The displayed hypothesis is the one remaining
finite, real-variable problem. This file does not establish that hypothesis. -/
theorem prefix_transfer
    (h : ∀ δ : ℝ, 0 < δ → ∀ Z : ℝ, ∃ (T : ℝ) (s : Set ℕ) (y : ℕ → ℝ),
      Z ≤ T ∧ s.Finite ∧ (∀ i ∈ s, 0 ≤ y i) ∧ ∀ t : ℝ, 0 ≤ t → t ≤ T/5 →
      |({p ∈ s ×ˢ s | y p.1 + y p.2 ≤ t}.ncard : ℝ) - T*t| ≤ δ * √T)
    (c : ℝ) (hc : 0 < c) :
    ∃ A : Set ℕ, A.Infinite ∧ (∀ i ∈ A, 0 < i) ∧
      ∀ ε : ℝ, 0 < ε → ∀ K : ℕ, ∃ N : ℕ, K ≤ N ∧
        ∀ x : ℝ, 0 ≤ x → x ≤ N →
          |({p ∈ A ×ˢ A | (p.1:ℝ) + p.2 ≤ x}.ncard : ℝ) - c*x| ≤
            ε * (N:ℝ)^(1/4:ℝ) := by
  obtain ⟨A,hi,hp,he⟩ := (RealConfigurations.dilate h hc).to_infinite hc
  refine ⟨A,hi,hp,fun ε hε K ↦ ?_⟩
  obtain ⟨n,hn,hgood⟩ := frequently_atTop.mp (he ε hε) K
  refine ⟨n,hn,fun x hx hx' ↦ ?_⟩
  rw [← quarter_rpow]
  exact hgood x hx hx'

/-- The reverse implication requires only truncation and rescaling. -/
theorem SmallPrefixes.real_configurations (h : SmallPrefixes c) (hc : 0 < c) :
    RealConfigurations := by
  obtain ⟨A,_,_,he⟩ := h
  intro δ hδ Z
  let D := √(√(5*c))
  have hd : 0 < D := by unfold D; positivity
  obtain ⟨K,hK⟩ := exists_nat_ge (Z^2/(5*c) + 1)
  obtain ⟨n,hn,hg⟩ := frequently_atTop.mp (he (δ*D) (by positivity)) K
  have hn' : (K:ℝ) ≤ n := Nat.cast_le.mpr hn
  let T := √(5*c*n)
  have ht : Z^2 < 5*c*n := by
    have hu : Z^2/(5*c) < n := by linarith
    rw [mul_comm (5*c)]
    exact (div_lt_iff₀ (by positivity)).mp hu
  have ht' : 0 < T := Real.sqrt_pos.mpr (by nlinarith)
  have ht₂ : T^2 = 5*c*n := Real.sq_sqrt (by positivity)
  have hl : Z ≤ T := le_trans (le_abs_self _) (by
    unfold T
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt ht.le)
  have hscale : √T = D * quarter n := by
    unfold T D quarter
    rw [Real.sqrt_mul (show 0 ≤ 5*c by positivity),
      Real.sqrt_mul (Real.sqrt_nonneg _)]
  let s := A ∩ Iic n
  have hag (i : ℕ) (hi : i ≤ n) : i ∈ s ↔ i ∈ A := and_iff_left hi
  refine ⟨T,s,fun i ↦ c*(i:ℝ)/T,hl,(finite_Iic n).subset inter_subset_right,
    fun i _ ↦ by positivity, ?_⟩
  intro t h₀ h₁
  have hx : T*t/c ≤ n := by
    rw [div_le_iff₀ hc]
    nlinarith [mul_le_mul_of_nonneg_left h₁ ht'.le]
  have hb := hg (T*t/c) (by positivity) hx
  rw [← ordered_agree hag hx, show c*(T*t/c) = T*t by field_simp] at hb
  rw [scale_total s (fun i ↦ (i:ℝ)) hc ht', hscale, ← mul_assoc]
  exact hb

/-- Consequently even the slope is immaterial to this existence question. -/
theorem equivalence (hc : 0 < c) : RealConfigurations ↔ SmallPrefixes c :=
  ⟨fun h ↦ (h.dilate hc).to_infinite hc, fun h ↦ h.real_configurations hc⟩

theorem every_slope (h : ∃ c : ℝ, 0 < c ∧ SmallPrefixes c) :
    ∀ d : ℝ, 0 < d → SmallPrefixes d := by
  obtain ⟨c,hc,h'⟩ := h
  exact fun _ hd ↦ (equivalence hd).mp ((equivalence hc).mpr h')

/-- The log-free version of (5) for sets of positive integers at one slope.
The lower constant and the initial cutoff can both depend on A and c. -/
def PrefixLowerBound (c : ℝ) : Prop :=
  ∀ A : Set ℕ, A.Infinite → (∀ i ∈ A, 0 < i) →
    ∃ (δ : ℝ) (K : ℕ), 0 < δ ∧ ∀ N : ℕ, K ≤ N →
      ∃ n : ℕ, n ≤ N ∧ δ * (N:ℝ)^(1/4:ℝ) ≤ |ordered A n - c*n|

theorem SmallPrefixes.negates (h : SmallPrefixes c) : ¬ PrefixLowerBound c := by
  obtain ⟨A,hi,hp,he⟩ := h
  intro hl
  obtain ⟨δ,K,hd,hk⟩ := hl A hi hp
  obtain ⟨N,hN,hg⟩ := frequently_atTop.mp (he (δ/2) (by positivity)) (K+1)
  obtain ⟨n,hn,hb⟩ := hk N (by omega)
  have hv := hg n (by positivity) (by exact_mod_cast hn)
  rw [quarter_rpow] at hv
  have hn₀ : 0 < N := by omega
  have hx : 0 < (N:ℝ)^(1/4:ℝ) := by positivity
  nlinarith

theorem ordered_floor (A : Set ℕ) (x : ℝ) (hx : 0 ≤ x) :
    ordered A x = ordered A ⌊x⌋₊ := by
  have he : pairs A (fun i ↦ (i:ℝ)) x = pairs A (fun i ↦ (i:ℝ)) ⌊x⌋₊ := by
    ext ⟨i,j⟩
    change ((_ ∧ _) ∧ (i:ℝ) + j ≤ x) ↔ ((_ ∧ _) ∧ (i:ℝ) + j ≤ (⌊x⌋₊:ℝ))
    rw [← Nat.cast_add, ← Nat.le_floor_iff hx, Nat.cast_le]
  rw [ordered, total, he]
  rfl

theorem ge_quarter (z : ℝ) : ∃ k : ℕ, ∀ n : ℕ, k ≤ n → z ≤ quarter n := by
  obtain ⟨k,hk⟩ := exists_nat_ge ((z^2)^2)
  refine ⟨k,fun n hn ↦ ?_⟩
  unfold quarter
  have hsq : z^2 ≤ √(n:ℝ) :=
    (Real.le_sqrt (by positivity) (by positivity)).mpr (hk.trans (Nat.cast_le.mpr hn))
  exact le_trans (le_abs_self _) (by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hsq)

theorem no_lower_iff (hc : 0 < c) : ¬ PrefixLowerBound c ↔ SmallPrefixes c := by
  refine ⟨?_, SmallPrefixes.negates⟩
  intro hl
  unfold PrefixLowerBound at hl
  push Not at hl
  obtain ⟨A,hi,hp,he⟩ := hl
  refine ⟨A,hi,hp,fun ε hε ↦ frequently_atTop.mpr ?_⟩
  intro K
  obtain ⟨k,hk⟩ := ge_quarter (2*c/ε)
  obtain ⟨N,hN,hg⟩ := he (ε/2) (max K k) (by positivity)
  have hc' := (div_le_iff₀ hε).mp (hk N ((le_max_right _ _).trans hN))
  refine ⟨N,(le_max_left _ _).trans hN,fun x hx hx' ↦ ?_⟩
  have hn : ⌊x⌋₊ ≤ N := Nat.cast_le (α := ℝ) |>.mp ((Nat.floor_le hx).trans hx')
  have he' := hg ⌊x⌋₊ hn
  rw [← quarter_rpow] at he'
  rw [ordered_floor A x hx]
  apply abs_le.mpr
  constructor <;> linarith [(abs_lt.mp he').1,(abs_lt.mp he').2,
    mul_le_mul_of_nonneg_left (Nat.floor_le hx) hc.le,
    mul_lt_mul_of_pos_left (Nat.lt_floor_add_one x) hc]

/-- An exact finite characterization of failure of the discrete prefix bound. -/
theorem finite_characterization (hc : 0 < c) :
    ¬ PrefixLowerBound c ↔ RealConfigurations :=
  (no_lower_iff hc).trans (equivalence hc).symm

/-- Error extended by zero at negative arguments as in the difference test. -/
def err (A : Set ℕ) (c x : ℝ) : ℝ := if x < 0 then 0 else ordered A x - c*x

/-- The undamped sum on the left of (6). -/
def differenceEnergy (A : Set ℕ) (c : ℝ) (N H : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (N+1), (err A c i - err A c ((i:ℝ)-H))^2

theorem Good.error {ε : ℝ} {n : ℕ} (h : Good A c ε n) (he : 0 ≤ ε)
    (hx : x ≤ n) : |err A c x| ≤ ε * quarter n := by
  have hn : 0 ≤ quarter n := Real.sqrt_nonneg _
  unfold err
  split_ifs with hz
  · rw [abs_zero]
    exact mul_nonneg he hn
  · exact h x (not_lt.mp hz) hx

theorem Good.variation {ε : ℝ} {n : ℕ} (h : Good A c ε n) (he : 0 ≤ ε) (H : ℕ) :
    differenceEnergy A c n H ≤ 4 * ε^2 * ((n:ℝ)+1) * √(n:ℝ) := by
  unfold differenceEnergy
  calc
    _ ≤ ∑ _i ∈ Finset.range (n+1), (2*ε*quarter n)^2 := by
      apply Finset.sum_le_sum
      intro i hi
      have hn : (i:ℝ) ≤ n := Nat.cast_le.mpr (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
      have hb : (i:ℝ) - H ≤ n := by linarith [(Nat.cast_nonneg H : (0:ℝ) ≤ H)]
      have hh : |err A c i - err A c ((i:ℝ)-H)| ≤ 2*ε*quarter n :=
        le_trans (abs_sub _ _) (by linarith [h.error he hn, h.error he hb])
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hh 2
    _ = _ := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one,
        mul_pow, quarter, Real.sq_sqrt (Real.sqrt_nonneg _)]
      ring

/-- The same set violates the lower bound on the unweighted sum of
squared increments, even for each fixed scale H = floor(θ sqrt N). -/
theorem SmallPrefixes.differences (h : SmallPrefixes c) :
    ∃ A : Set ℕ, A.Infinite ∧ (∀ i ∈ A, 0 < i) ∧
      ∀ θ : ℝ, 0 < θ → ∀ δ : ℝ, 0 < δ → ∀ K : ℕ, ∃ N H : ℕ,
        K ≤ N ∧ H = ⌊θ * √(N:ℝ)⌋₊ ∧ 1 ≤ H ∧ (H:ℝ) ≤ θ * √(N:ℝ) ∧
          differenceEnergy A c N H < δ * H * N := by
  obtain ⟨A,hi,hp,he⟩ := h
  refine ⟨A,hi,hp,fun θ hθ δ hδ K ↦ ?_⟩
  let ε := √(δ * θ / 32)
  have hpε : 0 < ε := by unfold ε; positivity
  obtain ⟨k,hk⟩ := exists_nat_ge ((2 / θ) ^ 2)
  obtain ⟨n,hn,hg⟩ := frequently_atTop.mp (he ε hpε) (max K k + 1)
  have hn₀ : 1 ≤ n := by omega
  have hn₁ : (1:ℝ) ≤ n := by exact_mod_cast hn₀
  have hn₂ : (k:ℝ) ≤ n := Nat.cast_le.mpr (by omega)
  have ht : 2 ≤ θ * √(n:ℝ) := by
    rw [mul_comm, ← div_le_iff₀ hθ]
    exact (Real.le_sqrt (by positivity) (by positivity)).mpr (hk.trans hn₂)
  let H := ⌊θ * √(n:ℝ)⌋₊
  have hb : θ * √(n:ℝ) < (H:ℝ) + 1 := Nat.lt_floor_add_one _
  have hh : 1 ≤ H := Nat.floor_pos.mpr (by linarith)
  have hm : θ * √(n:ℝ) < 2 * H := by linarith
  refine ⟨n,H,by omega,rfl,hh,Nat.floor_le (by positivity),?_⟩
  have hs : ε^2 = δ * θ / 32 := Real.sq_sqrt (by positivity)
  calc
    _ ≤ 4 * ε^2 * ((n:ℝ)+1) * √(n:ℝ) := hg.variation hpε.le H
    _ ≤ 4 * ε^2 * (2*n) * √(n:ℝ) := by gcongr; linarith
    _ = δ * (θ * √(n:ℝ)) * n / 4 := by rw [hs]; ring
    _ < δ * (2*H) * n / 4 := by gcongr
    _ ≤ δ * H * n := by linarith [show 0 ≤ δ * H * n by positivity]

end PrefixMaximum
