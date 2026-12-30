import Filtered
import Collision

/-!
# Variance calculation for the finite rows in Section 5

Finite estimates on the unit circle, with explicit parameters. Two
geometric lists form one signed part of a centered row square. The numbers
of rows, parts and allowable exponents are arbitrary. No independence
between the rows is assumed.

Research directed by Sepehr Karimi. Mathematics, Lean and drafting by
OpenAI Codex (GPT-6.3 Astra).
-/

namespace PositiveForms.Frequency
open AddCircle MeasureTheory
open scoped InnerProductSpace

noncomputable section

abbrev Index := ℕ × ℕ

theorem energy_le_collisions (S : Finset Index) (w : Index → ℤ) (c : Index → ℂ)
    {A : ℝ} (hc : ∀ u ∈ S, ‖c u‖ ≤ A) :
    ‖∑ u ∈ S, c u • (fourierLp 2 (w u) : H)‖^2 ≤
      ((equalPairs S w).card:ℝ) * A^2 := by
  let X := fun u => c u • (fourierLp 2 (w u) : H)
  have ho : Orthonormal ℂ (fourierLp (T := 1) 2) := orthonormal_fourier
  change ‖∑ u ∈ S, X u‖^2 ≤ _
  have hsum : ⟪∑ u ∈ S, X u, ∑ u ∈ S, X u⟫_ℂ =
      ∑ t ∈ equalPairs S w, ⟪X t.1, X t.2⟫_ℂ := by
    unfold equalPairs
    rw [sum_inner, Finset.sum_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [inner_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    by_cases h : w u = w v
    · exact (if_pos h).symm
    · rw [if_neg h]
      simp only [X, inner_smul_left, inner_smul_right, ho.inner_eq_zero h, mul_zero]
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ), hsum, map_sum]
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_le_sum fun t ht => ?_
  have h := Finset.mem_product.mp (Finset.mem_filter.mp ht).1
  refine (RCLike.re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
  simp only [X, norm_smul, ho.norm_eq_one, mul_one, sq]
  exact mul_le_mul (hc _ h.1) (hc _ h.2) (norm_nonneg _) ((norm_nonneg _).trans (hc _ h.1))

variable {p x y L B : ℕ} {A : ℝ}

/-- One signed list product. Only the two values ±1 of e are needed. -/
structure Part (p x y L : ℕ) (A : ℝ) where
  I : Finset ℕ
  J : Finset ℕ
  f : ℕ → ℕ
  g : ℕ → ℕ
  δ : ℤ
  unit : δ * δ = 1
  e : ℤ
  c : Index → ℂ
  ne : e ≠ 0
  hf : Geometric p x y L I f
  hg : Geometric p x y L J g
  hc : ∀ u ∈ I ×ˢ J, ‖c u‖ ≤ A

def Part.support (P : Part p x y L A) (b : ℕ) :=
  survives p b P.I P.J P.f P.g P.e

theorem Part.delta_ne (P : Part p x y L A) : P.δ ≠ 0 := by
  intro h
  have ht := P.unit
  simp [h] at ht

def Part.signedMode (P : Part p x y L A) (k : ℕ) (u : Index) : ℤ :=
  P.δ * mode p k P.f P.g P.e u

def Part.sum (P : Part p x y L A) (k b : ℕ) : H :=
  ∑ u ∈ P.support b, P.c u • fourierLp 2 (P.signedMode k u)

/-- Energy of a centered product before applying the deeper filter. -/
theorem Part.before (P : Part p x y L A) (hp : p.Prime) (hxy : 2*y < x) (hy0 : 0 < y)
    (k : ℕ) : ‖P.sum k 0‖^2 ≤ (2*((L:ℝ)+1)^2)*A^2 := by
  have hp' : (p:ℤ)^k ≠ 0 := pow_ne_zero _ (by exact_mod_cast hp.ne_zero)
  have hs : P.support 0 ⊆ P.I ×ˢ P.J := Finset.filter_subset _ _
  have heq : equalPairs (P.support 0) (P.signedMode k) =
      equalPairs (P.support 0) (frequency P.f P.g P.e) := by
    simp only [equalPairs, Part.signedMode, mode, mul_right_inj' P.delta_ne, mul_right_inj' hp']
  have hi : P.I.card ≤ L+1 := by
    rw [← Finset.card_range (L+1)]
    exact Finset.card_le_card fun i hi => Finset.mem_range.mpr (Nat.lt_succ_of_le (P.hf.bound i hi))
  have hj : P.J.card ≤ L+1 := by
    rw [← Finset.card_range (L+1)]
    exact Finset.card_le_card fun j hj => Finset.mem_range.mpr (Nat.lt_succ_of_le (P.hg.bound j hj))
  have hc := collision_bound (P.hf.spaced hp hxy hy0) (P.hg.spaced hp hxy hy0) P.ne hs
  have hc' : (equalPairs (P.support 0) (frequency P.f P.g P.e)).card ≤ 2 * (L+1)^2 := by
    rw [two_mul, sq]
    exact hc.trans (Nat.add_le_add (Nat.mul_le_mul hi hj) (Nat.mul_le_mul hj hj))
  unfold Part.sum
  refine (energy_le_collisions _ _ _ fun u hu => P.hc u (hs hu)).trans ?_
  rw [heq]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc') (sq_nonneg A)

/-- Energy after applying the deeper filter. -/
theorem Part.after (P : Part p x y L A) (hp : p.Prime)
    (hxy : 2*y < x) (hy0 : 0 < y) (hx : p.Coprime x) (hy : p.Coprime y)
    (hB : liftCost p x y + Nat.log p (2*(2*L)) < B) (k : ℕ) :
    ‖P.sum k B‖^2 ≤ ((L:ℝ)+1)*A^2 := by
  obtain ⟨hcard,hinj⟩ := survivor_properties hp (by omega) hy0 hx hy hB P.hf P.hg P.e
  have hidx : Set.InjOn (P.signedMode k) ↑(P.support B) := by
    intro u hu v hv he
    have hp' : (p:ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
    exact hinj hu hv (mul_left_cancel₀ (pow_ne_zero k hp') (mul_left_cancel₀ P.delta_ne he))
  unfold Part.sum
  rw [parseval _ _ _ hidx]
  calc
    _ ≤ ∑ _u ∈ P.support B, A^2 := Finset.sum_le_sum fun u hu =>
      pow_le_pow_left₀ (norm_nonneg _) (P.hc u (Finset.mem_filter.mp hu).1) 2
    _ ≤ _ := by
      rw [Finset.sum_const, nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      exact_mod_cast hcard

theorem Part.mem_all (P : Part p x y L A) (u : Index) :
    u ∈ P.support 0 ↔ u ∈ P.I ×ˢ P.J ∧ frequency P.f P.g P.e u ≠ 0 := by
  simp [Part.support, survives, Int.modEq_iff_dvd]

/-- The projection leaves the cross term with a later row unchanged. -/
theorem Part.far (P Q : Part p x y L A) (hp : p.Prime)
    {k l : ℕ} (hkl : k+B ≤ l) :
    ⟪P.sum k 0, Q.sum l 0⟫_ℂ = ⟪P.sum k B, Q.sum l 0⟫_ℂ := by
  have ho : Orthonormal ℂ (fourierLp (T := 1) 2) := orthonormal_fourier
  unfold Part.sum
  rw [sum_inner, sum_inner]
  symm
  apply Finset.sum_subset
  · intro u hu
    obtain ⟨hu',_,hne⟩ := Finset.mem_filter.mp hu
    exact (P.mem_all u).mpr ⟨hu',hne⟩
  intro u hu hnot
  rw [inner_sum]
  refine Finset.sum_eq_zero fun v _ => ?_
  have hneq : P.signedMode k u ≠ Q.signedMode l v := by
    intro heq
    apply hnot
    obtain ⟨hu',hne⟩ := (P.mem_all u).mp hu
    refine Finset.mem_filter.mpr ⟨hu', (mode_dvd hp k P.e u).mp ?_, hne⟩
    have hd : (↑(p^(k+B) : ℕ) : ℤ) ∣ P.signedMode k u := by
      rw [heq, Part.signedMode, mode, Nat.cast_pow]
      exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (pow_dvd_pow _ hkl) _) _
    have hd' := dvd_mul_of_dvd_right hd P.δ
    simpa only [Part.signedMode, ← mul_assoc, P.unit, one_mul] using hd'
  simp only [inner_smul_left, inner_smul_right, ho.inner_eq_zero hneq, mul_zero]

variable {ι : Type} [Fintype ι]

def row (R : ℕ → ι → Part p x y L A) (k b : ℕ) : H :=
  ∑ i, (R k i).sum k b

theorem row_bound (R : ℕ → ι → Part p x y L A) (k b : ℕ)
    {C : ℝ} (h : ∀ P : Part p x y L A, ‖P.sum k b‖^2 ≤ C) :
    ‖row R k b‖ ≤ Fintype.card ι * Real.sqrt C := by
  unfold row
  refine (norm_sum_le _ _).trans ?_
  have hu : ∀ i ∈ Finset.univ, ‖(R k i).sum k b‖ ≤ Real.sqrt C :=
    fun i _ => (Real.le_sqrt_of_sq_le (h (R k i)))
  simpa only [Finset.card_univ, nsmul_eq_mul] using
    (Finset.sum_le_card_nsmul _ _ _ hu)

theorem row_far (R : ℕ → ι → Part p x y L A) (hp : p.Prime)
    {k l : ℕ} (hkl : k+B ≤ l) :
    ⟪row R k 0, row R l 0⟫_ℂ = ⟪row R k B, row R l 0⟫_ℂ := by
  unfold row
  rw [sum_inner, sum_inner]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inner_sum, inner_sum]
  exact Finset.sum_congr rfl fun j _ => Part.far _ _ hp hkl

/-- Finite covariance summation. The first bound handles all pairs.
At distance at least B the second bound applies. -/
theorem sum_variance (F : ℕ → H) (s B : ℕ) {V W : ℝ}
    (hv : 0 ≤ V) (hw : 0 ≤ W)
    (h : ∀ i, ‖F i‖ ≤ V)
    (hfar : ∀ i j, i+B ≤ j → ‖⟪F i, F j⟫_ℂ‖ ≤ W) :
    ‖∑ i ∈ Finset.range s, F i‖^2 ≤
      (s:ℝ) * ((2*B)*V^2 + s*W) := by
  have hrow (i : ℕ) : ∑ j ∈ Finset.range s, RCLike.re ⟪F i, F j⟫_ℂ ≤
      (2*B:ℝ)*V^2 + s*W := by
    let S := Finset.range s
    let T := S.filter fun j => j < i+B ∧ i < j+B
    have ht : T.card ≤ 2*B := by
      have hsub : T ⊆ Finset.Ico (i+1-B) (i+B) := by
        intro j hj
        obtain ⟨_,hj₁,hj₂⟩ := Finset.mem_filter.mp hj
        exact Finset.mem_Ico.mpr ⟨by omega,hj₁⟩
      have hcard := Finset.card_le_card hsub
      rw [Nat.card_Ico] at hcard
      omega
    have hsum : ∑ j ∈ S, RCLike.re ⟪F i, F j⟫_ℂ ≤
        ∑ j ∈ S, ((if j < i+B ∧ i < j+B then V^2 else 0) + W) := by
      apply Finset.sum_le_sum
      intro j _
      refine (RCLike.re_le_norm _).trans ?_
      split_ifs with hc
      · apply le_add_of_le_of_nonneg _ hw
        rw [sq]
        exact (norm_inner_le_norm _ _).trans (mul_le_mul (h i) (h j) (norm_nonneg _) hv)
      · rw [zero_add]
        rcases le_or_gt (i+B) j with ht'|ht'
        · exact hfar i j ht'
        · rw [← norm_inner_symm]
          exact hfar j i (by omega)
    refine hsum.trans ?_
    rw [Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const,
      Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
    have hS : S.card = s := Finset.card_range _
    rw [hS]
    exact add_le_add (mul_le_mul_of_nonneg_right (by exact_mod_cast ht) (sq_nonneg _)) le_rfl
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ), sum_inner, map_sum]
  have ht := Finset.sum_le_card_nsmul (Finset.range s) _ _ (fun i _ => hrow i)
  rw [Finset.card_range, nsmul_eq_mul] at ht
  refine le_trans ?_ ht
  apply Finset.sum_le_sum
  intro i _
  rw [inner_sum, map_sum]

/-- The finite square-row estimate. If s and L are O(T), the part count is bounded,
B is O(log T) and A is O(T⁻²), then V is O(T⁻¹), U is O(T⁻³ᐟ²)
and the resulting variance bound is O(B/T + 1/√T). -/
theorem row_variance (R : ℕ → ι → Part p x y L A) (s : ℕ)
    (hp : p.Prime) (hxy : 2*y < x) (hy0 : 0 < y) (hx : p.Coprime x) (hy : p.Coprime y)
    (hB : liftCost p x y + Nat.log p (2*(2*L)) < B) :
    let V := (Fintype.card ι:ℝ) * Real.sqrt ((2*((L:ℝ)+1)^2)*A^2)
    let U := (Fintype.card ι:ℝ) * Real.sqrt (((L:ℝ)+1)*A^2)
    ‖∑ i ∈ Finset.range s, row R i 0‖^2 ≤
      (s:ℝ) * ((2*B)*V^2 + s*(U*V)) := by
  intro V U
  have hv : 0 ≤ V := by unfold V; positivity
  have hu : 0 ≤ U := by unfold U; positivity
  have hpre : ∀ k, ‖row R k 0‖ ≤ V := fun k =>
    row_bound R k 0 fun P => P.before hp hxy hy0 k
  have hpost : ∀ k, ‖row R k B‖ ≤ U := fun k =>
    row_bound R k B fun P => P.after hp hxy hy0 hx hy hB k
  refine sum_variance (fun k => row R k 0) s B hv (mul_nonneg hu hv) hpre ?_
  intro i j hij
  rw [row_far R hp hij]
  exact (norm_inner_le_norm _ _).trans (mul_le_mul (hpost i) (hpre j) (norm_nonneg _) hu)

end
end PositiveForms.Frequency
