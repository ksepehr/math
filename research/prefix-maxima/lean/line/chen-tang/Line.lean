import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# The finite Fourier identity on lines

Finite algebra shared by the two preprints on exceptional cutoffs and prefix maxima.
See `carrier.tex`, `coding.tex` and the child coefficient in
`localization.tex`. Sepehr Karimi directed the work.
OpenAI Codex (GPT-6.3 Astra) developed the mathematics and Lean formalization.

The vertical direction is `none`. Every other direction is `some a` for slope `a`.
The punctured Fourier sum runs over all nonzero pairs. Its argument may be zero.
-/

set_option autoImplicit false

noncomputable section
namespace CTLine
open Finset

variable {F : Type*} [Field F]

/-- A point on a line, parametrized by the nonconstant coordinate. -/
def point : Option F → F → F × F
  | none, t => (0, t)
  | some a, t => (t, t * a)

/-- The two-coordinate bilinear form over the extension field. -/
def dot (m j : F × F) : F := m.1 * j.1 + m.2 * j.2

/-- Quarter-turn. Works in characteristic two as well. -/
def turn (m : F × F) : F × F := (-m.2, m.1)

@[simp] theorem turn_eq_zero (m : F × F) : turn m = 0 ↔ m = 0 := by
  simp [turn, Prod.ext_iff, and_comm]

theorem turn_dot (m j : F × F) : -(dot m (turn j)) = dot j (turn m) := by
  simp only [dot, turn]
  ring

theorem dot_point (L : Option F) (t : F) (j : F × F) :
    dot (point L t) j = t * dot (point L 1) j := by
  cases L <;> simp [dot, point, mul_add, mul_assoc]

variable [DecidableEq F]

/-- Direction of a nonzero vector. At zero the value is immaterial. -/
def dir (m : F × F) : Option F := if m.1 = 0 then none else some (m.2 / m.1)

/-- The unique orthogonal direction for a nonzero frequency. -/
def perp (j : F × F) : Option F := if j.2 = 0 then none else some (-j.1 / j.2)

@[simp] theorem dir_neg (m : F × F) : dir (-m) = dir m := by simp [dir]

@[simp] theorem perp_neg (j : F × F) : perp (-j) = perp j := by
  simp [perp, div_neg, neg_div]

@[simp] theorem perp_turn (m : F × F) : perp (turn m) = dir m := by
  simp [dir, perp, turn]

theorem orthogonal_iff {j : F × F} (hj : j ≠ 0) (L : Option F) :
    dot (point L 1) j = 0 ↔ L = perp j := by
  by_cases h : j.2 = 0
  · have h₁ : j.1 ≠ 0 := fun h₁ => hj (Prod.ext h₁ h)
    cases L <;> simp [dot, point, perp, h, h₁]
  · cases L with
    | none => simp [dot, point, perp, h]
    | some a => simp [dot, point, perp, h, eq_div_iff h, add_eq_zero_iff_neg_eq, eq_comm]

private def param (m : F × F) : F := if m.1 = 0 then m.2 else m.1

private theorem point_dir (m : F × F) : point (dir m) (param m) = m := by
  by_cases h : m.1 = 0
  · exact Prod.ext (by simp [dir, param, point, h]) (by simp [dir, param, point, h])
  · simp [dir, param, point, h, mul_div_cancel₀]

private theorem dir_point (L : Option F) {t : F} (ht : t ≠ 0) :
    dir (point L t) = L := by
  cases L <;> simp [dir, point, ht, mul_div_cancel_left₀]

private theorem param_point (L : Option F) {t : F} (ht : t ≠ 0) :
    param (point L t) = t := by
  cases L <;> simp [param, point, ht]

variable [Fintype F]

/-- The punctured lines form a partition of the punctured plane. -/
theorem partition (f : F × F → ℂ) :
    ∑ m ∈ univ.erase 0, f m = ∑ L : Option F, ∑ t ∈ univ.erase 0, f (point L t) := by
  symm
  rw [← sum_product' _ _ (fun L t => f (point L t))]
  refine sum_bij (fun a _ => point a.1 a.2) ?_ ?_ ?_ (fun _ _ => rfl)
  · rintro ⟨L, t⟩ ha
    have ht : t ≠ 0 := (mem_erase.mp (mem_product.mp ha).2).1
    cases L <;> simp [point, Prod.ext_iff, ht]
  · rintro ⟨L, t⟩ ha ⟨M, u⟩ hb h
    have ht : t ≠ 0 := (mem_erase.mp (mem_product.mp ha).2).1
    have hu : u ≠ 0 := (mem_erase.mp (mem_product.mp hb).2).1
    change point L t = point M u at h
    exact Prod.ext (by simpa [dir_point _ ht, dir_point _ hu] using congrArg dir h)
      (by simpa [param_point _ ht, param_point _ hu] using congrArg param h)
  · intro m hm
    have ht : param m ≠ 0 := by
      intro he
      apply (mem_erase.mp hm).1
      rw [← point_dir m, he]
      cases dir m <;> simp [point]
    exact ⟨(dir m, param m), by simp [ht], point_dir m⟩

/-- Character sum on one punctured line, including frequencies zero on the line. -/
theorem sum_line {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) (w : Option F → ℂ)
    (L : Option F) (j : F × F) :
    ∑ t ∈ univ.erase 0, w (dir (point L t)) * ψ (dot (point L t) j) =
      w L * ((if dot (point L 1) j = 0 then (Fintype.card F : ℂ) else 0) - 1) := by
  calc
    _ = ∑ t ∈ univ.erase 0, w L * ψ (t * dot (point L 1) j) := by
          refine sum_congr rfl (fun t ht => ?_)
          rw [dir_point _ (mem_erase.mp ht).1, dot_point]
    _ = _ := by
          rw [← mul_sum, sum_erase_eq_sub (mem_univ (0 : F)),
            AddChar.sum_mulShift _ (AddChar.IsPrimitive.of_ne_one hψ)]
          simp [apply_ite Nat.cast]

/-- General unnormalized identity, with no condition on the weights. -/
theorem raw {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) (w : Option F → ℂ) (j : F × F) :
    ∑ m ∈ univ.erase 0, w (dir m) * ψ (dot m j) =
      (if j = 0 then ∑ L, w L else w (perp j)) * (Fintype.card F : ℂ) - ∑ L, w L := by
  rw [partition]
  simp_rw [sum_line hψ, mul_sub, mul_one]
  rw [sum_sub_distrib]
  congr 1
  by_cases hj : j = 0
  · subst j
    rw [if_pos rfl, sum_mul]
    simp [dot]
  · rw [if_neg hj]
    simp_rw [orthogonal_iff hj, mul_ite, mul_zero]
    exact Fintype.sum_ite_eq' _ (fun L => w L * (Fintype.card F : ℂ))

/-- Extend a direction weight by zero at the origin, after turning its argument. -/
def dual (w : Option F → ℂ) (j : F × F) : ℂ := if j = 0 then 0 else w (perp j)

/-- The normalized Fourier transform of a punctured radial function. -/
def transform (ψ : AddChar F ℂ) (w : Option F → ℂ) (j : F × F) : ℂ :=
  (Fintype.card F : ℂ)⁻¹ * ∑ m ∈ univ.erase 0, w (dir m) * ψ (dot m j)

/-- Equation (line) for any zero-sum weights and any nontrivial additive character. -/
theorem line {ψ : AddChar F ℂ} (hψ : ψ ≠ 1)
    {w : Option F → ℂ} (hw : ∑ L, w L = 0) (j : F × F) :
    transform ψ w j = dual w j := by
  have hq : (Fintype.card F : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [transform, raw hψ, hw, sub_zero, mul_comm _ (Fintype.card F : ℂ),
    inv_mul_cancel_left₀ hq]
  rfl

/-- Zero-extension on the frequency side. -/
def radial (w : Option F → ℂ) (m : F × F) : ℂ := if m = 0 then 0 else w (dir m)

section
omit [Fintype F]

@[simp] theorem dual_turn (w : Option F → ℂ) (m : F × F) :
    dual w (turn m) = radial w m := by simp [dual, radial]

@[simp] theorem radial_neg (w : Option F → ℂ) (m : F × F) :
    radial w (-m) = radial w m := by simp [radial]

@[simp] theorem dual_neg (w : Option F → ℂ) (j : F × F) :
    dual w (-j) = dual w j := by simp [dual]

end

/-- The opposite Fourier sign gives the same transform. -/
theorem line_neg {ψ : AddChar F ℂ} (hψ : ψ ≠ 1)
    {w : Option F → ℂ} (hw : ∑ L, w L = 0) (j : F × F) :
    (Fintype.card F : ℂ)⁻¹ * ∑ m ∈ univ.erase 0, w (dir m) * ψ (-(dot m j)) =
      dual w j := by
  have hn (m : F × F) : dot m (-j) = -(dot m j) := by simp [dot, add_comm]
  simpa only [transform, hn, dual_neg] using line hψ hw (-j)

/-- The same formula with the zero-extension and a sum over the entire plane. -/
theorem transform_full (ψ : AddChar F ℂ) (w : Option F → ℂ) (j : F × F) :
    (Fintype.card F : ℂ)⁻¹ * ∑ m, radial w m * ψ (dot m j) =
      transform ψ w j := by
  rw [transform, ← sum_erase_add _ _ (mem_univ (0 : F × F))]
  simp only [radial, ↓reduceIte, zero_mul, add_zero]
  exact congrArg ((Fintype.card F : ℂ)⁻¹ * ·)
    (sum_congr rfl fun _ hm => by rw [if_neg (mem_erase.mp hm).1])

private def turnEquiv (F : Type*) [Field F] : (F × F) ≃ (F × F) where
  toFun := turn
  invFun m := (m.2, -m.1)
  left_inv m := by simp [turn]
  right_inv m := by simp [turn]

/-- The inverse needed for interpolation, with zero at the omitted frequency. -/
theorem inverse {ψ : AddChar F ℂ} (hψ : ψ ≠ 1)
    {w : Option F → ℂ} (hw : ∑ L, w L = 0) (m : F × F) :
    (Fintype.card F : ℂ)⁻¹ * ∑ j, dual w j * ψ (-(dot m j)) =
      radial w m := by
  rw [← (turnEquiv F).sum_comp (fun j => dual w j * ψ (-(dot m j)))]
  change (Fintype.card F : ℂ)⁻¹ * ∑ j, dual w (turn j) * ψ (-(dot m (turn j))) = _
  simp_rw [dual_turn, turn_dot]
  rw [transform_full, line hψ hw, dual_turn]

/-- Any labeling of the `q+1` directions by distinct residues. -/
abbrev Labels (F : Type*) [Fintype F] := Option F ≃ ZMod (Fintype.card F + 1)

theorem labels_exist (F : Type*) [Fintype F] : Nonempty (Labels F) := by
  exact ⟨Fintype.equivOfCardEq (by rw [Fintype.card_option, ZMod.card])⟩

variable (s : Labels F)

section
omit [Field F] [DecidableEq F]

/-- The cyclic phase of label `C`. Negative and zero integers are allowed. -/
def phase (C : ℤ) (L : Option F) : ℂ := ZMod.stdAddChar (s L * (C : ZMod (Fintype.card F + 1)))

theorem phase_exp (C : ℤ) (L : Option F) :
    phase s C L =
      Complex.exp (2 * Real.pi * Complex.I * C * (s L).val / (Fintype.card F + 1 : ℂ)) := by
  have h : s L * (C : ZMod (Fintype.card F + 1)) = ((C * (s L).val : ℤ) :
      ZMod (Fintype.card F + 1)) := by simp [mul_comm]
  rw [phase, h, ZMod.stdAddChar_coe]
  push_cast
  simp only [mul_assoc]

theorem phase_sum (C : ℤ) :
    ∑ L, phase s C L =
      if (↑(Fintype.card F + 1 : ℕ) : ℤ) ∣ C then (Fintype.card F + 1 : ℂ) else 0 := by
  unfold phase
  rw [s.sum_comp (fun r => ZMod.stdAddChar (r * (C : ZMod (Fintype.card F + 1)))),
    AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar _)]
  simp [apply_ite Nat.cast, ZMod.card, ZMod.intCast_zmod_eq_zero_iff_dvd]

theorem phase_zero_sum {C : ℤ} (hC : ¬(↑(Fintype.card F + 1 : ℕ) : ℤ) ∣ C) :
    ∑ L, phase s C L = 0 := by rw [phase_sum, if_neg hC]

theorem phase_one {C : ℤ} (hC : (↑(Fintype.card F + 1 : ℕ) : ℤ) ∣ C) (L : Option F) :
    phase s C L = 1 := by
  rw [phase, (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hC, mul_zero, AddChar.map_zero_eq_one]

end

/-- The cyclic version of (line) at every frequency, including zero. -/
theorem phase_line {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) {C : ℤ}
    (hC : ¬(↑(Fintype.card F + 1 : ℕ) : ℤ) ∣ C) (j : F × F) :
    transform ψ (phase s C) j = dual (phase s C) j :=
  line hψ (phase_zero_sum s hC) j

/-- Equation (collapsed) when the combined label is divisible by `q+1`. -/
theorem collapsed {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) {C : ℤ}
    (hC : (↑(Fintype.card F + 1 : ℕ) : ℤ) ∣ C) (j : F × F) :
    transform ψ (phase s C) j =
      (if j = 0 then (Fintype.card F : ℂ) else 0) - 1 / (Fintype.card F : ℂ) := by
  have hq : (Fintype.card F : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [transform, raw hψ, phase_sum, if_pos hC, phase_one s hC]
  split <;> field_simp <;> ring

/-! ## Combining labels in one field -/

/-- The response of a single field, with both branches kept explicit. -/
def response (C : ℤ) (j : F × F) : ℂ :=
  if (↑(Fintype.card F + 1 : ℕ) : ℤ) ∣ C then
    (if j = 0 then (Fintype.card F : ℂ) else 0) - 1 / (Fintype.card F : ℂ)
  else dual (phase s C) j

theorem phase_transform {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) (C : ℤ) (j : F × F) :
    transform ψ (phase s C) j = response s C j := by
  unfold response
  split
  · exact collapsed s hψ ‹_› j
  · exact phase_line s hψ ‹_› j

section
omit [Field F] [DecidableEq F]
open scoped ComplexConjugate

@[simp] theorem phase_zero (L : Option F) : phase s 0 L = 1 := by simp [phase]

@[simp] theorem norm_phase (C : ℤ) (L : Option F) : ‖phase s C L‖ = 1 := by
  rw [phase, ZMod.stdAddChar_apply, Circle.norm_coe]

theorem phase_neg (C : ℤ) (L : Option F) : phase s (-C) L = conj (phase s C L) := by
  simp only [phase, Int.cast_neg, mul_neg, ZMod.stdAddChar_apply, AddChar.map_neg_eq_inv]
  exact Circle.coe_inv_eq_conj _

theorem phase_add (C D : ℤ) (L : Option F) :
    phase s (C + D) L = phase s C L * phase s D L := by
  rw [phase, Int.cast_add, mul_add, AddChar.map_add_eq_mul]
  rfl

theorem phase_scale (k C : ℤ) (L : Option F) : phase s (k * C) L = phase s C L ^ k := by
  unfold phase
  rw [Int.cast_mul, ← AddChar.map_zsmul_eq_zpow, zsmul_eq_mul, mul_left_comm]

theorem phase_prod {ι : Type*} (A : Finset ι) (C : ι → ℤ) (L : Option F) :
    ∏ i ∈ A, phase s (C i) L = phase s (∑ i ∈ A, C i) L := by
  classical
  induction A using Finset.induction_on with
  | empty => simp
  | @insert a A ha ih => rw [prod_insert ha, sum_insert ha, phase_add, ih]

/-- Signed rows of (rowphase). The exponents may be negative. -/
theorem row_phase {ι : Type*} (A : Finset ι) (M C : ℤ) (n B : ι → ℤ) (L : Option F) :
    phase s C L ^ M * ∏ i ∈ A, phase s (B i) L ^ n i =
      phase s (M * C + ∑ i ∈ A, n i * B i) L := by
  rw [phase_add, phase_scale, ← phase_prod]
  simp_rw [phase_scale]

/-- A matched pair of complementary input labels has the prescribed phase. -/
theorem complement (C B : ℤ) (L : Option F) :
    phase s B L * phase s (C - B) L = phase s C L := by
  rw [← phase_add, add_sub_cancel]

end

theorem norm_dual (C : ℤ) (j : F × F) :
    ‖dual (phase s C) j‖ = if j = 0 then 0 else 1 := by
  unfold dual
  split <;> simp

/-- Exact product on the punctured plane before transformation. The sum of the
labels is tested for divisibility only after multiplication. -/
theorem product_line {ι : Type*} (A : Finset ι) (C : ι → ℤ)
    {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) (j : F × F) :
    (Fintype.card F : ℂ)⁻¹ *
      ∑ m ∈ univ.erase 0, (∏ i ∈ A, phase s (C i) (dir m)) * ψ (dot m j) =
      response s (∑ i ∈ A, C i) j := by
  simp_rw [phase_prod]
  exact phase_transform s hψ _ _

/-- Exact product after transformation for nonempty products of noncollapsing
factors, under the extra nondivisibility hypothesis on their sum. -/
theorem transform_product {ι : Type*} {A : Finset ι} (hA : A.Nonempty) (C : ι → ℤ)
    (hC : ∀ i ∈ A, ¬(↑(Fintype.card F + 1 : ℕ) : ℤ) ∣ C i)
    (hsum : ¬(↑(Fintype.card F + 1 : ℕ) : ℤ) ∣ ∑ i ∈ A, C i)
    {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) (j : F × F) :
    ∏ i ∈ A, transform ψ (phase s (C i)) j = transform ψ (phase s (∑ i ∈ A, C i)) j := by
  rw [phase_line s hψ hsum]
  calc
    _ = ∏ i ∈ A, dual (phase s (C i)) j := prod_congr rfl fun i hi => phase_line s hψ (hC i hi) j
    _ = _ := by
      by_cases hj : j = 0
      · obtain ⟨i, hi⟩ := hA
        rw [dual, if_pos hj]
        exact prod_eq_zero hi (by simp [dual, hj])
      · simp only [dual, if_neg hj, phase_prod]

/-! ## Products on several fields, possibly of different sizes -/

section Many
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem factor_sum {P : ι → Type*} [∀ i, Fintype (P i)] (q : ι → ℂ)
    (a b : ∀ i, P i → ℂ) :
    (∏ i, q i)⁻¹ * ∑ f : (i : ι) → P i, (∏ i, a i (f i)) * ∏ i, b i (f i) =
      ∏ i, (q i)⁻¹ * ∑ t, a i t * b i t := by
  rw [prod_mul_distrib, prod_inv_distrib, Fintype.prod_sum]
  simp only [prod_mul_distrib]

variable {E : ι → Type*} [∀ i, Field (E i)] [∀ i, Fintype (E i)] [∀ i, DecidableEq (E i)]
    (S : ∀ i, Labels (E i)) (C : ι → ℤ) {ψ : ∀ i, AddChar (E i) ℂ}

/-- The transform separates over fields even when only some labels collapse.
The zero-extended frequency factors omit every tuple with a zero component pair. -/
theorem many_line (hψ : ∀ i, ψ i ≠ 1) (j : ∀ i, E i × E i) :
    (∏ i, (Fintype.card (E i) : ℂ))⁻¹ *
      ∑ m : ∀ i, E i × E i,
        (∏ i, radial (phase (S i) (C i)) (m i)) * ∏ i, ψ i (dot (m i) (j i)) =
      ∏ i, response (S i) (C i) (j i) := by
  rw [factor_sum (P := fun i => E i × E i) _ (fun i => radial (phase (S i) (C i)))
    (fun i t => ψ i (dot t (j i)))]
  refine prod_congr rfl fun i _ => ?_
  rw [transform_full, phase_transform _ (hψ i)]

/-- The finite coefficient in (rootinterp). The inverse on the grid of size
`D²` yields a product of phases divided by `D`. Window factors are external. -/
theorem root_coeff (hψ : ∀ i, ψ i ≠ 1)
    (hC : ∀ i, ¬(↑(Fintype.card (E i) + 1 : ℕ) : ℤ) ∣ C i) (m : ∀ i, E i × E i) :
    ((∏ i, (Fintype.card (E i) : ℂ)) ^ 2)⁻¹ *
      ∑ j : ∀ i, E i × E i,
        (∏ i, dual (phase (S i) (C i)) (j i)) * ∏ i, ψ i (-(dot (m i) (j i))) =
      (∏ i, (Fintype.card (E i) : ℂ))⁻¹ * ∏ i, radial (phase (S i) (C i)) (m i) := by
  rw [sq, mul_inv_rev, mul_assoc,
    factor_sum (P := fun i => E i × E i) _ (fun i => dual (phase (S i) (C i)))
      (fun i t => ψ i (-(dot (m i) t)))]
  exact congrArg (_ * ·)
    (prod_congr rfl fun i _ => inverse (hψ i) (phase_zero_sum (S i) (hC i)) (m i))

end Many

/-! ## Trace-dual coordinates -/

section Coordinates
variable {K E ι J : Type*} [Field K] [Field E] [Algebra K E] [Fintype ι]
  (b : Module.Basis ι K E) (e : ι ⊕ ι ≃ J)

/-- Reindex the base-field digits in two blocks and expand each in basis `b`. -/
def pack : (J → K) ≃ E × E :=
  (e.symm.arrowCongr (Equiv.refl K)).trans
    ((Equiv.sumArrowEquivProdArrow ι ι K).trans
      (Equiv.prodCongr b.equivFun.symm.toEquiv b.equivFun.symm.toEquiv))

theorem pack_apply (m : J → K) :
    pack b e m = (b.equivFun.symm (fun i => m (e (.inl i))),
      b.equivFun.symm (fun i => m (e (.inr i)))) := rfl

@[simp] theorem pack_zero : pack b e 0 = 0 := by
  change (b.equivFun.symm 0, b.equivFun.symm 0) = 0
  simp

@[simp] theorem pack_eq_zero (m : J → K) : pack b e m = 0 ↔ m = 0 := by
  rw [← pack_zero b e, Equiv.apply_eq_iff_eq]

variable [FiniteDimensional K E] [Algebra.IsSeparable K E] [DecidableEq ι]

theorem trace_block (u v : ι → K) :
    Algebra.trace K E (b.equivFun.symm u * b.traceDual.equivFun.symm v) =
      ∑ i, u i * v i := by
  rw [b.equivFun_symm_apply, sum_mul, map_sum]
  refine sum_congr rfl fun i _ => ?_
  have hv := congrFun (b.traceDual.equivFun.apply_symm_apply v) i
  rw [Module.Basis.equivFun_apply, Module.Basis.traceDual_repr_apply,
    Algebra.traceForm_apply, mul_comm] at hv
  rw [smul_mul_assoc, map_smul, smul_eq_mul, hv]

/-- The perfect trace pairing makes the two bases dual. The dot product on
the right runs over all original digits in any order. -/
theorem trace_coordinates [Fintype J] (m j : J → K) :
    Algebra.trace K E (dot (pack b e m) (pack b.traceDual e j)) =
      ∑ i, m i * j i := by
  rw [← e.sum_comp (fun i => m i * j i), Fintype.sum_sum_type]
  simp only [dot, pack_apply, map_add, trace_block]

end Coordinates

section Prime
variable (p : ℕ) [Fact p.Prime] (E : Type*) [Field E] [Fintype E] [Algebra (ZMod p) E]

/-- The standard additive character pulled back along the field trace. -/
def traceChar : AddChar E ℂ :=
  ZMod.stdAddChar.compAddMonoidHom (Algebra.trace (ZMod p) E).toAddMonoidHom

theorem traceChar_nontrivial : traceChar p E ≠ 1 := by
  obtain ⟨x, hx⟩ := Algebra.trace_surjective (ZMod p) E 1
  apply AddChar.ne_one_iff.mpr
  refine ⟨x, ?_⟩
  change ZMod.stdAddChar (Algebra.trace (ZMod p) E x) ≠ 1
  rw [hx, Ne, (ZMod.isPrimitive_stdAddChar p).zmod_char_eq_one_iff]
  exact one_ne_zero

variable {p E} {ι J : Type*} [Fintype ι] [DecidableEq ι] [Fintype J]
  (b : Module.Basis ι (ZMod p) E) (e : ι ⊕ ι ≃ J)

theorem prime_character (m j : J → ZMod p) :
    traceChar p E (dot (pack b e m) (pack b.traceDual e j)) =
      ZMod.stdAddChar (∑ i, m i * j i) := by
  change ZMod.stdAddChar (Algebra.trace _ _ _) = _
  rw [trace_coordinates]

variable [DecidableEq E] [DecidableEq J]

/-- Transport of the punctured Fourier sum, including its normalization. -/
theorem coordinate_transform (w : Option E → ℂ) (j : J → ZMod p) :
    ((p : ℂ) ^ Fintype.card ι)⁻¹ *
      ∑ m ∈ univ.erase 0, w (dir (pack b e m)) * ZMod.stdAddChar (∑ i, m i * j i) =
      transform (traceChar p E) w (pack b.traceDual e j) := by
  have hq : (Fintype.card E : ℂ) = (p : ℂ) ^ Fintype.card ι := by
    rw [← FiniteField.pow_finrank_eq_card p E, Module.finrank_eq_card_basis b, Nat.cast_pow]
  rw [transform, hq, sum_erase_eq_sub (mem_univ (0 : J → ZMod p)),
    sum_erase_eq_sub (mem_univ (0 : E × E)),
    ← (pack b e).sum_comp (fun m => w (dir m) * traceChar p E (dot m (pack b.traceDual e j)))]
  simp only [prime_character]
  simp only [pack_zero, Pi.zero_apply, zero_mul, sum_const_zero,
    dot, Prod.fst_zero, Prod.snd_zero, add_zero, AddChar.map_zero_eq_one]

/-- Equation (line) in the original `2 * card ι` prime-field coordinates. -/
theorem coordinate_line {w : Option E → ℂ} (hw : ∑ L, w L = 0) (j : J → ZMod p) :
    ((p : ℂ) ^ Fintype.card ι)⁻¹ *
      ∑ m ∈ univ.erase 0, w (dir (pack b e m)) * ZMod.stdAddChar (∑ i, m i * j i) =
      if j = 0 then 0 else w (perp (pack b.traceDual e j)) := by
  rw [coordinate_transform, line (traceChar_nontrivial _ _) hw]
  simp only [dual, pack_eq_zero]

theorem coordinate_response (S : Labels E) (C : ℤ) (j : J → ZMod p) :
    ((p : ℂ) ^ Fintype.card ι)⁻¹ *
      ∑ m ∈ univ.erase 0, phase S C (dir (pack b e m)) * ZMod.stdAddChar (∑ i, m i * j i) =
      response S C (pack b.traceDual e j) := by
  rw [coordinate_transform, phase_transform _ (traceChar_nontrivial _ _)]

/-- Inversion in the original coordinates. This is the finite identity used
when expanding the periodic weight into frequencies. -/
theorem coordinate_inverse {w : Option E → ℂ} (hw : ∑ L, w L = 0) (m : J → ZMod p) :
    ((p : ℂ) ^ Fintype.card ι)⁻¹ *
      ∑ j : J → ZMod p, dual w (pack b.traceDual e j) * ZMod.stdAddChar (-(∑ i, m i * j i)) =
      if m = 0 then 0 else w (dir (pack b e m)) := by
  have hq : (Fintype.card E : ℂ) = (p : ℂ) ^ Fintype.card ι := by
    rw [← FiniteField.pow_finrank_eq_card p E, Module.finrank_eq_card_basis b, Nat.cast_pow]
  have h := inverse (traceChar_nontrivial p E) hw (pack b e m)
  rw [← (pack b.traceDual e).sum_comp
      (fun j => dual w j * traceChar p E (-(dot (pack b e m) j))), hq] at h
  simpa only [AddChar.map_neg_eq_inv, prime_character, radial, pack_eq_zero] using h

end Prime

/-- Arbitrary signed lifts give the exponential with denominator `p`. -/
theorem digit_exp (p : ℕ) [NeZero p] {J : Type*} [Fintype J] (u v : J → ℤ) :
    ZMod.stdAddChar (∑ i, (u i : ZMod p) * (v i : ZMod p)) =
      Complex.exp (2 * Real.pi * Complex.I * (∑ i, (u i : ℂ) * (v i : ℂ)) / p) := by
  simpa only [Int.cast_sum, Int.cast_mul] using ZMod.stdAddChar_coe (N := p) (∑ i, u i * v i)

/-- A concrete model exists for every prime and every positive half-dimension.
The same two coordinate equivalences work for all weights and all frequencies. -/
theorem even_dimension (p n : ℕ) [Fact p.Prime] (hn : n ≠ 0) :
    letI : Fintype (GaloisField p n) := Fintype.ofFinite _
    letI : DecidableEq (GaloisField p n) := Classical.decEq _
    Fintype.card (GaloisField p n) = p ^ n ∧
    ∃ U V : (Fin (n + n) → ZMod p) ≃ GaloisField p n × GaloisField p n,
      U 0 = 0 ∧ V 0 = 0 ∧
      (∀ m j, Algebra.trace (ZMod p) _ (dot (U m) (V j)) = ∑ i, m i * j i) ∧
      (∀ w : Option (GaloisField p n) → ℂ, ∑ L, w L = 0 → ∀ j : Fin (n + n) → ZMod p,
        ((p : ℂ) ^ n)⁻¹ *
          ∑ m ∈ univ.erase 0, w (dir (U m)) * ZMod.stdAddChar (∑ i, m i * j i) =
          if j = 0 then 0 else w (perp (V j))) := by
  let : Fintype (GaloisField p n) := Fintype.ofFinite _
  let : DecidableEq (GaloisField p n) := Classical.decEq _
  let b := Module.finBasisOfFinrankEq (ZMod p) (GaloisField p n) (GaloisField.finrank p hn)
  let e : Fin n ⊕ Fin n ≃ Fin (n + n) := finSumFinEquiv
  refine ⟨?_, pack b e, pack b.traceDual e, pack_zero _ _, pack_zero _ _,
    trace_coordinates b e, ?_⟩
  · rw [← Nat.card_eq_fintype_card, GaloisField.card p n hn]
  · intro w hw j
    simpa only [Fintype.card_fin] using coordinate_line b e hw j

/-! ## Translating the current digits after transforming the deeper ones -/

/-- Fourier phases with arguments in cycles. -/
def cycle (x : ℝ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * x)

theorem cycle_add (x y : ℝ) : cycle (x + y) = cycle x * cycle y := by
  rw [cycle, Complex.ofReal_add, mul_add, Complex.exp_add]
  rfl

theorem cycle_sum {T : Type*} [Fintype T] (x : T → ℝ) :
    cycle (∑ t, x t) = ∏ t, cycle (x t) := by
  rw [cycle, Complex.ofReal_sum, mul_sum, Complex.exp_sum]
  rfl

/-- A perpendicular phase angle in cycles. At the origin its value is multiplied by zero. -/
def angle (j : F × F) : ℝ := ((s (perp j)).val : ℝ) / (Fintype.card F + 1 : ℝ)

theorem dual_add (B C : ℤ) (j : F × F) :
    dual (phase s (B + C)) j = dual (phase s B) j * cycle (C * angle s j) := by
  by_cases hj : j = 0
  · simp [dual, hj]
  · simp only [dual, if_neg hj, phase_add]
    congr 1
    rw [phase_exp, cycle, angle]
    push_cast
    congr 1
    ring

section Move
variable {I T : Type*} [Fintype I] [Fintype T]
  (P : I → ℕ) (a : ℤ) (H : T → I → ℤ) (m : I → ℤ)

/-- The variable part of (move), using the actual integer lifts. `I` indexes
individual current digits. `T` may include the extra temporal field. -/
def moved (t : T) : ℤ := a * ∑ i, H t i * m i

/-- The center (center). Here `a` represents the entire integer multiplier
`l (n · e')`, and `α` is the vector of perpendicular phase angles. -/
def center (α : T → ℝ) (i : I) : ℝ := -(P i : ℝ) * a * ∑ t, (H t i : ℝ) * α t

/-- Converting an integer linear phase into a translation of the original variables. -/
theorem center_shift (hP : ∀ i, P i ≠ 0) (α : T → ℝ) (z : I → ℝ) :
    (∑ t, (moved a H m t : ℝ) * α t) + ∑ i, (m i : ℝ) * z i / P i =
      ∑ i, (m i : ℝ) * (z i - center P a H α i) / P i := by
  simp only [moved, Int.cast_mul, Int.cast_sum, mul_sum, sum_mul]
  rw [sum_comm, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  have h : (∑ t, (a : ℝ) * ((H t i : ℝ) * m i) * α t) =
      (m i : ℝ) * a * ∑ t, (H t i : ℝ) * α t := by
    rw [mul_sum]
    exact sum_congr rfl fun t _ => by ring
  have hp : (P i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hP i)
  rw [h, center]
  field_simp
  ring

variable {E : T → Type*} [∀ t, Field (E t)] [∀ t, Fintype (E t)] [∀ t, DecidableEq (E t)]
    (S : ∀ t, Labels (E t)) (B : T → ℤ) (j : ∀ t, E t × E t)

/-- The sign in (center) follows by extracting the variable part of each
perpendicular phase. This equality also covers zero grid indices. -/
theorem centered_dual (hP : ∀ i, P i ≠ 0) (z : I → ℝ) :
    (∏ t, dual (phase (S t) (B t + moved a H m t)) (j t)) *
      cycle (∑ i, (m i : ℝ) * z i / P i) =
    (∏ t, dual (phase (S t) (B t)) (j t)) *
      cycle (∑ i, (m i : ℝ) * (z i - center P a H (fun t => angle (S t) (j t)) i) / P i) := by
  simp_rw [dual_add]
  rw [prod_mul_distrib, mul_assoc, ← cycle_sum, ← cycle_add, center_shift P a H m hP]

/-- The exact translation after transforming each noncollapsing deeper field.
The center does not depend on the base labels `B`. -/
theorem centered_transform (hP : ∀ i, P i ≠ 0) (z : I → ℝ)
    {ψ : ∀ t, AddChar (E t) ℂ} (hψ : ∀ t, ψ t ≠ 1)
    (hC : ∀ t, ¬(↑(Fintype.card (E t) + 1 : ℕ) : ℤ) ∣ B t + moved a H m t) :
    (∏ t, transform (ψ t) (phase (S t) (B t + moved a H m t)) (j t)) *
      cycle (∑ i, (m i : ℝ) * z i / P i) =
    (∏ t, dual (phase (S t) (B t)) (j t)) *
      cycle (∑ i, (m i : ℝ) * (z i - center P a H (fun t => angle (S t) (j t)) i) / P i) := by
  rw [← centered_dual P a H m S B j hP z]
  exact congrArg (· * _) (prod_congr rfl fun t _ => phase_line (S t) (hψ t) (hC t) (j t))

/-- At `l = k L`, the translation contributes the `k`-th harmonic of (inherit).
The indicator product retains precisely the nonzero deeper grid indices. -/
theorem child_phase (hP : ∀ i, P i ≠ 0) (k L : ℤ) :
    (∏ t, if j t = 0 then (0 : ℂ) else 1) *
      cycle (∑ i, (m i : ℝ) * (-center P (k * L * a) H (fun t => angle (S t) (j t)) i) / P i) =
    ∏ t, dual (phase (S t) (k * moved (L * a) H m t)) (j t) := by
  have h := (centered_dual P (k * L * a) H m S (fun _ => 0) j hP (fun _ => 0)).symm
  simpa [moved, mul_assoc, cycle, dual] using h

/-- After the translation, inversion produces the prescribed child labels
at every tuple of deeper frequencies, with the factor `1/D`. -/
theorem child_coeff [DecidableEq T] (hP : ∀ i, P i ≠ 0) (k L : ℤ)
    {ψ : ∀ t, AddChar (E t) ℂ} (hψ : ∀ t, ψ t ≠ 1)
    (hC : ∀ t, ¬(↑(Fintype.card (E t) + 1 : ℕ) : ℤ) ∣ k * moved (L * a) H m t)
    (v : ∀ t, E t × E t) :
    ((∏ t, (Fintype.card (E t) : ℂ)) ^ 2)⁻¹ *
      ∑ y : ∀ t, E t × E t,
        (∏ t, if y t = 0 then (0 : ℂ) else 1) *
          cycle (∑ i, (m i : ℝ) * (-center P (k * L * a) H (fun t => angle (S t) (y t)) i) / P i) *
          ∏ t, ψ t (-(dot (v t) (y t))) =
      (∏ t, (Fintype.card (E t) : ℂ))⁻¹ *
        ∏ t, radial (phase (S t) (k * moved (L * a) H m t)) (v t) := by
  simp_rw [child_phase P a H m S _ hP k L]
  exact root_coeff S _ hψ hC v

end Move
end CTLine
