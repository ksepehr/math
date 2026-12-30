import Rows

/-!
# The centered-square estimate for finite trigonometric rows

This is the application of the list bounds to actual trigonometric
polynomials. A row may contain positive and negative frequencies in any
multiplicity. Real cosine rows are included by using the two orientations.
The coefficients may depend on the row. The parameters are finite.

Research directed by Sepehr Karimi. Mathematics, Lean and drafting by
OpenAI Codex (GPT-6.3 Astra).
-/

namespace PositiveForms.Frequency
open AddCircle MeasureTheory
open scoped InnerProductSpace

noncomputable section

variable {p x y L B : ℕ} {K : ℝ}

abbrev μ : Measure Torus := haarAddCircle

theorem integral_mode (m : ℤ) :
    ∫ z : Torus, fourier m z ∂μ = if m = 0 then 1 else 0 := by
  have ht := congrFun (fourierCoeff_fourier (T := 1) m) 0
  simpa [fourierCoeff, Pi.single_apply, eq_comm, μ, -fourier_apply, fourier_zero] using ht

/-- All members of a list have the same sign. -/
structure Family (p x y L : ℕ) (K : ℝ) where
  I : Finset ℕ
  f : ℕ → ℕ
  σ : ℤ
  unit : σ * σ = 1
  c : ℕ → ℂ
  hf : Geometric p x y L I f
  hc : ∀ i ∈ I, ‖c i‖ ≤ K

def Family.index (F : Family p x y L K) (k i : ℕ) := F.σ * ((p:ℤ)^k * F.f i)

def Family.eval (F : Family p x y L K) (k : ℕ) (z : Torus) :=
  ∑ i ∈ F.I, F.c i * fourier (F.index k i) z

theorem Family.cont (F : Family p x y L K) (k : ℕ) : Continuous (F.eval k) := by
  unfold Family.eval
  fun_prop

theorem Family.sign_ne (F : Family p x y L K) : F.σ ≠ 0 := by
  intro h
  have ht := F.unit
  simp [h] at ht

def Family.combine (F G : Family p x y L K) : Part p x y L (K^2) where
  I := F.I
  J := G.I
  f := F.f
  g := G.f
  δ := F.σ
  unit := F.unit
  e := -(F.σ * G.σ)
  c := fun u => F.c u.1 * G.c u.2
  ne := neg_ne_zero.mpr (mul_ne_zero F.sign_ne G.sign_ne)
  hf := F.hf
  hg := G.hf
  hc := by
    intro u hu
    obtain ⟨hi,hj⟩ := Finset.mem_product.mp hu
    rw [norm_mul, sq]
    exact mul_le_mul (F.hc _ hi) (G.hc _ hj) (norm_nonneg _) ((norm_nonneg _).trans (F.hc _ hi))

theorem combine_index (F G : Family p x y L K) (k i j : ℕ) :
    (F.combine G).signedMode k (i,j) = F.index k i + G.index k j := by
  simp only [Part.signedMode, Family.combine, mode, frequency, Family.index]
  linear_combination ((p:ℤ)^k * G.σ * G.f j) * F.unit

def Part.eval {A : ℝ} (P : Part p x y L A) (k : ℕ) (z : Torus) :=
  ∑ u ∈ P.I ×ˢ P.J, P.c u * fourier (P.signedMode k u) z

theorem combine_eval (F G : Family p x y L K) (k : ℕ) (z : Torus) :
    (F.combine G).eval k z = F.eval k z * G.eval k z := by
  simp only [Part.eval, Family.eval, Finset.sum_product, Finset.sum_mul_sum, combine_index]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [fourier_add]
  simp only [Family.combine]
  ring

theorem finite_integral {ι : Type*} (s : Finset ι) (F : ι → Torus → ℂ)
    (hF : ∀ i, Continuous (F i)) :
    ∫ z, (∑ i ∈ s, F i z) ∂μ = ∑ i ∈ s, ∫ z, F i z ∂μ :=
  integral_finsetSum _ fun i _ =>
    (hF i).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem Part.center {A : ℝ} (P : Part p x y L A) (hp : p.Prime) (k : ℕ) (z : Torus) :
    P.eval k z - (∫ t, P.eval k t ∂μ) =
      ∑ u ∈ P.support 0, P.c u * fourier (P.signedMode k u) z := by
  have ht : P.support 0 = (P.I ×ˢ P.J).filter (fun u => P.signedMode k u ≠ 0) := by
    ext u
    have hp' : (p:ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
    simp only [P.mem_all, Finset.mem_filter, Part.signedMode, mode, ne_eq,
      mul_eq_zero, P.delta_ne, pow_ne_zero k hp', false_or]
  unfold Part.eval
  rw [finite_integral _ (fun u t => P.c u * fourier (P.signedMode k u) t)
      (by intro; fun_prop), ← Finset.sum_sub_distrib, ht, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro u _
  rw [integral_const_mul, integral_mode]
  by_cases he : P.signedMode k u = 0
  · simp [he, fourier_zero, -fourier_apply]
  · simp [he]

theorem sum_ae {ι : Type*} (s : Finset ι) (X : ι → H) (F : ι → Torus → ℂ)
    (h : ∀ i, ⇑(X i) =ᵐ[μ] F i) : (⇑(∑ i ∈ s, X i)) =ᵐ[μ] fun z => ∑ i ∈ s, F i z := by
  have ht : ∀ᵐ z ∂μ, ∀ i ∈ s, X i z = F i z :=
    (Finset.eventually_all s).mpr fun i _ => h i
  filter_upwards [Lp.coeFn_finsetSum s X, ht] with z hz h'
  rw [hz, Finset.sum_apply]
  exact Finset.sum_congr rfl fun i hi => h' i hi

theorem Part.asFunction {A : ℝ} (P : Part p x y L A) (hp : p.Prime) (k : ℕ) :
    ⇑(P.sum k 0) =ᵐ[μ] fun z => P.eval k z - ∫ t, P.eval k t ∂μ := by
  simp_rw [P.center hp]
  apply sum_ae
  intro u
  filter_upwards [Lp.coeFn_smul (P.c u) (fourierLp 2 (P.signedMode k u) : H),
    coeFn_fourierLp (T := 1) 2 (P.signedMode k u)] with z hz ht
  rw [hz, Pi.smul_apply, ht, smul_eq_mul]

variable {ι : Type} [Fintype ι]

/-- Row k, with each sublist independently chosen. -/
def X (R : ℕ → ι → Family p x y L K) (k : ℕ) (z : Torus) : ℂ :=
  ∑ i, (R k i).eval k z

def products (R : ℕ → ι → Family p x y L K) (k : ℕ) (i : ι × ι) :=
  (R k i.1).combine (R k i.2)

theorem products_eval (R : ℕ → ι → Family p x y L K) (k : ℕ) (z : Torus) :
    (X R k z)^2 = ∑ i, (products R k i).eval k z := by
  rw [X, sq, Finset.sum_mul_sum, ← Finset.univ_product_univ, Finset.sum_product]
  simp only [products, combine_eval]

theorem row_as_square (R : ℕ → ι → Family p x y L K) (hp : p.Prime) (k : ℕ) :
    ⇑(row (products R) k 0) =ᵐ[μ] fun z => (X R k z)^2 - (∫ t, (X R k t)^2 ∂μ) := by
  simp_rw [products_eval]
  have hc : ∀ i, Continuous ((products R k i).eval k) := by
    intro i
    simp_rw [products, show ∀ F G : Family p x y L K,
        (F.combine G).eval k = (fun z => F.eval k z * G.eval k z) from
          fun F G => funext (combine_eval F G k)]
    exact (Family.cont _ _).mul (Family.cont _ _)
  rw [finite_integral Finset.univ _ hc]
  simp_rw [← Finset.sum_sub_distrib]
  exact sum_ae Finset.univ _ _ fun i => (products R k i).asFunction hp k

/-- Finite centered-square estimate for the actual trigonometric rows.
For s and L at most a constant times T and K at most a constant divided
by T, take B just above the displayed logarithmic threshold. With p, x,
y and the list count fixed, the right side tends to zero. -/
theorem centered_square_bound (R : ℕ → ι → Family p x y L K) (s : ℕ)
    (hp : p.Prime) (hxy : 2*y < x) (hy0 : 0 < y) (hx : p.Coprime x) (hy : p.Coprime y)
    (hB : liftCost p x y + Nat.log p (2*(2*L)) < B) :
    let D := (Fintype.card ι : ℝ)^2
    let V := D * Real.sqrt ((2*((L:ℝ)+1)^2)*(K^2)^2)
    let U := D * Real.sqrt (((L:ℝ)+1)*(K^2)^2)
    ∃ G : H, (⇑G =ᵐ[μ] fun z => ∑ k ∈ Finset.range s,
      ((X R k z)^2 - ∫ t, (X R k t)^2 ∂μ)) ∧
      ‖G‖^2 ≤ (s:ℝ) * ((2*B)*V^2 + s*(U*V)) := by
  intro D V U
  refine ⟨∑ k ∈ Finset.range s, row (products R) k 0, ?_, ?_⟩
  · exact sum_ae _ _ _ fun k => row_as_square R hp k
  · have ht := row_variance (products R) s hp hxy hy0 hx hy hB
    simpa only [V, U, D, Fintype.card_prod, Nat.cast_mul,
      show (Fintype.card ι : ℝ)^2 = (Fintype.card ι : ℝ) * Fintype.card ι from sq _] using ht

end
end PositiveForms.Frequency
