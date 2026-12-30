/-
Formalization of the deterministic transfer for the inverse Erdős–Fuchs manuscript.
Research directed by Sepehr Karimi. OpenAI Codex (GPT-6.3 Astra) developed the
argument, original formalization, and this review. No existence proof is asserted.
-/
import AnalyticInput

set_option autoImplicit false
open Set Filter Asymptotics MeasureTheory InverseTransfer
open scoped ENNReal NNReal
namespace SemanticAudit

/-- This allows any finite prefix, including an atom. No shell process is required. -/
def PrefixEstimates : Prop :=
  ∀ b : ℝ, |b| ≤ 1 / 2 →
      ∃ (m : ℕ) (I : Type) (v : I → ℝ) (μ : Measure ℝ),
        (∀ x : ℝ, {i | v i ≤ x}.Finite) ∧ IsFiniteMeasure μ ∧
        (∀ᵐ t ∂μ, t ∈ Icc 0 (((m : ℝ) - b / 256) ^ 2)) ∧
        μ.real univ = 256 * (m : ℝ) - b ∧
        let θ := μ + Measure.sum (fun i => Measure.dirac (v i))
        ((fun x : ℝ => θ.real (Iic x) - 256 * √x) =O[atTop] (fun _ : ℝ => (1 : ℝ))) ∧
        ((fun x : ℝ => (θ.prod θ).real {p : ℝ × ℝ | p.1 + p.2 ≤ x} -
           Real.pi * 256 ^ 2 / 4 * x) =O[atTop] (fun x : ℝ => x ^ (1 / 4 : ℝ)))

/-- The exact assertion for one set at each choice of the two parameters. -/
def IntegerAssertion : Prop :=
  ∀ α : ℝ, 0 < α → ∀ β : ℝ,
      ∃ A : Set ℕ, A.Infinite ∧ (∀ a ∈ A, 0 < a) ∧
        ((fun x : ℝ => ({a ∈ A | (a : ℝ) ≤ x}.ncard : ℝ) - α * √x)
          =O[atTop] (fun _ : ℝ => (1 : ℝ))) ∧
        ((fun x : ℝ => ({p : ℕ × ℕ | p.1 ∈ A ∧ p.2 ∈ A ∧ (p.1 : ℝ) + p.2 ≤ x}.ncard : ℝ) -
          (Real.pi * α ^ 2 / 4 * x + 2 * α * β * √x))
          =O[atTop] (fun x : ℝ => x ^ (1 / 4 : ℝ)))

/-- Inverse of the bounded-prefix removal step. It reuses the mixed estimate. -/
theorem add_prefix {ι : Type} {y : ι → ℝ} {μ : Measure ℝ} [IsFiniteMeasure μ]
    {B α : ℝ} (hμ : Initial μ B) (ha : 0 ≤ α) (h : RealInput y α (-μ.real univ)) :
    CombinedInput y μ α := by
  obtain ⟨hy,hd,hp⟩ := h
  refine ⟨hy,inferInstance,⟨B,hμ⟩,?_,?_⟩
  · obtain ⟨C,_,hc⟩ := hd.bound
    apply Density.of_bound (C + μ.real univ)
    filter_upwards [hc] with x hx
    rw [mass_split hy]
    have hl : 0 ≤ mass μ x := measureReal_nonneg
    have hu : mass μ x ≤ μ.real univ := measureReal_mono (subset_univ _)
    obtain ⟨h1,h2⟩ := abs_le.mp hx
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · obtain ⟨E,hE,he⟩ := (density_mixed hy hμ ha hd).bound
    obtain ⟨C,_,hc⟩ := hp.bound
    let K := 2 * E + (μ.prod μ).real univ
    have hk : 0 ≤ K := add_nonneg (by positivity) measureReal_nonneg
    apply PairEstimate.of_bound (C + K)
    filter_upwards [he,hc,eventually_ge_atTop (1 : ℝ)] with x h1 h2 hx
    have h3 : 0 ≤ pairMass μ μ x := measureReal_nonneg
    have h4 : pairMass μ μ x ≤ (μ.prod μ).real univ := measureReal_mono (subset_univ _)
    have h5 : K ≤ K * √(√x) :=
      le_mul_of_one_le_right hk (Real.one_le_sqrt.mpr (Real.one_le_sqrt.mpr hx))
    rw [pairMass_split hy hμ x]
    have h6 := abs_le.mp h1
    have h7 := abs_le.mp h2
    unfold K at *
    exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- The exact formal antecedent of from_shell_estimates is equivalent to its
conclusion. The reverse implication uses m=1 and a single weighted atom at zero. -/
theorem shell_boundary : PrefixEstimates ↔ IntegerAssertion := by
  refine ⟨InverseReview.from_shell_estimates,?_⟩
  intro h b hb
  have hb' : 0 ≤ 256 - b := by linarith [(abs_le.mp hb).2]
  let c : ℝ≥0 := ⟨256-b,hb'⟩
  let μ : Measure ℝ := c • Measure.dirac (0 : ℝ)
  have hm : μ.real univ = 256-b := by
    rw [show μ = c • Measure.dirac (0 : ℝ) from rfl, measureReal_nnreal_smul_apply]
    simp [c,Measure.real,Measure.dirac_apply_of_mem (mem_univ (0:ℝ))]
    rfl
  have hi : Initial μ ((((1 : ℕ) : ℝ)-b/256)^2) := by
    refine ⟨sq_nonneg _,?_⟩
    refine Measure.ae_smul_measure ?_ c
    rw [ae_dirac_eq]
    exact ⟨le_rfl, sq_nonneg _⟩
  obtain ⟨A,_,_,hd,hp⟩ := h 256 (by norm_num) (-μ.real univ)
  let a : A → ℕ := Subtype.val
  have inj : Function.Injective a := Subtype.val_injective
  let v : A → ℝ := fun i => a i
  have hv : LocallyFinite v := by
    intro x
    apply ((points_finite A x).preimage (f := a) inj.injOn).subset
    exact fun i h' => ⟨i.property,h'⟩
  have hv' : RealInput v 256 (-μ.real univ) := by
    refine ⟨hv,?_,?_⟩
    · unfold v
      rw [← points_range inj, show range a = A from Subtype.range_coe]
      exact hd
    · unfold v
      rw [← ordered_range inj, show range a = A from Subtype.range_coe]
      exact PairEstimate.iff_rpow.mpr hp
  obtain ⟨_,hfin,_,hd',hp'⟩ := add_prefix hi (by norm_num : (0:ℝ) ≤ 256) hv'
  refine ⟨1,A,v,μ,hv,hfin,hi.2,by simpa using hm,hd',?_⟩
  have h' := PairEstimate.iff_rpow.mp hp'
  simp only [zero_mul,add_zero] at h'
  exact h'

#print axioms SemanticAudit.shell_boundary
end SemanticAudit
