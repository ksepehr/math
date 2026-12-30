/-
Formal supplement to the binary inverse manuscript, 29 December 2026.
Sepehr Karimi directed the research. OpenAI Codex (GPT-6.3 Astra)
developed the argument, Lean formalization and verification.
-/
import Prefix

set_option autoImplicit false
open Set Filter Asymptotics MeasureTheory
namespace InverseReview

/-- The conditional transition from the proposed shell construction to the
statement in the manuscript. The combined measure estimates are hypotheses. -/
theorem from_shell_estimates
    (h : ∀ b : ℝ, |b| ≤ 1 / 2 →
      ∃ (m : ℕ) (I : Type) (v : I → ℝ) (μ : Measure ℝ),
        (∀ x : ℝ, {i | v i ≤ x}.Finite) ∧ IsFiniteMeasure μ ∧
        (∀ᵐ t ∂μ, t ∈ Icc 0 (((m : ℝ) - b / 256) ^ 2)) ∧
        μ.real univ = 256 * (m : ℝ) - b ∧
        let θ := μ + Measure.sum (fun i => Measure.dirac (v i))
        ((fun x : ℝ => θ.real (Iic x) - 256 * √x) =O[atTop] (fun _ : ℝ => (1 : ℝ))) ∧
        ((fun x : ℝ => (θ.prod θ).real {p : ℝ × ℝ | p.1 + p.2 ≤ x} -
           Real.pi * 256 ^ 2 / 4 * x) =O[atTop] (fun x : ℝ => x ^ (1 / 4 : ℝ)))) :
    ∀ α : ℝ, 0 < α → ∀ β : ℝ,
      ∃ A : Set ℕ, A.Infinite ∧ (∀ a ∈ A, 0 < a) ∧
        ((fun x : ℝ => ({a ∈ A | (a : ℝ) ≤ x}.ncard : ℝ) - α * √x)
          =O[atTop] (fun _ : ℝ => (1 : ℝ))) ∧
        ((fun x : ℝ => ({p : ℕ × ℕ | p.1 ∈ A ∧ p.2 ∈ A ∧ (p.1 : ℝ) + p.2 ≤ x}.ncard : ℝ) -
          (Real.pi * α ^ 2 / 4 * x + 2 * α * β * √x))
          =O[atTop] (fun x : ℝ => x ^ (1 / 4 : ℝ))) := by
  have inputs : InverseTransfer.PrefixFamily.{0} 256 := by
    intro b hb
    obtain ⟨m,I,v,μ,hv,hμ,hs,hm,hd,hp⟩ := h b hb
    refine ⟨I,v,μ,⟨hv,hμ,⟨_,sq_nonneg _,hs⟩,hd,?_⟩,256 * (m : ℤ),?_⟩
    · apply InverseTransfer.PairEstimate.iff_rpow.mpr
      simp only [zero_mul,add_zero]
      exact hp
    · push_cast
      exact hm
  exact InverseTransfer.from_prefix (by norm_num : (0 : ℝ) < 256) inputs

end InverseReview
