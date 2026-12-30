import Scaling
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
open Filter Topology MeasureTheory AddCircle

namespace PositiveForms.Frequency
noncomputable section

/-!
A bounded sequence with arbitrary uniform mean square approximations by
the finite rows of Section 5 must have vanishing mean square.

Research directed by Sepehr Karimi. Mathematics, Lean and drafting by
OpenAI Codex (GPT-6.3 Astra).
-/

theorem phase_distance (s t : ℝ) : ‖phase s - phase t‖ ≤ |s - t| := by
  have e : phase s - phase t =
      phase t * (Complex.exp (Complex.I * ((s-t:ℝ) : ℂ)) - 1) := by
    rw [mul_sub, mul_one]
    unfold phase
    rw [← Complex.exp_add, Complex.ofReal_sub]
    congr 2
    ring
  rw [e, norm_mul, phase, Complex.norm_exp_ofReal_mul_I, one_mul, ← Real.norm_eq_abs]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le

variable {Z Y : Torus → ℝ} {A δ : ℝ}

theorem l1_approx (hz : Continuous Z) (hy : Continuous Y) (hδ : 0 ≤ δ)
    (he : energy2 (Y-Z) ≤ δ^2) : (∫ z, |Y z-Z z| ∂μ) ≤ δ := by
  simpa using (continuous_abs (hy.sub hz)).trans
    ((Real.sqrt_le_sqrt he).trans_eq (Real.sqrt_sq hδ))

theorem torusCF_distance (hz : Continuous Z) (hy : Continuous Y) (hδ : 0 ≤ δ)
    (he : energy2 (Y-Z) ≤ δ^2) (t : ℝ) :
    ‖torusCF Y t - torusCF Z t‖ ≤ |t| * δ := by
  have cY : Continuous fun z => phase (t * Y z) := by unfold phase; fun_prop
  have cZ : Continuous fun z => phase (t * Z z) := by unfold phase; fun_prop
  rw [torusCF, torusCF, ← integral_sub (continuous_L1 cY) (continuous_L1 cZ)]
  refine (norm_integral_le_integral_norm _).trans ?_
  refine (integral_mono (continuous_L1 (cY.sub cZ).norm)
    (continuous_L1 (continuous_const (y := |t|) |>.mul (hy.sub hz).abs)) ?_).trans ?_
  · intro z
    simpa only [Pi.sub_apply, Pi.mul_apply, ← mul_sub, abs_mul] using phase_distance (t*Y z) (t*Z z)
  · simp only [Pi.mul_apply, Pi.sub_apply, integral_const_mul]
    exact mul_le_mul_of_nonneg_left (l1_approx hz hy hδ he) (abs_nonneg _)

theorem energy_distance (hz : Continuous Z) (hy : Continuous Y) (hδ : 0 ≤ δ)
    (ha : 0 ≤ A) (hb : ∀ z, |Z z| ≤ A) (he : energy2 (Y-Z) ≤ δ^2) :
    |energy2 Y - energy2 Z| ≤ δ^2 + 2*A*δ := by
  have cc : Continuous (fun z => (Y z-Z z)^2) := by fun_prop
  have ca : Continuous (fun z => 2*A*|Y z-Z z|) := by fun_prop
  have cy : Continuous (fun z => Y z^2) := by fun_prop
  have cz : Continuous (fun z => Z z^2) := by fun_prop
  rw [energy2, energy2, ← Real.norm_eq_abs, ← integral_sub (continuous_L1 cy) (continuous_L1 cz)]
  refine (norm_integral_le_integral_norm _).trans ?_
  refine (integral_mono (continuous_L1 (cy.sub cz).norm)
    (continuous_L1 (cc.add ca)) ?_).trans ?_
  · intro z
    change ‖Y z^2-Z z^2‖ ≤ (Y z-Z z)^2 + 2*A*|Y z-Z z|
    rw [Real.norm_eq_abs, show Y z^2-Z z^2 =
      (Y z-Z z)^2 + 2*Z z*(Y z-Z z) from by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_of_nonneg (sq_nonneg _), abs_mul, abs_mul, abs_of_pos zero_lt_two]
    exact add_le_add_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hb z) zero_le_two) (abs_nonneg _)) _
  · simp only [Pi.add_apply]
    rw [integral_add (continuous_L1 cc) (continuous_L1 ca), integral_const_mul]
    exact add_le_add he (mul_le_mul_of_nonneg_left (l1_approx hz hy hδ he) (by positivity))

/-- For each accuracy there is one finite list count, prime, ratio and
coefficient budget. For all sufficiently late sequence indices we can use
a square length at least as large as any fixed lower threshold.
The support and frequencies are permitted to change. -/
def RowApprox (F : ℕ → Torus → ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ (p x y d : ℕ) (K : ℝ),
    p.Prime ∧ 2*y < x ∧ 0 < y ∧ p.Coprime x ∧ p.Coprime y ∧ 0 ≤ K ∧
    ∀ M : ℕ, ∀ᶠ i in atTop, ∃ (n : ℕ) (_ : M ≤ n)
      (R : ℕ → Fin d → Family p x y (n^2-1) (K/(n:ℝ)^2)) (u : Torus → ℕ → ℝ),
      Represents R u ∧ energy2 (arraySum u (n^2) - F i) ≤ δ^2

theorem RowApprox.near_normal {F : ℕ → Torus → ℝ} (h : RowApprox F)
    (t : ℝ) {ε : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    ∀ᶠ i in atTop, ∃ Y : Torus → ℝ, Continuous Y ∧ energy2 (Y - F i) ≤ δ^2 ∧
      ‖torusCF Y t - normalCF (energy2 Y) t‖ < ε := by
  obtain ⟨p,x,y,d,K,hp,hxy,hy0,hx,hy,_,ha⟩ := h δ hδ
  obtain ⟨M,hM⟩ := eventually_atTop.1
    ((reduced_tends (liftCost p x y) ((d:ℝ)^2) (|t| * K)).eventually (gt_mem_nhds hε))
  filter_upwards [ha (max 1 M)] with i hi
  obtain ⟨n,hn,R,u,hu,he⟩ := hi
  obtain ⟨hn₁, hn₂⟩ := max_le_iff.mp hn
  refine ⟨arraySum u (n^2), ?_, he, (scaled_normal hu t hn₁ hp hxy hy0 hx hy).trans_lt (hM n hn₂)⟩
  unfold arraySum
  exact continuous_finsetSum _ fun k _ => hu.cont k

theorem RowApprox.tendsto_cf {F : ℕ → Torus → ℝ} (h : RowApprox F)
    (hc : ∀ i, Continuous (F i)) (ha : 0 ≤ A) (hb : ∀ i z, |F i z| ≤ A)
    {v : ℝ} (he : Tendsto (fun i => energy2 (F i)) atTop (𝓝 v)) (t : ℝ) :
    Tendsto (fun i => torusCF (F i) t) atTop (𝓝 (normalCF v t)) := by
  refine Metric.tendsto_nhds.mpr ?_
  intro ε hε
  have h₃ : 0 < ε / 3 := by positivity
  have cn : Continuous (fun u => normalCF u t) := by unfold normalCF; fun_prop
  obtain ⟨η,hη,hηv⟩ := Metric.continuousAt_iff.mp (cn.continuousAt (x := v)) (ε/3) h₃
  have cs : Continuous (fun r : ℝ => r^2+2*A*r) := by fun_prop
  have cl : Continuous (fun r : ℝ => |t| * r) := by fun_prop
  have small : ∀ᶠ r : ℝ in 𝓝[>] 0, r^2+2*A*r < η/2 :=
    (cs.continuousWithinAt).eventually (gt_mem_nhds (by simpa using half_pos hη))
  have little : ∀ᶠ r : ℝ in 𝓝[>] 0, |t| * r < ε/3 :=
    (cl.continuousWithinAt).eventually (gt_mem_nhds (by simpa using h₃))
  obtain ⟨r,hr₁,hr₂,hr₀⟩ := (small.and (little.and self_mem_nhdsWithin)).exists
  have hr : 0 < r := hr₀
  filter_upwards [h.near_normal t h₃ hr, Metric.tendsto_nhds.mp he _ (half_pos hη)]
    with i hi hei
  obtain ⟨f,hf,hed,hfd⟩ := hi
  have hvf : dist (energy2 f) v < η := by
    refine (dist_triangle _ (energy2 (F i)) _).trans_lt ?_
    rw [Real.dist_eq]
    exact (add_lt_add ((energy_distance (hc i) hf hr.le ha (hb i) hed).trans_lt hr₁) hei).trans_eq
      (add_halves _)
  have h1 : dist (torusCF (F i) t) (torusCF f t) < ε/3 := by
    rw [dist_comm, dist_eq_norm]
    exact (torusCF_distance (hc i) hf hr.le hed t).trans_lt hr₂
  have h2 : dist (torusCF f t) (normalCF (energy2 f) t) < ε/3 := by
    rw [dist_eq_norm]; exact hfd
  have h3 := hηv hvf
  refine (dist_triangle _ (torusCF f t) _).trans_lt ?_
  refine (add_le_add le_rfl (dist_triangle _ (normalCF (energy2 f) t) _)).trans_lt ?_
  exact (add_lt_add h1 (add_lt_add h2 h3)).trans_eq (by ring)

theorem RowApprox.subsequence {F : ℕ → Torus → ℝ} (h : RowApprox F)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) : RowApprox (F ∘ φ) := by
  intro r hr
  obtain ⟨p,x,y,d,K,hp,hxy,hy0,hx,hy,hk,hv⟩ := h r hr
  exact ⟨p,x,y,d,K,hp,hxy,hy0,hx,hy,hk,fun M => hφ.tendsto_atTop.eventually (hv M)⟩

/-- The analytic contradiction in Section 5. Both signs, all list overlaps
and variable list frequencies are allowed within the row hypotheses.
This statement does not assume a variance limit. -/
theorem bounded_row_energy {F : ℕ → Torus → ℝ} (hc : ∀ i, Continuous (F i))
    (ha : 0 ≤ A) (hb : ∀ i z, |F i z| ≤ A) (h : RowApprox F) :
    Tendsto (fun i => energy2 (F i)) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.2 ?_
  intro ε hε
  by_contra bad
  have many : ∃ᶠ i in atTop, energy2 (F i) ∈ Set.Icc ε (A^2) := by
    apply (not_eventually.1 bad).mono
    intro i hi
    have hpos : 0 ≤ energy2 (F i) := integral_nonneg fun _ => sq_nonneg _
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hpos] at hi
    refine ⟨le_of_not_gt hi, ?_⟩
    have h2 : (∫ z, F i z ^ 2 ∂μ) ≤ ∫ _ : Torus, A^2 ∂μ := by
      refine integral_mono (continuous_L1 (by fun_prop)) (integrable_const _) ?_
      intro z
      exact sq_le_sq.mpr ((hb i z).trans (le_abs_self A))
    simpa [energy2] using h2
  obtain ⟨v,hv,φ,hφ,hL⟩ := isCompact_Icc.tendsto_subseq'
    (x := fun i => energy2 (F i)) many
  have hh := h.subsequence hφ
  exact bounded_law (F ∘ φ) (fun i => hc (φ i))
    (fun i z => (le_abs_self _).trans (hb (φ i) z)) (hε.trans_le hv.1)
    (hh.tendsto_cf (fun i => hc (φ i)) ha (fun i => hb (φ i)) hL)

end
end PositiveForms.Frequency

