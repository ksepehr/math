import Diagonal

/-!
# The active projector, with arbitrary masks

Research directed by Sepehr Karimi. Mathematical argument and Lean by OpenAI
Codex (GPT-6.3 Astra). After removing the large spectral band, the clipped
matrix agrees with the original one. The removed dimensions are charged using
the uniform size bound for the clipped eigenvalues.
-/

set_option autoImplicit false

noncomputable section
namespace Opposed
open Finset Matrix Module

variable {ι : Type} {m r w : ℕ}

section Projected

variable [Fintype ι] [DecidableEq ι]

theorem trace_lower_idempotent {H P : Mat ι} {B : ℝ} (hp : Pᵀ = P) (hp' : P * P = P)
    (h : ∀ x, -B * q 1 x ≤ q H x) : -B * trace P ≤ trace (H * P) := by
  have ht (K : Mat ι) : trace (K * P) = ∑ i, q K (P.col i) := by
    rw [← trace_columns, hp, trace_mul_cycle, hp', trace_mul_comm]
  have h₁ := ht 1
  rw [Matrix.one_mul] at h₁
  rw [h₁, ht H, Finset.mul_sum]
  exact sum_le_sum fun _ _ => h _

theorem projection_cost (W : Space ι) {H : Mat ι} {B : ℝ}
    (h : ∀ x, |q H x| ≤ B * q 1 x) :
    trace (H * proj W) ≤ trace H + B * codim W := by
  have hp : (1 - proj W)ᵀ = 1 - proj W := by rw [transpose_sub, transpose_one, proj_transpose]
  have hp' : (1 - proj W) * (1 - proj W) = 1 - proj W := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, proj_mul, sub_self, sub_zero]
  have ht := trace_lower_idempotent (H := H) (B := B) hp hp'
    (fun x => by rw [neg_mul]; exact (abs_le.mp (h x)).1)
  have hw : trace (1 - proj W) = (codim W : ℝ) := by
    rw [trace_sub, trace_one, proj_trace, sub_eq_iff_eq_add]
    have hh := codim_add W
    rw [finrank_euclideanSpace] at hh
    exact_mod_cast hh.symm
  rw [hw, Matrix.mul_sub, Matrix.mul_one, trace_sub] at ht
  linarith

/-- The matrix of a quadratic form restricted to a set of coordinates. -/
def mask (S : Finset ι) (H : Mat ι) : Mat S := H.submatrix Subtype.val Subtype.val

def embed (S : Finset ι) : Matrix ι S ℝ := shift Subtype.val

theorem mask_eq (S : Finset ι) (H : Mat ι) : mask S H = (embed S)ᵀ * H * embed S :=
  (pull_shift _ _ H).symm

omit [DecidableEq ι] in
theorem mask_trace (S : Finset ι) (H : Mat ι) :
    trace (mask S H) ≤ ∑ i, |H i i| := by
  have ht : trace (mask S H) = ∑ i ∈ S, H i i :=
    (sum_subtype S (fun _ => Iff.rfl) (fun i => H i i)).symm
  rw [ht]
  exact (sum_le_sum fun _ _ => le_abs_self _).trans
    (sum_le_univ_sum_of_nonneg fun _ => abs_nonneg _)

theorem mask_size (S : Finset ι) {V : Mat ι} {v : ι → ℝ} {B : ℝ} (hV : Vᵀ * V = 1)
    (hv : ∀ i, |v i| ≤ B) (x : S → ℝ) :
    |q (mask S (spectral V v)) x| ≤ B * q 1 x := by
  have hi : (embed S)ᵀ * embed S = 1 := isometry_shift Subtype.val_injective
  rw [mask_eq, ← q_rect]
  exact (q_spectral_bound hV hv _).trans (by rw [q_rect, Matrix.mul_one, hi])

/-- The prescribed active subspace intersected with the retained spectral band. -/
def keep (S : Finset ι) (V : Space S) (U : Mat ι) (T : Finset ι) : Space S :=
  V ⊓ (band U Tᶜ).comap (embed S).toEuclideanLin

theorem keep_cost (S : Finset ι) (V : Space S) {U : Mat ι} (hU : Uᵀ * U = 1) (T : Finset ι) :
    codim (keep S V U T) ≤ codim V + T.card := by
  have h := cost_pullback V (band U Tᶜ) (embed S).toEuclideanLin
  rw [band_codim_compl hU] at h
  have h₁ := codim_add V
  have h₂ := codim_add (keep S V U T)
  change finrank ℝ V ≤ finrank ℝ (keep S V U T) + T.card at h
  omega

theorem keep_agree (S : Finset ι) (V : Space S) {U : Mat ι} (hU : Uᵀ * U = 1)
    {T : Finset ι} {v : ι → ℝ} {L : ℝ} (h : ∀ i ∉ T, |v i| ≤ L) :
    mask S (spectral U v) * proj (keep S V U T) =
      mask S (spectral U (clip L ∘ v)) * proj (keep S V U T) := by
  apply Matrix.toEuclideanLin.injective
  ext1 x
  have hx := (proj_mem (keep S V U T) x).2
  have hv : ∀ i ∈ Tᶜ, v i = (clip L ∘ v) i :=
    fun i hi => (clip_agree (h i (mem_compl.mp hi))).symm
  have he := spectral_agree hU hv (Submodule.mem_comap.mp hx)
  rw [mask_eq, mask_eq]
  simp only [apply_product, he]

structure Active (S : Finset ι) (V : Space S) (r : ℕ) (C : Mat S) : Prop where
  psd : C.PosSemidef
  upper : ((1/32 : ℝ) • 1 - C).PosSemidef
  range : ∀ x : Vec S, C.toEuclideanLin x ∈ V
  tr : ((S.card : ℝ) - 2*r) / 32 ≤ trace C

theorem active_scaled (S : Finset ι) (V : Space S) {U : Mat ι} (hU : Uᵀ * U = 1)
    {T : Finset ι} (ht : T.card = r) (hd : codim V ≤ r) :
    Active S V r ((1/32 : ℝ) • proj (keep S V U T)) := by
  have hw : codim (keep S V U T) ≤ 2 * r := by
    have := keep_cost S V hU T
    omega
  refine ⟨(proj_psd _).smul (by norm_num), ?_, ?_, ?_⟩
  · rw [← smul_sub]
    exact (proj_le_one _).smul (by norm_num)
  · intro x
    rw [map_smul, LinearMap.smul_apply]
    exact V.smul_mem _ (proj_mem (keep S V U T) x).1
  · rw [trace_smul, smul_eq_mul, proj_trace]
    have he := codim_add (keep S V U T)
    rw [finrank_euclideanSpace, Fintype.card_coe] at he
    have h : (S.card : ℝ) ≤ 2 * r + (finrank ℝ (keep S V U T) : ℝ) := by
      exact_mod_cast (by omega : S.card ≤ 2*r + finrank ℝ (keep S V U T))
    linarith

end Projected

/-- Complete active cost bound with the same spectral data as the reserve. -/
theorem finite_active (S : Finset (Fin m)) (V : Space S) (hd : codim V ≤ r)
    {c : ℕ → ℝ} (hc : UnitMass c) {a : ℕ}
    {U : Mat (Fin m)} {v : Fin m → ℝ} (hU : Uᵀ * U = 1) (he : hankel m c a = spectral U v)
    {T : Finset (Fin m)} {L : ℝ} (ht : T.card = r) (hL : 0 ≤ L) (hr : 0 < r)
    (hin : ∀ i ∈ T, L ≤ |v i|) (hout : ∀ i ∉ T, |v i| ≤ L)
    (hw : m^2 ≤ w * r^2) (hw' : 0 < w) :
    ∃ C : Mat S, Active S V r C ∧
      trace (mask S (hankel m c a) * C) ≤ (6/32 : ℝ) * r * L + (70/32 : ℝ) * w := by
  obtain ⟨i, hi⟩ := card_pos.mp (ht.symm ▸ hr : 0 < T.card)
  have hL' := (hin i hi).trans (eig_le_one hU he (hankel_q hc _ _) i)
  let D := spectral U (clip L ∘ v)
  let W := keep S V U T
  have hcod : (codim W : ℝ) ≤ 2 * r := by
    have h := keep_cost S V hU T
    exact_mod_cast (show codim W ≤ 2*r by unfold W; omega)
  have hdiag : trace (mask S D) ≤ 2 * r * L + 70 * w :=
    (mask_trace S D).trans (clipped_diagonal hc hU he hL hL' hw hw')
  have hcost : trace (mask S D * proj W) ≤ trace (mask S D) + 2 * L * codim W :=
    projection_cost W (mask_size S hU (fun j => clip_bound hL (v j)))
  refine ⟨(1/32 : ℝ) • proj W, active_scaled S V hU ht hd, ?_⟩
  rw [Matrix.mul_smul, trace_smul, smul_eq_mul, he]
  unfold W
  rw [keep_agree S V hU hout]
  change 1 / 32 * trace (mask S D * proj W) ≤ _
  linarith [mul_le_mul_of_nonneg_left hcod hL]

end Opposed
