/-
Research directed by Sepehr Karimi.
Mathematical argument and Lean implementation by OpenAI Codex (GPT-6.3 Astra).
29 December 2026 UTC.
-/
import Cutoff
import Mathlib.Data.Nat.Pairing
import Mathlib.Topology.MetricSpace.HausdorffDimension

open Set Filter Metric MeasureTheory Measure
open scoped ENNReal NNReal Topology
noncomputable section
namespace PrefixMaximum

/-- Positive slopes at which a given set has arbitrarily good late prefixes. -/
def slopes (A : Set ℕ) : Set ℝ :=
  {c | 0 < c ∧ ∀ ε : ℝ, 0 < ε → ∃ᶠ n : ℕ in atTop, Good A c ε n}

/-- Extension with a different prescribed slope at every step. -/
theorem RealConfigurations.schedule (h : RealConfigurations) (c : ℕ → ℝ)
    (hc : ∀ n, 0 < c n) {A : Set ℕ} {M : ℕ} (ha : IsPrefix A M) :
    ∃ S : Set ℕ, S.Infinite ∧ (∀ i ∈ S, 0 < i) ∧ (∀ i ≤ M, i ∈ S ↔ i ∈ A) ∧
      ∀ j : ℕ, ∃ N : ℕ, j < N ∧ Good S (c j) (1 / ((j:ℝ)+1)) N := by
  let X := {p : Set ℕ × ℕ // IsPrefix p.1 p.2}
  have H (j : ℕ) (p : X) :
      ∃ q : X, Extends p.val.1 p.val.2 q.val.1 q.val.2 ∧
        Good q.val.1 (c j) (1 / ((j:ℝ)+1)) q.val.2 := by
    obtain ⟨N,B,hB,hG⟩ := (h.dilate (hc j)).extend (hc j) p.property
      (ε := 1 / ((j:ℝ)+1)) (by positivity)
    exact ⟨⟨(B,N),hB.1⟩,hB,hG⟩
  choose nextPair hnext using H
  let init : X := ⟨(A,M),ha⟩
  let b : ℕ → X := Nat.rec init nextPair
  let C := fun j ↦ (b j).val.1
  let N := fun j ↦ (b j).val.2
  obtain ⟨hi,hp,hle,he⟩ := prefix_union (B := C) (L := N) (fun j ↦ (b j).property)
    (fun j ↦ (hnext j (b j)).1)
  refine ⟨⋃ j, C j, hi, hp, he 0, fun j ↦ ⟨N (j+1), hle (j+1), ?_⟩⟩
  intro x hx hx'
  rw [ordered_agree (he (j+1)) hx']
  exact (hnext j (b j)).2 x hx hx'

/-- One set works simultaneously on any given countable nonempty list. -/
theorem RealConfigurations.countable_slopes (h : RealConfigurations) {D : Set ℝ}
    (hd : D.Countable) (hn : D.Nonempty) (hp : D ⊆ Ioi 0)
    {A : Set ℕ} {M : ℕ} (ha : IsPrefix A M) :
    ∃ S : Set ℕ, S.Infinite ∧ (∀ i ∈ S, 0 < i) ∧
      (∀ i ≤ M, i ∈ S ↔ i ∈ A) ∧ D ⊆ slopes S := by
  obtain ⟨f,rfl⟩ := hd.exists_eq_range hn
  obtain ⟨S,hi,hs,he,hS⟩ := h.schedule (fun n ↦ f n.unpair.1)
    (fun _ ↦ hp (mem_range_self _)) ha
  refine ⟨S,hi,hs,he,?_⟩
  rintro c ⟨i,rfl⟩
  refine ⟨hp (mem_range_self _),fun ε hε ↦ frequently_atTop.mpr ?_⟩
  intro K
  obtain ⟨m,hm⟩ := exists_nat_ge (1 / ε)
  let j := Nat.pair i (max K m)
  obtain ⟨N,hN,hG⟩ := hS j
  have hj : max K m ≤ j := Nat.right_le_pair _ _
  have hj' : (m:ℝ) ≤ j := Nat.cast_le.mpr ((le_max_right _ _).trans hj)
  have heps : 1 / ((j:ℝ)+1) ≤ ε := by
    rw [div_le_iff₀ (by positivity)]
    linarith [(div_le_iff₀ hε).mp hm, mul_le_mul_of_nonneg_right hj' hε.le]
  have hj₁ : j.unpair.1 = i := by simp [j]
  rw [hj₁] at hG
  refine ⟨N, ((le_max_left _ _).trans hj).trans hN.le, fun x hx hx' ↦ ?_⟩
  exact (hG x hx hx').trans (mul_le_mul_of_nonneg_right heps (Real.sqrt_nonneg _))


/-- The strictly smaller error constant leaves room for changing the slope. -/
def openSlopes (A : Set ℕ) (j : ℕ) : Set ℝ :=
  {c | ∃ n : ℕ, j < n ∧ ∃ e : ℝ, e < 1/((j:ℝ)+1) ∧ Good A c e n}

theorem openSlopes_isOpen (A : Set ℕ) (j : ℕ) : IsOpen (openSlopes A j) := by
  rw [Metric.isOpen_iff]
  rintro c ⟨n,hn,e,he,h⟩
  have hn₀ : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  let u := ((1/((j:ℝ)+1)) - e) / 2
  have hu : 0 < u := by unfold u; linarith
  have hq : 0 < quarter n := by unfold quarter; positivity
  refine ⟨(u * quarter n) / n, by positivity, ?_⟩
  intro b hb
  rw [mem_ball, Real.dist_eq, lt_div_iff₀ hn₀] at hb
  refine ⟨n,hn,e+u,by unfold u; linarith,?_⟩
  intro x hx hx'
  have ha : |(b - c)*x| ≤ u * quarter n := by
    rw [abs_mul, abs_of_nonneg hx]
    exact (mul_le_mul_of_nonneg_left hx' (abs_nonneg _)).trans hb.le
  rw [show ordered A x - b*x = (ordered A x - c*x) - (b-c)*x by ring, add_mul]
  exact (abs_sub _ _).trans (add_le_add (h _ hx hx') ha)

theorem slopes_isGδ (A : Set ℕ) : IsGδ (slopes A) := by
  have heq : slopes A = Ioi 0 ∩ ⋂ j : ℕ, openSlopes A j := by
    ext c
    constructor
    · rintro ⟨hp,hc⟩
      refine ⟨hp,mem_iInter.mpr fun j ↦ ?_⟩
      obtain ⟨n,hn,hg⟩ := frequently_atTop.mp (hc (1/((j:ℝ)+1)/2) (by positivity)) (j+1)
      exact ⟨n,hn,_,half_lt_self (by positivity),hg⟩
    · rintro ⟨hp,hc⟩
      refine ⟨hp,fun ε hε ↦ frequently_atTop.mpr fun K ↦ ?_⟩
      obtain ⟨m,hm⟩ := exists_nat_ge (1/ε)
      let j := max K m
      obtain ⟨n,hn,e,he,hg⟩ := mem_iInter.mp hc j
      have hj : (m:ℝ) ≤ j := Nat.cast_le.mpr (le_max_right _ _)
      have he' : 1 / ((j:ℝ)+1) ≤ ε := by
        rw [div_le_iff₀ (by positivity)]
        linarith [(div_le_iff₀ hε).mp hm, mul_le_mul_of_nonneg_right hj hε.le]
      refine ⟨n, (le_max_left _ _).trans hn.le, fun x hx hx' ↦ ?_⟩
      exact (hg x hx hx').trans
        (mul_le_mul_of_nonneg_right (he.le.trans he') (Real.sqrt_nonneg _))
  rw [heq]
  exact isOpen_Ioi.isGδ.inter (IsGδ.iInter fun i ↦ (openSlopes_isOpen A i).isGδ)

/-- The same S can realize all slopes in an arbitrary countable prescription
and have its successful slopes dense in the entire positive half-line. -/
theorem RealConfigurations.dense_slopes (h : RealConfigurations) {D : Set ℝ}
    (hd : D.Countable) (hp : D ⊆ Ioi 0) {A : Set ℕ} {M : ℕ} (ha : IsPrefix A M) :
    ∃ S : Set ℕ, S.Infinite ∧ (∀ i ∈ S, 0 < i) ∧ (∀ i ≤ M, i ∈ S ↔ i ∈ A) ∧
      D ⊆ slopes S ∧ IsGδ (slopes S) ∧ Ioi 0 ⊆ closure (slopes S) := by
  let U := range ((↑) : ℚ → ℝ) ∩ Ioi 0
  have hu : U.Countable := (countable_range _).mono inter_subset_left
  have hn : (D ∪ U).Nonempty := ⟨1,Or.inr ⟨⟨1,by norm_num⟩,show (0:ℝ) < 1 by norm_num⟩⟩
  obtain ⟨S,hi,hs,he,hS⟩ := h.countable_slopes (hd.union hu) hn
    (union_subset hp inter_subset_right) ha
  refine ⟨S, hi, hs, he, subset_union_left.trans hS, slopes_isGδ _, ?_⟩
  intro c hc
  refine Metric.mem_closure_iff.mpr fun ε hε ↦ ?_
  obtain ⟨q,hq,hq'⟩ := exists_rat_btwn (show c < c+ε by linarith)
  refine ⟨q,hS (Or.inr ⟨mem_range_self q,lt_trans hc hq⟩),?_⟩
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- Doubly exponential index grouping all cutoffs in [M², M⁴]. -/
def scaleM (k : ℕ) : ℕ := 2 ^ (2 ^ k : ℕ)

theorem scaleM_next (k : ℕ) : scaleM (k+1) = scaleM k ^ 2 := by
  unfold scaleM
  rw [pow_succ 2 k, pow_mul]

theorem scaleM_pos (k : ℕ) : 0 < scaleM k := by unfold scaleM; positivity

theorem scaleM_large (k : ℕ) : k < scaleM k :=
  Nat.lt_two_pow_self.trans (Nat.lt_two_pow_self (n := 2^k))

theorem scaleM_bracket (j n : ℕ) (hn : scaleM j ^ 2 ≤ n) :
    ∃ k : ℕ, j ≤ k ∧ scaleM k ^ 2 ≤ n ∧ n < scaleM k ^ 4 := by
  have hh : ∃ k : ℕ, j ≤ k ∧ n < scaleM k ^ 4 := by
    refine ⟨max j n,le_max_left _ _, (lt_of_le_of_lt (le_max_right _ _) (scaleM_large _)).trans_le
      (Nat.le_self_pow (by decide) _)⟩
  let k := Nat.find hh
  have hk : j ≤ k ∧ n < scaleM k ^ 4 := Nat.find_spec hh
  refine ⟨k,hk.1,?_,hk.2⟩
  by_cases hj : j = k
  · exact hj ▸ hn
  have hp : j ≤ k-1 := by omega
  have hlo : ¬ (j ≤ k-1 ∧ n < scaleM (k-1) ^ 4) :=
    Nat.find_min hh (show k-1 < k by omega)
  have hl : scaleM (k-1) ^ 4 ≤ n := le_of_not_gt fun h₁ ↦ hlo ⟨hp,h₁⟩
  have hsq : scaleM k = scaleM (k-1)^2 := by
    simpa [Nat.sub_add_cancel (show 1 ≤ k by omega)] using scaleM_next (k-1)
  rw [hsq, ← pow_mul]
  exact hl

/-- One point measurement at M² controls the whole slope window, even
though the cutoff certifying each slope can be different. -/
def slopeWindow (S : Set ℕ) (k : ℕ) : Set ℝ :=
  {c | |ordered S ((scaleM k:ℝ)^2) - c*(scaleM k:ℝ)^2| ≤ (scaleM k:ℝ)}

theorem slopes_cover (S : Set ℕ) (j : ℕ) :
    slopes S ⊆ ⋃ i : ℕ, slopeWindow S (j+i) := by
  rintro c ⟨_, hc⟩
  obtain ⟨n,hn,hg⟩ := frequently_atTop.mp (hc 1 one_pos) (scaleM j ^ 2)
  obtain ⟨k,hk,hlo,hhi⟩ := scaleM_bracket j n hn
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le hk
  refine mem_iUnion.mpr ⟨i, ?_⟩
  have hp : 0 < (scaleM (j+i):ℝ) := by exact_mod_cast scaleM_pos (j+i)
  have hq : quarter n ≤ (scaleM (j+i):ℝ) := by
    rw [quarter, Real.sqrt_le_iff, Real.sqrt_le_iff]
    refine ⟨hp.le, by positivity, ?_⟩
    rw [← pow_mul]
    exact_mod_cast hhi.le
  exact (hg _ (sq_nonneg _) (by exact_mod_cast hlo)).trans (by simpa)

/-- The diameter estimate is unconditional and the exponent itself grows
exponentially. It also gives summable coverings in every logarithmic gauge. -/
theorem slopeWindow_ediam (S : Set ℕ) (k : ℕ) :
    ediam (slopeWindow S k) ≤ ENNReal.ofReal (2 / (scaleM k:ℝ)) := by
  apply Metric.ediam_le
  intro x hx y hy
  rw [edist_dist, Real.dist_eq]
  apply ENNReal.ofReal_le_ofReal
  let a := (scaleM k:ℝ)
  have ha : 0 < a := Nat.cast_pos.mpr (scaleM_pos k)
  change |ordered S (a^2) - x*a^2| ≤ a at hx
  change |ordered S (a^2) - y*a^2| ≤ a at hy
  rw [le_div_iff₀ ha]
  apply le_of_mul_le_mul_right _ ha
  rcases abs_le.mp hx with ⟨hx₁,hx₂⟩
  rcases abs_le.mp hy with ⟨hy₁,hy₂⟩
  rcases le_total x y with h | h
  · rw [abs_of_nonpos (sub_nonpos.mpr h)]
    change -(x-y)*a*a ≤ 2*a
    linarith
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    change (x-y)*a*a ≤ 2*a
    linarith

theorem slopeWindow_geometric (S : Set ℕ) (k : ℕ) :
    ediam (slopeWindow S k) ≤ ENNReal.ofReal (1/2) ^ k := by
  refine (slopeWindow_ediam S k).trans ?_
  rw [← ENNReal.ofReal_pow (by norm_num : (0:ℝ) ≤ 1/2), one_div_pow]
  apply ENNReal.ofReal_le_ofReal
  rw [div_le_div_iff₀ (Nat.cast_pos.mpr (scaleM_pos k)) (by positivity), one_mul, mul_comm,
    ← pow_succ]
  exact_mod_cast Nat.pow_le_pow_right (show 0 < 2 by decide) (show k+1 ≤ 2^k from Nat.lt_two_pow_self)

/-- For every fixed set, all its successful positive slopes together have
Hausdorff dimension zero. No finite configuration hypothesis is used. -/
theorem dimH_slopes (S : Set ℕ) : dimH (slopes S) = 0 := by
  let r := ENNReal.ofReal (1/2)
  have hr : r < 1 := ENNReal.ofReal_lt_one.mpr (by norm_num)
  have ht : Tendsto (fun n : ℕ ↦ r ^ n) atTop (𝓝 0) :=
    ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hr
  have hdiam (j i : ℕ) : ediam (slopeWindow S (j+i)) ≤ r^j := by
    refine (slopeWindow_geometric _ _).trans ?_
    change r^(j+i) ≤ r^j
    rw [pow_add]
    exact mul_le_of_le_one_right bot_le (pow_le_one₀ bot_le hr.le)
  refine le_antisymm (dimH_le fun d hd ↦ ?_) bot_le
  by_cases h₀ : d = 0
  · simp [h₀]
  have hpos : 0 < (d:ℝ) := NNReal.coe_pos.mpr (pos_of_ne_zero h₀)
  have hlt : r ^ (d:ℝ) < 1 :=
    (ENNReal.rpow_lt_rpow hr hpos).trans_eq (ENNReal.one_rpow _)
  have hbound := hausdorffMeasure_le_liminf_tsum (ι := fun _ : ℕ ↦ ℕ)
    (d:ℝ) (slopes S) (fun j : ℕ ↦ r^j) ht (fun j i ↦ slopeWindow S (j+i))
    (Eventually.of_forall hdiam) (Eventually.of_forall (slopes_cover S))
  have hu (j : ℕ) :
      (∑' i : ℕ, ediam (slopeWindow S (j+i)) ^ (d:ℝ)) ≤ (1-r^(d:ℝ))⁻¹ := by
    rw [← ENNReal.tsum_geometric]
    refine ENNReal.tsum_le_tsum fun i ↦ ?_
    rw [← ENNReal.rpow_mul_natCast, mul_comm, ENNReal.rpow_natCast_mul]
    exact ENNReal.rpow_le_rpow (by rw [add_comm]; exact hdiam i j) hpos.le
  have hu' : μH[(d:ℝ)] (slopes S) ≤ (1-r^(d:ℝ))⁻¹ :=
    hbound.trans (liminf_le_of_frequently_le (Eventually.of_forall hu).frequently)
  have hfinite : (1-r^(d:ℝ))⁻¹ < ⊤ := ENNReal.inv_lt_top.mpr (tsub_pos_of_lt hlt)
  exact False.elim ((hu'.trans_lt hfinite).ne hd)

/-- A single slope witness is equivalent to this simultaneous prescription
for arbitrary countable lists and arbitrary finite prefixes. -/
theorem full_slope_characterization :
    (∃ c : ℝ, 0 < c ∧ SmallPrefixes c) ↔
      ∀ D : Set ℝ, D.Countable → D ⊆ Ioi 0 →
        ∀ (A : Set ℕ) (M : ℕ), IsPrefix A M →
          ∃ S : Set ℕ, S.Infinite ∧ (∀ i ∈ S, 0 < i) ∧ (∀ i ≤ M, i ∈ S ↔ i ∈ A) ∧
            D ⊆ slopes S ∧ IsGδ (slopes S) ∧ Ioi 0 ⊆ closure (slopes S) ∧
            dimH (slopes S) = 0 := by
  constructor
  · rintro ⟨c,hc,h⟩ D hd hp A M ha
    obtain ⟨S,hi,hs,he,hD,hG,hc'⟩ := ((equivalence hc).mpr h).dense_slopes hd hp ha
    exact ⟨S,hi,hs,he,hD,hG,hc',dimH_slopes S⟩
  · intro h
    have hp : ({1} : Set ℝ) ⊆ Ioi 0 := singleton_subset_iff.mpr (show (0:ℝ) < 1 by norm_num)
    obtain ⟨S,hi,hs,_,hD,_⟩ := h {1} (countable_singleton _) hp ∅ 0 (fun _ hi ↦ hi.elim)
    exact ⟨1,one_pos,S,hi,hs,(hD (mem_singleton _)).2⟩

end PrefixMaximum
