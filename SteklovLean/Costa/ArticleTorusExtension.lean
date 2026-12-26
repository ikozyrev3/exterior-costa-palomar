module

public import SteklovLean.Costa.ArticleCharacterL2
public import SteklovLean.Costa.ArticleRadialMass
public import SteklovLean.Costa.MeridianFlowEquivariance
public import SteklovLean.TotallyBoundedByRestrictions

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open MeasureTheory Set Filter
open scoped NNReal Topology

variable (s : ℝ)
local notation "D" => costaPhysicalHoleDomain s
local notation "μ" => costaTorusHaarProbability
local notation "ν" => costaPhysicalHoleFlatAreaMeasure s
local notation "X" => CostaPhysicalHoleCarrier s

lemma emb : MeasurableEmbedding (fun q : X => q.val) :=
  MeasurableEmbedding.subtype_coe (costaPhysicalHoleDomain_isClosed s).measurableSet

def extVal (u : Lp ℝ 2 ν) : CostaParameterTorus → ℝ :=
  Set.indicator D (Function.extend (fun q : X => q.val) u 0)

lemma ext_inside (u : Lp ℝ 2 ν) (q : X) : extVal s u q.val = u q := by
  unfold extVal
  rw [indicator_of_mem q.property]
  exact Subtype.val_injective.extend_apply _ _ q

lemma ext_mem (u : Lp ℝ 2 ν) : MemLp (extVal s u) 2 μ := by
  unfold extVal
  rw [memLp_indicator_iff_restrict (costaPhysicalHoleDomain_isClosed s).measurableSet.nullMeasurableSet,
    ← costaPhysicalHoleFlatAreaMeasure_map_subtypeVal,(emb s).memLp_map_measure_iff]
  simpa only [Function.comp_def,Subtype.val_injective.extend_apply] using Lp.memLp u

def Z (u : Lp ℝ 2 ν) : CostaTorusHaarL2 := (ext_mem s u).toLp _

lemma ext_ae {p : CostaParameterTorus → Prop}
    (hi : ∀ᵐ q ∂ν, p q.val) (ho : ∀ q ∉ D, p q) : ∀ᵐ q ∂μ, p q := by
  apply ae_of_ae_restrict_of_ae_restrict_compl D
  · rw [← costaPhysicalHoleFlatAreaMeasure_map_subtypeVal,(emb s).ae_map_iff]
    exact hi
  filter_upwards [ae_restrict_mem (costaPhysicalHoleDomain_isClosed s).measurableSet.compl]
    with q hq using ho q hq

lemma ext_out (u : Lp ℝ 2 ν) (q) (hq : q ∉ D) : extVal s u q = 0 :=
  indicator_of_notMem hq _

/-- Isometric zero extension from the physical carrier into the fixed torus. -/
def costaPhysicalHoleZeroExtension : Lp ℝ 2 ν →ₗᵢ[ℝ] CostaTorusHaarL2 where
  toFun := Z s
  map_add' u v := by
    apply Lp.ext
    have he : ∀ᵐ q ∂μ, extVal s (u+v) q = extVal s u q + extVal s v q := by
      apply ext_ae s
      · filter_upwards [Lp.coeFn_add u v] with q hq
        simp only [ext_inside,hq,Pi.add_apply]
      intro q hq
      simp only [ext_out s _ q hq,add_zero]
    filter_upwards [he,(ext_mem s (u+v)).coeFn_toLp,(ext_mem s u).coeFn_toLp,
      (ext_mem s v).coeFn_toLp,Lp.coeFn_add (Z s u) (Z s v)] with q h h1 h2 h3 h4
    exact h1.trans (h.trans ((congrArg₂ (· + ·) h2 h3).symm.trans h4.symm))
  map_smul' c u := by
    apply Lp.ext
    have he : ∀ᵐ q ∂μ, extVal s (c • u) q = c • extVal s u q := by
      apply ext_ae s
      · filter_upwards [Lp.coeFn_smul c u] with q hq
        simp only [ext_inside,hq,Pi.smul_apply]
      intro q hq
      simp only [ext_out s _ q hq,smul_zero]
    filter_upwards [he,(ext_mem s (c • u)).coeFn_toLp,(ext_mem s u).coeFn_toLp,
      Lp.coeFn_smul c (Z s u)] with q h h1 h2 h3
    exact h1.trans (h.trans ((congrArg (c • ·) h2).symm.trans h3.symm))
  norm_map' u := by
    change ‖Z s u‖ = ‖u‖
    unfold Z
    rw [Lp.norm_toLp,Lp.norm_def]
    unfold extVal
    rw [eLpNorm_indicator_eq_eLpNorm_restrict (costaPhysicalHoleDomain_isClosed s).measurableSet.nullMeasurableSet,
      ← costaPhysicalHoleFlatAreaMeasure_map_subtypeVal,(emb s).eLpNorm_map_measure]
    simp only [Function.comp_def,Subtype.val_injective.extend_apply]

theorem costaPhysicalHoleZeroExtension_inside (u : Lp ℝ 2 ν) :
    ∀ᵐ q ∂ν, costaPhysicalHoleZeroExtension s u q.val = u q := by
  have h := ae_restrict_of_ae (s := D) (ext_mem s u).coeFn_toLp
  rw [← costaPhysicalHoleFlatAreaMeasure_map_subtypeVal,(emb s).ae_map_iff] at h
  filter_upwards [h] with q hq using hq.trans (ext_inside s u q)

theorem costaPhysicalHoleZeroExtension_outside (u : Lp ℝ 2 ν) :
    ∀ᵐ q ∂μ, q ∉ D → costaPhysicalHoleZeroExtension s u q = 0 := by
  filter_upwards [(ext_mem s u).coeFn_toLp] with q hq
  exact fun h => hq.trans (ext_out s u q h)

theorem costaPhysicalHoleZeroExtension_mass (u : Lp ℝ 2 ν)
    (A : Set CostaParameterTorus) (hA : MeasurableSet A) :
    (∫ q in A, (costaPhysicalHoleZeroExtension s u q)^2 ∂μ) =
      ∫ q in (fun x : X => x.val) ⁻¹' A, (u q)^2 ∂ν := by
  let F := A.indicator (fun q => (costaPhysicalHoleZeroExtension s u q)^2)
  rw [← integral_indicator hA,← integral_indicator (hA.preimage (emb s).measurable)]
  have he : (∫ q, F q ∂μ) = ∫ q in D, F q ∂μ := by
    rw [← integral_indicator (costaPhysicalHoleDomain_isClosed s).measurableSet]
    apply integral_congr_ae
    filter_upwards [costaPhysicalHoleZeroExtension_outside s u] with q hq
    by_cases h : q ∈ D
    · rw [indicator_of_mem h]
    rw [indicator_of_notMem h]
    by_cases ha : q ∈ A <;> simp [F,ha,hq h]
  refine he.trans ?_
  rw [← costaPhysicalHoleFlatAreaMeasure_map_subtypeVal,(emb s).integral_map]
  apply integral_congr_ae
  filter_upwards [costaPhysicalHoleZeroExtension_inside s u] with q hq
  by_cases h : q.val ∈ A <;> simp [F,h,hq]

theorem costaPhysicalHoleZeroExtension_character (u : Lp ℝ 2 ν)
    (hu : u ∈ costaPhysicalHoleL2Character s) :
    costaPhysicalHoleZeroExtension s u ∈ costaHaarL2Invariants := by
  intro e
  let P : Lp ℝ 2 ν →ₗᵢ[ℝ] Lp ℝ 2 ν := Lp.compMeasurePreservingₗᵢ ℝ (costaPhysicalHoleAction s e⁻¹)
    (costaPhysicalHoleAction_measurePreserving s e⁻¹)
  have hp : costaArticleCharacter e⁻¹ • P u = u :=
    (costaPhysicalHoleL2Character_mem_iff s u).mp hu e⁻¹
  have hχ : costaArticleCharacter e * costaArticleCharacter e⁻¹ = 1 :=
    (map_mul costaArticleCharacterHom e e⁻¹).symm.trans (by rw [mul_inv_cancel,map_one])
  have hχ' : costaArticleCharacter e = costaArticleCharacter e⁻¹ := by
    linear_combination costaArticleCharacter e⁻¹ * (costaArticleCharacter_sq e) -
      costaArticleCharacter e * hχ
  have h : ∀ᵐ q ∂μ, costaArticleCharacter e * extVal s u (costaArticleFullTorusAction e⁻¹ q) =
      extVal s u q := by
    apply ext_ae s
    · have ha := Lp.coeFn_smul (costaArticleCharacter e⁻¹) (P u)
      rw [hp] at ha
      have hb : ⇑(P u) =ᵐ[ν] (⇑u ∘ costaPhysicalHoleAction s e⁻¹) :=
        Lp.coeFn_compMeasurePreserving u (costaPhysicalHoleAction_measurePreserving s e⁻¹)
      filter_upwards [ha,hb] with q hq hq'
      change costaArticleCharacter e * extVal s u (costaPhysicalHoleAction s e⁻¹ q).val = _
      rw [ext_inside,ext_inside,hχ']
      exact (congrArg (costaArticleCharacter e⁻¹ * ·) hq'.symm).trans hq.symm
    intro q hq
    rw [ext_out s u _ (mt (costaPhysicalHoleDomain_invariant s e⁻¹ q).mp hq),
      ext_out s u _ hq,mul_zero]
  apply Lp.ext
  have hz : ⇑(costaPhysicalHoleZeroExtension s u) =ᵐ[μ] extVal s u := (ext_mem s u).coeFn_toLp
  filter_upwards [costaHaarL2SignedAction_coeFn e (costaPhysicalHoleZeroExtension s u),
    hz,(measurePreserving_costaArticleFullTorusAction e⁻¹).quasiMeasurePreserving.ae_eq_comp hz,h]
    with q h1 h2 h3 h4
  exact h1.trans ((congrArg (costaArticleCharacter e * ·) h3).trans (h4.trans h2.symm))

def costaHaarRestriction (A : Set CostaParameterTorus) :
    CostaTorusHaarL2 →L[ℝ] Lp ℝ 2 (costaTorusHaarProbability.restrict A) :=
  LpMeasureRestriction.continuous Measure.restrict_le_self

theorem costaHaarRestriction_sq (A : Set CostaParameterTorus) (v : CostaTorusHaarL2) :
    ‖costaHaarRestriction A v‖^2 = ∫ q in A, (v q)^2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq,L2.inner_def]
  apply integral_congr_ae
  have h : ⇑(costaHaarRestriction A v) =ᵐ[costaTorusHaarProbability.restrict A] ⇑v :=
    LpMeasureRestriction.continuous_coe_ae (𝕜 := ℝ) Measure.restrict_le_self v
  filter_upwards [h] with q hq
  simp [hq,sq]

theorem restrict_dist (A : Set CostaParameterTorus) (hA : MeasurableSet A)
    (u v : CostaTorusHaarL2) :
    dist u v ≤ dist (costaHaarRestriction Aᶜ u) (costaHaarRestriction Aᶜ v) +
      (‖costaHaarRestriction A u‖ + ‖costaHaarRestriction A v‖) := by
  have h (w : CostaTorusHaarL2) : ‖w‖^2 =
      ‖costaHaarRestriction A w‖^2 + ‖costaHaarRestriction Aᶜ w‖^2 := by
    rw [costaHaarRestriction_sq,costaHaarRestriction_sq,integral_add_compl hA,
      ← real_inner_self_eq_norm_sq,L2.inner_def]
    · simp [sq]
    · simpa [sq] using L2.integrable_inner (𝕜 := ℝ) w w
  rw [dist_eq_norm,dist_eq_norm,← map_sub]
  refine le_trans ?_ (add_le_add le_rfl (norm_sub_le _ _))
  rw [← map_sub]
  apply le_of_sq_le_sq _ (by positivity)
  rw [h]
  nlinarith [mul_nonneg (norm_nonneg (costaHaarRestriction A (u-v)))
    (norm_nonneg (costaHaarRestriction Aᶜ (u-v)))]

open Metric in
theorem tight_family (S : Set CostaTorusHaarL2) (R W : ℝ) (hR : 0 < R) (hW : 0 < W)
    (ht : ∀ b : ℝ, 0 < b → b ≤ R/4 → ∀ u ∈ S,
      ‖costaHaarRestriction (ball (costaTorusProjection omega) b) u‖^2 ≤ (8*b/R)*W)
    (hl : ∀ b : ℝ, 0 < b → TotallyBounded
      (costaHaarRestriction (ball (costaTorusProjection omega) b)ᶜ '' S)) :
    TotallyBounded S := by
  let A := fun b : ↥(Ioi (0:ℝ)) => ball (costaTorusProjection omega) b.val
  refine TotallyBoundedByRestrictions.of_restrictions
    (fun b => Lp ℝ 2 (costaTorusHaarProbability.restrict (A b)ᶜ)) S
    (fun b => costaHaarRestriction (A b)ᶜ) ?_ (fun b => hl _ b.property)
  intro ε hε
  let b := min (R/4) (ε^2*R/(32*W))
  have hb : 0 < b := by unfold b; positivity
  have hsmall : (8*b/R)*W ≤ (ε/2)^2 := by
    have h := (le_div_iff₀ (by positivity : 0 < 32*W)).mp
      (show b ≤ ε^2*R/(32*W) from min_le_right _ _)
    rw [div_mul_eq_mul_div,div_le_iff₀ hR]
    linarith
  have hu (u) (h : u ∈ S) : ‖costaHaarRestriction (ball (costaTorusProjection omega) b) u‖ ≤ ε/2 :=
    le_of_sq_le_sq ((ht b hb (min_le_left _ _) u h).trans hsmall) (by positivity)
  refine ⟨⟨b,hb⟩,?_⟩
  intro x hx y hy
  exact (restrict_dist (ball (costaTorusProjection omega) b) isOpen_ball.measurableSet x y).trans
    (add_le_add le_rfl ((add_le_add (hu x hx) (hu y hy)).trans_eq (add_halves ε)))

open Metric in
/-- Local compactness off the saddle suffices for a strong unit-norm
character limit. No compactness hypothesis is made at the moving boundary. -/
theorem costaArticle_weak_mode_subseq_of_away
    (H : HoffmanMeeks1985CostaEmbeddedness)
    (r : ℕ → ℝ) (hr : ∀ n, 0 < r n) (hr0 : Tendsto r atTop (𝓝 0))
    (ha : ∀ n, r n < costaBoundaryAtlasRadius H) (hn : ∀ n, r n < costaBoundaryNormalRadius H)
    (α : ℕ → ℝ≥0)
    (U : ∀ n, costaArticlePhysicalHoleEnergyCompletion H (r n) (hr n) (ha n) (hn n) (α n))
    (hU : ∀ n, U n ∈ costaArticleCharacterEnergySubmodule H (r n) (hr n) (ha n) (hn n) (α n)) :
    let V := fun n => costaArticlePhysicalHoleCompletedValueL2 H (r n) (hr n) (ha n) (hn n) (α n)
    let w := fun n => costaPhysicalHoleZeroExtension (r n) (V n (U n))
    (∀ n, ‖V n (U n)‖ = 1) →
    (∀ n v, inner ℝ (U n) v =
      (costaCompactifiedPotentialSup + 1) * inner ℝ (V n (U n)) (V n v)) →
    (∀ b : ℝ, 0 < b → TotallyBounded
      (costaHaarRestriction (ball (costaTorusProjection omega) b)ᶜ '' range w)) →
    ∃ z ∈ costaHaarL2Invariants, ‖z‖ = 1 ∧ ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (w ∘ φ) atTop (𝓝 z) := by
  intro V w h1 hmode hlocal
  obtain ⟨R,δ,hR,hδ,h⟩ := costaArticle_completed_saddle_mass H
  obtain ⟨N,hN⟩ := eventually_atTop.1 (hr0.eventually (gt_mem_nhds hδ))
  let S := w '' Ici N
  let W := costaCompactifiedPotentialSup + 1
  have he (n) : ‖U n‖^2 = W := by
    have he' := hmode n (U n)
    rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,h1,one_pow,mul_one] at he'
    exact he'
  have ht : TotallyBounded S := by
    apply tight_family S R (W+1) hR (by rw [← he 0]; positivity)
    · intro b hb hb' x hx
      obtain ⟨n,hn',rfl⟩ := hx
      unfold w
      rw [costaHaarRestriction_sq,costaPhysicalHoleZeroExtension_mass _ _ _ isOpen_ball.measurableSet]
      have hh := h (r n) (hr n) (hN n hn') (ha n) (hn n) (α n) b hb hb' (U n)
      rw [he] at hh
      exact hh.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
    · exact fun b hb => (hlocal b hb).subset (image_mono (image_subset_range _ _))
  have hc : IsCompact (closure S) :=
    isCompact_iff_totallyBounded_isComplete.mpr ⟨ht.closure,isClosed_closure.isComplete⟩
  obtain ⟨z,_,ψ,hψ,hz⟩ := hc.tendsto_subseq (x := fun n => w (N+n))
    (fun n => subset_closure ⟨N+n,Nat.le_add_right _ _,rfl⟩)
  let φ := fun n => N + ψ n
  have ht' : Tendsto (w ∘ φ) atTop (𝓝 z) := hz
  refine ⟨z,?_,?_,φ,fun i j hij => Nat.add_lt_add_left (hψ hij) N,ht'⟩
  · intro e
    have hf (n) : w n ∈ costaHaarL2Invariants :=
      costaPhysicalHoleZeroExtension_character _ _ (costaArticlePhysicalHoleCompletedValueL2_character
        H _ _ _ _ _ _ (hU n))
    exact tendsto_nhds_unique (((costaHaarL2SignedIsometry e).continuous.tendsto z).comp ht')
      (ht'.congr' (Eventually.of_forall (fun n => (hf (φ n) e).symm)))
  · apply tendsto_nhds_unique ht'.norm
    exact tendsto_const_nhds.congr' (Eventually.of_forall (fun n => by
      simp only [Function.comp_apply,w,LinearIsometry.norm_map,h1]))

end SteklovLean.Costa
