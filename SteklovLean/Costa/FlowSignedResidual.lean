module

public import SteklovLean.Costa.EquivariantWeightedHoleSpaces
public import SteklovLean.Costa.FlowTraceSymmetry
public import SteklovLean.Costa.PhysicalHoleInteriorDensity

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

noncomputable section
namespace SteklovLean.Costa
open CostaChallenge Filter
open scoped Topology RealInnerProductSpace NNReal ContDiff
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 180000

variable (D : CostaBackground) (ha : costaChallengeIsArticleBackground D)
  (he : costaChallengeEquivariantExtension D) (e : costaArticleSymmetryGroup)
local notation "P" => costaPhysicalHolePlaneIsometry e
local notation "χ" => costaArticleCharacter e

lemma regular {z : ℂ} (hz : z ∈ costaRegularParameters) :
    P z ∈ costaRegularParameters := by
  apply (mem_costaRegularTorusDomain _).mp
  change costaTorusProjection (P z) ∈ costaRegularTorusDomain
  rw [costaPhysicalHolePlaneIsometry_projection, costaArticleFullTorusAction_regular]
  exact (mem_costaRegularTorusDomain z).mpr hz

lemma position {z : ℂ} (hz : z ∈ costaRegularParameters) :
    costaEuclideanCover (P z) = e.val (costaEuclideanCover z) := by
  rw [← costaChallenge_position_lift (regular e hz), ← costaChallenge_position_lift hz,
    costaChallenge_projection, costaChallenge_projection, costaPhysicalHolePlaneIsometry_projection]
  exact costaArticleFullTorusAction_position e ⟨_,(mem_costaRegularTorusDomain z).mpr hz⟩

include ha he in
theorem costaArticleSectionKernel_signed {z : ℂ} (hz : z ∈ costaRegularParameters)
    (hx : costaEuclideanCover z ≠ 0) (t : ℝ) :
    costaArticleSectionKernel D (P z,χ*t) = e.val (costaArticleSectionKernel D (z,t)) := by
  have ht : D.theta (costaSquareProjection (P z)) = D.theta (costaSquareProjection z) := by
    rw [ha.2.2.2.2.2.2.2,ha.1,ha.2.1,ha.2.2.2.2.2.1]
    simp only [costaChallenge_position_lift (regular e hz), costaChallenge_position_lift hz,
      position e hz]
    change inner ℝ _ (costaGaussNormal (P z)) = inner ℝ _ (costaGaussNormal z)
    rw [costaGaussNormal_plane_action e hz,
      costaArticleCutoffField_equivariant e _ _ _ _ (costaArticleEndLabel_invariant e) (he e),
      real_inner_smul_left,real_inner_smul_right,e.val.inner_map_map,
      ← mul_assoc, ← pow_two,costaArticleCharacter_sq,one_mul]
  have hn : e.val (costaEuclideanCover z) ≠ 0 := by
    simpa using hx
  unfold costaArticleSectionKernel
  simp only [ht,ha.1,costaChallenge_position_lift (regular e hz),costaChallenge_position_lift hz,
    position e hz,ha.2.2.2.2.2.2.1,mul_div_assoc]
  have h := costaArticleCutoffFlow_equivariant e D.radius D.outerRadius D.radius_pos D.radius_gap
    D.normalExtension D.normalExtension_smooth (he e) _ hx (χ*(t/D.theta (costaSquareProjection z)))
  rw [← mul_assoc, ← pow_two,costaArticleCharacter_sq,one_mul] at h
  simpa [costaArticleCutoffFlowAmbientMap,hn,hx] using h

theorem costaJetMultiplier_action {z : ℂ} (hz : z ∈ costaRegularParameters) :
    costaJetMultiplier (P z) = costaJetMultiplier z := by
  have hh : (costaEuclideanCover ∘ P) =ᶠ[𝓝 z] (e.val ∘ costaEuclideanCover) := by
    filter_upwards [isOpen_costaRegularParameters.mem_nhds hz] with y hy
    exact position e hy
  have hd := hh.fderiv_eq (𝕜 := ℝ)
  have hp : HasFDerivAt P (P).toContinuousLinearEquiv.toContinuousLinearMap z :=
    (P).toContinuousLinearEquiv.hasFDerivAt
  have ha' : HasFDerivAt e.val e.val.toContinuousLinearEquiv.toContinuousLinearMap
      (costaEuclideanCover z) := e.val.toContinuousLinearEquiv.hasFDerivAt
  rw [fderiv_comp z ((contDiffAt_costaEuclideanCover (regular e hz)).differentiableAt
    (by simp)) hp.differentiableAt, fderiv_comp z ha'.differentiableAt
    ((contDiffAt_costaEuclideanCover hz).differentiableAt (by simp)),hp.fderiv,ha'.fderiv] at hd
  have h : fderiv ℝ costaEuclideanCover (P z) (P 1) =
      e.val (fderiv ℝ costaEuclideanCover z 1) := congrArg (fun L : ℂ →L[ℝ] CostaAmbient => L 1) hd
  have hm := congrArg (fun v => inner ℝ v v) h
  simp only [e.val.inner_map_map,costaEuclideanCover_conformal_metric (regular e hz),
    (P).inner_map_map] at hm
  unfold costaJetMultiplier
  rw [costaEuclideanCover_conformal_metric (regular e hz),hm]

private lemma signedTaylor {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F G : E → ℝ) (x y : E) (c : ℝ) (hf : DifferentiableAt ℝ F 0)
    (hg : DifferentiableAt ℝ G 0) (h : ∀ t : ℝ, G (t • y) = c * F (t • x)) :
    costaFirstOrderRemainder G 0 y = c * costaFirstOrderRemainder F 0 x := by
  have line (f : E → ℝ) (v : E) (hd : DifferentiableAt ℝ f 0) :
      HasDerivAt (fun t : ℝ => f (t • v)) (fderiv ℝ f 0 v) 0 := by
    have hl := (hasDerivAt_id' (0 : ℝ)).smul_const v
    rw [one_smul] at hl
    have hh : HasFDerivAt f (fderiv ℝ f 0) ((fun t : ℝ => t • v) 0) := by
      simpa using hd.hasFDerivAt
    exact hh.comp_hasDerivAt 0 hl
  have hd := (line G y hg).unique (((line F x hf).const_mul c).congr_of_eventuallyEq
    (Eventually.of_forall h))
  have h0 := h 0
  have h1 := h 1
  simp only [zero_smul,one_smul] at h0 h1
  unfold costaFirstOrderRemainder
  rw [sub_zero,sub_zero,hd,h0,h1]
  ring

local instance localInstance_482fda9c_1 : Module ℝ CostaTimeJet := (inferInstance : NormedSpace ℝ CostaTimeJet).toModule
include ha he in
theorem costaNormalizedJetResidual_signed (u : ℂ → ℝ) {z : ℂ}
    (hz : z ∈ costaRegularParameters) (hx : costaEuclideanCover z ≠ 0)
    (hu : ContDiffAt ℝ 2 u z) (hv : ContDiffAt ℝ 2 u (P z))
    (hs : ∀ᶠ y in 𝓝 z, u (P y) = χ * u y) :
    costaNormalizedJetResidual D (P z) (costaTimeJet u (P z)) =
      χ * costaNormalizedJetResidual D z (costaTimeJet u z) := by
  let K := costaArticleSectionKernel D
  have hy : costaEuclideanCover (P z) ≠ 0 := by rw [position e hz]; simpa using hx
  have hd (w : ℂ) (hr : w ∈ costaRegularParameters) (hn : costaEuclideanCover w ≠ 0) :
      DifferentiableAt ℝ (costaArticleScalarJet K w) 0 := by
    have hf : ContDiffAt ℝ ∞ (costaArticleScalarJet K w) 0 :=
      (costaArticleScalarJet_smooth K hr (costaArticleSectionKernel_data D ha hr hn).1).comp
        (0 : CostaTimeJet) ((contDiffAt_const (c := w)).prodMk contDiffAt_id)
    exact hf.differentiableAt (by simp)
  unfold costaNormalizedJetResidual costaArticleJetResidual
  rw [costaJetMultiplier_action e hz, mul_left_comm χ]
  congr 1
  apply signedTaylor _ _ _ _ _ (hd z hz hx) (hd _ (regular e hz) hy)
  intro t
  rw [← costaTimeJet_smul, ← costaTimeJet_smul]
  apply costaArticleScalarJet_action D ha e _ _ z hz hx hy
    (contDiffAt_const.smul hu) (contDiffAt_const.smul hv)
  filter_upwards [hs,isOpen_costaRegularParameters.mem_nhds hz,
    (contDiffAt_costaEuclideanCover hz).continuousAt.eventually_ne hx] with y hu' hr hn
  change K (P y,t * u (P y)) = e.val (K (y,t * u y))
  rw [hu',mul_left_comm t χ]
  exact costaArticleSectionKernel_signed D ha he e hr hn _

variable (H : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε) (α : ℝ≥0)
local notation "X" => CostaPhysicalHoleWeightedSource H ε hε α
local notation "π₀" => costaPhysicalHoleInteriorReading ε

include ha he in
theorem costaSourceResidual_signed (u : X)
    (hu : u ∈ costaPhysicalHoleArticleWeightedSource H ε hε α)
    (z : costaPhysicalHoleInteriorLift ε) (hz : z.val ∈ costaRegularParameters) :
    costaSourceResidual H ε hε α D u (costaPhysicalHoleInteriorLiftAction ε e z) =
      χ * costaSourceResidual H ε hε α D u z := by
  have hx : costaEuclideanCover z.val ≠ 0 := by
    intro h
    have hs : costaSaddle ∈ costaRegularTorusDomain :=
      (mem_costaRegularTorusDomain omega).mpr omega_mem_costaRegularParameters
    have hq : (⟨(π₀ z).val,(mem_costaRegularTorusDomain z.val).mpr hz⟩ : costaRegularTorusOpen) =
        ⟨costaSaddle,hs⟩ := by
      apply H
      have hh := D.position_zero
      rw [ha.1] at hh
      exact (costaChallenge_position_lift hz).trans (h.trans hh.symm)
    apply costaPhysicalHoleDomain_saddle_not_mem ε hε
    have eq : (π₀ z).val = costaTorusProjection omega := congrArg Subtype.val hq
    rw [← eq]
    exact (π₀ z).property
  have hd (x : costaPhysicalHoleInteriorLift ε) :
      ContDiffAt ℝ 2 (costaTimeReading H ε hε α u) x.val :=
    (costaPhysicalHoleWeightedSource_contDiffOn H ε hε α u).contDiffAt
      ((costaPhysicalHoleInteriorLift_isOpen ε).mem_nhds x.property)
  apply costaNormalizedJetResidual_signed D ha he e (costaTimeReading H ε hε α u) hz hx (hd z)
    (hd (costaPhysicalHoleInteriorLiftAction ε e z))
  filter_upwards [(costaPhysicalHoleInteriorLift_isOpen ε).mem_nhds z.property] with y hy
  let a : costaPhysicalHoleInteriorLift ε := ⟨y,hy⟩
  let b := costaPhysicalHoleInteriorLiftAction ε e a
  have hs := (costaPhysicalHoleArticleWeightedSource_mem H ε hε α u).mp hu e (π₀ a)
  rw [← costaPhysicalHoleInteriorReading_action, costaWeightedSourceValueContinuousOperator_apply,
    costaWeightedSourceValueContinuousOperator_apply] at hs
  change costaTimeReading H ε hε α u b.val = χ * costaTimeReading H ε hε α u a.val
  unfold costaTimeReading
  rw [openLiftReading_mem _ _ _ b,openLiftReading_mem _ _ _ a]
  exact hs

include ha he in
/-- Any continuous extension agreeing on regular interior lifts automatically
has the signed symmetry on the whole carrier, including boundary and ends. -/
theorem costaSourceResidual_extension_signed (hr : ε < costaBoundaryNormalRadius H)
    (u : X) (hu : u ∈ costaPhysicalHoleArticleWeightedSource H ε hε α)
    (R : C(CostaPhysicalHoleCarrier ε, ℝ))
    (hR : ∀ z : costaPhysicalHoleInteriorLift ε, z.val ∈ costaRegularParameters →
      R (π₀ z) = costaSourceResidual H ε hε α D u z)
    (q : CostaPhysicalHoleCarrier ε) :
    R (costaPhysicalHoleAction ε e q) = χ * R q := by
  let S := {p : CostaPhysicalHoleCarrier ε | R (costaPhysicalHoleAction ε e p) = χ * R p}
  have hc : IsClosed S := isClosed_eq
    (R.continuous.comp (costaPhysicalHoleAction_isometry ε e).continuous)
    (continuous_const.mul R.continuous)
  apply closure_minimal _ hc (costaPhysicalHoleInteriorReading_denseRange H ε hε hr q)
  rintro _ ⟨z,rfl⟩
  have hd : Dense {x : costaPhysicalHoleInteriorLift ε | x.val ∈ costaRegularParameters} := by
    intro a
    rw [closure_subtype]
    have heq : Subtype.val '' {x : costaPhysicalHoleInteriorLift ε | x.val ∈ costaRegularParameters} =
        costaPhysicalHoleInteriorLift ε ∩ costaRegularParameters := by
      ext y
      exact ⟨fun ⟨x,hx,hxy⟩ => hxy ▸ ⟨x.property,hx⟩, fun h => ⟨⟨y,h.1⟩,h.2,rfl⟩⟩
    rw [heq]
    exact (costaPhysicalHoleInteriorLift_isOpen ε).inter_closure
      (show a.val ∈ costaPhysicalHoleInteriorLift ε ∩ closure costaRegularParameters from
        ⟨a.property,dense_costaRegularParameters a.val⟩)
  apply closure_minimal _ (hc.preimage (costaPhysicalHoleInteriorReading_continuous ε)) (hd z)
  intro a h
  change R (costaPhysicalHoleAction ε e (π₀ a)) = χ * R (π₀ a)
  rw [← costaPhysicalHoleInteriorReading_action, hR a h,
    hR (costaPhysicalHoleInteriorLiftAction ε e a) (regular e h)]
  exact costaSourceResidual_signed D ha he e H ε hε α u hu a h

end SteklovLean.Costa
