module

public import SteklovLean.Costa.FlowWeightedResidual

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open CostaChallenge Filter
open scoped Topology NNReal
set_option synthInstance.maxHeartbeats 180000
set_option maxHeartbeats 1600000

variable (D : CostaBackground)

theorem costaArticleScalarJet_period (l : squareLattice) (z : ℂ) :
    costaArticleScalarJet (costaArticleSectionKernel D) (z+l) =
      costaArticleScalarJet (costaArticleSectionKernel D) z := by
  let K := costaArticleSectionKernel D
  let a : ℂ × ℝ := (l,0)
  have he : (fun p => K (p+a)) = K := by
    funext p
    simp only [K,a,costaArticleSectionKernel,Prod.snd_add,Prod.fst_add,add_zero,
      costaChallenge_projection,costaTorusProjection_add_period]
  have hd : (fun p => fderiv ℝ K (p+a)) = fderiv ℝ K := by
    funext p
    rw [← fderiv_comp_add_right,he]
  have hh (p) : fderiv ℝ (fderiv ℝ K) (p+a) = fderiv ℝ (fderiv ℝ K) p := by
    rw [← fderiv_comp_add_right,hd]
  funext j
  have hp : (z+(l:ℂ),j.1) = (z,j.1)+a := by simp [a]
  unfold costaArticleScalarJet
  rw [costaGaussNormal_add_period,hp,hh,congrFun hd (z,j.1)]

theorem costaNormalizedJetResidual_period (l : squareLattice) {z : ℂ}
    (hz : z ∈ costaRegularParameters) :
    costaNormalizedJetResidual D (z+l) = costaNormalizedJetResidual D z := by
  have he : (fun y : ℂ => costaEuclideanCover (y+l)) =ᶠ[𝓝 z] costaEuclideanCover := by
    filter_upwards [isOpen_costaRegularParameters.mem_nhds hz] with y hy
    exact costaEuclideanCover_add_period hy.1 l
  have hd := he.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp_add_right] at hd
  funext j
  unfold costaNormalizedJetResidual costaJetMultiplier costaArticleJetResidual
  rw [hd,costaArticleScalarJet_period]

variable (H : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε) (α : ℝ≥0)
local notation "X" => CostaPhysicalHoleWeightedSource H ε hε α
local notation "w" => costaPhysicalHoleWeight H ε
local notation "π₀" => costaPhysicalHoleInteriorReading ε

/-- All three components have continuous readings up to the physical boundary. -/
def costaCarrierTimeJet (u : X) : C(CostaPhysicalHoleCarrier ε, CostaTimeJet) :=
  (costaPhysicalHoleWeightedSourceValue H ε hε α u).prodMk
    (u.val.2.1.prodMk (scaledLocalHolderToContinuous α w
      (costaPhysicalHoleWeight_pos H ε hε) u.val.2.2))

theorem costaCarrierTimeJet_lift (u : X) (z : costaPhysicalHoleInteriorLift ε) :
    costaCarrierTimeJet H ε hε α u (π₀ z) = costaSourceJet H ε hε α u z := by
  unfold costaSourceJet costaTimeJet costaTimeReading
  rw [weightedOpenC2Graph_second_fderiv α w (costaPhysicalHoleWeight_pos H ε hε)
    _ (costaPhysicalHoleInteriorLift_isOpen ε) π₀ u z,
    (weightedOpenC2Graph_first_derivative α w (costaPhysicalHoleWeight_pos H ε hε)
    _ π₀ u z).fderiv, openLiftReading_mem _ _ _ z]
  rfl

/-- On the regular part the formula uses the continuous source readings,
so it also makes sense on the hole boundary. No value at an end is asserted. -/
def costaRegularCarrierResidual (u : X)
    (q : {p : CostaPhysicalHoleCarrier ε // p.val ∈ costaRegularTorusDomain}) : ℝ :=
  costaNormalizedJetResidual D (Quotient.out q.val.val) (costaCarrierTimeJet H ε hε α u q.val)

theorem costaRegularCarrierResidual_cover (u : X)
    (q : {p : CostaPhysicalHoleCarrier ε // p.val ∈ costaRegularTorusDomain})
    (z : ℂ) (hz : costaTorusProjection z = q.val.val) :
    costaRegularCarrierResidual D H ε hε α u q =
      costaNormalizedJetResidual D z (costaCarrierTimeJet H ε hε α u q.val) := by
  have hr : z ∈ costaRegularParameters := by
    apply (mem_costaRegularTorusDomain z).mp
    change costaTorusProjection z ∈ costaRegularTorusDomain
    rw [hz]
    exact q.property
  let b := Quotient.out q.val.val
  have he : costaTorusProjection b = costaTorusProjection z := (Quotient.out_eq _).trans hz.symm
  have hl : b-z ∈ squareLattice := QuotientAddGroup.eq_iff_sub_mem.mp he
  have h := costaNormalizedJetResidual_period D ⟨b-z,hl⟩ hr
  change costaNormalizedJetResidual D (z+(b-z)) = _ at h
  rw [add_sub_cancel] at h
  exact congrFun h _

theorem costaRegularCarrierResidual_lift (u : X) (z : costaPhysicalHoleInteriorLift ε)
    (hz : z.val ∈ costaRegularParameters) :
    costaRegularCarrierResidual D H ε hε α u
      ⟨π₀ z,(mem_costaRegularTorusDomain z.val).mpr hz⟩ =
    costaSourceResidual H ε hε α D u z := by
  rw [costaRegularCarrierResidual_cover D H ε hε α u _ z.val rfl]
  exact congrArg (costaNormalizedJetResidual D z.val) (costaCarrierTimeJet_lift H ε hε α u z)

theorem costaCarrierTimeJet_zero (q : CostaPhysicalHoleCarrier ε) :
    costaCarrierTimeJet H ε hε α 0 q = 0 := by
  have hv : costaPhysicalHoleWeightedSourceValue H ε hε α 0 q = 0 := by
    rw [costaPhysicalHoleWeightedSourceValue_apply]
    exact mul_zero _
  have hh := congrArg (fun f : C(CostaPhysicalHoleCarrier ε, ℂ →L[ℝ] ℂ →L[ℝ] ℝ) => f q)
    (map_zero (scaledLocalHolderToContinuous (F := ℂ →L[ℝ] ℂ →L[ℝ] ℝ) α w
      (costaPhysicalHoleWeight_pos H ε hε)))
  exact Prod.ext hv (Prod.ext rfl hh)

lemma remainder_zero {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → ℝ) : costaFirstOrderRemainder f 0 0 = 0 := by
  simp [costaFirstOrderRemainder]

theorem costaRegularCarrierResidual_zero
    (q : {p : CostaPhysicalHoleCarrier ε // p.val ∈ costaRegularTorusDomain}) :
    costaRegularCarrierResidual D H ε hε α 0 q = 0 := by
  unfold costaRegularCarrierResidual costaNormalizedJetResidual costaArticleJetResidual
  rw [costaCarrierTimeJet_zero, remainder_zero, mul_zero]

end SteklovLean.Costa
