module

public import SteklovLean.Costa.ArticleCutoffFlowHomeomorph
public import SteklovLean.Costa.GaussNormal

@[expose] public section

/-! Identifications of the standalone statement with the actual Costa data. -/
noncomputable section
namespace SteklovLean.Costa

open scoped ContDiff
open Complex


theorem costaChallenge_torus : CostaChallenge.CostaSquareTorus = CostaParameterTorus := rfl

theorem costaChallenge_projection (z : ℂ) :
    CostaChallenge.costaSquareProjection z = costaTorusProjection z := rfl

theorem costaChallenge_regular : CostaChallenge.costaRegular = costaRegularTorusDomain := by
  ext q
  rfl

theorem costaChallenge_saddle : CostaChallenge.costaSaddle = (omega : CostaParameterTorus) := rfl

theorem costaChallenge_phi (z : ℂ) :
    CostaChallenge.costaPhi z = differentialCoefficients z := rfl


theorem costaChallenge_sigmaOne (x : CostaAmbient) :
    CostaChallenge.costaSigmaOne x = costaAmbientSigmaOne x :=
  (costaAmbientSigmaOne_apply x).symm

theorem costaChallenge_sigmaTwo (x : CostaAmbient) :
    CostaChallenge.costaSigmaTwo x = costaAmbientSigmaTwo x := by
  rw [costaAmbientSigmaTwo_eq, costaAmbientReflection_apply]
  rfl

theorem costaChallenge_tau (x : CostaAmbient) :
    CostaChallenge.costaTau x = costaAmbientTau x :=
  (costaAmbientTau_apply x).symm

theorem costaChallenge_position_zero :
    costaAmbientCoordinates (costaTorusParametrization (omega : CostaParameterTorus)) = 0 := by
  rw [costaTorusParametrization_coe]
  · rw [costaGlobalParametrization_omega, map_zero]
  · exact omega_mem_costaRegularParameters

theorem costaChallenge_normal_saddle :
    costaTorusGaussNormal (omega : CostaParameterTorus) = CostaChallenge.costaE3 :=
  costaTorusGaussNormal_saddle

theorem costaChallenge_normal_unit (q : CostaParameterTorus) :
    ‖costaTorusGaussNormal q‖ = 1 := costaTorusGaussNormal_norm q

theorem costaChallenge_flow_zero (ρ R : ℝ) (hρ : 0 < ρ) (hgap : 3 * ρ < R)
    (F : CostaAmbient → CostaAmbient) (hF : ContDiff ℝ ∞ F)
    (x : CostaAmbient) (hx : x ≠ 0) :
    costaArticleCutoffFlowAmbientMap ρ R hρ hgap F hF 0 x = x := by
  simp [costaArticleCutoffFlowAmbientMap, hx, costaArticleCutoffFlow_zero]

theorem costaChallenge_flow_ode (ρ R : ℝ) (hρ : 0 < ρ) (hgap : 3 * ρ < R)
    (F : CostaAmbient → CostaAmbient) (hF : ContDiff ℝ ∞ F)
    (x : CostaAmbient) (hx : x ≠ 0) (t : ℝ) :
    HasDerivAt (fun s ↦ costaArticleCutoffFlowAmbientMap ρ R hρ hgap F hF s x)
      (costaArticleCutoffField ρ R F costaArticleEndLabel
        (costaArticleCutoffFlowAmbientMap ρ R hρ hgap F hF t x)) t := by
  simpa only [costaArticleCutoffFlowAmbientMap, dif_pos hx] using
    costaArticleCutoffFlow_hasDerivAt ρ R hρ hgap F hF x hx t

end SteklovLean.Costa


namespace SteklovLean.Costa
open Complex Set Filter
open scoped ContDiff Topology

/-- The actual Costa position in the standalone quotient coordinates. -/
def costaChallengePosition (q : CostaChallenge.CostaSquareTorus) : CostaAmbient :=
  costaAmbientCoordinates (costaTorusParametrization q)

theorem costaChallenge_position_lift {z : ℂ} (hz : z ∈ costaRegularParameters) :
    costaChallengePosition (CostaChallenge.costaSquareProjection z) = costaEuclideanCover z := by
  exact congrArg costaAmbientCoordinates (costaTorusParametrization_coe hz)

theorem costaChallenge_position_smooth :
    ContDiffOn ℝ ∞ (costaChallengePosition ∘ CostaChallenge.costaSquareProjection)
      (CostaChallenge.costaSquareProjection ⁻¹' CostaChallenge.costaRegular) := by
  intro z hz
  have hz' : z ∈ costaRegularParameters :=
    (mem_costaRegularTorusDomain z).mp (by
      rw [← costaChallenge_regular]
      exact hz)
  have he : (costaChallengePosition ∘ CostaChallenge.costaSquareProjection) =ᶠ[𝓝 z]
      costaEuclideanCover := by
    filter_upwards [isOpen_costaRegularParameters.mem_nhds hz'] with w hw
    exact costaChallenge_position_lift hw
  have hc : ContDiffAt ℝ ∞ costaEuclideanCover z :=
    costaAmbientCoordinates.contDiff.contDiffAt.comp z (contDiffAt_costaGlobalParametrization hz')
  exact (hc.congr_of_eventuallyEq he).contDiffWithinAt

theorem costaChallenge_position_derivative {z : ℂ} (hz : z ∈ costaRegularParameters)
    (hd : wpPrime z ≠ 0) (v : ℂ) :
    HasDerivAt (fun t : ℝ ↦ costaChallengePosition
      (CostaChallenge.costaSquareProjection (z + (t : ℂ)*v)))
      (WithLp.toLp 2 (fun j : Fin 3 ↦ (CostaChallenge.costaPhi z j * v).re)) 0 := by
  have hpath : HasDerivAt (fun t : ℝ ↦ z + (t : ℂ)*v) v 0 := by
    simpa using ((Complex.ofRealCLM.hasDerivAt).mul_const v).const_add z
  have hz0 : (fun t : ℝ ↦ z + (t : ℂ)*v) 0 = z := by simp
  have hpos : HasFDerivAt costaEuclideanCover (costaEuclideanDifferential z)
      ((fun t : ℝ ↦ z + (t : ℂ)*v) 0) := by
    rw [hz0]
    exact costaAmbientCoordinates.toContinuousLinearMap.hasFDerivAt.comp z
      (hasFDerivAt_costaGlobalParametrization hz)
  have hh := hpos.comp_hasDerivAt 0 hpath
  have he : (fun t : ℝ ↦ costaChallengePosition
      (CostaChallenge.costaSquareProjection (z + (t : ℂ)*v))) =ᶠ[𝓝 0]
      (costaEuclideanCover ∘ (fun t : ℝ ↦ z + (t : ℂ)*v)) := by
    have hp := hpath.continuousAt
    filter_upwards [hp.eventually (isOpen_costaRegularParameters.mem_nhds (by simpa using hz))] with t ht
    exact costaChallenge_position_lift ht
  apply (hh.congr_of_eventuallyEq he).congr_deriv
  ext j
  change (saddleRealDifferential z v) j = _
  simp only [saddleRealDifferential, ContinuousLinearMap.pi_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.smul_apply, one_apply_eq_self, smul_eq_mul, Complex.reCLM_apply]
  rw [saddleDifferential_eq_raw hz.1 hd, costaChallenge_phi]

end SteklovLean.Costa
