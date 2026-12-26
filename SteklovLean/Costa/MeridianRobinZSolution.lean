module

public import SteklovLean.Costa.MeridianCoercivity
public import SteklovLean.Costa.MeridianRobinSupportTrace
public import SteklovLean.Costa.MeridianScaledTarget

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open CostaChallenge Set Manifold Metric
open scoped Manifold ContDiff NNReal RealInnerProductSpace
set_option maxHeartbeats 12000000
set_option synthInstance.maxHeartbeats 500000
set_option linter.style.haveILetI false

/-- The true transported boundary equation bounds the full physical Robin Z
data by the support forcing and the small geometric correction. -/
theorem costaMeridian_robinZ_bound_of_transported_solution
    (H : HoffmanMeeks1985CostaEmbeddedness) (D : CostaBackground)
    (ha : costaChallengeIsArticleBackground D) (α : ℝ≥0) (hα : α ≤ 1) :
    ∃ K > 0, ∃ B > 0, ∃ δ > 0, ∀ s (hs : 0 < s), s < δ →
      ∀ (ho : s < costaWeightedRobinOperatorRadius H) (hr : s < costaExteriorAtlasRadius H),
      letI := costaExteriorChartedSpace H s hs hr
      letI := costaExteriorChartedSpace_isManifold H s hs hr
      ∀ u : CostaPhysicalHoleWeightedSource H s hs α,
      (∀ p : costaRegularExteriorSet s, SurfaceModel.IsBoundaryPoint p →
        costaChallengeTransportedEquation D
          (fun q : costaRegularExteriorSet s => D.position q.val)
          (fun q : costaRegularExteriorSet s => D.normal q.val)
          (fun q : costaRegularExteriorSet s => costaChallengeWeightedValue H s hs α u q.val)
          (fun q : costaRegularExteriorSet s => D.theta q.val) p) →
      costaActualGTArticleRobinZData H s hs ho α hα u ≤ K*s + B*s^2*‖u‖ := by
  obtain ⟨K,hK,a,ha',hsupport⟩ := costaMeridian_support_robinTraceBound H D ha α hα
  obtain ⟨B,hB,b,hb,hfront⟩ := costaMeridian_frontier_equation H D ha
  let δ := min a (min b (min (costaPhysicalHoleFrontierRadius H) (2*D.radius)))
  have hδ : 0 < δ := by dsimp [δ]; positivity [costaPhysicalHoleFrontierRadius_pos H, D.radius_pos]
  refine ⟨K,hK,B,hB,δ,hδ,?_⟩
  intro s hs he ho hr
  letI := costaExteriorChartedSpace H s hs hr
  letI := costaExteriorChartedSpace_isManifold H s hs hr
  intro u hboundary
  have hsmall : s < a ∧ s < b ∧ s < costaPhysicalHoleFrontierRadius H ∧ s < 2*D.radius := by
    simpa [δ,lt_min_iff] using he
  let hn : s < costaBoundaryNormalRadius H := ho.trans_le (costaWeightedRobinOperatorRadius_le H)
  let hat := hn.trans_le (costaBoundaryNormalRadius_le H)
  obtain ⟨f,hf,hfbound⟩ := hsupport s hs hsmall.1 hn
  obtain ⟨P,Z,hcorrection,hequiv⟩ := hfront s hs hsmall.2.1 hn hr α hα
  have hmeridian : ∀ p : costaRegularExteriorSet s, SurfaceModel.IsBoundaryPoint p →
      costaChallengeMeridianEquation D
        (fun q : costaRegularExteriorSet s => D.position q.val)
        (fun q : costaRegularExteriorSet s => D.normal q.val)
        (fun q : costaRegularExteriorSet s => costaChallengeWeightedValue H s hs α u q.val)
        (fun q : costaRegularExteriorSet s => D.theta q.val) p := by
    intro p hp
    exact (costaChallenge_boundary_transport_iff_meridian H D ha s hs hr
      hsmall.2.2.1 hsmall.2.2.2 _ p hp).mp (hboundary p hp)
  have hpoint := (hequiv u).mpr hmeridian
  have heq : s • costaWeightedSourceBoundaryRobinContinuousOperator H s hs hn α u =
      costaMeridianCorrection H s hs α P Z u - f := by
    ext p
    simp only [ContinuousMap.smul_apply,smul_eq_mul,ContinuousMap.sub_apply,
      costaWeightedSourceBoundaryRobinContinuousOperator_apply,hf]
    have h := hpoint p
    change s * costaWeightedSourceBoundaryRobinReading H s hs hat α u p +
      inner ℝ (D.normal p.val) (D.position p.val) = costaMeridianCorrection H s hs α P Z u p at h
    linarith only [h]
  have htrace := costaRobinTraceBound_sub (hcorrection u) hfbound
  rw [← heq] at htrace
  have hz := costaRobinTraceBound_controls_scaled_Z H s hs ho α hα u _ htrace
  have hdivide : costaActualGTArticleRobinZData H s hs ho α hα u ≤
      (B*s^3*‖u‖ + K*s^2)/s := by
    apply (le_div_iff₀ hs).2
    calc
      _ = s * costaActualGTArticleRobinZData H s hs ho α hα u := mul_comm _ _
      _ ≤ _ := hz
  calc
    _ ≤ (B*s^3*‖u‖ + K*s^2)/s := hdivide
    _ = K*s + B*s^2*‖u‖ := by field_simp; ring

end SteklovLean.Costa
