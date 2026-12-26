module

public import SteklovLean.Costa.ActualGTBoundaryUniformChart
public import SteklovLean.Costa.MeridianBoundaryBallGradientQuadratic

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open CostaChallenge Set Metric Manifold Complex
open scoped NNReal ContDiff Manifold Topology RealInnerProductSpace
set_option maxHeartbeats 12000000
set_option synthInstance.maxHeartbeats 1000000
set_option maxSynthPendingDepth 8
set_option linter.style.haveILetI false

/-- Conditional uniform boundary-ball pointwise estimate for the actual physical
gradient with quadratic data, centered at every genuine Costa-hole boundary point. -/
theorem costaMeridian_actualBoundary_uniformGradient_quadratic_data
    (H : HoffmanMeeks1985CostaEmbeddedness) (D : CostaBackground)
    (ha : costaChallengeIsArticleBackground D) (α : ℝ≥0) (hα : 0 < α) (hα1 : α < 1)
    (O : GilbargTrudinger1983FlatObliqueSchauderHolder) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ η > 0, ∃ δ > 0, ∃ M ≥ 0, ∃ B > 0,
    ∀ ε (hε : 0 < ε), ε < δ → ∀ hr : ε < costaExteriorAtlasRadius H,
      ∀ hcut : ε < costaUniformSequenceCutoff H,
      letI := costaExteriorChartedSpace H ε hε hr
      letI := costaExteriorChartedSpace_isManifold H ε hε hr
      ∀ (u : CostaPhysicalHoleWeightedSource H ε hε α), ‖u‖ < η →
      (∀ x : costaCarrierRegularSet ε,
        costaWeightedHoleJacobiContinuousOperator H ε hε α u x.val +
          costaRegularCarrierResidual D H ε hε α u x = 0) →
      (∀ p : costaRegularExteriorSet ε, SurfaceModel.IsBoundaryPoint p →
        costaChallengeTransportedEquation D
          (fun q : costaRegularExteriorSet ε => D.position q.val)
          (fun q : costaRegularExteriorSet ε => D.normal q.val)
          (fun q : costaRegularExteriorSet ε => costaChallengeWeightedValue H ε hε α u q.val)
          (fun q : costaRegularExteriorSet ε => D.theta q.val) p) →
      ∀ q : CostaPhysicalHoleCarrier ε, q.val ∈ frontier (costaPhysicalHoleDomain ε) →
      ∀ z ∈ ball q (ε*ρ/(512*Real.pi)),
        ‖u.val.2.1 z‖ ≤
          B*(‖u.val.1‖+M*‖u‖^2+ε) := by
  obtain ⟨ε₀,hε₀,K,ρ,hρ,Ccurve,hcurve,hcharts⟩ :=
    costaActualGTBoundaryPoint_has_uniform_chart H α hα hα1
  have hscale : 0 < costaArticleScaleRadius H := costaArticleScaleRadius_pos H
  let εtest : ℝ := min ε₀ (costaArticleScaleRadius H) / 2
  have htest : 0 < εtest := by
    dsimp [εtest]; positivity
  have htest0 : εtest < ε₀ := by
    dsimp [εtest]; have h := min_le_left ε₀ (costaArticleScaleRadius H); linarith
  have htestScale : εtest < costaArticleScaleRadius H := by
    dsimp [εtest]; have h := min_le_right ε₀ (costaArticleScaleRadius H); linarith
  obtain ⟨p,hp⟩ := costaPhysicalHoleDomain_frontier_nonempty H εtest htest htestScale
  have hpDomain : p ∈ costaPhysicalHoleDomain εtest := by
    rw [← closure_eq_iff_isClosed.mpr (costaPhysicalHoleDomain_isClosed εtest)]
    exact frontier_subset_closure hp
  let q : CostaPhysicalHoleCarrier εtest := ⟨p,hpDomain⟩
  obtain ⟨W,_,_,_⟩ := hcharts εtest htest htest0 0 q hp
  have hK : K.alpha = α := W.alpha_eq
  obtain ⟨η,hη,δ,hδ,M,hM,B,hB,hholder⟩ :=
    costaMeridian_linearGT_physicalGradient_boundaryBall_quadratic_data
      H D ha α hα hα1 K hK ρ hρ O
  refine ⟨ρ,hρ,η,hη,min ε₀ δ,lt_min hε₀ hδ,M,hM,B,hB,?_⟩
  intro ε hε heps hr hcut
  letI := costaExteriorChartedSpace H ε hε hr
  letI := costaExteriorChartedSpace_isManifold H ε hε hr
  intro u hu hres hbc q hq
  obtain ⟨W,hcenter,hrho,hWcurve⟩ :=
    hcharts ε hε (lt_of_lt_of_le heps (min_le_left _ _)) u q hq
  have hRW : ρ ≤ W.rho := by rw [hrho]
  have hh := hholder ε hε (lt_of_lt_of_le heps (min_le_right _ _)) hr hcut u hu hres hbc 0 W hRW
  dsimp only at hh
  rw [← hcenter,hrho] at hh
  exact hh

end SteklovLean.Costa
