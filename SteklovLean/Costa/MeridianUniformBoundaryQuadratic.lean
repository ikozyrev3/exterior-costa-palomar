module

public import SteklovLean.Costa.ActualGTBoundaryUniformChart
public import SteklovLean.Costa.MeridianBoundaryBallQuadraticHolder
public import SteklovLean.Costa.MeridianBoundaryBallQuadraticNorm

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open CostaChallenge Set Metric Manifold Complex
open scoped NNReal ContDiff Manifold Topology RealInnerProductSpace
set_option maxHeartbeats 12000000
set_option synthInstance.maxHeartbeats 1000000
set_option maxSynthPendingDepth 8
set_option linter.style.haveILetI false

/-- Conditional uniform boundary-ball pointwise and Hölder estimates for the actual physical
Hessian with quadratic data, centered at every genuine Costa-hole boundary point. -/
theorem costaMeridian_actualBoundary_uniformHessian_quadratic_data
    (H : HoffmanMeeks1985CostaEmbeddedness) (D : CostaBackground)
    (ha : costaChallengeIsArticleBackground D) (α : ℝ≥0) (hα : 0 < α) (hα1 : α < 1)
    (O : GilbargTrudinger1983FlatObliqueSchauderHolder) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ η > 0, ∃ δ > 0, ∃ M ≥ 0, ∃ A > 0, ∃ B > 0,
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
      (∀ z ∈ ball q (ε*ρ/(512*Real.pi)),
        (ε*ρ^2) * ‖costaActualGTPhysicalHessianCarrierField H ε hε α u z‖ ≤
          A*(‖u.val.1‖+M*‖u‖^2+ε)) ∧
      HolderOnWith (Real.toNNReal (B*(‖u.val.1‖+M*‖u‖^2+ε)) *
        (Real.toNNReal (4*Real.pi/(ε*ρ)))^(α : ℝ)) α
        (fun z => (ε*ρ^2) • costaActualGTPhysicalHessianCarrierField H ε hε α u z)
        (ball q (ε*ρ/(512*Real.pi))) := by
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
  obtain ⟨η₁,hη₁,δ₁,hδ₁,M₁,hM₁,A,hA,hnorm⟩ :=
    costaMeridian_linearGT_physicalHessian_boundaryBall_quadratic_data
      H D ha α hα hα1 K hK ρ hρ O
  obtain ⟨η₂,hη₂,δ₂,hδ₂,M₂,hM₂,B,hB,hholder⟩ :=
    costaMeridian_linearGT_physicalHessian_holder_boundaryBall_quadratic_data
      H D ha α hα hα1 K hK ρ hρ O
  refine ⟨ρ,hρ,min η₁ η₂,lt_min hη₁ hη₂,min ε₀ (min δ₁ δ₂),
    lt_min hε₀ (lt_min hδ₁ hδ₂),max M₁ M₂,le_trans hM₁ (le_max_left _ _),A,hA,B,hB,?_⟩
  intro ε hε heps hr hcut
  letI := costaExteriorChartedSpace H ε hε hr
  letI := costaExteriorChartedSpace_isManifold H ε hε hr
  intro u hu hres hbc q hq
  have he0 : ε < ε₀ := lt_of_lt_of_le heps (min_le_left _ _)
  have he1 : ε < δ₁ := lt_of_lt_of_le heps (le_trans (min_le_right _ _) (min_le_left _ _))
  have he2 : ε < δ₂ := lt_of_lt_of_le heps (le_trans (min_le_right _ _) (min_le_right _ _))
  have hu1 : ‖u‖ < η₁ := lt_of_lt_of_le hu (min_le_left _ _)
  have hu2 : ‖u‖ < η₂ := lt_of_lt_of_le hu (min_le_right _ _)
  obtain ⟨W,hcenter,hrho,hWcurve⟩ := hcharts ε hε he0 u q hq
  have hRW : ρ ≤ W.rho := by rw [hrho]
  have hn := hnorm ε hε he1 hr hcut u hu1 hres hbc 0 W hRW
  have hh := hholder ε hε he2 hr hcut u hu2 hres hbc 0 W hRW
  dsimp only at hn hh
  rw [← hcenter,hrho] at hn hh
  have hdata1 : ‖u.val.1‖+M₁*‖u‖^2+ε ≤ ‖u.val.1‖+max M₁ M₂*‖u‖^2+ε := by
    gcongr; exact le_max_left _ _
  have hdata2 : ‖u.val.1‖+M₂*‖u‖^2+ε ≤ ‖u.val.1‖+max M₁ M₂*‖u‖^2+ε := by
    gcongr; exact le_max_right _ _
  constructor
  · intro z hz
    exact (hn z hz).trans (mul_le_mul_of_nonneg_left hdata1 hA.le)
  · apply hh.mono_const
    exact mul_le_mul_of_nonneg_right (Real.toNNReal_le_toNNReal (mul_le_mul_of_nonneg_left hdata2 hB.le)) (by positivity)

end SteklovLean.Costa
