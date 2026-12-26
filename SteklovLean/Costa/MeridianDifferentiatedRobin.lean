module

public import SteklovLean.Costa.BoundaryDifferenceTraceSup
public import SteklovLean.Costa.MeridianC3HolderEnds

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open CostaChallenge Complex Set Metric Manifold Filter
open scoped NNReal Manifold ContDiff RealInnerProductSpace Topology
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 20000
set_option maxSynthPendingDepth 8
set_option linter.style.haveILetI false
attribute [local instance] boundaryHessianCovectorNormedAddCommGroup boundaryHessianCovectorNormedSpace
  boundaryHessianTensorNormedAddCommGroup boundaryHessianTensorNormedSpace
  weightedRobinSourceNormedAddCommGroup weightedRobinSourceNormedSpace

/-- The genuine tangential derivative of the Robin condition, with the
one-sided gradient and Hessian traces supplied by the flat problem. -/
theorem costaGTFlatObliqueProblem_tangential_robin_equation
    (K : CostaGTFlatObliqueControls) (P : CostaGTFlatObliqueProblem K)
    (x : ℝ) (hx : x ∈ costaGTBoundaryIntervalInterior)
    (hb1 : DifferentiableAt ℝ P.beta1 x) (hb2 : DifferentiableAt ℝ P.beta2 x) :
    P.beta1 x * P.solutionHessian (x,0) ![(1,0),(1,0)] +
      P.beta2 x * P.solutionHessian (x,0) ![(1,0),(0,1)] +
      P.solutionGradient (x,0) (1,0) = P.boundaryDerivative x -
        deriv P.beta1 x * P.solutionGradient (x,0) (1,0) -
        deriv P.beta2 x * P.solutionGradient (x,0) (0,1) := by
  have hg1 := costaGTFlatObliqueProblem_boundaryGradient_hasDerivAt K P (1,0) x hx
  have hg2 := costaGTFlatObliqueProblem_boundaryGradient_hasDerivAt K P (0,1) x hx
  have hu := costaGTFlatObliqueProblem_boundaryValue_hasDerivAt K P x hx
  have hd : HasDerivAt P.boundaryData (P.boundaryDerivative x) x := by
    rw [P.boundary_derivative_eq_deriv x hx]
    exact ((P.boundary_regular_interior.contDiffAt (isOpen_interior.mem_nhds hx)).differentiableAt (by norm_num)).hasDerivAt
  have hlhs := ((hb1.hasDerivAt.mul hg1).add (hb2.hasDerivAt.mul hg2)).add hu
  have heq : (fun t : ℝ => P.beta1 t * P.solutionGradient (t,0) (1,0) +
      P.beta2 t * P.solutionGradient (t,0) (0,1) + P.solution (t,0)) =ᶠ[𝓝 x] P.boundaryData := by
    filter_upwards [isOpen_interior.mem_nhds hx] with t ht
    exact P.robin_boundary t (interior_subset ht)
  have h := (hlhs.congr_of_eventuallyEq heq.symm).unique hd
  linarith

/-- Boundary data of the differentiated nonlinear Robin problem. -/
def costaGTTangentialRobinData (K : CostaGTFlatObliqueControls)
    (P : CostaGTFlatObliqueProblem K) (x : ℝ) : ℝ :=
  P.boundaryDerivative x - deriv P.beta1 x * P.solutionGradient (x,0) (1,0) -
    deriv P.beta2 x * P.solutionGradient (x,0) (0,1)

/-- Its derivative contains the true boundary Hessian, including both
coefficient-derivative correction terms. -/
theorem costaGTTangentialRobinData_hasDerivAt
    (K : CostaGTFlatObliqueControls) (P : CostaGTFlatObliqueProblem K)
    (x : ℝ) (hx : x ∈ costaGTBoundaryIntervalInterior)
    (hb1 : DifferentiableAt ℝ (deriv P.beta1) x)
    (hb2 : DifferentiableAt ℝ (deriv P.beta2) x)
    (hd : DifferentiableAt ℝ P.boundaryDerivative x) :
    HasDerivAt (costaGTTangentialRobinData K P)
      (deriv P.boundaryDerivative x -
        (deriv (deriv P.beta1) x * P.solutionGradient (x,0) (1,0) +
          deriv P.beta1 x * P.solutionHessian (x,0) ![(1,0),(1,0)]) -
        (deriv (deriv P.beta2) x * P.solutionGradient (x,0) (0,1) +
          deriv P.beta2 x * P.solutionHessian (x,0) ![(1,0),(0,1)])) x := by
  have hg1 := costaGTFlatObliqueProblem_boundaryGradient_hasDerivAt K P (1,0) x hx
  have hg2 := costaGTFlatObliqueProblem_boundaryGradient_hasDerivAt K P (0,1) x hx
  have h := (hd.hasDerivAt.sub (hb1.hasDerivAt.mul hg1)).sub (hb2.hasDerivAt.mul hg2)
  convert h using 1
  funext t
  rfl

/-- The same constructed C³,α solution with three regular ends satisfies
the exact differentiated nonlinear Robin condition in every selected chart. -/
theorem costaArticle_constructed_C3Holder_with_differentiatedRobin
    (H : HoffmanMeeks1985CostaEmbeddedness) (α : ℝ≥0) (hp : 0 < α) (hl : α < 1)
    (D : CostaBackground) (ha : costaChallengeIsArticleBackground D)
    (he : costaChallengeEquivariantExtension D)
    (N : CostaNoEquivariantKernel) (I : GilbargTrudinger1983InteriorSchauder)
    (O : GilbargTrudinger1983FlatObliqueSchauderHolder) :
    ∃ δ M ρ₀ : ℝ, 0 < δ ∧ 0 < M ∧ 0 < ρ₀ ∧ ∃ K : CostaGTFlatObliqueControls, K.alpha = α ∧
    ∃ K' : CostaGTFlatObliqueControls, K'.alpha = K.alpha ∧ ∃ B : ℝ≥0,
    ∀ e : CostaSmallParameter (costaUniformSequenceCutoff H),
      e.val < δ → ∀ hr : e.val < costaExteriorAtlasRadius H,
      letI := costaExteriorChartedSpace H e.val e.property.1 hr
      letI := costaExteriorChartedSpace_isManifold H e.val e.property.1 hr
      ∃ u : CostaUniformSequenceSource H K.alpha e, costaArticleXSize H K.alpha e u ≤ M*e.val ∧
      (∀ x : costaCarrierRegularSet e.val,
        costaWeightedHoleJacobiContinuousOperator H e.val e.property.1 K.alpha u.val x.val +
          costaRegularCarrierResidual D H e.val e.property.1 K.alpha u.val x = 0) ∧
      (∀ p : costaRegularExteriorSet e.val, SurfaceModel.IsBoundaryPoint p →
        costaChallengeTransportedEquation D
          (fun q : costaRegularExteriorSet e.val => D.position q.val)
          (fun q : costaRegularExteriorSet e.val => D.normal q.val)
          (fun q : costaRegularExteriorSet e.val => costaChallengeWeightedValue H e.val e.property.1 K.alpha u.val q.val)
          (fun q : costaRegularExteriorSet e.val => D.theta q.val) p) ∧
      (let X := costaChallengeWeightedSurface H e.val e.property.1 K.alpha u.val D ∘
        costaRegularExteriorHomeomorph H e.val (hr.trans_le (costaExteriorAtlasRadius_le H))
       Topology.IsClosedEmbedding X ∧ IsCostaSymmetric (range X) ∧
       ContMDiff SurfaceModel 𝓘(ℝ, Space) 3 X ∧
       (∀ p, Function.Injective (mvfderiv SurfaceModel X p)) ∧
       (∀ p, 1 ≤ ‖X p‖) ∧ (∀ p, ‖X p‖ = 1 ↔ SurfaceModel.IsBoundaryPoint p) ∧
       (∀ c ∈ IsManifold.maximalAtlas SurfaceModel ∞ (costaRegularExteriorSet e.val),
         ∀ p ∈ c.source,
           parametricMeanCurvatureTraceNumerator (X ∘ (c.extend SurfaceModel).symm)
             (c.extend SurfaceModel).target (c.extend SurfaceModel p) = 0 ∧
           (SurfaceModel.IsInteriorPoint p →
             ContDiffAt ℝ ∞ (X ∘ (c.extend SurfaceModel).symm) (c.extend SurfaceModel p))) ∧
       ∀ p, SurfaceModel.IsBoundaryPoint p → X p ∈ Set.range (mvfderiv SurfaceModel X p)) ∧
      (∃ Q : ℝ, 0 < Q ∧ ∃ ends : Fin 3 → Set (CostaArticleExteriorDomain e.val),
        let f := fun i : Fin 3 => costaUnscaledEndProfile e.val
          (costaSolvedEndProfileFamily H e.val e.property.1 K.alpha u.val i)
        let μ : Fin 3 → ℝ := ![0,-costaCatenoidLogCoefficient / e.val,costaCatenoidLogCoefficient / e.val]
        (∀ i, IsOpen (ends i)) ∧
        (∀ i j, i ≠ j → Disjoint (ends i) (ends j)) ∧
        (∃ core : Set (CostaArticleExteriorDomain e.val), IsCompact core ∧
          ∀ p, p ∉ core ↔ ∃ i, p ∈ ends i) ∧
        (∀ i, ∃ chart : {x : CostaEndPlane | Q < ‖x‖} ≃ₜ ends i,
          ∀ x, costaChallengeWeightedSurface H e.val e.property.1 K.alpha u.val D (chart x).val =
            costaEndGraphPoint (f i) x.val) ∧
        (∃ ζ B : Fin 3 → ℝ, ∀ i, 0 ≤ B i ∧
          ContDiffOn ℝ ∞ (f i) {x | Q < ‖x‖} ∧
          (∀ x : CostaEndPlane, Q ≤ ‖x‖ →
            |f i x - (μ i * Real.log ‖x‖ + ζ i)| ≤ B i / ‖x‖) ∧
          IsMazetMendesRegularEndGraph (f i) (μ i) (ζ i) ∧ CostaGradientVanishes (f i)) ) ∧
      ∀ p : costaRegularExteriorSet e.val, SurfaceModel.IsBoundaryPoint p →
        ∃ W : CostaActualGTChartAssembly H e.val e.property.1 K.alpha u.val 0 K,
          (⟨p.val,p.property.2⟩ : CostaPhysicalHoleCarrier e.val) =
            costaGTPhysicalArticleCarrierMap e.val W.rho W.delta W.rho_pos W.delta_pos
              W.rho_eq W.delta_small W.gamma 0 W.chart W.level_closed 0 ∧ W.rho = ρ₀ ∧
          ContDiffOn ℝ 3 (fun q => W.problem.solution (costaGTSpatialDilation (1/4) q))
            costaGTQuarterHalfSquare ∧
          (∃ C : ℝ≥0, HolderOnWith C K.alpha
            (iteratedFDerivWithin ℝ 3 (fun q => W.problem.solution (costaGTSpatialDilation (1/4) q))
              costaGTQuarterHalfSquare) costaGTQuarterHalfSquare) ∧
          ∃ Q : CostaGTFlatObliqueProblem K', Q.solution = W.problem.solution ∧
            Q.solutionGradient = W.problem.solutionGradient ∧ Q.solutionHessian = W.problem.solutionHessian ∧
            Q.b1 = 0 ∧ Q.b2 = 0 ∧ Q.c = 0 ∧
            (∀ x (hx : x ∈ costaGTOuterHalfSquare),
              let ψ := costaGTPhysicalArticleMap W.gamma 0 e.val W.rho W.chart
              let E := costaGTPhysicalArticleMap_fderivEquiv e.val e.property.1 W.rho W.rho_pos W.rho_le
                W.gamma W.gamma_smooth 0 W.chart W.speed_lower W.acceleration_bound x hx
              let P := costaGTChartSymbolFrame E (fderiv ℝ (costaArticleSectionKernel D)
                (ψ x,e.val * W.problem.solution x))
                (costaGTPhysicalGradientFromJet e.val E (W.problem.solutionGradient x))
              let F := costaGTChartHeightOperator e.val E (iteratedFDeriv ℝ 2 ψ x)
                (costaArticleSectionKernel D) (ψ x,e.val * W.problem.solution x) (W.problem.solutionGradient x)
              Q.a11 x = e.val^2*W.rho^2*inner ℝ P.1 P.1 ∧
              Q.a12 x = e.val^2*W.rho^2*inner ℝ P.1 P.2 ∧
              Q.a22 x = e.val^2*W.rho^2*inner ℝ P.2 P.2 ∧
              Q.source x = -(e.val*W.rho^2)*F 0) ∧
            CostaGTBoundaryVectorFirstOrderControls K' Q B B ∧
            (∀ x ∈ costaGTBoundaryInterval,
              ContDiffAt ℝ ∞ Q.beta1 x ∧ ContDiffAt ℝ ∞ Q.beta2 x ∧
              ContDiffAt ℝ ∞ Q.boundaryDerivative x) ∧
            ∀ x ∈ costaGTBoundaryIntervalInterior,
              (Q.beta1 x * W.problem.solutionHessian (x,0) ![(1,0),(1,0)] +
               Q.beta2 x * W.problem.solutionHessian (x,0) ![(1,0),(0,1)] +
               W.problem.solutionGradient (x,0) (1,0) = costaGTTangentialRobinData K' Q x) ∧
              HasDerivAt (costaGTTangentialRobinData K' Q)
                (deriv Q.boundaryDerivative x -
                  (deriv (deriv Q.beta1) x * W.problem.solutionGradient (x,0) (1,0) +
                    deriv Q.beta1 x * W.problem.solutionHessian (x,0) ![(1,0),(1,0)]) -
                  (deriv (deriv Q.beta2) x * W.problem.solutionGradient (x,0) (0,1) +
                    deriv Q.beta2 x * W.problem.solutionHessian (x,0) ![(1,0),(0,1)])) x := by
  have hglobal0 := costaArticle_constructed_C3Holder_free_boundary_geometry_and_regularEnds H α hp hl D ha he N I O
  obtain ⟨δ,M,ρ₀,hδ,hM,hρ₀,K,hKα,hglobal⟩ := hglobal0
  have hα1 : (K.alpha : ℝ) < 1 := by exact_mod_cast K.alpha_lt_one
  have hproblem0 := costaMeridian_actualGTProblem_of_solution H D ha K.alpha K.alpha_pos hα1 K ρ₀ hρ₀
  obtain ⟨K',hK',B,S,SH,G,hG,η,hη,δp,hδp,hproblem⟩ := hproblem0
  let d := min δ (min δp (η/(M+1)))
  have hd : 0 < d := by dsimp [d]; positivity
  refine ⟨d,M,ρ₀,hd,hM,hρ₀,K,hKα,K',hK',B,?_⟩
  intro e he' hr
  letI := costaExteriorChartedSpace H e.val e.property.1 hr
  letI := costaExteriorChartedSpace_isManifold H e.val e.property.1 hr
  have heδ : e.val < δ := he'.trans_le (min_le_left _ _)
  have heδp : e.val < δp := (he'.trans_le (min_le_right _ _)).trans_le (min_le_left _ _)
  have heη : e.val < η/(M+1) := (he'.trans_le (min_le_right _ _)).trans_le (min_le_right _ _)
  have hselected := hglobal e heδ hr
  obtain ⟨u,hu,heq,hbc,hgeo,hends,hcharts⟩ := hselected
  have hnorm : ‖u.val‖ ≤ M*e.val :=
    ((costaPhysicalHoleWeightedArticleSize_comparison H e.val e.property.1 K.alpha u.val).1).trans hu
  have hsmall : ‖u.val‖ < η := by
    have hmul : e.val * (M+1) < η := (lt_div_iff₀ (by positivity)).mp heη
    nlinarith [e.property.1]
  refine ⟨u,hu,heq,hbc,hgeo,hends,?_⟩
  intro p hp'
  have hchart0 := hcharts p hp'
  obtain ⟨W,hcenter,hrho,hC3,hholder⟩ := hchart0
  have hQ0 := hproblem e.val e.property.1 heδp hr u.val hsmall heq hbc 0 W (by rw [hrho])
  obtain ⟨Q,hsol,hgrad,hhess,hb1,hb2,hc,hsup,hsource,hsourceH,hbd,hbd',hbdH,hmatrix,hcontrols,hβsmooth,hdsmooth⟩ := hQ0
  refine ⟨W,hcenter,hrho,hC3,hholder,Q,hsol,hgrad,hhess,hb1,hb2,hc,hmatrix,hcontrols,?_,?_⟩
  · intro x hx
    exact ⟨(hβsmooth x hx).1,(hβsmooth x hx).2,hdsmooth x hx⟩
  · intro x hx
    have hx' : x ∈ costaGTBoundaryInterval := interior_subset hx
    have hb1' := (hβsmooth x hx').1
    have hb2' := (hβsmooth x hx').2
    have hd' := hdsmooth x hx'
    have hrb := costaGTFlatObliqueProblem_tangential_robin_equation K' Q x hx
      (hb1'.differentiableAt (by simp)) (hb2'.differentiableAt (by simp))
    have hb1d : DifferentiableAt ℝ (deriv Q.beta1) x :=
      (hb1'.derivWithin (m := 1) (by simp)).differentiableAt (by norm_num)
    have hb2d : DifferentiableAt ℝ (deriv Q.beta2) x :=
      (hb2'.derivWithin (m := 1) (by simp)).differentiableAt (by norm_num)
    have hrbd := costaGTTangentialRobinData_hasDerivAt K' Q x hx hb1d hb2d
      (hd'.differentiableAt (by norm_num))
    rw [hgrad,hhess] at hrb hrbd
    constructor
    · simpa [costaGTTangentialRobinData,hgrad] using hrb
    · exact hrbd

end SteklovLean.Costa
