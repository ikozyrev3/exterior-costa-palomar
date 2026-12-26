module

public import SteklovLean.Costa.MeridianDifferentiatedBulkEquation

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open CostaChallenge Complex Set Metric Filter Manifold
open scoped NNReal ENNReal ContDiff Topology Manifold RealInnerProductSpace
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 20000
set_option maxSynthPendingDepth 8
set_option linter.style.haveILetI false
attribute [local instance] boundaryHessianCovectorNormedAddCommGroup boundaryHessianCovectorNormedSpace
  boundaryHessianTensorNormedAddCommGroup boundaryHessianTensorNormedSpace
  weightedRobinSourceNormedAddCommGroup weightedRobinSourceNormedSpace

/-- Applying the last entry of a third-order tensor to the tangential vector
is a continuous linear operation into the space of Hessians. -/
def costaGTTangentialThirdSlice :
    (CostaGTPlane [×3]→L[ℝ] ℝ) →L[ℝ] (CostaGTPlane [×2]→L[ℝ] ℝ) :=
  (ContinuousLinearMap.compContinuousMultilinearMapL ℝ (fun _ : Fin 2 => CostaGTPlane)
    (CostaGTPlane →L[ℝ] ℝ) ℝ (ContinuousLinearMap.apply ℝ ℝ (1,0))).comp
    (continuousMultilinearCurryRightEquiv ℝ (fun _ : Fin 3 => CostaGTPlane) ℝ).toContinuousLinearEquiv.toContinuousLinearMap

@[simp] theorem costaGTTangentialThirdSlice_apply (T : CostaGTPlane [×3]→L[ℝ] ℝ)
    (m : Fin 2 → CostaGTPlane) :
    costaGTTangentialThirdSlice T m = T (Fin.snoc m (1,0)) := by
  rfl

/-- Read the tangential final argument of any finite-order within-jet. -/
def costaGTTangentialJetSlice (n : ℕ) :
    (CostaGTPlane [×(n+1)]→L[ℝ] ℝ) →L[ℝ] (CostaGTPlane [×n]→L[ℝ] ℝ) :=
  (ContinuousLinearMap.compContinuousMultilinearMapL ℝ (fun _ : Fin n => CostaGTPlane)
    (CostaGTPlane →L[ℝ] ℝ) ℝ (ContinuousLinearMap.apply ℝ ℝ (1,0))).comp
    (continuousMultilinearCurryRightEquiv ℝ (fun _ : Fin (n+1) => CostaGTPlane) ℝ).toContinuousLinearEquiv.toContinuousLinearMap

@[simp] theorem costaGTTangentialJetSlice_apply (n : ℕ) (T : CostaGTPlane [×(n+1)]→L[ℝ] ℝ)
    (m : Fin n → CostaGTPlane) :
    costaGTTangentialJetSlice n T m = T (Fin.snoc m (1,0)) := by
  rfl

/-- Every finite Hölder jet of the actual tangential derivative is read
from the next jet of the original height on the closed quarter chart. -/
theorem costaGTQuarter_tangentialDerivative_CnHolder
    (n : ℕ) (α C : ℝ≥0) (f : CostaGTPlane → ℝ)
    (hf : ContDiffOn ℝ (n+1) f costaGTQuarterHalfSquare)
    (hH : HolderOnWith C α (iteratedFDerivWithin ℝ (n+1) f costaGTQuarterHalfSquare)
      costaGTQuarterHalfSquare) :
    let v : CostaGTPlane → ℝ := fun z => fderivWithin ℝ f costaGTQuarterHalfSquare z (1,0)
    ContDiffOn ℝ n v costaGTQuarterHalfSquare ∧
    (∀ z ∈ costaGTQuarterHalfSquare,
      iteratedFDerivWithin ℝ n v costaGTQuarterHalfSquare z =
        costaGTTangentialJetSlice n (iteratedFDerivWithin ℝ (n+1) f costaGTQuarterHalfSquare z)) ∧
    ∃ A : ℝ≥0, HolderOnWith A α (iteratedFDerivWithin ℝ n v costaGTQuarterHalfSquare)
      costaGTQuarterHalfSquare := by
  intro v
  have hu := costaGTQuarter_uniqueDiffOn
  have hD : ContDiffOn ℝ n (fderivWithin ℝ f costaGTQuarterHalfSquare) costaGTQuarterHalfSquare := by
    intro z hz
    exact (hf z hz).fderivWithin_right hu (by push_cast; simp) hz
  have hv : ContDiffOn ℝ n v costaGTQuarterHalfSquare := hD.clm_apply contDiffOn_const
  have heq (z : CostaGTPlane) (hz : z ∈ costaGTQuarterHalfSquare) :
      iteratedFDerivWithin ℝ n v costaGTQuarterHalfSquare z =
        costaGTTangentialJetSlice n (iteratedFDerivWithin ℝ (n+1) f costaGTQuarterHalfSquare z) := by
    apply ContinuousMultilinearMap.ext
    intro m
    rw [costaGTTangentialJetSlice_apply]
    rw [iteratedFDerivWithin_succ_apply_right hu hz (Fin.snoc m (1,0))]
    simpa only [Fin.init_snoc,Fin.snoc_last] using
      (iteratedFDerivWithin_clm_apply_const_apply hu hD (i := n) (by simp) hz
        (u := ((1,0):CostaGTPlane)) (m := m))
  have hLip : LipschitzOnWith ‖costaGTTangentialJetSlice n‖₊ (costaGTTangentialJetSlice n) Set.univ :=
    (costaGTTangentialJetSlice n).lipschitzWith.lipschitzOnWith
  have hmap := hLip.holderOnWith.comp hH (by intro z hz; trivial)
  refine ⟨hv,heq,‖costaGTTangentialJetSlice n‖₊ * C,?_⟩
  intro x hx y hy
  rw [heq x hx,heq y hy]
  simpa using hmap x hx y hy

/-- On the closed quarter square, a C³ function whose third within-derivative
is Hölder has a C² tangential derivative with Hölder Hessian. -/
theorem costaGTQuarter_tangentialDerivative_C2Holder
    (α C : ℝ≥0) (f : CostaGTPlane → ℝ)
    (hf : ContDiffOn ℝ 3 f costaGTQuarterHalfSquare)
    (hthird : HolderOnWith C α (iteratedFDerivWithin ℝ 3 f costaGTQuarterHalfSquare)
      costaGTQuarterHalfSquare) :
    let v : CostaGTPlane → ℝ := fun z => fderivWithin ℝ f costaGTQuarterHalfSquare z (1,0)
    ContDiffOn ℝ 2 v costaGTQuarterHalfSquare ∧
    (∀ z ∈ costaGTQuarterHalfSquare,
      iteratedFDerivWithin ℝ 2 v costaGTQuarterHalfSquare z =
        costaGTTangentialThirdSlice (iteratedFDerivWithin ℝ 3 f costaGTQuarterHalfSquare z)) ∧
    ∃ A : ℝ≥0, HolderOnWith A α (iteratedFDerivWithin ℝ 2 v costaGTQuarterHalfSquare)
      costaGTQuarterHalfSquare := by
  simpa [costaGTTangentialJetSlice,costaGTTangentialThirdSlice] using
    costaGTQuarter_tangentialDerivative_CnHolder 2 α C f hf hthird

/-- The actual tangential derivative has the C²,α regularity required for
the next oblique Schauder problem, with its exact gradient reading. -/
theorem costaArticle_constructed_tangentialDerivative_C2Holder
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
          (let f := fun q => W.problem.solution (costaGTSpatialDilation (1/4) q)
           let v := fun z => fderivWithin ℝ f costaGTQuarterHalfSquare z (1,0)
           ContDiffOn ℝ 2 v costaGTQuarterHalfSquare ∧
           (∀ z ∈ costaGTQuarterHalfSquare,
             v z = (1/4:ℝ) * W.problem.solutionGradient (costaGTSpatialDilation (1/4) z) (1,0)) ∧
           (∃ A : ℝ≥0, HolderOnWith A K.alpha (iteratedFDerivWithin ℝ 2 v costaGTQuarterHalfSquare)
             costaGTQuarterHalfSquare)) ∧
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
            (∃ M L : ℝ, 0 ≤ M ∧ 0 ≤ L ∧
              (∀ x ∈ Icc (-(1/128:ℝ)) (1/128), DifferentiableAt ℝ (costaGTTangentialRobinData K' Q) x) ∧
              costaGTRealHolderBound (Icc (-(1/128:ℝ)) (1/128)) K'.alpha M L
                (deriv (costaGTTangentialRobinData K' Q))) ∧
            (∃ C : ℝ≥0, ∃ F : CostaGTPlane → ℝ,
              HolderOnWith C K.alpha F costaGTQuarterHalfSquare ∧
              (∀ z ∈ interior costaGTQuarterHalfSquare,
                let y := costaGTSpatialDilation (1/4) z
                F z = fderiv ℝ Q.source y (1,0) -
                  fderiv ℝ Q.a11 y (1,0) * W.problem.solutionHessian y ![(1,0),(1,0)] -
                  fderiv ℝ Q.a12 y (1,0) * (W.problem.solutionHessian y ![(1,0),(0,1)] +
                    W.problem.solutionHessian y ![(0,1),(1,0)]) -
                  fderiv ℝ Q.a22 y (1,0) * W.problem.solutionHessian y ![(0,1),(0,1)]) ∧
              (∀ z ∈ interior costaGTQuarterHalfSquare,
                ∀ f ∈ [Q.source,Q.a11,Q.a12,Q.a22],
                  DifferentiableAt ℝ f (costaGTSpatialDilation (1/4) z)) ∧
              (∀ z ∈ interior costaGTQuarterHalfSquare,
                let y := costaGTSpatialDilation (1/4) z
                Q.a11 y * fderiv ℝ W.problem.solutionHessian y (1,0) ![(1,0),(1,0)] +
                  Q.a12 y * (fderiv ℝ W.problem.solutionHessian y (1,0) ![(1,0),(0,1)] +
                    fderiv ℝ W.problem.solutionHessian y (1,0) ![(0,1),(1,0)]) +
                  Q.a22 y * fderiv ℝ W.problem.solutionHessian y (1,0) ![(0,1),(0,1)] = F z)) ∧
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
  have hglobal0 := costaArticle_constructed_C3Holder_differentiatedBoundary_and_bulkEquation H α hp hl D ha he N I O
  obtain ⟨δ,M,ρ₀,hδ,hM,hρ₀,K,hKα,K',hK',B,hglobal⟩ := hglobal0
  refine ⟨δ,M,ρ₀,hδ,hM,hρ₀,K,hKα,K',hK',B,?_⟩
  intro e he' hr
  letI := costaExteriorChartedSpace H e.val e.property.1 hr
  letI := costaExteriorChartedSpace_isManifold H e.val e.property.1 hr
  have hselected := hglobal e he' hr
  obtain ⟨u,hu,heq,hbc,hgeo,hends,hcharts⟩ := hselected
  refine ⟨u,hu,heq,hbc,hgeo,hends,?_⟩
  intro p hp'
  have hchart0 := hcharts p hp'
  obtain ⟨W,hcenter,hrho,hC3,hholder,Q,hsol,hgrad,hhess,hb1,hb2,hc,hmatrix,hcontrols,hregular,hrobinHolder,hbulk,hrobin⟩ := hchart0
  obtain ⟨C,hC⟩ := hholder
  have hV0 := costaGTQuarter_tangentialDerivative_C2Holder K.alpha C
    (fun q => W.problem.solution (costaGTSpatialDilation (1/4) q)) hC3 hC
  obtain ⟨hV,hVeq,hVH⟩ := hV0
  have hread (z : CostaGTPlane) (hz : z ∈ costaGTQuarterHalfSquare) :
      fderivWithin ℝ (fun q => W.problem.solution (costaGTSpatialDilation (1/4) q))
        costaGTQuarterHalfSquare z (1,0) =
      (1/4:ℝ) * W.problem.solutionGradient (costaGTSpatialDilation (1/4) z) (1,0) := by
    have hder := costaGTQuarter_compWithinDerivative W.problem.solution W.problem.solutionGradient
      (costaGTFlatObliqueProblem_solution_hasFDerivWithinAt K W.problem) z hz
    rw [hder.fderivWithin (costaGTQuarter_uniqueDiffOn z hz)]
    simp [smul_eq_mul]
  exact ⟨W,hcenter,hrho,hC3,⟨C,hC⟩,⟨hV,hread,hVH⟩,Q,hsol,hgrad,hhess,hb1,hb2,hc,hmatrix,hcontrols,hregular,hrobinHolder,hbulk,hrobin⟩

end SteklovLean.Costa
