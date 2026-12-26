module

public import SteklovLean.Costa.MeridianActualPrincipalOneSidedJet
public import SteklovLean.Costa.MeridianChartAccelerationOneSidedJet
public import SteklovLean.Costa.MeridianNonlinearTraceBoundaryHessian

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open CostaChallenge Complex Set Metric Filter Manifold
open scoped NNReal ENNReal ContDiff Topology RealInnerProductSpace Manifold
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 20000
set_option maxSynthPendingDepth 8

/-- Finitely many continuous one-sided jets with Hölder derivatives admit
common bounds for their horizontal derivative traces on the compact inner
half-square. -/
theorem costaGT_finite_oneSidedJets_tangentialBounds
    (α : ℝ≥0) (fs : List (CostaGTPlane → ℝ))
    (hjets : ∀ f ∈ fs, ∃ C : ℝ≥0, ∃ Df : CostaGTPlane → CostaGTPlane →L[ℝ] ℝ,
      ContinuousOn f costaGTOuterHalfSquare ∧ ContinuousOn Df costaGTOuterHalfSquare ∧
      HolderOnWith C α Df costaGTInnerHalfSquare ∧
      ∀ z ∈ costaGTOuterHalfSquareInterior, HasFDerivAt f (Df z) z) :
    ∃ MC LC : ℝ, 0 ≤ MC ∧ 0 ≤ LC ∧
      ∀ f ∈ fs, ∃ Df : CostaGTPlane → CostaGTPlane →L[ℝ] ℝ,
        ContinuousOn f costaGTOuterHalfSquare ∧ ContinuousOn Df costaGTOuterHalfSquare ∧
        (∀ z ∈ costaGTOuterHalfSquareInterior, HasFDerivAt f (Df z) z) ∧
        (∀ z ∈ costaGTInnerHalfSquare, ‖Df z (1,0)‖ ≤ MC) ∧
        ∀ x ∈ costaGTInnerHalfSquare, ∀ y ∈ costaGTInnerHalfSquare,
          dist (Df x (1,0)) (Df y (1,0)) ≤ LC * dist x y ^ (α : ℝ) := by
  induction fs with
  | nil =>
    exact ⟨0,0,le_rfl,le_rfl,by simp⟩
  | cons f fs ih =>
    obtain ⟨C,Df,hf,hDf,hDfh,hder⟩ := hjets f (by simp)
    obtain ⟨MC,LC,hMC,hLC,htail⟩ := ih (by intro g hg; exact hjets g (by simp [hg]))
    have hsub : costaGTInnerHalfSquare ⊆ costaGTOuterHalfSquare := by
      intro z hz
      exact (costaGTInnerHalfSquare_tangential_overlap 0 (by norm_num) hz).1
    let E : (CostaGTPlane →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (1,0)
    have heval : ContinuousOn (fun z => Df z (1,0)) costaGTInnerHalfSquare := by
      simpa [E,Function.comp_def] using E.continuous.comp_continuousOn (hDf.mono hsub)
    have hcompact : IsCompact costaGTInnerHalfSquare := isCompact_Icc.prod isCompact_Icc
    obtain ⟨M,hM⟩ := hcompact.exists_bound_of_continuousOn heval
    have hevalH : HolderOnWith (‖E‖₊ * C) α (fun z => Df z (1,0)) costaGTInnerHalfSquare := by
      have hE : LipschitzOnWith ‖E‖₊ E Set.univ := E.lipschitz.lipschitzOnWith
      simpa [E,Function.comp_def] using hE.holderOnWith.comp hDfh (by intro x hx; trivial)
    refine ⟨max MC M,max LC (‖E‖₊ * C : ℝ),le_trans hMC (le_max_left _ _),
      le_trans hLC (le_max_left _ _),?_⟩
    intro g hg
    simp only [List.mem_cons] at hg
    rcases hg with rfl | hg
    · refine ⟨Df,hf,hDf,hder,?_,?_⟩
      · intro z hz
        exact (hM z hz).trans (le_max_right _ _)
      · intro x hx y hy
        exact (hevalH.dist_le hx hy).trans (mul_le_mul_of_nonneg_right
          (le_max_right _ _) (Real.rpow_nonneg dist_nonneg _))
    · obtain ⟨Dg,hg,hDg,hgder,hbound,hholder⟩ := htail g hg
      refine ⟨Dg,hg,hDg,hgder,?_,?_⟩
      · intro z hz
        exact (hbound z hz).trans (le_max_left _ _)
      · intro x hx y hy
        exact (hholder x hx y hy).trans (mul_le_mul_of_nonneg_right
          (le_max_left _ _) (Real.rpow_nonneg dist_nonneg _))

/-- The actual nonlinear chart has a Hölder tangential Hessian derivative:
the coefficient hypotheses of the difference-quotient argument are derived
from the exact chart geometry and the first-order oblique Schauder estimate. -/
theorem costaMeridian_actual_nonlinear_chart_boundary_hessian_tangential
    (D : CostaBackground) (ha : costaChallengeIsArticleBackground D)
    (H : HoffmanMeeks1985CostaEmbeddedness)
    (O : GilbargTrudinger1983FlatObliqueSchauderHolder)
    (K : CostaGTFlatObliqueControls) (R : ℝ) (hR : 0 < R) :
    ∃ η > 0, ∃ δ > 0, ∀ ε (hε : 0 < ε), ε < δ →
      ∀ hr : ε < costaExteriorAtlasRadius H,
      letI := costaExteriorChartedSpace H ε hε hr
      letI := costaExteriorChartedSpace_isManifold H ε hε hr
      ∀ (u : CostaPhysicalHoleWeightedSource H ε hε K.alpha), ‖u‖ < η →
      (∀ x : costaCarrierRegularSet ε,
        costaWeightedHoleJacobiContinuousOperator H ε hε K.alpha u x.val +
          costaRegularCarrierResidual D H ε hε K.alpha u x = 0) →
      (∀ p : costaRegularExteriorSet ε, SurfaceModel.IsBoundaryPoint p →
        costaChallengeTransportedEquation D
          (fun q : costaRegularExteriorSet ε => D.position q.val)
          (fun q : costaRegularExteriorSet ε => D.normal q.val)
          (fun q : costaRegularExteriorSet ε => costaChallengeWeightedValue H ε hε K.alpha u q.val)
          (fun q : costaRegularExteriorSet ε => D.theta q.val) p) →
      ∀ (t₀ : ℝ) (W : CostaActualGTChartAssembly H ε hε K.alpha u t₀ K), R ≤ W.rho →
      ∃ A : ℝ≥0, ∃ T : CostaGTPlane → (CostaGTPlane [×2]→L[ℝ] ℝ),
        HolderOnWith A K.alpha T costaGTQuarterHalfSquare ∧
        ∀ z ∈ costaGTQuarterHalfSquare,
          HasDerivAt (fun t : ℝ => W.problem.solutionHessian (costaGTSpatialDilation (1/4) z + (t,0))) (T z) 0 := by
  have hα1 : K.alpha ≤ 1 := by exact_mod_cast K.alpha_lt_one.le
  obtain ⟨Kq,hKq,B,η0,hη0,δ0,hδ0,hchart⟩ :=
    costaMeridian_actual_nonlinear_chart_boundary_hessian_of_oneSidedJet D ha H O K R hR
  obtain ⟨δs,hδs,es,hes,hsource⟩ :=
    costaActualGTChart_nonlinearSource_oneSidedHolderJet H D ha K.alpha K.alpha_pos hα1 K O
  obtain ⟨ep,hep,hprincipal⟩ :=
    costaActualGTChart_principalCoefficients_oneSidedHolderJets H D ha K.alpha K.alpha_pos hα1 K O
  refine ⟨min η0 δs,lt_min hη0 hδs,min δ0 (min es ep),lt_min hδ0 (lt_min hes hep),?_⟩
  intro ε hε he hr
  letI := costaExteriorChartedSpace H ε hε hr
  letI := costaExteriorChartedSpace_isManifold H ε hε hr
  intro u hu heq hbc t₀ W hRW
  have he0 : ε < δ0 := he.trans_le (min_le_left _ _)
  have hes' : ε < es := (he.trans_le (min_le_right _ _)).trans_le (min_le_left _ _)
  have hep' : ε < ep := (he.trans_le (min_le_right _ _)).trans_le (min_le_right _ _)
  have hu0 : ‖u‖ < η0 := hu.trans_le (min_le_left _ _)
  have hus : ‖u‖ ≤ δs := (hu.trans_le (min_le_right _ _)).le
  obtain ⟨Q,hsol,hgrad,hhess,hb1,hb2,hc,hmatrix,hcontrols,hderivative⟩ :=
    hchart ε hε he0 hr u hu0 heq hbc t₀ W hRW
  have hmatrix' : ∀ z (hz : z ∈ costaGTOuterHalfSquare),
      let ψ := costaGTPhysicalArticleMap W.gamma t₀ ε W.rho W.chart
      let E := costaGTPhysicalArticleMap_fderivEquiv ε hε W.rho W.rho_pos W.rho_le
        W.gamma W.gamma_smooth t₀ W.chart W.speed_lower W.acceleration_bound z hz
      let P := costaGTChartSymbolFrame E (fderiv ℝ (costaArticleSectionKernel D)
        (ψ z,ε*W.problem.solution z)) (costaGTPhysicalGradientFromJet ε E (W.problem.solutionGradient z))
      Q.a11 z = ε^2*W.rho^2*inner ℝ P.1 P.1 ∧
      Q.a12 z = ε^2*W.rho^2*inner ℝ P.1 P.2 ∧
      Q.a22 z = ε^2*W.rho^2*inner ℝ P.2 P.2 := by
    intro z hz
    exact ⟨(hmatrix z hz).1,(hmatrix z hz).2.1,(hmatrix z hz).2.2.1⟩
  have hsource' := hsource ε hε hes' u hus t₀ W Kq Q hKq hhess B B hcontrols
    (by intro z hz; exact (hmatrix z hz).2.2.2)
  have hprincipal' := hprincipal ε hε hep' u t₀ W Kq Q hKq hhess B B hcontrols hmatrix'
  have hjets : ∀ f ∈ [Q.source,Q.a11,Q.a12,Q.a22,Q.b1,Q.b2,Q.c],
      ∃ C : ℝ≥0, ∃ Df : CostaGTPlane → CostaGTPlane →L[ℝ] ℝ,
        ContinuousOn f costaGTOuterHalfSquare ∧ ContinuousOn Df costaGTOuterHalfSquare ∧
        HolderOnWith C K.alpha Df costaGTInnerHalfSquare ∧
        ∀ z ∈ costaGTOuterHalfSquareInterior, HasFDerivAt f (Df z) z := by
    intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hsource'
    · exact hprincipal' Q.a11 (by simp)
    · exact hprincipal' Q.a12 (by simp)
    · exact hprincipal' Q.a22 (by simp)
    all_goals
      first | rw [hb1] | rw [hb2] | rw [hc]
      refine ⟨0,0,continuousOn_const,continuousOn_const,?_,?_⟩
      · intro x hx y hy
        simp
      · intro z hz
        change HasFDerivAt (fun _ : CostaGTPlane => (0 : ℝ)) (0 : CostaGTPlane →L[ℝ] ℝ) z
        exact hasFDerivAt_const (0 : ℝ) z
  obtain ⟨MC,LC,hMC,hLC,hcoeff⟩ := costaGT_finite_oneSidedJets_tangentialBounds K.alpha _ hjets
  have hcq := hcoeff
  rw [← hKq] at hcq
  simpa only [hKq] using (hderivative MC LC hMC hLC hcq)

end SteklovLean.Costa
