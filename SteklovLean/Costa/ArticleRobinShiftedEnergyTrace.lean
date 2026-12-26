module

public import SteklovLean.Costa.ArticleRobinShiftedCompletion

@[expose] public section

/-! The uniform geometric Robin trace estimate controls the actual boundary
trace in the norm of the shifted-energy completion. This is the boundary
coercivity input for extending Robin forcing functionals to that completion. -/

noncomputable section
set_option linter.style.haveILetI false
namespace SteklovLean.Costa

open MeasureTheory
open scoped NNReal


/-- Fixed-hole variant with an explicit lower bound on the actual conformal
Robin coefficient. It controls the squared boundary trace by the shifted
energy norm for every admissible hole, with the precise factor
`epsilon⁻¹ * m`. -/
theorem costaArticlePhysicalHoleEnergySource_boundary_trace_l2_le_of_coefficient_lower_bound
    (hHM : HoffmanMeeks1985CostaEmbeddedness)
    (ε : ℝ) (hε : 0 < ε)
    (hεatlas : ε < costaBoundaryAtlasRadius hHM)
    (hεnormal : ε < costaBoundaryNormalRadius hHM)
    (α : ℝ≥0) (m : ℝ) (_hm : 0 < m)
    (hfactor : ∀ q : CostaPhysicalHoleBoundary ε,
      m ≤ Real.exp (costaConformalLogFactor
        (costaPhysicalBoundaryToRegular hHM ε hεatlas q)))
    (u : costaArticlePhysicalHoleEnergySource
      hHM ε hε hεatlas hεnormal α) :
    (ε⁻¹ * m) *
        ∫ q, (costaWeightedSourceBoundaryValue
          hHM ε hε α u.toSource q) ^ 2 ∂
          costaPhysicalHoleBoundaryRiemannianMeasure hHM ε hε hεatlas ≤
      ‖u‖ ^ 2 := by
  letI := costaPhysicalBoundaryChartedSpace hHM ε hε hεatlas
  letI := costaPhysicalBoundary_isManifold hHM ε hε hεatlas
  letI := costaBoundaryFlatRiemannianBundle hHM ε hε hεatlas
  letI := costaBoundaryFlatContinuousRiemannianBundle hHM ε hε hεatlas
  let μ := costaPhysicalHoleBoundaryRiemannianMeasure hHM ε hε hεatlas
  let trace := costaWeightedSourceBoundaryValue hHM ε hε α u.toSource
  letI : IsFiniteMeasure μ :=
    costaPhysicalHoleBoundaryRiemannianMeasure_isFinite hHM ε hε hεatlas
  have htraceCont : Continuous trace := trace.continuous
  have htraceInt : Integrable (fun q => trace q ^ 2) μ :=
    htraceCont.pow 2 |>.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have htraceScaledInt :
      Integrable (fun q => (ε⁻¹ * m) * trace q ^ 2) μ :=
    (continuous_const.mul (htraceCont.pow 2)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hrobin := costaArticleRobinBoundaryQuadraticDensity_rie_integrable_nonneg
    hHM ε hε hεatlas α u.toSource
  have hpoint (q : CostaPhysicalHoleBoundary ε) :
      (ε⁻¹ * m) * trace q ^ 2 ≤
        costaArticleRobinBoundaryQuadraticDensity hHM ε hε hεatlas α u.toSource q := by
    have hcoef : ε⁻¹ * m ≤ ε⁻¹ * Real.exp
        (costaConformalLogFactor (costaPhysicalBoundaryToRegular hHM ε hεatlas q)) :=
      mul_le_mul_of_nonneg_left (hfactor q) (inv_nonneg.mpr hε.le)
    calc
      _ ≤ (ε⁻¹ * Real.exp
          (costaConformalLogFactor (costaPhysicalBoundaryToRegular hHM ε hεatlas q))) *
          trace q ^ 2 := mul_le_mul_of_nonneg_right hcoef (sq_nonneg _)
      _ = costaArticleRobinBoundaryQuadraticDensity
          hHM ε hε hεatlas α u.toSource q := by
        simp [costaArticleRobinBoundaryQuadraticDensity, trace]
  have hboundary :
      (ε⁻¹ * m) * ∫ q, trace q ^ 2 ∂μ ≤
        costaArticlePhysicalHoleRobinBoundaryEnergy hHM ε hε hεatlas α u.toSource := by
    calc
      _ = ∫ q, (ε⁻¹ * m) * trace q ^ 2 ∂μ := by rw [integral_const_mul]
      _ ≤ ∫ q, costaArticleRobinBoundaryQuadraticDensity
          hHM ε hε hεatlas α u.toSource q ∂μ :=
        integral_mono htraceScaledInt hrobin.1 hpoint
      _ = costaArticlePhysicalHoleRobinBoundaryEnergy
          hHM ε hε hεatlas α u.toSource := by
        rfl
  have hinteriorNonneg :
      0 ≤ costaArticlePhysicalHoleShiftedInteriorEnergy
        hHM ε hε α u.toSource :=
    (costaArticlePhysicalHoleH1Energy_nonneg hHM ε hε α u.toSource).trans
      (costaArticlePhysicalHoleShiftedInteriorEnergy_controls_h1
        hHM ε hε α u.toSource)
  have hpairEnergy :
      costaArticlePhysicalHoleShiftedPairing
          hHM ε hε hεatlas α u.toSource u.toSource =
        costaArticlePhysicalHoleShiftedInteriorEnergy hHM ε hε α u.toSource +
          costaArticlePhysicalHoleRobinBoundaryEnergy
            hHM ε hε hεatlas α u.toSource :=
    costaArticlePhysicalHoleShiftedPairing_self_eq_energy
      hHM ε hε hεatlas α u.toSource
  have hnorm :
      costaArticlePhysicalHoleShiftedPairing
          hHM ε hε hεatlas α u.toSource u.toSource = ‖u‖ ^ 2 := by
    change costaArticlePhysicalHoleEnergyInner
      hHM ε hε hεatlas hεnormal α u u = ‖u‖ ^ 2
    exact real_inner_self_eq_norm_sq u
  have hboundaryLe :
      costaArticlePhysicalHoleRobinBoundaryEnergy
          hHM ε hε hεatlas α u.toSource ≤ ‖u‖ ^ 2 := by
    calc
      _ ≤ costaArticlePhysicalHoleShiftedInteriorEnergy
            hHM ε hε α u.toSource +
          costaArticlePhysicalHoleRobinBoundaryEnergy
            hHM ε hε hεatlas α u.toSource := by linarith
      _ = costaArticlePhysicalHoleShiftedPairing
            hHM ε hε hεatlas α u.toSource u.toSource := hpairEnergy.symm
      _ = ‖u‖ ^ 2 := hnorm
  calc
    _ ≤ costaArticlePhysicalHoleRobinBoundaryEnergy
        hHM ε hε hεatlas α u.toSource := hboundary
    _ ≤ ‖u‖ ^ 2 := hboundaryLe

end SteklovLean.Costa
