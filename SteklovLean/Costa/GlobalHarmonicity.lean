module

public import Mathlib.Analysis.InnerProductSpace.Completion
public import Mathlib.Analysis.InnerProductSpace.OfNorm
public import Mathlib.Analysis.InnerProductSpace.Trace
public import Mathlib.Geometry.Manifold.Algebra.Structures
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion
public import SteklovLean.Costa.TorusImmersion
public import SteklovLean.ImmersionSecondFundamentalFormSymmetry

@[expose] public section

/-! Harmonicity of the actual global map and the chart representative of its geometric immersion. -/
noncomputable section
namespace SteklovLean.Costa
open Complex Set Filter Manifold InnerProductSpace
open scoped Topology Manifold ContDiff

instance costaLatticeClosed : IsClosed (squareLattice.toAddSubgroup : Set ℂ) :=
  squarePeriods.isClosed_lattice

instance costaTorusT2Space : T2Space CostaParameterTorus := inferInstance

lemma harmonicAt_costaGlobalParametrization_coord {z : ℂ} (hz : z ∈ costaRegularParameters)
    (j : Fin 3) : HarmonicAt (fun w ↦ costaGlobalParametrization w j) z := by
  fin_cases j
  · exact ((analyticAt_costaFirstPrimitive hz).sub analyticAt_const).harmonicAt_re
  · exact ((analyticAt_costaSecondPrimitive hz).sub analyticAt_const).harmonicAt_re
  · exact harmonicAt_costaVerticalLogPotential hz

lemma harmonicAt_pi_three {f : ℂ → (Fin 3 → ℝ)} {z : ℂ}
    (hf : ∀ j, HarmonicAt (fun w ↦ f w j) z) : HarmonicAt f z := by
  let L (j : Fin 3) : ℝ →L[ℝ] (Fin 3 → ℝ) :=
    ContinuousLinearMap.pi fun k ↦ if k = j then ContinuousLinearMap.id ℝ ℝ else 0
  have h := (((hf 0).comp_CLM (L 0)).add ((hf 1).comp_CLM (L 1))).add ((hf 2).comp_CLM (L 2))
  have he : (fun w ↦ L 0 (f w 0) + L 1 (f w 1) + L 2 (f w 2)) = f := by
    funext w j
    fin_cases j <;> simp [L]
  change HarmonicAt (fun w ↦ L 0 (f w 0) + L 1 (f w 1) + L 2 (f w 2)) z at h
  rw [he] at h
  exact h

lemma harmonicAt_costaGlobalParametrization {z : ℂ} (hz : z ∈ costaRegularParameters) :
    HarmonicAt costaGlobalParametrization z :=
  harmonicAt_pi_three (harmonicAt_costaGlobalParametrization_coord hz)

lemma harmonicAt_costaEuclideanCover {z : ℂ} (hz : z ∈ costaRegularParameters) :
    HarmonicAt costaEuclideanCover z :=
  (harmonicAt_costaGlobalParametrization hz).comp_CLM costaAmbientCoordinates.toContinuousLinearMap

lemma costa_immersionInChart_eventuallyEq (q : costaRegularTorusOpen) :
    SteklovLean.ImmersionSecondFundamentalFormSymmetry.immersionInChart costaTorusC2Immersion q
      =ᶠ[nhds (Quotient.out (q : CostaParameterTorus))] costaEuclideanCover := by
  have ht := (chartAt ℂ q).map_source (mem_chart_source ℂ q)
  rw [costa_source_chart_center] at ht
  filter_upwards [(chartAt ℂ q).open_target.mem_nhds ht] with w hw
  exact costa_source_chart_readout q hw

lemma harmonicAt_costa_immersionInChart (q : costaRegularTorusOpen) :
    HarmonicAt (SteklovLean.ImmersionSecondFundamentalFormSymmetry.immersionInChart costaTorusC2Immersion q)
      (Quotient.out (q : CostaParameterTorus)) := by
  have hq : (q : CostaParameterTorus) ∈ costaRegularTorusDomain := q.property
  have hz : Quotient.out (q : CostaParameterTorus) ∈ costaRegularParameters :=
    (mem_costaRegularTorusDomain _).mp (by simpa only [Quotient.out_eq] using hq)
  exact (harmonicAt_congr_nhds (costa_immersionInChart_eventuallyEq q)).mpr (harmonicAt_costaEuclideanCover hz)

lemma costa_chart_hessian_trace_zero (q : costaRegularTorusOpen) :
    let f := SteklovLean.ImmersionSecondFundamentalFormSymmetry.immersionInChart costaTorusC2Immersion q
    let z := Quotient.out (q : CostaParameterTorus)
    fderiv ℝ (fun w ↦ fderiv ℝ f w 1) z 1 + fderiv ℝ (fun w ↦ fderiv ℝ f w I) z I = 0 := by
  let f := SteklovLean.ImmersionSecondFundamentalFormSymmetry.immersionInChart costaTorusC2Immersion q
  let z := Quotient.out (q : CostaParameterTorus)
  have hf : ContDiffAt ℝ 2 f z := (harmonicAt_costa_immersionInChart q).1
  have hd : DifferentiableAt ℝ (fderiv ℝ f) z :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hs (v : ℂ) : fderiv ℝ (fun w ↦ fderiv ℝ f w v) z v = fderiv ℝ (fderiv ℝ f) z v v := by
    rw [fderiv_clm_apply hd (differentiableAt_const v)]
    simp
  change fderiv ℝ (fun w ↦ fderiv ℝ f w 1) z 1 + fderiv ℝ (fun w ↦ fderiv ℝ f w I) z I = 0
  rw [hs, hs]
  have h := (harmonicAt_costa_immersionInChart q).2.eq_of_nhds
  simpa [laplacian_eq_iteratedFDeriv_complexPlane, iteratedFDeriv_two_apply, f, z] using h

open SteklovLean.ImmersionNormalProjection
open SteklovLean.ImmersionPointwiseSecondFundamentalForm
open SteklovLean.ImmersionSecondFundamentalFormSymmetry
open SteklovLean.ImmersionGaussFormula

set_option backward.isDefEq.respectTransparency false in
lemma costa_second_fundamental_form_in_chart (q : costaRegularTorusOpen) (v w : ℂ) :
    (pointwiseSecondFundamentalForm costaTorusC2Immersion q v w : CostaAmbient) =
      normalComponent costaTorusC2Immersion q
        (fderiv ℝ (fun z ↦ fderiv ℝ (immersionInChart costaTorusC2Immersion q) z v)
          (Quotient.out (q : CostaParameterTorus)) w) := by
  rw [pointwiseSecondFundamentalForm_apply, pointwiseSecondFundamentalFormNormalRaw_coe]
  change normalComponent costaTorusC2Immersion q
    (ambientPushforwardDifferential costaTorusC2Immersion (tangentExtension q v) q w) = _
  rw [ambientPushforwardDifferential_tangentExtension_eq_sndFDeriv]
  simp only [modelWithCornersSelf_coe, Set.range_id, fderivWithin_univ]
  change normalComponent costaTorusC2Immersion q
    (fderiv ℝ (fun z ↦ fderiv ℝ (immersionInChart costaTorusC2Immersion q) z v)
      (chartAt ℂ q q) w) = _
  rw [costa_source_chart_center]

lemma costa_second_fundamental_form_coordinate_trace_zero (q : costaRegularTorusOpen) :
    (pointwiseSecondFundamentalForm costaTorusC2Immersion q (1 : ℂ) (1 : ℂ) : CostaAmbient) +
      (pointwiseSecondFundamentalForm costaTorusC2Immersion q I I : CostaAmbient) = 0 := by
  rw [costa_second_fundamental_form_in_chart, costa_second_fundamental_form_in_chart,
    ← map_add, costa_chart_hessian_trace_zero, map_zero]

end SteklovLean.Costa
