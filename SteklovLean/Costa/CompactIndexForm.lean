module

public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
public import Mathlib.Analysis.Calculus.DerivativeTest
public import Mathlib.Analysis.Calculus.FDeriv.ContinuousMultilinearMap
public import Mathlib.Analysis.Complex.OpenMapping
public import Mathlib.Analysis.InnerProductSpace.NormPow
public import Mathlib.Analysis.Normed.Module.Normalize
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.Basic.Real.Sign
public import Mathlib.Data.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
public import Mathlib.Topology.Compactification.OnePoint.Basic
public import Mathlib.Topology.Homotopy.Lifting
public import SteklovLean.Costa.ArticleConformalArea
public import SteklovLean.Costa.CostaIndexChartMeasure
public import SteklovLean.Costa.IndexCostaPatchGradient
public import SteklovLean.Costa.SaddleGraphAreaMeasure

@[expose] public section

/-!
# The second variation form on the compactified torus

For a `C¹` function `u` on the whole torus, the second variation of the Costa
surface at the restriction of `u` equals the flat form
`∫ (|∇u|² - V u²)` over the torus, with `V` the compactified potential.
-/

noncomputable section
namespace SteklovLean.Costa
open MeasureTheory Set Filter Topology Manifold Metric
open scoped ContDiff Manifold ENNReal NNReal
local notation "J" => 𝓘(ℝ, ℂ)
local notation "T" => CostaParameterTorus
local notation "Q" => costaRegularTorusOpen
local notation "π₀" => costaTorusProjection
local notation "ν" => costaTorusHaarProbability
set_option maxHeartbeats 1000000

theorem costaHaar_singleton (p : T) : ν {p} = 0 := by
  obtain ⟨c, rfl⟩ : ∃ c : ℂ, π₀ c = p := ⟨Quotient.out p, Quotient.out_eq p⟩
  have h := (costaArticle_flat_patch_projection (isCompact_singleton (x := c)) c
    (singleton_subset_iff.mpr (mem_ball_self (by norm_num)))).measure_preimage
    MeasurableSet.univ.nullMeasurableSet
  simpa using h.symm

theorem costaRegularTorus_compl_null : ν (costaRegularTorusOpen : Set T)ᶜ = 0 := by
  have h : (costaRegularTorusOpen : Set T)ᶜ ⊆
      {(0 : T)} ∪ {((1/2 : ℂ) : T)} ∪ {((Complex.I/2 : ℂ) : T)} := by
    intro q hq
    by_contra hn
    simp only [mem_union, mem_singleton_iff, not_or] at hn
    exact hq ⟨hn.1.1, hn.1.2, hn.2⟩
  refine measure_mono_null h (measure_union_null (measure_union_null ?_ ?_) ?_) <;>
    exact costaHaar_singleton _

/-- The inverse conformal factor turns the area of the Costa surface into the
flat area of the torus. -/
theorem costaArea_withDensity :
    costaInducedAreaMeasure.withDensity
      (fun q => ENNReal.ofReal (costaConformalMetricFactor q)⁻¹) =
      Measure.comap (Subtype.val : Q → T) ν := by
  have hF : Measurable fun q : Q => ENNReal.ofReal (costaConformalMetricFactor q)⁻¹ :=
    contMDiff_costaConformalMetricFactor.continuous.measurable.inv.ennreal_ofReal
  have hloc (q : Q) : ∃ V : Set Q, V ∈ 𝓝 q ∧ MeasurableSet V ∧
      (costaInducedAreaMeasure.withDensity
        (fun q => ENNReal.ofReal (costaConformalMetricFactor q)⁻¹)).restrict V =
      (Measure.comap (Subtype.val : Q → T) ν).restrict V := by
    let e := chartAt ℂ q
    let z := Quotient.out (q : T)
    have he : e q = z := costa_source_chart_center q
    have hzt : z ∈ e.target := he ▸ e.map_source (mem_chart_source ℂ q)
    have hSo : IsOpen (e.source ∩ e ⁻¹' ball z (1/4)) := e.isOpen_inter_preimage isOpen_ball
    refine ⟨_, hSo.mem_nhds ⟨mem_chart_source ℂ q, by
      rw [mem_preimage, he]; exact mem_ball_self (by norm_num)⟩, hSo.measurableSet, ?_⟩
    refine Measure.ext fun A' hA' => ?_
    rw [Measure.restrict_apply hA', Measure.restrict_apply hA']
    let A := A' ∩ (e.source ∩ e ⁻¹' ball z (1/4))
    have hAm : MeasurableSet A := hA'.inter hSo.measurableSet
    have hA : A ⊆ e.source ∩ e ⁻¹' ball z (1/4) := inter_subset_right
    change (costaInducedAreaMeasure.withDensity _) A = Measure.comap _ ν A
    let B : Set ℂ := e.target ∩ e.symm ⁻¹' A
    have hB : MeasurableSet B := by
      have h1 : B = Subtype.val '' ((fun y : e.target => e.symm y) ⁻¹' A) := by
        ext y
        constructor
        · rintro ⟨h, h'⟩; exact ⟨⟨y, h⟩, h', rfl⟩
        · rintro ⟨y, h, rfl⟩; exact ⟨y.property, h⟩
      rw [h1]
      exact e.open_target.measurableSet.subtype_image
        ((continuousOn_iff_continuous_domRestrict.mp e.continuousOn_symm).measurable hAm)
    have hBb : B ⊆ ball z (1/4) := by
      rintro y ⟨hy, hyA⟩
      have := (hA hyA).2
      rwa [mem_preimage, e.right_inv hy] at this
    have hproj {y : ℂ} (hy : y ∈ e.target) : (e.symm y).val = π₀ y :=
      costa_source_chart_inverse_projection q hy
    have hval : (Subtype.val '' A : Set T) = π₀ '' B := by
      ext p
      constructor
      · rintro ⟨x, hx, rfl⟩
        have hxs := (hA hx).1
        refine ⟨e x, ⟨e.map_source hxs, by rwa [mem_preimage, e.left_inv hxs]⟩, ?_⟩
        rw [← hproj (e.map_source hxs), e.left_inv hxs]
      · rintro ⟨y, hy, rfl⟩
        exact ⟨e.symm y, hy.2, hproj hy.1⟩
    have hemb : MeasurableEmbedding (Subtype.val : Q → T) :=
      MeasurableEmbedding.subtype_coe costaRegularTorusOpen.isOpen.measurableSet
    have hvm : MeasurableSet (Subtype.val '' A : Set T) := hemb.measurableSet_image.mpr hAm
    have hright : Measure.comap (Subtype.val : Q → T) ν A = volume B := by
      rw [hemb.comap_apply]
      have h := (costaTorusProjection_measurePreserving_quarter_ball_restrict z hvm).measure_preimage
        MeasurableSet.univ.nullMeasurableSet
      have hs : (Subtype.val '' A : Set T) ⊆ π₀ '' ball z (1/4) := by
        rw [hval]; exact image_mono hBb
      rw [preimage_univ, Measure.restrict_apply_univ, Measure.restrict_apply_univ,
        inter_eq_right.mpr hs] at h
      rw [← h]
      congr 1
      ext y
      rw [hval]
      constructor
      · rintro ⟨hy, w, hw, hwy⟩
        exact (costaTorusProjection_injOn_quarter_ball z (hBb hw) hy hwy) ▸ hw
      · exact fun hy => ⟨hBb hy, y, hy, rfl⟩
    rw [hright, withDensity_apply _ hAm,
      costaInducedAreaMeasure_lintegral_chart q hAm (fun x hx => (hA hx).1) _ hF,
      saddleGraphBasisHaar_eq_volume, ← setLIntegral_one, ← lintegral_indicator hB,
      ← lintegral_indicator (by simpa using e.open_target.measurableSet)]
    refine lintegral_congr fun y => ?_
    have htar : (extChartAt J q).target = e.target := by simp [e]
    have hsym : ((extChartAt J q).symm : ℂ → Q) = e.symm := by simp [e]
    rw [htar, hsym]
    by_cases hy : y ∈ e.target
    · rw [indicator_of_mem hy]
      by_cases hyA : e.symm y ∈ A
      · rw [indicator_of_mem hyA, indicator_of_mem (show y ∈ B from ⟨hy, hyA⟩)]
        have h1 := costaIndex_preferredChartDensity q (e.symm y) (e.map_target hy)
        have h2 : extChartAt J q (e.symm y) = y := by simpa [e] using e.right_inv hy
        rw [h2] at h1
        have h3 := costaConformalMetricFactor_pos (e.symm y)
        rw [h1, ← ENNReal.ofReal_mul (inv_nonneg.mpr h3.le), inv_mul_cancel₀ h3.ne',
          ENNReal.ofReal_one]
      · rw [indicator_of_notMem hyA, zero_mul, indicator_of_notMem fun h => hyA h.2]
    · rw [indicator_of_notMem hy, indicator_of_notMem fun h => hy h.1]
  choose V hV hVm hVe using hloc
  obtain ⟨s, hs, hsu⟩ := TopologicalSpace.countable_cover_nhds hV
  exact (Measure.ext_iff_of_biUnion_eq_univ hs hsu).mpr fun q _ => hVe q

/-- The density `|∇u|² - V u²` for the flat metric of the torus. -/
def costaCompactDensity (u : T → ℝ) (q : T) : ℝ :=
  (fderiv ℝ (u ∘ π₀) (Quotient.out q) 1)^2 + (fderiv ℝ (u ∘ π₀) (Quotient.out q) Complex.I)^2 -
    costaCompactifiedPotential q * u q^2

/-- The quadratic form of `-J` on the compactified torus. -/
def costaCompactForm (u : T → ℝ) : ℝ := ∫ q, costaCompactDensity u q ∂ν

theorem costaSecondVariationDensity_flat {u : T → ℝ}
    (hu : ContMDiff J 𝓘(ℝ, ℝ) 1 (fun q : Q => u q.val)) (q : Q) :
    costaSecondVariationDensity (fun q : Q => u q.val) q =
      (costaConformalMetricFactor q)⁻¹ * costaCompactDensity u q.val := by
  let z := Quotient.out (q : T)
  have hzt : z ∈ (chartAt ℂ q).target := by
    have h := (chartAt ℂ q).map_source (mem_chart_source ℂ q)
    rwa [costa_source_chart_center q] at h
  have hg : costaIndexPatchTest (fun q : Q => u q.val) q =ᶠ[𝓝 z] u ∘ π₀ := by
    filter_upwards [(chartAt ℂ q).open_target.mem_nhds hzt] with y hy
    exact congrArg u (costa_source_chart_inverse_projection q hy)
  have hz : (u ∘ π₀) z = u q.val := congrArg u (Quotient.out_eq (q : T))
  have h0 := costaConformalMetricFactor_pos q
  rw [← costaIndexPatchTest_normDet_hessian _ hu,
    costaIndexNormalPatch_normDet_hessian _ _ (costaIndexPatchTest_differentiable _ hu q),
    hg.fderiv_eq, hg.eq_of_nhds, hz]
  simp only [costaIndexCoverDirection, map_smul, smul_eq_mul, mul_pow, inv_pow,
    Real.sq_sqrt h0.le, costaCompactDensity, costaCompactifiedPotential_eq_geometric]
  have e0 : Complex.orthonormalBasisOneI 0 = 1 := by simp
  have e1 : Complex.orthonormalBasisOneI 1 = Complex.I := by simp
  rw [e0, e1]
  change _ = _ * ((fderiv ℝ (u ∘ π₀) z 1)^2 + (fderiv ℝ (u ∘ π₀) z Complex.I)^2 - _)
  field_simp

/-- **The second variation is conformally invariant**: the form of the
surface at the restriction of `u` is the flat form of `u` on the torus. -/
theorem costaSecondVariationForm_flat {u : T → ℝ}
    (hu : ContMDiff J 𝓘(ℝ, ℝ) 1 (fun q : Q => u q.val)) :
    costaSecondVariationForm (fun q : Q => u q.val) = costaCompactForm u := by
  have hF : Measurable fun q : Q => ENNReal.ofReal (costaConformalMetricFactor q)⁻¹ :=
    contMDiff_costaConformalMetricFactor.continuous.measurable.inv.ennreal_ofReal
  have hemb : MeasurableEmbedding (Subtype.val : Q → T) :=
    MeasurableEmbedding.subtype_coe costaRegularTorusOpen.isOpen.measurableSet
  have h := integral_withDensity_eq_integral_toReal_smul (μ := costaInducedAreaMeasure) hF
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) (fun q : Q => costaCompactDensity u q.val)
  rw [costaArea_withDensity] at h
  unfold costaSecondVariationForm costaCompactForm
  calc _ = ∫ q : Q, costaCompactDensity u q.val ∂Measure.comap (Subtype.val : Q → T) ν := by
        rw [h]
        refine integral_congr_ae (Eventually.of_forall fun q => ?_)
        simp only [costaSecondVariationDensity_flat hu q, smul_eq_mul,
          ENNReal.toReal_ofReal (inv_nonneg.mpr (costaConformalMetricFactor_pos q).le)]
    _ = ∫ q in (costaRegularTorusOpen : Set T), costaCompactDensity u q ∂ν :=
        integral_subtype_comap costaRegularTorusOpen.isOpen.measurableSet _
    _ = _ := by
        rw [Measure.restrict_eq_self_of_ae_mem]
        exact measure_eq_zero_iff_ae_notMem.mp costaRegularTorus_compl_null |>.mono
          fun q hq => not_not.mp hq

end SteklovLean.Costa
