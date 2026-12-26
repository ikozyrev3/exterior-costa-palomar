module

public import SteklovLean.Costa.MeridianSourceNormAbsorb
public import SteklovLean.Costa.UniformNonvanishingSelection

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open CostaChallenge Set Metric Manifold Complex
open scoped NNReal ContDiff Manifold Topology RealInnerProductSpace
set_option maxHeartbeats 12000000
set_option synthInstance.maxHeartbeats 1000000
set_option maxSynthPendingDepth 8
set_option linter.style.haveILetI false

/-- A small solution whose norm dominates the hole radius has a uniformly
nonvanishing value relative to its norm at an actual interior lift point. -/
theorem costaMeridian_large_solution_has_interior_nonvanishing
    (H : HoffmanMeeks1985CostaEmbeddedness) (D : CostaBackground)
    (ha : costaChallengeIsArticleBackground D) (α : ℝ≥0) (hα : 0 < α) (hα1 : α < 1)
    (O : GilbargTrudinger1983FlatObliqueSchauderHolder)
    (I : GilbargTrudinger1983InteriorSchauder) :
    ∃ η > 0, ∃ δ > 0, ∃ B > 0,
    ∀ ε (hε : 0 < ε), ε < δ → ∀ hr : ε < costaExteriorAtlasRadius H,
      ∀ hcut : ε < costaUniformSequenceCutoff H,
      ∀ hnormal : ε < costaBoundaryNormalRadius H,
      ∀ hscale : ε < costaArticleScaleRadius H,
      ∀ htarget : ε < costaWeightedSourceValueHolderRadius H,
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
      2*B*ε ≤ ‖u‖ →
      ∃ z : costaPhysicalHoleInteriorLift ε,
        ‖u‖/(4*B) ≤ ‖u.val.1 (costaPhysicalHoleInteriorReading ε z)‖ := by
  obtain ⟨η,hη,δ,hδ,B,hB,hestimate⟩ :=
    costaMeridian_source_norm_absorb_quadratic H D ha α hα hα1 O I
  refine ⟨η,hη,δ,hδ,B,hB,?_⟩
  intro ε hε heps hatlas hcut hnormal hscale htarget
  letI := costaExteriorChartedSpace H ε hε hatlas
  letI := costaExteriorChartedSpace_isManifold H ε hε hatlas
  intro u hu hres hbc hlarge
  have hnorm : 0 < ‖u‖ := lt_of_lt_of_le (by positivity : 0 < 2*B*ε) hlarge
  have hbound := hestimate ε hε heps hatlas hcut hnormal hscale htarget u hu hres hbc
  have hvalue : ‖u‖/(2*B) ≤ ‖u.val.1‖ := by
    apply (div_le_iff₀ (by positivity : 0 < 2*B)).2
    nlinarith only [hbound,hlarge]
  have hc : 0 < ‖u‖/(2*B) := by positivity
  obtain ⟨q,hq⟩ := costa_exists_point_norm_ge_of_continuousMap_norm_ge u.val.1 hc hvalue
  obtain ⟨z,hz⟩ := costa_actual_source_nonvanishing_has_interior_reading H ε hε hnormal α u
    (‖u‖/(2*B)) hc q hq
  refine ⟨z,?_⟩
  convert hz using 1 <;> ring

/-- The same selection for the normalized actual source, without assuming a
separate linear Step 1 estimate. -/
theorem costaMeridian_large_solution_has_normalized_interior_nonvanishing
    (H : HoffmanMeeks1985CostaEmbeddedness) (D : CostaBackground)
    (ha : costaChallengeIsArticleBackground D) (α : ℝ≥0) (hα : 0 < α) (hα1 : α < 1)
    (O : GilbargTrudinger1983FlatObliqueSchauderHolder)
    (I : GilbargTrudinger1983InteriorSchauder) :
    ∃ η > 0, ∃ δ > 0, ∃ B > 0,
    ∀ ε (hε : 0 < ε), ε < δ → ∀ hr : ε < costaExteriorAtlasRadius H,
      ∀ hcut : ε < costaUniformSequenceCutoff H,
      ∀ hnormal : ε < costaBoundaryNormalRadius H,
      ∀ hscale : ε < costaArticleScaleRadius H,
      ∀ htarget : ε < costaWeightedSourceValueHolderRadius H,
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
      2*B*ε ≤ ‖u‖ →
      ∃ z : costaPhysicalHoleInteriorLift ε,
        1/(4*B) ≤ ‖((‖u‖⁻¹ • u).val.1) (costaPhysicalHoleInteriorReading ε z)‖ := by
  obtain ⟨η,hη,δ,hδ,B,hB,hselect⟩ :=
    costaMeridian_large_solution_has_interior_nonvanishing H D ha α hα hα1 O I
  refine ⟨η,hη,δ,hδ,B,hB,?_⟩
  intro ε hε heps hatlas hcut hnormal hscale htarget
  letI := costaExteriorChartedSpace H ε hε hatlas
  letI := costaExteriorChartedSpace_isManifold H ε hε hatlas
  intro u hu hres hbc hlarge
  have hnorm : 0 < ‖u‖ := lt_of_lt_of_le (by positivity : 0 < 2*B*ε) hlarge
  obtain ⟨z,hz⟩ := hselect ε hε heps hatlas hcut hnormal hscale htarget u hu hres hbc hlarge
  refine ⟨z,?_⟩
  have hmul := mul_le_mul_of_nonneg_left hz (inv_nonneg.mpr hnorm.le)
  have hnormsmul : ‖((‖u‖⁻¹ • u).val.1) (costaPhysicalHoleInteriorReading ε z)‖ =
      ‖u‖⁻¹ * ‖u.val.1 (costaPhysicalHoleInteriorReading ε z)‖ := by
    change ‖‖u‖⁻¹ • u.val.1 (costaPhysicalHoleInteriorReading ε z)‖ = _
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hnorm)]
  rw [hnormsmul]
  calc
    _ = ‖u‖⁻¹ * (‖u‖/(4*B)) := by field_simp [ne_of_gt hnorm]
    _ ≤ _ := hmul

end SteklovLean.Costa
