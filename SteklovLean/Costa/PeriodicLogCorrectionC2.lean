module

public import SteklovLean.Costa.ClosedKernelC2Regularity
public import SteklovLean.Costa.PeriodicLogWeakEquation

@[expose] public section

/-! Genuine C2 regularity of the correction from its smooth forcing and iterated Laplacian domain. -/
noncomputable section
namespace SteklovLean.Costa
open MeasureTheory Manifold InnerProductSpace Laplacian Filter
open scoped Topology ContDiff

lemma costaTorus_C2_of_contDiff_cover (f : CostaParameterTorus → ℝ) (hf : Continuous f)
    (hc : ContDiff ℝ 2 (f ∘ costaTorusProjection)) :
    ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) 2 f := by
  intro q
  apply contMDiffAt_iff.mpr
  refine ⟨hf.continuousAt, ?_⟩
  have h := hc.contDiffAt (x := Quotient.out q)
  apply ContDiffAt.contDiffWithinAt
  convert! h using 1
  · funext w
    change f ((costaTorusChart q).symm w) = _
    rw [costaTorusChart_symm]
    rfl
  · exact costaTorusChart_apply q


lemma costaTorusLogCorrectionForcing_cover_contDiff :
    ContDiff ℝ 2 (costaTorusLogCorrectionForcing ∘ costaTorusProjection) := by
  have h : ContDiff ℝ 2 (fun z : ℂ ↦ -1 - costaPeriodicLogResidualCover z) :=
    contDiff_const.sub (costaPeriodicLogResidualCover_contDiff.of_le (by simp))
  exact h

lemma costaTorusLogCorrectionForcing_C2 :
    ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) 2 costaTorusLogCorrectionForcing :=
  costaTorus_C2_of_contDiff_cover _ costaTorusLogCorrectionForcing.continuous
    costaTorusLogCorrectionForcing_cover_contDiff

def costaTorusLogCorrectionForcingC2 : costaCompactC2ScalarDomain :=
  ⟨costaTorusLogCorrectionForcing, costaTorusLogCorrectionForcing_C2⟩

lemma costaTorusLogCorrectionForcing_closed_domain :
    costaContinuousToHaarL2 costaTorusLogCorrectionForcing ∈ costaHaarLaplacianClosedRealization.domain :=
  LinearPMap.mem_domain_of_mem_graph
    (costaHaarLaplacianClosedRealization_graph_contains_C2 costaTorusLogCorrectionForcingC2)

lemma costaTorusLogCorrection_laplacian_in_domain :
    costaHaarLaplacianClosedRealization ⟨costaTorusLogCorrection, costaTorusLogCorrection_domain⟩ ∈
      costaHaarLaplacianClosedRealization.domain := by
  have he := (LinearPMap.image_iff costaTorusLogCorrection_domain).mpr costaTorusLogCorrection_closed_graph
  rw [← he]
  exact costaTorusLogCorrectionForcing_closed_domain


lemma costaTorusLogCorrectionContinuous_C2 :
    ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) 2 costaTorusLogCorrectionContinuous :=
  contMDiff_costaClosedDomainContinuousRepresentative
    ⟨costaTorusLogCorrection, costaTorusLogCorrection_domain⟩ costaTorusLogCorrection_laplacian_in_domain


def costaLogGreenRegularPart : costaCompactC2ScalarDomain :=
  ⟨fun q ↦ costaTorusLogCorrectionContinuous q -
    ∫ r, costaTorusLogGreenCandidate r ∂costaTorusHaarProbability,
    costaTorusLogCorrectionContinuous_C2.sub contMDiff_const⟩


end SteklovLean.Costa
