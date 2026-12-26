module

public import SteklovLean.Costa.FourierContinuousRegularity
public import SteklovLean.Costa.MeanZeroPoissonInverse
public import SteklovLean.Costa.TorusHaarFundamentalCell

@[expose] public section

/-! Actual mean-zero Poisson correction for the periodic logarithmic residual.
Identification of the resulting Green representation is still separate. -/
noncomputable section
namespace SteklovLean.Costa
open MeasureTheory
open scoped NNReal

def costaTorusLogCorrectionForcing : C(CostaParameterTorus, ℝ) :=
  ⟨fun q ↦ -1 - costaTorusLocalLogResidual q,
    continuous_const.sub costaTorusLocalLogResidual_continuous⟩

lemma costaTorusLogCorrectionForcing_integral :
    (∫ q, costaTorusLogCorrectionForcing q ∂costaTorusHaarProbability) = 0 := by
  change (∫ q, (-1 : ℝ) - costaTorusLocalLogResidual q ∂costaTorusHaarProbability) = 0
  rw [integral_sub (integrable_const (-1 : ℝ)) costaTorusLocalLogResidual_integrable,
    costaTorusLocalLogResidual_integral, integral_const]
  simp

lemma costaTorusLogCorrectionForcing_mean :
    costaHaarMean (costaContinuousToHaarL2 costaTorusLogCorrectionForcing) = 0 := by
  rw [costaHaarMean_continuous_integral, costaTorusLogCorrectionForcing_integral]

def costaTorusLogCorrection : CostaTorusHaarL2 :=
  costaMeanZeroPoissonInverse (costaContinuousToHaarL2 costaTorusLogCorrectionForcing)


lemma costaTorusLogCorrection_closed_graph :
    (costaTorusLogCorrection, costaContinuousToHaarL2 costaTorusLogCorrectionForcing) ∈
      costaHaarLaplacianClosedRealization.graph :=
  costaMeanZeroPoissonInverse_solves _ costaTorusLogCorrectionForcing_mean

lemma costaTorusLogCorrection_domain : costaTorusLogCorrection ∈ costaHaarLaplacianClosedRealization.domain :=
  LinearPMap.mem_domain_of_mem_graph costaTorusLogCorrection_closed_graph


def costaTorusLogCorrectionContinuous : C(CostaParameterTorus, ℝ) :=
  costaClosedDomainContinuousRepresentative costaTorusLogCorrection

lemma costaTorusLogCorrectionContinuous_toLp :
    costaContinuousToHaarL2 costaTorusLogCorrectionContinuous = costaTorusLogCorrection :=
  costaClosedDomainContinuousRepresentative_toLp _ costaTorusLogCorrection_domain


end SteklovLean.Costa
