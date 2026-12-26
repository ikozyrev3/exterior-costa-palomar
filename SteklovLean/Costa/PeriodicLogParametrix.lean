module

public import SteklovLean.Costa.LatticePeriodization
public import SteklovLean.Costa.PlaneLogResidual

@[expose] public section

/-! Actual square-torus periodizations of the local logarithmic parametrix.
The torus distributional identity and Fourier Green identification remain separate. -/
noncomputable section
namespace SteklovLean.Costa
open MeasureTheory Filter
open scoped Topology ContDiff

def costaPeriodicLogPotentialCover : ℂ → ℝ :=
  costaLatticePeriodization costaPlaneLocalizedLogPotential

def costaPeriodicLogResidualCover : ℂ → ℝ :=
  costaLatticePeriodization costaPlaneLogResidual

def costaTorusLocalLogPotential : CostaParameterTorus → ℝ :=
  costaTorusPeriodization costaPlaneLocalizedLogPotential

def costaTorusLocalLogResidual : CostaParameterTorus → ℝ :=
  costaTorusPeriodization costaPlaneLogResidual

lemma costaTorusLocalLogPotential_coe (z : ℂ) :
    costaTorusLocalLogPotential (costaTorusProjection z) = costaPeriodicLogPotentialCover z := rfl


lemma costaPeriodicLogResidualCover_contDiff : ContDiff ℝ ∞ costaPeriodicLogResidualCover :=
  costaLatticePeriodization_contDiff _ costaPlaneLogResidual_hasCompactSupport
    costaPlaneLogResidual_contDiff

lemma costaTorusLocalLogResidual_continuous : Continuous costaTorusLocalLogResidual :=
  costaTorusPeriodization_continuous _ costaPlaneLogResidual_hasCompactSupport
    costaPlaneLogResidual_contDiff


end SteklovLean.Costa
