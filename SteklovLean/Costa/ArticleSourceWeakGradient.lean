module

public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.Conformal.InnerProduct
public import Mathlib.Analysis.Calculus.ContDiff.WithLp
public import Mathlib.Analysis.Complex.Harmonic.Analytic
public import Mathlib.Analysis.Convex.Measure
public import Mathlib.Analysis.Meromorphic.TrailingCoefficient
public import Mathlib.Analysis.Normed.Lp.SmoothApprox
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.MeasureTheory.SpecificCodomains.Pi
public import SteklovLean.Costa.ArticleEnergyGradientL2

/-! Namespaces which are opened below and have no declaration in this slice. -/
namespace SteklovLean.WeakDeriv
end SteklovLean.WeakDeriv

@[expose] public section

/-! The actual article source has its expected local weak gradient on the
genuine Euclidean lift of the physical Costa domain. The measure here is
Euclidean volume on the lift; no identification with the quotient-carrier
measure is asserted by this module. -/

noncomputable section
set_option maxHeartbeats 4000000

namespace SteklovLean.Costa

open MeasureTheory
open SteklovLean.WeakDeriv
open scoped NNReal

/-- The actual weighted geometric value of an energy source, read on the
open Euclidean lift of the physical hole. -/
def costaArticlePhysicalHoleSourceLiftValue
    (hHM : HoffmanMeeks1985CostaEmbeddedness)
    (ε : ℝ) (hε : 0 < ε)
    (ha : ε < costaBoundaryAtlasRadius hHM)
    (hn : ε < costaBoundaryNormalRadius hHM) (α : ℝ≥0)
    (u : costaArticlePhysicalHoleEnergySource hHM ε hε ha hn α) : ℂ → ℝ :=
  openLiftReading (costaPhysicalHoleInteriorLift ε)
    (costaPhysicalHoleInteriorReading ε)
    (costaPhysicalHoleWeightedSourceValue hHM ε hε α u.toSource)

/-- The source first jet evaluated in one fixed real direction, on the same
genuine Euclidean lift as the source value. -/
def costaArticlePhysicalHoleSourceLiftGradientDirection
    (hHM : HoffmanMeeks1985CostaEmbeddedness)
    (ε : ℝ) (hε : 0 < ε)
    (ha : ε < costaBoundaryAtlasRadius hHM)
    (hn : ε < costaBoundaryNormalRadius hHM) (α : ℝ≥0)
    (v : ℂ)
    (u : costaArticlePhysicalHoleEnergySource hHM ε hε ha hn α) : ℂ → ℝ :=
  openLiftReading (costaPhysicalHoleInteriorLift ε)
    (costaPhysicalHoleInteriorReading ε)
    (costaPhysicalHoleJetDirection ε v u.toSource.val.2.1)


end SteklovLean.Costa
