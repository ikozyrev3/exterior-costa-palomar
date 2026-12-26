module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.AlgebraicTopology.SingularHomology.Basic
public import Mathlib.Analysis.Calculus.Deriv.Star
public import Mathlib.Analysis.Calculus.TaylorIntegral
public import Mathlib.Analysis.Complex.Harmonic.Analytic
public import Mathlib.Analysis.Complex.OpenMapping
public import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import Mathlib.Topology.Compactification.OnePoint.Basic
public import SteklovLean.Costa.CHMKillingComponents
public import SteklovLean.Costa.GlobalMinimality

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open Filter Topology Complex InnerProductSpace
open scoped ComplexConjugate ContDiff

/-- The article's horizontal complex coordinate and height in Euclidean three-space. -/
def chmAmbient : (ℂ × ℝ) →L[ℝ] CostaAmbient :=
  costaAmbientCoordinates.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi ![reCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℝ),
      imCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℝ),ContinuousLinearMap.snd ℝ ℂ ℝ])

theorem chmAmbient_inner (u v : ℂ × ℝ) :
    inner ℝ (chmAmbient u) (chmAmbient v) = chmPair u v := by
  change inner ℝ (costaAmbientCoordinates _) (costaAmbientCoordinates _) = _
  rw [inner_costaAmbientCoordinates,dotProduct,Fin.sum_univ_succ,Fin.sum_univ_two]
  change u.1.re * v.1.re + (u.1.im * v.1.im + u.2 * v.2) = _
  exact (add_assoc _ _ _).symm

variable {k : ℕ}


end SteklovLean.Costa
