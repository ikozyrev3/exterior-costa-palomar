module

public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.Calculus.TaylorIntegral
public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.Analysis.Complex.Isometry
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import Mathlib.Analysis.InnerProductSpace.Completion
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
public import Mathlib.Analysis.InnerProductSpace.NormDet
public import Mathlib.Analysis.InnerProductSpace.OfNorm
public import Mathlib.Analysis.InnerProductSpace.Trace
public import Mathlib.Analysis.SpecialFunctions.Elliptic.Weierstrass
public import Mathlib.Geometry.Manifold.Algebra.Structures
public import Mathlib.Geometry.Manifold.MFDeriv.Tangent
public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion
public import Mathlib.Geometry.Manifold.VectorBundle.LocalFrame
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.MeasureTheory.Function.L2Space
public import SteklovLean.Costa.EndInversionFormulaSmoothness

@[expose] public section

/-! Exact finite-dimensional jet and compact-box Taylor adapters for an
inverted logarithmic minimal-graph end with arbitrary logarithmic coefficient.
The zero-coefficient planar end is only one specialization. -/

noncomputable section
namespace SteklovLean.Costa

open EndInversionFormula

/-- The seven non-logarithmic coordinates of the compactified graph 2-jet.
The logarithmic coefficient is a separate fixed parameter. -/
def endInversionLogGraphJet (h : ℂ → ℝ) (y : ℂ) : Fin 7 → ℝ :=
  ![y.re, y.im, fderiv ℝ h y 1, fderiv ℝ h y Complex.I,
    (fderiv ℝ (fderiv ℝ h) y 1) 1,
    (fderiv ℝ (fderiv ℝ h) y 1) Complex.I,
    (fderiv ℝ (fderiv ℝ h) y Complex.I) Complex.I]


def endInversionLogS (x y : ℝ) : ℝ := x ^ 2 + y ^ 2

def endInversionLogDenominatorRoot (a : ℝ) (z : Fin 7 → ℝ) : ℝ :=
  Real.sqrt (1 + endInversionLogS (z 0) (z 1) *
    EndInversionMinimalJet.B a (z 0) (z 1) (z 2) (z 3))


def endInversionLogData (a : ℝ) (z : Fin 7 → ℝ) : Fin 8 → ℝ :=
  ![a, z 0, z 1, z 2, z 3, z 4, z 5, z 6]

theorem endInversionLogDenominator_eq (a : ℝ) (z : Fin 7 → ℝ) :
    EndInversionFormula.denominator (endInversionLogData a z) =
      1 + endInversionLogS (z 0) (z 1) *
        EndInversionMinimalJet.B a (z 0) (z 1) (z 2) (z 3) := by
  simp [EndInversionFormula.denominator, endInversionLogData,
    endInversionLogS, EndInversionMinimalJet.s]


theorem endInversionLogDenominatorRoot_contDiffAt
    (a : ℝ) (z : Fin 7 → ℝ) :
    ContDiffAt ℝ ⊤ (endInversionLogDenominatorRoot a) z := by
  have hq : ContDiffAt ℝ ⊤
      (fun w : Fin 7 → ℝ => 1 + endInversionLogS (w 0) (w 1) *
        EndInversionMinimalJet.B a (w 0) (w 1) (w 2) (w 3)) z := by
    fun_prop [endInversionLogS, EndInversionMinimalJet.B,
      EndInversionMinimalJet.s, EndInversionMinimalJet.c,
      EndInversionMinimalJet.d]
  have hpos : 0 < 1 + endInversionLogS (z 0) (z 1) *
      EndInversionMinimalJet.B a (z 0) (z 1) (z 2) (z 3) := by
    rw [← endInversionLogDenominator_eq]
    exact EndInversionFormula.denominator_pos (endInversionLogData a z)
  change ContDiffAt ℝ ⊤
    (fun w : Fin 7 → ℝ => Real.sqrt (1 + endInversionLogS (w 0) (w 1) *
      EndInversionMinimalJet.B a (w 0) (w 1) (w 2) (w 3))) z
  exact hq.sqrt hpos.ne'


end SteklovLean.Costa
