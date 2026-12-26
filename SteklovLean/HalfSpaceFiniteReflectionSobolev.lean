module

public import Mathlib.Analysis.Calculus.Conformal.InnerProduct
public import Mathlib.Analysis.Calculus.ContDiff.WithLp
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Distribution.Sobolev
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
public import Mathlib.Analysis.InnerProductSpace.Trace
public import Mathlib.Analysis.Meromorphic.TrailingCoefficient
public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.Geometry.Manifold.Algebra.Structures
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
public import Mathlib.MeasureTheory.SpecificCodomains.Pi
public import SteklovLean.HalfSpaceBoundaryChartGeometry
public import SteklovLean.HalfSpaceW22SeamClosure

/-! Namespaces which are opened below and have no declaration in this slice. -/
namespace SteklovLean.AffineHaarWeakTransport
end SteklovLean.AffineHaarWeakTransport
namespace SteklovLean.HalfSpaceFiniteReflectionSeam
end SteklovLean.HalfSpaceFiniteReflectionSeam
namespace SteklovLean.WeakDeriv
end SteklovLean.WeakDeriv

@[expose] public section

/-!
# Finite Sobolev regularity of a reflected half-space jet

The reflection seam is formulated on the coordinate plane with its product
norm, whereas the Fourier Sobolev endpoint uses an inner-product space.  The
canonical norm-forgetting equivalence identifies the coordinate plane with
Mathlib's Euclidean half-space ambient model.  This file transports every
slot and weak link, then applies the arbitrary finite-jet Sobolev theorem.
-/

noncomputable section

open MeasureTheory Set Filter
open scoped ContDiff Manifold

namespace SteklovLean.HalfSpaceFiniteReflectionSobolev

open WeakDeriv
open HalfSpaceW22Extension
open HalfSpaceBoundaryChartGeometry
open HalfSpaceW22SeamClosure
open HalfSpaceFiniteReflectionSeam
open AffineHaarWeakTransport

set_option autoImplicit false

abbrev EuclideanPlane := HalfSpaceAmbient 2


/-- The same underlying coordinates, now equipped with the Euclidean norm. -/
noncomputable def planeEquiv : CoordinatePlane ≃L[ℝ] EuclideanPlane :=
  ((WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm).toContinuousLinearEquiv

@[simp] theorem planeEquiv_coordinateAxis (i : Fin 2) :
    planeEquiv (coordinateAxis i) = (EuclideanSpace.basisFun (Fin 2) ℝ) i := by
  apply (WithLp.equiv 2 (Fin 2 → ℝ)).injective
  funext j
  simp [planeEquiv, coordinateAxis, eq_comm]


end SteklovLean.HalfSpaceFiniteReflectionSobolev

section AxiomCheck


end AxiomCheck
