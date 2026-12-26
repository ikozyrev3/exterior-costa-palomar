module

public import Mathlib.Analysis.InnerProductSpace.Trace
public import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
public import SteklovLean.ImmersionCoordinates

/-
Copyright (c) 2026 Igor Kozyrev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! This module is a part of a module of the full development: only the declarations needed for the main theorem are kept.
A name mentioned in a comment below and not declared in this repository belongs to the full development. -/
@[expose] public section

open scoped BigOperators RealInnerProductSpace

noncomputable section

namespace SteklovLean.MinimalCoordinateTrace

/-!
# Mean-curvature trace and ambient coordinate traces

This is the finite-dimensional algebraic endpoint of the identity
`Δ x_i = 2 ⟪e_i, H⟫`.  A vector-valued continuous bilinear form on a real two-dimensional
inner-product space is contracted in an orthonormal two-frame, and its mean-curvature vector is
defined with the convention `H = (1 / 2) traceII`.  Applying an ambient coordinate functional
commutes exactly with this contraction.  Thus `H = 0` kills all three scalar coordinate traces;
the converse follows because the three standard ambient coordinates separate points.

The contraction uses the same `OrthonormalBasis (Fin 2)` convention as `HessianTrace`, and the
target is the actual `ImmersionCoordinates.Ambient3` used by `ImmersionGaussFormula`.  No symmetry
is needed for these trace identities.  In particular, this module does not assert that the
field-dependent normal term currently named `ImmersionGaussFormula.secondFundamentalForm` is
already tensorial in its second slot, nor does it identify any scalar trace with an intrinsic
Laplacian.
-/

open ImmersionCoordinates

variable {T : Type*} [NormedAddCommGroup T] [InnerProductSpace ℝ T]

/-- A continuous vector-valued bilinear form on the tangent plane. -/
abbrev VectorBilinearForm := T →L[ℝ] T →L[ℝ] Ambient3


/-- Metric contraction of a vector-valued bilinear form in an orthonormal two-frame. -/
def traceII (b : OrthonormalBasis (Fin 2) ℝ T) (II : VectorBilinearForm (T := T)) :
    Ambient3 :=
  ∑ a, II (b a) (b a)


/-- Mean-curvature convention for a two-dimensional tangent plane: `H = (1 / 2) traceII`. -/
def meanCurvature (b : OrthonormalBasis (Fin 2) ℝ T) (II : VectorBilinearForm (T := T)) :
    Ambient3 :=
  (1 / 2 : ℝ) • traceII b II


end SteklovLean.MinimalCoordinateTrace

section AxiomCheck


end AxiomCheck
