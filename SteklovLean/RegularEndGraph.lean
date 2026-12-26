module

public import Mathlib.Analysis.Calculus.ContDiff.WithLp
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.InnerProductSpace.NormDet
public import Mathlib.Analysis.Normed.Module.ContinuousInverse
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum

/-
Copyright (c) 2026 Igor Kozyrev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kozyrev
-/

/-! This module is a part of a module of the full development: only the declarations needed for the main theorem are kept.
A name mentioned in a comment below and not declared in this repository belongs to the full development. -/
@[expose] public section

/-!
# The first-order metric of a graphical end

A regular end is a graph `X ↦ (X, f X)` outside a compact set.  Before one can
construct its conformal cylinder, the induced metric has the exact first-order formula

`g_X(v,w) = ⟪v,w⟫ + Df(X)(v) Df(X)(w)`.

This file formalizes precisely that elementary graph calculation, using the Euclidean `L²`
product `WithLp 2 (E × ℝ)`.  It does **not** construct a graph end, prove the graph is embedded,
derive the regular-end asymptotics, or produce a conformal coordinate.
-/

open scoped InnerProductSpace
open scoped Function
open scoped NNReal
open scoped Topology
open scoped Pointwise
open MeasureTheory
open MeasureTheory.Measure Metric
open Filter
open Set

noncomputable section

namespace SteklovLean.RegularEndGraph

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]


/- A compact coordinate patch of a Lipschitz graph has finite two-dimensional Hausdorff measure.
This is a carrier/measure prerequisite for a nonlinear graph area formula: it does not
identify that measure with the pointwise `sqrt(det g)` density. -/


/- The preceding estimate has a converse with the same explicit distortion factor.  It uses only
the base projection of the graph map and the scalar approximation remainder, so it is a genuine
local bi-Lipschitz comparison with the frozen tangent image; it still does not identify either
side with a Hausdorff area measure. -/


/- The preceding coarse comparison can consume the exact Hausdorff measure of the frozen tangent
   image.  This exposes the pointwise `normDet` factor on an approximation patch, but is still an
   inequality and not the nonlinear codimension-one area formula. -/


/- The reverse comparison likewise exposes the exact frozen tangent `normDet` factor.  It is a
   lower coarse bound for the nonlinear graph image, not the variable-density area formula. -/


/- An order-closed squeeze engine for the countable tangent-partition route.  It isolates exactly
the two convergence premises of a nonlinear area formula: the frozen tangent-density
sums must converge to a source integral, and the common distortion factors must converge to one. -/


/- A uniform-precision specialization is the form consumed by an eventual tangent-limit
   argument: every measurable piece has the same prescribed positive error.  It is still only
   the covering input; no Hausdorff-area limit is inferred from it. -/


/- A countable approximation cover can now be consumed at the level of an honest upper measure
   estimate.  This is deliberately one-sided: it does not sum tangent densities as a lower bound,
   and it does not identify graph Hausdorff measure with induced area. -/

/- Under an explicitly measurable disjoint cover, the reverse local comparisons can also be
   summed.  The varying tangent densities stay inside the source-side `tsum`; this is not an
   integral formula and the common distortion factor is not silently cancelled. -/


/-- Pairing with a fixed vector is a linear Cartesian coordinate functional. -/
theorem fderiv_inner_right_apply (x v w : E) :
    fderiv ℝ (fun y : E ↦ ⟪y, v⟫_ℝ) x w = ⟪w, v⟫_ℝ := by
  change fderiv ℝ (innerSLFlip ℝ v) x w = ⟪w, v⟫_ℝ
  rw [ContinuousLinearMap.fderiv]
  exact innerSLFlip_apply_apply (𝕜 := ℝ) v w

/-- The reciprocal squared norm has its exact exterior derivative. -/
theorem fderiv_inv_norm_sq_apply {x w : E} (hx : x ≠ 0) :
    fderiv ℝ (fun y : E ↦ (‖y‖ ^ 2)⁻¹) x w =
      -(2 * ⟪x, w⟫_ℝ) / ‖x‖ ^ 4 := by
  have hdiff : DifferentiableAt ℝ (fun y : E ↦ ‖y‖ ^ 2) x :=
    (hasStrictFDerivAt_norm_sq x).differentiableAt
  have hnorm_ne : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  change fderiv ℝ ((fun r : ℝ ↦ r⁻¹) ∘ fun y : E ↦ ‖y‖ ^ 2) x w = _
  have hcomp := fderiv_comp (x := x)
    (differentiableAt_inv (pow_ne_zero 2 hnorm_ne)) hdiff
  rw [hcomp, fderiv_inv, fderiv_norm_sq_apply]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
    ContinuousLinearMap.smul_apply, innerSL_apply_apply, smul_eq_mul]
  field_simp [hnorm_ne]
  rw [two_nsmul]
  ring


/-- A Euclidean dipole `⟪X,C⟫ |X|⁻²` has its exact exterior first derivative.  This is the
coordinate-free Cartesian precursor to the literal two-dimensional paper dipole. -/
theorem fderiv_inner_div_norm_sq_apply {x C v : E} (hx : x ≠ 0) :
    fderiv ℝ (fun y : E ↦ ⟪y, C⟫_ℝ / ‖y‖ ^ 2) x v =
      ⟪v, C⟫_ℝ / ‖x‖ ^ 2 - (2 * ⟪x, C⟫_ℝ * ⟪x, v⟫_ℝ) / ‖x‖ ^ 4 := by
  have hnorm_ne : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  have hdiff_norm : DifferentiableAt ℝ (fun y : E ↦ ‖y‖ ^ 2) x :=
    (hasStrictFDerivAt_norm_sq x).differentiableAt
  have hinv : DifferentiableAt ℝ (fun y : E ↦ (‖y‖ ^ 2)⁻¹) x :=
    hdiff_norm.inv (pow_ne_zero 2 hnorm_ne)
  have hinner : DifferentiableAt ℝ (fun y : E ↦ ⟪y, C⟫_ℝ) x :=
    (innerSLFlip ℝ C).differentiableAt
  have hrewrite : (fun y : E ↦ ⟪y, C⟫_ℝ / ‖y‖ ^ 2) =
      fun y : E ↦ (‖y‖ ^ 2)⁻¹ • ⟪y, C⟫_ℝ := by
    funext y
    simp only [smul_eq_mul, div_eq_mul_inv]
    ring
  rw [hrewrite, fderiv_fun_smul hinv hinner]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.smulRight_apply, smul_eq_mul]
  rw [fderiv_inner_right_apply, fderiv_inv_norm_sq_apply hx]
  field_simp [hnorm_ne]
  ring


/- The global polar change-of-variables theorem also has the compact-patch form needed by an
   actual exhaustion argument.  This is an exact Euclidean Jacobian statement on the named polar
   target; it does not identify the patch with a regular end or with an induced surface measure. -/

/- Combining the preceding polar Jacobian with the volume-preserving `WithLp` product
   equivalence gives the exact restricted change of variables for the graph parametrization.  The
   target is the Cartesian base image of the patch; no surface-area or end identification is used. -/


/- The base image of a measurable polar patch is measurable once the source is restricted to the
   genuine open polar target.  This is a carrier-level measurable-embedding fact, not an area
   formula or a statement about a geometric end. -/


/- The Cartesian coordinate density is everywhere at least the base Euclidean density.  This is
   a nondegeneracy fact for the explicit coordinate candidate, not a graph area formula. -/


/- The nonnegative version preserves the same lower bound and can therefore be used directly as a
   `withDensity` weight. -/


/- On a compact source patch, the actual `fderiv`-based graph density has uniformly
   small oscillation.  This is a convergence prerequisite for tangent partitions,
   not an area formula or an identification with induced/Hausdorff measure. -/

/- The same compact source patch carries a finite ordinary-volume integral of the actual
   tangent density.  This is the local integrability input for dominated-convergence arguments,
   not a pushforward or induced-area statement. -/

/- The form needed on individual measurable tangent-partition pieces: a measurable subset of a
   compact patch inherits integrability of the same actual density. -/

/- The frozen tangent maps selected from a compact C¹ source patch lie in a compact set of
   actual derivatives.  The global continuity of the graph norm determinant therefore gives the
   uniform continuity needed to compare nearby frozen tangent densities. -/

/- The equal-dimensional Jacobian file contains the same density-point argument only for
   endomorphisms.  This scalar version repeats that argument with the actual target `ℝ`, so the
   graph-height derivative slot is not obtained by an invalid E -> E coercion. -/

/- Uniform continuity of the tangent density now consumes the scalar derivative estimate on a
   measurable approximation piece.  The frozen derivative membership is explicit, so this is a
   genuine almost-everywhere density comparison and not an implicit area formula. -/

/- The compact-source integrability input can now be decomposed over the same measurable
   tangent-partition pieces.  This is an exact Bochner integral identity, not a claim that the
   pieces already carry frozen tangent densities or that their graph images have Hausdorff area. -/

/- The same measurable partition has an exact real-volume tsum identity.  This is the finite
   measure majorant for summing the local density errors; it is not a graph-area identity. -/

/- A local error bound can now be summed over the whole measurable partition.  The conclusion is
   deliberately stated for the tsum of local differences; identifying that difference with an
   actual integral minus a frozen-density tsum needs separate summability of the frozen terms. -/

/- Frozen tangent set integrals are summable when the frozen maps are selected from the compact
   derivative image.  This is the summability premise for rewriting a tsum of local
   differences as an actual integral minus a frozen-density tsum. -/

/- With the frozen terms known to be summable, the summed local error estimate becomes an actual
   global coordinate-density estimate.  The local bounds remain explicit hypotheses: this theorem
   does not manufacture the nonlinear graph area formula. -/

/- An almost-everywhere density comparison on one finite compact piece has the corresponding
   integral error bound.  The frozen term is kept as its set integral here; converting it to
   `normDet * volume` is a separate affine/calibration step. -/

/- The same integral estimate with the uniform-continuity modulus supplied explicitly.  This is
   the reusable form for a whole partition: one modulus can be applied to every frozen tangent
   selected from the compact derivative image. -/

/- A compact C¹ source patch now admits a genuine uniform tangent partition whose actual and
   frozen coordinate-density integrals differ by the chosen ε-volume error on every piece.  The
   nonempty-source premise is retained because it is what makes each selected frozen derivative
   an element of the compact derivative image rather than an arbitrary witness. -/

/- The uniform partition consumer and the global summation consumer compose into an explicit
   existential coordinate-density approximation theorem.  Its hypotheses still expose exactly
   the compact C¹ coordinate patch; no geometric area identification is hidden in the result. -/

/- The existential partition can also be requested below any prescribed positive error scale.
   This gives the quantifier shape needed to build distortion factors converging to one; it still
   supplies no convergence of the frozen density sums or nonlinear area formula. -/

/- The two preceding consumers compose into the exact one-piece statement needed by a future
   tangent-partition limit: derivative approximation gives an integral error after the compact
   uniform-continuity modulus is made explicit. -/


/- The explicit Cartesian candidate dominates base volume.  This is a coordinate-measure
   comparison only; it does not identify the candidate with Hausdorff or induced area. -/

/- The Cartesian coordinate candidate and base volume have the same null sets.  This is a
   measure-class statement for the explicit coordinate construction only, not an area formula. -/


/- The coarse tangent comparison has a normalized-Hausdorff form whose source measure is the
   ordinary coordinate volume.  The conversion is explicit: the same positive Hausdorff
   normalizing scalar multiplies both raw two-dimensional Hausdorff measures, while `μHE[2]` on
   the two-dimensional source is exactly `volume`.  This remains a coarse inequality, not the
   nonlinear graph area formula. -/

/- The matching lower coarse comparison has the same source-volume normalization.  It remains a
   one-sided bound for the frozen tangent density, not an identification with nonlinear graph
   area. -/

/- The countable upper comparison can likewise be expressed with ordinary source volume.  This
   exposes the source-side frozen-density tsum needed by a future partition limit, but remains
   one-sided coarse control and not a nonlinear area formula. -/

/- The reverse countable comparison has the same ordinary source-volume normalization.  The
   cover remains explicitly measurable and pairwise disjoint, and this is still only a coarse
   lower bound rather than the nonlinear graph area formula. -/

/- The normalized countable bounds can be consumed together without hiding their distinct
   hypotheses: the lower side needs a measurable disjoint cover, while the upper side only needs
   a cover.  This is a coarse squeeze package, not the nonlinear area formula. -/

/- The countable coarse squeeze becomes an exact Hausdorff-measure identification only after the
   two independent limits are supplied: the frozen tangent-density sums must converge, and the
   common distortion factors must converge to one.  Keeping these premises explicit prevents this
   consumer from masquerading as the nonlinear area formula. -/

/- The distortion-factor convergence used above follows from the simpler analytic condition
   `c k → 0`.  This is only scalar ENNReal continuity; it does not supply the density-sum limit. -/

/- The global partition error estimate has a direct sequential consumer.  This is the honest
   frozen-density limit: it uses only the scalar error bound and does not identify the limit with
   Hausdorff measure or an induced graph area. -/

/- Choosing the approximation scale as `1 / (k + 1)` turns the preceding arbitrary-scale
   partition theorem into one honest sequence.  The returned data are still coordinate patches
   and supplied tangent maps; no geometric end or nonlinear area identification is inferred. -/

/- The sequence package and the scalar squeeze consumer compose without any hidden choice of a
   graph-area measure: the frozen coordinate sums converge to the coordinate-density integral. -/

/- The real frozen set-integral limit has an ENNReal counterpart.  This is the typed conversion
   needed by the countable Hausdorff squeeze above: each frozen integrand is a nonnegative
   constant, its set integral is converted using finite compact-source measure, and Mathlib's
   `ofReal_tsum_of_nonneg` is applied only after genuine real summability has been established.
   No nonlinear area formula or induced graph measure is hidden in this conversion. -/

/- The preceding ENNReal conversion now closes the compact C¹ graph area theorem.  The proof
   consumes the countable frozen-density squeeze and its vanishing distortion factors; it is a
   genuine Hausdorff-measure identity for this Euclidean graph map.  It remains a coordinate graph
   theorem: no induced metric on a paper surface, conformal end, or Huber--Osserman input is
   inferred from it. -/

/- A bounded measurable source has compact closure in the finite-dimensional graph domain, so the
   compact theorem immediately gives the bounded-source form.  This is the first noncompact
   bookkeeping extension of the coordinate graph formula; it still says nothing about the paper's
   exterior end, polar exhaustion, or induced geometric area. -/

/- The bounded-source identity extends to an arbitrary measurable source whenever the named
   coordinate density is integrable there.  The proof uses the canonical disjointed closed-ball
   exhaustion, so it is a genuine noncompact graph-carrier theorem.  It still concerns the explicit
   Euclidean graph map and coordinate density only; no intrinsic end or induced-area statement is
   inferred. -/

/- The same exhaustion gives the genuinely noncompact ENNReal formula, without assuming that the
   total coordinate area is finite.  Each bounded piece is converted from the real integral using
   compact local integrability, and the disjointed exhaustion handles both possible infinite sums. -/

/- The arbitrary-source graph-area identity now has a polar-carrier form.  The source remains a
   measurable subset of the genuine polar target, and the right side is deliberately the Cartesian
   base-image integral; the polar Jacobian and any intrinsic end identification stay separate. -/

/- A compact polar patch has a compact Cartesian base image, so the compact Cartesian graph-area
   theorem applies to its actual polar graph image.  The right-hand side is intentionally written
   over that Cartesian base image; the polar Jacobian change of variables and any geometric-end
   identification remain separate obligations. -/


/- The graph pullback form is strictly positive on every nonzero direction.  This is the
pointwise positive-definiteness prerequisite for a metric on the parameter domain; it does not
construct an induced metric on the graph image. -/

/- The same pointwise form vanishes exactly on the zero direction. -/

/-! ## Polar coordinate components in the graphical plane -/


/- The leading term itself has the corresponding inverse-square estimate once the exterior
radius is at least one.  This is the quantitative source-side consumer needed when the residual
Hessian is supplied separately; it is not an estimate for the geometric end. -/

/- The source-side leading estimate now feeds the normal-coefficient consumer directly.  The
residual Hessian rate is still an explicit hypothesis, so this is not a geometric end estimate. -/


/- The following identity is the finite-dimensional Parseval step needed to compare the
explicit graph normal with the Cartesian metric determinant.  It is an inner-product identity
for the supplied `L²` coordinate basis, not an area formula. -/


/- The actual polar graph-metric determinant scales by `r²` relative to the Cartesian
orthonormal basis.  This is an exact finite-dimensional coordinate identity, not an induced
area formula or an intrinsic curvature statement. -/


/- The signed coordinate Gaussian-curvature candidate respects the angular quotient.  This is
an exact coordinate identity only; it is not an intrinsic curvature periodicity theorem. -/

/- The signed coordinate Gaussian-curvature candidate descends pointwise through the angular
quotient.  This is a coordinate representative only; it is not an intrinsic curvature function. -/

/- Pullback along the quotient map recovers the signed coordinate candidate exactly. -/

/- The signed coordinate curvature candidate is continuous away from the polar origin.  The
denominator is nonzero by the exact pointwise metric nondegeneracy theorem; no intrinsic
curvature interpretation is used. -/

/- The descended signed coordinate curvature candidate is continuous on every positive-radius
circle.  This is continuity of a quotient representative, not a surface-curvature theorem. -/

/- Compactness of the quotient circle gives integrability of the descended signed coordinate
curvature candidate.  This is only Haar-circle integrability, not an intrinsic curvature claim. -/

/- The angular integral of the descended signed coordinate curvature candidate is exactly its
one-period real-coordinate integral.  This is quotient transport only. -/

/- Haar integration on the quotient is the normalized one-period integral of the signed
coordinate curvature candidate.  No radial integration or intrinsic curvature identity is used. -/

/- On positive-radius points, the polar and Cartesian coordinate curvature candidates are the
same quotient.  This uses only the two exact determinant change-of-basis identities above; it is
not an intrinsic Gauss-curvature identification. -/


/- The named polar area-density candidate also descends through the angular quotient.  It remains
the square root of a coordinate determinant, not an induced area density. -/

/- The positive coordinate area-density candidate descends pointwise through the angular quotient.
It remains a coordinate density and is not identified with induced graph area. -/

/- Pullback along the quotient map recovers the positive coordinate area density exactly. -/

/- The positive coordinate area density is continuous on the positive-radius coordinate domain.
This is still the square root of a coordinate determinant, not induced area. -/

/- The descended positive coordinate area density is continuous on every positive-radius circle.
No area-formula or graph-measure identification is involved. -/

/- Compactness of the quotient circle gives integrability of the descended positive coordinate
area density.  This does not identify it with graph Hausdorff area. -/

/- The angular integral of the descended positive coordinate area density is exactly its
one-period real-coordinate integral.  This is only a quotient fundamental-domain identity. -/

/- Haar integration on the quotient is the normalized one-period integral of the positive
coordinate area density.  This is not a graph area formula. -/

/- At nonnegative radius, the polar coordinate density is exactly the Euclidean polar Jacobian
`r` times the Cartesian graph coordinate density.  This is still a pointwise coordinate identity;
it is not the nonlinear graph area formula. -/

/- The polar coordinate density therefore dominates the ordinary polar Jacobian.  This is a
   source-coordinate nondegeneracy estimate only; it does not identify the density with graph
   Hausdorff measure or an induced surface measure. -/

/- The preceding pointwise density relation also transports the full nonnegative integral through
the standard polar Jacobian.  The graph map remains only a coordinate parametrization here: this
does not identify either side with Hausdorff or induced surface measure. -/

/- The compact graph transport also carries the actual polar tangent density.  This is the local
   restricted form of the global density identity below, with the ambient test pulled back through
   the graph base projection; it remains a coordinate graph statement and does not identify either
   side with induced or Hausdorff area on a geometric end. -/

/- The compact polar transport extends to arbitrary measurable sources.  The proof uses the
   measurable polar change-of-variables theorem and the volume-preserving `WithLp` equivalence;
   no compactness or intrinsic-area identification is hidden in this statement. -/

/- Combining the compact Cartesian graph-area theorem with the restricted density transport gives
   an exact ENNReal polar-coordinate formula.  This is the strongest local area consumer available
   on the explicit graph carrier; it still makes no identification with a geometric end or an
   intrinsic surface measure. -/

/- With explicit integrability of the Cartesian base density, the noncompact polar carrier has the
   expected Jacobian-weighted ENNReal area formula.  This is the faithful coordinate endpoint of
   this graph calculation; it is not an induced-area theorem for a geometric regular end. -/

/- The compact polar area formula also gives local finiteness of the actual Hausdorff carrier.
   This is a genuine measure prerequisite for later finite-curvature work on graph patches; it
   remains an explicit Euclidean graph statement and makes no geometric-end identification. -/


/- Mathlib's linear Hausdorff-image formula applies to each frozen tangent map.  This records the
exact tangent-level area factor and is not the nonlinear graph area
formula for `polarGraphMap`. -/


/- On an exterior polar strip, the explicit coordinate-area candidate dominates its raw product
   coordinate measure.  This is a genuine nondegeneracy comparison for the named source measure;
   it does not identify that measure with Hausdorff or induced graph area. -/

/- The polar coordinate candidate and raw strip measure therefore have the same null sets.  This
   remains a source-coordinate measure-class fact and does not identify either measure with graph
   area. -/


/- The exact nonlinear area formula, which is not proved in this module, has a direct consumer.  This
conditional theorem assumes only the measure equality itself and transports integrability of an
ambient test across the actual polar graph map.  It does not package the equality as a definition,
prove it from C¹ regularity, or identify any particular curvature representative. -/


/- This is the first finite-total-curvature-shaped consumer of that area formula.  The
ambient representative and its exact pullback to the coordinate Gaussian-curvature candidate are
kept as explicit inputs; neither intrinsic curvature nor the nonlinear area formula is inferred. -/


section AxiomCheck


/- The restricted density consumer is checked separately so its dependency surface cannot be
  hidden behind the preceding transport theorem. -/


end AxiomCheck

end SteklovLean.RegularEndGraph
