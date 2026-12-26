module

public import SteklovLean.Costa.Statement.Challenge

@[expose] public section

/-! The polynomial part of the mean curvature trace in a surface chart.
The normal projection is taken after forming this vector. -/
noncomputable section
namespace SteklovLean.Costa

open scoped ContDiff RealInnerProductSpace

/-- Determinant cleared trace of the second derivative in a two dimensional
chart, before projecting to the normal space. No orthogonality of the chart
coordinates is assumed. -/
def parametricCurvatureJet {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (a b : E) (j : (E →L[ℝ] F) × (E →L[ℝ] (E →L[ℝ] F))) : F :=
  let v := j.1 a
  let w := j.1 b
  let H := j.2
  (inner ℝ w w) • H a a - (inner ℝ v w) • H a b -
    (inner ℝ v w) • H b a + (inner ℝ v v) • H b b

/-- The determinant cleared trace is smooth even at degenerate jets. The
nondegeneracy condition is needed only for division by the determinant. -/
theorem parametricCurvatureJet_contDiff
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] :
    (a b : E) → ContDiff ℝ ∞ (parametricCurvatureJet (F := F) a b) := by
  intro a b
  unfold parametricCurvatureJet
  have hv : ContDiff ℝ ∞ (fun j : (E →L[ℝ] F) × (E →L[ℝ] (E →L[ℝ] F)) ↦ j.1 a) := by fun_prop
  have hw : ContDiff ℝ ∞ (fun j : (E →L[ℝ] F) × (E →L[ℝ] (E →L[ℝ] F)) ↦ j.1 b) := by fun_prop
  have hH (c d : E) : ContDiff ℝ ∞ (fun j : (E →L[ℝ] F) × (E →L[ℝ] (E →L[ℝ] F)) ↦ j.2 c d) := by fun_prop
  exact (((hw.inner ℝ hw).smul (hH a a)).sub
    ((hv.inner ℝ hw).smul (hH a b)) |>.sub
      ((hv.inner ℝ hw).smul (hH b a))).add
        ((hv.inner ℝ hv).smul (hH b b))

/-- The trace polynomial applied to a parametrization uses its actual first
and second Fréchet derivatives, including both mixed entries. -/
theorem parametricCurvatureJet_apply
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (f : E → F) (z a b : E) :
    parametricCurvatureJet a b (fderiv ℝ f z, fderiv ℝ (fderiv ℝ f) z) =
      (inner ℝ (fderiv ℝ f z b) (fderiv ℝ f z b)) •
        fderiv ℝ (fderiv ℝ f) z a a -
      (inner ℝ (fderiv ℝ f z a) (fderiv ℝ f z b)) •
        fderiv ℝ (fderiv ℝ f) z a b -
      (inner ℝ (fderiv ℝ f z a) (fderiv ℝ f z b)) •
        fderiv ℝ (fderiv ℝ f) z b a +
      (inner ℝ (fderiv ℝ f z a) (fderiv ℝ f z a)) •
        fderiv ℝ (fderiv ℝ f) z b b := rfl

/-- The polynomial trace projected to the orthogonal complement is exactly the
trace used by the standalone statement. This identity uses the same within
 derivatives and hence also applies at boundary chart points. -/
theorem parametricCurvatureJet_projection_eq_challenge
    (f : CostaChallenge.Plane → CostaChallenge.Space) (S : Set CostaChallenge.Plane)
    (q : CostaChallenge.Plane) :
    ((LinearMap.range (fderivWithin ℝ f S q).toLinearMap)ᗮ).orthogonalProjectionOnto
      (parametricCurvatureJet (CostaChallenge.minimalityCoordinateBasis 0)
        (CostaChallenge.minimalityCoordinateBasis 1)
        (fderivWithin ℝ f S q, fderivWithin ℝ (fun y ↦ fderivWithin ℝ f S y) S q)) =
      CostaChallenge.parametricMeanCurvatureTraceNumerator f S q := by
  rfl

/-- Coordinate acceleration in the image of the differential disappears
under normal projection. This is the cancellation used in reparametrizing a
surface chart. -/
theorem parametricNormalProjection_apply_derivative
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    (D : E →L[ℝ] F) (v : E) :
    ((LinearMap.range D.toLinearMap)ᗮ).orthogonalProjectionOnto (D v) = 0 := by
  apply Submodule.orthogonalProjectionOnto_eq_zero_iff.mpr
  exact Submodule.le_orthogonal_orthogonal _ (LinearMap.mem_range_self _ v)

end SteklovLean.Costa


