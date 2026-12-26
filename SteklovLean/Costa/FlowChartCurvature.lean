module

public import SteklovLean.Costa.HessianComposition
public import SteklovLean.Costa.ParametricCurvatureJet

@[expose] public section

/-! Curvature of a variable-time section of a smooth flow chart. -/
noncomputable section
namespace SteklovLean.Costa

open scoped ContDiff RealInnerProductSpace

/-- The differential of a graph section applied to a direction. -/
def graphSectionTangent {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u : E → ℝ) (x v : E) : E × ℝ := (v, fderiv ℝ u x v)

/-- The scalar second derivative of a section in two directions. -/
def graphSectionAcceleration {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u : E → ℝ) (x v w : E) : E × ℝ :=
  (0, fderiv ℝ (fun z ↦ fderiv ℝ u z v) x w)

/-- The chart trace of a variable-time surface is the ambient second
 derivative contracted with the graph tangent metric, plus the differential
 applied to the contracted vertical acceleration. Both mixed entries are kept. -/
theorem parametricCurvatureJet_graphSection
    {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (f : E × ℝ → V) (u : E → ℝ) (x a b : E)
    (hf : ContDiffAt ℝ 2 f (x, u x)) (hu : ContDiffAt ℝ 2 u x) :
    let s := fun z ↦ (z, u z)
    let A := graphSectionTangent u x
    let D := fderiv ℝ f (x, u x)
    let H := fun v w ↦ fderiv ℝ (fun y ↦ fderiv ℝ f y (A v)) (x, u x) (A w) +
      D (graphSectionAcceleration u x v w)
    let va := D (A a)
    let vb := D (A b)
    parametricCurvatureJet a b
      (fderiv ℝ (f ∘ s) x, fderiv ℝ (fderiv ℝ (f ∘ s)) x) =
      (inner ℝ vb vb) • H a a - (inner ℝ va vb) • H a b -
        (inner ℝ va vb) • H b a + (inner ℝ va va) • H b b := by
  dsimp only
  let s : E → E × ℝ := fun z ↦ (z, u z)
  have hs : ContDiffAt ℝ 2 s x := contDiffAt_id.prodMk hu
  have hDs (v : E) : fderiv ℝ s x v = graphSectionTangent u x v := by
    have h := congrArg (fun L : E →L[ℝ] E × ℝ ↦ L v)
      (differentiableAt_id.fderiv_prodMk (hu.differentiableAt (by norm_num)))
    simpa [s, graphSectionTangent] using h
  have hD (v : E) : fderiv ℝ (f ∘ s) x v =
      fderiv ℝ f (x, u x) (graphSectionTangent u x v) := by
    rw [fderiv_comp x (hf.differentiableAt (by norm_num))
      (hs.differentiableAt (by norm_num)), ContinuousLinearMap.comp_apply, hDs]
  have hH (v w : E) : fderiv ℝ (fderiv ℝ (f ∘ s)) x w v =
      fderiv ℝ (fun y ↦ fderiv ℝ f y (graphSectionTangent u x v))
        (x, u x) (graphSectionTangent u x w) +
      fderiv ℝ f (x, u x) (graphSectionAcceleration u x v w) := by
    have he := fderiv_hessian_slice_comp_graphSection f u x v w hf hu
    -- Relate the derivative of the directional derivative to the Hessian.
    have hD2 : fderiv ℝ (fun z ↦ fderiv ℝ (f ∘ s) z v) x w =
        fderiv ℝ (fderiv ℝ (f ∘ s)) x w v := by
      have hd := ((hf.comp x hs).fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
      rw [fderiv_clm_apply hd (differentiableAt_const v)]
      simp
    rw [hD2] at he
    simpa only [s, graphSectionTangent, graphSectionAcceleration] using he
  change parametricCurvatureJet a b
      (fderiv ℝ (f ∘ s) x, fderiv ℝ (fderiv ℝ (f ∘ s)) x) = _
  simp only [parametricCurvatureJet, hD, hH]
  module


end SteklovLean.Costa


