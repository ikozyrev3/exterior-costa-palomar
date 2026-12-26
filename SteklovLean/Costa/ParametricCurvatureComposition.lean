module

public import SteklovLean.Costa.HessianComposition
public import SteklovLean.Costa.ParametricCurvatureJet

@[expose] public section

/-! Normal Hessians under changes of surface coordinates. -/
noncomputable section
namespace SteklovLean.Costa

open scoped ContDiff RealInnerProductSpace

/-- Under a C² change of parameters the normal component of the second
 derivative is the pullback of the normal component of the original second
 derivative. The projection is onto the original tangent complement. -/
theorem normalHessian_comp_slice
    {E F V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    (f : F → V) (g : E → F) (x v w : E)
    (hf : ContDiffAt ℝ 2 f (g x)) (hg : ContDiffAt ℝ 2 g x) :
    let P := ((LinearMap.range (fderiv ℝ f (g x)).toLinearMap)ᗮ).orthogonalProjectionOnto
    P (fderiv ℝ (fun z ↦ fderiv ℝ (f ∘ g) z v) x w) =
      P (fderiv ℝ (fun y ↦ fderiv ℝ f y (fderiv ℝ g x v)) (g x)
        (fderiv ℝ g x w)) := by
  dsimp only
  rw [fderiv_hessian_slice_comp hf hg v w, map_add,
    parametricNormalProjection_apply_derivative, add_zero]

/-- A surjective coordinate differential preserves the tangent image. -/
theorem range_comp_of_surjective
    {E F V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (D : F →L[ℝ] V) (A : E →L[ℝ] F) (hA : Function.Surjective A) :
    LinearMap.range (D.comp A).toLinearMap = LinearMap.range D.toLinearMap := by
  ext y
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨A x, hx⟩
  · rintro ⟨z, hz⟩
    obtain ⟨x, hx⟩ := hA z
    exact ⟨x, by simpa [hx] using hz⟩

/-- For a locally regular change of coordinates, projection onto the new
normal space removes the acceleration and gives the original normal Hessian
on the transported directions. -/
theorem normalHessian_comp_slice_tangent_range
    {E F V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    (f : F → V) (g : E → F) (x v w : E)
    (hf : ContDiffAt ℝ 2 f (g x)) (hg : ContDiffAt ℝ 2 g x)
    (hA : Function.Surjective (fderiv ℝ g x)) :
    LinearMap.range (fderiv ℝ (f ∘ g) x).toLinearMap =
        LinearMap.range (fderiv ℝ f (g x)).toLinearMap ∧
    let P := ((LinearMap.range (fderiv ℝ f (g x)).toLinearMap)ᗮ).orthogonalProjectionOnto
    P (fderiv ℝ (fun z ↦ fderiv ℝ (f ∘ g) z v) x w) =
      P (fderiv ℝ (fun y ↦ fderiv ℝ f y (fderiv ℝ g x v)) (g x)
        (fderiv ℝ g x w)) := by
  refine ⟨?_, normalHessian_comp_slice f g x v w hf hg⟩
  rw [fderiv_comp x (hf.differentiableAt (by norm_num))
    (hg.differentiableAt (by norm_num))]
  exact range_comp_of_surjective _ _ hA

end SteklovLean.Costa


