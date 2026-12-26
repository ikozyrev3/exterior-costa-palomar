module

public import SteklovLean.Costa.BoundedScalarDomain
public import SteklovLean.Costa.ShiftedScalarSymmetries

@[expose] public section

/-! The real flat covering Laplacian of actual bounded intrinsic C² scalars.
Its identification with the scaled geometric Laplace–Beltrami operator is separate. -/
noncomputable section
namespace SteklovLean.Costa
open Complex Manifold InnerProductSpace Laplacian
open scoped Manifold ContDiff

def costaScalarCoverLinearMap : (costaRegularTorusOpen → ℝ) →ₗ[ℝ] (ℂ → ℝ) where
  toFun := costaScalarCoverReadout
  map_add' f g := by
    funext z
    classical
    by_cases hz : z ∈ costaRegularParameters <;> simp [costaScalarCoverReadout, hz]
  map_smul' c f := by
    funext z
    classical
    by_cases hz : z ∈ costaRegularParameters <;> simp [costaScalarCoverReadout, hz]

lemma contDiffAt_costaBoundedScalarCover (u : costaBoundedC2ScalarDomain)
    {z : ℂ} (hz : z ∈ costaRegularParameters) :
    ContDiffAt ℝ 2 (costaScalarCoverReadout u) z :=
  contDiffAt_costaScalarCoverReadout u u.property.1 hz

def costaCoverScalarLaplacian : costaBoundedC2ScalarDomain →ₗ[ℝ] (costaRegularTorusOpen → ℝ) where
  toFun u q := laplacian (costaScalarCoverReadout u) (Quotient.out (q : CostaParameterTorus))
  map_add' f g := by
    funext q
    change laplacian (costaScalarCoverReadout (f + g)) _ = _
    have he : costaScalarCoverReadout (f + g) = costaScalarCoverReadout f + costaScalarCoverReadout g :=
      costaScalarCoverLinearMap.map_add f g
    rw [he]
    exact (contDiffAt_costaBoundedScalarCover f (costa_chart_center_regular q)).laplacian_add
      (contDiffAt_costaBoundedScalarCover g (costa_chart_center_regular q))
  map_smul' c f := by
    funext q
    change laplacian (costaScalarCoverReadout (c • f)) _ = _
    have he : costaScalarCoverReadout (c • f) = c • costaScalarCoverReadout f :=
      costaScalarCoverLinearMap.map_smul c f
    rw [he]
    exact laplacian_smul c (contDiffAt_costaBoundedScalarCover f (costa_chart_center_regular q))

lemma complex_laplacian_comp_add (f : ℂ → ℝ) (a z : ℂ) :
    laplacian (fun w ↦ f (w + a)) z = laplacian f (z + a) := by
  simp only [laplacian_eq_iteratedFDeriv_complexPlane, iteratedFDeriv_comp_add_right]

lemma costaScalarCoverLaplacian_add_period (u : costaRegularTorusOpen → ℝ)
    (l : squareLattice) (z : ℂ) :
    laplacian (costaScalarCoverReadout u) (z + l) = laplacian (costaScalarCoverReadout u) z := by
  rw [← complex_laplacian_comp_add]
  have he : (fun w : ℂ ↦ costaScalarCoverReadout u (w + l)) = costaScalarCoverReadout u :=
    funext (costaScalarCoverReadout_add_period u l)
  rw [he]

lemma costaCoverScalarLaplacian_lift (u : costaBoundedC2ScalarDomain)
    {z : ℂ} (hz : z ∈ costaRegularParameters) :
    costaCoverScalarLaplacian u ⟨costaTorusProjection z, (mem_costaRegularTorusDomain z).mpr hz⟩ =
      laplacian (costaScalarCoverReadout u) z := by
  change laplacian (costaScalarCoverReadout u) (Quotient.out (z : CostaParameterTorus)) = _
  have hm : Quotient.out (z : CostaParameterTorus) - z ∈ squareLattice :=
    QuotientAddGroup.eq_iff_sub_mem.mp (Quotient.out_eq (z : CostaParameterTorus))
  have hp := costaScalarCoverLaplacian_add_period u
    ⟨Quotient.out (z : CostaParameterTorus) - z, hm⟩ z
  have he : z + (Quotient.out (z : CostaParameterTorus) - z) = Quotient.out (z : CostaParameterTorus) := by ring
  exact he ▸ hp

end SteklovLean.Costa
