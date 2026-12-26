module

public import SteklovLean.Costa.Statement.Challenge
public import SteklovLean.ImmersionDifferentialInjective

@[expose] public section

/-! Construct the source free-boundary data from a normal-angle identity and
an inward tangent curve on the actual carrier. -/
set_option maxHeartbeats 500000
noncomputable section
namespace SteklovLean.Costa
open CostaChallenge Manifold Set
open scoped ContDiff Manifold RealInnerProductSpace

variable {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold SurfaceModel ∞ M]

/-- Lower the immersion regularity using the same complementary charts. -/
theorem surfaceImmersion_two (X : SurfaceImmersion M) :
    IsImmersion SurfaceModel 𝓘(ℝ, Space) 2 X.toFun := by
  refine IsImmersionOfComplement.isImmersion (F := X.isImmersion.complement) ?_
  have h := X.isImmersion.isImmersionOfComplement_complement
  intro q
  exact IsImmersionAtOfComplement.mk_of_charts (h q).equiv
    (h q).domChart (h q).codChart (h q).mem_domChart_source
    (h q).mem_codChart_source
    (IsManifold.maximalAtlas_subset_of_le (by norm_num) (h q).domChart_mem_maximalAtlas)
    (IsManifold.maximalAtlas_subset_of_le (by norm_num) (h q).codChart_mem_maximalAtlas)
    (h q).source_subset_preimage_source (h q).writtenInCharts

/-- The ambient differential of a smooth surface immersion is injective. -/
theorem surfaceDifferential_injective (X : SurfaceImmersion M) (p : M) :
    Function.Injective (mvfderiv SurfaceModel X.toFun p) := by
  let F : SteklovLean.ImmersionCoordinates.C2Immersion (M := M) SurfaceModel :=
    ⟨X.toFun, surfaceImmersion_two X⟩
  exact SteklovLean.ImmersionDifferentialInjective.ambientDifferential_injective F p


end SteklovLean.Costa
