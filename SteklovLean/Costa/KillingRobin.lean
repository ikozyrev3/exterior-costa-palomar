module

public import SteklovLean.Costa.KillingRobinHalfPlane

@[expose] public section

/-! # Rotation fields on an exterior free boundary surface: the Robin condition -/
noncomputable section
namespace SteklovLean.Costa
open CostaChallenge Filter Topology Set Manifold
open scoped ContDiff Manifold

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold SurfaceModel ∞ M] {Y : SurfaceImmersion M}

/-- `N` is a `C¹` unit normal field along `Y`. -/
structure IsUnitNormalField (Y : SurfaceImmersion M) (N : M → Space) : Prop where
  smooth : ContMDiff SurfaceModel 𝓘(ℝ, Space) 1 N
  unit : ∀ p, ‖N p‖ = 1
  normal : ∀ p v, inner ℝ (N p) (mvfderiv SurfaceModel Y.toFun p v) = 0

theorem surface_range : range SurfaceModel = chartHalfPlane :=
  range_modelWithCornersEuclideanHalfSpace 2


end SteklovLean.Costa
