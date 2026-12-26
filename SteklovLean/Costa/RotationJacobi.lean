module

public import SteklovLean.Costa.JacobiOperator
public import SteklovLean.Costa.TorusGroupAction

@[expose] public section

/-! The actual bounded axial rotation component solves the geometric Jacobi equation. -/
noncomputable section
namespace SteklovLean.Costa
open Complex Manifold Filter InnerProductSpace Laplacian
open scoped Topology RealInnerProductSpace


/-- The statement of `lem:no_kernel`: a bounded Jacobi field which transforms by the vertical
character is zero. It is a theorem, `costaNoEquivariantKernel` in `InputFree/KernelFree`; the
construction is written before that theorem and takes the statement as an argument. -/
def CostaNoEquivariantKernel : Prop :=
  ∀ u ∈ costaBoundedJacobiFields, (∀ e : costaArticleSymmetryGroup, ∀ q,
    u (costaArticleSourceAction e q) = costaArticleCharacter e * u q) → u = 0


end SteklovLean.Costa
