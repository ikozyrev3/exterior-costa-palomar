module

public import Mathlib.Analysis.InnerProductSpace.Trace
public import SteklovLean.ContGrad

@[expose] public section

open Bundle Set
open scoped Manifold Topology BigOperators Bundle ContDiff
noncomputable section
/-!
# Hessian and Laplacian relative to a supplied connection

For a Riemannian manifold and an explicitly supplied tangent covariant derivative, this file
defines the covariant Hessian of a scalar function as the derivative of its metric gradient and
the trace Hessian.  The definitions are deliberately relative to the supplied connection.

## Limitations

No regularity, metric compatibility, torsion-freeness, Levi--Civita uniqueness, Sobolev mapping
property, or agreement with the paper's Laplace--Beltrami operator is asserted here.
-/

namespace SteklovLean.CovariantHessian

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

def hessian (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (f : M → ℝ) (x : M) : TangentSpace I x →L[ℝ] TangentSpace I x :=
  cov (ContGrad.grad I f) x


/- The preceding order-zero result is the first instance of the general section API.  Keeping
   the order parameter explicit is useful for the C¹ chart-assembled connection, while
   the regularity of the gradient is a premise. -/


/-- The covariant Hessian is additive once both gradients are differentiable sections. -/
theorem hessian_add (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    {f g : M → ℝ} (hf : MDifferentiable I 𝓘(ℝ, ℝ) f)
    (hg : MDifferentiable I 𝓘(ℝ, ℝ) g)
    (hdf : ∀ x, MDiffAt (T% (ContGrad.grad I f)) x)
    (hdg : ∀ x, MDiffAt (T% (ContGrad.grad I g)) x) (x : M) :
    hessian I cov (f + g) x = hessian I cov f x + hessian I cov g x := by
  unfold hessian
  have hgrad : ContGrad.grad I (f + g) = ContGrad.grad I f + ContGrad.grad I g := by
    funext y
    exact ContGrad.grad_add I hf hg y
  rw [hgrad]
  exact cov.isCovariantDerivativeOn.add (hdf x) (hdg x)

/-- The covariant Hessian is homogeneous under real scalar multiplication. -/
theorem hessian_smul (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (c : ℝ) {f : M → ℝ} (hf : MDifferentiable I 𝓘(ℝ, ℝ) f)
    (hdf : ∀ x, MDiffAt (T% (ContGrad.grad I f)) x) (x : M) :
    hessian I cov (c • f) x = c • hessian I cov f x := by
  unfold hessian
  have hgrad : ContGrad.grad I (c • f) = c • ContGrad.grad I f := by
    funext y
    exact ContGrad.grad_smul I c hf y
  rw [hgrad]
  exact cov.isCovariantDerivativeOn.smul_const c (hdf x)


/- A local frame on a set only gives continuity on that set.  This variant is kept separate from
the global theorem so a chart trivialization cannot be mistaken for a global frame. -/


/- The corresponding restriction-level density statement is the honest API for a local chart
frame. -/


def laplacian (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (f : M → ℝ) (x : M) : ℝ :=
  LinearMap.trace ℝ (TangentSpace I x) (hessian I cov f x).toLinearMap


/-- The supplied trace-Hessian is additive on scalar fields whose metric gradients are
differentiable sections.  This is only the pointwise algebra ; `cov` is not identified with the Levi--Civita connection. -/
theorem laplacian_add (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    {f g : M → ℝ} (hf : ContGrad.HasDiffGrad I f) (hg : ContGrad.HasDiffGrad I g) (x : M) :
    laplacian I cov (f + g) x = laplacian I cov f x + laplacian I cov g x := by
  unfold laplacian
  rw [hessian_add I cov hf.1.mdifferentiable hg.1.mdifferentiable hf.2 hg.2 x]
  exact map_add (LinearMap.trace ℝ (TangentSpace I x)) _ _

/-- The supplied trace-Hessian is homogeneous under real scalar multiplication on fields whose
metric gradients are differentiable sections.  No Sobolev boundedness is inferred here. -/
theorem laplacian_smul (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (c : ℝ) {f : M → ℝ} (hf : ContGrad.HasDiffGrad I f) (x : M) :
    laplacian I cov (c • f) x = c * laplacian I cov f x := by
  unfold laplacian
  rw [hessian_smul I cov c hf.1.mdifferentiable hf.2 x]
  exact map_smul (LinearMap.trace ℝ (TangentSpace I x)) c _


end SteklovLean.CovariantHessian

section AxiomCheck


end AxiomCheck
