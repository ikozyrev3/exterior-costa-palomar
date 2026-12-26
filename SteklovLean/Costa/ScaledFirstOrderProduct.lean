module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.AlgebraicTopology.SingularHomology.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.ContDiffHolder.Pointwise
public import Mathlib.Analysis.Calculus.Deriv.Star
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Calculus.TaylorIntegral
public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.Analysis.Complex.Isometry
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import Mathlib.Analysis.Fourier.AddCircleMulti
public import Mathlib.Analysis.InnerProductSpace.Completion
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
public import Mathlib.Analysis.InnerProductSpace.LinearPMap
public import Mathlib.Analysis.InnerProductSpace.NormDet
public import Mathlib.Analysis.InnerProductSpace.OfNorm
public import Mathlib.Analysis.InnerProductSpace.Trace
public import Mathlib.Analysis.Normed.Lp.LpEquiv
public import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative
public import Mathlib.Analysis.Normed.Operator.Fredholm.Basic
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Elliptic.Weierstrass
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
public import Mathlib.Geometry.Manifold.Algebra.Structures
public import Mathlib.Geometry.Manifold.MFDeriv.Tangent
public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import Mathlib.Geometry.Manifold.SmoothApprox
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion
public import Mathlib.Geometry.Manifold.VectorBundle.LocalFrame
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.DistLEIntegral
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.Tactic
public import Mathlib.Topology.MetricSpace.HolderNorm

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open Set
set_option maxHeartbeats 4000000

theorem costa_abs_product_difference (a b c d : ℝ) :
    |a*b-c*d| ≤ |a| * |b-d| + |d| * |a-c| := by
  have he : a*b-c*d = a*(b-d)+d*(a-c) := by ring
  rw [he]
  simpa only [abs_mul] using abs_add_le (a*(b-d)) (d*(a-c))

/-- Product rule and scaled Hölder control for two real first-order fields.
The common bounds are assumptions on the inputs, and the derivative of the
product and its uniform constants are derived. -/
theorem costaScaledFirstOrder_product
    (S : Set ℝ) (α ρ M : ℝ) (hρ : 0 ≤ ρ) (hM : 0 ≤ M)
    (f g df dg : ℝ → ℝ)
    (hfirst : ∀ x ∈ S,
      HasDerivAt f (df x) x ∧ HasDerivAt g (dg x) x ∧
      |f x| ≤ M ∧ |g x| ≤ M ∧ |df x| ≤ ρ*M ∧ |dg x| ≤ ρ*M)
    (hholder : ∀ x ∈ S, ∀ y ∈ S,
      |f x-f y| ≤ (M*ρ^α)*|x-y|^α ∧
      |g x-g y| ≤ (M*ρ^α)*|x-y|^α ∧
      |df x-df y| ≤ (M*ρ*ρ^α)*|x-y|^α ∧
      |dg x-dg y| ≤ (M*ρ*ρ^α)*|x-y|^α) :
    (∀ x ∈ S, HasDerivAt (fun x => f x*g x) (df x*g x+f x*dg x) x ∧
      |df x*g x+f x*dg x| ≤ 2*ρ*M^2) ∧
    ∀ x ∈ S, ∀ y ∈ S,
      |(df x*g x+f x*dg x)-(df y*g y+f y*dg y)| ≤
        (4*M^2*ρ*ρ^α)*|x-y|^α := by
  constructor
  · intro x hx
    obtain ⟨hfx,hgx,hf,hg,hdf,hdg⟩ := hfirst x hx
    refine ⟨?_,?_⟩
    · convert hfx.mul hgx using 1 <;> ring
    · calc
        |df x*g x+f x*dg x| ≤ |df x*g x| + |f x*dg x| := abs_add_le _ _
        _ = |df x| * |g x| + |f x| * |dg x| := by rw [abs_mul,abs_mul]
        _ ≤ (ρ*M)*M+M*(ρ*M) := by
          exact add_le_add (mul_le_mul hdf hg (abs_nonneg _) (mul_nonneg hρ hM))
            (mul_le_mul hf hdg (abs_nonneg _) hM)
        _ = 2*ρ*M^2 := by ring
  · intro x hx y hy
    obtain ⟨_,_,hfx,hgx,hdfx,hdgx⟩ := hfirst x hx
    obtain ⟨_,_,hfy,hgy,hdfy,hdgy⟩ := hfirst y hy
    obtain ⟨hfhold,hghold,hdfhold,hdghold⟩ := hholder x hx y hy
    let r := ρ^α
    let d := |x-y|^α
    have hr : 0 ≤ r := Real.rpow_nonneg hρ _
    have hd : 0 ≤ d := Real.rpow_nonneg (abs_nonneg _) _
    have hA : |df x*g x-df y*g y| ≤ 2*M^2*ρ*r*d := by
      calc
        _ ≤ |df x| * |g x-g y| + |g y| * |df x-df y| := costa_abs_product_difference _ _ _ _
        _ ≤ (ρ*M)*((M*r)*d)+M*((M*ρ*r)*d) := by
          exact add_le_add
            (mul_le_mul hdfx hghold (abs_nonneg _) (mul_nonneg hρ hM))
            (mul_le_mul hgy hdfhold (abs_nonneg _) hM)
        _ = 2*M^2*ρ*r*d := by ring
    have hB : |f x*dg x-f y*dg y| ≤ 2*M^2*ρ*r*d := by
      calc
        _ ≤ |f x| * |dg x-dg y| + |dg y| * |f x-f y| := costa_abs_product_difference _ _ _ _
        _ ≤ M*((M*ρ*r)*d)+(ρ*M)*((M*r)*d) := by
          exact add_le_add
            (mul_le_mul hfx hdghold (abs_nonneg _) hM)
            (mul_le_mul hdgy hfhold (abs_nonneg _) (mul_nonneg hρ hM))
        _ = 2*M^2*ρ*r*d := by ring
    have he : (df x*g x+f x*dg x)-(df y*g y+f y*dg y) =
        (df x*g x-df y*g y)+(f x*dg x-f y*dg y) := by ring
    rw [he]
    calc
      _ ≤ |df x*g x-df y*g y| + |f x*dg x-f y*dg y| := abs_add_le _ _
      _ ≤ 2*M^2*ρ*r*d+2*M^2*ρ*r*d := add_le_add hA hB
      _ = (4*M^2*ρ*ρ^α)*|x-y|^α := by dsimp [r,d]; ring

end SteklovLean.Costa
