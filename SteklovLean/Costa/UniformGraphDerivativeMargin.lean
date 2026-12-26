module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.AlgebraicTopology.SingularHomology.Basic
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Star
public import Mathlib.Analysis.Calculus.FDeriv.Extend
public import Mathlib.Analysis.Calculus.Implicit
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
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
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.Tactic
public import Mathlib.Topology.EMetricSpace.BoundedVariation
public import Mathlib.Topology.MetricSpace.HolderNorm

@[expose] public section

/-! A compact graph turns pointwise transversality into a uniform strip. -/
noncomputable section
namespace SteklovLean.Costa

open Set
open scoped Topology


/-- The strict collar conclusion, needed to identify the open side of the
physical domain below the graph. -/
theorem strict_superlevel_side_of_uniform_vertical_derivative_modulus
    (a b level : ℝ) (g : ℝ → ℝ) (F : ℝ × ℝ → ℝ) (δ : ℝ)
    (hδ : 0 < δ)
    (hF : ∀ x ∈ Icc a b, ∀ y : ℝ, |y - g x| ≤ δ →
      ContDiffAt ℝ 2 F (x, y))
    (hboundary : ∀ x ∈ Icc a b, F (x, g x) = level)
    (m L : ℝ) (hm : 0 < m) (hL : 0 < L)
    (hnegative : ∀ x ∈ Icc a b,
      fderiv ℝ F (x, g x) (0, 1) ≤ -m)
    (hmodulus : ∀ x ∈ Icc a b, ∀ y : ℝ, |y - g x| ≤ δ →
      |fderiv ℝ F (x, y) (0, 1) - fderiv ℝ F (x, g x) (0, 1)| ≤
        L * |y - g x|) :
    ∀ x ∈ Icc a b, ∀ y : ℝ,
      |y - g x| ≤ min δ (m / (2 * L)) →
        (level < F (x, y) ↔ y < g x) := by
  intro x hx y hy
  let d : ℝ := min δ (m / (2 * L))
  let lower : ℝ := g x - d
  let upper : ℝ := g x + d
  have hdpos : 0 < d := by
    dsimp [d]
    exact lt_min hδ (div_pos hm (by positivity))
  have hdleTube : d ≤ δ := min_le_left _ _
  have hdlemodulus : d ≤ m / (2 * L) := min_le_right _ _
  have hlow : lower ≤ upper := by dsimp [lower, upper]; linarith
  have hgraph : g x ∈ Icc lower upper := by
    dsimp [lower, upper]
    constructor <;> linarith
  have hyIcc : y ∈ Icc lower upper := by
    dsimp [lower, upper] at hy ⊢
    rw [abs_le] at hy
    constructor <;> linarith
  have hvertical (t : ℝ) (ht : t ∈ Icc lower upper) :
      |t - g x| ≤ d := by
    change lower ≤ t ∧ t ≤ upper at ht
    dsimp [lower, upper] at ht
    rw [abs_le]
    constructor <;> linarith
  let line : ℝ → ℝ × ℝ := fun t => (x, t)
  have hcont : ContinuousOn (fun t : ℝ => F (x, t)) (Icc lower upper) := by
    intro t ht
    have htclose := hvertical t ht
    have hFt : ContDiffAt ℝ 2 F (x, t) :=
      hF x hx t (htclose.trans hdleTube)
    have hlineAt : ContinuousAt line t := by fun_prop
    change ContinuousWithinAt (F ∘ line) (Icc lower upper) t
    exact ContinuousAt.comp_continuousWithinAt
      (f := line) (g := F) (s := Icc lower upper) (x := t)
      hFt.continuousAt hlineAt.continuousWithinAt
  have hderiv : ∀ t ∈ interior (Icc lower upper),
      deriv (fun s : ℝ => F (x, s)) t < 0 := by
    intro t ht
    have htIcc : t ∈ Icc lower upper := interior_subset ht
    have htclose := hvertical t htIcc
    have hFt : ContDiffAt ℝ 2 F (x, t) :=
      hF x hx t (htclose.trans hdleTube)
    have hlineAt : HasDerivAt line (0, 1) t := by
      simpa [line] using (hasDerivAt_const t x).prodMk (hasDerivAt_id t)
    have hcomp :=
      (hFt.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t hlineAt
    have hderivEq : deriv (fun s : ℝ => F (x, s)) t =
        fderiv ℝ F (x, t) (0, 1) := by
      simpa [line, Function.comp_def] using hcomp.deriv
    have hvariation := hmodulus x hx t (htclose.trans hdleTube)
    have hvariationUpper :
        fderiv ℝ F (x, t) (0, 1) ≤
          fderiv ℝ F (x, g x) (0, 1) + L * |t - g x| := by
      have := (abs_le.mp hvariation).2
      linarith
    have hdistance : L * |t - g x| ≤ m / 2 := by
      calc
        L * |t - g x| ≤ L * d := mul_le_mul_of_nonneg_left htclose hL.le
        _ ≤ L * (m / (2 * L)) := mul_le_mul_of_nonneg_left hdlemodulus hL.le
        _ = m / 2 := by field_simp [ne_of_gt hL]
    rw [hderivEq]
    calc
      fderiv ℝ F (x, t) (0, 1) ≤
          fderiv ℝ F (x, g x) (0, 1) + L * |t - g x| := hvariationUpper
      _ ≤ -m + m / 2 := add_le_add (hnegative x hx) hdistance
      _ < 0 := by linarith
  have hanti : StrictAntiOn (fun t : ℝ => F (x, t)) (Icc lower upper) :=
    strictAntiOn_of_deriv_neg (convex_Icc lower upper) hcont hderiv
  have hlevel : F (x, g x) = level := hboundary x hx
  calc
    level < F (x, y) ↔ F (x, g x) < F (x, y) := by rw [hlevel]
    _ ↔ y < g x := hanti.lt_iff_gt hgraph hyIcc


/-- A Hessian bound on a tube around a graph controls the vertical derivative
between any two points of that tube. Unlike
`vertical_derivative_lipschitz_of_global_hessian_bound`, this local version
requires smoothness and the Hessian estimate only on the vertical intervals
actually used. -/
theorem vertical_derivative_lipschitz_of_hessian_bound_on_graph_tube
    (a b : ℝ) (g : ℝ → ℝ) (F : ℝ × ℝ → ℝ) (δ L : ℝ)
    (hF : ∀ x ∈ Icc a b, ∀ y : ℝ, |y - g x| ≤ δ →
      ContDiffAt ℝ 2 F (x, y))
    (hessian : ∀ x ∈ Icc a b, ∀ y : ℝ, |y - g x| ≤ δ →
      ‖fderiv ℝ (fderiv ℝ F) (x, y)‖ ≤ L) :
    ∀ x ∈ Icc a b, ∀ y z : ℝ,
      |y - g x| ≤ δ → |z - g x| ≤ δ →
        |fderiv ℝ F (x, y) (0, 1) -
          fderiv ℝ F (x, z) (0, 1)| ≤ L * |y - z| := by
  intro x hx y z hy hz
  let e : ℝ × ℝ := (0, 1)
  let line : ℝ → ℝ × ℝ := fun t => (x, t)
  let G : ℝ × ℝ → ℝ := fun p => fderiv ℝ F p e
  let H : ℝ → ℝ := G ∘ line
  let lo : ℝ := g x - δ
  let hi : ℝ := g x + δ
  have hIcc : ∀ t : ℝ, t ∈ Icc lo hi → |t - g x| ≤ δ := by
    intro t ht
    change g x - δ ≤ t ∧ t ≤ g x + δ at ht
    rw [abs_le]
    exact ⟨by linarith, by linarith⟩
  have hyIcc : y ∈ Icc lo hi := by
    change g x - δ ≤ y ∧ y ≤ g x + δ
    rw [abs_le] at hy
    exact ⟨by linarith, by linarith⟩
  have hzIcc : z ∈ Icc lo hi := by
    change g x - δ ≤ z ∧ z ≤ g x + δ
    rw [abs_le] at hz
    exact ⟨by linarith, by linarith⟩
  have hHdiff : ∀ t ∈ Icc lo hi, DifferentiableAt ℝ H t := by
    intro t ht
    have hFt := hF x hx t (hIcc t ht)
    have hD : DifferentiableAt ℝ (fderiv ℝ F) (x, t) :=
      (hFt.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
    have hG : DifferentiableAt ℝ G (x, t) := by
      change DifferentiableAt ℝ (fun p => (fderiv ℝ F p) e) (x, t)
      exact hD.clm_apply (differentiableAt_const e)
    have hline : DifferentiableAt ℝ line t := by
      have hline' : HasDerivAt line (0, 1) t := by
        simpa [line] using (hasDerivAt_const t x).prodMk (hasDerivAt_id t)
      exact hline'.differentiableAt
    exact hG.comp t hline
  have hHderiv : ∀ t ∈ Icc lo hi, ‖deriv H t‖ ≤ L := by
    intro t ht
    have hFt := hF x hx t (hIcc t ht)
    have hD : DifferentiableAt ℝ (fderiv ℝ F) (x, t) :=
      (hFt.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
    have hline : HasDerivAt line (0, 1) t := by
      simpa [line] using (hasDerivAt_const t x).prodMk (hasDerivAt_id t)
    have hG : DifferentiableAt ℝ G (x, t) := by
      change DifferentiableAt ℝ (fun p => (fderiv ℝ F p) e) (x, t)
      exact hD.clm_apply (differentiableAt_const e)
    have hcomp := hG.hasFDerivAt.comp_hasDerivAt t hline
    have hderiv : deriv H t = fderiv ℝ G (x, t) (0, 1) := by
      simpa [H, line] using hcomp.deriv
    have hGformula : fderiv ℝ G (x, t) (0, 1) =
        fderiv ℝ (fderiv ℝ F) (x, t) (0, 1) (0, 1) := by
      have he := congrArg (fun K : ℝ × ℝ →L[ℝ] ℝ => K (0, 1))
        (fderiv_clm_apply hD (differentiableAt_const e))
      simpa [G, e, ContinuousLinearMap.flip_apply] using he
    have hHess := hessian x hx t (hIcc t ht)
    have hdiag :
        ‖fderiv ℝ (fderiv ℝ F) (x, t) (0, 1) (0, 1)‖ ≤ L := by
      calc
        _ ≤ ‖fderiv ℝ (fderiv ℝ F) (x, t) (0, 1)‖ * ‖((0, 1) : ℝ × ℝ)‖ :=
          (fderiv ℝ (fderiv ℝ F) (x, t) (0, 1)).le_opNorm (0, 1)
        _ ≤ (‖fderiv ℝ (fderiv ℝ F) (x, t)‖ * ‖((0, 1) : ℝ × ℝ)‖) *
              ‖((0, 1) : ℝ × ℝ)‖ :=
          mul_le_mul_of_nonneg_right
            ((fderiv ℝ (fderiv ℝ F) (x, t)).le_opNorm (0, 1)) (norm_nonneg _)
        _ = ‖fderiv ℝ (fderiv ℝ F) (x, t)‖ := by norm_num
        _ ≤ L := hHess
    rw [hderiv, hGformula, Real.norm_eq_abs]
    exact hdiag
  have hmv := Convex.norm_image_sub_le_of_norm_deriv_le
    (C := L) (s := Icc lo hi) (x := z) (y := y)
    hHdiff hHderiv (convex_Icc lo hi) hzIcc hyIcc
  simpa [H, G, e, Real.norm_eq_abs] using hmv

/-- A common modulus for the vertical derivative gives an explicit strip
width. This version is useful when the graph, level, and chart vary: the width
depends only on the derivative margin and the supplied modulus, not on a
compactness argument for any one graph. -/
theorem superlevel_side_of_uniform_vertical_derivative_modulus
    (a b level : ℝ) (g : ℝ → ℝ) (F : ℝ × ℝ → ℝ) (δ : ℝ)
    (hδ : 0 < δ)
    (hF : ∀ x ∈ Icc a b, ∀ y : ℝ, |y - g x| ≤ δ →
      ContDiffAt ℝ 2 F (x, y))
    (hboundary : ∀ x ∈ Icc a b, F (x, g x) = level)
    (m L : ℝ) (hm : 0 < m) (hL : 0 < L)
    (hnegative : ∀ x ∈ Icc a b,
      fderiv ℝ F (x, g x) (0, 1) ≤ -m)
    (hmodulus : ∀ x ∈ Icc a b, ∀ y : ℝ, |y - g x| ≤ δ →
      |fderiv ℝ F (x, y) (0, 1) - fderiv ℝ F (x, g x) (0, 1)| ≤
        L * |y - g x|) :
    ∀ x ∈ Icc a b, ∀ y : ℝ,
      |y - g x| ≤ min δ (m / (2 * L)) →
        (level ≤ F (x, y) ↔ y ≤ g x) := by
  intro x hx y hy
  let d : ℝ := min δ (m / (2 * L))
  let lower : ℝ := g x - d
  let upper : ℝ := g x + d
  have hdpos : 0 < d := by
    dsimp [d]
    exact lt_min hδ (div_pos hm (by positivity))
  have hdleTube : d ≤ δ := min_le_left _ _
  have hdlemodulus : d ≤ m / (2 * L) := min_le_right _ _
  have hlow : lower ≤ upper := by dsimp [lower, upper]; linarith
  have hgraph : g x ∈ Icc lower upper := by
    dsimp [lower, upper]
    constructor <;> linarith
  have hyIcc : y ∈ Icc lower upper := by
    dsimp [lower, upper] at hy ⊢
    rw [abs_le] at hy
    constructor <;> linarith
  have hvertical (t : ℝ) (ht : t ∈ Icc lower upper) :
      |t - g x| ≤ d := by
    change lower ≤ t ∧ t ≤ upper at ht
    dsimp [lower, upper] at ht
    rw [abs_le]
    constructor <;> linarith
  let line : ℝ → ℝ × ℝ := fun t => (x, t)
  have hcont : ContinuousOn (fun t : ℝ => F (x, t)) (Icc lower upper) := by
    intro t ht
    have htclose := hvertical t ht
    have hFt : ContDiffAt ℝ 2 F (x, t) :=
      hF x hx t (htclose.trans hdleTube)
    have hlineAt : ContinuousAt line t := by fun_prop
    change ContinuousWithinAt (F ∘ line) (Icc lower upper) t
    exact ContinuousAt.comp_continuousWithinAt
      (f := line) (g := F) (s := Icc lower upper) (x := t)
      hFt.continuousAt hlineAt.continuousWithinAt
  have hderiv : ∀ t ∈ interior (Icc lower upper),
      deriv (fun s : ℝ => F (x, s)) t < 0 := by
    intro t ht
    have htIcc : t ∈ Icc lower upper := interior_subset ht
    have htclose := hvertical t htIcc
    have hFt : ContDiffAt ℝ 2 F (x, t) :=
      hF x hx t (htclose.trans hdleTube)
    have hlineAt : HasDerivAt line (0, 1) t := by
      simpa [line] using (hasDerivAt_const t x).prodMk (hasDerivAt_id t)
    have hcomp :=
      (hFt.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t hlineAt
    have hderivEq : deriv (fun s : ℝ => F (x, s)) t =
        fderiv ℝ F (x, t) (0, 1) := by
      simpa [line, Function.comp_def] using hcomp.deriv
    have hvariation := hmodulus x hx t (htclose.trans hdleTube)
    have hvariationUpper :
        fderiv ℝ F (x, t) (0, 1) ≤
          fderiv ℝ F (x, g x) (0, 1) + L * |t - g x| := by
      have := (abs_le.mp hvariation).2
      linarith
    have hdistance : L * |t - g x| ≤ m / 2 := by
      calc
        L * |t - g x| ≤ L * d := mul_le_mul_of_nonneg_left htclose hL.le
        _ ≤ L * (m / (2 * L)) := mul_le_mul_of_nonneg_left hdlemodulus hL.le
        _ = m / 2 := by field_simp [ne_of_gt hL]
    rw [hderivEq]
    calc
      fderiv ℝ F (x, t) (0, 1) ≤
          fderiv ℝ F (x, g x) (0, 1) + L * |t - g x| := hvariationUpper
      _ ≤ -m + m / 2 := add_le_add (hnegative x hx) hdistance
      _ < 0 := by linarith
  have hanti : StrictAntiOn (fun t : ℝ => F (x, t)) (Icc lower upper) :=
    strictAntiOn_of_deriv_neg (convex_Icc lower upper) hcont hderiv
  have hlevel : F (x, g x) = level := hboundary x hx
  calc
    level ≤ F (x, y) ↔ F (x, g x) ≤ F (x, y) := by rw [hlevel]
    _ ↔ y ≤ g x := hanti.le_iff_ge hgraph hyIcc


end SteklovLean.Costa


