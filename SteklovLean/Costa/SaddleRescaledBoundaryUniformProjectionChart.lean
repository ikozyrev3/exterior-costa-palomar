module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.AlgebraicTopology.SingularHomology.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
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

/-! A quantitative local coordinate on the actual shrinking-hole boundary.
The coordinate is projection onto the tangent at its center. Its domain and
image contain fixed-radius balls, uniformly in the hole scale. -/

noncomputable section
namespace SteklovLean.Costa

open Metric Set
open scoped Topology ContDiff NNReal

lemma deriv_innerSL_curve_for_projection
    {γ : ℝ → ℂ} {t : ℝ} (hγ : DifferentiableAt ℝ γ t) (u : ℂ) :
    deriv (fun s : ℝ ↦ innerSL ℝ u (γ s)) t = innerSL ℝ u (deriv γ t) := by
  have h := (innerSL ℝ u).hasFDerivAt.comp t hγ.hasFDerivAt
  have hd := h.hasDerivAt.deriv
  simpa only [Function.comp_def, ContinuousLinearMap.comp_apply,
    fderiv_apply_one_eq_deriv] using hd

/-- A projected parameter has a uniform quantitative inverse chart whenever
the curve has speed at least one half and tangent Lipschitz constant two. -/
theorem costa_uniform_tangent_projection_chart
    (γ : ℝ → ℂ) (hγ : ContDiff ℝ ∞ γ)
    (hsecond : ∀ t : ℝ, ‖deriv (deriv γ) t‖ ≤ 2)
    (t₀ : ℝ) (hspeed : (1 / 2 : ℝ) ≤ ‖deriv γ t₀‖) :
    ∃ e : OpenPartialHomeomorph ℝ ℝ,
      e.source = ball t₀ (1 / 8) ∧
      (e : ℝ → ℝ) = (fun t ↦
        (‖deriv γ t₀‖)⁻¹ *
          (inner ℝ ((‖deriv γ t₀‖)⁻¹ • deriv γ t₀) (γ t) -
            inner ℝ ((‖deriv γ t₀‖)⁻¹ • deriv γ t₀) (γ t₀))) ∧
      e t₀ = 0 ∧
      closedBall 0 (1 / 32) ⊆ e.target ∧
      ContDiffOn ℝ ∞ e e.source ∧
      ContDiffOn ℝ ∞ e.symm e.target := by
  let v : ℝ := ‖deriv γ t₀‖
  let u : ℂ := v⁻¹ • deriv γ t₀
  let q : ℝ → ℝ := fun t ↦ innerSL ℝ u (γ t)
  let p : ℝ → ℝ := fun t ↦ v⁻¹ * (q t - q t₀)
  have hvpos : 0 < v := by dsimp [v]; linarith
  have hvne : v ≠ 0 := ne_of_gt hvpos
  have hu : ‖u‖ = 1 := by
    change ‖(v⁻¹ : ℝ) • deriv γ t₀‖ = 1
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hvpos)]
    dsimp [v]
    field_simp [hvne]
  have hγ2 : ContDiff ℝ 2 γ := hγ.of_le (by norm_num)
  have hderivC1 : ContDiff ℝ 1 (deriv γ) := hγ2.deriv'
  have hsecond' : Differentiable ℝ (deriv γ) :=
    hderivC1.differentiable (by norm_num)
  have htangentLip : LipschitzWith (2 : NNReal) (deriv γ) := by
    apply lipschitzWith_of_nnnorm_deriv_le hsecond'
    intro t
    exact_mod_cast hsecond t
  have hqCont : ContDiff ℝ ∞ q := by
    dsimp [q]
    exact (innerSL ℝ u).contDiff.comp hγ
  have hpCont : ContDiff ℝ ∞ p := by
    dsimp [p]
    exact (contDiff_const.mul (hqCont.sub contDiff_const))
  have hγdiff : Differentiable ℝ γ := hγ.differentiable (by simp)
  have hqderiv (t : ℝ) :
      deriv q t = innerSL ℝ u (deriv γ t) := by
    dsimp [q]
    exact deriv_innerSL_curve_for_projection (hγdiff t) u
  have hpderiv (t : ℝ) : deriv p t = v⁻¹ * innerSL ℝ u (deriv γ t) := by
    dsimp [p]
    rw [deriv_const_mul_field, deriv_sub_const, hqderiv]
    rw [innerSL_apply_apply]
    rw [real_inner_eq_re_inner ℂ, RCLike.inner_apply]
    rw [RCLike.re_eq_complex_re]
  have hpderiv_center : deriv p t₀ = 1 := by
    rw [hpderiv]
    change v⁻¹ * innerSL ℝ (v⁻¹ • deriv γ t₀) (deriv γ t₀) = 1
    rw [innerSL_apply_apply]
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq]
    dsimp [v]
    field_simp [hvne]
  have hpderiv_diff (t : ℝ) :
      deriv p t - deriv p t₀ =
        v⁻¹ * inner ℝ u (deriv γ t - deriv γ t₀) := by
    rw [hpderiv, hpderiv, ← mul_sub]
    rw [innerSL_apply_apply, innerSL_apply_apply, inner_sub_right]
  have hpderiv_error (t : ℝ) :
      |deriv p t - 1| ≤ 4 * |t - t₀| := by
    rw [← hpderiv_center, hpderiv_diff]
    have hinner := abs_real_inner_le_norm u (deriv γ t - deriv γ t₀)
    have hdist := htangentLip.dist_le_mul t t₀
    rw [Real.dist_eq] at hdist
    have hnormdiff : ‖deriv γ t - deriv γ t₀‖ ≤ 2 * |t - t₀| := by
      simpa [dist_eq_norm, Real.norm_eq_abs] using hdist
    have hinv : v⁻¹ ≤ 2 := by
      calc
        v⁻¹ ≤ (1 / 2 : ℝ)⁻¹ := (inv_le_inv₀ hvpos (by norm_num)).2 (by simpa [v] using hspeed)
        _ = 2 := by norm_num
    calc
      |v⁻¹ * inner ℝ u (deriv γ t - deriv γ t₀)| =
          v⁻¹ * |inner ℝ u (deriv γ t - deriv γ t₀)| := by
        rw [abs_mul, abs_of_pos (inv_pos.mpr hvpos)]
      _ ≤ v⁻¹ * (‖u‖ * ‖deriv γ t - deriv γ t₀‖) :=
        mul_le_mul_of_nonneg_left hinner (by positivity)
      _ = v⁻¹ * ‖deriv γ t - deriv γ t₀‖ := by rw [hu]; ring
      _ ≤ 2 * ‖deriv γ t - deriv γ t₀‖ :=
        mul_le_mul_of_nonneg_right hinv (norm_nonneg _)
      _ ≤ 2 * (2 * |t - t₀|) := by gcongr
      _ = 4 * |t - t₀| := by ring
  have hderivBound : ∀ t ∈ ball t₀ (1 / 8 : ℝ),
      ‖deriv (p - id) t‖₊ ≤ (1 / 2 : NNReal) := by
    intro t ht
    have ht' : |t - t₀| < (1 / 8 : ℝ) := by
      simpa [Real.dist_eq] using ht
    have herr := hpderiv_error t
    have hpAt : DifferentiableAt ℝ p t := hpCont.differentiable (by simp) t
    have hnorm : ‖deriv (p - id) t‖ = |deriv p t - 1| := by
      simp [deriv_sub, hpAt, Real.norm_eq_abs]
    have hreal : ‖deriv (p - id) t‖ ≤ (1 / 2 : ℝ) := by
      rw [hnorm]
      nlinarith
    exact_mod_cast hreal
  have hpminusCont : ContDiff ℝ ∞ (p - id) := hpCont.sub contDiff_id
  have happrox : ApproximatesLinearOn p (ContinuousLinearMap.id ℝ ℝ)
      (ball t₀ (1 / 8 : ℝ)) (1 / 2 : NNReal) := by
    rw [ApproximatesLinearOn.approximatesLinearOn_iff_lipschitzOnWith]
    exact (convex_ball t₀ (1 / 8 : ℝ)).lipschitzOnWith_of_nnnorm_deriv_le
      (fun x _ ↦ (hpminusCont.differentiable (by simp) x)) hderivBound
  let E : ℝ ≃L[ℝ] ℝ := ContinuousLinearEquiv.refl ℝ ℝ
  have happroxE : ApproximatesLinearOn p (E : ℝ →L[ℝ] ℝ)
      (ball t₀ (1 / 8 : ℝ)) (1 / 2 : NNReal) := happrox
  have hcontract : Subsingleton ℝ ∨
      (1 / 2 : NNReal) < ‖(E.symm : ℝ →L[ℝ] ℝ)‖₊⁻¹ :=
    Or.inr (by norm_num [E])
  let e := ApproximatesLinearOn.toOpenPartialHomeomorph p (ball t₀ (1 / 8 : ℝ))
    happroxE hcontract isOpen_ball
  have hsource : e.source = ball t₀ (1 / 8 : ℝ) := by
    simp [e]
  have hcenter : p t₀ = 0 := by simp [p]
  have hsmallSource : closedBall t₀ (1 / 16 : ℝ) ⊆ ball t₀ (1 / 8 : ℝ) := by
    intro x hx
    have hx' : dist x t₀ ≤ (1 / 16 : ℝ) := by simpa using hx
    have hlt : (1 / 16 : ℝ) < (1 / 8 : ℝ) := by norm_num
    exact mem_ball.mpr (lt_of_le_of_lt hx' hlt)
  have himage := happroxE.closedBall_subset_target hcontract isOpen_ball (by norm_num) hsmallSource
  have hball : closedBall 0 (1 / 32 : ℝ) ⊆ e.target := by
    intro y hy
    have hsimp : ((↑((‖(E.symm : ℝ →L[ℝ] ℝ)‖₊)⁻¹ : NNReal) - ↑(1 / 2 : NNReal)) * (1 / 16 : ℝ)) = (1 / 32 : ℝ) := by
      norm_num [E]
    have hy' : y ∈ closedBall (p t₀)
        ((↑((‖(E.symm : ℝ →L[ℝ] ℝ)‖₊)⁻¹ : NNReal) - ↑(1 / 2 : NNReal)) * (1 / 16 : ℝ)) := by
      change dist y (p t₀) ≤ _
      rw [hcenter, hsimp, dist_zero_right]
      simpa only [Metric.mem_closedBall, dist_zero_right] using hy
    exact himage hy'
  have hmap : (e : ℝ → ℝ) = p := by
    simp [e]
  have heCont : ContDiffOn ℝ ∞ e e.source := by
    rw [hsource, hmap]
    exact hpCont.contDiffOn
  have heInvCont : ContDiffOn ℝ ∞ e.symm e.target := by
    intro y hy
    have hx : e.symm y ∈ e.source := e.map_target hy
    have hder : HasDerivAt e (deriv p (e.symm y)) (e.symm y) := by
      rw [hmap]
      exact (hpCont.differentiable (by simp) (e.symm y)).hasDerivAt
    have hxball : e.symm y ∈ ball t₀ (1 / 8 : ℝ) := by simpa [hsource] using hx
    have herr := hpderiv_error (e.symm y)
    have hdist : |e.symm y - t₀| < (1 / 8 : ℝ) := by
      simpa [Real.dist_eq] using hxball
    have hnonzero : deriv p (e.symm y) ≠ 0 := by
      intro hz
      rw [hz] at herr
      norm_num at herr
      nlinarith
    exact (e.contDiffAt_symm_deriv hnonzero hy hder hpCont.contDiffAt).contDiffWithinAt
  refine ⟨e, hsource, ?_, ?_, ?_, heCont, heInvCont⟩
  · rw [hmap]
    simp [p, q, u, v, innerSL_apply_apply]
  · rw [hmap, hcenter]
  · exact hball


end SteklovLean.Costa


