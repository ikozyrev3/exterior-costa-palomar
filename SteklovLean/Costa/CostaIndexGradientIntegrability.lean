module

public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.Conformal.InnerProduct
public import Mathlib.Analysis.Calculus.ContDiff.WithLp
public import Mathlib.Analysis.Complex.Harmonic.Analytic
public import Mathlib.Analysis.Convex.Measure
public import Mathlib.Analysis.Distribution.Sobolev
public import Mathlib.Analysis.Meromorphic.TrailingCoefficient
public import Mathlib.Analysis.Normed.Lp.SmoothApprox
public import Mathlib.MeasureTheory.SpecificCodomains.Pi
public import SteklovLean.Costa.CostaIndexCutoffLocalization
public import SteklovLean.Costa.CostaIndexGraphCarrier
public import SteklovLean.Costa.CostaPotentialIntegrability

@[expose] public section

/-! # Integrability of the global Costa cutoff gradient

For sufficiently small scales, the deviation of the global cutoff from one
is supported in a relatively compact neighborhood of the regular saddle.
Subtracting its constant outer value therefore gives a compactly supported
smooth scalar whose actual metric-gradient density is integrable on the
Costa carrier.
-/

noncomputable section
namespace SteklovLean.Costa

open Bundle Manifold MeasureTheory Metric Set
open scoped ContDiff Topology

local notation "J" => 𝓘(ℝ, ℂ)

local instance costaIndexGradientIntegrabilityRiemannianBundle :
    RiemannianBundle (fun q : costaRegularTorusOpen => TangentSpace J q) :=
  costaIntrinsicRiemannianBundle

local instance costaIndexGradientIntegrabilityContinuousRiemannianBundle :
    IsContinuousRiemannianBundle ℂ
      (fun q : costaRegularTorusOpen => TangentSpace J q) := by
  exact costaIntrinsicContinuousRiemannianBundle

/-- For all sufficiently small scales, the actual squared metric-gradient
density of the global smooth Costa cutoff is integrable on the regular
carrier. -/
theorem exists_small_costaIndexGlobalSmoothLogCutoff_gradient_energy_integrable :
    ∃ ε : ℝ, 0 < ε ∧ ∀ δ : ℝ, 0 < δ → δ < 1 → δ ≤ ε →
      Integrable
        (fun q : costaRegularTorusOpen =>
          ‖SteklovLean.ContGrad.grad J (costaIndexGlobalSmoothLogCutoff δ) q‖ ^ 2)
        costaInducedAreaMeasure := by
  obtain ⟨R, hR, e, hchart⟩ := exists_costaIndex_saddleGraph_regular_chart
  let r : ℝ := R / 2
  have hr : 0 < r := by dsimp [r]; linarith
  have hrR : r < R := by dsimp [r]; linarith
  have hclosedBallSource : closedBall (0 : ℂ) r ⊆ e.source := by
    intro z hz
    have hzR : z ∈ ball (0 : ℂ) R := by
      apply Metric.mem_ball.mpr
      exact lt_of_le_of_lt (Metric.mem_closedBall.mp hz) hrR
    exact (hchart z hzR).1
  have hballSource : ball (0 : ℂ) r ⊆ e.source :=
    Metric.ball_subset_closedBall.trans hclosedBallSource
  let V : Set costaRegularTorusOpen := e '' ball (0 : ℂ) r
  have hVopen : IsOpen V :=
    e.isOpen_image_of_subset_source Metric.isOpen_ball hballSource
  let U : Set CostaParameterTorus := (Subtype.val :
      costaRegularTorusOpen → CostaParameterTorus) '' V
  have hUopen : IsOpen U :=
    isOpen_costaRegularTorusDomain.isOpenMap_subtype_val V hVopen
  have hzero : (0 : ℂ) ∈ ball (0 : ℂ) r := Metric.mem_ball_self hr
  have hprojection : (e 0 : CostaParameterTorus) = costaTorusProjection omega := by
    have h := (hchart 0 (Metric.ball_subset_ball (le_of_lt hrR) hzero)).2.1
    simpa only [saddleHorizontalChart_symm_zero] using h
  have hsaddle : costaTorusProjection omega ∈ U :=
    ⟨e 0, ⟨0, hzero, rfl⟩, hprojection⟩
  obtain ⟨ε, hε, hlocal⟩ :=
    costaIndexGlobalCutoff_sub_one_tsupport_subset_of_small hUopen hsaddle
  have hK : IsCompact (e '' closedBall (0 : ℂ) r) :=
    (isCompact_closedBall (0 : ℂ) r).image_of_continuousOn
      (e.continuousOn.mono hclosedBallSource)
  refine ⟨ε, hε, ?_⟩
  intro δ hδ hδone hδε
  let v : costaRegularTorusOpen → ℝ := fun q => costaIndexGlobalSmoothLogCutoff δ q - 1
  have hvSupport : tsupport v ⊆ e '' closedBall (0 : ℂ) r := by
    intro p hp
    have hpU := hlocal δ hδ hδone hδε hp
    have hpV : p ∈ V := by
      rcases hpU with ⟨p', hp', hval⟩
      have hpEq : p' = p := Subtype.ext hval
      simpa [hpEq] using hp'
    rcases hpV with ⟨z, hz, rfl⟩
    exact ⟨z, Metric.ball_subset_closedBall hz, rfl⟩
  have hvc : HasCompactSupport v :=
    hK.of_isClosed_subset (isClosed_tsupport v) hvSupport
  have hη : ContMDiff J 𝓘(ℝ, ℝ) 1 (costaIndexGlobalSmoothLogCutoff δ) :=
    (costaIndexGlobalSmoothLogCutoff_contMDiff δ hδ hδone).of_le (by norm_num)
  have hv : ContMDiff J 𝓘(ℝ, ℝ) 1 v := by
    change ContMDiff J 𝓘(ℝ, ℝ) 1
      (costaIndexGlobalSmoothLogCutoff δ - fun _ : costaRegularTorusOpen => 1)
    exact hη.sub contMDiff_const
  have hsum : costaIndexGlobalSmoothLogCutoff δ =
      v + (fun _ : costaRegularTorusOpen => (1 : ℝ)) := by
    funext q
    simp [v]
  have hvMD : MDifferentiable J 𝓘(ℝ, ℝ) v := hv.mdifferentiable (by norm_num)
  have hgrad (q : costaRegularTorusOpen) :
      SteklovLean.ContGrad.grad J (costaIndexGlobalSmoothLogCutoff δ) q =
        SteklovLean.ContGrad.grad J v q := by
    rw [hsum, SteklovLean.ContGrad.grad_add J hvMD mdifferentiable_const q,
      SteklovLean.ContGrad.grad_const, add_zero]
  have hdir := integrable_costaDirichletDensity_of_contMDiff_hasCompactSupport v hv hvc
  have hEq : (fun q : costaRegularTorusOpen =>
      SteklovLean.Pointwise.dfNorm J v q ^ 2) =
      (fun q =>
        ‖SteklovLean.ContGrad.grad J (costaIndexGlobalSmoothLogCutoff δ) q‖ ^ 2) := by
    funext q
    rw [costaDirichletDensity_eq_gradient_norm_sq v q, hgrad q]
  rw [hEq] at hdir
  exact hdir

end SteklovLean.Costa
