module

public import Mathlib.Analysis.Complex.BorelCaratheodory
public import Mathlib.Analysis.Complex.Harmonic.Liouville
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.Analysis.Normed.Module.Normalize
public import Mathlib.Basic.Real.Sign
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
public import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff
public import Mathlib.RingTheory.Complex
public import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
public import Mathlib.Topology.TietzeExtension
public import SteklovLean.Costa.ActualGTJacobiEquation
public import SteklovLean.Costa.BoundaryDifferenceQuarterRescale
public import SteklovLean.Costa.FlowWeightedJet

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open Set Filter Metric Complex CostaChallenge
open scoped NNReal Topology ContDiff
set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 200000

/-- The actual physical boundary-flattening map is smooth of all orders on
the closed GT square, not only twice differentiable. -/
theorem costaGTPhysicalArticleMap_contDiffAt_smooth
    (ε ρ : ℝ) (hρ : 0 < ρ) (hρle : ρ ≤ 1 / 8)
    (γ : ℝ → ℂ) (t₀ : ℝ)
    (c : CostaBoundaryProjectionFlatteningChart γ t₀)
    (p : CostaGTPlane) (hp : p ∈ costaGTOuterHalfSquare) :
    ContDiffAt ℝ ∞ (costaGTPhysicalArticleMap γ t₀ ε ρ c) p := by
  let g : ℝ → ℝ := c.graphFunction
  let R : CostaGTPlane →L[ℝ] CostaGTPlane :=
    ρ • ContinuousLinearMap.id ℝ CostaGTPlane
  let U : CostaGTPlane → CostaGTPlane := costaBoundaryProjectionUnflattening g
  let A : CostaGTPlane → ℂ :=
    costaArticleGraphAffineMap γ t₀ (ε / Real.pi) omega
  have hpX : p.1 ∈ Icc (-(1 / 32 : ℝ)) (1 / 32) := hp.1
  have hpXabs : |p.1| ≤ 1 / 32 := abs_le.mpr hpX
  have hpScaled : |ρ * p.1| ≤ 1 / 32 := by
    rw [abs_mul, abs_of_pos hρ]
    calc
      ρ * |p.1| ≤ (1 / 8) * (1 / 32) :=
        mul_le_mul hρle hpXabs (by norm_num) (by norm_num)
      _ ≤ 1 / 32 := by norm_num
  have hpBall : ρ * p.1 ∈ Metric.closedBall 0 (1 / 32 : ℝ) := by
    simpa [Metric.mem_closedBall, dist_eq_norm, Real.norm_eq_abs] using hpScaled
  have hpTarget : (R p).1 ∈ c.parameterChart.target := by
    change ρ * p.1 ∈ c.parameterChart.target
    exact c.target_uniform_radius hpBall
  have hgAt : ContDiffAt ℝ ∞ g (R p).1 := by
    have h := c.graph_smooth.contDiffAt
      (c.parameterChart.open_target.mem_nhds hpTarget)
    simpa [g] using h
  have hUAt : ContDiffAt ℝ ∞ U (R p) := by
    change ContDiffAt ℝ ∞ (fun z : CostaGTPlane => (z.1, z.2 + g z.1)) (R p)
    have hfst : ContDiffAt ℝ ∞ (fun z : CostaGTPlane => z.1) (R p) :=
      contDiffAt_fst
    have hsnd : ContDiffAt ℝ ∞ (fun z : CostaGTPlane => z.2) (R p) :=
      contDiffAt_snd
    have hgcomp : ContDiffAt ℝ ∞ (fun z : CostaGTPlane => g z.1) (R p) :=
      hgAt.comp (R p) hfst
    exact hfst.prodMk (hsnd.add hgcomp)
  have hRAt : ContDiffAt ℝ ∞ R p := R.contDiff.contDiffAt
  have hLAt : ContDiffAt ℝ ∞ (U ∘ R) p := hUAt.comp p hRAt
  have hA : ContDiff ℝ ∞ A := by
    dsimp [A, costaArticleGraphAffineMap]
    let M : CostaGTPlane →L[ℝ] ℂ :=
      (ε / Real.pi) • costaArticleGraphFrameLinearMap
        (‖deriv γ t₀‖)
        ((‖deriv γ t₀‖)⁻¹ • deriv γ t₀)
        (Complex.I * ((‖deriv γ t₀‖)⁻¹ • deriv γ t₀))
    change ContDiff ℝ ∞ ((fun _ : CostaGTPlane =>
      omega + (ε / Real.pi) • γ t₀) + fun z => M z)
    exact contDiff_const.add M.contDiff
  have hAAt : ContDiffAt ℝ ∞ A (U (R p)) :=
    hA.contDiffAt
  have hQAt : ContDiffAt ℝ ∞ (A ∘ (U ∘ R)) p := hAAt.comp p hLAt
  change ContDiffAt ℝ ∞ (A ∘ (U ∘ R)) p
  simpa [A, U, R, g, costaGTPhysicalArticleMap,
    costaBoundaryProjectionUnflattening, Function.comp_def] using hQAt


/-- The actual Costa time-reading in the physical flattened chart. -/
def costaGTPhysicalTimeLocal
    (H : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (α : ℝ≥0) (u : CostaPhysicalHoleWeightedSource H ε hε α)
    (γ : ℝ → ℂ) (t₀ ρ : ℝ) (c : CostaBoundaryProjectionFlatteningChart γ t₀) :
    CostaGTPlane → ℝ :=
  costaTimeReading H ε hε α u ∘ costaGTPhysicalArticleMap γ t₀ ε ρ c

/-- The real physical flattening chart supplies the smoothness, interior
membership and exact local reading required by the boundary regularity bridge. -/
theorem costaGTPhysicalTimeLocal_chart_conditions
    (H : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (α : ℝ≥0) (u : CostaPhysicalHoleWeightedSource H ε hε α)
    (γ : ℝ → ℂ) (t₀ ρ δ : ℝ) (c : CostaBoundaryProjectionFlatteningChart γ t₀)
    (hρ : 0 < ρ) (hδ : 0 < δ) (hρeq : ρ = 16*δ) (hδsmall : δ ≤ 1/128)
    (hinterior : ∀ x ∈ Icc (-(1/32:ℝ)) (1/32), ∀ r : ℝ,
      |r-c.graphFunction x| ≤ δ →
        (ε < (costaInvariantTorusSaddleScale ∘ costaTorusProjection)
          (costaArticleGraphAffineMap γ t₀ (ε/Real.pi) omega (x,r)) ↔ r < c.graphFunction x))
    (hregular : ∀ p ∈ costaGTOuterHalfSquareInterior,
      costaGTPhysicalArticleMap γ t₀ ε ρ c p ∈ costaRegularParameters)
    (v : CostaGTPlane → ℝ)
    (hlocal : ∀ p ∈ costaGTOuterHalfSquareInterior,
      v =ᶠ[𝓝 p] costaGTPhysicalTimeLocal H ε hε α u γ t₀ ρ c) :
    ∀ z ∈ interior costaGTQuarterHalfSquare,
      let y := costaGTSpatialDilation (1/4) z
      ContDiffAt ℝ ∞ (costaGTPhysicalArticleMap γ t₀ ε ρ c) y ∧
      costaGTPhysicalArticleMap γ t₀ ε ρ c y ∈ costaPhysicalHoleInteriorLift ε ∧
      costaGTPhysicalArticleMap γ t₀ ε ρ c y ∈ costaRegularParameters ∧
      v =ᶠ[𝓝 y] (costaTimeReading H ε hε α u ∘ costaGTPhysicalArticleMap γ t₀ ε ρ c) := by
  have hρle : ρ ≤ 1/8 := by rw [hρeq]; nlinarith
  have hsub : costaGTQuarterHalfSquare ⊆ costaGTOuterHalfSquare :=
    costaGTQuarterHalfSquare_subset_inner.trans (fun z hz =>
      (costaGTInnerHalfSquare_tangential_overlap 0 (by norm_num) hz).1)
  intro z hz
  have hz' : z ∈ costaGTOuterHalfSquareInterior := interior_mono hsub hz
  have hy : costaGTSpatialDilation (1/4) z ∈ interior costaGTInnerHalfSquare :=
    costaGTQuarterDilation_outerInterior_to_innerInterior hz'
  have hy' : costaGTSpatialDilation (1/4) z ∈ costaGTOuterHalfSquareInterior :=
    (costaGTInnerHalfSquareInterior_tangential_overlap 0 (by norm_num) hy).1
  exact ⟨costaGTPhysicalArticleMap_contDiffAt_smooth ε ρ hρ hρle γ t₀ c _ (interior_subset hy'),
    costaGTPhysicalArticleMap_mem_interiorLift ε ρ δ hρ hδ hρeq hδsmall γ t₀ c hinterior _ hy',
    hregular _ hy',hlocal _ hy'⟩


end SteklovLean.Costa
