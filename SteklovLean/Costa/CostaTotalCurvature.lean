module

public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
public import Mathlib.Analysis.Calculus.DerivativeTest
public import Mathlib.Analysis.Calculus.FDeriv.ContinuousMultilinearMap
public import Mathlib.Analysis.InnerProductSpace.NormPow
public import Mathlib.Analysis.Normed.Module.Normalize
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.Basic.Real.Sign
public import Mathlib.Data.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
public import Mathlib.Topology.Homotopy.Lifting
public import SteklovLean.Costa.CHMGenusOneChart
public import SteklovLean.Costa.CHMGenusOnePrimitive
public import SteklovLean.Costa.CHMSphereArea
public import SteklovLean.Costa.CompactifiedPotentialCover

@[expose] public section

/-!
# The total curvature of the Costa surface

The Gauss map is `𝔞/℘'`, and `℘'` takes almost every value at three points of
the torus. Hence the integral of the Gauss curvature is `-12π`. Embeddedness is
not used.
-/

noncomputable section
namespace SteklovLean.Costa
open Filter Set Topology Metric Manifold MeasureTheory
open Bundle SteklovLean.ImmersionMinimalCoordinates InnerProductSpace SteklovLean.ImmersionNormalProjection SteklovLean.ImmersionInducedMetric
open SteklovLean.ImmersionPullbackMetric SteklovLean.ImmersionSecondFundamentalFormSymmetry
open scoped ContDiff NNReal ENNReal Manifold RealInnerProductSpace


/-- The normalized function `℘'` on the plane. -/
def costaW (z : ℂ) : ℂ := (chmGenusOnePoint z).2


theorem costaW_scale_ne : (2 * e₁ * (Real.sqrt e₁.re : ℂ)) ≠ 0 := by
  have hs : (Real.sqrt e₁.re : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr e₁_re_pos).ne'
  exact mul_ne_zero (mul_ne_zero two_ne_zero e₁_ne_zero) hs

theorem costaW_analytic {z : ℂ} (hz : z ∉ squareLattice) : AnalyticAt ℂ costaW z := by
  refine Complex.analyticAt_iff_eventually_differentiableAt.mpr ?_
  filter_upwards [squarePeriods.isClosed_lattice.isOpen_compl.mem_nhds hz] with w hw
  exact (hasDerivAt_wpPrime_regular hw).differentiableAt.div_const _

theorem costaW_deriv {z : ℂ} (hz : z ∉ squareLattice) :
    deriv costaW z = (6 * wp z ^ 2 - 2 * e₁ ^ 2) / (2 * e₁ * (Real.sqrt e₁.re : ℂ)) :=
  ((hasDerivAt_wpPrime_regular hz).div_const _).deriv


/-- The energy of the Gauss map is twice the pulled back spherical area. -/
theorem costaGauss_energy {z : ℂ} (hz : z ∉ squareLattice) :
    costaGaussNormalCoverEnergy z =
      2 * (‖deriv costaW z‖^2 * chmSphereDensity (chmPeriodConstant 1) (costaW z)) := by
  have hc : 0 < chmPeriodConstant 1 := chm_periodConstant_pos 1 one_pos
  have he : costaGaussNormal =ᶠ[𝓝 z]
      chmAmbient ∘ chmNormal ∘ fun z => costaW z / chmPeriodConstant 1 := by
    filter_upwards [squarePeriods.isClosed_lattice.isOpen_compl.mem_nhds hz] with w hw
    rw [← chmGenusOne_normal hw, chmGenusOneLift_coe hw]
    rfl
  change chmNormalEnergy costaGaussNormal z = _
  rw [chmNormalEnergy, he.fderiv_eq]
  change chmNormalEnergy _ z = _
  rw [chmNormal_energy ((costaW_analytic hz).differentiableAt.hasDerivAt.div_const _),
    chmSphereDensity]
  simp only [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc]
  field_simp
  ring

/-- The points where `℘'` is a local coordinate. -/
def costaGoodPoints : Set costaRegularTorusOpen :=
  {q | 6 * wp (Quotient.out (q : CostaParameterTorus)) ^ 2 - 2 * e₁ ^ 2 ≠ 0}

theorem costaGoodPoints_finite : costaGoodPointsᶜ.Finite := by
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq (e₁^2/3) two_pos
  let P (q : costaRegularTorusOpen) := chmGenusOnePoint (Quotient.out (q : CostaParameterTorus))
  have hP : Function.Injective P := fun p q h => by
    have h1 := (chmGenusOnePoint_fibers (costa_chart_center_regular p).1
      (costa_chart_center_regular q).1).mp h
    refine Subtype.ext ?_
    rw [← Quotient.out_eq (p : CostaParameterTorus), ← Quotient.out_eq (q : CostaParameterTorus)]
    exact (QuotientAddGroup.eq_iff_sub_mem.mpr h1).symm
  let X : Set ℂ := {c / e₁, -c / e₁}
  have hX : X.Finite := toFinite _
  let Y : Set ℂ := ⋃ x ∈ X, {w | w^2 = chmPolynomialValue 2 x}
  have hY : Y.Finite := hX.biUnion fun x _ => chmPower_finite 1 _
  refine ((hX.prod hY).preimage hP.injOn).subset fun q hq => ?_
  have h0 : 6 * wp (Quotient.out (q : CostaParameterTorus)) ^ 2 - 2 * e₁ ^ 2 = 0 := not_not.mp hq
  have h1 : (P q).1 ∈ X := by
    have h2 : wp (Quotient.out (q : CostaParameterTorus)) ^ 2 = c^2 := by
      linear_combination h0 / 6 - hc
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp h2 with h | h
    · exact Or.inl (congrArg (· / e₁) h)
    · exact Or.inr (congrArg (· / e₁) h)
  exact ⟨h1, mem_biUnion h1 (chmGenusOnePoint_curve (costa_chart_center_regular q).1)⟩


end SteklovLean.Costa
