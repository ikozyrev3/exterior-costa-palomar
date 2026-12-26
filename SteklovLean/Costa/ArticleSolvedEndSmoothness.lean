module

public import Mathlib.Analysis.Complex.BorelCaratheodory
public import Mathlib.Analysis.Complex.Harmonic.Liouville
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.Analysis.InnerProductSpace.NormPow
public import Mathlib.Analysis.Normed.Module.Normalize
public import Mathlib.Basic.Real.Sign
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
public import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff
public import Mathlib.RingTheory.Complex
public import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
public import Mathlib.Topology.TietzeExtension
public import SteklovLean.Costa.ArticleEndSourceTrace
public import SteklovLean.Costa.ArticleEndSourceTraceRegularity
public import SteklovLean.Costa.FlowWeightedJet

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open CostaChallenge Complex Filter Set Bornology
open scoped Topology ContDiff NNReal ComplexConjugate
set_option maxHeartbeats 16000000

/-- A tail represented by a horizontal graph eventually lies outside any
fixed physical radius. -/
theorem costaEndGraph_eventually_position_gt (γ : ℂ → ℂ) (h : ℂ → ℝ) (ε : ℝ)
    (hgraph : ∀ᶠ w in cobounded ℂ, costaEuclideanCover (γ w) =
      WithLp.toLp 2 ![w.re,w.im,h w]) :
    ∀ᶠ w in cobounded ℂ, ε < ‖costaEuclideanCover (γ w)‖ := by
  filter_upwards [hgraph,eventually_cobounded_le_norm (E := ℂ) (ε+1)] with w hgraph hw
  have hhorizontal : costaArticleAmbientHorizontalPosition (costaEuclideanCover (γ w)) = w := by
    rw [hgraph]
    apply Complex.ext <;> simp [costaArticleAmbientHorizontalPosition]
  calc
    ε < ‖w‖ := by linarith
    _ = ‖costaArticleAmbientHorizontalPosition (costaEuclideanCover (γ w))‖ := by rw [hhorizontal]
    _ ≤ ‖costaEuclideanCover (γ w)‖ := costaArticleAmbientHorizontalPosition_norm_le _

/-- On a strict physical-interior tail, the article source trace inherits
smoothness from the actual solved time reading. -/
theorem costaArticlePhysicalHoleSourceTrace_eventually_smooth_of_endData
    (H : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (hεscale : ε < costaArticleScaleRadius H) (α : ℝ≥0)
    (u : CostaPhysicalHoleWeightedSource H ε hε α) (γ : ℂ → ℂ)
    (hsource : ∀ z : costaPhysicalHoleInteriorLift ε, z.val ∈ costaRegularParameters →
      ContDiffAt ℝ ∞ (costaTimeReading H ε hε α u) z.val)
    (hregular : ∀ᶠ w in cobounded ℂ, γ w ∈ costaRegularParameters)
    (hposition : ∀ᶠ w in cobounded ℂ, ε < ‖costaEuclideanCover (γ w)‖)
    (hparameter : ∀ᶠ w in cobounded ℂ, ContDiffAt ℝ ∞ γ w) :
    ∀ᶠ w in cobounded ℂ, ContDiffAt ℝ ∞ (costaArticlePhysicalHoleSourceTrace H ε hε α u γ) w := by
  let f := costaTimeReading H ε hε α u
  have hopen : IsOpen (costaPhysicalHoleInteriorLift ε) := costaPhysicalHoleInteriorLift_isOpen ε
  filter_upwards [hregular,hposition,hparameter] with w hwreg hwpos hwγ
  have hmem : γ w ∈ costaPhysicalHoleInteriorLift ε :=
    costaPhysicalHoleInteriorLift_of_regular_position_gt H ε hεscale (γ w) hwreg hwpos
  have hcomp : ContDiffAt ℝ ∞ (f ∘ γ) w := (hsource ⟨γ w,hmem⟩ hwreg).comp w hwγ
  have hlocal : costaArticlePhysicalHoleSourceTrace H ε hε α u γ =ᶠ[𝓝 w] f ∘ γ := by
    have hpre : γ ⁻¹' (costaPhysicalHoleInteriorLift ε) ∈ 𝓝 w :=
      hwγ.continuousAt.preimage_mem_nhds (hopen.mem_nhds hmem)
    filter_upwards [hpre] with z hz
    have hdomain : costaTorusProjection (γ z) ∈ costaPhysicalHoleDomain ε := interior_subset hz
    let z' : costaPhysicalHoleInteriorLift ε := ⟨γ z,hz⟩
    have hcarrier : costaPhysicalHoleInteriorReading ε z' = ⟨costaTorusProjection (γ z),hdomain⟩ := by
      apply Subtype.ext
      rfl
    rw [costaArticlePhysicalHoleSourceTrace_of_mem H ε hε α u γ z hdomain]
    change localWeightedHolderScalarMultiplier (costaPhysicalHoleWeight H ε)
      u.val.1 (⟨costaTorusProjection (γ z),hdomain⟩ : CostaPhysicalHoleCarrier ε) =
        openLiftReading (costaPhysicalHoleInteriorLift ε) (costaPhysicalHoleInteriorReading ε)
          (localWeightedHolderScalarMultiplier (costaPhysicalHoleWeight H ε) u.val.1) (γ z)
    rw [← hcarrier]
    exact (openLiftReading_mem (costaPhysicalHoleInteriorLift ε) (costaPhysicalHoleInteriorReading ε)
      (localWeightedHolderScalarMultiplier (costaPhysicalHoleWeight H ε) u.val.1) z').symm
  exact hcomp.congr_of_eventuallyEq hlocal

/-- All three actual graph parameters are smooth on their exterior tails. -/
theorem costaArticleEndGraphParameters_eventually_smooth :
    (∀ᶠ w in cobounded ℂ, ContDiffAt ℝ ∞ costaPlanarGraphParameter w) ∧
    (∀ᶠ w in cobounded ℂ, ContDiffAt ℝ ∞ (fun z : ℂ => (1/2:ℂ) + costaHalfGraphDisplacement z) w) ∧
    (∀ᶠ w in cobounded ℂ, ContDiffAt ℝ ∞ costaUpperGraphParameter w) := by
  have hp : ∀ᶠ w in cobounded ℂ, ContDiffAt ℝ ∞ costaPlanarGraphParameter w := by
    have hi : ∀ᶠ q in 𝓝 (0:ℂ), ContDiffAt ℝ ω (costaPlanarInversionChart.symm : ℂ → ℂ) q :=
      contDiffAt_costaPlanarInverse_analytic.eventually (by simp)
    filter_upwards [tendsto_costaHorizontalInversion.eventually hi,
      eventually_cobounded_le_norm (E := ℂ) 1] with w hw hn
    have hw0 : w ≠ 0 := by intro h; norm_num [h] at hn
    have hc : ContDiffAt ℝ ∞ (conj : ℂ → ℂ) w := Complex.conjCLE.contDiff.contDiffAt
    have hInv : ContDiffAt ℝ ∞ costaHorizontalInversion w := by
      unfold costaHorizontalInversion
      simp only [div_eq_mul_inv]
      fun_prop (disch := simpa using hw0)
    exact (hw.of_le (by simp)).comp w hInv
  have hl : ∀ᶠ w in cobounded ℂ, ContDiffAt ℝ ∞
      (fun z : ℂ => (1/2:ℂ) + costaHalfGraphDisplacement z) w := by
    have hi : ∀ᶠ q in 𝓝 (0:ℂ), ContDiffAt ℝ ω (costaHalfInversionChart.symm : ℂ → ℂ) q :=
      contDiffAt_costaHalfInverse_analytic.eventually (by simp)
    filter_upwards [tendsto_costaCatenoidHorizontalInversion.eventually hi,
      eventually_cobounded_le_norm (E := ℂ) 1] with w hw hn
    have hw0 : w ≠ 0 := by intro h; norm_num [h] at hn
    have hInv : ContDiffAt ℝ ∞ costaCatenoidHorizontalInversion w := by
      unfold costaCatenoidHorizontalInversion
      simp only [div_eq_mul_inv]
      fun_prop (disch := simpa using hw0)
    exact contDiffAt_const.add ((hw.of_le (by simp)).comp w hInv)
  have hu : ∀ᶠ w in cobounded ℂ, ContDiffAt ℝ ∞ costaUpperGraphParameter w := by
    filter_upwards [tendsto_negative_quarter_turn_cobounded.eventually hl] with w hw
    have hrotate : ContDiffAt ℝ ∞ (fun z : ℂ => -I*z) w := by fun_prop
    have hbase := hw.comp w hrotate
    have hI : ContDiff ℝ ∞ (fun z : ℂ => I*z) := by fun_prop
    change ContDiffAt ℝ ∞ (fun z : ℂ => I * ((1/2:ℂ) + costaHalfGraphDisplacement (-I*z))) w
    exact hI.contDiffAt.comp w hbase
  exact ⟨hp,hl,hu⟩

/-- The three source traces along actual graph parameters are smooth when
the physical-hole time reading is smooth on its regular interior. -/
theorem costaArticleSolvedEndSourceTraces_eventually_smooth
    (H : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (hεscale : ε < costaArticleScaleRadius H) (α : ℝ≥0)
    (u : CostaPhysicalHoleWeightedSource H ε hε α)
    (hsource : ∀ z : costaPhysicalHoleInteriorLift ε, z.val ∈ costaRegularParameters →
      ContDiffAt ℝ ∞ (costaTimeReading H ε hε α u) z.val) :
    (∀ᶠ w in cobounded ℂ, ContDiffAt ℝ ∞
      (costaArticlePhysicalHoleSourceTrace H ε hε α u costaPlanarGraphParameter) w) ∧
    (∀ᶠ w in cobounded ℂ, ContDiffAt ℝ ∞
      (costaArticlePhysicalHoleSourceTrace H ε hε α u
        (fun z => (1/2:ℂ) + costaHalfGraphDisplacement z)) w) ∧
    (∀ᶠ w in cobounded ℂ, ContDiffAt ℝ ∞
      (costaArticlePhysicalHoleSourceTrace H ε hε α u costaUpperGraphParameter) w) := by
  obtain ⟨hp,hl,hu⟩ := costaArticleEndGraphParameters_eventually_smooth
  exact ⟨costaArticlePhysicalHoleSourceTrace_eventually_smooth_of_endData H ε hε hεscale α u
      costaPlanarGraphParameter hsource costaPlanarGraphParameter_eventually_regular
      (costaEndGraph_eventually_position_gt _ _ ε costaPlanarGraph_eventually_position) hp,
    costaArticlePhysicalHoleSourceTrace_eventually_smooth_of_endData H ε hε hεscale α u
      (fun z => (1/2:ℂ) + costaHalfGraphDisplacement z) hsource
      costaHalfGraphDisplacement_eventually_regular
      (costaEndGraph_eventually_position_gt _ _ ε costaHalfGraph_eventually_position) hl,
    costaArticlePhysicalHoleSourceTrace_eventually_smooth_of_endData H ε hε hεscale α u
      costaUpperGraphParameter hsource costaUpperGraphParameter_eventually_regular
      (costaEndGraph_eventually_position_gt _ _ ε costaUpperGraph_eventually_position) hu⟩

/-- Smoothness of the normal-angle factor follows from smoothness of its
actual graph parameter on a regular tail. -/
theorem costaArticleEndNormalPairing_eventually_smooth (γ : ℂ → ℂ) (v : CostaAmbient)
    (hregular : ∀ᶠ w in cobounded ℂ, γ w ∈ costaRegularParameters)
    (hparameter : ∀ᶠ w in cobounded ℂ, ContDiffAt ℝ ∞ γ w) :
    ∀ᶠ w in cobounded ℂ, ContDiffAt ℝ ∞ (fun w => inner ℝ v (costaGaussNormal (γ w))) w := by
  filter_upwards [hregular,hparameter] with w hwreg hwparam
  have hnormal : ContDiffAt ℝ ∞ costaGaussNormal (γ w) := contDiffAt_costaGaussNormal_of_nonlattice hwreg.1
  have hcomp := hnormal.comp w hwparam
  change ContDiffAt ℝ ∞ ((innerSL ℝ v) ∘ costaGaussNormal ∘ γ) w
  exact (innerSL ℝ v).contDiff.contDiffAt.comp w hcomp


/-- A smooth complex tail remains smooth after the fixed isometric end-plane
coordinate change. -/
theorem costaEndPlane_smooth_tail_of_complex (f : ℂ → ℝ)
    (hf : ∀ᶠ w in cobounded ℂ, ContDiffAt ℝ ∞ f w) :
    ∃ R : ℝ, 0 < R ∧ ContDiffOn ℝ ∞ (f ∘ costaEndPlaneCoordinate) {x : CostaEndPlane | R < ‖x‖} := by
  obtain ⟨r,_,hr⟩ := (Filter.hasBasis_cobounded_norm (E := ℂ)).mem_iff.mp hf
  refine ⟨max r 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _),?_⟩
  intro x hx
  have hx' : r ≤ ‖costaEndPlaneCoordinate x‖ := by
    rw [costaEndPlaneCoordinate.norm_map]
    exact (le_max_left _ _).trans (le_of_lt hx)
  have hfx : ContDiffAt ℝ ∞ f (costaEndPlaneCoordinate x) := hr hx'
  exact (hfx.comp x costaEndPlaneCoordinate.contDiff.contDiffAt).contDiffWithinAt

/-- Tail smoothness and the independent asymptotic expansion yield the exact
regular graph predicate. -/
theorem costaRegularEndGraph_of_smooth_tail_and_expansion (f : CostaEndPlane → ℝ) (μ ζ : ℝ)
    (hs : ∃ R : ℝ, 0 < R ∧ ContDiffOn ℝ ∞ f {x : CostaEndPlane | R < ‖x‖})
    (he : HasRegularEndExpansion f μ ζ) : IsRegularEndGraph f μ ζ := by
  obtain ⟨R1,hR1,hS⟩ := hs
  obtain ⟨R2,C,hR2,hC,hE⟩ := he
  refine ⟨max R1 R2,C,lt_of_lt_of_le hR1 (le_max_left _ _),hC,?_,?_⟩
  · apply hS.mono
    intro x hx
    change R1 < ‖x‖
    exact lt_of_le_of_lt (le_max_left _ _) hx
  · intro x hx
    exact hE x ((le_max_right _ _).trans hx)

/-- The actual three source-shifted graph heights in the fixed end plane. -/
def costaSolvedPlanarEndProfile (H : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (α : ℝ≥0) (u : CostaPhysicalHoleWeightedSource H ε hε α) (x : CostaEndPlane) : ℝ :=
  costaPlanarGraphHeight (costaEndPlaneCoordinate x) -
    costaArticlePhysicalHoleSourceTrace H ε hε α u costaPlanarGraphParameter (costaEndPlaneCoordinate x) /
      costaArticlePlanarEndTheta (costaEndPlaneCoordinate x)

def costaSolvedLowerEndProfile (H : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (α : ℝ≥0) (u : CostaPhysicalHoleWeightedSource H ε hε α) (x : CostaEndPlane) : ℝ :=
  costaLowerEndHeight x + costaArticlePhysicalHoleSourceTrace H ε hε α u
    (fun z => (1/2:ℂ) + costaHalfGraphDisplacement z) (costaEndPlaneCoordinate x) /
      costaArticleLowerEndTheta (costaEndPlaneCoordinate x)

def costaSolvedUpperEndProfile (H : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (α : ℝ≥0) (u : CostaPhysicalHoleWeightedSource H ε hε α) (x : CostaEndPlane) : ℝ :=
  costaUpperEndHeight x + costaArticlePhysicalHoleSourceTrace H ε hε α u
    costaUpperGraphParameter (costaEndPlaneCoordinate x) /
      costaArticleUpperEndTheta (costaEndPlaneCoordinate x)


end SteklovLean.Costa
