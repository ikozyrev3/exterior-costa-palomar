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
public import SteklovLean.Costa.ActualGTBoundaryArticleParameter
public import SteklovLean.Costa.ActualGTHessianChartPullback
public import SteklovLean.Costa.ActualGTSourceCarrierHolder
public import SteklovLean.Costa.ActualHoleLowWeightBoundaryProximity
public import SteklovLean.Costa.FlowResidualDescent
public import SteklovLean.Costa.SaddleArticlePhysicalLevelStrip

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open Set Metric Filter CostaChallenge
open scoped NNReal Topology
set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 200000

variable {ε : ℝ}
local notation "Ω" => CostaPhysicalHoleCarrier ε
local notation "S" => costaPhysicalHoleInteriorLift ε
local notation "P" => costaPhysicalHoleInteriorReading ε

theorem costaCarrier_chart_pair {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : C(Ω,E)) (B : ℝ) (hb : 0 ≤ B)
    (hf : ∀ z : S, ∃ D : ℂ →L[ℝ] E, HasFDerivAt (openLiftReading S P f) D z.val ∧ ‖D‖ ≤ B)
    (ψ : CostaGTPlane → ℂ) (g : CostaGTPlane → Ω)
    (hg : ContinuousOn g costaGTOuterHalfSquare)
    (hi : ∀ p ∈ costaGTOuterHalfSquareInterior, ∃ z : S, z.val = ψ p ∧ P z = g p)
    (hd : ∀ p ∈ costaGTOuterHalfSquareInterior, DifferentiableAt ℝ ψ p)
    (L M : ℝ) (hl : 0 ≤ L) (hψ : LipschitzOnWith L.toNNReal ψ costaGTOuterHalfSquare)
    (hinv : ∀ p ∈ costaGTOuterHalfSquare, ∀ q ∈ costaGTOuterHalfSquare,
      dist p q ≤ M * dist (g p) (g q))
    (x y : Ω) (hx : x ∈ g '' costaGTOuterHalfSquare) (hy : y ∈ g '' costaGTOuterHalfSquare) :
    ‖f x - f y‖ ≤ B * L * M * dist x y := by
  have hder (p) (hp : p ∈ costaGTOuterHalfSquareInterior) :
      DifferentiableAt ℝ (f ∘ g) p ∧ ‖fderiv ℝ (f ∘ g) p‖ ≤ B * L := by
    obtain ⟨z,hz,_⟩ := hi p hp
    obtain ⟨D,hD,hb'⟩ := hf z
    rw [hz] at hD
    have he : f ∘ g =ᶠ[𝓝 p] (openLiftReading S P f) ∘ ψ := by
      filter_upwards [isOpen_interior.mem_nhds hp] with q hq
      obtain ⟨w,hw,hw'⟩ := hi q hq
      simp only [Function.comp_apply,← hw,← hw',openLiftReading_mem S P f w]
    have h := (hD.comp p (hd p hp).hasFDerivAt).congr_of_eventuallyEq he
    have hL := norm_fderiv_le_of_lipschitzOn ℝ (mem_interior_iff_mem_nhds.mp hp) hψ
    rw [Real.coe_toNNReal _ hl] at hL
    refine ⟨h.differentiableAt, ?_⟩
    rw [h.fderiv]
    exact (D.opNorm_comp_le _).trans (mul_le_mul hb' hL (norm_nonneg _) hb)
  have hLip : LipschitzOnWith (B*L).toNNReal (f ∘ g) costaGTOuterHalfSquareInterior := by
    apply costaGTOuterHalfSquare_convex.interior.lipschitzOnWith_of_nnnorm_fderiv_le
      (fun p hp => (hder p hp).1)
    intro p hp
    rw [← NNReal.coe_le_coe,coe_nnnorm,Real.coe_toNNReal _ (mul_nonneg hb hl)]
    exact (hder p hp).2
  have hc := hLip.closure (by rw [costaGTOuterHalfSquareInterior_closure]; exact f.continuous.comp_continuousOn hg)
  rw [costaGTOuterHalfSquareInterior_closure] at hc
  obtain ⟨p,hp,rfl⟩ := hx
  obtain ⟨q,hq,rfl⟩ := hy
  have h := hc.dist_le_mul p hp q hq
  rw [Real.coe_toNNReal _ (mul_nonneg hb hl),dist_eq_norm] at h
  rw [mul_assoc (B*L)]
  exact h.trans (mul_le_mul_of_nonneg_left (hinv p hp q hq) (mul_nonneg hb hl))

theorem costaCarrierTimeJet_boundary_pair
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε ρ δ : ℝ)
    (hε : 0 < ε) (hεle : ε ≤ 1)
    (hρ : 0 < ρ) (hρle : ρ ≤ 1 / 8) (hδ : 0 < δ)
    (hρeq : ρ = 16 * δ) (hδsmall : δ ≤ 1 / 128)
    (α : ℝ≥0) (hsmall : ε < costaArticleScaleRadius hHM)
    (u : CostaPhysicalHoleWeightedSource hHM ε hε α)
    (γ : ℝ → ℂ) (t₀ : ℝ)
    (c : CostaBoundaryProjectionFlatteningChart γ t₀)
    (hspeed : (1 / 2 : ℝ) ≤ ‖deriv γ t₀‖)
    (hchartSpeed : ‖deriv γ t₀‖ ≤ 2)
    (hgraphSlope : ∀ x : ℝ, x ∈ closedBall 0 (1 / 32 : ℝ) →
      ‖deriv c.graphFunction x‖ ≤ 1)
    (hclosed : ∀ x ∈ Icc (-(1 / 32 : ℝ)) (1 / 32), ∀ r : ℝ,
      |r - c.graphFunction x| ≤ δ →
        (ε ≤ (costaInvariantTorusSaddleScale ∘ costaTorusProjection)
          (costaArticleGraphAffineMap γ t₀ (ε / Real.pi) omega (x, r)) ↔
          r ≤ c.graphFunction x))
    (hinterior : ∀ x ∈ Icc (-(1 / 32 : ℝ)) (1 / 32), ∀ r : ℝ,
      |r - c.graphFunction x| ≤ δ →
        (ε < (costaInvariantTorusSaddleScale ∘ costaTorusProjection)
          (costaArticleGraphAffineMap γ t₀ (ε / Real.pi) omega (x, r)) ↔
          r < c.graphFunction x)) :
    let g := costaGTPhysicalArticleCarrierMap ε ρ δ hρ hδ hρeq hδsmall γ t₀ c hclosed
    let J := costaCarrierTimeJet hHM ε hε α u
    ∀ x ∈ ball (g 0) (ε * ρ / (128 * Real.pi)), ∀ y ∈ ball (g 0) (ε * ρ / (128 * Real.pi)),
      ‖(J x).1 - (J y).1‖ ≤ 48 * ‖u‖ * dist x y ∧
      ‖(J x).2.1 - (J y).2.1‖ ≤ 48 * (‖u‖ / ε) * dist x y := by
  intro carrier J x hx y hy
  have hzero : (0 : CostaGTPlane) ∈ costaGTOuterHalfSquare := by
    change (0 : ℝ) ∈ Icc (-(1 / 32 : ℝ)) (1 / 32) ∧
      (0 : ℝ) ∈ Icc (-(1 / 32 : ℝ)) 0
    norm_num
  have himage :
      ball (carrier 0) (ε * ρ / (128 * Real.pi)) ⊆
        carrier '' costaGTOuterHalfSquare := by
    intro q hq
    have hcenter : (carrier 0).val = costaTorusProjection
        (costaArticleGraphAffineMap γ t₀ (ε / Real.pi) omega
          (0 : CostaGTPlane)) := by
      simp only [carrier, costaGTPhysicalArticleCarrierMap, dite_eq_left hzero]
      rw [costaGTPhysicalArticleMap]
      simp only [Prod.fst_zero, Prod.snd_zero, mul_zero, zero_add]
      rw [CostaBoundaryProjectionFlatteningChart.graph_value_center γ t₀ c]
      rfl
    have hdist : dist q.val
        (costaTorusProjection
          (costaArticleGraphAffineMap γ t₀ (ε / Real.pi) omega
            (0 : CostaGTPlane))) < ε * ρ / (128 * Real.pi) := by
      simpa only [Metric.mem_ball, Subtype.dist_eq, hcenter] using hq
    obtain ⟨p, hp, hmap⟩ := costaGTPhysicalArticleCarrierMap_contains_boundary_ball
      ε ρ δ hε hρ hρle hδ hρeq hδsmall γ t₀ c hspeed hgraphSlope hclosed q hdist
    refine ⟨p, hp, ?_⟩
    simpa only [carrier] using hmap
  let ψ := costaGTPhysicalArticleMap γ t₀ ε ρ c
  have hg : ContinuousOn carrier costaGTOuterHalfSquare :=
    (costaGTPhysicalArticleCarrierMap_lipschitzOn_scaled ε ρ δ hε hρ hρle hδ hρeq hδsmall
      γ t₀ c hchartSpeed hgraphSlope hclosed).continuousOn
  have hi (p) (hp : p ∈ costaGTOuterHalfSquareInterior) :
      ∃ z : costaPhysicalHoleInteriorLift ε, z.val = ψ p ∧ costaPhysicalHoleInteriorReading ε z = carrier p := by
    refine ⟨⟨ψ p,costaGTPhysicalArticleMap_mem_interiorLift ε ρ δ hρ hδ hρeq hδsmall
      γ t₀ c hinterior p hp⟩,rfl,?_⟩
    apply Subtype.ext
    simp only [carrier,costaGTPhysicalArticleCarrierMap,dite_eq_left (interior_subset hp)]
    rfl
  have hd (p) (hp : p ∈ costaGTOuterHalfSquareInterior) : DifferentiableAt ℝ ψ p :=
    (costaGTPhysicalArticleMap_contDiffAt_two ε ρ hρ hρle γ t₀ c p (interior_subset hp)).differentiableAt
      (by norm_num)
  have hψ := costaGTPhysicalArticleMap_lipschitzOn_scaled ε ρ hε hρ hρle γ t₀ c hchartSpeed hgraphSlope
  have hinv := costaGTPhysicalArticleCarrierMap_antilipschitzOn ε ρ δ hε hεle hρ hρle hδ
    hρeq hδsmall γ t₀ c hspeed hchartSpeed hgraphSlope hclosed
  have bound {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      (f : C(CostaPhysicalHoleCarrier ε,E)) (B : ℝ) (hb : 0 ≤ B)
      (hf : ∀ z : costaPhysicalHoleInteriorLift ε, ∃ D : ℂ →L[ℝ] E,
        HasFDerivAt (openLiftReading _ (costaPhysicalHoleInteriorReading ε) f) D z.val ∧ ‖D‖ ≤ B) :
      ‖f x - f y‖ ≤ 48 * B * dist x y := by
    have h := costaCarrier_chart_pair f B hb hf ψ carrier hg hi hd (12 * ε * ρ / Real.pi)
      (4 * Real.pi / (ε * ρ)) (by positivity) hψ hinv x y (himage hx) (himage hy)
    convert h using 1
    field_simp
    ring
  constructor
  · apply bound (localWeightedHolderScalarMultiplier (costaPhysicalHoleWeight hHM ε) u.val.1)
      ‖u‖ (norm_nonneg _)
    intro z
    exact ⟨_,weightedOpenC2Graph_first_derivative α _ (costaPhysicalHoleWeight_pos hHM ε hε)
      _ (costaPhysicalHoleInteriorReading ε) u z,
      costaPhysicalHoleWeightedSource_gradient_norm_le hHM ε hε α u _⟩
  · apply bound u.val.2.1 (‖u‖ / ε) (by positivity)
    intro z
    exact ⟨_,weightedOpenC2Graph_second_derivative α _ (costaPhysicalHoleWeight_pos hHM ε hε)
      _ (costaPhysicalHoleInteriorReading ε) u z,
      costaPhysicalHoleWeightedSource_hessian_norm_le_of_weight_lower hHM ε hε α u ε hε _
        (costaPhysicalHoleWeight_lower_bound hHM ε hsmall _)⟩

/-- Uniform estimates on the actual low-weight collar. The chart is chosen
from the radial level set independently of both the exponent and the source. -/
theorem costaCarrierTimeJet_collar_pair (hHM : HoffmanMeeks1985CostaEmbeddedness) :
    ∃ c η ε₀ : ℝ, 0 < c ∧ 0 < η ∧ 0 < ε₀ ∧
      ∀ ε : ℝ, (hε : 0 < ε) → ε < ε₀ →
      ∀ q : CostaPhysicalHoleCarrier ε, costaPhysicalHoleWeight hHM ε q ≤ (1 + η) * ε →
      ∀ (α : ℝ≥0) (u : CostaPhysicalHoleWeightedSource hHM ε hε α),
      let J := costaCarrierTimeJet hHM ε hε α u
      ∀ x ∈ ball q (c * costaPhysicalHoleWeight hHM ε q),
      ∀ y ∈ ball q (c * costaPhysicalHoleWeight hHM ε q),
        ‖(J x).1 - (J y).1‖ ≤ 48 * ‖u‖ * dist x y ∧
        ‖(J x).2.1 - (J y).2.1‖ ≤ 48 * (‖u‖ / ε) * dist x y := by
  obtain ⟨Lgt, hLgt, εgt, hεgt, hfamily⟩ :=
    costaActualArticleGraph_fixed_superlevel_collar hHM
  let δ : ℝ := min (1 / 128 : ℝ) (1 / (16 * Lgt))
  let ρ : ℝ := 16 * δ
  have hδ : 0 < δ := by
    dsimp [δ]
    exact lt_min (by norm_num) (by positivity)
  have hδsmall : δ ≤ 1 / 128 := by
    dsimp [δ]
    exact min_le_left _ _
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  have hρle : ρ ≤ 1 / 8 := by
    dsimp [ρ, δ]
    calc
      16 * min (1 / 128 : ℝ) (1 / (16 * Lgt)) ≤ 16 * (1 / 128) :=
        mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num)
      _ = 1 / 8 := by norm_num
  have hρeq : ρ = 16 * δ := rfl
  let σ : ℝ := ρ / (512 * Real.pi)
  have hσ : 0 < σ := by dsimp [σ]; positivity
  obtain ⟨η, εprox, hη, hεprox, hprox⟩ :=
    costaPhysicalHoleCarrier_near_boundary_of_weight_near_level hHM σ hσ
  obtain ⟨εboundary, hεboundary, hboundary⟩ :=
    costaPhysicalHoleBoundary_exists_global_article_parameter hHM
  obtain ⟨εroot, hεroot, hroot⟩ :=
    saddleRescaledSphereLevel_existsUnique_radial_root
  let ε₀ : ℝ := min εgt
    (min εprox (min εboundary (min εroot
      (min 1 (costaArticleScaleRadius hHM)))))
  have hε₀ : 0 < ε₀ := by
    dsimp [ε₀]
    exact lt_min hεgt
      (lt_min hεprox
        (lt_min hεboundary
          (lt_min hεroot
            (lt_min (by norm_num) (costaArticleScaleRadius_pos hHM)))))
  let c := σ / (1 + η)
  refine ⟨c, η, ε₀, by unfold c; positivity, hη, hε₀, ?_⟩
  intro ε hε hεsmall q hqweight α u J x hx y' hy'
  rcases lt_min_iff.mp hεsmall with ⟨hεgt', hεsmall⟩
  rcases lt_min_iff.mp hεsmall with ⟨hεprox', hεsmall⟩
  rcases lt_min_iff.mp hεsmall with ⟨hεboundary', hεsmall⟩
  rcases lt_min_iff.mp hεsmall with ⟨hεroot', hεsmall⟩
  rcases lt_min_iff.mp hεsmall with ⟨hεone, hεscale⟩
  obtain ⟨p, hpfrontier, hqp⟩ := hprox ε hε hεprox' q hqweight
  obtain ⟨y, hy, radiusP, hradiusP, hrootP, hpresentation⟩ :=
    hboundary ε hε hεboundary' p hpfrontier
  obtain ⟨radiusC, hradiusC, hcurveC, hspeedC, hchartsC⟩ :=
    hfamily ε hε hεgt' y hy
  obtain ⟨rstar, hrstar, hunique⟩ := hroot ε hε hεroot' y hy
  have hrootC :
      radiusC 0 ∈ Ioo (1 / 2) (3 / 2) ∧
        ε • (radiusC 0 • saddleUnitCircleDirection y 0) ∈
          saddleHorizontalChart.target ∧
        ‖ε • (radiusC 0 • saddleUnitCircleDirection y 0)‖ ^ 2 +
          saddleGraphHeight
            (ε • (radiusC 0 • saddleUnitCircleDirection y 0)) ^ 2 = ε ^ 2 :=
    (hspeedC 0).2.2
  have hrootC' :
      radiusC 0 ∈ Ioo (1 / 2) (3 / 2) ∧
        ε • (radiusC 0 • y) ∈ saddleHorizontalChart.target ∧
        ‖ε • (radiusC 0 • y)‖ ^ 2 +
          saddleGraphHeight (ε • (radiusC 0 • y)) ^ 2 = ε ^ 2 := by
    simpa [saddleUnitCircleDirection] using hrootC
  have hrootP' :
      radiusP 0 ∈ Ioo (1 / 2) (3 / 2) ∧
        ε • (radiusP 0 • y) ∈ saddleHorizontalChart.target ∧
        ‖ε • (radiusP 0 • y)‖ ^ 2 +
          saddleGraphHeight (ε • (radiusP 0 • y)) ^ 2 = ε ^ 2 := by
    simpa [saddleUnitCircleDirection] using hrootP
  have hradiusEq : radiusC 0 = radiusP 0 := by
    calc
      radiusC 0 = rstar := hunique (radiusC 0) hrootC'
      _ = radiusP 0 := (hunique (radiusP 0) hrootP').symm
  have hcurveEq :
      saddleRescaledBoundaryArticleCoordinate ε radiusC y 0 =
        saddleRescaledBoundaryArticleCoordinate ε radiusP y 0 := by
    simp [saddleRescaledBoundaryArticleCoordinate, hradiusEq]
  obtain ⟨chart, hgraphSlope, hcollars⟩ := hchartsC 0
  have hclosed : ∀ x ∈ Icc (-(1 / 32 : ℝ)) (1 / 32), ∀ r : ℝ,
      |r - chart.graphFunction x| ≤ δ →
        (ε ≤ (costaInvariantTorusSaddleScale ∘ costaTorusProjection)
          (costaArticleGraphAffineMap
            (saddleRescaledBoundaryArticleCoordinate ε radiusC y)
            0 (ε / Real.pi) omega (x, r)) ↔ r ≤ chart.graphFunction x) := by
    intro x hx r hr
    exact (hcollars x hx r hr).1
  have hinterior : ∀ x ∈ Icc (-(1 / 32 : ℝ)) (1 / 32), ∀ r : ℝ,
      |r - chart.graphFunction x| ≤ δ →
        (ε < (costaInvariantTorusSaddleScale ∘ costaTorusProjection)
          (costaArticleGraphAffineMap
            (saddleRescaledBoundaryArticleCoordinate ε radiusC y)
            0 (ε / Real.pi) omega (x, r)) ↔ r < chart.graphFunction x) := by
    intro x hx r hr
    exact (hcollars x hx r hr).2
  let γ := saddleRescaledBoundaryArticleCoordinate ε radiusC y
  let pChart : CostaPhysicalHoleCarrier ε :=
    costaGTPhysicalArticleCarrierMap ε ρ δ hρ hδ hρeq hδsmall
      γ 0 chart hclosed 0
  have hzero : (0 : CostaGTPlane) ∈ costaGTOuterHalfSquare := by
    change (0 : ℝ) ∈ Icc (-(1 / 32 : ℝ)) (1 / 32) ∧
      (0 : ℝ) ∈ Icc (-(1 / 32 : ℝ)) 0
    norm_num
  have hpChartCenter : pChart.val =
      costaTorusProjection (costaArticleGraphAffineMap γ 0
        (ε / Real.pi) omega (0 : CostaGTPlane)) := by
    simp only [pChart, costaGTPhysicalArticleCarrierMap, dite_eq_left hzero]
    rw [costaGTPhysicalArticleMap]
    simp only [Prod.fst_zero, Prod.snd_zero, mul_zero, zero_add]
    rw [CostaBoundaryProjectionFlatteningChart.graph_value_center γ 0 chart]
    rfl
  have hpChartEq : pChart.val = p := by
    calc
      pChart.val = costaTorusProjection
          (omega + ((ε / Real.pi : ℝ) : ℂ) *
            saddleRescaledBoundaryArticleCoordinate ε radiusC y 0) := by
              simpa [γ, costaArticleGraphAffineMap] using hpChartCenter
      _ = costaTorusProjection
          (omega + ((ε / Real.pi : ℝ) : ℂ) *
            saddleRescaledBoundaryArticleCoordinate ε radiusP y 0) := by
              rw [hcurveEq]
      _ = p := hpresentation.symm
  have hrad : c * costaPhysicalHoleWeight hHM ε q ≤ σ * ε := by
    refine (mul_le_mul_of_nonneg_left hqweight (show 0 ≤ c by unfold c; positivity)).trans ?_
    unfold c
    rw [← mul_assoc,div_mul_cancel₀ _ (by positivity)]
  have mem (z) (hz : z ∈ ball q (c * costaPhysicalHoleWeight hHM ε q)) :
      z ∈ ball pChart (ε * ρ / (128 * Real.pi)) := by
    have h₁ := (mem_ball.mp hz).trans_le hrad
    have h₂ : dist q pChart < σ * ε := by
      rw [Subtype.dist_eq,hpChartEq]
      exact hqp
    apply mem_ball.mpr
    refine (dist_triangle z q pChart).trans_lt ((add_lt_add h₁ h₂).trans_le ?_)

    have he : ε * ρ / (128 * Real.pi) = 4 * (σ * ε) := by unfold σ; ring
    rw [he]
    exact (show ∀ t : ℝ, 0 < t → t + t ≤ 4 * t from fun t ht => by linarith) _ (mul_pos hσ hε)
  exact costaCarrierTimeJet_boundary_pair hHM ε ρ δ hε hεone.le hρ hρle hδ hρeq hδsmall
    α hεscale u γ 0 chart (hspeedC 0).1 (hspeedC 0).2.1 hgraphSlope hclosed hinterior
    x (mem x hx) y' (mem y' hy')

end SteklovLean.Costa
