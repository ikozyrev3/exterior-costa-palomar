module

public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.ContDiffHolder.Pointwise
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.DistLEIntegral
public import SteklovLean.Costa.ActualGTInteriorSchauderInstantiation

@[expose] public section

/-! The first derivative in the actual interior Schauder estimate controls
the gradient component of the weighted source graph norm. -/

noncomputable section
set_option maxHeartbeats 4000000
namespace SteklovLean.Costa

open Set Metric
open scoped NNReal Topology

/-- The derivative of the center-weight-normalized interior chart solution is
the actual weighted-source gradient multiplied by the fixed chart scale. -/
theorem costaActualGTInteriorChart_normalized_gradient_formula_of_weight_ratio
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ)
    (hε : 0 < ε) (hεscale : ε < costaArticleScaleRadius hHM)
    (hερ : ε < costaWeightedSourceValueHolderRadius hHM)
    (α : ℝ≥0) (hα : α ≤ 1)
    (u : CostaPhysicalHoleWeightedSource hHM ε hε α)
    (q : CostaPhysicalHoleCarrier ε)
    (η : ℝ) (hη : 0 < η) (hη1 : η ≤ 1)
    (hweightRatio : (1 + η) * ε ≤ costaPhysicalHoleWeight hHM ε q)
    (chart : Metric.ball (0 : ℂ) 1 → Metric.ball q
      (costaActualGTInteriorJacobiBallScaleOfWeightRatio hHM η *
        costaPhysicalHoleWeight hHM ε q))
    (hchartFormula : ∀ y,
      ((chart y).val : CostaParameterTorus) = costaTorusProjection
        (Quotient.out q.val +
          (costaActualGTInteriorJacobiBallScaleOfWeightRatio hHM η *
            costaPhysicalHoleWeight hHM ε q) • (y : ℂ))) :
    ∀ y : Metric.ball (0 : ℂ) 1,
      fderiv ℝ
          (fun z : ℂ => (costaPhysicalHoleWeight hHM ε q)⁻¹ *
            openLiftReading (costaPhysicalHoleInteriorLift ε)
              (costaPhysicalHoleInteriorReading ε)
              (localWeightedHolderScalarMultiplier
                (costaPhysicalHoleWeight hHM ε) u.val.1)
              (Quotient.out q.val +
                (costaActualGTInteriorJacobiBallScaleOfWeightRatio hHM η *
                  costaPhysicalHoleWeight hHM ε q) • z))
          (y : ℂ) =
        costaActualGTInteriorJacobiBallScaleOfWeightRatio hHM η •
          u.val.2.1 (chart y).val := by
  let w := costaPhysicalHoleWeight hHM ε
  let δ := costaActualGTInteriorJacobiBallScaleOfWeightRatio hHM η
  let r := δ * w q
  let z₀ := Quotient.out q.val
  let S := costaPhysicalHoleInteriorLift ε
  let π := costaPhysicalHoleInteriorReading ε
  let f := openLiftReading S π (localWeightedHolderScalarMultiplier w u.val.1)
  let Φ : ℂ → ℂ := fun z => z₀ + r • z
  let g : ℂ → ℝ := fun z => (w q)⁻¹ * f (Φ z)
  have hw : 0 < w q := costaPhysicalHoleWeight_pos hHM ε hε q
  have hδ : 0 < δ := by
    dsimp [δ, costaActualGTInteriorJacobiBallScaleOfWeightRatio]
    apply lt_min
    · dsimp [costaActualGTInteriorWeightBallScale]
      positivity [costaArticleScaleRadius_pos hHM]
    · positivity
  have hf : ContDiffOn ℝ 2 f S := by
    dsimp [f, S, π, w]
    exact costaPhysicalHoleWeightedSource_contDiffOn hHM ε hε α u
  intro y
  have hyLift : z₀ + r • (y : ℂ) ∈ S := by
    change costaTorusProjection (z₀ + r • (y : ℂ)) ∈
      interior (costaPhysicalHoleDomain ε)
    rw [← hchartFormula y]
    exact (costaWeightedHoleJacobi_unit_scale_holder_bound_of_weight_ratio
      hHM ε hε hεscale hερ α hα u q (chart y).val (chart y).val
      η hη hη1 hweightRatio
      (by simpa only [Metric.mem_ball] using (chart y).property)
      (by simpa only [Metric.mem_ball] using (chart y).property)).1
  have hread : (chart y).val = π ⟨z₀ + r • (y : ℂ), hyLift⟩ := by
    apply Subtype.ext
    change (chart y).val.val = costaTorusProjection (z₀ + r • (y : ℂ))
    exact hchartFormula y
  have hsourceGradient : fderiv ℝ f (z₀ + r • (y : ℂ)) =
      u.val.2.1 (chart y).val := by
    rw [hread]
    exact weightedOpenC2Graph_fderiv α w
      (costaPhysicalHoleWeight_pos hHM ε hε) S π u
      ⟨z₀ + r • (y : ℂ), hyLift⟩
  have hΦ : HasFDerivAt Φ (r • ContinuousLinearMap.id ℝ ℂ) (y : ℂ) := by
    simpa [Φ, add_comm] using
      ((hasFDerivAt_id (y : ℂ)).const_smul r).const_add z₀
  have hfAt : ContDiffAt ℝ 2 f (z₀ + r • (y : ℂ)) :=
    hf.contDiffAt ((costaPhysicalHoleInteriorLift_isOpen ε).mem_nhds hyLift)
  have hfdiff : DifferentiableAt ℝ f (z₀ + r • (y : ℂ)) :=
    hfAt.differentiableAt (by norm_num)
  have hchain := fderiv_comp (y : ℂ) hfdiff hΦ.differentiableAt
  have hchain' : fderiv ℝ (fun z : ℂ => f (Φ z)) (y : ℂ) =
      r • fderiv ℝ f (Φ y) := by
    change fderiv ℝ (f ∘ Φ) (y : ℂ) = _
    rw [hchain, hΦ.fderiv]
    ext v
    simp [ContinuousLinearMap.comp_apply]
  have hcompDiff : DifferentiableAt ℝ (fun z : ℂ => f (Φ z)) (y : ℂ) :=
    hfdiff.comp (y : ℂ) hΦ.differentiableAt
  have hscaled : fderiv ℝ g (y : ℂ) =
      (w q)⁻¹ • fderiv ℝ (fun z : ℂ => f (Φ z)) (y : ℂ) := by
    simpa [g] using fderiv_const_mul hcompDiff (w q)⁻¹
  calc
    fderiv ℝ
        (fun z : ℂ => (costaPhysicalHoleWeight hHM ε q)⁻¹ *
          openLiftReading (costaPhysicalHoleInteriorLift ε)
            (costaPhysicalHoleInteriorReading ε)
            (localWeightedHolderScalarMultiplier
              (costaPhysicalHoleWeight hHM ε) u.val.1)
            (Quotient.out q.val +
              (costaActualGTInteriorJacobiBallScaleOfWeightRatio hHM η *
                costaPhysicalHoleWeight hHM ε q) • z))
        (y : ℂ) = fderiv ℝ g (y : ℂ) := by
          simp [g, Φ, f, S, π, w, r, δ, z₀]
    _ = (w q)⁻¹ • fderiv ℝ (fun z : ℂ => f (Φ z)) (y : ℂ) := hscaled
    _ = (w q)⁻¹ • (r • fderiv ℝ f (Φ y)) := by rw [hchain']
    _ = δ • u.val.2.1 (chart y).val := by
      rw [smul_smul, hsourceGradient]
      dsimp [r]
      congr 1
      field_simp [ne_of_gt hw]

/-- At separated interior centers, the actual weighted-source gradient is
bounded by the article value and Jacobi data with a uniform constant. -/
theorem costaActualGTInteriorChart_step1_gradient_bound
    (hGT : GilbargTrudinger1983InteriorSchauder)
    (hHM : HoffmanMeeks1985CostaEmbeddedness)
    (α : ℝ≥0) (hα : α ≤ 1) (hαpos : 0 < α) (hαlt1 : α < 1)
    (η : ℝ) (hη : 0 < η) (hη1 : η ≤ 1) :
    ∃ A : ℝ, 0 < A ∧
      ∀ ε : ℝ, (hε : 0 < ε) →
        (hεscale : ε < costaArticleScaleRadius hHM) →
        (hερ : ε < costaWeightedSourceValueHolderRadius hHM) →
        ∀ u : CostaPhysicalHoleWeightedSource hHM ε hε α,
        ∀ q : CostaPhysicalHoleCarrier ε,
          (1 + η) * ε ≤ costaPhysicalHoleWeight hHM ε q →
          ‖u.val.2.1 q‖ ≤ A *
            (‖u.val.1‖ +
              ‖costaWeightedHoleJacobi hHM ε hε hερ α hα u‖) := by
  obtain ⟨C, hC, hSchauder⟩ :=
    costaActualGT_interior_chart_schauder_of_weight_ratio
      hGT hHM α hα hαpos hαlt1
  let δ : ℝ := costaActualGTInteriorJacobiBallScaleOfWeightRatio hHM η
  let b : ℝ := (8 / 7 : ℝ) ^ (1 + (α : ℝ)) * δ ^ (α : ℝ) * δ ^ 2
  let B : ℝ := (9 / 8 : ℝ) + δ ^ 2 * (8 / 7 : ℝ) + b
  let A : ℝ := (C : ℝ) * B / δ
  have hδ : 0 < δ := by
    dsimp [δ, costaActualGTInteriorJacobiBallScaleOfWeightRatio]
    apply lt_min
    · dsimp [costaActualGTInteriorWeightBallScale]
      positivity [costaArticleScaleRadius_pos hHM]
    · positivity
  have hCpos : 0 < (C : ℝ) := by exact_mod_cast hC
  have hBpos : 0 < B := by
    dsimp [B, b]
    positivity [hδ]
  have hA : 0 < A := by dsimp [A]; exact div_pos (mul_pos hCpos hBpos) hδ
  refine ⟨A, hA, ?_⟩
  intro ε hε hεscale hερ u q hseparated
  let w := costaPhysicalHoleWeight hHM ε
  let target := costaWeightedHoleJacobi hHM ε hε hερ α hα u
  let U : ℝ := ‖u.val.1‖
  let T : ℝ := ‖target‖
  let uSup : ℝ≥0 := Real.toNNReal ((9 / 8 : ℝ) * U)
  let sourceSup : ℝ≥0 := Real.toNNReal (δ ^ 2 * ((8 / 7 : ℝ) * T))
  let sourceHolder : ℝ≥0 :=
    Real.toNNReal ((8 / 7 : ℝ) ^ (1 + (α : ℝ)) * T * δ ^ (α : ℝ)) *
      ‖δ ^ 2‖₊
  have hw : 0 < w q := costaPhysicalHoleWeight_pos hHM ε hε q
  have hweightRatio : (1 + η) * ε ≤ w q := by
    dsimp [w]
    exact hseparated
  obtain ⟨chart, _hchartSurj, _hchartDistance, hchartFormula, hConclusion⟩ :=
    hSchauder ε hε hεscale hερ u q η hη hη1 hweightRatio
  let g : ℂ → ℝ := fun z => (w q)⁻¹ *
    openLiftReading (costaPhysicalHoleInteriorLift ε)
      (costaPhysicalHoleInteriorReading ε)
      (localWeightedHolderScalarMultiplier w u.val.1)
      (Quotient.out q.val + (δ * w q) • z)
  have hConclusion' : costaGTInteriorSchauderConclusion α C uSup sourceSup
      sourceHolder g := by
    simpa [g, uSup, sourceSup, sourceHolder, δ, target, w, U, T] using hConclusion
  let KGT : ℝ≥0 := C * (uSup + sourceSup + sourceHolder)
  have hFirst : ‖fderiv ℝ g 0‖ ≤ (KGT : ℝ) := by
    change (∀ y : Metric.ball (0 : ℂ) (1 / 2 : ℝ),
        ‖g y‖ ≤ (KGT : ℝ) ∧
          ‖fderiv ℝ g y‖ ≤ (KGT : ℝ) ∧
            ‖iteratedFDeriv ℝ 2 g (y : ℂ)‖ ≤ (KGT : ℝ)) ∧ _ at hConclusion'
    let y₀ : Metric.ball (0 : ℂ) (1 / 2 : ℝ) :=
      ⟨0, Metric.mem_ball_self (by norm_num : (0 : ℝ) < (1 / 2 : ℝ))⟩
    simpa [y₀] using (hConclusion'.1 y₀).2.1
  have huSup : (uSup : ℝ) = (9 / 8 : ℝ) * U := by
    dsimp [uSup]
    apply Real.coe_toNNReal
    positivity
  have hsourceSup : (sourceSup : ℝ) = δ ^ 2 * ((8 / 7 : ℝ) * T) := by
    dsimp [sourceSup]
    apply Real.coe_toNNReal
    positivity
  have hsourceHolder : (sourceHolder : ℝ) = b * T := by
    dsimp [sourceHolder, b]
    rw [max_eq_left (by positivity), abs_of_pos (sq_pos_of_pos hδ)]
    ring
  have hU : 0 ≤ U := by dsimp [U]; positivity
  have hT : 0 ≤ T := by dsimp [T, target]; positivity
  have hb : 0 ≤ δ ^ 2 * (8 / 7 : ℝ) + b := by
    dsimp [b]
    positivity [hδ]
  have hdata :
      ((uSup + sourceSup + sourceHolder : ℝ≥0) : ℝ) ≤ B * (U + T) := by
    rw [NNReal.coe_add, NNReal.coe_add, huSup, hsourceSup, hsourceHolder]
    dsimp [B]
    nlinarith [mul_nonneg (by norm_num : (0 : ℝ) ≤ 9 / 8) hT,
      mul_nonneg hb hU]
  have hKbound : (KGT : ℝ) ≤ (C : ℝ) * B * (U + T) := by
    dsimp [KGT]
    calc
      (C : ℝ) * (uSup + sourceSup + sourceHolder : ℝ≥0) ≤
          (C : ℝ) * (B * (U + T)) :=
        mul_le_mul_of_nonneg_left hdata (NNReal.coe_nonneg C)
      _ = (C : ℝ) * B * (U + T) := by ring
  have hcenter : (chart (0 : Metric.ball (0 : ℂ) 1)).val = q := by
    apply Subtype.ext
    change ((chart (0 : Metric.ball (0 : ℂ) 1)).val : CostaParameterTorus) = q.val
    calc
      _ = costaTorusProjection
          (Quotient.out q.val +
            (costaActualGTInteriorJacobiBallScaleOfWeightRatio hHM η * w q) •
              (0 : ℂ)) := hchartFormula 0
      _ = costaTorusProjection (Quotient.out q.val) := by simp
      _ = q.val := Quotient.out_eq q.val
  have hformula :=
    costaActualGTInteriorChart_normalized_gradient_formula_of_weight_ratio
      hHM ε hε hεscale hερ α hα u q η hη hη1 hweightRatio
      chart hchartFormula
  let y₀ : Metric.ball (0 : ℂ) 1 :=
    ⟨0, Metric.mem_ball_self (by norm_num : (0 : ℝ) < (1 : ℝ))⟩
  have hy₀ : y₀ = (0 : Metric.ball (0 : ℂ) 1) := by
    apply Subtype.ext
    rfl
  have hgradientFormula : fderiv ℝ g 0 = δ • u.val.2.1 q := by
    have hformula0 := hformula y₀
    rw [hy₀, hcenter] at hformula0
    simpa [g, δ, w] using hformula0
  have hnormFormula : ‖fderiv ℝ g 0‖ = δ * ‖u.val.2.1 q‖ := by
    calc
      ‖fderiv ℝ g 0‖ = ‖δ • u.val.2.1 q‖ := congrArg norm hgradientFormula
      _ = ‖δ‖ * ‖u.val.2.1 q‖ := norm_smul _ _
      _ = δ * ‖u.val.2.1 q‖ := by rw [Real.norm_eq_abs, abs_of_pos hδ]
  have hgradient : δ * ‖u.val.2.1 q‖ ≤ (C : ℝ) * B * (U + T) := by
    rw [← hnormFormula]
    exact le_trans hFirst hKbound
  have hquotient : ‖u.val.2.1 q‖ ≤ ((C : ℝ) * B / δ) * (U + T) := by
    have hm : ‖u.val.2.1 q‖ * δ ≤ (C : ℝ) * B * (U + T) := by
      nlinarith [hgradient]
    calc
      ‖u.val.2.1 q‖ ≤ ((C : ℝ) * B * (U + T)) / δ :=
        (le_div_iff₀ hδ).2 hm
      _ = ((C : ℝ) * B / δ) * (U + T) := by ring
  calc
    ‖u.val.2.1 q‖ ≤ ((C : ℝ) * B / δ) * (U + T) := hquotient
    _ = A * (‖u.val.1‖ +
        ‖costaWeightedHoleJacobi hHM ε hε hερ α hα u‖) := by
      dsimp [A, U, T, target]

end SteklovLean.Costa
