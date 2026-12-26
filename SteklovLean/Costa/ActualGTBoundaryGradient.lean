module

public import SteklovLean.Costa.ActualGTSourceHolder
public import SteklovLean.Costa.SaddleRobinFlattenedDirection

@[expose] public section

/-! Identify the closed-square one-sided derivative of the actual GT pullback
with the pullback of the true weighted-source gradient. -/

noncomputable section
set_option maxHeartbeats 20000000
namespace SteklovLean.Costa

open Set
open scoped ContDiff NNReal

/-- On the whole closed GT square, the within-gradient of the actual
normalized solution is the physical weighted-source gradient pulled through
the actual article map. The derivative is obtained from the derivative on the
true open lift and extended to the closed face by continuity; no extension of
the source across the physical boundary is used. -/
theorem costaActualGTWeightedSourceLocalSolution_fderivWithin_eq_pullback
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (α : ℝ≥0) (u : CostaPhysicalHoleWeightedSource hHM ε hε α)
    (γ : ℝ → ℂ) (t₀ ρ δ : ℝ)
    (c : CostaBoundaryProjectionFlatteningChart γ t₀)
    (hρ : 0 < ρ) (hδ : 0 < δ) (hρeq : ρ = 16 * δ)
    (hδsmall : δ ≤ 1 / 128)
    (hclosed : ∀ x ∈ Icc (-(1 / 32 : ℝ)) (1 / 32), ∀ r : ℝ,
      |r - c.graphFunction x| ≤ δ →
        (ε ≤ (costaInvariantTorusSaddleScale ∘ costaTorusProjection)
          (costaArticleGraphAffineMap γ t₀ (ε / Real.pi) omega (x, r)) ↔
          r ≤ c.graphFunction x))
    (hinterior : ∀ x ∈ Icc (-(1 / 32 : ℝ)) (1 / 32), ∀ r : ℝ,
      |r - c.graphFunction x| ≤ δ →
        (ε < (costaInvariantTorusSaddleScale ∘ costaTorusProjection)
          (costaArticleGraphAffineMap γ t₀ (ε / Real.pi) omega (x, r)) ↔
          r < c.graphFunction x))
    (p : CostaGTPlane) (hp : p ∈ costaGTOuterHalfSquare) :
    fderivWithin ℝ
        (costaActualGTWeightedSourceLocalSolution hHM ε hε α u γ t₀ ρ c)
        costaGTOuterHalfSquare p =
      (ε⁻¹ • openLiftReading (costaPhysicalHoleClosedLift ε)
        (costaPhysicalHoleClosedReading ε) u.val.2.1
        (costaGTPhysicalArticleMap γ t₀ ε ρ c p)).comp
        (fderiv ℝ (costaGTPhysicalArticleMap γ t₀ ε ρ c) p) := by
  let S : Set CostaGTPlane := costaGTOuterHalfSquareInterior
  let V : Set CostaGTPlane :=
    (fun p : CostaGTPlane => ρ * p.1) ⁻¹' c.parameterChart.target
  let ψ : CostaGTPlane → ℂ := costaGTPhysicalArticleMap γ t₀ ε ρ c
  let f : C(CostaPhysicalHoleCarrier ε, ℝ) :=
    localWeightedHolderScalarMultiplier (costaPhysicalHoleWeight hHM ε) u.val.1
  let D : C(CostaPhysicalHoleCarrier ε, ℂ →L[ℝ] ℝ) := u.val.2.1
  have hclosure : closure S = costaGTOuterHalfSquare :=
    costaGTOuterHalfSquareInterior_closure
  have hSconv : Convex ℝ S := by
    unfold S costaGTOuterHalfSquareInterior costaGTOuterHalfSquare
    rw [interior_prod_eq, interior_Icc, interior_Icc]
    exact (convex_Ioo _ _).prod (convex_Ioo _ _)
  have hρle : ρ ≤ 1 / 8 := by
    rw [hρeq]
    nlinarith [hδsmall]
  have hV : IsOpen V := by
    apply c.parameterChart.open_target.preimage
    fun_prop
  have hSV : closure S ⊆ V := by
    intro q hq
    rw [hclosure] at hq
    rcases hq with ⟨hx, hy⟩
    have hxabs : |q.1| ≤ 1 / 32 := abs_le.mpr hx
    have hxscaled : |ρ * q.1| ≤ 1 / 32 := by
      rw [abs_mul, abs_of_pos hρ]
      calc
        ρ * |q.1| ≤ (1 / 8) * (1 / 32) :=
          mul_le_mul hρle hxabs (by norm_num) (by norm_num)
        _ ≤ 1 / 32 := by norm_num
    have hxTarget : ρ * q.1 ∈ Metric.closedBall 0 (1 / 32 : ℝ) := by
      simpa [Metric.mem_closedBall, dist_eq_norm, Real.norm_eq_abs] using hxscaled
    exact c.target_uniform_radius hxTarget
  have hA : ContDiff ℝ ∞
      (costaArticleGraphAffineMap γ t₀ (ε / Real.pi) omega) := by
    let v : ℝ := ‖deriv γ t₀‖
    let u' : ℂ := v⁻¹ • deriv γ t₀
    let n : ℂ := Complex.I * u'
    let K : CostaGTPlane →L[ℝ] ℂ :=
      (ε / Real.pi) • costaArticleGraphFrameLinearMap v u' n
    change ContDiff ℝ ∞
      ((fun _ : CostaGTPlane => omega + (ε / Real.pi) • γ t₀) + fun q => K q)
    exact contDiff_const.add K.contDiff
  have hxi : ContDiffOn ℝ ∞ (fun q : CostaGTPlane => ρ * q.1) V := by
    fun_prop
  have hgraph : ContDiffOn ℝ ∞
      (fun q : CostaGTPlane => c.graphFunction (ρ * q.1)) V := by
    apply c.graph_smooth.comp hxi
    intro q hq
    exact hq
  have heta0 : ContDiffOn ℝ ∞ (fun q : CostaGTPlane => ρ * q.2) V := by
    fun_prop
  have heta : ContDiffOn ℝ ∞
      (fun q : CostaGTPlane => ρ * q.2 + c.graphFunction (ρ * q.1)) V :=
    heta0.add hgraph
  have hcoord : ContDiffOn ℝ ∞
      (fun q : CostaGTPlane => (ρ * q.1,
        ρ * q.2 + c.graphFunction (ρ * q.1))) V := hxi.prodMk heta
  have hψ : ContDiffOn ℝ 1 ψ V := by
    change ContDiffOn ℝ 1
      ((costaArticleGraphAffineMap γ t₀ (ε / Real.pi) omega) ∘
        (fun q : CostaGTPlane =>
          (ρ * q.1, ρ * q.2 + c.graphFunction (ρ * q.1)))) V
    exact ((contDiffOn_univ.mpr hA).of_le (by norm_num)).comp
      (hcoord.of_le (by norm_num)) (by intro q hq; trivial)
  have hψT : MapsTo ψ (closure S) (costaPhysicalHoleClosedLift ε) := by
    intro q hq
    rw [hclosure] at hq
    exact costaGTPhysicalArticleMap_mem_closedLift ε ρ δ hρ hδ hρeq
      hδsmall γ t₀ c hclosed q hq
  have hψU : MapsTo ψ S (costaPhysicalHoleInteriorLift ε) := by
    intro q hq
    exact costaGTPhysicalArticleMap_mem_interiorLift ε ρ δ hρ hδ hρeq
      hδsmall γ t₀ c hinterior q hq
  have hpullback := hasFDerivWithinAt_pullback_closure_of_lifted_derivative
    (costaPhysicalHoleInteriorLift ε) (costaPhysicalHoleClosedLift ε)
    (costaPhysicalHoleInteriorLift_isOpen ε)
    (costaPhysicalHoleInteriorLift_subset_closed ε)
    (costaPhysicalHoleClosedReading ε)
    (costaPhysicalHoleClosedReading_continuous ε) f D
    (by intro z; exact u.property.1 z)
    S V (by exact isOpen_interior) hSconv
    hV hSV ψ hψ hψT hψU (by rw [hclosure]; exact hp)
  have hscaled : HasFDerivWithinAt
      (costaActualGTWeightedSourceLocalSolution hHM ε hε α u γ t₀ ρ c)
      ((ε⁻¹ • openLiftReading (costaPhysicalHoleClosedLift ε)
        (costaPhysicalHoleClosedReading ε) D (ψ p)).comp (fderiv ℝ ψ p))
      costaGTOuterHalfSquare p := by
    change HasFDerivWithinAt
      (fun q => (ε⁻¹ : ℝ) • openLiftReading (costaPhysicalHoleClosedLift ε)
        (costaPhysicalHoleClosedReading ε) f (ψ q)) _ _ _
    have hmul := hpullback.const_smul (ε⁻¹ : ℝ)
    have hmul' : HasFDerivWithinAt
        (ε⁻¹ • (openLiftReading (costaPhysicalHoleClosedLift ε)
          (costaPhysicalHoleClosedReading ε) f ∘ ψ))
        (ε⁻¹ • ((openLiftReading (costaPhysicalHoleClosedLift ε)
          (costaPhysicalHoleClosedReading ε) D (ψ p)).comp (fderiv ℝ ψ p)))
        costaGTOuterHalfSquare p := by
      rw [← hclosure]
      exact hmul
    rw [← ContinuousLinearMap.smul_comp] at hmul'
    change HasFDerivWithinAt
      (fun q => ε⁻¹ * openLiftReading (costaPhysicalHoleClosedLift ε)
        (costaPhysicalHoleClosedReading ε) f (ψ q)) _ _ _ at hmul'
    exact hmul'
  have hUnique : UniqueDiffWithinAt ℝ costaGTOuterHalfSquare p :=
    costaGTOuterHalfSquare_uniqueDiffOn.uniqueDiffWithinAt hp
  have hderiv := hscaled.fderivWithin hUnique
  simpa [ψ, D, costaActualGTWeightedSourceLocalSolution,
    openLiftReading_mem _ _ _ (⟨ψ p, hψT (by rw [hclosure]; exact hp)⟩)] using hderiv

/-- At a genuine article boundary point, the actual closed-square gradient
trace is exactly the article rescaled gradient pulled through the tangent
frame and the inverse graph shear. The factor `rho` records the GT chart
dilation. -/
theorem costaActualGTWeightedSourceLocalSolution_boundaryGradient_eq_articlePullback
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (α : ℝ≥0) (u : CostaPhysicalHoleWeightedSource hHM ε hε α)
    (γ : ℝ → ℂ) (t₀ ρ δ : ℝ)
    (c : CostaBoundaryProjectionFlatteningChart γ t₀)
    (hρ : 0 < ρ) (hδ : 0 < δ) (hρeq : ρ = 16 * δ)
    (hδsmall : δ ≤ 1 / 128)
    (hclosed : ∀ x ∈ Icc (-(1 / 32 : ℝ)) (1 / 32), ∀ r : ℝ,
      |r - c.graphFunction x| ≤ δ →
        (ε ≤ (costaInvariantTorusSaddleScale ∘ costaTorusProjection)
          (costaArticleGraphAffineMap γ t₀ (ε / Real.pi) omega (x, r)) ↔
          r ≤ c.graphFunction x))
    (hinterior : ∀ x ∈ Icc (-(1 / 32 : ℝ)) (1 / 32), ∀ r : ℝ,
      |r - c.graphFunction x| ≤ δ →
        (ε < (costaInvariantTorusSaddleScale ∘ costaTorusProjection)
          (costaArticleGraphAffineMap γ t₀ (ε / Real.pi) omega (x, r)) ↔
          r < c.graphFunction x))
    (x : ℝ) (hx : x ∈ Icc (-(1 / 32 : ℝ)) (1 / 32))
    (q : CostaPhysicalHoleBoundary ε)
    (hq : q.val = costaTorusProjection
      (costaGTPhysicalArticleMap γ t₀ ε ρ c (x, 0))) :
    let v := ‖deriv γ t₀‖
    let tangentUnit := v⁻¹ • deriv γ t₀
    let frame := costaArticleGraphFrameLinearMap v tangentUnit
      (Complex.I * tangentUnit)
    fderivWithin ℝ
        (costaActualGTWeightedSourceLocalSolution hHM ε hε α u γ t₀ ρ c)
        costaGTOuterHalfSquare (x, 0) =
      ρ • ((costaPhysicalHoleRescaledBoundaryGradient hHM ε hε α u q).comp frame).comp
        (fderiv ℝ (costaBoundaryProjectionUnflattening c.graphFunction) (ρ * x, 0)) := by
  dsimp only
  let p : CostaGTPlane := (x, 0)
  let p' : CostaGTPlane := (ρ * x, 0)
  let v : ℝ := ‖deriv γ t₀‖
  let tangentUnit : ℂ := v⁻¹ • deriv γ t₀
  let frame : (ℝ × ℝ) →L[ℝ] ℂ :=
    costaArticleGraphFrameLinearMap v tangentUnit (Complex.I * tangentUnit)
  let ψ : CostaGTPlane → ℂ := costaGTPhysicalArticleMap γ t₀ ε ρ c
  let dilate : CostaGTPlane → CostaGTPlane := fun z => ρ • z
  let unflatten : CostaGTPlane → CostaGTPlane :=
    costaBoundaryProjectionUnflattening c.graphFunction
  have hp : p ∈ costaGTOuterHalfSquare := by
    change x ∈ Icc (-(1 / 32 : ℝ)) (1 / 32) ∧ (0 : ℝ) ∈ Icc (-(1 / 32 : ℝ)) 0
    exact ⟨hx, by norm_num⟩
  have hρle : ρ ≤ 1 / 8 := by
    rw [hρeq]
    nlinarith [hδsmall]
  have hxabs : |x| ≤ 1 / 32 := abs_le.mpr hx
  have hxscaled : |ρ * x| ≤ 1 / 32 := by
    rw [abs_mul, abs_of_pos hρ]
    calc
      ρ * |x| ≤ (1 / 8) * (1 / 32) :=
        mul_le_mul hρle hxabs (by norm_num) (by norm_num)
      _ ≤ 1 / 32 := by norm_num
  have hxscaledBall : ρ * x ∈ Metric.closedBall 0 (1 / 32 : ℝ) := by
    simpa [Metric.mem_closedBall, dist_eq_norm, Real.norm_eq_abs] using hxscaled
  have hxscaledChart : ρ * x ∈ c.parameterChart.target :=
    c.target_uniform_radius hxscaledBall
  have hgraphAt : ContDiffAt ℝ ∞ c.graphFunction (ρ * x) :=
    c.graph_smooth.contDiffAt (c.parameterChart.open_target.mem_nhds hxscaledChart)
  have hunflatten : DifferentiableAt ℝ unflatten p' := by
    change DifferentiableAt ℝ
      (fun z : ℝ × ℝ => (z.1, z.2 + c.graphFunction z.1)) p'
    exact differentiableAt_fst.prodMk
      (differentiableAt_snd.add
        ((hgraphAt.differentiableAt (by simp)).comp
          p' differentiableAt_fst))
  have hdilate : HasFDerivAt dilate
      (ρ • ContinuousLinearMap.id ℝ CostaGTPlane) p := by
    change HasFDerivAt (fun z : CostaGTPlane => ρ • z) _ _
    exact (hasFDerivAt_id p).const_smul ρ
  have hdilatePoint : dilate p = p' := by
    ext <;> simp [dilate, p, p']
  have hunflatten' : HasFDerivAt unflatten
      (fderiv ℝ unflatten p') (dilate p) := by
    rw [hdilatePoint]
    exact hunflatten.hasFDerivAt
  have hpointMap : HasFDerivAt
      (fun z : CostaGTPlane => unflatten (dilate z))
      ((fderiv ℝ unflatten p').comp
        (ρ • ContinuousLinearMap.id ℝ CostaGTPlane)) p :=
    hunflatten'.comp p hdilate
  have hcoord (z : CostaGTPlane) :
      costaGTArticleRescaledCoordinate γ t₀ ρ c z =
        γ t₀ + frame (unflatten (dilate z)) := by
    simp [costaGTArticleRescaledCoordinate, unflatten, dilate, frame, v,
      tangentUnit, costaBoundaryProjectionUnflattening]
  have hψcoord (z : CostaGTPlane) :
      ψ z = costaArticlePhysicalHoleLift ε
        (γ t₀ + frame (unflatten (dilate z))) := by
    change costaGTPhysicalArticleMap γ t₀ ε ρ c z = _
    rw [costaGTPhysicalArticleMap_eq_rescaledCoordinate γ t₀ ε ρ c z,
      hcoord z]
    rfl
  have hframe : HasFDerivAt
      (fun z : CostaGTPlane => frame (unflatten (dilate z)))
      (frame.comp ((fderiv ℝ unflatten p').comp
        (ρ • ContinuousLinearMap.id ℝ CostaGTPlane))) p :=
    frame.hasFDerivAt.comp p hpointMap
  have hbase : HasFDerivAt
      (fun z : CostaGTPlane => γ t₀ + frame (unflatten (dilate z)))
      (frame.comp ((fderiv ℝ unflatten p').comp
        (ρ • ContinuousLinearMap.id ℝ CostaGTPlane))) p :=
    hframe.const_add (γ t₀)
  have hlift : HasFDerivAt (costaArticlePhysicalHoleLift ε)
      ((ε / Real.pi) • ContinuousLinearMap.id ℝ ℂ)
      (γ t₀ + frame (unflatten (dilate p))) := by
    change HasFDerivAt (fun w : ℂ => omega + (ε / Real.pi) • w) _ _
    exact ((hasFDerivAt_id
      (γ t₀ + frame (unflatten (dilate p)))).const_smul
        (ε / Real.pi)).const_add omega
  have hmap : HasFDerivAt ψ
      (((ε / Real.pi) • ContinuousLinearMap.id ℝ ℂ).comp
        (frame.comp ((fderiv ℝ unflatten p').comp
          (ρ • ContinuousLinearMap.id ℝ CostaGTPlane)))) p := by
    have hψfun : ψ = costaArticlePhysicalHoleLift ε ∘
        (fun z : CostaGTPlane => γ t₀ + frame (unflatten (dilate z))) := by
      funext z
      exact hψcoord z
    rw [hψfun]
    exact hlift.comp p hbase
  have hmap' : fderiv ℝ ψ p =
      ((ε / Real.pi) • ContinuousLinearMap.id ℝ ℂ).comp
        (frame.comp ((fderiv ℝ unflatten p').comp
          (ρ • ContinuousLinearMap.id ℝ CostaGTPlane))) :=
    hmap.fderiv
  have hwithin := costaActualGTWeightedSourceLocalSolution_fderivWithin_eq_pullback
    hHM ε hε α u γ t₀ ρ δ c hρ hδ hρeq hδsmall hclosed hinterior p hp
  have hread : openLiftReading (costaPhysicalHoleClosedLift ε)
      (costaPhysicalHoleClosedReading ε) u.val.2.1 (ψ p) =
        costaWeightedSourceBoundaryGradient hHM ε hε α u q := by
    rw [openLiftReading_mem _ _ _
      ⟨ψ p, costaGTPhysicalArticleMap_mem_closedLift ε ρ δ hρ hδ hρeq
        hδsmall γ t₀ c hclosed p hp⟩]
    have hpoint : costaPhysicalHoleClosedReading ε
        ⟨ψ p, costaGTPhysicalArticleMap_mem_closedLift ε ρ δ hρ hδ hρeq
          hδsmall γ t₀ c hclosed p hp⟩ = costaPhysicalBoundaryToHole ε q := by
      apply Subtype.ext
      change costaTorusProjection (ψ p) = q.val
      exact hq.symm
    rw [hpoint]
    rfl
  rw [hread, hmap'] at hwithin
  calc
    fderivWithin ℝ
        (costaActualGTWeightedSourceLocalSolution hHM ε hε α u γ t₀ ρ c)
        costaGTOuterHalfSquare p =
      (ε⁻¹ • costaWeightedSourceBoundaryGradient hHM ε hε α u q).comp
        (((ε / Real.pi) • ContinuousLinearMap.id ℝ ℂ).comp
          (frame.comp ((fderiv ℝ unflatten p').comp
            (ρ • ContinuousLinearMap.id ℝ CostaGTPlane)))) := hwithin
    _ = ρ • ((costaPhysicalHoleRescaledBoundaryGradient hHM ε hε α u q).comp
        frame).comp (fderiv ℝ unflatten p') := by
      apply ContinuousLinearMap.ext
      intro w
      simp [ContinuousLinearMap.comp_apply, smul_eq_mul]
      rw [costaPhysicalHoleRescaledBoundaryGradient]
      simp [smul_eq_mul]
      field_simp [ne_of_gt hε, Real.pi_ne_zero]
      all_goals exact Or.inl trivial

/-- The actual local GT pullback satisfies the article Robin boundary
condition. Its boundary vector includes the inverse chart dilation `rho⁻¹`,
so pairing it with the GT-coordinate gradient recovers the article's actual
Robin reading on the true physical boundary. -/
theorem costaActualGTWeightedSourceLocalSolution_robin_boundary
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (hεscale : ε < costaArticleScaleRadius hHM)
    (hεnormal : ε < costaBoundaryNormalRadius hHM)
    (α : ℝ≥0) (u : CostaPhysicalHoleWeightedSource hHM ε hε α)
    (radius : ℝ → ℝ) (y : ℂ) (t₀ : ℝ)
    (hcurve : ContDiff ℝ ∞
      (saddleRescaledBoundaryArticleCoordinate ε radius y))
    (hspeed₀ : 0 < ‖deriv (saddleRescaledBoundaryArticleCoordinate ε radius y) t₀‖)
    (ρ δ : ℝ)
    (c : CostaBoundaryProjectionFlatteningChart
      (saddleRescaledBoundaryArticleCoordinate ε radius y) t₀)
    (hρ : 0 < ρ) (hδ : 0 < δ) (hρeq : ρ = 16 * δ)
    (hδsmall : δ ≤ 1 / 128)
    (hclosed : ∀ x ∈ Icc (-(1 / 32 : ℝ)) (1 / 32), ∀ r : ℝ,
      |r - c.graphFunction x| ≤ δ →
        (ε ≤ (costaInvariantTorusSaddleScale ∘ costaTorusProjection)
          (costaArticleGraphAffineMap
            (saddleRescaledBoundaryArticleCoordinate ε radius y) t₀
            (ε / Real.pi) omega (x, r)) ↔ r ≤ c.graphFunction x))
    (hinterior : ∀ x ∈ Icc (-(1 / 32 : ℝ)) (1 / 32), ∀ r : ℝ,
      |r - c.graphFunction x| ≤ δ →
        (ε < (costaInvariantTorusSaddleScale ∘ costaTorusProjection)
          (costaArticleGraphAffineMap
            (saddleRescaledBoundaryArticleCoordinate ε radius y) t₀
            (ε / Real.pi) omega (x, r)) ↔ r < c.graphFunction x))
    (x : ℝ) (hx : x ∈ Icc (-(1 / 32 : ℝ)) (1 / 32))
    (hspeed : 0 < ‖deriv (saddleRescaledBoundaryArticleCoordinate ε radius y)
      (c.parameterChart.symm (ρ * x))‖)
    (q : CostaPhysicalHoleBoundary ε)
    (hq : q.val = costaTorusProjection
      (omega + ((ε / Real.pi : ℝ) : ℂ) *
        saddleRescaledBoundaryArticleCoordinate ε radius y
          (c.parameterChart.symm (ρ * x))))
    (hnormal : saddleRescaledBoundaryArticleUnitNormal ε radius y
        (c.parameterChart.symm (ρ * x)) = costaBoundaryFlatOutwardNormal ε q) :
    let γ := saddleRescaledBoundaryArticleCoordinate ε radius y
    let t := c.parameterChart.symm (ρ * x)
    let robinCoef := costaSaddleNormalizedRobinCoefficientRescaled ε (γ t)
    let qscale := robinCoef * (‖deriv γ t‖⁻¹ *
      deriv (c.parameterChart : ℝ → ℝ) t)
    let qfun : ℝ → ℝ := fun _ => qscale
    let beta1 := ρ⁻¹ * costaGTActualFlattenedRobinBeta1
      c.graphFunction qfun (ρ * x)
    let beta2 := ρ⁻¹ * costaGTActualFlattenedRobinBeta2
      c.graphFunction qfun (ρ * x)
    beta1 * fderivWithin ℝ
        (costaActualGTWeightedSourceLocalSolution hHM ε hε α u
          (saddleRescaledBoundaryArticleCoordinate ε radius y) t₀ ρ c)
        costaGTOuterHalfSquare (x, 0) (1, 0) +
      beta2 * fderivWithin ℝ
        (costaActualGTWeightedSourceLocalSolution hHM ε hε α u
          (saddleRescaledBoundaryArticleCoordinate ε radius y) t₀ ρ c)
        costaGTOuterHalfSquare (x, 0) (0, 1) +
      costaActualGTWeightedSourceLocalSolution hHM ε hε α u
        (saddleRescaledBoundaryArticleCoordinate ε radius y) t₀ ρ c (x, 0) =
      costaWeightedSourceBoundaryRobinReading hHM ε hε
        (hεnormal.trans_le (costaBoundaryNormalRadius_le hHM)) α u q := by
  dsimp only
  let γ : ℝ → ℂ := saddleRescaledBoundaryArticleCoordinate ε radius y
  let t : ℝ := c.parameterChart.symm (ρ * x)
  let robinCoef : ℝ := costaSaddleNormalizedRobinCoefficientRescaled ε (γ t)
  let qscale : ℝ := robinCoef * (‖deriv γ t‖⁻¹ *
    deriv (c.parameterChart : ℝ → ℝ) t)
  let qfun : ℝ → ℝ := fun _ => qscale
  let beta1 : ℝ := ρ⁻¹ * costaGTActualFlattenedRobinBeta1
    c.graphFunction qfun (ρ * x)
  let beta2 : ℝ := ρ⁻¹ * costaGTActualFlattenedRobinBeta2
    c.graphFunction qfun (ρ * x)
  let p : CostaGTPlane := (x, 0)
  let U : CostaGTPlane → ℝ :=
    costaActualGTWeightedSourceLocalSolution hHM ε hε α u γ t₀ ρ c
  let articleGradient := costaPhysicalHoleRescaledBoundaryGradient hHM ε hε α u q
  let v : ℝ := ‖deriv γ t₀‖
  let tangentUnit : ℂ := v⁻¹ • deriv γ t₀
  let frame : (ℝ × ℝ) →L[ℝ] ℂ :=
    costaArticleGraphFrameLinearMap v tangentUnit (Complex.I * tangentUnit)
  let flatGradient : (ℝ × ℝ) →L[ℝ] ℝ :=
    (articleGradient.comp frame).comp
      (fderiv ℝ (costaBoundaryProjectionUnflattening c.graphFunction)
        (ρ * x, 0))
  have hρne : ρ ≠ 0 := ne_of_gt hρ
  have hρle : ρ ≤ 1 / 8 := by
    rw [hρeq]
    nlinarith [hδsmall]
  have hxabs : |x| ≤ 1 / 32 := abs_le.mpr hx
  have hxscaled : |ρ * x| ≤ 1 / 32 := by
    rw [abs_mul, abs_of_pos hρ]
    calc
      ρ * |x| ≤ (1 / 8) * (1 / 32) :=
        mul_le_mul hρle hxabs (by norm_num) (by norm_num)
      _ ≤ 1 / 32 := by norm_num
  have hxscaledBall : ρ * x ∈ Metric.closedBall 0 (1 / 32 : ℝ) := by
    simpa [Metric.mem_closedBall, dist_eq_norm, Real.norm_eq_abs] using hxscaled
  have hxscaledTarget : ρ * x ∈ c.parameterChart.target :=
    c.target_uniform_radius hxscaledBall
  have hlocalPoint : costaGTPhysicalArticleMap γ t₀ ε ρ c p =
      omega + (ε / Real.pi) • γ t := by
    change costaArticleGraphAffineMap γ t₀ (ε / Real.pi) omega
      (ρ * x, ρ * 0 + c.graphFunction (ρ * x)) = _
    simp only [mul_zero, zero_add]
    exact costaArticleGraphAffineMap_graph_point_eq γ t₀ hspeed₀ c
      (ε / Real.pi) omega (ρ * x) hxscaledTarget
  have hqlocal : q.val = costaTorusProjection
      (costaGTPhysicalArticleMap γ t₀ ε ρ c p) := by
    have hpoint : costaGTPhysicalArticleMap γ t₀ ε ρ c p =
        omega + ((ε / Real.pi : ℝ) : ℂ) * γ t := by
      rw [hlocalPoint]
      simp [Complex.real_smul]
    exact hq.trans (congrArg costaTorusProjection hpoint.symm)
  have hgradient :=
    costaActualGTWeightedSourceLocalSolution_boundaryGradient_eq_articlePullback
      hHM ε hε α u γ t₀ ρ δ c hρ hδ hρeq hδsmall hclosed hinterior
      x hx q hqlocal
  have hvalue : U p = costaPhysicalHoleRescaledBoundaryValue hHM ε hε α u q := by
    rw [show U p = ε⁻¹ * openLiftReading (costaPhysicalHoleClosedLift ε)
        (costaPhysicalHoleClosedReading ε)
        (localWeightedHolderScalarMultiplier (costaPhysicalHoleWeight hHM ε) u.val.1)
        (costaGTPhysicalArticleMap γ t₀ ε ρ c p) by rfl]
    rw [openLiftReading_mem _ _ _
      ⟨costaGTPhysicalArticleMap γ t₀ ε ρ c p,
        costaGTPhysicalArticleMap_mem_closedLift ε ρ δ hρ hδ hρeq hδsmall
          γ t₀ c hclosed p (by
            change x ∈ Icc (-(1 / 32 : ℝ)) (1 / 32) ∧
              (0 : ℝ) ∈ Icc (-(1 / 32 : ℝ)) 0
            exact ⟨hx, by norm_num⟩)⟩]
    have hpoint : costaPhysicalHoleClosedReading ε
        ⟨costaGTPhysicalArticleMap γ t₀ ε ρ c p,
          costaGTPhysicalArticleMap_mem_closedLift ε ρ δ hρ hδ hρeq hδsmall
            γ t₀ c hclosed p (by
              change x ∈ Icc (-(1 / 32 : ℝ)) (1 / 32) ∧
                (0 : ℝ) ∈ Icc (-(1 / 32 : ℝ)) 0
              exact ⟨hx, by norm_num⟩)⟩ = costaPhysicalBoundaryToHole ε q := by
      apply Subtype.ext
      change costaTorusProjection (costaGTPhysicalArticleMap γ t₀ ε ρ c p) = q.val
      exact hqlocal.symm
    rw [hpoint, localWeightedHolderScalarMultiplier_apply]
    have hweight : costaPhysicalHoleWeight hHM ε
        (costaPhysicalBoundaryToHole ε q) = ε :=
      costaPhysicalHoleWeight_on_frontier hHM ε hεscale
        (costaPhysicalBoundaryToHole ε q) q.property
    rw [hweight]
    rw [costaPhysicalHoleRescaledBoundaryValue_apply hHM ε hε hεscale α u q]
    field_simp [ne_of_gt hε]
    simp only [smul_eq_mul]
  have htrace := costaWeightedSource_saddleRescaledBoundaryArticleRobin_flattened_trace
    hHM ε hε hεnormal α u radius y t₀ hcurve hspeed₀ c (ρ * x) hxscaledTarget
    hspeed q hq hnormal
  have hgradient1 : fderivWithin ℝ U costaGTOuterHalfSquare p (1, 0) =
      ρ * flatGradient (1, 0) := by
    rw [hgradient]
    simp [flatGradient, frame, tangentUnit, v, articleGradient,
      ContinuousLinearMap.comp_apply, smul_eq_mul]
  have hgradient2 : fderivWithin ℝ U costaGTOuterHalfSquare p (0, 1) =
      ρ * flatGradient (0, 1) := by
    rw [hgradient]
    simp [flatGradient, frame, tangentUnit, v, articleGradient,
      ContinuousLinearMap.comp_apply, smul_eq_mul]
  calc
    beta1 * fderivWithin ℝ U costaGTOuterHalfSquare p (1, 0) +
        beta2 * fderivWithin ℝ U costaGTOuterHalfSquare p (0, 1) + U p =
      costaGTActualFlattenedRobinBeta1 c.graphFunction qfun (ρ * x) *
          flatGradient (1, 0) +
        costaGTActualFlattenedRobinBeta2 c.graphFunction qfun (ρ * x) *
          flatGradient (0, 1) + costaPhysicalHoleRescaledBoundaryValue hHM ε hε α u q := by
      rw [hgradient1, hgradient2, hvalue]
      dsimp [beta1, beta2]
      field_simp [hρne]
    _ = costaWeightedSourceBoundaryRobinReading hHM ε hε
        (hεnormal.trans_le (costaBoundaryNormalRadius_le hHM)) α u q := htrace

end SteklovLean.Costa
