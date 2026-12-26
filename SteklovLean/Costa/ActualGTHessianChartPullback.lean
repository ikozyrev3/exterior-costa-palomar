module

public import SteklovLean.Costa.ActualGTSourceHolder

@[expose] public section

/-! The second derivative of the actual normalized Costa source in the
flattened GT chart is the full nonlinear Hessian chain rule: the physical
source Hessian is pulled through the chart differential, and the physical
source gradient is applied to the chart acceleration. -/

noncomputable section
set_option maxHeartbeats 20000000
namespace SteklovLean.Costa

open Set
open scoped ContDiff NNReal Topology

/-- At every interior GT point, the ambient chart Hessian of the actual
normalized weighted source is exactly the second-order pullback of its actual
physical open-lift reading. Both terms of the nonlinear chain rule are
retained, including the graph-chart acceleration term. -/
theorem costaActualGTWeightedSourceLocalSolution_iteratedFDeriv_eq_physicalChart_chain_rule
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (α : ℝ≥0) (u : CostaPhysicalHoleWeightedSource hHM ε hε α)
    (γ : ℝ → ℂ) (t₀ ρ δ : ℝ)
    (c : CostaBoundaryProjectionFlatteningChart γ t₀)
    (hρ : 0 < ρ) (hδ : 0 < δ) (hρeq : ρ = 16 * δ)
    (hδsmall : δ ≤ 1 / 128)
    (hinterior : ∀ x ∈ Icc (-(1 / 32 : ℝ)) (1 / 32), ∀ r : ℝ,
      |r - c.graphFunction x| ≤ δ →
        (ε < (costaInvariantTorusSaddleScale ∘ costaTorusProjection)
          (costaArticleGraphAffineMap γ t₀ (ε / Real.pi) omega (x, r)) ↔
          r < c.graphFunction x))
    (p : CostaGTPlane) (hp : p ∈ costaGTOuterHalfSquareInterior)
    (v w : CostaGTPlane) :
    let ψ := costaGTPhysicalArticleMap γ t₀ ε ρ c
    let F := openLiftReading (costaPhysicalHoleInteriorLift ε)
      (costaPhysicalHoleInteriorReading ε)
      (localWeightedHolderScalarMultiplier (costaPhysicalHoleWeight hHM ε) u.val.1)
    iteratedFDeriv ℝ 2
        (costaActualGTWeightedSourceLocalSolution hHM ε hε α u γ t₀ ρ c)
        p ![w, v] =
      (ε⁻¹ : ℝ) *
        (fderiv ℝ (fun z => fderiv ℝ F z (fderiv ℝ ψ p v))
            (ψ p) (fderiv ℝ ψ p w) +
          fderiv ℝ F (ψ p)
            (fderiv ℝ (fun z => fderiv ℝ ψ z v) p w)) := by
  let ψ : CostaGTPlane → ℂ := costaGTPhysicalArticleMap γ t₀ ε ρ c
  let F : ℂ → ℝ := openLiftReading (costaPhysicalHoleInteriorLift ε)
    (costaPhysicalHoleInteriorReading ε)
    (localWeightedHolderScalarMultiplier (costaPhysicalHoleWeight hHM ε) u.val.1)
  let U : CostaGTPlane → ℝ :=
    costaActualGTWeightedSourceLocalSolution hHM ε hε α u γ t₀ ρ c
  let G : CostaGTPlane → ℝ := fun q => (ε⁻¹ : ℝ) • F (ψ q)
  have hρle : ρ ≤ 1 / 8 := by
    rw [hρeq]
    nlinarith [hδsmall]
  have hV : IsOpen ((fun q : CostaGTPlane => ρ * q.1) ⁻¹' c.parameterChart.target) := by
    apply c.parameterChart.open_target.preimage
    fun_prop
  have hξ : ContDiffOn ℝ ∞ (fun q : CostaGTPlane => ρ * q.1)
      ((fun q : CostaGTPlane => ρ * q.1) ⁻¹' c.parameterChart.target) := by
    fun_prop
  have hgraph : ContDiffOn ℝ ∞
      (fun q : CostaGTPlane => c.graphFunction (ρ * q.1))
      ((fun q : CostaGTPlane => ρ * q.1) ⁻¹' c.parameterChart.target) := by
    apply c.graph_smooth.comp hξ
    intro q hq
    exact hq
  have hη₀ : ContDiffOn ℝ ∞ (fun q : CostaGTPlane => ρ * q.2)
      ((fun q : CostaGTPlane => ρ * q.1) ⁻¹' c.parameterChart.target) := by
    fun_prop
  have hη : ContDiffOn ℝ ∞
      (fun q : CostaGTPlane => ρ * q.2 + c.graphFunction (ρ * q.1))
      ((fun q : CostaGTPlane => ρ * q.1) ⁻¹' c.parameterChart.target) :=
    hη₀.add hgraph
  have hcoord : ContDiffOn ℝ ∞
      (fun q : CostaGTPlane => (ρ * q.1,
        ρ * q.2 + c.graphFunction (ρ * q.1)))
      ((fun q : CostaGTPlane => ρ * q.1) ⁻¹' c.parameterChart.target) :=
    hξ.prodMk hη
  have hA : ContDiff ℝ ∞
      (costaArticleGraphAffineMap γ t₀ (ε / Real.pi) omega) := by
    let speed : ℝ := ‖deriv γ t₀‖
    let tangent : ℂ := speed⁻¹ • deriv γ t₀
    let normal : ℂ := Complex.I * tangent
    let L : CostaGTPlane →L[ℝ] ℂ :=
      (ε / Real.pi) • costaArticleGraphFrameLinearMap speed tangent normal
    change ContDiff ℝ ∞ ((fun _ : CostaGTPlane => omega +
      (ε / Real.pi) • γ t₀) + fun q => L q)
    exact contDiff_const.add L.contDiff
  have hψ : ContDiffOn ℝ 2 ψ
      ((fun q : CostaGTPlane => ρ * q.1) ⁻¹' c.parameterChart.target) := by
    change ContDiffOn ℝ 2
      ((costaArticleGraphAffineMap γ t₀ (ε / Real.pi) omega) ∘
        (fun q : CostaGTPlane =>
          (ρ * q.1, ρ * q.2 + c.graphFunction (ρ * q.1)))) _
    exact ((contDiffOn_univ.mpr hA).of_le (by norm_num)).comp
      (hcoord.of_le (by norm_num)) (by intro q hq; trivial)
  have hpOuter : p ∈ costaGTOuterHalfSquare := interior_subset hp
  have hpX : p.1 ∈ Icc (-(1 / 32 : ℝ)) (1 / 32) := hpOuter.1
  have hpXabs : |p.1| ≤ 1 / 32 := abs_le.mpr hpX
  have hpScaled : |ρ * p.1| ≤ 1 / 32 := by
    rw [abs_mul, abs_of_pos hρ]
    calc
      ρ * |p.1| ≤ (1 / 8) * (1 / 32) :=
        mul_le_mul hρle hpXabs (by norm_num) (by norm_num)
      _ ≤ 1 / 32 := by norm_num
  have hpClosedBall : ρ * p.1 ∈ Metric.closedBall 0 (1 / 32 : ℝ) := by
    simpa [Metric.mem_closedBall, dist_eq_norm, Real.norm_eq_abs] using hpScaled
  have hpV : p ∈ (fun q : CostaGTPlane => ρ * q.1) ⁻¹' c.parameterChart.target :=
    c.target_uniform_radius hpClosedBall
  have hψAt : ContDiffAt ℝ 2 ψ p := hψ.contDiffAt (hV.mem_nhds hpV)
  have hψInterior : ψ p ∈ costaPhysicalHoleInteriorLift ε :=
    costaGTPhysicalArticleMap_mem_interiorLift ε ρ δ hρ hδ hρeq hδsmall
      γ t₀ c hinterior p hp
  have hFreg : ContDiffOn ℝ 2 F (costaPhysicalHoleInteriorLift ε) := by
    simpa [F] using costaPhysicalHoleWeightedSource_contDiffOn hHM ε hε α u
  have hFAt : ContDiffAt ℝ 2 F (ψ p) :=
    hFreg.contDiffAt
      ((costaPhysicalHoleInteriorLift_isOpen ε).mem_nhds hψInterior)
  have hcompAt : ContDiffAt ℝ 2 (F ∘ ψ) p := hFAt.comp p hψAt
  have hGAt : ContDiffAt ℝ 2 G p := by
    change ContDiffAt ℝ 2 ((fun _ : CostaGTPlane => (ε⁻¹ : ℝ)) * (F ∘ ψ)) p
    exact contDiffAt_const.mul hcompAt
  have hpre : ψ ⁻¹' costaPhysicalHoleInteriorLift ε ∈ 𝓝 p :=
    hψAt.continuousAt.preimage_mem_nhds
      ((costaPhysicalHoleInteriorLift_isOpen ε).mem_nhds hψInterior)
  have hEq : U =ᶠ[𝓝 p] G := by
    filter_upwards [hpre] with q hq
    have hqClosed : ψ q ∈ costaPhysicalHoleClosedLift ε :=
      costaPhysicalHoleInteriorLift_subset_closed ε hq
    have hread : costaPhysicalHoleClosedReading ε ⟨ψ q, hqClosed⟩ =
        costaPhysicalHoleInteriorReading ε ⟨ψ q, hq⟩ := by
      apply Subtype.ext
      rfl
    have hclosedValue : openLiftReading (costaPhysicalHoleClosedLift ε)
        (costaPhysicalHoleClosedReading ε)
        (localWeightedHolderScalarMultiplier (costaPhysicalHoleWeight hHM ε) u.val.1)
        (ψ q) =
      (localWeightedHolderScalarMultiplier (costaPhysicalHoleWeight hHM ε) u.val.1)
        (costaPhysicalHoleClosedReading ε ⟨ψ q, hqClosed⟩) := by
      exact openLiftReading_mem _ _ _ ⟨ψ q, hqClosed⟩
    have hinteriorValue : openLiftReading (costaPhysicalHoleInteriorLift ε)
        (costaPhysicalHoleInteriorReading ε)
        (localWeightedHolderScalarMultiplier (costaPhysicalHoleWeight hHM ε) u.val.1)
        (ψ q) =
      (localWeightedHolderScalarMultiplier (costaPhysicalHoleWeight hHM ε) u.val.1)
        (costaPhysicalHoleInteriorReading ε ⟨ψ q, hq⟩) := by
      exact openLiftReading_mem _ _ _ ⟨ψ q, hq⟩
    change (ε⁻¹ : ℝ) * openLiftReading (costaPhysicalHoleClosedLift ε)
      (costaPhysicalHoleClosedReading ε)
      (localWeightedHolderScalarMultiplier (costaPhysicalHoleWeight hHM ε) u.val.1)
      (ψ q) = (ε⁻¹ : ℝ) * openLiftReading (costaPhysicalHoleInteriorLift ε)
        (costaPhysicalHoleInteriorReading ε)
        (localWeightedHolderScalarMultiplier (costaPhysicalHoleWeight hHM ε) u.val.1)
        (ψ q)
    rw [hclosedValue, hinteriorValue, hread]
  have hUAt : ContDiffAt ℝ 2 U p := hGAt.congr_of_eventuallyEq hEq
  have hEqIter : iteratedFDeriv ℝ 2 U p = iteratedFDeriv ℝ 2 G p := by
    exact (Filter.EventuallyEq.iteratedFDeriv ℝ hEq 2).self_of_nhds
  have hUsl := hessian_slice_eq_iteratedFDeriv_two hUAt w v
  have hGsl := hessian_slice_eq_iteratedFDeriv_two hGAt w v
  have hscale : fderiv ℝ G = (ε⁻¹ : ℝ) • fderiv ℝ (F ∘ ψ) := by
    change fderiv ℝ ((ε⁻¹ : ℝ) • (F ∘ ψ)) = _
    exact fderiv_const_smul_field (𝕜 := ℝ) (f := F ∘ ψ) (ε⁻¹ : ℝ)
  have hscaleFun : (fun z => fderiv ℝ G z v) =
      (fun z => (ε⁻¹ : ℝ) • fderiv ℝ (F ∘ ψ) z v) := by
    funext z
    have hz := congrFun hscale z
    have hv := congrArg (fun L : CostaGTPlane →L[ℝ] ℝ => L v) hz
    simpa [smul_apply] using hv
  have hscaleSlice :
      fderiv ℝ (fun z => fderiv ℝ G z v) p w =
        (ε⁻¹ : ℝ) • fderiv ℝ (fun z => fderiv ℝ (F ∘ ψ) z v) p w := by
    calc
      _ = fderiv ℝ (fun z => (ε⁻¹ : ℝ) • fderiv ℝ (F ∘ ψ) z v) p w := by
        rw [hscaleFun]
      _ = _ := by
        change fderiv ℝ ((ε⁻¹ : ℝ) • (fun z => fderiv ℝ (F ∘ ψ) z v)) p w = _
        rw [fderiv_const_smul_field]
        rfl
  have hchain := fderiv_hessian_slice_comp
    (f := F) (g := ψ) (x := p) hFAt hψAt v w
  change iteratedFDeriv ℝ 2 U p ![w, v] = _
  calc
    iteratedFDeriv ℝ 2 U p ![w, v] = iteratedFDeriv ℝ 2 G p ![w, v] := by
      exact congrArg (fun H : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => CostaGTPlane) ℝ =>
        H ![w, v]) hEqIter
    _ = fderiv ℝ (fun z => fderiv ℝ G z v) p w := hGsl.symm
    _ = (ε⁻¹ : ℝ) • fderiv ℝ (fun z => fderiv ℝ (F ∘ ψ) z v) p w := hscaleSlice
    _ = (ε⁻¹ : ℝ) *
        (fderiv ℝ (fun z => fderiv ℝ F z (fderiv ℝ ψ p v))
            (ψ p) (fderiv ℝ ψ p w) +
          fderiv ℝ F (ψ p)
            (fderiv ℝ (fun z => fderiv ℝ ψ z v) p w)) := by
      simpa [smul_eq_mul, F, ψ] using
        congrArg (fun a : ℝ => (ε⁻¹ : ℝ) * a) hchain

/-- The one-sided GT Hessian on the full closed reference square is the
pullback of the actual continuous physical source jets. At boundary points the
physical gradient and Hessian are the closed-lift readings of the same fields
that differentiate the source on the true open lift; the chart acceleration
term is retained. -/
theorem costaActualGTWeightedSourceLocalSolution_closed_hessian_eq_physicalChart_chain_rule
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
    (v w : CostaGTPlane) :
    let ψ := costaGTPhysicalArticleMap γ t₀ ε ρ c
    let U := costaActualGTWeightedSourceLocalSolution hHM ε hε α u γ t₀ ρ c
    let D := openLiftReading (costaPhysicalHoleClosedLift ε)
      (costaPhysicalHoleClosedReading ε) u.val.2.1
    let H := openLiftReading (costaPhysicalHoleClosedLift ε)
      (costaPhysicalHoleClosedReading ε)
      (scaledLocalHolderToContinuous α (costaPhysicalHoleWeight hHM ε)
        (costaPhysicalHoleWeight_pos hHM ε hε) u.val.2.2)
    let jets := costaGTClosedOneSidedJets_of_contDiffOn U
      (costaActualGTWeightedSource_contDiffOn hHM ε hε α u γ t₀ ρ δ c
        hρ hδ hρeq hδsmall hclosed hinterior)
    ∀ p ∈ costaGTOuterHalfSquare,
      jets.hessian p ![w, v] = (ε⁻¹ : ℝ) *
        (H (ψ p) (fderiv ℝ ψ p w) (fderiv ℝ ψ p v) +
          D (ψ p) (iteratedFDeriv ℝ 2 ψ p ![w, v])) := by
  let ψ : CostaGTPlane → ℂ := costaGTPhysicalArticleMap γ t₀ ε ρ c
  let U : CostaGTPlane → ℝ :=
    costaActualGTWeightedSourceLocalSolution hHM ε hε α u γ t₀ ρ c
  let D : ℂ → ℂ →L[ℝ] ℝ := openLiftReading (costaPhysicalHoleClosedLift ε)
    (costaPhysicalHoleClosedReading ε) u.val.2.1
  let H : ℂ → ℂ →L[ℝ] (ℂ →L[ℝ] ℝ) :=
    openLiftReading (costaPhysicalHoleClosedLift ε)
      (costaPhysicalHoleClosedReading ε)
      (scaledLocalHolderToContinuous α (costaPhysicalHoleWeight hHM ε)
        (costaPhysicalHoleWeight_pos hHM ε hε) u.val.2.2)
  let jets : CostaGTClosedOneSidedJets U :=
    costaGTClosedOneSidedJets_of_contDiffOn U
      (costaActualGTWeightedSource_contDiffOn hHM ε hε α u γ t₀ ρ δ c
        hρ hδ hρeq hδsmall hclosed hinterior)
  let T : Set CostaGTPlane := costaGTOuterHalfSquare
  let S : Set CostaGTPlane := costaGTOuterHalfSquareInterior
  let V : Set CostaGTPlane :=
    (fun q : CostaGTPlane => ρ * q.1) ⁻¹' c.parameterChart.target
  let F : ℂ → ℝ := openLiftReading (costaPhysicalHoleInteriorLift ε)
    (costaPhysicalHoleInteriorReading ε)
    (localWeightedHolderScalarMultiplier (costaPhysicalHoleWeight hHM ε) u.val.1)
  have hρle : ρ ≤ 1 / 8 := by
    rw [hρeq]
    nlinarith [hδsmall]
  have hV : IsOpen V := by
    apply c.parameterChart.open_target.preimage
    fun_prop
  have hξ : ContDiffOn ℝ ∞ (fun q : CostaGTPlane => ρ * q.1) V := by
    fun_prop
  have hgraph : ContDiffOn ℝ ∞
      (fun q : CostaGTPlane => c.graphFunction (ρ * q.1)) V := by
    apply c.graph_smooth.comp hξ
    intro q hq
    exact hq
  have hη₀ : ContDiffOn ℝ ∞ (fun q : CostaGTPlane => ρ * q.2) V := by
    fun_prop
  have hη : ContDiffOn ℝ ∞
      (fun q : CostaGTPlane => ρ * q.2 + c.graphFunction (ρ * q.1)) V := hη₀.add hgraph
  have hcoord : ContDiffOn ℝ ∞
      (fun q : CostaGTPlane => (ρ * q.1,
        ρ * q.2 + c.graphFunction (ρ * q.1))) V := hξ.prodMk hη
  have hA : ContDiff ℝ ∞
      (costaArticleGraphAffineMap γ t₀ (ε / Real.pi) omega) := by
    let speed : ℝ := ‖deriv γ t₀‖
    let tangent : ℂ := speed⁻¹ • deriv γ t₀
    let normal : ℂ := Complex.I * tangent
    let L : CostaGTPlane →L[ℝ] ℂ :=
      (ε / Real.pi) • costaArticleGraphFrameLinearMap speed tangent normal
    change ContDiff ℝ ∞ ((fun _ : CostaGTPlane => omega +
      (ε / Real.pi) • γ t₀) + fun q => L q)
    exact contDiff_const.add L.contDiff
  have hψ : ContDiffOn ℝ 2 ψ V := by
    change ContDiffOn ℝ 2
      ((costaArticleGraphAffineMap γ t₀ (ε / Real.pi) omega) ∘
        (fun q : CostaGTPlane =>
          (ρ * q.1, ρ * q.2 + c.graphFunction (ρ * q.1)))) V
    exact ((contDiffOn_univ.mpr hA).of_le (by norm_num)).comp
      (hcoord.of_le (by norm_num)) (by intro q hq; trivial)
  have hTV : T ⊆ V := by
    intro q hq
    rcases hq with ⟨hq₁, hq₂⟩
    have hq₁abs : |q.1| ≤ 1 / 32 := abs_le.mpr hq₁
    have hqscaled : |ρ * q.1| ≤ 1 / 32 := by
      rw [abs_mul, abs_of_pos hρ]
      calc
        ρ * |q.1| ≤ (1 / 8) * (1 / 32) :=
          mul_le_mul hρle hq₁abs (by norm_num) (by norm_num)
        _ ≤ 1 / 32 := by norm_num
    have hqBall : ρ * q.1 ∈ Metric.closedBall 0 (1 / 32 : ℝ) := by
      simpa [Metric.mem_closedBall, dist_eq_norm, Real.norm_eq_abs] using hqscaled
    exact c.target_uniform_radius hqBall
  have hψT : MapsTo ψ T (costaPhysicalHoleClosedLift ε) := by
    intro q hq
    exact costaGTPhysicalArticleMap_mem_closedLift ε ρ δ hρ hδ hρeq hδsmall
      γ t₀ c hclosed q hq
  have hψContinuous : ContinuousOn ψ T := hψ.continuousOn.mono hTV
  have hψD : ContinuousOn (fderiv ℝ ψ) T :=
    ((hψ.fderiv_of_isOpen hV (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2)).continuousOn).mono hTV
  have hψH : ContinuousOn (iteratedFDeriv ℝ 2 ψ) T :=
    (ContinuousOn.continuousOn_iteratedFDeriv hψ hV
      (by norm_num : (2 : ℕ∞ω) ≤ 2)).mono hTV
  have hDcomp : ContinuousOn (fun q => D (ψ q)) T :=
    (openLiftReading_continuousOn (costaPhysicalHoleClosedLift ε)
      (costaPhysicalHoleClosedReading ε) (costaPhysicalHoleClosedReading_continuous ε)
      u.val.2.1).comp hψContinuous hψT
  have hHcomp : ContinuousOn (fun q => H (ψ q)) T :=
    (openLiftReading_continuousOn (costaPhysicalHoleClosedLift ε)
      (costaPhysicalHoleClosedReading ε) (costaPhysicalHoleClosedReading_continuous ε)
      (scaledLocalHolderToContinuous α (costaPhysicalHoleWeight hHM ε)
        (costaPhysicalHoleWeight_pos hHM ε hε) u.val.2.2)).comp
      hψContinuous hψT
  have hψw : ContinuousOn (fun q => fderiv ℝ ψ q w) T :=
    hψD.clm_apply continuousOn_const
  have hψv : ContinuousOn (fun q => fderiv ℝ ψ q v) T :=
    hψD.clm_apply continuousOn_const
  have hψwv : ContinuousOn
      (fun q => iteratedFDeriv ℝ 2 ψ q ![w, v]) T := by
    let ev : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => CostaGTPlane) ℂ →L[ℝ] ℂ :=
      ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => CostaGTPlane) ℂ ![w, v]
    change ContinuousOn (fun q => ev (iteratedFDeriv ℝ 2 ψ q)) T
    exact ev.continuous.continuousOn.comp hψH (by intro q hq; exact Set.mem_univ _)
  have hHfirst : ContinuousOn
      (fun q => H (ψ q) (fderiv ℝ ψ q w)) T := hHcomp.clm_apply hψw
  have hHboth : ContinuousOn
      (fun q => H (ψ q) (fderiv ℝ ψ q w) (fderiv ℝ ψ q v)) T :=
    hHfirst.clm_apply hψv
  have hDaccel : ContinuousOn
      (fun q => D (ψ q) (iteratedFDeriv ℝ 2 ψ q ![w, v])) T :=
    hDcomp.clm_apply hψwv
  have hRhs : ContinuousOn
      (fun q => (ε⁻¹ : ℝ) *
        (H (ψ q) (fderiv ℝ ψ q w) (fderiv ℝ ψ q v) +
          D (ψ q) (iteratedFDeriv ℝ 2 ψ q ![w, v]))) T :=
    continuousOn_const.mul (hHboth.add hDaccel)
  let ev : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => CostaGTPlane) ℝ → ℝ :=
    fun A => A ![w, v]
  have hev : Continuous ev := by
    change Continuous (fun A : ContinuousMultilinearMap ℝ
      (fun _ : Fin 2 => CostaGTPlane) ℝ => A ![w, v])
    exact (ContinuousMultilinearMap.apply ℝ
      (fun _ : Fin 2 => CostaGTPlane) ℝ ![w, v]).continuous
  have hLhs : ContinuousOn (fun q => jets.hessian q ![w, v]) T := by
    change ContinuousOn (fun q => ev (jets.hessian q)) T
    exact hev.continuousOn.comp jets.hessian_continuous
      (by intro q hq; exact Set.mem_univ _)
  have hEqInner : EqOn
      (fun q => jets.hessian q ![w, v])
      (fun q => (ε⁻¹ : ℝ) *
        (H (ψ q) (fderiv ℝ ψ q w) (fderiv ℝ ψ q v) +
          D (ψ q) (iteratedFDeriv ℝ 2 ψ q ![w, v]))) S := by
    intro p hp
    have hpOuter : p ∈ T := interior_subset hp
    have hpX : p.1 ∈ Icc (-(1 / 32 : ℝ)) (1 / 32) := hpOuter.1
    have hpXabs : |p.1| ≤ 1 / 32 := abs_le.mpr hpX
    have hpScaled : |ρ * p.1| ≤ 1 / 32 := by
      rw [abs_mul, abs_of_pos hρ]
      calc
        ρ * |p.1| ≤ (1 / 8) * (1 / 32) :=
          mul_le_mul hρle hpXabs (by norm_num) (by norm_num)
        _ ≤ 1 / 32 := by norm_num
    have hpBall : ρ * p.1 ∈ Metric.closedBall 0 (1 / 32 : ℝ) := by
      simpa [Metric.mem_closedBall, dist_eq_norm, Real.norm_eq_abs] using hpScaled
    have hpV : p ∈ V := c.target_uniform_radius hpBall
    have hψAt : ContDiffAt ℝ 2 ψ p := hψ.contDiffAt (hV.mem_nhds hpV)
    have hψInterior : ψ p ∈ costaPhysicalHoleInteriorLift ε :=
      costaGTPhysicalArticleMap_mem_interiorLift ε ρ δ hρ hδ hρeq hδsmall
        γ t₀ c hinterior p hp
    have hψClosed : ψ p ∈ costaPhysicalHoleClosedLift ε := hψT hpOuter
    let zi : costaPhysicalHoleInteriorLift ε := ⟨ψ p, hψInterior⟩
    let zc : costaPhysicalHoleClosedLift ε := ⟨ψ p, hψClosed⟩
    have hread : costaPhysicalHoleClosedReading ε zc =
        costaPhysicalHoleInteriorReading ε zi := by
      apply Subtype.ext
      rfl
    have hFreg : ContDiffOn ℝ 2 F (costaPhysicalHoleInteriorLift ε) := by
      simpa [F] using costaPhysicalHoleWeightedSource_contDiffOn hHM ε hε α u
    have hFAt : ContDiffAt ℝ 2 F (ψ p) :=
      hFreg.contDiffAt ((costaPhysicalHoleInteriorLift_isOpen ε).mem_nhds hψInterior)
    have hDphysical : fderiv ℝ F (ψ p) = D (ψ p) := by
      calc
        fderiv ℝ F (ψ p) = u.val.2.1 (costaPhysicalHoleInteriorReading ε zi) := by
          simpa [F] using weightedOpenC2Graph_fderiv α (costaPhysicalHoleWeight hHM ε)
            (costaPhysicalHoleWeight_pos hHM ε hε) (costaPhysicalHoleInteriorLift ε)
            (costaPhysicalHoleInteriorReading ε) u zi
        _ = u.val.2.1 (costaPhysicalHoleClosedReading ε zc) := by rw [← hread]
        _ = D (ψ p) := by
          symm
          exact openLiftReading_mem (costaPhysicalHoleClosedLift ε)
            (costaPhysicalHoleClosedReading ε) u.val.2.1 zc
    have hHphysical : fderiv ℝ (fderiv ℝ F) (ψ p) = H (ψ p) := by
      calc
        fderiv ℝ (fderiv ℝ F) (ψ p) =
            scaledLocalHolderToContinuous α (costaPhysicalHoleWeight hHM ε)
              (costaPhysicalHoleWeight_pos hHM ε hε) u.val.2.2
              (costaPhysicalHoleInteriorReading ε zi) := by
          simpa [F] using weightedOpenC2Graph_second_fderiv α
            (costaPhysicalHoleWeight hHM ε) (costaPhysicalHoleWeight_pos hHM ε hε)
            (costaPhysicalHoleInteriorLift ε) (costaPhysicalHoleInteriorLift_isOpen ε)
            (costaPhysicalHoleInteriorReading ε) u zi
        _ = scaledLocalHolderToContinuous α (costaPhysicalHoleWeight hHM ε)
              (costaPhysicalHoleWeight_pos hHM ε hε) u.val.2.2
              (costaPhysicalHoleClosedReading ε zc) := by rw [← hread]
        _ = H (ψ p) := by
          symm
          exact openLiftReading_mem (costaPhysicalHoleClosedLift ε)
            (costaPhysicalHoleClosedReading ε)
            (scaledLocalHolderToContinuous α (costaPhysicalHoleWeight hHM ε)
              (costaPhysicalHoleWeight_pos hHM ε hε) u.val.2.2) zc
    have hfdiff : DifferentiableAt ℝ (fderiv ℝ F) (ψ p) :=
      (hFAt.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
    have hDerivativeHess :
        fderiv ℝ (fun y => fderiv ℝ F y (fderiv ℝ ψ p v)) (ψ p)
            (fderiv ℝ ψ p w) =
          H (ψ p) (fderiv ℝ ψ p w) (fderiv ℝ ψ p v) := by
      have he := congrArg
        (fun L : ℂ →L[ℝ] ℝ => L (fderiv ℝ ψ p w))
        (fderiv_clm_apply hfdiff (differentiableAt_const (fderiv ℝ ψ p v)))
      have hz : fderiv ℝ (fun _ : ℂ => fderiv ℝ ψ p v) (ψ p) = 0 :=
        (hasFDerivAt_const (𝕜 := ℝ) (fderiv ℝ ψ p v) (ψ p)).fderiv
      simp only [ContinuousLinearMap.comp_apply, add_apply,
        ContinuousLinearMap.flip_apply] at he
      rw [hz] at he
      simp only [zero_apply, map_zero, zero_add] at he
      calc
        fderiv ℝ (fun y => fderiv ℝ F y (fderiv ℝ ψ p v)) (ψ p)
            (fderiv ℝ ψ p w) =
          (fderiv ℝ (fderiv ℝ F) (ψ p)) (fderiv ℝ ψ p w) (fderiv ℝ ψ p v) := he
        _ = H (ψ p) (fderiv ℝ ψ p w) (fderiv ℝ ψ p v) := by rw [hHphysical]
    have hψAcceleration :
        fderiv ℝ (fun z => fderiv ℝ ψ z v) p w = iteratedFDeriv ℝ 2 ψ p ![w, v] :=
      hessian_slice_eq_iteratedFDeriv_two hψAt w v
    have hchain := costaActualGTWeightedSourceLocalSolution_iteratedFDeriv_eq_physicalChart_chain_rule
      hHM ε hε α u γ t₀ ρ δ c hρ hδ hρeq hδsmall hinterior p hp v w
    calc
      jets.hessian p ![w, v] = iteratedFDeriv ℝ 2 U p ![w, v] := by
        rw [jets.hessian_eq_iteratedFDeriv p hp]
      _ = (ε⁻¹ : ℝ) *
          (fderiv ℝ (fun z => fderiv ℝ F z (fderiv ℝ ψ p v))
              (ψ p) (fderiv ℝ ψ p w) +
            fderiv ℝ F (ψ p)
              (fderiv ℝ (fun z => fderiv ℝ ψ z v) p w)) := by
        simpa [U, ψ, F] using hchain
      _ = (ε⁻¹ : ℝ) *
          (H (ψ p) (fderiv ℝ ψ p w) (fderiv ℝ ψ p v) +
            D (ψ p) (iteratedFDeriv ℝ 2 ψ p ![w, v])) := by
        rw [hDerivativeHess, hDphysical, hψAcceleration]
  have hEqClosed := Set.EqOn.of_subset_closure hEqInner hLhs hRhs
    interior_subset (by rw [costaGTOuterHalfSquareInterior_closure])
  change ∀ p ∈ T,
    jets.hessian p ![w, v] = (ε⁻¹ : ℝ) *
      (H (ψ p) (fderiv ℝ ψ p w) (fderiv ℝ ψ p v) +
        D (ψ p) (iteratedFDeriv ℝ 2 ψ p ![w, v]))
  intro p hp
  exact hEqClosed hp

/-- The actual physical article map is twice continuously differentiable at
each point of the closed GT half-square, since the true graph chart is smooth
on a neighborhood of its scaled tangential coordinate. -/
theorem costaGTPhysicalArticleMap_contDiffAt_two
    (ε ρ : ℝ) (hρ : 0 < ρ) (hρle : ρ ≤ 1 / 8)
    (γ : ℝ → ℂ) (t₀ : ℝ)
    (c : CostaBoundaryProjectionFlatteningChart γ t₀)
    (p : CostaGTPlane) (hp : p ∈ costaGTOuterHalfSquare) :
    ContDiffAt ℝ 2 (costaGTPhysicalArticleMap γ t₀ ε ρ c) p := by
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
  have hgAt : ContDiffAt ℝ 2 g (R p).1 := by
    have h := c.graph_smooth.contDiffAt
      (c.parameterChart.open_target.mem_nhds hpTarget)
    simpa [g] using h.of_le (by norm_num)
  have hUAt : ContDiffAt ℝ 2 U (R p) := by
    change ContDiffAt ℝ 2 (fun z : CostaGTPlane => (z.1, z.2 + g z.1)) (R p)
    have hfst : ContDiffAt ℝ 2 (fun z : CostaGTPlane => z.1) (R p) :=
      contDiffAt_fst
    have hsnd : ContDiffAt ℝ 2 (fun z : CostaGTPlane => z.2) (R p) :=
      contDiffAt_snd
    have hgcomp : ContDiffAt ℝ 2 (fun z : CostaGTPlane => g z.1) (R p) :=
      hgAt.comp (R p) hfst
    exact hfst.prodMk (hsnd.add hgcomp)
  have hRAt : ContDiffAt ℝ 2 R p := R.contDiff.contDiffAt
  have hLAt : ContDiffAt ℝ 2 (U ∘ R) p := hUAt.comp p hRAt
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
  have hAAt : ContDiffAt ℝ 2 A (U (R p)) :=
    hA.contDiffAt.of_le (by norm_num)
  have hQAt : ContDiffAt ℝ 2 (A ∘ (U ∘ R)) p := hAAt.comp p hLAt
  change ContDiffAt ℝ 2 (A ∘ (U ∘ R)) p
  simpa [A, U, R, g, costaGTPhysicalArticleMap,
    costaBoundaryProjectionUnflattening, Function.comp_def] using hQAt

/-- The actual article chart's second derivative is small at the physical
scale. The tangent-normal affine map contributes `4 ε / π`, while the
rescaled graph shear contributes `32 ρ²`; the factor `ε` is the one needed to
control the gradient-times-acceleration term after normalization by `ε⁻¹`. -/
theorem costaGTPhysicalArticleMap_iteratedFDeriv_two_apply_norm_le
    (ε : ℝ) (hε : 0 < ε) (ρ : ℝ) (hρ : 0 < ρ) (hρle : ρ ≤ 1 / 8)
    (γ : ℝ → ℂ) (hγ : ContDiff ℝ ∞ γ) (t₀ : ℝ)
    (c : CostaBoundaryProjectionFlatteningChart γ t₀)
    (hspeed : (1 / 2 : ℝ) ≤ ‖deriv γ t₀‖)
    (hspeedUpper : ‖deriv γ t₀‖ ≤ 2)
    (hsecond : ∀ t : ℝ, ‖deriv (deriv γ) t‖ ≤ 2)
    (p : CostaGTPlane) (hp : p ∈ costaGTOuterHalfSquare)
    (w v : CostaGTPlane) :
    ‖iteratedFDeriv ℝ 2 (costaGTPhysicalArticleMap γ t₀ ε ρ c) p ![w, v]‖ ≤
      (128 / Real.pi) * ε * ρ ^ 2 * ‖w‖ * ‖v‖ := by
  let g : ℝ → ℝ := c.graphFunction
  let U : CostaGTPlane → CostaGTPlane := costaBoundaryProjectionUnflattening g
  let R : CostaGTPlane →L[ℝ] CostaGTPlane := ρ • ContinuousLinearMap.id ℝ CostaGTPlane
  let L : CostaGTPlane → CostaGTPlane := U ∘ R
  let speed : ℝ := ‖deriv γ t₀‖
  let tangent : ℂ := speed⁻¹ • deriv γ t₀
  let normal : ℂ := Complex.I * tangent
  let K : CostaGTPlane →L[ℝ] ℂ :=
    (ε / Real.pi) • costaArticleGraphFrameLinearMap speed tangent normal
  let A : CostaGTPlane → ℂ :=
    costaArticleGraphAffineMap γ t₀ (ε / Real.pi) omega
  let Q : CostaGTPlane → ℂ := A ∘ L
  have hρabs : |ρ| = ρ := abs_of_pos hρ
  have hpX : p.1 ∈ Icc (-(1 / 32 : ℝ)) (1 / 32) := hp.1
  have hpXabs : |p.1| ≤ 1 / 32 := abs_le.mpr hpX
  have hpScaled : |ρ * p.1| ≤ 1 / 32 := by
    rw [abs_mul, hρabs]
    calc
      ρ * |p.1| ≤ (1 / 8) * (1 / 32) :=
        mul_le_mul hρle hpXabs (by norm_num) (by norm_num)
      _ ≤ 1 / 32 := by norm_num
  have hpBall : ρ * p.1 ∈ Metric.closedBall 0 (1 / 32 : ℝ) := by
    simpa [Metric.mem_closedBall, dist_eq_norm, Real.norm_eq_abs] using hpScaled
  have hpTarget : (R p).1 ∈ c.parameterChart.target := by
    change ρ * p.1 ∈ c.parameterChart.target
    exact c.target_uniform_radius hpBall
  have hgAt : ContDiffAt ℝ 2 g (R p).1 := by
    have h := c.graph_smooth.contDiffAt
      (c.parameterChart.open_target.mem_nhds hpTarget)
    simpa [g] using h.of_le (by norm_num)
  have hUAt : ContDiffAt ℝ 2 U (R p) := by
    change ContDiffAt ℝ 2 (fun z : CostaGTPlane => (z.1, z.2 + g z.1)) (R p)
    have hfst : ContDiffAt ℝ 2 (fun z : CostaGTPlane => z.1) (R p) :=
      contDiffAt_fst
    have hsnd : ContDiffAt ℝ 2 (fun z : CostaGTPlane => z.2) (R p) :=
      contDiffAt_snd
    have hgcomp : ContDiffAt ℝ 2 (fun z : CostaGTPlane => g z.1) (R p) :=
      hgAt.comp (R p) hfst
    exact hfst.prodMk (hsnd.add hgcomp)
  have hRAt : ContDiffAt ℝ 2 R p := R.contDiff.contDiffAt
  have hLAt : ContDiffAt ℝ 2 L p := by
    exact hUAt.comp p hRAt
  have hA : ContDiff ℝ ∞ A := by
    dsimp [A, costaArticleGraphAffineMap]
    let M : CostaGTPlane →L[ℝ] ℂ :=
      (ε / Real.pi) • costaArticleGraphFrameLinearMap speed tangent normal
    change ContDiff ℝ ∞ ((fun _ : CostaGTPlane => omega + (ε / Real.pi) • γ t₀) +
      fun z => M z)
    exact contDiff_const.add M.contDiff
  have hAAt : ContDiffAt ℝ 2 A (L p) :=
    hA.contDiffAt.of_le (by norm_num)
  have hQAt : ContDiffAt ℝ 2 Q p := hAAt.comp p hLAt
  have hAderiv (z : CostaGTPlane) : fderiv ℝ A z = K := by
    dsimp [A, costaArticleGraphAffineMap, K]
    let M : CostaGTPlane →L[ℝ] ℂ :=
      (ε / Real.pi) • costaArticleGraphFrameLinearMap speed tangent normal
    change fderiv ℝ ((fun _ : CostaGTPlane => omega + (ε / Real.pi) • γ t₀) +
      (M : CostaGTPlane → ℂ)) z = M
    simpa using ((hasFDerivAt_const (𝕜 := ℝ) (omega + (ε / Real.pi) • γ t₀) z).add
      (M.hasFDerivAt (x := z))).fderiv
  have hKnorm : ‖K‖ ≤ (4 / Real.pi) * ε := by
    have hframe := costaArticleGraphAffineMap_linear_norm_le_of_speed γ t₀ ε hε
      (by positivity : 0 < ‖deriv γ t₀‖) hspeedUpper
    have hnormal : Complex.I * ((‖deriv γ t₀‖)⁻¹ • deriv γ t₀) =
        (‖deriv γ t₀‖)⁻¹ • (Complex.I * deriv γ t₀) := by
      rw [Complex.real_smul, Complex.real_smul]
      ring
    rw [hnormal] at hframe
    simpa [K, speed, tangent, normal] using hframe
  have hRnorm : ‖R‖ = ρ := by
    dsimp [R]
    rw [norm_smul, Real.norm_eq_abs, hρabs]
    simp
  have hRbound (x : CostaGTPlane) : ‖R x‖ ≤ ρ * ‖x‖ := by
    calc
      ‖R x‖ ≤ ‖R‖ * ‖x‖ := R.le_opNorm x
      _ = ρ * ‖x‖ := by rw [hRnorm]
  have hgs : ContDiffOn ℝ 2 g c.parameterChart.target := by
    exact (c.graph_smooth.of_le (by norm_num)).mono (by intro x hx; exact hx)
  have hUeq : U = costaBoundaryProjectionFlattening (-g) := by
    funext z
    simp [U, g, costaBoundaryProjectionUnflattening,
      costaBoundaryProjectionFlattening]
  have hUbound : ‖iteratedFDeriv ℝ 2 U (R p)‖ ≤ 32 := by
    have hgraph := c.graph_iteratedDeriv_two_norm_le_32 γ hγ hsecond t₀ hspeed
      (R p).1 hpBall
    calc
      ‖iteratedFDeriv ℝ 2 U (R p)‖ =
          ‖iteratedFDeriv ℝ 2 (costaBoundaryProjectionFlattening (-g)) (R p)‖ := by
            rw [hUeq]
      _ ≤ ‖iteratedFDeriv ℝ 2 (-g) (R p).1‖ :=
        costaBoundaryProjectionFlattening_iteratedFDeriv_two_norm_le
          c.parameterChart.open_target (-g) (hgs.neg) (R p)
          (c.target_uniform_radius hpBall)
      _ = ‖iteratedDeriv 2 (-g) (R p).1‖ := norm_iteratedFDeriv_eq_norm_iteratedDeriv
      _ = ‖iteratedDeriv 2 g (R p).1‖ := by simp
      _ ≤ 32 := by simpa [g] using hgraph
  have hRderiv (z : CostaGTPlane) : fderiv ℝ R z = R :=
    ContinuousLinearMap.fderiv R
  have hRslice (v w : CostaGTPlane) :
      fderiv ℝ (fun z => fderiv ℝ R z v) p w = 0 := by
    have heq : (fun z => fderiv ℝ R z v) = fun _ : CostaGTPlane => R v := by
      funext z
      rw [hRderiv]
    rw [heq]
    have hc := (hasFDerivAt_const (𝕜 := ℝ) (R v) p).fderiv
    exact congrArg (fun M : CostaGTPlane →L[ℝ] CostaGTPlane => M w) hc
  have hLformula (v w : CostaGTPlane) :
      iteratedFDeriv ℝ 2 L p ![w, v] =
        iteratedFDeriv ℝ 2 U (R p) ![R w, R v] := by
    have hchain := fderiv_hessian_slice_comp (f := U) (g := R) (x := p)
      hUAt hRAt v w
    have hUsl := hessian_slice_eq_iteratedFDeriv_two hUAt (R w) (R v)
    calc
      iteratedFDeriv ℝ 2 L p ![w, v] =
          fderiv ℝ (fun z => fderiv ℝ L z v) p w :=
        (hessian_slice_eq_iteratedFDeriv_two hLAt w v).symm
      _ = fderiv ℝ (fun y => fderiv ℝ U y (fderiv ℝ R p v))
            (R p) (fderiv ℝ R p w) +
          fderiv ℝ U (R p) (fderiv ℝ (fun z => fderiv ℝ R z v) p w) := hchain
      _ = fderiv ℝ (fun y => fderiv ℝ U y (R v)) (R p) (R w) := by
        rw [hRderiv, hRslice]
        simp
      _ = iteratedFDeriv ℝ 2 U (R p) ![R w, R v] := hUsl
  have hAouter (v w : CostaGTPlane) :
      fderiv ℝ (fun y => fderiv ℝ A y (fderiv ℝ L p v))
        (L p) (fderiv ℝ L p w) = 0 := by
    have heq : (fun y => fderiv ℝ A y (fderiv ℝ L p v)) =
        fun _ : CostaGTPlane => K (fderiv ℝ L p v) := by
      funext y
      rw [hAderiv]
    rw [heq]
    have hc := (hasFDerivAt_const (𝕜 := ℝ) (K (fderiv ℝ L p v)) (L p)).fderiv
    exact congrArg (fun M : CostaGTPlane →L[ℝ] ℂ => M (fderiv ℝ L p w)) hc
  have hQformula (v w : CostaGTPlane) :
      iteratedFDeriv ℝ 2 Q p ![w, v] =
        K (iteratedFDeriv ℝ 2 L p ![w, v]) := by
    have hchain := fderiv_hessian_slice_comp (f := A) (g := L) (x := p)
      hAAt hLAt v w
    calc
      iteratedFDeriv ℝ 2 Q p ![w, v] =
          fderiv ℝ (fun z => fderiv ℝ Q z v) p w :=
        (hessian_slice_eq_iteratedFDeriv_two hQAt w v).symm
      _ = fderiv ℝ (fun y => fderiv ℝ A y (fderiv ℝ L p v))
            (L p) (fderiv ℝ L p w) +
          fderiv ℝ A (L p) (fderiv ℝ (fun z => fderiv ℝ L z v) p w) := hchain
      _ = K (fderiv ℝ (fun z => fderiv ℝ L z v) p w) := by
        rw [hAouter, hAderiv, zero_add]
      _ = K (iteratedFDeriv ℝ 2 L p ![w, v]) := by
        rw [hessian_slice_eq_iteratedFDeriv_two hLAt w v]
  have hψeq : costaGTPhysicalArticleMap γ t₀ ε ρ c = Q := by
    funext z
    simp [Q, A, L, U, R, g,
      costaGTPhysicalArticleMap, costaArticleGraphAffineMap,
      costaBoundaryProjectionUnflattening, costaArticleGraphFrameLinearMap]
  have hUeval (v w : CostaGTPlane) :
      ‖iteratedFDeriv ℝ 2 U (R p) ![R w, R v]‖ ≤
        32 * ‖R w‖ * ‖R v‖ := by
    have h := (iteratedFDeriv ℝ 2 U (R p)).le_opNorm ![R w, R v]
    have hprod : (∏ i : Fin 2, ‖![R w, R v] i‖) = ‖R w‖ * ‖R v‖ := by simp
    rw [hprod] at h
    calc
      _ ≤ ‖iteratedFDeriv ℝ 2 U (R p)‖ * (‖R w‖ * ‖R v‖) := h
      _ ≤ 32 * ‖R w‖ * ‖R v‖ := by
        exact mul_le_mul_of_nonneg_right hUbound (by positivity) |>.trans_eq (by ring)
  have hacc :
      ‖iteratedFDeriv ℝ 2 (costaGTPhysicalArticleMap γ t₀ ε ρ c) p ![w, v]‖ =
        ‖K (iteratedFDeriv ℝ 2 L p ![w, v])‖ := by
    rw [hψeq]
    exact congrArg norm (hQformula v w)
  rw [hacc, hLformula v w]
  calc
    ‖K (iteratedFDeriv ℝ 2 U (R p) ![R w, R v])‖ ≤
        ‖K‖ * ‖iteratedFDeriv ℝ 2 U (R p) ![R w, R v]‖ := K.le_opNorm _
    _ ≤ ((4 / Real.pi) * ε) * (32 * ‖R w‖ * ‖R v‖) := by
      exact mul_le_mul hKnorm (hUeval v w) (by positivity) (by positivity)
    _ ≤ ((4 / Real.pi) * ε) * (32 * (ρ * ‖w‖) * (ρ * ‖v‖)) := by
      gcongr
      · exact hRbound w
      · exact hRbound v
    _ = (128 / Real.pi) * ε * ρ ^ 2 * ‖w‖ * ‖v‖ := by ring

/-- The pointwise second-derivative estimate controls the full operator norm
of the differential field. This is the quantitative input for transporting
the physical Hessian modulus of continuity through the actual nonlinear
article chart. -/
theorem costaGTPhysicalArticleMap_fderiv_iteratedD_opNorm_le
    (ε : ℝ) (hε : 0 < ε) (ρ : ℝ) (hρ : 0 < ρ) (hρle : ρ ≤ 1 / 8)
    (γ : ℝ → ℂ) (hγ : ContDiff ℝ ∞ γ) (t₀ : ℝ)
    (c : CostaBoundaryProjectionFlatteningChart γ t₀)
    (hspeed : (1 / 2 : ℝ) ≤ ‖deriv γ t₀‖)
    (hspeedUpper : ‖deriv γ t₀‖ ≤ 2)
    (hsecond : ∀ t : ℝ, ‖deriv (deriv γ) t‖ ≤ 2)
    (p : CostaGTPlane) (hp : p ∈ costaGTOuterHalfSquare) :
    ‖fderiv ℝ (fderiv ℝ (costaGTPhysicalArticleMap γ t₀ ε ρ c)) p‖ ≤
      (128 / Real.pi) * ε * ρ ^ 2 := by
  let ψ : CostaGTPlane → ℂ := costaGTPhysicalArticleMap γ t₀ ε ρ c
  let C : ℝ := (128 / Real.pi) * ε * ρ ^ 2
  have hψAt : ContDiffAt ℝ 2 ψ p := by
    simpa [ψ] using costaGTPhysicalArticleMap_contDiffAt_two
      ε ρ hρ hρle γ t₀ c p hp
  have hfd : DifferentiableAt ℝ (fderiv ℝ ψ) p :=
    (hψAt.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hpoint (w v : CostaGTPlane) :
      ‖(fderiv ℝ (fderiv ℝ ψ) p w) v‖ ≤ C * ‖w‖ * ‖v‖ := by
    have hsliceEval :
        fderiv ℝ (fun z => fderiv ℝ ψ z v) p w =
          (fderiv ℝ (fderiv ℝ ψ) p w) v := by
      have he := congrArg
        (fun L : CostaGTPlane →L[ℝ] ℂ => L w)
        (fderiv_clm_apply
          (c := fun z : CostaGTPlane => fderiv ℝ ψ z)
          (u := fun _ : CostaGTPlane => v)
          hfd (differentiableAt_const v))
      have hconst : fderiv ℝ (fun _ : CostaGTPlane => v) p = 0 :=
        (hasFDerivAt_const (𝕜 := ℝ) (x := p) (c := v)).fderiv
      simp only [ContinuousLinearMap.comp_apply, add_apply,
        ContinuousLinearMap.flip_apply] at he
      rw [hconst] at he
      simp only [zero_apply, map_zero, zero_add] at he
      exact he
    have hslice := hessian_slice_eq_iteratedFDeriv_two hψAt w v
    have hdirection := costaGTPhysicalArticleMap_iteratedFDeriv_two_apply_norm_le
      ε hε ρ hρ hρle γ hγ t₀ c hspeed hspeedUpper hsecond p hp w v
    calc
      ‖(fderiv ℝ (fderiv ℝ ψ) p w) v‖ =
          ‖fderiv ℝ (fun z => fderiv ℝ ψ z v) p w‖ := by
            rw [hsliceEval]
      _ = ‖iteratedFDeriv ℝ 2 ψ p ![w, v]‖ := by rw [hslice]
      _ ≤ C * ‖w‖ * ‖v‖ := by simpa [C] using hdirection
  have hinner (w : CostaGTPlane) :
      ‖fderiv ℝ (fderiv ℝ ψ) p w‖ ≤ C * ‖w‖ := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro v
    simpa only [mul_assoc] using hpoint w v
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro w
  simpa only [mul_one] using hinner w

/-- The derivative of the actual physical article chart is bounded on the
whole closed GT half-square. The Lipschitz estimate controls the open square;
continuity of the chart derivative carries the same bound to its boundary. -/
theorem costaGTPhysicalArticleMap_fderiv_norm_le
    (ε : ℝ) (hε : 0 < ε) (ρ : ℝ) (hρ : 0 < ρ) (hρle : ρ ≤ 1 / 8)
    (γ : ℝ → ℂ) (hγ : ContDiff ℝ ∞ γ) (t₀ : ℝ)
    (c : CostaBoundaryProjectionFlatteningChart γ t₀)
    (hspeed : (1 / 2 : ℝ) ≤ ‖deriv γ t₀‖)
    (hspeedUpper : ‖deriv γ t₀‖ ≤ 2)
    (hsecond : ∀ t : ℝ, ‖deriv (deriv γ) t‖ ≤ 2)
    (p : CostaGTPlane) (hp : p ∈ costaGTOuterHalfSquare) :
    ‖fderiv ℝ (costaGTPhysicalArticleMap γ t₀ ε ρ c) p‖ ≤
      (12 * ε * ρ / Real.pi) := by
  let ψ : CostaGTPlane → ℂ := costaGTPhysicalArticleMap γ t₀ ε ρ c
  let T : Set CostaGTPlane := costaGTOuterHalfSquare
  let S : Set CostaGTPlane := costaGTOuterHalfSquareInterior
  let V : Set CostaGTPlane :=
    (fun q : CostaGTPlane => ρ * q.1) ⁻¹' c.parameterChart.target
  have hV : IsOpen V := by
    apply c.parameterChart.open_target.preimage
    fun_prop
  have hξ : ContDiffOn ℝ ∞ (fun q : CostaGTPlane => ρ * q.1) V := by
    fun_prop
  have hgraph : ContDiffOn ℝ ∞
      (fun q : CostaGTPlane => c.graphFunction (ρ * q.1)) V := by
    apply c.graph_smooth.comp hξ
    intro q hq
    exact hq
  have hη₀ : ContDiffOn ℝ ∞ (fun q : CostaGTPlane => ρ * q.2) V := by
    fun_prop
  have hη : ContDiffOn ℝ ∞
      (fun q : CostaGTPlane => ρ * q.2 + c.graphFunction (ρ * q.1)) V :=
    hη₀.add hgraph
  have hcoord : ContDiffOn ℝ ∞
      (fun q : CostaGTPlane => (ρ * q.1,
        ρ * q.2 + c.graphFunction (ρ * q.1))) V := hξ.prodMk hη
  have hA : ContDiff ℝ ∞
      (costaArticleGraphAffineMap γ t₀ (ε / Real.pi) omega) := by
    let speed : ℝ := ‖deriv γ t₀‖
    let tangent : ℂ := speed⁻¹ • deriv γ t₀
    let normal : ℂ := Complex.I * tangent
    let K : CostaGTPlane →L[ℝ] ℂ :=
      (ε / Real.pi) • costaArticleGraphFrameLinearMap speed tangent normal
    change ContDiff ℝ ∞
      ((fun _ : CostaGTPlane => omega + (ε / Real.pi) • γ t₀) + fun q => K q)
    exact contDiff_const.add K.contDiff
  have hψV : ContDiffOn ℝ 2 ψ V := by
    change ContDiffOn ℝ 2
      ((costaArticleGraphAffineMap γ t₀ (ε / Real.pi) omega) ∘
        (fun q : CostaGTPlane =>
          (ρ * q.1, ρ * q.2 + c.graphFunction (ρ * q.1)))) V
    exact ((contDiffOn_univ.mpr hA).of_le (by norm_num)).comp
      (hcoord.of_le (by norm_num)) (by intro q hq; trivial)
  have hTV : T ⊆ V := by
    intro q hq
    rcases hq with ⟨hq₁, hq₂⟩
    have hq₁abs : |q.1| ≤ 1 / 32 := abs_le.mpr hq₁
    have hqscaled : |ρ * q.1| ≤ 1 / 32 := by
      rw [abs_mul, abs_of_pos hρ]
      calc
        ρ * |q.1| ≤ (1 / 8) * (1 / 32) :=
          mul_le_mul hρle hq₁abs (by norm_num) (by norm_num)
        _ ≤ 1 / 32 := by norm_num
    have hqBall : ρ * q.1 ∈ Metric.closedBall 0 (1 / 32 : ℝ) := by
      simpa [Metric.mem_closedBall, dist_eq_norm, Real.norm_eq_abs] using hqscaled
    exact c.target_uniform_radius hqBall
  have hψD : ContinuousOn (fderiv ℝ ψ) T :=
    ((hψV.fderiv_of_isOpen hV (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2)).continuousOn).mono hTV
  have hslope : ∀ x : ℝ, x ∈ Metric.closedBall 0 (1 / 32 : ℝ) →
      ‖deriv c.graphFunction x‖ ≤ 1 := by
    intro x hx
    exact c.graph_deriv_norm_le_one γ hγ hsecond t₀ hspeed x hx
  have hLip := costaGTPhysicalArticleMap_lipschitzOn_scaled
    ε ρ hε hρ hρle γ t₀ c hspeedUpper hslope
  have hinner : ∀ q ∈ S, ‖fderiv ℝ ψ q‖ ≤ 12 * ε * ρ / Real.pi := by
    intro q hq
    have hTnhds : T ∈ 𝓝 q :=
      Filter.mem_of_superset (isOpen_interior.mem_nhds hq) interior_subset
    have hbound := norm_fderiv_le_of_lipschitzOn ℝ hTnhds hLip
    change ‖fderiv ℝ ψ q‖ ≤
      (Real.toNNReal (12 * ε * ρ / Real.pi) : ℝ) at hbound
    rw [Real.coe_toNNReal _ (by positivity : 0 ≤ 12 * ε * ρ / Real.pi)] at hbound
    exact hbound
  have hclosure : closure S = T := by
    exact costaGTOuterHalfSquareInterior_closure
  have hclosed := le_on_closure (s := S)
    (f := fun q => ‖fderiv ℝ ψ q‖) (g := fun _ => 12 * ε * ρ / Real.pi)
    hinner
    (by simpa [hclosure] using hψD.norm)
    (by simpa [hclosure] using (continuousOn_const :
      ContinuousOn (fun _ : CostaGTPlane => 12 * ε * ρ / Real.pi) (closure S)))
    (by simpa [hclosure, T, ψ] using hp)
  simpa [T, ψ] using hclosed

/-- The derivative field of the actual article chart is Lipschitz on the
closed reference half-square, with its constant supplied by the actual
second-derivative estimate for the nonlinear graph shear. -/
theorem costaGTPhysicalArticleMap_fderiv_lipschitzOnWith
    (ε : ℝ) (hε : 0 < ε) (ρ : ℝ) (hρ : 0 < ρ) (hρle : ρ ≤ 1 / 8)
    (γ : ℝ → ℂ) (hγ : ContDiff ℝ ∞ γ) (t₀ : ℝ)
    (c : CostaBoundaryProjectionFlatteningChart γ t₀)
    (hspeed : (1 / 2 : ℝ) ≤ ‖deriv γ t₀‖)
    (hspeedUpper : ‖deriv γ t₀‖ ≤ 2)
    (hsecond : ∀ t : ℝ, ‖deriv (deriv γ) t‖ ≤ 2) :
    LipschitzOnWith (Real.toNNReal ((128 / Real.pi) * ε * ρ ^ 2))
      (fun p => fderiv ℝ (costaGTPhysicalArticleMap γ t₀ ε ρ c) p)
      costaGTOuterHalfSquare := by
  let ψ : CostaGTPlane → ℂ := costaGTPhysicalArticleMap γ t₀ ε ρ c
  let C : ℝ := (128 / Real.pi) * ε * ρ ^ 2
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hdiff : ∀ p ∈ costaGTOuterHalfSquare,
      DifferentiableAt ℝ (fun q => fderiv ℝ ψ q) p := by
    intro p hp
    have hψAt : ContDiffAt ℝ 2 ψ p := by
      simpa [ψ] using costaGTPhysicalArticleMap_contDiffAt_two
        ε ρ hρ hρle γ t₀ c p hp
    exact (hψAt.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hboundNN : ∀ p ∈ costaGTOuterHalfSquare,
      ‖fderiv ℝ (fun q => fderiv ℝ ψ q) p‖₊ ≤ Real.toNNReal C := by
    intro p hp
    have hbound := costaGTPhysicalArticleMap_fderiv_iteratedD_opNorm_le
      ε hε ρ hρ hρle γ hγ t₀ c hspeed hspeedUpper hsecond p hp
    rw [← NNReal.coe_le_coe, coe_nnnorm, Real.coe_toNNReal C hC]
    simpa [ψ, C] using hbound
  simpa [ψ, C] using
    costaGTOuterHalfSquare_convex.lipschitzOnWith_of_nnnorm_fderiv_le
      hdiff hboundNN

/-- The chart-acceleration contribution in the normalized actual-source
Hessian is controlled by the source's own weighted C² graph norm. The closed
physical reading is evaluated only on the actual closed hole lift. -/
theorem costaActualGTWeightedSource_chartAcceleration_term_norm_le
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (α : ℝ≥0) (u : CostaPhysicalHoleWeightedSource hHM ε hε α)
    (γ : ℝ → ℂ) (hγ : ContDiff ℝ ∞ γ) (t₀ ρ δ : ℝ)
    (c : CostaBoundaryProjectionFlatteningChart γ t₀)
    (hρ : 0 < ρ) (hδ : 0 < δ) (hρeq : ρ = 16 * δ)
    (hδsmall : δ ≤ 1 / 128)
    (hclosed : ∀ x ∈ Icc (-(1 / 32 : ℝ)) (1 / 32), ∀ r : ℝ,
      |r - c.graphFunction x| ≤ δ →
        (ε ≤ (costaInvariantTorusSaddleScale ∘ costaTorusProjection)
          (costaArticleGraphAffineMap γ t₀ (ε / Real.pi) omega (x, r)) ↔
          r ≤ c.graphFunction x))
    (hspeed : (1 / 2 : ℝ) ≤ ‖deriv γ t₀‖)
    (hspeedUpper : ‖deriv γ t₀‖ ≤ 2)
    (hsecond : ∀ t : ℝ, ‖deriv (deriv γ) t‖ ≤ 2)
    (p : CostaGTPlane) (hp : p ∈ costaGTOuterHalfSquare)
    (w v : CostaGTPlane) :
    let ψ := costaGTPhysicalArticleMap γ t₀ ε ρ c
    let D := openLiftReading (costaPhysicalHoleClosedLift ε)
      (costaPhysicalHoleClosedReading ε) u.val.2.1
    |(ε⁻¹ : ℝ) * D (ψ p) (iteratedFDeriv ℝ 2 ψ p ![w, v])| ≤
      (128 / Real.pi) * ρ ^ 2 * ‖u‖ * ‖w‖ * ‖v‖ := by
  let ψ : CostaGTPlane → ℂ := costaGTPhysicalArticleMap γ t₀ ε ρ c
  let D : ℂ → ℂ →L[ℝ] ℝ := openLiftReading (costaPhysicalHoleClosedLift ε)
    (costaPhysicalHoleClosedReading ε) u.val.2.1
  have hρle : ρ ≤ 1 / 8 := by
    rw [hρeq]
    nlinarith [hδsmall]
  have hψclosed : ψ p ∈ costaPhysicalHoleClosedLift ε :=
    costaGTPhysicalArticleMap_mem_closedLift ε ρ δ hρ hδ hρeq hδsmall
      γ t₀ c hclosed p hp
  let zc : costaPhysicalHoleClosedLift ε := ⟨ψ p, hψclosed⟩
  have hsourceNorm := (weightedOpenC2Graph_norm_iff α
    (costaPhysicalHoleWeight hHM ε) (costaPhysicalHoleWeight_pos hHM ε hε)
    (costaPhysicalHoleInteriorLift ε) (costaPhysicalHoleInteriorReading ε)
    u ‖u‖ (norm_nonneg u)).mp le_rfl
  have hDnorm : ‖D (ψ p)‖ ≤ ‖u‖ := by
    change ‖openLiftReading (costaPhysicalHoleClosedLift ε)
      (costaPhysicalHoleClosedReading ε) u.val.2.1 (ψ p)‖ ≤ ‖u‖
    rw [openLiftReading_mem (costaPhysicalHoleClosedLift ε)
      (costaPhysicalHoleClosedReading ε) u.val.2.1 zc]
    exact hsourceNorm.2.1 (costaPhysicalHoleClosedReading ε zc)
  have hacc := costaGTPhysicalArticleMap_iteratedFDeriv_two_apply_norm_le
    ε hε ρ hρ hρle γ hγ t₀ c hspeed hspeedUpper hsecond p hp w v
  have hDacc : ‖D (ψ p) (iteratedFDeriv ℝ 2 ψ p ![w, v])‖ ≤
      ‖u‖ * ((128 / Real.pi) * ε * ρ ^ 2 * ‖w‖ * ‖v‖) := by
    calc
      _ ≤ ‖D (ψ p)‖ *
          ‖iteratedFDeriv ℝ 2 ψ p ![w, v]‖ := (D (ψ p)).le_opNorm _
      _ ≤ ‖u‖ * ((128 / Real.pi) * ε * ρ ^ 2 * ‖w‖ * ‖v‖) :=
        mul_le_mul hDnorm hacc (by positivity) (by positivity)
  calc
    |(ε⁻¹ : ℝ) * D (ψ p) (iteratedFDeriv ℝ 2 ψ p ![w, v])| =
        ‖(ε⁻¹ : ℝ) * D (ψ p) (iteratedFDeriv ℝ 2 ψ p ![w, v])‖ := by
          rw [Real.norm_eq_abs]
    _ = ‖(ε⁻¹ : ℝ)‖ *
        ‖D (ψ p) (iteratedFDeriv ℝ 2 ψ p ![w, v])‖ := norm_mul _ _
    _ ≤ ε⁻¹ *
        (‖u‖ * ((128 / Real.pi) * ε * ρ ^ 2 * ‖w‖ * ‖v‖)) := by
      rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hε)]
      exact mul_le_mul_of_nonneg_left hDacc (by positivity)
    _ = (128 / Real.pi) * ρ ^ 2 * ‖u‖ * ‖w‖ * ‖v‖ := by
      field_simp [ne_of_gt hε]

/-- The complete one-sided Hessian of the actual normalized source is bounded
on the closed GT half-square by its physical weighted C² graph norm. The
principal term uses the actual chart differential and the weight lower bound;
the gradient-times-acceleration term is retained explicitly. -/
theorem costaActualGTWeightedSource_closed_hessian_directional_norm_le
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (hεscale : ε < costaArticleScaleRadius hHM)
    (α : ℝ≥0) (u : CostaPhysicalHoleWeightedSource hHM ε hε α)
    (γ : ℝ → ℂ) (hγ : ContDiff ℝ ∞ γ) (t₀ ρ δ : ℝ)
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
    (hspeed : (1 / 2 : ℝ) ≤ ‖deriv γ t₀‖)
    (hspeedUpper : ‖deriv γ t₀‖ ≤ 2)
    (hsecond : ∀ t : ℝ, ‖deriv (deriv γ) t‖ ≤ 2)
    (w v : CostaGTPlane) :
    let U := costaActualGTWeightedSourceLocalSolution hHM ε hε α u γ t₀ ρ c
    let jets := costaGTClosedOneSidedJets_of_contDiffOn U
      (costaActualGTWeightedSource_contDiffOn hHM ε hε α u γ t₀ ρ δ c
        hρ hδ hρeq hδsmall hclosed hinterior)
    ∀ p ∈ costaGTOuterHalfSquare,
      ‖jets.hessian p ![w, v]‖ ≤
        ((144 / Real.pi ^ 2) + (128 / Real.pi)) * ρ ^ 2 * ‖u‖ * ‖w‖ * ‖v‖ := by
  let ψ : CostaGTPlane → ℂ := costaGTPhysicalArticleMap γ t₀ ε ρ c
  let U : CostaGTPlane → ℝ :=
    costaActualGTWeightedSourceLocalSolution hHM ε hε α u γ t₀ ρ c
  let D : ℂ → ℂ →L[ℝ] ℝ := openLiftReading (costaPhysicalHoleClosedLift ε)
    (costaPhysicalHoleClosedReading ε) u.val.2.1
  let H : ℂ → ℂ →L[ℝ] (ℂ →L[ℝ] ℝ) :=
    openLiftReading (costaPhysicalHoleClosedLift ε)
      (costaPhysicalHoleClosedReading ε)
      (scaledLocalHolderToContinuous α (costaPhysicalHoleWeight hHM ε)
        (costaPhysicalHoleWeight_pos hHM ε hε) u.val.2.2)
  let jets : CostaGTClosedOneSidedJets U :=
    costaGTClosedOneSidedJets_of_contDiffOn U
      (costaActualGTWeightedSource_contDiffOn hHM ε hε α u γ t₀ ρ δ c
        hρ hδ hρeq hδsmall hclosed hinterior)
  have hρle : ρ ≤ 1 / 8 := by
    rw [hρeq]
    nlinarith [hδsmall]
  have hsourceNorm := (weightedOpenC2Graph_norm_iff α
    (costaPhysicalHoleWeight hHM ε) (costaPhysicalHoleWeight_pos hHM ε hε)
    (costaPhysicalHoleInteriorLift ε) (costaPhysicalHoleInteriorReading ε)
    u ‖u‖ (norm_nonneg u)).mp le_rfl
  have hψclosed (p : CostaGTPlane) (hp : p ∈ costaGTOuterHalfSquare) :
      ψ p ∈ costaPhysicalHoleClosedLift ε :=
    costaGTPhysicalArticleMap_mem_closedLift ε ρ δ hρ hδ hρeq hδsmall
      γ t₀ c hclosed p hp
  have hHnorm (p : CostaGTPlane) (hp : p ∈ costaGTOuterHalfSquare) :
      ‖H (ψ p)‖ ≤ ‖u‖ / ε := by
    let zc : costaPhysicalHoleClosedLift ε := ⟨ψ p, hψclosed p hp⟩
    have hweighted := hsourceNorm.2.2.1
      (costaPhysicalHoleClosedReading ε zc)
    have hweight := costaPhysicalHoleWeight_lower_bound hHM ε hεscale
      (costaPhysicalHoleClosedReading ε zc)
    have hread : H (ψ p) = scaledLocalHolderToContinuous α
        (costaPhysicalHoleWeight hHM ε)
        (costaPhysicalHoleWeight_pos hHM ε hε) u.val.2.2
        (costaPhysicalHoleClosedReading ε zc) := by
      change openLiftReading (costaPhysicalHoleClosedLift ε)
        (costaPhysicalHoleClosedReading ε)
        (scaledLocalHolderToContinuous α (costaPhysicalHoleWeight hHM ε)
          (costaPhysicalHoleWeight_pos hHM ε hε) u.val.2.2) (ψ p) = _
      exact openLiftReading_mem _ _ _ zc
    have hreadNorm := congrArg norm hread
    rw [← hreadNorm] at hweighted
    rw [le_div_iff₀ hε]
    calc
      ‖H (ψ p)‖ * ε = ε * ‖H (ψ p)‖ := by ring
      _ ≤ costaPhysicalHoleWeight hHM ε
          (costaPhysicalHoleClosedReading ε zc) * ‖H (ψ p)‖ :=
        mul_le_mul_of_nonneg_right hweight (norm_nonneg (H (ψ p)))
      _ ≤ ‖u‖ := hweighted
  have hψnorm (p : CostaGTPlane) (hp : p ∈ costaGTOuterHalfSquare) :
      ‖fderiv ℝ ψ p‖ ≤ 12 * ε * ρ / Real.pi := by
    exact costaGTPhysicalArticleMap_fderiv_norm_le ε hε ρ hρ hρle
      γ hγ t₀ c hspeed hspeedUpper hsecond p hp
  have hdirection (p : CostaGTPlane) (hp : p ∈ costaGTOuterHalfSquare)
      (a b : CostaGTPlane) :
      ‖H (ψ p) (fderiv ℝ ψ p a) (fderiv ℝ ψ p b)‖ ≤
        (‖u‖ / ε) * ‖fderiv ℝ ψ p a‖ * ‖fderiv ℝ ψ p b‖ := by
    calc
      _ ≤ ‖H (ψ p) (fderiv ℝ ψ p a)‖ * ‖fderiv ℝ ψ p b‖ :=
        (H (ψ p) (fderiv ℝ ψ p a)).le_opNorm _
      _ ≤ (‖H (ψ p)‖ * ‖fderiv ℝ ψ p a‖) *
          ‖fderiv ℝ ψ p b‖ := by
        gcongr
        exact (H (ψ p)).le_opNorm _
      _ ≤ ((‖u‖ / ε) * ‖fderiv ℝ ψ p a‖) *
          ‖fderiv ℝ ψ p b‖ := by
        gcongr
        exact hHnorm p hp
  have hderiv (p : CostaGTPlane) (hp : p ∈ costaGTOuterHalfSquare)
      (a : CostaGTPlane) :
      ‖fderiv ℝ ψ p a‖ ≤ (12 * ε * ρ / Real.pi) * ‖a‖ := by
    calc
      ‖fderiv ℝ ψ p a‖ ≤ ‖fderiv ℝ ψ p‖ * ‖a‖ :=
        (fderiv ℝ ψ p).le_opNorm _
      _ ≤ (12 * ε * ρ / Real.pi) * ‖a‖ :=
        mul_le_mul_of_nonneg_right (hψnorm p hp) (norm_nonneg _)
  have hprincipal (p : CostaGTPlane) (hp : p ∈ costaGTOuterHalfSquare) :
      ‖(ε⁻¹ : ℝ) * H (ψ p) (fderiv ℝ ψ p w) (fderiv ℝ ψ p v)‖ ≤
        (144 / Real.pi ^ 2) * ρ ^ 2 * ‖u‖ * ‖w‖ * ‖v‖ := by
    have hraw := hdirection p hp w v
    have hchart :
        ‖H (ψ p) (fderiv ℝ ψ p w) (fderiv ℝ ψ p v)‖ ≤
          (‖u‖ / ε) * ((12 * ε * ρ / Real.pi) * ‖w‖) *
            ((12 * ε * ρ / Real.pi) * ‖v‖) := by
      calc
        _ ≤ (‖u‖ / ε) *
            ‖fderiv ℝ ψ p w‖ *
            ‖fderiv ℝ ψ p v‖ := hraw
        _ ≤ (‖u‖ / ε) * ((12 * ε * ρ / Real.pi) * ‖w‖) *
            ((12 * ε * ρ / Real.pi) * ‖v‖) := by
          gcongr
          · exact hderiv p hp w
          · exact hderiv p hp v
    calc
      _ = ‖(ε⁻¹ : ℝ)‖ *
          ‖H (ψ p) (fderiv ℝ ψ p w) (fderiv ℝ ψ p v)‖ := norm_mul _ _
      _ = ε⁻¹ *
          ‖H (ψ p) (fderiv ℝ ψ p w) (fderiv ℝ ψ p v)‖ := by
        rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hε)]
      _ ≤ ε⁻¹ * ((‖u‖ / ε) *
          ((12 * ε * ρ / Real.pi) * ‖w‖) *
          ((12 * ε * ρ / Real.pi) * ‖v‖)) :=
        mul_le_mul_of_nonneg_left hchart (by positivity)
      _ = (144 / Real.pi ^ 2) * ρ ^ 2 * ‖u‖ * ‖w‖ * ‖v‖ := by
        field_simp [ne_of_gt hε, Real.pi_ne_zero]
        ring
  have hacceleration (p : CostaGTPlane) (hp : p ∈ costaGTOuterHalfSquare) :
      ‖(ε⁻¹ : ℝ) * D (ψ p)
          (iteratedFDeriv ℝ 2 ψ p ![w, v])‖ ≤
        (128 / Real.pi) * ρ ^ 2 * ‖u‖ * ‖w‖ * ‖v‖ := by
    rw [Real.norm_eq_abs]
    exact costaActualGTWeightedSource_chartAcceleration_term_norm_le
      hHM ε hε α u γ hγ t₀ ρ δ c hρ hδ hρeq hδsmall hclosed
      hspeed hspeedUpper hsecond p hp w v
  have hchain := costaActualGTWeightedSourceLocalSolution_closed_hessian_eq_physicalChart_chain_rule
    hHM ε hε α u γ t₀ ρ δ c hρ hδ hρeq hδsmall hclosed hinterior
    (v := v) (w := w)
  change ∀ p ∈ costaGTOuterHalfSquare,
      ‖jets.hessian p ![w, v]‖ ≤ _
  intro p hp
  rw [hchain p hp]
  calc
    _ = ‖(ε⁻¹ : ℝ) * H (ψ p) (fderiv ℝ ψ p w) (fderiv ℝ ψ p v) +
        (ε⁻¹ : ℝ) * D (ψ p) (iteratedFDeriv ℝ 2 ψ p ![w, v])‖ := by
          congr 1
          ring
    _ ≤ ‖(ε⁻¹ : ℝ) * H (ψ p) (fderiv ℝ ψ p w) (fderiv ℝ ψ p v)‖ +
        ‖(ε⁻¹ : ℝ) * D (ψ p) (iteratedFDeriv ℝ 2 ψ p ![w, v])‖ := norm_add_le _ _
    _ ≤ (144 / Real.pi ^ 2) * ρ ^ 2 * ‖u‖ * ‖w‖ * ‖v‖ +
        (128 / Real.pi) * ρ ^ 2 * ‖u‖ * ‖w‖ * ‖v‖ :=
      add_le_add (hprincipal p hp) (hacceleration p hp)
    _ = ((144 / Real.pi ^ 2) + (128 / Real.pi)) * ρ ^ 2 * ‖u‖ * ‖w‖ * ‖v‖ := by ring

/-- Operator-norm version of the closed-square one-sided Hessian bound. -/
theorem costaActualGTWeightedSource_closed_hessian_norm_le
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (hεscale : ε < costaArticleScaleRadius hHM)
    (α : ℝ≥0) (u : CostaPhysicalHoleWeightedSource hHM ε hε α)
    (γ : ℝ → ℂ) (hγ : ContDiff ℝ ∞ γ) (t₀ ρ δ : ℝ)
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
    (hspeed : (1 / 2 : ℝ) ≤ ‖deriv γ t₀‖)
    (hspeedUpper : ‖deriv γ t₀‖ ≤ 2)
    (hsecond : ∀ t : ℝ, ‖deriv (deriv γ) t‖ ≤ 2) :
    let U := costaActualGTWeightedSourceLocalSolution hHM ε hε α u γ t₀ ρ c
    let jets := costaGTClosedOneSidedJets_of_contDiffOn U
      (costaActualGTWeightedSource_contDiffOn hHM ε hε α u γ t₀ ρ δ c
        hρ hδ hρeq hδsmall hclosed hinterior)
    ∀ p ∈ costaGTOuterHalfSquare,
      ‖jets.hessian p‖ ≤
        ((144 / Real.pi ^ 2) + (128 / Real.pi)) * ρ ^ 2 * ‖u‖ := by
  let ψ : CostaGTPlane → ℂ := costaGTPhysicalArticleMap γ t₀ ε ρ c
  let U : CostaGTPlane → ℝ :=
    costaActualGTWeightedSourceLocalSolution hHM ε hε α u γ t₀ ρ c
  let jets : CostaGTClosedOneSidedJets U :=
    costaGTClosedOneSidedJets_of_contDiffOn U
      (costaActualGTWeightedSource_contDiffOn hHM ε hε α u γ t₀ ρ δ c
        hρ hδ hρeq hδsmall hclosed hinterior)
  have hdirectional := costaActualGTWeightedSource_closed_hessian_directional_norm_le
    hHM ε hε hεscale α u γ hγ t₀ ρ δ c hρ hδ hρeq hδsmall hclosed hinterior
    hspeed hspeedUpper hsecond
  change ∀ p ∈ costaGTOuterHalfSquare,
      ‖jets.hessian p‖ ≤ _
  intro p hp
  apply ContinuousMultilinearMap.opNorm_le_bound (by positivity)
  intro m
  have hm : ![m 0, m 1] = m := by
    funext i
    fin_cases i <;> rfl
  rw [← hm]
  simpa [Fin.prod_univ_two, mul_assoc] using hdirectional (m 0) (m 1) p hp

theorem costaGTArticleFrame_lower_bound
    (v : ℝ) (u n : ℂ) (hu : ‖u‖ = 1) (hn : ‖n‖ = 1)
    (horth : inner ℝ u n = 0) (hv : (1 / 2 : ℝ) ≤ v)
    (z : ℝ × ℝ) :
    (1 / 2 : ℝ) * ‖z‖ ≤
      ‖costaArticleGraphFrameLinearMap v u n z‖ := by
  let F := costaArticleGraphFrameLinearMap v u n
  have huu : inner ℝ u u = 1 := by
    rw [real_inner_self_eq_norm_sq, hu]
    norm_num
  have hnn : inner ℝ n n = 1 := by
    rw [real_inner_self_eq_norm_sq, hn]
    norm_num
  have horth' : inner ℝ n u = 0 := by
    rw [real_inner_comm]
    exact horth
  have hfirst : inner ℝ u (F z) = v * z.1 := by
    rw [costaArticleGraphFrameLinearMap_apply, inner_add_right,
      real_inner_smul_right, real_inner_smul_right, huu, horth]
    ring
  have hsecond : inner ℝ n (F z) = v * z.2 := by
    rw [costaArticleGraphFrameLinearMap_apply, inner_add_right,
      real_inner_smul_right, real_inner_smul_right, horth', hnn]
    ring
  have hvnonneg : 0 ≤ v := by linarith
  have hb1 : |v * z.1| ≤ ‖F z‖ := by
    calc
      |v * z.1| = |inner ℝ u (F z)| := by rw [hfirst]
      _ ≤ ‖u‖ * ‖F z‖ := abs_real_inner_le_norm u (F z)
      _ = ‖F z‖ := by rw [hu]; norm_num
  have hb2 : |v * z.2| ≤ ‖F z‖ := by
    calc
      |v * z.2| = |inner ℝ n (F z)| := by rw [hsecond]
      _ ≤ ‖n‖ * ‖F z‖ := abs_real_inner_le_norm n (F z)
      _ = ‖F z‖ := by rw [hn]; norm_num
  have hz1 : |z.1| ≤ 2 * ‖F z‖ := by
    rw [abs_mul, abs_of_nonneg hvnonneg] at hb1
    nlinarith [mul_le_mul_of_nonneg_right hv (abs_nonneg z.1)]
  have hz2 : |z.2| ≤ 2 * ‖F z‖ := by
    rw [abs_mul, abs_of_nonneg hvnonneg] at hb2
    nlinarith [mul_le_mul_of_nonneg_right hv (abs_nonneg z.2)]
  have hnorm : ‖z‖ = max |z.1| |z.2| := by
    simp [Prod.norm_def, Real.norm_eq_abs]
  rw [hnorm]
  have hmax := max_le hz1 hz2
  nlinarith

/-- The differential of the actual physical GT chart is uniformly bounded
below on the closed half-square. The estimate comes from the actual graph
shear and tangent-normal frame: the shear loses at most a factor two, the
frame at most a factor two, and the article scale is `epsilon / pi`. -/
theorem costaGTPhysicalArticleMap_fderiv_apply_lower_bound
    (ε : ℝ) (hε : 0 < ε) (ρ : ℝ) (hρ : 0 < ρ) (hρle : ρ ≤ 1 / 8)
    (γ : ℝ → ℂ) (hγ : ContDiff ℝ ∞ γ) (t₀ : ℝ)
    (c : CostaBoundaryProjectionFlatteningChart γ t₀)
    (hspeed : (1 / 2 : ℝ) ≤ ‖deriv γ t₀‖)
    (hsecond : ∀ t : ℝ, ‖deriv (deriv γ) t‖ ≤ 2)
    (p v : CostaGTPlane) (hp : p ∈ costaGTOuterHalfSquare) :
    (ε * ρ / (4 * Real.pi)) * ‖v‖ ≤
      ‖fderiv ℝ (costaGTPhysicalArticleMap γ t₀ ε ρ c) p v‖ := by
  let ψ : CostaGTPlane → ℂ := costaGTPhysicalArticleMap γ t₀ ε ρ c
  let g : ℝ → ℝ := c.graphFunction
  let coords : CostaGTPlane → CostaGTPlane :=
    fun q => (ρ * q.1, ρ * q.2 + g (ρ * q.1))
  let speed : ℝ := ‖deriv γ t₀‖
  let tangent : ℂ := speed⁻¹ • deriv γ t₀
  let normal : ℂ := Complex.I * tangent
  let frame : (ℝ × ℝ) →L[ℝ] ℂ :=
    costaArticleGraphFrameLinearMap speed tangent normal
  let K : CostaGTPlane →L[ℝ] ℂ := (ε / Real.pi) • frame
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
  have hpTarget : ρ * p.1 ∈ c.parameterChart.target :=
    c.target_uniform_radius hpBall
  have hgAt : ContDiffAt ℝ 1 g (ρ * p.1) := by
    have h := c.graph_smooth.contDiffAt
      (c.parameterChart.open_target.mem_nhds hpTarget)
    simpa [g] using h.of_le (by norm_num)
  have hgraphSlope : ‖deriv g (ρ * p.1)‖ ≤ 1 := by
    simpa [g] using c.graph_deriv_norm_le_one γ hγ hsecond t₀ hspeed
      (ρ * p.1) hpBall
  have hfirst : HasFDerivAt (fun q : CostaGTPlane => ρ * q.1)
      ((ρ : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ) p := by
    simpa [smul_eq_mul] using
      (hasFDerivAt_fst : HasFDerivAt Prod.fst
        (ContinuousLinearMap.fst ℝ ℝ ℝ) p).const_mul ρ
  have hsnd : HasFDerivAt (fun q : CostaGTPlane => ρ * q.2)
      ((ρ : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
    simpa [smul_eq_mul] using
      (hasFDerivAt_snd : HasFDerivAt Prod.snd
        (ContinuousLinearMap.snd ℝ ℝ ℝ) p).const_mul ρ
  have hgcomp : HasFDerivAt (fun q : CostaGTPlane => g (ρ * q.1))
      ((fderiv ℝ g (ρ * p.1)).comp
        ((ρ : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ)) p := by
    exact (hgAt.differentiableAt (by norm_num)).hasFDerivAt.comp p hfirst
  have hcoords : HasFDerivAt coords
      (((ρ : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
        ((ρ : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ +
          (fderiv ℝ g (ρ * p.1)).comp
            ((ρ : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ))) p := by
    dsimp [coords]
    exact hfirst.prodMk (hsnd.add hgcomp)
  have hA : HasFDerivAt
      (costaArticleGraphAffineMap γ t₀ (ε / Real.pi) omega) K (coords p) := by
    change HasFDerivAt
      ((fun _ : CostaGTPlane => omega + (ε / Real.pi) • γ t₀) +
        (K : CostaGTPlane → ℂ)) K (coords p)
    simpa [zero_add] using (hasFDerivAt_const (𝕜 := ℝ)
      (omega + (ε / Real.pi) • γ t₀) (coords p)).add K.hasFDerivAt
  have hcomp := hA.comp p hcoords
  have hψeq : ψ = fun q =>
      costaArticleGraphAffineMap γ t₀ (ε / Real.pi) omega (coords q) := by
    funext q
    rfl
  have hD : fderiv ℝ ψ p =
      K.comp (((ρ : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
        ((ρ : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ +
          (fderiv ℝ g (ρ * p.1)).comp
            ((ρ : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ))) := by
    rw [hψeq]
    exact hcomp.fderiv
  have hshear (z : CostaGTPlane) :
      (ρ / 2) * ‖z‖ ≤
        ‖(((ρ : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
          ((ρ : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ +
            (fderiv ℝ g (ρ * p.1)).comp
              ((ρ : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ))) z‖ := by
    let M : CostaGTPlane →L[ℝ] CostaGTPlane :=
      ((ρ : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
        ((ρ : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ +
          (fderiv ℝ g (ρ * p.1)).comp
            ((ρ : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ))
    let y := M z
    have hy1 : y.1 = ρ * z.1 := by
      simp [y, M, ContinuousLinearMap.prod_apply, smul_apply, smul_eq_mul]
    have hy2 : y.2 = ρ * z.2 + deriv g (ρ * p.1) * (ρ * z.1) := by
      have hcomp :
          ((fderiv ℝ g (ρ * p.1)).comp
            ((ρ : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ)) z =
              deriv g (ρ * p.1) * (ρ * z.1) := by
        change fderiv ℝ g (ρ * p.1)
          (((ρ : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ) z) = _
        rw [fderiv_real_apply_eq_deriv_mul]
        simp [smul_apply, smul_eq_mul]
      change ((ρ : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ) z +
        ((fderiv ℝ g (ρ * p.1)).comp
          ((ρ : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ)) z = _
      rw [hcomp]
      simp [smul_eq_mul]
    have hfirstCoord : |ρ * z.1| ≤ ‖y‖ := by
      have h := norm_fst_le y
      simpa [Real.norm_eq_abs, hy1] using h
    have hsecondCoord : |y.2| ≤ ‖y‖ := by
      have h := norm_snd_le y
      simpa [Real.norm_eq_abs] using h
    have hzfirst : ρ * |z.1| ≤ ‖y‖ := by
      simpa [abs_mul, abs_of_pos hρ] using hfirstCoord
    have hzsecond : ρ * |z.2| ≤ 2 * ‖y‖ := by
      have hdecomp : ρ * z.2 = y.2 - deriv g (ρ * p.1) * (ρ * z.1) := by
        rw [hy2]
        ring
      have hmul : |deriv g (ρ * p.1) * (ρ * z.1)| ≤ ‖y‖ := by
        calc
          _ = |deriv g (ρ * p.1)| * |ρ * z.1| := abs_mul _ _
          _ ≤ 1 * ‖y‖ := by
            have hderivAbs : |deriv g (ρ * p.1)| ≤ 1 := by
              simpa [Real.norm_eq_abs] using hgraphSlope
            exact mul_le_mul hderivAbs hfirstCoord (abs_nonneg _) (by norm_num)
          _ = ‖y‖ := by ring
      have habs : |ρ * z.2| ≤ |y.2| +
          |deriv g (ρ * p.1) * (ρ * z.1)| := by
        rw [hdecomp]
        exact abs_sub _ _
      have hρabs : |ρ * z.2| = ρ * |z.2| := by
        rw [abs_mul, abs_of_pos hρ]
      rw [hρabs] at habs
      nlinarith [hsecondCoord, hmul]
    have hnorm : ‖z‖ = max |z.1| |z.2| := by
      simp [Prod.norm_def, Real.norm_eq_abs]
    rw [hnorm]
    have hcoord1 : |z.1| ≤ (2 / ρ) * ‖y‖ := by
      calc
        |z.1| = (ρ * |z.1|) * ρ⁻¹ := by field_simp [ne_of_gt hρ]
        _ ≤ ‖y‖ * ρ⁻¹ :=
          mul_le_mul_of_nonneg_right hzfirst (inv_nonneg.mpr hρ.le)
        _ ≤ (2 * ‖y‖) * ρ⁻¹ :=
          mul_le_mul_of_nonneg_right (by nlinarith [norm_nonneg y])
            (inv_nonneg.mpr hρ.le)
        _ = (2 / ρ) * ‖y‖ := by ring
    have hcoord2 : |z.2| ≤ (2 / ρ) * ‖y‖ := by
      calc
        |z.2| = (ρ * |z.2|) * ρ⁻¹ := by field_simp [ne_of_gt hρ]
        _ ≤ (2 * ‖y‖) * ρ⁻¹ :=
          mul_le_mul_of_nonneg_right hzsecond (inv_nonneg.mpr hρ.le)
        _ = (2 / ρ) * ‖y‖ := by ring
    have hmax : max |z.1| |z.2| ≤ (2 / ρ) * ‖y‖ := by
      apply max_le
      · exact hcoord1
      · exact hcoord2
    calc
      ρ / 2 * max |z.1| |z.2| ≤ ρ / 2 * ((2 / ρ) * ‖y‖) :=
        mul_le_mul_of_nonneg_left hmax (by positivity)
      _ = ‖y‖ := by field_simp [ne_of_gt hρ]
  have hu : ‖tangent‖ = 1 := by
    simpa [tangent, speed] using c.tangent_direction_unit
  have hn : ‖normal‖ = 1 := by
    simpa [normal, tangent, speed] using c.normal_direction_unit
  have horth : inner ℝ tangent normal = 0 := by
    simpa [normal, tangent, speed] using c.tangent_normal_orthogonal
  have hframe (z : CostaGTPlane) :
      (1 / 2 : ℝ) * ‖z‖ ≤ ‖frame z‖ := by
    simpa [frame, speed, tangent, normal] using
      costaGTArticleFrame_lower_bound speed tangent normal hu hn horth hspeed z
  have hK (z : CostaGTPlane) :
      (ε / Real.pi) * (1 / 2 : ℝ) * ‖z‖ ≤ ‖K z‖ := by
    have hs : 0 < ε / Real.pi := div_pos hε Real.pi_pos
    calc
      (ε / Real.pi) * (1 / 2 : ℝ) * ‖z‖ =
          (ε / Real.pi) * ((1 / 2 : ℝ) * ‖z‖) := by ring
      _ ≤ (ε / Real.pi) * ‖frame z‖ :=
        mul_le_mul_of_nonneg_left (hframe z) hs.le
      _ = ‖K z‖ := by
        rw [show K z = (ε / Real.pi) • frame z by rfl,
          norm_smul, Real.norm_eq_abs, abs_of_pos hs]
  have hfinal : (ε * ρ / (4 * Real.pi)) * ‖v‖ ≤ ‖K.comp
      (((ρ : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
        ((ρ : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ +
          (fderiv ℝ g (ρ * p.1)).comp
            ((ρ : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ))) v‖ := by
    let M : CostaGTPlane →L[ℝ] CostaGTPlane :=
      ((ρ : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
        ((ρ : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ +
          (fderiv ℝ g (ρ * p.1)).comp
            ((ρ : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ))
    have hm := hK (M v)
    have hs := hshear v
    calc
      (ε * ρ / (4 * Real.pi)) * ‖v‖ =
          (ε / Real.pi) * (1 / 2 : ℝ) * (ρ / 2 * ‖v‖) := by ring
      _ ≤ (ε / Real.pi) * (1 / 2 : ℝ) * ‖M v‖ :=
        mul_le_mul_of_nonneg_left hs (by positivity)
      _ ≤ ‖K (M v)‖ := hm
  change (ε * ρ / (4 * Real.pi)) * ‖v‖ ≤ ‖fderiv ℝ ψ p v‖
  rw [hD]
  simpa [ContinuousLinearMap.comp_apply] using hfinal

/-! Every physical vector has a GT-coordinate preimage under the actual chart
differential, with the inverse-scale estimate dictated by the lower bound. -/
theorem costaGTPhysicalArticleMap_fderiv_preimage_bound
    (ε : ℝ) (hε : 0 < ε) (ρ : ℝ) (hρ : 0 < ρ) (hρle : ρ ≤ 1 / 8)
    (γ : ℝ → ℂ) (hγ : ContDiff ℝ ∞ γ) (t₀ : ℝ)
    (c : CostaBoundaryProjectionFlatteningChart γ t₀)
    (hspeed : (1 / 2 : ℝ) ≤ ‖deriv γ t₀‖)
    (hsecond : ∀ t : ℝ, ‖deriv (deriv γ) t‖ ≤ 2)
    (p : CostaGTPlane) (hp : p ∈ costaGTOuterHalfSquare) (z : ℂ) :
    ∃ v : CostaGTPlane,
      fderiv ℝ (costaGTPhysicalArticleMap γ t₀ ε ρ c) p v = z ∧
        ‖v‖ ≤ (4 * Real.pi / (ε * ρ)) * ‖z‖ := by
  let D : CostaGTPlane →L[ℝ] ℂ :=
    fderiv ℝ (costaGTPhysicalArticleMap γ t₀ ε ρ c) p
  have hDinj : Function.Injective D := by
    intro x y hxy
    have hzero : D (x - y) = 0 := by
      change fderiv ℝ (costaGTPhysicalArticleMap γ t₀ ε ρ c) p (x - y) = 0
      rw [map_sub, hxy, sub_self]
    have hbound := costaGTPhysicalArticleMap_fderiv_apply_lower_bound
      ε hε ρ hρ hρle γ hγ t₀ c hspeed hsecond p (x - y) hp
    rw [hzero, norm_zero] at hbound
    have hfactor : 0 < ε * ρ / (4 * Real.pi) := by positivity
    have hnorm : ‖x - y‖ = 0 := by
      nlinarith [norm_nonneg (x - y)]
    exact sub_eq_zero.mp (norm_eq_zero.mp hnorm)
  have hdim : Module.finrank ℝ CostaGTPlane = Module.finrank ℝ ℂ := by
    simp [CostaGTPlane, Module.finrank_prod, Complex.finrank_real_complex]
  have hDinj' : Function.Injective D.toLinearMap := by
    exact hDinj
  have hDsurj' : Function.Surjective D.toLinearMap :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hDinj'
  obtain ⟨v, hv⟩ := hDsurj' z
  refine ⟨v, hv, ?_⟩
  let c₀ : ℝ := ε * ρ / (4 * Real.pi)
  have hc₀ : 0 < c₀ := by dsimp [c₀]; positivity
  have hlow := costaGTPhysicalArticleMap_fderiv_apply_lower_bound
    ε hε ρ hρ hρle γ hγ t₀ c hspeed hsecond p v hp
  have hv' : fderiv ℝ (costaGTPhysicalArticleMap γ t₀ ε ρ c) p v = z := by
    simpa [D] using hv
  rw [hv'] at hlow
  have hmul : ‖v‖ * c₀ ≤ ‖z‖ := by
    dsimp [c₀]
    nlinarith [hlow]
  have hdiv : ‖v‖ ≤ ‖z‖ / c₀ := (le_div_iff₀ hc₀).2 hmul
  calc
    ‖v‖ ≤ ‖z‖ / c₀ := hdiv
    _ = (4 * Real.pi / (ε * ρ)) * ‖z‖ := by
      dsimp [c₀]
      field_simp [ne_of_gt hε, ne_of_gt hρ]

/-- The derivative of the actual physical article map is a linear
equivalence at every point of the closed GT half-square. Injectivity follows
from its quantitative lower bound; surjectivity follows from the equal real
dimensions and finite dimensionality of the GT plane and the physical plane. -/
noncomputable def costaGTPhysicalArticleMap_fderivEquiv
    (ε : ℝ) (hε : 0 < ε) (ρ : ℝ) (hρ : 0 < ρ) (hρle : ρ ≤ 1 / 8)
    (γ : ℝ → ℂ) (hγ : ContDiff ℝ ∞ γ) (t₀ : ℝ)
    (c : CostaBoundaryProjectionFlatteningChart γ t₀)
    (hspeed : (1 / 2 : ℝ) ≤ ‖deriv γ t₀‖)
    (hsecond : ∀ t : ℝ, ‖deriv (deriv γ) t‖ ≤ 2)
    (p : CostaGTPlane) (hp : p ∈ costaGTOuterHalfSquare) :
    CostaGTPlane ≃L[ℝ] ℂ := by
  let D : CostaGTPlane →L[ℝ] ℂ :=
    fderiv ℝ (costaGTPhysicalArticleMap γ t₀ ε ρ c) p
  have hDinj : Function.Injective D := by
    intro x y hxy
    have hzero : D (x - y) = 0 := by
      change fderiv ℝ (costaGTPhysicalArticleMap γ t₀ ε ρ c) p (x - y) = 0
      rw [map_sub, hxy, sub_self]
    have hbound := costaGTPhysicalArticleMap_fderiv_apply_lower_bound
      ε hε ρ hρ hρle γ hγ t₀ c hspeed hsecond p (x - y) hp
    rw [hzero, norm_zero] at hbound
    have hfactor : 0 < ε * ρ / (4 * Real.pi) := by positivity
    have hnorm : ‖x - y‖ = 0 := by
      nlinarith [hbound, norm_nonneg (x - y)]
    exact sub_eq_zero.mp (norm_eq_zero.mp hnorm)
  have hDsurj : Function.Surjective D := by
    intro z
    obtain ⟨v, hv, _⟩ := costaGTPhysicalArticleMap_fderiv_preimage_bound
      ε hε ρ hρ hρle γ hγ t₀ c hspeed hsecond p hp z
    exact ⟨v, by simpa [D] using hv⟩
  exact ContinuousLinearEquiv.ofBijective D
    (LinearMap.ker_eq_bot.mpr hDinj)
    (LinearMap.range_eq_top.mpr hDsurj)

/-- The inverse differential varies Lipschitz-continuously across the closed
GT half-square. The inverse norm is bounded by the quantitative preimage
estimate, while the forward differential varies with constant
`128/pi * epsilon * rho^2`; the resulting inverse-field constant is
`2048*pi/epsilon`. -/
theorem costaGTPhysicalArticleMap_fderivInverse_lipschitzOnWith
    (ε : ℝ) (hε : 0 < ε) (ρ : ℝ) (hρ : 0 < ρ) (hρle : ρ ≤ 1 / 8)
    (γ : ℝ → ℂ) (hγ : ContDiff ℝ ∞ γ) (t₀ : ℝ)
    (c : CostaBoundaryProjectionFlatteningChart γ t₀)
    (hspeed : (1 / 2 : ℝ) ≤ ‖deriv γ t₀‖)
    (hspeedUpper : ‖deriv γ t₀‖ ≤ 2)
    (hsecond : ∀ t : ℝ, ‖deriv (deriv γ) t‖ ≤ 2) :
    ∃ B : CostaGTPlane → ℂ →L[ℝ] CostaGTPlane,
      (∀ (p : CostaGTPlane) (hp : p ∈ costaGTOuterHalfSquare),
        B p = (costaGTPhysicalArticleMap_fderivEquiv
          ε hε ρ hρ hρle γ hγ t₀ c hspeed hsecond p hp).symm.toContinuousLinearMap) ∧
      LipschitzOnWith (Real.toNNReal (2048 * Real.pi / ε)) B
        costaGTOuterHalfSquare := by
  classical
  let D : CostaGTPlane → CostaGTPlane →L[ℝ] ℂ := fun p =>
    fderiv ℝ (costaGTPhysicalArticleMap γ t₀ ε ρ c) p
  let M : ℝ := 4 * Real.pi / (ε * ρ)
  let L : ℝ := (128 / Real.pi) * ε * ρ ^ 2
  let K : ℝ := 2048 * Real.pi / ε
  let E : (p : CostaGTPlane) → p ∈ costaGTOuterHalfSquare →
      CostaGTPlane ≃L[ℝ] ℂ := fun p hp =>
    costaGTPhysicalArticleMap_fderivEquiv
      ε hε ρ hρ hρle γ hγ t₀ c hspeed hsecond p hp
  let B : CostaGTPlane → ℂ →L[ℝ] CostaGTPlane := fun p =>
    if hp : p ∈ costaGTOuterHalfSquare then
      (E p hp).symm.toContinuousLinearMap
    else 0
  have hM : 0 < M := by dsimp [M]; positivity
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hML : M ^ 2 * L = K := by
    dsimp [M, L, K]
    field_simp [ne_of_gt hε, ne_of_gt hρ, ne_of_gt Real.pi_pos]
    ring
  have hDlip := costaGTPhysicalArticleMap_fderiv_lipschitzOnWith
    ε hε ρ hρ hρle γ hγ t₀ c hspeed hspeedUpper hsecond
  have hEleft (p : CostaGTPlane) (hp : p ∈ costaGTOuterHalfSquare)
      (z : ℂ) : D p ((E p hp).symm.toContinuousLinearMap z) = z := by
    change (E p hp) ((E p hp).symm z) = z
    exact (E p hp).apply_symm_apply z
  have hEright (p : CostaGTPlane) (hp : p ∈ costaGTOuterHalfSquare)
      (x : CostaGTPlane) :
      (E p hp).symm.toContinuousLinearMap (D p x) = x := by
    change (E p hp).symm ((E p hp) x) = x
    exact (E p hp).symm_apply_apply x
  have hBinvBound (p : CostaGTPlane) (hp : p ∈ costaGTOuterHalfSquare) :
      ‖(E p hp).symm.toContinuousLinearMap‖ ≤ M := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro z
    obtain ⟨v, hv, hvNorm⟩ := costaGTPhysicalArticleMap_fderiv_preimage_bound
      ε hε ρ hρ hρle γ hγ t₀ c hspeed hsecond p hp z
    have hvEq : (E p hp).symm z = v := by
      calc
        (E p hp).symm z = (E p hp).symm (D p v) := by rw [hv]
        _ = v := hEright p hp v
    calc
      ‖(E p hp).symm.toContinuousLinearMap z‖ = ‖v‖ := by
        change ‖(E p hp).symm z‖ = ‖v‖
        rw [hvEq]
      _ ≤ M * ‖z‖ := by simpa [M] using hvNorm
  have hBspec (p : CostaGTPlane) (hp : p ∈ costaGTOuterHalfSquare) :
      B p = (E p hp).symm.toContinuousLinearMap := by
    simp [B, hp]
  have hDdiff (p : CostaGTPlane) (hp : p ∈ costaGTOuterHalfSquare)
      (q : CostaGTPlane) (hq : q ∈ costaGTOuterHalfSquare) :
      ‖D q - D p‖ ≤ L * dist p q := by
    calc
      ‖D q - D p‖ = dist (D q) (D p) := by rw [dist_eq_norm]
      _ = dist (D p) (D q) := dist_comm _ _
      _ ≤ (Real.toNNReal L : ℝ) * dist p q := hDlip.dist_le_mul p hp q hq
      _ = L * dist p q := by rw [Real.coe_toNNReal L hL]
  have hInvDifference (p : CostaGTPlane) (hp : p ∈ costaGTOuterHalfSquare)
      (q : CostaGTPlane) (hq : q ∈ costaGTOuterHalfSquare) :
      (E p hp).symm.toContinuousLinearMap - (E q hq).symm.toContinuousLinearMap =
    (E p hp).symm.toContinuousLinearMap.comp
          ((D q - D p).comp ((E q hq).symm.toContinuousLinearMap)) := by
    apply ContinuousLinearMap.ext
    intro z
    change (E p hp).symm.toContinuousLinearMap z -
        (E q hq).symm.toContinuousLinearMap z =
      (E p hp).symm.toContinuousLinearMap
        ((D q - D p) ((E q hq).symm.toContinuousLinearMap z))
    calc
      _ = (E p hp).symm.toContinuousLinearMap
            (D q ((E q hq).symm.toContinuousLinearMap z)) -
          (E p hp).symm.toContinuousLinearMap
            (D p ((E q hq).symm.toContinuousLinearMap z)) := by
              rw [hEleft q hq z, hEright p hp]
      _ = (E p hp).symm.toContinuousLinearMap
            ((D q - D p) ((E q hq).symm.toContinuousLinearMap z)) := by
              rw [← map_sub]
              rfl
  have hLip : LipschitzOnWith (Real.toNNReal K) B costaGTOuterHalfSquare := by
    apply LipschitzOnWith.of_dist_le_mul
    intro p hp q hq
    rw [hBspec p hp, hBspec q hq]
    calc
      dist ((E p hp).symm.toContinuousLinearMap)
          ((E q hq).symm.toContinuousLinearMap) =
        ‖(E p hp).symm.toContinuousLinearMap -
          (E q hq).symm.toContinuousLinearMap‖ := dist_eq_norm _ _
      _ = ‖(E p hp).symm.toContinuousLinearMap.comp
          ((D q - D p).comp ((E q hq).symm.toContinuousLinearMap))‖ := by
            rw [hInvDifference p hp q hq]
      _ ≤ ‖(E p hp).symm.toContinuousLinearMap‖ *
          (‖D q - D p‖ * ‖(E q hq).symm.toContinuousLinearMap‖) := by
        calc
          _ ≤ ‖(E p hp).symm.toContinuousLinearMap‖ *
              ‖(D q - D p).comp ((E q hq).symm.toContinuousLinearMap)‖ :=
                ContinuousLinearMap.opNorm_comp_le _ _
          _ ≤ ‖(E p hp).symm.toContinuousLinearMap‖ *
              (‖D q - D p‖ * ‖(E q hq).symm.toContinuousLinearMap‖) :=
                mul_le_mul_of_nonneg_left
                  (ContinuousLinearMap.opNorm_comp_le _ _)
                  (norm_nonneg _)
      _ ≤ M * (L * dist p q * M) := by
        calc
          _ ≤ M * (‖D q - D p‖ * M) := by
            exact mul_le_mul (hBinvBound p hp)
              (mul_le_mul_of_nonneg_left (hBinvBound q hq)
                (norm_nonneg (D q - D p))) (by positivity) (by positivity)
          _ ≤ M * (L * dist p q * M) := by
            gcongr
            exact hDdiff p hp q hq
      _ = (M ^ 2 * L) * dist p q := by ring
      _ = K * dist p q := by rw [hML]
      _ = (Real.toNNReal K : ℝ) * dist p q := by
        rw [Real.coe_toNNReal K hK]
  refine ⟨B, ?_, hLip⟩
  intro p hp
  exact hBspec p hp

/-- The second derivative field of the actual physical GT chart inherits a
uniform Hölder modulus from the actual tangent-normal graph. The estimate
keeps the article scale, GT radius, and the graph's third-derivative bound
explicit; it is the modulus needed for the chart-acceleration term in the
physical Hessian chain rule. -/
theorem costaGTPhysicalArticleMap_iteratedFDeriv_two_holderOnWith
    (ε : ℝ) (hε : 0 < ε) (ρ : ℝ) (hρ : 0 < ρ) (hρle : ρ ≤ 1 / 8)
    (γ : ℝ → ℂ) (hγ : ContDiff ℝ ∞ γ) (t₀ : ℝ)
    (c : CostaBoundaryProjectionFlatteningChart γ t₀)
    (hspeed : (1 / 2 : ℝ) ≤ ‖deriv γ t₀‖)
    (hspeedUpper : ‖deriv γ t₀‖ ≤ 2)
    (hsecond : ∀ t : ℝ, ‖deriv (deriv γ) t‖ ≤ 2)
    (M : ℝ≥0) (hthird : ∀ t : ℝ, ‖iteratedDeriv 3 γ t‖ ≤ (M : ℝ))
    (α : ℝ≥0) (hα : α ≤ 1) :
    HolderOnWith
      (Real.toNNReal ((4 / Real.pi) * ε) * (32 * M + 4608) *
        (Real.toNNReal ρ) ^ 2 * (Real.toNNReal ρ) ^ (α : ℝ))
      α (fun p : CostaGTPlane =>
        iteratedFDeriv ℝ 2 (costaGTPhysicalArticleMap γ t₀ ε ρ c) p)
      costaGTOuterHalfSquare := by
  let g : ℝ → ℝ := c.graphFunction
  let U : CostaGTPlane → CostaGTPlane := costaBoundaryProjectionUnflattening g
  let R : CostaGTPlane →L[ℝ] CostaGTPlane := ρ • ContinuousLinearMap.id ℝ CostaGTPlane
  let V : Set CostaGTPlane := (fun z : CostaGTPlane => z.1) ⁻¹' c.parameterChart.target
  let S : Set CostaGTPlane := R ⁻¹' V
  let L : CostaGTPlane → CostaGTPlane := U ∘ R
  let speed : ℝ := ‖deriv γ t₀‖
  let tangent : ℂ := speed⁻¹ • deriv γ t₀
  let normal : ℂ := Complex.I * tangent
  let K : CostaGTPlane →L[ℝ] ℂ :=
    (ε / Real.pi) • costaArticleGraphFrameLinearMap speed tangent normal
  let base : ℂ := omega + (ε / Real.pi) • γ t₀
  let Cgraph : ℝ≥0 := 32 * M + 4608
  have hVopen : IsOpen V := by
    apply c.parameterChart.open_target.preimage
    fun_prop
  have hSopen : IsOpen S := hVopen.preimage R.continuous
  have hU : ContDiffOn ℝ 2 U V := by
    intro z hz
    have hgAt : ContDiffAt ℝ 2 g z.1 := by
      apply (c.graph_smooth.of_le (by norm_num : (2 : ℕ∞ω) ≤ ∞)).contDiffAt
      exact c.parameterChart.open_target.mem_nhds hz
    have hfst : ContDiffAt ℝ 2 (fun z : CostaGTPlane => z.1) z := contDiffAt_fst
    have hsnd : ContDiffAt ℝ 2 (fun z : CostaGTPlane => z.2) z := contDiffAt_snd
    have hAt : ContDiffAt ℝ 2 (fun z : CostaGTPlane => (z.1, z.2 + g z.1)) z :=
      hfst.prodMk (hsnd.add (hgAt.comp z hfst))
    change ContDiffAt ℝ 2 U z at hAt
    exact hAt.contDiffWithinAt
  have hRnorm : ‖R‖ = ρ := by
    dsimp [R]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hρ]
    simp
  have hRlip : LipschitzWith (Real.toNNReal ρ) R := by
    apply ContinuousLinearMap.lipschitzWith_of_opNorm_le
    rw [hRnorm, Real.coe_toNNReal ρ hρ.le]
  have hKnorm : ‖K‖ ≤ (4 / Real.pi) * ε := by
    have hframe := costaArticleGraphAffineMap_linear_norm_le_of_speed
      γ t₀ ε hε (by positivity : 0 < ‖deriv γ t₀‖)
      (by simpa [speed] using hspeedUpper)
    have hnormal : Complex.I * ((‖deriv γ t₀‖)⁻¹ • deriv γ t₀) =
        (‖deriv γ t₀‖)⁻¹ • (Complex.I * deriv γ t₀) := by
      rw [Complex.real_smul, Complex.real_smul]
      ring
    rw [hnormal] at hframe
    simpa [K, speed, tangent, normal] using hframe
  have hgraphHolder : HolderOnWith Cgraph α
      (fun x : ℝ => iteratedDeriv 2 g x) (Metric.closedBall 0 (1 / 32 : ℝ)) := by
    exact c.graph_second_deriv_holderOn γ hγ hsecond M hthird t₀ hspeed α hα
  have hgraphNegHolder : HolderOnWith Cgraph α
      (fun x : ℝ => iteratedDeriv 2 (-g) x) (Metric.closedBall 0 (1 / 32 : ℝ)) := by
    intro x hx y hy
    simpa [iteratedDeriv_neg] using hgraphHolder x hx y hy
  have hshearHolder : HolderOnWith Cgraph α
      (fun z : CostaGTPlane => iteratedFDeriv ℝ 2 U z)
      (Metric.closedBall 0 (1 / 32 : ℝ) ×ˢ (Set.univ : Set ℝ)) := by
    have hnegSmooth : ContDiffOn ℝ 2 (-g) c.parameterChart.target :=
      (c.graph_smooth.of_le (by norm_num : (2 : ℕ∞ω) ≤ ∞)).neg
    have h := costaBoundaryProjectionFlattening_iteratedFDeriv_two_holderOn
      c.parameterChart.open_target (-g) hnegSmooth c.target_uniform_radius
      Cgraph α hgraphNegHolder
    have hUeq : U = costaBoundaryProjectionFlattening (-g) := by
      funext z
      ext <;> simp [U, costaBoundaryProjectionUnflattening,
        costaBoundaryProjectionFlattening]
    rw [hUeq]
    exact h
  have hUAt (p : CostaGTPlane) (hp : p ∈ S) :
      ContDiffAt ℝ 2 U (R p) := by
    apply hU.contDiffAt (hVopen.mem_nhds hp)
  have hL : ContDiffOn ℝ 2 L S := hU.comp_continuousLinearMap R
  have hLAt (p : CostaGTPlane) (hp : p ∈ S) : ContDiffAt ℝ 2 L p := by
    apply hL.contDiffAt (hSopen.mem_nhds hp)
  have hRpoint (p : CostaGTPlane) (hp : p ∈ costaGTOuterHalfSquare) :
      R p ∈ Metric.closedBall 0 (1 / 32 : ℝ) ×ˢ (Set.univ : Set ℝ) := by
    have hpX : |p.1| ≤ 1 / 32 := abs_le.mpr hp.1
    have hpScaled : |ρ * p.1| ≤ 1 / 32 := by
      rw [abs_mul, abs_of_pos hρ]
      calc
        ρ * |p.1| ≤ (1 / 8) * (1 / 32) :=
          mul_le_mul hρle hpX (by norm_num) (by norm_num)
        _ ≤ 1 / 32 := by norm_num
    have hpBall : ρ * p.1 ∈ Metric.closedBall 0 (1 / 32 : ℝ) := by
      simpa [Metric.mem_closedBall, dist_eq_norm, Real.norm_eq_abs] using hpScaled
    change (R p).1 ∈ Metric.closedBall 0 (1 / 32 : ℝ) ∧ (R p).2 ∈ Set.univ
    exact ⟨by simpa [R] using hpBall, Set.mem_univ _⟩
  have hpS (p : CostaGTPlane) (hp : p ∈ costaGTOuterHalfSquare) : p ∈ S := by
    change R p ∈ V
    change (R p).1 ∈ c.parameterChart.target
    exact c.target_uniform_radius (hRpoint p hp).1
  have hshearScaled : HolderOnWith (Cgraph * (Real.toNNReal ρ) ^ (α : ℝ)) α
      (fun p : CostaGTPlane => iteratedFDeriv ℝ 2 U (R p))
      costaGTOuterHalfSquare := by
    simpa [Function.comp_def, mul_assoc, NNReal.rpow_one] using
      hshearHolder.comp (hRlip.holderWith.holderOnWith costaGTOuterHalfSquare)
        (by intro p hp; exact hRpoint p hp)
  have hLformula (p : CostaGTPlane) (hp : p ∈ S) :
      iteratedFDeriv ℝ 2 L p =
        (iteratedFDeriv ℝ 2 U (R p)).compContinuousLinearMap (fun _ => R) := by
    have hcompWithin := R.iteratedFDerivWithin_comp_right hU
      hVopen.uniqueDiffOn hSopen.uniqueDiffOn hp (i := 2) (by norm_num)
    calc
      iteratedFDeriv ℝ 2 L p = iteratedFDerivWithin ℝ 2 L S p :=
        (iteratedFDerivWithin_eq_iteratedFDeriv hSopen.uniqueDiffOn
          (hLAt p hp) hp).symm
      _ = (iteratedFDerivWithin ℝ 2 U V (R p)).compContinuousLinearMap
          (fun _ => R) := hcompWithin
      _ = _ := by
        rw [iteratedFDerivWithin_eq_iteratedFDeriv hVopen.uniqueDiffOn
          (hUAt p hp) hp]
  have hQformula (p : CostaGTPlane) (hp : p ∈ S) :
      iteratedFDeriv ℝ 2 (fun z : CostaGTPlane => base + K (L z)) p =
        K.compContinuousMultilinearMap
          ((iteratedFDeriv ℝ 2 U (R p)).compContinuousLinearMap (fun _ => R)) := by
    have hKLAt : ContDiffAt ℝ 2 (fun z : CostaGTPlane => K (L z)) p := by
      exact K.contDiff.contDiffAt.comp p (hLAt p hp)
    have hconstAt : ContDiffAt ℝ 2 (fun _ : CostaGTPlane => base) p := contDiffAt_const
    have hadd := iteratedFDeriv_add_apply (i := 2) hconstAt hKLAt
    have hKcomp := K.iteratedFDeriv_comp_left (f := L) (x := p)
      (hLAt p hp) (i := 2) (by norm_num)
    have hKcomp' : iteratedFDeriv ℝ 2 (fun z : CostaGTPlane => K (L z)) p =
        K.compContinuousMultilinearMap (iteratedFDeriv ℝ 2 L p) := by
      simpa [Function.comp_def] using hKcomp
    calc
      iteratedFDeriv ℝ 2 (fun z : CostaGTPlane => base + K (L z)) p =
          iteratedFDeriv ℝ 2 (fun _ : CostaGTPlane => base) p +
            iteratedFDeriv ℝ 2 (fun z : CostaGTPlane => K (L z)) p := by
              change iteratedFDeriv ℝ 2
                ((fun _ : CostaGTPlane => base) + fun z => K (L z)) p = _
              exact hadd
      _ = K.compContinuousMultilinearMap
          ((iteratedFDeriv ℝ 2 U (R p)).compContinuousLinearMap (fun _ => R)) := by
            simp only [iteratedFDeriv_const_of_ne (by norm_num : 2 ≠ 0), hKcomp']
            rw [hLformula p hp]
            simp
  have hψeq : costaGTPhysicalArticleMap γ t₀ ε ρ c =
      fun z : CostaGTPlane => base + K (L z) := by
    funext z
    simp [base, K, L, U, R, g, costaGTPhysicalArticleMap,
      costaArticleGraphAffineMap, costaBoundaryProjectionUnflattening,
      costaArticleGraphFrameLinearMap, Complex.ofReal_inv]
    dsimp [speed, tangent, normal]
    rw [← Complex.ofReal_inv]
  let precomp :
      ContinuousMultilinearMap ℝ (fun _ : Fin 2 => CostaGTPlane) CostaGTPlane →
        ContinuousMultilinearMap ℝ (fun _ : Fin 2 => CostaGTPlane) CostaGTPlane :=
    fun H => H.compContinuousLinearMap (fun _ => R)
  let precompLinear :
      (ContinuousMultilinearMap ℝ (fun _ : Fin 2 => CostaGTPlane) CostaGTPlane) →L[ℝ]
        ContinuousMultilinearMap ℝ (fun _ : Fin 2 => CostaGTPlane) CostaGTPlane :=
    ContinuousMultilinearMap.compContinuousLinearMapContinuousMultilinear ℝ
      (fun _ : Fin 2 => CostaGTPlane) (fun _ : Fin 2 => CostaGTPlane) CostaGTPlane
      (fun _ => R)
  have hprecompLinear_apply (H :
      ContinuousMultilinearMap ℝ (fun _ : Fin 2 => CostaGTPlane) CostaGTPlane) :
      precompLinear H = precomp H := by
    rfl
  have hprecomp : LipschitzWith ((Real.toNNReal ρ) ^ 2) precomp := by
    apply LipschitzWith.of_dist_le_mul
    intro H₁ H₂
    rw [dist_eq_norm, dist_eq_norm]
    have hsub : precomp H₁ - precomp H₂ =
        (H₁ - H₂).compContinuousLinearMap (fun _ => R) := by
      calc
        precomp H₁ - precomp H₂ = precompLinear H₁ - precompLinear H₂ := by
          rw [← hprecompLinear_apply H₁, ← hprecompLinear_apply H₂]
        _ = precompLinear (H₁ - H₂) := (precompLinear.map_sub H₁ H₂).symm
        _ = (H₁ - H₂).compContinuousLinearMap (fun _ => R) := by rfl
    rw [hsub]
    calc
      _ ≤ ‖H₁ - H₂‖ * ∏ i : Fin 2, ‖R‖ :=
        ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
      _ = (Real.toNNReal ρ : ℝ) ^ 2 * ‖H₁ - H₂‖ := by
        simp [hRnorm, Real.coe_toNNReal ρ hρ.le]
        ring
      _ = _ := by norm_cast
  have hTHolder : HolderOnWith
      ((Real.toNNReal ρ) ^ 2 * Cgraph * (Real.toNNReal ρ) ^ (α : ℝ)) α
      (fun p : CostaGTPlane => precomp (iteratedFDeriv ℝ 2 U (R p)))
      costaGTOuterHalfSquare := by
    simpa [precomp, Function.comp_def, mul_assoc, NNReal.rpow_one] using
      hprecomp.holderWith.comp_holderOnWith hshearScaled
  let postcomp :
      ContinuousMultilinearMap ℝ (fun _ : Fin 2 => CostaGTPlane) CostaGTPlane →
        ContinuousMultilinearMap ℝ (fun _ : Fin 2 => CostaGTPlane) ℂ :=
    fun H => K.compContinuousMultilinearMap H
  have hKlip : LipschitzWith (Real.toNNReal ((4 / Real.pi) * ε)) postcomp := by
    apply LipschitzWith.of_dist_le_mul
    intro H₁ H₂
    rw [dist_eq_norm, dist_eq_norm]
    have hsub : postcomp H₁ - postcomp H₂ =
        K.compContinuousMultilinearMap (H₁ - H₂) := by
      ext m
      simp [postcomp, sub_eq_add_neg]
    rw [hsub]
    calc
      _ ≤ ‖K‖ * ‖H₁ - H₂‖ := K.norm_compContinuousMultilinearMap_le _
      _ ≤ ((4 / Real.pi) * ε) * ‖H₁ - H₂‖ :=
        mul_le_mul_of_nonneg_right hKnorm (norm_nonneg _)
      _ = (Real.toNNReal ((4 / Real.pi) * ε) : ℝ) * ‖H₁ - H₂‖ := by
        rw [Real.coe_toNNReal ((4 / Real.pi) * ε) (by positivity)]
  have hCombined : HolderOnWith
      (Real.toNNReal ((4 / Real.pi) * ε) * (Real.toNNReal ρ) ^ 2 *
        Cgraph * (Real.toNNReal ρ) ^ (α : ℝ)) α
      (fun p : CostaGTPlane =>
        postcomp (precomp (iteratedFDeriv ℝ 2 U (R p))))
      costaGTOuterHalfSquare := by
    convert hKlip.holderWith.comp_holderOnWith hTHolder using 1 <;>
      simp [postcomp, Function.comp_def, mul_assoc, NNReal.rpow_one]
  have hpoint (p : CostaGTPlane) (hp : p ∈ costaGTOuterHalfSquare) :
      iteratedFDeriv ℝ 2 (costaGTPhysicalArticleMap γ t₀ ε ρ c) p =
        postcomp (precomp (iteratedFDeriv ℝ 2 U (R p))) := by
    rw [hψeq]
    exact hQformula p (hpS p hp)
  have hHolder : HolderOnWith
      (Real.toNNReal ((4 / Real.pi) * ε) * (Real.toNNReal ρ) ^ 2 *
        Cgraph * (Real.toNNReal ρ) ^ (α : ℝ)) α
      (fun p : CostaGTPlane =>
        iteratedFDeriv ℝ 2 (costaGTPhysicalArticleMap γ t₀ ε ρ c) p)
      costaGTOuterHalfSquare := by
    intro p hp q hq
    change edist
      (iteratedFDeriv ℝ 2 (costaGTPhysicalArticleMap γ t₀ ε ρ c) p)
      (iteratedFDeriv ℝ 2 (costaGTPhysicalArticleMap γ t₀ ε ρ c) q) ≤ _
    rw [hpoint p hp, hpoint q hq]
    exact hCombined p hp q hq
  simpa [Cgraph, mul_assoc, mul_comm, mul_left_comm] using hHolder

/-- The physical article Hessian at any point of the closed GT chart is
recovered exactly from the actual GT Hessian and chart acceleration. The
directions are chosen as quantitative preimages under the true chart
differential; the inverse-scale estimate is retained in the witnesses. -/
theorem costaActualGTWeightedSourceLocalSolution_closed_physical_hessian_reconstruction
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
    (hγ : ContDiff ℝ ∞ γ)
    (hspeed : (1 / 2 : ℝ) ≤ ‖deriv γ t₀‖)
    (hsecond : ∀ t : ℝ, ‖deriv (deriv γ) t‖ ≤ 2) :
    let ψ := costaGTPhysicalArticleMap γ t₀ ε ρ c
    let D := openLiftReading (costaPhysicalHoleClosedLift ε)
      (costaPhysicalHoleClosedReading ε) u.val.2.1
    let H := openLiftReading (costaPhysicalHoleClosedLift ε)
      (costaPhysicalHoleClosedReading ε)
      (scaledLocalHolderToContinuous α (costaPhysicalHoleWeight hHM ε)
        (costaPhysicalHoleWeight_pos hHM ε hε) u.val.2.2)
    let jets := costaGTClosedOneSidedJets_of_contDiffOn
      (costaActualGTWeightedSourceLocalSolution hHM ε hε α u γ t₀ ρ c)
      (costaActualGTWeightedSource_contDiffOn hHM ε hε α u γ t₀ ρ δ c
        hρ hδ hρeq hδsmall hclosed hinterior)
    ∀ p ∈ costaGTOuterHalfSquare, ∀ x y : ℂ,
      ∃ a b : CostaGTPlane,
        fderiv ℝ ψ p a = x ∧ fderiv ℝ ψ p b = y ∧
          ‖a‖ ≤ (4 * Real.pi / (ε * ρ)) * ‖x‖ ∧
          ‖b‖ ≤ (4 * Real.pi / (ε * ρ)) * ‖y‖ ∧
          H (ψ p) x y =
            ε * jets.hessian p ![a, b] -
              D (ψ p) (iteratedFDeriv ℝ 2 ψ p ![a, b]) := by
  let ψ : CostaGTPlane → ℂ := costaGTPhysicalArticleMap γ t₀ ε ρ c
  let D : ℂ → ℂ →L[ℝ] ℝ := openLiftReading (costaPhysicalHoleClosedLift ε)
    (costaPhysicalHoleClosedReading ε) u.val.2.1
  let H : ℂ → ℂ →L[ℝ] (ℂ →L[ℝ] ℝ) :=
    openLiftReading (costaPhysicalHoleClosedLift ε)
      (costaPhysicalHoleClosedReading ε)
      (scaledLocalHolderToContinuous α (costaPhysicalHoleWeight hHM ε)
        (costaPhysicalHoleWeight_pos hHM ε hε) u.val.2.2)
  let U : CostaGTPlane → ℝ :=
    costaActualGTWeightedSourceLocalSolution hHM ε hε α u γ t₀ ρ c
  let jets : CostaGTClosedOneSidedJets U :=
    costaGTClosedOneSidedJets_of_contDiffOn U
      (costaActualGTWeightedSource_contDiffOn hHM ε hε α u γ t₀ ρ δ c
        hρ hδ hρeq hδsmall hclosed hinterior)
  have hρle : ρ ≤ 1 / 8 := by
    rw [hρeq]
    nlinarith [hδsmall]
  dsimp only
  intro p hp x y
  obtain ⟨a, ha, haNorm⟩ := costaGTPhysicalArticleMap_fderiv_preimage_bound
    ε hε ρ hρ hρle γ hγ t₀ c hspeed hsecond p hp x
  obtain ⟨b, hb, hbNorm⟩ := costaGTPhysicalArticleMap_fderiv_preimage_bound
    ε hε ρ hρ hρle γ hγ t₀ c hspeed hsecond p hp y
  refine ⟨a, b, ha, hb, haNorm, hbNorm, ?_⟩
  have hchain := costaActualGTWeightedSourceLocalSolution_closed_hessian_eq_physicalChart_chain_rule
    hHM ε hε α u γ t₀ ρ δ c hρ hδ hρeq hδsmall hclosed hinterior b a p hp
  change jets.hessian p ![a, b] =
      (ε⁻¹ : ℝ) * (H (ψ p) (fderiv ℝ ψ p a) (fderiv ℝ ψ p b) +
        D (ψ p) (iteratedFDeriv ℝ 2 ψ p ![a, b])) at hchain
  rw [ha, hb] at hchain
  have hmul : ε * jets.hessian p ![a, b] =
      H (ψ p) x y + D (ψ p) (iteratedFDeriv ℝ 2 ψ p ![a, b]) := by
    calc
      ε * jets.hessian p ![a, b] =
          ε * ((ε⁻¹ : ℝ) * (H (ψ p) x y +
            D (ψ p) (iteratedFDeriv ℝ 2 ψ p ![a, b]))) := by rw [hchain]
      _ = _ := by field_simp [ne_of_gt hε]
  linarith

/-- Choose the physical directions in the exact Hessian reconstruction
canonically by applying the inverse of the actual chart differential. This
removes the existential choice from the pointwise chain rule and exposes the
inverse field needed for Holder comparisons. -/
theorem costaActualGTWeightedSourceLocalSolution_closed_physical_hessian_reconstruction_inverse
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (α : ℝ≥0) (u : CostaPhysicalHoleWeightedSource hHM ε hε α)
    (γ : ℝ → ℂ) (t₀ ρ δ : ℝ)
    (c : CostaBoundaryProjectionFlatteningChart γ t₀)
    (hρ : 0 < ρ) (hδ : 0 < δ) (hρeq : ρ = 16 * δ)
    (hδsmall : δ ≤ 1 / 128)
    (hρle : ρ ≤ 1 / 8)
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
    (hγ : ContDiff ℝ ∞ γ)
    (hspeed : (1 / 2 : ℝ) ≤ ‖deriv γ t₀‖)
    (hsecond : ∀ t : ℝ, ‖deriv (deriv γ) t‖ ≤ 2) :
    let ψ := costaGTPhysicalArticleMap γ t₀ ε ρ c
    let D := openLiftReading (costaPhysicalHoleClosedLift ε)
      (costaPhysicalHoleClosedReading ε) u.val.2.1
    let H := openLiftReading (costaPhysicalHoleClosedLift ε)
      (costaPhysicalHoleClosedReading ε)
      (scaledLocalHolderToContinuous α (costaPhysicalHoleWeight hHM ε)
        (costaPhysicalHoleWeight_pos hHM ε hε) u.val.2.2)
    let jets := costaGTClosedOneSidedJets_of_contDiffOn
      (costaActualGTWeightedSourceLocalSolution hHM ε hε α u γ t₀ ρ c)
      (costaActualGTWeightedSource_contDiffOn hHM ε hε α u γ t₀ ρ δ c
        hρ hδ hρeq hδsmall hclosed hinterior)
    let E : (p : CostaGTPlane) → p ∈ costaGTOuterHalfSquare →
        CostaGTPlane ≃L[ℝ] ℂ := fun p hp =>
      costaGTPhysicalArticleMap_fderivEquiv ε hε ρ hρ hρle
        γ hγ t₀ c hspeed hsecond p hp
    ∀ (p : CostaGTPlane) (hp : p ∈ costaGTOuterHalfSquare) (x y : ℂ),
      H (ψ p) x y =
        ε * jets.hessian p ![(E p hp).symm x, (E p hp).symm y] -
        D (ψ p) (iteratedFDeriv ℝ 2 ψ p
          ![(E p hp).symm x, (E p hp).symm y]) := by
  let ψ : CostaGTPlane → ℂ := costaGTPhysicalArticleMap γ t₀ ε ρ c
  let D : ℂ → ℂ →L[ℝ] ℝ := openLiftReading (costaPhysicalHoleClosedLift ε)
    (costaPhysicalHoleClosedReading ε) u.val.2.1
  let H : ℂ → ℂ →L[ℝ] (ℂ →L[ℝ] ℝ) :=
    openLiftReading (costaPhysicalHoleClosedLift ε)
      (costaPhysicalHoleClosedReading ε)
      (scaledLocalHolderToContinuous α (costaPhysicalHoleWeight hHM ε)
        (costaPhysicalHoleWeight_pos hHM ε hε) u.val.2.2)
  let jets : CostaGTClosedOneSidedJets
      (costaActualGTWeightedSourceLocalSolution hHM ε hε α u γ t₀ ρ c) :=
    costaGTClosedOneSidedJets_of_contDiffOn
      (costaActualGTWeightedSourceLocalSolution hHM ε hε α u γ t₀ ρ c)
      (costaActualGTWeightedSource_contDiffOn hHM ε hε α u γ t₀ ρ δ c
        hρ hδ hρeq hδsmall hclosed hinterior)
  let E : (p : CostaGTPlane) → p ∈ costaGTOuterHalfSquare →
      CostaGTPlane ≃L[ℝ] ℂ := fun p hp =>
    costaGTPhysicalArticleMap_fderivEquiv ε hε ρ hρ hρle
      γ hγ t₀ c hspeed hsecond p hp
  dsimp only
  intro p hp x y
  obtain ⟨a, b, ha, hb, _, _, hrec⟩ :=
    costaActualGTWeightedSourceLocalSolution_closed_physical_hessian_reconstruction
      hHM ε hε α u γ t₀ ρ δ c hρ hδ hρeq hδsmall hclosed hinterior
      hγ hspeed hsecond p hp x y
  have haE : (E p hp) a = x := by
    change fderiv ℝ ψ p a = x
    exact ha
  have hbE : (E p hp) b = y := by
    change fderiv ℝ ψ p b = y
    exact hb
  have haInv : a = (E p hp).symm x := by
    apply (E p hp).injective
    calc
      (E p hp) a = x := haE
      _ = (E p hp) ((E p hp).symm x) := (E p hp).apply_symm_apply x |>.symm
  have hbInv : b = (E p hp).symm y := by
    apply (E p hp).injective
    calc
      (E p hp) b = y := hbE
      _ = (E p hp) ((E p hp).symm y) := (E p hp).apply_symm_apply y |>.symm
  rw [haInv, hbInv] at hrec
  exact hrec

/-- The first-derivative field of the actual normalized source is Hölder on
the inner GT square, including its flat boundary. A Hessian bound on that
smaller square controls the derivative field on its interior; the one-sided
jets provide the continuous extension to the boundary. -/
theorem costaActualGTWeightedSourceLocalSolution_gradient_holderOnWith
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (α : ℝ≥0) (hα : α ≤ 1)
    (u : CostaPhysicalHoleWeightedSource hHM ε hε α)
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
    (H : ℝ≥0)
    (hHessianBound : ∀ p ∈ costaGTInnerHalfSquare,
      ‖costaGTClosedSquareHessian
        (costaActualGTWeightedSourceLocalSolution hHM ε hε α u γ t₀ ρ c) p‖ ≤
          (H : ℝ)) :
    HolderOnWith
      H α
      (costaGTClosedSquareGradient
        (costaActualGTWeightedSourceLocalSolution hHM ε hε α u γ t₀ ρ c))
      costaGTInnerHalfSquare := by
  let U : CostaGTPlane → ℝ :=
    costaActualGTWeightedSourceLocalSolution hHM ε hε α u γ t₀ ρ c
  let jets : CostaGTClosedOneSidedJets U :=
    costaGTClosedOneSidedJets_of_contDiffOn U
      (costaActualGTWeightedSource_contDiffOn hHM ε hε α u γ t₀ ρ δ c
        hρ hδ hρeq hδsmall hclosed hinterior)
  let C : ℝ := (H : ℝ)
  have hC : 0 ≤ C := NNReal.coe_nonneg H
  have hclosedHessian (w v : CostaGTPlane) (p : CostaGTPlane)
      (hp : p ∈ costaGTInnerHalfSquare) :
      ‖jets.hessian p ![w, v]‖ ≤ C * ‖w‖ * ‖v‖ := by
    have hbound : ‖jets.hessian p‖ ≤ (H : ℝ) := by
      change ‖costaGTClosedSquareHessian
        (costaActualGTWeightedSourceLocalSolution hHM ε hε α u γ t₀ ρ c) p‖ ≤ _
      exact hHessianBound p hp
    have heval := ContinuousMultilinearMap.le_opNorm (jets.hessian p) ![w, v]
    have hprod : (∏ i : Fin 2, ‖(![w, v] : Fin 2 → CostaGTPlane) i‖) =
        ‖w‖ * ‖v‖ := by simp [Fin.prod_univ_two]
    rw [hprod] at heval
    calc
      ‖jets.hessian p ![w, v]‖ ≤ ‖jets.hessian p‖ * (‖w‖ * ‖v‖) := heval
      _ ≤ C * (‖w‖ * ‖v‖) :=
        mul_le_mul_of_nonneg_right (by simpa [C] using hbound)
          (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      _ = C * ‖w‖ * ‖v‖ := by ring
  have hU : ContDiffOn ℝ 2 U costaGTOuterHalfSquare := by
    simpa only [U] using costaActualGTWeightedSource_contDiffOn
      hHM ε hε α u γ t₀ ρ δ c hρ hδ hρeq hδsmall hclosed hinterior
  have hinnerInteriorSubsetOuterInterior :
      interior costaGTInnerHalfSquare ⊆ costaGTOuterHalfSquareInterior := by
    intro p hp
    change p ∈ interior
      (Icc (-(1 / 64 : ℝ)) (1 / 64) ×ˢ Icc (-(1 / 64 : ℝ)) (0 : ℝ)) at hp
    rw [interior_prod_eq, interior_Icc, interior_Icc] at hp
    rcases hp with ⟨⟨hx₁, hx₂⟩, ⟨hy₁, hy₂⟩⟩
    change p ∈ interior
      (Icc (-(1 / 32 : ℝ)) (1 / 32) ×ˢ Icc (-(1 / 32 : ℝ)) (0 : ℝ))
    rw [interior_prod_eq, interior_Icc, interior_Icc]
    constructor <;> constructor <;> linarith
  have hdiff : ∀ p ∈ interior costaGTInnerHalfSquare,
      DifferentiableAt ℝ (fun q => fderiv ℝ U q) p := by
    intro p hp
    have hpOuter : p ∈ costaGTOuterHalfSquareInterior :=
      hinnerInteriorSubsetOuterInterior hp
    have hAt : ContDiffAt ℝ 2 U p :=
      (hU.mono interior_subset p hpOuter).contDiffAt
        (isOpen_interior.mem_nhds hpOuter)
    exact (hAt.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hboundNN : ∀ p ∈ interior costaGTInnerHalfSquare,
      ‖fderiv ℝ (fun q => fderiv ℝ U q) p‖₊ ≤ Real.toNNReal C := by
    intro p hp
    have hpOuter : p ∈ costaGTOuterHalfSquareInterior :=
      hinnerInteriorSubsetOuterInterior hp
    have hpInner : p ∈ costaGTInnerHalfSquare := interior_subset hp
    have hAt : ContDiffAt ℝ 2 U p :=
      (hU.mono interior_subset p hpOuter).contDiffAt
        (isOpen_interior.mem_nhds hpOuter)
    have hfd : DifferentiableAt ℝ (fderiv ℝ U) p :=
      (hAt.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
    have hpoint (w v : CostaGTPlane) :
        ‖(fderiv ℝ (fderiv ℝ U) p w) v‖ ≤ C * ‖w‖ * ‖v‖ := by
      have hsliceEval :
          fderiv ℝ (fun z => fderiv ℝ U z v) p w =
            (fderiv ℝ (fderiv ℝ U) p w) v := by
        have he := congrArg
          (fun L : CostaGTPlane →L[ℝ] ℝ => L w)
          (fderiv_clm_apply
            (c := fun z : CostaGTPlane => fderiv ℝ U z)
            (u := fun _ : CostaGTPlane => v)
            hfd (differentiableAt_const v))
        have hconst : fderiv ℝ (fun _ : CostaGTPlane => v) p = 0 :=
          (hasFDerivAt_const (𝕜 := ℝ) (x := p) (c := v)).fderiv
        simp only [ContinuousLinearMap.comp_apply, add_apply,
          ContinuousLinearMap.flip_apply] at he
        rw [hconst] at he
        simp only [zero_apply, map_zero, zero_add] at he
        exact he
      have hslice := hessian_slice_eq_iteratedFDeriv_two hAt w v
      have hdirection := hclosedHessian w v p hpInner
      calc
        ‖(fderiv ℝ (fderiv ℝ U) p w) v‖ =
            ‖fderiv ℝ (fun z => fderiv ℝ U z v) p w‖ := by rw [hsliceEval]
        _ = ‖iteratedFDeriv ℝ 2 U p ![w, v]‖ := by rw [hslice]
        _ = ‖jets.hessian p ![w, v]‖ := by
          rw [jets.hessian_eq_iteratedFDeriv p hpOuter]
        _ ≤ C * ‖w‖ * ‖v‖ := by simpa [C] using hdirection
    have hinner (w : CostaGTPlane) :
        ‖fderiv ℝ (fderiv ℝ U) p w‖ ≤ C * ‖w‖ := by
      apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
      intro v
      simpa only [mul_assoc] using hpoint w v
    have hnorm' : ‖fderiv ℝ (fderiv ℝ U) p‖ ≤ C := by
      apply ContinuousLinearMap.opNorm_le_bound _ hC
      intro w
      simpa only [mul_one] using hinner w
    rw [← NNReal.coe_le_coe, coe_nnnorm, Real.coe_toNNReal C hC]
    exact hnorm'
  have hInnerConvex : Convex ℝ costaGTInnerHalfSquare := by
    unfold costaGTInnerHalfSquare
    exact (convex_Icc _ _).prod (convex_Icc _ _)
  have hLipInterior : LipschitzOnWith (Real.toNNReal C)
      (fun p => fderiv ℝ U p) (interior costaGTInnerHalfSquare) :=
    hInnerConvex.interior.lipschitzOnWith_of_nnnorm_fderiv_le hdiff hboundNN
  have hLipGradient : LipschitzOnWith (Real.toNNReal C)
      jets.gradient (interior costaGTInnerHalfSquare) := by
    intro p hp q hq
    rw [jets.gradient_eq_fderiv p (hinnerInteriorSubsetOuterInterior hp),
      jets.gradient_eq_fderiv q (hinnerInteriorSubsetOuterInterior hq)]
    exact hLipInterior hp hq
  have hInnerInteriorClosure :
      closure (interior costaGTInnerHalfSquare) = costaGTInnerHalfSquare := by
    unfold costaGTInnerHalfSquare
    rw [interior_prod_eq, closure_prod_eq,
      closure_interior_Icc (by norm_num : (-(1 / 64 : ℝ)) ≠ (1 / 64 : ℝ)),
      closure_interior_Icc (by norm_num : (-(1 / 64 : ℝ)) ≠ (0 : ℝ))]
  have hInnerSubsetOuter : costaGTInnerHalfSquare ⊆ costaGTOuterHalfSquare := by
    intro p hp
    change p ∈ Icc (-(1 / 64 : ℝ)) (1 / 64) ×ˢ
      Icc (-(1 / 64 : ℝ)) (0 : ℝ) at hp
    change p ∈ Icc (-(1 / 32 : ℝ)) (1 / 32) ×ˢ
      Icc (-(1 / 32 : ℝ)) (0 : ℝ)
    rcases hp with ⟨⟨hx₁, hx₂⟩, ⟨hy₁, hy₂⟩⟩
    constructor <;> constructor <;> linarith
  have hcontinuous : ContinuousOn jets.gradient
      (closure (interior costaGTInnerHalfSquare)) := by
    rw [hInnerInteriorClosure]
    exact jets.gradient_continuous.mono hInnerSubsetOuter
  have hLip := hLipGradient.closure hcontinuous
  rw [hInnerInteriorClosure] at hLip
  have hHolderOne : HolderOnWith (Real.toNNReal C) 1 jets.gradient
      costaGTInnerHalfSquare := hLip.holderOnWith
  have hdiam : ∀ x ∈ costaGTInnerHalfSquare, ∀ y ∈ costaGTInnerHalfSquare,
      edist x y ≤ ((1 : NNReal) : ENNReal) := by
    intro x hx y hy
    change x ∈ Icc (-(1 / 64 : ℝ)) (1 / 64) ×ˢ
      Icc (-(1 / 64 : ℝ)) (0 : ℝ) at hx
    change y ∈ Icc (-(1 / 64 : ℝ)) (1 / 64) ×ˢ
      Icc (-(1 / 64 : ℝ)) (0 : ℝ) at hy
    rcases hx with ⟨hx₁, hx₂⟩
    rcases hy with ⟨hy₁, hy₂⟩
    have hdx : |x.1 - y.1| ≤ 1 / 16 := by
      have hxabs : |x.1| ≤ 1 / 64 := abs_le.mpr hx₁
      have hyabs : |y.1| ≤ 1 / 64 := abs_le.mpr hy₁
      calc
        |x.1 - y.1| ≤ |x.1| + |y.1| := by simpa using abs_sub_le x.1 0 y.1
        _ ≤ 1 / 32 := by linarith
        _ ≤ 1 / 16 := by norm_num
    have hdy : |x.2 - y.2| ≤ 1 / 64 := by
      have hxlow : -(1 / 64 : ℝ) ≤ x.2 := hx₂.1
      have hxhigh : x.2 ≤ 0 := hx₂.2
      have hylow : -(1 / 64 : ℝ) ≤ y.2 := hy₂.1
      have hyhigh : y.2 ≤ 0 := hy₂.2
      rw [abs_le]
      constructor <;> linarith
    have hpair : ‖(x.1 - y.1, x.2 - y.2)‖ ≤
        |x.1 - y.1| + |x.2 - y.2| := by
      calc
        ‖(x.1 - y.1, x.2 - y.2)‖ =
            ‖(x.1 - y.1, 0) + (0, x.2 - y.2)‖ := by congr 1; ext <;> simp
        _ ≤ ‖(x.1 - y.1, 0)‖ + ‖(0, x.2 - y.2)‖ := norm_add_le _ _
        _ = |x.1 - y.1| + |x.2 - y.2| := by simp [Real.norm_eq_abs]
    have hdist : dist x y ≤ 1 := by
      rw [dist_eq_norm]
      change ‖(x.1 - y.1, x.2 - y.2)‖ ≤ 1
      linarith
    rw [edist_dist]
    simpa using ENNReal.ofReal_le_ofReal hdist
  have hHolder := HolderOnWith.of_le (D := 1) hdiam hHolderOne hα
  simpa [U, jets, costaGTClosedSquareGradient,
    costaGTClosedOneSidedJets_of_contDiffOn, C, mul_assoc] using hHolder


end SteklovLean.Costa
