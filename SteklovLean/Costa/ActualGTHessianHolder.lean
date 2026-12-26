module

public import SteklovLean.Costa.ActualGTBoundaryGradient
public import SteklovLean.Costa.ActualGTHessianChartPullback
public import SteklovLean.Costa.HolderClass

@[expose] public section

/-!
# The linear chart problem has a Hölder Hessian up to the boundary

The weighted source space stores the second derivative of its elements as a
Hölder field on the closed hole. Read in a boundary chart, the solution of the
flat oblique problem therefore has a Hölder Hessian on the closed half-square.
-/

noncomputable section
namespace SteklovLean.Costa
open Set Metric Filter
open scoped NNReal ENNReal ContDiff Topology
set_option maxHeartbeats 2000000

/-- The article chart is smooth at every point of the closed half-square. -/
theorem costaGTPhysicalArticleMap_contDiffAt_infty
    (ε ρ : ℝ) (hρ : 0 < ρ) (hρle : ρ ≤ 1 / 8) (γ : ℝ → ℂ) (t₀ : ℝ)
    (c : CostaBoundaryProjectionFlatteningChart γ t₀)
    (p : CostaGTPlane) (hp : p ∈ costaGTOuterHalfSquare) :
    ContDiffAt ℝ ∞ (costaGTPhysicalArticleMap γ t₀ ε ρ c) p := by
  have h1 : |ρ * p.1| ≤ 1 / 32 := by
    rw [abs_mul, abs_of_pos hρ]
    nlinarith [abs_nonneg p.1,(abs_le.mpr hp.1 : |p.1| ≤ 1/32)]
  have h2 : ρ * p.1 ∈ c.parameterChart.target := c.target_uniform_radius (by
    simpa [Metric.mem_closedBall, dist_eq_norm, Real.norm_eq_abs] using h1)
  have hg : ContDiffAt ℝ ∞ c.graphFunction (ρ * p.1) :=
    c.graph_smooth.contDiffAt (c.parameterChart.open_target.mem_nhds h2)
  have hx : ContDiffAt ℝ ∞ (fun q : CostaGTPlane => ρ * q.1) p := by fun_prop
  have hy : ContDiffAt ℝ ∞ (fun q : CostaGTPlane => ρ * q.2) p := by fun_prop
  have hq : ContDiffAt ℝ ∞ (fun q : CostaGTPlane =>
      (ρ * q.1, ρ * q.2 + c.graphFunction (ρ * q.1))) p :=
    hx.prodMk (hy.add (hg.comp p (f := fun q : CostaGTPlane => ρ * q.1) hx))
  have hA : ContDiff ℝ ∞ (costaArticleGraphAffineMap γ t₀ (ε / Real.pi) omega) := by
    let M : CostaGTPlane →L[ℝ] ℂ :=
      (ε / Real.pi) • costaArticleGraphFrameLinearMap (‖deriv γ t₀‖)
        ((‖deriv γ t₀‖)⁻¹ • deriv γ t₀) (Complex.I * ((‖deriv γ t₀‖)⁻¹ • deriv γ t₀))
    change ContDiff ℝ ∞ ((fun _ : CostaGTPlane => omega + (ε / Real.pi) • γ t₀) + fun z => M z)
    exact contDiff_const.add M.contDiff
  exact hA.contDiffAt.comp p hq

theorem costaActualGTWeightedSource_closed_hessian_holderClass
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (α : ℝ≥0) (hα : α ≤ 1) (u : CostaPhysicalHoleWeightedSource hHM ε hε α)
    (γ : ℝ → ℂ) (hγ : ContDiff ℝ ∞ γ) (t₀ ρ δ : ℝ)
    (c : CostaBoundaryProjectionFlatteningChart γ t₀)
    (hρ : 0 < ρ) (hδ : 0 < δ) (hρeq : ρ = 16 * δ) (hδsmall : δ ≤ 1 / 128)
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
    (hspeed : (1 / 2 : ℝ) ≤ ‖deriv γ t₀‖) (hspeedUpper : ‖deriv γ t₀‖ ≤ 2)
    (hsecond : ∀ t : ℝ, ‖deriv (deriv γ) t‖ ≤ 2) :
    HolderClass α (costaGTClosedSquareHessian
      (costaActualGTWeightedSourceLocalSolution hHM ε hε α u γ t₀ ρ c))
      costaGTOuterHalfSquare := by
  have ha : (α:ℝ) ≤ 1 := by exact_mod_cast hα
  have hρle : ρ ≤ 1/8 := by linarith
  let S := costaGTOuterHalfSquare
  let ψ : CostaGTPlane → ℂ := costaGTPhysicalArticleMap γ t₀ ε ρ c
  let U := costaActualGTWeightedSourceLocalSolution hHM ε hε α u γ t₀ ρ c
  let D : ℂ → ℂ →L[ℝ] ℝ := openLiftReading (costaPhysicalHoleClosedLift ε)
    (costaPhysicalHoleClosedReading ε) u.val.2.1
  let J := scaledLocalHolderToContinuous α (costaPhysicalHoleWeight hHM ε)
    (costaPhysicalHoleWeight_pos hHM ε hε) u.val.2.2
  let H : ℂ → ℂ →L[ℝ] ℂ →L[ℝ] ℝ := openLiftReading (costaPhysicalHoleClosedLift ε)
    (costaPhysicalHoleClosedReading ε) J
  have hψ (p) (hp : p ∈ S) : ContDiffAt ℝ ∞ ψ p :=
    costaGTPhysicalArticleMap_contDiffAt_infty ε ρ hρ hρle γ t₀ c p hp
  have hψ3 (p) (hp : p ∈ S) : ContDiffAt ℝ 3 ψ p := (hψ p hp).of_le (by simp)
  have hmem (p) (hp : p ∈ S) : ψ p ∈ costaPhysicalHoleClosedLift ε :=
    costaGTPhysicalArticleMap_mem_closedLift ε ρ δ hρ hδ hρeq hδsmall γ t₀ c hclosed p hp
  obtain ⟨L,hL⟩ : ∃ L : ℝ≥0, LipschitzOnWith L ψ S := by
    obtain ⟨B,hB⟩ := outerSquare_compact.exists_bound_of_continuousOn (f := fderiv ℝ ψ)
      (fun p hp => ((hψ p hp).continuousAt_fderiv (by simp)).continuousWithinAt)
    refine ⟨B.toNNReal,costaGTOuterHalfSquare_convex.lipschitzOnWith_of_nnnorm_fderiv_le
      (fun p hp => (hψ p hp).differentiableAt (by simp)) (fun p hp => ?_)⟩
    rw [← NNReal.coe_le_coe,coe_nnnorm]
    exact (hB p hp).trans (Real.le_coe_toNNReal B)
  -- the Hessian field
  have hHol : HolderClass α (fun p => H (ψ p)) S := by
    have hJ : HolderWith (nnHolderNorm α J) α J :=
      (scaledLocalHolderSpace_memHolder α _ (costaPhysicalHoleWeight_pos hHM ε hε)
        u.val.2.2).holderWith
    have hv (p) (hp : p ∈ S) : H (ψ p) = J ⟨costaTorusProjection (ψ p),hmem p hp⟩ :=
      dite_eq_left (hmem p hp)
    refine HolderClass.of_dist (A := ‖J‖) (B := nnHolderNorm α J * (L:ℝ)^(α:ℝ))
      (fun p hp => ?_) (fun p hp q hq => ?_)
    · rw [hv p hp]
      exact J.norm_coe_le_norm _
    · rw [hv p hp,hv q hq]
      refine (hJ.dist_le _ _).trans ?_
      rw [mul_assoc,← Real.mul_rpow L.coe_nonneg dist_nonneg]
      gcongr
      rw [Subtype.dist_eq]
      have h1 := LipschitzWith.dist_le_mul costaTorusProjection_lipschitz (ψ p) (ψ q)
      simp only [NNReal.coe_one,one_mul] at h1
      exact h1.trans (hL.dist_le_mul p hp q hq)
  -- the gradient field
  have hDol : HolderClass α (fun p => D (ψ p)) S := by
    have hU : ContDiffOn ℝ 2 U S := costaActualGTWeightedSource_contDiffOn hHM ε hε α u γ t₀ ρ δ c
      hρ hδ hρeq hδsmall hclosed hinterior
    have hG1 : ContDiffOn ℝ 1 (fderivWithin ℝ U S) S :=
      hU.fderivWithin costaGTOuterHalfSquare_uniqueDiffOn (by norm_num)
    have hG : HolderClass α (fderivWithin ℝ U S) S :=
      holderClass_of_hasFDerivWithinAt outerSquare_compact costaGTOuterHalfSquare_convex
        outerSquare_diam ha
        (fun p hp => (hG1.differentiableOn one_ne_zero p hp).hasFDerivWithinAt)
        (hG1.continuousOn_fderivWithin costaGTOuterHalfSquare_uniqueDiffOn le_rfl)
    obtain ⟨B,hB,hBl⟩ := costaGTPhysicalArticleMap_fderivInverse_lipschitzOnWith
      ε hε ρ hρ hρle γ hγ t₀ c hspeed hspeedUpper hsecond
    obtain ⟨b,hb⟩ := outerSquare_compact.exists_bound_of_continuousOn hBl.continuousOn
    have hBc : HolderClass α B S := lipschitz_holderClass outerSquare_diam ha hb hBl
    refine ((hG.clm_comp hBc).const_smul ε).congr (fun p hp => ?_)
    rw [costaActualGTWeightedSourceLocalSolution_fderivWithin_eq_pullback hHM ε hε α u γ t₀ ρ δ c
      hρ hδ hρeq hδsmall hclosed hinterior p hp]
    refine ContinuousLinearMap.ext fun x => ?_
    let E := costaGTPhysicalArticleMap_fderivEquiv ε hε ρ hρ hρle γ hγ t₀ c hspeed hsecond p hp
    have hx : fderiv ℝ ψ p (B p x) = x := by
      rw [hB p hp]
      exact E.apply_symm_apply x
    change ε * (ε⁻¹ * D (ψ p) (fderiv ℝ ψ p (B p x))) = D (ψ p) x
    rw [hx,mul_inv_cancel_left₀ hε.ne']
  have hmain := (pullHess_holderClass ha hψ3 hDol hHol).const_smul ε⁻¹
  refine HolderClass.of_curry hmain (fun p hp v w => ?_)
  refine (costaActualGTWeightedSourceLocalSolution_closed_hessian_eq_physicalChart_chain_rule
    hHM ε hε α u γ t₀ ρ δ c hρ hδ hρeq hδsmall hclosed hinterior w v p hp).trans ?_
  change _ = ε⁻¹ * pullForm (D (ψ p)) (H (ψ p)) (fderiv ℝ ψ p) (fderiv ℝ (fderiv ℝ ψ) p) v w
  rw [pullForm_apply,iteratedFDeriv_two_apply,add_comm]
  rfl

end SteklovLean.Costa
