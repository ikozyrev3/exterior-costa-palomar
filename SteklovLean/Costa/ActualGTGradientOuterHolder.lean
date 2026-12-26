module

public import SteklovLean.Costa.ActualGTBoundaryPullback
public import SteklovLean.Costa.FlowHeightFlatHolder

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open Set Metric Filter
open scoped NNReal ENNReal Topology ContDiff
set_option maxHeartbeats 12000000
set_option synthInstance.maxHeartbeats 200000

/-- A Hessian bound on the full closed GT square controls the actual
one-sided solution-gradient Hölder norm on that same square. -/
theorem costaActualGTWeightedSourceLocalSolution_gradient_outer_holderOnWith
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
    (hHessianBound : ∀ p ∈ costaGTOuterHalfSquare,
      ‖costaGTClosedSquareHessian
        (costaActualGTWeightedSourceLocalSolution hHM ε hε α u γ t₀ ρ c) p‖ ≤
          (H : ℝ)) :
    HolderOnWith
      H α
      (costaGTClosedSquareGradient
        (costaActualGTWeightedSourceLocalSolution hHM ε hε α u γ t₀ ρ c))
      costaGTOuterHalfSquare := by
  let U : CostaGTPlane → ℝ :=
    costaActualGTWeightedSourceLocalSolution hHM ε hε α u γ t₀ ρ c
  let jets : CostaGTClosedOneSidedJets U :=
    costaGTClosedOneSidedJets_of_contDiffOn U
      (costaActualGTWeightedSource_contDiffOn hHM ε hε α u γ t₀ ρ δ c
        hρ hδ hρeq hδsmall hclosed hinterior)
  let C : ℝ := (H : ℝ)
  have hC : 0 ≤ C := NNReal.coe_nonneg H
  have hclosedHessian (w v : CostaGTPlane) (p : CostaGTPlane)
      (hp : p ∈ costaGTOuterHalfSquare) :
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
      interior costaGTOuterHalfSquare ⊆ costaGTOuterHalfSquareInterior := Set.Subset.rfl
  have hdiff : ∀ p ∈ interior costaGTOuterHalfSquare,
      DifferentiableAt ℝ (fun q => fderiv ℝ U q) p := by
    intro p hp
    have hpOuter : p ∈ costaGTOuterHalfSquareInterior :=
      hinnerInteriorSubsetOuterInterior hp
    have hAt : ContDiffAt ℝ 2 U p :=
      (hU.mono interior_subset p hpOuter).contDiffAt
        (isOpen_interior.mem_nhds hpOuter)
    exact (hAt.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hboundNN : ∀ p ∈ interior costaGTOuterHalfSquare,
      ‖fderiv ℝ (fun q => fderiv ℝ U q) p‖₊ ≤ Real.toNNReal C := by
    intro p hp
    have hpOuter : p ∈ costaGTOuterHalfSquareInterior :=
      hinnerInteriorSubsetOuterInterior hp
    have hpInner : p ∈ costaGTOuterHalfSquare := interior_subset hp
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
  have hInnerConvex : Convex ℝ costaGTOuterHalfSquare := by
    unfold costaGTOuterHalfSquare
    exact (convex_Icc _ _).prod (convex_Icc _ _)
  have hLipInterior : LipschitzOnWith (Real.toNNReal C)
      (fun p => fderiv ℝ U p) (interior costaGTOuterHalfSquare) :=
    hInnerConvex.interior.lipschitzOnWith_of_nnnorm_fderiv_le hdiff hboundNN
  have hLipGradient : LipschitzOnWith (Real.toNNReal C)
      jets.gradient (interior costaGTOuterHalfSquare) := by
    intro p hp q hq
    rw [jets.gradient_eq_fderiv p (hinnerInteriorSubsetOuterInterior hp),
      jets.gradient_eq_fderiv q (hinnerInteriorSubsetOuterInterior hq)]
    exact hLipInterior hp hq
  have hInnerInteriorClosure :
      closure (interior costaGTOuterHalfSquare) = costaGTOuterHalfSquare := by
    unfold costaGTOuterHalfSquare
    rw [interior_prod_eq, closure_prod_eq,
      closure_interior_Icc (by norm_num : (-(1 / 32 : ℝ)) ≠ (1 / 32 : ℝ)),
      closure_interior_Icc (by norm_num : (-(1 / 32 : ℝ)) ≠ (0 : ℝ))]
  have hInnerSubsetOuter : costaGTOuterHalfSquare ⊆ costaGTOuterHalfSquare := Set.Subset.rfl
  have hcontinuous : ContinuousOn jets.gradient
      (closure (interior costaGTOuterHalfSquare)) := by
    rw [hInnerInteriorClosure]
    exact jets.gradient_continuous.mono hInnerSubsetOuter
  have hLip := hLipGradient.closure hcontinuous
  rw [hInnerInteriorClosure] at hLip
  have hHolderOne : HolderOnWith (Real.toNNReal C) 1 jets.gradient
      costaGTOuterHalfSquare := hLip.holderOnWith
  have hdiam : ∀ x ∈ costaGTOuterHalfSquare, ∀ y ∈ costaGTOuterHalfSquare,
      edist x y ≤ ((1 : NNReal) : ENNReal) := by
    intro x hx y hy
    rw [edist_dist]
    simpa using ENNReal.ofReal_le_ofReal (costaGTOuterHalfSquare_diameter x hx y hy)
  have hHolder := HolderOnWith.of_le (D := 1) hdiam hHolderOne hα
  simpa [U, jets, costaGTClosedSquareGradient,
    costaGTClosedOneSidedJets_of_contDiffOn, C, mul_assoc] using hHolder


end SteklovLean.Costa
