module

public import SteklovLean.Costa.FlowHeightLinearizedScalar

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open CostaChallenge Complex Filter Metric Set
open scoped Topology ContDiff NNReal
set_option maxHeartbeats 1500000

local notation "Grad" => (ℂ →L[ℝ] ℝ)
local notation "Hess" => (ℂ →L[ℝ] ℂ →L[ℝ] ℝ)
local instance localInstance_ae5338fa_1 : NormedAddCommGroup Grad := ContinuousLinearMap.toNormedAddCommGroup
local instance localInstance_ae5338fa_2 : NormedSpace ℝ Grad := ContinuousLinearMap.toNormedSpace
local instance localInstance_ae5338fa_3 : NormedAddCommGroup Hess := ContinuousLinearMap.toNormedAddCommGroup
local instance localInstance_ae5338fa_4 : NormedSpace ℝ Hess := ContinuousLinearMap.toNormedSpace

def costaComplexThirdCurry :
    (ContinuousMultilinearMap ℝ (fun _ : Fin 3 => ℂ) ℝ) ≃ₗᵢ[ℝ]
      (ℂ →L[ℝ] ℂ →L[ℝ] ℂ →L[ℝ] ℝ) :=
  (continuousMultilinearCurryRightEquiv' ℝ 2 ℂ ℝ).trans
    ((continuousMultilinearCurryRightEquiv' ℝ 1 ℂ Grad).trans
      (continuousMultilinearCurryFin1 ℝ ℂ Hess))

theorem costaComplexThirdCurry_iterated (u : ℂ → ℝ) (z : ℂ) :
    costaComplexThirdCurry (iteratedFDeriv ℝ 3 u z) =
      fderiv ℝ (fderiv ℝ (fderiv ℝ u)) z := by
  apply ContinuousLinearMap.ext
  intro v
  apply ContinuousLinearMap.ext
  intro w
  apply ContinuousLinearMap.ext
  intro b
  simp [costaComplexThirdCurry,continuousMultilinearCurryFin1_apply,
    continuousMultilinearCurryRightEquiv_apply',iteratedFDeriv_succ_apply_right,Fin.init]

instance costaComplexThird_finiteDimensional :
    FiniteDimensional ℝ (ContinuousMultilinearMap ℝ (fun _ : Fin 3 => ℂ) ℝ) :=
  costaComplexThirdCurry.toLinearEquiv.symm.finiteDimensional

def costaComplexThirdEval (v : ℂ) :
    (ContinuousMultilinearMap ℝ (fun _ : Fin 3 => ℂ) ℝ) →L[ℝ] Hess :=
  (ContinuousLinearMap.apply ℝ Hess v).comp costaComplexThirdCurry.toContinuousLinearMap

theorem costaHeight_directional_hessian_holder (u : ℂ → ℝ) (v : ℂ) (S : Set ℂ)
    (α C : ℝ≥0) (hu : ∀ y ∈ S, ContDiffAt ℝ 3 u y)
    (hh : HolderOnWith C α (iteratedFDeriv ℝ 3 u) S) :
    ∃ L : ℝ≥0, HolderOnWith L α
      (fderiv ℝ (fderiv ℝ (fun y => fderiv ℝ u y v))) S := by
  let T := costaComplexThirdEval v
  have hh' := T.lipschitzWith.holderWith.comp_holderOnWith hh
  refine ⟨‖T‖₊ * C,?_⟩
  intro x hx y hy
  have he (z : ℂ) (hz : z ∈ S) :
      T (iteratedFDeriv ℝ 3 u z) = fderiv ℝ (fderiv ℝ (fun y => fderiv ℝ u y v)) z := by
    dsimp [T,costaComplexThirdEval]
    change costaComplexThirdCurry (iteratedFDeriv ℝ 3 u z) v = _
    rw [costaComplexThirdCurry_iterated, costaHeight_directional_hessian u z v (hu z hz)]
  have ht := hh' x hx y hy
  dsimp only [Function.comp_apply] at ht
  rw [he x hx,he y hy] at ht
  simpa using ht


end SteklovLean.Costa
