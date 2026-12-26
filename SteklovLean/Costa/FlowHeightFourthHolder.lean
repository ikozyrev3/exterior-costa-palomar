module

public import SteklovLean.Costa.FlowHeightFlatHolder

/-! Namespaces which are opened below and have no declaration in this slice. -/
namespace CostaChallenge
end CostaChallenge

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open CostaChallenge Complex Filter Metric Set
open scoped Topology ContDiff NNReal
set_option maxHeartbeats 2000000

local notation "Grad" => (ℂ →L[ℝ] ℝ)
local instance localInstance_36bbc036_1 : NormedAddCommGroup Grad := ContinuousLinearMap.toNormedAddCommGroup
local instance localInstance_36bbc036_2 : NormedSpace ℝ Grad := ContinuousLinearMap.toNormedSpace

theorem costaHeight_succ_holder_of_directional (n : ℕ) (f : ℂ → ℝ) (S : Set ℂ)
    (α C1 C2 : ℝ≥0) (hf : ∀ x ∈ S, ContDiffAt ℝ (n+1) f x)
    (h1 : HolderOnWith C1 α (iteratedFDeriv ℝ n (fun y => fderiv ℝ f y 1)) S)
    (hI : HolderOnWith C2 α (iteratedFDeriv ℝ n (fun y => fderiv ℝ f y I)) S) :
    ∃ C : ℝ≥0, HolderOnWith C α (iteratedFDeriv ℝ (n+1) f) S := by
  let A : ℝ →L[ℝ] Grad := ContinuousLinearMap.smulRightL ℝ _ _ Complex.reCLM
  let B : ℝ →L[ℝ] Grad := ContinuousLinearMap.smulRightL ℝ _ _ Complex.imCLM
  let A' : (ContinuousMultilinearMap ℝ (fun _ : Fin n => ℂ) ℝ) →L[ℝ] (ContinuousMultilinearMap ℝ (fun _ : Fin n => ℂ) Grad) := ContinuousLinearMap.compContinuousMultilinearMapL ℝ (fun _ : Fin n => ℂ) ℝ Grad A
  let B' : (ContinuousMultilinearMap ℝ (fun _ : Fin n => ℂ) ℝ) →L[ℝ] (ContinuousMultilinearMap ℝ (fun _ : Fin n => ℂ) Grad) := ContinuousLinearMap.compContinuousMultilinearMapL ℝ (fun _ : Fin n => ℂ) ℝ Grad B
  let u := fun y => fderiv ℝ f y 1
  let v := fun y => fderiv ℝ f y I
  have he : fderiv ℝ f = (A ∘ u) + (B ∘ v) := by
    funext y
    apply ContinuousLinearMap.ext
    intro z
    have hz : z = z.re • (1:ℂ) + z.im • I := by simp [Complex.real_smul,Complex.re_add_im]
    have hh : (fderiv ℝ f y) z = z.re * (fderiv ℝ f y) 1 + z.im * (fderiv ℝ f y) I := by
      conv_lhs => rw [hz]
      simp only [map_add,map_smul,smul_eq_mul]
    simpa [A,B,u,v,ContinuousLinearMap.smulRight_apply] using hh
  have hderiv (x : ℂ) (hx : x ∈ S) :
      iteratedFDeriv ℝ n (fderiv ℝ f) x =
        A' (iteratedFDeriv ℝ n u x) + B' (iteratedFDeriv ℝ n v x) := by
    have hc : ContDiffAt ℝ n (fderiv ℝ f) x := (hf x hx).fderiv_right (m := n) (by simp)
    have hu : ContDiffAt ℝ n u x := hc.clm_apply contDiffAt_const
    have hv : ContDiffAt ℝ n v x := hc.clm_apply contDiffAt_const
    rw [he,iteratedFDeriv_add_apply (A.contDiff.contDiffAt.comp x hu) (B.contDiff.contDiffAt.comp x hv),
      A.iteratedFDeriv_comp_left hu (by simp),B.iteratedFDeriv_comp_left hv (by simp)]
    rfl
  have ha := A'.lipschitzWith.holderWith.comp_holderOnWith h1
  have hb := B'.lipschitzWith.holderWith.comp_holderOnWith hI
  let C : ℝ≥0 := ‖A'‖₊ * C1 + ‖B'‖₊ * C2
  have hF : HolderOnWith C α (iteratedFDeriv ℝ n (fderiv ℝ f)) S := by
    have hh : HolderOnWith ((C:ℝ).toNNReal) α (iteratedFDeriv ℝ n (fderiv ℝ f)) S := by
      apply costaHolderOnWith_of_dist_bound S α (C:ℝ)
      intro x hx y hy
      rw [hderiv x hx,hderiv y hy]
      have hA := ha.dist_le hx hy
      have hB := hb.dist_le hx hy
      dsimp only [Function.comp_apply] at hA hB
      have ht := dist_add_add_le (A' (iteratedFDeriv ℝ n u x)) (B' (iteratedFDeriv ℝ n v x))
        (A' (iteratedFDeriv ℝ n u y)) (B' (iteratedFDeriv ℝ n v y))
      dsimp [C] at *
      push_cast at *
      simp only [one_mul, pow_one, Real.rpow_one] at hA hB
      nlinarith
    simpa using hh
  refine ⟨C,?_⟩
  intro x hx y hy
  have hh := hF x hx y hy
  have heq : edist (iteratedFDeriv ℝ (n+1) f x) (iteratedFDeriv ℝ (n+1) f y) =
      edist (iteratedFDeriv ℝ n (fderiv ℝ f) x) (iteratedFDeriv ℝ n (fderiv ℝ f) y) := by
    rw [iteratedFDeriv_succ_eq_comp_right,
      iteratedFDeriv_succ_eq_comp_right]
    exact (continuousMultilinearCurryRightEquiv' ℝ n ℂ ℝ).symm.isometry.edist_eq _ _
  rw [heq]
  exact hh


end SteklovLean.Costa
