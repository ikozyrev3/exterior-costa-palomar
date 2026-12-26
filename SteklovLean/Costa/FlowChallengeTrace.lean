module

public import SteklovLean.Costa.ChallengeWeightedSource
public import SteklovLean.Costa.FlowMeridianTrace
public import SteklovLean.Costa.ParametricCurvatureComposition

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open CostaChallenge Complex Filter Set
open scoped Topology ContDiff RealInnerProductSpace
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 200000

variable {V E : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem costaTrace_frame (A : ℂ →L[ℝ] V) (H : ℂ →L[ℝ] ℂ →L[ℝ] V) (a b : ℂ) :
    parametricCurvatureJet a b (A,H) =
      (a.re*b.im-a.im*b.re)^2 • parametricCurvatureJet 1 I (A,H) := by
  have he (v : ℂ) : v = v.re • (1:ℂ) + v.im • I := by simp [Complex.real_smul,Complex.re_add_im]
  conv_lhs => rw [he a,he b]
  simp only [parametricCurvatureJet,map_add,map_smul,add_apply,smul_apply,
    inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,
    real_inner_comm (A I) (A 1)]
  module

variable [CompleteSpace V]

theorem costaTrace_comp (f : ℂ → V) (g : E → ℂ) (x a b : E)
    (hf : ContDiffAt ℝ 2 f (g x)) (hg : ContDiffAt ℝ 2 g x)
    (hs : Function.Surjective (fderiv ℝ g x))
    (hz : ((LinearMap.range (fderiv ℝ f (g x)).toLinearMap)ᗮ).orthogonalProjectionOnto
      (parametricCurvatureJet 1 I (fderiv ℝ f (g x),fderiv ℝ (fderiv ℝ f) (g x))) = 0) :
    ((LinearMap.range (fderiv ℝ (f ∘ g) x).toLinearMap)ᗮ).orthogonalProjectionOnto
      (parametricCurvatureJet a b (fderiv ℝ (f ∘ g) x,fderiv ℝ (fderiv ℝ (f ∘ g)) x)) = 0 := by
  let P := ((LinearMap.range (fderiv ℝ f (g x)).toLinearMap)ᗮ).orthogonalProjectionOnto
  have hh (v w : E) : P (fderiv ℝ (fderiv ℝ (f ∘ g)) x v w) =
      P (fderiv ℝ (fderiv ℝ f) (g x) (fderiv ℝ g x v) (fderiv ℝ g x w)) := by
    have h := normalHessian_comp_slice f g x w v hf hg
    dsimp only at h
    rw [hessian_slice_eq_iteratedFDeriv_two (hf.comp x hg),
      hessian_slice_eq_iteratedFDeriv_two hf,iteratedFDeriv_two_apply,iteratedFDeriv_two_apply] at h
    exact h
  have h := congrArg P (costaTrace_frame (fderiv ℝ f (g x)) (fderiv ℝ (fderiv ℝ f) (g x))
    (fderiv ℝ g x a) (fderiv ℝ g x b))
  rw [map_smul,show P _ = 0 from hz,smul_zero] at h
  rw [(normalHessian_comp_slice_tangent_range f g x a b hf hg hs).1]
  change P _ = 0
  refine Eq.trans ?_ h
  simp only [parametricCurvatureJet, map_add,map_sub,map_smul,hh,
    fderiv_comp x (hf.differentiableAt (by norm_num)) (hg.differentiableAt (by norm_num)),
    ContinuousLinearMap.comp_apply]

theorem costaTrace_scale (f : E → V) (x a b : E) (r : ℝ)
    (hz : ((LinearMap.range (fderiv ℝ f x).toLinearMap)ᗮ).orthogonalProjectionOnto
      (parametricCurvatureJet a b (fderiv ℝ f x,fderiv ℝ (fderiv ℝ f) x)) = 0)
    [FiniteDimensional ℝ E] :
    ((LinearMap.range (fderiv ℝ (r • f) x).toLinearMap)ᗮ).orthogonalProjectionOnto
      (parametricCurvatureJet a b (fderiv ℝ (r • f) x,fderiv ℝ (fderiv ℝ (r • f)) x)) = 0 := by
  have h := Submodule.orthogonalProjectionOnto_eq_zero_iff.mp hz
  rw [Submodule.orthogonal_orthogonal] at h
  obtain ⟨v,hv⟩ := h
  have he : fderiv ℝ (r • f) = r • fderiv ℝ f := by
    funext y
    rw [fderiv_const_smul_field]
  rw [he,fderiv_const_smul_field (𝕜 := ℝ) (f := fderiv ℝ f) r]
  have hh (A : E →L[ℝ] V) (B : E →L[ℝ] E →L[ℝ] V) :
      parametricCurvatureJet a b (r • A,r • B) = r^3 • parametricCurvatureJet a b (A,B) := by
    simp only [parametricCurvatureJet,smul_apply,real_inner_smul_left,real_inner_smul_right]
    module
  simp only [Pi.smul_apply]
  rw [hh,← hv]
  have heq : r^3 • (fderiv ℝ f x) v = (r • fderiv ℝ f x) (r^2 • v) := by
    rw [smul_apply,map_smul,smul_smul,← pow_succ']
  exact heq.symm ▸ parametricNormalProjection_apply_derivative (r • fderiv ℝ f x) (r^2 • v)

theorem costaChallenge_trace_of_lift (f : ℂ → Space) (g : Plane → ℂ) (x : Plane) (r : ℝ)
    (F : Plane → Space) (U : Set Plane) (hu : U ∈ 𝓝 x)
    (he : F =ᶠ[𝓝 x] r • (f ∘ g))
    (hf : ContDiffAt ℝ 2 f (g x)) (hg : ContDiffAt ℝ 2 g x)
    (hs : Function.Surjective (fderiv ℝ g x))
    (hz : ((LinearMap.range (fderiv ℝ f (g x)).toLinearMap)ᗮ).orthogonalProjectionOnto
      (parametricCurvatureJet 1 I (fderiv ℝ f (g x),fderiv ℝ (fderiv ℝ f) (g x))) = 0) :
    parametricMeanCurvatureTraceNumerator F U x = 0 := by
  have hd : (fun y => fderivWithin ℝ F U y) =ᶠ[𝓝 x] fderiv ℝ (r • (f ∘ g)) := by
    filter_upwards [eventually_eventually_nhds.mpr hu, eventually_eventually_nhds.mpr he]
      with y hy hfg
    change U ∈ 𝓝 y at hy
    rw [fderivWithin_of_mem_nhds hy]
    exact Filter.EventuallyEq.fderiv_eq hfg
  rw [← parametricCurvatureJet_projection_eq_challenge, fderivWithin_of_mem_nhds hu,
    fderivWithin_of_mem_nhds hu, hd.fderiv_eq, he.fderiv_eq]
  exact congrArg Subtype.val (costaTrace_scale _ _ _ _ r
    (costaTrace_comp f g x (minimalityCoordinateBasis 0) (minimalityCoordinateBasis 1) hf hg hs hz))

open scoped Manifold NNReal
theorem costaChallenge_deform_lift (D : CostaBackground) (H : HoffmanMeeks1985CostaEmbeddedness)
    (ε : ℝ) (hε : 0 < ε) (α : ℝ≥0) (u : CostaPhysicalHoleWeightedSource H ε hε α)
    (q : Plane → CostaParameterTorus) (x : Plane)
    (hq : ContMDiffAt 𝓘(ℝ, Plane) 𝓘(ℝ, ℂ) 2 q x)
    (hi : q x ∈ interior (costaPhysicalHoleDomain ε)) :
    ∃ g : Plane → ℂ, ContDiffAt ℝ 2 g x ∧ g x ∈ costaPhysicalHoleInteriorLift ε ∧
      costaTorusProjection (g x) = q x ∧
      (fun y => D.deform (costaChallengeWeightedValue H ε hε α u) (q y)) =ᶠ[𝓝 x]
        costaMeridianLift D H ε hε α u ∘ g := by
  obtain ⟨U,hU,hqU,L,_,hL,hπ,_⟩ := costaTorus_exists_isometric_lift_neighborhood (q x)
  have hl (p) (hp : p ∈ U) (ht : p ∈ interior (costaPhysicalHoleDomain ε)) :
      L p ∈ costaPhysicalHoleInteriorLift ε := by
    change costaTorusProjection (L p) ∈ interior (costaPhysicalHoleDomain ε)
    rwa [hπ p hp]
  refine ⟨L ∘ q, contMDiffAt_iff_contDiffAt.mp
    (((hL.contMDiffAt (hU.mem_nhds hqU)).of_le (by norm_num)).comp x hq),
    hl _ hqU hi,hπ _ hqU,?_⟩
  filter_upwards [hq.continuousAt.preimage_mem_nhds (hU.mem_nhds hqU),
    hq.continuousAt.preimage_mem_nhds (isOpen_interior.mem_nhds hi)] with y hy ht
  have hz := hl (q y) hy ht
  simp only [Function.comp_apply,costaMeridianLift,costaArticleSectionKernel,
    CostaBackground.deform,costaChallenge_projection,hπ _ hy]
  suffices costaChallengeWeightedValue H ε hε α u (q y) = costaTimeReading H ε hε α u (L (q y)) by
    rw [this]
  unfold costaTimeReading
  rw [show openLiftReading _ _ _ (L (q y)) = _ from openLiftReading_mem _ _ _ ⟨_,hz⟩]
  unfold costaChallengeWeightedValue
  split
  case isFalse hn => exact (hn (interior_subset (show q y ∈ interior _ from ht))).elim
  apply congrArg (costaPhysicalHoleWeightedSourceValue H ε hε α u)
  exact Subtype.ext (hπ _ hy).symm

theorem costaChallenge_lift_surjective (f : ℂ → Space) (g : Plane → ℂ) (x : Plane) (r : ℝ)
    (F : Plane → Space) (he : F =ᶠ[𝓝 x] r • (f ∘ g))
    (hf : ContDiffAt ℝ 2 f (g x)) (hg : ContDiffAt ℝ 2 g x)
    (hi : Function.Injective (fderiv ℝ F x)) :
    Function.Surjective (fderiv ℝ g x) := by
  have h : Function.Injective (fderiv ℝ g x).toLinearMap ↔ Function.Surjective (fderiv ℝ g x).toLinearMap := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (show Module.finrank ℝ Plane = Module.finrank ℝ ℂ by simp [Plane])
    )
  apply h.mp
  intro a b hab
  change fderiv ℝ g x a = fderiv ℝ g x b at hab
  apply hi
  rw [he.fderiv_eq,fderiv_const_smul_field,Pi.smul_apply,
    fderiv_comp x (hf.differentiableAt (by norm_num)) (hg.differentiableAt (by norm_num))]
  simp only [smul_apply,ContinuousLinearMap.comp_apply,hab]

end SteklovLean.Costa
