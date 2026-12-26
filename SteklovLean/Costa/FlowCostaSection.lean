module

public import SteklovLean.Costa.ArticleMeridianC2HessianDerivative
public import SteklovLean.Costa.FlowCostaJacobi
public import SteklovLean.Costa.FlowTimeVariation

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open Complex InnerProductSpace Laplacian Filter
open scoped RealInnerProductSpace Topology

theorem costaFlow_section_tangent (K : ℂ × ℝ → CostaAmbient) (u : ℂ → ℝ)
    (z a : ℂ) (hu : ContDiffAt ℝ 2 u z) (hk : ContDiffAt ℝ 3 K (z,0)) :
    HasDerivAt (fun t : ℝ => fderiv ℝ (fun x => K (x,t*u x)) z a)
      (fderiv ℝ (fun x => fderiv ℝ K (x,0) (0,u x)) z a) 0 := by
  have hd := (hk.fderiv_right (m := 2) (by norm_num)).differentiableAt (by norm_num)
  have hS := (hasFDerivAt_id (𝕜 := ℝ) z).prodMk (hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) z)
  have hB := (hasFDerivAt_const (𝕜 := ℝ) (0 : ℂ) z).prodMk
    (hu.differentiableAt (by norm_num)).hasFDerivAt
  have hv := ((hd.hasFDerivAt.comp z hS).clm_apply hB).fderiv
  change fderiv ℝ (fun x => fderiv ℝ K (x,0) (0,u x)) z = _ at hv
  rw [hv]
  have h := (flowTimeJet_variation K z (u z) (fderiv ℝ u z) (fderiv ℝ (fderiv ℝ u) z) hk).1 a
  rw [hk.isSymmSndFDerivAt (by norm_num) (0,u z) (a,0)] at h
  simp only [add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply, zero_apply,
    ContinuousLinearMap.flip_apply]
  rw [add_comm]
  apply h.congr_of_eventuallyEq
  have ht : Tendsto (fun t : ℝ => (z,t*u z)) (𝓝 0) (𝓝 (z,0)) := by
    have hc : ContinuousAt (fun t : ℝ => (z,t*u z)) 0 := by fun_prop
    simpa using hc.tendsto
  filter_upwards [ht.eventually (hk.eventually (by norm_num))] with t hkt
  have hs := (hasFDerivAt_id (𝕜 := ℝ) z).prodMk
    ((hu.differentiableAt (by norm_num)).hasFDerivAt.const_mul t)
  have he := ((hkt.differentiableAt (by norm_num)).hasFDerivAt.comp z hs).fderiv
  change fderiv ℝ (fun x => K (x,t*u x)) z = _ at he
  rw [he]
  rfl

/-- Scalar trace variation of the moving section, with no assumed
commutation of time and spatial derivatives. -/
theorem costaFlow_section_jacobi (q : costaRegularTorusOpen)
    (K : ℂ × ℝ → CostaAmbient) (u : ℂ → ℝ) :
    let z := Quotient.out (q : CostaParameterTorus)
    let g := costaConformalMetricFactor q
    let X := fun (t : ℝ) (x : ℂ) => K (x,t*u x)
    let D := fun t => fderiv ℝ (X t) z
    let H := fun t => fderiv ℝ (fderiv ℝ (X t)) z
    let Y := fun x => fderiv ℝ K (x,0) (0,u x)
    let w := fun y => ⟪costaGaussNormal y,Y y⟫
    ContDiffAt ℝ 2 u z → ContDiffAt ℝ 3 K (z,0) →
    (fun x => K (x,0)) =ᶠ[𝓝 z] costaEuclideanCover →
    HasDerivAt (fun t : ℝ =>
      ⟪flowGramNormal (D t 1) (D t I) (costaGaussNormal z),
        parametricCurvatureJet 1 I (D t,H t)⟫)
      (g^3 * (laplacian w z + g * costaSquaredSecondFundamentalForm q * w z)) 0 := by
  intro z g X D H Y w hu hk h0
  have hy := contDiffAt_kernel_timeRate_two K u z hu hk
  have he : X 0 =ᶠ[𝓝 z] costaEuclideanCover := by simpa [X] using h0
  have hd : D 0 = fderiv ℝ costaEuclideanCover z := he.fderiv_eq
  have hh : H 0 = fderiv ℝ (fderiv ℝ costaEuclideanCover) z :=
    (he.fderiv (𝕜 := ℝ)).fderiv_eq
  have hA (a b : ℂ) : HasDerivAt (fun t => H t a b)
      (fderiv ℝ (fderiv ℝ Y) z a b) 0 := by
    have h := hasDerivAt_kernel_hessian_moving_graph_eq_timeRate_hessian K u z a b hu hk
    simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at h
    rw [hy.isSymmSndFDerivAt (by norm_num) b a] at h
    exact h
  have h := costaFlow_trace_hasDerivAt q Y hy (fun a t => D t a)
    (fun a b t => H t a b) (by intro c; rw [hd]) (by intro c d; rw [hh])
    (fun c => costaFlow_section_tangent K u z c hu hk) hA
  simpa only [parametricCurvatureJet, smul_add, sub_add_eq_sub_sub, add_comm (H _ I 1)] using h

/-- With unit normal speed of the kernel the scalar Jacobi input is the
prescribed time function itself, including for oblique kernels. -/
theorem costaFlow_normalized_section_jacobi (q : costaRegularTorusOpen)
    (K : ℂ × ℝ → CostaAmbient) (u : ℂ → ℝ) :
    let z := Quotient.out (q : CostaParameterTorus)
    let g := costaConformalMetricFactor q
    let X := fun (t : ℝ) (x : ℂ) => K (x,t*u x)
    let D := fun t => fderiv ℝ (X t) z
    let H := fun t => fderiv ℝ (fderiv ℝ (X t)) z
    ContDiffAt ℝ 2 u z → ContDiffAt ℝ 3 K (z,0) →
    (fun x => K (x,0)) =ᶠ[𝓝 z] costaEuclideanCover →
    (∀ᶠ x in 𝓝 z, ⟪costaGaussNormal x,fderiv ℝ K (x,0) (0,1)⟫ = 1) →
    HasDerivAt (fun t : ℝ =>
      ⟪flowGramNormal (D t 1) (D t I) (costaGaussNormal z),
        parametricCurvatureJet 1 I (D t,H t)⟫)
      (g^3 * (laplacian u z + g * costaSquaredSecondFundamentalForm q * u z)) 0 := by
  intro z g X D H hu hk h0 hn
  let w := fun x => ⟪costaGaussNormal x,fderiv ℝ K (x,0) (0,u x)⟫
  have he : w =ᶠ[𝓝 z] u := by
    filter_upwards [hn] with x hx
    have e : ((0,u x) : ℂ × ℝ) = u x • ((0,1) : ℂ × ℝ) := by simp
    unfold w
    rw [e, map_smul, real_inner_smul_right, hx, mul_one]
  have hl : laplacian w z = laplacian u z := by
    simp only [laplacian_eq_iteratedFDeriv_complexPlane, iteratedFDeriv_two_apply,
      (he.fderiv (𝕜 := ℝ)).fderiv_eq (𝕜 := ℝ)]
  rw [← hl, ← he.eq_of_nhds]
  exact costaFlow_section_jacobi q K u hu hk h0

end SteklovLean.Costa
