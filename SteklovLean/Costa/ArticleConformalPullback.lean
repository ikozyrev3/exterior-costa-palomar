module

public import Mathlib.RingTheory.Complex
public import SteklovLean.Costa.ArticleCompactTests
public import SteklovLean.Costa.ArticleConformalStraightening

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open MeasureTheory InnerProductSpace Laplacian Filter Set
open scoped Topology
set_option maxHeartbeats 1000000

theorem costaArticle_holomorphic_jacobian {e : ℂ → ℂ} {x : ℂ}
    (he : DifferentiableAt ℂ e x) :
    (fderiv ℝ e x).det = ‖deriv e x‖ ^ 2 := by
  rw [(he.hasDerivAt.hasFDerivAt.restrictScalars ℝ).fderiv]
  simp [ContinuousLinearMap.det,LinearMap.det_restrictScalars,
    Algebra.norm_complex_eq,Complex.normSq_eq_norm_sq]

lemma trace_mul (B : ℂ →L[ℝ] (ℂ →L[ℝ] ℝ)) (a : ℂ) :
    B a a + B (Complex.I * a) (Complex.I * a) =
      ‖a‖ ^ 2 * (B 1 1 + B Complex.I Complex.I) := by
  have hr : a.re • (1 : ℂ) + a.im • Complex.I = a := by
    simp only [Complex.real_smul,mul_one,Complex.re_add_im]
  have hi : (-a.im) • (1 : ℂ) + a.re • Complex.I = Complex.I * a := by
    apply Complex.ext <;> simp [Complex.real_smul]
  rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply,← hi]
  conv_lhs => lhs; rw [← hr]
  simp only [map_add,map_smul,add_apply,smul_apply,
    smul_eq_mul]
  ring

theorem costaArticle_holomorphic_laplacian {e : ℂ → ℂ} {x : ℂ} {f : ℂ → ℝ}
    (he : AnalyticAt ℂ e x) (hf : ContDiffAt ℝ 2 f (e x)) :
    Δ (f ∘ e) x = ‖deriv e x‖ ^ 2 * Δ f (e x) := by
  have hc : ContDiffAt ℝ 2 e x := he.harmonicAt.1
  have ht := he.harmonicAt.2.self_of_nhds
  rw [laplacian_eq_iteratedFDeriv_complexPlane] at ht
  change iteratedFDeriv ℝ 2 e x ![1,1] + iteratedFDeriv ℝ 2 e x ![Complex.I,Complex.I] = 0 at ht
  rw [← hessian_diagonal_eq_iteratedFDeriv_two hc,
    ← hessian_diagonal_eq_iteratedFDeriv_two hc] at ht
  have h := fderiv_hessian_trace_comp hf hc 1 Complex.I ht
  rw [hessian_diagonal_eq_iteratedFDeriv_two (hf.comp x hc),
    hessian_diagonal_eq_iteratedFDeriv_two (hf.comp x hc),
    hessian_diagonal_eq_iteratedFDeriv_two hf,hessian_diagonal_eq_iteratedFDeriv_two hf,
    (he.differentiableAt.hasDerivAt.hasFDerivAt.restrictScalars ℝ).fderiv] at h
  rw [laplacian_eq_iteratedFDeriv_complexPlane,laplacian_eq_iteratedFDeriv_complexPlane]
  refine h.trans ?_
  simp only [iteratedFDeriv_two_apply,Matrix.cons_val_zero,Matrix.cons_val_one]
  have h1 : (ContinuousLinearMap.toSpanSingleton ℂ (deriv e x)).restrictScalars ℝ 1 =
      deriv e x := one_mul _
  rw [h1]
  exact trace_mul (fderiv ℝ (fderiv ℝ f) (e x)) (deriv e x)

theorem costaArticle_holomorphic_transposition_volume
    (e : ℂ → ℂ) (D : Set ℂ) (hD : MeasurableSet D)
    (he : ∀ x ∈ D, AnalyticAt ℂ e x) (hi : InjOn e D)
    (u V f w : ℂ → ℝ) (hw : ∀ x ∈ D, ContDiffAt ℝ 2 w (e x)) :
    (∫ y in e '' D, (Δ w y + V y * w y) * u y - f y * w y) =
      ∫ x in D, (Δ (w ∘ e) x + ‖deriv e x‖ ^ 2 * V (e x) * w (e x)) * u (e x) -
        ‖deriv e x‖ ^ 2 * f (e x) * w (e x) := by
  have hd : ∀ x ∈ D, HasFDerivWithinAt e (fderiv ℝ e x) D x :=
    fun x hx => ((he x hx).restrictScalars (𝕜 := ℝ)).differentiableAt.hasFDerivAt.hasFDerivWithinAt
  rw [integral_image_eq_integral_abs_det_fderiv_smul volume hD hd hi]
  apply setIntegral_congr_fun hD
  intro x hx
  dsimp only
  rw [costaArticle_holomorphic_jacobian (he x hx).differentiableAt,
    abs_of_nonneg (sq_nonneg _),smul_eq_mul,
    costaArticle_holomorphic_laplacian (he x hx) (hw x hx)]
  ring

theorem costaArticle_inward_chart_vector (B : ℂ →L[ℝ] ℝ) (a : ℂ)
    (ht : B a = 0) (hi : 0 < B (Complex.I * a)) :
    Complex.I * a = (-‖a‖) • complexCovectorUnitOutward B := by
  have hn : 0 < ‖a‖ := norm_pos_iff.mpr (by intro h; simp [h] at hi)
  let d := ‖a‖⁻¹ • (Complex.I * a)
  have hd : ‖d‖ = 1 := by
    simp [d,hn.ne']
  have hr : 0 < B d := by
    rw [show d = ‖a‖⁻¹ • (Complex.I * a) from rfl,map_smul,smul_eq_mul]
    exact mul_pos (inv_pos.mpr hn) hi
  have h : (0 : ℝ) • d + ‖a‖ • (Complex.I * d) = -a := by
    rw [zero_smul,zero_add,← mul_smul_comm]
    unfold d
    rw [smul_inv_smul₀ hn.ne',← mul_assoc,Complex.I_mul_I,neg_one_mul]
  have he := complexCovectorUnitOutward_eq_polar_tangent B d 0 ‖a‖ hd hn
    (by rw [h,map_neg,ht,neg_zero]) hr
  rw [he,h,norm_neg,mul_neg,smul_neg,smul_neg,neg_smul,neg_neg,smul_inv_smul₀ hn.ne']

theorem costaArticle_conformal_normal_derivative {e : ℂ → ℂ} {x : ℂ}
    (he : DifferentiableAt ℂ e x) (B : ℂ →L[ℝ] ℝ)
    (ht : B (deriv e x) = 0) (hi : 0 < B (Complex.I * deriv e x))
    {w : ℂ → ℝ} (hw : DifferentiableAt ℝ w (e x)) :
    fderiv ℝ (w ∘ e) x Complex.I =
      -‖deriv e x‖ * fderiv ℝ w (e x) (complexCovectorUnitOutward B) := by
  rw [(hw.hasFDerivAt.comp x (he.hasDerivAt.hasFDerivAt.restrictScalars ℝ)).fderiv]
  change fderiv ℝ w (e x) (Complex.I * deriv e x) = _
  rw [costaArticle_inward_chart_vector B _ ht hi,map_smul,smul_eq_mul]

local notation "π₀" => costaTorusProjection
local notation "S" => costaInvariantTorusSaddleScale
local notation "B" => costaBoundaryFlatLevelCovector

open Manifold
open scoped Manifold ContDiff

theorem costaArticle_conformal_boundary_segment (H : HoffmanMeeks1985CostaEmbeddedness) :
    ∃ δ > 0, ∀ s : ℝ, 0 < s → s < δ → ∀ q : CostaPhysicalHoleBoundary s,
      ∃ e : OpenPartialHomeomorph ℂ ℂ, (0 : ℂ) ∈ e.source ∧ π₀ (e 0) = q.val ∧
        AnalyticAt ℂ (⇑e) 0 ∧ AnalyticAt ℂ (⇑e.symm) (e 0) ∧
        (∀ᶠ z in 𝓝 (0 : ℂ), π₀ (e z) ∈ costaPhysicalHoleDomain s ↔ 0 ≤ z.im) ∧
        ∀ᶠ t : ℝ in 𝓝 0, AnalyticAt ℂ (⇑e) t ∧
          ∃ p : CostaPhysicalHoleBoundary s, π₀ (e t) = p.val ∧
            B s p (deriv (⇑e) t) = 0 ∧ 0 < B s p (Complex.I * deriv (⇑e) t) := by
  obtain ⟨δ,hδ,h⟩ := costaArticle_physical_conformal_chart H
  refine ⟨δ,hδ,?_⟩
  intro s hs hd q
  obtain ⟨e,he,hq,ha,hb,_,hn,ho⟩ := h s hs hd q
  refine ⟨e,he,hq,ha,hb,ho.mono (fun _ h => h.1),?_⟩
  let F := S ∘ π₀
  have hc : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ S (π₀ (e 0)) := by
    rw [hq]
    exact costaPhysicalBoundary_level_contMDiffAt s hs q
  have hf : ContDiffAt ℝ 2 F (e 0) :=
    (hc.comp (e 0) (contMDiff_costaTorusProjection (e 0))).contDiffAt.of_le (by simp)
  have hc' : ContinuousAt (fun z => fderiv ℝ F (e z) (Complex.I * deriv (⇑e) z)) 0 :=
    ((hf.fderiv_right (m := 1) (by norm_num)).continuousAt.comp ha.continuousAt).clm_apply
      (continuousAt_const.mul ha.deriv.continuousAt)
  have hpos : 0 < fderiv ℝ F (e 0) (Complex.I * deriv (⇑e) 0) := by
    rw [← costaBoundaryFlatLevelCovector_eq_lift_derivative s hs q _ hq]
    exact pos_of_mul_pos_right (by rw [hn]; norm_num) (by positivity)
  have ht : Tendsto Complex.ofReal (𝓝 0) (𝓝 0) := by simpa using Complex.continuous_ofReal.tendsto 0
  have haxis : ∀ᶠ t : ℝ in 𝓝 0, F (e t) = s :=
    (ht.eventually ho).mono fun _ hz => hz.2.2.mpr (Complex.ofReal_im _)
  filter_upwards [ht.eventually ha.eventually_analyticAt,ht.eventually ho.eventually_nhds,
    ht.eventually (hc'.eventually (lt_mem_nhds hpos)),haxis.eventually_nhds,
    ht.eventually (ha.continuousAt.eventually (hf.eventually (by norm_num)))]
    with t hat hot hpt het hft
  have hmem : π₀ (e t) ∈ costaPhysicalHoleDomain s :=
    (hot.self_of_nhds.1).mpr (by simp)
  have hfr : π₀ (e t) ∈ frontier (costaPhysicalHoleDomain s) := by
    apply (mem_frontier_iff_notMem_interior hmem).mpr
    intro hi
    have ht' : ContinuousAt (π₀ ∘ e) (t : ℂ) :=
      isCoveringMap_costaTorusProjection.continuous.continuousAt.comp hat.continuousAt
    have hline : Tendsto (fun r : ℝ => (t : ℂ) - r * Complex.I) (𝓝[>] 0) (𝓝 (t : ℂ)) := by
      have hcont : Continuous (fun r : ℝ => (t : ℂ) - r * Complex.I) := by fun_prop
      simpa using (hcont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    have hr0 : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r := self_mem_nhdsWithin
    obtain ⟨r,hr,hr',hr''⟩ := (hr0.and ((hline.eventually hot).and
      (hline.eventually (ht'.eventually (show costaPhysicalHoleDomain s ∈ 𝓝 (π₀ (e t)) from mem_interior_iff_mem_nhds.mp hi))))).exists
    have hnon := hr'.1.mp hr''
    simp at hnon
    exact (not_lt.mpr hnon) hr
  let p : CostaPhysicalHoleBoundary s := ⟨_,hfr⟩
  refine ⟨hat,p,rfl,?_,?_⟩
  · rw [costaBoundaryFlatLevelCovector_eq_lift_derivative s hs p (e t) rfl]
    have d := (hft.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t
      hat.differentiableAt.hasDerivAt.comp_ofReal
    have hconst : (F ∘ fun r : ℝ => e r) =ᶠ[𝓝 t] fun _ => s := het
    exact (d.congr_of_eventuallyEq hconst.symm).unique (hasDerivAt_const _ _)
  · rw [costaBoundaryFlatLevelCovector_eq_lift_derivative s hs p (e t) rfl]
    exact hpt

open scoped NNReal
attribute [local instance] boundaryHessianCovectorNormedAddCommGroup boundaryHessianCovectorNormedSpace
  boundaryHessianTensorNormedAddCommGroup boundaryHessianTensorNormedSpace
  weightedRobinSourceNormedAddCommGroup weightedRobinSourceNormedSpace

theorem costaArticle_conformal_robin_test
    (H : HoffmanMeeks1985CostaEmbeddedness) (s : ℝ) (hs : 0 < s)
    (hn : s < costaBoundaryNormalRadius H) (α : ℝ≥0)
    (u : costaCompactC2ScalarDomain) (hh : MemHolder α (costaCompactC2Hessian u))
    (e : ℂ → ℂ) (t : ℝ) (he : AnalyticAt ℂ e t)
    (q : CostaPhysicalHoleBoundary s) (hq : π₀ (e t) = q.val)
    (ht : B s q (deriv e t) = 0) (hi : 0 < B s q (Complex.I * deriv e t)) :
    let ha := hn.trans_le (costaBoundaryNormalRadius_le H)
    let ρ := Real.exp (costaConformalLogFactor (costaPhysicalBoundaryToRegular H s ha q))
    let w := (u.val ∘ π₀) ∘ e
    ‖deriv e t‖ * ρ * costaWeightedSourceBoundaryRobinContinuousOperator H s hs hn α
      (costaArticleCompactTest H s hs α u hh) q =
      -fderiv ℝ w t Complex.I + ‖deriv e t‖ * ρ * s⁻¹ * w t := by
  intro ha ρ w
  have hw := costaCompactC2Gradient_hasFDerivAt u (e t)
  have hd := costaArticle_conformal_normal_derivative he.differentiableAt (B s q)
    ht hi hw.differentiableAt
  rw [hw.fderiv,hq] at hd
  have hv : w t = u.val q.val := congrArg u.val hq
  rw [costaArticleCompactTest_robin,hv,hd,Real.exp_neg]
  change ‖deriv e t‖ * ρ * (ρ⁻¹ * _ + _) = _
  have hp : ρ ≠ 0 := (Real.exp_pos _).ne'
  unfold costaBoundaryFlatOutwardNormal
  field_simp

end SteklovLean.Costa
