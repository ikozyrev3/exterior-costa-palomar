module

public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.Conformal.InnerProduct
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.ContDiff.WithLp
public import Mathlib.Analysis.Calculus.ContDiffHolder.Pointwise
public import Mathlib.Analysis.Calculus.FDeriv.Extend
public import Mathlib.Analysis.Calculus.FDeriv.Norm
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Mathlib.Analysis.Complex.BorelCaratheodory
public import Mathlib.Analysis.Complex.Harmonic.Liouville
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.Analysis.Convex.Measure
public import Mathlib.Analysis.Distribution.Sobolev
public import Mathlib.Analysis.Meromorphic.TrailingCoefficient
public import Mathlib.Analysis.Normed.Lp.SmoothApprox
public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.Geometry.Manifold.IntegralCurve.UniformTime
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
public import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.DistLEIntegral
public import Mathlib.MeasureTheory.SpecificCodomains.Pi
public import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
public import Mathlib.Topology.TietzeExtension
public import SteklovLean.Costa.SmoothCanonicalBoundaryTangent

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open Filter Set FormalMultilinearSeries
open scoped Topology NNReal
set_option maxHeartbeats 1000000

theorem costaArticle_extend_analytic_curve (γ : ℝ → ℂ) (hg : AnalyticAt ℝ γ 0) :
    ∃ f : ℂ → ℂ, AnalyticAt ℂ f 0 ∧ (∀ᶠ t : ℝ in 𝓝 0, f t = γ t) ∧
      deriv f 0 = deriv γ 0 := by
  obtain ⟨p,r,hp⟩ := hg
  let q := ofScalars ℂ p.coeff
  obtain ⟨a,ha,har⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hp.r_pos
  have ht := p.summable_norm_mul_pow (har.trans_le hp.r_le)
  have hq : 0 < q.radius := by
    apply ha.trans_le
    apply q.le_radius_of_summable_nnnorm
    rw [← NNReal.summable_coe]
    simp only [NNReal.coe_mul,NNReal.coe_pow,coe_nnnorm]
    refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) ht
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    rw [ofScalars_norm]
    simpa only [coeff,Pi.one_def,norm_one,Finset.prod_const_one,mul_one] using (p n).le_opNorm (fun _ => (1 : ℝ))
  have hf := (q.hasFPowerSeriesOnBall hq).analyticAt
  have he : ∀ᶠ t : ℝ in 𝓝 0, q.sum t = γ t := by
    filter_upwards [Metric.eball_mem_nhds (0 : ℝ) hp.r_pos] with t ht
    have h := hp.hasSum ht
    rw [zero_add] at h
    unfold FormalMultilinearSeries.sum
    refine Eq.trans (tsum_congr (g := fun n => (p n) fun _ => t) ?_) h.tsum_eq
    intro n
    unfold q
    rw [ofScalars_apply_eq,apply_eq_pow_smul_coeff,smul_eq_mul,mul_comm,
      Complex.real_smul,Complex.ofReal_pow]
  refine ⟨q.sum,hf,he,?_⟩
  have hd := hf.differentiableAt.hasDerivAt
  rw [← Complex.ofReal_zero] at hd
  have heq : (fun t : ℝ => q.sum t) =ᶠ[𝓝 0] γ := he
  simpa only [Complex.ofReal_zero] using (hd.comp_ofReal.congr_of_eventuallyEq heq.symm).deriv.symm

theorem analytic_inverse_chart {𝕜 : Type} [NontriviallyNormedField 𝕜]
    [CompleteSpace 𝕜] {f : ℂ → ℂ} [NormedSpace 𝕜 ℂ] [FiniteDimensional 𝕜 ℂ]
    {x : ℂ} (h : AnalyticAt 𝕜 f x) (hi : Function.Injective (fderiv 𝕜 f x)) :
    ∃ e : OpenPartialHomeomorph ℂ ℂ, ⇑e = f ∧ x ∈ e.source ∧
      AnalyticAt 𝕜 (⇑e.symm) (f x) := by
  let L := fderiv 𝕜 f x
  have hinj : Function.Injective L.toLinearMap := hi
  let i := ContinuousLinearEquiv.ofBijective L (LinearMap.ker_eq_bot.mpr hinj)
    (LinearMap.range_eq_top.mpr (LinearMap.injective_iff_surjective.mp hinj))
  have hd : HasStrictFDerivAt f (i : ℂ →L[𝕜] ℂ) x := h.hasStrictFDerivAt
  let e := hd.toOpenPartialHomeomorph f
  have hx : x ∈ e.source := hd.mem_toOpenPartialHomeomorph_source
  refine ⟨e,rfl,hx,e.analyticAt_symm (i := i) (e.map_source hx) ?_ ?_⟩
  · rw [show e.symm (f x) = x from e.left_inv hx]
    exact h
  · rw [show e.symm (f x) = x from e.left_inv hx]
    rfl

theorem costaArticle_curve_conformal_chart (γ : ℝ → ℂ) (hg : AnalyticAt ℝ γ 0)
    (hn : deriv γ 0 ≠ 0) :
    ∃ e : OpenPartialHomeomorph ℂ ℂ, (0 : ℂ) ∈ e.source ∧ e 0 = γ 0 ∧
      AnalyticAt ℂ (⇑e) 0 ∧ AnalyticAt ℂ (⇑e.symm) (γ 0) ∧
      deriv (⇑e) 0 = deriv γ 0 ∧ ∀ᶠ t : ℝ in 𝓝 0, e t = γ t := by
  obtain ⟨f,hf,he,hd⟩ := costaArticle_extend_analytic_curve γ hg
  have hz : f 0 = γ 0 := by simpa using he.self_of_nhds
  have hi : Function.Injective (fderiv ℂ f 0) := by
    rw [hf.differentiableAt.hasDerivAt.hasFDerivAt.fderiv,hd]
    intro a b hab
    exact mul_right_cancel₀ hn hab
  obtain ⟨e,rfl,h0,ha⟩ := analytic_inverse_chart hf hi
  exact ⟨e,h0,hz,hf,hz ▸ ha,hd,he⟩

lemma rotated_kernel {L : ℂ →L[ℝ] ℝ} (hl : L ≠ 0)
    {z : ℂ} (hz : L z = 0) (hi : L (Complex.I * z) = 0) : z = 0 := by
  by_contra hn
  apply hl
  ext w
  let a := w / z
  have he : w = a.re • z + a.im • (Complex.I * z) := by
    rw [Complex.real_smul,Complex.real_smul,← mul_assoc,← add_mul,Complex.re_add_im]
    exact (div_mul_cancel₀ w hn).symm
  rw [he,map_add,map_smul,map_smul,hz,hi,smul_zero,smul_zero,add_zero]
  rfl

theorem costaArticle_analytic_level_curve (φ : ℂ → ℝ) (x : ℂ)
    (hφ : AnalyticAt ℝ φ x) (hl : fderiv ℝ φ x ≠ 0) :
    ∃ γ : ℝ → ℂ, AnalyticAt ℝ γ 0 ∧ γ 0 = x ∧ deriv γ 0 ≠ 0 ∧
      (∀ᶠ t in 𝓝 0, φ (γ t) = φ x) ∧ fderiv ℝ φ x (Complex.I * deriv γ 0) = 1 := by
  let L := fderiv ℝ φ x
  let R := Complex.I • (ContinuousLinearMap.id ℝ ℂ)
  let A := L.comp R
  let F := fun w : ℂ => ((A w - A x : ℝ) : ℂ) + ((φ w - φ x : ℝ) : ℂ) * Complex.I
  have hf : AnalyticAt ℝ F x :=
    ((Complex.ofRealCLM.analyticAt _).comp ((A.analyticAt x).sub analyticAt_const)).add
      (((Complex.ofRealCLM.analyticAt _).comp (hφ.sub analyticAt_const)).mul analyticAt_const)
  have hz : F x = 0 := by simp [F]
  have hd := ((Complex.ofRealCLM.hasFDerivAt).comp x (A.hasFDerivAt.sub_const (A x))).add
    (((Complex.ofRealCLM.hasFDerivAt).comp x
      (hφ.differentiableAt.hasFDerivAt.sub_const (φ x))).mul_const Complex.I)
  have he (z : ℂ) : fderiv ℝ F x z = (A z : ℂ) + (L z : ℂ) * Complex.I := by
    rw [mul_comm _ Complex.I]
    exact DFunLike.congr_fun hd.fderiv z
  have hinj : Function.Injective (fderiv ℝ F x) := by
    intro a b hab
    have h : fderiv ℝ F x (a-b) = 0 := by rw [map_sub,hab,sub_self]
    rw [he] at h
    apply sub_eq_zero.mp
    apply rotated_kernel hl
    · simpa [L] using congrArg Complex.im h
    · change A (a-b) = 0
      simpa using congrArg Complex.re h
  obtain ⟨e,hef,hx,ha⟩ := analytic_inverse_chart hf hinj
  rw [hz] at ha
  have hex : e x = 0 := by rw [hef,hz]
  have hγ : e.symm 0 = x := hex ▸ e.left_inv hx
  let γ := fun t : ℝ => e.symm t
  have hg : AnalyticAt ℝ γ 0 := by
    have h := ha
    rw [← Complex.ofReal_zero] at h
    exact h.comp (Complex.ofRealCLM.analyticAt 0)
  have hmem : (0 : ℂ) ∈ e.target := hex ▸ e.map_source hx
  have hi : ∀ᶠ t : ℝ in 𝓝 0, F (γ t) = t := by
    have ht : Tendsto Complex.ofReal (𝓝 0) (𝓝 0) := by
      simpa using (Complex.continuous_ofReal.tendsto 0)
    filter_upwards [ht (e.open_target.mem_nhds hmem)] with t ht'
    rw [← hef]
    exact e.right_inv ht'
  have hγ0 : γ 0 = x := by simpa [γ] using hγ
  have hA : A (deriv γ 0) = 1 := by
    have hh : (fun t => A (γ t) - A x) =ᶠ[𝓝 0] id := by
      filter_upwards [hi] with t ht
      simpa [F] using congrArg Complex.re ht
    have d := (A.hasFDerivAt.comp_hasDerivAt 0 hg.differentiableAt.hasDerivAt).sub_const (A x)
    exact (d.congr_of_eventuallyEq hh.symm).unique (hasDerivAt_id _)
  refine ⟨γ,hg,hγ0,?_,?_,hA⟩
  · intro h
    simp [h] at hA
  · filter_upwards [hi] with t ht
    simpa [F,sub_eq_zero] using congrArg Complex.im ht

theorem costaArticle_conformal_level_chart (φ : ℂ → ℝ) (x : ℂ)
    (hφ : AnalyticAt ℝ φ x) (hl : fderiv ℝ φ x ≠ 0) :
    ∃ e : OpenPartialHomeomorph ℂ ℂ, (0 : ℂ) ∈ e.source ∧ e 0 = x ∧
      AnalyticAt ℂ (⇑e) 0 ∧ AnalyticAt ℂ (⇑e.symm) x ∧ deriv (⇑e) 0 ≠ 0 ∧
      fderiv ℝ φ x (Complex.I * deriv (⇑e) 0) = 1 ∧
      ∀ᶠ z in 𝓝 (0 : ℂ), (φ x ≤ φ (e z) ↔ 0 ≤ z.im) ∧
        (φ x < φ (e z) ↔ 0 < z.im) ∧ (φ (e z) = φ x ↔ z.im = 0) := by
  obtain ⟨γ,hg,h0,hn,hγ,hd⟩ := costaArticle_analytic_level_curve φ x hφ hl
  obtain ⟨e,hs,he,ha,hb,hder,ht⟩ := costaArticle_curve_conformal_chart γ hg hn
  rw [h0] at he hb
  rw [← hder] at hn hd
  refine ⟨e,hs,he,ha,hb,hn,hd,?_⟩
  have hf : AnalyticAt ℝ (φ ∘ e) 0 :=
    (show AnalyticAt ℝ φ (e 0) by rw [he]; exact hφ).comp ha.restrictScalars
  let L := fderiv ℝ (φ ∘ e) 0
  have hL : L Complex.I = 1 := by
    have hp : HasFDerivAt φ (fderiv ℝ φ x) (e 0) := by
      rw [he]
      exact hφ.differentiableAt.hasFDerivAt
    unfold L
    rw [(hp.comp 0 (ha.differentiableAt.hasDerivAt.hasFDerivAt.restrictScalars ℝ)).fderiv]
    exact hd
  have hr : Tendsto Complex.re (𝓝 0) (𝓝 0) := by simpa using Complex.continuous_re.tendsto 0
  have hm : Tendsto (fun z : ℂ => (z,(z.re : ℂ))) (𝓝 0) (𝓝 (0,0)) := by
    have hc : Continuous (fun z : ℂ => (z,(z.re : ℂ))) := by fun_prop
    simpa using hc.tendsto 0
  filter_upwards [hm (hf.hasStrictFDerivAt.isLittleO.bound (show (0:ℝ) < 1/2 by norm_num)),
    hr.eventually ht,hr.eventually hγ] with z hz h1 h2
  change ‖φ (e z) - φ (e z.re) - L (z - z.re)‖ ≤ (1:ℝ)/2 * ‖z - z.re‖ at hz
  have hi : z - (z.re : ℂ) = z.im • Complex.I := by
    rw [Complex.real_smul,sub_eq_iff_eq_add,add_comm,Complex.re_add_im]
  rw [hi,h1,h2,map_smul,hL,smul_eq_mul,mul_one,norm_smul,Complex.norm_I,mul_one,
    Real.norm_eq_abs,Real.norm_eq_abs] at hz
  rcases lt_trichotomy z.im 0 with h|h|h
  · rw [abs_of_neg h,abs_le] at hz
    exact ⟨by constructor <;> intro <;> linarith,by constructor <;> intro <;> linarith,
      by constructor <;> intro <;> linarith⟩
  · simp [h,abs_le] at hz
    simp [h,show φ (e z) = φ x by linarith]
  · rw [abs_of_pos h,abs_le] at hz
    exact ⟨by constructor <;> intro <;> linarith,by constructor <;> intro <;> linarith,
      by constructor <;> intro <;> linarith⟩

local notation "π₀" => costaTorusProjection
local notation "S" => costaInvariantTorusSaddleScale

theorem costaArticle_scale_sq_analytic :
    AnalyticAt ℝ (fun z => (S (π₀ z)) ^ 2) omega := by
  have hc (j : Fin 3) : AnalyticAt ℝ (fun z => saddleParametrization z j) omega :=
    (Complex.reCLM.analyticAt _).comp (analyticAt_saddlePrimitive_coord j).restrictScalars
  have h := ((hc 0).pow 2).add ((hc 1).pow 2) |>.add ((hc 2).pow 2)
  apply h.congr
  filter_upwards [costaInvariantTorusSaddleScale_lift_eq_position_germ,
    costaGlobalParametrization_eq_saddle] with z hz hg
  have he : costaEuclideanCover z = WithLp.toLp 2 (saddleParametrization z) := by
    change costaAmbientCoordinates (costaGlobalParametrization z) = _
    rw [hg]
    rfl
  change S (π₀ z) = ‖costaEuclideanCover z‖ at hz
  rw [hz,he,PiLp.norm_sq_eq_of_L2]
  simp [Fin.sum_univ_succ,add_assoc]

theorem costaArticle_physical_conformal_chart (H : HoffmanMeeks1985CostaEmbeddedness) :
    ∃ δ > 0, ∀ s : ℝ, 0 < s → s < δ → ∀ q : CostaPhysicalHoleBoundary s,
      ∃ e : OpenPartialHomeomorph ℂ ℂ, (0 : ℂ) ∈ e.source ∧ π₀ (e 0) = q.val ∧
        AnalyticAt ℂ (⇑e) 0 ∧ AnalyticAt ℂ (⇑e.symm) (e 0) ∧ deriv (⇑e) 0 ≠ 0 ∧
        2 * s * costaBoundaryFlatLevelCovector s q (Complex.I * deriv (⇑e) 0) = 1 ∧
        ∀ᶠ z in 𝓝 (0 : ℂ), (π₀ (e z) ∈ costaPhysicalHoleDomain s ↔ 0 ≤ z.im) ∧
          (s < S (π₀ (e z)) ↔ 0 < z.im) ∧ (S (π₀ (e z)) = s ↔ z.im = 0) := by
  let F := S ∘ π₀
  let φ := fun z => (F z) ^ 2
  have hN : {z | AnalyticAt ℝ φ z} ∈ 𝓝 omega :=
    costaArticle_scale_sq_analytic.eventually_analyticAt
  obtain ⟨δ,hδ,hl⟩ := costa_saddle_two_sided_sublevel_identification H
    (isCoveringMap_costaTorusProjection.isOpenMap.image_mem_nhds hN)
  refine ⟨min δ (costaBoundaryNormalRadius H),lt_min hδ (costaBoundaryNormalRadius_pos H),?_⟩
  intro s hs hd q
  obtain ⟨hd',hn⟩ := lt_min_iff.mp hd
  have hq := costaPhysicalBoundary_scale_eq s q
  obtain ⟨x,hx,hπ⟩ := (hl.2 q.val (hq.le.trans hd'.le)).1
  have hfx : F x = s := by simp [F,hπ,hq]
  have hc : costaBoundaryFlatLevelCovector s q = fderiv ℝ F x :=
    costaBoundaryFlatLevelCovector_eq_lift_derivative s hs q x hπ
  have hne := costaBoundaryFlatLevelCovector_ne_zero H s hs hn q
  have hdf : DifferentiableAt ℝ F x := by
    by_contra h
    exact hne (hc.trans (fderiv_zero_of_not_differentiableAt h))
  have hdφ : fderiv ℝ φ x = (2*s) • costaBoundaryFlatLevelCovector s q := by
    unfold φ
    simp only [sq]
    change fderiv ℝ (F * F) x = _
    rw [(hdf.hasFDerivAt.mul hdf.hasFDerivAt).fderiv,hfx,hc,two_mul,add_smul]
  have hne' : fderiv ℝ φ x ≠ 0 := by
    rw [hdφ]
    exact smul_ne_zero (by positivity) hne
  obtain ⟨e,he,h0,ha,hb,hd,h1,h2⟩ := costaArticle_conformal_level_chart φ x hx hne'
  rw [hdφ] at h1
  refine ⟨e,he,(congrArg π₀ h0).trans hπ,ha,by rw [h0]; exact hb,hd,h1,?_⟩
  have hp : ContinuousAt (F ∘ e) 0 :=
    (costaInvariantTorusSaddleScale_continuous.comp
      isCoveringMap_costaTorusProjection.continuous).continuousAt.comp ha.continuousAt
  have hp' : 0 < (F ∘ e) 0 := by rw [Function.comp_apply,h0,hfx]; exact hs
  filter_upwards [h2,hp.eventually (lt_mem_nhds hp')] with z hz hz'
  change 0 < F (e z) at hz'
  unfold φ at hz
  rw [hfx,sq_le_sq₀ hs.le hz'.le,sq_lt_sq₀ hs.le hz'.le,
    sq_eq_sq₀ hz'.le hs.le] at hz
  exact hz

end SteklovLean.Costa
