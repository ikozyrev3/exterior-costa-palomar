module

public import Mathlib.Analysis.Complex.BorelCaratheodory
public import Mathlib.Analysis.Complex.Harmonic.Liouville
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.Analysis.Normed.Module.Normalize
public import Mathlib.Basic.Real.Sign
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
public import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff
public import Mathlib.RingTheory.Complex
public import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
public import Mathlib.Topology.TietzeExtension
public import SteklovLean.Costa.FlowResidualContinuity

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

noncomputable section
namespace SteklovLean.Costa
open CostaChallenge Filter
open scoped Topology ContDiff RealInnerProductSpace

lemma costaSphericalMeridianField_dilate (x : CostaAmbient) {r : ℝ} (hr : 0 < r) :
    costaSphericalMeridianField (r • x) = costaSphericalMeridianField x := by
  simp only [costaSphericalMeridianField,norm_smul,Real.norm_eq_abs,abs_of_pos hr,
    PiLp.smul_apply,smul_eq_mul,smul_smul]
  congr 2
  rw [mul_pow,div_eq_mul_inv,mul_inv]
  field_simp

lemma costaSphericalMeridianPath_dilate (x : CostaAmbient) (t : ℝ) {r : ℝ} (hr : 0 < r) :
    costaSphericalMeridianPath (r • x) (r*t) = r • costaSphericalMeridianPath x t := by
  have he : -(r*t) / (r*‖x‖) = -t / ‖x‖ := by
    rw [← mul_neg,mul_div_mul_left _ _ hr.ne']
  have hd (b : ℝ) : r*‖x‖ + r*x 2 + (r*‖x‖ - r*x 2)*b =
      r*(‖x‖ + x 2 + (‖x‖ - x 2)*b) := by ring
  ext j
  change costaSphericalMeridianPathCoordinates (r • x) (r*t) j =
    r * costaSphericalMeridianPathCoordinates x t j
  fin_cases j <;>
    simp only [costaSphericalMeridianPathCoordinates,norm_smul,Real.norm_eq_abs,abs_of_pos hr,
      PiLp.smul_apply,smul_eq_mul,he,hd] <;> simp [div_eq_mul_inv] <;> field_simp

def costaMeridianKernel (p : CostaAmbient × CostaAmbient × ℝ) : CostaAmbient :=
  costaSphericalMeridianPath p.1 (p.2.2 / ⟪costaSphericalMeridianField p.1,p.2.1⟫)

lemma costaMeridianKernel_dilate (x n : CostaAmbient) (t : ℝ) {r : ℝ} (hr : 0 < r) :
    costaMeridianKernel (r • x,n,r*t) = r • costaMeridianKernel (x,n,t) := by
  simp only [costaMeridianKernel,costaSphericalMeridianField_dilate x hr,
    mul_div_assoc,costaSphericalMeridianPath_dilate _ _ hr]

theorem costaMeridianKernel_smooth (x n : CostaAmbient) (t : ℝ) (hx : x ≠ 0)
    (hn : ⟪costaSphericalMeridianField x,n⟫ ≠ 0) :
    ContDiffAt ℝ ∞ costaMeridianKernel (x,n,t) := by
  have hF := costaSphericalMeridianField_contDiffOn.contDiffAt
    (show {y : CostaAmbient | y ≠ 0} ∈ 𝓝 x from isOpen_compl_singleton.mem_nhds hx)
  let f := fun p : CostaAmbient × CostaAmbient × ℝ =>
    (p.1,p.2.2 / ⟪costaSphericalMeridianField p.1,p.2.1⟫)
  have hf : ContDiffAt ℝ ∞ f (x,n,t) := by
    refine contDiffAt_fst.prodMk (ContDiffAt.div (by fun_prop) ?_ hn)
    exact (hF.comp (f := Prod.fst) (g := costaSphericalMeridianField) (x,n,t) contDiffAt_fst).inner ℝ (contDiffAt_fst.comp (x,n,t) contDiffAt_snd)
  exact (costaSphericalMeridianPath_contDiffAt_joint_smooth x (f (x,n,t)).2 hx).comp
    (f := f) (g := fun p : CostaAmbient × ℝ => costaSphericalMeridianPath p.1 p.2) (x,n,t) hf

variable (D : CostaBackground) (ha : costaChallengeIsArticleBackground D)
include ha

theorem costaArticleSectionKernel_inner {z : ℂ} (hz : z ∈ costaRegularParameters)
    (hx : costaEuclideanCover z ≠ 0) (hi : ‖costaEuclideanCover z‖ ≤ 2 * D.radius) (t : ℝ) :
    costaArticleSectionKernel D (z,t) =
      costaMeridianKernel (costaEuclideanCover z,costaGaussNormal z,t) := by
  have hp : D.position (costaSquareProjection z) = costaEuclideanCover z :=
    (congrFun ha.1 _).trans (costaChallenge_position_lift hz)
  have hf : D.field (costaEuclideanCover z) = costaSphericalMeridianField (costaEuclideanCover z) :=
    D.field_inner _ hx hi
  have hθ : D.theta (costaSquareProjection z) =
      ⟪costaSphericalMeridianField (costaEuclideanCover z),costaGaussNormal z⟫ := by
    rw [ha.2.2.2.2.2.2.2,ha.2.1]
    dsimp only
    rw [hp,hf]
    rfl
  unfold costaArticleSectionKernel
  dsimp only
  rw [hp,hθ]
  simp [ha.2.2.2.2.2.2.1,costaArticleCutoffFlowAmbientMap,costaArticleCutoffFlow,
    hx,hi,costaMeridianKernel]

omit ha in
theorem costaDilation_derivatives {E V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] (K : E → V) (a p : E)
    {r : ℝ} (hr : 0 < r) (hk : ContDiffAt ℝ 2 K (a + r • p)) :
    let L := fun q => r⁻¹ • K (a + r • q)
    fderiv ℝ L p = fderiv ℝ K (a + r • p) ∧
    fderiv ℝ (fderiv ℝ L) p = r • fderiv ℝ (fderiv ℝ K) (a + r • p) := by
  intro L
  let T := fun q => a + r • q
  have ht (q : E) : HasFDerivAt T (r • ContinuousLinearMap.id ℝ E) q :=
    ((hasFDerivAt_id (𝕜 := ℝ) q).const_smul r).const_add a
  have he : fderiv ℝ L =ᶠ[𝓝 p] fun q => fderiv ℝ K (T q) := by
    filter_upwards [(ht p).continuousAt.eventually (hk.eventually (by simp))] with q hq
    have hd := (((hq.differentiableAt (by norm_num)).hasFDerivAt.comp q (ht q)).const_smul
      r⁻¹).fderiv
    change fderiv ℝ L q = _ at hd
    rw [hd]
    ext v
    simp [inv_smul_smul₀ hr.ne']
  refine ⟨he.eq_of_nhds,?_⟩
  rw [he.fderiv_eq]
  have hd := (((hk.fderiv_right (m := 1) (by norm_num)).differentiableAt
    one_ne_zero).hasFDerivAt.comp p (ht p)).fderiv
  rw [show (fun q => fderiv ℝ K (T q)) = (fderiv ℝ K) ∘ T from rfl,hd]
  ext u v
  simp

def costaSaddleSection (r : ℝ) (q : ℂ × ℝ) : CostaAmbient :=
  let z := omega + r • q.1
  costaMeridianKernel (r⁻¹ • costaEuclideanCover z,costaGaussNormal z,q.2)

theorem costaSaddleSection_germ {r : ℝ} (hr : 0 < r) (p : ℂ × ℝ)
    (hz : omega + r • p.1 ∈ costaRegularParameters)
    (hx : costaEuclideanCover (omega + r • p.1) ≠ 0)
    (hi : ‖costaEuclideanCover (omega + r • p.1)‖ < 2 * D.radius) :
    costaSaddleSection r =ᶠ[𝓝 p]
      fun q => r⁻¹ • costaArticleSectionKernel D ((omega,0) + r • q) := by
  let z := fun q : ℂ × ℝ => omega + r • q.1
  have hc : ContinuousAt z p := by unfold z; fun_prop
  have ht : ContinuousAt (costaEuclideanCover ∘ z) p :=
    (contDiffAt_costaEuclideanCover hz).continuousAt.comp (g := costaEuclideanCover) (f := z) hc
  filter_upwards [hc.eventually (isOpen_costaRegularParameters.mem_nhds hz),
    ht.eventually_ne hx,ht.norm.eventually_lt_const hi] with q hq hn ho
  change costaMeridianKernel (r⁻¹ • costaEuclideanCover (z q),costaGaussNormal (z q),q.2) =
    r⁻¹ • costaArticleSectionKernel D (z q,0+r*q.2)
  rw [zero_add,costaArticleSectionKernel_inner D ha hq hn ho.le]
  have he := costaMeridianKernel_dilate (r⁻¹ • costaEuclideanCover (z q))
    (costaGaussNormal (z q)) q.2 hr
  rw [smul_inv_smul₀ hr.ne'] at he
  rw [he,inv_smul_smul₀ hr.ne']

set_option maxHeartbeats 500000 in
theorem costaSaddleSection_scalar {r : ℝ} (hr : 0 < r) (y : ℂ)
    (hz : omega + r • y ∈ costaRegularParameters)
    (hx : costaEuclideanCover (omega + r • y) ≠ 0)
    (hi : ‖costaEuclideanCover (omega + r • y)‖ < 2 * D.radius)
    (j : CostaTimeJet) :
    let z := omega + r • y
    let K := costaSaddleSection r
    flowScalarCurvature (costaGaussNormal z) 1 Complex.I (fderiv ℝ K (y,j.1))
      (fderiv ℝ (fderiv ℝ K) (y,j.1)) j.2.1 (r • j.2.2) =
      r * costaArticleScalarJet (costaArticleSectionKernel D) z (r*j.1,j.2.1,j.2.2) := by
  intro z K
  have he := costaSaddleSection_germ D ha hr (y,j.1) hz hx hi
  have hk : ContDiffAt ℝ 2 (costaArticleSectionKernel D) ((omega,0) + r • (y,j.1)) := by
    change ContDiffAt ℝ 2 _ (z,0+r*j.1)
    exact (costaArticleSectionKernel_smooth D ha hz hx _).of_le (by simp)
  obtain ⟨h₁,h₂⟩ := costaDilation_derivatives _ _ _ hr hk
  unfold K
  rw [he.fderiv.fderiv_eq,he.fderiv_eq,h₁,h₂]
  have hp : (omega,(0:ℝ)) + r • (y,j.1) = (z,r*j.1) := Prod.ext rfl (zero_add _)
  rw [hp]
  simp only [costaArticleScalarJet,flowScalarCurvature,flowCurvatureJet,flowJetHessian,
    smul_apply,smul_eq_mul,inner_add_right,inner_sub_right,real_inner_smul_right]
  ring

set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 900000
local instance saddleDilationModule : Module ℝ CostaTimeJet :=
  (inferInstance : NormedSpace ℝ CostaTimeJet).toModule

def costaSaddleJet (r : ℝ) (j : CostaTimeJet) : CostaTimeJet :=
  (j.1 / r,j.2.1,r • j.2.2)

def costaSaddleScalar (r : ℝ) (y : ℂ) (j : CostaTimeJet) : ℝ :=
  let K := costaSaddleSection r
  flowScalarCurvature (costaGaussNormal (omega + r • y)) 1 Complex.I
    (fderiv ℝ K (y,j.1)) (fderiv ℝ (fderiv ℝ K) (y,j.1)) j.2.1 j.2.2

omit ha in
private lemma signedTaylor {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F G : E → ℝ) (x y : E) (c : ℝ) (hf : DifferentiableAt ℝ F 0)
    (hg : DifferentiableAt ℝ G 0) (h : ∀ t : ℝ, G (t • y) = c * F (t • x)) :
    costaFirstOrderRemainder G 0 y = c * costaFirstOrderRemainder F 0 x := by
  have line (f : E → ℝ) (v : E) (hd : DifferentiableAt ℝ f 0) :
      HasDerivAt (fun t : ℝ => f (t • v)) (fderiv ℝ f 0 v) 0 := by
    have hl := (hasDerivAt_id' (0 : ℝ)).smul_const v
    rw [one_smul] at hl
    have hh : HasFDerivAt f (fderiv ℝ f 0) ((fun t : ℝ => t • v) 0) := by
      simpa using hd.hasFDerivAt
    exact hh.comp_hasDerivAt 0 hl
  have hd := (line G y hg).unique (((line F x hf).const_mul c).congr_of_eventuallyEq
    (Eventually.of_forall h))
  have h0 := h 0
  have h1 := h 1
  simp only [zero_smul,one_smul] at h0 h1
  unfold costaFirstOrderRemainder
  rw [sub_zero,sub_zero,hd,h0,h1]
  ring

theorem costaSaddleScalar_residual {r : ℝ} (hr : 0 < r) (y : ℂ)
    (hz : omega + r • y ∈ costaRegularParameters)
    (hx : costaEuclideanCover (omega + r • y) ≠ 0)
    (hi : ‖costaEuclideanCover (omega + r • y)‖ < 2 * D.radius) (j : CostaTimeJet) :
    let z := omega + r • y
    costaJetMultiplier z * costaFirstOrderRemainder (costaSaddleScalar r y) 0 (costaSaddleJet r j) =
      r * costaNormalizedJetResidual D z j := by
  intro z
  let F := costaArticleScalarJet (costaArticleSectionKernel D) z
  have hf : ContDiffAt ℝ ∞ F 0 :=
    (costaArticleScalarJet_smooth _ hz (costaArticleSectionKernel_data D ha hz hx).1).comp
      (0 : CostaTimeJet) ((contDiffAt_const (c := z)).prodMk contDiffAt_id)
  let T : CostaTimeJet → CostaTimeJet := fun k => (r*k.1,k.2.1,r⁻¹ • k.2.2)
  have he (k : CostaTimeJet) : costaSaddleScalar r y k = r * F (T k) := by
    have h := costaSaddleSection_scalar D ha hr y hz hx hi (k.1,k.2.1,r⁻¹ • k.2.2)
    dsimp only at h
    rw [smul_inv_smul₀ hr.ne'] at h
    exact h
  have ht : ContDiff ℝ ∞ T := by unfold T; fun_prop
  have ht₀ : T 0 = 0 := by simp [T]; ext u v; simp
  have hg : DifferentiableAt ℝ (costaSaddleScalar r y) 0 := by
    rw [funext he]
    have hf' : DifferentiableAt ℝ F (T 0) := ht₀.symm ▸ hf.differentiableAt (by simp)
    exact (hf'.comp 0 (ht.differentiable (by simp) 0)).const_mul r
  have hline (t : ℝ) : costaSaddleScalar r y (t • costaSaddleJet r j) = r * F (t • j) := by
    rw [he]
    have hh : T (t • costaSaddleJet r j) = t • j := by
      apply Prod.ext
      · change r * (t * (j.1 / r)) = t * j.1
        field_simp
      apply Prod.ext
      · rfl
      change r⁻¹ • t • r • j.2.2 = t • j.2.2
      rw [smul_comm,inv_smul_smul₀ hr.ne']
    rw [hh]
  rw [signedTaylor F _ j _ r (hf.differentiableAt (by simp)) hg hline,mul_left_comm]
  rfl

end SteklovLean.Costa
