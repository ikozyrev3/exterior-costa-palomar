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
public import SteklovLean.Costa.FlowArticleSection

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open CostaChallenge Filter Complex
open scoped Topology NNReal RealInnerProductSpace ContDiff
set_option synthInstance.maxHeartbeats 180000
set_option maxHeartbeats 1000000
variable (D : CostaBackground) (ha : costaChallengeIsArticleBackground D)

include ha in
theorem costaArticleSectionKernel_injective {z : ℂ} (hz : z ∈ costaRegularParameters)
    (hx : costaEuclideanCover z ≠ 0) (t : ℝ) :
    Function.Injective (fderiv ℝ (costaArticleSectionKernel D) (z,t)) := by
  let X := fun y => D.position (costaSquareProjection y)
  let θ := fun y => D.theta (costaSquareProjection y)
  have he : X =ᶠ[𝓝 z] costaEuclideanCover := by
    filter_upwards [isOpen_costaRegularParameters.mem_nhds hz] with y hy
    exact (congrFun ha.1 _).trans (costaChallenge_position_lift hy)
  have hn : X z ≠ 0 := he.eq_of_nhds.symm ▸ hx
  have hX : ContDiffAt ℝ ∞ X z :=
    (contDiffAt_costaEuclideanCover hz).congr_of_eventuallyEq he
  have hθ : θ = fun y => ⟪D.field (X y),costaGaussNormal y⟫ := by
    unfold θ
    rw [ha.2.2.2.2.2.2.2,ha.2.1]
    rfl
  have hne : θ z ≠ 0 := by
    have hb := D.theta_bound (costaSquareProjection z) (by
      rw [costaChallenge_regular,costaChallenge_projection]
      exact (mem_costaRegularTorusDomain z).mpr hz)
    exact ne_of_gt (lt_of_lt_of_le (by norm_num) hb)
  have ht : ContDiffAt ℝ ∞ θ z := by
    rw [hθ]
    exact ((D.field_smooth.contDiffAt ((isOpen_ne_fun continuous_id continuous_const).mem_nhds hn)).comp
      z hX).inner ℝ (contDiffAt_costaGaussNormal hz)


  let φ := costaChallengeJointFlow D
  let x := X z
  let r := t * (θ z)⁻¹
  have hzero : ∀ p, φ (p,0) = p := by
    simp only [φ,costaChallengeJointFlow,ha.2.2.2.2.2.2.1,costaArticleCutoffFlowAmbientMap_zero,
      forall_const]
  have hadd : ∀ p s b, φ (φ (p,s),b) = φ (p,s+b) := by
    intro p s b
    unfold φ costaChallengeJointFlow
    rw [ha.2.2.2.2.2.2.1]
    exact costaArticleCutoffFlowAmbientMap_add _ _ _ _ _ _ _ _ _
  have hw : HasDerivAt (fun s => φ (x,s)) (D.field x) 0 := by
    have h := D.flow_ode x hn 0
    rw [D.flow_zero x hn] at h
    exact h
  have hL := ((costaChallengeJointFlow_smooth D ha (x,r) hn).differentiableAt (by simp)).hasFDerivAt
  have hN := ((costaChallengeJointFlow_smooth D ha (φ (x,r),-r)
    (D.flow_nonzero x hn r)).differentiableAt (by simp)).hasFDerivAt
  have hM := hL.comp (f := fun y => (y,r)) x ((hasFDerivAt_id (𝕜 := ℝ) x).prodMk (hasFDerivAt_const r x))
  have hB := hN.comp (f := fun y => (y,-r)) (φ (x,r)) ((hasFDerivAt_id (𝕜 := ℝ) _).prodMk (hasFDerivAt_const (-r) _))
  have hi := flow_fixedTime_differential_injective (fun s y => φ (y,s)) x r hzero
    (fun y => by rw [hadd,add_neg_cancel,hzero]) _ _ hM hB
  have hs := flow_jointDifferential_split φ x r _ hzero (fun s => (hadd x s r).symm) hw _ hL _ hM
  have hd : HasFDerivAt X (costaEuclideanDifferential z) z :=
    (hasFDerivAt_costaEuclideanCover hz).congr_of_eventuallyEq he
  have hf := hasFDerivAt_fst (𝕜 := ℝ) (p := (z,t))
  have hτ := (hasFDerivAt_snd (𝕜 := ℝ) (p := (z,t))).mul
    ((((ht.differentiableAt (by simp)).inv hne).hasFDerivAt).comp (z,t) hf)
  have hd1 := hd.comp (f := Prod.fst) (z,t) hf
  have hK := hL.comp (f := fun p : ℂ × ℝ => (X p.1,p.2 * (θ p.1)⁻¹)) (z,t) (hd1.prodMk hτ)
  unfold costaArticleSectionKernel
  simp only [div_eq_mul_inv]
  erw [hK.fderiv]
  apply (injective_iff_map_eq_zero _).mpr
  rintro ⟨v,s⟩ h
  simp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.prod_apply,
    add_apply,smul_apply,smul_eq_mul] at h
  rw [hs] at h
  have hh := hi (h.trans (map_zero _).symm)
  have hn' : ⟪costaGaussNormal z,D.field x⟫ ≠ 0 := by
    rw [real_inner_comm]
    rwa [hθ] at hne
  have hv := variableTime_transverse_of_covector _ (costaEuclideanDifferential_injective hz)
    (D.field x) (innerSL ℝ (costaGaussNormal z)) (fun w => costaGaussNormal_orthogonal hz w) hn' v _ hh
  subst v
  simpa [hne,show D.field x ≠ 0 from fun e => hn' (by simp [e])] using hh
end SteklovLean.Costa
