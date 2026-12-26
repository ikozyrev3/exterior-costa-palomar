module

public import SteklovLean.Costa.ArticleCompactFlowTube
public import SteklovLean.Costa.FlowDifferentialTransport
public import SteklovLean.Costa.IndexRegularExterior
public import SteklovLean.Costa.Statement.ChallengeBackground

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open CostaChallenge Set Filter Manifold
open scoped Topology Manifold ContDiff NNReal

def costaChallengeJointFlow (D : CostaBackground) (p : Space × ℝ) : Space :=
  D.flow p.2 p.1

theorem costaChallengeFlow_differential (D : CostaBackground)
    (ha : costaChallengeIsArticleBackground D)
    (g : Plane → ℂ) (τ : Plane → ℝ) (y : Plane)
    (hg : DifferentiableAt ℝ g y) (hi : Function.Injective (fderiv ℝ g y))
    (ht : DifferentiableAt ℝ τ y) (hr : g y ∈ costaRegularParameters)
    (hx : costaEuclideanCover (g y) ≠ 0)
    (hf : DifferentiableAt ℝ (costaChallengeJointFlow D) (costaEuclideanCover (g y),τ y))
    (hb : DifferentiableAt ℝ (costaChallengeJointFlow D)
      (D.flow (τ y) (costaEuclideanCover (g y)),-τ y))
    {ε : ℝ} (hε : 0 < ε) :
    Function.Injective (fderiv ℝ
      (fun w => ε⁻¹ • D.flow (τ w) (costaEuclideanCover (g w))) y) := by
  let φ := costaChallengeJointFlow D
  let x := costaEuclideanCover (g y)
  have hz : ∀ p, φ (p,0) = p := by
    simp only [φ,costaChallengeJointFlow,ha.2.2.2.2.2.2.1,costaArticleCutoffFlowAmbientMap_zero,
      forall_const]
  have hadd : ∀ p s r, φ (φ (p,s),r) = φ (p,s+r) := by
    intro p s r
    unfold φ costaChallengeJointFlow
    rw [ha.2.2.2.2.2.2.1]
    exact costaArticleCutoffFlowAmbientMap_add _ _ _ _ _ _ _ _ _
  have hw : HasDerivAt (fun s => φ (x,s)) (D.field x) 0 := by
    have h := D.flow_ode x hx 0
    rw [D.flow_zero x hx] at h
    exact h
  have hs : inner ℝ (costaGaussNormal (g y)) (D.field x) ≠ 0 := by
    have hreg : costaSquareProjection (g y) ∈ costaRegular := by
      rw [costaChallenge_regular]
      exact (mem_costaRegularTorusDomain _).mpr hr
    have h := D.theta_bound _ hreg
    rw [D.theta_eq _ hreg,ha.1,ha.2.1,costaChallenge_position_lift hr,
      costaChallenge_projection,real_inner_comm] at h
    erw [costaTorusGaussNormal_coe] at h
    exact ne_of_gt (lt_of_lt_of_le (by norm_num) h)
  have hd := (hasFDerivAt_costaEuclideanCover hr).comp y hg.hasFDerivAt
  have hL := hf.hasFDerivAt
  have ht' := (hL.comp y (hd.prodMk ht.hasFDerivAt)).const_smul ε⁻¹
  have hin := flow_variableTime_injective φ x _ (τ y) hz hadd hw _ hL _ hb.hasFDerivAt
    ((costaEuclideanDifferential (g y)).comp (fderiv ℝ g y)) (fderiv ℝ τ y)
    ((costaEuclideanDifferential_injective hr).comp hi)
    (innerSL ℝ (costaGaussNormal (g y))) (fun v => costaGaussNormal_orthogonal hr _) hs
  exact ht'.fderiv.symm ▸ (fun a b hab => hin (smul_right_injective _ (inv_ne_zero hε.ne') hab))


theorem costaChallenge_theta_smooth (D : CostaBackground)
    (ha : costaChallengeIsArticleBackground D) (p : CostaParameterTorus)
    (hp : p ∈ costaRegularTorusDomain) (hn : costaTorusPosition p ≠ 0) :
    ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ (fun q : CostaParameterTorus => D.theta q) p := by
  have hx := contMDiffOn_costaTorusPosition.contMDiffAt
    (isOpen_costaRegularTorusDomain.mem_nhds hp)
  have hg : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, CostaAmbient) ∞ costaTorusGaussNormal p :=
    contMDiffAt_subtype_iff.mp (contMDiff_costaUnitNormal ⟨p,hp⟩)
  have hf := (D.field_smooth.contDiffAt (isOpen_ne_fun continuous_id continuous_const
    |>.mem_nhds hn)).contMDiffAt
  have hi : ContDiff ℝ ∞ (fun v : CostaAmbient × CostaAmbient => inner ℝ v.1 v.2) := by
    exact contDiff_fst.inner ℝ contDiff_snd
  rw [ha.2.2.2.2.2.2.2,ha.1,ha.2.1]
  exact hi.contMDiff.contMDiffAt.comp p ((hf.comp p hx).prodMk_space hg)


end SteklovLean.Costa
