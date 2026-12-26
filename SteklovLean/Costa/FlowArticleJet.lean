module

public import SteklovLean.Costa.FlowArticleSection

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open CostaChallenge Complex InnerProductSpace Laplacian Filter
open scoped RealInnerProductSpace Topology ContDiff

set_option synthInstance.maxHeartbeats 200000
abbrev CostaTimeJet := ℝ × (ℂ →L[ℝ] ℝ) × (ℂ →L[ℝ] ℂ →L[ℝ] ℝ)

def costaTimeJet (u : ℂ → ℝ) (z : ℂ) : CostaTimeJet :=
  (u z, fderiv ℝ u z, fderiv ℝ (fderiv ℝ u) z)

variable (D : CostaBackground) (ha : costaChallengeIsArticleBackground D)

def costaArticleScalarJet (K : ℂ × ℝ → CostaAmbient) (z : ℂ) (j : CostaTimeJet) : ℝ :=
  flowScalarCurvature (costaGaussNormal z) 1 I (fderiv ℝ K (z,j.1))
    (fderiv ℝ (fderiv ℝ K) (z,j.1)) j.2.1 j.2.2

set_option maxHeartbeats 280000
theorem costaArticleScalarJet_smooth (K : ℂ × ℝ → CostaAmbient) {z : ℂ} (hz : z ∈ costaRegularParameters)
    (hk : ContDiffAt ℝ ∞ K (z,0)) :
    ContDiffAt ℝ ∞ (fun p : ℂ × CostaTimeJet => costaArticleScalarJet K p.1 p.2) (z,0) := by
  have hd := hk.fderiv_right (m := ∞) (by simp)
  have hh := hd.fderiv_right (m := ∞) (by simp)
  have hs : ContDiffAt ℝ ∞ (fun p : ℂ × CostaTimeJet => (p.1,p.2.1)) (z,0) := by fun_prop
  have hn : ContDiffAt ℝ ∞ (fun p : ℂ × CostaTimeJet => costaGaussNormal p.1) (z,0) :=
    (contDiffAt_costaGaussNormal hz).comp (f := Prod.fst) (z,0) contDiffAt_fst
  have hu : ContDiffAt ℝ ∞ (fun p : ℂ × CostaTimeJet => p.2.2) (z,0) := by fun_prop
  have he := hn.prodMk (((hd.comp (z,0) hs).prodMk (hh.comp (z,0) hs)).prodMk hu)
  have h := (flowScalarCurvature_contDiff (V := CostaAmbient) (1 : ℂ) I).contDiffAt.comp (z,0) he
  exact h

theorem costaTimeJet_smul (u : ℂ → ℝ) (z : ℂ) (t : ℝ) :
    costaTimeJet (t • u) z = t • costaTimeJet u z := by
  unfold costaTimeJet
  rw [fderiv_const_smul_field, fderiv_const_smul_field (𝕜 := ℝ) (f := fderiv ℝ u) t]
  rfl

theorem costaArticleScalarJet_eq (K : ℂ × ℝ → CostaAmbient) (z : ℂ) (u : ℂ → ℝ)
    (hu : ContDiffAt ℝ 2 u z)
    (hk : ContDiffAt ℝ 2 K (z,u z)) :
    let X := fun x => K (x,u x)
    let V := fderiv ℝ X z
    costaArticleScalarJet K z (costaTimeJet u z) =
      ⟪flowGramNormal (V 1) (V I) (costaGaussNormal z),
        parametricCurvatureJet 1 I (V, fderiv ℝ (fderiv ℝ X) z)⟫ := by
  intro X V
  rw [show parametricCurvatureJet 1 I (V, fderiv ℝ (fderiv ℝ X) z) = _ from
    flowCurvatureJet_eq_graphSection K u z 1 I hk hu]
  have hs := (hasFDerivAt_id (𝕜 := ℝ) z).prodMk
    (hu.differentiableAt (by norm_num)).hasFDerivAt
  have he : V = _ := ((hk.differentiableAt (by norm_num)).hasFDerivAt.comp z hs).fderiv
  rw [he]
  rfl

lemma line_rate {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → ℝ) (hf : DifferentiableAt ℝ f 0) (v : E) :
    HasDerivAt (fun t : ℝ => f (t • v)) (fderiv ℝ f 0 v) 0 := by
  have hl : HasDerivAt (fun t : ℝ => t • v) v 0 := by
    have h := (hasDerivAt_id' (0 : ℝ)).smul (hasDerivAt_const (0 : ℝ) v)
    rw [zero_smul, one_smul, zero_add] at h
    exact h
  have hd : HasFDerivAt f (fderiv ℝ f 0) ((fun t : ℝ => t • v) 0) := by
    simpa using hf.hasFDerivAt
  exact hd.comp_hasDerivAt 0 hl

local instance localInstance_f541574a_1 : Module ℝ CostaTimeJet := (inferInstance : NormedSpace ℝ CostaTimeJet).toModule
include ha in
theorem costaArticleScalarJet_fderiv (q : costaRegularTorusOpen) (u : ℂ → ℝ) :
    let z := Quotient.out (q : CostaParameterTorus)
    let g := costaConformalMetricFactor q
    costaEuclideanCover z ≠ 0 → ContDiffAt ℝ 2 u z →
    fderiv ℝ (costaArticleScalarJet (costaArticleSectionKernel D) z) 0 (costaTimeJet u z) =
      g^3 * (laplacian u z + g * costaSquaredSecondFundamentalForm q * u z) := by
  intro z g hx hu
  let K := costaArticleSectionKernel D
  have hz := costa_chart_center_regular q
  have hk : ContDiffAt ℝ ∞ K (z,0) := (costaArticleSectionKernel_data D ha hz hx).1
  have hF : ContDiffAt ℝ ∞ (costaArticleScalarJet K z) 0 :=
    (costaArticleScalarJet_smooth K hz hk).comp (0 : CostaTimeJet)
      ((contDiffAt_const (c := z)).prodMk contDiffAt_id)
  have hd := line_rate _ (hF.differentiableAt (by simp)) (costaTimeJet u z)
  apply hd.unique
  apply (costaArticleSectionKernel_jacobi D ha q u hx hu).congr_of_eventuallyEq
  have ht : Tendsto (fun t : ℝ => (z,t*u z)) (𝓝 0) (𝓝 (z,0)) := by
    have hc : ContinuousAt (fun t : ℝ => (z,t*u z)) 0 := by fun_prop
    simpa using hc.tendsto
  have hk2 : ContDiffAt ℝ 2 K (z,0) := hk.of_le (by simp)
  filter_upwards [ht.eventually (hk2.eventually (by norm_num))] with t h
  rw [← costaTimeJet_smul]
  exact costaArticleScalarJet_eq K z (t • u) (contDiffAt_const.smul hu) h

end SteklovLean.Costa
