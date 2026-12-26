module

public import SteklovLean.Costa.FlowTraceSymmetry

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

noncomputable section
namespace SteklovLean.Costa
open Complex InnerProductSpace Laplacian Filter CostaChallenge
open scoped Topology ContDiff
open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Increment of a metric entry divided by the original conformal factor.
The two base tangents are already divided by that factor. -/
def costaMetricIncrement (r : ℝ) (v w p q : V) : ℝ :=
  ⟪v,q⟫ + ⟪p,w⟫ + r * ⟪p,q⟫

def costaReducedNormal (n v w p q : V) (A B C : ℝ) : V :=
  (A * C - B ^ 2) • n -
  (C * ⟪p,n⟫ - B * ⟪q,n⟫) • v -
  (A * ⟪q,n⟫ - B * ⟪p,n⟫) • w

private lemma reduced_normal (n v w p q : V) (r : ℝ)
    (hv : ⟪v,n⟫ = 0) (hw : ⟪w,n⟫ = 0) :
    r ^ 2 • flowGramNormal (v+p) (w+q) n =
      costaReducedNormal n (r • (v+p)) (r • (w+q)) p q
        (r * ⟪v+p,v+p⟫) (r * ⟪v+p,w+q⟫) (r * ⟪w+q,w+q⟫) := by
  simp only [flowGramNormal,costaReducedNormal,inner_add_left,hv,hw,zero_add,
    smul_sub,smul_smul]
  module

def costaReducedTrace (A B C : ℝ) (H K : ℂ →L[ℝ] ℂ →L[ℝ] V) : V :=
  (C - A) • H 1 1 - B • (H 1 I + H I 1) +
    (1 + C) • K 1 1 - B • (K 1 I + K I 1) + (1 + A) • K I I

lemma reduced_trace (D : ℂ →L[ℝ] V) (H K : ℂ →L[ℝ] ℂ →L[ℝ] V)
    (r A B C : ℝ) (hh : H 1 1 + H I I = 0)
    (ha : r * ⟪D 1,D 1⟫ = 1 + A) (hb : r * ⟪D 1,D I⟫ = B)
    (hc : r * ⟪D I,D I⟫ = 1 + C) :
    r • parametricCurvatureJet 1 I (D,H+K) = costaReducedTrace A B C H K := by
  simp only [parametricCurvatureJet,smul_add,smul_sub,smul_smul,ha,hb,hc,
    add_apply,eq_neg_of_add_eq_zero_right hh,costaReducedTrace]
  module

private lemma metric_increment (v w p q : V) (r : ℝ) :
    r * ⟪v+p,w+q⟫ = r * ⟪v,w⟫ + costaMetricIncrement r (r • v) (r • w) p q := by
  simp only [costaMetricIncrement,inner_add_left,inner_add_right,
    real_inner_smul_left,real_inner_smul_right]
  ring

/-- Only increments of normalized metric entries multiply the base Hessian. -/
def costaReducedScalar (r : ℝ) (n v w : V) (H : ℂ →L[ℝ] ℂ →L[ℝ] V)
    (P : ℂ →L[ℝ] V) (K : ℂ →L[ℝ] ℂ →L[ℝ] V) : ℝ :=
  let A := costaMetricIncrement r v v (P 1) (P 1)
  let B := costaMetricIncrement r v w (P 1) (P I)
  let C := costaMetricIncrement r w w (P I) (P I)
  ⟪costaReducedNormal n (v + r • P 1) (w + r • P I) (P 1) (P I) (1+A) B (1+C),
    costaReducedTrace A B C H K⟫

theorem costaGramTrace_reduction (r : ℝ) (n : V)
    (D P : ℂ →L[ℝ] V) (H K : ℂ →L[ℝ] ℂ →L[ℝ] V)
    (ha : r * ⟪D 1,D 1⟫ = 1) (hb : ⟪D 1,D I⟫ = 0) (hc : r * ⟪D I,D I⟫ = 1)
    (hv : ⟪D 1,n⟫ = 0) (hw : ⟪D I,n⟫ = 0) (hh : H 1 1 + H I I = 0) :
    r ^ 3 * costaGramTrace n (D+P) (H+K) 1 I =
      costaReducedScalar r n (r • D 1) (r • D I) H P K := by
  have h₁ := metric_increment (D 1) (D 1) (P 1) (P 1) r
  have h₂ := metric_increment (D 1) (D I) (P 1) (P I) r
  have h₃ := metric_increment (D I) (D I) (P I) (P I) r
  rw [ha] at h₁
  rw [hb,mul_zero,zero_add] at h₂
  rw [hc] at h₃
  have ht := reduced_trace (D+P) H K r _ _ _ hh h₁ h₂ h₃
  have hn := reduced_normal n (D 1) (D I) (P 1) (P I) r hv hw
  rw [h₁,h₂,h₃,smul_add,smul_add] at hn
  unfold costaReducedScalar
  dsimp only
  rw [← ht,← hn,real_inner_smul_left,real_inner_smul_right,← mul_assoc,← pow_succ]
  rfl

theorem costaJetMultiplier_gramTrace {z : ℂ} (hz : z ∈ costaRegularParameters)
    (P : ℂ →L[ℝ] CostaAmbient) (K : ℂ →L[ℝ] ℂ →L[ℝ] CostaAmbient) :
    let D := fderiv ℝ costaEuclideanCover z
    let H := fderiv ℝ (fderiv ℝ costaEuclideanCover) z
    let r := ⟪D 1,D 1⟫⁻¹
    costaJetMultiplier z * costaGramTrace (costaGaussNormal z) (D+P) (H+K) 1 I =
      costaReducedScalar r (costaGaussNormal z) (r • D 1) (r • D I) H P K := by
  intro D H r
  unfold costaJetMultiplier
  rw [← inv_pow]
  apply costaGramTrace_reduction
  · unfold D
    rw [costaEuclideanCover_conformal_metric hz]
    simpa using inv_mul_cancel₀ (costaRealDifferential_length_pos hz).ne'
  · unfold D
    rw [costaEuclideanCover_conformal_metric hz]
    simp
  · unfold D
    rw [costaEuclideanCover_conformal_metric hz,costaEuclideanCover_conformal_metric hz]
    simpa using inv_mul_cancel₀ (costaRealDifferential_length_pos hz).ne'
  · unfold D
    rw [real_inner_comm,fderiv_costaEuclideanCover hz,costaGaussNormal_orthogonal hz]
  · unfold D
    rw [real_inner_comm,fderiv_costaEuclideanCover hz,costaGaussNormal_orthogonal hz]
  · simpa [H,laplacian_eq_iteratedFDeriv_complexPlane,iteratedFDeriv_two_apply]
      using (harmonicAt_costaEuclideanCover hz).2.eq_of_nhds

theorem costaArticleScalarJet_reduced (D : CostaBackground)
    (ha : costaChallengeIsArticleBackground D) {z : ℂ} (hz : z ∈ costaRegularParameters)
    (hx : costaEuclideanCover z ≠ 0) (u : ℂ → ℝ) (hu : ContDiffAt ℝ 2 u z) :
    let Y := fun x => costaArticleSectionKernel D (x,u x) - costaEuclideanCover x
    let L := fderiv ℝ costaEuclideanCover z
    let r := ⟪L 1,L 1⟫⁻¹
    costaJetMultiplier z * costaArticleScalarJet (costaArticleSectionKernel D) z (costaTimeJet u z) =
      costaReducedScalar r (costaGaussNormal z) (r • L 1) (r • L I)
        (fderiv ℝ (fderiv ℝ costaEuclideanCover) z)
        (fderiv ℝ Y z) (fderiv ℝ (fderiv ℝ Y) z) := by
  intro Y L r
  let X := fun x => costaArticleSectionKernel D (x,u x)
  have hk : ContDiffAt ℝ 2 (costaArticleSectionKernel D) (z,u z) :=
    (costaArticleSectionKernel_smooth D ha hz hx _).of_le (by simp)
  have hc : ContDiffAt ℝ 2 costaEuclideanCover z :=
    (contDiffAt_costaEuclideanCover hz).of_le (by simp)
  have hX : ContDiffAt ℝ 2 X z := hk.comp (g := costaArticleSectionKernel D) (f := fun x => (x,u x)) z (contDiffAt_id.prodMk hu)
  have hY : ContDiffAt ℝ 2 Y z := hX.sub hc
  have he : X = fun x => costaEuclideanCover x + Y x := by
    ext x
    simp [X,Y]
  have hd : fderiv ℝ X =ᶠ[𝓝 z] fun x => fderiv ℝ costaEuclideanCover x + fderiv ℝ Y x := by
    rw [he]
    filter_upwards [hc.eventually (by simp),hY.eventually (by simp)] with x h₁ h₂
    exact fderiv_fun_add (h₁.differentiableAt (by norm_num)) (h₂.differentiableAt (by norm_num))
  have hh := hd.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_fun_add ((hc.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero)
    ((hY.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero)] at hh
  rw [costaArticleScalarJet_eq _ _ _ hu hk]
  change costaJetMultiplier z * costaGramTrace (costaGaussNormal z) (fderiv ℝ X z)
    (fderiv ℝ (fderiv ℝ X) z) 1 I = _
  rw [hd.eq_of_nhds,hh]
  exact costaJetMultiplier_gramTrace hz _ _

end SteklovLean.Costa
