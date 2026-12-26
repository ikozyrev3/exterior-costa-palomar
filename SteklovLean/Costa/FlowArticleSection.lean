module

public import SteklovLean.Costa.ChallengeFlowSmooth
public import SteklovLean.Costa.FlowCostaSection

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open CostaChallenge Complex InnerProductSpace Laplacian Filter
open scoped RealInnerProductSpace Topology ContDiff

variable (D : CostaBackground) (ha : costaChallengeIsArticleBackground D)

/-- The article's full cutoff flow in covering coordinates, with normalized time. -/
def costaArticleSectionKernel (p : ℂ × ℝ) : CostaAmbient :=
  D.flow (p.2 / D.theta (costaSquareProjection p.1)) (D.position (costaSquareProjection p.1))

include ha in
theorem costaArticleSectionKernel_data {z : ℂ} (hz : z ∈ costaRegularParameters)
    (hx : costaEuclideanCover z ≠ 0) :
    ContDiffAt ℝ ∞ (costaArticleSectionKernel D) (z,0) ∧
    costaArticleSectionKernel D (z,0) = costaEuclideanCover z ∧
    ⟪costaGaussNormal z,fderiv ℝ (costaArticleSectionKernel D) (z,0) (0,1)⟫ = 1 := by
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
  have hk : ContDiffAt ℝ ∞ (costaArticleSectionKernel D) (z,0) := by
    have hh : ContDiffAt ℝ ∞ (fun p : ℂ × ℝ => (X p.1,p.2 / θ p.1)) (z,0) :=
      (hX.comp (z,0) contDiffAt_fst).prodMk
        (contDiffAt_snd.div (ht.comp (z,0) contDiffAt_fst) (by exact hne))
    exact (costaChallengeJointFlow_smooth D ha (X z,0 / θ z) hn).comp (z,0) hh
  refine ⟨hk, ?_, ?_⟩
  · change D.flow (0 / θ z) (X z) = _
    rw [zero_div,D.flow_zero _ hn,he.eq_of_nhds]
  have hl : HasDerivAt (fun s : ℝ => (z,s)) (0,1) 0 :=
    (hasDerivAt_const (0 : ℝ) z).prodMk (hasDerivAt_id' 0)
  have hd := (hk.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt 0 hl
  have hr := (D.flow_ode (X z) hn (0 / θ z)).scomp (0 : ℝ)
    ((hasDerivAt_id' (0 : ℝ)).div_const (θ z))
  rw [hd.unique hr, zero_div, D.flow_zero _ hn, real_inner_smul_right, real_inner_comm]
  rw [← congrFun hθ z, one_div, inv_mul_cancel₀ hne]

include ha in
/-- Linearization of the actual cutoff section on every regular chart
away from the origin. The time function only needs two derivatives. -/
theorem costaArticleSectionKernel_jacobi (q : costaRegularTorusOpen) (u : ℂ → ℝ) :
    let z := Quotient.out (q : CostaParameterTorus)
    let g := costaConformalMetricFactor q
    let X := fun (t : ℝ) (x : ℂ) => costaArticleSectionKernel D (x,t*u x)
    let V := fun t => fderiv ℝ (X t) z
    let H := fun t => fderiv ℝ (fderiv ℝ (X t)) z
    costaEuclideanCover z ≠ 0 → ContDiffAt ℝ 2 u z →
    HasDerivAt (fun t : ℝ =>
      ⟪flowGramNormal (V t 1) (V t I) (costaGaussNormal z),
        parametricCurvatureJet 1 I (V t,H t)⟫)
      (g^3 * (laplacian u z + g * costaSquaredSecondFundamentalForm q * u z)) 0 := by
  intro z g X V H hx hu
  have hz := costa_chart_center_regular q
  have he : ∀ᶠ x in 𝓝 z, x ∈ costaRegularParameters ∧ costaEuclideanCover x ≠ 0 :=
    Filter.Eventually.and (isOpen_costaRegularParameters.mem_nhds hz)
      ((contDiffAt_costaEuclideanCover hz).continuousAt.eventually_ne hx)
  apply costaFlow_normalized_section_jacobi q (costaArticleSectionKernel D) u hu
    ((costaArticleSectionKernel_data D ha hz hx).1.of_le (by simp))
  · filter_upwards [he] with x h
    exact (costaArticleSectionKernel_data D ha h.1 h.2).2.1
  · filter_upwards [he] with x h
    exact (costaArticleSectionKernel_data D ha h.1 h.2).2.2

end SteklovLean.Costa
