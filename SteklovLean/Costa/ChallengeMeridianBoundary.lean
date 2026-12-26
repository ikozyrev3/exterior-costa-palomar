module

public import SteklovLean.Costa.BoundaryPointAdapter
public import SteklovLean.Costa.ChallengeTransportedBoundary
public import SteklovLean.Costa.IndexExteriorBoundaryGeometry
public import SteklovLean.Costa.IndexExteriorImmersion
public import SteklovLean.Costa.NormalAngleRange

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open CostaChallenge Set Filter Manifold
open scoped Topology Manifold ContDiff NNReal RealInnerProductSpace

/-- Differentiate the simultaneous dilation of the initial point and flow time. -/
theorem costaChallengePulledRadius_inner (D : CostaBackground)
    (ha : costaChallengeIsArticleBackground D) (x : Space) (t : ℝ)
    (hx : x ≠ 0) (hi : ‖x‖ < 2 * D.radius) :
    costaChallengePulledRadius D x t = x + t • D.field x := by
  symm
  apply (costaChallenge_radial_transport D ha x t hx x t).mp
  let f := fun c : ℝ => (c • x,c * t)
  have hd : HasDerivAt f (x,t) 1 := by
    apply HasDerivAt.prodMk
    · simpa using (hasDerivAt_id' (1:ℝ)).smul_const x
    · simpa using (hasDerivAt_id' (1:ℝ)).mul_const t
  have h1 : f 1 = (x,t) := by simp [f]
  have hh := ((costaChallengeJointFlow_smooth D ha (x,t) hx).differentiableAt
    (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq 1 hd h1.symm
  have he : (fun c : ℝ => c • D.flow t x) =ᶠ[𝓝 1] costaChallengeJointFlow D ∘ f := by
    have hu : ContinuousAt (fun c : ℝ => c • x) 1 := by fun_prop
    filter_upwards [Ioi_mem_nhds (show (0:ℝ) < 1 by norm_num),
      hu.norm.eventually_lt_const (show ‖(1:ℝ) • x‖ < 2 * D.radius by simpa using hi)]
      with c hc hs
    change 0 < c at hc
    have hn := smul_ne_zero hc.ne' hx
    simp [Function.comp_apply,f,costaChallengeJointFlow,ha.2.2.2.2.2.2.1,
      costaArticleCutoffFlowAmbientMap,costaArticleCutoffFlow,hn,hx,hs.le,hi.le,
      costaSphericalMeridianPath_smul_time c hc]
  exact (hh.congr_of_eventuallyEq he).unique (by
    simpa using (hasDerivAt_id' (1:ℝ)).smul_const (D.flow t x))

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M]

def costaChallengeMeridianEquation (D : CostaBackground) (X : M → Space)
    (n : M → Space) (u θ : M → ℝ) (p : M) : Prop :=
  let b := inner ℝ (n p) (X p)
  ∃ v : Plane, mvfderiv SurfaceModel X p v = X p - (b / θ p) • D.field (X p) ∧
    mvfderiv SurfaceModel u p v - (u p / θ p) * mvfderiv SurfaceModel θ p v - u p = b

theorem costaChallengeTransportedEquation_inner (D : CostaBackground)
    (ha : costaChallengeIsArticleBackground D) (X n : M → Space) (u θ : M → ℝ)
    (p : M) (hx : X p ≠ 0) (hi : ‖X p‖ < 2 * D.radius)
    (hs : inner ℝ (n p) (D.field (X p)) = θ p) (hz : θ p ≠ 0) :
    costaChallengeTransportedEquation D X n u θ p ↔
      costaChallengeMeridianEquation D X n u θ p := by
  unfold costaChallengeTransportedEquation costaChallengeMeridianEquation
  simp only [costaChallengePulledRadius_inner D ha _ _ hx hi,inner_add_right,
    real_inner_smul_right,hs,div_mul_cancel₀ _ hz,add_div,add_smul]
  apply exists_congr
  intro v
  rw [show X p + (u p / θ p) • D.field (X p) -
      ((inner ℝ (n p) (X p) / θ p) • D.field (X p) + (u p / θ p) • D.field (X p)) =
      X p - (inner ℝ (n p) (X p) / θ p) • D.field (X p) by abel]
  rw [sub_eq_iff_eq_add (c := inner ℝ (n p) (X p))]

theorem costaChallenge_boundary_transport_iff_meridian
    (H : HoffmanMeeks1985CostaEmbeddedness) (D : CostaBackground)
    (ha : costaChallengeIsArticleBackground D)
    (s : ℝ) (hs : 0 < s) (hr : s < costaExteriorAtlasRadius H)
    (hf : s < costaPhysicalHoleFrontierRadius H) (hi : s < 2 * D.radius) :
    letI := costaExteriorChartedSpace H s hs hr
    letI := costaExteriorChartedSpace_isManifold H s hs hr
    ∀ (u : costaRegularExteriorSet s → ℝ) (p : costaRegularExteriorSet s),
      SurfaceModel.IsBoundaryPoint p →
      let X := fun q : costaRegularExteriorSet s => D.position q.val
      let n := fun q : costaRegularExteriorSet s => D.normal q.val
      let θ := fun q : costaRegularExteriorSet s => D.theta q.val
      costaChallengeTransportedEquation D X n u θ p ↔ costaChallengeMeridianEquation D X n u θ p := by
  let := costaExteriorChartedSpace H s hs hr
  let := costaExteriorChartedSpace_isManifold H s hs hr
  intro u p hp X n θ
  have hreg : p.val ∈ costaRegular := by rw [costaChallenge_regular]; exact p.property.1
  have hx : ‖X p‖ = s := by
    have h := (costaRegularExterior_boundary_iff H s hs hr hf p).mp hp
    change ‖s⁻¹ • costaEuclideanTorusMap ⟨p.val,p.property.1⟩‖ = 1 at h
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hs)] at h
    unfold X
    rw [ha.1]
    have h' := congrArg (fun t => s*t) h
    simp only [← mul_assoc,mul_inv_cancel₀ hs.ne',one_mul,mul_one] at h'
    exact h'
  exact costaChallengeTransportedEquation_inner D ha X n u θ p
    (norm_pos_iff.mp (hx.symm ▸ hs)) (hx.trans_lt hi)
    ((real_inner_comm _ _).trans (D.theta_eq _ hreg).symm)
    (ne_of_gt (lt_of_lt_of_le (by norm_num) (D.theta_bound _ hreg)))

/-- The oblique direction depends only on the undeformed geometry. Its
pairing with the radius is exactly the squared radius. -/
theorem costaChallenge_meridian_direction
    (H : HoffmanMeeks1985CostaEmbeddedness) (D : CostaBackground)
    (ha : costaChallengeIsArticleBackground D)
    (s : ℝ) (hs : 0 < s) (hr : s < costaExteriorAtlasRadius H) :
    letI := costaExteriorChartedSpace H s hs hr
    letI := costaExteriorChartedSpace_isManifold H s hs hr
    ∀ p : costaRegularExteriorSet s, ‖D.position p.val‖ ≤ 2 * D.radius →
      let X := fun q : costaRegularExteriorSet s => D.position q.val
      let b := inner ℝ (D.normal p.val) (X p)
      ∃! v : Plane, mvfderiv SurfaceModel X p v =
        X p - (b / D.theta p.val) • D.field (X p) ∧
        inner ℝ (X p) (mvfderiv SurfaceModel X p v) = ‖X p‖ ^ 2 := by
  let := costaExteriorChartedSpace H s hs hr
  let := costaExteriorChartedSpace_isManifold H s hs hr
  intro p hi X b
  let j := fun q : costaRegularExteriorSet s => (⟨q.val,q.property.1⟩ : costaRegularTorusOpen)
  have hj : ContMDiff SurfaceModel 𝓘(ℝ, ℂ) ∞ j :=
    (ContMDiff.subtypeVal_comp_iff costaRegularTorusOpen _).mp
      (costaChallenge_exterior_inclusion_smooth H s hr hs)
  have he : X = costaEuclideanTorusMap ∘ j := by unfold X; rw [ha.1]; rfl
  have hX : MDifferentiableAt SurfaceModel 𝓘(ℝ, Space) X p := by
    rw [he]
    exact ((contMDiff_costaEuclideanTorusMap.comp hj) p).mdifferentiableAt (by simp)
  let A : Plane →L[ℝ] Space := mvfderiv SurfaceModel X p
  have hA : Function.Injective A := by
    let Z : SurfaceImmersion (costaRegularExteriorSet s) :=
      ⟨costaRegularExteriorPosition s,costaRegularExteriorPosition_isImmersion H s hs hr⟩
    have hz : Z.toFun = (fun _ : costaRegularExteriorSet s => s⁻¹) • X := by rw [he]; rfl
    have hin := surfaceDifferential_injective Z p
    rw [hz,mvfderiv_smul mdifferentiableAt_const hX] at hin
    simp only [mvfderiv_const, ContinuousLinearMap.zero_smulRight, add_zero] at hin
    intro v w hv
    apply hin
    exact congrArg (fun z : Space => s⁻¹ • z) hv
  have hN (v : Plane) : inner ℝ (D.normal p.val) (A v) = 0 := by
    have hchain : A v =
        mvfderiv 𝓘(ℝ, ℂ) costaEuclideanTorusMap (j p) (mfderiv SurfaceModel 𝓘(ℝ, ℂ) j p v) := by
      unfold A
      rw [he]
      exact congrArg (fun B => B v) (mfderiv_comp (g := costaEuclideanTorusMap) p
        ((contMDiff_costaEuclideanTorusMap (j p)).mdifferentiableAt (by simp))
        ((hj p).mdifferentiableAt (by simp)))
    rw [hchain,ha.2.1]
    exact costaTorusGaussNormal_orthogonal (j p) _
  have hreg : p.val ∈ costaRegular := by rw [costaChallenge_regular]; exact p.property.1
  have hn : ‖D.normal p.val‖ = 1 := by rw [ha.2.1]; exact costaTorusGaussNormal_norm _
  have hz : D.theta p.val ≠ 0 := ne_of_gt (lt_of_lt_of_le (by norm_num) (D.theta_bound _ hreg))
  have hx : X p ≠ 0 := by
    rw [he]
    exact norm_pos_iff.mp (hs.trans_le
      (costaRegularExteriorHomeomorph H s (hr.trans_le (costaExteriorAtlasRadius_le H)) p).property)
  obtain ⟨v,hv⟩ := (surface_mem_differential_range_iff (by simp [Plane]) A hA
    (D.normal p.val) (X p - (b / D.theta p.val) • D.field (X p)) hn hN).mpr (by
      rw [inner_sub_right,real_inner_smul_right,real_inner_comm (D.field _),
        ← D.theta_eq _ hreg,div_mul_cancel₀ _ hz]
      exact sub_self _)
  refine ⟨v,⟨hv,?_⟩,fun w hw => hA (hw.1.trans hv.symm)⟩
  have htan : inner ℝ (X p) (D.field (X p)) = 0 := by
    rw [D.field_inner _ hx hi]
    exact costaSphericalMeridianField_tangent _
  change inner ℝ (X p) (A v) = _
  change A v = _ at hv
  rw [hv,inner_sub_right,real_inner_smul_right,htan,mul_zero,sub_zero,real_inner_self_eq_norm_sq]


end SteklovLean.Costa
