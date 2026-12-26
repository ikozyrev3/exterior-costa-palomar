module

public import SteklovLean.Costa.ChallengeClosedRegularity

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open CostaChallenge Set Filter Manifold
open scoped Topology Manifold ContDiff NNReal RealInnerProductSpace

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M]

theorem costaChallenge_scaled_flow_derivative (D : CostaBackground)
    (ha : costaChallengeIsArticleBackground D) (X : M → Space) (t : M → ℝ)
    (p : M) (hx : X p ≠ 0)
    (hX : MDifferentiableAt SurfaceModel 𝓘(ℝ, Space) X p)
    (ht : MDifferentiableAt SurfaceModel 𝓘(ℝ, ℝ) t p) (a : ℝ) (v : Plane) :
    mvfderiv SurfaceModel (fun q => a • D.flow (t q) (X q)) p v =
      a • fderiv ℝ (costaChallengeJointFlow D) (X p,t p)
        (mvfderiv SurfaceModel X p v,mvfderiv SurfaceModel t p v) := by
  let e := extChartAt SurfaceModel p
  let Y := fun q => a • D.flow (t q) (X q)
  have hf := (costaChallengeJointFlow_smooth D ha (X p,t p) hx).differentiableAt (by simp)
  have h1 : HasFDerivWithinAt (X ∘ e.symm)
      (show Plane →L[ℝ] Space from mvfderiv SurfaceModel X p) (range SurfaceModel) (e p) :=
    hX.hasMFDerivAt.2
  have h2 : HasFDerivWithinAt (t ∘ e.symm)
      (show Plane →L[ℝ] ℝ from mvfderiv SurfaceModel t p) (range SurfaceModel) (e p) :=
    ht.hasMFDerivAt.2
  have hf' := hf.hasFDerivAt
  have he : e.symm (e p) = p := e.left_inv (mem_extChartAt_source p)
  have hh : HasFDerivAt (costaChallengeJointFlow D)
      (fderiv ℝ (costaChallengeJointFlow D) (X p,t p))
      ((X ∘ e.symm) (e p),(t ∘ e.symm) (e p)) := by simpa only [Function.comp_apply,he]
  have h3 := (hh.comp_hasFDerivWithinAt (e p) (h1.prodMk h2)).const_smul a
  have hy : MDifferentiableAt SurfaceModel 𝓘(ℝ, Space) Y p :=
    (contDiff_id.const_smul a).contMDiff.contMDiffAt.mdifferentiableAt
      (by simp : (∞ : WithTop ℕ∞) ≠ 0) |>.comp p
        (hf.mdifferentiableAt.comp p (hX.prodMk_space ht))
  have h4 : HasFDerivWithinAt (Y ∘ e.symm)
      (show Plane →L[ℝ] Space from mvfderiv SurfaceModel Y p) (range SurfaceModel) (e p) :=
    hy.hasMFDerivAt.2
  have huniq := SurfaceModel.uniqueDiffOn (e p) ⟨chartAt (EuclideanHalfSpace 2) p p,rfl⟩
  exact DFunLike.congr_fun ((h4.fderivWithin huniq).symm.trans (h3.fderivWithin huniq)) v

theorem costaChallenge_source_derivative (u θ t : M → ℝ) (p : M)
    (ht : MDifferentiableAt SurfaceModel 𝓘(ℝ, ℝ) t p)
    (hθ : MDifferentiableAt SurfaceModel 𝓘(ℝ, ℝ) θ p)
    (he : ∀ q, u q = t q * θ q) (v : Plane) :
    mvfderiv SurfaceModel u p v - t p * mvfderiv SurfaceModel θ p v =
      θ p * mvfderiv SurfaceModel t p v := by
  have hu : u = t • θ := funext he
  rw [hu,mvfderiv_smul ht hθ]
  change t p * mvfderiv SurfaceModel θ p v + mvfderiv SurfaceModel t p v * θ p - _ = _
  ring

/-- Pull back the flowed position by the spatial derivative of the inverse flow. -/
def costaChallengePulledRadius (D : CostaBackground) (x : Space) (t : ℝ) : Space :=
  fderiv ℝ (D.flow (-t)) (D.flow t x) (D.flow t x)

theorem costaChallenge_radial_transport (D : CostaBackground)
    (ha : costaChallengeIsArticleBackground D) (x : Space) (t : ℝ) (hx : x ≠ 0)
    (v : Space) (s : ℝ) :
    fderiv ℝ (costaChallengeJointFlow D) (x,t) (v,s) = D.flow t x ↔
      v + s • D.field x = costaChallengePulledRadius D x t := by
  let φ := costaChallengeJointFlow D
  have hz : ∀ y, φ (y,0) = y := by
    simp only [φ,costaChallengeJointFlow,ha.2.2.2.2.2.2.1,costaArticleCutoffFlowAmbientMap_zero,
      forall_const]
  have hu (y : Space) (r : ℝ) : D.flow (-r) (D.flow r y) = y := by
    change φ (φ (y,r),-r) = _
    rw [show φ (φ (y,r),-r) = φ (y,r + -r) from costaChallengeJointFlow_add D ha y r (-r),
      add_neg_cancel,hz]
  have hf (y : Space) (r : ℝ) (hy : y ≠ 0) : DifferentiableAt ℝ (D.flow r) y :=
    ((costaChallengeJointFlow_smooth D ha (y,r) hy).differentiableAt (by simp)).comp (f := fun z => (z,r)) y
      (differentiableAt_id.prodMk (differentiableAt_const r))
  have hd := (hf x t hx).hasFDerivAt
  have hb := (hf (D.flow t x) (-t) (D.flow_nonzero x hx t)).hasFDerivAt
  have hw := D.flow_ode x hx 0
  rw [D.flow_zero x hx] at hw
  have hsplit := flow_jointDifferential_split φ x t (D.field x) hz
    (fun r => (costaChallengeJointFlow_add D ha x r t).symm) hw _
    ((costaChallengeJointFlow_smooth D ha (x,t) hx).differentiableAt (by simp)).hasFDerivAt _ hd
  have hc := hb.comp x hd
  rw [show D.flow (-t) ∘ D.flow t = id from funext fun y => hu y t] at hc
  have hi := flow_fixedTime_differential_injective D.flow (D.flow t x) (-t) hz
    (fun y => hu y (-t)) _ (fderiv ℝ (D.flow t) x) hb (by rw [neg_neg,hu]; exact hd)
  rw [hsplit,← hi.eq_iff]
  exact iff_of_eq (congrArg (fun a => a = costaChallengePulledRadius D x t)
    (DFunLike.congr_fun (hc.unique (hasFDerivAt_id x)) (v + s • D.field x)))

/-- The normalized first-order equation uses the original tangent plane
and the derivative of the inverse flow at the deformed point. -/
def costaChallengeTransportedEquation (D : CostaBackground) (X : M → Space)
    (n : M → Space) (u θ : M → ℝ) (p : M) : Prop :=
  let t := u p / θ p
  let r := costaChallengePulledRadius D (X p) t
  let b := inner ℝ (n p) r
  ∃ v : Plane, mvfderiv SurfaceModel X p v = r - (b / θ p) • D.field (X p) ∧
    mvfderiv SurfaceModel u p v - t * mvfderiv SurfaceModel θ p v = b

theorem costaChallenge_radial_iff_transport (D : CostaBackground)
    (ha : costaChallengeIsArticleBackground D) (X n : M → Space) (u θ : M → ℝ)
    (p : M) (hx : X p ≠ 0)
    (hX : MDifferentiableAt SurfaceModel 𝓘(ℝ, Space) X p)
    (hu : ContMDiffAt SurfaceModel 𝓘(ℝ, ℝ) 2 u p)
    (hθ : ContMDiffAt SurfaceModel 𝓘(ℝ, ℝ) 2 θ p)
    (hn : ∀ v, inner ℝ (n p) (mvfderiv SurfaceModel X p v) = 0)
    (hs : inner ℝ (n p) (D.field (X p)) = θ p) (hz : ∀ q, θ q ≠ 0)
    (a : ℝ) (ha' : a ≠ 0) :
    let Y := fun q => a • D.flow (u q / θ q) (X q)
    Y p ∈ Set.range (mvfderiv SurfaceModel Y p) ↔
      costaChallengeTransportedEquation D X n u θ p := by
  let t := fun q => u q / θ q
  have ht : MDifferentiableAt SurfaceModel 𝓘(ℝ, ℝ) t p :=
    (hu.div₀ hθ (hz p)).mdifferentiableAt (by norm_num)
  have he := costaChallenge_source_derivative u θ t p ht (hθ.mdifferentiableAt (by norm_num))
    (fun q => (div_mul_cancel₀ _ (hz q)).symm)
  let r := costaChallengePulledRadius D (X p) (t p)
  let b := inner ℝ (n p) r
  have hiff (v : Plane) :
      mvfderiv SurfaceModel (fun q => a • D.flow (t q) (X q)) p v = a • D.flow (t p) (X p) ↔
      mvfderiv SurfaceModel X p v + mvfderiv SurfaceModel t p v • D.field (X p) = r := by
    rw [costaChallenge_scaled_flow_derivative D ha X t p hx hX ht,
      (smul_right_injective _ ha').eq_iff]
    exact costaChallenge_radial_transport D ha _ _ hx _ _
  constructor
  · rintro ⟨v,hv⟩
    have h := (hiff v).mp hv
    have hb : θ p * mvfderiv SurfaceModel t p v = b := by
      unfold b
      rw [← h,inner_add_right,hn,zero_add,real_inner_smul_right,hs,mul_comm]
    refine ⟨v,?_,(he v).trans hb⟩
    change mvfderiv SurfaceModel X p v = r - (b / θ p) • _
    rw [← hb,mul_div_cancel_left₀ _ (hz p)]
    exact eq_sub_of_add_eq h
  · rintro ⟨v,hv,hb⟩
    have hh : mvfderiv SurfaceModel t p v = b / θ p :=
      (eq_div_iff (hz p)).mpr ((mul_comm _ _).trans ((he v).symm.trans hb))
    refine ⟨v,(hiff v).mpr ?_⟩
    rw [hh]
    exact (eq_sub_iff_add_eq.mp hv)

set_option maxHeartbeats 1800000 in
theorem costaChallengeWeightedSurface_radial_iff
    (H : HoffmanMeeks1985CostaEmbeddedness) (D : CostaBackground)
    (ha : costaChallengeIsArticleBackground D) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ s (hs : 0 < s), s < ρ →
    ∀ (hr : s < costaExteriorAtlasRadius H) β (w : CostaPhysicalHoleWeightedSource H s hs β),
    letI := costaExteriorChartedSpace H s hs hr
    letI := costaExteriorChartedSpace_isManifold H s hs hr
    let Y := costaChallengeWeightedSurface H s hs β w D ∘
      costaRegularExteriorHomeomorph H s (hr.trans_le (costaExteriorAtlasRadius_le H))
    ∀ p : costaRegularExteriorSet s, Y p ∈ Set.range (mvfderiv SurfaceModel Y p) ↔
      costaChallengeTransportedEquation D
        (fun q : costaRegularExteriorSet s => D.position q.val) (fun q => D.normal q.val)
        (fun q => costaChallengeWeightedValue H s hs β w q.val) (fun q => D.theta q.val) p := by
  obtain ⟨ρ,hρ,_,h⟩ := costaChallengeWeightedValue_closed_two H
  refine ⟨ρ,hρ,?_⟩
  intro s hs hsr hr β w
  let := costaExteriorChartedSpace H s hs hr
  let := costaExteriorChartedSpace_isManifold H s hs hr
  intro Y p
  let j := fun q : costaRegularExteriorSet s => (⟨q.val,q.property.1⟩ : costaRegularTorusOpen)
  have hi := costaChallenge_exterior_inclusion_smooth H s hr hs
  have hj : ContMDiff SurfaceModel 𝓘(ℝ, ℂ) ∞ j :=
    (ContMDiff.subtypeVal_comp_iff costaRegularTorusOpen _).mp hi
  have hv := (h s hs hsr β w).comp_contMDiff
    (hi.of_le (show (2 : WithTop ℕ∞) ≤ ∞ by norm_num)) (fun q => q.property.2)
  have hn : costaTorusPosition p.val ≠ 0 := norm_pos_iff.mp (hs.trans_le
    (costaRegularExteriorHomeomorph H s (hr.trans_le (costaExteriorAtlasRadius_le H)) p).property)
  have hreg (q : costaRegularExteriorSet s) : q.val ∈ costaRegular := by
    rw [costaChallenge_regular]; exact q.property.1
  have he : (fun q : costaRegularExteriorSet s => D.position q.val) =
      costaEuclideanTorusMap ∘ j := by rw [ha.1]; rfl
  apply costaChallenge_radial_iff_transport D ha (fun q : costaRegularExteriorSet s => D.position q.val)
    (fun q => D.normal q.val) _ (fun q => D.theta q.val) p _ _ (hv p) _ _ _ _ _ (inv_ne_zero hs.ne')
  · rw [ha.1]; exact hn
  · rw [he]
    exact ((contMDiff_costaEuclideanTorusMap.comp hj) p).mdifferentiableAt (by simp)
  · exact ((costaChallenge_theta_smooth D ha p.val p.property.1 hn).comp p (hi p)).of_le
      (by norm_num)
  · intro v
    rw [he,ha.2.1]
    have hchain : mvfderiv SurfaceModel (costaEuclideanTorusMap ∘ j) p v =
        mvfderiv 𝓘(ℝ, ℂ) costaEuclideanTorusMap (j p) (mfderiv SurfaceModel 𝓘(ℝ, ℂ) j p v) :=
      congrArg (fun A => A v) (mfderiv_comp (g := costaEuclideanTorusMap) p
        ((contMDiff_costaEuclideanTorusMap (j p)).mdifferentiableAt (by simp))
        ((hj p).mdifferentiableAt (by simp)))
    erw [hchain]
    exact costaTorusGaussNormal_orthogonal (j p)
      (mfderiv SurfaceModel 𝓘(ℝ, ℂ) j p v)
  · exact (real_inner_comm _ _).trans (D.theta_eq _ (hreg p)).symm
  · intro q
    exact ne_of_gt (lt_of_lt_of_le (by norm_num) (D.theta_bound _ (hreg q)))


end SteklovLean.Costa
