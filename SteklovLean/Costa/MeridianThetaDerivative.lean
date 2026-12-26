module

public import SteklovLean.Costa.MeridianDirectionEstimate
public import SteklovLean.RegularEndGraph

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open CostaChallenge Set Filter Manifold
open scoped Topology Manifold ContDiff NNReal RealInnerProductSpace
set_option maxHeartbeats 1800000

/-- The singular radial derivative cancels against tangency. -/
theorem costaMeridian_field_normal_derivative
    (x n W : CostaAmbient) (hx : x ≠ 0) (ht : inner ℝ W x = 0)
    (hu : inner ℝ n W = 1) :
    let b := inner ℝ n x
    inner ℝ n (fderiv ℝ costaSphericalMeridianField x (x - b • W)) =
      b * ((x 2 + b * W 2) / ‖x‖ ^ 2) := by
  intro b
  let a : CostaAmbient → ℝ := fun y ↦ y 2 / ‖y‖ ^ 2
  let p : CostaAmbient → CostaAmbient := a • id
  let r : ℝ := ‖x‖
  have hr : 0 < r := by dsimp [r]; exact norm_pos_iff.mpr hx
  have hcoord (y : CostaAmbient) :
      inner ℝ y costaVerticalUnitDirection = y 2 :=
    costaVerticalUnitDirection_inner y
  have haEq : a = fun y : CostaAmbient ↦
      inner ℝ y costaVerticalUnitDirection / ‖y‖ ^ 2 := by
    funext y
    simp [a, hcoord]
  have hnormSqNe : ‖x‖ ^ 2 ≠ 0 :=
    pow_ne_zero 2 (norm_ne_zero_iff.mpr hx)
  have hinnerCont : ContDiffAt ℝ 1
      (fun y : CostaAmbient ↦ inner ℝ y costaVerticalUnitDirection) x :=
    (innerSLFlip ℝ costaVerticalUnitDirection).contDiff.contDiffAt
  have hnormCont : ContDiffAt ℝ 1 (fun y : CostaAmbient ↦ ‖y‖ ^ 2) x :=
    (contDiff_norm_sq ℝ).contDiffAt
  have haCont : ContDiffAt ℝ 1 a x := by
    rw [haEq]
    exact hinnerCont.div hnormCont hnormSqNe
  have haDiff : DifferentiableAt ℝ a x := by
    exact haCont.differentiableAt (by norm_num)
  have haFormula (v : CostaAmbient) :
      fderiv ℝ a x v =
        inner ℝ v costaVerticalUnitDirection / r ^ 2 -
          (2 * inner ℝ x costaVerticalUnitDirection * inner ℝ x v) / r ^ 4 := by
    rw [haEq]
    simpa [r] using
      (RegularEndGraph.fderiv_inner_div_norm_sq_apply
        (x := x) (C := costaVerticalUnitDirection) (v := v) hx)
  have hpHas : HasFDerivAt p
      (a x • ContinuousLinearMap.id ℝ CostaAmbient +
        (fderiv ℝ a x).smulRight x) x := by
    simpa [p] using haDiff.hasFDerivAt.smul (hasFDerivAt_id x)
  have hfieldEq : costaSphericalMeridianField =
      fun y : CostaAmbient ↦ costaVerticalUnitDirection - p y := by
    funext y
    rfl
  have hfieldFormula : fderiv ℝ costaSphericalMeridianField x =
      -(a x • ContinuousLinearMap.id ℝ CostaAmbient +
        (fderiv ℝ a x).smulRight x) := by
    rw [hfieldEq]
    change fderiv ℝ ((fun _ : CostaAmbient ↦ costaVerticalUnitDirection) - p) x = _
    rw [fderiv_sub (differentiableAt_const _) hpHas.differentiableAt]
    have hconst : fderiv ℝ (fun _ : CostaAmbient ↦ costaVerticalUnitDirection) x = 0 :=
      fderiv_const_apply costaVerticalUnitDirection
    rw [hconst, hpHas.fderiv]
    simp only [zero_sub]
  have hn : inner ℝ n (x - b • W) = 0 := by
    rw [inner_sub_right,real_inner_smul_right,hu,mul_one]
    exact sub_self _
  have hv : inner ℝ x (x - b • W) = r ^ 2 := by
    rw [inner_sub_right,real_inner_smul_right,real_inner_comm W x,ht,mul_zero,sub_zero,
      real_inner_self_eq_norm_sq]
  rw [hfieldFormula]
  change inner ℝ n (-(a x • (x - b • W) + fderiv ℝ a x (x - b • W) • x)) = _
  rw [inner_neg_right,inner_add_right,real_inner_smul_right,hn,mul_zero,zero_add,
    real_inner_smul_right,haFormula,hv,inner_sub_left,real_inner_smul_left,hcoord,hcoord]
  change -((_ - _) * b) = b * ((x 2 + b * W 2) / r ^ 2)
  field_simp
  ring

lemma meridian_scalar_chain {ε : ℝ}
    [ChartedSpace (EuclideanHalfSpace 2) (costaRegularExteriorSet ε)]
    (X : costaRegularExteriorSet ε → Space) (q : costaRegularExteriorSet ε)
    (hX : MDifferentiableAt SurfaceModel 𝓘(ℝ, Space) X q)
    (F : Space → ℝ) (hf : DifferentiableAt ℝ F (X q)) (v : Plane) :
    mvfderiv SurfaceModel (F ∘ X) q v = fderiv ℝ F (X q) (mvfderiv SurfaceModel X q v) := by
  have hh := mvfderiv_comp_apply (f := X) (g := F) q
    (mdifferentiableAt_iff_differentiableAt.mpr hf) hX v
  rw [mvfderiv,mvfderiv,mfderiv_eq_fderiv] at hh
  exact hh

theorem costaChallenge_theta_meridian_formula
    (H : HoffmanMeeks1985CostaEmbeddedness) (D : CostaBackground)
    (ha : costaChallengeIsArticleBackground D)
    (s : ℝ) (hs : 0 < s) (hr : s < costaExteriorAtlasRadius H) :
    letI := costaExteriorChartedSpace H s hs hr
    letI := costaExteriorChartedSpace_isManifold H s hs hr
    ∀ q : costaRegularExteriorSet s,
      let X := fun p : costaRegularExteriorSet s => D.position p.val
      let θ := fun p : costaRegularExteriorSet s => D.theta p.val
      let x := X q
      let n := D.normal q.val
      let b := inner ℝ n x
      let W := (1 / θ q) • D.field x
      x ≠ 0 → ‖x‖ < 2 * D.radius →
      ∀ v : Plane, mvfderiv SurfaceModel X q v = x - b • W →
      mvfderiv SurfaceModel θ q v =
        b * ((x 2 + b * W 2) / ‖x‖ ^ 2) +
        θ q * inner ℝ (fderiv ℝ D.normalExtension x (x - b • W)) (W - n) := by
  let := costaExteriorChartedSpace H s hs hr
  let := costaExteriorChartedSpace_isManifold H s hs hr
  intro q X θ x n b W hx hi v hv
  have hr' (p : costaRegularExteriorSet s) : p.val ∈ costaRegular := by
    rw [costaChallenge_regular]; exact p.property.1
  have hX : MDifferentiableAt SurfaceModel 𝓘(ℝ, Space) X q := by
    unfold X
    rw [ha.1]
    exact ((contMDiffOn_costaTorusPosition.contMDiffAt
      (isOpen_costaRegularTorusDomain.mem_nhds q.property.1)).comp q
      (costaChallenge_exterior_inclusion_smooth H s hr hs q)).mdifferentiableAt (by simp)
  have hN := D.normalExtension_smooth.differentiable (by simp) x
  have hF := D.field_smooth.differentiableOn (by simp) x hx
    |>.differentiableAt (isOpen_ne_fun continuous_id continuous_const |>.mem_nhds hx)
  have hg : D.field =ᶠ[𝓝 x] costaSphericalMeridianField := by
    filter_upwards [isOpen_ne_fun continuous_id continuous_const |>.mem_nhds hx,
      continuousAt_id.norm.eventually_lt_const hi] with y hy hy'
    exact D.field_inner y hy hy'.le
  have hn : D.normalExtension x = n := D.normalExtension_eq _ (hr' q)
  have hz : θ q ≠ 0 := ne_of_gt (lt_of_lt_of_le (by norm_num) (D.theta_bound _ (hr' q)))
  have ht : inner ℝ W x = 0 := by
    unfold W
    rw [real_inner_smul_left,hg.eq_of_nhds,real_inner_comm,costaSphericalMeridianField_tangent,
      mul_zero]
  have hu : inner ℝ n W = 1 := by
    unfold W
    rw [real_inner_smul_right,real_inner_comm]
    change 1 / θ q * inner ℝ (D.field (D.position q.val)) (D.normal q.val) = _
    rw [← D.theta_eq _ (hr' q),div_mul_cancel₀ _ hz]
  let Y := x - b • W
  let Z := fderiv ℝ D.normalExtension x Y
  have ho : inner ℝ Z n = 0 := by
    let g := fun y => inner ℝ (D.normalExtension y) (D.normalExtension y)
    have he : g ∘ X = fun _ => (1 : ℝ) := by
      funext p
      simp only [Function.comp_apply,g,X,D.normalExtension_eq _ (hr' p),
        real_inner_self_eq_norm_sq,D.normal_unit _ (hr' p),one_pow]
    have hh := meridian_scalar_chain X q hX g (hN.inner ℝ hN) v
    rw [he,mvfderiv_const,hv] at hh
    change 0 = fderiv ℝ (fun y => inner ℝ (D.normalExtension y) (D.normalExtension y)) x Y at hh
    rw [fderiv_inner_apply ℝ hN hN,hn,real_inner_comm _ n] at hh
    change 0 = inner ℝ Z n + inner ℝ Z n at hh
    linarith
  let g := fun y => inner ℝ (D.normalExtension y) (D.field y)
  have he : θ = g ∘ X := by
    funext p
    simp only [Function.comp_apply,g,X,θ,D.normalExtension_eq _ (hr' p),
      D.theta_eq _ (hr' p),real_inner_comm (D.normal p.val)]
  conv_lhs => rw [he]
  rw [meridian_scalar_chain X q hX g (hN.inner ℝ hF),hv]
  change fderiv ℝ (fun y => inner ℝ (D.normalExtension y) (D.field y)) x Y = _
  rw [fderiv_inner_apply ℝ hN hF,hn,hg.fderiv_eq]
  have hfw : D.field x = θ q • W := by
    unfold W
    rw [smul_smul,mul_one_div,div_self hz,one_smul]
  rw [hfw,real_inner_smul_right,inner_sub_right,ho,sub_zero]
  exact congrArg (fun t => t + θ q * inner ℝ Z W)
    (costaMeridian_field_normal_derivative x n W hx ht hu)

lemma field_coordinate_bound (x : Space) : |x 2| ≤ ‖x‖ := by
  have hvertical : ‖costaVerticalUnitDirection‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    simp [costaVerticalUnitDirection, costaAmbientCoordinates, Fin.sum_univ_three]
  simpa only [costaVerticalUnitDirection_inner,hvertical,mul_one] using
    abs_real_inner_le_norm x costaVerticalUnitDirection

lemma meridian_theta_bound_aux (x n W : Space) (L : Space →L[ℝ] Space)
    (ε A C M θ : ℝ) (hε : 0 < ε) (_hA : 0 < A) (hC : 0 < C) (hM : 0 < M)
    (hx : ‖x‖ = ε) (hn : ‖n‖ = 1) (hw : ‖W - n‖ ≤ C * ε)
    (hc : C * ε < 1) (hh : |x 2| ≤ A * ε ^ 2)
    (hb : |inner ℝ n x| ≤ C * ε ^ 2) (hl : ‖L‖ ≤ M) (ht : |θ| ≤ 2) :
    let b := inner ℝ n x
    |b * ((x 2 + b * W 2) / ‖x‖ ^ 2) + θ * inner ℝ (L (x - b • W)) (W - n)| ≤
      (C * (A + C * 2) + 2 * M * 3 * C) * ε ^ 2 := by
  intro b
  have hW : ‖W‖ ≤ 2 := by linarith [norm_sub_norm_le W n]
  have h₁ : |(x 2 + b * W 2) / ‖x‖ ^ 2| ≤ A + C * 2 := by
    rw [hx,abs_div,abs_of_pos (sq_pos_of_pos hε),div_le_iff₀ (sq_pos_of_pos hε)]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul]
    exact (add_le_add hh (mul_le_mul hb ((field_coordinate_bound W).trans hW)
      (abs_nonneg _) (by positivity))).trans_eq (by ring)
  have h₂ : ‖x - b • W‖ ≤ 3 * ε := by
    have h : |b| ≤ ε := hb.trans (by nlinarith)
    refine (norm_sub_le _ _).trans ?_
    rw [hx,norm_smul,Real.norm_eq_abs]
    linarith [mul_le_mul h hW (norm_nonneg _) hε.le]
  have h₃ := (L.le_opNorm (x - b • W)).trans (mul_le_mul hl h₂ (norm_nonneg _) hM.le)
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul]
  have hu := (abs_real_inner_le_norm (L (x - b • W)) (W - n)).trans
    (mul_le_mul h₃ hw (norm_nonneg _) (by positivity))
  exact (add_le_add (mul_le_mul hb h₁ (abs_nonneg _) (by positivity))
    (mul_le_mul ht hu (abs_nonneg _) (by norm_num))).trans_eq (by ring)

theorem costaChallenge_theta_meridian_quadratic
    (H : HoffmanMeeks1985CostaEmbeddedness) (D : CostaBackground)
    (ha : costaChallengeIsArticleBackground D) :
    ∃ K > 0, ∃ δ > 0, ∀ s (hs : 0 < s), s < δ → ∀ hr : s < costaExteriorAtlasRadius H,
    letI := costaExteriorChartedSpace H s hs hr
    letI := costaExteriorChartedSpace_isManifold H s hs hr
    ∀ q : costaRegularExteriorSet s, q.val ∈ frontier (costaPhysicalHoleDomain s) →
      let X := fun p : costaRegularExteriorSet s => D.position p.val
      let θ := fun p : costaRegularExteriorSet s => D.theta p.val
      let b := inner ℝ (D.normal q.val) (X q)
      ∀ v : Plane, mvfderiv SurfaceModel X q v = X q - (b / θ q) • D.field (X q) →
        |mvfderiv SurfaceModel θ q v| ≤ K * s ^ 2 := by
  obtain ⟨C,hC,a,ha',h⟩ := costaMeridian_normalized_field_estimate H D ha
  obtain ⟨A,hA,_,_,b,hb,hgraph⟩ := saddleGraphSphere_height_gradient_bounds
  obtain ⟨_,_,c,hc,_,_,hl⟩ := costaPhysicalHoleBoundary_tangential_velocity_bound H
  obtain ⟨M,hm⟩ := (isCompact_closedBall (0 : Space) 1).exists_bound_of_continuousOn
    (D.normalExtension_smooth.continuous_fderiv (by simp)).continuousOn
  refine ⟨C * (A + C * 2) + 2 * (|M|+1) * 3 * C,by positivity,
    min (min a b) (min c (min D.radius (min (1/C) 1))),by have := D.radius_pos; positivity,?_⟩
  intro s hs he hr
  let := costaExteriorChartedSpace H s hs hr
  let := costaExteriorChartedSpace_isManifold H s hs hr
  intro q hq X θ B v hv
  simp only [lt_min_iff] at he
  obtain ⟨⟨h₁,h₂⟩,h₃,h₄,h₅,h₆⟩ := he
  obtain ⟨hx,hn,ht,hw⟩ := h s hs h₁ q.val hq
  obtain ⟨z,_,hz,hreg,_,_,_,hlev,hxz,_⟩ := hl s hs h₃ q.val hq 1
  let x := X q
  let n := D.normal q.val
  let W := (1 / θ q) • D.field x
  change ‖x‖ = s at hx
  have hx' := norm_pos_iff.mp (hx.symm ▸ hs : 0 < ‖x‖)
  have hi : ‖x‖ < 2 * D.radius := by linarith
  have hX : x = saddleGraphEuclideanPosition (saddleHorizontalCoordinate z) := by
    unfold x X
    rw [ha.1,← hz]
    exact (costaChallenge_position_lift hreg).trans hxz
  have hh : |x 2| ≤ A * s ^ 2 := by
    rw [hX]
    simpa [saddleGraphEuclideanPosition,graphAmbientEquiv,graphLinearEquiv] using
      (hgraph s hs h₂ _ hlev).1
  have hsmall : C * s < 1 := by rw [mul_comm]; exact (lt_div_iff₀ hC).mp h₅
  have hsup := (costaMeridian_projection_estimate x n W s C hs hC hsmall hx hn ht hw).1
  have ht' : |θ q| ≤ 2 := by
    have hr' : q.val ∈ costaRegular := by rw [costaChallenge_regular]; exact q.property.1
    have hf : D.field x = costaSphericalMeridianField x :=
      D.field_inner _ hx' hi.le
    unfold θ
    rw [D.theta_eq _ hr']
    refine (abs_real_inner_le_norm _ _).trans ?_
    change ‖D.field x‖ * ‖D.normal q.val‖ ≤ _
    rw [hn,mul_one,hf]
    exact costaSphericalMeridianField_norm_le_two _
  have hv' : mvfderiv SurfaceModel X q v = x - B • W := by
    unfold W x
    rw [hv,smul_smul,mul_one_div]
  rw [costaChallenge_theta_meridian_formula H D ha s hs hr q hx' hi v hv']
  exact meridian_theta_bound_aux x n W _ s A C (|M|+1) (θ q) hs hA hC (by positivity)
    hx hn hw hsmall hh hsup ((hm x (by simpa [hx] using h₆.le)).trans
      (by linarith [le_abs_self M])) ht'


end SteklovLean.Costa
