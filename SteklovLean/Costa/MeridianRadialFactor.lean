module

public import SteklovLean.Costa.EndInversionPlanarTaylor
public import SteklovLean.Costa.MeridianThetaDerivative

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open Set CostaChallenge
open scoped ContDiff unitInterval RealInnerProductSpace
set_option maxHeartbeats 1200000

/-- Smooth radial factorization, including the scale zero fibre. -/
theorem costa_smooth_radial_factor {E F : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (f : E → F) (hf : ContDiff ℝ ∞ f) :
    ∃ A : E → E →L[ℝ] F, ContDiff ℝ ∞ A ∧ A 0 = fderiv ℝ f 0 ∧
      ∀ x, f x = f 0 + A x x := by
  let R : E →L[ℝ] C(I,E) :=
    { toFun := fun x => ⟨fun t => t.val • x, by fun_prop⟩
      map_add' := by intros; ext; simp [smul_add]
      map_smul' := by intro c x; apply ContinuousMap.ext; intro t; exact smul_comm t.val c x
      cont := by
        apply ContinuousMap.continuous_of_continuous_uncurry
        change Continuous (fun p : E × I => p.2.val • p.1)
        fun_prop }
  let g : C(E,E →L[ℝ] F) := ⟨fderiv ℝ f,hf.continuous_fderiv (by simp)⟩
  let A := fun x => costaTrajectoryIntegral (g.comp (R x)) 1
  have hA (x : E) : A x = ∫ t in (0:ℝ)..1, fderiv ℝ f (t • x) := by
    change (∫ t in (0:ℝ)..1, fderiv ℝ f ((projIcc 0 1 zero_le_one t).val • x)) = _
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le zero_le_one] at ht
    simp only [projIcc_of_mem _ ht]
  refine ⟨A,?_,?_,?_⟩
  · exact (ContinuousMap.evalCLM (M := E →L[ℝ] F) ℝ (1:I)).contDiff.comp
      (costaTrajectoryIntegral.contDiff.comp
        ((costaTrajectory_contDiff g (hf.fderiv_right (by simp))).comp R.contDiff))
  · simp [hA]
  · intro x
    rw [hA,add_comm,← sub_eq_iff_eq_add]
    have hc : Continuous (fun t : ℝ => fderiv ℝ f (t • x)) :=
      (hf.continuous_fderiv (by simp)).comp (by fun_prop)
    rw [ContinuousLinearMap.intervalIntegral_apply (μ := MeasureTheory.volume)
      (hc.intervalIntegrable 0 1) x]
    simpa using sub_eq_intervalIntegral_fderiv_of_contDiff f (hf.of_le (by simp)) 0 x

open Metric Filter
open scoped Topology

/-- Smooth profiles of the actual position and height near the saddle.
The scale variable multiplies the displacement in the universal cover. -/
theorem costa_saddle_radial_profiles :
    ∃ (X : ℝ × ℂ → CostaAmbient) (Z : ℝ × ℂ → ℝ),
      ContDiff ℝ ∞ X ∧ ContDiff ℝ ∞ Z ∧
      ∃ δ > 0, ∀ s : ℝ, ∀ y : ℂ, ‖s • y‖ < δ →
        costaEuclideanCover (omega + s • y) = s • X (s,y) ∧
        costaEuclideanCover (omega + s • y) 2 = s^2 * Z (s,y) := by
  obtain ⟨r,hr,hr'⟩ := Metric.mem_nhds_iff.mp
    (isOpen_costaRegularParameters.mem_nhds omega_mem_costaRegularParameters)
  let b : ContDiffBump omega := ⟨r/3,r/2,by positivity,by linarith⟩
  let g := fun z => b z • costaEuclideanCover z
  have hg : ContDiff ℝ ∞ g := by
    apply contDiff_iff_contDiffAt.mpr
    intro z
    by_cases hz : z ∈ ball omega r
    · exact b.contDiff.contDiffAt.smul (contDiffAt_costaEuclideanCover (hr' hz))
    · apply (contDiffAt_const (c := (0:CostaAmbient))).congr_of_eventuallyEq
      have h : b.rOut < dist z omega := by
        rw [mem_ball,not_lt] at hz
        change r/2 < _
        linarith
      filter_upwards [(continuous_id.dist continuous_const).continuousAt.eventually_const_lt h]
        with w hw
      change b.rOut < dist w omega at hw
      simp [g,b.zero_of_le_dist hw.le]
  let f := fun z : ℂ => g (omega + z)
  have hf : ContDiff ℝ ∞ f := hg.comp (contDiff_const.add contDiff_id)
  have he (z : ℂ) (hz : ‖z‖ < b.rIn) : f z = costaEuclideanCover (omega + z) := by
    unfold f g
    rw [b.one_of_mem_closedBall,one_smul]
    simpa [mem_closedBall,dist_eq_norm] using hz.le
  have h0 : f 0 = 0 := by rw [he 0 (by simpa using b.rIn_pos),add_zero,costaEuclideanCover_omega]
  have hd : fderiv ℝ f 0 = fderiv ℝ costaEuclideanCover omega := by
    have hh : f =ᶠ[𝓝 0] (fun z => costaEuclideanCover (omega + z)) := by
      filter_upwards [ball_mem_nhds (0:ℂ) b.rIn_pos] with z hz
      exact he z (by simpa [mem_ball] using hz)
    rw [hh.fderiv_eq]
    have h := ((contDiffAt_costaEuclideanCover (show omega + 0 ∈ costaRegularParameters by
      simpa using omega_mem_costaRegularParameters)).differentiableAt (by simp)).hasFDerivAt.comp
      (0:ℂ) ((hasFDerivAt_id (𝕜 := ℝ) (0:ℂ)).const_add omega)
    simpa [Function.comp_def] using h.fderiv
  obtain ⟨A,hA,hA0,ha⟩ := costa_smooth_radial_factor f hf
  obtain ⟨B,hB,_,hb⟩ := costa_smooth_radial_factor A hA
  let L := fun p : ℝ × ℂ => p.1 • p.2
  have hl : ContDiff ℝ ∞ L := contDiff_fst.smul contDiff_snd
  refine ⟨fun p => A (L p) p.2,
    fun p => inner ℝ (B (L p) p.2 p.2) costaVerticalUnitDirection,
    (hA.comp hl).clm_apply contDiff_snd,
    (((hB.comp hl).clm_apply contDiff_snd).clm_apply contDiff_snd).inner ℝ contDiff_const,
    b.rIn,b.rIn_pos,?_⟩
  intro s y hy
  have h : costaEuclideanCover (omega + s • y) = s • A (s • y) y := by
    rw [← he _ hy,ha,h0,zero_add,map_smul]
  refine ⟨h,?_⟩
  have hv : inner ℝ (A 0 y) costaVerticalUnitDirection = 0 := by
    rw [hA0,hd,real_inner_comm,fderiv_costaEuclideanCover omega_mem_costaRegularParameters]
    have hn : costaVerticalUnitDirection = costaGaussNormal omega := by
      rw [costaGaussNormal_omega]
      ext i
      fin_cases i <;> simp [costaVerticalUnitDirection,costaAmbientCoordinates]
    rw [hn]
    exact costaGaussNormal_orthogonal omega_mem_costaRegularParameters y
  rw [← costaVerticalUnitDirection_inner,h,hb (s • y),map_smul,add_apply,
    smul_apply,real_inner_smul_left,inner_add_left,hv,real_inner_smul_left]
  simp [L,pow_two,mul_assoc]

/-- Factor the support using the smooth ambient normal of the article. -/
theorem costa_saddle_support_profiles (D : CostaBackground)
    (ha : costaChallengeIsArticleBackground D) :
    ∃ (X N : ℝ × ℂ → Space) (Z B : ℝ × ℂ → ℝ),
      ContDiff ℝ ∞ X ∧ ContDiff ℝ ∞ N ∧ ContDiff ℝ ∞ Z ∧ ContDiff ℝ ∞ B ∧
      ∃ δ > 0, ∀ s : ℝ, ∀ y : ℂ, ‖s • y‖ < δ →
        let q := costaTorusProjection (omega + s • y)
        D.position q = s • X (s,y) ∧
        D.normal q = costaVerticalUnitDirection + s • N (s,y) ∧
        D.position q 2 = s^2 * Z (s,y) ∧
        inner ℝ (D.normal q) (D.position q) = s^2 * B (s,y) := by
  obtain ⟨X,Z,hX,hZ,a,ha',hp⟩ := costa_saddle_radial_profiles
  obtain ⟨A,hA,_,h⟩ := costa_smooth_radial_factor D.normalExtension D.normalExtension_smooth
  obtain ⟨r,hr,hr'⟩ := Metric.mem_nhds_iff.mp
    (isOpen_costaRegularParameters.mem_nhds omega_mem_costaRegularParameters)
  have h0 : D.normalExtension 0 = costaVerticalUnitDirection := by
    have hreg : costaTorusProjection omega ∈ costaRegular := by
      rw [costaChallenge_regular]
      exact costaSaddleParameter.property
    have he := D.normalExtension_eq _ hreg
    rw [ha.1,ha.2.1,show costaChallengePosition (costaTorusProjection omega) = costaEuclideanCover omega from
      costaChallenge_position_lift omega_mem_costaRegularParameters,
      costaEuclideanCover_omega] at he
    rw [he]
    change costaUnitNormal costaSaddleParameter = _
    rw [costaSaddleParameter_normal]
    ext i
    fin_cases i <;> simp [costaVerticalUnitDirection,costaAmbientCoordinates]
  let N := fun p : ℝ × ℂ => A (p.1 • X p) (X p)
  have hN : ContDiff ℝ ∞ N := (hA.comp (contDiff_fst.smul hX)).clm_apply hX
  refine ⟨X,N,Z,fun p => Z p + inner ℝ (N p) (X p),hX,hN,hZ,hZ.add (hN.inner ℝ hX),
    min a r,lt_min ha' hr,?_⟩
  intro s y hy q
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hy
  have hz : omega + s • y ∈ costaRegularParameters := hr' (by
    simpa [mem_ball,dist_eq_norm] using h₂)
  have hq : q ∈ costaRegular := by
    rw [costaChallenge_regular]
    exact (mem_costaRegularTorusDomain _).mpr hz
  have hx : D.position q = costaEuclideanCover (omega + s • y) := by
    rw [ha.1]
    exact costaChallenge_position_lift hz
  obtain ⟨he,ht⟩ := hp s y h₁
  have hn : D.normal q = costaVerticalUnitDirection + s • N (s,y) := by
    rw [← D.normalExtension_eq _ hq,h,h0,hx,he,map_smul]
  refine ⟨hx.trans he,hn,hx ▸ ht,?_⟩
  rw [hn,inner_add_left,real_inner_comm (D.position q),
    costaVerticalUnitDirection_inner,hx,ht,he,real_inner_smul_left,real_inner_smul_right]
  ring

lemma scaled_theta_algebra (s t z b : ℝ) (x w n R : Space) (L : Space →L[ℝ] Space)
    (hs : 0 < s) (ht : t ≠ 0) (he : w - t • n = s • R) :
    let W := (1/t) • w
    t * (s^2*b * ((s^2*z + s^2*b * W 2) / s^2) +
      t * inner ℝ (L (s • x - (s^2*b) • W)) (W - n)) =
    s^2 * (b * (t*z + b*w 2) +
      inner ℝ (L (t • x - (s*b) • w)) R) := by
  intro W
  have hw : W - n = (s/t) • R := by
    rw [div_eq_mul_one_div, mul_smul, ← smul_comm, ← he, smul_sub, smul_smul,
      one_div,inv_mul_cancel₀ ht,one_smul]
    simp [W]
  have hv : s • x - (s^2*b) • W = (s/t) • (t • x - (s*b) • w) := by
    unfold W
    rw [smul_sub,smul_smul,smul_smul,smul_smul,div_mul_cancel₀ _ ht]
    congr 2
    ring
  have hc : W 2 = 1/t * w 2 := rfl
  rw [hw,hv,hc,map_smul,real_inner_smul_left,real_inner_smul_right]
  field_simp

/-- A smooth numerator for the logarithmic derivative of θ in the oblique
direction, valid on the actual sphere. Only the bounded factor θ² remains
in the denominator. -/
theorem costa_meridian_theta_radial_profile (H : HoffmanMeeks1985CostaEmbeddedness)
    (D : CostaBackground) (ha : costaChallengeIsArticleBackground D) :
    ∃ T P : ℝ × ℂ → ℝ, ContDiff ℝ ∞ T ∧ ContDiff ℝ ∞ P ∧
    ∃ δ > 0, ∀ s (hs : 0 < s), s < D.radius → ∀ hr : s < costaExteriorAtlasRadius H,
    letI := costaExteriorChartedSpace H s hs hr
    letI := costaExteriorChartedSpace_isManifold H s hs hr
    ∀ (q : costaRegularExteriorSet s) (y : ℂ), ‖s • y‖ < δ →
      q.val = costaTorusProjection (omega + s • y) → ‖D.position q.val‖ = s →
      let x := D.position q.val
      let b := inner ℝ (D.normal q.val) x
      let t := D.theta q.val
      t = 1 + s*T (s,y) ∧
      ∀ v : Plane, mvfderiv SurfaceModel (fun p : costaRegularExteriorSet s => D.position p.val) q v =
          x - (b/t) • D.field x →
        t * mvfderiv SurfaceModel (fun p : costaRegularExteriorSet s => D.theta p.val) q v =
          s^2*P (s,y) := by
  obtain ⟨X,N,Z,B,hX,hN,hZ,hB,δ,hδ,h⟩ := costa_saddle_support_profiles D ha
  let n := fun p : ℝ × ℂ => costaVerticalUnitDirection + p.1 • N p
  let F := fun p => -(Z p • X p)
  let w := fun p : ℝ × ℂ => costaVerticalUnitDirection + p.1 • F p
  let T := fun p => inner ℝ (F p - N p) (n p)
  let t := fun p : ℝ × ℂ => 1 + p.1*T p
  let L := fun p : ℝ × ℂ => fderiv ℝ D.normalExtension (p.1 • X p)
  let P := fun p : ℝ × ℂ =>
    B p * (t p * Z p + B p * inner ℝ (w p) costaVerticalUnitDirection) +
    inner ℝ (L p (t p • X p - (p.1 * B p) • w p)) (F p - N p - T p • n p)
  have hn : ContDiff ℝ ∞ n := contDiff_const.add (contDiff_fst.smul hN)
  have hf : ContDiff ℝ ∞ F := (hZ.smul hX).neg
  have hw : ContDiff ℝ ∞ w := contDiff_const.add (contDiff_fst.smul hf)
  have ht : ContDiff ℝ ∞ T := (hf.sub hN).inner ℝ hn
  have ht' : ContDiff ℝ ∞ t := contDiff_const.add (contDiff_fst.mul ht)
  have hl : ContDiff ℝ ∞ L := (D.normalExtension_smooth.fderiv_right (by simp)).comp
    (contDiff_fst.smul hX)
  refine ⟨T,P,ht,?_,δ,hδ,?_⟩
  · exact (hB.mul ((ht'.mul hZ).add (hB.mul (hw.inner ℝ contDiff_const)))).add
      ((hl.clm_apply ((ht'.smul hX).sub ((contDiff_fst.mul hB).smul hw))).inner ℝ
        ((hf.sub hN).sub (ht.smul hn)))
  intro s hs hd hr
  let := costaExteriorChartedSpace H s hs hr
  let := costaExteriorChartedSpace_isManifold H s hs hr
  intro q y hy hq hx x b a
  let p := (s,y)
  have hreg : q.val ∈ costaRegular := by rw [costaChallenge_regular]; exact q.property.1
  have hne : a ≠ 0 := ne_of_gt (lt_of_lt_of_le (by norm_num) (D.theta_bound _ hreg))
  have hpos : x ≠ 0 := norm_pos_iff.mp (hx.symm ▸ hs : 0 < ‖x‖)
  have hi : ‖x‖ < 2 * D.radius := hx.trans_lt (by linarith)
  have hp : x = s • X p ∧ D.normal q.val = n p ∧ x 2 = s^2 * Z p ∧ b = s^2 * B p := by
    unfold b x
    rw [hq]
    exact h s y hy
  obtain ⟨hex,hen,hez,heb⟩ := hp
  have hew : D.field x = w p := by
    rw [D.field_inner x hpos hi.le]
    change costaVerticalUnitDirection - (x 2 / ‖x‖ ^ 2) • x = _
    rw [hez,show ‖x‖ = s from hx,mul_div_cancel_left₀ _ (pow_ne_zero 2 hs.ne'),hex]
    simp [w,p,F,sub_eq_add_neg,smul_comm (Z (s,y)) s]
  have hdiff : w p - n p = s • (F p - N p) := by simp [w,n,p,smul_sub]
  have he : a = 1 + s*T p := by
    have hu : ‖n p‖ = 1 := by rw [← hen,ha.2.1]; exact costaTorusGaussNormal_norm _
    change D.theta q.val = _
    rw [D.theta_eq _ hreg,hen,show D.position q.val = x from rfl,hew]
    unfold T
    rw [← real_inner_smul_left,← hdiff,inner_sub_left,real_inner_self_eq_norm_sq,hu]
    ring
  refine ⟨he,?_⟩
  intro v hv
  rw [div_eq_mul_one_div,mul_smul] at hv
  have hfml := costaChallenge_theta_meridian_formula H D ha s hs hr q hpos hi v hv
  have her : w p - a • n p = s • (F p - N p - T p • n p) := by
    rw [he,add_smul,one_smul,smul_sub,← hdiff,smul_smul,sub_add_eq_sub_sub]
  have eq := scaled_theta_algebra s a (Z p) (B p) (X p) (w p) (n p)
    (F p - N p - T p • n p) (fderiv ℝ D.normalExtension x) hs hne her
  rw [hfml]
  change a * (b * ((x 2 + b * ((1/a) • D.field x) 2) / ‖x‖^2) +
    a * inner ℝ (fderiv ℝ D.normalExtension x (x - b • ((1/a) • D.field x)))
      ((1/a) • D.field x - D.normal q.val)) = _
  rw [heb,hez,show ‖x‖ = s from hx,hew,hen,hex]
  rw [hex] at eq
  refine eq.trans ?_
  unfold P
  rw [costaVerticalUnitDirection_inner,he]

/-- The coefficient itself has a globally smooth rescaled representative.
The modified denominator agrees with θ² everywhere on the physical boundary. -/
theorem costa_meridian_log_theta_profile (H : HoffmanMeeks1985CostaEmbeddedness)
    (D : CostaBackground) (ha : costaChallengeIsArticleBackground D) :
    ∃ P : ℝ × ℂ → ℝ, ContDiff ℝ ∞ P ∧
    ∃ δ > 0, ∀ s (hs : 0 < s), s < D.radius → ∀ hr : s < costaExteriorAtlasRadius H,
    letI := costaExteriorChartedSpace H s hs hr
    letI := costaExteriorChartedSpace_isManifold H s hs hr
    ∀ (q : costaRegularExteriorSet s) (y : ℂ), ‖s • y‖ < δ →
      q.val = costaTorusProjection (omega + s • y) → ‖D.position q.val‖ = s →
      let x := D.position q.val
      let b := inner ℝ (D.normal q.val) x
      let t := D.theta q.val
      ∀ v : Plane, mvfderiv SurfaceModel (fun p : costaRegularExteriorSet s => D.position p.val) q v =
          x - (b/t) • D.field x →
        mvfderiv SurfaceModel (fun p : costaRegularExteriorSet s => D.theta p.val) q v / t =
          s^2*P (s,y) := by
  obtain ⟨T,P,hT,hP,δ,hδ,h⟩ := costa_meridian_theta_radial_profile H D ha
  let t := fun p : ℝ × ℂ => 1 + p.1*T p
  let g := fun a : ℝ => a^2 + Real.smoothTransition (1 - 2*a)
  have hg : ContDiff ℝ ∞ g := (contDiff_id.pow 2).add
    (Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_const.mul contDiff_id)))
  have hne (a : ℝ) : g a ≠ 0 := by
    by_cases ha : a = 0
    · subst a
      norm_num [g,Real.smoothTransition.one_of_one_le]
    exact ne_of_gt (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero ha) (Real.smoothTransition.nonneg _))
  have ht : ContDiff ℝ ∞ t := contDiff_const.add (contDiff_fst.mul hT)
  refine ⟨fun p => P p / g (t p),hP.div (hg.comp ht) (fun p => hne _),δ,hδ,?_⟩
  intro s hs hd hr
  let := costaExteriorChartedSpace H s hs hr
  let := costaExteriorChartedSpace_isManifold H s hs hr
  intro q y hy hq hx x b a v hv
  obtain ⟨he,hv'⟩ := h s hs hd hr q y hy hq hx
  have hb : 1/2 ≤ a := D.theta_bound _ (by rw [costaChallenge_regular]; exact q.property.1)
  have hd' : g (t (s,y)) = a^2 := by
    change a = t (s,y) at he
    rw [← he]
    simp [g,Real.smoothTransition.zero_of_nonpos (show 1 - 2*a ≤ 0 by linarith)]
  dsimp only
  rw [hd',← mul_div_assoc,← hv' v hv]
  change _ / a = a * _ / a^2
  have ha' : 0 < a := by linarith
  field_simp

end SteklovLean.Costa
