module

public import SteklovLean.Costa.ChallengeRobinTrace
public import SteklovLean.Costa.MeridianRadialFactor
public import SteklovLean.Costa.MeridianValueTrace
public import SteklovLean.Costa.RobinConormalReplacement
public import SteklovLean.Costa.UniformConormalScaleDerivative

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open Filter Set Metric Manifold
open scoped Topology NNReal ContDiff Manifold
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 100000


open CostaChallenge

lemma disk_small {ε : ℝ} (hε : 0 < ε) (he : ε < 1/4) (y : ℂ) (hy : ‖y‖ ≤ 2) :
    omega + (ε / Real.pi) • y ∈ ball omega (1/4) := by
  rw [mem_ball,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,
    abs_of_pos (div_pos hε Real.pi_pos),div_mul_eq_mul_div,div_lt_iff₀ Real.pi_pos]
  nlinarith [Real.pi_gt_three]

lemma disk_derivative {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε) (he : ε < 1/4)
    (hn : ε < costaBoundaryNormalRadius hHM) (q : CostaPhysicalHoleBoundary ε)
    (y : ℂ) (hy : q.val = costaTorusProjection (omega + (ε / Real.pi) • y)) (hy' : ‖y‖ ≤ 2)
    (F : ℂ → E) (hd : ContDiff ℝ ∞ F) (g : C(CostaPhysicalHoleBoundary ε,E))
    (hg : ∀ r, ∃ u : ℂ, ‖u‖ ≤ 2 ∧ r.val = costaTorusProjection (omega + (ε / Real.pi) • u) ∧
      g r = F u) :
    let hεatlas := hn.trans_le (costaBoundaryNormalRadius_le hHM)
    let := costaPhysicalBoundaryChartedSpace hHM ε hε hεatlas
    ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ g q ∧
    mvfderiv 𝓘(ℝ, ℝ) g q (costaBoundaryCanonicalTangent hHM ε hε hn q) =
      (Real.pi / ε) • fderiv ℝ F y
        (complexCovectorUnitTangent (costaBoundaryFlatLevelCovector ε q)) := by
  intro hεatlas inst
  let z := omega + (ε / Real.pi) • y
  obtain ⟨p, hp, hproj⟩ := isLocalHomeomorph_costaTorusProjection z
  have hpz : p z = q.val := (congrFun hproj.symm z).trans hy.symm
  have htarget : q.val ∈ p.target := hpz ▸ p.map_source hp
  let L : CostaPhysicalHoleBoundary ε → ℂ := fun r => p.symm r.val
  have hL : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ L q := by
    have hInv := contMDiffAt_costa_cover_inverse p hproj.symm q.val htarget
    have hinc := (contMDiff_costaPhysicalBoundary_inclusion hHM ε hε hεatlas) q
    simpa only [L, Function.comp_def] using hInv.comp q hinc
  have hprojNear : ∀ᶠ r : CostaPhysicalHoleBoundary ε in 𝓝 q,
      costaTorusProjection (L r) = r.val := by
    have hnear := continuousAt_subtype_val.eventually
      (p.open_target.mem_nhds htarget)
    filter_upwards [hnear] with r hr
    calc
      costaTorusProjection (p.symm r.val) = p (p.symm r.val) := by rw [hproj]
      _ = r.val := p.right_inv hr
  have hlq : L q = z := by unfold L; rw [← hpz,p.left_inv hp]
  let A := fun w : ℂ => (Real.pi / ε) • (w - omega)

  have haz : A z = y := by
    unfold A z
    rw [add_sub_cancel_left,smul_smul,div_mul_div_cancel₀ hε.ne',div_self Real.pi_ne_zero,one_smul]
  let B := F ∘ A
  have hnear := hL.continuousAt.eventually (isOpen_ball.mem_nhds
    (show L q ∈ ball omega (1/4) by rw [hlq]; exact disk_small hε he y hy'))
  have heq : ⇑g =ᶠ[𝓝 q] B ∘ L := by
    filter_upwards [hprojNear,hnear] with r hr hball
    obtain ⟨u,hu,hr',hgu⟩ := hg r
    have hh := costaTorusProjection_injOn_quarter_ball omega hball (disk_small hε he u hu)
      (hr.trans hr')
    change g r = F (A (L r))
    rw [hgu,hh]
    unfold A
    rw [add_sub_cancel_left,smul_smul,div_mul_div_cancel₀ hε.ne',div_self Real.pi_ne_zero,one_smul]
  have hs : ContDiff ℝ ∞ B := hd.comp (by unfold A; fun_prop)
  refine ⟨((hs.contMDiff _).comp q hL).congr_of_eventuallyEq heq,?_⟩
  have hA : HasFDerivAt A ((Real.pi / ε) • ContinuousLinearMap.id ℝ ℂ) (L q) :=
    ((hasFDerivAt_id (𝕜 := ℝ) (L q)).sub_const omega).const_smul (Real.pi / ε)

  have hB := ((hd.differentiable (by simp) (A (L q))).hasFDerivAt.comp (L q) hA)
  let v := costaBoundaryCanonicalTangent hHM ε hε hn q
  have hc := mfderiv_comp_apply (g := B) (f := L) q
    (show MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) B (L q) from mdifferentiableAt_iff_differentiableAt.mpr hB.differentiableAt)
    (hL.mdifferentiableAt (by simp)) v
  have ht := costaBoundaryCanonicalTangent_flat_image hHM ε hε hn q
  rw [costaBoundaryFlatDifferential_eq_lift hHM ε hε hεatlas q L hL hprojNear] at ht
  change mvfderiv 𝓘(ℝ, ℝ) L q v = _ at ht
  change (show E from mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) g q v) = _
  rw [heq.mfderiv_eq]
  change (show E from mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (B ∘ L) q v) = _
  rw [hc]
  change (show E from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) B (L q) (mvfderiv 𝓘(ℝ, ℝ) L q v)) = _
  rw [ht,mfderiv_eq_fderiv]
  unfold B
  rw [hB.fderiv]

  simp [hlq,haz]
  rfl

lemma profile_trace {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (H : HoffmanMeeks1985CostaEmbeddedness) (P : ℝ × ℂ → E) (hP : ContDiff ℝ ∞ P) :
    ∃ K > 0, ∃ δ > 0, ∀ s : ℝ, 0 < s → s < δ →
      ∃ g : C(CostaPhysicalHoleBoundary s,E),
        (∀ q, ∃ y : ℂ, ‖y‖ ≤ 2 ∧ q.val = costaTorusProjection (omega + (s / Real.pi) • y) ∧
          g q = P (s,y)) ∧
        ∀ α : ℝ≥0, α ≤ 1 → MemHolder α g ∧ costaScaledHolderSize s α g ≤ K := by
  obtain ⟨a,ha,h⟩ := costaBoundary_scaled_disk_restriction (E := E) H
  let L := ContinuousLinearMap.inr ℝ ℝ ℂ
  let Q := fun p => (fderiv ℝ P p).comp L
  have hQ : ContDiff ℝ ∞ Q := (hP.fderiv_right (by simp)).clm_comp contDiff_const
  have hc := (isCompact_Icc (a := (0:ℝ)) (b := 1)).prod (isCompact_closedBall (0:ℂ) 2)
  obtain ⟨A,hA⟩ := hc.exists_bound_of_continuousOn hP.continuous.continuousOn
  obtain ⟨B,hB⟩ := hc.exists_bound_of_continuousOn hQ.continuous.continuousOn
  refine ⟨(|A|+1)+(2*(|A|+1)+Real.pi*|B|),by positivity,min a 1,by positivity,?_⟩
  intro s hs he
  refine h s hs (lt_min_iff.mp he).1 (fun y => P (s,y)) (|A|+1) |B|
    (by positivity) (by positivity) ?_
  intro y hy
  have hm : (s,y) ∈ Icc (0:ℝ) 1 ×ˢ closedBall (0:ℂ) 2 :=
    ⟨⟨hs.le,(lt_min_iff.mp he).2.le⟩,by simpa using hy⟩
  have hd : HasFDerivAt (fun w => P (s,w)) (Q (s,y)) y :=
    ((hP.differentiable (by simp) (s,y)).hasFDerivAt.comp y
      (hasFDerivAt_prodMk_right (𝕜 := ℝ) s y))
  refine ⟨hd.differentiableAt,(hA _ hm).trans (by linarith [le_abs_self A]),?_⟩
  rw [hd.fderiv]
  exact (hB _ hm).trans (le_abs_self B)

attribute [local instance] boundaryHessianCovectorNormedAddCommGroup boundaryHessianCovectorNormedSpace

/-- Restrict a smooth family on the fixed disk to the moving physical frontier. -/
theorem costaBoundary_profile_first_order {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (H : HoffmanMeeks1985CostaEmbeddedness)
    (P : ℝ × ℂ → E) (hP : ContDiff ℝ ∞ P) :
    ∃ K > 0, ∃ δ > 0, ∀ s (hs : 0 < s), s < δ → ∀ hn : s < costaBoundaryNormalRadius H,
    let := costaPhysicalBoundaryChartedSpace H s hs (hn.trans_le (costaBoundaryNormalRadius_le H))
    ∃ g G : C(CostaPhysicalHoleBoundary s,E),
      (∀ q, ∃ y : ℂ, ‖y‖ ≤ 2 ∧ q.val = costaTorusProjection (omega + (s / Real.pi) • y) ∧
        g q = P (s,y)) ∧
      ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ g ∧
      (∀ q, G q = mvfderiv 𝓘(ℝ, ℝ) g q (costaBoundaryCanonicalTangent H s hs hn q)) ∧
      ∀ α : ℝ≥0, α ≤ 1 → MemHolder α g ∧ MemHolder α G ∧
        costaScaledHolderSize s α g + s * costaScaledHolderSize s α G ≤ K := by
  let Q := fun p => (fderiv ℝ P p).comp (ContinuousLinearMap.inr ℝ ℝ ℂ)
  have hQ : ContDiff ℝ ∞ Q := (hP.fderiv_right (by simp)).clm_comp contDiff_const
  obtain ⟨A,hA,a,ha,h⟩ := profile_trace H P hP
  obtain ⟨B,hB,b,hb,k⟩ := profile_trace H Q hQ
  obtain ⟨c,hc,ht⟩ := costaBoundaryTangent_scaled_holder H
  refine ⟨A + Real.pi * (B * (1 + 8 * Real.pi ^ 2)),by positivity,
    min (min a b) (min c (1/4)),by positivity,?_⟩
  intro s hs he hn inst
  simp only [lt_min_iff] at he
  obtain ⟨⟨h₁,h₂⟩,h₃,h₄⟩ := he
  obtain ⟨g,hg,mg⟩ := h s hs h₁
  obtain ⟨D,hD,mD⟩ := k s hs h₂
  let T : C(CostaPhysicalHoleBoundary s,ℂ) :=
    ⟨fun q => complexCovectorUnitTangent (costaBoundaryFlatLevelCovector s q),
      (contMDiff_costaBoundaryCanonicalFlatTangent H s hs hn).continuous⟩
  let J : C(CostaPhysicalHoleBoundary s,E) :=
    ⟨fun p => D p (T p),D.continuous.clm_apply T.continuous⟩
  let F := fun y => P (s,y)
  have hF : ContDiff ℝ ∞ F := hP.comp (contDiff_const.prodMk contDiff_id)
  refine ⟨g,(Real.pi/s) • J,hg,?_,?_,?_⟩
  · intro q
    obtain ⟨y,hy,hq,_⟩ := hg q
    exact (disk_derivative H s hs h₄ hn q y hq hy F hF g hg).1
  · intro q
    obtain ⟨y,hy,hq,hd⟩ := hD q
    have hd' : HasFDerivAt F (Q (s,y)) y :=
      ((hP.differentiable (by simp) (s,y)).hasFDerivAt.comp y
        (hasFDerivAt_prodMk_right (𝕜 := ℝ) s y))
    change (Real.pi/s) • D q (T q) = _
    rw [(disk_derivative H s hs h₄ hn q y hq hy F hF g hg).2,hd,hd'.fderiv]
    rfl
  · intro α hα
    obtain ⟨hm,hb'⟩ := mD α hα
    obtain ⟨htm,hts⟩ := ht s hs h₃ hn α hα
    have mj : MemHolder α J := compactHolder_clm_apply_memHolder α D T hm htm
    refine ⟨(mg α hα).1,mj.smul,add_le_add (mg α hα).2 ?_⟩
    rw [costaScaledHolderSize_const_smul s α J mj,Real.norm_eq_abs,
      abs_of_pos (div_pos Real.pi_pos hs),← mul_assoc,mul_div_cancel₀ _ hs.ne']
    exact mul_le_mul_of_nonneg_left ((costaScaledHolderSize_apply s hs α D T hm htm).trans
      (mul_le_mul hb' hts (by unfold costaScaledHolderSize; positivity) hB.le)) Real.pi_pos.le

/-- The logarithmic coefficient on the physical frontier has quadratic
scaled first-order size, uniformly in the Hölder exponent. -/
theorem costa_meridian_log_theta_first_order (H : HoffmanMeeks1985CostaEmbeddedness)
    (D : CostaBackground) (ha : costaChallengeIsArticleBackground D) :
    ∃ K > 0, ∃ δ > 0, ∀ s (hs : 0 < s), s < δ →
    ∀ (hr : s < costaExteriorAtlasRadius H) (hn : s < costaBoundaryNormalRadius H),
    letI := costaExteriorChartedSpace H s hs hr
    letI := costaExteriorChartedSpace_isManifold H s hs hr
    let := costaPhysicalBoundaryChartedSpace H s hs (hn.trans_le (costaBoundaryNormalRadius_le H))
    ∃ g G : C(CostaPhysicalHoleBoundary s,ℝ),
      (∀ (p : costaRegularExteriorSet s) (hp : p.val ∈ frontier (costaPhysicalHoleDomain s)),
        let X := fun q : costaRegularExteriorSet s => D.position q.val
        let θ := fun q : costaRegularExteriorSet s => D.theta q.val
        let b := inner ℝ (D.normal p.val) (X p)
        ∀ v : Plane, mvfderiv SurfaceModel X p v = X p - (b / θ p) • D.field (X p) →
          g ⟨p.val,hp⟩ = mvfderiv SurfaceModel θ p v / θ p) ∧
      ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ g ∧
      (∀ q, G q = costaBoundaryArclengthDerivative H s hs hn g q) ∧
      ∀ α : ℝ≥0, α ≤ 1 → MemHolder α g ∧ MemHolder α G ∧
        costaScaledHolderSize s α g + s * costaScaledHolderSize s α G ≤ K * s^2 := by
  obtain ⟨P,hP,a,ha',h⟩ := costa_meridian_log_theta_profile H D ha
  let R := fun p : ℝ × ℂ => P (p.1,Real.pi⁻¹ • p.2)
  have hR : ContDiff ℝ ∞ R := hP.comp (f := fun p : ℝ × ℂ => (p.1,Real.pi⁻¹ • p.2)) (by fun_prop)
  obtain ⟨K,hK,b,hb,hg⟩ := costaBoundary_profile_first_order H R hR
  refine ⟨K,hK,min (min a b) (min D.radius (costaPhysicalHoleFrontierRadius H)),
    lt_min (lt_min ha' hb) (lt_min D.radius_pos (costaPhysicalHoleFrontierRadius_pos H)),?_⟩
  intro s hs he hr hn
  let := costaExteriorChartedSpace H s hs hr
  let := costaExteriorChartedSpace_isManifold H s hs hr
  intro inst
  simp only [lt_min_iff] at he
  obtain ⟨⟨h₁,h₂⟩,h₃,h₄⟩ := he
  obtain ⟨g,G,hval,hreg,hd,hm⟩ := hg s hs h₂ hn
  refine ⟨s^2 • g,s^2 • G,?_,?_,?_,?_⟩
  · intro p hp X θ β v hv
    obtain ⟨y,hy,hq,hg'⟩ := hval ⟨p.val,hp⟩
    have hx : ‖D.position p.val‖ = s := by
      rw [costaPhysicalHoleDomain_frontier_eq_sphere H s hs h₄] at hp
      rw [ha.1]
      exact hp.2
    have hy' : ‖s • (Real.pi⁻¹ • y)‖ < a := by
      rw [smul_smul,← div_eq_mul_inv,norm_smul,Real.norm_eq_abs,
        abs_of_pos (div_pos hs Real.pi_pos),div_mul_eq_mul_div,div_lt_iff₀ Real.pi_pos]
      nlinarith [Real.pi_gt_three]
    change s^2 * g ⟨p.val,hp⟩ = _
    rw [hg']
    exact (h s hs h₃ hr p (Real.pi⁻¹ • y) hy'
      (by rw [smul_smul,← div_eq_mul_inv]; exact hq) hx v hv).symm
  · exact (show ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (fun _ : CostaPhysicalHoleBoundary s => s^2)
      from contMDiff_const).mul hreg
  · intro q
    change s^2 * G q = _
    rw [hd]
    exact (scalarFieldDerivative_const_mul_rule (costaBoundaryCanonicalTangent H s hs hn)
      (s^2) g q ((hreg q).mdifferentiableAt (by simp))).symm
  · intro α hα
    obtain ⟨mg,mG,hb'⟩ := hm α hα
    refine ⟨mg.smul,mG.smul,?_⟩
    rw [costaScaledHolderSize_const_smul s α g mg,costaScaledHolderSize_const_smul s α G mG,
      Real.norm_eq_abs,abs_of_pos (pow_pos hs 2),mul_left_comm s (s^2),← mul_add,mul_comm K]
    exact mul_le_mul_of_nonneg_left hb' (sq_nonneg _)

/-- The scalar correction in the oblique Robin equation is cubic, including
its scaled arclength derivative and both Hölder seminorms. -/
theorem costa_meridian_theta_correction_first_order (H : HoffmanMeeks1985CostaEmbeddedness)
    (D : CostaBackground) (ha : costaChallengeIsArticleBackground D) :
    ∃ K > 0, ∃ δ > 0, ∀ s (hs : 0 < s), s < δ →
    ∀ (hr : s < costaExteriorAtlasRadius H) (hn : s < costaBoundaryNormalRadius H),
    letI := costaExteriorChartedSpace H s hs hr
    letI := costaExteriorChartedSpace_isManifold H s hs hr
    let := costaPhysicalBoundaryChartedSpace H s hs (hn.trans_le (costaBoundaryNormalRadius_le H))
    ∀ α : ℝ≥0, α ≤ 1 → ∀ u : CostaPhysicalHoleWeightedSource H s hs α,
    ∃ f J : C(CostaPhysicalHoleBoundary s,ℝ),
      (∀ (p : costaRegularExteriorSet s) (hp : p.val ∈ frontier (costaPhysicalHoleDomain s)),
        let X := fun q : costaRegularExteriorSet s => D.position q.val
        let θ := fun q : costaRegularExteriorSet s => D.theta q.val
        let b := inner ℝ (D.normal p.val) (X p)
        ∀ v : Plane, mvfderiv SurfaceModel X p v = X p - (b / θ p) • D.field (X p) →
          f ⟨p.val,hp⟩ = (costaChallengeWeightedValue H s hs α u p.val / θ p) *
            mvfderiv SurfaceModel θ p v) ∧
      (∀ q, J q = costaBoundaryArclengthDerivative H s hs hn f q) ∧
      ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 1 f ∧ MemHolder α f ∧ MemHolder α J ∧
      costaScaledHolderSize s α f + s * costaScaledHolderSize s α J ≤ K * s^3 * ‖u‖ := by
  obtain ⟨A,hA,a,ha',hg⟩ := costa_meridian_log_theta_first_order H D ha
  obtain ⟨B,hB,b,hb,hu⟩ := costaBoundaryValue_scaled_first_order_mul H
  obtain ⟨c,hc,_,hU⟩ := costa_exists_weighted_boundary_value_C2_radius H
  refine ⟨A*B,by positivity,min (min a b) c,by positivity,?_⟩
  intro s hs he hr hn
  let := costaExteriorChartedSpace H s hs hr
  let := costaExteriorChartedSpace_isManifold H s hs hr
  intro inst α hα u
  obtain ⟨hab,h₃⟩ := lt_min_iff.mp he
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hab
  obtain ⟨g,G,hval,hreg,hd,hm⟩ := hg s hs h₁ hr hn
  obtain ⟨mg,mG,hbound⟩ := hm α hα
  obtain ⟨J,hj,mf,mj,he'⟩ := hu s hs h₂ hn α hα u g G (hreg.of_le (by simp)) hd mg mG
  let U := costaWeightedSourceBoundaryValue H s hs α u
  refine ⟨U*g,J,?_,hj,?_,mf,mj,he'.trans ?_⟩
  · intro p hp X θ β v hv
    change U ⟨p.val,hp⟩ * g ⟨p.val,hp⟩ = _
    rw [hval p hp v hv,costaChallengeWeightedValue_carrier H s hs α u p]
    change U ⟨p.val,hp⟩ * (_ / θ p) = U ⟨p.val,hp⟩ / θ p * _
    ring
  · exact ((hU s hs h₃ α u).of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).mul (hreg.of_le (by simp))
  · refine (mul_le_mul_of_nonneg_left hbound (by positivity)).trans_eq ?_
    exact (show ∀ w : ℝ, B*s*w*(A*s^2) = A*B*s^3*w by intro w; ring) ‖u‖

end SteklovLean.Costa
