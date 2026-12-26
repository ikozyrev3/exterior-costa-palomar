module

public import SteklovLean.Costa.UniformConormalScale

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open Filter Set Metric Manifold
open scoped Topology NNReal ContDiff Manifold
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 100000

theorem costaBoundaryConormalScale_derivative_lift
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (hn : ε < costaBoundaryNormalRadius hHM) (q : CostaPhysicalHoleBoundary ε)
    (y : ℂ) (hy : q.val = costaTorusProjection (omega + (ε / Real.pi) • y))
    (hd : DifferentiableAt ℝ (costaSaddleNormalizedRobinCoefficientRescaled ε) y) :
    let hεatlas := hn.trans_le (costaBoundaryNormalRadius_le hHM)
    let := costaPhysicalBoundaryChartedSpace hHM ε hε hεatlas
    ε * costaBoundaryArclengthDerivative hHM ε hε hn
      (costaBoundaryConormalScale hHM ε hεatlas) q =
      fderiv ℝ (costaSaddleNormalizedRobinCoefficientRescaled ε) y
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
  have ha (w : ℂ) : omega + (ε / Real.pi) • A w = w := by
    unfold A
    rw [smul_smul,div_mul_div_cancel₀ Real.pi_ne_zero,div_self hε.ne',one_smul,add_sub_cancel]
  have haz : A z = y := by
    unfold A z
    rw [add_sub_cancel_left,smul_smul,div_mul_div_cancel₀ hε.ne',div_self Real.pi_ne_zero,one_smul]
  let F := costaSaddleNormalizedRobinCoefficientRescaled ε
  let B := Real.pi⁻¹ • (F ∘ A)
  have he : costaBoundaryConormalScale hHM ε hεatlas =ᶠ[𝓝 q] B ∘ L := by
    filter_upwards [hprojNear] with r hr
    have hh := costaBoundaryConormalScale_rescaled_identity hHM ε hεatlas r (A (L r))
      (by rw [ha,hr])
    change _ = Real.pi⁻¹ * F (A (L r))
    rw [mul_comm,← div_eq_mul_inv]
    exact (eq_div_iff Real.pi_ne_zero).mpr ((mul_comm _ _).trans hh.symm)
  have hA : HasFDerivAt A ((Real.pi / ε) • ContinuousLinearMap.id ℝ ℂ) (L q) :=
    ((hasFDerivAt_id (𝕜 := ℝ) (L q)).sub_const omega).const_smul (Real.pi / ε)
  have hd' : DifferentiableAt ℝ F (A (L q)) := by rw [hlq,haz]; exact hd
  have hB := (hd'.hasFDerivAt.comp (L q) hA).const_smul Real.pi⁻¹
  let v := costaBoundaryCanonicalTangent hHM ε hε hn q
  have hc := mvfderiv_comp_apply (g := B) (f := L) q
    (mdifferentiableAt_iff_differentiableAt.mpr hB.differentiableAt)
    (hL.mdifferentiableAt (by simp)) v
  have ht := costaBoundaryCanonicalTangent_flat_image hHM ε hε hn q
  rw [costaBoundaryFlatDifferential_eq_lift hHM ε hε hεatlas q L hL hprojNear] at ht
  change mvfderiv 𝓘(ℝ, ℝ) L q v = _ at ht
  change ε * (show ℝ from mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (costaBoundaryConormalScale hHM ε hεatlas) q v) = _
  rw [he.mfderiv_eq]
  change ε * mvfderiv 𝓘(ℝ, ℝ) (B ∘ L) q v = _
  rw [hc]
  change ε * (show ℝ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) B (L q) (mvfderiv 𝓘(ℝ, ℝ) L q v)) = _
  rw [ht,mfderiv_eq_fderiv]
  unfold B
  rw [hB.fderiv]
  simp [hlq,haz,smul_eq_mul,F]
  field_simp
  rw [smul_smul,show 1 / Real.pi * (Real.pi / ε) = ε⁻¹ by field_simp]
  exact mul_inv_cancel_left₀ hε.ne' _

/-- Transfer a first derivative bound on the rescaled disk to the physical frontier. -/
theorem costaBoundary_scaled_disk_restriction
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (H : HoffmanMeeks1985CostaEmbeddedness) :
    ∃ δ > 0, ∀ ε : ℝ, 0 < ε → ε < δ →
    ∀ (F : ℂ → E) (A B : ℝ), 0 ≤ A → 0 ≤ B →
    (∀ x : ℂ, ‖x‖ ≤ 2 → DifferentiableAt ℝ F x ∧ ‖F x‖ ≤ A ∧ ‖fderiv ℝ F x‖ ≤ B) →
    ∃ D : C(CostaPhysicalHoleBoundary ε,E),
      (∀ q, ∃ x : ℂ, ‖x‖ ≤ 2 ∧ q.val = costaTorusProjection (omega + (ε / Real.pi) • x) ∧
        D q = F x) ∧
      ∀ α : ℝ≥0, α ≤ 1 → MemHolder α D ∧ costaScaledHolderSize ε α D ≤
        A + (2*A + Real.pi * B) := by
  obtain ⟨a,ha,hl⟩ := costaBoundary_rescaled_disk_lift H
  refine ⟨min a (1/4),by positivity,?_⟩
  intro ε hε h F A B hA hB hF
  obtain ⟨he₁,he₄⟩ := lt_min_iff.mp h
  choose Y hY hp using hl ε hε he₁
  have hball (y : ℂ) (hy : ‖y‖ ≤ 2) :
      omega + (ε / Real.pi) • y ∈ ball omega (1/4) := by
    rw [mem_ball,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,
      abs_of_pos (div_pos hε Real.pi_pos),div_mul_eq_mul_div,div_lt_iff₀ Real.pi_pos]
    nlinarith [Real.pi_gt_three]
  have hdiff (x : ℂ) (hx : x ∈ closedBall (0 : ℂ) 2) : DifferentiableAt ℝ F x :=
    (hF x (by simpa using hx)).1
  have hder (x : ℂ) (hx : x ∈ closedBall (0 : ℂ) 2) : ‖fderiv ℝ F x‖ ≤ B :=
    (hF x (by simpa using hx)).2.2
  have hv (p q : CostaPhysicalHoleBoundary ε) :
      ‖F (Y p) - F (Y q)‖ ≤ Real.pi * B / ε * dist p q := by
    have hh := (convex_closedBall (0 : ℂ) 2).norm_image_sub_le_of_norm_fderiv_le
      (f := F) (C := B) hdiff hder
      (show Y q ∈ closedBall (0 : ℂ) 2 by simpa using hY q)
      (show Y p ∈ closedBall (0 : ℂ) 2 by simpa using hY p)
    refine hh.trans_eq ?_
    change _ = _ * dist p.val q.val
    rw [hp p,hp q,costaTorusProjection_dist_eq_on_quarter_ball omega (hball _ (hY p))
      (hball _ (hY q)),dist_eq_norm,add_sub_add_left_eq_sub,← smul_sub,norm_smul,
      Real.norm_eq_abs, abs_of_pos (div_pos hε Real.pi_pos)]
    field_simp
  have hL : LipschitzWith (Real.toNNReal (Real.pi * B / ε)) (F ∘ Y) := by
    apply LipschitzWith.of_dist_le_mul
    intro p q
    rw [Real.coe_toNNReal _ (by positivity),dist_eq_norm]
    exact hv p q
  let D : C(CostaPhysicalHoleBoundary ε,E) := ⟨F ∘ Y,hL.continuous⟩
  refine ⟨D,fun q => ⟨Y q,hY q,hp q,rfl⟩,?_⟩
  intro α hα
  refine costaScaledHolderSize_of_scaled_lipschitz ε hε α hα D A _
    ((ContinuousMap.norm_le D hA).mpr fun q => (hF _ (hY q)).2.1)
    (le_add_of_nonneg_right (by positivity)) ?_
  intro p q
  refine (mul_le_mul_of_nonneg_left (hv p q) hε.le).trans ?_
  rw [← mul_assoc,mul_div_cancel₀ _ hε.ne']
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) dist_nonneg

attribute [local instance] boundaryHessianCovectorNormedAddCommGroup boundaryHessianCovectorNormedSpace

/-- In flat arclength the derivative of the scale has size O(ε), including
its scaled Hölder seminorm, with a common constant for all exponents. -/
theorem costaBoundaryConormalScale_arclength_scaled (H : HoffmanMeeks1985CostaEmbeddedness) :
    ∃ K > 0, ∃ δ > 0, ∀ ε (hε : 0 < ε), ε < δ →
      ∀ hn : ε < costaBoundaryNormalRadius H,
      let hat := hn.trans_le (costaBoundaryNormalRadius_le H)
      let := costaPhysicalBoundaryChartedSpace H ε hε hat
      ∃ J : C(CostaPhysicalHoleBoundary ε,ℝ),
        (∀ p, J p = ε * costaBoundaryArclengthDerivative H ε hε hn
          (costaBoundaryConormalScale H ε hat) p) ∧
        ∀ α : ℝ≥0, α ≤ 1 → MemHolder α J ∧ costaScaledHolderSize ε α J ≤ K * ε ^ 2 := by
  obtain ⟨a,ha,hr⟩ := costaBoundary_scaled_disk_restriction (E := ℂ →L[ℝ] ℝ) H
  obtain ⟨_,_,A,hA,B,hB,b,hb,hj⟩ :=
    costaSaddleNormalizedRobinCoefficient_rescaled_C2_uniform_bound 2 (by norm_num)
  obtain ⟨c,hc,hd⟩ :=
    costaSaddleNormalizedRobinCoefficient_rescaled_contDiffAt_on_fixed_ball 2 (by norm_num)
  obtain ⟨d,hd',ht⟩ := costaBoundaryTangent_scaled_holder H
  refine ⟨(A + (2*A + Real.pi * B)) * (1 + 8 * Real.pi ^ 2),by positivity,
    min (min a b) (min c d),by positivity,?_⟩
  intro ε hε h hn hat inst
  simp only [lt_min_iff] at h
  obtain ⟨⟨he₁,he₂⟩,he₃,he₄⟩ := h
  let F := costaSaddleNormalizedRobinCoefficientRescaled ε
  have hF (x : ℂ) (hx : ‖x‖ ≤ 2) :
      DifferentiableAt ℝ (fderiv ℝ F) x ∧ ‖fderiv ℝ F x‖ ≤ A * ε ^ 2 ∧
      ‖fderiv ℝ (fderiv ℝ F) x‖ ≤ B * ε ^ 2 := by
    have hreg : ContDiffAt ℝ 1 (fderiv ℝ F) x :=
      (hd ε hε he₃ x hx).fderiv_right (by norm_num)
    obtain ⟨_,h₁,h₂⟩ := hj ε x hε he₂ hx
    refine ⟨hreg.differentiableAt (by norm_num),by simpa [F,norm_iteratedFDeriv_one] using h₁,?_⟩
    rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
    exact h₂
  obtain ⟨D,hD,hsize⟩ := hr ε hε he₁ (fderiv ℝ F) (A * ε ^ 2) (B * ε ^ 2)
    (by positivity) (by positivity) hF
  let T : C(CostaPhysicalHoleBoundary ε,ℂ) :=
    ⟨fun q => complexCovectorUnitTangent (costaBoundaryFlatLevelCovector ε q),
      (contMDiff_costaBoundaryCanonicalFlatTangent H ε hε hn).continuous⟩
  refine ⟨⟨fun p => D p (T p),D.continuous.clm_apply T.continuous⟩,?_,?_⟩
  · intro p
    obtain ⟨x,hx,hp,he⟩ := hD p
    change D p (T p) = _
    rw [he]
    exact (costaBoundaryConormalScale_derivative_lift H ε hε hn p x hp
      ((hd ε hε he₃ x hx).differentiableAt (by norm_num))).symm
  · intro α hα
    obtain ⟨hm,hb'⟩ := hsize α hα
    obtain ⟨htm,hts⟩ := ht ε hε he₄ hn α hα
    refine ⟨compactHolder_clm_apply_memHolder α D T hm htm,
      (costaScaledHolderSize_apply ε hε α D T hm htm).trans ?_⟩
    refine (mul_le_mul hb' hts (by unfold costaScaledHolderSize; positivity)
      (by positivity)).trans_eq ?_
    ring


end SteklovLean.Costa
