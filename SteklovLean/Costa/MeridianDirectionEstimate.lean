module

public import Mathlib.Analysis.Normed.Module.Normalize
public import SteklovLean.Costa.ChallengeMeridianBoundary

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open CostaChallenge Set Manifold
open scoped Manifold ContDiff RealInnerProductSpace
set_option maxHeartbeats 1400000

/-- Transfer the graph estimate to the exact normalized velocity of the
article background, uniformly over the physical frontier. -/
theorem costaMeridian_normalized_field_estimate
    (H : HoffmanMeeks1985CostaEmbeddedness) (D : CostaBackground)
    (ha : costaChallengeIsArticleBackground D) :
    ∃ C > 0, ∃ δ > 0, ∀ ε : ℝ, 0 < ε → ε < δ →
      ∀ q : CostaParameterTorus, q ∈ frontier (costaPhysicalHoleDomain ε) →
        let X := D.position q
        let n := D.normal q
        let W := (1 / D.theta q) • D.field X
        ‖X‖ = ε ∧ ‖n‖ = 1 ∧ inner ℝ W X = 0 ∧ ‖W - n‖ ≤ C * ε := by
  obtain ⟨C,hC,a,ha',_,_,h⟩ := costaPhysicalHoleBoundary_tangential_velocity_bound H
  refine ⟨C,hC,min a (min D.radius (costaPhysicalHoleFrontierRadius H)),
    lt_min ha' (lt_min D.radius_pos (costaPhysicalHoleFrontierRadius_pos H)),?_⟩
  intro ε hε he q hq X n W
  simp only [lt_min_iff] at he
  obtain ⟨h₁,h₂,h₃⟩ := he
  obtain ⟨z,_,hz,hreg,_,_,hn,_,hx,_,ht,hb⟩ := h ε hε h₁ q hq 1
  have hs := hq
  rw [costaPhysicalHoleDomain_frontier_eq_sphere H ε hε h₃] at hs
  have hs' : ‖X‖ = ε := by unfold X; rw [ha.1]; exact hs.2
  have hX : X = costaEuclideanCover z := by
    unfold X
    rw [ha.1,← hz]
    exact costaChallenge_position_lift hreg
  have hN : n = costaTorusGaussNormal q := congrFun ha.2.1 q
  have hf : D.field X = saddleGraphSphereGradientField (saddleHorizontalCoordinate z) := by
    rw [D.field_inner X (norm_pos_iff.mp (hs'.symm ▸ hε : 0 < ‖X‖))
      (by rw [hs']; linarith)]
    change costaSphericalMeridianField X = _
    rw [hX,hx,costaSphericalMeridianField_saddleGraphPosition]
  have hθ : D.theta q = saddleGraphSphereTheta (saddleHorizontalCoordinate z) := by
    have hr : q ∈ costaRegular := by rw [costaChallenge_regular]; exact hs.1
    rw [D.theta_eq q hr,real_inner_comm]
    change inner ℝ n (D.field X) = _
    rw [hN,hn,hf]
    rfl
  have hw : W = saddleGraphBoundaryVelocity (saddleHorizontalCoordinate z) 1 := by
    unfold W
    rw [hf,hθ]
    rfl
  refine ⟨hs',by rw [hN]; exact costaTorusGaussNormal_norm _,?_,?_⟩
  · rwa [hw,hX]
  · rw [hw,hN]
    simpa using hb

/-- The normalized velocity is tangent to the sphere. Its deviation from
the unit normal controls both the support and the oblique direction. -/
theorem costaMeridian_projection_estimate
    (X n W : CostaAmbient) (ε C : ℝ) (hε : 0 < ε) (hC : 0 < C) (hsmall : C * ε < 1)
    (hx : ‖X‖ = ε) (hn : ‖n‖ = 1) (ht : inner ℝ W X = 0) (hw : ‖W - n‖ ≤ C * ε) :
    let b := inner ℝ n X
    let Y := X - b • n
    |b| ≤ C * ε ^ 2 ∧ 0 < ‖Y‖ ∧
    ‖X - b • W - Y‖ ≤ C ^ 2 * ε ^ 3 ∧
    ‖X - b • W - ε • NormedSpace.normalize Y‖ ≤ 2 * C ^ 2 * ε ^ 3 := by
  intro b Y
  have hb : |b| ≤ C * ε ^ 2 := by
    have h := abs_real_inner_le_norm (W - n) X
    rw [inner_sub_left,ht,zero_sub,abs_neg,hx] at h
    exact h.trans ((mul_le_mul_of_nonneg_right hw hε.le).trans_eq (by ring))
  have he : ‖Y‖ ^ 2 = ε ^ 2 - b ^ 2 := by
    unfold Y
    rw [norm_sub_sq_real,hx,real_inner_smul_right,real_inner_comm n X,norm_smul,
      Real.norm_eq_abs,hn,mul_one,sq_abs]
    unfold b
    ring
  have hp : 0 < ‖Y‖ := by
    have hl : |b| < ε := hb.trans_lt (by nlinarith)
    nlinarith [sq_abs b,abs_nonneg b,norm_nonneg Y]
  have h₁ : ‖X - b • W - Y‖ ≤ C ^ 2 * ε ^ 3 := by
    rw [show X - b • W - Y = b • (n - W) by unfold Y; rw [smul_sub]; abel,
      norm_smul,Real.norm_eq_abs,norm_sub_rev]
    exact (mul_le_mul hb hw (norm_nonneg _) (by positivity)).trans_eq (by ring)
  have h₂ : ‖Y - ε • NormedSpace.normalize Y‖ ≤ C ^ 2 * ε ^ 3 := by
    have hu : ‖NormedSpace.normalize Y‖ = 1 :=
      NormedSpace.norm_normalize_eq_one_iff.mpr (norm_pos_iff.mp hp)
    rw [show Y - ε • NormedSpace.normalize Y = (‖Y‖ - ε) • NormedSpace.normalize Y by
          rw [sub_smul,NormedSpace.norm_smul_normalize],
        norm_smul,hu,mul_one,Real.norm_eq_abs,abs_of_nonpos (by nlinarith : ‖Y‖ - ε ≤ 0)]
    apply le_of_mul_le_mul_left _ hε
    have hsq : b ^ 2 ≤ (C * ε ^ 2) ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg b) hb _
    nlinarith [mul_nonneg hp.le (show 0 ≤ ε - ‖Y‖ by nlinarith)]
  exact ⟨hb,hp,h₁,(norm_sub_le_norm_sub_add_norm_sub _ Y _).trans (by linarith only [h₁,h₂])⟩

/-- Uniform ambient estimate for the unique direction used by the
meridian equation. The projected radial vector points into the exterior. -/
theorem costaChallenge_meridian_direction_cubic
    (H : HoffmanMeeks1985CostaEmbeddedness) (D : CostaBackground)
    (ha : costaChallengeIsArticleBackground D) :
    ∃ C > 0, ∃ δ > 0, ∀ ε (hε : 0 < ε), ε < δ →
      ∀ hr : ε < costaExteriorAtlasRadius H,
      letI := costaExteriorChartedSpace H ε hε hr
      letI := costaExteriorChartedSpace_isManifold H ε hε hr
      ∀ q : costaRegularExteriorSet ε, q.val ∈ frontier (costaPhysicalHoleDomain ε) →
        let X := fun p : costaRegularExteriorSet ε => D.position p.val
        let n := D.normal q.val
        let b := inner ℝ n (X q)
        let Y := X q - b • n
        |b| ≤ C * ε ^ 2 ∧ 0 < ‖Y‖ ∧
        ∃! v : Plane, mvfderiv SurfaceModel X q v =
          X q - (b / D.theta q.val) • D.field (X q) ∧
          inner ℝ (X q) (mvfderiv SurfaceModel X q v) = ε ^ 2 ∧
          ‖mvfderiv SurfaceModel X q v - Y‖ ≤ C ^ 2 * ε ^ 3 ∧
          ‖mvfderiv SurfaceModel X q v - ε • NormedSpace.normalize Y‖ ≤
            2 * C ^ 2 * ε ^ 3 := by
  obtain ⟨C,hC,a,ha',h⟩ := costaMeridian_normalized_field_estimate H D ha
  refine ⟨C,hC,min a (min D.radius (1/C)),lt_min ha' (lt_min D.radius_pos (by positivity)),?_⟩
  intro ε hε he hr
  let := costaExteriorChartedSpace H ε hε hr
  let := costaExteriorChartedSpace_isManifold H ε hε hr
  intro q hq X n b Y
  simp only [lt_min_iff] at he
  obtain ⟨h₁,h₂,h₃⟩ := he
  obtain ⟨hx,hn,ht,hw⟩ := h ε hε h₁ q.val hq
  let W := (1 / D.theta q.val) • D.field (X q)
  obtain ⟨hb,hp,hv₁,hv₂⟩ := costaMeridian_projection_estimate (X q) n W ε C hε hC
    (by rw [mul_comm]; exact (lt_div_iff₀ hC).mp h₃) hx hn ht hw
  obtain ⟨v,⟨hv,hi⟩,hu⟩ := costaChallenge_meridian_direction H D ha ε hε hr q
    (by rw [hx]; linarith)
  change mvfderiv SurfaceModel X q v = X q - (b / D.theta q.val) • D.field (X q) at hv
  change ‖X q‖ = ε at hx
  have heq : mvfderiv SurfaceModel X q v = X q - b • W := by
    unfold W
    rw [hv,smul_smul,mul_one_div]
  refine ⟨hb,hp,v,⟨hv,?_,by rw [heq]; exact hv₁,by rw [heq]; exact hv₂⟩,?_⟩
  · exact hi.trans (congrArg (fun r : ℝ => r ^ 2) hx)
  · intro w hw'
    exact hu w ⟨hw'.1,by rw [hw'.1,← hv]; exact hi⟩


end SteklovLean.Costa
