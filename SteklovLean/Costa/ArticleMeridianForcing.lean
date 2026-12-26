module

public import SteklovLean.Costa.ArticleInitialForcing

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open CostaChallenge Set Manifold
open scoped Manifold ContDiff NNReal RealInnerProductSpace
set_option maxHeartbeats 450000
set_option synthInstance.maxHeartbeats 150000
set_option linter.style.haveILetI false
attribute [local instance] boundaryHessianCovectorNormedAddCommGroup boundaryHessianCovectorNormedSpace
  boundaryHessianTensorNormedAddCommGroup boundaryHessianTensorNormedSpace
  weightedRobinSourceNormedAddCommGroup weightedRobinSourceNormedSpace
attribute [local instance] weightedHoleTargetNormedAddCommGroup weightedHoleTargetNormedSpace

lemma scaleTrace {H : HoffmanMeeks1985CostaEmbeddedness} {s : ℝ}
    {hs : 0 < s} {hn : s < costaBoundaryNormalRadius H} {α : ℝ≥0}
    {f : C(CostaPhysicalHoleBoundary s,ℝ)} {A : ℝ}
    (hf : costaRobinTraceBound H s hs hn α f A) (r : ℝ) :
    costaRobinTraceBound H s hs hn α (r • f) (|r| * A) := by
  letI := costaPhysicalBoundaryChartedSpace H s hs (hn.trans_le (costaBoundaryNormalRadius_le H))
  letI := costaPhysicalBoundary_isManifold H s hs (hn.trans_le (costaBoundaryNormalRadius_le H))
  obtain ⟨J,hJ,hc,mf,mJ,hb⟩ := hf
  refine ⟨r • J,?_,contMDiff_const.mul hc,mf.smul,mJ.smul,?_⟩
  · intro p
    rw [ContinuousMap.smul_apply,hJ]
    exact (scalarFieldDerivative_const_mul_rule (costaBoundaryCanonicalTangent H s hs hn)
      r f p (hc.mdifferentiableAt (by norm_num))).symm
  · rw [costaScaledHolderSize_const_smul s α f mf,costaScaledHolderSize_const_smul s α J mJ,
      Real.norm_eq_abs,mul_left_comm s,← mul_add]
    exact mul_le_mul_of_nonneg_left hb (abs_nonneg _)

variable (H : HoffmanMeeks1985CostaEmbeddedness) (α : ℝ≥0)
  (t : CostaSmallParameter (costaUniformSequenceCutoff H))
local notation "B" => CostaPhysicalHoleBoundary
local notation "X" => CostaUniformSequenceSource
local notation "Y" => CostaArticleForcing

lemma correctionLift
    (hn : t.val < costaBoundaryNormalRadius H)
    (P : C(B t.val,ℂ)) (Z : C(B t.val,ℝ)) (K : ℝ) (hk : 0 < K)
    (hb : ∀ u, costaRobinTraceBound H t.val t.property.1 hn α
      (costaMeridianCorrection H t.val t.property.1 α P Z u) (K*t.val^3*‖u‖))
    (ha : ∀ a u q, costaMeridianCorrection H t.val t.property.1 α P Z u
        (costaPhysicalBoundaryAction t.val a q) =
      costaMeridianCorrection H t.val t.property.1 α P Z
        (costaMeridianPullback H t.val t.property.1 α a u) q)
    (u : X H α t) :
    ∃ y : Y H α t, y.1 = 0 ∧ y.2.1 =
      t.val⁻¹ • costaMeridianCorrection H t.val t.property.1 α P Z u.val ∧
      costaArticleRobinGraph H α t y.2 ∧
      costaArticleForcingSize H α t y ≤ K*t.val^2*‖u.val‖ := by
  have hs := t.property.1
  let g := costaMeridianCorrection H t.val hs α P Z u.val
  have hχ (a : costaArticleSymmetryGroup) (q : B t.val) :
      (t.val⁻¹ • g) (costaPhysicalBoundaryAction t.val a q) =
        costaArticleCharacter a * (t.val⁻¹ • g) q := by
    have he : costaMeridianPullback H t.val hs α a u.val = costaArticleCharacter a • u.val :=
      costaPhysicalHoleArticleWeightedSource_pullback_eq_smul H t.val hs hn α a u.val u.property
    have h : g (costaPhysicalBoundaryAction t.val a q) = costaArticleCharacter a * g q := by
      refine (ha a u.val q).trans ?_
      rw [he]
      exact DFunLike.congr_fun (map_smul (costaMeridianTraceMap H t.val hs α P Z).toLinearMap
        (costaArticleCharacter a) u.val) q
    rw [ContinuousMap.smul_apply,ContinuousMap.smul_apply,h,smul_eq_mul,smul_eq_mul,mul_left_comm]
  have hbound : costaRobinTraceBound H t.val hs hn α (t.val⁻¹ • g)
      (K*t.val^2*‖u.val‖) := by
    have hp := scaleTrace (hb u.val) t.val⁻¹
    obtain ⟨j,hj,hd,m,mj,b⟩ := hp
    refine ⟨j,hj,hd,m,mj,b.trans ?_⟩
    have eq (r x : ℝ) (hr : 0 < r) : |r⁻¹| * (K*r^3*x) = K*r^2*x := by
      rw [abs_of_pos (inv_pos.mpr hr)]
      field_simp
    exact (eq t.val ‖u.val‖ hs).le
  exact costaArticle_boundary_forcing H α t _ _ hn hbound hχ


lemma affineData
    (hn : t.val < costaBoundaryNormalRadius H)
    (P : C(B t.val,ℂ)) (Z : C(B t.val,ℝ)) (K : ℝ) (hk : 0 < K)
    (hb : ∀ u, costaRobinTraceBound H t.val t.property.1 hn α
      (costaMeridianCorrection H t.val t.property.1 α P Z u) (K*t.val^3*‖u‖))
    (ha : ∀ a u q, costaMeridianCorrection H t.val t.property.1 α P Z u
        (costaPhysicalBoundaryAction t.val a q) =
      costaMeridianCorrection H t.val t.property.1 α P Z
        (costaMeridianPullback H t.val t.property.1 α a u) q)
    (hsub : ∀ x y : Y H α t, costaArticleRobinGraph H α t x.2 →
      costaArticleRobinGraph H α t y.2 → costaArticleRobinGraph H α t (x-y).2)
    (b : Y H α t) (bg : costaArticleRobinGraph H α t b.2) :
    ∃ F : X H α t → Y H α t,
      (∀ u, costaArticleRobinGraph H α t (F u).2) ∧
      (∀ u, (F u).1 = b.1) ∧
      (∀ u, (F u).2.1 = b.2.1 - t.val⁻¹ •
        costaMeridianCorrection H t.val t.property.1 α P Z u.val) ∧
      (∀ u v, costaArticleForcingSize H α t (F u - F v) ≤
        K*t.val^2*costaArticleXSize H α t (u-v)) := by
  let p := correctionLift H α t hn P Z K hk hb ha
  let G := fun u => (p u).choose
  have h0 (u) : (G u).1 = 0 := (p u).choose_spec.1
  have he (u) : (G u).2.1 = t.val⁻¹ • costaMeridianCorrection H t.val t.property.1 α P Z u.val := (p u).choose_spec.2.1
  have hg := fun u => (p u).choose_spec.2.2.1
  have hsize := fun u => (p u).choose_spec.2.2.2
  let F := fun u => b - G u
  have hf (u) : costaArticleRobinGraph H α t (F u).2 := hsub b (G u) bg (hg u)
  refine ⟨F,hf,fun u => ?_,fun u => ?_,?_⟩
  · change b.1 - (G u).1 = b.1
    rw [h0,sub_zero]
  · exact congrArg (fun f => b.2.1 - f) (he u)
  intro u v
  have eq : F u - F v = G (v-u) := by
    refine costaArticle_forcing_ext H α t (hsub _ _ (hf u) (hf v)) (hg _) ?_ ?_
    · change b.1 - (G u).1 - (b.1 - (G v).1) = _
      exact (sub_sub_sub_cancel_left _ _ _).trans ((congrArg₂ (· - ·) (h0 v) (h0 u)).trans ((sub_self _).trans (h0 _).symm))
    · change b.2.1 - (G u).2.1 - (b.2.1 - (G v).2.1) = _
      refine (sub_sub_sub_cancel_left _ _ _).trans ((congrArg₂ (· - ·) (he v) (he u)).trans (Eq.trans ?_ (he _).symm))
      exact (smul_sub t.val⁻¹ _ _).symm.trans (congrArg (t.val⁻¹ • ·) (map_sub (costaMeridianTraceMap H t.val t.property.1 α P Z) v.val u.val).symm)
  refine (congrArg (costaArticleForcingSize H α t) eq).le.trans ((hsize _).trans ?_)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact (norm_sub_rev v.val u.val).le.trans (costaPhysicalHoleWeightedArticleSize_comparison H t.val t.property.1 α (u-v).val).1

lemma scalarEq (s x b z : ℝ) (hs : 0 < s) :
    x + (s⁻¹ * b - s⁻¹ * z) = 0 ↔ s*x + b = z := by
  field_simp
  constructor <;> intro a <;> linarith

/-- The normalized affine boundary forcing in the transported radial equation. -/
theorem costaArticle_meridian_forcing (N : CostaNoEquivariantKernel)
    (hp : 0 < α) (hl : α < 1) (D : CostaBackground)
    (ha : costaChallengeIsArticleBackground D) (he : costaChallengeEquivariantExtension D) :
    ∃ K > 0, ∃ δ > 0, ∀ e : CostaSmallParameter (costaUniformSequenceCutoff H),
      e.val < δ → ∀ hr : e.val < costaExteriorAtlasRadius H,
      letI := costaExteriorChartedSpace H e.val e.property.1 hr
      letI := costaExteriorChartedSpace_isManifold H e.val e.property.1 hr
      let L := costaArticleIntrinsicJacobiRobinProductMap H α hl.le e
      ∃ F : X H α e → Y H α e,
        (∀ u, costaArticleRobinGraph H α e (F u).2) ∧
        (∀ u, (F u).1 = 0) ∧
        (∀ q, (F 0).2.1 q = e.val⁻¹ * inner ℝ (D.normal q.val) (D.position q.val)) ∧
        (∀ u v, costaArticleForcingSize H α e (F u - F v) ≤
          K*e.val^2*costaArticleXSize H α e (u-v)) ∧
        ∀ u, (∀ z, (L u + F u).2.1 z = 0) ↔
          ∀ p : costaRegularExteriorSet e.val, SurfaceModel.IsBoundaryPoint p →
            costaChallengeMeridianEquation D (fun q : costaRegularExteriorSet e.val => D.position q.val)
              (fun q => D.normal q.val) (fun q => costaChallengeWeightedValue H e.val e.property.1 α u.val q.val)
              (fun q => D.theta q.val) p := by
  let A := costaArticleRobinGraph_range H α N hp hl
  let C := costaMeridian_character_frontier H D ha he
  let E := costaArticle_initial_angle_forcing H D ha
  refine ⟨C.choose,C.choose_spec.1,min A.choose (min C.choose_spec.2.choose E.choose_spec.2.choose),
    lt_min A.choose_spec.1 (lt_min C.choose_spec.2.choose_spec.1 E.choose_spec.2.choose_spec.1),?_⟩
  intro e hd hr
  letI := costaExteriorChartedSpace H e.val e.property.1 hr
  letI := costaExteriorChartedSpace_isManifold H e.val e.property.1 hr
  intro L
  have h := lt_min_iff.mp (lt_min_iff.mp hd).2
  let hn := ((costaUniformSequenceParameter_lt_boundaryRadius H e).trans_le
    (costaWeightedHoleBoundaryRadius_le_Robin H)).trans_le (costaWeightedRobinOperatorRadius_le H)
  have sub (x y : Y H α e) (hx : costaArticleRobinGraph H α e x.2)
      (hy : costaArticleRobinGraph H α e y.2) : costaArticleRobinGraph H α e (x-y).2 := by
    have a := A.choose_spec.2 e (lt_min_iff.mp hd).1
    exact (a _).mp (L.range.sub_mem ((a x).mpr hx) ((a y).mpr hy))
  let bdata := E.choose_spec.2.choose_spec.2 e h.2 α hl.le
  let b := bdata.choose
  have b0 := bdata.choose_spec.1
  have be := bdata.choose_spec.2.1
  let data := C.choose_spec.2.choose_spec.2 e.val e.property.1 h.1 hn hr α hl.le
  let P := data.choose
  let Z := data.choose_spec.choose
  have hi := data.choose_spec.choose_spec.2.2
  let sol := affineData H α e hn P Z C.choose C.choose_spec.1 data.choose_spec.choose_spec.1
    data.choose_spec.choose_spec.2.1 sub b bdata.choose_spec.2.2.1
  let F := sol.choose
  have hf := sol.choose_spec.1
  have h0 := sol.choose_spec.2.1
  have hval := sol.choose_spec.2.2.1
  have hsize := sol.choose_spec.2.2.2
  refine ⟨F,hf,fun u => (h0 u).trans b0,?_,hsize,?_⟩
  · intro q
    have hz : costaMeridianCorrection H e.val e.property.1 α P Z 0 = 0 :=
      map_zero (costaMeridianTraceMap H e.val e.property.1 α P Z)
    have hzero : (F 0).2.1 = b.2.1 := (hval 0).trans ((congrArg
      (fun f : C(B e.val,ℝ) => b.2.1 - e.val⁻¹ • f) hz).trans (by rw [smul_zero,sub_zero]))
    exact (DFunLike.congr_fun hzero q).trans (be q)
  intro u
  refine Iff.trans (forall_congr' fun z => ?_) (hi u.val)
  change costaWeightedSourceBoundaryRobinContinuousOperator H e.val e.property.1 hn α u.val z +
    (F u).2.1 z = 0 ↔ _
  have hv : (F u).2.1 z = e.val⁻¹ * inner ℝ (D.normal z.val) (D.position z.val) -
      e.val⁻¹ * costaMeridianCorrection H e.val e.property.1 α P Z u.val z :=
    (DFunLike.congr_fun (hval u) z).trans (congrArg (fun x => x - e.val⁻¹ *
      costaMeridianCorrection H e.val e.property.1 α P Z u.val z) (be z))
  exact (congrArg (· = (0 : ℝ)) (congrArg₂ (· + ·)
    (costaWeightedRobinContinuousOperator_is_article_reading H e.val e.property.1 hn α u.val z) hv)).to_iff.trans
      (scalarEq _ _ _ _ e.property.1)


end SteklovLean.Costa
