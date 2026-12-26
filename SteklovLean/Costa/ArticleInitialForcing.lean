module

public import SteklovLean.Costa.ArticlePhysicalContraction
public import SteklovLean.Costa.ArticleRobinIsomorphism
public import SteklovLean.Costa.MeridianCharacter
public import SteklovLean.Costa.Palomar.Background

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open CostaChallenge Set Manifold
open scoped Manifold ContDiff NNReal RealInnerProductSpace
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 150000
set_option linter.style.haveILetI false
attribute [local instance] boundaryHessianCovectorNormedAddCommGroup boundaryHessianCovectorNormedSpace
  boundaryHessianTensorNormedAddCommGroup boundaryHessianTensorNormedSpace
  weightedRobinSourceNormedAddCommGroup weightedRobinSourceNormedSpace
attribute [local instance] weightedHoleTargetNormedAddCommGroup weightedHoleTargetNormedSpace

theorem costaArticle_boundary_forcing (H : HoffmanMeeks1985CostaEmbeddedness)
    (α : ℝ≥0) (e : CostaSmallParameter (costaUniformSequenceCutoff H))
    (g : C(CostaPhysicalHoleBoundary e.val,ℝ)) (A : ℝ)
    (hn : e.val < costaBoundaryNormalRadius H)
    (hg : costaRobinTraceBound H e.val e.property.1 hn α g A)
    (hχ : ∀ a q, g (costaPhysicalBoundaryAction e.val a q) = costaArticleCharacter a * g q) :
    ∃ y : CostaArticleForcing H α e, y.1 = 0 ∧ y.2.1 = g ∧
      costaArticleRobinGraph H α e y.2 ∧ costaArticleForcingSize H α e y ≤ A := by
  letI := costaPhysicalBoundaryChartedSpace H e.val e.property.1
    (hn.trans_le (costaBoundaryNormalRadius_le H))
  obtain ⟨J,hJ,hc,_,hm,hb⟩ := hg
  let z := e.val • compactHolderOfMemHolder α J hm
  have he : compactHolderToContinuous α z = e.val • J := by
    unfold z
    rw [map_smul,compactHolderOfMemHolder_toContinuous]
  have hd : costaBoundaryArclengthDerivative H e.val e.property.1 hn g = ⇑J :=
    (funext hJ).symm
  have hd' : MemHolder α (costaBoundaryArclengthDerivative H e.val e.property.1 hn g) :=
    hd.symm ▸ hm
  refine ⟨(0,g,z),rfl,rfl,⟨hc,hd',hχ,?_⟩,?_⟩
  · intro q
    exact (DFunLike.congr_fun he q).trans (congrArg (e.val * ·) (hJ q))
  · have hs := e.property.1
    have h0 := (costaPhysicalHoleHolderTargetSumSize_comparison H e.val α 0).2
    rw [norm_zero,mul_zero] at h0
    have hv : ‖g‖ ≤ costaScaledHolderSize e.val α g :=
      le_add_of_nonneg_right (by positivity)
    change costaPhysicalHoleHolderTargetSumSize H e.val α 0 +
      (‖g‖ + ‖compactHolderToContinuous α z‖ +
      e.val ^ (α : ℝ) * (nnHolderNorm α (compactHolderToContinuous α z) : ℝ)) ≤ A
    rw [he,norm_smul,ContinuousMap.coe_smul,hm.nnHolderNorm_smul,NNReal.coe_mul,coe_nnnorm,
      Real.norm_of_nonneg hs.le]
    unfold costaScaledHolderSize at hb hv
    linarith


/-- The zero-displacement error (0, Θε(0)) in the intrinsic signed graph,
with the article sum size. -/
theorem costaArticle_initial_angle_forcing (H : HoffmanMeeks1985CostaEmbeddedness)
    (D : CostaBackground) (ha : costaChallengeIsArticleBackground D) :
    ∃ K > 0, ∃ δ > 0, ∀ e : CostaSmallParameter (costaUniformSequenceCutoff H),
      e.val < δ → ∀ α : ℝ≥0, α ≤ 1 →
      ∃ y : CostaArticleForcing H α e, y.1 = 0 ∧
        (∀ q, y.2.1 q = e.val⁻¹ * inner ℝ (D.normal q.val) (D.position q.val)) ∧
        costaArticleRobinGraph H α e y.2 ∧ costaArticleForcingSize H α e y ≤ K * e.val := by
  obtain ⟨_,_,_,P,_,_,_,hP,a,ha',h⟩ := costa_saddle_support_profiles D ha
  let R := fun p : ℝ × ℂ => P (p.1,Real.pi⁻¹ • p.2)
  have hR : ContDiff ℝ ∞ R := hP.comp (f := fun p : ℝ × ℂ => (p.1,Real.pi⁻¹ • p.2)) (by fun_prop)
  obtain ⟨K,hK,b,hb,hg⟩ := costaBoundary_profile_first_order H R hR
  refine ⟨K,hK,min a b,lt_min ha' hb,?_⟩
  intro e he α hα
  let s := e.val
  have hs : 0 < s := e.property.1
  have ho := (costaUniformSequenceParameter_lt_boundaryRadius H e).trans_le
    (costaWeightedHoleBoundaryRadius_le_Robin H)
  let hn := ho.trans_le (costaWeightedRobinOperatorRadius_le H)
  let hat := hn.trans_le (costaBoundaryNormalRadius_le H)
  letI := costaPhysicalBoundaryChartedSpace H s hs hat
  letI := costaPhysicalBoundary_isManifold H s hs hat
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp he
  obtain ⟨g,G,hval,hreg,hd,hm⟩ := hg s hs h₂ hn
  obtain ⟨mg,mG,hb'⟩ := hm α hα
  have htrace : costaRobinTraceBound H s hs hn α (s • g) (K*s) := by
    have hc : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 1 g := hreg.of_le (by simp)
    refine ⟨s • G,?_,?_,mg.smul,mG.smul,?_⟩
    · intro q
      rw [ContinuousMap.smul_apply,hd]
      exact (scalarFieldDerivative_const_mul_rule (costaBoundaryCanonicalTangent H s hs hn)
        s g q (hc.mdifferentiableAt (by norm_num))).symm
    · exact contMDiff_const.mul hc
    · rw [costaScaledHolderSize_const_smul s α g mg,costaScaledHolderSize_const_smul s α G mG,
        Real.norm_eq_abs,abs_of_pos hs]
      linarith [mul_le_mul_of_nonneg_left hb' hs.le]
  have eq (p : CostaPhysicalHoleBoundary s) :
      (s • g) p = s⁻¹ * inner ℝ (D.normal p.val) (D.position p.val) := by
    obtain ⟨y,hy,hq,hg'⟩ := hval p
    have hy' : ‖s • (Real.pi⁻¹ • y)‖ < a := by
      rw [smul_smul,← div_eq_mul_inv,norm_smul,Real.norm_eq_abs,
        abs_of_pos (div_pos hs Real.pi_pos),div_mul_eq_mul_div,div_lt_iff₀ Real.pi_pos]
      change s < a at h₁
      nlinarith [Real.pi_gt_three]
    apply mul_left_cancel₀ hs.ne'
    rw [← mul_assoc s s⁻¹, mul_inv_cancel₀ hs.ne',one_mul,ContinuousMap.smul_apply,
      smul_eq_mul,hg',← mul_assoc,← sq,hq,div_eq_mul_one_div,one_div,← smul_smul]
    exact (h s (Real.pi⁻¹ • y) hy').2.2.2.symm
  have hχ (a : costaArticleSymmetryGroup) (p : CostaPhysicalHoleBoundary s) :
      (s • g) (costaPhysicalBoundaryAction s a p) = costaArticleCharacter a * (s • g) p := by
    rw [eq,eq,mul_left_comm (costaArticleCharacter a)]
    exact congrArg (s⁻¹ * ·) (costaMeridian_support_character D ha a p.val
      (costaPhysicalHoleDomain_frontier_subset_regular H s
        ((hat.trans_le (costaBoundaryAtlasRadius_le H)).trans_le
          (costaPhysicalHoleFrontierRadius_le H)) p.property))
  obtain ⟨y,hy,hg',hgraph,hsize⟩ := costaArticle_boundary_forcing H α e _ _ hn htrace hχ
  exact ⟨y,hy,fun q => (DFunLike.congr_fun hg' q).trans (eq q),hgraph,hsize⟩

/-- The two physical readouts determine the entire graph datum. -/
theorem costaArticle_forcing_ext (H : HoffmanMeeks1985CostaEmbeddedness)
    (α : ℝ≥0) (e : CostaSmallParameter (costaUniformSequenceCutoff H))
    {x y : CostaArticleForcing H α e}
    (hx : costaArticleRobinGraph H α e x.2) (hy : costaArticleRobinGraph H α e y.2)
    (hf : x.1 = y.1) (hg : x.2.1 = y.2.1) : x = y := by
  refine Prod.ext hf (Prod.ext hg ?_)
  apply compactHolderToContinuous_injective α
  apply ContinuousMap.ext
  intro q
  refine (hx.2.2.2 q).trans (Eq.trans ?_ (hy.2.2.2 q).symm)
  rw [hg]

theorem costaArticle_initial_error_bound (H : HoffmanMeeks1985CostaEmbeddedness) :
    ∃ K > 0, ∃ δ > 0, ∀ e : CostaSmallParameter (costaUniformSequenceCutoff H),
      e.val < δ → ∀ α : ℝ≥0, α ≤ 1 → ∀ y : CostaArticleForcing H α e,
      y.1 = 0 → (∀ q, y.2.1 q = e.val⁻¹ * inner ℝ
        (costaTorusGaussNormal q.val) (costaChallengePosition q.val)) →
      costaArticleRobinGraph H α e y.2 → costaArticleForcingSize H α e y ≤ K * e.val := by
  obtain ⟨D,ha,_⟩ := costaChallenge_exists_signed_background H
  obtain ⟨K,hK,d,hd,h⟩ := costaArticle_initial_angle_forcing H D ha
  refine ⟨K,hK,d,hd,?_⟩
  intro e he α hα y hf hg hy
  obtain ⟨z,hz,hg',hz',hb⟩ := h e he α hα
  have eq : y = z := by
    refine costaArticle_forcing_ext H α e hy hz' (hf.trans hz.symm) (ContinuousMap.ext ?_)
    intro q
    rw [hg,hg',ha.1,ha.2.1]
  exact eq.symm ▸ hb


end SteklovLean.Costa
