module

public import SteklovLean.Costa.ArticleRobinPeriodization

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open Manifold Bundle Set
open scoped NNReal Manifold ContDiff Bundle
set_option maxHeartbeats 350000
set_option synthInstance.maxHeartbeats 150000
set_option linter.style.haveILetI false
attribute [local instance] boundaryHessianCovectorNormedAddCommGroup boundaryHessianCovectorNormedSpace
  boundaryHessianTensorNormedAddCommGroup boundaryHessianTensorNormedSpace
  weightedRobinSourceNormedAddCommGroup weightedRobinSourceNormedSpace
  weightedHoleTargetNormedAddCommGroup weightedHoleTargetNormedSpace
local notation "B" => CostaPhysicalHoleBoundary

lemma lower (H : HoffmanMeeks1985CostaEmbeddedness) (s : ℝ) (hs : 0 < s)
    (ha : s < costaBoundaryAtlasRadius H) :
    ∃ m > 0, ∀ q : B s, m ≤ Real.exp (costaConformalLogFactor
      (costaPhysicalBoundaryToRegular H s ha q)) := by
  let b := costaArticlePhysicalHoleShiftedRobinExponential H s hs ha
  rcases isEmpty_or_nonempty (B s) with h|h
  · exact ⟨1,one_pos,fun q => isEmptyElim q⟩
  obtain ⟨x,_,hx⟩ := isCompact_univ.exists_isMinOn (Set.univ_nonempty : (univ : Set (B s)).Nonempty)
    b.continuous.continuousOn
  exact ⟨b x, Real.exp_pos _, fun q => hx (mem_univ q)⟩

theorem costaArticle_robin_classical_solvable (H : HoffmanMeeks1985CostaEmbeddedness)
    (N : CostaNoEquivariantKernel) (α : ℝ≥0) (hp : 0 < α) (hl : α < 1) :
    ∃ δ > 0, ∀ s (hs : 0 < s), s < δ →
      ∀ (ho : s < costaWeightedRobinOperatorRadius H)
        (hv : s < costaWeightedSourceValueHolderRadius H),
      let hn := ho.trans_le (costaWeightedRobinOperatorRadius_le H)
      let ha := hn.trans_le (costaBoundaryNormalRadius_le H)
      letI := costaPhysicalBoundaryChartedSpace H s hs ha
      letI := costaPhysicalBoundary_isManifold H s hs ha
      ∀ (f : costaPhysicalHoleArticleWeightedTarget H s hs α) (g : C(B s,ℝ)),
      ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 1 g →
      MemHolder α (costaBoundaryArclengthDerivative H s hs hn g) →
      (∀ e q, g (costaPhysicalBoundaryAction s e q) = costaArticleCharacter e * g q) →
      ∃! u : costaPhysicalHoleArticleWeightedSource H s hs α,
        costaWeightedHoleJacobi H s hs hv α hl.le u.val = f.val ∧
        costaWeightedSourceBoundaryRobinContinuousOperator H s hs hn α u.val = g := by
  let A := costaArticle_signed_mixed_unique H N α hp hl
  let R := costaArticle_robin_weighted_recovery H
  let U := costaArticle_classical_unique H N α hp hl
  refine ⟨min A.choose (min R.choose U.choose),lt_min A.choose_spec.1
    (lt_min R.choose_spec.1 U.choose_spec.1),?_⟩
  intro s hs hd ho hv hn ha
  letI := costaPhysicalBoundaryChartedSpace H s hs ha
  letI := costaPhysicalBoundary_isManifold H s hs ha
  intro f g hg hD hχ
  let m := (lower H s hs ha).choose
  have hm := (lower H s hs ha).choose_spec.1
  have hb := (lower H s hs ha).choose_spec.2
  let F := costaPhysicalHoleHolderTargetToContinuous H s hs α f.val
  have hF : ∀ e q, (-F) (costaPhysicalHoleAction s e q) = costaArticleCharacter e * (-F) q := by
    intro e q
    change -(F (costaPhysicalHoleAction s e q)) = costaArticleCharacter e * -(F q)
    have h := (costaPhysicalHoleArticleWeightedTarget_mem H s hs α f.val).mp f.property e q
    exact (congrArg Neg.neg h).trans (mul_neg _ _).symm
  have h₁ := (lt_min_iff.mp hd).1
  have h₂ := (lt_min_iff.mp (lt_min_iff.mp hd).2).1
  have h₃ := (lt_min_iff.mp (lt_min_iff.mp hd).2).2
  have ex := A.choose_spec.2 s hs h₁ ha hn m hm hb (-F) g hF hχ
  let v := ex.exists.choose
  have sol := ex.exists.choose_spec
  let recov := R.choose_spec.2 s hs h₂ ha hn α hp hl m hm hb f.val g v sol.1 hg hD sol.2
  let u := recov.choose
  have hu := recov.choose_spec.2.1
  have hj := recov.choose_spec.2.2.1
  have hr := recov.choose_spec.2.2.2
  have hj' : costaWeightedHoleJacobi H s hs hv α hl.le u = f.val := by
    apply costaPhysicalHoleHolderTargetToContinuous_injective H s hs α
    rw [costaWeightedHoleJacobi_read]
    exact hj
  refine ⟨⟨u,hu⟩,⟨hj',hr⟩,?_⟩
  intro w hw
  exact U.choose_spec.2 s hs h₃ ho hv w ⟨u,hu⟩ (hw.1.trans hj'.symm) (hw.2.trans hr.symm)


end SteklovLean.Costa
