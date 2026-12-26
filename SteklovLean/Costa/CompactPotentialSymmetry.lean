module

public import SteklovLean.Costa.CompactifiedPotentialCover
public import SteklovLean.Costa.FullTorusSymmetryUniqueness
public import SteklovLean.Costa.TorusGroupAction

@[expose] public section

/-! Symmetry of the genuine smooth compactified potential. -/
noncomputable section
namespace SteklovLean.Costa
open Complex Filter
open scoped Topology ContDiff RealInnerProductSpace ComplexConjugate

lemma fderiv_intertwines_linear_maps
    {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {F : E → V} (A : E →L[ℝ] E) (B : V →L[ℝ] V) {x : E}
    (hx : DifferentiableAt ℝ F x) (hAx : DifferentiableAt ℝ F (A x))
    (he : ∀ y, F (A y) = B (F y)) (v : E) :
    fderiv ℝ F (A x) (A v) = B (fderiv ℝ F x v) := by
  have hL := hAx.hasFDerivAt.comp x A.hasFDerivAt
  have hR := B.hasFDerivAt.comp x hx.hasFDerivAt
  have hf : F ∘ A = B ∘ F := funext he
  rw [hf] at hL
  simpa only [ContinuousLinearMap.comp_apply] using
    congrArg (fun L : E →L[ℝ] V ↦ L v) (hL.unique hR)

lemma fderiv_costaGaussNormal_conj {z : ℂ} (hz : z ∈ costaRegularParameters) (v : ℂ) :
    fderiv ℝ costaGaussNormal (conj z) (conj v) =
      costaAmbientReflection (fderiv ℝ costaGaussNormal z v) := by
  exact fderiv_intertwines_linear_maps Complex.conjCLE.toContinuousLinearMap
    costaAmbientReflection.toContinuousLinearEquiv.toContinuousLinearMap
    ((contDiffAt_costaGaussNormal hz).differentiableAt (by simp))
    ((contDiffAt_costaGaussNormal ((costaRegularParameters_conj z).mpr hz)).differentiableAt (by simp))
    costaGaussNormal_conj v

lemma fderiv_costaGaussNormal_I_mul {z : ℂ} (hz : z ∈ costaRegularParameters) (v : ℂ) :
    fderiv ℝ costaGaussNormal (I * z) (I * v) =
      -costaAmbientRotation (fderiv ℝ costaGaussNormal z v) := by
  exact fderiv_intertwines_linear_maps (ContinuousLinearMap.mul ℝ ℂ I)
    (-costaAmbientRotation.toContinuousLinearEquiv.toContinuousLinearMap)
    ((contDiffAt_costaGaussNormal hz).differentiableAt (by simp))
    ((contDiffAt_costaGaussNormal ((costaRegularParameters_I_mul z).mpr hz)).differentiableAt (by simp))
    costaGaussNormal_I_mul v

lemma costaGaussNormalCoverEnergy_conj {z : ℂ} (hz : z ∈ costaRegularParameters) :
    costaGaussNormalCoverEnergy (conj z) = costaGaussNormalCoverEnergy z := by
  have h1 := fderiv_costaGaussNormal_conj hz (1 : ℂ)
  have hI := fderiv_costaGaussNormal_conj hz I
  simp only [map_one, conj_I, map_neg] at h1 hI
  have hn1 := congrArg norm h1
  have hnI := congrArg norm hI
  simp only [norm_neg, costaAmbientReflection.norm_map] at hn1 hnI
  simp only [costaGaussNormalCoverEnergy, hn1, hnI]

lemma costaGaussNormalCoverEnergy_I_mul {z : ℂ} (hz : z ∈ costaRegularParameters) :
    costaGaussNormalCoverEnergy (I * z) = costaGaussNormalCoverEnergy z := by
  have h1 := congrArg norm (fderiv_costaGaussNormal_I_mul hz (1 : ℂ))
  have hI := congrArg norm (fderiv_costaGaussNormal_I_mul hz I)
  simp only [mul_one, I_mul_I, map_neg, norm_neg, costaAmbientRotation.norm_map] at h1 hI
  simp only [costaGaussNormalCoverEnergy]
  rw [h1, hI]
  ring

lemma costaCompactifiedPotentialCover_conj (z : ℂ) :
    costaCompactifiedPotentialCover (conj z) = costaCompactifiedPotentialCover z := by
  have hc : IsClosed {z : ℂ | costaCompactifiedPotentialCover (conj z) =
      costaCompactifiedPotentialCover z} :=
    isClosed_eq (contDiff_costaCompactifiedPotentialCover.continuous.comp Complex.continuous_conj)
      contDiff_costaCompactifiedPotentialCover.continuous
  have hs : costaRegularParameters ⊆ {z : ℂ | costaCompactifiedPotentialCover (conj z) =
      costaCompactifiedPotentialCover z} := by
    intro w hw
    change costaCompactifiedPotentialCover (conj w) = costaCompactifiedPotentialCover w
    rw [costaCompactifiedPotentialCover_of_nonlattice hw.1,
      costaCompactifiedPotentialCover_of_nonlattice ((costaRegularParameters_conj w).mpr hw).1]
    exact costaGaussNormalCoverEnergy_conj hw
  exact closure_minimal hs hc (dense_costaRegularParameters z)

lemma costaCompactifiedPotentialCover_I_mul (z : ℂ) :
    costaCompactifiedPotentialCover (I * z) = costaCompactifiedPotentialCover z := by
  have hc : IsClosed {z : ℂ | costaCompactifiedPotentialCover (I * z) =
      costaCompactifiedPotentialCover z} :=
    isClosed_eq (contDiff_costaCompactifiedPotentialCover.continuous.comp (continuous_const.mul continuous_id))
      contDiff_costaCompactifiedPotentialCover.continuous
  have hs : costaRegularParameters ⊆ {z : ℂ | costaCompactifiedPotentialCover (I * z) =
      costaCompactifiedPotentialCover z} := by
    intro w hw
    change costaCompactifiedPotentialCover (I * w) = costaCompactifiedPotentialCover w
    rw [costaCompactifiedPotentialCover_of_nonlattice hw.1,
      costaCompactifiedPotentialCover_of_nonlattice ((costaRegularParameters_I_mul w).mpr hw).1]
    exact costaGaussNormalCoverEnergy_I_mul hw
  exact closure_minimal hs hc (dense_costaRegularParameters z)

lemma costaCompactifiedPotential_conj (q : CostaParameterTorus) :
    costaCompactifiedPotential (costaTorusConj q) = costaCompactifiedPotential q := by
  induction q using Quotient.inductionOn with
  | _ z => exact costaCompactifiedPotentialCover_conj z

lemma costaCompactifiedPotential_quarterTurn (q : CostaParameterTorus) :
    costaCompactifiedPotential (costaTorusQuarterTurn q) = costaCompactifiedPotential q := by
  induction q using Quotient.inductionOn with
  | _ z => exact costaCompactifiedPotentialCover_I_mul z

lemma costaCompactifiedPotential_quarterTurn_pow (n : ℕ) (q : CostaParameterTorus) :
    costaCompactifiedPotential ((costaTorusQuarterTurnIsometry ^ n) q) = costaCompactifiedPotential q := by
  induction n generalizing q with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ]
    change costaCompactifiedPotential ((costaTorusQuarterTurnIsometry ^ n) (costaTorusQuarterTurn q)) = _
    rw [ih, costaCompactifiedPotential_quarterTurn]

lemma costaCompactifiedPotential_dihedral (g : DihedralGroup 4) (q : CostaParameterTorus) :
    costaCompactifiedPotential (costaFullTorusDihedralMap g q) = costaCompactifiedPotential q := by
  cases g with
  | r i => exact costaCompactifiedPotential_quarterTurn_pow i.val q
  | sr i =>
    change costaCompactifiedPotential (costaTorusConj ((costaTorusQuarterTurnIsometry ^ i.val) q)) = _
    rw [costaCompactifiedPotential_conj, costaCompactifiedPotential_quarterTurn_pow]

lemma costaCompactifiedPotential_article_action (e : costaArticleSymmetryGroup) (q : CostaParameterTorus) :
    costaCompactifiedPotential (costaArticleFullTorusAction e q) = costaCompactifiedPotential q :=
  costaCompactifiedPotential_dihedral (costaArticleDihedralEquiv.symm e) q

end SteklovLean.Costa
