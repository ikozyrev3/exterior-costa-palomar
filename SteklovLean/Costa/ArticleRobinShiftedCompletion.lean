module

public import SteklovLean.Costa.ArticleRobinShiftedBoundedness
public import SteklovLean.Costa.ArticleRobinShiftedPositive

@[expose] public section

/-! The actual shifted Costa pairing equips a lifted copy of the true
derivative-compatible source with an energy inner product. Mathlib's norm and
completion are generated from that form, separate from the source's existing
function-space norm. -/

noncomputable section
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 160000
namespace SteklovLean.Costa

open scoped NNReal

/-- A copy of the article's actual source carrier on which the shifted-form
norm is installed. The `ULift` keeps the energy norm separate from the
pre-existing source topology. -/
structure costaArticlePhysicalHoleEnergySource
    (hHM : HoffmanMeeks1985CostaEmbeddedness)
    (ε : ℝ) (hε : 0 < ε)
    (hεatlas : ε < costaBoundaryAtlasRadius hHM)
    (hεnormal : ε < costaBoundaryNormalRadius hHM)
    (α : ℝ≥0) where
  toSource : CostaPhysicalHoleWeightedSource hHM ε hε α

/-- The energy wrapper forgets to the exact derivative-compatible article
source, preserving the full source carrier bijectively. -/
def costaArticlePhysicalHoleEnergySourceEquiv
    (hHM : HoffmanMeeks1985CostaEmbeddedness)
    (ε : ℝ) (hε : 0 < ε)
    (hεatlas : ε < costaBoundaryAtlasRadius hHM)
    (hεnormal : ε < costaBoundaryNormalRadius hHM)
    (α : ℝ≥0) :
    costaArticlePhysicalHoleEnergySource hHM ε hε hεatlas hεnormal α ≃
      CostaPhysicalHoleWeightedSource hHM ε hε α where
  toFun := fun u => u.toSource
  invFun := fun u => ⟨u⟩
  left_inv := by intro u; cases u; rfl
  right_inv := by intro u; rfl

noncomputable instance costaArticlePhysicalHoleEnergySourceAddCommGroup
    (hHM : HoffmanMeeks1985CostaEmbeddedness)
    (ε : ℝ) (hε : 0 < ε)
    (hεatlas : ε < costaBoundaryAtlasRadius hHM)
    (hεnormal : ε < costaBoundaryNormalRadius hHM)
    (α : ℝ≥0) :
    AddCommGroup (costaArticlePhysicalHoleEnergySource hHM ε hε hεatlas hεnormal α) :=
  (costaArticlePhysicalHoleEnergySourceEquiv hHM ε hε hεatlas hεnormal α).addCommGroup

def costaArticlePhysicalHoleEnergySourceAddEquiv
    (hHM : HoffmanMeeks1985CostaEmbeddedness)
    (ε : ℝ) (hε : 0 < ε)
    (hεatlas : ε < costaBoundaryAtlasRadius hHM)
    (hεnormal : ε < costaBoundaryNormalRadius hHM)
    (α : ℝ≥0) :
    costaArticlePhysicalHoleEnergySource hHM ε hε hεatlas hεnormal α ≃+
      CostaPhysicalHoleWeightedSource hHM ε hε α :=
  Equiv.addEquiv (costaArticlePhysicalHoleEnergySourceEquiv
    hHM ε hε hεatlas hεnormal α)

noncomputable instance costaArticlePhysicalHoleEnergySourceModule
    (hHM : HoffmanMeeks1985CostaEmbeddedness)
    (ε : ℝ) (hε : 0 < ε)
    (hεatlas : ε < costaBoundaryAtlasRadius hHM)
    (hεnormal : ε < costaBoundaryNormalRadius hHM)
    (α : ℝ≥0) :
    Module ℝ (costaArticlePhysicalHoleEnergySource hHM ε hε hεatlas hεnormal α) :=
  (costaArticlePhysicalHoleEnergySourceAddEquiv
    hHM ε hε hεatlas hεnormal α).module ℝ

noncomputable def costaArticlePhysicalHoleEnergySourceLinearEquiv
    (hHM : HoffmanMeeks1985CostaEmbeddedness)
    (ε : ℝ) (hε : 0 < ε)
    (hεatlas : ε < costaBoundaryAtlasRadius hHM)
    (hεnormal : ε < costaBoundaryNormalRadius hHM)
    (α : ℝ≥0) :
    costaArticlePhysicalHoleEnergySource hHM ε hε hεatlas hεnormal α ≃ₗ[ℝ]
      CostaPhysicalHoleWeightedSource hHM ε hε α :=
  (costaArticlePhysicalHoleEnergySourceAddEquiv
    hHM ε hε hεatlas hεnormal α).linearEquiv ℝ

/-- The actual shifted pairing, viewed on the energy-normed copy of the
physical-hole source. -/
def costaArticlePhysicalHoleEnergyInner
    (hHM : HoffmanMeeks1985CostaEmbeddedness)
    (ε : ℝ) (hε : 0 < ε)
    (hεatlas : ε < costaBoundaryAtlasRadius hHM)
    (hεnormal : ε < costaBoundaryNormalRadius hHM)
    (α : ℝ≥0)
    (u v : costaArticlePhysicalHoleEnergySource hHM ε hε hεatlas hεnormal α) : ℝ :=
  costaArticlePhysicalHoleShiftedBilinForm hHM ε hε hεatlas α u.toSource v.toSource

/-- Symmetry and strict positivity of the genuine shifted form make the
actual source into a real inner-product space, with its energy norm generated
by the form. -/
noncomputable instance costaArticlePhysicalHoleEnergyCore
    (hHM : HoffmanMeeks1985CostaEmbeddedness)
    (ε : ℝ) (hε : 0 < ε)
    (hεatlas : ε < costaBoundaryAtlasRadius hHM)
    (hεnormal : ε < costaBoundaryNormalRadius hHM)
    (α : ℝ≥0) :
    InnerProductSpace.Core ℝ
      (costaArticlePhysicalHoleEnergySource hHM ε hε hεatlas hεnormal α) where
  inner := costaArticlePhysicalHoleEnergyInner hHM ε hε hεatlas hεnormal α
  conj_inner_symm := by
    intro u v
    simp only [costaArticlePhysicalHoleEnergyInner]
    simpa using (costaArticlePhysicalHoleShiftedBilinForm_symm
      hHM ε hε hεatlas α v.toSource u.toSource)
  re_inner_nonneg := by
    intro u
    change 0 ≤ costaArticlePhysicalHoleShiftedBilinForm hHM ε hε hεatlas α
      u.toSource u.toSource
    exact (costaArticlePhysicalHoleShiftedBilinForm_isPosSemidef
      hHM ε hε hεatlas α).isNonneg.nonneg u.toSource
  add_left := by
    intro u v w
    simp only [costaArticlePhysicalHoleEnergyInner]
    change costaArticlePhysicalHoleShiftedBilinForm hHM ε hε hεatlas α
        (u.toSource + v.toSource) w.toSource = _
    exact (costaArticlePhysicalHoleShiftedBilinForm hHM ε hε hεatlas α).add_left
      u.toSource v.toSource w.toSource
  smul_left := by
    intro u v c
    simp only [costaArticlePhysicalHoleEnergyInner]
    have hsmul : (c • u).toSource = c • u.toSource := by
      exact (costaArticlePhysicalHoleEnergySourceLinearEquiv
        hHM ε hε hεatlas hεnormal α).map_smul c u
    calc
      costaArticlePhysicalHoleShiftedBilinForm hHM ε hε hεatlas α
          ((c • u).toSource) v.toSource =
        costaArticlePhysicalHoleShiftedBilinForm hHM ε hε hεatlas α
          (c • u.toSource) v.toSource := by
            exact congrArg (fun z =>
              costaArticlePhysicalHoleShiftedBilinForm hHM ε hε hεatlas α z v.toSource) hsmul
      _ = (starRingEnd ℝ) c *
          costaArticlePhysicalHoleShiftedBilinForm hHM ε hε hεatlas α
            u.toSource v.toSource := by
              simpa using (costaArticlePhysicalHoleShiftedBilinForm hHM ε hε hεatlas α).smul_left
                c u.toSource v.toSource
  definite := by
    intro u hu
    apply (costaArticlePhysicalHoleEnergySourceEquiv
      hHM ε hε hεatlas hεnormal α).injective
    by_contra hune
    have hpos := costaArticlePhysicalHoleShiftedBilinForm_pos_of_ne_zero
      hHM ε hε hεatlas hεnormal α u.toSource hune
    have hzero : costaArticlePhysicalHoleShiftedBilinForm
        hHM ε hε hεatlas α u.toSource u.toSource = 0 := by
      simpa [costaArticlePhysicalHoleEnergyInner] using hu
    rw [hzero] at hpos
    exact (lt_irrefl 0) hpos

/-- Install the form-generated norm on the lifted source type. This is a
different norm from the source's inherited function-space norm. -/
noncomputable instance (priority := 2000) costaArticlePhysicalHoleEnergySeminormedAddCommGroup
    (hHM : HoffmanMeeks1985CostaEmbeddedness)
    (ε : ℝ) (hε : 0 < ε)
    (hεatlas : ε < costaBoundaryAtlasRadius hHM)
    (hεnormal : ε < costaBoundaryNormalRadius hHM)
    (α : ℝ≥0) :
    SeminormedAddCommGroup
      (costaArticlePhysicalHoleEnergySource hHM ε hε hεatlas hεnormal α) := by
  letI : InnerProductSpace.Core ℝ
      (costaArticlePhysicalHoleEnergySource hHM ε hε hεatlas hεnormal α) :=
    costaArticlePhysicalHoleEnergyCore hHM ε hε hεatlas hεnormal α
  exact @InnerProductSpace.Core.toSeminormedAddCommGroup ℝ
    (costaArticlePhysicalHoleEnergySource hHM ε hε hεatlas hεnormal α)
    _ _ _ (inferInstance : PreInnerProductSpace.Core ℝ
      (costaArticlePhysicalHoleEnergySource hHM ε hε hεatlas hεnormal α))

noncomputable instance (priority := 2000) costaArticlePhysicalHoleEnergyNormedAddCommGroup
    (hHM : HoffmanMeeks1985CostaEmbeddedness)
    (ε : ℝ) (hε : 0 < ε)
    (hεatlas : ε < costaBoundaryAtlasRadius hHM)
    (hεnormal : ε < costaBoundaryNormalRadius hHM)
    (α : ℝ≥0) :
    NormedAddCommGroup
      (costaArticlePhysicalHoleEnergySource hHM ε hε hεatlas hεnormal α) :=
  (costaArticlePhysicalHoleEnergyCore hHM ε hε hεatlas hεnormal α).toNormedAddCommGroup

noncomputable instance costaArticlePhysicalHoleEnergyInnerProductSpace
    (hHM : HoffmanMeeks1985CostaEmbeddedness)
    (ε : ℝ) (hε : 0 < ε)
    (hεatlas : ε < costaBoundaryAtlasRadius hHM)
    (hεnormal : ε < costaBoundaryNormalRadius hHM)
    (α : ℝ≥0) :
    InnerProductSpace ℝ
      (costaArticlePhysicalHoleEnergySource hHM ε hε hεatlas hεnormal α) := by
  letI : InnerProductSpace.Core ℝ
      (costaArticlePhysicalHoleEnergySource hHM ε hε hεatlas hεnormal α) :=
    costaArticlePhysicalHoleEnergyCore hHM ε hε hεatlas hεnormal α
  exact InnerProductSpace.ofCore (inferInstance : PreInnerProductSpace.Core ℝ
    (costaArticlePhysicalHoleEnergySource hHM ε hε hεatlas hεnormal α))

/-- The complete space obtained by completing the actual shifted energy
norm on the physical-hole source. -/
abbrev costaArticlePhysicalHoleEnergyCompletion
    (hHM : HoffmanMeeks1985CostaEmbeddedness)
    (ε : ℝ) (hε : 0 < ε)
    (hεatlas : ε < costaBoundaryAtlasRadius hHM)
    (hεnormal : ε < costaBoundaryNormalRadius hHM)
    (α : ℝ≥0) :=
  UniformSpace.Completion
    (costaArticlePhysicalHoleEnergySource hHM ε hε hεatlas hεnormal α)

/-- The canonical linear isometry from the source with its shifted energy
norm into the energy completion. -/
noncomputable def costaArticlePhysicalHoleEnergyCompletionEmbedding
    (hHM : HoffmanMeeks1985CostaEmbeddedness)
    (ε : ℝ) (hε : 0 < ε)
    (hεatlas : ε < costaBoundaryAtlasRadius hHM)
    (hεnormal : ε < costaBoundaryNormalRadius hHM)
    (α : ℝ≥0) :
    costaArticlePhysicalHoleEnergySource hHM ε hε hεatlas hεnormal α →ₗᵢ[ℝ]
      costaArticlePhysicalHoleEnergyCompletion hHM ε hε hεatlas hεnormal α :=
  UniformSpace.Completion.toComplₗᵢ
    (𝕜 := ℝ)
    (E := costaArticlePhysicalHoleEnergySource hHM ε hε hεatlas hεnormal α)

/-- The exact article source enters the lifted energy carrier by the inverse
of its explicit linear equivalence. -/
local instance costaEnergyArticleSourceNormedGroup
    (hHM : HoffmanMeeks1985CostaEmbeddedness)
    (ε : ℝ) (hε : 0 < ε) (α : ℝ≥0) :
    NormedAddCommGroup (CostaPhysicalHoleWeightedSource hHM ε hε α) := by
  exact AddSubgroupClass.normedAddCommGroup
    (CostaPhysicalHoleWeightedSource hHM ε hε α)

local instance costaEnergyArticleSourceNormedSpace
    (hHM : HoffmanMeeks1985CostaEmbeddedness)
    (ε : ℝ) (hε : 0 < ε) (α : ℝ≥0) :
    NormedSpace ℝ (CostaPhysicalHoleWeightedSource hHM ε hε α) := by
  exact Submodule.normedSpace (𝕜 := ℝ) (R := ℝ)
    (E := WeightedOpenTwoJet (E := ℂ) (F := ℝ) α (costaPhysicalHoleWeight hHM ε))
    (CostaPhysicalHoleWeightedSource hHM ε hε α)

noncomputable def costaArticlePhysicalHoleEnergySourceMap
    (hHM : HoffmanMeeks1985CostaEmbeddedness)
    (ε : ℝ) (hε : 0 < ε)
    (hεatlas : ε < costaBoundaryAtlasRadius hHM)
    (hεnormal : ε < costaBoundaryNormalRadius hHM)
    (α : ℝ≥0) :
    CostaPhysicalHoleWeightedSource hHM ε hε α →L[ℝ]
      costaArticlePhysicalHoleEnergySource hHM ε hε hεatlas hεnormal α := by
  let C := (2 + ‖costaArticlePhysicalHoleShiftedPotentialCoefficient ε‖ *
      ‖costaPhysicalHoleWeight hHM ε‖ ^ 2) *
      (costaPhysicalHoleFlatAreaMeasure ε).real Set.univ +
    (‖ε⁻¹‖ *
      ‖costaArticlePhysicalHoleShiftedRobinExponential hHM ε hε hεatlas‖ *
      ε ^ 2) *
      (costaPhysicalHoleBoundaryRiemannianMeasure hHM ε hε hεatlas).real Set.univ
  have hC : 0 ≤ C := by positivity
  let e := costaArticlePhysicalHoleEnergySourceLinearEquiv
    hHM ε hε hεatlas hεnormal α
  refine e.symm.toLinearMap.mkContinuous (Real.sqrt C) ?_
  intro u
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
  rw [mul_pow, Real.sq_sqrt hC]
  have htoSource : (e.symm u).toSource = u := e.apply_symm_apply u
  have henergy : ‖e.symm u‖ ^ 2 =
      costaArticlePhysicalHoleShiftedBilinForm hHM ε hε hεatlas α u u := by
    rw [← real_inner_self_eq_norm_sq (e.symm u)]
    change costaArticlePhysicalHoleEnergyInner hHM ε hε hεatlas hεnormal α
      (e.symm u) (e.symm u) = _
    simp [costaArticlePhysicalHoleEnergyInner, htoSource]
  have hnonneg : 0 ≤ costaArticlePhysicalHoleShiftedBilinForm
      hHM ε hε hεatlas α u u :=
    (costaArticlePhysicalHoleShiftedBilinForm_isPosSemidef
      hHM ε hε hεatlas α).isNonneg.nonneg u
  have hpairBound : |costaArticlePhysicalHoleShiftedPairing
      hHM ε hε hεatlas α u u| ≤ C * ‖u‖ * ‖u‖ := by
    simpa [C, Real.norm_eq_abs] using
      costaArticlePhysicalHoleShiftedPairing_norm_le hHM ε hε hεatlas α u u
  have hdiag : costaArticlePhysicalHoleShiftedBilinForm
      hHM ε hε hεatlas α u u ≤ C * ‖u‖ ^ 2 := by
    have hle := le_trans (le_abs_self _) hpairBound
    simpa only [costaArticlePhysicalHoleShiftedBilinForm_apply,
      costaArticlePhysicalHoleShiftedPairing, pow_two, mul_assoc] using hle
  calc
    ‖e.symm u‖ ^ 2 =
        costaArticlePhysicalHoleShiftedBilinForm hHM ε hε hεatlas α u u := henergy
    _ ≤ C * ‖u‖ ^ 2 := hdiag

/-- The exact article source enters the shifted-energy completion by a
continuous linear map. Its continuity bound is the square root of the fixed-
geometry bilinear-form bound, so it explicitly relates the inherited source
norm to the form-generated energy norm. -/
noncomputable def costaArticlePhysicalHoleEnergySourceToCompletion
    (hHM : HoffmanMeeks1985CostaEmbeddedness)
    (ε : ℝ) (hε : 0 < ε)
    (hεatlas : ε < costaBoundaryAtlasRadius hHM)
    (hεnormal : ε < costaBoundaryNormalRadius hHM)
    (α : ℝ≥0) :
    CostaPhysicalHoleWeightedSource hHM ε hε α →L[ℝ]
      costaArticlePhysicalHoleEnergyCompletion hHM ε hε hεatlas hεnormal α :=
  (LinearIsometry.toContinuousLinearMap
    (costaArticlePhysicalHoleEnergyCompletionEmbedding hHM ε hε hεatlas hεnormal α)).comp
      (costaArticlePhysicalHoleEnergySourceMap hHM ε hε hεatlas hεnormal α)

/-- The range of the exact article source is dense in its shifted-energy
completion. -/
theorem costaArticlePhysicalHoleEnergySourceToCompletion_denseRange
    (hHM : HoffmanMeeks1985CostaEmbeddedness)
    (ε : ℝ) (hε : 0 < ε)
    (hεatlas : ε < costaBoundaryAtlasRadius hHM)
    (hεnormal : ε < costaBoundaryNormalRadius hHM)
    (α : ℝ≥0) :
    DenseRange (costaArticlePhysicalHoleEnergySourceToCompletion
      hHM ε hε hεatlas hεnormal α) := by
  have hdenseSource : DenseRange
      ((costaArticlePhysicalHoleEnergySourceLinearEquiv
        hHM ε hε hεatlas hεnormal α).symm :
          CostaPhysicalHoleWeightedSource hHM ε hε α →
            costaArticlePhysicalHoleEnergySource hHM ε hε hεatlas hεnormal α) :=
    (costaArticlePhysicalHoleEnergySourceLinearEquiv
      hHM ε hε hεatlas hεnormal α).symm.surjective.denseRange
  have hcompletion := UniformSpace.Completion.denseRange_coe.comp
    hdenseSource (UniformSpace.Completion.continuous_coe
      (α := costaArticlePhysicalHoleEnergySource hHM ε hε hεatlas hεnormal α))
  convert hcompletion using 1
  ext u
  simp [costaArticlePhysicalHoleEnergySourceToCompletion,
    costaArticlePhysicalHoleEnergySourceMap,
    costaArticlePhysicalHoleEnergyCompletionEmbedding,
    LinearMap.mkContinuous_apply]

/-- The canonical completion embedding preserves the exact shifted Costa
pairing on source vectors. -/
theorem costaArticlePhysicalHoleEnergyCompletionEmbedding_inner
    (hHM : HoffmanMeeks1985CostaEmbeddedness)
    (ε : ℝ) (hε : 0 < ε)
    (hεatlas : ε < costaBoundaryAtlasRadius hHM)
    (hεnormal : ε < costaBoundaryNormalRadius hHM)
    (α : ℝ≥0)
    (u v : costaArticlePhysicalHoleEnergySource hHM ε hε hεatlas hεnormal α) :
    inner ℝ
        (costaArticlePhysicalHoleEnergyCompletionEmbedding hHM ε hε hεatlas hεnormal α u)
        (costaArticlePhysicalHoleEnergyCompletionEmbedding hHM ε hε hεatlas hεnormal α v) =
      costaArticlePhysicalHoleEnergyInner hHM ε hε hεatlas hεnormal α u v := by
  change inner ℝ (u : UniformSpace.Completion
      (costaArticlePhysicalHoleEnergySource hHM ε hε hεatlas hεnormal α))
    (v : UniformSpace.Completion
      (costaArticlePhysicalHoleEnergySource hHM ε hε hεatlas hεnormal α)) = _
  rw [UniformSpace.Completion.inner_coe]
  change costaArticlePhysicalHoleEnergyInner hHM ε hε hεatlas hεnormal α u v = _
  rfl


end SteklovLean.Costa
