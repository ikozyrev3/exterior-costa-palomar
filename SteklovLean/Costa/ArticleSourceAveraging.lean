module

public import SteklovLean.Costa.PhysicalHoleLiftSymmetry

@[expose] public section

/-! Signed averaging of actual derivative-compatible Costa sources. -/
noncomputable section
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
namespace SteklovLean.Costa
open scoped NNReal BigOperators
attribute [local instance] boundaryHessianCovectorNormedAddCommGroup boundaryHessianCovectorNormedSpace
attribute [local instance] boundaryHessianTensorNormedAddCommGroup boundaryHessianTensorNormedSpace
local instance sourceGroup : (hHM : HoffmanMeeks1985CostaEmbeddedness) → (ε : ℝ) →
    (hε : 0 < ε) → (α : ℝ≥0) → NormedAddCommGroup (CostaPhysicalHoleWeightedSource hHM ε hε α) :=
  fun _ _ _ _ => inferInstance
local instance sourceSpace (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (α : ℝ≥0) : NormedSpace ℝ (CostaPhysicalHoleWeightedSource hHM ε hε α) := inferInstance

/-- An antihomomorphic family of pullbacks twisted by a real character
induces a representation after inversion. -/
def signedPullbackRepresentation {G V : Type*} [Group G] [AddCommGroup V] [Module ℝ V]
    (χ : G →* ℝ) (P : G → V →ₗ[ℝ] V)
    (h1 : P 1 = LinearMap.id)
    (hm : ∀ e f u, P e (P f u) = P (f * e) u) :
    G →* Module.End ℝ V where
  toFun e := χ e • P e⁻¹
  map_one' := by
    simp only [map_one, inv_one, h1, one_smul]
    rfl
  map_mul' e f := by
    apply LinearMap.ext
    intro u
    change χ (e * f) • P (e * f)⁻¹ u = χ e • P e⁻¹ (χ f • P f⁻¹ u)
    rw [map_mul, mul_inv_rev, map_smul, smul_smul, hm]

def costaArticleWeightedSignedRepresentation
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε) (α : ℝ≥0) :
    costaArticleSymmetryGroup →* Module.End ℝ (CostaPhysicalHoleWeightedSource hHM ε hε α) :=
  signedPullbackRepresentation costaArticleCharacterHom
    (fun e => (costaPhysicalHoleWeightedSourcePullback hHM ε hε α e).toLinearMap)
    (by
      apply LinearMap.ext
      intro u
      exact costaPhysicalHoleWeightedSourcePullback_one hHM ε hε α u)
    (by
      intro e f u
      exact costaPhysicalHoleWeightedSourcePullback_mul hHM ε hε α e f u)

lemma costaArticleWeightedSignedAction_apply
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (α : ℝ≥0) (e : costaArticleSymmetryGroup)
    (u : CostaPhysicalHoleWeightedSource hHM ε hε α) :
    costaArticleWeightedSignedRepresentation hHM ε hε α e u =
      costaArticleCharacter e • costaPhysicalHoleWeightedSourcePullback hHM ε hε α e⁻¹ u := rfl

def costaArticleWeightedSourceAverage
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε) (α : ℝ≥0) :
    Module.End ℝ (CostaPhysicalHoleWeightedSource hHM ε hε α) :=
  finiteRepresentationAverage (costaArticleWeightedSignedRepresentation hHM ε hε α)


end SteklovLean.Costa
