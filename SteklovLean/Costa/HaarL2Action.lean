module

public import SteklovLean.Costa.CompactJacobiAveraging
public import SteklovLean.Costa.TorusHaarSymmetry

@[expose] public section

/-! Signed linear isometries on actual L2 classes for the explicit torus Haar
probability measure. Flat-area normalization is a separate obligation. -/
noncomputable section
namespace SteklovLean.Costa
open MeasureTheory
open scoped ENNReal RealInnerProductSpace BigOperators

abbrev CostaTorusHaarL2 := Lp ℝ 2 costaTorusHaarProbability

def costaHaarL2Pullback (e : costaArticleSymmetryGroup) : CostaTorusHaarL2 →ₗ[ℝ] CostaTorusHaarL2 :=
  Lp.compMeasurePreservingₗ ℝ (costaArticleFullTorusAction e⁻¹)
    (measurePreserving_costaArticleFullTorusAction e⁻¹)

lemma costaHaarL2Pullback_one (u : CostaTorusHaarL2) : costaHaarL2Pullback 1 u = u := by
  have he : (costaArticleFullTorusAction (1 : costaArticleSymmetryGroup)⁻¹ :
      CostaParameterTorus → CostaParameterTorus) = id := by
    rw [inv_one, map_one]
    rfl
  change Lp.compMeasurePreserving _ _ u = u
  simp only [he, Lp.compMeasurePreserving_id_apply]

lemma costaHaarL2Pullback_mul (e f : costaArticleSymmetryGroup) (u : CostaTorusHaarL2) :
    costaHaarL2Pullback (e * f) u = costaHaarL2Pullback e (costaHaarL2Pullback f u) := by
  have he : (costaArticleFullTorusAction (e * f)⁻¹ : CostaParameterTorus → CostaParameterTorus) =
      (costaArticleFullTorusAction f⁻¹) ∘ (costaArticleFullTorusAction e⁻¹) := by
    rw [mul_inv_rev, map_mul]
    rfl
  have h := Lp.compMeasurePreserving_comp_apply u
    (measurePreserving_costaArticleFullTorusAction f⁻¹)
    (measurePreserving_costaArticleFullTorusAction e⁻¹)
  simpa only [← he] using! h

def costaHaarL2SignedAction (e : costaArticleSymmetryGroup) :
    CostaTorusHaarL2 →ₗ[ℝ] CostaTorusHaarL2 :=
  costaArticleCharacter e • costaHaarL2Pullback e

lemma costaHaarL2SignedAction_coeFn (e : costaArticleSymmetryGroup) (u : CostaTorusHaarL2) :
    (costaHaarL2SignedAction e u : CostaParameterTorus → ℝ) =ᵐ[costaTorusHaarProbability]
      (fun q ↦ costaArticleCharacter e * u (costaArticleFullTorusAction e⁻¹ q)) := by
  filter_upwards [Lp.coeFn_smul (costaArticleCharacter e) (costaHaarL2Pullback e u),
    Lp.coeFn_compMeasurePreserving u (measurePreserving_costaArticleFullTorusAction e⁻¹)] with q hq hp
  change (costaArticleCharacter e • costaHaarL2Pullback e u) q = _
  rw [hq]
  change costaArticleCharacter e * (costaHaarL2Pullback e u) q = _
  change (costaHaarL2Pullback e u) q = u (costaArticleFullTorusAction e⁻¹ q) at hp
  rw [hp]

lemma costaHaarL2SignedAction_norm (e : costaArticleSymmetryGroup) (u : CostaTorusHaarL2) :
    ‖costaHaarL2SignedAction e u‖ = ‖u‖ := by
  change ‖costaArticleCharacter e • costaHaarL2Pullback e u‖ = _
  rw [norm_smul]
  change ‖costaArticleCharacter e‖ * ‖Lp.compMeasurePreserving _ _ u‖ = _
  rw [Lp.norm_compMeasurePreserving]
  rcases costaArticleCharacter_sign e with he | he <;> simp [he]

lemma costaHaarL2SignedAction_one : costaHaarL2SignedAction 1 = LinearMap.id := by
  apply LinearMap.ext
  intro u
  have hc := costaArticleCharacterHom.map_one
  change costaArticleCharacter 1 = 1 at hc
  change costaArticleCharacter 1 • costaHaarL2Pullback 1 u = u
  rw [hc, one_smul, costaHaarL2Pullback_one]

lemma costaHaarL2SignedAction_mul (e f : costaArticleSymmetryGroup) :
    costaHaarL2SignedAction (e * f) = (costaHaarL2SignedAction e).comp (costaHaarL2SignedAction f) := by
  apply LinearMap.ext
  intro u
  have hc := costaArticleCharacterHom.map_mul e f
  change costaArticleCharacter (e * f) = costaArticleCharacter e * costaArticleCharacter f at hc
  change costaArticleCharacter (e * f) • costaHaarL2Pullback (e * f) u =
    costaArticleCharacter e • costaHaarL2Pullback e (costaArticleCharacter f • costaHaarL2Pullback f u)
  rw [hc, costaHaarL2Pullback_mul, map_smul, smul_smul]

def costaHaarL2SignedRepresentation : costaArticleSymmetryGroup →* Module.End ℝ CostaTorusHaarL2 where
  toFun := costaHaarL2SignedAction
  map_one' := costaHaarL2SignedAction_one
  map_mul' := costaHaarL2SignedAction_mul

def costaHaarL2SignedIsometry (e : costaArticleSymmetryGroup) : CostaTorusHaarL2 →ₗᵢ[ℝ] CostaTorusHaarL2 where
  toLinearMap := costaHaarL2SignedAction e
  norm_map' := costaHaarL2SignedAction_norm e


lemma costaHaarL2SignedAction_inner (e : costaArticleSymmetryGroup) (u v : CostaTorusHaarL2) :
    inner ℝ (costaHaarL2SignedAction e u) (costaHaarL2SignedAction e v) = inner ℝ u v :=
  (costaHaarL2SignedIsometry e).inner_map_map u v

def costaHaarL2Invariants : Submodule ℝ CostaTorusHaarL2 where
  carrier := {u | ∀ e, costaHaarL2SignedAction e u = u}
  zero_mem' := fun e ↦ map_zero _
  add_mem' := by
    intro u v hu hv e
    rw [map_add, hu e, hv e]
  smul_mem' := by
    intro c u hu e
    rw [map_smul, hu e]

def costaHaarL2Average : CostaTorusHaarL2 →ₗ[ℝ] CostaTorusHaarL2 :=
  finiteRepresentationAverage costaHaarL2SignedRepresentation

lemma costaHaarL2Average_mem_invariants (u : CostaTorusHaarL2) :
    costaHaarL2Average u ∈ costaHaarL2Invariants :=
  finiteRepresentationAverage_invariant costaHaarL2SignedRepresentation u

lemma costaHaarL2Average_fixed (u : CostaTorusHaarL2) (hu : u ∈ costaHaarL2Invariants) :
    costaHaarL2Average u = u :=
  finiteRepresentationAverage_fixed costaHaarL2SignedRepresentation u hu


lemma costaHaarL2Average_inner_invariant (u v : CostaTorusHaarL2) (hv : v ∈ costaHaarL2Invariants) :
    inner ℝ (costaHaarL2Average u) v = inner ℝ u v := by
  have he (e : costaArticleSymmetryGroup) :
      inner ℝ (costaHaarL2SignedAction e u) v = inner ℝ u v := by
    have h := costaHaarL2SignedAction_inner e u v
    rw [hv e] at h
    exact h
  have hf : costaHaarL2Average u = (8 : ℝ)⁻¹ •
      ∑ e : costaArticleSymmetryGroup, costaHaarL2SignedAction e u := by
    simp [costaHaarL2Average, finiteRepresentationAverage,
      fintype_card_costaArticleSymmetryGroup, costaHaarL2SignedRepresentation, LinearMap.sum_apply]
  rw [hf, real_inner_smul_left, sum_inner]
  simp only [he, Finset.sum_const, Finset.card_univ, fintype_card_costaArticleSymmetryGroup]
  simp [nsmul_eq_mul]


lemma costaHaarL2Average_norm_le (u : CostaTorusHaarL2) : ‖costaHaarL2Average u‖ ≤ ‖u‖ := by
  have h := costaHaarL2Average_inner_invariant u (costaHaarL2Average u)
    (costaHaarL2Average_mem_invariants u)
  rw [real_inner_self_eq_norm_sq] at h
  have hi : ‖costaHaarL2Average u‖ * ‖costaHaarL2Average u‖ ≤ ‖u‖ * ‖costaHaarL2Average u‖ := by
    nlinarith [real_inner_le_norm u (costaHaarL2Average u)]
  by_cases hz : ‖costaHaarL2Average u‖ = 0
  · rw [hz]
    exact norm_nonneg u
  · exact (mul_le_mul_iff_left₀ (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz))).mp hi

def costaHaarL2OrthogonalProjection : CostaTorusHaarL2 →L[ℝ] CostaTorusHaarL2 :=
  costaHaarL2Average.mkContinuous 1 (fun u ↦ by simpa only [one_mul] using costaHaarL2Average_norm_le u)


end SteklovLean.Costa
