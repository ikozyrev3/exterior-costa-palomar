module

public import SteklovLean.Costa.CompactJacobiAction

@[expose] public section

/-! Genuine finite group averaging on compact C2 scalars. This is an algebraic
projection; no L2 orthogonality or Fredholm theorem is asserted. -/
noncomputable section
namespace SteklovLean.Costa
open Manifold
open scoped BigOperators Topology

instance costaArticleSymmetryGroup_fintype : Fintype costaArticleSymmetryGroup :=
  Fintype.ofEquiv (DihedralGroup 4) costaArticleDihedralEquiv.toEquiv

lemma fintype_card_costaArticleSymmetryGroup : Fintype.card costaArticleSymmetryGroup = 8 := by
  simpa only [Nat.card_eq_fintype_card] using costaArticleSymmetryGroup_card

def finiteRepresentationAverage {G V : Type*} [Group G] [Fintype G]
    [AddCommGroup V] [Module ℝ V] (R : G →* Module.End ℝ V) : V →ₗ[ℝ] V :=
  (Fintype.card G : ℝ)⁻¹ • ∑ g : G, R g

lemma finiteRepresentationAverage_invariant {G V : Type*} [Group G] [Fintype G]
    [AddCommGroup V] [Module ℝ V] (R : G →* Module.End ℝ V) (v : V) (a : G) :
    R a (finiteRepresentationAverage R v) = finiteRepresentationAverage R v := by
  simp only [finiteRepresentationAverage, LinearMap.smul_apply, LinearMap.sum_apply, map_smul, map_sum]
  simp_rw [← Module.End.mul_apply, ← map_mul R]
  have h := Function.Bijective.sum_comp (Group.mulLeft_bijective a) (fun g : G ↦ R g v)
  exact congrArg (fun w : V ↦ (Fintype.card G : ℝ)⁻¹ • w) h

lemma finiteRepresentationAverage_fixed {G V : Type*} [Group G] [Fintype G]
    [AddCommGroup V] [Module ℝ V] (R : G →* Module.End ℝ V) (v : V)
    (hv : ∀ a : G, R a v = v) : finiteRepresentationAverage R v = v := by
  have hn : (Fintype.card G : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt Fintype.card_pos)
  simp only [finiteRepresentationAverage, LinearMap.smul_apply, LinearMap.sum_apply, hv,
    Finset.sum_const, Finset.card_univ]
  rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hn, one_smul]


def costaCompactC2ArticleAverage : costaCompactC2ScalarDomain →ₗ[ℝ] costaCompactC2ScalarDomain :=
  finiteRepresentationAverage costaCompactArticleSignedRepresentation


lemma costaCompactSigned_fixed_iff_equivariant (u : costaCompactC2ScalarDomain) :
    (∀ e, costaCompactArticleSignedAction e u = u) ↔
      (∀ e : costaArticleSymmetryGroup, ∀ q,
        u.val (costaArticleFullTorusAction e q) = costaArticleCharacter e * u.val q) := by
  constructor
  · intro h e q
    have hi : costaArticleFullTorusAction e⁻¹ (costaArticleFullTorusAction e q) = q := by
      rw [map_inv]
      exact (costaArticleFullTorusAction e).symm_apply_apply q
    have hh := congrArg (fun v : costaCompactC2ScalarDomain ↦ v.val (costaArticleFullTorusAction e q)) (h e)
    rw [costaCompactArticleSignedAction_apply, hi] at hh
    exact hh.symm
  · intro h e
    apply Subtype.ext
    funext q
    change costaArticleCharacter e * u.val (costaArticleFullTorusAction e⁻¹ q) = u.val q
    have hh := h e (costaArticleFullTorusAction e⁻¹ q)
    have hi : costaArticleFullTorusAction e (costaArticleFullTorusAction e⁻¹ q) = q := by
      change (costaArticleFullTorusAction e * costaArticleFullTorusAction e⁻¹) q = q
      rw [← map_mul, mul_inv_cancel, map_one]
      rfl
    rw [hi] at hh
    exact hh.symm

lemma costaCompactC2ArticleAverage_equivariant (u : costaCompactC2ScalarDomain) :
    ∀ e : costaArticleSymmetryGroup, ∀ q,
      (costaCompactC2ArticleAverage u).val (costaArticleFullTorusAction e q) =
        costaArticleCharacter e * (costaCompactC2ArticleAverage u).val q := by
  apply (costaCompactSigned_fixed_iff_equivariant _).mp
  exact finiteRepresentationAverage_invariant costaCompactArticleSignedRepresentation u

lemma costaCompactC2ArticleAverage_fixed (u : costaCompactC2ScalarDomain)
    (he : ∀ e : costaArticleSymmetryGroup, ∀ q,
      u.val (costaArticleFullTorusAction e q) = costaArticleCharacter e * u.val q) :
    costaCompactC2ArticleAverage u = u :=
  finiteRepresentationAverage_fixed costaCompactArticleSignedRepresentation u
    ((costaCompactSigned_fixed_iff_equivariant u).mpr he)


lemma finiteRepresentationAverage_intertwines {G V W : Type*} [Group G] [Fintype G]
    [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    (R : G →* Module.End ℝ V) (S : G →* Module.End ℝ W) (J : V →ₗ[ℝ] W)
    (hJ : ∀ g, J.comp (R g) = (S g).comp J) :
    J.comp (finiteRepresentationAverage R) = (finiteRepresentationAverage S).comp J := by
  ext v
  simp only [LinearMap.comp_apply, finiteRepresentationAverage, LinearMap.smul_apply,
    LinearMap.sum_apply, map_smul, map_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro g _
  exact congrArg (fun L : V →ₗ[ℝ] W ↦ L v) (hJ g)

lemma costaCompactArticleSignedContinuousAction_one :
    costaCompactArticleSignedContinuousAction 1 = LinearMap.id := by
  ext u q
  have hc := costaArticleCharacterHom.map_one
  change costaArticleCharacter 1 = 1 at hc
  change costaArticleCharacter 1 * u (costaArticleFullTorusAction (1 : costaArticleSymmetryGroup)⁻¹ q) = u q
  rw [inv_one, map_one]
  change costaArticleCharacter 1 * u q = u q
  rw [hc, one_mul]

lemma costaCompactArticleSignedContinuousAction_mul (e f : costaArticleSymmetryGroup) :
    costaCompactArticleSignedContinuousAction (e * f) =
      (costaCompactArticleSignedContinuousAction e).comp (costaCompactArticleSignedContinuousAction f) := by
  ext u q
  have hc := costaArticleCharacterHom.map_mul e f
  change costaArticleCharacter (e * f) = costaArticleCharacter e * costaArticleCharacter f at hc
  change costaArticleCharacter (e * f) * u (costaArticleFullTorusAction (e * f)⁻¹ q) =
    costaArticleCharacter e * (costaArticleCharacter f *
      u (costaArticleFullTorusAction f⁻¹ (costaArticleFullTorusAction e⁻¹ q)))
  rw [hc, mul_inv_rev, map_mul]
  change (costaArticleCharacter e * costaArticleCharacter f) *
    u (costaArticleFullTorusAction f⁻¹ (costaArticleFullTorusAction e⁻¹ q)) = _
  ring

def costaCompactArticleSignedContinuousRepresentation :
    costaArticleSymmetryGroup →* Module.End ℝ C(CostaParameterTorus, ℝ) where
  toFun := costaCompactArticleSignedContinuousAction
  map_one' := costaCompactArticleSignedContinuousAction_one
  map_mul' := costaCompactArticleSignedContinuousAction_mul

def costaCompactC0ArticleAverage : C(CostaParameterTorus, ℝ) →ₗ[ℝ] C(CostaParameterTorus, ℝ) :=
  finiteRepresentationAverage costaCompactArticleSignedContinuousRepresentation

lemma costaCompactC0ArticleAverage_fixed (u : C(CostaParameterTorus, ℝ))
    (he : ∀ e : costaArticleSymmetryGroup, ∀ q,
      u (costaArticleFullTorusAction e q) = costaArticleCharacter e * u q) :
    costaCompactC0ArticleAverage u = u := by
  apply finiteRepresentationAverage_fixed
  intro e
  ext q
  change costaArticleCharacter e * u (costaArticleFullTorusAction e⁻¹ q) = u q
  have hh := he e (costaArticleFullTorusAction e⁻¹ q)
  have hi : costaArticleFullTorusAction e (costaArticleFullTorusAction e⁻¹ q) = q := by
    change (costaArticleFullTorusAction e * costaArticleFullTorusAction e⁻¹) q = q
    rw [← map_mul, mul_inv_cancel, map_one]
    rfl
  rw [hi] at hh
  exact hh.symm


lemma costaCompactJacobiContinuousOperator_averages :
    costaCompactJacobiContinuousOperator.comp costaCompactC2ArticleAverage =
      costaCompactC0ArticleAverage.comp costaCompactJacobiContinuousOperator :=
  finiteRepresentationAverage_intertwines costaCompactArticleSignedRepresentation
    costaCompactArticleSignedContinuousRepresentation costaCompactJacobiContinuousOperator
    costaCompactJacobiContinuousOperator_intertwines


lemma costaCompactC0ArticleAverage_equivariant (u : C(CostaParameterTorus, ℝ)) :
    ∀ e : costaArticleSymmetryGroup, ∀ q,
      costaCompactC0ArticleAverage u (costaArticleFullTorusAction e q) =
        costaArticleCharacter e * costaCompactC0ArticleAverage u q := by
  intro e q
  have h := finiteRepresentationAverage_invariant costaCompactArticleSignedContinuousRepresentation u e
  have hh := congrArg (fun v : C(CostaParameterTorus, ℝ) ↦ v (costaArticleFullTorusAction e q)) h
  change costaArticleCharacter e * costaCompactC0ArticleAverage u
    (costaArticleFullTorusAction e⁻¹ (costaArticleFullTorusAction e q)) =
      costaCompactC0ArticleAverage u (costaArticleFullTorusAction e q) at hh
  have hi : costaArticleFullTorusAction e⁻¹ (costaArticleFullTorusAction e q) = q := by
    change (costaArticleFullTorusAction e⁻¹ * costaArticleFullTorusAction e) q = q
    rw [← map_mul, inv_mul_cancel, map_one]
    rfl
  rw [hi] at hh
  exact hh.symm

end SteklovLean.Costa
