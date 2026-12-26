module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.AlgebraicTopology.SingularHomology.Basic
public import Mathlib.Analysis.Calculus.TaylorIntegral
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import SteklovLean.Costa.GlobalSmoothness
public import SteklovLean.Costa.TorusSymmetryDomains

@[expose] public section

/-! The actual quotient atlas is complex, and the article generators are
antiholomorphic in that atlas. No complex differentiability is ascribed
to conjugation itself. -/
noncomputable section
namespace SteklovLean.Costa
open Complex Set Filter Manifold
open scoped Topology Manifold ContDiff ComplexConjugate

lemma analyticAt_costa_torus_inverse_readout (a z : ℂ)
    (hz : costaTorusProjection z ∈ (isLocalHomeomorph_costaTorusProjection.localInverseAt a).source) :
    AnalyticAt ℂ (fun w => isLocalHomeomorph_costaTorusProjection.localInverseAt a
      (costaTorusProjection w)) z := by
  obtain ⟨l, hl⟩ := costa_torus_inverse_local_translation a z hz
  exact (show AnalyticAt ℂ (fun w : ℂ => w + (l : ℂ)) z by fun_prop).congr hl.symm


/-- Local analytic-chart criterion for holomorphic maps of the actual complex torus. -/
def IsCostaTorusHolomorphic (s : CostaParameterTorus → CostaParameterTorus) : Prop :=
  Continuous s ∧ ∀ q, AnalyticAt ℂ (fun z : ℂ => costaTorusChart (s q) (s ((costaTorusChart q).symm z)))
    (costaTorusChart q q)

/-- Standard antiholomorphic chart criterion: conjugating the source coordinate
makes the local representative holomorphic at the conjugated chart center. -/
def IsCostaTorusAntiholomorphic (s : CostaParameterTorus → CostaParameterTorus) : Prop :=
  Continuous s ∧ ∀ q, AnalyticAt ℂ (fun z : ℂ => costaTorusChart (s q) (s ((costaTorusChart q).symm (conj z))))
    (conj (costaTorusChart q q))

lemma isCostaTorusHolomorphic_of_affine_lift {s : CostaParameterTorus → CostaParameterTorus}
    (b c : ℂ) (hs : ∀ z : ℂ, s (z : CostaParameterTorus) = ((b * z + c : ℂ) : CostaParameterTorus)) :
    IsCostaTorusHolomorphic s := by
  constructor
  · apply (QuotientAddGroup.isQuotientMap_mk squareLattice.toAddSubgroup).continuous_iff.mpr
    change Continuous (fun z : ℂ => s (z : CostaParameterTorus))
    simp_rw [hs]
    exact QuotientAddGroup.continuous_mk.comp ((continuous_const.mul continuous_id).add continuous_const)
  · intro q
    let z₀ := Quotient.out q
    have hq : costaTorusProjection (b * z₀ + c) = s q := by
      simpa only [z₀, costaTorusProjection, Quotient.out_eq] using (hs (Quotient.out q)).symm
    have hz : costaTorusProjection (b * z₀ + c) ∈ (costaTorusChart (s q)).source := by
      rw [hq]
      exact mem_costaTorusChart_source (s q)
    have ha := analyticAt_costa_torus_inverse_readout (Quotient.out (s q)) (b * z₀ + c) hz
    have hb : AnalyticAt ℂ (fun z : ℂ => b * z + c) z₀ := by fun_prop
    have h := ha.comp (f := fun z : ℂ => b * z + c) (x := z₀) hb
    rw [costaTorusChart_apply]
    convert! h using 1
    funext z
    rw [costaTorusChart_symm]
    change costaTorusChart (s q) (s (z : CostaParameterTorus)) = _
    rw [hs]
    rfl

lemma isCostaTorusAntiholomorphic_of_affine_lift {s : CostaParameterTorus → CostaParameterTorus}
    (b c : ℂ) (hs : ∀ z : ℂ, s (z : CostaParameterTorus) = ((b * conj z + c : ℂ) : CostaParameterTorus)) :
    IsCostaTorusAntiholomorphic s := by
  constructor
  · apply (QuotientAddGroup.isQuotientMap_mk squareLattice.toAddSubgroup).continuous_iff.mpr
    change Continuous (fun z : ℂ => s (z : CostaParameterTorus))
    simp_rw [hs]
    exact QuotientAddGroup.continuous_mk.comp ((continuous_const.mul Complex.continuous_conj).add continuous_const)
  · intro q
    let z₀ := conj (Quotient.out q)
    have hq : costaTorusProjection (b * z₀ + c) = s q := by
      simpa only [z₀, costaTorusProjection, Quotient.out_eq] using (hs (Quotient.out q)).symm
    have hz : costaTorusProjection (b * z₀ + c) ∈ (costaTorusChart (s q)).source := by
      rw [hq]
      exact mem_costaTorusChart_source (s q)
    have ha := analyticAt_costa_torus_inverse_readout (Quotient.out (s q)) (b * z₀ + c) hz
    have hb : AnalyticAt ℂ (fun z : ℂ => b * z + c) z₀ := by fun_prop
    have h := ha.comp (f := fun z : ℂ => b * z + c) (x := z₀) hb
    rw [costaTorusChart_apply]
    convert! h using 1
    funext z
    rw [costaTorusChart_symm]
    change costaTorusChart (s q) (s ((conj z : ℂ) : CostaParameterTorus)) = _
    rw [hs, conj_conj]
    rfl

lemma isCostaTorusHolomorphic_quarterTurn : IsCostaTorusHolomorphic costaTorusQuarterTurn := by
  apply isCostaTorusHolomorphic_of_affine_lift I 0
  intro z
  simpa only [add_zero] using costaTorusQuarterTurn_coe z

lemma isCostaTorusAntiholomorphic_conj : IsCostaTorusAntiholomorphic costaTorusConj := by
  apply isCostaTorusAntiholomorphic_of_affine_lift 1 0
  intro z
  simpa only [one_mul, add_zero] using costaTorusConj_coe z


end SteklovLean.Costa
