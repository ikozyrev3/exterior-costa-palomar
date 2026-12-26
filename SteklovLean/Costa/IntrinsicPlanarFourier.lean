module

public import Mathlib.Analysis.Calculus.Deriv.Star
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.PSeries
public import SteklovLean.Costa.ScalarCoverSmoothness
public import SteklovLean.Costa.TorusGroupAction

@[expose] public section

/-! Conformal planar Fourier expansion of intrinsically C² equivariant scalars. -/
noncomputable section
namespace SteklovLean.Costa
open Complex Filter Manifold
open scoped Topology Manifold ContDiff ComplexConjugate

lemma costaScalarCoverReadout_conj (u : costaRegularTorusOpen → ℝ)
    (hu : ∀ q, u (costaPuncturedConj q) = u q)
    {z : ℂ} (hz : z ∈ costaRegularParameters) :
    costaScalarCoverReadout u (conj z) = costaScalarCoverReadout u z := by
  have hc := (costaRegularParameters_conj z).mpr hz
  simp only [costaScalarCoverReadout, dite_eq_left hz, dite_eq_left hc]
  convert hu ⟨costaTorusProjection z, (mem_costaRegularTorusDomain z).mpr hz⟩ using 1
  congr 1

lemma costaScalarCoverReadout_iota (u : costaRegularTorusOpen → ℝ)
    (hu : ∀ q, u (costaPuncturedIota q) = -u q)
    {z : ℂ} (hz : z ∈ costaRegularParameters) :
    costaScalarCoverReadout u (I * conj z) = -costaScalarCoverReadout u z := by
  have hc := (costaRegularParameters_I_mul (conj z)).mpr
    ((costaRegularParameters_conj z).mpr hz)
  simp only [costaScalarCoverReadout, dite_eq_left hz, dite_eq_left hc]
  convert hu ⟨costaTorusProjection z, (mem_costaRegularTorusDomain z).mpr hz⟩ using 1
  congr 1


/-- Scalar equivariance for the actual article group and its vertical character. -/
def IsCostaArticleEquivariantScalar (u : costaRegularTorusOpen → ℝ) : Prop :=
  ∀ e : costaArticleSymmetryGroup, ∀ q,
    u (costaArticleSourceAction e q) = costaArticleCharacter e * u q

lemma IsCostaArticleEquivariantScalar.dihedral {u : costaRegularTorusOpen → ℝ}
    (hu : IsCostaArticleEquivariantScalar u) (g : DihedralGroup 4)
    (q : costaRegularTorusOpen) :
    u (costaPuncturedDihedralMap g q) = costaDihedralCharacter g * u q := by
  have h := hu (costaArticleDihedralEquiv g) q
  change u (costaPuncturedDihedralMap
    (costaArticleDihedralEquiv.symm (costaArticleDihedralEquiv g)) q) = _ at h
  rw [costaArticleDihedralEquiv.symm_apply_apply] at h
  exact h

lemma IsCostaArticleEquivariantScalar.conj {u : costaRegularTorusOpen → ℝ}
    (hu : IsCostaArticleEquivariantScalar u) (q : costaRegularTorusOpen) :
    u (costaPuncturedConj q) = u q := by
  simpa [costaPuncturedDihedralMap, costaDihedralCharacter_sr] using hu.dihedral (.sr 0) q

lemma IsCostaArticleEquivariantScalar.quarterTurn {u : costaRegularTorusOpen → ℝ}
    (hu : IsCostaArticleEquivariantScalar u) (q : costaRegularTorusOpen) :
    u (costaPuncturedQuarterTurn q) = -u q := by
  have h := hu.dihedral (.r 1) q
  rw [costaDihedralCharacter_r] at h
  change u ((costaPuncturedQuarterTurn ^ 1) q) = (-1 : ℝ) ^ 1 * u q at h
  simpa using h

lemma IsCostaArticleEquivariantScalar.iota {u : costaRegularTorusOpen → ℝ}
    (hu : IsCostaArticleEquivariantScalar u) (q : costaRegularTorusOpen) :
    u (costaPuncturedIota q) = -u q := by
  have he : costaPuncturedIota q = costaPuncturedQuarterTurn (costaPuncturedConj q) := by
    apply Subtype.ext
    rfl
  rw [he, hu.quarterTurn, hu.conj]


end SteklovLean.Costa
