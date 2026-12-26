module

public import SteklovLean.Costa.PlanarKreinLimitClassification
public import SteklovLean.Costa.RescaledWeightScalePuncturedLimit

@[expose] public section

/-! The actual independent-scale diagonal supplies every hypothesis of the
article's punctured-plane harmonic growth and symmetry classifier. -/
noncomputable section

namespace SteklovLean.Costa

open Filter InnerProductSpace Laplacian
open Complex
open scoped Topology ComplexConjugate
open scoped NNReal BoundedContinuousFunction Laplacian

/-- Harmonicity, two-sided linear growth, and the actual Costa article action
force the glued punctured-plane value to vanish. The origin is filled by zero,
as required for the article's global planar classification. -/
theorem costaWeightScalePuncturedLimitValue_eq_zero_of_diagonal_data
    (L : ∀ i, CostaRescaledAnnulus
      (costaRescaledPuncturedAnnulusInner i)
      (costaRescaledPuncturedAnnulusOuter i) →ᵇ CostaWeightScaleJet)
    (hharmonic : HarmonicOnNhd
      (fun z : ℂ => if hz : z ≠ 0 then
        costaWeightScalePuncturedLimitValue L ⟨z, hz⟩ else 0)
      ({0}ᶜ : Set ℂ))
    (hgrowth : ∀ z : {z : ℂ // z ≠ 0},
      |costaWeightScalePuncturedLimitValue L z| ≤ (3 / 2 : ℝ) * ‖z.1‖)
    (haction : ∀ e (z : {z : ℂ // z ≠ 0}),
      costaWeightScalePuncturedLimitValue L
        ⟨costaPhysicalHolePlaneIsometry e z.1, by
          intro hz
          apply z.2
          apply (costaPhysicalHolePlaneIsometry e).injective
          simpa using hz⟩ =
      costaArticleCharacter e * costaWeightScalePuncturedLimitValue L z) :
    ∀ z : {z : ℂ // z ≠ 0}, costaWeightScalePuncturedLimitValue L z = 0 := by
  let f : ℂ → ℝ := fun z =>
    if hz : z ≠ 0 then costaWeightScalePuncturedLimitValue L ⟨z, hz⟩ else 0
  have hf : HarmonicOnNhd f ({0}ᶜ : Set ℂ) := by
    simpa [f] using hharmonic
  have hbound : ∀ z, |f z| ≤ (3 / 2 : ℝ) * ‖z‖ := by
    intro z
    by_cases hz : z = 0
    · subst z
      simp [f]
    · simpa [f, hz] using hgrowth ⟨z, hz⟩
  have hglobalAction : ∀ e z,
      f (costaPhysicalHolePlaneIsometry e z) =
        costaArticleCharacter e * f z := by
    intro e z
    by_cases hz : z = 0
    · subst z
      simp [f]
    · have hAz : costaPhysicalHolePlaneIsometry e z ≠ 0 := by
        intro hzero
        apply hz
        apply (costaPhysicalHolePlaneIsometry e).injective
        simpa using hzero
      have h := haction e ⟨z, hz⟩
      simpa [f, hz, hAz] using h
  let eConj : costaArticleSymmetryGroup := costaArticleDihedralEquiv (.sr 0)
  let eDiag : costaArticleSymmetryGroup := costaArticleDihedralEquiv (.sr 3)
  have hmapConj (z : ℂ) : costaPhysicalHolePlaneIsometry eConj z = conj z := by
    have he : costaArticleDihedralEquiv.symm eConj = .sr 0 := by simp [eConj]
    rw [costaPhysicalHolePlaneIsometry_apply, he]
    simp [costaPlaneDihedralMap]
  have hmapDiag (z : ℂ) : costaPhysicalHolePlaneIsometry eDiag z = I * conj z := by
    have he : costaArticleDihedralEquiv.symm eDiag = .sr 3 := by simp [eDiag]
    rw [costaPhysicalHolePlaneIsometry_apply, he]
    change conj (I ^ (3 : ZMod 4).val * z) = I * conj z
    have hi : (3 : ZMod 4).val = 3 := rfl
    rw [hi]
    calc
      conj (I ^ 3 * z) = conj ((-I) * z) := by norm_num
      _ = conj (-I) * conj z := map_mul _ _ _
      _ = I * conj z := by simp
  have hcharConj : costaArticleCharacter eConj = 1 := by
    have hchar (e : costaArticleSymmetryGroup) :
        costaDihedralCharacter (costaArticleDihedralEquiv.symm e) =
          costaArticleCharacter e := by
      unfold costaDihedralCharacter costaArticleCharacter
      rw [costaArticleDihedralEquiv_symm_rep]
    calc
      costaArticleCharacter eConj =
          costaDihedralCharacter (costaArticleDihedralEquiv.symm eConj) :=
        (hchar eConj).symm
      _ = costaDihedralCharacter (.sr 0) := by simp [eConj]
      _ = 1 := costaDihedralCharacter_named_generators.2.1
  have hcharDiag : costaArticleCharacter eDiag = -1 := by
    have hchar (e : costaArticleSymmetryGroup) :
        costaDihedralCharacter (costaArticleDihedralEquiv.symm e) =
          costaArticleCharacter e := by
      unfold costaDihedralCharacter costaArticleCharacter
      rw [costaArticleDihedralEquiv_symm_rep]
    calc
      costaArticleCharacter eDiag =
          costaDihedralCharacter (costaArticleDihedralEquiv.symm eDiag) :=
        (hchar eDiag).symm
      _ = costaDihedralCharacter (.sr 3) := by simp [eDiag]
      _ = -1 := costaDihedralCharacter_named_generators.2.2
  have hconj : ∀ z, f (conj z) = f z := by
    intro z
    have h := hglobalAction eConj z
    simpa only [hmapConj, hcharConj, one_mul] using h
  have hdiag : ∀ z, f (I * conj z) = -f z := by
    intro z
    have h := hglobalAction eDiag z
    simpa only [hmapDiag, hcharDiag, neg_one_mul] using h
  have hzero := planar_harmonic_zero_of_two_sided_linear_growth_and_global_symmetry
    hf hbound hconj hdiag
  intro z
  have hz : z.1 ≠ 0 := z.2
  simpa [f, hz] using hzero z.1

/-- The actual normalized Costa sources produce one classified
punctured-plane diagonal. Its scale separation, moving-domain inclusion,
unit source norm, weighted Jacobi residual, and article equivariance are
explicit inputs; all ring identifications and limits are returned. -/
theorem costaWeightScalePuncturedJet_exists_classified_diagonal
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (α : ℝ≥0)
    (hα : 0 < (α : ℝ)) (hαle : α ≤ 1)
    (ε scale : ℕ → ℝ) (hε : ∀ n, 0 < ε n) (hscalePos : ∀ n, 0 < scale n)
    (hερ : ∀ n, ε n < costaWeightedSourceValueHolderRadius hHM)
    (hscale : Tendsto scale atTop (𝓝 0))
    (hratio : Tendsto (fun n => ε n / scale n) atTop (𝓝 0))
    (u : ∀ n, CostaPhysicalHoleWeightedSource hHM (ε n) (hε n) α)
    (hu : ∀ n, ‖u n‖ ≤ 1)
    (hequiv : ∀ n, u n ∈ costaPhysicalHoleArticleWeightedSource hHM
      (ε n) (hε n) α)
    (hY : Tendsto (fun n =>
      ‖costaWeightedHoleJacobi hHM (ε n) (hε n) (hερ n) α hαle (u n)‖)
      atTop (𝓝 0)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∃ F : ∀ i, ℕ → CostaRescaledAnnulus
        (costaRescaledPuncturedAnnulusInner i)
        (costaRescaledPuncturedAnnulusOuter i) →ᵇ CostaWeightScaleJet,
      ∃ L : ∀ i, CostaRescaledAnnulus
        (costaRescaledPuncturedAnnulusInner i)
        (costaRescaledPuncturedAnnulusOuter i) →ᵇ CostaWeightScaleJet,
        (∀ i, Tendsto (fun n => F i (φ n)) atTop (𝓝 (L i))) ∧
        (∀ i, ∀ᶠ n in atTop, ∀ y : CostaRescaledAnnulus
          (costaRescaledPuncturedAnnulusInner i)
          (costaRescaledPuncturedAnnulusOuter i),
          F i (φ n) y = costaWeightScaleActualJetField hHM α
            (ε (φ n)) (hε (φ n)) (u (φ n)) (scale (φ n)) y.val) ∧
        (∀ i j (hij : i ≤ j) y,
          L i y = L j (costaRescaledAnnulusInclusion
            (costaRescaledPuncturedAnnulusInner_antitone hij)
            (costaRescaledPuncturedAnnulusOuter_monotone hij) y)) ∧
        HarmonicOnNhd
          (fun z : ℂ => if hz : z ≠ 0 then
            costaWeightScalePuncturedLimitValue L ⟨z, hz⟩ else 0)
          ({0}ᶜ : Set ℂ) ∧
        (∀ z : {z : ℂ // z ≠ 0},
          |costaWeightScalePuncturedLimitValue L z| ≤ (3 / 2 : ℝ) * ‖z.1‖) ∧
        (∀ e (z : {z : ℂ // z ≠ 0}),
          costaWeightScalePuncturedLimitValue L
            ⟨costaPhysicalHolePlaneIsometry e z.1, by
              intro hz
              apply z.2
              apply (costaPhysicalHolePlaneIsometry e).injective
              simpa using hz⟩ =
            costaArticleCharacter e * costaWeightScalePuncturedLimitValue L z) ∧
        (∀ z : {z : ℂ // z ≠ 0}, costaWeightScalePuncturedLimitValue L z = 0) := by
  obtain ⟨φ, hφ, F, L, hlim, hactual, hcompat, hharmonic, hgrowth, haction⟩ :=
    costaWeightScalePuncturedJet_exists_harmonic_diagonal hHM α hα hαle
      ε scale hε hscalePos hερ hscale hratio u hu hequiv hY
  refine ⟨φ, hφ, F, L, hlim, hactual, hcompat, hharmonic, hgrowth, haction, ?_⟩
  exact costaWeightScalePuncturedLimitValue_eq_zero_of_diagonal_data
    L hharmonic hgrowth haction

end SteklovLean.Costa
