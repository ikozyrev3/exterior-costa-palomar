module

public import SteklovLean.Costa.ArticleLocalWeakGradient
public import SteklovLean.WeakJetSobolevH3
public import SteklovLean.WeakLocalCutoffGlobal

/-! Namespaces which are opened below and have no declaration in this slice. -/
namespace SteklovLean.AffineHaarWeakTransport
end SteklovLean.AffineHaarWeakTransport

@[expose] public section

/-! Compactly localized weak gradients give Fourier `H¹`, with an application
to the actual completed Costa energy field on each interior lift chart. -/

noncomputable section

open MeasureTheory Set TemperedDistribution
open scoped ContDiff LineDeriv NNReal Topology

namespace SteklovLean.Costa.ArticleLocalWeakSobolev

open SteklovLean.WeakDeriv
open SteklovLean.CompactWeakSchwartz
open SteklovLean.WeakJetSobolevH3
open SteklovLean.AffineHaarWeakTransport
open SteklovLean.Costa

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Local weak first derivatives with a compact smooth cutoff define the
Fourier/Bessel `H¹` distribution of the zero-extended cutoff field. -/
theorem localCutoff_memSobolev_one
    (b : OrthonormalBasis (Fin 2) ℝ E)
    {f : E → ℝ} {g : Fin 2 → E → ℝ} {U : Set E}
    (H : ∀ i, HasWeakLineDerivAtOnLocallyL2 volume f (g i) (b i) U)
    (ψ : E → ℝ) (hψ : ContDiff ℝ ∞ ψ)
    (hψc : HasCompactSupport ψ) (hψU : tsupport ψ ⊆ U) :
    ∃ hf : MemLp (ψ * f) 2 volume,
      MemSobolev 1 2 (complexDistribution hf) := by
  let f₀ : E → ℝ := fun x ↦ ψ x * f x
  let g₀ : Fin 2 → E → ℝ := fun i x ↦
    ψ x * g i x + f x * fderiv ℝ ψ x (b i)
  have hcut (i : Fin 2) := (H i).mul_smooth_global hψ hψc hψU
  have hf₀ : MemLp f₀ 2 volume := by
    simpa only [f₀] using (hcut 0).1
  have hg₀ (i : Fin 2) : MemLp (g₀ i) 2 volume := by
    simpa only [g₀] using (hcut i).2.1
  have hweak (i : Fin 2) :
      HasWeakLineDerivAt volume f₀ (g₀ i) (b i) := by
    simpa only [f₀, g₀] using (hcut i).2.2
  have hfd (i : Fin 2) : HasCompactSupport
      (fun x ↦ fderiv ℝ ψ x (b i)) :=
    EuclideanClosable.hasCompactSupport_fderiv_apply hψc (b i)
  have hfc : HasCompactSupport f₀ := by
    change HasCompactSupport (ψ * f)
    exact hψc.mul_right
  have hgc (i : Fin 2) : HasCompactSupport (g₀ i) := by
    change HasCompactSupport
      (fun x ↦ ψ x * g i x + f x * fderiv ℝ ψ x (b i))
    exact hψc.mul_right.add (hfd i).mul_left
  have hK : IsCompact
      (tsupport f₀ ∪ (tsupport (g₀ 0) ∪ tsupport (g₀ 1))) :=
    hfc.union ((hgc 0).union (hgc 1))
  have hzero : ∀ᵐ x ∂(volume : Measure E),
      x ∉ tsupport f₀ ∪ (tsupport (g₀ 0) ∪ tsupport (g₀ 1)) →
        f₀ x = 0 ∧ ∀ i, g₀ i x = 0 := by
    filter_upwards with x hx
    refine ⟨?_, ?_⟩
    · exact image_eq_zero_of_notMem_tsupport (fun h ↦ hx (Or.inl h))
    · intro i
      fin_cases i
      · exact image_eq_zero_of_notMem_tsupport (fun h ↦ hx (Or.inr (Or.inl h)))
      · exact image_eq_zero_of_notMem_tsupport (fun h ↦ hx (Or.inr (Or.inr h)))
  have hdist (i : Fin 2) :
      ∂_{b i} (complexDistribution hf₀) = complexDistribution (hg₀ i) := by
    exact lineDeriv_complexDistribution hf₀ (hg₀ i)
      hK (hzero.mono fun x hx hxK ↦ by
        rcases hx hxK with ⟨hxf, hxg⟩
        exact ⟨hxf, hxg i⟩) (hweak i)
  exact ⟨hf₀, memSobolev_one_of_lineDerivatives b hf₀ hg₀ hdist⟩

/-- The completed article-energy scalar has a genuine Fourier `H¹`
representative after any smooth compact cutoff supported inside a true
physical-hole lift chart. The chart carrier and measure are those of the
actual Costa interior; no boundary chart is asserted here. -/
theorem costaCompleted_localChart_cutoff_memSobolev_one
    (hHM : HoffmanMeeks1985CostaEmbeddedness)
    (ε : ℝ) (hε : 0 < ε)
    (hεatlas : ε < costaBoundaryAtlasRadius hHM)
    (hεnormal : ε < costaBoundaryNormalRadius hHM) (α : ℝ≥0)
    (c : ℂ)
    (U₀ : costaArticlePhysicalHoleEnergyCompletion hHM ε hε hεatlas hεnormal α)
    (ψ : ℂ → ℝ) (hψ : ContDiff ℝ ∞ ψ)
    (hψc : HasCompactSupport ψ)
    (hψU : tsupport ψ ⊆ costaPhysicalHoleLocalChartLiftDomain ε c) :
    ∃ hf : MemLp
      (ψ * costaPhysicalHoleInteriorChartCarrierPullback ε c
        (costaArticlePhysicalHoleCompletedValueL2
          hHM ε hε hεatlas hεnormal α U₀)) 2 volume,
      MemSobolev 1 2 (complexDistribution hf) := by
  let b := Complex.orthonormalBasisOneI
  let f : ℂ → ℝ := costaPhysicalHoleInteriorChartCarrierPullback ε c
    (costaArticlePhysicalHoleCompletedValueL2 hHM ε hε hεatlas hεnormal α U₀)
  let g : Fin 2 → ℂ → ℝ := fun i ↦
    costaPhysicalHoleInteriorChartCarrierPullback ε c
      (costaArticlePhysicalHoleCompletedGradientDirectionL2
        hHM ε hε hεatlas hεnormal α (b i) (b.norm_eq_one i) U₀)
  have hweak (i : Fin 2) :
      HasWeakLineDerivAtOnLocallyL2 volume f (g i) (b i)
        (costaPhysicalHoleLocalChartLiftDomain ε c) := by
    simpa only [f, g, b] using
      costaArticlePhysicalHoleCompleted_localChart_hasWeakGradientDirection
        hHM ε hε hεatlas hεnormal α c (b i) (b.norm_eq_one i) U₀
  simpa only [f] using
    localCutoff_memSobolev_one b hweak ψ hψ hψc hψU

end SteklovLean.Costa.ArticleLocalWeakSobolev

section AxiomCheck


end AxiomCheck
