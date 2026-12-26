module

public import SteklovLean.Costa.ArticleSourceWeakGradient
public import SteklovLean.WeakDeriv

@[expose] public section

/-! Source elements are C² on the physical lift, so their actual pullbacks to
Costa boundary coordinates have the classical (and hence weak) coordinate
derivatives. The source-to-completion passage is handled separately. -/

noncomputable section
set_option maxHeartbeats 1200000

namespace SteklovLean.Costa

open MeasureTheory Set
open SteklovLean.WeakDeriv
open scoped ContDiff NNReal Topology

/-- The literal boundary-coordinate pullback of one article energy source,
written through its genuine physical lift. -/
def costaArticlePhysicalHoleEnergySourceBoundaryChartValue
    (hHM : HoffmanMeeks1985CostaEmbeddedness)
    (ε : ℝ) (hε : 0 < ε)
    (ha : ε < costaBoundaryAtlasRadius hHM)
    (hn : ε < costaBoundaryNormalRadius hHM) (α : ℝ≥0)
    (u : costaArticlePhysicalHoleEnergySource hHM ε hε ha hn α)
    (ψ : (ℝ × ℝ) → ℂ) :
    (ℝ × ℝ) → ℝ :=
  costaArticlePhysicalHoleSourceLiftValue hHM ε hε ha hn α u ∘ ψ

/-- The inverse-chart lift maps the open half-box into the true physical
interior: its torus image is open and is contained in the closed carrier. -/
theorem costaBoundaryCoordinateBox_lift_mapsTo_interior
    (ε r : ℝ)
    (d : OpenPartialHomeomorph CostaParameterTorus (ℝ × ℝ))
    (V : Set (ℝ × ℝ)) (ψ : (ℝ × ℝ) → ℂ)
    (hboxV : costaBoundaryCoordinateBox ε r ⊆ V)
    (hVtarget : V ⊆ d.target)
    (hprojection : ∀ y ∈ V, costaTorusProjection (ψ y) = d.symm y)
    (hchartDomain : d.symm '' costaBoundaryCoordinateBox ε r ⊆
      costaPhysicalHoleDomain ε) :
    MapsTo ψ (costaBoundaryCoordinateBox ε r)
      (costaPhysicalHoleInteriorLift ε) := by
  let B := costaBoundaryCoordinateBox ε r
  let U := d.symm '' B
  have hBopen : IsOpen B := costaBoundaryCoordinateBox_isOpen ε r
  have hBtarget : B ⊆ d.target := hboxV.trans hVtarget
  have hUopen : IsOpen U := by
    exact d.isOpen_image_symm_of_subset_target hBopen hBtarget
  have hUint : U ⊆ interior (costaPhysicalHoleDomain ε) :=
    hUopen.subset_interior_iff.mpr hchartDomain
  intro y hy
  change costaTorusProjection (ψ y) ∈ interior (costaPhysicalHoleDomain ε)
  rw [hprojection y (hboxV hy)]
  exact hUint ⟨y, hy, rfl⟩

/-- The source pullback is C² on the actual open coordinate half-box. -/
theorem costaArticlePhysicalHoleEnergySourceBoundaryChartValue_contDiffOn
    (hHM : HoffmanMeeks1985CostaEmbeddedness)
    (ε : ℝ) (hε : 0 < ε)
    (ha : ε < costaBoundaryAtlasRadius hHM)
    (hn : ε < costaBoundaryNormalRadius hHM) (α : ℝ≥0)
    (r : ℝ) (_hr : 0 < r)
    (d : OpenPartialHomeomorph CostaParameterTorus (ℝ × ℝ))
    (V : Set (ℝ × ℝ)) (ψ : (ℝ × ℝ) → ℂ)
    (hboxV : costaBoundaryCoordinateBox ε r ⊆ V)
    (hVtarget : V ⊆ d.target)
    (hψ : ContDiffOn ℝ (⊤ : ℕ∞) ψ V)
    (hprojection : ∀ y ∈ V, costaTorusProjection (ψ y) = d.symm y)
    (hchartDomain : d.symm '' costaBoundaryCoordinateBox ε r ⊆
      costaPhysicalHoleDomain ε)
    (u : costaArticlePhysicalHoleEnergySource hHM ε hε ha hn α) :
    ContDiffOn ℝ 2
      (costaArticlePhysicalHoleEnergySourceBoundaryChartValue
        hHM ε hε ha hn α u ψ)
      (costaBoundaryCoordinateBox ε r) := by
  let B := costaBoundaryCoordinateBox ε r
  let S := costaPhysicalHoleInteriorLift ε
  have hsource : ContDiffOn ℝ 2
      (costaArticlePhysicalHoleSourceLiftValue hHM ε hε ha hn α u) S := by
    change ContDiffOn ℝ 2
      (openLiftReading S (costaPhysicalHoleInteriorReading ε)
        (costaPhysicalHoleWeightedSourceValue hHM ε hε α u.toSource)) S
    exact costaPhysicalHoleWeightedSource_contDiffOn hHM ε hε α u.toSource
  have hψB : ContDiffOn ℝ 2 ψ B :=
    (hψ.of_le (by norm_num)).mono hboxV
  have hmaps := costaBoundaryCoordinateBox_lift_mapsTo_interior ε r d V ψ
    hboxV hVtarget hprojection hchartDomain
  change ContDiffOn ℝ 2
    (costaArticlePhysicalHoleSourceLiftValue hHM ε hε ha hn α u ∘ ψ) B
  exact hsource.comp hψB hmaps

/-- The first coordinate derivative on the half-box is the article source
gradient evaluated on the differential of the genuine inverse-chart lift. -/
theorem costaArticlePhysicalHoleEnergySourceBoundaryChartValue_fderiv
    (hHM : HoffmanMeeks1985CostaEmbeddedness)
    (ε : ℝ) (hε : 0 < ε)
    (ha : ε < costaBoundaryAtlasRadius hHM)
    (hn : ε < costaBoundaryNormalRadius hHM) (α : ℝ≥0)
    (r : ℝ) (_hr : 0 < r)
    (d : OpenPartialHomeomorph CostaParameterTorus (ℝ × ℝ))
    (V : Set (ℝ × ℝ)) (ψ : (ℝ × ℝ) → ℂ)
    (hboxV : costaBoundaryCoordinateBox ε r ⊆ V)
    (hVtarget : V ⊆ d.target)
    (hψ : ContDiffOn ℝ (⊤ : ℕ∞) ψ V)
    (hprojection : ∀ y ∈ V, costaTorusProjection (ψ y) = d.symm y)
    (hchartDomain : d.symm '' costaBoundaryCoordinateBox ε r ⊆
      costaPhysicalHoleDomain ε)
    (u : costaArticlePhysicalHoleEnergySource hHM ε hε ha hn α)
    (y : ℝ × ℝ) (hy : y ∈ costaBoundaryCoordinateBox ε r)
    (v : ℝ × ℝ) :
    fderiv ℝ (costaArticlePhysicalHoleEnergySourceBoundaryChartValue
      hHM ε hε ha hn α u ψ) y v =
      costaArticlePhysicalHoleSourceLiftGradientDirection hHM ε hε ha hn α
        (fderiv ℝ ψ y v) u (ψ y) := by
  let B := costaBoundaryCoordinateBox ε r
  let S := costaPhysicalHoleInteriorLift ε
  have hsource : ContDiffOn ℝ 2
      (costaArticlePhysicalHoleSourceLiftValue hHM ε hε ha hn α u) S := by
    change ContDiffOn ℝ 2
      (openLiftReading S (costaPhysicalHoleInteriorReading ε)
        (costaPhysicalHoleWeightedSourceValue hHM ε hε α u.toSource)) S
    exact costaPhysicalHoleWeightedSource_contDiffOn hHM ε hε α u.toSource
  have hψB : ContDiffOn ℝ 2 ψ B :=
    (hψ.of_le (by norm_num)).mono hboxV
  have hmaps := costaBoundaryCoordinateBox_lift_mapsTo_interior ε r d V ψ
    hboxV hVtarget hprojection hchartDomain
  have hψy := hmaps hy
  have hfderiv := hsource.contDiffAt
    ((costaPhysicalHoleInteriorLift_isOpen ε).mem_nhds hψy)
  have hψderiv := hψB.contDiffAt
    ((costaBoundaryCoordinateBox_isOpen ε r).mem_nhds hy)
  have hchain : fderiv ℝ
      (costaArticlePhysicalHoleSourceLiftValue hHM ε hε ha hn α u ∘ ψ) y v =
      fderiv ℝ (costaArticlePhysicalHoleSourceLiftValue hHM ε hε ha hn α u)
        (ψ y) (fderiv ℝ ψ y v) := by
    rw [fderiv_comp y (hfderiv.differentiableAt (by norm_num))
      (hψderiv.differentiableAt (by norm_num))]
    rfl
  have hsourceDeriv :
      fderiv ℝ (costaArticlePhysicalHoleSourceLiftValue hHM ε hε ha hn α u)
        (ψ y) (fderiv ℝ ψ y v) =
      costaArticlePhysicalHoleSourceLiftGradientDirection hHM ε hε ha hn α
        (fderiv ℝ ψ y v) u (ψ y) := by
    change fderiv ℝ
        (openLiftReading S (costaPhysicalHoleInteriorReading ε)
          (localWeightedHolderScalarMultiplier (costaPhysicalHoleWeight hHM ε)
            u.toSource.val.1))
        (ψ y) (fderiv ℝ ψ y v) =
      openLiftReading S (costaPhysicalHoleInteriorReading ε)
        (costaPhysicalHoleJetDirection ε (fderiv ℝ ψ y v) u.toSource.val.2.1)
        (ψ y)
    rw [weightedOpenC2Graph_fderiv α (costaPhysicalHoleWeight hHM ε)
      (costaPhysicalHoleWeight_pos hHM ε hε) S (costaPhysicalHoleInteriorReading ε)
      u.toSource ⟨ψ y, hψy⟩]
    rw [openLiftReading_mem S (costaPhysicalHoleInteriorReading ε) _ ⟨ψ y, hψy⟩]
    rfl
  change fderiv ℝ
      (costaArticlePhysicalHoleSourceLiftValue hHM ε hε ha hn α u ∘ ψ) y v = _
  exact hchain.trans hsourceDeriv

/-- Every source pullback satisfies the genuine local weak derivative
identity on the actual open Costa half-box. The derivative slot is the
classical derivative just identified with the inverse-chart differential
of the physical gradient. -/
theorem costaArticlePhysicalHoleEnergySourceBoundaryChart_hasWeakGradient
    (hHM : HoffmanMeeks1985CostaEmbeddedness)
    (ε : ℝ) (hε : 0 < ε)
    (ha : ε < costaBoundaryAtlasRadius hHM)
    (hn : ε < costaBoundaryNormalRadius hHM) (α : ℝ≥0)
    (r : ℝ) (hr : 0 < r)
    (d : OpenPartialHomeomorph CostaParameterTorus (ℝ × ℝ))
    (V : Set (ℝ × ℝ)) (ψ : (ℝ × ℝ) → ℂ)
    (hboxV : costaBoundaryCoordinateBox ε r ⊆ V)
    (hVtarget : V ⊆ d.target)
    (hψ : ContDiffOn ℝ (⊤ : ℕ∞) ψ V)
    (hprojection : ∀ y ∈ V, costaTorusProjection (ψ y) = d.symm y)
    (hchartDomain : d.symm '' costaBoundaryCoordinateBox ε r ⊆
      costaPhysicalHoleDomain ε)
    (u : costaArticlePhysicalHoleEnergySource hHM ε hε ha hn α)
    (v : ℝ × ℝ) :
    HasWeakLineDerivAtOnLocallyL2 volume
      (costaArticlePhysicalHoleEnergySourceBoundaryChartValue
        hHM ε hε ha hn α u ψ)
      (fun y => fderiv ℝ
        (costaArticlePhysicalHoleEnergySourceBoundaryChartValue
          hHM ε hε ha hn α u ψ) y v)
      v (costaBoundaryCoordinateBox ε r) := by
  let B := costaBoundaryCoordinateBox ε r
  let f := costaArticlePhysicalHoleEnergySourceBoundaryChartValue
    hHM ε hε ha hn α u ψ
  have hBopen : IsOpen B := costaBoundaryCoordinateBox_isOpen ε r
  have hregular := costaArticlePhysicalHoleEnergySourceBoundaryChartValue_contDiffOn
    hHM ε hε ha hn α r hr d V ψ hboxV hVtarget hψ hprojection hchartDomain u
  have hfd : ∀ y ∈ B, DifferentiableAt ℝ f y := by
    intro y hy
    exact (hregular.contDiffAt (hBopen.mem_nhds hy)).differentiableAt (by norm_num)
  have hfc : ContinuousOn f B := hregular.continuousOn
  have hdfc : ContinuousOn (fun y => fderiv ℝ f y v) B :=
    (hregular.continuousOn_fderiv_of_isOpen hBopen (by norm_num)).clm_apply
      continuousOn_const
  have hweak : HasWeakLineDerivAtOn volume f
      (fun y => fderiv ℝ f y v) v B := by
    exact hasWeakLineDerivAtOn_of_differentiableOn hBopen v hfd hfc hdfc
  refine ⟨hweak, ?_⟩
  intro K hK hKB
  exact ⟨SecondOrderPre.memLp_restrict_compact_of_continuousOn
      (ν := (volume : Measure (ℝ × ℝ))) hK (hfc.mono hKB),
    SecondOrderPre.memLp_restrict_compact_of_continuousOn
      (ν := (volume : Measure (ℝ × ℝ))) hK (hdfc.mono hKB)⟩

end SteklovLean.Costa


