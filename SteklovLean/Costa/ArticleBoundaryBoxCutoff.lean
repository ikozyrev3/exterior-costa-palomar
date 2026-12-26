module

public import SteklovLean.Costa.ArticleCompletedBoundaryChartReflection

@[expose] public section

/-! A genuine smooth cutoff for nested Costa boundary half-boxes. -/

noncomputable section

open Set
open MeasureTheory
open SteklovLean.HalfSpaceW22Extension
open scoped ContDiff Topology ENNReal NNReal

namespace SteklovLean.Costa

theorem costaBoundaryChartToUpperPlane_apply_zero (ε : ℝ)
    (y : ℝ × ℝ) : costaBoundaryChartToUpperPlane ε y 0 = y.1 - ε := by
  simp [costaBoundaryChartToUpperPlane,
    SteklovLean.AffineHaarWeakTransport.affine_apply,
    ContinuousLinearEquiv.finTwoArrow_symm_apply, sub_eq_add_neg]

theorem costaBoundaryChartToUpperPlane_apply_one (ε : ℝ)
    (y : ℝ × ℝ) : costaBoundaryChartToUpperPlane ε y 1 = y.2 := by
  simp [costaBoundaryChartToUpperPlane,
    SteklovLean.AffineHaarWeakTransport.affine_apply,
    ContinuousLinearEquiv.finTwoArrow_symm_apply]

theorem costaBoundaryPlane_norm_le_of_coordinates
    (x : CoordinatePlane) (R : ℝ) (hR : 0 ≤ R)
    (h0 : ‖x 0‖ ≤ R) (h1 : ‖x 1‖ ≤ R) : ‖x‖ ≤ R := by
  exact (pi_norm_le_iff_of_nonneg (x := x) (r := R) hR).2 (by
    intro i
    fin_cases i
    · exact h0
    · exact h1)

theorem costaShiftedBoundaryBox_mono
    (ε r R : ℝ) (hrR : r ≤ R) :
    costaBoundaryChartToUpperPlane ε '' costaBoundaryCoordinateBox ε r ⊆
      costaBoundaryChartToUpperPlane ε '' costaBoundaryCoordinateBox ε R := by
  rintro x ⟨y, hy, rfl⟩
  refine ⟨y, ?_, rfl⟩
  rw [costaBoundaryCoordinateBox] at hy ⊢
  rcases hy with ⟨⟨hy₁, hy₂⟩, ⟨hy₃, hy₄⟩⟩
  constructor
  · constructor <;> linarith
  · constructor <;> linarith

/-- Restriction from a larger shifted Costa half-box to a smaller one. -/
noncomputable def costaBoundaryBoxLpRestriction
    (ε r R : ℝ) (hrR : r ≤ R) :
    Lp ℝ 2 ((volume : Measure CoordinatePlane).restrict
      (costaBoundaryChartToUpperPlane ε '' costaBoundaryCoordinateBox ε R)) →L[ℝ]
    Lp ℝ 2 ((volume : Measure CoordinatePlane).restrict
      (costaBoundaryChartToUpperPlane ε '' costaBoundaryCoordinateBox ε r)) :=
  LpMeasureRestriction.continuous (𝕜 := ℝ) (E := ℝ) (p := 2)
    (Measure.restrict_mono_set (volume : Measure CoordinatePlane)
      (costaShiftedBoundaryBox_mono ε r R hrR))

/-- A smooth compactly supported function on the shifted coordinate plane
which is one on the actual smaller Costa half-box. Its support, restricted to
the open upper half-plane, lies in the actual larger half-box. The ratio
`R > 2r` is exactly the geometric room required for both assertions. -/
theorem costa_exists_boundaryBox_cutoff
    (ε r R : ℝ) (hr : 0 < r) (hroom : 2 * r < R) :
    ∃ ψ : CoordinatePlane → ℝ,
      ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧
      (∀ x ∈ costaBoundaryChartToUpperPlane ε '' costaBoundaryCoordinateBox ε r,
        ψ x = 1) ∧
      tsupport ψ ∩ openUpperHalfPlane ⊆
        costaBoundaryChartToUpperPlane ε '' costaBoundaryCoordinateBox ε R := by
  classical
  let T := costaBoundaryChartToUpperPlane ε
  let center : CoordinatePlane := T (ε + r / 2, 0)
  let b : ContDiffBump center :=
    ⟨6 * r / 5, 3 * r / 2, by positivity,
      by have := hr; nlinarith⟩
  let ψ : CoordinatePlane → ℝ := b
  have hψ : ContDiff ℝ ∞ ψ := b.contDiff
  have hψc : HasCompactSupport ψ := b.hasCompactSupport
  have hcenter0 : center 0 = r / 2 := by
    simp [center, T, costaBoundaryChartToUpperPlane_apply_zero]
  have hcenter1 : center 1 = 0 := by
    simp [center, T, costaBoundaryChartToUpperPlane_apply_one]
  have htsupport : tsupport ψ = Metric.closedBall center (3 * r / 2) := by
    simp [ψ, b, ContDiffBump.tsupport_eq]
  refine ⟨ψ, hψ, hψc, ?_, ?_⟩
  · intro x hx
    rcases hx with ⟨y, hy, rfl⟩
    have hy0 : ‖(T y) 0 - center 0‖ ≤ r / 2 := by
      rw [hcenter0, costaBoundaryChartToUpperPlane_apply_zero]
      rw [costaBoundaryCoordinateBox] at hy
      have hylo := hy.1.1
      have hyhi := hy.1.2
      rw [Real.norm_eq_abs]
      rw [abs_le]
      constructor <;> linarith
    have hy1 : ‖(T y) 1 - center 1‖ ≤ r := by
      rw [hcenter1, costaBoundaryChartToUpperPlane_apply_one]
      rw [costaBoundaryCoordinateBox] at hy
      have hylo := hy.2.1
      have hyhi := hy.2.2
      rw [Real.norm_eq_abs, abs_le]
      constructor <;> linarith
    have hnorm : dist (T y) center ≤ r := by
      apply costaBoundaryPlane_norm_le_of_coordinates (T y - center) r hr.le
      · simpa [Pi.sub_apply] using hy0.trans (by linarith)
      · simpa [Pi.sub_apply] using hy1
    have hclosed : T y ∈ Metric.closedBall center b.rIn := by
      rw [Metric.mem_closedBall, dist_comm]
      simpa [dist_comm] using hnorm.trans (by dsimp [b]; nlinarith)
    exact b.one_of_mem_closedBall hclosed
  · intro x hx
    have hclosed : x ∈ Metric.closedBall center (3 * r / 2) := by
      rw [← htsupport]
      exact hx.1
    have hdist : ‖x - center‖ ≤ 3 * r / 2 := by
      simpa [Metric.mem_closedBall, dist_eq_norm] using hclosed
    have hcoord0 : ‖x 0 - center 0‖ ≤ 3 * r / 2 := by
      exact (norm_le_pi_norm (f := x - center) 0).trans hdist
    have hcoord1 : ‖x 1 - center 1‖ ≤ 3 * r / 2 := by
      exact (norm_le_pi_norm (f := x - center) 1).trans hdist
    have hcoord0' : |x 0 - r / 2| ≤ 3 * r / 2 := by
      simpa [hcenter0, Real.norm_eq_abs] using hcoord0
    have hcoord1' : |x 1| ≤ 3 * r / 2 := by
      simpa [hcenter1, Real.norm_eq_abs] using hcoord1
    let y := T.symm x
    have hxy : T y = x := T.apply_symm_apply x
    have hy0 : y.1 - ε = x 0 := by
      rw [← hxy]
      exact costaBoundaryChartToUpperPlane_apply_zero ε y
    have hy1 : y.2 = x 1 := by
      rw [← hxy]
      exact (costaBoundaryChartToUpperPlane_apply_one ε y).symm
    have hxupper : 0 < x 0 := hx.2
    have hx0upper : x 0 < R := by
      have hle : x 0 ≤ 2 * r := by
        rw [abs_le] at hcoord0'
        linarith [hcoord0'.2]
      linarith
    have hx1lower : -R < x 1 := by
      rw [abs_le] at hcoord1'
      linarith
    have hx1upper : x 1 < R := by
      rw [abs_le] at hcoord1'
      linarith
    have hybox : y ∈ costaBoundaryCoordinateBox ε R := by
      rw [costaBoundaryCoordinateBox]
      constructor
      · change ε < y.1 ∧ y.1 < ε + R
        constructor <;> linarith [hy0]
      · rw [hy1]
        exact ⟨hx1lower, hx1upper⟩
    exact ⟨y, hybox, hxy⟩

/-- The completed value itself is totally bounded on a smaller actual Costa
boundary half-box. The compactly supported cutoff is constructed from the
gap to a larger chart box, then removed by restriction to the region where it
is identically one. -/
theorem costaCompletedBoundaryChart_value_isCompactOperator_on_smallerBox
    (hHM : HoffmanMeeks1985CostaEmbeddedness)
    (ε : ℝ) (hε : 0 < ε)
    (ha : ε < costaBoundaryAtlasRadius hHM)
    (hn : ε < costaBoundaryNormalRadius hHM) (α : ℝ≥0)
    (r R : ℝ) (hr : 0 < r) (hroom : 2 * r < R)
    (d : OpenPartialHomeomorph CostaParameterTorus (ℝ × ℝ))
    (V : Set (ℝ × ℝ)) (ψchart : (ℝ × ℝ) → ℂ)
    (c j₀ : ℝ) (hc : 0 < c) (hj₀ : 0 < j₀)
    (hboxV : costaBoundaryCoordinateBox ε R ⊆ V)
    (hclosureV : closure (costaBoundaryCoordinateBox ε R) ⊆ V)
    (hVopen : IsOpen V) (hVtarget : V ⊆ d.target)
    (hψchart : ContDiffOn ℝ (⊤ : ℕ∞) ψchart V)
    (hprojection : ∀ y ∈ V,
      costaTorusProjection (ψchart y) = d.symm y)
    (hbilip : ∀ y ∈ costaBoundaryCoordinateBox ε R,
      ∀ z ∈ costaBoundaryCoordinateBox ε R,
        (c / 2) * ‖y - z‖ ≤ ‖ψchart y - ψchart z‖)
    (hψball : Set.MapsTo ψchart (costaBoundaryCoordinateBox ε R)
      (Metric.ball (ψchart (ε, 0)) (1 / 4 : ℝ)))
    (hjac : ∀ y ∈ costaBoundaryCoordinateBox ε R,
      j₀ ≤ |(fderiv ℝ
        (ψchart ∘ (Complex.equivRealProdCLM : ℂ →L[ℝ] ℝ × ℝ))
        (Complex.equivRealProdCLM.symm y)).det|)
    (hchartDomain : d.symm '' costaBoundaryCoordinateBox ε R ⊆
      costaPhysicalHoleDomain ε)
    (q₀ : CostaParameterTorus) (hq₀ : q₀ ∈ costaPhysicalHoleDomain ε) :
    ∃ S : costaArticlePhysicalHoleEnergyCompletion hHM ε hε ha hn α →L[ℝ]
        Lp ℝ 2 ((volume : Measure CoordinatePlane).restrict
          (costaBoundaryChartToUpperPlane ε '' costaBoundaryCoordinateBox ε r)),
      IsCompactOperator (S : costaArticlePhysicalHoleEnergyCompletion hHM ε hε ha hn α →
        Lp ℝ 2 ((volume : Measure CoordinatePlane).restrict
          (costaBoundaryChartToUpperPlane ε '' costaBoundaryCoordinateBox ε r))) ∧
      ∀ U₀, (S U₀ : CoordinatePlane → ℝ) =ᵐ[
          (volume : Measure CoordinatePlane).restrict
            (costaBoundaryChartToUpperPlane ε '' costaBoundaryCoordinateBox ε r)]
        fun x ↦
          ((costaArticlePhysicalHoleCompletedBoundaryChartJetL2_operator
            hHM ε hε ha hn α R (by linarith) d V ψchart c j₀ hc hj₀ hboxV
            hclosureV hVopen hVtarget hψchart hprojection hbilip hψball hjac
            hchartDomain q₀ hq₀ U₀).1 : (ℝ × ℝ) → ℝ)
              ((costaBoundaryChartToUpperPlane ε).symm x) := by
  classical
  obtain ⟨ψ, hψ, hψc, hone, hψsupport⟩ :=
    costa_exists_boundaryBox_cutoff ε r R hr hroom
  have hboxR : 0 < R := by linarith
  obtain ⟨T, hTB, hrep⟩ := costaCompletedBoundaryChart_cutoffValue_totallyBounded_on_actualBox
    hHM ε hε ha hn α R hboxR d V ψchart c j₀ hc hj₀ hboxV hclosureV
    hVopen hVtarget hψchart hprojection hbilip hψball hjac hchartDomain
    q₀ hq₀ ψ hψ hψc hψsupport
  let A : Set CoordinatePlane :=
    costaBoundaryChartToUpperPlane ε '' costaBoundaryCoordinateBox ε r
  let B : Set CoordinatePlane :=
    costaBoundaryChartToUpperPlane ε '' costaBoundaryCoordinateBox ε R
  let μA := (volume : Measure CoordinatePlane).restrict A
  let μB := (volume : Measure CoordinatePlane).restrict B
  have hrR : r ≤ R := le_of_lt (by linarith)
  have hAB : A ⊆ B := costaShiftedBoundaryBox_mono ε r R hrR
  have hμAB : μA ≤ μB := Measure.restrict_mono_set
    (volume : Measure CoordinatePlane) hAB
  let Q : Lp ℝ 2 μB →L[ℝ] Lp ℝ 2 μA :=
    costaBoundaryBoxLpRestriction ε r R hrR
  let S : costaArticlePhysicalHoleEnergyCompletion hHM ε hε ha hn α →L[ℝ]
      Lp ℝ 2 μA :=
    Q.comp ((costaReflectedComplexL2ToShiftedBox ε R).comp
      (((GlobalH1FrequencyMeasure.toSpatialL2
        HalfSpaceFiniteReflectionSobolev.EuclideanPlane).restrictScalars ℝ).comp T))
  have hL : LipschitzWith ‖Q‖₊ Q :=
    ContinuousLinearMap.lipschitzWith_of_opNorm_le
      (f := Q) (K := ‖Q‖₊) (by simp)
  refine ⟨S, ?_, ?_⟩
  · have hTB' := hTB.image hL.uniformContinuous
    have himage : S '' Metric.closedBall
        (0 : costaArticlePhysicalHoleEnergyCompletion hHM ε hε ha hn α) 1 =
      Q '' ((fun U₀ ↦ costaReflectedComplexL2ToShiftedBox ε R
        (GlobalH1FrequencyMeasure.toSpatialL2
          HalfSpaceFiniteReflectionSobolev.EuclideanPlane (T U₀))) ''
            Metric.closedBall
              (0 : costaArticlePhysicalHoleEnergyCompletion hHM ε hε ha hn α) 1) := by
      ext f
      constructor
      · rintro ⟨U₀, hU₀, rfl⟩
        exact ⟨costaReflectedComplexL2ToShiftedBox ε R
          (GlobalH1FrequencyMeasure.toSpatialL2
            HalfSpaceFiniteReflectionSobolev.EuclideanPlane (T U₀)),
          ⟨U₀, hU₀, rfl⟩, rfl⟩
      · rintro ⟨g, ⟨U₀, hU₀, rfl⟩, rfl⟩
        exact ⟨U₀, hU₀, rfl⟩
    have hTBS : TotallyBounded (S '' Metric.closedBall
        (0 : costaArticlePhysicalHoleEnergyCompletion hHM ε hε ha hn α) 1) := by
      exact himage ▸ hTB'
    exact (isCompactOperator_iff_isCompact_closure_image_closedBall
      (S : costaArticlePhysicalHoleEnergyCompletion hHM ε hε ha hn α →ₗ[ℝ]
        Lp ℝ 2 μA) one_pos).2
          (hTBS.closure.isCompact_of_isClosed isClosed_closure)
  · intro U₀
    have hrestrict := LpMeasureRestriction.continuous_coe_ae
      (𝕜 := ℝ) (E := ℝ) (p := 2) hμAB
      (costaReflectedComplexL2ToShiftedBox ε R
        (GlobalH1FrequencyMeasure.toSpatialL2
          HalfSpaceFiniteReflectionSobolev.EuclideanPlane (T U₀)))
    have hrestrictQ :
        (Q (costaReflectedComplexL2ToShiftedBox ε R
          (GlobalH1FrequencyMeasure.toSpatialL2
            HalfSpaceFiniteReflectionSobolev.EuclideanPlane (T U₀))) :
            CoordinatePlane → ℝ) =ᵐ[μA]
          (costaReflectedComplexL2ToShiftedBox ε R
            (GlobalH1FrequencyMeasure.toSpatialL2
              HalfSpaceFiniteReflectionSobolev.EuclideanPlane (T U₀)) :
            CoordinatePlane → ℝ) := by
      change (LpMeasureRestriction.continuous (𝕜 := ℝ) (E := ℝ) (p := 2)
        hμAB (costaReflectedComplexL2ToShiftedBox ε R
          (GlobalH1FrequencyMeasure.toSpatialL2
            HalfSpaceFiniteReflectionSobolev.EuclideanPlane (T U₀)) :
          Lp ℝ 2 μB) : CoordinatePlane → ℝ) =ᵐ[μA] _
      exact hrestrict
    have hrepA := (hrep U₀).filter_mono (ae_mono hμAB)
    have hAeA : ∀ᵐ x ∂μA, x ∈ A := ae_restrict_mem (by
      have hAopen : IsOpen A := by
        dsimp [A]
        exact (costaBoundaryChartToUpperPlane ε).isOpenMap _
          (costaBoundaryCoordinateBox_isOpen ε r)
      exact hAopen.measurableSet)
    change (Q (costaReflectedComplexL2ToShiftedBox ε R
      (GlobalH1FrequencyMeasure.toSpatialL2
        HalfSpaceFiniteReflectionSobolev.EuclideanPlane (T U₀))) :
          CoordinatePlane → ℝ) =ᵐ[μA] _
    filter_upwards [hrestrictQ, hrepA, hAeA] with x hxQ hxrep hxA
    rw [hxQ, hxrep]
    have hcut : ψ x = 1 := hone x hxA
    rw [hcut, one_mul]


end SteklovLean.Costa
