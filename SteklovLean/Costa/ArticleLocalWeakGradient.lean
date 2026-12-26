module

public import SteklovLean.Costa.ArticleLocalChartMeasure
public import SteklovLean.Costa.ArticleQuotientWeakGradient
public import SteklovLean.WeakDeriv

@[expose] public section

/-! Transfer the completed quotient weak-gradient identity to true Euclidean
lift charts in the physical Costa interior. -/

noncomputable section
namespace SteklovLean.Costa

open MeasureTheory Set
open Filter
open scoped ContDiff Manifold NNReal Topology
set_option linter.style.haveILetI false

/-- A compactly supported periodization can be nonzero only over the quotient
image of the original support. -/
lemma costaTorusPeriodization_tsupport_subset_projection_image
    (f : ℂ → ℝ) (hf : HasCompactSupport f) :
    tsupport (costaTorusPeriodization f) ⊆ costaTorusProjection '' tsupport f := by
  let K := costaTorusProjection '' tsupport f
  have hK : IsCompact K := hf.isCompact.image isCoveringMap_costaTorusProjection.continuous
  have hsupp : {q | costaTorusPeriodization f q ≠ 0} ⊆ K := by
    intro q hq
    by_contra hqK
    induction q using Quotient.inductionOn with
    | _ z =>
      have hq' : costaTorusPeriodization f (costaTorusProjection z) ≠ 0 := hq
      rw [costaTorusPeriodization_coe] at hq'
      have hall : ∀ l : squareLattice, f (z + l) = 0 := by
        intro l
        by_contra hfl
        apply hqK
        exact ⟨z + l, subset_closure hfl, costaTorusProjection_add_period z l⟩
      have hzero : costaLatticePeriodization f z = 0 := by
        simp [costaLatticePeriodization, hall]
      exact hq' hzero
  calc
    tsupport (costaTorusPeriodization f) =
        closure {q | costaTorusPeriodization f q ≠ 0} := rfl
    _ ⊆ K := closure_minimal hsupp hK.isClosed

/-- A smooth quotient directional derivative is supported wherever its scalar
is supported. -/
lemma costaCompactScalarDirectionalDerivative_tsupport_subset
    (φ : C(CostaParameterTorus, ℝ))
    (v : ℂ) :
    tsupport (costaCompactScalarDirectionalDerivative (φ : CostaParameterTorus → ℝ) v) ⊆
      tsupport (φ : CostaParameterTorus → ℝ) := by
  have hcompact : IsCompact (tsupport (φ : CostaParameterTorus → ℝ)) :=
    isCompact_univ.of_isClosed_subset (isClosed_tsupport _) (subset_univ _)
  have hnonzero :
      {q | costaCompactScalarDirectionalDerivative (φ : CostaParameterTorus → ℝ) v q ≠ 0} ⊆
        tsupport (φ : CostaParameterTorus → ℝ) := by
    intro q hq
    let z := Quotient.out q
    have hzq : costaTorusProjection z = q := Quotient.out_eq q
    have hderiv :
        fderiv ℝ ((φ : CostaParameterTorus → ℝ) ∘ costaTorusProjection) z v ≠ 0 := by
      change costaCompactScalarDirectionalDerivative (φ : CostaParameterTorus → ℝ) v q ≠ 0 at hq
      rw [← hzq, costaCompactScalarDirectionalDerivative_lift] at hq
      exact hq
    have hzsupport : z ∈ tsupport
        (fderiv ℝ ((φ : CostaParameterTorus → ℝ) ∘ costaTorusProjection) · v) :=
      subset_closure hderiv
    have hzsource : z ∈ costaTorusProjection ⁻¹'
        tsupport (φ : CostaParameterTorus → ℝ) :=
      (tsupport_fderiv_apply_subset ℝ v).trans
        (tsupport_comp_subset_preimage _ isCoveringMap_costaTorusProjection.continuous)
        hzsupport
    change costaTorusProjection z ∈ tsupport (φ : CostaParameterTorus → ℝ) at hzsource
    simpa [hzq] using hzsource
  calc
    tsupport (costaCompactScalarDirectionalDerivative (φ : CostaParameterTorus → ℝ) v) =
        closure {q | costaCompactScalarDirectionalDerivative
          (φ : CostaParameterTorus → ℝ) v q ≠ 0} := rfl
    _ ⊆ tsupport (φ : CostaParameterTorus → ℝ) :=
      closure_minimal hnonzero hcompact.isClosed

/-- Inside a quarter-ball chart, periodization agrees with the original
compactly supported function. -/
lemma costaLatticePeriodization_eq_on_quarter_ball_of_support_subset
    (f : ℂ → ℝ) (c : ℂ) (hf : tsupport f ⊆ Metric.ball c (1 / 4 : ℝ))
    {z : ℂ} (hz : z ∈ Metric.ball c (1 / 4 : ℝ)) :
    costaLatticePeriodization f z = f z := by
  have hsum : (∑' l : squareLattice, f (z + l)) = f (z + (0 : squareLattice)) := by
    apply tsum_eq_single
    intro l hl
    have hnot : z + l ∉ tsupport f := by
      intro hmem
      have hmemBall := hf hmem
      have hproj : costaTorusProjection (z + l) = costaTorusProjection z := by
        simp [costaTorusProjection_add_period]
      have heq := costaTorusProjection_injOn_quarter_ball c hz hmemBall hproj.symm
      apply hl
      apply Subtype.ext
      calc
        (l : ℂ) = z + (l : ℂ) - z := by abel
        _ = z - z := by rw [heq.symm]
        _ = 0 := by ring
    exact image_eq_zero_of_notMem_tsupport hnot
  simpa [costaLatticePeriodization] using hsum

/-- Periodizing a smooth test supported inside a true lift chart gives a C²
torus test supported in the physical-hole interior, with the original value
and all directional derivatives on that lift chart. -/
theorem costaPhysicalHoleLocalChart_periodized_test
    (ε : ℝ) (c : ℂ) (ψ : ℂ → ℝ)
    (hψsmooth : ContDiff ℝ ∞ ψ) (hψcompact : HasCompactSupport ψ)
    (hψsupport : tsupport ψ ⊆ costaPhysicalHoleLocalChartLiftDomain ε c) :
    ∃ φ : C(CostaParameterTorus, ℝ),
      ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) 2 φ ∧
      tsupport (φ : CostaParameterTorus → ℝ) ⊆
        costaPhysicalHoleLocalChartTorusDomain ε c ∧
      ∀ z ∈ costaPhysicalHoleLocalChartLiftDomain ε c, ∀ v : ℂ,
        φ (costaTorusProjection z) = ψ z ∧
        costaCompactScalarDirectionalDerivative φ v (costaTorusProjection z) =
          fderiv ℝ ψ z v := by
  let p := costaTorusPeriodization ψ
  have hpcont : Continuous p := costaTorusPeriodization_continuous ψ hψcompact hψsmooth
  have hpcover : ContDiff ℝ 2 (p ∘ costaTorusProjection) := by
    have he : p ∘ costaTorusProjection = costaLatticePeriodization ψ :=
      funext (costaTorusPeriodization_coe ψ)
    rw [he]
    exact (costaLatticePeriodization_contDiff ψ hψcompact hψsmooth).of_le (by simp)
  let φ : C(CostaParameterTorus, ℝ) := ⟨p, hpcont⟩
  have hφsmooth : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) 2 φ :=
    costaTorus_C2_of_contDiff_cover p hpcont hpcover
  have hφsupport : tsupport (φ : CostaParameterTorus → ℝ) ⊆
      costaPhysicalHoleLocalChartTorusDomain ε c := by
    intro q hq
    have hqimage := costaTorusPeriodization_tsupport_subset_projection_image ψ hψcompact hq
    obtain ⟨z, hzsupport, rfl⟩ := hqimage
    have hzlocal := hψsupport hzsupport
    refine ⟨?_, ?_⟩
    · exact ⟨z, (hψsupport hzsupport).1, rfl⟩
    · exact (by simpa [costaPhysicalHoleInteriorLift] using hzlocal.2)
  refine ⟨φ, hφsmooth, hφsupport, ?_⟩
  intro z hz v
  have hzball : z ∈ Metric.ball c (1 / 4 : ℝ) := hz.1
  have hlocal : (p ∘ costaTorusProjection) =ᶠ[𝓝 z] ψ := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hzball] with w hw
    change costaTorusPeriodization ψ (costaTorusProjection w) = ψ w
    rw [costaTorusPeriodization_coe]
    exact costaLatticePeriodization_eq_on_quarter_ball_of_support_subset
      ψ c (fun x hx => (hψsupport hx).1) hw
  constructor
  · change costaTorusPeriodization ψ (costaTorusProjection z) = ψ z
    rw [costaTorusPeriodization_coe]
    exact costaLatticePeriodization_eq_on_quarter_ball_of_support_subset
      ψ c (fun x hx => (hψsupport hx).1) hzball
  · rw [costaCompactScalarDirectionalDerivative_lift]
    change fderiv ℝ (p ∘ costaTorusProjection) z v = fderiv ℝ ψ z v
    exact congrArg (fun L : ℂ →L[ℝ] ℝ => L v) hlocal.fderiv_eq

/-- The genuine lift-to-carrier reading is a measurable embedding on a
quarter-ball chart. This keeps the quotient identification injective on the
displayed geometric chart. -/
theorem costaPhysicalHoleInteriorChartReading_measurableEmbedding
    (ε : ℝ) (c : ℂ) :
    MeasurableEmbedding (costaPhysicalHoleInteriorChartReading ε c) := by
  let U := costaPhysicalHoleLocalChartLiftDomain ε c
  have hU : IsOpen U := by
    dsimp [U, costaPhysicalHoleLocalChartLiftDomain]
    exact Metric.isOpen_ball.inter (costaPhysicalHoleInteriorLift_isOpen ε)
  have hprojOpen : IsOpenMap costaTorusProjection := by
    change IsOpenMap (fun z : ℂ => (z : CostaParameterTorus))
    exact QuotientAddGroup.isOpenMap_coe
  have htorusOpen : IsOpenMap (fun z : U => costaTorusProjection z.val) := by
    exact hprojOpen.comp hU.isOpenMap_subtype_val
  have htorusContinuous : Continuous (fun z : U => costaTorusProjection z.val) :=
    isCoveringMap_costaTorusProjection.continuous.comp continuous_subtype_val
  have htorusInjective : Function.Injective (fun z : U => costaTorusProjection z.val) := by
    intro z w hzw
    apply Subtype.ext
    exact (costaTorusProjection_injOn_quarter_ball c z.property.1 w.property.1 hzw)
  have hreadingContinuous : Continuous (costaPhysicalHoleInteriorChartReading ε c) :=
    htorusContinuous.subtype_mk (fun z => by
      exact interior_subset (by
        simpa [U, costaPhysicalHoleLocalChartLiftDomain,
          costaPhysicalHoleInteriorLift] using z.property.2))
  have hreadingInjective : Function.Injective
      (costaPhysicalHoleInteriorChartReading ε c) := by
    intro z w hzw
    apply Subtype.ext
    exact costaTorusProjection_injOn_quarter_ball c z.property.1 w.property.1
      (congrArg Subtype.val hzw)
  have hreadingOpen : IsOpenMap (costaPhysicalHoleInteriorChartReading ε c) := by
    change IsOpenMap (fun z : U =>
      (⟨costaTorusProjection z.val, _⟩ : CostaPhysicalHoleCarrier ε))
    exact htorusOpen.subtype_mk (fun z => by
      exact interior_subset (by
        simpa [U, costaPhysicalHoleLocalChartLiftDomain,
          costaPhysicalHoleInteriorLift] using z.property.2))
  exact (Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap
    hreadingContinuous hreadingInjective hreadingOpen).measurableEmbedding

/-- The zero-extended chart pullback has exactly the L² norm of the carrier
class restricted to the chart image. -/
theorem costaPhysicalHoleInteriorChartCarrierPullback_eLpNorm_eq
    (ε : ℝ) (c : ℂ)
    (f : Lp ℝ 2 (costaPhysicalHoleFlatAreaMeasure ε)) :
    eLpNorm (costaPhysicalHoleInteriorChartCarrierPullback ε c f) 2
        (volume.restrict (costaPhysicalHoleLocalChartLiftDomain ε c)) =
      eLpNorm (fun q : CostaPhysicalHoleCarrier ε => f q) 2
        ((costaPhysicalHoleFlatAreaMeasure ε).restrict
          (costaPhysicalHoleLocalChartCarrierDomain ε c)) := by
  classical
  let U := costaPhysicalHoleLocalChartLiftDomain ε c
  let C := costaPhysicalHoleLocalChartCarrierDomain ε c
  have hU : MeasurableSet U := by
    dsimp [U, costaPhysicalHoleLocalChartLiftDomain]
    exact measurableSet_ball.inter
      (costaPhysicalHoleInteriorLift_isOpen ε).measurableSet
  have hsubtype : MeasurePreserving (fun z : U => z.val)
      (volume.comap (fun z : U => z.val)) (volume.restrict U) :=
    measurePreserving_subtype_coe hU
  have hread := costaPhysicalHoleInteriorChart_reading_measurePreserving ε c
  have hmem := costaPhysicalHoleInteriorChart_carrier_memLp_ambient_pullback ε c f
  have hfC : MemLp (fun q : CostaPhysicalHoleCarrier ε => f q) 2
      ((costaPhysicalHoleFlatAreaMeasure ε).restrict C) :=
    (Lp.memLp f).restrict C
  calc
    eLpNorm (costaPhysicalHoleInteriorChartCarrierPullback ε c f) 2
        (volume.restrict U) =
      eLpNorm (costaPhysicalHoleInteriorChartCarrierPullback ε c f ∘
        (fun z : U => z.val)) 2 (volume.comap (fun z : U => z.val)) :=
      (eLpNorm_comp_measurePreserving hmem.aestronglyMeasurable hsubtype).symm
    _ = eLpNorm (fun z : U => f (costaPhysicalHoleInteriorChartReading ε c z)) 2
          (volume.comap (fun z : U => z.val)) := by
      congr 1
      funext z
      simp [costaPhysicalHoleInteriorChartCarrierPullback, U,
        costaPhysicalHoleInteriorChartReading]
    _ = eLpNorm (fun q : CostaPhysicalHoleCarrier ε => f q) 2
          ((costaPhysicalHoleFlatAreaMeasure ε).restrict C) := by
      convert eLpNorm_comp_measurePreserving hfC.aestronglyMeasurable hread using 1
      congr 1


/-- The completed value and directional derivative satisfy the Euclidean
weak-gradient identity on each genuine physical-hole lift chart. The scalar
and derivative are the actual completed L² readings, pulled back through the
measure-preserving chart map. -/
theorem costaArticlePhysicalHoleCompleted_localChart_hasWeakGradientDirection
    (hHM : HoffmanMeeks1985CostaEmbeddedness)
    (ε : ℝ) (hε : 0 < ε)
    (ha : ε < costaBoundaryAtlasRadius hHM)
    (hn : ε < costaBoundaryNormalRadius hHM) (α : ℝ≥0)
    (c : ℂ) (v : ℂ) (hv : ‖v‖ = 1)
    (U₀ : costaArticlePhysicalHoleEnergyCompletion hHM ε hε ha hn α) :
    SteklovLean.WeakDeriv.HasWeakLineDerivAtOnLocallyL2 volume
      (costaPhysicalHoleInteriorChartCarrierPullback ε c
        (costaArticlePhysicalHoleCompletedValueL2 hHM ε hε ha hn α U₀))
      (costaPhysicalHoleInteriorChartCarrierPullback ε c
        (costaArticlePhysicalHoleCompletedGradientDirectionL2
          hHM ε hε ha hn α (v : ℂ) hv U₀))
      (v : ℂ) (costaPhysicalHoleLocalChartLiftDomain ε c) := by
  classical
  let U := costaPhysicalHoleLocalChartLiftDomain ε c
  let C := costaPhysicalHoleLocalChartCarrierDomain ε c
  let μ := costaPhysicalHoleFlatAreaMeasure ε
  let V := costaArticlePhysicalHoleCompletedValueL2 hHM ε hε ha hn α U₀
  let G := costaArticlePhysicalHoleCompletedGradientDirectionL2
    hHM ε hε ha hn α (v : ℂ) hv U₀
  let T := costaPhysicalHoleValueL2 ε
  letI : IsFiniteMeasure μ := costaPhysicalHoleFlatAreaMeasure_isFinite ε
  change SteklovLean.WeakDeriv.HasWeakLineDerivAtOnLocallyL2 volume
    (costaPhysicalHoleInteriorChartCarrierPullback ε c V)
    (costaPhysicalHoleInteriorChartCarrierPullback ε c G)
    (v : ℂ) U
  refine ⟨?_, ?_⟩
  · intro ψ hψsmooth hψcompact hψsupport
    obtain ⟨φ, hφsmooth, hφsupport, hφlocal⟩ :=
      costaPhysicalHoleLocalChart_periodized_test ε c ψ hψsmooth hψcompact hψsupport
    let dφ : C(CostaPhysicalHoleCarrier ε, ℝ) := ⟨
      fun q => costaCompactScalarDirectionalDerivative (φ : CostaParameterTorus → ℝ)
        (v : ℂ) q.val,
      (continuous_costaCompactScalarDirectionalDerivative φ
        (hφsmooth.of_le (by norm_num)) (v : ℂ)).comp continuous_subtype_val⟩
    let φc : C(CostaPhysicalHoleCarrier ε, ℝ) :=
      ⟨fun q => φ q.val, φ.continuous.comp continuous_subtype_val⟩
    have hφsupportInterior : tsupport (φ : CostaParameterTorus → ℝ) ⊆
        interior (costaPhysicalHoleDomain ε) :=
      fun q hq => (hφsupport hq).2
    have hquot := costaArticlePhysicalHoleCompleted_quotientWeakGradient
      hHM ε hε ha hn α φ hφsmooth hφsupportInterior v hv U₀
    have hdφcoe :
        (T dφ : CostaPhysicalHoleCarrier ε → ℝ) =ᵐ[μ] (dφ : CostaPhysicalHoleCarrier ε → ℝ) :=
      ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) μ dφ
    have hφcoe :
        (T φc : CostaPhysicalHoleCarrier ε → ℝ) =ᵐ[μ] (φc : CostaPhysicalHoleCarrier ε → ℝ) :=
      ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) μ φc
    have hleft : inner ℝ V (T dφ) =
        ∫ q, V q * dφ q ∂μ := by
      rw [MeasureTheory.L2.inner_def]
      apply integral_congr_ae
      filter_upwards [hdφcoe] with q hq
      change inner ℝ (V q) ((T dφ) q) = V q * dφ q
      rw [Real.inner_apply, hq]
    have hright : inner ℝ G (T φc) =
        ∫ q, G q * φc q ∂μ := by
      rw [MeasureTheory.L2.inner_def]
      apply integral_congr_ae
      filter_upwards [hφcoe] with q hq
      change inner ℝ (G q) ((T φc) q) = G q * φc q
      rw [Real.inner_apply, hq]
    have hquotInt :
        (∫ q, V q * dφ q ∂μ) = -(∫ q, G q * φc q ∂μ) := by
      calc
        _ = inner ℝ V (T dφ) := hleft.symm
        _ = -inner ℝ G (T φc) := by simpa [V, G, T, dφ, φc] using hquot
        _ = -(∫ q, G q * φc q ∂μ) := congrArg Neg.neg hright
    have hderivSupport :
        tsupport (costaCompactScalarDirectionalDerivative
          (φ : CostaParameterTorus → ℝ) (v : ℂ)) ⊆
          tsupport (φ : CostaParameterTorus → ℝ) :=
      costaCompactScalarDirectionalDerivative_tsupport_subset φ (v : ℂ)
    have hdφSupport : tsupport (dφ : CostaPhysicalHoleCarrier ε → ℝ) ⊆ C := by
      have hcomp :
          tsupport ((costaCompactScalarDirectionalDerivative
            (φ : CostaParameterTorus → ℝ) (v : ℂ)) ∘
              (fun q : CostaPhysicalHoleCarrier ε => q.val)) ⊆
            (fun q : CostaPhysicalHoleCarrier ε => q.val) ⁻¹'
              tsupport (costaCompactScalarDirectionalDerivative
                (φ : CostaParameterTorus → ℝ) (v : ℂ)) :=
        tsupport_comp_subset_preimage
          (costaCompactScalarDirectionalDerivative (φ : CostaParameterTorus → ℝ) (v : ℂ))
          (f := fun q : CostaPhysicalHoleCarrier ε => q.val) continuous_subtype_val
      intro q hq
      change q ∈ tsupport ((costaCompactScalarDirectionalDerivative
        (φ : CostaParameterTorus → ℝ) (v : ℂ)) ∘
          (fun q : CostaPhysicalHoleCarrier ε => q.val)) at hq
      change q.val ∈ costaPhysicalHoleLocalChartTorusDomain ε c
      exact hφsupport (hderivSupport (hcomp hq))
    have hφcSupport : tsupport (φc : CostaPhysicalHoleCarrier ε → ℝ) ⊆ C := by
      have hcomp :
          tsupport ((φ : CostaParameterTorus → ℝ) ∘
              (fun q : CostaPhysicalHoleCarrier ε => q.val)) ⊆
            (fun q : CostaPhysicalHoleCarrier ε => q.val) ⁻¹'
              tsupport (φ : CostaParameterTorus → ℝ) :=
        tsupport_comp_subset_preimage (φ : CostaParameterTorus → ℝ)
          (f := fun q : CostaPhysicalHoleCarrier ε => q.val) continuous_subtype_val
      intro q hq
      change q ∈ tsupport ((φ : CostaParameterTorus → ℝ) ∘
        (fun q : CostaPhysicalHoleCarrier ε => q.val)) at hq
      change q.val ∈ costaPhysicalHoleLocalChartTorusDomain ε c
      exact hφsupport (hcomp hq)
    have hleftRestrict :
        (∫ q, V q * dφ q ∂μ) = ∫ q in C, V q * dφ q ∂μ := by
      symm
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro q hqC
      have hnot : q ∉ tsupport (dφ : CostaPhysicalHoleCarrier ε → ℝ) :=
        fun hmem => hqC (hdφSupport hmem)
      have hzero : dφ q = 0 := image_eq_zero_of_notMem_tsupport hnot
      simp [hzero]
    have hrightRestrict :
        (∫ q, G q * φc q ∂μ) = ∫ q in C, G q * φc q ∂μ := by
      symm
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro q hqC
      have hnot : q ∉ tsupport (φc : CostaPhysicalHoleCarrier ε → ℝ) :=
        fun hmem => hqC (hφcSupport hmem)
      have hzero : φc q = 0 := image_eq_zero_of_notMem_tsupport hnot
      simp [hzero]
    have hUmeas : MeasurableSet U := by
      dsimp [U, costaPhysicalHoleLocalChartLiftDomain]
      exact measurableSet_ball.inter
        (costaPhysicalHoleInteriorLift_isOpen ε).measurableSet
    have hreadMP := costaPhysicalHoleInteriorChart_reading_measurePreserving ε c
    have hreadEmb := costaPhysicalHoleInteriorChartReading_measurableEmbedding ε c
    have hleftChart :
        (∫ q in C, V q * dφ q ∂μ) =
          ∫ z in U, costaPhysicalHoleInteriorChartCarrierPullback ε c V z *
            fderiv ℝ ψ z (v : ℂ) := by
      calc
        _ = ∫ z : U, V (costaPhysicalHoleInteriorChartReading ε c z) *
              dφ (costaPhysicalHoleInteriorChartReading ε c z) ∂
                (volume.comap (fun z : U => z.val)) := by
          simpa [C, μ] using (hreadMP.integral_comp hreadEmb
            (fun q : CostaPhysicalHoleCarrier ε => V q * dφ q)).symm
        _ = ∫ z : U, costaPhysicalHoleInteriorChartCarrierPullback ε c V z.val *
              fderiv ℝ ψ z.val (v : ℂ) ∂(volume.comap (fun z : U => z.val)) := by
          apply integral_congr_ae
          filter_upwards [] with z
          have hlocal := (hφlocal z z.property (v : ℂ)).2
          simpa [costaPhysicalHoleInteriorChartCarrierPullback, U, dφ,
            costaPhysicalHoleInteriorChartReading] using congrArg
              (fun x : ℝ => V (costaPhysicalHoleInteriorChartReading ε c z) * x) hlocal
        _ = ∫ z in U, costaPhysicalHoleInteriorChartCarrierPullback ε c V z *
              fderiv ℝ ψ z (v : ℂ) := by
          exact integral_subtype_comap hUmeas
            (fun z : ℂ => costaPhysicalHoleInteriorChartCarrierPullback ε c V z *
              fderiv ℝ ψ z (v : ℂ))
    have hrightChart :
        (∫ q in C, G q * φc q ∂μ) =
          ∫ z in U, costaPhysicalHoleInteriorChartCarrierPullback ε c G z * ψ z := by
      calc
        _ = ∫ z : U, G (costaPhysicalHoleInteriorChartReading ε c z) *
              φc (costaPhysicalHoleInteriorChartReading ε c z) ∂
                (volume.comap (fun z : U => z.val)) := by
          simpa [C, μ] using (hreadMP.integral_comp hreadEmb
            (fun q : CostaPhysicalHoleCarrier ε => G q * φc q)).symm
        _ = ∫ z : U, costaPhysicalHoleInteriorChartCarrierPullback ε c G z.val *
              ψ z.val ∂(volume.comap (fun z : U => z.val)) := by
          apply integral_congr_ae
          filter_upwards [] with z
          have hlocal := (hφlocal z z.property (v : ℂ)).1
          simpa [costaPhysicalHoleInteriorChartCarrierPullback, U, φc,
            costaPhysicalHoleInteriorChartReading] using congrArg
              (fun x : ℝ => G (costaPhysicalHoleInteriorChartReading ε c z) * x) hlocal
        _ = ∫ z in U, costaPhysicalHoleInteriorChartCarrierPullback ε c G z * ψ z := by
          exact integral_subtype_comap hUmeas
            (fun z : ℂ => costaPhysicalHoleInteriorChartCarrierPullback ε c G z * ψ z)
    calc
      _ = ∫ z in U, costaPhysicalHoleInteriorChartCarrierPullback ε c V z *
            fderiv ℝ ψ z (v : ℂ) := by
          symm
          apply setIntegral_eq_integral_of_forall_compl_eq_zero
          intro z hzU
          have hnot : z ∉ tsupport (fderiv ℝ ψ · (v : ℂ)) := by
            intro hmem
            exact hzU (hψsupport ((tsupport_fderiv_apply_subset ℝ (v : ℂ)) hmem))
          simp [image_eq_zero_of_notMem_tsupport hnot]
      _ = ∫ q in C, V q * dφ q ∂μ := hleftChart.symm
      _ = -(∫ q in C, G q * φc q ∂μ) := by rw [← hleftRestrict, hquotInt, hrightRestrict]
      _ = -(∫ z in U, costaPhysicalHoleInteriorChartCarrierPullback ε c G z * ψ z) :=
        congrArg Neg.neg hrightChart
      _ = -(∫ z, costaPhysicalHoleInteriorChartCarrierPullback ε c G z * ψ z) := by
        congr 1
        exact setIntegral_eq_integral_of_forall_compl_eq_zero (by
          intro z hzU
          have hψz : ψ z = 0 := image_eq_zero_of_notMem_tsupport
            (fun hmem => hzU (hψsupport hmem))
          simp [hψz])
  · intro K _hK hKU
    have hV := costaArticlePhysicalHoleCompletedValueL2_localChart_memLp
      hHM ε hε ha hn α c U₀
    have hG := costaArticlePhysicalHoleCompletedGradientL2_localChart_memLp
      hHM ε hε ha hn α (v : ℂ) hv c U₀
    refine ⟨?_, ?_⟩
    · rw [← Measure.restrict_restrict_of_subset hKU]
      exact hV.restrict K
    · rw [← Measure.restrict_restrict_of_subset hKU]
      exact hG.restrict K

end SteklovLean.Costa
