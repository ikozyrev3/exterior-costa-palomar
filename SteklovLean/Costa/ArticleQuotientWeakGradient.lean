module

public import SteklovLean.Costa.ArticleMassFactorization
public import SteklovLean.Costa.ArticleSourceWeakGradient
public import SteklovLean.Costa.PeriodicLogCorrectionC2

@[expose] public section

/-! C² test functions with compact support in the physical-hole interior
turn the actual source's open-lift regularity into a torus weak-gradient
identity. The quotient carrier and its normalized Haar restriction remain
explicit throughout. -/

noncomputable section
set_option maxHeartbeats 4000000
set_option linter.style.haveILetI false

namespace SteklovLean.Costa

open MeasureTheory Filter Set
open Complex Manifold
open scoped Topology Manifold ContDiff NNReal

def costaArticlePhysicalHoleTestProduct
    (hHM : HoffmanMeeks1985CostaEmbeddedness)
    (ε : ℝ) (hε : 0 < ε)
    (ha : ε < costaBoundaryAtlasRadius hHM)
    (hn : ε < costaBoundaryNormalRadius hHM) (α : ℝ≥0)
    (φ : C(CostaParameterTorus, ℝ))
    (u : costaArticlePhysicalHoleEnergySource hHM ε hε ha hn α) :
    CostaParameterTorus → ℝ := by
  classical
  exact fun q => if hq : q ∈ costaPhysicalHoleDomain ε then
    φ q * costaPhysicalHoleWeightedSourceValue hHM ε hε α u.toSource ⟨q, hq⟩ else 0

/-- On the actual quotient torus, integration by parts holds against every
smooth test supported in the physical-hole interior. The source value and
its derivative remain the exact weighted article readouts. -/
theorem costaArticlePhysicalHoleEnergySource_quotientWeakGradient
    (hHM : HoffmanMeeks1985CostaEmbeddedness)
    (ε : ℝ) (hε : 0 < ε)
    (ha : ε < costaBoundaryAtlasRadius hHM)
    (hn : ε < costaBoundaryNormalRadius hHM) (α : ℝ≥0)
    (φ : C(CostaParameterTorus, ℝ))
    (hφ : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) 2 φ)
    (hφsupp : tsupport (φ : CostaParameterTorus → ℝ) ⊆
      interior (costaPhysicalHoleDomain ε))
    (u : costaArticlePhysicalHoleEnergySource hHM ε hε ha hn α)
    (v : ℂ) :
    (∫ q : CostaPhysicalHoleCarrier ε,
      costaPhysicalHoleWeightedSourceValue hHM ε hε α u.toSource q *
        costaCompactScalarDirectionalDerivative φ v q.val
        ∂costaPhysicalHoleFlatAreaMeasure ε) =
      -(∫ q : CostaPhysicalHoleCarrier ε,
        costaPhysicalHoleJetDirection ε v u.toSource.val.2.1 q * φ q.val
        ∂costaPhysicalHoleFlatAreaMeasure ε) := by
  classical
  let S := costaPhysicalHoleInteriorLift ε
  let π := costaPhysicalHoleInteriorReading ε
  let f := costaArticlePhysicalHoleSourceLiftValue hHM ε hε ha hn α u
  let ψ : ℂ → ℝ := (φ : CostaParameterTorus → ℝ) ∘ costaTorusProjection
  let H := costaArticlePhysicalHoleTestProduct hHM ε hε ha hn α φ u
  have hS : IsOpen S := costaPhysicalHoleInteriorLift_isOpen ε
  have hπ : Continuous π := costaPhysicalHoleInteriorReading_continuous ε
  have hφcover : ContDiff ℝ 2 ψ := by
    apply contDiff_iff_contDiffAt.mpr
    intro z
    exact contDiffAt_costaCompactScalarCover φ z (hφ (costaTorusProjection z))
  have hregular : ContDiffOn ℝ 2 f S := by
    change ContDiffOn ℝ 2
      (openLiftReading S π
        (localWeightedHolderScalarMultiplier (costaPhysicalHoleWeight hHM ε)
          u.toSource.val.1)) S
    exact costaPhysicalHoleWeightedSource_contDiffOn hHM ε hε α u.toSource
  have hsource : H ∘ costaTorusProjection = fun z => ψ z * f z := by
    funext z
    dsimp [H, costaArticlePhysicalHoleTestProduct, ψ, f,
      costaArticlePhysicalHoleSourceLiftValue]
    by_cases hz : costaTorusProjection z ∈ interior (costaPhysicalHoleDomain ε)
    · have hzd : costaTorusProjection z ∈ costaPhysicalHoleDomain ε := interior_subset hz
      simp only [dite_eq_left hzd]
      rw [openLiftReading_mem S π _ ⟨z, hz⟩]
      rfl
    · have hzn : costaTorusProjection z ∉ tsupport (φ : CostaParameterTorus → ℝ) := by
        intro hmem
        exact hz (hφsupp hmem)
      have hφzero : φ (costaTorusProjection z) = 0 :=
        image_eq_zero_of_notMem_tsupport hzn
      simp only [hφzero, zero_mul]
      by_cases hzd : costaTorusProjection z ∈ costaPhysicalHoleDomain ε
      · simp only [dite_eq_left hzd]
      · simp only [dite_eq_right hzd]
  have hψsupport : tsupport ψ ⊆ costaTorusProjection ⁻¹'
      tsupport (φ : CostaParameterTorus → ℝ) :=
    tsupport_comp_subset_preimage _ isCoveringMap_costaTorusProjection.continuous
  have hprod : ContDiff ℝ 2 (fun z : ℂ => ψ z * f z) := by
    apply contDiff_iff_contDiffAt.mpr
    intro z
    by_cases hz : z ∈ S
    · exact (hφcover.contDiffAt (x := z)).mul
        (hregular.contDiffAt (hS.mem_nhds hz))
    · have hzn : costaTorusProjection z ∉ tsupport
          (φ : CostaParameterTorus → ℝ) := by
        intro hmem
        apply hz
        change costaTorusProjection z ∈ interior (costaPhysicalHoleDomain ε)
        exact hφsupp hmem
      have hzψ : z ∉ tsupport ψ := fun hmem => hzn (hψsupport hmem)
      have hψzero : ψ =ᶠ[𝓝 z] 0 := by
        filter_upwards [((isClosed_tsupport ψ).isOpen_compl.mem_nhds hzψ)] with w hw
        exact image_eq_zero_of_notMem_tsupport hw
      have hzero : (fun w : ℂ => ψ w * f w) =ᶠ[𝓝 z] (fun _ => (0 : ℝ)) := by
        filter_upwards [hψzero] with w hw
        simp [hw]
      exact contDiffAt_const.congr_of_eventuallyEq hzero
  have hHcontinuous : Continuous H := by
    apply (QuotientAddGroup.isQuotientMap_mk squareLattice.toAddSubgroup).continuous_iff.mpr
    change Continuous (H ∘ costaTorusProjection)
    rw [hsource]
    exact hprod.continuous
  have hHcover : ContDiff ℝ 2 (H ∘ costaTorusProjection) := by
    rw [hsource]
    exact hprod
  have hH : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) 2 H :=
    costaTorus_C2_of_contDiff_cover H hHcontinuous hHcover
  have hderiv : ∀ q : CostaParameterTorus,
      costaCompactScalarDirectionalDerivative H v q =
        (if hq : q ∈ interior (costaPhysicalHoleDomain ε) then
          costaCompactScalarDirectionalDerivative φ v q *
            costaPhysicalHoleWeightedSourceValue hHM ε hε α u.toSource
              ⟨q, interior_subset hq⟩ +
          φ q * costaPhysicalHoleJetDirection ε v u.toSource.val.2.1
              ⟨q, interior_subset hq⟩
        else 0) := by
    intro q
    let z := Quotient.out q
    have hzq : costaTorusProjection z = q := Quotient.out_eq q
    by_cases hq : q ∈ interior (costaPhysicalHoleDomain ε)
    · have hzS : z ∈ S := by
        change costaTorusProjection z ∈ interior (costaPhysicalHoleDomain ε)
        rw [hzq]
        exact hq
      simp only [dite_eq_left hq]
      have hdf : DifferentiableAt ℝ f z :=
        (hregular.contDiffAt (hS.mem_nhds hzS)).differentiableAt (by norm_num)
      have hdψ : DifferentiableAt ℝ ψ z :=
        (hφcover.contDiffAt (x := z)).differentiableAt (by norm_num)
      have hdp := fderiv_fun_mul hdψ hdf
      have hdpv := congrArg (fun L : ℂ →L[ℝ] ℝ => L v) hdp
      let qI : CostaPhysicalHoleCarrier ε := ⟨q, interior_subset hq⟩
      have hπq : π ⟨z, hzS⟩ = qI := by
        apply Subtype.ext
        change costaTorusProjection z = q
        exact hzq
      have hvalue : f z = costaPhysicalHoleWeightedSourceValue hHM ε hε α
          u.toSource qI := by
        dsimp [f, costaArticlePhysicalHoleSourceLiftValue]
        rw [openLiftReading_mem S π _ ⟨z, hzS⟩]
        rw [hπq]
      have hgrad : fderiv ℝ f z v =
          costaPhysicalHoleJetDirection ε v u.toSource.val.2.1 qI := by
        change fderiv ℝ
          (openLiftReading S π
            (localWeightedHolderScalarMultiplier (costaPhysicalHoleWeight hHM ε)
              u.toSource.val.1)) z v = _
        rw [weightedOpenC2Graph_fderiv α (costaPhysicalHoleWeight hHM ε)
          (costaPhysicalHoleWeight_pos hHM ε hε) S π u.toSource ⟨z, hzS⟩]
        rw [hπq]
        rfl
      calc
        costaCompactScalarDirectionalDerivative H v q =
            fderiv ℝ (fun w : ℂ => ψ w * f w) z v := by
          rw [← hzq, costaCompactScalarDirectionalDerivative_lift]
          rw [hsource]
        _ = costaCompactScalarDirectionalDerivative φ v q *
              costaPhysicalHoleWeightedSourceValue hHM ε hε α u.toSource qI +
            φ q * costaPhysicalHoleJetDirection ε v u.toSource.val.2.1 qI := by
          rw [hdpv]
          simp only [add_apply, smul_apply, smul_eq_mul, hvalue, hgrad]
          simp [costaCompactScalarDirectionalDerivative, ψ,
            hzq]
          ring
        _ = _ := by simp [qI]
    · have hzn : q ∉ tsupport (φ : CostaParameterTorus → ℝ) := by
        intro hmem
        exact hq (hφsupp hmem)
      have hqφ : z ∉ tsupport ψ := by
        intro hmem
        have hprojmem : costaTorusProjection z ∈ tsupport
            (φ : CostaParameterTorus → ℝ) := hψsupport hmem
        rw [hzq] at hprojmem
        exact hzn hprojmem
      simp only [dite_eq_right hq]
      have hψzero : ψ =ᶠ[𝓝 z] 0 := by
        filter_upwards [((isClosed_tsupport ψ).isOpen_compl.mem_nhds hqφ)] with w hw
        exact image_eq_zero_of_notMem_tsupport hw
      have hzero : (fun w : ℂ => ψ w * f w) =ᶠ[𝓝 z] (fun _ => (0 : ℝ)) := by
        filter_upwards [hψzero] with w hw
        simp [hw]
      have hfd0 : fderiv ℝ (fun w : ℂ => ψ w * f w) z = 0 := by
        rw [hzero.fderiv_eq]
        simp
      calc
        costaCompactScalarDirectionalDerivative H v q =
            fderiv ℝ (fun w : ℂ => ψ w * f w) z v := by
          rw [← hzq, costaCompactScalarDirectionalDerivative_lift]
          rw [hsource]
        _ = 0 := by rw [hfd0]; simp
  have hDcontinuous : Continuous (costaCompactScalarDirectionalDerivative H v) :=
    continuous_costaCompactScalarDirectionalDerivative H (hH.of_le (by norm_num)) v
  have hDdomain :
      ∫ q in costaPhysicalHoleDomain ε,
        costaCompactScalarDirectionalDerivative H v q ∂costaTorusHaarProbability = 0 := by
    have hzer : Set.indicator (costaPhysicalHoleDomain ε)
        (costaCompactScalarDirectionalDerivative H v) =
          costaCompactScalarDirectionalDerivative H v := by
      funext q
      by_cases hq : q ∈ costaPhysicalHoleDomain ε
      · simp [hq]
      · have hq' : q ∉ interior (costaPhysicalHoleDomain ε) := fun hi => hq (interior_subset hi)
        simp [Set.indicator, hq, hderiv q, hq']
    rw [← integral_indicator (costaPhysicalHoleDomain_isClosed ε).measurableSet, hzer,
      integral_costaCompactScalarDirectionalDerivative_zero_of_complex
        H (hH.of_le (by norm_num)) v]
  let A : CostaPhysicalHoleCarrier ε → ℝ := fun q =>
    costaPhysicalHoleWeightedSourceValue hHM ε hε α u.toSource q *
      costaCompactScalarDirectionalDerivative φ v q.val
  let B : CostaPhysicalHoleCarrier ε → ℝ := fun q =>
    costaPhysicalHoleJetDirection ε v u.toSource.val.2.1 q * φ q.val
  have hmeasure (G : CostaParameterTorus → ℝ) (hG : Continuous G) :
      (∫ q : CostaPhysicalHoleCarrier ε, G q.val ∂costaPhysicalHoleFlatAreaMeasure ε) =
        ∫ q in costaPhysicalHoleDomain ε, G q ∂costaTorusHaarProbability := by
    let hD := (costaPhysicalHoleDomain_isClosed ε).measurableSet
    let hEmb : MeasurableEmbedding
        (fun q : CostaPhysicalHoleCarrier ε => q.val) := MeasurableEmbedding.subtype_coe hD
    calc
      _ = ∫ q, G q ∂(costaPhysicalHoleFlatAreaMeasure ε).map
          (fun q : CostaPhysicalHoleCarrier ε => q.val) :=
        (hEmb.integral_map G).symm
      _ = _ := by rw [costaPhysicalHoleFlatAreaMeasure_map_subtypeVal]
  have hG : Continuous (costaCompactScalarDirectionalDerivative H v) := hDcontinuous
  have hInt :
      ∫ q : CostaPhysicalHoleCarrier ε,
        costaCompactScalarDirectionalDerivative H v q.val
          ∂costaPhysicalHoleFlatAreaMeasure ε = 0 := by
    rw [hmeasure _ hG, hDdomain]
  have hderiv_eq : ∀ q : CostaPhysicalHoleCarrier ε,
      costaCompactScalarDirectionalDerivative H v q.val = A q + B q := by
    intro q
    have hdq := hderiv q.val
    by_cases hq : q.val ∈ interior (costaPhysicalHoleDomain ε)
    · simpa [A, B, hq, mul_comm, mul_left_comm, mul_assoc] using hdq
    · have hqD : q.val ∉ tsupport (φ : CostaParameterTorus → ℝ) := by
        intro hmem
        exact hq (hφsupp hmem)
      have hDφ : costaCompactScalarDirectionalDerivative φ v q.val = 0 := by
        have hφzero : (fun x => (φ : CostaParameterTorus → ℝ) x) =ᶠ[𝓝 q.val]
            (fun _ => (0 : ℝ)) := by
          filter_upwards [((isClosed_tsupport _).isOpen_compl.mem_nhds hqD)] with x hx
          exact image_eq_zero_of_notMem_tsupport hx
        have hproj : Tendsto costaTorusProjection (𝓝 (Quotient.out q.val)) (𝓝 q.val) := by
          have hc := isCoveringMap_costaTorusProjection.continuous.continuousAt
            (x := Quotient.out q.val)
          have hzq : costaTorusProjection (Quotient.out q.val) = q.val :=
            Quotient.out_eq q.val
          simpa only [hzq] using hc.tendsto
        have hcover :
            ((φ : CostaParameterTorus → ℝ) ∘ costaTorusProjection) =ᶠ[
              𝓝 (Quotient.out q.val)] (fun _ : ℂ => (0 : ℝ)) :=
          hφzero.comp_tendsto hproj
        have hfd : fderiv ℝ
            ((φ : CostaParameterTorus → ℝ) ∘ costaTorusProjection)
            (Quotient.out q.val) = 0 := by
          rw [hcover.fderiv_eq]
          simp
        change fderiv ℝ
          ((φ : CostaParameterTorus → ℝ) ∘ costaTorusProjection)
          (Quotient.out q.val) v = 0
        rw [hfd]
        simp
      have hφq : φ q.val = 0 := image_eq_zero_of_notMem_tsupport hqD
      simpa [A, B, hq, hDφ, hφq] using hdq
  have hAcont : Continuous A := by
    apply Continuous.mul
    · exact costaPhysicalHoleWeightedSourceValue_continuous hHM ε hε α u.toSource
    · exact (continuous_costaCompactScalarDirectionalDerivative φ
        (hφ.of_le (by norm_num)) (v : ℂ)).comp
        continuous_subtype_val
  have hBcont : Continuous B := by
    apply Continuous.mul
    · exact (ContinuousLinearMap.apply ℝ ℝ (v : ℂ)).continuous.comp
        u.toSource.val.2.1.continuous
    · exact φ.continuous.comp continuous_subtype_val
  letI : IsFiniteMeasure (costaPhysicalHoleFlatAreaMeasure ε) :=
    costaPhysicalHoleFlatAreaMeasure_isFinite ε
  have hAi : Integrable A (costaPhysicalHoleFlatAreaMeasure ε) :=
    hAcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hBi : Integrable B (costaPhysicalHoleFlatAreaMeasure ε) :=
    hBcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hsplit :
      ∫ q : CostaPhysicalHoleCarrier ε, A q + B q
        ∂costaPhysicalHoleFlatAreaMeasure ε = 0 := by
    calc
      _ = ∫ q : CostaPhysicalHoleCarrier ε,
          costaCompactScalarDirectionalDerivative H v q.val
            ∂costaPhysicalHoleFlatAreaMeasure ε := by
        apply integral_congr_ae
        filter_upwards [] with q
        exact (hderiv_eq q).symm
      _ = 0 := hInt
  have hsum :
      (∫ q : CostaPhysicalHoleCarrier ε, A q ∂costaPhysicalHoleFlatAreaMeasure ε) +
        (∫ q : CostaPhysicalHoleCarrier ε, B q ∂costaPhysicalHoleFlatAreaMeasure ε) = 0 := by
    rw [← integral_add hAi hBi]
    exact hsplit
  change (∫ q, A q ∂costaPhysicalHoleFlatAreaMeasure ε) =
      -(∫ q, B q ∂costaPhysicalHoleFlatAreaMeasure ε)
  linarith

/-- The quotient weak-gradient identity is closed under the actual shifted
energy completion. The derivative is the completed L² reading constructed
from the source jet, and the test pairing uses the same physical flat-area
measure as the energy inclusion. -/
theorem costaArticlePhysicalHoleCompleted_quotientWeakGradient
    (hHM : HoffmanMeeks1985CostaEmbeddedness)
    (ε : ℝ) (hε : 0 < ε)
    (ha : ε < costaBoundaryAtlasRadius hHM)
    (hn : ε < costaBoundaryNormalRadius hHM) (α : ℝ≥0)
    (φ : C(CostaParameterTorus, ℝ))
    (hφ : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) 2 φ)
    (hφsupp : tsupport (φ : CostaParameterTorus → ℝ) ⊆
      interior (costaPhysicalHoleDomain ε))
    (v : ℂ) (hv : ‖v‖ = 1)
    (U : costaArticlePhysicalHoleEnergyCompletion hHM ε hε ha hn α) :
    inner ℝ
        (costaArticlePhysicalHoleCompletedValueL2 hHM ε hε ha hn α U)
        (costaPhysicalHoleValueL2 ε
          ⟨fun q => costaCompactScalarDirectionalDerivative φ (v : ℂ) q.val,
            (continuous_costaCompactScalarDirectionalDerivative φ
              (hφ.of_le (by norm_num)) (v : ℂ)).comp continuous_subtype_val⟩) =
      -inner ℝ
        (costaArticlePhysicalHoleCompletedGradientDirectionL2
          hHM ε hε ha hn α (v : ℂ) hv U)
        (costaPhysicalHoleValueL2 ε
          ⟨fun q => φ q.val, φ.continuous.comp continuous_subtype_val⟩) := by
  let ψ : C(CostaPhysicalHoleCarrier ε, ℝ) :=
    ⟨fun q => φ q.val, φ.continuous.comp continuous_subtype_val⟩
  let dψ : C(CostaPhysicalHoleCarrier ε, ℝ) :=
    ⟨fun q => costaCompactScalarDirectionalDerivative φ (v : ℂ) q.val,
      (continuous_costaCompactScalarDirectionalDerivative φ
        (hφ.of_le (by norm_num)) (v : ℂ)).comp continuous_subtype_val⟩
  let V := costaArticlePhysicalHoleCompletedValueL2 hHM ε hε ha hn α
  let G := costaArticlePhysicalHoleCompletedGradientDirectionL2
    hHM ε hε ha hn α (v : ℂ) hv
  let E := costaArticlePhysicalHoleEnergyCompletionEmbedding hHM ε hε ha hn α
  let T := costaPhysicalHoleValueL2 ε
  have hVcont : Continuous (fun X => inner ℝ (V X) (T dψ)) :=
    V.continuous.inner continuous_const
  have hGcont : Continuous (fun X => inner ℝ (G X) (T ψ)) :=
    G.continuous.inner continuous_const
  have hsumcont : Continuous (fun X =>
      inner ℝ (V X) (T dψ) + inner ℝ (G X) (T ψ)) := hVcont.add hGcont
  let hd : DenseRange E := UniformSpace.Completion.denseRange_coe
  have hclosed : IsClosed {X |
      inner ℝ (V X) (T dψ) + inner ℝ (G X) (T ψ) = 0} :=
    isClosed_eq hsumcont continuous_const
  apply (eq_neg_iff_add_eq_zero).2
  refine hd.induction_on U hclosed ?_
  intro u
  change inner ℝ (V (E u)) (T dψ) + inner ℝ (G (E u)) (T ψ) = 0
  dsimp only [V, G, E, T]
  rw [
    costaArticlePhysicalHoleCompletedValueL2_apply,
    costaArticlePhysicalHoleCompletedGradientDirectionL2_apply,
    costaPhysicalHoleValueL2_inner,
    costaPhysicalHoleValueL2_inner]
  have hsource := costaArticlePhysicalHoleEnergySource_quotientWeakGradient
    hHM ε hε ha hn α φ hφ hφsupp u v
  change (∫ q : CostaPhysicalHoleCarrier ε,
      costaPhysicalHoleWeightedSourceValue hHM ε hε α u.toSource q *
        costaCompactScalarDirectionalDerivative φ (v : ℂ) q.val
        ∂costaPhysicalHoleFlatAreaMeasure ε) +
      (∫ q : CostaPhysicalHoleCarrier ε,
        costaPhysicalHoleJetDirection ε (v : ℂ) u.toSource.val.2.1 q * φ q.val
        ∂costaPhysicalHoleFlatAreaMeasure ε) = 0
  have hsource' :
      (∫ q : CostaPhysicalHoleCarrier ε,
        costaPhysicalHoleWeightedSourceValue hHM ε hε α u.toSource q *
          costaCompactScalarDirectionalDerivative φ (v : ℂ) q.val
          ∂costaPhysicalHoleFlatAreaMeasure ε) =
        -(∫ q : CostaPhysicalHoleCarrier ε,
          costaPhysicalHoleJetDirection ε (v : ℂ) u.toSource.val.2.1 q * φ q.val
          ∂costaPhysicalHoleFlatAreaMeasure ε) := by
    simpa only [costaPhysicalHoleJetDirection_apply] using hsource
  linarith

end SteklovLean.Costa
