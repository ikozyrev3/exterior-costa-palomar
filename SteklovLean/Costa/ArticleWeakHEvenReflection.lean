module

public import SteklovLean.HalfSpaceWeakFirstOddExtension
public import SteklovLean.RestrictedL2ZeroExtension

/-! Namespaces which are opened below and have no declaration in this slice. -/
namespace SteklovLean.HalfSpaceDirichletOddExtension
end SteklovLean.HalfSpaceDirichletOddExtension

@[expose] public section

/-! A first-order even reflection for arbitrary weak H¹ data on the upper
half-plane. The value has matching traces at the seam, so no zero-trace
assumption is needed. -/

noncomputable section

open MeasureTheory Set Filter Function
open scoped Topology ContDiff ENNReal

namespace SteklovLean.Costa.ArticleWeakHEvenReflection

open HalfSpaceW22Extension HalfSpaceW22SeamClosure
open HalfSpaceWeakFirstApprox HalfSpaceWeakFirstTrace HalfSpaceWeakFirstGreen
open HalfSpaceWeakFirstOddExtension HalfSpaceSmoothGreenWitness
open HalfSpaceDirichletOddExtension HalfSpaceWeakTraceOperator

variable {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}

/-- Parity of a first-order slot in the even reflection of a scalar. -/
def evenCoefficient (order : ℕ) : ℝ := (-1 : ℝ) ^ order

/-- The lower-half branch of an even-reflected jet slot. -/
def evenLowerJet (order : ℕ) (q : CoordinatePlane → ℝ)
    (x : CoordinatePlane) : ℝ :=
  evenCoefficient order * q (normalRescale 1 x)

/-- Reflect a jet slot evenly for even order and oddly for odd order. -/
def evenJetExtension (order : ℕ) (q : CoordinatePlane → ℝ)
    (x : CoordinatePlane) : ℝ :=
  if 0 ≤ x 0 then q x else evenLowerJet order q x

/-- The even reflection of the value of a weak half-plane function. -/
def evenExtendValue (f : CoordinatePlane → ℝ) : CoordinatePlane → ℝ :=
  evenJetExtension 0 f

/-- The first slots of the even reflection: the normal derivative is odd and
the tangential derivative is even. -/
def evenExtendFirst (g : Fin 2 → CoordinatePlane → ℝ) (i : Fin 2) :
    CoordinatePlane → ℝ :=
  evenJetExtension (normalMultiplicity₁ i) (g i)

@[simp] theorem evenJetExtension_of_mem_upper (order : ℕ)
    (q : CoordinatePlane → ℝ) {x : CoordinatePlane}
    (hx : x ∈ upperHalfPlane) : evenJetExtension order q x = q x := by
  have hx' : 0 ≤ x 0 := hx
  simp [evenJetExtension, hx']

@[simp] theorem evenJetExtension_of_mem_lower (order : ℕ)
    (q : CoordinatePlane → ℝ) {x : CoordinatePlane}
    (hx : x ∈ openLowerHalfPlane) :
    evenJetExtension order q x = evenLowerJet order q x := by
  have hx' : ¬ 0 ≤ x 0 := not_le.mpr hx
  simp [evenJetExtension, hx']

/-- Reflection preserves compact support for each lower-half jet branch. -/
theorem evenLowerJet_hasCompactSupport (order : ℕ)
    {q : CoordinatePlane → ℝ} (hq : HasCompactSupport q) :
    HasCompactSupport (evenLowerJet order q) := by
  have hcomp : HasCompactSupport (q ∘ normalRescale 1) := by
    convert hq.comp_homeomorph
      (normalRescaleContinuousLinearEquiv 1 one_ne_zero).toHomeomorph using 1
    funext x
    rfl
  exact hcomp.mul_left

/-- The even reflection of a compactly supported jet has compact support in
the union of the original support and its normal reflection. -/
theorem evenJetExtension_hasCompactSupport (order : ℕ)
    {q : CoordinatePlane → ℝ} (hq : HasCompactSupport q) :
    HasCompactSupport (evenJetExtension order q) := by
  have hl := evenLowerJet_hasCompactSupport order hq
  apply HasCompactSupport.intro (hq.union hl)
  intro x hx
  have hq0 : q x = 0 :=
    image_eq_zero_of_notMem_tsupport (fun h ↦ hx (Or.inl h))
  have hl0 : evenLowerJet order q x = 0 :=
    image_eq_zero_of_notMem_tsupport (fun h ↦ hx (Or.inr h))
  simp [evenJetExtension, hq0, hl0]

theorem memLp_evenLowerJet (order : ℕ)
    {q : CoordinatePlane → ℝ}
    (hq : MemLp q 2 (volume.restrict upperHalfPlane)) :
    MemLp (evenLowerJet order q) 2 (volume.restrict openLowerHalfPlane) := by
  exact (memLp_comp_normalRescale_restrict_openLower one_pos hq).const_mul _

/-- L² data on the upper half-plane give an L² even reflection on the whole
plane. -/
theorem memLp_evenJetExtension (order : ℕ) {q : CoordinatePlane → ℝ}
    (hq : MemLp q 2 (volume.restrict upperHalfPlane)) :
    MemLp (evenJetExtension order q) 2 volume := by
  classical
  change MemLp (upperHalfPlane.piecewise q (evenLowerJet order q)) 2 volume
  apply MemLp.piecewise measurableSet_upperHalfPlane.nullMeasurableSet hq
  have hcompl : upperHalfPlaneᶜ = openLowerHalfPlane := by
    ext x
    simp [upperHalfPlane, openLowerHalfPlane]
  rw [hcompl]
  exact memLp_evenLowerJet order hq

/-- The even reflection has a uniform whole-plane L² bound. -/
theorem eLpNorm_evenJetExtension_le (order : ℕ) {q : CoordinatePlane → ℝ}
    (hq : MemLp q 2 (volume.restrict upperHalfPlane)) :
    eLpNorm (evenJetExtension order q) 2 volume ≤
      2 * eLpNorm q 2 (volume.restrict upperHalfPlane) := by
  have hext : evenJetExtension order q =
      upperHalfPlane.indicator q +
        openLowerHalfPlane.indicator (evenLowerJet order q) := by
    funext x
    by_cases hx : 0 ≤ x 0
    · have hxU : x ∈ upperHalfPlane := hx
      have hxL : x ∉ openLowerHalfPlane := by
        simpa [openLowerHalfPlane] using hx
      simp [evenJetExtension, hx, hxU, hxL]
    · have hxU : x ∉ upperHalfPlane := hx
      have hxL : x ∈ openLowerHalfPlane := lt_of_not_ge hx
      simp [evenJetExtension, hx, hxU, hxL]
  rw [hext]
  calc
    eLpNorm (upperHalfPlane.indicator q +
        openLowerHalfPlane.indicator (evenLowerJet order q)) 2 volume ≤
        eLpNorm (upperHalfPlane.indicator q) 2 volume +
          eLpNorm (openLowerHalfPlane.indicator (evenLowerJet order q)) 2 volume :=
      eLpNorm_add_le (by norm_num)
    _ = eLpNorm q 2 (volume.restrict upperHalfPlane) +
        eLpNorm (evenLowerJet order q) 2
          (volume.restrict openLowerHalfPlane) := by
      rw [eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_upperHalfPlane.nullMeasurableSet,
        eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_openLowerHalfPlane.nullMeasurableSet]
    _ ≤ eLpNorm q 2 (volume.restrict upperHalfPlane) +
        eLpNorm q 2 (volume.restrict upperHalfPlane) := by
      gcongr
      rw [show evenLowerJet order q =
        evenCoefficient order • (q ∘ normalRescale 1) by rfl,
        eLpNorm_const_smul]
      have hc : ‖evenCoefficient order‖ₑ = 1 := by
        simp [evenCoefficient]
      rw [hc, one_mul]
      simpa using eLpNorm_comp_normalRescale_restrict_openLower_le one_pos hq
    _ = 2 * eLpNorm q 2 (volume.restrict upperHalfPlane) := by ring

/-- Compact region containing a compact support and its normal reflection. -/
def evenReflectedBuffer (K : Set CoordinatePlane) : Set CoordinatePlane :=
  K ∪ (normalRescaleContinuousLinearEquiv 1 (by norm_num)) ⁻¹' K

theorem evenReflectedBuffer_isCompact {K : Set CoordinatePlane}
    (hK : IsCompact K) : IsCompact (evenReflectedBuffer K) := by
  let R := normalRescaleContinuousLinearEquiv 1 (by norm_num)
  have hpre : R ⁻¹' K = R.symm '' K := by
    ext x
    constructor
    · intro hx
      exact ⟨R x, hx, R.symm_apply_apply x⟩
    · rintro ⟨y, hy, rfl⟩
      simpa using hy
  rw [evenReflectedBuffer, hpre]
  exact hK.union (hK.image R.symm.continuous)

/-- The reflected jet is supported in the union of the original support and
its normal reflection. -/
theorem evenJetExtension_tsupport_subset_buffer (order : ℕ)
    {q : CoordinatePlane → ℝ} {K : Set CoordinatePlane}
    (hK : IsClosed K) (hq : tsupport q ⊆ K) :
    tsupport (evenJetExtension order q) ⊆ evenReflectedBuffer K := by
  let R := normalRescaleContinuousLinearEquiv 1 (by norm_num)
  have hR : IsClosed (evenReflectedBuffer K) :=
    hK.union (hK.preimage R.continuous)
  apply closure_minimal ?_ hR
  intro x hx
  by_cases hxu : 0 ≤ x 0
  · apply Or.inl
    apply hq
    have hqx : q x ≠ 0 := by
      simpa [evenJetExtension, hxu] using hx
    exact subset_tsupport _ hqx
  · apply Or.inr
    have hqref : q (normalRescale 1 x) ≠ 0 := by
      have hmul : evenCoefficient order * q (normalRescale 1 x) ≠ 0 := by
        simpa [evenJetExtension, evenLowerJet, hxu] using hx
      exact (mul_ne_zero_iff.mp hmul).2
    change x ∈ R ⁻¹' K
    change R x ∈ K
    rw [normalRescaleContinuousLinearEquiv_apply]
    exact hq (subset_tsupport _ hqref)


/-- Even reflection closes both first weak derivatives across the boundary
for arbitrary first-order weak data. -/
theorem even_global_weak_first (data : Approx f g) (i : Fin 2) :
    WeakDeriv.HasWeakLineDerivAt (volume : Measure CoordinatePlane)
      (evenExtendValue f) (evenExtendFirst g i) (coordinateAxis i) := by
  intro φ hφ hφc
  have hdmem : MemLp (fun x ↦ fderiv ℝ φ x (coordinateAxis i)) 2
      (volume : Measure CoordinatePlane) :=
    (EuclideanClosable.contDiff_fderiv_apply hφ (coordinateAxis i)).continuous
      |>.memLp_of_hasCompactSupport
        (EuclideanClosable.hasCompactSupport_fderiv_apply hφc (coordinateAxis i))
  have hφmem : MemLp φ 2 (volume : Measure CoordinatePlane) :=
    hφ.continuous.memLp_of_hasCompactSupport hφc
  have hintLHS : Integrable
      (fun x ↦ evenExtendValue f x * fderiv ℝ φ x (coordinateAxis i)) volume :=
    (memLp_evenJetExtension 0 data.value_memLp).integrable_mul hdmem
  have hintRHS : Integrable
      (fun x ↦ evenExtendFirst g i x * φ x) volume :=
    (memLp_evenJetExtension (normalMultiplicity₁ i)
      (data.first_memLp i)).integrable_mul hφmem
  have hUpperL :
      ∫ x, evenExtendValue f x * fderiv ℝ φ x (coordinateAxis i)
          ∂(volume.restrict upperHalfPlane) =
        ∫ x, f x * fderiv ℝ φ x (coordinateAxis i)
          ∂(volume.restrict upperHalfPlane) := by
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_upperHalfPlane] with x hx
    rw [show evenExtendValue f x = f x by
      exact evenJetExtension_of_mem_upper 0 f hx]
  have hLowerL :
      ∫ x, evenExtendValue f x * fderiv ℝ φ x (coordinateAxis i)
          ∂(volume.restrict openLowerHalfPlane) =
        evenCoefficient 0 *
          ∫ x, f (normalRescale 1 x) * fderiv ℝ φ x (coordinateAxis i)
            ∂(volume.restrict openLowerHalfPlane) := by
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_openLowerHalfPlane] with x hx
    rw [show evenExtendValue f x = evenLowerJet 0 f x by
      exact evenJetExtension_of_mem_lower 0 f hx]
    simp only [evenLowerJet]
    ring
  have hUpperR :
      ∫ x, evenExtendFirst g i x * φ x
          ∂(volume.restrict upperHalfPlane) =
        ∫ x, g i x * φ x ∂(volume.restrict upperHalfPlane) := by
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_upperHalfPlane] with x hx
    exact congrArg (fun t ↦ t * φ x)
      (evenJetExtension_of_mem_upper (normalMultiplicity₁ i) (g i) hx)
  have hLowerR :
      ∫ x, evenExtendFirst g i x * φ x
          ∂(volume.restrict openLowerHalfPlane) =
        evenCoefficient (normalMultiplicity₁ i) *
          ∫ x, g i (normalRescale 1 x) * φ x
            ∂(volume.restrict openLowerHalfPlane) := by
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_openLowerHalfPlane] with x hx
    rw [show evenExtendFirst g i x =
        evenLowerJet (normalMultiplicity₁ i) (g i) x by
      exact evenJetExtension_of_mem_lower (normalMultiplicity₁ i) (g i) hx]
    simp only [evenLowerJet]
    ring
  rw [integral_split_upper_lower hintLHS,
    integral_split_upper_lower hintRHS, hUpperL,
    firstGreen data i hφ hφc, hLowerL,
    lower_value_deriv_green data one_pos i hφ hφc,
    hUpperR, hLowerR,
    integral_comp_mul_restrict_openLower one_pos (data.first_memLp i)
      hφ.continuous]
  fin_cases i <;>
    simp [evenCoefficient, normalMultiplicity₁, jacobianDirectionScale,
      pullbackTest, normalRescaleCLM] <;> ring


abbrev PlaneL2 := Lp ℝ 2 (volume : Measure CoordinatePlane)

abbrev UpperPlaneL2 := Lp ℝ 2 (volume.restrict upperHalfPlane)

theorem normalRescaleOne_quasiMeasurePreserving :
    Measure.QuasiMeasurePreserving (normalRescale 1) volume volume := by
  refine ⟨(LinearMap.continuous_of_finiteDimensional
    (normalRescale 1)).measurable, ?_⟩
  rw [map_normalRescale_volume (by norm_num)]
  exact Measure.smul_absolutelyContinuous

/-- Even reflection respects ambient almost-everywhere equality. -/
theorem evenJetExtension_congr_ae (order : ℕ) {q r : CoordinatePlane → ℝ}
    (hqr : q =ᵐ[volume] r) :
    evenJetExtension order q =ᵐ[volume] evenJetExtension order r := by
  have hr := Measure.QuasiMeasurePreserving.ae_eq_comp normalRescaleOne_quasiMeasurePreserving hqr
  filter_upwards [hqr, hr] with x hx hxr
  by_cases hxu : 0 ≤ x 0
  · simp only [evenJetExtension, hxu, ite_true]
    exact hx
  · simp only [evenJetExtension, evenLowerJet, hxu, ite_false]
    exact congrArg (evenCoefficient order * ·) hxr

theorem evenJetExtension_add (order : ℕ)
    (q r : CoordinatePlane → ℝ) :
    evenJetExtension order (q + r) =
      evenJetExtension order q + evenJetExtension order r := by
  funext x
  by_cases hx : 0 ≤ x 0
  · simp [evenJetExtension, hx, Pi.add_apply]
  · simp [evenJetExtension, evenLowerJet, hx, Pi.add_apply]
    ring

theorem evenJetExtension_smul (order : ℕ) (c : ℝ)
    (q : CoordinatePlane → ℝ) :
    evenJetExtension order (c • q) = c • evenJetExtension order q := by
  funext x
  by_cases hx : 0 ≤ x 0
  · simp [evenJetExtension, hx, Pi.smul_apply]
  · simp [evenJetExtension, evenLowerJet, hx, Pi.smul_apply]
    ring

/-- The reflected value of a zero-extended upper-half-plane representative
depends only on its upper-half-plane values. -/
theorem evenJetExtension_indicator (order : ℕ) (q : CoordinatePlane → ℝ) :
    evenJetExtension order (upperHalfPlane.indicator q) =
      evenJetExtension order q := by
  funext x
  by_cases hx : 0 ≤ x 0
  · simp [evenJetExtension, upperHalfPlane, hx]
  · have hxneg : x 0 < 0 := lt_of_not_ge hx
    have hreflect : normalRescale 1 x ∈ upperHalfPlane := by
      change 0 ≤ normalRescale 1 x 0
      rw [normalRescale_apply_zero]
      have hr : 0 < (1 : ℝ)⁻¹ := inv_pos.mpr (by norm_num)
      nlinarith
    simp only [evenJetExtension, hx, ite_false, evenLowerJet]
    rw [Set.indicator_of_mem hreflect]

/-- Equality of half-plane L² representatives is enough for equality of their
whole-plane even reflections. -/
theorem evenJetExtension_congr_ae_restrict_upper (order : ℕ)
    {q r : CoordinatePlane → ℝ}
    (hqr : q =ᵐ[volume.restrict upperHalfPlane] r) :
    evenJetExtension order q =ᵐ[volume] evenJetExtension order r := by
  have hindicator :=
    (ae_eq_restrict_iff_indicator_ae_eq measurableSet_upperHalfPlane).mp hqr
  exact (Filter.EventuallyEq.of_eq
    (evenJetExtension_indicator order q).symm).trans
    ((evenJetExtension_congr_ae order hindicator).trans
      (Filter.EventuallyEq.of_eq (evenJetExtension_indicator order r)))

theorem evenReflectionMemLp (order : ℕ) (q : PlaneL2) :
    MemLp (evenJetExtension order (q : CoordinatePlane → ℝ)) 2 volume :=
  memLp_evenJetExtension order (Lp.memLp q |>.restrict upperHalfPlane)

def evenReflectionLpLinear (order : ℕ) : PlaneL2 →ₗ[ℝ] PlaneL2 where
  toFun q := (evenReflectionMemLp order q).toLp _
  map_add' q r := by
    rw [← MemLp.toLp_add (evenReflectionMemLp order q)
      (evenReflectionMemLp order r)]
    apply MemLp.toLp_congr
    exact (evenJetExtension_congr_ae order (Lp.coeFn_add q r)).trans
      (.of_eq (evenJetExtension_add order
        (q : CoordinatePlane → ℝ) r))
  map_smul' c q := by
    simp only [RingHom.id_apply]
    rw [← MemLp.toLp_const_smul c (evenReflectionMemLp order q)]
    apply MemLp.toLp_congr
    exact (evenJetExtension_congr_ae order (Lp.coeFn_smul c q)).trans
      (.of_eq (evenJetExtension_smul order c (q : CoordinatePlane → ℝ)))

/-- The even-reflection map on ambient L² classes has norm at most two times
the upper-half-plane L² norm of its input. -/
theorem norm_evenReflectionLpLinear_le (order : ℕ) (q : PlaneL2) :
    ‖evenReflectionLpLinear order q‖ ≤ 2 * ‖q‖ := by
  change ‖(evenReflectionMemLp order q).toLp _‖ ≤ _
  rw [Lp.norm_toLp, Lp.norm_def]
  have h := eLpNorm_evenJetExtension_le order
    (Lp.memLp q |>.restrict upperHalfPlane)
  have hmono : 2 * eLpNorm (q : CoordinatePlane → ℝ) 2
      (volume.restrict upperHalfPlane) ≤
      2 * eLpNorm (q : CoordinatePlane → ℝ) 2 volume :=
    mul_le_mul_of_nonneg_left
      (eLpNorm_mono_measure (q : CoordinatePlane → ℝ)
        Measure.restrict_le_self) (by norm_num)
  calc
    (eLpNorm (evenJetExtension order (q : CoordinatePlane → ℝ))
        2 volume).toReal ≤
        (2 * eLpNorm (q : CoordinatePlane → ℝ) 2
          (volume.restrict upperHalfPlane)).toReal :=
      ENNReal.toReal_mono
        (ENNReal.mul_ne_top (by norm_num)
          ((Lp.memLp q |>.restrict upperHalfPlane).eLpNorm_ne_top)) h
    _ ≤ (2 * eLpNorm (q : CoordinatePlane → ℝ) 2 volume).toReal :=
      ENNReal.toReal_mono
        (ENNReal.mul_ne_top (by norm_num) (Lp.eLpNorm_ne_top q)) hmono
    _ = 2 * ‖q‖ := by simp [Lp.norm_def]

/-- A bounded linear even-reflection operator on ambient L². -/
def evenReflectionLp (order : ℕ) : PlaneL2 →L[ℝ] PlaneL2 :=
  (evenReflectionLpLinear order).mkContinuous 2
    (norm_evenReflectionLpLinear_le order)

/-- The reflected L² representative agrees almost everywhere with the
pointwise even jet extension. -/
theorem evenReflectionLp_coe_ae (order : ℕ) (q : PlaneL2) :
    (evenReflectionLp order q : CoordinatePlane → ℝ) =ᵐ[volume]
      evenJetExtension order (q : CoordinatePlane → ℝ) :=
  (evenReflectionMemLp order q).coeFn_toLp

/-- Even reflection from the upper-half-plane L² class to whole-plane L².
The input is first extended by zero as an L² class. -/
def zeroExtendUpperLp : UpperPlaneL2 →ₗᵢ[ℝ] PlaneL2 :=
  RestrictedL2ZeroExtension.zeroExtension (𝕜 := ℝ) volume
    measurableSet_upperHalfPlane

def evenUpperLp (order : ℕ) : UpperPlaneL2 →L[ℝ] PlaneL2 :=
  (evenReflectionLp order).comp
    zeroExtendUpperLp.toContinuousLinearMap


/-- The upper-half-plane extension reads the original representative on the
whole plane by even reflection, up to ambient almost-everywhere equality. -/
theorem evenUpperLp_coe_ae (order : ℕ) (q : UpperPlaneL2) :
    (evenUpperLp order q : CoordinatePlane → ℝ) =ᵐ[volume]
      evenJetExtension order (q : CoordinatePlane → ℝ) := by
  let Z : UpperPlaneL2 →ₗᵢ[ℝ] PlaneL2 := zeroExtendUpperLp
  have hZ : (Z q : CoordinatePlane → ℝ) =ᵐ[volume]
      upperHalfPlane.indicator (q : CoordinatePlane → ℝ) :=
    RestrictedL2ZeroExtension.zeroExtension_coe_ae volume
      measurableSet_upperHalfPlane q Filter.EventuallyEq.rfl
  change (evenReflectionLp order (Z q) : CoordinatePlane → ℝ) =ᵐ[volume] _
  exact (evenReflectionLp_coe_ae order (Z q)).trans
    ((evenJetExtension_congr_ae order hZ).trans
      (.of_eq (evenJetExtension_indicator order (q : CoordinatePlane → ℝ))))

abbrev UpperWeakJetL2 := UpperPlaneL2 × (UpperPlaneL2 × UpperPlaneL2)

abbrev PlaneWeakJetL2 := PlaneL2 × (PlaneL2 × PlaneL2)

/-- One bounded linear operator extends a value and both first-derivative
slots. The value is reflected evenly, the normal derivative oddly, and the
tangential derivative evenly. -/
def evenWeakJetExtensionLp : UpperWeakJetL2 →L[ℝ] PlaneWeakJetL2 :=
  ((evenUpperLp 0).comp (ContinuousLinearMap.fst ℝ _ _)).prod
    (((evenUpperLp (normalMultiplicity₁ 0)).comp
      ((ContinuousLinearMap.fst ℝ _ _).comp
        (ContinuousLinearMap.snd ℝ _ _))).prod
      ((evenUpperLp (normalMultiplicity₁ 1)).comp
        ((ContinuousLinearMap.snd ℝ _ _).comp
          (ContinuousLinearMap.snd ℝ _ _))))


/-- The operator reads the actual half-plane value and weak-gradient slots
as the pointwise even-reflection jet. -/
theorem evenWeakJetExtensionLp_coe_ae (u : UpperWeakJetL2) :
    (evenWeakJetExtensionLp u).1 =ᵐ[volume]
        evenJetExtension 0 (u.1 : CoordinatePlane → ℝ) ∧
      (evenWeakJetExtensionLp u).2.1 =ᵐ[volume]
        evenJetExtension (normalMultiplicity₁ 0)
          (u.2.1 : CoordinatePlane → ℝ) ∧
      (evenWeakJetExtensionLp u).2.2 =ᵐ[volume]
        evenJetExtension (normalMultiplicity₁ 1)
          (u.2.2 : CoordinatePlane → ℝ) := by
  exact ⟨evenUpperLp_coe_ae 0 u.1,
    evenUpperLp_coe_ae (normalMultiplicity₁ 0) u.2.1,
    evenUpperLp_coe_ae (normalMultiplicity₁ 1) u.2.2⟩


end SteklovLean.Costa.ArticleWeakHEvenReflection

section AxiomCheck


end AxiomCheck
