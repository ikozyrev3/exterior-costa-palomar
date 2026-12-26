module

public import SteklovLean.AffineHaarWeakTransport
public import SteklovLean.Costa.ArticleWeakHEvenReflection
public import SteklovLean.HalfSpaceFiniteReflectionSobolev
public import SteklovLean.WeakCutoffDomainExtension
public import SteklovLean.WeakJetSobolevH3

@[expose] public section

/-! A compact local cutoff followed by even reflection gives the genuine
Fourier-defined `H¹` Sobolev class on the Euclidean plane. -/

noncomputable section

open MeasureTheory Set TemperedDistribution
open scoped ContDiff Topology LineDeriv

namespace SteklovLean.Costa.ArticleWeakHEvenSobolev

open WeakDeriv
open SteklovLean
open SteklovLean.HalfSpaceW22Extension
open SteklovLean.HalfSpaceW22SeamClosure
open SteklovLean.Costa.ArticleWeakHEvenReflection
open SteklovLean.AffineHaarWeakTransport
open SteklovLean.HalfSpaceFiniteReflectionSobolev
open SteklovLean.WeakJetSobolevH3
open SteklovLean.HalfSpaceWeakFirstApprox

theorem compactUpperWeakData_evenReflection_memSobolev_one
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    (hf : MemLp f 2 (volume.restrict upperHalfPlane))
    (hg : ∀ i, MemLp (g i) 2 (volume.restrict upperHalfPlane))
    (hweak : ∀ i, HasWeakLineDerivAtOn volume f (g i)
      (coordinateAxis i) openUpperHalfPlane)
    (hfcUpper : HasCompactSupport (upperHalfPlane.indicator f))
    (hfc : HasCompactSupport f)
    (hgc : ∀ i, HasCompactSupport (g i)) :
    ∃ hF : MemLp
      (evenExtendValue f ∘
        (AffineHaarWeakTransport.affine
          HalfSpaceFiniteReflectionSobolev.planeEquiv 0).symm) 2 volume,
      MemSobolev 1 2 (CompactWeakSchwartz.complexDistribution hF) := by
  let A := HalfSpaceWeakFirstApprox.approx hf hg hweak hfcUpper
  have hweakReflect (i : Fin 2) :
      HasWeakLineDerivAt (volume : Measure CoordinatePlane)
        (evenExtendValue f) (evenExtendFirst g i) (coordinateAxis i) :=
    even_global_weak_first A i
  have hrf : HasCompactSupport (evenExtendValue f) := by
    simpa only [evenExtendValue] using evenJetExtension_hasCompactSupport 0 hfc
  have hrg (i : Fin 2) : HasCompactSupport (evenExtendFirst g i) :=
    evenJetExtension_hasCompactSupport (normalMultiplicity₁ i) (hgc i)
  have hreflect : MemLp (evenExtendValue f) 2 volume := by
    simpa only [evenExtendValue] using memLp_evenJetExtension 0 hf
  have hreflectG (i : Fin 2) : MemLp (evenExtendFirst g i) 2 volume :=
    memLp_evenJetExtension (normalMultiplicity₁ i) (hg i)

  let E := HalfSpaceFiniteReflectionSobolev.EuclideanPlane
  let L := HalfSpaceFiniteReflectionSobolev.planeEquiv
  let T : CoordinatePlane ≃ₜ E :=
    AffineHaarWeakTransport.affine L 0
  let F : E → ℝ := evenExtendValue f ∘ T.symm
  let G : Fin 2 → E → ℝ := fun i ↦ evenExtendFirst g i ∘ T.symm
  have hFcs : HasCompactSupport F := hrf.comp_homeomorph T.symm
  have hGcs (i : Fin 2) : HasCompactSupport (G i) :=
    (hrg i).comp_homeomorph T.symm
  let K : Set E := tsupport F ∪ (tsupport (G 0) ∪ tsupport (G 1))
  have hK : IsCompact K := hFcs.union ((hGcs 0).union (hGcs 1))
  have hFmemLp : MemLp F 2 volume := by
    let q := (hreflect.toLp (evenExtendValue f) : Lp ℝ 2 volume)
    have hrepr := transportL2_coe_ae volume volume L 0 q hreflect.coeFn_toLp
    exact (memLp_congr_ae hrepr).mp (Lp.memLp (transportL2 volume volume L 0 q))
  have hGmemLp (i : Fin 2) : MemLp (G i) 2 volume := by
    let q := ((hreflectG i).toLp (evenExtendFirst g i) : Lp ℝ 2 volume)
    have hrepr := transportL2_coe_ae volume volume L 0 q (hreflectG i).coeFn_toLp
    exact (memLp_congr_ae hrepr).mp (Lp.memLp (transportL2 volume volume L 0 q))
  have hweakEOn (i : Fin 2) :
      HasWeakLineDerivAtOn volume F (G i)
        (L (coordinateAxis i)) (Set.univ : Set E) := by
    have h := weakLine_affine volume volume L 0
      ((hweakReflect i).toOn (U := (Set.univ : Set CoordinatePlane)))
    have himage : T '' (Set.univ : Set CoordinatePlane) = Set.univ := by
      ext y
      constructor
      · intro _
        simp
      · intro _
        obtain ⟨x, hx⟩ := T.surjective y
        exact ⟨x, Set.mem_univ x, hx⟩
    simpa only [T, F, G, himage] using h
  have hb (i : Fin 2) : L (coordinateAxis i) =
      (EuclideanSpace.basisFun (Fin 2) ℝ) i :=
    HalfSpaceFiniteReflectionSobolev.planeEquiv_coordinateAxis i
  have hweakE (i : Fin 2) :
      HasWeakLineDerivAt volume F (G i)
        ((EuclideanSpace.basisFun (Fin 2) ℝ) i) := by
    rw [← hb i]
    intro φ hφ hφc
    exact hweakEOn i φ hφ hφc (by simp)
  have hzero : ∀ᵐ x ∂(volume : Measure E), x ∉ K →
      F x = 0 ∧ ∀ i, G i x = 0 := by
    filter_upwards with x hx
    refine ⟨?_, ?_⟩
    · exact image_eq_zero_of_notMem_tsupport (fun h ↦ hx (Or.inl h))
    · intro i
      fin_cases i
      · exact image_eq_zero_of_notMem_tsupport (fun h ↦ hx (Or.inr (Or.inl h)))
      · exact image_eq_zero_of_notMem_tsupport (fun h ↦ hx (Or.inr (Or.inr h)))
  have hdist (i : Fin 2) :
      ∂_{(EuclideanSpace.basisFun (Fin 2) ℝ) i}
          (CompactWeakSchwartz.complexDistribution hFmemLp) =
        CompactWeakSchwartz.complexDistribution (hGmemLp i) := by
    exact CompactWeakSchwartz.lineDeriv_complexDistribution hFmemLp
      (hGmemLp i) hK (hzero.mono fun x hx hxK ↦ by
        rcases hx hxK with ⟨hxf, hxg⟩
        exact ⟨hxf, hxg i⟩) (hweakE i)
  exact ⟨hFmemLp, WeakJetSobolevH3.memSobolev_one_of_lineDerivatives
    (EuclideanSpace.basisFun (Fin 2) ℝ) hFmemLp hGmemLp hdist⟩


/-- A compact cutoff may cross the half-plane boundary when the original weak
identity is known only on V ∩ {x₀ > 0}. Explicit L² hypotheses up to the
boundary ensure that the localized value and both product-rule derivatives
are genuine half-plane L² data. Even reflection then gives Fourier/Bessel H¹. -/
theorem relativeUpperCutoff_evenReflection_memSobolev_one
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {V : Set CoordinatePlane}
    (H : ∀ i, HasWeakLineDerivAtOnLocallyL2 volume f (g i)
      (coordinateAxis i) V)
    (ψ : CoordinatePlane → ℝ) (hψ : ContDiff ℝ ∞ ψ)
    (hψc : HasCompactSupport ψ)
    (hψV : tsupport ψ ∩ openUpperHalfPlane ⊆ V)
    (hvalue : MemLp (fun x ↦ ψ x * f x) 2
      (volume.restrict upperHalfPlane))
    (hfirst : ∀ i, MemLp
      (fun x ↦ ψ x * g i x + f x * fderiv ℝ ψ x (coordinateAxis i))
      2 (volume.restrict upperHalfPlane)) :
    ∃ hF : MemLp
      (evenExtendValue (fun x ↦ ψ x * f x) ∘
        (AffineHaarWeakTransport.affine
          HalfSpaceFiniteReflectionSobolev.planeEquiv 0).symm) 2 volume,
      MemSobolev 1 2 (CompactWeakSchwartz.complexDistribution hF) := by
  let f₀ : CoordinatePlane → ℝ := fun x ↦ ψ x * f x
  let g₀ : Fin 2 → CoordinatePlane → ℝ := fun i x ↦
    ψ x * g i x + f x * fderiv ℝ ψ x (coordinateAxis i)
  have hcut (i : Fin 2) :=
    WeakCutoffDomainExtension.weakLine_mul_on_of_support_locallyL2
      (H i) hψ hψc hψV
  have hfc : HasCompactSupport f₀ := by
    change HasCompactSupport (ψ * f)
    exact hψc.mul_right
  have hfd (i : Fin 2) : HasCompactSupport
      (fun x ↦ fderiv ℝ ψ x (coordinateAxis i)) :=
    EuclideanClosable.hasCompactSupport_fderiv_apply hψc (coordinateAxis i)
  have hgc (i : Fin 2) : HasCompactSupport (g₀ i) := by
    change HasCompactSupport
      (fun x ↦ ψ x * g i x + f x * fderiv ℝ ψ x (coordinateAxis i))
    exact hψc.mul_right.add (hfd i).mul_left
  have hfcUpper : HasCompactSupport (upperHalfPlane.indicator f₀) := by
    apply hfc.mono
    intro x hx
    simp only [Function.mem_support] at hx ⊢
    by_contra hzero
    by_cases hupper : x ∈ upperHalfPlane
    · rw [indicator_of_mem hupper] at hx
      exact hx hzero
    · rw [indicator_of_notMem hupper] at hx
      exact hx rfl
  exact compactUpperWeakData_evenReflection_memSobolev_one
    (by simpa only [f₀] using hvalue)
    (by simpa only [g₀] using hfirst)
    (fun i ↦ (hcut i).1)
    hfcUpper hfc hgc

end SteklovLean.Costa.ArticleWeakHEvenSobolev

section AxiomCheck


end AxiomCheck
