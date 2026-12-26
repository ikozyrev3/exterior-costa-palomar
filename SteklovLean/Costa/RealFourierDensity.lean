module

public import SteklovLean.Costa.CompactHaarL2Bridge
public import SteklovLean.Costa.FourierLaplacian

@[expose] public section

/-! Density of actual real trigonometric C2 functions in actual Haar L2. -/
noncomputable section
namespace SteklovLean.Costa
open MeasureTheory Filter
open scoped ENNReal Topology

def costaHaarL2Complexification : CostaTorusHaarL2 →L[ℝ] CostaTorusComplexHaarL2 :=
  Complex.ofRealCLM.compLpL 2 costaTorusHaarProbability

def costaComplexHaarL2RealPart : CostaTorusComplexHaarL2 →L[ℝ] CostaTorusHaarL2 :=
  Complex.reCLM.compLpL 2 costaTorusHaarProbability

lemma costaComplexHaarL2RealPart_complexification (u : CostaTorusHaarL2) :
    costaComplexHaarL2RealPart (costaHaarL2Complexification u) = u := by
  apply Lp.ext
  filter_upwards [Complex.reCLM.coeFn_compLpL
    (costaHaarL2Complexification u), Complex.ofRealCLM.coeFn_compLpL u] with q hq hq'
  change (costaComplexHaarL2RealPart (costaHaarL2Complexification u)) q =
    (costaHaarL2Complexification u q).re at hq
  change costaHaarL2Complexification u q = (u q : ℂ) at hq'
  simp [hq, hq']

def costaHaarFourierCosine (n : Fin 2 → ℤ) : CostaTorusHaarL2 :=
  costaCompactC2ToHaarL2 (costaCompactFourierCosine n)

def costaHaarFourierSine (n : Fin 2 → ℤ) : CostaTorusHaarL2 :=
  costaCompactC2ToHaarL2 (costaCompactFourierSine n)

lemma costaHaarFourierCosine_ae (n : Fin 2 → ℤ) :
    costaHaarFourierCosine n =ᵐ[costaTorusHaarProbability]
      fun q ↦ (costaComplexFourierCharacter n q).re :=
  costaContinuousToHaarL2_coeFn (costaCompactC2ContinuousInclusion (costaCompactFourierCosine n))

lemma costaHaarFourierSine_ae (n : Fin 2 → ℤ) :
    costaHaarFourierSine n =ᵐ[costaTorusHaarProbability]
      fun q ↦ (costaComplexFourierCharacter n q).im :=
  costaContinuousToHaarL2_coeFn (costaCompactC2ContinuousInclusion (costaCompactFourierSine n))

lemma costaComplexHaarL2RealPart_smul_fourier (c : ℂ) (n : Fin 2 → ℤ) :
    costaComplexHaarL2RealPart (c • costaHaarComplexFourierBasis n) =
      c.re • costaHaarFourierCosine n - c.im • costaHaarFourierSine n := by
  apply Lp.ext
  filter_upwards [Complex.reCLM.coeFn_compLpL (c • costaHaarComplexFourierBasis n),
    Lp.coeFn_smul c (costaHaarComplexFourierBasis n), costaHaarComplexFourierBasis_ae n,
    costaHaarFourierCosine_ae n, costaHaarFourierSine_ae n,
    Lp.coeFn_sub (c.re • costaHaarFourierCosine n) (c.im • costaHaarFourierSine n),
    Lp.coeFn_smul c.re (costaHaarFourierCosine n),
    Lp.coeFn_smul c.im (costaHaarFourierSine n)] with q hR hc hn hcos hsin hsub hsmc hsms
  change costaComplexHaarL2RealPart (c • costaHaarComplexFourierBasis n) q =
    ((c • costaHaarComplexFourierBasis n) q).re at hR
  simp only [hR, hsub, Pi.sub_apply, hsmc, hsms, hc, Pi.smul_apply, smul_eq_mul,
    hn, hcos, hsin, Complex.mul_re]

def costaRealTrigonometricSpan : Submodule ℝ CostaTorusHaarL2 :=
  Submodule.span ℝ (Set.range costaHaarFourierCosine ∪ Set.range costaHaarFourierSine)

lemma costaHaarFourierCosine_mem_span (n : Fin 2 → ℤ) :
    costaHaarFourierCosine n ∈ costaRealTrigonometricSpan :=
  Submodule.subset_span (Or.inl ⟨n, rfl⟩)

lemma costaHaarFourierSine_mem_span (n : Fin 2 → ℤ) :
    costaHaarFourierSine n ∈ costaRealTrigonometricSpan :=
  Submodule.subset_span (Or.inr ⟨n, rfl⟩)

lemma costaRealFourier_hasSum (u : CostaTorusHaarL2) :
    HasSum (fun n ↦
      (costaHaarComplexFourierBasis.repr (costaHaarL2Complexification u) n).re •
        costaHaarFourierCosine n -
      (costaHaarComplexFourierBasis.repr (costaHaarL2Complexification u) n).im •
        costaHaarFourierSine n) u := by
  have h := costaComplexHaarL2RealPart.hasSum
    (costaHaarComplexFourierBasis_hasSum (costaHaarL2Complexification u))
  simpa only [costaComplexHaarL2RealPart_smul_fourier,
    costaComplexHaarL2RealPart_complexification] using h

lemma costaRealTrigonometricSpan_dense :
    costaRealTrigonometricSpan.topologicalClosure = ⊤ := by
  rw [eq_top_iff]
  intro u _
  refine mem_closure_of_tendsto (costaRealFourier_hasSum u) (Eventually.of_forall ?_)
  intro s
  exact costaRealTrigonometricSpan.sum_mem fun n _ ↦
    costaRealTrigonometricSpan.sub_mem
      (costaRealTrigonometricSpan.smul_mem _ (costaHaarFourierCosine_mem_span n))
      (costaRealTrigonometricSpan.smul_mem _ (costaHaarFourierSine_mem_span n))

end SteklovLean.Costa
