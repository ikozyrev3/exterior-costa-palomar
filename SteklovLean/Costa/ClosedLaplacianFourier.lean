module

public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Normed.Lp.LpEquiv
public import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative
public import Mathlib.Analysis.Normed.Operator.Fredholm.Basic
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
public import SteklovLean.Costa.HaarJacobiSelfAdjoint

@[expose] public section

/-! Exact Fourier readings of the true closed Laplacian graph. -/
noncomputable section
namespace SteklovLean.Costa
open MeasureTheory
open scoped Topology ENNReal RealInnerProductSpace

def costaRealHaarFourierCoefficients :
    CostaTorusHaarL2 →L[ℝ] lp (fun _ : Fin 2 → ℤ ↦ ℂ) 2 :=
  (costaHaarComplexFourierBasis.repr.toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ).comp
    costaHaarL2Complexification

lemma costaRealHaarFourierCoefficients_re (u : CostaTorusHaarL2) (n : Fin 2 → ℤ) :
    (costaRealHaarFourierCoefficients u n).re = inner ℝ (costaHaarFourierCosine n) u := by
  change (costaHaarComplexFourierBasis.repr (costaHaarL2Complexification u) n).re = _
  rw [HilbertBasis.repr_apply_apply, L2.inner_def, ← Complex.reCLM_apply,
    ← Complex.reCLM.integral_comp_comm (L2.integrable_inner (𝕜 := ℂ) (costaHaarComplexFourierBasis n) (costaHaarL2Complexification u)),
    L2.inner_def]
  apply integral_congr_ae
  filter_upwards [costaHaarComplexFourierBasis_ae n, costaHaarFourierCosine_ae n,
    Complex.ofRealCLM.coeFn_compLpL u] with q hn hcos hu
  change costaHaarL2Complexification u q = (u q : ℂ) at hu
  simp [hn, hcos, hu, RCLike.inner_apply]

lemma costaRealHaarFourierCoefficients_im (u : CostaTorusHaarL2) (n : Fin 2 → ℤ) :
    (costaRealHaarFourierCoefficients u n).im = -inner ℝ (costaHaarFourierSine n) u := by
  change (costaHaarComplexFourierBasis.repr (costaHaarL2Complexification u) n).im = _
  rw [HilbertBasis.repr_apply_apply, L2.inner_def, ← Complex.imCLM_apply,
    ← Complex.imCLM.integral_comp_comm (L2.integrable_inner (𝕜 := ℂ) (costaHaarComplexFourierBasis n) (costaHaarL2Complexification u)),
    L2.inner_def, ← integral_neg]
  apply integral_congr_ae
  filter_upwards [costaHaarComplexFourierBasis_ae n, costaHaarFourierSine_ae n,
    Complex.ofRealCLM.coeFn_compLpL u] with q hn hsin hu
  change costaHaarL2Complexification u q = (u q : ℂ) at hu
  simp [hn, hsin, hu, RCLike.inner_apply]

lemma costaRealHaarFourierCoefficients_injective :
    Function.Injective costaRealHaarFourierCoefficients := by
  intro u v huv
  have h : costaHaarL2Complexification u = costaHaarL2Complexification v :=
    costaHaarComplexFourierBasis.repr.injective huv
  calc
    u = costaComplexHaarL2RealPart (costaHaarL2Complexification u) :=
      (costaComplexHaarL2RealPart_complexification u).symm
    _ = costaComplexHaarL2RealPart (costaHaarL2Complexification v) := congrArg _ h
    _ = v := costaComplexHaarL2RealPart_complexification v

lemma costaHaarLaplacianClosed_fourierCosine_pairing
    (u : costaHaarLaplacianClosedRealization.domain) (n : Fin 2 → ℤ) :
    inner ℝ (costaHaarFourierCosine n) (costaHaarLaplacianClosedRealization u) =
      -costaFourierLaplacianEigenvalue n * inner ℝ (costaHaarFourierCosine n) (u : CostaTorusHaarL2) := by
  obtain ⟨v, hv⟩ := (costaHaarLaplacianClosedRealization.mem_graph_iff').mp
    (costaHaarLaplacianClosedRealization_fourierCosine_graph n)
  have he := costaHaarLaplacianClosedRealization_formal_symmetric v u
  have hvc := congrArg Prod.fst hv
  have hDv := congrArg Prod.snd hv
  change (v : CostaTorusHaarL2) = costaHaarFourierCosine n at hvc
  change costaHaarLaplacianClosedRealization v =
    -costaFourierLaplacianEigenvalue n • costaHaarFourierCosine n at hDv
  rw [hDv, hvc, real_inner_smul_left] at he
  exact he.symm

lemma costaHaarLaplacianClosed_fourierSine_pairing
    (u : costaHaarLaplacianClosedRealization.domain) (n : Fin 2 → ℤ) :
    inner ℝ (costaHaarFourierSine n) (costaHaarLaplacianClosedRealization u) =
      -costaFourierLaplacianEigenvalue n * inner ℝ (costaHaarFourierSine n) (u : CostaTorusHaarL2) := by
  obtain ⟨v, hv⟩ := (costaHaarLaplacianClosedRealization.mem_graph_iff').mp
    (costaHaarLaplacianClosedRealization_fourierSine_graph n)
  have he := costaHaarLaplacianClosedRealization_formal_symmetric v u
  have hvc := congrArg Prod.fst hv
  have hDv := congrArg Prod.snd hv
  change (v : CostaTorusHaarL2) = costaHaarFourierSine n at hvc
  change costaHaarLaplacianClosedRealization v =
    -costaFourierLaplacianEigenvalue n • costaHaarFourierSine n at hDv
  rw [hDv, hvc, real_inner_smul_left] at he
  exact he.symm

lemma costaHaarLaplacianClosed_fourierCoefficients
    (u : costaHaarLaplacianClosedRealization.domain) (n : Fin 2 → ℤ) :
    costaRealHaarFourierCoefficients (costaHaarLaplacianClosedRealization u) n =
      -(costaFourierLaplacianEigenvalue n : ℂ) *
        costaRealHaarFourierCoefficients (u : CostaTorusHaarL2) n := by
  apply Complex.ext
  · simp only [costaRealHaarFourierCoefficients_re, Complex.mul_re, Complex.neg_re,
      Complex.ofReal_re, Complex.neg_im, Complex.ofReal_im, neg_zero, zero_mul, sub_zero]
    exact costaHaarLaplacianClosed_fourierCosine_pairing u n
  · simp only [costaRealHaarFourierCoefficients_im, Complex.mul_im, Complex.neg_re,
      Complex.ofReal_re, Complex.neg_im, Complex.ofReal_im, neg_zero, zero_mul, add_zero]
    rw [costaHaarLaplacianClosed_fourierSine_pairing]
    ring

lemma costaRealFourier_synthesis_hasSum (a : lp (fun _ : Fin 2 → ℤ ↦ ℂ) 2) :
    HasSum (fun n ↦ (a n).re • costaHaarFourierCosine n - (a n).im • costaHaarFourierSine n)
      (costaComplexHaarL2RealPart (costaHaarComplexFourierBasis.repr.symm a)) := by
  have h := costaComplexHaarL2RealPart.hasSum (costaHaarComplexFourierBasis.hasSum_repr_symm a)
  simpa only [costaComplexHaarL2RealPart_smul_fourier] using! h

lemma costaHaarLaplacianClosed_realFourier_mode_graph (a : ℂ) (n : Fin 2 → ℤ) :
    (a.re • costaHaarFourierCosine n - a.im • costaHaarFourierSine n,
      (-(costaFourierLaplacianEigenvalue n : ℂ) * a).re • costaHaarFourierCosine n -
        (-(costaFourierLaplacianEigenvalue n : ℂ) * a).im • costaHaarFourierSine n) ∈
      costaHaarLaplacianClosedRealization.graph := by
  have h := costaHaarLaplacianClosedRealization.graph.sub_mem
    (costaHaarLaplacianClosedRealization.graph.smul_mem a.re
      (costaHaarLaplacianClosedRealization_fourierCosine_graph n))
    (costaHaarLaplacianClosedRealization.graph.smul_mem a.im
      (costaHaarLaplacianClosedRealization_fourierSine_graph n))
  convert! h using 1
  apply Prod.ext
  · rfl
  · simp only [Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im,
      Complex.ofReal_re, Complex.ofReal_im, neg_zero, zero_mul, sub_zero, add_zero,
      Prod.smul_mk, Prod.snd_sub]
    module

lemma costaHaarLaplacianClosed_mem_domain_iff_fourier (f : CostaTorusHaarL2) :
    f ∈ costaHaarLaplacianClosedRealization.domain ↔
      Memℓp (fun n ↦ -(costaFourierLaplacianEigenvalue n : ℂ) *
        costaRealHaarFourierCoefficients f n) 2 := by
  constructor
  · intro hf
    let u : costaHaarLaplacianClosedRealization.domain := ⟨f, hf⟩
    have he : (fun n ↦ -(costaFourierLaplacianEigenvalue n : ℂ) *
        costaRealHaarFourierCoefficients f n) =
        (costaRealHaarFourierCoefficients (costaHaarLaplacianClosedRealization u) : (Fin 2 → ℤ) → ℂ) :=
      funext (fun n ↦ (costaHaarLaplacianClosed_fourierCoefficients u n).symm)
    rw [he]
    exact (costaRealHaarFourierCoefficients (costaHaarLaplacianClosedRealization u)).property
  · intro hf
    let a : lp (fun _ : Fin 2 → ℤ ↦ ℂ) 2 :=
      ⟨fun n ↦ -(costaFourierLaplacianEigenvalue n : ℂ) *
        costaRealHaarFourierCoefficients f n, hf⟩
    let g := costaComplexHaarL2RealPart (costaHaarComplexFourierBasis.repr.symm a)
    have hF := costaRealFourier_hasSum f
    have hG := costaRealFourier_synthesis_hasSum a
    have hp := hF.prodMk hG
    have hg : (f, g) ∈ costaHaarLaplacianClosedRealization.graph := by
      apply costaHaarLaplacianClosedRealization_isClosed.mem_of_tendsto hp
      apply Filter.Eventually.of_forall
      intro t
      apply costaHaarLaplacianClosedRealization.graph.sum_mem
      intro n _
      exact costaHaarLaplacianClosed_realFourier_mode_graph
        (costaRealHaarFourierCoefficients f n) n
    exact LinearPMap.mem_domain_of_mem_graph hg

lemma costaHaarLaplacianClosed_mem_graph_iff_fourier (f g : CostaTorusHaarL2) :
    (f, g) ∈ costaHaarLaplacianClosedRealization.graph ↔
      ∀ n, costaRealHaarFourierCoefficients g n =
        -(costaFourierLaplacianEigenvalue n : ℂ) * costaRealHaarFourierCoefficients f n := by
  constructor
  · intro h
    obtain ⟨u, hu⟩ := (costaHaarLaplacianClosedRealization.mem_graph_iff').mp h
    have hf := congrArg Prod.fst hu
    have hg := congrArg Prod.snd hu
    change (u : CostaTorusHaarL2) = f at hf
    change costaHaarLaplacianClosedRealization u = g at hg
    intro n
    simpa only [hf, hg] using costaHaarLaplacianClosed_fourierCoefficients u n
  · intro h
    have he : (fun n ↦ -(costaFourierLaplacianEigenvalue n : ℂ) *
        costaRealHaarFourierCoefficients f n) =
        (costaRealHaarFourierCoefficients g : (Fin 2 → ℤ) → ℂ) :=
      funext (fun n ↦ (h n).symm)
    have hf : f ∈ costaHaarLaplacianClosedRealization.domain :=
      (costaHaarLaplacianClosed_mem_domain_iff_fourier f).mpr (by
        rw [he]
        exact (costaRealHaarFourierCoefficients g).property)
    let u : costaHaarLaplacianClosedRealization.domain := ⟨f, hf⟩
    have hg : costaHaarLaplacianClosedRealization u = g := by
      apply costaRealHaarFourierCoefficients_injective
      apply lp.ext
      funext n
      rw [costaHaarLaplacianClosed_fourierCoefficients]
      exact (h n).symm
    simpa only [hg] using costaHaarLaplacianClosedRealization.mem_graph u


lemma costaHaarL2Complexification_norm (u : CostaTorusHaarL2) :
    ‖costaHaarL2Complexification u‖ = ‖u‖ := by
  have hn : ∀ᵐ q ∂costaTorusHaarProbability, ‖costaHaarL2Complexification u q‖ = ‖u q‖ := by
    filter_upwards [Complex.ofRealCLM.coeFn_compLpL u] with q hq
    change costaHaarL2Complexification u q = (u q : ℂ) at hq
    rw [hq, Complex.norm_real, Real.norm_eq_abs]
  exact le_antisymm (Lp.norm_le_norm_of_ae_le (hn.mono fun _ h ↦ h.le))
    (Lp.norm_le_norm_of_ae_le (hn.mono fun _ h ↦ h.symm.le))

lemma costaRealHaarFourierCoefficients_norm (u : CostaTorusHaarL2) :
    ‖costaRealHaarFourierCoefficients u‖ = ‖u‖ := by
  change ‖costaHaarComplexFourierBasis.repr (costaHaarL2Complexification u)‖ = _
  rw [costaHaarComplexFourierBasis.repr.norm_map, costaHaarL2Complexification_norm]


end SteklovLean.Costa
