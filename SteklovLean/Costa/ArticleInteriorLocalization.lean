module

public import SteklovLean.Costa.ArticleInteriorWeakJacobi

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open MeasureTheory Set Manifold Complex
open scoped NNReal ENNReal ContDiff RealInnerProductSpace
set_option maxHeartbeats 2000000

local notation "T" => CostaParameterTorus
local notation "L" => CostaTorusHaarL2
local notation "μ" => costaTorusHaarProbability
local notation "D" => costaCompactDirectionalDerivativeContinuous
local notation "A" => costaCompactC2ContinuousInclusion
local notation "ι" => costaContinuousToHaarL2

def costaArticleHaarMul (a : C(T,ℝ)) (u : L) : L :=
  ((ContinuousMap.memLp (p := ∞) μ ℝ a).fun_mul (r := 2) (Lp.memLp u)).toLp (fun q => a q * u q)

theorem costaArticleHaarMul_pair (a b : C(T,ℝ)) (u : L) :
    inner ℝ (ι b) (costaArticleHaarMul a u) = inner ℝ (ι (a*b)) u := by
  have h : costaArticleHaarMul a u =ᵐ[μ] fun q => a q * u q :=
    ((ContinuousMap.memLp (p := ∞) μ ℝ a).fun_mul (r := 2) (Lp.memLp u)).coeFn_toLp
  rw [L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [h,costaContinuousToHaarL2_coeFn b,costaContinuousToHaarL2_coeFn (a*b)]
    with q hx hy hz
  rw [hx,hy,hz,ContinuousMap.mul_apply,Real.inner_apply,Real.inner_apply]
  ring

lemma deriv_two (w : costaCompactC2ScalarDomain)
    (hw : ContDiff ℝ 4 (w.val ∘ costaTorusProjection)) (v : ℂ) :
    ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) 2 (D w v) := by
  intro q
  apply contMDiffAt_iff.mpr
  refine ⟨(D w v).continuous.continuousAt,?_⟩
  have hD : ContDiffAt ℝ 2 (fderiv ℝ (w.val ∘ costaTorusProjection)) (Quotient.out q) :=
    hw.contDiffAt.fderiv_right (by norm_num)
  have hv : ContDiffAt ℝ 2 (fun z ↦ fderiv ℝ (w.val ∘ costaTorusProjection) z v)
      (Quotient.out q) := hD.clm_apply contDiffAt_const
  apply ContDiffAt.contDiffWithinAt
  convert! hv using 1
  · funext z
    change costaCompactScalarDirectionalDerivative w.val v ((costaTorusChart q).symm z) = _
    rw [costaTorusChart_symm]
    exact costaCompactScalarDirectionalDerivative_lift w.val v z
  · exact costaTorusChart_apply q

local notation "Δc" => costaCompactLaplacianContinuousOperator
local notation "Z" => costaPhysicalHoleZeroExtension

variable (H : HoffmanMeeks1985CostaEmbeddedness) (s : ℝ) (hs : 0 < s)
    (ha : s < costaBoundaryAtlasRadius H) (hn : s < costaBoundaryNormalRadius H)
    (α : ℝ≥0) (U : costaArticlePhysicalHoleEnergyCompletion H s hs ha hn α)

lemma test_derivative (t : costaCompactC2ScalarDomain)
    (ht : tsupport t.val ⊆ interior (costaPhysicalHoleDomain s))
    (v : ℂ) (hv : ‖v‖ = 1) :
    inner ℝ (ι (D t v)) (Z s (costaArticlePhysicalHoleCompletedValueL2 H s hs ha hn α U)) =
      -inner ℝ (ι (A t)) (Z s
        (costaArticlePhysicalHoleCompletedGradientDirectionL2 H s hs ha hn α v hv U)) := by
  rw [costaPhysicalHoleZeroExtension_pairing,costaPhysicalHoleZeroExtension_pairing,
    real_inner_comm,real_inner_comm _ (costaPhysicalHoleValueL2 s ((A t).comp _))]
  exact costaArticlePhysicalHoleCompleted_quotientWeakGradient H s hs ha hn α
    (A t) t.property ht v hv U

lemma product_identity (w u : costaCompactC2ScalarDomain)
    (hw : ContDiff ℝ 4 (w.val ∘ costaTorusProjection)) :
    let t := fun v => costaCompactScalarMultiply
      (⟨D w v,deriv_two w hw v⟩ : costaCompactC2ScalarDomain) u
    Δc (costaCompactScalarMultiply w u) =
      A w * Δc u - Δc w * A u + (2 : ℝ) • (D (t 1) 1 + D (t I) I) := by
  intro t
  have he (v : ℂ) (q : T) :
      D (t v) v q =
        costaCompactScalarDirectionalDerivative (D w v) v q * u.val q +
        D w v q * D u v q :=
    costaCompactScalarDirectionalDerivative_mul (D w v) u.val
      ((deriv_two w hw v).of_le (by norm_num)) (u.property.of_le (by norm_num)) v q
  ext q
  simp only [ContinuousMap.add_apply,ContinuousMap.sub_apply,ContinuousMap.mul_apply,
    ContinuousMap.smul_apply,smul_eq_mul,he]
  change costaCompactScalarLaplacian (costaCompactScalarMultiply w u) q =
    w.val q * costaCompactScalarLaplacian u q - costaCompactScalarLaplacian w q * u.val q + _
  rw [costaCompactScalarLaplacian_multiply,costaCompactScalarLaplacian_eq_directional_trace w]
  simp only [costaCompactDirectionalDerivativeContinuous,ContinuousMap.coe_mk]
  ring

local notation "M" => costaArticleHaarMul
local notation "P" => costaHaarPotentialMultiplication

lemma potential_pair (x y : L) :
    inner ℝ (P x) y = inner ℝ x (P y) := by
  rw [L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [costaHaarPotentialMultiplication_ae x,costaHaarPotentialMultiplication_ae y]
    with q hx hy
  rw [hx,hy,Real.inner_apply,Real.inner_apply]
  ring

lemma fourier_graph (x y : L)
    (he : ∀ u : costaCompactC2ScalarDomain, ContDiff ℝ 4 (u.val ∘ costaTorusProjection) →
      inner ℝ (ι (Δc u)) x = inner ℝ (ι (A u)) y) :
    (x,y) ∈ costaHaarLaplacianClosedRealization.graph := by
  apply (costaHaarLaplacianClosed_mem_graph_iff_fourier x y).mpr
  intro n
  have hc : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) 4 (costaCompactFourierCosine n).val :=
    (Complex.reCLM.contMDiff.comp (contMDiff_costaComplexFourierCharacter n)).of_le (by norm_num)
  have hi : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) 4 (costaCompactFourierSine n).val :=
    (Complex.imCLM.contMDiff.comp (contMDiff_costaComplexFourierCharacter n)).of_le (by norm_num)
  have hp := contMDiff_costaTorusProjection.of_le (show (4 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) by norm_num)
  have hr := he (costaCompactFourierCosine n) (contMDiff_iff_contDiff.mp (hc.comp hp))
  have hs' := he (costaCompactFourierSine n) (contMDiff_iff_contDiff.mp (hi.comp hp))
  change inner ℝ (costaCompactLaplacianHaarL2Operator (costaCompactFourierCosine n)) x =
    inner ℝ (costaHaarFourierCosine n) y at hr
  change inner ℝ (costaCompactLaplacianHaarL2Operator (costaCompactFourierSine n)) x =
    inner ℝ (costaHaarFourierSine n) y at hs'
  rw [costaCompactLaplacianHaarL2Operator_fourierCosine,real_inner_smul_left] at hr
  rw [costaCompactLaplacianHaarL2Operator_fourierSine,real_inner_smul_left] at hs'
  apply Complex.ext <;>
    simp only [Complex.mul_re,Complex.mul_im,Complex.neg_re,Complex.neg_im,Complex.ofReal_re,
      Complex.ofReal_im,costaRealHaarFourierCoefficients_re,costaRealHaarFourierCoefficients_im,
      ← hr,← hs'] <;> ring

theorem costaArticle_localized_graph
    (hl : α ≤ 1) (F : L)
    (he : ∀ u : costaCompactC2ScalarDomain, MemHolder α (costaCompactC2Hessian u) →
      tsupport u.val ⊆ interior (costaPhysicalHoleDomain s) →
      inner ℝ (costaCompactJacobiHaarL2Operator u)
        (Z s (costaArticlePhysicalHoleCompletedValueL2 H s hs ha hn α U)) =
      inner ℝ (ι (A u)) F)
    (w : costaCompactC2ScalarDomain) (hw : ContDiff ℝ 4 (w.val ∘ costaTorusProjection))
    (hsupp : tsupport w.val ⊆ interior (costaPhysicalHoleDomain s)) :
    let X := Z s (costaArticlePhysicalHoleCompletedValueL2 H s hs ha hn α U)
    let G := fun v hv => Z s
      (costaArticlePhysicalHoleCompletedGradientDirectionL2 H s hs ha hn α v hv U)
    (M (A w) X, M (A w) (F - P X) + M (Δc w) X +
      (2 : ℝ) • (M (D w 1) (G 1 (by simp)) + M (D w I) (G I (by simp)))) ∈
      costaHaarLaplacianClosedRealization.graph := by
  intro X G
  apply fourier_graph
  intro u hu
  let t := fun v => costaCompactScalarMultiply
    (⟨D w v,deriv_two w hw v⟩ : costaCompactC2ScalarDomain) u
  have hg (v : ℂ) (hv : ‖v‖ = 1) :
      inner ℝ (ι (D (t v) v)) X = -inner ℝ (ι (D w v * A u)) (G v hv) := by
    have ht : tsupport (t v).val ⊆ interior (costaPhysicalHoleDomain s) :=
      tsupport_mul_subset_left.trans
        ((costaCompactScalarDirectionalDerivative_tsupport_subset (A w) v).trans hsupp)
    exact test_derivative H s hs ha hn α U (t v) ht v hv
  have hj := he (costaCompactScalarMultiply w u)
    (costaCompactC4_hessian_memHolder (costaCompactScalarMultiply w u) (hw.mul hu) α hl)
    (tsupport_mul_subset_left.trans hsupp)
  rw [costaCompactJacobiHaarL2Operator_eq_laplacian_add_potential,inner_add_left,potential_pair] at hj
  change inner ℝ (ι (Δc (costaCompactScalarMultiply w u))) X +
    inner ℝ (ι (A w * A u)) (P X) = inner ℝ (ι (A w * A u)) F at hj
  rw [product_identity w u hw,map_add,map_sub,map_smul,map_add,inner_add_left,
    inner_sub_left,real_inner_smul_left,inner_add_left] at hj
  rw [costaArticleHaarMul_pair,inner_add_right,inner_add_right,real_inner_smul_right,
    inner_add_right,costaArticleHaarMul_pair,costaArticleHaarMul_pair,costaArticleHaarMul_pair,
    costaArticleHaarMul_pair,inner_sub_right]
  linarith only [hj,hg 1 (by simp),hg I (by simp)]

lemma cutoff (K : Set T) (hk : IsCompact K)
    (hi : K ⊆ interior (costaPhysicalHoleDomain s)) :
    ∃ w : costaCompactC2ScalarDomain, ContDiff ℝ 4 (w.val ∘ costaTorusProjection) ∧
      tsupport w.val ⊆ interior (costaPhysicalHoleDomain s) ∧ ∀ q ∈ K, w.val q = 1 := by
  obtain ⟨B,hB,hkB,hBi⟩ := normal_exists_closure_subset hk.isClosed isOpen_interior hi
  obtain ⟨b,h1,h0,_⟩ := exists_contMDiffMap_one_nhds_of_subset_interior
    𝓘(ℝ, ℂ) (n := 4) hk.isClosed (show K ⊆ interior B by rwa [hB.interior_eq])
  refine ⟨⟨b,b.contMDiff.of_le (by norm_num)⟩,?_,?_,fun q hq => h1.self_of_nhdsSet q hq⟩
  · exact contMDiff_iff_contDiff.mp (b.contMDiff.comp
      (contMDiff_costaTorusProjection.of_le (by norm_num)))
  · exact (closure_mono (show Function.support (⇑b) ⊆ B from
      fun x hx => by_contra fun h => hx (h0 x h))).trans hBi

theorem costaArticle_interior_holder (H : HoffmanMeeks1985CostaEmbeddedness) :
    ∃ δ > 0, ∀ s (hs : 0 < s), s < δ →
      ∀ (ha : s < costaBoundaryAtlasRadius H) (hn : s < costaBoundaryNormalRadius H)
        (α : ℝ≥0), α ≤ 1 → ∀ (m : ℝ) (hm : 0 < m)
        (hf : ∀ q : CostaPhysicalHoleBoundary s, m ≤ Real.exp (costaConformalLogFactor
          (costaPhysicalBoundaryToRegular H s ha q)))
        (f : C(CostaPhysicalHoleCarrier s,ℝ)) (g : C(CostaPhysicalHoleBoundary s,ℝ))
        (U : costaArticlePhysicalHoleEnergyCompletion H s hs ha hn α),
      let V := costaArticlePhysicalHoleCompletedValueL2 H s hs ha hn α
      (∀ v, inner ℝ U v - (costaCompactifiedPotentialSup + 1) * inner ℝ (V U) (V v) =
        (costaArticlePhysicalHoleMixedForcing H s hs ha hn m hm hf α (-f) g).fromCompletion v) →
      ∀ K : Set T, IsCompact K → K ⊆ interior (costaPhysicalHoleDomain s) →
        ∃ p : C(T,ℝ), (∀ β : ℝ≥0, β < 1 → MemHolder β p) ∧
          ∀ᵐ q ∂costaPhysicalHoleFlatAreaMeasure s, q.val ∈ K → V U q = p q.val := by
  let R := costaArticle_interior_weak_jacobi H
  refine ⟨R.choose,R.choose_spec.1,?_⟩
  intro s hs hd ha hn α hl m hm hf f g U V he K hk hi
  obtain ⟨w,hw,hsp,h1⟩ := cutoff s K hk hi
  have hg := costaArticle_localized_graph H s hs ha hn α U hl (Z s (costaPhysicalHoleValueL2 s f))
    (R.choose_spec.2 s hs hd ha hn α m hm hf f g U he) w hw hsp
  let X := Z s (V U)
  let y := M (A w) X
  have hy : y ∈ costaHaarLaplacianClosedRealization.domain :=
    LinearPMap.mem_domain_of_mem_graph hg
  let p := costaClosedDomainContinuousRepresentative y
  refine ⟨p,fun β hβ => costaClosedDomainContinuousRepresentative_memHolder β hβ y hy,?_⟩
  have hp : ι p = y := costaClosedDomainContinuousRepresentative_toLp y hy
  have hmul : y =ᵐ[μ] fun q => A w q * X q :=
    ((ContinuousMap.memLp (p := ∞) μ ℝ (A w)).fun_mul (r := 2) (Lp.memLp X)).coeFn_toLp
  have hpeq := costaContinuousToHaarL2_coeFn p
  rw [hp] at hpeq
  have h := ae_restrict_of_ae (s := costaPhysicalHoleDomain s) (hmul.symm.trans hpeq)
  have hem := MeasurableEmbedding.subtype_coe (costaPhysicalHoleDomain_isClosed s).measurableSet
  rw [← costaPhysicalHoleFlatAreaMeasure_map_subtypeVal,hem.ae_map_iff] at h
  filter_upwards [h,costaPhysicalHoleZeroExtension_inside s (V U)] with q hq hx
  intro hK
  change w.val q.val * Z s (V U) q.val = p q.val at hq
  rwa [h1 _ hK,one_mul,hx] at hq

end SteklovLean.Costa
