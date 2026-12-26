module

public import SteklovLean.Costa.FlowEndMetric
public import SteklovLean.Costa.FlowNormalizedTrace

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open Complex Filter
open scoped Topology ContDiff ComplexConjugate

def CostaLipZero (f : ℂ → ℂ) : Prop :=
  f 0 = 0 ∧ ∃ K : ℝ, 0 ≤ K ∧ ∃ U ∈ 𝓝 (0 : ℂ),
    ∀ x ∈ U, ∀ y ∈ U, ‖f x - f y‖ ≤ K * ‖x - y‖

theorem CostaLipZero.smooth {f : ℂ → ℂ} (hf : ContDiffAt ℝ 1 f 0) (h : f 0 = 0) :
    CostaLipZero f := by
  obtain ⟨K,U,hU,hK⟩ := hf.exists_lipschitzOnWith
  refine ⟨h,K,K.coe_nonneg,U,hU,fun x hx y hy => ?_⟩
  simpa only [dist_eq_norm] using hK.dist_le_mul x hx y hy

lemma div_step {a b c d x y : ℂ} {K L : ℝ} (hk : 0 ≤ K) (hl : 0 ≤ L)
    (ha : ‖a‖ ≤ K * ‖x‖) (hd : ‖d‖ ≤ L * ‖y‖)
    (hab : ‖a-b‖ ≤ K * ‖x-y‖) (hcd : ‖c-d‖ ≤ L * ‖x-y‖) :
    ‖a*c/x - b*d/y‖ ≤ 3*K*L*‖x-y‖ := by
  have hax : ‖a/x‖ ≤ K := by
    by_cases h : x = 0
    · simpa [h] using hk
    rw [norm_div]
    exact (div_le_iff₀ (norm_pos_iff.mpr h)).mpr ha
  have hdy : ‖d/y‖ ≤ L := by
    by_cases h : y = 0
    · simpa [h] using hl
    rw [norm_div]
    exact (div_le_iff₀ (norm_pos_iff.mpr h)).mpr hd
  have hx : a/x*x = a := by
    by_cases h : x = 0
    · simp [h] at ha
      simp [ha]
    exact div_mul_cancel₀ _ h
  have hy : d/y*y = d := by
    by_cases h : y = 0
    · simp [h] at hd
      simp [hd]
    exact div_mul_cancel₀ _ h
  have he : a*c/x - b*d/y = a/x*(c-d) + (a-b)*(d/y) - (a/x)*(d/y)*(x-y) := by
    linear_combination (d/y) * hx - (a/x) * hy
  rw [he]
  refine (norm_sub_le _ _).trans ((add_le_add_left (norm_add_le _ _) _).trans ?_)
  simp only [norm_mul]
  calc
    _ ≤ K * (L * ‖x-y‖) + (K * ‖x-y‖) * L + K * L * ‖x-y‖ := by gcongr
    _ = _ := by ring

theorem CostaLipZero.mul_div {f g : ℂ → ℂ} (hf : CostaLipZero f) (hg : CostaLipZero g) :
    CostaLipZero (fun z => f z * g z / z) := by
  obtain ⟨hf₀,K,hk,U,hU,hf⟩ := hf
  obtain ⟨hg₀,L,hl,V,hV,hg⟩ := hg
  refine ⟨by simp,3*K*L,by positivity,U ∩ V,inter_mem hU hV,?_⟩
  intro x hx y hy
  apply div_step hk hl _ _ (hf x hx.1 y hy.1) (hg x hx.2 y hy.2)
  · simpa [hf₀] using hf x hx.1 0 (mem_of_mem_nhds hU)
  · simpa [hg₀] using hg y hy.2 0 (mem_of_mem_nhds hV)

theorem CostaLipZero.add {f g : ℂ → ℂ} (hf : CostaLipZero f) (hg : CostaLipZero g) :
    CostaLipZero (fun z => f z + g z) := by
  obtain ⟨hf₀,K,hk,U,hU,hf⟩ := hf
  obtain ⟨hg₀,L,hl,V,hV,hg⟩ := hg
  refine ⟨by simp [hf₀,hg₀],K+L,by positivity,U ∩ V,inter_mem hU hV,?_⟩
  intro x hx y hy
  rw [add_sub_add_comm,add_mul]
  exact (norm_add_le _ _).trans (add_le_add (hf x hx.1 y hy.1) (hg x hx.2 y hy.2))

theorem CostaLipZero.conj {f : ℂ → ℂ} (hf : CostaLipZero f) :
    CostaLipZero (fun z => conj (f z)) := by
  obtain ⟨hf₀,K,hk,U,hU,hf⟩ := hf
  refine ⟨by simp [hf₀],K,hk,U,hU,?_⟩
  intro x hx y hy
  rw [← map_sub,norm_conj]
  exact hf x hx y hy

theorem CostaLipZero.cubic {f g h b : ℂ → ℂ} (hf : CostaLipZero f) (hg : CostaLipZero g)
    (hh : CostaLipZero h) (hb : CostaLipZero b) :
    CostaLipZero (fun z => f z * g z * h z * b z / z ^ 3) := by
  convert ((hf.mul_div hg).mul_div hh).mul_div hb using 1
  funext z
  simp only [div_eq_mul_inv,← inv_pow]
  ring

theorem CostaLipZero.cubic_real {f g h b : ℂ → ℂ} (hf : CostaLipZero f) (hg : CostaLipZero g)
    (hh : CostaLipZero h) (hb : CostaLipZero b) :
    CostaLipZero (fun z => ((f z * g z * h z).re : ℂ) * (b z / z ^ 3)) := by
  have ht : CostaLipZero (fun z => b z / 2) := by
    obtain ⟨hb₀,K,hk,U,hU,hb⟩ := hb
    refine ⟨by simp [hb₀],K/‖(2 : ℂ)‖,by positivity,U,hU,?_⟩
    intro x hx y hy
    rw [← sub_div,norm_div,div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (hb x hx y hy) (norm_nonneg _)
  convert (hf.cubic hg hh ht).add (hf.conj.cubic hg.conj hh.conj ht) using 1
  funext z
  rw [Complex.re_eq_add_conj]
  simp only [map_mul]
  ring

theorem costaEndMetric_factor {a : ℂ} (ha : a ∈ ({0,1 / 2,I / 2} : Set ℂ))
    (x y : ℂ) (p q : ℝ) :
    ∃ H : ℂ → ℂ, CostaLipZero H ∧ ∀ᶠ w in 𝓝[≠] (0 : ℂ),
      let r := costaInverseCoverMetric (a+w)
      let D := fderiv ℝ costaEuclideanCover (a+w)
      costaMetricIncrement r (r • D x) (r • D y)
        (p • costaVerticalUnitDirection) (q • costaVerticalUnitDirection) =
        (conj w * conj w * H w).re := by
  obtain ⟨F,hf,h₀,h₂,he⟩ := costaEndPole_analytic ha
  let m := fun w => (costaPoleEnergy (F w))⁻¹
  let c := inner ℝ (p • costaVerticalUnitDirection) (q • costaVerticalUnitDirection)
  let H := fun w : ℂ => (m w : ℂ) * (q * (F w 2 * x) + p * (F w 2 * y) + c * w ^ 2)
  refine ⟨H,CostaLipZero.smooth ?_ (by simp [H,h₂]),?_⟩
  · have hm : ContDiffAt ℝ 1 m 0 :=
      ((costaPoleEnergy_smooth hf).inv (costaPoleEnergy_pos h₀).ne').of_le (by simp)
    have hm' : ContDiffAt ℝ 1 (fun w => (m w : ℂ)) 0 := ofRealCLM.contDiff.contDiffAt.comp 0 hm
    have hF : ContDiffAt ℝ 1 (fun w => F w 2) 0 := (hf 2).contDiffAt.restrict_scalars ℝ
    unfold H
    fun_prop
  filter_upwards [self_mem_nhdsWithin,costaEnd_regular_germ ha] with w hw hz
  dsimp only [costaMetricIncrement]
  rw [real_inner_smul_right,real_inner_smul_left _ _ p,costaVerticalUnitDirection_inner,
    real_inner_comm _ costaVerticalUnitDirection,costaVerticalUnitDirection_inner,
    costaPoleTangent_component hw hz (he w hw),costaPoleTangent_component hw hz (he w hw),
    costaInverseCoverMetric_pole hw hz (he w hw)]
  have ht : conj w * conj w * H w =
      (q : ℂ) * m w * (conj w ^ 2 * F w 2 * x) +
      (p : ℂ) * m w * (conj w ^ 2 * F w 2 * y) +
      (normSq w : ℂ) ^ 2 * m w * c := by
    unfold H
    rw [← Complex.mul_conj]
    ring
  rw [ht,← ofReal_pow,← ofReal_mul,← ofReal_mul,← ofReal_mul,← ofReal_mul]
  simp only [add_re,re_ofReal_mul,ofReal_re,m,c]
  ring

open scoped RealInnerProductSpace


end SteklovLean.Costa
