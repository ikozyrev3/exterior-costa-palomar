module

public import SteklovLean.Costa.CatenoidHorizontal

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open Complex Filter
open scoped Topology

def costaHalfPoleDen (w : ℂ) : ℂ :=
  4 * costaHalfWpFactor w * (wp (1 / 2 + w) + e₁)

lemma costaHalfPoleDen_ne : costaHalfPoleDen 0 ≠ 0 := by
  unfold costaHalfPoleDen
  rw [costaHalfWpFactor_zero,add_zero]
  change 4 * (2 * e₁ ^ 2) * (e₁ + e₁) ≠ 0
  rw [← two_mul]
  have := e₁_ne_zero
  exact mul_ne_zero (mul_ne_zero (by norm_num) (mul_ne_zero (by norm_num)
    (pow_ne_zero 2 this))) (mul_ne_zero (by norm_num) this)

lemma costaHalfPoleDen_eq (w : ℂ) :
    saddleDenominator (1 / 2 + w) = w ^ 2 * costaHalfPoleDen w := by
  unfold saddleDenominator costaHalfPoleDen
  rw [sq_sub_sq,wp_half_factor]
  ring

def costaHalfPoleDifferential (w : ℂ) : Fin 3 → ℂ :=
  ![(w ^ 2 * wp (1 / 2 + w) - costaA ^ 2 / costaHalfPoleDen w) / 2,
    I * (w ^ 2 * wp (1 / 2 + w) + costaA ^ 2 / costaHalfPoleDen w) / 2,
    costaA * (w * costaHalfWpPrimeFactor w) / costaHalfPoleDen w]

lemma costaHalfPoleDifferential_analytic (j : Fin 3) :
    AnalyticAt ℂ (fun w => costaHalfPoleDifferential w j) 0 := by
  have ho : AnalyticAt ℂ wp ((1 / 2 : ℂ) + 0) := by simpa using analyticAt_wp_half
  have hp : AnalyticAt ℂ (fun w : ℂ => wp (1 / 2 + w)) 0 :=
    ho.comp (f := fun w : ℂ => 1 / 2 + w) (x := 0) (by fun_prop)
  have hA := analyticAt_costaHalfWpFactor
  have hB := analyticAt_costaHalfWpPrimeFactor
  have hd : AnalyticAt ℂ costaHalfPoleDen 0 := by unfold costaHalfPoleDen; fun_prop
  have hn := costaHalfPoleDen_ne
  fin_cases j <;> simp [-one_div,costaHalfPoleDifferential] <;> fun_prop

lemma costaHalfPoleDifferential_eq {w : ℂ} (hw : w ≠ 0) (j : Fin 3) :
    costaHalfPoleDifferential w j = w ^ 2 * saddleDifferential (1 / 2 + w) j := by
  fin_cases j <;> simp [-one_div,costaHalfPoleDifferential,saddleDifferential,saddleHorizontalRatio,
    saddleVerticalRatio,costaHalfPoleDen_eq,wpPrime_half_factor]
    <;> simp only [div_eq_mul_inv,mul_inv_rev] <;> field_simp

def costaUpperPoleDifferential (w : ℂ) : Fin 3 → ℂ :=
  let f := costaHalfPoleDifferential (-I * w)
  ![-I * f 1,I * f 0,-I * f 2]

lemma costaUpperPoleDifferential_eq {w : ℂ} (hw : w ≠ 0) (j : Fin 3) :
    costaUpperPoleDifferential w j = w ^ 2 * saddleDifferential (I / 2 + w) j := by
  have he : I / 2 + w = I * (1 / 2 + -I * w) := by
    rw [mul_add,← mul_assoc I (-I),mul_neg,I_mul_I]
    ring
  have hn := mul_ne_zero (neg_ne_zero.mpr I_ne_zero) hw
  rw [he]
  fin_cases j <;> simp [-neg_mul,-one_div,costaUpperPoleDifferential,costaHalfPoleDifferential_eq hn,
    saddleDifferential,saddleHorizontalRatio,saddleVerticalRatio,saddleDenominator,
    wp_I_mul,wpPrime_I_mul,mul_pow] <;> ring_nf
  simp
  ring

lemma costaUpperPoleDifferential_analytic (j : Fin 3) :
    AnalyticAt ℂ (fun w => costaUpperPoleDifferential w j) 0 := by
  have h (i : Fin 3) : AnalyticAt ℂ (fun w => costaHalfPoleDifferential (-I * w) i) 0 := by
    have ht : AnalyticAt ℂ (fun z => costaHalfPoleDifferential z i) (-I * 0) := by
      simpa using costaHalfPoleDifferential_analytic i
    exact ht.comp (f := fun w => -I * w) (x := 0) (by fun_prop)
  fin_cases j <;> simp [-neg_mul,costaUpperPoleDifferential] <;> fun_prop

theorem costaEndPole_analytic {a : ℂ} (ha : a ∈ ({0,1 / 2,I / 2} : Set ℂ)) :
    ∃ F : ℂ → Fin 3 → ℂ, (∀ j, AnalyticAt ℂ (fun w => F w j) 0) ∧
      F 0 0 ≠ 0 ∧ F 0 2 = 0 ∧ ∀ w : ℂ, w ≠ 0 → ∀ j, F w j = w ^ 2 * saddleDifferential (a+w) j := by
  have hn : costaA ≠ 0 := by
    intro he
    simpa [he] using costaA_re_pos
  have hd := costaHalfPoleDen_ne
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at ha
  rcases ha with rfl|rfl|rfl
  · refine ⟨costaPlanarDifferential,analyticAt_costaPlanarDifferential,?_,?_,?_⟩
    · simp [costaPlanarDifferential_zero]
    · simp [costaPlanarDifferential_zero]
    · simpa only [zero_add] using fun w hw j => @costaPlanarDifferential_eq w hw j
  · refine ⟨costaHalfPoleDifferential,costaHalfPoleDifferential_analytic,?_,?_,
      fun _ hw => costaHalfPoleDifferential_eq hw⟩ <;> simp [costaHalfPoleDifferential,hn,hd]
  · refine ⟨costaUpperPoleDifferential,costaUpperPoleDifferential_analytic,?_,?_,
      fun _ hw => costaUpperPoleDifferential_eq hw⟩ <;>
      simp [costaUpperPoleDifferential,costaHalfPoleDifferential,hn,hd]

/-- Clearing the cubic pole in the differentiated Weierstrass data. -/
theorem costaEndPole_derivative {a : ℂ} (ha : a ∈ ({0,1 / 2,I / 2} : Set ℂ)) :
    ∃ G : ℂ → Fin 3 → ℂ, (∀ j, AnalyticAt ℂ (fun w => G w j) 0) ∧
      G 0 0 ≠ 0 ∧ G 0 2 = 0 ∧ ∀ j, ∀ᶠ w in 𝓝[≠] (0 : ℂ),
        G w j = w ^ 3 * deriv (fun z => saddleDifferential z j) (a + w) := by
  obtain ⟨F,hf,h₀,h₂,he⟩ := costaEndPole_analytic ha
  refine ⟨fun w j => w * deriv (fun z => F z j) w - 2 * F w j,?_,?_,?_,?_⟩
  · intro j
    have h := hf j
    have hd := h.deriv
    fun_prop
  · simp [h₀]
  · simp [h₂]
  intro j
  filter_upwards [self_mem_nhdsWithin, (hf j).eventually_analyticAt.filter_mono
    (nhdsWithin_le_nhds : 𝓝[≠] (0 : ℂ) ≤ 𝓝 0)] with w hw hp
  have hn : w ≠ 0 := hw
  have hd := hp.differentiableAt.hasDerivAt.div
    ((hasDerivAt_id' w).pow 2) (pow_ne_zero 2 hn)
  have hg : (fun x => saddleDifferential (a+x) j) =ᶠ[𝓝 w] fun x => F x j / x ^ 2 := by
    filter_upwards [eventually_ne_nhds hn] with x hx
    rw [he x hx j,mul_comm, mul_div_cancel_right₀ _ (pow_ne_zero 2 hx)]
  have ht := (hd.congr_of_eventuallyEq hg).deriv
  rw [← deriv_comp_const_add (fun z => saddleDifferential z j) a w,ht]
  simp only [Pi.pow_apply]
  field_simp
  ring

end SteklovLean.Costa
