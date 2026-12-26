module

public import SteklovLean.Costa.FlowHeightFlatFirstJet

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open CostaChallenge Complex Filter Metric Set
open scoped Topology ContDiff NNReal
set_option maxHeartbeats 1200000

theorem costaFlatChart_translate (p : ℂ) (r : ℝ) (z v : CostaGTPlane) (t : ℝ) :
    costaHeightFlatChart p r (z+t • v) =
      costaHeightFlatChart p r z + t • costaHeightFlatLinear r v := by
  change p + r • equivRealProdCLM.symm (z+t • v) =
    (p + r • equivRealProdCLM.symm z) + t • (r • equivRealProdCLM.symm v)
  rw [map_add,map_smul,smul_add,smul_comm r t,add_assoc]

theorem costaFlatChart_quotient (p : ℂ) (r : ℝ) (u : ℂ → ℝ)
    (v : CostaGTPlane) (t : ℝ) :
    (t⁻¹ • ((fun z => (u ∘ costaHeightFlatChart p r) (z+t • v)) -
      (u ∘ costaHeightFlatChart p r))) =
      (t⁻¹ • ((fun y => u (y+t • costaHeightFlatLinear r v)) - u)) ∘
        costaHeightFlatChart p r := by
  funext z
  simp only [Pi.smul_apply,Pi.sub_apply,Function.comp_apply,costaFlatChart_translate]

theorem costaDirectionalQuotient_tendsto_general {E V : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V]
    (F : E → V) (x v : E) (hF : DifferentiableAt ℝ F x) :
    Tendsto (fun t : ℝ => t⁻¹ • (F (x+t • v) - F x)) (𝓝[≠] 0)
      (𝓝 (fderiv ℝ F x v)) := by
  have hcurve : HasDerivAt (fun t : ℝ => x+t • v) v 0 := by
    simpa using (hasDerivAt_id (0:ℝ)).smul_const v |>.const_add x
  have hf : HasFDerivAt F (fderiv ℝ F x) (x+(0:ℝ) • v) := by simpa using hF.hasFDerivAt
  have h := (hf.comp_hasDerivAt 0 hcurve).tendsto_slope_zero
  simpa [slope_def_module] using h

theorem costaQuotient_gradient_limit_general {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u : E → ℝ) (x v : E) (hu : ContDiffAt ℝ 2 u x) :
    Tendsto (fun t : ℝ =>
      fderiv ℝ (t⁻¹ • ((fun y => u (y+t • v)) - u)) x) (𝓝[≠] 0)
      (𝓝 (fderiv ℝ (fderiv ℝ u) x v)) := by
  have hf : DifferentiableAt ℝ (fderiv ℝ u) x :=
    ((hu.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero)
  have h := costaDirectionalQuotient_tendsto_general (fderiv ℝ u) x v hf
  have he : ∀ᶠ t : ℝ in 𝓝[≠] 0, DifferentiableAt ℝ u (x+t • v) := by
    have ht : ContinuousAt (fun t : ℝ => x+t • v) 0 := by fun_prop
    have htend : Tendsto (fun t : ℝ => x+t • v) (𝓝[≠] (0:ℝ)) (𝓝 x) := by
      simpa only [zero_smul,add_zero] using ht.tendsto.mono_left nhdsWithin_le_nhds
    exact htend.eventually
      ((hu.eventually (by norm_num)).mono (fun _ hd => hd.differentiableAt (by norm_num)))
  apply h.congr'
  filter_upwards [he] with t ht
  rw [fderiv_const_smul_field,Pi.smul_apply]
  congr 1
  rw [fderiv_sub (show DifferentiableAt ℝ (fun y => u (y+t • v)) x from
    ht.comp x (differentiableAt_id.add (differentiableAt_const (t • v))))
    (hu.differentiableAt (by norm_num)),fderiv_comp_add_right]

theorem costaGradient_directional_derivative_of_uniform_limit
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u : E → ℝ) (v : E) (S : Set E) (hS : IsOpen S)
    (t : ℕ → ℝ) (ht : Tendsto t atTop (𝓝[≠] (0:ℝ)))
    (hu : ∀ n x, x ∈ S → ContDiffAt ℝ 2 u x ∧ ContDiffAt ℝ 2 u (x+t n • v))
    (G : E → (E →L[ℝ] E →L[ℝ] ℝ))
    (hG : TendstoUniformlyOn
      (fun n x => fderiv ℝ (fderiv ℝ ((t n)⁻¹ • ((fun y => u (y+t n • v)) - u))) x)
      G atTop S) :
    ∀ x ∈ S, HasFDerivAt (fun y => fderiv ℝ (fderiv ℝ u) y v) (G x) x := by
  intro x hx
  refine hasFDerivAt_of_tendstoUniformlyOn (f := fun n =>
    fderiv ℝ ((t n)⁻¹ • ((fun y => u (y+t n • v)) - u))) hS hG ?_ ?_ hx
  · intro n y hy
    have h1 := (hu n y hy).1
    have h2 := (hu n y hy).2
    have ht : ContDiffAt ℝ 2 (fun z => u (z+t n • v)) y :=
      h2.comp (f := fun z => z+t n • v) y (contDiffAt_id.add contDiffAt_const)
    have hw : ContDiffAt ℝ 2 ((t n)⁻¹ • ((fun z => u (z+t n • v)) - u)) y :=
      contDiffAt_const.smul (ht.sub h1)
    exact ((hw.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
  · intro y hy
    exact (costaQuotient_gradient_limit_general u y v (hu 0 y hy).1).comp ht

end SteklovLean.Costa
