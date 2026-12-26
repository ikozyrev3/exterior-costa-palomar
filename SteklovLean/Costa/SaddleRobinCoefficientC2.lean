module

public import SteklovLean.Costa.SaddleMetricDensityJet

@[expose] public section

/-! Uniform first- and second-derivative control of the normalized Robin
coefficient after rescaling the actual Costa saddle coordinate. -/

noncomputable section
namespace SteklovLean.Costa

open Filter
open scoped Topology

lemma iteratedFDeriv_smul_rescale_on {n : ℕ} {s : Set ℂ} (hs : IsOpen s)
    {f : ℂ → ℝ} (hf : ContDiffOn ℝ (n + 1) f s) (c : ℝ) (y : ℂ)
    (hy : c • y ∈ s) :
    iteratedFDeriv ℝ (n + 1) (fun x : ℂ ↦ f (c • x)) y =
      (iteratedFDeriv ℝ (n + 1) f (c • y)).compContinuousLinearMap
        (fun _ : Fin (n + 1) ↦ c • (1 : ℂ →L[ℝ] ℂ)) := by
  let A : ℂ →L[ℝ] ℂ := c • (1 : ℂ →L[ℝ] ℂ)
  let t : Set ℂ := A ⁻¹' s
  have ht : IsOpen t := hs.preimage A.continuous
  have hty : y ∈ t := hy
  have hcompOn : ContDiffOn ℝ (n + 1) (f ∘ A) t := hf.comp_continuousLinearMap A
  have hcompAt : ContDiffAt ℝ (n + 1) (f ∘ A) y :=
    (hcompOn y hty).contDiffAt (ht.mem_nhds hty)
  have hfAt : ContDiffAt ℝ (n + 1) f (A y) :=
    (hf (A y) hy).contDiffAt (hs.mem_nhds hy)
  have hderivComp : iteratedFDeriv ℝ (n + 1) (f ∘ A) y =
      (iteratedFDeriv ℝ (n + 1) f (A y)).compContinuousLinearMap
        (fun _ : Fin (n + 1) ↦ A) := by
    calc
      _ = iteratedFDerivWithin ℝ (n + 1) (f ∘ A) t y :=
        (iteratedFDerivWithin_eq_iteratedFDeriv ht.uniqueDiffOn hcompAt hty).symm
      _ = (iteratedFDerivWithin ℝ (n + 1) f s (A y)).compContinuousLinearMap
          (fun _ : Fin (n + 1) ↦ A) :=
        A.iteratedFDerivWithin_comp_right hf hs.uniqueDiffOn ht.uniqueDiffOn hy
          (i := n + 1) (by simp)
      _ = (iteratedFDeriv ℝ (n + 1) f (A y)).compContinuousLinearMap
          (fun _ : Fin (n + 1) ↦ A) := by
        rw [iteratedFDerivWithin_eq_iteratedFDeriv hs.uniqueDiffOn hfAt hy]
  have hfun : (fun x : ℂ ↦ f (c • x)) = f ∘ A := by
    funext x
    simp [A]
  rw [hfun, hderivComp]
  simp [A]

lemma costaSaddleNormalizedRobinCoefficient_contDiffAt_zero :
    ContDiffAt ℝ 2 costaSaddleNormalizedRobinCoefficient 0 := by
  let density (w : ℂ) : ℝ := costaSaddleMetricDensity (omega + w)
  have hshift : ContDiffAt ℝ 2 (fun w : ℂ ↦ omega + w) 0 := by fun_prop
  have hdensity : ContDiffAt ℝ 2 density 0 := by
    change ContDiffAt ℝ 2 (costaSaddleMetricDensity ∘ fun w : ℂ ↦ omega + w) 0
    have hbase : ContDiffAt ℝ 2 costaSaddleMetricDensity (omega + 0) := by
      simpa only [add_zero] using costaSaddleMetricDensity_contDiffAt_saddle
    exact hbase.comp 0 hshift
  have hdensity0 : density 0 = Real.pi ^ 2 := by
    simp [density, costaSaddleMetricDensity_at_saddle]
  have hroot : ContDiffAt ℝ 2 (fun w : ℂ ↦ Real.sqrt (density w)) 0 := by
    have hπ2 : (density 0 : ℝ) ≠ 0 := by rw [hdensity0]; positivity
    exact (Real.contDiffAt_sqrt hπ2).comp 0 hdensity
  have hroot0 : Real.sqrt (density 0) ≠ 0 := by
    have hpos : 0 < Real.sqrt (density 0) := Real.sqrt_pos.2 (by rw [hdensity0]; positivity)
    exact ne_of_gt hpos
  change ContDiffAt ℝ 2 (fun w : ℂ ↦ Real.pi / Real.sqrt (density w)) 0
  exact contDiffAt_const.div hroot hroot0

lemma costaSaddleNormalizedRobinCoefficient_hasFDerivAt_zero :
    HasFDerivAt costaSaddleNormalizedRobinCoefficient (0 : ℂ →L[ℝ] ℝ) 0 := by
  let density (w : ℂ) : ℝ := costaSaddleMetricDensity (omega + w)
  have hshift : HasFDerivAt (fun w : ℂ ↦ omega + w)
      (ContinuousLinearMap.id ℝ ℂ) 0 := by fun_prop
  have hdensity : HasFDerivAt density (0 : ℂ →L[ℝ] ℝ) 0 := by
    have hbase : HasFDerivAt costaSaddleMetricDensity
        (0 : ℂ →L[ℝ] ℝ) (omega + 0) := by
      simpa only [add_zero] using costaSaddleMetricDensity_hasFDerivAt_saddle
    have h := hbase.comp 0 hshift
    change HasFDerivAt (costaSaddleMetricDensity ∘ fun w : ℂ ↦ omega + w)
      (0 : ℂ →L[ℝ] ℝ) 0 at h
    simpa only [Function.comp_def, density] using h
  have hdensity0 : density 0 = Real.pi ^ 2 := by
    simp [density, costaSaddleMetricDensity_at_saddle]
  have hroot0 : Real.sqrt (density 0) ≠ 0 := by
    have hpos : 0 < Real.sqrt (density 0) := Real.sqrt_pos.2 (by rw [hdensity0]; positivity)
    exact ne_of_gt hpos
  have hroot : HasFDerivAt (fun w : ℂ ↦ Real.sqrt (density w))
      (0 : ℂ →L[ℝ] ℝ) 0 := by
    simpa using hdensity.sqrt (by rw [hdensity0]; positivity)
  have hinv : HasFDerivAt (fun w : ℂ ↦ (Real.sqrt (density w))⁻¹)
      (0 : ℂ →L[ℝ] ℝ) 0 := by
    have hdiff : DifferentiableAt ℝ (fun w : ℂ ↦ (Real.sqrt (density w))⁻¹) 0 :=
      hroot.differentiableAt.inv hroot0
    have hFcomp : fderiv ℝ (Inv.inv ∘ fun w : ℂ ↦ Real.sqrt (density w)) 0 = 0 := by
      have h := ((hasFDerivAt_inv' hroot0).comp 0 hroot).fderiv
      simpa using h
    have hF : fderiv ℝ (fun w : ℂ ↦ (Real.sqrt (density w))⁻¹) 0 = 0 := by
      change fderiv ℝ (Inv.inv ∘ fun w : ℂ ↦ Real.sqrt (density w)) 0 = 0
      exact hFcomp
    have h := hdiff.hasFDerivAt
    change HasFDerivAt (fun w : ℂ ↦ (Real.sqrt (density w))⁻¹)
      (fderiv ℝ (fun w : ℂ ↦ (Real.sqrt (density w))⁻¹) 0) 0 at h
    rw [hF] at h
    exact h
  have hcoeff := hinv.const_mul Real.pi
  change HasFDerivAt (fun w : ℂ ↦ Real.pi / Real.sqrt (density w)) _ 0
  simpa [div_eq_mul_inv] using hcoeff

lemma costaSaddleNormalizedRobinCoefficient_fderiv_isBigO_linear :
    (fun w : ℂ ↦ fderiv ℝ costaSaddleNormalizedRobinCoefficient w) =O[𝓝 0]
      (fun w ↦ w) := by
  have hC1 : ContDiffAt ℝ 1 (fderiv ℝ costaSaddleNormalizedRobinCoefficient) 0 :=
    costaSaddleNormalizedRobinCoefficient_contDiffAt_zero.fderiv_right (by norm_num)
  have hdiff : DifferentiableAt ℝ
      (fderiv ℝ costaSaddleNormalizedRobinCoefficient) 0 :=
    hC1.differentiableAt (by norm_num)
  have hO := hdiff.isBigO_sub
  have hzero : fderiv ℝ costaSaddleNormalizedRobinCoefficient 0 = 0 :=
    costaSaddleNormalizedRobinCoefficient_hasFDerivAt_zero.fderiv
  simpa [hzero] using hO

lemma costaSaddleNormalizedRobinCoefficient_hessian_locally_bounded :
    ∃ K > 0, ∃ δ > 0, ∀ w : ℂ, w ∈ Metric.ball 0 δ →
      ‖iteratedFDeriv ℝ 2 costaSaddleNormalizedRobinCoefficient w‖ ≤ K := by
  let H : ℂ → _ := iteratedFDeriv ℝ 2 costaSaddleNormalizedRobinCoefficient
  have hcont : ContinuousAt H 0 :=
    costaSaddleNormalizedRobinCoefficient_contDiffAt_zero.continuousAt_iteratedFDeriv
      (by norm_num)
  have hnorm : ContinuousAt (fun w : ℂ ↦ ‖H w‖) 0 := hcont.norm
  have hnear := hnorm.eventually (gt_mem_nhds (lt_add_one ‖H 0‖))
  obtain ⟨δ, hδ, hbound⟩ := Metric.eventually_nhds_iff_ball.mp hnear
  refine ⟨‖H 0‖ + 1, by positivity, δ, hδ, ?_⟩
  intro w hw
  exact (hbound w hw).le

def costaSaddleNormalizedRobinCoefficientRescaled (ε : ℝ) (y : ℂ) : ℝ :=
  costaSaddleNormalizedRobinCoefficient ((ε / Real.pi) • y)

theorem costaSaddleNormalizedRobinCoefficient_rescaled_C2_uniform_bound
    (R : ℝ) (hR : 0 < R) :
    ∃ Kvalue > 0, ∃ Kfirst > 0, ∃ Ksecond > 0, ∃ ε₀ > 0,
      ∀ ε : ℝ, ∀ y : ℂ, 0 < ε → ε < ε₀ → ‖y‖ ≤ R →
        |costaSaddleNormalizedRobinCoefficientRescaled ε y - 1| ≤
            Kvalue * ε ^ 2 ∧
        ‖iteratedFDeriv ℝ 1
            (costaSaddleNormalizedRobinCoefficientRescaled ε) y‖ ≤ Kfirst * ε ^ 2 ∧
        ‖iteratedFDeriv ℝ 2
            (costaSaddleNormalizedRobinCoefficientRescaled ε) y‖ ≤ Ksecond * ε ^ 2 := by
  obtain ⟨Kvalue, hKvalue, εvalue, hεvalue, hvalue⟩ :=
    costaSaddleNormalizedRobinCoefficient_rescaled_uniform_bound R hR
  obtain ⟨Cgrad, hCgrad, hgradWith⟩ :=
    costaSaddleNormalizedRobinCoefficient_fderiv_isBigO_linear.exists_pos
  rw [Asymptotics.IsBigOWith_def] at hgradWith
  obtain ⟨δgrad, hδgrad, hgrad⟩ := Metric.eventually_nhds_iff_ball.mp hgradWith
  obtain ⟨Khessian, hKhessian, δhessian, hδhessian, hhessian⟩ :=
    costaSaddleNormalizedRobinCoefficient_hessian_locally_bounded
  have hC2event : ∀ᶠ q : ℂ in 𝓝 0,
      ContDiffAt ℝ 2 costaSaddleNormalizedRobinCoefficient q :=
    costaSaddleNormalizedRobinCoefficient_contDiffAt_zero.eventually (by norm_num)
  obtain ⟨δC2, hδC2, hC2local⟩ := Metric.eventually_nhds_iff_ball.mp hC2event
  let δ : ℝ := min δgrad (min δhessian δC2)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  let ε₀ : ℝ := min εvalue (δ * Real.pi / R)
  have hε₀ : 0 < ε₀ := by dsimp [ε₀]; positivity
  let Kfirst : ℝ := Cgrad * R / Real.pi ^ 2
  let Ksecond : ℝ := Khessian / Real.pi ^ 2
  have hKfirst : 0 < Kfirst := by dsimp [Kfirst]; positivity
  have hKsecond : 0 < Ksecond := by dsimp [Ksecond]; positivity
  refine ⟨Kvalue, hKvalue, Kfirst, hKfirst, Ksecond, hKsecond, ε₀, hε₀, ?_⟩
  intro ε y hε hεsmall hy
  have hεvalue' : ε < εvalue := lt_of_lt_of_le hεsmall (min_le_left _ _)
  have hεradius : ε < δ * Real.pi / R :=
    lt_of_lt_of_le hεsmall (min_le_right _ _)
  have hc : 0 < ε / Real.pi := div_pos hε Real.pi_pos
  let q : ℂ := (ε / Real.pi) • y
  have hqnorm : ‖q‖ = (ε / Real.pi) * ‖y‖ := by
    dsimp [q]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc]
  have hqsmall : ‖q‖ < δ := by
    rw [hqnorm]
    calc
      (ε / Real.pi) * ‖y‖ ≤ (ε / Real.pi) * R := mul_le_mul_of_nonneg_left hy hc.le
      _ = ε * R / Real.pi := by ring
      _ < δ := by
        apply (div_lt_iff₀ Real.pi_pos).2
        have hm := mul_lt_mul_of_pos_right hεradius hR
        field_simp [ne_of_gt hR] at hm
        nlinarith
  have hqgrad : q ∈ Metric.ball 0 δgrad := by
    change dist q 0 < δgrad
    rw [dist_eq_norm_sub, sub_zero]
    exact lt_of_lt_of_le hqsmall (min_le_left _ _)
  have hqhessian : q ∈ Metric.ball 0 δhessian := by
    change dist q 0 < δhessian
    rw [dist_eq_norm_sub, sub_zero]
    exact lt_of_lt_of_le hqsmall (le_trans (min_le_right _ _) (min_le_left _ _))
  have hqC2 : q ∈ Metric.ball 0 δC2 := by
    change dist q 0 < δC2
    rw [dist_eq_norm_sub, sub_zero]
    exact lt_of_lt_of_le hqsmall
      (le_trans (min_le_right _ _) (min_le_right _ _))
  have hgradq : ‖fderiv ℝ costaSaddleNormalizedRobinCoefficient q‖ ≤
      Cgrad * ‖q‖ := hgrad q hqgrad
  have hhessianq : ‖iteratedFDeriv ℝ 2 costaSaddleNormalizedRobinCoefficient q‖ ≤
      Khessian := hhessian q hqhessian
  have hC2q : ContDiffAt ℝ 2 costaSaddleNormalizedRobinCoefficient q :=
    hC2local q hqC2
  have hcoeffOn : ContDiffOn ℝ 2 costaSaddleNormalizedRobinCoefficient
      (Metric.ball 0 δC2) := by
    rw [Metric.isOpen_ball.contDiffOn_iff]
    intro z hz
    exact (hC2local z hz).contDiffWithinAt
  let A : ℂ →L[ℝ] ℂ := (ε / Real.pi) • (1 : ℂ →L[ℝ] ℂ)
  have hAnorm : ‖A‖ = ε / Real.pi := by
    dsimp [A]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc]
    simp
  have hformula1 := iteratedFDeriv_smul_rescale_on (n := 0)
    Metric.isOpen_ball (hcoeffOn.of_le (by norm_num)) (ε / Real.pi) y
      (show (ε / Real.pi) • y ∈ Metric.ball 0 δC2 from hqC2)
  have hformula2 := iteratedFDeriv_smul_rescale_on (n := 1)
    Metric.isOpen_ball hcoeffOn (ε / Real.pi) y
      (show (ε / Real.pi) • y ∈ Metric.ball 0 δC2 from hqC2)
  have hcomp1 :
      ‖(iteratedFDeriv ℝ 1 costaSaddleNormalizedRobinCoefficient q).compContinuousLinearMap
          (fun _ : Fin 1 ↦ A)‖ ≤
        ‖iteratedFDeriv ℝ 1 costaSaddleNormalizedRobinCoefficient q‖ * (ε / Real.pi) := by
    calc
      _ ≤ ‖iteratedFDeriv ℝ 1 costaSaddleNormalizedRobinCoefficient q‖ *
          ∏ i : Fin 1, ‖A‖ := ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
      _ = _ := by simp [hAnorm]
  have hcomp2 :
      ‖(iteratedFDeriv ℝ 2 costaSaddleNormalizedRobinCoefficient q).compContinuousLinearMap
          (fun _ : Fin 2 ↦ A)‖ ≤
        ‖iteratedFDeriv ℝ 2 costaSaddleNormalizedRobinCoefficient q‖ * (ε / Real.pi) ^ 2 := by
    calc
      _ ≤ ‖iteratedFDeriv ℝ 2 costaSaddleNormalizedRobinCoefficient q‖ *
          ∏ i : Fin 2, ‖A‖ := ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
      _ = _ := by
        have hprod : ∏ i : Fin 2, ‖A‖ = (ε / Real.pi) ^ 2 := by
          simp [hAnorm, pow_two]
          ring
        rw [hprod]
  have hfirstBound :
      ‖iteratedFDeriv ℝ 1
          (costaSaddleNormalizedRobinCoefficientRescaled ε) y‖ ≤ Kfirst * ε ^ 2 := by
    change ‖iteratedFDeriv ℝ 1 (fun z : ℂ ↦
      costaSaddleNormalizedRobinCoefficient ((ε / Real.pi) • z)) y‖ ≤ _
    rw [hformula1]
    calc
      _ ≤ (Cgrad * ‖q‖) * (ε / Real.pi) :=
        hcomp1.trans (mul_le_mul_of_nonneg_right
          (by simpa [norm_iteratedFDeriv_one] using hgradq) hc.le)
      _ ≤ (Cgrad * (ε * R / Real.pi)) * (ε / Real.pi) := by
        gcongr
        rw [hqnorm]
        calc
          (ε / Real.pi) * ‖y‖ ≤ (ε / Real.pi) * R := mul_le_mul_of_nonneg_left hy hc.le
          _ = ε * R / Real.pi := by ring
      _ = Kfirst * ε ^ 2 := by dsimp [Kfirst]; ring
  have hsecondBound :
      ‖iteratedFDeriv ℝ 2
          (costaSaddleNormalizedRobinCoefficientRescaled ε) y‖ ≤ Ksecond * ε ^ 2 := by
    change ‖iteratedFDeriv ℝ 2 (fun z : ℂ ↦
      costaSaddleNormalizedRobinCoefficient ((ε / Real.pi) • z)) y‖ ≤ _
    rw [hformula2]
    calc
      _ ≤ Khessian * (ε / Real.pi) ^ 2 :=
        hcomp2.trans (mul_le_mul_of_nonneg_right hhessianq (sq_nonneg _))
      _ = Ksecond * ε ^ 2 := by dsimp [Ksecond]; ring
  have hvalue' := hvalue ε y hε hεvalue' hy
  have hvalue'' : |costaSaddleNormalizedRobinCoefficient
      ((ε / Real.pi : ℝ) • y) - 1| ≤ Kvalue * ε ^ 2 := by
    simpa [Real.norm_eq_abs, smul_eq_mul] using hvalue'
  have hfirstBound' : ‖fderiv ℝ
      (costaSaddleNormalizedRobinCoefficientRescaled ε) y‖ ≤ Kfirst * ε ^ 2 := by
    simpa [norm_iteratedFDeriv_one] using hfirstBound
  exact ⟨by simpa [costaSaddleNormalizedRobinCoefficientRescaled] using hvalue'',
    by simpa [norm_iteratedFDeriv_one] using hfirstBound', hsecondBound⟩

end SteklovLean.Costa
