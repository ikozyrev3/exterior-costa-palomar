module

public import SteklovLean.Costa.SaddleRescaledBoundaryC2
public import SteklovLean.Costa.SaddleRescaledBoundaryGlobalParam

@[expose] public section

/-! The local second angular jet of the true implicit root glues to the
global periodic radial parameter of the actual rescaled Costa boundary. -/

noncomputable section
namespace SteklovLean.Costa

open Filter Set
open scoped Topology ContDiff InnerProductSpace

lemma saddleUnitCircleDirection_second_derivative (y : ℂ) (t : ℝ) :
    deriv (deriv (saddleUnitCircleDirection y)) t =
      -saddleUnitCircleDirection y t := by
  have hfirst : deriv (saddleUnitCircleDirection y) =
      fun s : ℝ ↦ -Real.sin s • y + Real.cos s • ((Complex.I : ℂ) • y) := by
    funext s
    exact saddleUnitCircleDirection_fderiv_one y s
  rw [hfirst]
  have hsin := (Real.hasDerivAt_sin t).neg.smul_const y
  have hcos := (Real.hasDerivAt_cos t).smul_const ((Complex.I : ℂ) • y)
  have h := (hsin.add hcos).deriv
  have hsum : deriv (fun s : ℝ ↦
      -Real.sin s • y + Real.cos s • ((Complex.I : ℂ) • y)) t =
      -(Real.cos t • y) + -(Real.sin t • ((Complex.I : ℂ) • y)) := by
    change deriv ((fun s : ℝ ↦ -Real.sin s • y) +
      (fun s : ℝ ↦ Real.cos s • ((Complex.I : ℂ) • y))) t = _
    simpa only [Pi.neg_apply, neg_smul] using h
  calc
    deriv (fun s : ℝ ↦ -Real.sin s • y + Real.cos s • ((Complex.I : ℂ) • y)) t =
        -(Real.cos t • y) + -(Real.sin t • ((Complex.I : ℂ) • y)) := hsum
    _ = -saddleUnitCircleDirection y t := by
      simp only [saddleUnitCircleDirection, neg_add]

set_option maxHeartbeats 3000000 in
/-- The global radial parameter of the actual graph-sphere boundary has a
uniform second angular derivative of order `epsilon^2`. The estimate is
derived from the exact local implicit root and its tangential Hessian; no
surrogate circle is used for the boundary equation. -/
theorem saddleRescaledSphereLevel_global_radial_parameter_second_derivative_estimates :
    ∃ Kvalue > 0, ∃ Kderiv > 0, ∃ Ksecond > 0, ∃ ε₀ > 0,
      ∀ ε : ℝ, 0 < ε → ε < ε₀ → ∀ y : ℂ, ‖y‖ = 1 →
        ∃ radius : ℝ → ℝ, ContDiff ℝ ∞ radius ∧
          (∀ t : ℝ, radius (t + 2 * Real.pi) = radius t) ∧
          ∀ t : ℝ,
            radius t ∈ Ioo (1 / 2) (3 / 2) ∧
              ε • (radius t • saddleUnitCircleDirection y t) ∈
                saddleHorizontalChart.target ∧
              ‖ε • (radius t • saddleUnitCircleDirection y t)‖ ^ 2 +
                  saddleGraphHeight
                    (ε • (radius t • saddleUnitCircleDirection y t)) ^ 2 = ε ^ 2 ∧
              |radius t - 1| ≤ Kvalue * ε ^ 2 ∧
              |deriv radius t| ≤ Kderiv * ε ^ 2 ∧
              |deriv (deriv radius) t| ≤ Ksecond * ε ^ 2 := by
  obtain ⟨Kvalue, hKvalue, Kderiv, hKderiv, ε₁, hε₁, hfirst⟩ :=
    saddleRescaledSphereLevel_global_radial_parameter_C1_estimates
  obtain ⟨_Kr, _hKr, _Kψ, _hKψ, _Cψ, _hCψ, Cangle, hCangle,
      ε₂, hε₂, hlocalC2⟩ :=
    saddleRescaledSphereBoundary_local_C2_normal_graph_estimate
  obtain ⟨εroot, hεroot, hrootUnique⟩ :=
    saddleRescaledSphereLevel_existsUnique_radial_root
  let ε₀ := min (min ε₁ ε₂) εroot
  have hε₀ : 0 < ε₀ := by
    dsimp [ε₀]
    exact lt_min (lt_min hε₁ hε₂) hεroot
  refine ⟨Kvalue, hKvalue, Kderiv, hKderiv, Cangle, hCangle, ε₀, hε₀, ?_⟩
  intro ε hε hεsmall y hy
  have hε₁' : ε < ε₁ := lt_of_lt_of_le hεsmall
    (le_trans (min_le_left _ _) (min_le_left _ _))
  have hε₂' : ε < ε₂ := lt_of_lt_of_le hεsmall
    (le_trans (min_le_left _ _) (min_le_right _ _))
  have hεroot' : ε < εroot := lt_of_lt_of_le hεsmall (min_le_right _ _)
  obtain ⟨radius, hradius, hperiodic, hroot⟩ := hfirst ε hε hε₁' y hy
  refine ⟨radius, hradius, hperiodic, ?_⟩
  intro t
  obtain ⟨hinterval, htarget, hsphere, hvalue, hderiv⟩ := hroot t
  refine ⟨hinterval, htarget, hsphere, hvalue, hderiv, ?_⟩
  let γ : ℝ → ℂ := saddleUnitCircleDirection y
  let γ₀ : ℂ := γ t
  obtain ⟨ψ, hψroot, hψsmooth, hψlevel, _hψvalue,
      _hψgeneral, _hψtangent, hψsecond⟩ :=
    hlocalC2 ε hε hε₂' γ₀ (by simpa [γ₀, γ] using saddleUnitCircleDirection_norm hy t)
      (radius t) hinterval htarget hsphere
  have hγshift : (fun s : ℝ ↦ γ (t + s)) =
      saddleUnitCircleDirection γ₀ := by
    funext s
    dsimp [γ, γ₀, saddleUnitCircleDirection]
    rw [Real.cos_add, Real.sin_add]
    simp only [mul_add]
    ring_nf
    rw [Complex.I_sq]
    push_cast
    ring_nf
  let shiftedRadius : ℝ → ℝ := fun s ↦ radius (t + s)
  let localRadius : ℝ → ℝ := fun s ↦ ψ (saddleUnitCircleDirection γ₀ s)
  have hshiftContinuous : ContinuousAt (fun s : ℝ ↦ γ (t + s)) 0 := by
    change ContinuousAt (fun s : ℝ ↦
      Real.cos (t + s) • y + Real.sin (t + s) • ((Complex.I : ℂ) • y)) 0
    fun_prop
  have hψrange : ∀ᶠ v in 𝓝 γ₀, ψ v ∈ Ioo (1 / 2) (3 / 2) :=
    hψsmooth.continuousAt (isOpen_Ioo.mem_nhds (by rw [hψroot]; exact hinterval))
  have hψtarget : ∀ᶠ v in 𝓝 γ₀,
      ε • (ψ v • v) ∈ saddleHorizontalChart.target := by
    have hcurveContinuous : ContinuousAt (fun v : ℂ ↦ ε • (ψ v • v)) γ₀ := by
      exact (hψsmooth.continuousAt.smul continuousAt_id).const_smul ε
    have hbase : ε • (ψ γ₀ • γ₀) ∈ saddleHorizontalChart.target := by
      rw [hψroot]
      exact htarget
    exact hcurveContinuous (saddleHorizontalChart.open_target.mem_nhds hbase)
  have hψsphere : ∀ᶠ v in 𝓝 γ₀,
      ‖ε • (ψ v • v)‖ ^ 2 + saddleGraphHeight (ε • (ψ v • v)) ^ 2 = ε ^ 2 := by
    filter_upwards [hψlevel] with v hv
    exact (saddleGraphSphere_rescaled_level_equation hε (ψ v • v)).2 hv
  have hψvalid : ∀ᶠ v in 𝓝 γ₀, ‖v‖ = 1 →
      ψ v ∈ Ioo (1 / 2) (3 / 2) ∧
        ε • (ψ v • v) ∈ saddleHorizontalChart.target ∧
        ‖ε • (ψ v • v)‖ ^ 2 + saddleGraphHeight (ε • (ψ v • v)) ^ 2 = ε ^ 2 := by
    filter_upwards [hψrange, hψtarget, hψsphere] with v hr ht hs _hv
    exact ⟨hr, ht, hs⟩
  have hnearShift : ∀ᶠ s in 𝓝 (0 : ℝ),
      ‖γ (t + s)‖ = 1 →
        ψ (γ (t + s)) = radius (t + s) := by
    have hshiftContinuous' : Tendsto (fun s : ℝ ↦ γ (t + s)) (𝓝 0) (𝓝 γ₀) := by
      simpa [γ₀, γ] using hshiftContinuous.tendsto
    filter_upwards [hshiftContinuous'.eventually hψvalid] with s hs hnorm
    have hpsi := hs hnorm
    have hrootAt := hroot (t + s)
    obtain ⟨r₀, _hr₀, hunique⟩ :=
      hrootUnique ε hε hεroot' (γ (t + s)) hnorm
    have hψeq := hunique (ψ (γ (t + s))) hpsi
    have hreq := hunique (radius (t + s))
      ⟨hrootAt.1, hrootAt.2.1, hrootAt.2.2.1⟩
    exact hψeq.trans hreq.symm
  have hgammaUnit (s : ℝ) : ‖γ (t + s)‖ = 1 := by
    exact saddleUnitCircleDirection_norm hy (t + s)
  have hEq : shiftedRadius =ᶠ[𝓝 (0 : ℝ)] localRadius := by
    filter_upwards [hnearShift] with s hs
    have heq := hs (hgammaUnit s)
    have hdir := congrFun hγshift s
    change radius (t + s) = ψ (saddleUnitCircleDirection γ₀ s)
    rw [← hdir]
    exact heq.symm
  have hEqSecond := hEq.deriv.deriv_eq
  have hshiftD : (fun s : ℝ ↦ deriv shiftedRadius s) =
      fun s ↦ deriv radius (s + t) := by
    funext s
    dsimp [shiftedRadius]
    rw [deriv_comp_const_add]
    simp [add_comm]
  have hshiftSecond : deriv (deriv shiftedRadius) 0 = deriv (deriv radius) t := by
    calc
      deriv (deriv shiftedRadius) 0 =
          deriv (fun s : ℝ ↦ deriv radius (s + t)) 0 := by
            change deriv (fun s : ℝ ↦ deriv shiftedRadius s) 0 = _
            rw [hshiftD]
      _ = deriv (deriv radius) (0 + t) := deriv_comp_add_const _ _ _
      _ = deriv (deriv radius) t := by simp
  have hgammaTangent :
      fderiv ℝ (saddleUnitCircleDirection y) t 1 = (Complex.I : ℂ) • γ₀ := by
    rw [saddleUnitCircleDirection_fderiv_one]
    dsimp [γ₀, γ, saddleUnitCircleDirection]
    simp only [mul_add]
    ring_nf
    rw [Complex.I_sq]
    push_cast
    ring
  have hgammaTangentNorm : ‖(Complex.I : ℂ) • γ₀‖ = 1 := by
    rw [norm_smul, Complex.norm_I, one_mul]
    exact saddleUnitCircleDirection_norm hy t
  have hgammaTangentOrthogonal :
      ⟪γ₀, (Complex.I : ℂ) • γ₀⟫_ℝ = 0 := by
    have h := saddleUnitCircleDirection_fderiv_one_inner_eq_zero hy t
    simpa [γ₀, γ, hgammaTangent] using h
  have hchain := saddleUnitCircle_second_derivative_chain_identity ψ γ₀
    (hψsmooth.of_le (by norm_num))
  have hchain' : deriv (deriv localRadius) 0 =
      fderiv ℝ (fun z : ℂ ↦ fderiv ℝ ψ z ((Complex.I : ℂ) • γ₀)) γ₀
          ((Complex.I : ℂ) • γ₀) + fderiv ℝ ψ γ₀ (-γ₀) := by
    change fderiv ℝ (fun s : ℝ ↦
      fderiv ℝ (ψ ∘ saddleUnitCircleDirection γ₀) s 1) 0 1 = _
    simpa only [Function.comp_def] using hchain
  have hpair := (hψsecond ((Complex.I : ℂ) • γ₀)
      hgammaTangentOrthogonal).2 hgammaTangentNorm
  have hsecondEq : deriv (deriv radius) t =
      fderiv ℝ (fun z : ℂ ↦ fderiv ℝ ψ z ((Complex.I : ℂ) • γ₀)) γ₀
          ((Complex.I : ℂ) • γ₀) + fderiv ℝ ψ γ₀ (-γ₀) := by
    calc
      deriv (deriv radius) t = deriv (deriv shiftedRadius) 0 := hshiftSecond.symm
      _ = deriv (deriv localRadius) 0 := hEqSecond
      _ = _ := hchain'
  rw [hsecondEq]
  exact hpair

set_option maxHeartbeats 3000000 in
/-- The true rescaled graph-sphere boundary converges to its limiting unit
circle in C², uniformly in the circle direction, with quadratic rate. -/
theorem saddleRescaledSphereLevel_global_boundary_C2_estimates :
    ∃ Kvalue > 0, ∃ Kderiv > 0, ∃ Ksecond > 0, ∃ ε₀ > 0,
      ∀ ε : ℝ, 0 < ε → ε < ε₀ → ∀ y : ℂ, ‖y‖ = 1 →
        ∃ radius : ℝ → ℝ, ContDiff ℝ ∞ radius ∧
          (∀ t : ℝ, radius (t + 2 * Real.pi) = radius t) ∧
          ∀ t : ℝ,
            radius t ∈ Ioo (1 / 2) (3 / 2) ∧
              ε • (radius t • saddleUnitCircleDirection y t) ∈
                saddleHorizontalChart.target ∧
              ‖ε • (radius t • saddleUnitCircleDirection y t)‖ ^ 2 +
                  saddleGraphHeight
                    (ε • (radius t • saddleUnitCircleDirection y t)) ^ 2 = ε ^ 2 ∧
              ‖radius t • saddleUnitCircleDirection y t -
                  saddleUnitCircleDirection y t‖ ≤ Kvalue * ε ^ 2 ∧
              ‖deriv (fun s : ℝ ↦
                    radius s • saddleUnitCircleDirection y s) t -
                  deriv (saddleUnitCircleDirection y) t‖ ≤
                (Kvalue + Kderiv) * ε ^ 2 ∧
              ‖deriv (deriv (fun s : ℝ ↦
                    radius s • saddleUnitCircleDirection y s)) t -
                  deriv (deriv (saddleUnitCircleDirection y)) t‖ ≤
                (Kvalue + 2 * Kderiv + Ksecond) * ε ^ 2 := by
  obtain ⟨Kvalue, hKvalue, Kderiv, hKderiv, Ksecond, hKsecond,
      ε₀, hε₀, hradial⟩ :=
    saddleRescaledSphereLevel_global_radial_parameter_second_derivative_estimates
  refine ⟨Kvalue, hKvalue, Kderiv, hKderiv, Ksecond, hKsecond,
    ε₀, hε₀, ?_⟩
  intro ε hε hεsmall y hy
  obtain ⟨radius, hradius, hperiodic, hroot⟩ := hradial ε hε hεsmall y hy
  let γ : ℝ → ℂ := saddleUnitCircleDirection y
  let β : ℝ → ℂ := fun s ↦ radius s • γ s
  have hγsmooth (t : ℝ) : ContDiffAt ℝ ∞ γ t := by
    change ContDiffAt ℝ ∞
      (fun s : ℝ ↦ Real.cos s • y + Real.sin s • ((Complex.I : ℂ) • y)) t
    fun_prop
  have hγnorm (t : ℝ) : ‖γ t‖ = 1 := by
    simpa [γ] using saddleUnitCircleDirection_norm hy t
  have hγderivNorm (t : ℝ) : ‖deriv γ t‖ = 1 := by
    simpa [γ] using saddleUnitCircleDirection_fderiv_one_norm hy t
  have hγsecond (t : ℝ) : deriv (deriv γ) t = -γ t := by
    simpa [γ] using saddleUnitCircleDirection_second_derivative y t
  have hγsecondNorm (t : ℝ) : ‖deriv (deriv γ) t‖ = 1 := by
    rw [hγsecond, norm_neg, hγnorm]
  have hradiusSmooth : ContDiff ℝ ∞ radius := hradius
  have hradiusDerivSmooth : ContDiff ℝ ∞ (deriv radius) := by
    change ContDiff ℝ ∞ (fun s : ℝ ↦ fderiv ℝ radius s 1)
    exact (hradiusSmooth.fderiv_right (m := ∞) (by simp)).clm_apply
      contDiff_const
  have hγderivSmooth : ContDiff ℝ ∞ (deriv γ) := by
    change ContDiff ℝ ∞ (fun s : ℝ ↦ fderiv ℝ γ s 1)
    exact ((contDiff_iff_contDiffAt.mpr hγsmooth).fderiv_right
      (m := ∞) (by simp)).clm_apply contDiff_const
  have hβfirst (t : ℝ) : deriv β t =
      radius t • deriv γ t + deriv radius t • γ t := by
    have hr : DifferentiableAt ℝ radius t :=
      (contDiff_iff_contDiffAt.mp hradiusSmooth t).differentiableAt (by norm_num)
    have hγ : DifferentiableAt ℝ γ t :=
      (hγsmooth t).differentiableAt (by norm_num)
    exact (hr.hasDerivAt.smul hγ.hasDerivAt).deriv
  have hβfirstFun : deriv β = fun t : ℝ ↦
      radius t • deriv γ t + deriv radius t • γ t := by
    funext t
    exact hβfirst t
  refine ⟨radius, hradius, hperiodic, ?_⟩
  intro t
  obtain ⟨hinterval, htarget, hsphere, hvalue, hderiv, hsecond⟩ := hroot t
  refine ⟨hinterval, htarget, hsphere, ?_, ?_, ?_⟩
  · have hidentity : radius t • γ t - γ t = (radius t - 1) • γ t := by
      calc
        radius t • γ t - γ t = radius t • γ t - (1 : ℝ) • γ t := by simp
        _ = (radius t - 1) • γ t := (sub_smul _ _ _).symm
    rw [show saddleUnitCircleDirection y t = γ t by rfl, hidentity,
      norm_smul, Real.norm_eq_abs, hγnorm]
    simpa using hvalue
  · have hderivIdentity : deriv β t - deriv γ t =
        (radius t - 1) • deriv γ t + deriv radius t • γ t := by
      rw [hβfirst t]
      have hsub : radius t • deriv γ t - deriv γ t =
          (radius t - 1) • deriv γ t := by
        calc
          radius t • deriv γ t - deriv γ t =
              radius t • deriv γ t - (1 : ℝ) • deriv γ t := by simp
          _ = (radius t - 1) • deriv γ t := (sub_smul _ _ _).symm
      calc
        radius t • deriv γ t + deriv radius t • γ t - deriv γ t =
            (radius t • deriv γ t - deriv γ t) + deriv radius t • γ t := by abel
        _ = _ := by rw [hsub]
    change ‖deriv β t - deriv γ t‖ ≤ (Kvalue + Kderiv) * ε ^ 2
    rw [hderivIdentity]
    have hterm₁ : ‖(radius t - 1) • deriv γ t‖ ≤ Kvalue * ε ^ 2 := by
      rw [norm_smul, Real.norm_eq_abs, hγderivNorm]
      simpa using hvalue
    have hterm₂ : ‖deriv radius t • γ t‖ ≤ Kderiv * ε ^ 2 := by
      rw [norm_smul, Real.norm_eq_abs, hγnorm]
      simpa using hderiv
    calc
      ‖(radius t - 1) • deriv γ t + deriv radius t • γ t‖ ≤
          ‖(radius t - 1) • deriv γ t‖ + ‖deriv radius t • γ t‖ := norm_add_le _ _
      _ ≤ Kvalue * ε ^ 2 + Kderiv * ε ^ 2 := add_le_add hterm₁ hterm₂
      _ = (Kvalue + Kderiv) * ε ^ 2 := by ring
  · have hsecondFormula : deriv (deriv β) t =
        deriv (deriv radius) t • γ t +
          deriv radius t • deriv γ t +
          deriv radius t • deriv γ t +
          radius t • deriv (deriv γ) t := by
      have hradiusAt : DifferentiableAt ℝ radius t :=
        (contDiff_iff_contDiffAt.mp hradiusSmooth t).differentiableAt (by norm_num)
      have hγAt : DifferentiableAt ℝ γ t :=
        (hγsmooth t).differentiableAt (by norm_num)
      have hradiusDerivAt : DifferentiableAt ℝ (deriv radius) t :=
        (contDiff_iff_contDiffAt.mp hradiusDerivSmooth t).differentiableAt (by norm_num)
      have hγDerivAt : DifferentiableAt ℝ (deriv γ) t :=
        (contDiff_iff_contDiffAt.mp hγderivSmooth t).differentiableAt (by norm_num)
      have hterm₁ := hradiusAt.hasDerivAt.smul hγDerivAt.hasDerivAt
      have hterm₂ := hradiusDerivAt.hasDerivAt.smul hγAt.hasDerivAt
      have hsum := hterm₁.add hterm₂
      rw [hβfirstFun]
      convert hsum.deriv using 1 <;> abel
    have hbaseDifference :
        deriv (deriv β) t - deriv (deriv γ) t =
          deriv (deriv radius) t • γ t +
            deriv radius t • deriv γ t +
            deriv radius t • deriv γ t +
            (radius t - 1) • deriv (deriv γ) t := by
      rw [hsecondFormula]
      calc
        deriv (deriv radius) t • γ t +
            deriv radius t • deriv γ t +
            deriv radius t • deriv γ t +
            radius t • deriv (deriv γ) t - deriv (deriv γ) t =
          deriv (deriv radius) t • γ t +
            deriv radius t • deriv γ t +
            deriv radius t • deriv γ t +
            (radius t • deriv (deriv γ) t - deriv (deriv γ) t) := by abel
        _ = _ := by
          rw [show radius t • deriv (deriv γ) t - deriv (deriv γ) t =
            (radius t - 1) • deriv (deriv γ) t from by
              calc
                radius t • deriv (deriv γ) t - deriv (deriv γ) t =
                    radius t • deriv (deriv γ) t - (1 : ℝ) • deriv (deriv γ) t := by simp
                _ = (radius t - 1) • deriv (deriv γ) t := (sub_smul _ _ _).symm]
    have hterm₁ : ‖deriv (deriv radius) t • γ t‖ ≤ Ksecond * ε ^ 2 := by
      rw [norm_smul, Real.norm_eq_abs, hγnorm]
      simpa using hsecond
    have hterm₂ : ‖deriv radius t • deriv γ t‖ ≤ Kderiv * ε ^ 2 := by
      rw [norm_smul, Real.norm_eq_abs, hγderivNorm]
      simpa using hderiv
    have hterm₃ : ‖(radius t - 1) • deriv (deriv γ) t‖ ≤ Kvalue * ε ^ 2 := by
      rw [norm_smul, Real.norm_eq_abs, hγsecondNorm]
      simpa using hvalue
    change ‖deriv (deriv β) t - deriv (deriv γ) t‖ ≤
      (Kvalue + 2 * Kderiv + Ksecond) * ε ^ 2
    rw [hbaseDifference]
    calc
      ‖deriv (deriv radius) t • γ t +
          deriv radius t • deriv γ t +
          deriv radius t • deriv γ t +
          (radius t - 1) • deriv (deriv γ) t‖ ≤
        ‖deriv (deriv radius) t • γ t‖ +
          ‖deriv radius t • deriv γ t‖ +
          ‖deriv radius t • deriv γ t‖ +
          ‖(radius t - 1) • deriv (deriv γ) t‖ := by
            calc
              _ ≤ ‖deriv (deriv radius) t • γ t +
                    deriv radius t • deriv γ t + deriv radius t • deriv γ t‖ +
                    ‖(radius t - 1) • deriv (deriv γ) t‖ := by
                      rw [show deriv (deriv radius) t • γ t +
                          deriv radius t • deriv γ t + deriv radius t • deriv γ t +
                          (radius t - 1) • deriv (deriv γ) t =
                            (deriv (deriv radius) t • γ t +
                              deriv radius t • deriv γ t + deriv radius t • deriv γ t) +
                              (radius t - 1) • deriv (deriv γ) t by abel]
                      exact norm_add_le _ _
              _ ≤ (‖deriv (deriv radius) t • γ t +
                    deriv radius t • deriv γ t‖ + ‖deriv radius t • deriv γ t‖) +
                    ‖(radius t - 1) • deriv (deriv γ) t‖ := by
                      gcongr
                      exact norm_add_le _ _
              _ ≤ ((‖deriv (deriv radius) t • γ t‖ +
                    ‖deriv radius t • deriv γ t‖) +
                    ‖deriv radius t • deriv γ t‖) +
                    ‖(radius t - 1) • deriv (deriv γ) t‖ := by
                      gcongr
                      exact norm_add_le _ _
      _ ≤ Ksecond * ε ^ 2 + Kderiv * ε ^ 2 + Kderiv * ε ^ 2 +
          Kvalue * ε ^ 2 := by linarith [hterm₁, hterm₂, hterm₃]
      _ = (Kvalue + 2 * Kderiv + Ksecond) * ε ^ 2 := by ring


/-- The third coordinate of the actual rescaled graph boundary. -/
def saddleRescaledBoundaryVertical (ε : ℝ) (q : ℂ) : ℝ :=
  ε⁻¹ * saddleGraphHeight (ε • q)


end SteklovLean.Costa
