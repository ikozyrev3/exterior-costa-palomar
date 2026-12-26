module

public import SteklovLean.Costa.AreaVariation
public import SteklovLean.Costa.BoundaryPointAdapter
public import SteklovLean.Costa.KillingJacobiAlgebra
public import SteklovLean.Costa.KillingRobin

@[expose] public section

/-! # A global unit normal field from local complex coordinates

If a surface has local coordinates `ζ p` into `ℂ` whose changes are
translations, then `(∂₀Y × ∂₁Y) / det Dζ` does not depend on the chart. -/
noncomputable section
namespace SteklovLean.Costa
open CostaChallenge Filter Topology Set Manifold
open scoped ContDiff Manifold

local infixl:74 " ⋆ " => costaIndexCross
local notation "e₀" => (EuclideanSpace.single 0 1 : Plane)
local notation "e₁" => (EuclideanSpace.single 1 1 : Plane)

/-- The area form of `ℂ`. -/
def complexArea (a b : ℂ) : ℝ := a.re * b.im - a.im * b.re

theorem plane_basis (v : Plane) : v = v 0 • e₀ + v 1 • e₁ := by
  ext i; fin_cases i <;> simp

theorem cross_comp (D : Plane →L[ℝ] Space) (v w : Plane) :
    D v ⋆ D w = (v 0 * w 1 - v 1 * w 0) • (D e₀ ⋆ D e₁) := by
  conv_lhs => rw [plane_basis v, plane_basis w]
  simp only [map_add, map_smul]
  generalize D e₀ = a
  generalize D e₁ = b
  cross_tac

theorem area_comp (D : Plane →L[ℝ] ℂ) (v w : Plane) :
    complexArea (D v) (D w) = (v 0 * w 1 - v 1 * w 0) * complexArea (D e₀) (D e₁) := by
  conv_lhs => rw [plane_basis v, plane_basis w]
  simp only [map_add, map_smul, complexArea, Complex.add_re, Complex.add_im, Complex.real_smul,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

theorem area_ne_zero {D : Plane →L[ℝ] ℂ} (hD : Function.Injective D) :
    complexArea (D e₀) (D e₁) ≠ 0 := by
  intro h
  have key : ∀ v : Plane, v 0 • D e₀ + v 1 • D e₁ = 0 → v = 0 := by
    intro v hv
    apply hD
    rw [map_zero, ← hv]
    conv_lhs => rw [plane_basis v, map_add, map_smul, map_smul]
  have k1 := key (WithLp.toLp 2 ![(D e₁).im, -(D e₀).im]) (by
    unfold complexArea at h
    apply Complex.ext <;> simp <;> linarith)
  have k2 := key (WithLp.toLp 2 ![(D e₁).re, -(D e₀).re]) (by
    unfold complexArea at h
    apply Complex.ext <;> simp <;> linarith)
  have a1 := congrArg (fun v : Plane => v 1) k1
  have a2 := congrArg (fun v : Plane => v 1) k2
  simp at a1 a2
  have h0 : D e₀ = 0 := Complex.ext a2 a1
  have := hD (h0.trans (map_zero D).symm)
  have := congrArg (fun v : Plane => v 0) this
  simp at this

theorem cross_ne_zero_of_injective {D : Plane →L[ℝ] Space} (hD : Function.Injective D) :
    D e₀ ⋆ D e₁ ≠ 0 := by
  have h := minimalityGramDeterminant_pos_of_injective D hD
  intro h0
  have hg := costaIndexCross_norm_sq_gram (D e₀) (D e₁)
  rw [h0, norm_zero, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq] at hg
  have h' : 0 < inner ℝ (D e₀) (D e₀) * inner ℝ (D e₁) (D e₁) - (inner ℝ (D e₀) (D e₁))^2 := h
  nlinarith

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold SurfaceModel ∞ M]

/-- The chain rule in the chart at `p`. -/
theorem mvfderiv_chart {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {g : M → F} (p : M)
    {q : M} (hq : q ∈ (extChartAt SurfaceModel p).source)
    (_ : MDifferentiableAt SurfaceModel 𝓘(ℝ, F) g q) :
    ∃ B : Plane →L[ℝ] Plane, Function.Injective B ∧ ∀ (G : Type) [NormedAddCommGroup G]
      [NormedSpace ℝ G] (k : M → G), MDifferentiableAt SurfaceModel 𝓘(ℝ, G) k q → ∀ v : Plane,
      mvfderiv SurfaceModel k q v = fderivWithin ℝ (k ∘ (extChartAt SurfaceModel p).symm)
        chartHalfPlane (extChartAt SurfaceModel p q) (B v) := by
  let φ := extChartAt SurfaceModel p
  have hy : φ q ∈ φ.target := φ.map_source hq
  have hqq : φ.symm (φ q) = q := φ.left_inv hq
  obtain ⟨A, hA⟩ := isInvertible_mfderivWithin_extChartAt_symm (I := SurfaceModel) hy
  let A' : Plane ≃L[ℝ] Plane := A
  refine ⟨A'.symm.toContinuousLinearMap, A'.symm.injective, ?_⟩
  intro G _ _ k hk v
  have hs : MDifferentiableWithinAt 𝓘(ℝ, Plane) SurfaceModel φ.symm (range SurfaceModel) (φ q) :=
    mdifferentiableWithinAt_extChartAt_symm hy
  have hyr : φ q ∈ range SurfaceModel := extChartAt_target_subset_range p hy
  have hu : UniqueMDiffWithinAt 𝓘(ℝ, Plane) (range SurfaceModel) (φ q) :=
    (SurfaceModel.uniqueDiffOn _ hyr).uniqueMDiffWithinAt
  have hc := mvfderiv_comp_mfderivWithin_of_eq hk hs hu hqq
  rw [mvfderivWithin_eq_fderivWithin] at hc
  rw [← surface_range]
  have hv := congrArg (fun L => L (A'.symm v)) hc
  refine Eq.trans ?_ hv.symm
  change _ = mvfderiv SurfaceModel k q (mfderivWithin 𝓘(ℝ, Plane) SurfaceModel φ.symm
    (range SurfaceModel) (φ q) (A'.symm v))
  rw [← hA]
  exact congrArg (mvfderiv SurfaceModel k q) (A'.apply_symm_apply v).symm

theorem exists_unitNormalField (Y : SurfaceImmersion M) (ζ : M → M → ℂ)
    (h1 : ∀ p, ContMDiffAt SurfaceModel 𝓘(ℝ, ℂ) 2 (ζ p) p)
    (h2 : ∀ p, Function.Injective (mvfderiv SurfaceModel (ζ p) p))
    (h3 : ∀ p, ∀ᶠ q in 𝓝 p, ∃ c, ζ q =ᶠ[𝓝 q] fun x => ζ p x + c) :
    ∃ N, IsUnitNormalField Y N := by
  let Dy (p : M) : Plane →L[ℝ] Space := mvfderiv SurfaceModel Y.toFun p
  let Dz (p : M) : Plane →L[ℝ] ℂ := mvfderiv SurfaceModel (ζ p) p
  let V (p : M) : Space := (complexArea (Dz p e₀) (Dz p e₁))⁻¹ • (Dy p e₀ ⋆ Dy p e₁)
  have hV (p : M) : V p ≠ 0 :=
    smul_ne_zero (inv_ne_zero (area_ne_zero (h2 p)))
      (cross_ne_zero_of_injective (surfaceDifferential_injective Y p))
  have hYs : ContMDiff SurfaceModel 𝓘(ℝ, Space) 2 Y.toFun := Y.contMDiff_two
  have hVs : ContMDiff SurfaceModel 𝓘(ℝ, Space) 1 V := by
    intro p
    let φ := extChartAt SurfaceModel p
    let f := Y.toFun ∘ φ.symm
    let g := ζ p ∘ φ.symm
    have hf : ContDiffWithinAt ℝ 2 f chartHalfPlane (φ p) := by
      rw [← surface_range]; exact (contMDiffAt_iff.mp (hYs p)).2
    have hg : ContDiffWithinAt ℝ 2 g chartHalfPlane (φ p) := by
      rw [← surface_range]; exact (contMDiffAt_iff.mp (h1 p)).2
    have hpH : φ p ∈ chartHalfPlane := by
      rw [← surface_range]; exact extChartAt_target_subset_range p (mem_extChartAt_target p)
    let Df := fderivWithin ℝ f chartHalfPlane
    let Dg := fderivWithin ℝ g chartHalfPlane
    have hDf : ContDiffWithinAt ℝ 1 Df chartHalfPlane (φ p) :=
      hf.fderivWithin_right chartHalfPlane_uniqueDiff (by norm_num) hpH
    have hDg : ContDiffWithinAt ℝ 1 Dg chartHalfPlane (φ p) :=
      hg.fderivWithin_right chartHalfPlane_uniqueDiff (by norm_num) hpH
    let W (y : Plane) : Space := (complexArea (Dg y e₀) (Dg y e₁))⁻¹ • (Df y e₀ ⋆ Df y e₁)
    have hsrc : ∀ᶠ q in 𝓝 p, q ∈ φ.source := extChartAt_source_mem_nhds p
    have hzd : ∀ᶠ q in 𝓝 p, MDifferentiableAt SurfaceModel 𝓘(ℝ, ℂ) (ζ p) q :=
      ((contMDiffAt_iff_contMDiffAt_nhds (by simp)).mp (h1 p)).mono
        fun q hq => hq.mdifferentiableAt (by norm_num)
    have heq : V =ᶠ[𝓝 p] W ∘ φ := by
      filter_upwards [hsrc, hzd, h3 p] with q hq hzq ⟨c, hc⟩
      obtain ⟨B, hB, hall⟩ := mvfderiv_chart p hq hzq
      have hy (v : Plane) : Dy q v = Df (φ q) (B v) :=
        hall Space Y.toFun ((hYs q).mdifferentiableAt (by norm_num)) v
      have hz (v : Plane) : Dz q v = Dg (φ q) (B v) := by
        have hd : MDifferentiableAt SurfaceModel 𝓘(ℝ, ℂ) (fun x => ζ p x + c) q :=
          hzq.add mdifferentiableAt_const
        have e1 : mvfderiv SurfaceModel (ζ q) q v =
            mvfderiv SurfaceModel (fun x => ζ p x + c) q v := by
          unfold mvfderiv
          rw [hc.mfderiv_eq]
          rfl
        refine e1.trans ((hall ℂ _ hd v).trans ?_)
        change fderivWithin ℝ (fun x => g x + c) chartHalfPlane (φ q) (B v) = _
        rw [fderivWithin_add_const]
      have hdet : (B e₀) 0 * (B e₁) 1 - (B e₀) 1 * (B e₁) 0 ≠ 0 := by
        intro h0
        have h := area_ne_zero (h2 q)
        apply h
        change complexArea (Dz q e₀) (Dz q e₁) = 0
        rw [hz, hz, area_comp, h0, zero_mul]
      change (complexArea (Dz q e₀) (Dz q e₁))⁻¹ • (Dy q e₀ ⋆ Dy q e₁) = W (φ q)
      rw [hz, hz, hy, hy, area_comp, cross_comp, smul_smul]
      change _ = (complexArea (Dg (φ q) e₀) (Dg (φ q) e₁))⁻¹ • _
      congr 1
      rw [mul_inv, mul_right_comm, inv_mul_cancel₀ hdet, one_mul]
    have hA0 : complexArea (Dg (φ p) e₀) (Dg (φ p) e₁) ≠ 0 := by
      intro h0
      have h := heq.self_of_nhds
      apply hV p
      rw [h]
      change (complexArea (Dg (φ p) e₀) (Dg (φ p) e₁))⁻¹ • _ = (0 : Space)
      rw [h0, inv_zero, zero_smul]
    have hW : ContDiffWithinAt ℝ 1 W chartHalfPlane (φ p) := by
      have ev {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {D : Plane → Plane →L[ℝ] E}
          (hD : ContDiffWithinAt ℝ 1 D chartHalfPlane (φ p)) (v : Plane) :
          ContDiffWithinAt ℝ 1 (fun y => D y v) chartHalfPlane (φ p) :=
        hD.clm_apply contDiffWithinAt_const
      have re {k : Plane → ℂ} (hk : ContDiffWithinAt ℝ 1 k chartHalfPlane (φ p)) :
          ContDiffWithinAt ℝ 1 (fun y => (k y).re) chartHalfPlane (φ p) :=
        Complex.reCLM.contDiff.contDiffAt.comp_contDiffWithinAt _ hk
      have im {k : Plane → ℂ} (hk : ContDiffWithinAt ℝ 1 k chartHalfPlane (φ p)) :
          ContDiffWithinAt ℝ 1 (fun y => (k y).im) chartHalfPlane (φ p) :=
        Complex.imCLM.contDiff.contDiffAt.comp_contDiffWithinAt _ hk
      have hA : ContDiffWithinAt ℝ 1 (fun y => complexArea (Dg y e₀) (Dg y e₁))
          chartHalfPlane (φ p) :=
        ((re (ev hDg e₀)).mul (im (ev hDg e₁))).sub ((im (ev hDg e₀)).mul (re (ev hDg e₁)))
      have hC : ContDiffWithinAt ℝ 1 (fun y => Df y e₀ ⋆ Df y e₁) chartHalfPlane (φ p) :=
        (costaIndexCross_contDiff.of_le (by simp)).contDiffAt.comp_contDiffWithinAt (φ p)
          ((ev hDf e₀).prodMk (ev hDf e₁))
      exact (hA.inv hA0).smul hC
    refine ContMDiffAt.congr_of_eventuallyEq ?_ heq
    have hφ : ContMDiffAt SurfaceModel 𝓘(ℝ, Plane) 1 φ p := contMDiffAt_extChartAt
    have hm : MapsTo φ univ chartHalfPlane := by
      intro q _
      rw [← surface_range]
      exact mem_range_self _
    exact (ContMDiffWithinAt.comp p hW.contMDiffWithinAt hφ.contMDiffWithinAt hm).contMDiffAt
      univ_mem
  refine ⟨fun p => ‖V p‖⁻¹ • V p, ?_, ?_, ?_⟩
  · intro p
    have hn : ContDiffAt ℝ 1 (fun v : Space => ‖v‖⁻¹ • v) (V p) :=
      ((contDiffAt_norm ℝ (hV p)).inv (norm_ne_zero_iff.mpr (hV p))).smul contDiffAt_id
    exact hn.contMDiffAt.comp p (hVs p)
  · intro p
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hV p))]
  · intro p v
    have hc := cross_ne_zero_of_injective (surfaceDifferential_injective Y p)
    obtain ⟨-, a0, a1⟩ := costaIndex_normalizedCross_isUnitNormal (Dy p e₀) (Dy p e₁) hc
    rw [NormedSpace.normalize, real_inner_smul_left] at a0 a1
    have hci := inv_ne_zero (norm_ne_zero_iff.mpr hc)
    have b0 := (mul_eq_zero.mp a0).resolve_left hci
    have b1 := (mul_eq_zero.mp a1).resolve_left hci
    change inner ℝ (‖V p‖⁻¹ • V p) (Dy p v) = 0
    rw [plane_basis v, map_add, map_smul, map_smul, real_inner_smul_left, inner_add_right,
      real_inner_smul_right, real_inner_smul_right]
    simp only [V, real_inner_smul_left, b0, b1, mul_zero, add_zero]

end SteklovLean.Costa
