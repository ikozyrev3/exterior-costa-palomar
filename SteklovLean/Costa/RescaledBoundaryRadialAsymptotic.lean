module

public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.FDeriv.Extend
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.DistLEIntegral
public import Mathlib.Topology.EMetricSpace.BoundedVariation
public import SteklovLean.Costa.PhysicalHoleFrontier

@[expose] public section

/-! The actual unique physical-frontier crossing on a small saddle ray obeys
the quadratic radial error supplied by the genuine local Costa graph. -/
noncomputable section
namespace SteklovLean.Costa

open Set Metric
open scoped Topology ContDiff


/-- The actual physical boundary is locally a smooth radial graph over
direction at every crossing in the common regularity interval. The implicit
equation is the squared norm of the actual Costa cover, and transversality is
derived from the proved positive radial derivative. -/
theorem costaPhysicalHoleBoundary_smooth_local_ray_parameter
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (hεfront : ε < costaPhysicalHoleFrontierRadius hHM)
    (y : ℂ) (hy : ‖y‖ = 1) (t : ℝ)
    (ht : t ∈ Ioo 0 costaEuclideanPositionSqRadialRadius)
    (hq : costaTorusProjection (omega + t • y) ∈
      frontier (costaPhysicalHoleDomain ε)) :
    ∃ ψ : ℂ → ℝ, ψ y = t ∧ ContDiffAt ℝ ∞ ψ y ∧
      (∀ᶠ v in 𝓝 y, ‖v‖ = 1 →
        ψ v ∈ Ioo 0 costaEuclideanPositionSqRadialRadius ∧
          ∃ q : CostaParameterTorus,
            q ∈ frontier (costaPhysicalHoleDomain ε) ∧
              q = costaTorusProjection (omega + ψ v • v)) ∧
      (∀ᶠ p in 𝓝 (y, t), ‖p.1‖ = 1 →
        p.2 ∈ Ioo 0 costaEuclideanPositionSqRadialRadius →
          (costaTorusProjection (omega + p.2 • p.1) ∈
            frontier (costaPhysicalHoleDomain ε) ↔ ψ p.1 = p.2)) := by
  let Rrad := costaEuclideanPositionSqRadialRadius
  let z : ℂ := omega + t • y
  let γ : ℝ → ℂ := fun s => omega + s • y
  let P : ℂ → ℝ := fun w => ‖costaEuclideanCover w‖ ^ 2
  let F : ℂ × ℝ → ℝ := fun p => P (omega + p.2 • p.1)
  have hradial :=
    (costaEuclideanPositionSq_exists_radial_regular_radius).choose_spec.2
  have hdist : ‖z - omega‖ = t := by
    calc
      ‖z - omega‖ = ‖t • y‖ := by simp [z]
      _ = |t| * ‖y‖ := norm_smul _ _
      _ = t := by rw [abs_of_pos ht.1, hy]; ring
  have hzball : z ∈ ball omega Rrad := by
    rw [Metric.mem_ball, dist_eq_norm, hdist]
    exact ht.2
  have hzreg : z ∈ costaRegularParameters := (hradial z hzball).1
  have hqSphere : costaTorusProjection z ∈
      {q | q ∈ costaRegularTorusDomain ∧ costaTorusPositionNorm q = ε} := by
    rw [← costaPhysicalHoleDomain_frontier_eq_sphere hHM ε hε hεfront]
    simpa [z] using hq
  have hrootNorm : ‖costaEuclideanCover z‖ = ε := by
    have hp := hqSphere.2
    rw [costaTorusPositionNorm_coe hzreg] at hp
    exact hp
  have hrootLevel : F (y, t) = ε ^ 2 := by
    have hsq : ‖costaEuclideanCover z‖ ^ 2 = ε ^ 2 := by rw [hrootNorm]
    simpa [F, P, z] using hsq
  have hγderiv : HasDerivAt γ y t := by
    simpa [γ] using (hasDerivAt_id t).smul_const y |>.const_add omega
  have hPAt := hasFDerivAt_costaEuclideanPositionSq hzreg
  have hPderiv := hPAt.comp_hasDerivAt t hγderiv
  have hRayEq : (fun s : ℝ => F (y, s)) =
      (fun w : ℂ => ‖costaEuclideanCover w‖ ^ 2) ∘ γ := by
    funext s
    rfl
  have hfdP0 : deriv ((fun w : ℂ => ‖costaEuclideanCover w‖ ^ 2) ∘ γ) t =
      fderiv ℝ P z y := by
    rw [hPAt.fderiv]
    simpa [P, z, γ] using hPderiv.deriv
  have hfdP : deriv (fun s : ℝ => F (y, s)) t = fderiv ℝ P z y := by
    rw [hRayEq]
    exact hfdP0
  have hgraph : ContDiffAt ℝ ∞ (fun p : ℂ × ℝ => omega + p.2 • p.1) (y, t) := by
    fun_prop
  have hcoverPath := (contDiffAt_costaEuclideanCover hzreg).comp (y, t) hgraph
  have hcoverPathNorm :
      ContDiffAt ℝ ∞ (fun p : ℂ × ℝ => ‖costaEuclideanCover (omega + p.2 • p.1)‖)
        (y, t) := by
    apply hcoverPath.norm ℝ
    change costaEuclideanCover z ≠ 0
    intro hzero
    have hzeroNorm : ‖costaEuclideanCover z‖ = 0 := by rw [hzero, norm_zero]
    rw [hrootNorm] at hzeroNorm
    linarith
  have hF : ContDiffAt ℝ ∞ F (y, t) := by
    dsimp [F, P]
    exact hcoverPathNorm.pow 2
  let L : ℝ →L[ℝ] ℝ :=
    fderiv ℝ F (y, t) ∘L ContinuousLinearMap.prod 0 (ContinuousLinearMap.id ℝ ℝ)
  have hFderiv : HasFDerivAt (fun s : ℝ => F (y, s)) L t := by
    have hFdiff : DifferentiableAt ℝ F (y, t) := hF.differentiableAt (by norm_num)
    have hFouter : HasFDerivAt F (fderiv ℝ F (y, t)) (y, t) := hFdiff.hasFDerivAt
    have hcomp := hFouter.comp t
      ((hasFDerivAt_const y t).prodMk (hasFDerivAt_id t))
    simpa [L, Function.comp_def, ContinuousLinearMap.comp_apply] using hcomp
  have hfdF : deriv (fun s : ℝ => F (y, s)) t = L 1 := by
    simpa [L, ContinuousLinearMap.comp_apply] using hFderiv.hasDerivAt.deriv
  have hcoeff : L 1 = fderiv ℝ P z y := hfdF.symm.trans hfdP
  have hzne : z ≠ omega := by
    intro hz
    have hz' : 0 = t := by simpa [hz] using hdist
    exact (ne_of_gt ht.1) hz'.symm
  have hradialPos := (hradial z hzball).2 hzne
  have hzy : z - omega = t • y := by simp [z]
  rw [hzy, map_smul, smul_eq_mul] at hradialPos
  have hPpos : 0 < fderiv ℝ P z y := by
    simpa [P] using (mul_pos_iff_of_pos_left ht.1).mp hradialPos
  have hLpos : 0 < L 1 := by rw [hcoeff]; exact hPpos
  have hL_formula (x : ℝ) : L x = x * L 1 := by
    simpa using L.map_smul x (1 : ℝ)
  have hLne : L 1 ≠ 0 := ne_of_gt hLpos
  have hLinvert : L.IsInvertible := by
    apply ContinuousLinearMap.IsInvertible.of_inverse
      (g := (L 1)⁻¹ • ContinuousLinearMap.id ℝ ℝ)
    · apply ContinuousLinearMap.ext
      intro x
      simp only [ContinuousLinearMap.comp_apply, smul_apply,
        ContinuousLinearMap.id_apply, smul_eq_mul]
      rw [hL_formula]
      field_simp [hLne]
    · apply ContinuousLinearMap.ext
      intro x
      simp only [ContinuousLinearMap.comp_apply, smul_apply,
        ContinuousLinearMap.id_apply, smul_eq_mul]
      rw [hL_formula x]
      field_simp [hLne]
  have horder : (∞ : ℕ∞ω) ≠ 0 := by norm_num
  let ψ := hF.implicitFunction horder hLinvert
  have hψroot : ψ y = t := hF.implicitFunction_apply_self horder hLinvert
  have hψsmooth : ContDiffAt ℝ ∞ ψ y :=
    hF.contDiffAt_implicitFunction horder hLinvert
  have hlevel : ∀ᶠ v in 𝓝 y, F (v, ψ v) = ε ^ 2 := by
    filter_upwards [hF.eventually_apply_implicitFunction horder hLinvert] with v hv
    simpa [hrootLevel] using hv
  have hlevelGraph : ∀ᶠ p in 𝓝 (y, t), F p = ε ^ 2 ↔ ψ p.1 = p.2 := by
    filter_upwards [hF.eventually_apply_eq_iff_implicitFunction horder hLinvert] with p hp
    simpa [hrootLevel] using hp
  have hpositive : ∀ᶠ v in 𝓝 y, 0 < ψ v :=
    hψsmooth.continuousAt (lt_mem_nhds (by rw [hψroot]; exact ht.1))
  have hbelow : ∀ᶠ v in 𝓝 y, ψ v < Rrad :=
    hψsmooth.continuousAt (isOpen_Iio.mem_nhds (by rw [hψroot]; exact ht.2))
  refine ⟨ψ, hψroot, hψsmooth, ?_, ?_⟩
  · filter_upwards [hpositive, hbelow, hlevel] with v hvpos hvbelow hlevel
    intro hv
    let zv : ℂ := omega + ψ v • v
    have hdistv : ‖zv - omega‖ = ψ v := by
      calc
        ‖zv - omega‖ = ‖ψ v • v‖ := by simp [zv]
        _ = |ψ v| * ‖v‖ := norm_smul _ _
        _ = ψ v := by rw [abs_of_pos hvpos, hv]; ring
    have hzvball : zv ∈ ball omega Rrad := by
      rw [Metric.mem_ball, dist_eq_norm, hdistv]
      exact hvbelow
    have hsq : ‖costaEuclideanCover zv‖ ^ 2 = ε ^ 2 := by
      simpa [F, P, zv] using hlevel
    have hnorm : ‖costaEuclideanCover zv‖ = ε := by
      have hfactor :
          (‖costaEuclideanCover zv‖ - ε) * (‖costaEuclideanCover zv‖ + ε) = 0 := by
        nlinarith [hsq]
      rcases mul_eq_zero.mp hfactor with hzero | hzero
      · linarith
      · have hsum : 0 < ‖costaEuclideanCover zv‖ + ε := by positivity
        linarith
    have hzvreg : zv ∈ costaRegularParameters := (hradial zv hzvball).1
    have hzvTorusReg : costaTorusProjection zv ∈ costaRegularTorusDomain :=
      (mem_costaRegularTorusDomain zv).mpr hzvreg
    have hzvPosition : costaTorusPositionNorm (costaTorusProjection zv) = ε := by
      rw [costaTorusPositionNorm_coe hzvreg]
      exact hnorm
    have hzvFrontier : costaTorusProjection zv ∈
        frontier (costaPhysicalHoleDomain ε) := by
      rw [costaPhysicalHoleDomain_frontier_eq_sphere hHM ε hε hεfront]
      exact ⟨hzvTorusReg, hzvPosition⟩
    refine ⟨?_, ?_⟩
    · exact ⟨hvpos, hvbelow⟩
    · exact ⟨costaTorusProjection zv, hzvFrontier, rfl⟩
  · filter_upwards [hlevelGraph] with p hp
    intro hv hps
    let zv : ℂ := omega + p.2 • p.1
    let qv : CostaParameterTorus := costaTorusProjection zv
    have hdistp : ‖zv - omega‖ = p.2 := by
      calc
        ‖zv - omega‖ = ‖p.2 • p.1‖ := by simp [zv]
        _ = |p.2| * ‖p.1‖ := norm_smul _ _
        _ = p.2 := by rw [abs_of_pos hps.1, hv]; ring
    have hzvball : zv ∈ ball omega Rrad := by
      rw [Metric.mem_ball, dist_eq_norm, hdistp]
      exact hps.2
    have hzvreg : zv ∈ costaRegularParameters := (hradial zv hzvball).1
    have hqvreg : qv ∈ costaRegularTorusDomain :=
      (mem_costaRegularTorusDomain zv).mpr hzvreg
    have hposition : costaTorusPositionNorm qv = ε ↔ F p = ε ^ 2 := by
      change costaTorusPositionNorm (costaTorusProjection zv) = ε ↔ F p = ε ^ 2
      rw [costaTorusPositionNorm_coe hzvreg]
      constructor
      · intro hnorm
        have hnormSq : ‖costaEuclideanCover zv‖ ^ 2 = ε ^ 2 := by rw [hnorm]
        simpa [F, P, zv] using hnormSq
      · intro hsq
        have hsq' : ‖costaEuclideanCover zv‖ ^ 2 = ε ^ 2 := by
          simpa [F, P, zv] using hsq
        have hnonneg : 0 ≤ ‖costaEuclideanCover zv‖ := norm_nonneg _
        nlinarith
    have hfrontier : qv ∈ frontier (costaPhysicalHoleDomain ε) ↔ F p = ε ^ 2 := by
      rw [costaPhysicalHoleDomain_frontier_eq_sphere hHM ε hε hεfront]
      change (qv ∈ costaRegularTorusDomain ∧ costaTorusPositionNorm qv = ε) ↔
        F p = ε ^ 2
      constructor
      · intro h
        exact hposition.mp h.2
      · intro h
        exact ⟨hqvreg, hposition.mpr h⟩
    exact hfrontier.trans hp

end SteklovLean.Costa
