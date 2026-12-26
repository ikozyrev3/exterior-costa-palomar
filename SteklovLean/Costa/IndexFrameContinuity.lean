module

public import Mathlib.Analysis.Calculus.FDeriv.Extend
public import SteklovLean.Costa.IndexConformalFrame
public import SteklovLean.Costa.SourceChartDifferential

@[expose] public section

/-! Continuity of the actual Costa frame coefficients. -/
noncomputable section
namespace SteklovLean.Costa
open Filter Set Manifold Bundle
open SteklovLean.ImmersionMinimalCoordinates
open scoped Topology Manifold ContDiff RealInnerProductSpace

lemma costaIndexCoverShape_add_period {z : ℂ} (hz : z ∈ costaRegularParameters)
    (l : squareLattice) (v w : ℂ) :
    costaIndexCoverShape (z+l) v w = costaIndexCoverShape z v w := by
  have hlat : z ∉ squareLattice := hz.1
  have he : (fun y : ℂ ↦ costaEuclideanCover (y+l)) =ᶠ[𝓝 z] costaEuclideanCover := by
    filter_upwards [squarePeriods.isClosed_lattice.isOpen_compl.mem_nhds hlat] with y hy
    exact costaEuclideanCover_add_period hy l
  have hd : (fun y : ℂ ↦ fderiv ℝ costaEuclideanCover (y+l) v) =ᶠ[𝓝 z]
      (fun y ↦ fderiv ℝ costaEuclideanCover y v) := by
    filter_upwards [he.fderiv (𝕜 := ℝ)] with y hy
    rw [fderiv_comp_add_right] at hy
    exact congrArg (fun L : ℂ →L[ℝ] CostaAmbient ↦ L v) hy
  have hdd := hd.fderiv_eq (𝕜 := ℝ)
  have ht : fderiv ℝ (fun y : ℂ ↦ fderiv ℝ costaEuclideanCover (y+l) v) z =
      fderiv ℝ (fun y : ℂ ↦ fderiv ℝ costaEuclideanCover y v) (z+l) := by
    rw [← fderiv_comp_add_right]
  rw [ht] at hdd
  unfold costaIndexCoverShape
  rw [costaGaussNormal_add_period l z, hdd]

lemma costaIndexCoverShape_out_lift {z : ℂ} (hz : z ∈ costaRegularParameters)
    (v w : ℂ) :
    costaIndexCoverShape (Quotient.out (costaTorusProjection z)) v w =
      costaIndexCoverShape z v w := by
  have hm : Quotient.out (costaTorusProjection z) - z ∈ squareLattice :=
    QuotientAddGroup.eq_iff_sub_mem.mp (Quotient.out_eq (costaTorusProjection z))
  have h := costaIndexCoverShape_add_period hz ⟨_, hm⟩ v w
  simpa only [add_sub_cancel] using! h


lemma costaIndexConformalShape_eq (q : costaRegularTorusOpen) (i j : Fin 2) :
    costaIndexConformalShape q i j = (costaConformalMetricFactor q)⁻¹ *
      costaIndexScalarShape q (![(1 : ℂ), Complex.I] i) (![(1 : ℂ), Complex.I] j) := by
  let := costaIntrinsicRiemannianBundle
  let r := (Real.sqrt (costaConformalMetricFactor q))⁻¹
  have hr : r ^ 2 = (costaConformalMetricFactor q)⁻¹ := by
    dsimp [r]
    rw [inv_pow, Real.sq_sqrt (le_of_lt (costaConformalMetricFactor_pos q))]
  change inner ℝ (costaUnitNormal q)
    (ambientPointwiseSecondFundamentalForm costaTorusC2Immersion q
      (r • (show TangentSpace 𝓘(ℝ, ℂ) q from ![(1 : ℂ), Complex.I] i))
      (r • (show TangentSpace 𝓘(ℝ, ℂ) q from ![(1 : ℂ), Complex.I] j))) = _
  have h (v w : TangentSpace 𝓘(ℝ, ℂ) q) :
      costaIndexScalarShape q (r • v) (r • w) = r^2 * costaIndexScalarShape q v w := by
    unfold costaIndexScalarShape
    simp only [map_smul, smul_apply, real_inner_smul_right, smul_eq_mul]
    ring
  change costaIndexScalarShape q (r • (show TangentSpace 𝓘(ℝ, ℂ) q from
      ![(1 : ℂ), Complex.I] i)) (r • (show TangentSpace 𝓘(ℝ, ℂ) q from
      ![(1 : ℂ), Complex.I] j)) = _
  rw [h, hr]


lemma costaIndex_chart_derivative (u : costaRegularTorusOpen → ℝ)
    (hu : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) 1 u)
    (c p : costaRegularTorusOpen) (hp : p ∈ (chartAt ℂ c).source) (v : ℂ) :
    mvfderiv 𝓘(ℝ, ℂ) u p v =
      fderiv ℝ (u ∘ (chartAt ℂ c).symm) ((chartAt ℂ c) p) v := by
  let e := chartAt ℂ c
  have he : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (e : _ → _) p :=
    (contMDiffOn_costa_source_chart c).mdifferentiableOn (by norm_num) p hp |>.mdifferentiableAt
      (e.open_source.mem_nhds hp)
  have hg : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) (u ∘ e.symm) (e p) :=
    (hu.mdifferentiableAt (by norm_num)).comp (e p)
      (((contMDiffOn_costa_source_chart_symm c).mdifferentiableOn (by norm_num)
        (e p) (e.map_source hp)).mdifferentiableAt
          (e.open_target.mem_nhds (e.map_source hp)))
  have heq : (u ∘ e.symm) ∘ e =ᶠ[𝓝 p] u := by
    filter_upwards [e.open_source.mem_nhds hp] with x hx
    exact congrArg u (e.left_inv hx)
  have hm := mvfderiv_comp_apply p hg he v
  have hh : mvfderiv 𝓘(ℝ, ℂ) ((u ∘ e.symm) ∘ e) p =
      mvfderiv 𝓘(ℝ, ℂ) u p := heq.mfderiv_eq
  rw [hh] at hm
  change (mvfderiv 𝓘(ℝ, ℂ) u p) (show TangentSpace 𝓘(ℝ, ℂ) p from v) = _ at hm
  have hv := mvfderiv_costa_source_chart c p hp (show TangentSpace 𝓘(ℝ, ℂ) p from v)
  change mvfderiv 𝓘(ℝ, ℂ) (chartAt ℂ c) p
    (show TangentSpace 𝓘(ℝ, ℂ) p from v) = v at hv
  change mvfderiv 𝓘(ℝ, ℂ) u p (show TangentSpace 𝓘(ℝ, ℂ) p from v) =
    mvfderiv 𝓘(ℝ, ℂ) (u ∘ e.symm) (e p)
      (mvfderiv 𝓘(ℝ, ℂ) (chartAt ℂ c) p
        (show TangentSpace 𝓘(ℝ, ℂ) p from v)) at hm
  rw [hv] at hm
  change mvfderiv 𝓘(ℝ, ℂ) u p
    (show TangentSpace 𝓘(ℝ, ℂ) p from v) =
    fderiv ℝ (u ∘ e.symm) (e p) v
  have hg' : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) (u ∘ e.symm) (e p) := hg
  have hread : mvfderiv 𝓘(ℝ, ℂ) (u ∘ e.symm) (e p) v =
      fderiv ℝ (u ∘ e.symm) (e p) v := by
    change (NormedSpace.fromTangentSpace ((u ∘ e.symm) (e p)))
      ((mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) (u ∘ e.symm) (e p)) v) = _
    rw [mfderiv_eq_fderiv]
    rfl
  rw [← hread]
  exact hm

/-- Gradient component in a fixed covering direction, before normalization. -/
def costaIndexGradientFixed (u : costaRegularTorusOpen → ℝ)
    (p : costaRegularTorusOpen) (v : ℂ) : ℝ :=
  letI := costaIntrinsicRiemannianBundle
  letI := costaIntrinsicContinuousRiemannianBundle
  inner ℝ (SteklovLean.ContGrad.grad 𝓘(ℝ, ℂ) u p)
    (show TangentSpace 𝓘(ℝ, ℂ) p from v)

theorem costaIndexGradientFixed_eq (u : costaRegularTorusOpen → ℝ)
    (p : costaRegularTorusOpen) (v : ℂ) :
    costaIndexGradientFixed u p v =
      mvfderiv 𝓘(ℝ, ℂ) u p (show TangentSpace 𝓘(ℝ, ℂ) p from v) := by
  let := costaIntrinsicRiemannianBundle
  let := costaIntrinsicContinuousRiemannianBundle
  exact (SteklovLean.ContGrad.mvfderiv_eq_inner_grad 𝓘(ℝ, ℂ) u p _).symm


theorem costaIndexConformalGradient_eq (u : costaRegularTorusOpen → ℝ)
    (p : costaRegularTorusOpen) (i : Fin 2) :
    costaIndexConformalGradient u p i =
      (Real.sqrt (costaConformalMetricFactor p))⁻¹ *
        costaIndexGradientFixed u p (![(1 : ℂ), Complex.I] i) := by
  let := costaIntrinsicRiemannianBundle
  let := costaIntrinsicContinuousRiemannianBundle
  unfold costaIndexConformalGradient costaIndexFrameVector costaIndexGradientFixed
  rw [real_inner_smul_right]


end SteklovLean.Costa


