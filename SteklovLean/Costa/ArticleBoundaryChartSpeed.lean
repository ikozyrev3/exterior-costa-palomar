module

public import SteklovLean.Costa.ActualGTRobinPhysicalCurve
public import SteklovLean.Costa.BoundaryMeasureChangeVariables

@[expose] public section

/-! The actual Costa boundary speed in a genuine manifold chart.  This
identifies the curve Jacobian with the Riemannian chart density times the
ordinary one-dimensional coordinate Jacobian. -/

noncomputable section
set_option linter.style.haveILetI false
namespace SteklovLean.Costa

open Filter Manifold Bundle MeasureTheory Set
open scoped ContDiff Topology

/-- In a one-dimensional Riemannian chart, the volume density is the norm of
the chart frame vector. -/
theorem riemannianChartDensity_real_one_eq_frame_norm
    {M : Type*} [TopologicalSpace M] [ChartedSpace ℝ M]
    [IsManifold 𝓘(ℝ, ℝ) 1 M]
    [RiemannianBundle (fun p : M => TangentSpace 𝓘(ℝ, ℝ) p)]
    (p q : M) (hq : q ∈ (extChartAt 𝓘(ℝ, ℝ) p).source) :
    SteklovLean.riemannianChartDensity 𝓘(ℝ, ℝ)
      (Module.Basis.singleton Unit ℝ) p (extChartAt 𝓘(ℝ, ℝ) p q) =
      ENNReal.ofReal ‖SteklovLean.chartFrameFib 𝓘(ℝ, ℝ) p q (1 : ℝ)‖ := by
  rw [SteklovLean.riemannianChartDensity_of_mem 𝓘(ℝ, ℝ)
    (Module.Basis.singleton Unit ℝ) p
    ((extChartAt 𝓘(ℝ, ℝ) p).map_source hq)]
  have hdet : (SteklovLean.chartGram 𝓘(ℝ, ℝ)
      (Module.Basis.singleton Unit ℝ) p q).det =
      ‖SteklovLean.chartFrameFib 𝓘(ℝ, ℝ) p q (1 : ℝ)‖ ^ 2 := by
    rw [Matrix.det_unique]
    rw [SteklovLean.chartGram_apply, Module.Basis.singleton_apply]
    exact real_inner_self_eq_norm_sq _
  rw [(extChartAt 𝓘(ℝ, ℝ) p).left_inv hq, hdet, Real.sqrt_sq_eq_abs,
    abs_of_nonneg (norm_nonneg _)]

/-- The speed of an actual smooth curve on the physical Costa frontier is its
coordinate speed times the norm of the chart frame.  The carrier is the
frontier subtype with its induced flat Riemannian metric; the chart center and
chart-source condition are explicit. -/
theorem costaPhysicalHoleFrontierCurve_chart_speed_eq_frame_density
    (hHM : HoffmanMeeks1985CostaEmbeddedness)
    (ε : ℝ) (hε : 0 < ε) (hερ : ε < costaBoundaryAtlasRadius hHM)
    (z : ℝ → ℂ) (hz : ContDiff ℝ ∞ z)
    (hfront : ∀ s : ℝ,
      costaTorusProjection (z s) ∈ frontier (costaPhysicalHoleDomain ε))
    (x : CostaPhysicalHoleBoundary ε) (t : ℝ) :
    letI : ChartedSpace ℝ (CostaPhysicalHoleBoundary ε) :=
      costaPhysicalBoundaryChartedSpace hHM ε hε hερ
    letI : IsManifold 𝓘(ℝ, ℝ) ∞ (CostaPhysicalHoleBoundary ε) :=
      costaPhysicalBoundary_isManifold hHM ε hε hερ
    letI := costaBoundaryFlatRiemannianBundle hHM ε hε hερ
    costaPhysicalHoleFrontierCurve ε z hfront t ∈ (chartAt ℝ x).source →
    ‖mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ)
        (costaPhysicalHoleFrontierCurve ε z hfront) t 1‖ =
      |deriv (fun s => (chartAt ℝ x)
          (costaPhysicalHoleFrontierCurve ε z hfront s)) t| *
        ‖SteklovLean.chartFrameFib 𝓘(ℝ, ℝ) x
          (costaPhysicalHoleFrontierCurve ε z hfront t) 1‖ := by
  letI : ChartedSpace ℝ (CostaPhysicalHoleBoundary ε) :=
    costaPhysicalBoundaryChartedSpace hHM ε hε hερ
  letI : IsManifold 𝓘(ℝ, ℝ) ∞ (CostaPhysicalHoleBoundary ε) :=
    costaPhysicalBoundary_isManifold hHM ε hε hερ
  letI := costaBoundaryFlatRiemannianBundle hHM ε hε hερ
  let q := costaPhysicalHoleFrontierCurve ε z hfront
  let p := q t
  intro hsrc
  have hsrc' : p ∈ (extChartAt 𝓘(ℝ, ℝ) x).source := by
    simpa only [extChartAt_source] using hsrc
  have hchart : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ)
      (chartAt ℝ x) p :=
    mdifferentiableAt_atlas (I := 𝓘(ℝ, ℝ)) (ChartedSpace.chart_mem_atlas x) hsrc
  have hcurve : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) q t := by
    exact (contMDiffAt_costaPhysicalHoleFrontierCurve
      hHM ε hε hερ z hz hfront t).mdifferentiableAt (by simp)
  have hcoord : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ)
      ((chartAt ℝ x) ∘ q) t 1 =
      (tangentCoordChange 𝓘(ℝ, ℝ) (q t) x (q t))
        (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) q t 1) := by
    rw [mfderiv_comp_apply (g := chartAt ℝ x) t hchart hcurve 1,
      mfderiv_chartAt_eq_tangentCoordChange hsrc]
    rfl
  have hframeReverse :
      (SteklovLean.chartFrame 𝓘(ℝ, ℝ) x p).comp
        (tangentCoordChange 𝓘(ℝ, ℝ) p x p) =
        ContinuousLinearMap.id ℝ ℝ := by
    have hc := SteklovLean.chartFrame_comp (I := 𝓘(ℝ, ℝ))
      (x := x) (x' := p) (p := p) hsrc' (mem_extChartAt_source p)
    rw [SteklovLean.chartFrame_center] at hc
    exact hc.symm
  let c : ℝ := (chartAt ℝ x) (q t)
  let a : ℝ := NormedSpace.fromTangentSpace c
    (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ((chartAt ℝ x) ∘ q) t 1)
  have hcoordA : a = (tangentCoordChange 𝓘(ℝ, ℝ) p x p)
        (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) q t 1) := by
    calc
      a = NormedSpace.fromTangentSpace ((chartAt ℝ x) p)
          (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ((chartAt ℝ x) ∘ q) t 1) := by
        rfl
      _ = NormedSpace.fromTangentSpace ((chartAt ℝ x) p)
          ((tangentCoordChange 𝓘(ℝ, ℝ) p x p)
            (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) q t 1)) := by
        have hc := congrArg (NormedSpace.fromTangentSpace ((chartAt ℝ x) p)) hcoord
        simpa [p] using hc
      _ = _ := rfl
  have hcancel : (SteklovLean.chartFrame 𝓘(ℝ, ℝ) x p)
        ((tangentCoordChange 𝓘(ℝ, ℝ) p x p)
          (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) q t 1)) =
        mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) q t 1 := by
    have hc := congrArg (fun A : ℝ →L[ℝ] ℝ =>
      A (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) q t 1)) hframeReverse
    change (SteklovLean.chartFrame 𝓘(ℝ, ℝ) x p)
        ((tangentCoordChange 𝓘(ℝ, ℝ) p x p)
          (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) q t 1)) =
        mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) q t 1 at hc
    exact hc
  have hvelocity :
      mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) q t 1 =
        SteklovLean.chartFrameFib 𝓘(ℝ, ℝ) x p a := by
    calc
      _ = (SteklovLean.chartFrameFib 𝓘(ℝ, ℝ) x p)
            ((tangentCoordChange 𝓘(ℝ, ℝ) p x p)
              (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) q t 1)) := by
        change mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) q t 1 =
          (SteklovLean.chartFrame 𝓘(ℝ, ℝ) x p)
            ((tangentCoordChange 𝓘(ℝ, ℝ) p x p)
              (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) q t 1))
        exact hcancel.symm
      _ = _ := congrArg (SteklovLean.chartFrameFib 𝓘(ℝ, ℝ) x p) hcoordA.symm
  have hderiv : a = deriv (fun s => (chartAt ℝ x) (q s)) t := by
    dsimp [a, c]
    rw [mfderiv_eq_fderiv]
    change (fderiv ℝ (fun s => (chartAt ℝ x) (q s)) t) 1 = _
    exact fderiv_apply_one_eq_deriv (f := fun s => (chartAt ℝ x) (q s)) (x := t)
  have hderivNorm : ‖a‖ = |deriv (fun s => (chartAt ℝ x) (q s)) t| := by
    rw [hderiv, Real.norm_eq_abs]
  have hscalar : SteklovLean.chartFrameFib 𝓘(ℝ, ℝ) x p a =
      a • SteklovLean.chartFrameFib 𝓘(ℝ, ℝ) x p 1 := by
    change (SteklovLean.chartFrame 𝓘(ℝ, ℝ) x p) a =
      a • (SteklovLean.chartFrame 𝓘(ℝ, ℝ) x p) 1
    simpa only [smul_eq_mul, mul_one] using
      (SteklovLean.chartFrame 𝓘(ℝ, ℝ) x p).map_smul a (1 : ℝ)
  calc
    _ = ‖SteklovLean.chartFrameFib 𝓘(ℝ, ℝ) x p a‖ := congrArg norm hvelocity
    _ = ‖a • SteklovLean.chartFrameFib 𝓘(ℝ, ℝ) x p 1‖ := congrArg norm hscalar
    _ = _ := by rw [norm_smul, hderivNorm]

/-- The actual curve Jacobian in a Costa chart factors as the ordinary
coordinate Jacobian times the canonical Riemannian chart density. -/
theorem costaPhysicalHoleFrontierCurve_speed_eq_chartDensity_mul_deriv
    (hHM : HoffmanMeeks1985CostaEmbeddedness)
    (ε : ℝ) (hε : 0 < ε) (hερ : ε < costaBoundaryAtlasRadius hHM)
    (z : ℝ → ℂ) (hz : ContDiff ℝ ∞ z)
    (hfront : ∀ s : ℝ,
      costaTorusProjection (z s) ∈ frontier (costaPhysicalHoleDomain ε))
    (x : CostaPhysicalHoleBoundary ε) (t : ℝ) :
    letI : ChartedSpace ℝ (CostaPhysicalHoleBoundary ε) :=
      costaPhysicalBoundaryChartedSpace hHM ε hε hερ
    letI : IsManifold 𝓘(ℝ, ℝ) ∞ (CostaPhysicalHoleBoundary ε) :=
      costaPhysicalBoundary_isManifold hHM ε hε hερ
    letI := costaBoundaryFlatRiemannianBundle hHM ε hε hερ
    costaPhysicalHoleFrontierCurve ε z hfront t ∈ (chartAt ℝ x).source →
    ENNReal.ofReal ‖mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ)
        (costaPhysicalHoleFrontierCurve ε z hfront) t 1‖ =
      ENNReal.ofReal |deriv (fun s => (chartAt ℝ x)
        (costaPhysicalHoleFrontierCurve ε z hfront s)) t| *
      SteklovLean.riemannianChartDensity 𝓘(ℝ, ℝ)
        (Module.Basis.singleton Unit ℝ) x
        (extChartAt 𝓘(ℝ, ℝ) x
          (costaPhysicalHoleFrontierCurve ε z hfront t)) := by
  letI : ChartedSpace ℝ (CostaPhysicalHoleBoundary ε) :=
    costaPhysicalBoundaryChartedSpace hHM ε hε hερ
  letI : IsManifold 𝓘(ℝ, ℝ) ∞ (CostaPhysicalHoleBoundary ε) :=
    costaPhysicalBoundary_isManifold hHM ε hε hερ
  letI := costaBoundaryFlatRiemannianBundle hHM ε hε hερ
  intro hsrc
  rw [costaPhysicalHoleFrontierCurve_chart_speed_eq_frame_density
    hHM ε hε hερ z hz hfront x t hsrc,
    ENNReal.ofReal_mul (abs_nonneg _),
    riemannianChartDensity_real_one_eq_frame_norm x
      (costaPhysicalHoleFrontierCurve ε z hfront t)
      (by simpa only [extChartAt_source] using hsrc)]

/-- In the original complex lift used to define article arclength, the speed
has the same chart-density factorization. -/
theorem costaPhysicalHoleFrontierCurve_liftSpeed_eq_chartDensity_mul_deriv
    (hHM : HoffmanMeeks1985CostaEmbeddedness)
    (ε : ℝ) (hε : 0 < ε) (hερ : ε < costaBoundaryAtlasRadius hHM)
    (z : ℝ → ℂ) (hz : ContDiff ℝ ∞ z)
    (hfront : ∀ s : ℝ,
      costaTorusProjection (z s) ∈ frontier (costaPhysicalHoleDomain ε))
    (x : CostaPhysicalHoleBoundary ε) (t : ℝ) :
    letI : ChartedSpace ℝ (CostaPhysicalHoleBoundary ε) :=
      costaPhysicalBoundaryChartedSpace hHM ε hε hερ
    letI : IsManifold 𝓘(ℝ, ℝ) ∞ (CostaPhysicalHoleBoundary ε) :=
      costaPhysicalBoundary_isManifold hHM ε hε hερ
    letI := costaBoundaryFlatRiemannianBundle hHM ε hε hερ
    costaPhysicalHoleFrontierCurve ε z hfront t ∈ (chartAt ℝ x).source →
    ENNReal.ofReal ‖deriv z t‖ =
      ENNReal.ofReal |deriv (fun s => (chartAt ℝ x)
        (costaPhysicalHoleFrontierCurve ε z hfront s)) t| *
      SteklovLean.riemannianChartDensity 𝓘(ℝ, ℝ)
        (Module.Basis.singleton Unit ℝ) x
        (extChartAt 𝓘(ℝ, ℝ) x
          (costaPhysicalHoleFrontierCurve ε z hfront t)) := by
  letI : ChartedSpace ℝ (CostaPhysicalHoleBoundary ε) :=
    costaPhysicalBoundaryChartedSpace hHM ε hε hερ
  letI : IsManifold 𝓘(ℝ, ℝ) ∞ (CostaPhysicalHoleBoundary ε) :=
    costaPhysicalBoundary_isManifold hHM ε hε hερ
  letI := costaBoundaryFlatRiemannianBundle hHM ε hε hερ
  intro hsrc
  rw [← costaPhysicalHoleFrontierCurve_speed_eq_lift_deriv_norm
      hHM ε hε hερ z hz hfront t,
    costaPhysicalHoleFrontierCurve_speed_eq_chartDensity_mul_deriv
      hHM ε hε hερ z hz hfront x t hsrc]

/-- On a measurable parameter patch that stays in one genuine boundary
chart, the curve's speed-weighted measure becomes Lebesgue measure on the
coordinate image weighted by the canonical Riemannian chart density.  The
chart-coordinate injectivity and differentiability hypotheses are local
change-of-variables data; no equality of global boundary measures is assumed. -/
theorem costaPhysicalHoleFrontierCurve_chart_map_speedMeasure
    (hHM : HoffmanMeeks1985CostaEmbeddedness)
    (ε : ℝ) (hε : 0 < ε) (hερ : ε < costaBoundaryAtlasRadius hHM)
    (z : ℝ → ℂ) (hz : ContDiff ℝ ∞ z)
    (hfront : ∀ s : ℝ,
      costaTorusProjection (z s) ∈ frontier (costaPhysicalHoleDomain ε))
    (x : CostaPhysicalHoleBoundary ε) (s : Set ℝ)
    (hs : MeasurableSet s) :
    letI : ChartedSpace ℝ (CostaPhysicalHoleBoundary ε) :=
      costaPhysicalBoundaryChartedSpace hHM ε hε hερ
    letI : IsManifold 𝓘(ℝ, ℝ) ∞ (CostaPhysicalHoleBoundary ε) :=
      costaPhysicalBoundary_isManifold hHM ε hε hερ
    letI := costaBoundaryFlatRiemannianBundle hHM ε hε hερ
    (∀ t ∈ s, costaPhysicalHoleFrontierCurve ε z hfront t ∈
      (chartAt ℝ x).source) →
    Measurable (fun t : ℝ => (chartAt ℝ x)
      (costaPhysicalHoleFrontierCurve ε z hfront t)) →
    (∀ t ∈ s, HasDerivWithinAt
      (fun u : ℝ => (chartAt ℝ x)
        (costaPhysicalHoleFrontierCurve ε z hfront u))
      (deriv (fun u : ℝ => (chartAt ℝ x)
        (costaPhysicalHoleFrontierCurve ε z hfront u)) t) s t) →
    Set.InjOn (fun t : ℝ => (chartAt ℝ x)
      (costaPhysicalHoleFrontierCurve ε z hfront t)) s →
    Measurable (fun t : ℝ => ENNReal.ofReal |deriv
      (fun u : ℝ => (chartAt ℝ x)
        (costaPhysicalHoleFrontierCurve ε z hfront u)) t|) →
    Measure.map (fun t : ℝ => (chartAt ℝ x)
        (costaPhysicalHoleFrontierCurve ε z hfront t))
      ((volume.restrict s).withDensity (fun t => ENNReal.ofReal ‖deriv z t‖)) =
      (volume.restrict ((fun t : ℝ => (chartAt ℝ x)
        (costaPhysicalHoleFrontierCurve ε z hfront t)) '' s)).withDensity
          (SteklovLean.riemannianChartDensity 𝓘(ℝ, ℝ)
            (Module.Basis.singleton Unit ℝ) x) := by
  letI : ChartedSpace ℝ (CostaPhysicalHoleBoundary ε) :=
    costaPhysicalBoundaryChartedSpace hHM ε hε hερ
  letI : IsManifold 𝓘(ℝ, ℝ) ∞ (CostaPhysicalHoleBoundary ε) :=
    costaPhysicalBoundary_isManifold hHM ε hε hερ
  letI := costaBoundaryFlatRiemannianBundle hHM ε hε hερ
  letI := costaBoundaryFlatContinuousRiemannianBundle hHM ε hε hερ
  let q := costaPhysicalHoleFrontierCurve ε z hfront
  let f : ℝ → ℝ := fun t => (chartAt ℝ x) (q t)
  let ρ : ℝ → ENNReal :=
    SteklovLean.riemannianChartDensity 𝓘(ℝ, ℝ)
      (Module.Basis.singleton Unit ℝ) x
  intro hsrc hf hwithin hinj hderivMeas
  have hρ : Measurable ρ :=
    SteklovLean.measurable_riemannianChartDensity 𝓘(ℝ, ℝ)
      (Module.Basis.singleton Unit ℝ) x
  have hweight : ∀ᵐ t ∂(volume.restrict s),
      ENNReal.ofReal ‖deriv z t‖ =
        ENNReal.ofReal |deriv f t| * ρ (f t) := by
    filter_upwards [MeasureTheory.ae_restrict_mem hs] with t ht
    have hpoint := costaPhysicalHoleFrontierCurve_liftSpeed_eq_chartDensity_mul_deriv
      hHM ε hε hερ z hz hfront x t (hsrc t ht)
    have hcoord : extChartAt 𝓘(ℝ, ℝ) x (q t) = f t := by
      change ((chartAt ℝ x).extend 𝓘(ℝ, ℝ)) (q t) = (chartAt ℝ x) (q t)
      rw [OpenPartialHomeomorph.extend_coe]
      simp only [modelWithCornersSelf_coe, Function.comp_apply, id_eq]
    rw [hcoord] at hpoint
    simpa [f, q] using hpoint
  have hwith := withDensity_congr_ae hweight
  rw [hwith]
  exact map_abs_deriv_withDensity_eq_withDensity_image f
    (fun t => deriv f t) ρ hs hf
    (fun t ht => (hwithin t ht).hasFDerivWithinAt)
    hinj hderivMeas hρ

/-- The chart coordinate of the global article curve is automatically
injective on any parameter patch inside one chart.  This uses the actual
homeomorphism from the article circle to the frontier, together with the
injectivity of the chart on its source. -/
theorem costaPhysicalHoleFrontierCurve_chartCoordinate_injOn
    (hHM : HoffmanMeeks1985CostaEmbeddedness)
    (ε p : ℝ) (hε : 0 < ε) (hερ : ε < costaBoundaryAtlasRadius hHM)
    (hp : 0 < p)
    (z : ℝ → ℂ)
    (hfront : ∀ t : ℝ,
      costaTorusProjection (z t) ∈ frontier (costaPhysicalHoleDomain ε))
    (e : AddCircle p ≃ₜ CostaPhysicalHoleBoundary ε)
    (heval : ∀ t : ℝ, t ∈ Ico 0 p →
      (e (t : AddCircle p)).val = costaTorusProjection (z t))
    (x : CostaPhysicalHoleBoundary ε) (s : Set ℝ) :
    letI : ChartedSpace ℝ (CostaPhysicalHoleBoundary ε) :=
      costaPhysicalBoundaryChartedSpace hHM ε hε hερ
    s ⊆ Ioo 0 p →
    (∀ t ∈ s, costaPhysicalHoleFrontierCurve ε z hfront t ∈
      (chartAt ℝ x).source) →
    Set.InjOn (fun t : ℝ => (chartAt ℝ x)
      (costaPhysicalHoleFrontierCurve ε z hfront t)) s := by
  letI : ChartedSpace ℝ (CostaPhysicalHoleBoundary ε) :=
    costaPhysicalBoundaryChartedSpace hHM ε hε hερ
  letI : Fact (0 < p) := ⟨hp⟩
  let q := costaPhysicalHoleFrontierCurve ε z hfront
  intro hs hsrc t ht u hu hcoord
  have htIoo : t ∈ Ioo 0 p := hs ht
  have huIoo : u ∈ Ioo 0 p := hs hu
  have hqt : q t ∈ (chartAt ℝ x).source := hsrc t ht
  have hqu : q u ∈ (chartAt ℝ x).source := hsrc u hu
  have hq : q t = q u :=
    (chartAt ℝ x).injOn hqt hqu hcoord
  have htIco : t ∈ Ico 0 p := ⟨htIoo.1.le, htIoo.2⟩
  have huIco : u ∈ Ico 0 p := ⟨huIoo.1.le, huIoo.2⟩
  have heq : (t : AddCircle p) = (u : AddCircle p) := by
    apply e.injective
    apply Subtype.ext
    calc
      (e (t : AddCircle p)).val = (q t).val := by
        rw [heval t htIco]
        rfl
      _ = (q u).val := congrArg Subtype.val hq
      _ = (e (u : AddCircle p)).val := by
        rw [heval u huIco]
        rfl
  have htIoc : t ∈ Ioc 0 p := ⟨htIoo.1, le_of_lt htIoo.2⟩
  have huIoc : u ∈ Ioc 0 p := ⟨huIoo.1, le_of_lt huIoo.2⟩
  have htIoc' : t ∈ Ioc 0 (0 + p) := by simpa only [zero_add] using htIoc
  have huIoc' : u ∈ Ioc 0 (0 + p) := by simpa only [zero_add] using huIoc
  exact (AddCircle.coe_eq_coe_iff_of_mem_Ioc
    (p := p) (a := 0) htIoc' huIoc').mp heq

/-- On an open parameter patch contained in one actual boundary chart, all
regularity and measurability data for the local arclength change of variables
follow from the smooth frontier curve.  Only the chart-source condition is
needed from the patch; injectivity follows from the article circle
homeomorphism. -/
theorem costaPhysicalHoleFrontierCurve_chart_map_speedMeasure_of_open_patch
    (hHM : HoffmanMeeks1985CostaEmbeddedness)
    (ε p : ℝ) (hε : 0 < ε) (hερ : ε < costaBoundaryAtlasRadius hHM)
    (hp : 0 < p)
    (z : ℝ → ℂ) (hz : ContDiff ℝ ∞ z)
    (hfront : ∀ t : ℝ,
      costaTorusProjection (z t) ∈ frontier (costaPhysicalHoleDomain ε))
    (e : AddCircle p ≃ₜ CostaPhysicalHoleBoundary ε)
    (heval : ∀ t : ℝ, t ∈ Ico 0 p →
      (e (t : AddCircle p)).val = costaTorusProjection (z t))
    (x : CostaPhysicalHoleBoundary ε) (s : Set ℝ)
    (hs : IsOpen s) (hsperiod : s ⊆ Ioo 0 p) :
    letI : ChartedSpace ℝ (CostaPhysicalHoleBoundary ε) :=
      costaPhysicalBoundaryChartedSpace hHM ε hε hερ
    letI : IsManifold 𝓘(ℝ, ℝ) ∞ (CostaPhysicalHoleBoundary ε) :=
      costaPhysicalBoundary_isManifold hHM ε hε hερ
    letI := costaBoundaryFlatRiemannianBundle hHM ε hε hερ
    (∀ t ∈ s, costaPhysicalHoleFrontierCurve ε z hfront t ∈
      (chartAt ℝ x).source) →
    Measure.map (fun t : ℝ => (chartAt ℝ x)
        (costaPhysicalHoleFrontierCurve ε z hfront t))
      ((volume.restrict s).withDensity (fun t => ENNReal.ofReal ‖deriv z t‖)) =
      (volume.restrict ((fun t : ℝ => (chartAt ℝ x)
        (costaPhysicalHoleFrontierCurve ε z hfront t)) '' s)).withDensity
          (SteklovLean.riemannianChartDensity 𝓘(ℝ, ℝ)
      (Module.Basis.singleton Unit ℝ) x) := by
  classical
  letI : ChartedSpace ℝ (CostaPhysicalHoleBoundary ε) :=
    costaPhysicalBoundaryChartedSpace hHM ε hε hερ
  letI : IsManifold 𝓘(ℝ, ℝ) ∞ (CostaPhysicalHoleBoundary ε) :=
    costaPhysicalBoundary_isManifold hHM ε hε hερ
  letI := costaBoundaryFlatRiemannianBundle hHM ε hε hερ
  letI := costaBoundaryFlatContinuousRiemannianBundle hHM ε hε hερ
  let q := costaPhysicalHoleFrontierCurve ε z hfront
  let f : ℝ → ℝ := fun t => (chartAt ℝ x) (q t)
  let fpatch : ℝ → ℝ := s.piecewise f (fun _ => 0)
  let dpatch : ℝ → ℝ := s.piecewise (deriv f) (fun _ => 0)
  let ρ : ℝ → ENNReal :=
    SteklovLean.riemannianChartDensity 𝓘(ℝ, ℝ)
      (Module.Basis.singleton Unit ℝ) x
  intro hsrc
  have hfAt : ∀ t ∈ s, ContDiffAt ℝ ∞ f t := by
    intro t ht
    have hq : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ q t :=
      contMDiffAt_costaPhysicalHoleFrontierCurve
        hHM ε hε hερ z hz hfront t
    have hchart : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞
        (chartAt ℝ x) (q t) :=
      (contMDiffOn_chart (I := 𝓘(ℝ, ℝ)) (H := ℝ) (x := x)).contMDiffAt
        ((chartAt ℝ x).open_source.mem_nhds (hsrc t ht))
    exact contMDiffAt_iff_contDiffAt.mp (hchart.comp t hq)
  have hfCont : ContinuousOn f s := by
    intro t ht
    exact (hfAt t ht).continuousAt.continuousWithinAt
  have hfSmooth : ContDiffOn ℝ ∞ f s := by
    intro t ht
    exact (hfAt t ht).contDiffWithinAt
  have hfDerivCont : ContinuousOn (deriv f) s :=
    hfSmooth.continuousOn_deriv_of_isOpen hs (by simp)
  have hfpatch : Measurable fpatch := by
    dsimp [fpatch]
    exact hfCont.measurable_piecewise continuousOn_const hs.measurableSet
  have hdensityPatch :
      Measurable (fun t => ENNReal.ofReal |dpatch t|) := by
    have hcontinuous : ContinuousOn
        (fun t => ENNReal.ofReal |deriv f t|) s :=
      ENNReal.continuous_ofReal.comp_continuousOn
        (continuous_abs.comp_continuousOn hfDerivCont)
    have hmeas := ContinuousOn.measurable_piecewise
      (f := fun t => ENNReal.ofReal |deriv f t|)
      (g := fun _ : ℝ => (0 : ENNReal)) hcontinuous
      continuousOn_const hs.measurableSet
    have heq : (fun t => ENNReal.ofReal |dpatch t|) =
        s.piecewise (fun t => ENNReal.ofReal |deriv f t|) (fun _ => 0) := by
      funext t
      by_cases ht : t ∈ s <;> simp [dpatch, ht]
    rw [heq]
    exact hmeas
  have hfWithin : ∀ t ∈ s, HasDerivWithinAt fpatch (dpatch t) s t := by
    intro t ht
    have hlocal : fpatch =ᶠ[𝓝 t] f :=
      (hs.eventually_mem ht).mono fun u hu => by simp [fpatch, hu]
    have hderiv : HasDerivAt f (deriv f t) t :=
      ((hfAt t ht).differentiableAt (by simp)).hasDerivAt
    have hpatchDeriv : HasDerivAt fpatch (deriv f t) t :=
      hderiv.congr_of_eventuallyEq hlocal
    simpa [dpatch, ht] using hpatchDeriv.hasDerivWithinAt
  have hinj : Set.InjOn (fun t : ℝ => fpatch t) s := by
    intro t ht u hu htu
    have hinj' := costaPhysicalHoleFrontierCurve_chartCoordinate_injOn
      hHM ε p hε hερ hp z hfront e heval x s hsperiod hsrc
    apply hinj' ht hu
    simpa [fpatch, ht, hu, f, q] using htu
  have hρ : Measurable ρ :=
    SteklovLean.measurable_riemannianChartDensity 𝓘(ℝ, ℝ)
      (Module.Basis.singleton Unit ℝ) x
  have hweight : ∀ᵐ t ∂(volume.restrict s),
      ENNReal.ofReal ‖deriv z t‖ =
        ENNReal.ofReal |dpatch t| * ρ (fpatch t) := by
    filter_upwards [MeasureTheory.ae_restrict_mem hs.measurableSet] with t ht
    have hpoint := costaPhysicalHoleFrontierCurve_liftSpeed_eq_chartDensity_mul_deriv
      hHM ε hε hερ z hz hfront x t (hsrc t ht)
    have hcoord : extChartAt 𝓘(ℝ, ℝ) x (q t) = f t := by
      change ((chartAt ℝ x).extend 𝓘(ℝ, ℝ)) (q t) = (chartAt ℝ x) (q t)
      rw [OpenPartialHomeomorph.extend_coe]
      simp only [modelWithCornersSelf_coe, Function.comp_apply, id_eq]
    rw [hcoord] at hpoint
    simpa [dpatch, fpatch, f, q, ht] using hpoint
  have hmapPatch := map_abs_deriv_withDensity_eq_withDensity_image
    fpatch dpatch ρ hs.measurableSet hfpatch hfWithin hinj hdensityPatch hρ
  have hmapEq : Measure.map f
      ((volume.restrict s).withDensity (fun t => ENNReal.ofReal ‖deriv z t‖)) =
      Measure.map fpatch
        ((volume.restrict s).withDensity (fun t => ENNReal.ofReal ‖deriv z t‖)) := by
    apply Measure.map_congr
    have hsAE : ∀ᵐ t ∂((volume.restrict s).withDensity
        (fun t => ENNReal.ofReal ‖deriv z t‖)), t ∈ s :=
      (withDensity_absolutelyContinuous _ _).ae_le
        (MeasureTheory.ae_restrict_mem hs.measurableSet)
    filter_upwards [hsAE] with t ht
    simp [fpatch, ht]
  have himage : fpatch '' s = f '' s := by
    ext y
    simp only [mem_image]
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ⟨t, ht, by simp [fpatch, ht]⟩
    · rintro ⟨t, ht, rfl⟩
      exact ⟨t, ht, by simp [fpatch, ht]⟩
  have hwith : (volume.restrict s).withDensity
      (fun t => ENNReal.ofReal ‖deriv z t‖) =
      (volume.restrict s).withDensity
        (fun t => ENNReal.ofReal |dpatch t| * ρ (fpatch t)) :=
    withDensity_congr_ae hweight
  rw [hmapEq, hwith, hmapPatch, himage]

/-- For every boundary chart, the actual article circle has an open
parameter patch consisting of exactly the points whose frontier values lie
in that chart (with the period seam removed).  On this patch the automatic
local speed-to-Riemannian-density transport applies. -/
theorem costaPhysicalHoleFrontierCurve_chart_map_speedMeasure_on_chart
    (hHM : HoffmanMeeks1985CostaEmbeddedness)
    (ε p : ℝ) (hε : 0 < ε) (hερ : ε < costaBoundaryAtlasRadius hHM)
    (hp : 0 < p)
    (z : ℝ → ℂ) (hz : ContDiff ℝ ∞ z)
    (hfront : ∀ t : ℝ,
      costaTorusProjection (z t) ∈ frontier (costaPhysicalHoleDomain ε))
    (e : AddCircle p ≃ₜ CostaPhysicalHoleBoundary ε)
    (heval : ∀ t : ℝ, t ∈ Ico 0 p →
      (e (t : AddCircle p)).val = costaTorusProjection (z t)) :
    letI : ChartedSpace ℝ (CostaPhysicalHoleBoundary ε) :=
      costaPhysicalBoundaryChartedSpace hHM ε hε hερ
    letI : IsManifold 𝓘(ℝ, ℝ) ∞ (CostaPhysicalHoleBoundary ε) :=
      costaPhysicalBoundary_isManifold hHM ε hε hερ
    letI := costaBoundaryFlatRiemannianBundle hHM ε hε hερ
    ∀ x : CostaPhysicalHoleBoundary ε,
      let q := costaPhysicalHoleFrontierCurve ε z hfront
      let s := q ⁻¹' (chartAt ℝ x).source ∩ Ioo 0 p
      IsOpen s ∧
        Measure.map (fun t : ℝ => (chartAt ℝ x) (q t))
          ((volume.restrict s).withDensity
            (fun t => ENNReal.ofReal ‖deriv z t‖)) =
          (volume.restrict ((fun t : ℝ => (chartAt ℝ x) (q t)) '' s)).withDensity
            (SteklovLean.riemannianChartDensity 𝓘(ℝ, ℝ)
              (Module.Basis.singleton Unit ℝ) x) := by
  letI : ChartedSpace ℝ (CostaPhysicalHoleBoundary ε) :=
    costaPhysicalBoundaryChartedSpace hHM ε hε hερ
  letI : IsManifold 𝓘(ℝ, ℝ) ∞ (CostaPhysicalHoleBoundary ε) :=
    costaPhysicalBoundary_isManifold hHM ε hε hερ
  letI := costaBoundaryFlatRiemannianBundle hHM ε hε hερ
  intro x
  let q := costaPhysicalHoleFrontierCurve ε z hfront
  let s := q ⁻¹' (chartAt ℝ x).source ∩ Ioo 0 p
  have hqcont : Continuous q := by
    have hpcont : Continuous (fun t : ℝ => costaTorusProjection (z t)) :=
      contMDiff_costaTorusProjection.continuous.comp hz.continuous
    exact hpcont.subtype_mk hfront
  have hs : IsOpen s := by
    dsimp [s]
    exact ((chartAt ℝ x).open_source.preimage hqcont).inter isOpen_Ioo
  have hsperiod : s ⊆ Ioo 0 p := by
    exact inter_subset_right
  have hsrc : ∀ t ∈ s, q t ∈ (chartAt ℝ x).source := by
    intro t ht
    exact ht.1
  refine ⟨hs, ?_⟩
  exact costaPhysicalHoleFrontierCurve_chart_map_speedMeasure_of_open_patch
    hHM ε p hε hερ hp z hz hfront e heval x s hs hsperiod hsrc

end SteklovLean.Costa
