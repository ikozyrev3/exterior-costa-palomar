module

public import SteklovLean.Costa.BoundaryChartDerivativeTransfer

@[expose] public section

/-! Shrink an actual Costa half-collar until its lifted normal chart is
bi-Lipschitz, using continuity of the derivative and convexity of the box. -/
noncomputable section
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 800000
namespace SteklovLean.Costa

open Filter Set Manifold
open scoped NNReal ContDiff Manifold Topology

lemma convex_lower_distortion_of_derivative_close
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {S : Set E} (hS : Convex ℝ S) (ψ : E → F) (A : E →L[ℝ] F)
    (m δ : ℝ) (hm : ∀ v, m * ‖v‖ ≤ ‖A v‖)
    (hdiff : ∀ y ∈ S, DifferentiableAt ℝ ψ y)
    (hclose : ∀ y ∈ S, ‖fderiv ℝ ψ y - A‖ ≤ δ) :
    ∀ y ∈ S, ∀ z ∈ S, (m - δ) * ‖y - z‖ ≤ ‖ψ y - ψ z‖ := by
  let g : E → F := fun x => ψ x - A x
  have hgd (y : E) (hy : y ∈ S) : HasFDerivAt g (fderiv ℝ ψ y - A) y := by
    have hψ := (hdiff y hy).hasFDerivAt
    have hA : HasFDerivAt (fun x => A x) A y := A.hasFDerivAt
    convert hψ.sub hA using 1
  have hdiffg : ∀ y ∈ S, DifferentiableAt ℝ g y := fun y hy => (hgd y hy).differentiableAt
  have hboundg : ∀ y ∈ S, ‖fderiv ℝ g y‖ ≤ δ := by
    intro y hy
    rw [(hgd y hy).fderiv]
    exact hclose y hy
  intro y hy z hz
  have hmv := hS.norm_image_sub_le_of_norm_fderiv_le hdiffg hboundg hz hy
  have herror : ‖g y - g z‖ ≤ δ * ‖y - z‖ := by
    simpa using hmv
  have hAyz : m * ‖y - z‖ ≤ ‖A (y - z)‖ := hm (y - z)
  have hdecomp : A (y - z) = (ψ y - ψ z) - (g y - g z) := by
    simp only [g, map_sub]
    abel_nf
  have htriangle : ‖A (y - z)‖ ≤ ‖ψ y - ψ z‖ + ‖g y - g z‖ := by
    rw [hdecomp]
    exact norm_sub_le _ _
  nlinarith [norm_nonneg (y - z), norm_nonneg (ψ y - ψ z)]

/-- Every sufficiently small actual Costa boundary has one normal half-box on
which the inverse lift is bi-Lipschitz. The lower constant follows from the
true invertible differential at the center and continuity of that differential;
the upper constant is the chart derivative bound. The source-carrier and
weighted-source regularity data on this same box are retained. -/
theorem costa_exists_weighted_source_closed_boundary_coordinates_bilipschitz
    (hHM : HoffmanMeeks1985CostaEmbeddedness) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ costaPhysicalHoleFrontierRadius hHM ∧
      ∀ (ε : ℝ) (hε : 0 < ε), ε < ρ → ∀ q ∈ frontier (costaPhysicalHoleDomain ε),
        ∃ d : OpenPartialHomeomorph CostaParameterTorus (ℝ × ℝ),
        ∃ r : ℝ, ∃ V W : Set (ℝ × ℝ), ∃ ψ : (ℝ × ℝ) → ℂ,
        ∃ c C : ℝ,
          0 < r ∧ q ∈ d.source ∧ d q = (ε, 0) ∧
          ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ × ℝ) ∞ d d.source ∧
          ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) ∞ d.symm d.target ∧
          (∀ p ∈ d.source,
            p ∈ frontier (costaPhysicalHoleDomain ε) ↔ (d p).1 = ε) ∧
          (∀ p ∈ d.source,
            p ∈ costaPhysicalHoleDomain ε ↔ ε ≤ (d p).1) ∧
          IsOpen V ∧ d q ∈ V ∧ V ⊆ d.target ∧
          closure (costaBoundaryCoordinateBox ε r) ⊆ W ∧
          IsOpen W ∧ d q ∈ W ∧ W ⊆ V ∧
          ContDiffOn ℝ ∞ ψ V ∧
          (∀ y ∈ V, costaTorusProjection (ψ y) = d.symm y) ∧
          MapsTo ψ (closure (costaBoundaryCoordinateBox ε r))
            (costaPhysicalHoleClosedLift ε) ∧
          MapsTo ψ (costaBoundaryCoordinateBox ε r)
            (costaPhysicalHoleInteriorLift ε) ∧
          0 < c ∧ 0 < C ∧
          (∀ y ∈ closure (costaBoundaryCoordinateBox ε r), ∀ v : ℝ × ℝ,
            c * ‖v‖ ≤ ‖fderiv ℝ ψ y v‖ ∧
            ‖fderiv ℝ ψ y v‖ ≤ C * ‖v‖) ∧
          (∀ y ∈ costaBoundaryCoordinateBox ε r, ∀ z ∈ costaBoundaryCoordinateBox ε r,
            (c / 2) * ‖y - z‖ ≤ ‖ψ y - ψ z‖ ∧
            ‖ψ y - ψ z‖ ≤ C * ‖y - z‖) ∧
          ∀ (α : ℝ≥0) (u : CostaPhysicalHoleWeightedSource hHM ε hε α),
            ContDiffOn ℝ 2
              (openLiftReading (costaPhysicalHoleClosedLift ε)
                (costaPhysicalHoleClosedReading ε)
                (localWeightedHolderScalarMultiplier (costaPhysicalHoleWeight hHM ε) u.val.1) ∘ ψ)
              (closure (costaBoundaryCoordinateBox ε r)) := by
  obtain ⟨ρ, hρ, hρle, hcoordinates⟩ :=
    costa_exists_weighted_source_closed_boundary_coordinates_with_local_derivative_bounds hHM
  refine ⟨ρ, hρ, hρle, ?_⟩
  intro ε hε hερ q hq
  obtain ⟨d, r₀, V, W, ψ, c, C, hr₀, hqs, hcenter, hd, hdi, hside, hdomainSide,
      hV, hVcenter, hVtarget, hboxW₀, hW, hWcenter, hWV, hψ, hproj, hT₀, hU₀,
      hc, hC, hbounds₀, hregular₀⟩ := hcoordinates ε hε hερ q hq
  have hcenterW : (ε, 0) ∈ W := by simpa [hcenter] using hWcenter
  have hderivCont : ContinuousOn (fderiv ℝ ψ) V :=
    hψ.continuousOn_fderiv_of_isOpen hV (by norm_num)
  have hderivAt : ContinuousAt (fderiv ℝ ψ) (ε, 0) :=
    hderivCont.continuousAt (hV.mem_nhds (by simpa [hcenter] using hVcenter))
  have hhalf : 0 < c / 2 := by positivity
  let A : (ℝ × ℝ) →L[ℝ] ℂ := fderiv ℝ ψ (ε, 0)
  have hball : Metric.ball A (c / 2) ∈ 𝓝 A :=
    Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hhalf)
  have hclose : ∀ᶠ y in 𝓝 (ε, 0), ‖fderiv ℝ ψ y - A‖ < c / 2 := by
    filter_upwards [hderivAt hball] with y hy
    simpa [A, dist_eq_norm] using Metric.mem_ball.mp hy
  have hsmall : W ∩ {y | ‖fderiv ℝ ψ y - A‖ < c / 2} ∈ 𝓝 (ε, 0) :=
    Filter.inter_mem (hW.mem_nhds hcenterW) hclose
  obtain ⟨O, hOsub, hOopen, hOcenter⟩ := _root_.mem_nhds_iff.mp hsmall
  let U := W ∩ O
  have hUopen : IsOpen U := hW.inter hOopen
  have hUcenter : (ε, 0) ∈ U := ⟨hcenterW, hOcenter⟩
  obtain ⟨r₁, hr₁, hrU⟩ := costaBoundaryCoordinateBox_exists_in_open ε U hUopen hUcenter
  let r := min r₀ r₁
  have hr : 0 < r := lt_min hr₀ hr₁
  have hle₀ : r ≤ r₀ := min_le_left r₀ r₁
  have hle₁ : r ≤ r₁ := min_le_right r₀ r₁
  have hboxSub₀ : closure (costaBoundaryCoordinateBox ε r) ⊆
      closure (costaBoundaryCoordinateBox ε r₀) :=
    costaBoundaryCoordinateBox_closure_mono ε hr hr₀ hle₀
  have hboxOpenSub₀ : costaBoundaryCoordinateBox ε r ⊆ costaBoundaryCoordinateBox ε r₀ := by
    intro y hy
    rw [costaBoundaryCoordinateBox] at hy ⊢
    rcases hy with ⟨⟨hy₁, hy₂⟩, ⟨hy₃, hy₄⟩⟩
    constructor
    · constructor
      · exact hy₁
      · dsimp [r] at hle₀
        linarith
    · constructor <;> dsimp [r] at hle₀ <;> linarith
  have hboxU : closure (costaBoundaryCoordinateBox ε r) ⊆ U :=
    (costaBoundaryCoordinateBox_closure_mono ε hr hr₁ hle₁).trans hrU
  have hboxW : closure (costaBoundaryCoordinateBox ε r) ⊆ W := fun y hy => (hboxU hy).1
  have hboxV : closure (costaBoundaryCoordinateBox ε r) ⊆ V := hboxW.trans hWV
  have hT : MapsTo ψ (closure (costaBoundaryCoordinateBox ε r))
      (costaPhysicalHoleClosedLift ε) := fun y hy => hT₀ (hboxSub₀ hy)
  have hU : MapsTo ψ (costaBoundaryCoordinateBox ε r)
      (costaPhysicalHoleInteriorLift ε) := fun y hy => hU₀
        (hboxOpenSub₀ hy)
  have hbounds : ∀ y ∈ closure (costaBoundaryCoordinateBox ε r), ∀ v : ℝ × ℝ,
      c * ‖v‖ ≤ ‖fderiv ℝ ψ y v‖ ∧ ‖fderiv ℝ ψ y v‖ ≤ C * ‖v‖ := by
    intro y hy v
    exact hbounds₀ y (hboxSub₀ hy) v
  have hdiff : ∀ y ∈ costaBoundaryCoordinateBox ε r, DifferentiableAt ℝ ψ y := by
    intro y hy
    have hyV : y ∈ V := hboxV (subset_closure hy)
    exact ((hψ.differentiableOn (by norm_num)) y hyV).differentiableAt
      (hV.mem_nhds hyV)
  have hUpper : ∀ y ∈ costaBoundaryCoordinateBox ε r, ‖fderiv ℝ ψ y‖ ≤ C := by
    intro y hy
    rw [ContinuousLinearMap.opNorm_le_iff (le_of_lt hC)]
    intro v
    exact (hbounds y (subset_closure hy) v).2
  have hψLip : LipschitzOnWith C.toNNReal ψ (costaBoundaryCoordinateBox ε r) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro y hy z hz
    rw [dist_eq_norm]
    simpa only [dist_eq_norm, Real.coe_toNNReal C hC.le, norm_sub_rev] using
      (costaBoundaryCoordinateBox_convex ε r).norm_image_sub_le_of_norm_fderiv_le
        hdiff hUpper hy hz
  have hcloseBox : ∀ y ∈ costaBoundaryCoordinateBox ε r,
      ‖fderiv ℝ ψ y - A‖ ≤ c / 2 := by
    intro y hy
    have hyU := hboxU (subset_closure hy)
    exact (hOsub hyU.2).2.le
  have hAlo (v : ℝ × ℝ) : c * ‖v‖ ≤ ‖A v‖ := by
    have hcenterBox : (ε, 0) ∈ closure (costaBoundaryCoordinateBox ε r) :=
      costaBoundaryCoordinateBox_center_mem_closure ε r hr
    simpa [A] using (hbounds (ε, 0) hcenterBox v).1
  have hψLower := convex_lower_distortion_of_derivative_close
    (costaBoundaryCoordinateBox_convex ε r) ψ A c (c / 2) hAlo
    hdiff hcloseBox
  have hψUpper : ∀ y ∈ costaBoundaryCoordinateBox ε r, ∀ z ∈ costaBoundaryCoordinateBox ε r,
      ‖ψ y - ψ z‖ ≤ C * ‖y - z‖ := by
    intro y hy z hz
    have h := hψLip.dist_le_mul y hy z hz
    rw [dist_eq_norm] at h
    simpa only [Real.coe_toNNReal C hC.le, dist_eq_norm] using h
  refine ⟨d, r, V, W, ψ, c, C, hr, hqs, hcenter, hd, hdi, hside, hdomainSide,
    hV, hVcenter, hVtarget, hboxW, hW, hWcenter, hWV, hψ, hproj, hT, hU,
    hc, hC, hbounds, ?_, ?_⟩
  · intro y hy z hz
    constructor
    · have hlower := hψLower y hy z hz
      nlinarith [hlower]
    · exact hψUpper y hy z hz
  · intro α u
    exact hregular₀ α u |>.mono hboxSub₀

end SteklovLean.Costa
