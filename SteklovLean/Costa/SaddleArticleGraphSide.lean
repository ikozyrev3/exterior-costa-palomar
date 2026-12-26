module

public import Mathlib.Analysis.Calculus.FDeriv.Extend
public import Mathlib.Topology.EMetricSpace.BoundedVariation
public import SteklovLean.Costa.ExternalObliqueSchauder

@[expose] public section

/-! Pull a genuine article conormal derivative back to the vertical direction
of the actual tangent-normal graph chart. -/

noncomputable section
namespace SteklovLean.Costa

open Metric Set
open scoped Topology ContDiff Manifold

set_option maxHeartbeats 2000000

/-- Linear coordinate map from a real pair to the actual tangent-normal
frame at a regular curve point. -/
def costaArticleGraphFrameLinearMap
    (v : ℝ) (u n : ℂ) : (ℝ × ℝ) →L[ℝ] ℂ :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (v • u) +
    (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (v • n)

/-- The tangent-normal frame map evaluated on a coordinate pair. -/
theorem costaArticleGraphFrameLinearMap_apply
    (v : ℝ) (u n : ℂ) (p : ℝ × ℝ) :
    costaArticleGraphFrameLinearMap v u n p =
      (v * p.1) • u + (v * p.2) • n := by
  simp [costaArticleGraphFrameLinearMap,
    ContinuousLinearMap.smulRight_apply, mul_comm]
  ring

/-- Affine map from the actual article graph coordinates to the rescaled
ambient plane. -/
def costaArticleGraphAffineMap
    (γ : ℝ → ℂ) (t₀ κ : ℝ) (z₀ : ℂ) : (ℝ × ℝ) → ℂ := by
  let v : ℝ := ‖deriv γ t₀‖
  let u : ℂ := v⁻¹ • deriv γ t₀
  let n : ℂ := Complex.I * u
  let K := κ • costaArticleGraphFrameLinearMap v u n
  exact (fun _ : ℝ × ℝ => z₀ + κ • γ t₀) + fun p => K p

/-- The affine frame sends every point of the actual curve graph to its
original ambient point. -/
theorem costaArticleGraphAffineMap_graph_point_eq
    (γ : ℝ → ℂ) (t₀ : ℝ) (hspeed : 0 < ‖deriv γ t₀‖)
    (c : CostaBoundaryProjectionFlatteningChart γ t₀)
    (κ : ℝ) (z₀ : ℂ) (x : ℝ) (hx : x ∈ c.parameterChart.target) :
    costaArticleGraphAffineMap γ t₀ κ z₀ (x, c.graphFunction x) =
      z₀ + κ • γ (c.parameterChart.symm x) := by
  let v : ℝ := ‖deriv γ t₀‖
  let u : ℂ := v⁻¹ • deriv γ t₀
  let n : ℂ := Complex.I * u
  let L : (ℝ × ℝ) →L[ℝ] ℂ := costaArticleGraphFrameLinearMap v u n
  let K : (ℝ × ℝ) →L[ℝ] ℂ := κ • L
  let A : (ℝ × ℝ) → ℂ := costaArticleGraphAffineMap γ t₀ κ z₀
  have hgraph := CostaBoundaryProjectionFlatteningChart.graph_parameter_affine_identity
    γ t₀ hspeed c x hx
  have hgraph' : γ (c.parameterChart.symm x) =
      γ t₀ + (v * x) • u + (v * c.graphFunction x) • n := by
    exact hgraph
  have hframe : L (x, c.graphFunction x) =
      γ (c.parameterChart.symm x) - γ t₀ := by
    rw [costaArticleGraphFrameLinearMap_apply]
    change (v * x) • u + (v * c.graphFunction x) • n = _
    calc
      (v * x) • u + (v * c.graphFunction x) • n =
          (γ t₀ + (v * x) • u + (v * c.graphFunction x) • n) - γ t₀ := by
            abel
      _ = γ (c.parameterChart.symm x) - γ t₀ := by rw [hgraph']
  change z₀ + κ • γ t₀ + K (x, c.graphFunction x) = _
  rw [show K (x, c.graphFunction x) =
    κ • L (x, c.graphFunction x) from rfl, hframe]
  rw [smul_sub]
  abel

/-- A quantitative negative derivative of a smooth level along the article's
unit normal gives a quantitative vertical derivative in the genuine graph
coordinates. The proof retains the losses from the tangent chart and the
graph-conormal decomposition. -/
theorem costaArticleGraph_vertical_derivative_bound
    (γ : ℝ → ℂ) (hγ : ContDiff ℝ ∞ γ)
    (hsecond : ∀ t : ℝ, ‖deriv (deriv γ) t‖ ≤ 2)
    (hregular : ∀ t : ℝ, 0 < ‖deriv γ t‖)
    (t₀ : ℝ) (htangentSpeed : (1 / 2 : ℝ) ≤ ‖deriv γ t₀‖)
    (c : CostaBoundaryProjectionFlatteningChart γ t₀)
    (x : ℝ) (hx : x ∈ closedBall 0 (1 / 32 : ℝ))
    (κ : ℝ) (hκ : 0 < κ) (z₀ : ℂ) (F : ℂ → ℝ) (level : ℝ)
    (hF : DifferentiableAt ℝ F
      (z₀ + κ • γ (c.parameterChart.symm x)))
    (hboundary : ∀ x ∈ c.parameterChart.target,
      F (z₀ + κ • γ (c.parameterChart.symm x)) = level)
    (m : ℝ) (hm : 0 < m)
    (houtward : fderiv ℝ F
      (z₀ + κ • γ (c.parameterChart.symm x))
      ((‖deriv γ (c.parameterChart.symm x)‖⁻¹ : ℝ) •
        (Complex.I * deriv γ (c.parameterChart.symm x))) ≤ -m) :
    fderiv ℝ (fun p : ℝ × ℝ =>
      F (costaArticleGraphAffineMap γ t₀ κ z₀ p))
      (x, c.graphFunction x) (0, 1) ≤ -(κ * m / 4) := by
  let v : ℝ := ‖deriv γ t₀‖
  let u : ℂ := v⁻¹ • deriv γ t₀
  let n : ℂ := Complex.I * u
  let L : (ℝ × ℝ) →L[ℝ] ℂ := costaArticleGraphFrameLinearMap v u n
  let K : (ℝ × ℝ) →L[ℝ] ℂ := κ • L
  let A : (ℝ × ℝ) → ℂ := costaArticleGraphAffineMap γ t₀ κ z₀
  let p : ℝ × ℝ := (x, c.graphFunction x)
  let H : ℝ × ℝ → ℝ := fun q => F (A q)
  have hvpos : 0 < v := by dsimp [v]; exact hregular t₀
  have hvne : v ≠ 0 := ne_of_gt hvpos
  have hslope : 0 < deriv (c.parameterChart : ℝ → ℝ)
      (c.parameterChart.symm x) :=
    c.parameter_deriv_pos γ hγ hsecond t₀ htangentSpeed x hx
  have hspeed : 0 < ‖deriv γ (c.parameterChart.symm x)‖ :=
    hregular (c.parameterChart.symm x)
  let s : ℝ := ‖deriv γ (c.parameterChart.symm x)‖⁻¹ *
    deriv (c.parameterChart : ℝ → ℝ) (c.parameterChart.symm x)
  have hs : 0 < s := by
    dsimp [s]
    exact mul_pos (inv_pos.mpr hspeed) hslope
  have hsne : s ≠ 0 := ne_of_gt hs
  have hxTarget : x ∈ c.parameterChart.target :=
    c.target_uniform_radius hx
  have htangentFrame :=
    CostaBoundaryProjectionFlatteningChart.graph_unit_rotated_tangent_coordinates
      γ hγ t₀ hvpos c x hxTarget
  let normal : ℂ :=
    (‖deriv γ (c.parameterChart.symm x)‖⁻¹ : ℝ) •
      (Complex.I * deriv γ (c.parameterChart.symm x))
  let graphConormal : ℝ × ℝ := (-deriv c.graphFunction x, 1)
  let normalCoordinates : ℝ × ℝ :=
    costaBoundaryProjectionVectorCoordinates γ t₀ normal
  have hnormalFrame := costaBoundaryProjectionVectorCoordinates_reconstruct
    γ t₀ hvpos normal
  have hLnormal : L normalCoordinates = normal := by
    rw [costaArticleGraphFrameLinearMap_apply]
    simpa [normalCoordinates, normal, v, u, n, smul_smul, mul_comm,
      mul_left_comm, mul_assoc] using hnormalFrame.symm
  have hu : ‖u‖ = 1 := by
    change ‖(v⁻¹ : ℝ) • deriv γ t₀‖ = 1
    rw [norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr hvpos.le)]
    dsimp [v]
    exact inv_mul_cancel₀ (ne_of_gt hvpos)
  have hn : ‖n‖ = 1 := by
    dsimp [n]
    rw [norm_mul, Complex.norm_I, one_mul]
    exact hu
  have hnormalNorm : ‖normal‖ = 1 := by
    change ‖(‖deriv γ (c.parameterChart.symm x)‖⁻¹ : ℝ) •
      (Complex.I * deriv γ (c.parameterChart.symm x))‖ = 1
    rw [norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr hspeed.le), norm_mul,
      Complex.norm_I, one_mul]
    exact inv_mul_cancel₀ (ne_of_gt hspeed)
  have hvInv : v⁻¹ ≤ 2 := by
    calc
      v⁻¹ ≤ (1 / 2 : ℝ)⁻¹ :=
        (inv_le_inv₀ hvpos (by norm_num)).2 (by simpa [v] using htangentSpeed)
      _ = 2 := by norm_num
  have hnormalCoordinatesSecond : normalCoordinates.2 = s := by
    rw [show normalCoordinates = s • graphConormal from htangentFrame]
    simp [graphConormal]
  have hnormalCoordinatesBound : |normalCoordinates.2| ≤ v⁻¹ := by
    change |v⁻¹ * inner ℝ n normal| ≤ v⁻¹
    rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hvpos.le)]
    calc
      v⁻¹ * |inner ℝ n normal| ≤ v⁻¹ * (‖n‖ * ‖normal‖) :=
        mul_le_mul_of_nonneg_left (abs_real_inner_le_norm n normal)
          (inv_nonneg.mpr hvpos.le)
      _ = v⁻¹ := by rw [hn, hnormalNorm]; ring
  have hsUpper : s ≤ 2 := by
    calc
      s ≤ |s| := le_abs_self s
      _ = |normalCoordinates.2| := by rw [hnormalCoordinatesSecond]
      _ ≤ v⁻¹ := hnormalCoordinatesBound
      _ ≤ 2 := hvInv
  have hnormalGraph : normal = s • L graphConormal := by
    calc
      normal = L normalCoordinates := hLnormal.symm
      _ = L (s • graphConormal) := by
        rw [show normalCoordinates = s • graphConormal from htangentFrame]
      _ = s • L graphConormal := L.map_smul s graphConormal
  have hKconormal : K graphConormal = (κ / s) • normal := by
    have hscalar : κ = (κ / s) * s := by
      field_simp [hsne]
    calc
      K graphConormal = κ • L graphConormal := rfl
      _ = ((κ / s) * s) • L graphConormal :=
        congrArg (fun a : ℝ => a • L graphConormal) hscalar
      _ = (κ / s) • (s • L graphConormal) := by rw [smul_smul]
      _ = (κ / s) • normal := by rw [← hnormalGraph]
  have hLgraph (r : ℝ) (hr : r ∈ c.parameterChart.target) :
      L (r, c.graphFunction r) =
        γ (c.parameterChart.symm r) - γ t₀ := by
    have hgraph := CostaBoundaryProjectionFlatteningChart.graph_parameter_affine_identity
      γ t₀ hvpos c r hr
    rw [costaArticleGraphFrameLinearMap_apply]
    rw [hgraph]
    abel
  have hbaseOnGraph (r : ℝ) (hr : r ∈ c.parameterChart.target) :
      A (r, c.graphFunction r) = z₀ + κ • γ (c.parameterChart.symm r) := by
    change z₀ + κ • γ t₀ + K (r, c.graphFunction r) = _
    rw [show K (r, c.graphFunction r) = κ • L (r, c.graphFunction r) from rfl,
      hLgraph r hr]
    rw [smul_sub]
    abel
  have hbase : A p = z₀ + κ • γ (c.parameterChart.symm x) := by
    dsimp [p]
    exact hbaseOnGraph x hxTarget
  have hAderiv : HasFDerivAt A K p := by
    change HasFDerivAt
      ((fun _ : ℝ × ℝ => z₀ + κ • γ t₀) + fun q => K q) K p
    simpa only [zero_add] using
      (hasFDerivAt_const (z₀ + κ • γ t₀) p).add K.hasFDerivAt
  have hFAt : DifferentiableAt ℝ F (A p) := by
    rw [hbase]
    exact hF
  have houtwardAt : fderiv ℝ F (A p)
      ((‖deriv γ (c.parameterChart.symm x)‖⁻¹ : ℝ) •
        (Complex.I * deriv γ (c.parameterChart.symm x))) ≤ -m := by
    rw [hbase]
    exact houtward
  have hFderiv := hFAt.hasFDerivAt
  have hHderiv : HasFDerivAt H ((fderiv ℝ F (A p)).comp K) p := by
    exact hFderiv.comp p hAderiv
  have hgraphDiff : DifferentiableAt ℝ c.graphFunction x := by
    exact (c.graph_smooth.contDiffAt
      (c.parameterChart.open_target.mem_nhds hxTarget)).differentiableAt (by simp)
  have hpath : HasDerivAt (fun r : ℝ => (r, c.graphFunction r))
      (1, deriv c.graphFunction x) x :=
    (hasDerivAt_id x).prodMk hgraphDiff.hasDerivAt
  have hApath := hAderiv.comp_hasDerivAt x hpath
  have hFpath := hFderiv.comp_hasDerivAt x hApath
  have hconstant : (fun r : ℝ => F (A (r, c.graphFunction r))) =ᶠ[𝓝 x]
      (fun _ : ℝ => level) := by
    filter_upwards [c.parameterChart.open_target.mem_nhds hxTarget] with r hr
    have hbaseR := hbaseOnGraph r hr
    have hboundaryR := hboundary r hr
    rw [hbaseR]
    exact hboundaryR
  have hconstantDeriv : HasDerivAt
      (fun r : ℝ => F (A (r, c.graphFunction r))) 0 x := by
    simpa using HasDerivAt.congr_of_eventuallyEq
      (hasDerivAt_const x level) hconstant
  have htangent :
      fderiv ℝ F (A p) (K (1, deriv c.graphFunction x)) = 0 := by
    calc
      fderiv ℝ F (A p) (K (1, deriv c.graphFunction x)) =
          deriv (fun r : ℝ => F (A (r, c.graphFunction r))) x :=
        hFpath.deriv.symm
      _ = 0 := hconstantDeriv.deriv
  have hratio : κ / 2 ≤ κ / s := by
    rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 2) hs]
    nlinarith [mul_nonneg hκ.le (sub_nonneg.mpr hsUpper)]
  have hconormalEval :
      fderiv ℝ H p graphConormal =
        (κ / s) * fderiv ℝ F (A p)
          ((‖deriv γ (c.parameterChart.symm x)‖⁻¹ : ℝ) •
            (Complex.I * deriv γ (c.parameterChart.symm x))) := by
    rw [hHderiv.fderiv, ContinuousLinearMap.comp_apply, hKconormal]
    change (fderiv ℝ F (A p)) ((κ / s) •
        ((‖deriv γ (c.parameterChart.symm x)‖⁻¹ : ℝ) •
          (Complex.I * deriv γ (c.parameterChart.symm x)))) = _
    rw [map_smul]
    rfl
  have hconormalBound :
      fderiv ℝ H p graphConormal ≤ -(κ * m / 2) := by
    rw [hconormalEval]
    calc
      _ ≤ (κ / s) * -m :=
        mul_le_mul_of_nonneg_left houtwardAt (le_of_lt (div_pos hκ hs))
      _ ≤ (κ / 2) * -m :=
        mul_le_mul_of_nonpos_right hratio (by linarith [hm])
      _ = -(κ * m / 2) := by ring
  have hHtan : fderiv ℝ H p (1, deriv c.graphFunction x) = 0 := by
    rw [hHderiv.fderiv, ContinuousLinearMap.comp_apply]
    exact htangent
  have hslope : ‖deriv c.graphFunction x‖ ≤ 1 :=
    c.graph_deriv_norm_le_one γ hγ hsecond t₀ htangentSpeed x hx
  have hslopeAbs : |deriv c.graphFunction x| ≤ 1 := by
    simpa [Real.norm_eq_abs] using hslope
  have hverticalBound := costaGT_vertical_derivative_le_of_outward_graphConormal
    H c.graphFunction p (κ * m / 2) hslopeAbs hHtan hconormalBound (by positivity)
  have hverticalBound' : fderiv ℝ H p (0, 1) ≤ -(κ * m / 4) := by
    calc
      fderiv ℝ H p (0, 1) ≤ -((κ * m / 2) / 2) := hverticalBound
      _ = -(κ * m / 4) := by ring
  simpa [H, p, A] using hverticalBound'


end SteklovLean.Costa


