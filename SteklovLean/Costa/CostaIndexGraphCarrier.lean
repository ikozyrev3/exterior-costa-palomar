module

public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.Deriv.Star
public import Mathlib.Analysis.Calculus.FDeriv.Norm
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import Mathlib.Analysis.InnerProductSpace.Completion
public import Mathlib.Analysis.InnerProductSpace.NormDet
public import Mathlib.Analysis.InnerProductSpace.OfNorm
public import Mathlib.Analysis.InnerProductSpace.Trace
public import Mathlib.Geometry.Manifold.Algebra.Structures
public import Mathlib.Geometry.Manifold.MFDeriv.Tangent
public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion
public import Mathlib.Geometry.Manifold.VectorBundle.LocalFrame
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.DistLEIntegral
public import SteklovLean.Costa.EuclideanParametrization
public import SteklovLean.Costa.LocalGraphC2Immersion

@[expose] public section

/-! # The Costa saddle graph is a chart of the actual punctured torus immersion

This adapter identifies the local graph used in the logarithmic cutoff
estimates with the actual Costa immersion on a neighborhood of the saddle.
It keeps the quotient parameter, regular carrier, local inverse chart, and
ambient Euclidean coordinates explicit.
-/

noncomputable section
namespace SteklovLean.Costa

open Filter Metric
open scoped Topology

/-- The ambient-coordinate reading of the actual saddle graph in horizontal
projection coordinates. -/
def costaIndexSaddleGraphReading (q : ℂ) : Fin 3 → ℝ :=
  ![q.re, q.im, saddleGraphHeight q]

/-- The same graph reading as a point in the actual ambient Euclidean space
used by the Costa quotient immersion. -/
def costaIndexSaddleGraphAmbientReading (q : ℂ) : CostaAmbient :=
  costaAmbientCoordinates (costaIndexSaddleGraphReading q)


/-- In the local horizontal chart, the primitive parametrization is the
actual graph reading. -/
lemma costaIndex_saddleParametrization_symm_eq_graphReading
    (q : saddleGraphDomain) :
    saddleParametrization (saddleHorizontalChart.symm q.val) =
      costaIndexSaddleGraphReading q.val := by
  have htarget : q.val ∈ saddleHorizontalChart.target := q.property.2.1
  have hsource : saddleHorizontalChart.symm q.val ∈ saddleHorizontalChart.source :=
    saddleHorizontalChart.map_target htarget
  have hgraph := saddleParametrization_eq_graph hsource
  have hcoordinate := saddleHorizontalChart.right_inv htarget
  rw [saddleHorizontalChart_coe] at hcoordinate
  rw [hgraph, hcoordinate]
  rfl

/-- The genuine local graph immersion, in the ambient Euclidean model used by
the Costa quotient carrier, is the ambient-coordinate reading of the graph. -/
lemma saddleGraphC2Immersion_eq_costaIndexSaddleGraphAmbientReading
    (q : saddleGraphDomain) :
    saddleGraphC2Immersion.toFun q =
      costaIndexSaddleGraphAmbientReading q.val := by
  rw [saddleGraphC2Immersion_eq_parametrization,
    costaIndex_saddleParametrization_symm_eq_graphReading]
  rfl


/-- The quotient point of a regular covering parameter belongs to the
actual punctured-torus carrier. -/
lemma costaTorusProjection_mem_regularOpen {z : ℂ}
    (hz : z ∈ costaRegularParameters) :
    costaTorusProjection z ∈ costaRegularTorusOpen := by
  change costaTorusProjection z ∈ costaRegularTorusDomain
  simpa [costaTorusProjection] using (mem_costaRegularTorusDomain z).mpr hz

/-- The actual quotient-torus point represented by a regular local saddle
graph coordinate. -/
def costaIndexSaddleGraphPoint (q : saddleGraphDomain)
    (hz : saddleHorizontalChart.symm q.val ∈ costaRegularParameters) :
    costaRegularTorusOpen :=
  ⟨costaTorusProjection (saddleHorizontalChart.symm q.val), by
    change costaTorusProjection (saddleHorizontalChart.symm q.val) ∈
      costaRegularTorusDomain
    simpa [costaTorusProjection] using
      (mem_costaRegularTorusDomain (saddleHorizontalChart.symm q.val)).mpr hz⟩

/-- On some genuine neighborhood of the saddle, the graph coordinates lie
in the regular Costa carrier and the global quotient immersion agrees exactly
with the local graph immersion. -/
theorem exists_costaIndex_saddleGraph_chart_identification :
    ∃ R : ℝ, 0 < R ∧ ∀ q : ℂ, q ∈ ball (0 : ℂ) R →
      ∃ hq : q ∈ saddleGraphDomain,
      ∃ hz : saddleHorizontalChart.symm q ∈ costaRegularParameters,
        costaGlobalParametrization (saddleHorizontalChart.symm q) =
            saddleParametrization (saddleHorizontalChart.symm q) ∧
        costaEuclideanTorusMap (costaIndexSaddleGraphPoint ⟨q, hq⟩ hz) =
          saddleGraphC2Immersion.toFun (⟨q, hq⟩ : saddleGraphDomain) := by
  have hnear : ∀ᶠ z : ℂ in 𝓝 omega,
      z ∈ costaRegularParameters ∧
        costaGlobalParametrization z = saddleParametrization z := by
    filter_upwards [isOpen_costaRegularParameters.mem_nhds omega_mem_costaRegularParameters,
      costaGlobalParametrization_eq_saddle] with z hz hglobal
    exact ⟨hz, hglobal⟩
  have hdomain : ∀ᶠ q : ℂ in 𝓝 (0 : ℂ), q ∈ saddleGraphDomain := by
    exact saddleGraphDomain.isOpen.mem_nhds zero_mem_saddleGraphDomain
  have hinverse : ContinuousAt (saddleHorizontalChart.symm : ℂ → ℂ) 0 :=
    saddleHorizontalChart.continuousAt_symm zero_mem_saddleHorizontalChart_target
  have hnearInv : ∀ᶠ q : ℂ in 𝓝 (0 : ℂ),
      saddleHorizontalChart.symm q ∈ costaRegularParameters ∧
        costaGlobalParametrization (saddleHorizontalChart.symm q) =
          saddleParametrization (saddleHorizontalChart.symm q) :=
    hinverse.tendsto.eventually (by
      change ∀ᶠ z : ℂ in 𝓝 (saddleHorizontalChart.symm 0),
        z ∈ costaRegularParameters ∧ costaGlobalParametrization z = saddleParametrization z
      rw [saddleHorizontalChart_symm_zero]
      exact hnear)
  have hgood : ∀ᶠ q : ℂ in 𝓝 (0 : ℂ),
      q ∈ saddleGraphDomain ∧
        saddleHorizontalChart.symm q ∈ costaRegularParameters ∧
        costaGlobalParametrization (saddleHorizontalChart.symm q) =
          saddleParametrization (saddleHorizontalChart.symm q) := by
    filter_upwards [hdomain, hnearInv] with q hq hz
    exact ⟨hq, hz.1, hz.2⟩
  obtain ⟨R, hR, hRgood⟩ := Metric.eventually_nhds_iff.mp hgood
  refine ⟨R, hR, ?_⟩
  intro q hq
  obtain ⟨hqdom, hzreg, hglobal⟩ := hRgood hq
  refine ⟨hqdom, hzreg, hglobal, ?_⟩
  let z : ℂ := saddleHorizontalChart.symm q
  unfold costaIndexSaddleGraphPoint
  have hzopen : costaTorusProjection z ∈ costaRegularTorusOpen :=
    costaTorusProjection_mem_regularOpen hzreg
  change costaEuclideanTorusMap
      (⟨costaTorusProjection z, hzopen⟩ :
        costaRegularTorusOpen) =
    saddleGraphC2Immersion.toFun (⟨q, hqdom⟩ : saddleGraphDomain)
  change costaEuclideanTorusMap
      (⟨(z : CostaParameterTorus), (mem_costaRegularTorusDomain z).mpr hzreg⟩ :
        costaRegularTorusOpen) =
    saddleGraphC2Immersion.toFun (⟨q, hqdom⟩ : saddleGraphDomain)
  rw [costaEuclideanTorusMap_lift hzreg]
  change costaEuclideanCover z =
    saddleGraphC2Immersion.toFun (⟨q, hqdom⟩ : saddleGraphDomain)
  rw [costaEuclideanCover, hglobal, saddleGraphC2Immersion_eq_parametrization]
  rfl

/-- A genuine open partial homeomorphism from the horizontal saddle
coordinates to the Costa quotient torus agrees locally with the quotient
projection after the inverse horizontal chart. Its image lies in the regular
carrier, where the actual torus immersion is the saddle graph immersion. -/
theorem exists_costaIndex_saddleGraph_quotient_chart :
    ∃ R : ℝ, 0 < R ∧
      ∃ e : OpenPartialHomeomorph ℂ CostaParameterTorus,
        ∀ q : ℂ, q ∈ ball (0 : ℂ) R →
          q ∈ e.source ∧
            e q = costaTorusProjection (saddleHorizontalChart.symm q) ∧
            e q ∈ costaRegularTorusDomain ∧
            ∃ hq : q ∈ saddleGraphDomain,
              ∃ hz : saddleHorizontalChart.symm q ∈ costaRegularParameters,
                costaEuclideanTorusMap
                    (costaIndexSaddleGraphPoint ⟨q, hq⟩ hz) =
                  saddleGraphC2Immersion.toFun ⟨q, hq⟩ := by
  obtain ⟨p, hp, hproj⟩ := isLocalHomeomorph_costaTorusProjection omega
  let e : OpenPartialHomeomorph ℂ CostaParameterTorus :=
    saddleHorizontalChart.symm.trans p
  have hzero : (0 : ℂ) ∈ e.source := by
    change 0 ∈ saddleHorizontalChart.target ∧
      saddleHorizontalChart.symm 0 ∈ p.source
    refine ⟨zero_mem_saddleHorizontalChart_target, ?_⟩
    rw [saddleHorizontalChart_symm_zero]
    exact hp
  have hsource : ∀ᶠ q : ℂ in 𝓝 (0 : ℂ), q ∈ e.source :=
    e.open_source.mem_nhds hzero
  obtain ⟨R₀, hR₀, hchart⟩ :=
    exists_costaIndex_saddleGraph_chart_identification
  have hchartNear : ∀ᶠ q : ℂ in 𝓝 (0 : ℂ),
      ∃ hq : q ∈ saddleGraphDomain,
        ∃ hz : saddleHorizontalChart.symm q ∈ costaRegularParameters,
          costaGlobalParametrization (saddleHorizontalChart.symm q) =
            saddleParametrization (saddleHorizontalChart.symm q) ∧
          costaEuclideanTorusMap (costaIndexSaddleGraphPoint ⟨q, hq⟩ hz) =
            saddleGraphC2Immersion.toFun ⟨q, hq⟩ := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hR₀] with q hq
    exact hchart q hq
  obtain ⟨R, hR, hgood⟩ :=
    Metric.eventually_nhds_iff.mp (hsource.and hchartNear)
  refine ⟨R, hR, e, ?_⟩
  intro q hq
  obtain ⟨hqsource, ⟨hqdom, hzreg, _hglobal, hmap⟩⟩ := hgood hq
  have heval : e q = costaTorusProjection (saddleHorizontalChart.symm q) := by
    change p (saddleHorizontalChart.symm q) =
      costaTorusProjection (saddleHorizontalChart.symm q)
    exact (congrFun hproj (saddleHorizontalChart.symm q)).symm
  have hregular : e q ∈ costaRegularTorusDomain := by
    rw [heval]
    change (saddleHorizontalChart.symm q : CostaParameterTorus) ∈
      costaRegularTorusDomain
    exact (mem_costaRegularTorusDomain _).mpr hzreg
  exact ⟨hqsource, heval, hregular, hqdom, hzreg, hmap⟩

/-- The quotient chart can be restricted to the actual regular carrier. On a
small saddle disk this gives an open partial homeomorphism into
`costaRegularTorusOpen`, and the actual Costa immersion in that chart is the
local graph immersion. -/
theorem exists_costaIndex_saddleGraph_regular_chart :
    ∃ R : ℝ, 0 < R ∧
      ∃ e : OpenPartialHomeomorph ℂ costaRegularTorusOpen,
        ∀ q : ℂ, q ∈ ball (0 : ℂ) R →
          q ∈ e.source ∧
            (e q : CostaParameterTorus) =
              costaTorusProjection (saddleHorizontalChart.symm q) ∧
            ∃ hq : q ∈ saddleGraphDomain,
              costaEuclideanTorusMap (e q) =
                saddleGraphC2Immersion.toFun ⟨q, hq⟩ := by
  obtain ⟨R, hR, e₀, hchart⟩ :=
    exists_costaIndex_saddleGraph_quotient_chart
  have hnonempty : Nonempty costaRegularTorusOpen :=
    ⟨⟨costaTorusProjection omega,
      costaTorusProjection_mem_regularOpen omega_mem_costaRegularParameters⟩⟩
  let eInv := e₀.symm.subtypeRestr hnonempty
  let e : OpenPartialHomeomorph ℂ costaRegularTorusOpen := eInv.symm
  refine ⟨R, hR, e, ?_⟩
  intro q hq
  obtain ⟨hqsource, heval, _hregular, hgraph⟩ := hchart q hq
  obtain ⟨hqdom, hzreg, hmap⟩ := hgraph
  let p : costaRegularTorusOpen := costaIndexSaddleGraphPoint ⟨q, hqdom⟩ hzreg
  have hpval : (p : CostaParameterTorus) = e₀ q := heval.symm
  have hpsource : p ∈ eInv.source := by
    rw [OpenPartialHomeomorph.subtypeRestr_source]
    change (p : CostaParameterTorus) ∈ e₀.target
    rw [hpval]
    exact e₀.map_source hqsource
  have hinv : eInv p = q := by
    rw [OpenPartialHomeomorph.subtypeRestr_coe]
    change e₀.symm (p : CostaParameterTorus) = q
    rw [hpval]
    exact e₀.left_inv hqsource
  have hqtarget : q ∈ eInv.target := by
    rw [← hinv]
    exact eInv.map_source hpsource
  have hpoint : e q = p := by
    change eInv.symm q = p
    calc
      eInv.symm q = eInv.symm (eInv p) := congrArg eInv.symm hinv.symm
      _ = p := eInv.left_inv hpsource
  refine ⟨hqtarget, ?_, hqdom, ?_⟩
  · change (e q : CostaParameterTorus) =
      costaTorusProjection (saddleHorizontalChart.symm q)
    rw [hpoint]
    rfl
  rw [hpoint]
  exact hmap


end SteklovLean.Costa


