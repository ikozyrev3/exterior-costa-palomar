module

public import SteklovLean.Costa.OpenGraphMetric

/-! Namespaces which are opened below and have no declaration in this slice. -/
namespace SteklovLean.ImmersionInducedMetric
end SteklovLean.ImmersionInducedMetric
namespace SteklovLean.ImmersionNormalProjection
end SteklovLean.ImmersionNormalProjection
namespace SteklovLean.ImmersionPointwiseSecondFundamentalForm
end SteklovLean.ImmersionPointwiseSecondFundamentalForm

@[expose] public section

/-!
# Explicit geometric normal projection for a graph

The projection is the inherited orthogonal projection onto the actual tangent
image's orthogonal complement. The normal direction is derived from df;
no normal direction or projection equation is supplied as a hypothesis.
-/
noncomputable section
namespace SteklovLean.Costa
open Manifold Set
open scoped Manifold ContDiff RealInnerProductSpace
open SteklovLean.ImmersionNormalProjection SteklovLean.ImmersionInducedMetric
open SteklovLean.ImmersionPointwiseSecondFundamentalForm

lemma realCLM_complex_apply (d : ℂ →L[ℝ] ℝ) (v : ℂ) :
    d v = d 1 * v.re + d Complex.I * v.im := by
  have he : v = v.re • (1 : ℂ) + v.im • Complex.I := by
    apply Complex.ext <;> simp
  calc
    d v = d (v.re • (1 : ℂ) + v.im • Complex.I) := congrArg d he
    _ = d 1 * v.re + d Complex.I * v.im := by
      rw [map_add, map_smul, map_smul]
      change v.re * d 1 + v.im * d Complex.I = _
      ring

def graphGradient (d : ℂ →L[ℝ] ℝ) : ℂ := (d 1 : ℂ) + Complex.I * (d Complex.I : ℂ)
def graphNormalSquare (d : ℂ →L[ℝ] ℝ) : ℝ := 1 + (d 1) ^ 2 + (d Complex.I) ^ 2
def graphRawNormal (d : ℂ →L[ℝ] ℝ) : GraphAmbient := graphAmbientEquiv (-graphGradient d, 1)

lemma graphNormalSquare_pos (d : ℂ →L[ℝ] ℝ) : 0 < graphNormalSquare d := by
  unfold graphNormalSquare
  positivity

lemma graphRawNormal_inner_tangent (d : ℂ →L[ℝ] ℝ) (v : ℂ) :
    inner ℝ (graphRawNormal d) (graphAmbientEquiv (v, d v)) = 0 := by
  rw [graphRawNormal, inner_graphAmbientEquiv, realCLM_complex_apply d v]
  simp [graphGradient]
  ring


lemma graphRawNormal_inner_self (d : ℂ →L[ℝ] ℝ) :
    inner ℝ (graphRawNormal d) (graphRawNormal d) = graphNormalSquare d := by
  rw [graphRawNormal, inner_graphAmbientEquiv]
  simp [graphGradient, graphNormalSquare]
  ring

/-- The upward Euclidean unit normal determined by the actual graph derivative. -/
def graphUnitNormal (d : ℂ →L[ℝ] ℝ) : GraphAmbient :=
  (Real.sqrt (graphNormalSquare d))⁻¹ • graphRawNormal d

lemma graphUnitNormal_inner_self (d : ℂ →L[ℝ] ℝ) :
    inner ℝ (graphUnitNormal d) (graphUnitNormal d) = 1 := by
  have hs := Real.sq_sqrt (graphNormalSquare_pos d).le
  have hn : Real.sqrt (graphNormalSquare d) ≠ 0 := (Real.sqrt_pos.mpr (graphNormalSquare_pos d)).ne'
  simp only [graphUnitNormal, real_inner_smul_left, real_inner_smul_right, graphRawNormal_inner_self]
  field_simp [hn]
  nlinarith [hs]


end SteklovLean.Costa
