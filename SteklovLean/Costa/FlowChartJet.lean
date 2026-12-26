module

public import SteklovLean.Costa.FlowChartCurvature

@[expose] public section

/-! Finite jet expression for curvature in a variable-time chart. -/
noncomputable section
namespace SteklovLean.Costa

open scoped ContDiff RealInnerProductSpace

/-- The tangent and Hessian data of a graph section, independent of the
particular functions that realize them. -/
def flowJetTangent {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (l : E →L[ℝ] ℝ) (v : E) : E × ℝ := (v, l v)

/-- Second derivative of the composed chart along a graph section. -/
def flowJetHessian {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (D : E × ℝ →L[ℝ] V) (H : E × ℝ →L[ℝ] (E × ℝ →L[ℝ] V))
    (l : E →L[ℝ] ℝ) (U : E →L[ℝ] (E →L[ℝ] ℝ)) (v w : E) : V :=
  H (flowJetTangent l w) (flowJetTangent l v) + U w v • D (0, 1)

/-- Determinant cleared trace for the chart and time jets. -/
def flowCurvatureJet {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (a b : E) (D : E × ℝ →L[ℝ] V) (H : E × ℝ →L[ℝ] (E × ℝ →L[ℝ] V))
    (l : E →L[ℝ] ℝ) (U : E →L[ℝ] (E →L[ℝ] ℝ)) : V :=
  let va := D (flowJetTangent l a)
  let vb := D (flowJetTangent l b)
  (inner ℝ vb vb) • flowJetHessian D H l U a a -
    (inner ℝ va vb) • flowJetHessian D H l U a b -
    (inner ℝ va vb) • flowJetHessian D H l U b a +
    (inner ℝ va va) • flowJetHessian D H l U b b

/-- For fixed chart directions the trace is smooth in all jet coordinates,
including at degenerate jets. -/
theorem flowCurvatureJet_contDiff
    {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] (a b : E) :
    ContDiff ℝ ∞ (fun p : ((E × ℝ →L[ℝ] V) ×
      (E × ℝ →L[ℝ] (E × ℝ →L[ℝ] V))) ×
        ((E →L[ℝ] ℝ) × (E →L[ℝ] (E →L[ℝ] ℝ))) ↦
      flowCurvatureJet a b p.1.1 p.1.2 p.2.1 p.2.2) := by
  let J := ((E × ℝ →L[ℝ] V) × (E × ℝ →L[ℝ] (E × ℝ →L[ℝ] V))) ×
    ((E →L[ℝ] ℝ) × (E →L[ℝ] (E →L[ℝ] ℝ)))
  have ht (v : E) : ContDiff ℝ ∞ (fun p : J ↦ flowJetTangent p.2.1 v) := by
    unfold flowJetTangent
    fun_prop
  have hv (v : E) : ContDiff ℝ ∞ (fun p : J ↦ p.1.1 (flowJetTangent p.2.1 v)) :=
    contDiff_fst.fst.clm_apply (ht v)
  have hh (v w : E) : ContDiff ℝ ∞ (fun p : J ↦
      flowJetHessian p.1.1 p.1.2 p.2.1 p.2.2 v w) := by
    unfold flowJetHessian
    have h1 : ContDiff ℝ ∞ (fun p : J ↦
        p.1.2 (flowJetTangent p.2.1 w) (flowJetTangent p.2.1 v)) :=
      (contDiff_fst.snd.clm_apply (ht w)).clm_apply (ht v)
    have h2 : ContDiff ℝ ∞ (fun p : J ↦ p.2.2 w v) := by fun_prop
    have h3 : ContDiff ℝ ∞ (fun p : J ↦ p.1.1 (0, 1)) := by fun_prop
    exact h1.add (h2.smul h3)
  exact (((hv b).inner ℝ (hv b)).smul (hh a a) |>.sub
    (((hv a).inner ℝ (hv b)).smul (hh a b)) |>.sub
      (((hv a).inner ℝ (hv b)).smul (hh b a))).add
        (((hv a).inner ℝ (hv a)).smul (hh b b))

theorem flow_fderiv_slice {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] (g : A → B) (z v w : A)
    (hg : ContDiffAt ℝ 2 g z) :
    fderiv ℝ (fun y ↦ fderiv ℝ g y v) z w = fderiv ℝ (fderiv ℝ g) z w v := by
  have hd := (hg.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  rw [fderiv_clm_apply hd (differentiableAt_const v)]
  simp

/-- The finite jet expression evaluates to the actual trace of the graph
section, when the entries are the derivatives of the chart and time. -/
theorem flowCurvatureJet_eq_graphSection
    {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (f : E × ℝ → V) (u : E → ℝ) (x a b : E)
    (hf : ContDiffAt ℝ 2 f (x, u x)) (hu : ContDiffAt ℝ 2 u x) :
    parametricCurvatureJet a b
      (fderiv ℝ (f ∘ (fun z ↦ (z, u z))) x,
        fderiv ℝ (fderiv ℝ (f ∘ (fun z ↦ (z, u z)))) x) =
      flowCurvatureJet a b (fderiv ℝ f (x, u x))
        (fderiv ℝ (fderiv ℝ f) (x, u x)) (fderiv ℝ u x)
        (fderiv ℝ (fderiv ℝ u) x) := by
  rw [parametricCurvatureJet_graphSection f u x a b hf hu]
  simp only [flowCurvatureJet, flowJetHessian, flowJetTangent,
    graphSectionTangent, graphSectionAcceleration, flow_fderiv_slice f _ _ _ hf,
    flow_fderiv_slice u _ _ _ hu]
  have hacc (v w : E) : ((0, fderiv ℝ (fderiv ℝ u) x w v) : E × ℝ) =
      (fderiv ℝ (fderiv ℝ u) x w v) • ((0, 1) : E × ℝ) := by simp
  simp only [hacc, map_smul]

end SteklovLean.Costa


