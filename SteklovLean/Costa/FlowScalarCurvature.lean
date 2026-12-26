module

public import SteklovLean.Costa.FlowChartJet

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open scoped ContDiff RealInnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Gram determinant times the normal component of the reference vector. -/
def flowGramNormal (v w n : V) : V :=
  (⟪v,v⟫ * ⟪w,w⟫ - ⟪v,w⟫ ^ 2) • n -
  (⟪w,w⟫ * ⟪v,n⟫ - ⟪v,w⟫ * ⟪w,n⟫) • v -
  (⟪v,v⟫ * ⟪w,n⟫ - ⟪v,w⟫ * ⟪v,n⟫) • w

theorem flowGramNormal_orthogonal (v w n : V) :
    ⟪flowGramNormal v w n,v⟫ = 0 ∧ ⟪flowGramNormal v w n,w⟫ = 0 := by
  simp only [flowGramNormal, inner_sub_left, real_inner_smul_left,
    real_inner_comm n v, real_inner_comm n w, real_inner_comm w v]
  constructor <;> ring


variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def flowScalarCurvature (n : V) (a b : E) (D : E × ℝ →L[ℝ] V)
    (H : E × ℝ →L[ℝ] (E × ℝ →L[ℝ] V)) (l : E →L[ℝ] ℝ)
    (U : E →L[ℝ] (E →L[ℝ] ℝ)) : ℝ :=
  ⟪flowGramNormal (D (flowJetTangent l a)) (D (flowJetTangent l b)) n,
    flowCurvatureJet a b D H l U⟫


theorem flowScalarCurvature_contDiff (a b : E) :
    ContDiff ℝ ∞ (fun p : V × (((E × ℝ →L[ℝ] V) ×
      (E × ℝ →L[ℝ] (E × ℝ →L[ℝ] V))) ×
        ((E →L[ℝ] ℝ) × (E →L[ℝ] (E →L[ℝ] ℝ)))) ↦
      flowScalarCurvature p.1 a b p.2.1.1 p.2.1.2 p.2.2.1 p.2.2.2) := by
  unfold flowScalarCurvature
  refine ContDiff.inner ℝ ?_ ((flowCurvatureJet_contDiff a b).comp contDiff_snd)
  unfold flowGramNormal flowJetTangent
  simp only [sq]
  repeat' first | apply ContDiff.sub | apply ContDiff.smul | apply ContDiff.mul | apply ContDiff.inner ℝ
  all_goals fun_prop

end SteklovLean.Costa
