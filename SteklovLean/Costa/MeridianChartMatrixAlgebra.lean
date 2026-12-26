module

public import SteklovLean.Costa.MeridianActualChartSymbol

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open CostaChallenge Complex Set Metric
open scoped NNReal ContDiff RealInnerProductSpace
set_option maxHeartbeats 3000000

/-- A scale-free version of the two vectors defining the GT principal
matrix, parameterized by an arbitrary normalized inverse chart differential. -/
def costaNormalizedGTFrame (R : ℂ →L[ℝ] CostaGTPlane)
    (T : ℂ × ℝ →L[ℝ] Space) (l : ℂ →L[ℝ] ℝ) : Space × Space :=
  let a := R 1
  let b := R I
  let X := T (flowJetTangent l I)
  let Y := T (flowJetTangent l 1)
  (a.1 • X - b.1 • Y,a.2 • X - b.2 • Y)

def costaNormalizedGTMatrix (R : ℂ →L[ℝ] CostaGTPlane)
    (T : ℂ × ℝ →L[ℝ] Space) (l : ℂ →L[ℝ] ℝ) : ℝ × ℝ × ℝ :=
  let P := costaNormalizedGTFrame R T l
  (inner ℝ P.1 P.1,inner ℝ P.1 P.2,inner ℝ P.2 P.2)

/-- This algebraic coefficient map is smooth in the actual normalized inverse
chart, kernel differential, and physical source gradient. -/
theorem costaNormalizedGTMatrix_contDiff :
    ContDiff ℝ ∞ (fun p : (ℂ →L[ℝ] CostaGTPlane) × (ℂ × ℝ →L[ℝ] Space) × (ℂ →L[ℝ] ℝ) =>
      costaNormalizedGTMatrix p.1 p.2.1 p.2.2) := by
  let F := fun p : (ℂ →L[ℝ] CostaGTPlane) × (ℂ × ℝ →L[ℝ] Space) × (ℂ →L[ℝ] ℝ) =>
    costaNormalizedGTFrame p.1 p.2.1 p.2.2
  have hF : ContDiff ℝ ∞ F := by
    unfold F costaNormalizedGTFrame flowJetTangent
    fun_prop
  exact (hF.fst.inner ℝ hF.fst).prodMk ((hF.fst.inner ℝ hF.snd).prodMk (hF.snd.inner ℝ hF.snd))

/-- On every bounded family of these three actual ingredients, the
principal-matrix map has a single Lipschitz constant. -/
theorem costaNormalizedGTMatrix_lipschitz_on_ball (M : ℝ) (hM : 0 ≤ M) :
    ∃ L : ℝ≥0, LipschitzOnWith L
      (fun p : (ℂ →L[ℝ] CostaGTPlane) × (ℂ × ℝ →L[ℝ] Space) × (ℂ →L[ℝ] ℝ) =>
        costaNormalizedGTMatrix p.1 p.2.1 p.2.2) (closedBall 0 M) := by
  have h : ContDiffOn ℝ 1 (fun p : (ℂ →L[ℝ] CostaGTPlane) × (ℂ × ℝ →L[ℝ] Space) × (ℂ →L[ℝ] ℝ) =>
      costaNormalizedGTMatrix p.1 p.2.1 p.2.2) (closedBall 0 M) :=
    (costaNormalizedGTMatrix_contDiff.of_le (by simp)).contDiffOn
  exact h.exists_lipschitzOnWith (by norm_num) (convex_closedBall 0 M) (isCompact_closedBall 0 M)

/-- Scaling the inverse differential absorbs exactly the normalization
`s ρ²` of the original chart symbol into its Gram matrix. -/
theorem costaNormalizedGTMatrix_eq_chart_gram
    (s ρ : ℝ) (E : CostaGTPlane ≃L[ℝ] ℂ)
    (T : ℂ × ℝ →L[ℝ] Space) (l : ℂ →L[ℝ] ℝ) :
    let P := costaGTChartSymbolFrame E T l
    costaNormalizedGTMatrix ((s*ρ) • E.symm.toContinuousLinearMap) T l =
      (s^2*ρ^2*inner ℝ P.1 P.1,
        s^2*ρ^2*inner ℝ P.1 P.2,s^2*ρ^2*inner ℝ P.2 P.2) := by
  intro P
  have hframe : costaNormalizedGTFrame ((s*ρ) • E.symm.toContinuousLinearMap) T l =
      ((s*ρ) • P.1,(s*ρ) • P.2) := by
    dsimp [costaNormalizedGTFrame,P,costaGTChartSymbolFrame]
    simp only [ContinuousLinearMap.smul_apply,Prod.smul_fst,Prod.smul_snd,smul_sub,smul_smul]
    congr 1 <;> module
  unfold costaNormalizedGTMatrix
  rw [hframe]
  simp only [Prod.fst,Prod.snd,real_inner_smul_left,real_inner_smul_right]
  congr 1 <;> ring


end SteklovLean.Costa
