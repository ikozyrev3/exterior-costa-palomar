module

public import Mathlib.Analysis.ODE.Gronwall
public import SteklovLean.Costa.ArticleCutoffFlowMap

@[expose] public section

/-! Quantitative dependence of the article's regularized flow on its initial
point. This supplies continuity of the actual outer flow map; higher spatial
derivatives and curvature estimates are separate obligations. -/

noncomputable section
namespace SteklovLean.Costa

open Set
open scoped ContDiff

/-- A globally Lipschitz regularization of the Costa cutoff field has an
all-time flow whose dependence on the initial point is bounded by the
Gronwall exponential. -/
theorem costaArticleCutoffRegularizedFlow_distance_bound
    (ρ R : ℝ) (hρ : 0 < ρ) (hgap : 3 * ρ < R)
    (normalExtension : CostaAmbient → CostaAmbient)
    (hF : ContDiff ℝ ∞ normalExtension) :
    ∃ K : NNReal, ∀ (x y : CostaAmbient) (t : ℝ),
      dist
          (costaArticleCutoffRegularizedFlow ρ R hρ hgap normalExtension hF x t)
          (costaArticleCutoffRegularizedFlow ρ R hρ hgap normalExtension hF y t) ≤
        dist x y * Real.exp ((K : ℝ) * |t|) := by
  obtain ⟨K, hK⟩ := costaArticleCutoffFieldRegularization_lipschitz
    ρ R hρ hgap normalExtension hF
  refine ⟨K, ?_⟩
  intro x y t
  let G := costaArticleCutoffFieldRegularization ρ R normalExtension
  let γx : ℝ → CostaAmbient :=
    costaArticleCutoffRegularizedFlow ρ R hρ hgap normalExtension hF x
  let γy : ℝ → CostaAmbient :=
    costaArticleCutoffRegularizedFlow ρ R hρ hgap normalExtension hF y
  have hγx (s : ℝ) : HasDerivAt γx (G (γx s)) s := by
    exact costaArticleCutoffRegularizedFlow_hasDerivAt
      ρ R hρ hgap normalExtension hF x s
  have hγy (s : ℝ) : HasDerivAt γy (G (γy s)) s := by
    exact costaArticleCutoffRegularizedFlow_hasDerivAt
      ρ R hρ hgap normalExtension hF y s
  have hγxContinuous : Continuous γx :=
    continuous_iff_continuousAt.mpr fun s ↦ (hγx s).continuousAt
  have hγyContinuous : Continuous γy :=
    continuous_iff_continuousAt.mpr fun s ↦ (hγy s).continuousAt
  by_cases ht : 0 ≤ t
  · have hγx' (s : ℝ) (hs : s ∈ Ico 0 t) :
        HasDerivWithinAt γx (G (γx s)) (Ici s) s :=
      (hγx s).hasDerivWithinAt.mono (Set.subset_univ _)
    have hγy' (s : ℝ) (hs : s ∈ Ico 0 t) :
        HasDerivWithinAt γy (G (γy s)) (Ici s) s :=
      (hγy s).hasDerivWithinAt.mono (Set.subset_univ _)
    have hbound := dist_le_of_trajectories_ODE
      (a := (0 : ℝ)) (b := t) (δ := dist x y)
      (v := fun _ : ℝ ↦ G) (K := K)
      (fun _ ↦ hK) hγxContinuous.continuousOn hγx'
      hγyContinuous.continuousOn hγy'
      (by simp [γx, γy, costaArticleCutoffRegularizedFlow_zero])
    have hend := hbound t (by simp [ht])
    simpa [γx, γy, G, abs_of_nonneg ht,
      costaArticleCutoffRegularizedFlow] using hend
  · have ht' : t ≤ 0 := le_of_not_ge ht
    let δx : ℝ → CostaAmbient := fun s ↦ γx (-s)
    let δy : ℝ → CostaAmbient := fun s ↦ γy (-s)
    let V : ℝ → CostaAmbient → CostaAmbient := fun _ z ↦ -G z
    have hδx (s : ℝ) : HasDerivAt δx (V s (δx s)) s := by
      have h := ((hγx (-s)).hasFDerivAt.comp s
        (hasDerivAt_neg s).hasFDerivAt).hasDerivAt
      simpa [δx, V, G, Function.comp_def, mul_comm] using h
    have hδy (s : ℝ) : HasDerivAt δy (V s (δy s)) s := by
      have h := ((hγy (-s)).hasFDerivAt.comp s
        (hasDerivAt_neg s).hasFDerivAt).hasDerivAt
      simpa [δy, V, G, Function.comp_def, mul_comm] using h
    have hδxContinuous : Continuous δx := hγxContinuous.comp continuous_neg
    have hδyContinuous : Continuous δy := hγyContinuous.comp continuous_neg
    have hδx' (s : ℝ) (hs : s ∈ Ico 0 (-t)) :
        HasDerivWithinAt δx (V s (δx s)) (Ici s) s :=
      (hδx s).hasDerivWithinAt.mono (Set.subset_univ _)
    have hδy' (s : ℝ) (hs : s ∈ Ico 0 (-t)) :
        HasDerivWithinAt δy (V s (δy s)) (Ici s) s :=
      (hδy s).hasDerivWithinAt.mono (Set.subset_univ _)
    have hV : ∀ s : ℝ, LipschitzWith K (V s) := by
      intro s
      exact hK.neg
    have hbound := dist_le_of_trajectories_ODE
      (a := (0 : ℝ)) (b := -t) (δ := dist x y)
      (v := V) (K := K)
      hV hδxContinuous.continuousOn hδx'
      hδyContinuous.continuousOn hδy'
      (by simp [δx, δy, γx, γy,
        costaArticleCutoffRegularizedFlow_zero])
    have hend := hbound (-t) (by simp [ht'])
    simpa [δx, δy, γx, γy, abs_of_nonpos ht',
      costaArticleCutoffRegularizedFlow] using hend

/-- At each fixed time, the Costa regularized article flow is Lipschitz in its
initial point. -/
theorem costaArticleCutoffRegularizedFlow_lipschitz
    (ρ R : ℝ) (hρ : 0 < ρ) (hgap : 3 * ρ < R)
    (normalExtension : CostaAmbient → CostaAmbient)
    (hF : ContDiff ℝ ∞ normalExtension) (t : ℝ) :
    ∃ L : NNReal, LipschitzWith L
      (fun x : CostaAmbient ↦
        costaArticleCutoffRegularizedFlow ρ R hρ hgap normalExtension hF x t) := by
  obtain ⟨K, hbound⟩ := costaArticleCutoffRegularizedFlow_distance_bound
    ρ R hρ hgap normalExtension hF
  let L : NNReal := ⟨Real.exp ((K : ℝ) * |t|), by positivity⟩
  refine ⟨L, LipschitzWith.of_dist_le_mul ?_⟩
  intro x y
  change dist
      (costaArticleCutoffRegularizedFlow ρ R hρ hgap normalExtension hF x t)
      (costaArticleCutoffRegularizedFlow ρ R hρ hgap normalExtension hF y t) ≤
    (L : ℝ) * dist x y
  change _ ≤ Real.exp ((K : ℝ) * |t|) * dist x y
  calc
    _ ≤ dist x y * Real.exp ((K : ℝ) * |t|) := hbound x y t
    _ = Real.exp ((K : ℝ) * |t|) * dist x y := by ring


end SteklovLean.Costa
