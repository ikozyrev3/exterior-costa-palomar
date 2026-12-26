module

public import SteklovLean.Costa.SolvedSurfaceLimit

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open CostaChallenge Filter Set Topology
open scoped NNReal ContDiff
set_option maxHeartbeats 1500000

/-- The compact estimates of the Challenge at a specified order. -/
def costaCompactLimitAt (D : CostaBackground) (v : ℝ → CostaSquareTorus → ℝ) (n : ℕ) : Prop :=
  ∀ K : Set ℂ, IsCompact K → K ⊆ costaLimitDomain →
    ∀ δ : ℝ, 0 < δ → ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      (∀ z ∈ K, ContDiffAt ℝ ∞ (D.deform (v ε) ∘ costaSquareProjection) z) ∧
      ∀ z ∈ K, ‖iteratedFDeriv ℝ n (D.deform (v ε) ∘ costaSquareProjection) z -
        iteratedFDeriv ℝ n (D.position ∘ costaSquareProjection) z‖ < δ

variable {D : CostaBackground} {v : ℝ → CostaSquareTorus → ℝ}

theorem costaCompactLimitAt_of_height (ha : costaChallengeIsArticleBackground D)
    (H : HoffmanMeeks1985CostaEmbeddedness) {n : ℕ}
    (h : ∀ z ∈ costaLimitDomain, CostaMovingJet (costaLimitFilter z) Prod.snd z n
      (fun p => v p.1 ∘ costaSquareProjection) (fun _ => 0)) :
    costaCompactLimitAt D v n := by
  intro K hK hs δ hδ
  exact CostaMovingJet.compact (f := fun ε => D.deform (v ε) ∘ costaSquareProjection)
    hK (fun z hz => costaLimit_deform_jet ha H (hs hz) (h z (hs hz))) δ hδ

theorem costaSmoothLimit_of_height (ha : costaChallengeIsArticleBackground D)
    (H : HoffmanMeeks1985CostaEmbeddedness)
    (h : ∀ n z, z ∈ costaLimitDomain → CostaMovingJet (costaLimitFilter z) Prod.snd z n
      (fun p => v p.1 ∘ costaSquareProjection) (fun _ => 0)) :
    D.SmoothLimit v :=
  fun K hK hs n => costaCompactLimitAt_of_height ha H (h n) K hK hs


end SteklovLean.Costa
