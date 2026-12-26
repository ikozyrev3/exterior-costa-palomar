module

public import SteklovLean.Costa.IndexMinimalTrace
public import SteklovLean.Costa.IndexTraceExtension

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open Set Filter CostaChallenge
open scoped Topology ContDiff
local notation "e₀" => minimalityCoordinateBasis 0
local notation "e₁" => minimalityCoordinateBasis 1

theorem costaIndex_transition_det (A : Plane →L[ℝ] ℂ) (hi : Function.Injective A) :
    (A e₀).re * (A e₁).im - (A e₀).im * (A e₁).re ≠ 0 := by
  intro h
  have hr : (A e₁).re • e₀ = (A e₀).re • e₁ := by
    apply hi
    rw [map_smul,map_smul]
    apply Complex.ext <;> simp only [Complex.smul_re, Complex.smul_im,smul_eq_mul] <;> nlinarith
  have hi' : (A e₁).im • e₀ = (A e₀).im • e₁ := by
    apply hi
    rw [map_smul,map_smul]
    apply Complex.ext <;> simp only [Complex.smul_re, Complex.smul_im,smul_eq_mul] <;> nlinarith
  have hz : A e₁ = 0 := by
    apply Complex.ext
    · simpa [minimalityCoordinateBasis] using congrArg (fun x : Plane => x.ofLp 0) hr
    · simpa [minimalityCoordinateBasis] using congrArg (fun x : Plane => x.ofLp 0) hi'
  have : e₁ = 0 := hi (by rw [hz,map_zero])
  simp [minimalityCoordinateBasis] at this

theorem costaIndex_sheet_transition
    {H K : Type} [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]
    [NormedAddCommGroup K] [NormedSpace ℝ K]
    (G : H → Space) (z : H)
    (hg : ∀ᶠ w in 𝓝 z, ContDiffAt ℝ ∞ G w)
    (hi : Function.Injective (fderiv ℝ G z))
    (f : K → Space) (x : K) (hf : ContDiffAt ℝ 2 f x)
    (hj : Function.Injective (fderiv ℝ f x)) (hx : f x = G z)
    (hs : ∀ U ∈ 𝓝 z, ∀ᶠ y in 𝓝 x, f y ∈ G '' U) :
    ∃ g : K → H, g x = z ∧ ContDiffAt ℝ 2 g x ∧
      Function.Injective (fderiv ℝ g x) ∧ f =ᶠ[𝓝 x] G ∘ g := by
  obtain ⟨U,hu,W,hw,he⟩ := costaIndex_local_trace_extension G id z hg
    (Eventually.of_forall fun _ => contDiffAt_id) hi
  let g := W ∘ f
  have h0 : g x = z := by
    rw [show g x = W (f x) from rfl,hx]
    exact he.self_of_nhds
  have hc : ContDiffAt ℝ 2 g x :=
    ((hw.contDiffAt (hx.symm ▸ hu)).of_le (by simp)).comp x hf
  have hfg : f =ᶠ[𝓝 x] G ∘ g := by
    filter_upwards [hs _ he] with y hy
    obtain ⟨w,hw',hy'⟩ := hy
    change W (G w) = w at hw'
    change f y = G (W (f y))
    rw [← hy',hw']
  refine ⟨g,h0,hc,?_,hfg⟩
  have hG : DifferentiableAt ℝ G (g x) := by
    rw [h0]
    exact hg.self_of_nhds.differentiableAt (by simp)
  rw [hfg.fderiv_eq,fderiv_comp x hG (hc.differentiableAt (by decide))] at hj
  intro a b hab
  apply hj
  simp [hab]

theorem costaIndex_article_trace_of_sheet
    (D : CostaBackground) (u : ℝ → CostaSquareTorus → ℝ) (ε r : ℝ) (hr : r ≠ 0)
    (z : ℂ)
    (hf : ContDiffAt ℝ 2 (costaArticleBackgroundCoverMap D u ε) z)
    (ht : costaArticleBackgroundTangentCross D u ε z ≠ 0)
    (hg : ∀ᶠ w in 𝓝 z, ContDiffAt ℝ ∞ (r • costaArticleBackgroundCoverMap D u ε) w)
    (hi : Function.Injective (fderiv ℝ (r • costaArticleBackgroundCoverMap D u ε) z))
    (f : Plane → Space) (x : Plane) (hc : ContDiffAt ℝ 2 f x)
    (hj : Function.Injective (fderiv ℝ f x))
    (hx : f x = r • costaArticleBackgroundCoverMap D u ε z)
    (hs : ∀ U ∈ 𝓝 z, ∀ᶠ y in 𝓝 x, f y ∈ (r • costaArticleBackgroundCoverMap D u ε) '' U)
    (V : Set Plane) (hv : V ∈ 𝓝 x)
    (hm : parametricMeanCurvatureTraceNumerator f V x = 0) :
    costaIndexArticleMinimalAt D u ε z := by
  obtain ⟨g,h0,hg',hi',he⟩ := costaIndex_sheet_transition _ z hg hi f x hc hj hx hs
  subst z
  exact costaIndex_article_trace_of_chart D u ε g x hg' (costaIndex_transition_det _ hi')
    hf ht r hr f V hv he hm

end SteklovLean.Costa
