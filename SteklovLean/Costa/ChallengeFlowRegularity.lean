module

public import SteklovLean.Costa.ChallengeFlowImmersion

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open Set Filter CostaChallenge
open scoped Topology ContDiff

variable (D : CostaBackground) (ha : costaChallengeIsArticleBackground D)
local notation "Φ" => costaChallengeJointFlow D

include ha in
theorem costaChallengeJointFlow_add (x : Space) (t s : ℝ) :
    Φ (Φ (x,t),s) = Φ (x,t+s) := by
  unfold costaChallengeJointFlow
  rw [ha.2.2.2.2.2.2.1]
  exact costaArticleCutoffFlowAmbientMap_add _ _ _ _ _ _ _ _ _

include ha in
lemma costaChallengeJointFlow_step (n : ℕ) (x : Space) (t s : ℝ)
    (ht : ContDiffAt ℝ n Φ (x,t))
    (hs : ContDiffAt ℝ n Φ (Φ (x,t),s-t)) :
    ContDiffAt ℝ n Φ (x,s) := by
  let f := fun p : Space × ℝ => (Φ (p.1,p.2 + (t-s)), s-t)
  have hf : ContDiffAt ℝ n f (x,s) := by
    have h : ContDiffAt ℝ n Φ (x,s + (t-s)) := by simpa using ht
    have hg : ContDiffAt ℝ n (fun p : Space × ℝ => (p.1,p.2 + (t-s))) (x,s) := by fun_prop
    exact (h.comp (x,s) hg).prodMk (contDiffAt_const (c := s-t))
  have he : Φ ∘ f = Φ := by
    funext p
    simp only [Function.comp_apply,f,costaChallengeJointFlow_add D ha]
    rw [show p.2 + (t-s) + (s-t) = p.2 by ring]
  rw [← he]
  apply ContDiffAt.comp _ _ hf
  simpa [f] using hs

include ha in
/-- For each finite order, regular times along an orbit are both open
and closed. The backward step uses a small signed time at a nearby point. -/
theorem costaChallengeJointFlow_of_zero
    (hl : ∀ x : Space, x ≠ 0 → ContDiffAt ℝ ∞ Φ (x,0))
    (p : Space × ℝ) (hp : p.1 ≠ 0) : ContDiffAt ℝ ∞ Φ p := by
  obtain ⟨x,t⟩ := p
  apply contDiffAt_infty.mpr
  intro n
  let S := {s : ℝ | ContDiffAt ℝ n Φ (x,s)}
  have hloc (s : ℝ) : ∀ᶠ r in 𝓝 s, r ∈ S ↔ s ∈ S := by
    have hn : Φ (x,s) ≠ 0 := D.flow_nonzero x hp s
    have h := (contDiffAt_infty.mp (hl _ hn) n).eventually (by simp)
    have hc : ContinuousAt (fun r : ℝ => Φ (x,r)) s := (D.flow_ode x hp s).continuousAt
    have h1 : Tendsto (fun r => (Φ (x,s),r-s)) (𝓝 s) (𝓝 (Φ (x,s),0)) := by
      simpa using (show ContinuousAt (fun r => (Φ (x,s),r-s)) s by fun_prop).tendsto
    have h2 : Tendsto (fun r => (Φ (x,r),s-r)) (𝓝 s) (𝓝 (Φ (x,s),0)) := by
      have hd : ContinuousAt (fun r : ℝ => s-r) s := by fun_prop
      simpa using hc.prodMk_nhds hd.tendsto
    filter_upwards [h1.eventually h,h2.eventually h] with r hr hr'
    exact ⟨fun hh => costaChallengeJointFlow_step D ha n x r s hh hr',
      fun hh => costaChallengeJointFlow_step D ha n x s r hh hr⟩
  have ho : IsOpen S := isOpen_iff_mem_nhds.mpr fun s hs =>
    (hloc s).mono fun _ h => h.mpr hs
  have hc : IsClosed S := isOpen_compl_iff.mp (isOpen_iff_mem_nhds.mpr fun s hs =>
    (hloc s).mono fun _ h => mt h.mp hs)
  have h0 : (0:ℝ) ∈ S := contDiffAt_infty.mp (hl x hp) n
  have hall := (isClopen_iff.mp (show IsClopen S from ⟨hc,ho⟩)).resolve_left
    (nonempty_iff_ne_empty.mp ⟨0,h0⟩)
  exact (show t ∈ S by rw [hall]; trivial)

theorem costaSphericalMeridianPath_contDiffAt_joint_smooth
    (x : CostaAmbient) (t : ℝ) (hx : x ≠ 0) :
    ContDiffAt ℝ ∞
      (fun p : CostaAmbient × ℝ ↦ costaSphericalMeridianPath p.1 p.2) (x, t) := by
  have hcoordinates : ContDiffAt ℝ ∞
      (fun p : CostaAmbient × ℝ ↦
        costaSphericalMeridianPathCoordinates p.1 p.2) (x, t) := by
    have hden : costaMeridianDenominator x t ≠ 0 :=
      (costaMeridianDenominator_pos x hx t).ne'
    have hr : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
    have hnorm : ContDiffAt ℝ ∞
        (fun p : CostaAmbient × ℝ ↦ ‖p.1‖) (x, t) :=
      (contDiffAt_norm ℝ hx).comp (x, t) contDiffAt_fst
    have hdenSmooth : ContDiffAt ℝ ∞
        (fun p : CostaAmbient × ℝ ↦ costaMeridianDenominator p.1 p.2) (x, t) := by
      unfold costaMeridianDenominator
      fun_prop (disch := assumption)
    apply contDiffAt_pi.mpr
    intro j
    fin_cases j
    · change ContDiffAt ℝ ∞
        (fun p : CostaAmbient × ℝ ↦
          2 * ‖p.1‖ * Real.exp (-p.2 / ‖p.1‖) * p.1 0 /
            costaMeridianDenominator p.1 p.2) (x, t)
      fun_prop (disch := assumption)
    · change ContDiffAt ℝ ∞
        (fun p : CostaAmbient × ℝ ↦
          2 * ‖p.1‖ * Real.exp (-p.2 / ‖p.1‖) * p.1 1 /
            costaMeridianDenominator p.1 p.2) (x, t)
      fun_prop (disch := assumption)
    · change ContDiffAt ℝ ∞
        (fun p : CostaAmbient × ℝ ↦
          ‖p.1‖ * ((‖p.1‖ + p.1 2) - (‖p.1‖ - p.1 2) *
              Real.exp (-p.2 / ‖p.1‖) ^ 2) /
            costaMeridianDenominator p.1 p.2) (x, t)
      fun_prop (disch := assumption)
  have hambient : ContDiffAt ℝ ∞
      (fun p : CostaAmbient × ℝ ↦
        costaAmbientCoordinates (costaSphericalMeridianPathCoordinates p.1 p.2))
      (x, t) := by
    exact costaAmbientCoordinates.contDiff.contDiffAt.comp (x, t) hcoordinates
  change ContDiffAt ℝ ∞
    (fun p : CostaAmbient × ℝ ↦
      costaAmbientCoordinates (costaSphericalMeridianPathCoordinates p.1 p.2))
    (x, t)
  exact hambient


end SteklovLean.Costa
