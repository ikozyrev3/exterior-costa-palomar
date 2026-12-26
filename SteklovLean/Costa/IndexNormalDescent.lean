module

public import SteklovLean.Costa.IndexCompactAssembly

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open Set Filter Manifold
open scoped Topology ContDiff
local notation "E" => CostaChallenge.Space
local notation "Q" => costaRegularTorusOpen
variable (D : CostaChallenge.CostaBackground)
  (u : ℝ → CostaChallenge.CostaSquareTorus → ℝ) (ε : ℝ)
local notation "F" => costaArticleBackgroundCoverMap D u ε
local notation "N" => costaArticleBackgroundUnitNormal D u ε
local notation "X" => (fun q : Q => D.deform (u ε) (Subtype.val q))
local notation "B" => (fun x : E => ε⁻¹ • x)
local notation "G" => (B ∘ X)

theorem costaIndex_article_normal_descends (z : ℂ) :
    N (Quotient.out (costaTorusProjection z)) = N z := by
  have hp (l : squareLattice) (w : ℂ) : F (w + l) = F w := by
    simp only [costaArticleBackgroundCoverMap,Function.comp_apply,costaChallenge_projection,
      costaTorusProjection_add_period]
  unfold costaArticleBackgroundUnitNormal costaArticleBackgroundTangentCross
  rw [costaPeriodic_out_lift (costaPeriodic_fderiv hp)]

/-- A single trace on the scaled image, zero outside the image of the test
support. No regularity of the arbitrary ambient representative is needed. -/
theorem costaIndex_article_trace_descends
    (hε : ε ≠ 0) (U S : Set Q) (ho : IsOpen U) (hs : S ⊆ U) (hi : InjOn X U)
    (v : Q → ℝ) (hv : tsupport v ⊆ S) :
    ∃ g : E → E, (∀ x ∉ G '' S, g x = 0) ∧
      ∀ p : Q, ∀ z ∈ (chartAt ℂ p).target, (chartAt ℂ p).symm z ∈ S →
      ∀ᶠ y in 𝓝 z, g (B (F y)) = v ((chartAt ℂ p).symm y) • N y := by
  classical
  have hin : InjOn G U := (smul_right_injective E (inv_ne_zero hε)).injOn.comp hi
    (mapsTo_univ _ _)
  let g (x : E) := if h : ∃ q ∈ U, G q = x then
    v h.choose • N (Quotient.out (h.choose : CostaParameterTorus)) else 0
  have hg (q : Q) (hq : q ∈ U) :
      g (G q) = v q • N (Quotient.out (q : CostaParameterTorus)) := by
    unfold g
    split
    · rename_i h
      rw [hin h.choose_spec.1 hq h.choose_spec.2]
    · rename_i h
      exact (h ⟨q,hq,rfl⟩).elim
  refine ⟨g,?_,?_⟩
  · intro x hx
    unfold g
    split
    · rename_i h
      have hn : h.choose ∉ tsupport v := fun hq => hx ⟨_,hv hq,h.choose_spec.2⟩
      rw [image_eq_zero_of_notMem_tsupport hn,zero_smul]
    · rfl
  intro p z hz hq
  let e := chartAt ℂ p
  filter_upwards [e.open_target.mem_nhds hz,
    (e.symm.continuousAt hz).preimage_mem_nhds (ho.mem_nhds (hs hq))] with y hy hyu
  have he : G (e.symm y) = ε⁻¹ • F y := by
    simp only [Function.comp_apply,costaArticleBackgroundCoverMap,costaChallenge_projection,
      e,costa_source_chart_inverse_projection p hy]
  rw [← he,hg _ hyu]
  change v (e.symm y) • N (Quotient.out ((e.symm y : Q) : CostaParameterTorus)) = _
  rw [show ((e.symm y : Q) : CostaParameterTorus) = costaTorusProjection y from
    costa_source_chart_inverse_projection p hy,costaIndex_article_normal_descends]


theorem costaIndex_article_patch_regularity
    (ha : costaChallengeIsArticleBackground D) (hu : D.SmoothLimit u)
    {S : Set Q} (hs : ∀ q ∈ S, (q : CostaParameterTorus) ≠ CostaChallenge.costaSaddle)
    (L : List (CostaIndexSignedPatch S)) : ∀ᶠ s : ℝ in 𝓝[>] (0 : ℝ), ∀ a ∈ L, ∀ z ∈ a.K,
      (∀ᶠ y in 𝓝 z, ContDiffAt ℝ ∞ (costaArticleBackgroundCoverMap D u s) y) ∧
      costaArticleBackgroundTangentCross D u s z ≠ 0 := by
    apply (eventually_all_finite L.finite_toSet).mpr
    intro a _
    let U := {z | CostaChallenge.costaSquareProjection z ∈ CostaChallenge.costaRegular ∧
        CostaChallenge.costaSquareProjection z ≠ CostaChallenge.costaSaddle}
    have ho : IsOpen U := by
      have hc : Continuous CostaChallenge.costaSquareProjection :=
        QuotientAddGroup.continuous_mk
      apply IsOpen.inter
      · exact (show IsOpen CostaChallenge.costaRegular by
          rw [costaChallenge_regular]; exact costaRegularTorusOpen.isOpen).preimage hc
      · change IsOpen {z | costaTorusProjection z ≠ (CostaChallenge.costaSaddle : CostaParameterTorus)}
        exact isOpen_ne_fun (show Continuous costaTorusProjection from QuotientAddGroup.continuous_mk)
          (continuous_const (y := (CostaChallenge.costaSaddle : CostaParameterTorus)))
    have hw : a.K ⊆ U := by
      intro z hz
      unfold U
      rw [Set.mem_ofPred_eq,costaChallenge_regular,costaChallenge_projection,
        ← costa_source_chart_inverse_projection a.p (a.target hz)]
      exact ⟨((chartAt ℂ a.p).symm z).property,hs _ (a.inside ⟨z,hz,rfl⟩)⟩
    obtain ⟨K,hk,hint,hku⟩ := exists_compact_between a.compact ho hw
    obtain ⟨κ,hκ,hi⟩ := costaBackground_smoothLimit_deformedTangentCross_norm_lower_bound
      D ha u hu K hk hku
    filter_upwards [hi,hu K hk hku 0 1 (by norm_num)] with s hcross hsm z hz
    exact ⟨Filter.Eventually.mono (mem_interior_iff_mem_nhds.mp (hint hz)) hsm.1,
      norm_pos_iff.mp (hκ.trans_le (hcross z (interior_subset (hint hz))))⟩


end SteklovLean.Costa
