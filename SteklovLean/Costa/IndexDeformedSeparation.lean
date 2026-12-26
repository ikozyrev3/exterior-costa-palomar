module

public import SteklovLean.Costa.IndexCompactAssembly

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open Filter Set Manifold
open scoped Topology ContDiff
local notation "Q" => costaRegularTorusOpen
local notation "E" => CostaChallenge.Space

variable (D : CostaChallenge.CostaBackground)
  (u : ℝ → CostaChallenge.CostaSquareTorus → ℝ)

def costaIndexArticleExterior (s : ℝ) : Set Q :=
  {q | s ≤ ‖D.position q.val‖}

theorem costaIndex_article_compact_uniform
    (hu : D.SmoothLimit u) (S : Set Q) (hk : IsCompact S)
    (hs : ∀ q ∈ S, (q : CostaParameterTorus) ≠ CostaChallenge.costaSaddle)
    (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ s : ℝ in 𝓝[>] (0 : ℝ), ∀ q ∈ S, ‖D.deform (u s) q.val - D.position q.val‖ < δ := by
  obtain ⟨L,hl⟩ := costaIndex_compact_assembly S hk
  have hp : ∀ᶠ s : ℝ in 𝓝[>] (0 : ℝ), ∀ a ∈ L, ∀ z ∈ a.K,
      ‖D.deform (u s) (costaTorusProjection z) - D.position (costaTorusProjection z)‖ < δ := by
    apply (eventually_all_finite L.finite_toSet).mpr
    intro a _
    have hw : a.K ⊆ {z | CostaChallenge.costaSquareProjection z ∈ CostaChallenge.costaRegular ∧
        CostaChallenge.costaSquareProjection z ≠ CostaChallenge.costaSaddle} := by
      intro z hz
      rw [Set.mem_ofPred_eq,costaChallenge_regular,costaChallenge_projection,
        ← costa_source_chart_inverse_projection a.p (a.target hz)]
      exact ⟨((chartAt ℂ a.p).symm z).property,hs _ (a.inside ⟨z,hz,rfl⟩)⟩
    filter_upwards [hu a.K a.compact hw 0 δ hδ] with s h z hz
    simpa only [iteratedFDeriv_zero_eq_comp,Function.comp_apply,← map_sub,
      LinearIsometryEquiv.norm_map,costaChallenge_projection] using h.2 z hz
  filter_upwards [hp] with s h q hq
  obtain ⟨a,ha,z,hz,rfl⟩ := hl.cover hq
  rw [costa_source_chart_inverse_projection a.p (a.target hz)]
  exact h a ha z hz

theorem costaIndex_article_compact_separation
    (ha : costaChallengeIsArticleBackground D) (hu : D.SmoothLimit u)
    (hHM : HoffmanMeeks1985CostaEmbeddedness)
    (S : Set Q) (hk : IsCompact S)
    (hs : ∀ q ∈ S, (q : CostaParameterTorus) ≠ CostaChallenge.costaSaddle) :
    ∀ᶠ s : ℝ in 𝓝[>] (0 : ℝ), S ⊆ interior (costaIndexArticleExterior D s) ∧
      ∀ q ∈ S, 1 < ‖s⁻¹ • D.deform (u s) q.val‖ := by
  have hc : Continuous (fun q : Q => ‖D.position q.val‖) := by
    rw [ha.1]
    exact contMDiff_costaEuclideanTorusMap.continuous.norm
  have hpos : ∀ q ∈ S, 0 < ‖D.position q.val‖ := by
    intro q hq
    rw [ha.1]
    apply norm_pos_iff.mpr
    intro he
    have h0 : costaEuclideanTorusMap costaIndexSaddleRegularPoint = 0 := by
      change costaEuclideanTorusMap ⟨(omega : CostaParameterTorus), _⟩ = 0
      rw [costaEuclideanTorusMap_lift omega_mem_costaRegularParameters]
      exact costaEuclideanCover_omega
    have hq' : q = costaIndexSaddleRegularPoint := hHM (he.trans h0.symm)
    exact hs q hq (congrArg Subtype.val hq')
  obtain ⟨r,hr,hb⟩ := hk.exists_forall_le' hc.continuousOn hpos
  filter_upwards [costaIndex_article_compact_uniform D u hu S hk hs _ (half_pos hr),
    Ioo_mem_nhdsGT (half_pos hr)] with s hδ hsr
  constructor
  · intro q hq
    apply mem_interior_iff_mem_nhds.mpr
    have hlt : s < ‖D.position q.val‖ := by linarith [hsr.2,hb q hq]
    filter_upwards [hc.continuousAt.eventually (lt_mem_nhds hlt)] with y hy
    exact le_of_lt hy
  intro q hq
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hsr.1),
    lt_inv_mul_iff₀ hsr.1,mul_one]
  linarith [hb q hq,hsr.2,hδ q hq,
    norm_sub_norm_le (D.position q.val) (D.deform (u s) q.val),
    norm_sub_rev (D.position q.val) (D.deform (u s) q.val)]

/-- The unscaled range equality is exactly the one in CostaTheoremAFor. -/
theorem costaIndex_article_scaled_range (s : ℝ) (hs : 0 < s)
    {M : Type} (Y : M → E)
    (hr : range (fun p => s • Y p) =
      D.deform (u s) '' {q | q ∈ CostaChallenge.costaRegular ∧ s ≤ ‖D.position q‖}) :
    (fun q : Q => s⁻¹ • D.deform (u s) q.val) '' costaIndexArticleExterior D s = range Y := by
  rw [costaChallenge_regular] at hr
  ext x
  constructor
  · rintro ⟨q,hq,rfl⟩
    obtain ⟨p,hp⟩ := hr.ge (show D.deform (u s) q.val ∈
      D.deform (u s) '' {q | q ∈ costaRegularTorusDomain ∧ s ≤ ‖D.position q‖} from
      ⟨q.val,⟨q.property,hq⟩,rfl⟩)
    refine ⟨p,?_⟩
    change Y p = s⁻¹ • D.deform (u s) q.val
    rw [← hp,inv_smul_smul₀ hs.ne']
  · rintro ⟨p,rfl⟩
    obtain ⟨q,hq,hp⟩ := hr.le (show s • Y p ∈ range (fun p => s • Y p) from ⟨p,rfl⟩)
    refine ⟨⟨q,hq.1⟩,hq.2,?_⟩
    change s⁻¹ • D.deform (u s) q = Y p
    rw [hp,inv_smul_smul₀ hs.ne']


end SteklovLean.Costa
