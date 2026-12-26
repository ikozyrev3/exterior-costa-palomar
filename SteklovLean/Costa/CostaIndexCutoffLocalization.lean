module

public import SteklovLean.Costa.CostaIndexGlobalCutoff

@[expose] public section

/-! # Localization of the global Costa index cutoff

The invariant saddle scale is continuous on the compact parameter torus and
has a unique zero. Thus small sublevels, and hence the topological support of
the cutoff's deviation from one, are eventually contained in any chosen
neighborhood of the saddle. This localizes the actual metric gradient on the
regular Costa carrier.
-/

noncomputable section
namespace SteklovLean.Costa

open Bundle Filter Manifold Set
open scoped ContDiff Topology

local notation "J" => 𝓘(ℝ, ℂ)

local instance costaIndexLocalizationRiemannianBundle :
    RiemannianBundle (fun q : costaRegularTorusOpen => TangentSpace J q) :=
  costaIntrinsicRiemannianBundle

local instance costaIndexLocalizationContinuousRiemannianBundle :
    IsContinuousRiemannianBundle ℂ (fun q : costaRegularTorusOpen => TangentSpace J q) := by
  exact costaIntrinsicContinuousRiemannianBundle

/-- The topological support of the cutoff's deviation from one is contained
in the closed δ-sublevel of the invariant saddle scale. -/
theorem costaIndexGlobalCutoff_sub_one_tsupport_subset_scale_sublevel
    (δ : ℝ) (hδ : 0 < δ) (hδone : δ < 1) :
    tsupport (fun q : costaRegularTorusOpen =>
      costaIndexGlobalSmoothLogCutoff δ q - 1) ⊆
      {q : costaRegularTorusOpen |
        costaInvariantTorusSaddleScale q.val ≤ δ} := by
  let f : costaRegularTorusOpen → ℝ := fun q =>
    costaIndexGlobalSmoothLogCutoff δ q - 1
  have hscale : Continuous
      (fun q : costaRegularTorusOpen => costaInvariantTorusSaddleScale q.val) :=
    costaInvariantTorusSaddleScale_continuous.comp continuous_subtype_val
  have hclosed : IsClosed {q : costaRegularTorusOpen |
      costaInvariantTorusSaddleScale q.val ≤ δ} :=
    isClosed_le hscale continuous_const
  change tsupport f ⊆ _
  apply closure_minimal
  · intro q hq
    change f q ≠ 0 at hq
    by_contra hnot
    have houter : δ ≤ costaInvariantTorusSaddleScale q.val :=
      le_of_lt (lt_of_not_ge hnot)
    have hone := costaIndexGlobalSmoothLogCutoff_one_of_outer δ hδ hδone q houter
    change costaIndexGlobalSmoothLogCutoff δ q - 1 ≠ 0 at hq
    rw [hone] at hq
    norm_num at hq
  · exact hclosed

/-- On the compact parameter torus, every neighborhood of the saddle contains
a sufficiently small sublevel of the invariant saddle scale. -/
theorem exists_pos_costaInvariantSaddleScale_sublevel_subset
    {U : Set CostaParameterTorus} (hU : IsOpen U)
    (hs : costaTorusProjection omega ∈ U) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ q : CostaParameterTorus,
      costaInvariantTorusSaddleScale q ≤ ε → q ∈ U := by
  let C : Set CostaParameterTorus := Uᶜ
  by_cases hC : C.Nonempty
  · have hCcompact : IsCompact C :=
      isCompact_univ.of_isClosed_subset hU.isClosed_compl (by intro q; simp)
    obtain ⟨q, hqC, hqmin⟩ := hCcompact.exists_isMinOn hC
      costaInvariantTorusSaddleScale_continuous.continuousOn
    have hqsaddle : q ≠ costaTorusProjection omega := by
      intro hq
      subst q
      exact hqC hs
    have hqpos := costaInvariantTorusSaddleScale_pos q hqsaddle
    refine ⟨costaInvariantTorusSaddleScale q / 2, by positivity, ?_⟩
    intro x hx
    by_contra hxU
    have hmin := hqmin hxU
    change costaInvariantTorusSaddleScale q ≤ costaInvariantTorusSaddleScale x at hmin
    linarith
  · refine ⟨1, by norm_num, ?_⟩
    intro q _
    by_contra hqU
    exact hC ⟨q, hqU⟩

/-- For sufficiently small δ the support of the cutoff's deviation from one
lies in any prescribed open neighborhood of the Costa saddle. -/
theorem costaIndexGlobalCutoff_sub_one_tsupport_subset_of_small
    {U : Set CostaParameterTorus} (hU : IsOpen U)
    (hs : costaTorusProjection omega ∈ U) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ δ : ℝ, 0 < δ → δ < 1 → δ ≤ ε →
      tsupport (fun q : costaRegularTorusOpen =>
        costaIndexGlobalSmoothLogCutoff δ q - 1) ⊆ {q | (q : CostaParameterTorus) ∈ U} := by
  obtain ⟨ε, hε, hsub⟩ := exists_pos_costaInvariantSaddleScale_sublevel_subset hU hs
  refine ⟨ε, hε, fun δ hδ hδone hδε => ?_⟩
  intro q hq
  have hscale := costaIndexGlobalCutoff_sub_one_tsupport_subset_scale_sublevel
    δ hδ hδone hq
  exact hsub q (le_trans hscale hδε)

/-- Once the cutoff deviation is localized to an open saddle neighborhood,
its actual Costa metric gradient vanishes at every point outside that
neighborhood. -/
theorem costaIndexGlobalSmoothLogCutoff_grad_eq_zero_outside_of_small
    {U : Set CostaParameterTorus} (hU : IsOpen U)
    (hs : costaTorusProjection omega ∈ U) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ δ : ℝ, 0 < δ → δ < 1 → δ ≤ ε →
      ∀ q : costaRegularTorusOpen, (q : CostaParameterTorus) ∉ U →
        SteklovLean.ContGrad.grad J (costaIndexGlobalSmoothLogCutoff δ) q = 0 := by
  obtain ⟨ε, hε, hloc⟩ :=
    costaIndexGlobalCutoff_sub_one_tsupport_subset_of_small hU hs
  refine ⟨ε, hε, ?_⟩
  intro δ hδ hδone hδε q hq
  have hqnot : q ∉ tsupport (fun p : costaRegularTorusOpen =>
      costaIndexGlobalSmoothLogCutoff δ p - 1) := by
    intro hqts
    have hlocδ := hloc δ hδ hδone hδε
    exact hq (hlocδ hqts)
  have hgrad := SteklovLean.ContGrad.grad_eq_zero_of_notMem_tsupport J hqnot
  let f : costaRegularTorusOpen → ℝ := fun p =>
    costaIndexGlobalSmoothLogCutoff δ p - 1
  have hη : ContMDiff J 𝓘(ℝ, ℝ) 1 (costaIndexGlobalSmoothLogCutoff δ) :=
    (costaIndexGlobalSmoothLogCutoff_contMDiff δ hδ hδone).of_le (by norm_num)
  have hf : MDifferentiable J 𝓘(ℝ, ℝ) f := by
    intro p
    dsimp [f]
    exact (hη.mdifferentiable (by norm_num) p).sub mdifferentiableAt_const
  have hdecomp : (costaIndexGlobalSmoothLogCutoff δ) =
      f + (fun _ : costaRegularTorusOpen => (1 : ℝ)) := by
    funext p
    dsimp [f]
    ring
  rw [hdecomp, SteklovLean.ContGrad.grad_add J hf mdifferentiable_const q,
    hgrad, SteklovLean.ContGrad.grad_const]
  simp

end SteklovLean.Costa
