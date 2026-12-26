module

public import SteklovLean.Costa.ConstantObliqueFirstOrder
public import SteklovLean.Costa.FlowHeightAscoli
public import SteklovLean.Costa.FlowHeightCutoffProblem
public import SteklovLean.Costa.FlowHeightDirectionSequence
public import SteklovLean.Costa.FlowHeightHolderLimit
public import SteklovLean.Costa.FlowHeightLimitRegularity
public import SteklovLean.Costa.FlowHeightThirdChart
public import SteklovLean.Costa.FlowHeightThirdHolder
public import SteklovLean.Costa.FlowLinearGenericCutoff

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open CostaChallenge Complex Filter Metric Set
open scoped Topology ContDiff NNReal
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false
local instance costaCorrectedLinearGenericInstance1 : NormedAddCommGroup (CostaGTPlane →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
local instance costaCorrectedLinearGenericInstance2 : NormedSpace ℝ (CostaGTPlane →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace
local instance costaCorrectedLinearGenericInstance3 : NormedAddCommGroup (CostaGTPlane →L[ℝ] CostaGTPlane →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
local instance costaCorrectedLinearGenericInstance4 : NormedSpace ℝ (CostaGTPlane →L[ℝ] CostaGTPlane →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace
local instance costaCorrectedLinearGenericInstance5 : NormedAddCommGroup (ℂ →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
local instance costaCorrectedLinearGenericInstance6 : NormedSpace ℝ (ℂ →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace
local instance costaCorrectedLinearGenericInstance7 : NormedAddCommGroup (ℂ →L[ℝ] ℂ →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
local instance costaCorrectedLinearGenericInstance8 : NormedSpace ℝ (ℂ →L[ℝ] ℂ →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace

theorem costaLinearQuotient_cutoff_oblique_problem_corrected (coeff : ℂ → ℝ × ℝ × ℝ) (source u : ℂ → ℝ)
    (x : ℂ) (α : ℝ≥0) (hα : α ≤ 1) (LU LF M c C : ℝ) (B : ℝ≥0)
    (hLU : 0 ≤ LU) (hLF : 0 ≤ LF) (hM : 0 < M) (hc : 0 < c) (hC : 0 < C)
    (hq : ContDiffAt ℝ 2 coeff x) (hF : ContDiffAt ℝ 1 source x)
    (S : Set ℂ) (hS : S ∈ 𝓝 x) (hqLip : LipschitzOnWith B coeff S)
    (hqbound : ∀ y ∈ S, ‖coeff y‖ ≤ M)
    (hellip : ∀ y ∈ S, ∀ ξ : ℝ × ℝ,
      c * (ξ.1^2+ξ.2^2) ≤ (coeff y).1*ξ.1^2+2*(coeff y).2.1*ξ.1*ξ.2+(coeff y).2.2*ξ.2^2 ∧
      (coeff y).1*ξ.1^2+2*(coeff y).2.1*ξ.1*ξ.2+(coeff y).2.2*ξ.2^2 ≤ C*(ξ.1^2+ξ.2^2))
    (he : ∀ y ∈ S, ContDiffAt ℝ 2 u y ∧
      costaLinearOperator coeff source y (fderiv ℝ (fderiv ℝ u) y) = 0)
    (hU : ∀ y ∈ S, ∀ z ∈ S,
      dist (fderiv ℝ (fderiv ℝ u) y) (fderiv ℝ (fderiv ℝ u) z) ≤ LU * dist y z ^ (α:ℝ))
    (hFh : ∀ y ∈ S, ∀ z ∈ S,
      dist (fderiv ℝ source y) (fderiv ℝ source z) ≤ LF * dist y z ^ (α:ℝ))
    (hαpos : 0 < α) (hα1 : (α:ℝ) < 1) :
    ∃ r : ℝ, 0 < r ∧ ∃ K : CostaGTFlatObliqueControls, K.alpha = α ∧ ∃ T Hf G : ℝ≥0,
      ∀ a : ℂ, ∀ h : ℝ, ‖a‖ ≤ r → ‖a‖ = |h| → h ≠ 0 →
        ∃ P : CostaGTFlatObliqueProblem K,
          P.solution = (fun z => costaHeightCutoff z *
            ((h⁻¹ • ((fun y => u (y+a)) - u)) ∘
              costaHeightFlatChart (costaHeightFlatOrigin x r) r) z) ∧
          P.solutionSup = T ∧ P.sourceSup = Hf ∧ P.sourceHolder = G ∧
          P.boundarySup = 0 ∧ P.boundaryDerivativeSup = 0 ∧ P.boundaryDerivativeHolder = 0 ∧ P.beta1 = 0 ∧ P.beta2 = 1 := by
  obtain ⟨r,W,k,hr,hW,F,G,hdata⟩ := costaLinearQuotient_cutoff_source
    coeff source u x α hα LU LF M c C B hLU hLF hM hc hC hq hF S hS hqLip hqbound hellip he hU hFh
  let K := costaHeightObliqueControls α hαpos hα1 c C hc hC M.toNNReal k
  refine ⟨r,hr,K,rfl,W.toNNReal,F,G,?_⟩
  intro a h ha' hh hn
  have hd := hdata a h ha' hh hn
  let φ := costaHeightFlatChart (costaHeightFlatOrigin x r) r
  let q := fun z => coeff (φ z+a)
  let w := (h⁻¹ • ((fun y => u (y+a)) - u)) ∘ φ
  let v := fun z => costaHeightCutoff z * w z
  have hq : HolderOnWith k α q costaGTOuterHalfSquare := hd.2.1
  obtain ⟨hq1,hq2,hq3⟩ := costaHeightCoefficient_components α k q hq
  have hval (z) (hz : z ∈ costaGTOuterHalfSquare) : ‖q z‖ ≤ M := (hd.1 z hz).2.2.1
  have hm' : (M.toNNReal:ℝ) = M := Real.coe_toNNReal M hM.le
  have hW' : (W.toNNReal:ℝ) = W := Real.coe_toNNReal W hW.le
  let P := costaHeightObliqueProblem α hαpos hα1 c C hc hC M.toNNReal k q v
    W.toNNReal F G
    hd.2.2.2.2.2.2
    (fun z hz => by rw [hm']; exact (norm_fst_le (q z)).trans (hval z hz))
    (fun z hz => by rw [hm']; exact (norm_fst_le (q z).2).trans ((norm_snd_le (q z)).trans (hval z hz)))
    (fun z hz => by rw [hm']; exact (norm_snd_le (q z).2).trans ((norm_snd_le (q z)).trans (hval z hz)))
    hq1 hq2 hq3 (fun z hz => (hd.1 z hz).2.2.2)
    (fun z hz => by rw [hW']; exact (hd.1 z hz).2.1)
    hd.2.2.1 hd.2.2.2.1 hd.2.2.2.2.1
  exact ⟨P,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩


theorem costaLinearQuotient_cutoff_hessian_holder_corrected (coeff : ℂ → ℝ × ℝ × ℝ) (source u : ℂ → ℝ)
    (x : ℂ) (α : ℝ≥0) (hα : α ≤ 1) (LU LF M c C : ℝ) (B : ℝ≥0)
    (hLU : 0 ≤ LU) (hLF : 0 ≤ LF) (hM : 0 < M) (hc : 0 < c) (hC : 0 < C)
    (hq : ContDiffAt ℝ 2 coeff x) (hF : ContDiffAt ℝ 1 source x)
    (S : Set ℂ) (hS : S ∈ 𝓝 x) (hqLip : LipschitzOnWith B coeff S)
    (hqbound : ∀ y ∈ S, ‖coeff y‖ ≤ M)
    (hellip : ∀ y ∈ S, ∀ ξ : ℝ × ℝ,
      c * (ξ.1^2+ξ.2^2) ≤ (coeff y).1*ξ.1^2+2*(coeff y).2.1*ξ.1*ξ.2+(coeff y).2.2*ξ.2^2 ∧
      (coeff y).1*ξ.1^2+2*(coeff y).2.1*ξ.1*ξ.2+(coeff y).2.2*ξ.2^2 ≤ C*(ξ.1^2+ξ.2^2))
    (he : ∀ y ∈ S, ContDiffAt ℝ 2 u y ∧
      costaLinearOperator coeff source y (fderiv ℝ (fderiv ℝ u) y) = 0)
    (hU : ∀ y ∈ S, ∀ z ∈ S,
      dist (fderiv ℝ (fderiv ℝ u) y) (fderiv ℝ (fderiv ℝ u) z) ≤ LU * dist y z ^ (α:ℝ))
    (hFh : ∀ y ∈ S, ∀ z ∈ S,
      dist (fderiv ℝ source y) (fderiv ℝ source z) ≤ LF * dist y z ^ (α:ℝ))
    (hαpos : 0 < α) (hα1 : (α:ℝ) < 1)
    (O : GilbargTrudinger1983FlatObliqueSchauderHolder) :
    ∃ r δ : ℝ, 0 < r ∧ 0 < δ ∧ ∃ L : ℝ≥0,
      ∀ a : ℂ, ∀ h : ℝ, ‖a‖ ≤ r → ‖a‖ = |h| → h ≠ 0 →
        let φ := costaHeightFlatChart (costaHeightFlatOrigin x r) r
        let w := (h⁻¹ • ((fun y => u (y+a)) - u)) ∘ φ
        (∀ z ∈ closedBall ((0,-1/128) : CostaGTPlane) δ,
          ‖iteratedFDeriv ℝ 2 w z‖ ≤ L) ∧
        HolderOnWith L α (iteratedFDeriv ℝ 2 w)
          (closedBall ((0,-1/128) : CostaGTPlane) δ) := by
  obtain ⟨r,hr,K,hK,S',F',G',hP⟩ := costaLinearQuotient_cutoff_oblique_problem_corrected
    coeff source u x α hα LU LF M c C B hLU hLF hM hc hC hq hF S hS hqLip hqbound hellip he hU hFh hαpos hα1
  obtain ⟨Cest,hCest,hest⟩ := costa_firstOrderObliqueSchauder_constant_boundary O K
  let z₀ : CostaGTPlane := (0,-1/128)
  have hinner : costaGTInnerHalfSquare ∈ 𝓝 z₀ := (costaHeightFlatOrigin_center x r).1
  have houter : costaGTOuterHalfSquareInterior ∈ 𝓝 z₀ := by
    change interior costaGTOuterHalfSquare ∈ 𝓝 z₀
    apply IsOpen.mem_nhds isOpen_interior
    apply mem_interior_iff_mem_nhds.mpr
    apply prod_mem_nhds <;> apply Icc_mem_nhds <;> norm_num [z₀,costaGTOuterHalfSquare]
  have hχ : ∀ᶠ z in 𝓝 z₀, costaHeightCutoff z = 1 := by
    have h := costaHeightCutoff_center (fun _ => 1)
    change (fun z => costaHeightCutoff z) =ᶠ[𝓝 z₀] (fun _ => 1)
    simpa using h
  obtain ⟨δ,hδ,hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (inter_mem hinner (inter_mem houter hχ))
  let d := δ/2
  have hball : closedBall z₀ d ⊆ closedBall z₀ δ :=
    closedBall_subset_closedBall (by dsimp [d]; linarith)
  refine ⟨r,d,hr,by dsimp [d]; positivity,Cest*(S'+F'+G'),?_⟩
  intro a h ha' hh hn φ w
  obtain ⟨P,hsol,hS,hF,hG,hb1,hb2,hb3,hβ1,hβ2⟩ := hP a h ha' hh hn
  have hceq : (fun z => costaHeightCutoff z * w z) =ᶠ[𝓝 z₀] w := costaHeightCutoff_center w
  have hdeq : ∀ z ∈ closedBall z₀ d, P.solutionHessian z = iteratedFDeriv ℝ 2 w z := by
    intro z hz
    have hp := (hsub (hball hz)).2.1
    rw [P.solution_hessian_eq_iteratedFDeriv z hp,hsol]
    have hlocal : (fun z => costaHeightCutoff z * w z) =ᶠ[𝓝 z] w := by
      have hzball : z ∈ ball z₀ δ := by
        rw [mem_ball]
        have hh := mem_closedBall.mp hz
        dsimp [d] at hh
        linarith
      filter_upwards [isOpen_ball.mem_nhds hzball] with y hy
      have hχy := (hsub (ball_subset_closedBall hy)).2.2
      change costaHeightCutoff y * w y = w y
      rw [hχy,one_mul]
    exact (hlocal.iteratedFDeriv ℝ 2).eq_of_nhds
  have hbound := (hest P ⟨0,1,hβ1,hβ2⟩).1
  have hholder := (hest P ⟨0,1,hβ1,hβ2⟩).2
  constructor
  · intro z hz
    rw [← hdeq z hz]
    have hb := (hbound z (hsub (hball hz)).1).2.2
    simpa [hS,hF,hG,hb1,hb2,hb3] using hb
  · intro y hy z hz
    rw [← hdeq y hy,← hdeq z hz]
    have hh' := hholder y (hsub (hball hy)).1 z (hsub (hball hz)).1
    simpa [hS,hF,hG,hb1,hb2,hb3,hK] using hh'


theorem costaLinearQuotient_hessian_holder_compact_corrected (coeff : ℂ → ℝ × ℝ × ℝ) (source u : ℂ → ℝ)
    (x : ℂ) (α : ℝ≥0) (hα : α ≤ 1) (LU LF M c C : ℝ) (B : ℝ≥0)
    (hLU : 0 ≤ LU) (hLF : 0 ≤ LF) (hM : 0 < M) (hc : 0 < c) (hC : 0 < C)
    (hq : ContDiffAt ℝ 2 coeff x) (hF : ContDiffAt ℝ 1 source x)
    (S : Set ℂ) (hS : S ∈ 𝓝 x) (hqLip : LipschitzOnWith B coeff S)
    (hqbound : ∀ y ∈ S, ‖coeff y‖ ≤ M)
    (hellip : ∀ y ∈ S, ∀ ξ : ℝ × ℝ,
      c * (ξ.1^2+ξ.2^2) ≤ (coeff y).1*ξ.1^2+2*(coeff y).2.1*ξ.1*ξ.2+(coeff y).2.2*ξ.2^2 ∧
      (coeff y).1*ξ.1^2+2*(coeff y).2.1*ξ.1*ξ.2+(coeff y).2.2*ξ.2^2 ≤ C*(ξ.1^2+ξ.2^2))
    (he : ∀ y ∈ S, ContDiffAt ℝ 2 u y ∧
      costaLinearOperator coeff source y (fderiv ℝ (fderiv ℝ u) y) = 0)
    (hU : ∀ y ∈ S, ∀ z ∈ S,
      dist (fderiv ℝ (fderiv ℝ u) y) (fderiv ℝ (fderiv ℝ u) z) ≤ LU * dist y z ^ (α:ℝ))
    (hFh : ∀ y ∈ S, ∀ z ∈ S,
      dist (fderiv ℝ source y) (fderiv ℝ source z) ≤ LF * dist y z ^ (α:ℝ))
    (hαpos : 0 < α) (hα1 : (α:ℝ) < 1)
    (O : GilbargTrudinger1983FlatObliqueSchauderHolder) :
        ∃ r δ : ℝ, 0 < r ∧ 0 < δ ∧ ∃ Cq : ℝ≥0,
          ∀ (a : ℕ → ℂ) (h : ℕ → ℝ),
            (∀ n, ‖a n‖ ≤ r ∧ ‖a n‖ = |h n| ∧ h n ≠ 0) →
            let T := closedBall ((0,-1/128) : CostaGTPlane) δ
            let φ := costaHeightFlatChart (costaHeightFlatOrigin x r) r
            let Q := fun n => iteratedFDeriv ℝ 2
              ((h n)⁻¹ • ((fun y => u (y+a n)) - u) ∘ φ)
            let : CompactSpace T := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
            ∃ g : BoundedContinuousFunction T
                (ContinuousMultilinearMap ℝ (fun _ : Fin 2 => CostaGTPlane) ℝ),
              HolderWith Cq α g ∧ ∃ σ : ℕ → ℕ, StrictMono σ ∧
                ∀ η > 0, ∀ᶠ n in atTop, ∀ z : T, dist (Q (σ n) z.val) (g z) < η := by
  obtain ⟨r,δ,hr,hδ,Cq,hQ⟩ := costaLinearQuotient_cutoff_hessian_holder_corrected
    coeff source u x α hα LU LF M c C B hLU hLF hM hc hC hq hF S hS hqLip hqbound hellip he hU hFh hαpos hα1 O
  refine ⟨r,δ,hr,hδ,Cq,?_⟩
  intro a h ha' T φ Q
  let : CompactSpace T := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  have hb (n : ℕ) (z : CostaGTPlane) (hz : z ∈ T) : dist (Q n z) 0 ≤ Cq := by
    rw [dist_zero_right]
    exact (hQ (a n) (h n) (ha' n).1 (ha' n).2.1 (ha' n).2.2).1 z hz
  have hh (n : ℕ) : HolderOnWith Cq α (Q n) T :=
    (hQ (a n) (h n) (ha' n).1 (ha' n).2.1 (ha' n).2.2).2
  obtain ⟨g,σ,hσ,hlim⟩ := costaHolderOnCompact_subsequence T (isCompact_closedBall _ _)
    α Cq Cq hαpos 0 Q hb hh
  have hg (z : T) : Tendsto (fun n => Q (σ n) z.val) atTop (𝓝 (g z)) :=
    (BoundedContinuousFunction.lipschitz_eval_const z).continuous.tendsto g |>.comp hlim
  have hholder : HolderWith Cq α g := by
    have Hh := costaHolderOnWith_of_pointwise_limit (Set.univ : Set T) α Cq
      (fun n z => Q (σ n) z.val) g
      (by intro n z hz w hw; exact hh (σ n) z z.property w w.property)
      (by intro z hz; exact hg z)
    intro z w
    exact Hh z (by simp) w (by simp)
  refine ⟨g,hholder,σ,hσ,?_⟩
  intro η hη
  have hh' := hlim.eventually (Metric.ball_mem_nhds g hη)
  filter_upwards [hh'] with n hn z
  exact (BoundedContinuousFunction.dist_coe_le_dist z).trans_lt (Metric.mem_ball.mp hn)


theorem costaLinearQuotient_directional_holder_compact_corrected (coeff : ℂ → ℝ × ℝ × ℝ) (source u : ℂ → ℝ)
    (x : ℂ) (α : ℝ≥0) (hα : α ≤ 1) (LU LF M c C : ℝ) (B : ℝ≥0)
    (hLU : 0 ≤ LU) (hLF : 0 ≤ LF) (hM : 0 < M) (hc : 0 < c) (hC : 0 < C)
    (hq : ContDiffAt ℝ 2 coeff x) (hF : ContDiffAt ℝ 1 source x)
    (S : Set ℂ) (hS : S ∈ 𝓝 x) (hqLip : LipschitzOnWith B coeff S)
    (hqbound : ∀ y ∈ S, ‖coeff y‖ ≤ M)
    (hellip : ∀ y ∈ S, ∀ ξ : ℝ × ℝ,
      c * (ξ.1^2+ξ.2^2) ≤ (coeff y).1*ξ.1^2+2*(coeff y).2.1*ξ.1*ξ.2+(coeff y).2.2*ξ.2^2 ∧
      (coeff y).1*ξ.1^2+2*(coeff y).2.1*ξ.1*ξ.2+(coeff y).2.2*ξ.2^2 ≤ C*(ξ.1^2+ξ.2^2))
    (he : ∀ y ∈ S, ContDiffAt ℝ 2 u y ∧
      costaLinearOperator coeff source y (fderiv ℝ (fderiv ℝ u) y) = 0)
    (hU : ∀ y ∈ S, ∀ z ∈ S,
      dist (fderiv ℝ (fderiv ℝ u) y) (fderiv ℝ (fderiv ℝ u) z) ≤ LU * dist y z ^ (α:ℝ))
    (hFh : ∀ y ∈ S, ∀ z ∈ S,
      dist (fderiv ℝ source y) (fderiv ℝ source z) ≤ LF * dist y z ^ (α:ℝ))
    (hαpos : 0 < α) (hα1 : (α:ℝ) < 1)
    (O : GilbargTrudinger1983FlatObliqueSchauderHolder) :
        ∃ r δ : ℝ, 0 < r ∧ 0 < δ ∧ ∃ Cq : ℝ≥0,
          ∀ v : ℂ, ‖v‖ = 1 →
            let T := closedBall ((0,-1/128) : CostaGTPlane) δ
            let φ := costaHeightFlatChart (costaHeightFlatOrigin x r) r
            let V := r⁻¹ • equivRealProdCLM v
            let t := costaPositiveStep r
            let W := fun n => (t n)⁻¹ • ((fun z => (u ∘ φ) (z+t n • V)) - (u ∘ φ))
            ∃ G : T → (CostaGTPlane →L[ℝ] CostaGTPlane →L[ℝ] ℝ),
              HolderWith Cq α G ∧ ∃ σ : ℕ → ℕ, StrictMono σ ∧
                Tendsto (t ∘ σ) atTop (𝓝[≠] (0:ℝ)) ∧
                ∀ η > 0, ∀ᶠ n in atTop, ∀ z : T,
                  ‖fderiv ℝ (fderiv ℝ (W (σ n))) z.val - G z‖ < η := by
  obtain ⟨r,δ,hr,hδ,Cq,hcomp⟩ := costaLinearQuotient_hessian_holder_compact_corrected
    coeff source u x α hα LU LF M c C B hLU hLF hM hc hC hq hF S hS hqLip hqbound hellip he hU hFh hαpos hα1 O
  refine ⟨r,δ,hr,hδ,Cq,?_⟩
  intro v hv T φ V t W
  let a (n : ℕ) : ℂ := t n • v
  have hp := costaPositiveStep_properties r hr
  have ha' (n : ℕ) : ‖a n‖ ≤ r ∧ ‖a n‖ = |t n| ∧ t n ≠ 0 := by
    have hnorm : ‖a n‖ = |t n| := by simp [a,Real.norm_eq_abs,hv]
    exact ⟨by rw [hnorm,abs_of_pos (hp.1 n).1]; exact (hp.1 n).2,
      hnorm,ne_of_gt (hp.1 n).1⟩
  obtain ⟨g,hg,σ,hσ,hG⟩ := hcomp a t ha'
  have hcur : HolderWith Cq α (fun z => costaPlaneHessianCurry (g z)) := by
    have hh := costaPlaneHessianCurry_holder (Set.univ : Set T) α Cq g (hg.holderOnWith Set.univ)
    intro z w
    exact hh z (by simp) w (by simp)
  refine ⟨fun z => costaPlaneHessianCurry (g z),hcur,σ,hσ,hp.2.comp hσ.tendsto_atTop,?_⟩
  intro η hη
  filter_upwards [hG η hη] with n hn z
  have hw : W (σ n) = ((t (σ n))⁻¹ • ((fun y => u (y+a (σ n))) - u)) ∘ φ := by
    change ((t (σ n))⁻¹ • ((fun z => (u ∘ φ) (z+t (σ n) • V)) - (u ∘ φ))) = _
    rw [costaFlatChart_quotient]
    have hV : costaHeightFlatLinear r V = v := costaFlatChart_unit_direction r hr.ne' v
    rw [hV]
  rw [hw,← costaPlaneHessianCurry_iterated]
  apply (costaPlaneHessianCurry_dist _ _).trans_lt
  have heq : ((t (σ n))⁻¹ • ((fun y => u (y+a (σ n))) - u)) ∘ φ = (t (σ n))⁻¹ • (((fun y => u (y+a (σ n))) - u) ∘ φ) := by funext y; rfl
  rw [heq]
  simpa [dist_eq_norm] using hn z


theorem costaLinearQuotient_directional_hessian_regular_corrected (coeff : ℂ → ℝ × ℝ × ℝ) (source u : ℂ → ℝ)
    (x : ℂ) (α : ℝ≥0) (hα : α ≤ 1) (LU LF M c C : ℝ) (B : ℝ≥0)
    (hLU : 0 ≤ LU) (hLF : 0 ≤ LF) (hM : 0 < M) (hc : 0 < c) (hC : 0 < C)
    (hq : ContDiffAt ℝ 2 coeff x) (hF : ContDiffAt ℝ 1 source x)
    (S : Set ℂ) (hS : S ∈ 𝓝 x) (hqLip : LipschitzOnWith B coeff S)
    (hqbound : ∀ y ∈ S, ‖coeff y‖ ≤ M)
    (hellip : ∀ y ∈ S, ∀ ξ : ℝ × ℝ,
      c * (ξ.1^2+ξ.2^2) ≤ (coeff y).1*ξ.1^2+2*(coeff y).2.1*ξ.1*ξ.2+(coeff y).2.2*ξ.2^2 ∧
      (coeff y).1*ξ.1^2+2*(coeff y).2.1*ξ.1*ξ.2+(coeff y).2.2*ξ.2^2 ≤ C*(ξ.1^2+ξ.2^2))
    (he : ∀ y ∈ S, ContDiffAt ℝ 2 u y ∧
      costaLinearOperator coeff source y (fderiv ℝ (fderiv ℝ u) y) = 0)
    (hU : ∀ y ∈ S, ∀ z ∈ S,
      dist (fderiv ℝ (fderiv ℝ u) y) (fderiv ℝ (fderiv ℝ u) z) ≤ LU * dist y z ^ (α:ℝ))
    (hFh : ∀ y ∈ S, ∀ z ∈ S,
      dist (fderiv ℝ source y) (fderiv ℝ source z) ≤ LF * dist y z ^ (α:ℝ))
    (hαpos : 0 < α) (hα1 : (α:ℝ) < 1)
    (O : GilbargTrudinger1983FlatObliqueSchauderHolder) :
        ∃ r : ℝ, 0 < r ∧ ∀ v : ℂ, ‖v‖ = 1 →
          let φ := costaHeightFlatChart (costaHeightFlatOrigin x r) r
          let U := u ∘ φ
          let V := r⁻¹ • equivRealProdCLM v
          ∃ ρ : ℝ, 0 < ρ ∧ ∃ Cq : ℝ≥0,
            (∀ z ∈ ball ((0,-1/128) : CostaGTPlane) ρ,
              ContDiffAt ℝ 1 (fun y => fderiv ℝ (fderiv ℝ U) y V) z) ∧
            HolderOnWith Cq α (fderiv ℝ (fun y => fderiv ℝ (fderiv ℝ U) y V))
              (ball ((0,-1/128) : CostaGTPlane) ρ) := by
  obtain ⟨r,δ,hr,hδ,Cq,hcomp⟩ := costaLinearQuotient_directional_holder_compact_corrected
    coeff source u x α hα LU LF M c C B hLU hLF hM hc hC hq hF S hS hqLip hqbound hellip he hU hFh hαpos hα1 O
  refine ⟨r,hr,?_⟩
  intro v hv φ U V
  obtain ⟨G,hholder,σ,hσ,ht,hG⟩ := hcomp v hv
  let z₀ : CostaGTPlane := (0,-1/128)
  have hφ : ContDiff ℝ 2 φ := by
    unfold φ costaHeightFlatChart
    fun_prop
  have hf : ContDiffAt ℝ 2 u x := (he x (mem_of_mem_nhds hS)).1
  have hcenter : φ z₀ = x := (costaHeightFlatOrigin_center x r).2
  have hU : ContDiffAt ℝ 2 U z₀ := by
    have hf' : ContDiffAt ℝ 2 u (φ z₀) := by rw [hcenter]; exact hf
    exact hf'.comp z₀ hφ.contDiffAt
  obtain ⟨R,hR,hRsub⟩ := Metric.nhds_basis_ball.mem_iff.mp (hU.eventually (by norm_num))
  let ρ := min (δ/2) (R/2)
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  have hρδ : ρ < δ := by dsimp [ρ]; exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hρR : ρ ≤ R/2 := min_le_right _ _
  have htzero : Tendsto (fun n => costaPositiveStep r (σ n) • V) atTop (𝓝 (0:CostaGTPlane)) := by
    have h := (tendsto_nhdsWithin_iff.mp ht).1
    simpa using h.smul_const V
  obtain ⟨N,hN⟩ := Filter.eventually_atTop.mp
    (htzero.eventually (ball_mem_nhds (0:CostaGTPlane) (show 0 < R/2 by positivity)))
  let t (n : ℕ) := costaPositiveStep r (σ (n+N))
  have htn : Tendsto t atTop (𝓝[≠] (0:ℝ)) := ht.comp (tendsto_add_atTop_nat N)
  have hreg : ∀ n z, z ∈ ball z₀ ρ → ContDiffAt ℝ 2 U z ∧ ContDiffAt ℝ 2 U (z+t n • V) := by
    intro n z hz
    have hzR : z ∈ ball z₀ R := by
      apply mem_ball.mpr
      exact (mem_ball.mp hz).trans_le (by linarith [hρR])
    have hs : ‖t n • V‖ < R/2 := by
      have hh := hN (n+N) (by omega)
      simpa [t,mem_ball,dist_zero_right] using hh
    have hzR' : z+t n • V ∈ ball z₀ R := by
      apply mem_ball.mpr
      apply (dist_triangle _ z _).trans_lt
      rw [dist_eq_norm,add_sub_cancel_left]
      linarith [mem_ball.mp hz]
    exact ⟨hRsub hzR,hRsub hzR'⟩
  let G' : closedBall z₀ ρ → (CostaGTPlane →L[ℝ] CostaGTPlane →L[ℝ] ℝ) :=
    fun z => G ⟨z.val,closedBall_subset_closedBall hρδ.le z.property⟩
  have hG' : ∀ η > 0, ∀ᶠ n in atTop, ∀ z : closedBall z₀ ρ,
      ‖fderiv ℝ (fderiv ℝ ((t n)⁻¹ • ((fun y => U (y+t n • V)) - U))) z.val - G' z‖ < η := by
    intro η hη
    have hh := (tendsto_add_atTop_nat N).eventually (hG η hη)
    filter_upwards [hh] with n hn z
    exact hn ⟨z.val,closedBall_subset_closedBall hρδ.le z.property⟩
  classical
  let S := ball z₀ ρ
  let Gext : CostaGTPlane → CostaGTPlane →L[ℝ] CostaGTPlane →L[ℝ] ℝ :=
    fun z => if hz : z ∈ closedBall z₀ ρ then G' ⟨z,hz⟩ else 0
  have hconv : ∀ η > 0, ∀ᶠ n in atTop, ∀ z ∈ S,
      ‖fderiv ℝ (fderiv ℝ ((t n)⁻¹ • ((fun y => U (y+t n • V)) - U))) z - Gext z‖ < η := by
    intro η hη
    filter_upwards [hG' η hη] with n hn z hz
    have hz' : z ∈ closedBall z₀ ρ := ball_subset_closedBall hz
    change ‖fderiv ℝ (fderiv ℝ ((t n)⁻¹ • ((fun y => U (y+t n • V)) - U))) z - Gext z‖ < η
    rw [show Gext z = G' ⟨z,hz'⟩ from dite_eq_left hz']
    exact hn ⟨z,hz'⟩
  have hd := costaUniformNormLimit_derivative U V S isOpen_ball t htn hreg Gext hconv
  refine ⟨ρ,hρ,Cq,?_,?_⟩
  · exact costaUniformNormLimit_contDiffAt U V S isOpen_ball t htn hreg Gext hconv
  · intro z hz y hy
    rw [(hd z hz).fderiv,(hd y hy).fderiv]
    have hz' : z ∈ closedBall z₀ ρ := ball_subset_closedBall hz
    have hy' : y ∈ closedBall z₀ ρ := ball_subset_closedBall hy
    change edist (Gext z) (Gext y) ≤ _
    rw [show Gext z = G' ⟨z,hz'⟩ from dite_eq_left hz',
      show Gext y = G' ⟨y,hy'⟩ from dite_eq_left hy']
    exact hholder ⟨z,closedBall_subset_closedBall hρδ.le hz'⟩
      ⟨y,closedBall_subset_closedBall hρδ.le hy'⟩


theorem costaLinearSolution_contDiffAt_three_corrected (coeff : ℂ → ℝ × ℝ × ℝ) (source u : ℂ → ℝ)
    (x : ℂ) (α : ℝ≥0) (hα : α ≤ 1) (LU LF M c C : ℝ) (B : ℝ≥0)
    (hLU : 0 ≤ LU) (hLF : 0 ≤ LF) (hM : 0 < M) (hc : 0 < c) (hC : 0 < C)
    (hq : ContDiffAt ℝ 2 coeff x) (hF : ContDiffAt ℝ 1 source x)
    (S : Set ℂ) (hS : S ∈ 𝓝 x) (hqLip : LipschitzOnWith B coeff S)
    (hqbound : ∀ y ∈ S, ‖coeff y‖ ≤ M)
    (hellip : ∀ y ∈ S, ∀ ξ : ℝ × ℝ,
      c * (ξ.1^2+ξ.2^2) ≤ (coeff y).1*ξ.1^2+2*(coeff y).2.1*ξ.1*ξ.2+(coeff y).2.2*ξ.2^2 ∧
      (coeff y).1*ξ.1^2+2*(coeff y).2.1*ξ.1*ξ.2+(coeff y).2.2*ξ.2^2 ≤ C*(ξ.1^2+ξ.2^2))
    (he : ∀ y ∈ S, ContDiffAt ℝ 2 u y ∧
      costaLinearOperator coeff source y (fderiv ℝ (fderiv ℝ u) y) = 0)
    (hU : ∀ y ∈ S, ∀ z ∈ S,
      dist (fderiv ℝ (fderiv ℝ u) y) (fderiv ℝ (fderiv ℝ u) z) ≤ LU * dist y z ^ (α:ℝ))
    (hFh : ∀ y ∈ S, ∀ z ∈ S,
      dist (fderiv ℝ source y) (fderiv ℝ source z) ≤ LF * dist y z ^ (α:ℝ))
    (hαpos : 0 < α) (hα1 : (α:ℝ) < 1)
    (O : GilbargTrudinger1983FlatObliqueSchauderHolder) :
    ContDiffAt ℝ 3 u x := by
  obtain ⟨r,hr,hdir⟩ := costaLinearQuotient_directional_hessian_regular_corrected
    coeff source u x α hα LU LF M c C B hLU hLF hM hc hC hq hF S hS hqLip hqbound hellip he hU hFh hαpos hα1 O
  let z₀ : CostaGTPlane := (0,-1/128)
  let φ := costaHeightFlatChart (costaHeightFlatOrigin x r) r
  let U := u ∘ φ
  obtain ⟨ρ1,hρ1,C1,h1,_⟩ := hdir (1:ℂ) (by simp)
  obtain ⟨ρ2,hρ2,C2,h2,_⟩ := hdir I (by simp)
  have hc1 := h1 z₀ (mem_ball_self hρ1)
  have hc2 := h2 z₀ (mem_ball_self hρ2)
  have hH : ContDiffAt ℝ 1 (fderiv ℝ (fderiv ℝ U)) z₀ := by
    apply costaPlaneLinearField_contDiffAt _ _ r hr.ne'
    · change ContDiffAt ℝ 1 (fun y => fderiv ℝ (fderiv ℝ U) y (r⁻¹ • (1,0))) z₀ at hc1
      exact hc1
    · change ContDiffAt ℝ 1 (fun y => fderiv ℝ (fderiv ℝ U) y (r⁻¹ • (0,1))) z₀ at hc2
      exact hc2
  have hφ : ContDiff ℝ 2 φ := by unfold φ costaHeightFlatChart; fun_prop
  have hcenter : φ z₀ = x := (costaHeightFlatOrigin_center x r).2
  have hf : ContDiffAt ℝ 2 u x := (he x (mem_of_mem_nhds hS)).1
  have hU : ContDiffAt ℝ 2 U z₀ := by
    have hf' : ContDiffAt ℝ 2 u (φ z₀) := by rw [hcenter]; exact hf
    exact hf'.comp z₀ hφ.contDiffAt
  have hU3 : ContDiffAt ℝ 3 U z₀ := by
    rw [show (3:ℕ∞ω) = (2:ℕ)+1 by norm_num,contDiffAt_succ_iff_hasFDerivAt]
    refine ⟨fderiv ℝ U,?_,?_⟩
    · apply Filter.eventually_iff_exists_mem.mp
      filter_upwards [hU.eventually (by norm_num)] with y hy
      exact (hy.differentiableAt (by norm_num)).hasFDerivAt
    · change ContDiffAt ℝ 2 (fderiv ℝ U) z₀
      rw [show (2:ℕ∞ω) = (1:ℕ)+1 by norm_num,contDiffAt_succ_iff_hasFDerivAt]
      refine ⟨fderiv ℝ (fderiv ℝ U),?_,hH⟩
      apply Filter.eventually_iff_exists_mem.mp
      filter_upwards [hU.eventually (by norm_num)] with y hy
      exact ((hy.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
  let ψ : ℂ → CostaGTPlane := fun y =>
    equivRealProdCLM (r⁻¹ • (y - costaHeightFlatOrigin x r))
  have hψ : ContDiff ℝ 3 ψ := by
    unfold ψ
    fun_prop
  have hright (y : ℂ) : φ (ψ y) = y := by
    change costaHeightFlatOrigin x r + r •
      equivRealProdCLM.symm (equivRealProdCLM (r⁻¹ •
        (y - costaHeightFlatOrigin x r))) = y
    rw [ContinuousLinearEquiv.symm_apply_apply,smul_smul,mul_inv_cancel₀ hr.ne',one_smul]
    exact add_sub_cancel _ _
  have hleft : ψ x = z₀ := by
    have hinj : Function.Injective φ := by
      intro y z hyz
      have hh : r • equivRealProdCLM.symm y = r • equivRealProdCLM.symm z := add_left_cancel hyz
      have := (smul_right_injective ℂ hr.ne') hh
      exact equivRealProdCLM.symm.injective this
    apply hinj
    rw [hright,hcenter]
  have hU3' : ContDiffAt ℝ 3 U (ψ x) := by rw [hleft]; exact hU3
  have hcomp := hU3'.comp (x) hψ.contDiffAt
  have heq : U ∘ ψ = u := by
    funext y
    change u (φ (ψ y)) = _
    rw [hright]
  simpa [heq,hleft] using hcomp


theorem costaLinearSolution_third_holder_chart_corrected (coeff : ℂ → ℝ × ℝ × ℝ) (source u : ℂ → ℝ)
    (x : ℂ) (α : ℝ≥0) (hα : α ≤ 1) (LU LF M c C : ℝ) (B : ℝ≥0)
    (hLU : 0 ≤ LU) (hLF : 0 ≤ LF) (hM : 0 < M) (hc : 0 < c) (hC : 0 < C)
    (hq : ContDiffAt ℝ 2 coeff x) (hF : ContDiffAt ℝ 1 source x)
    (S : Set ℂ) (hS : S ∈ 𝓝 x) (hqLip : LipschitzOnWith B coeff S)
    (hqbound : ∀ y ∈ S, ‖coeff y‖ ≤ M)
    (hellip : ∀ y ∈ S, ∀ ξ : ℝ × ℝ,
      c * (ξ.1^2+ξ.2^2) ≤ (coeff y).1*ξ.1^2+2*(coeff y).2.1*ξ.1*ξ.2+(coeff y).2.2*ξ.2^2 ∧
      (coeff y).1*ξ.1^2+2*(coeff y).2.1*ξ.1*ξ.2+(coeff y).2.2*ξ.2^2 ≤ C*(ξ.1^2+ξ.2^2))
    (he : ∀ y ∈ S, ContDiffAt ℝ 2 u y ∧
      costaLinearOperator coeff source y (fderiv ℝ (fderiv ℝ u) y) = 0)
    (hU : ∀ y ∈ S, ∀ z ∈ S,
      dist (fderiv ℝ (fderiv ℝ u) y) (fderiv ℝ (fderiv ℝ u) z) ≤ LU * dist y z ^ (α:ℝ))
    (hFh : ∀ y ∈ S, ∀ z ∈ S,
      dist (fderiv ℝ source y) (fderiv ℝ source z) ≤ LF * dist y z ^ (α:ℝ))
    (hαpos : 0 < α) (hα1 : (α:ℝ) < 1)
    (O : GilbargTrudinger1983FlatObliqueSchauderHolder) :
    ∃ r ρ : ℝ, 0 < r ∧ 0 < ρ ∧ ∃ K : ℝ≥0,
      let φ := costaHeightFlatChart (costaHeightFlatOrigin x r) r
      let U := u ∘ φ
      HolderOnWith K α (fderiv ℝ (fderiv ℝ (fderiv ℝ U)))
        (ball ((0,-1/128) : CostaGTPlane) ρ) := by
  obtain ⟨r,hr,h⟩ := costaLinearQuotient_directional_hessian_regular_corrected
    coeff source u x α hα LU LF M c C B hLU hLF hM hc hC hq hF S hS hqLip hqbound hellip he hU hFh hαpos hα1 O
  let z₀ : CostaGTPlane := (0,-1/128)
  let φ := costaHeightFlatChart (costaHeightFlatOrigin x r) r
  let U := u ∘ φ
  obtain ⟨ρ1,hρ1,C1,_,h1⟩ := h (1:ℂ) (by simp)
  obtain ⟨ρ2,hρ2,C2,_,h2⟩ := h I (by simp)
  have hφ : ContDiff ℝ 3 φ := by unfold φ costaHeightFlatChart; fun_prop
  have hcenter : φ z₀ = x := (costaHeightFlatOrigin_center x r).2
  have hf := costaLinearSolution_contDiffAt_three_corrected coeff source u x α hα LU LF M c C B hLU hLF hM hc hC hq hF S hS hqLip hqbound hellip he hU hFh hαpos hα1 O
  have hU : ContDiffAt ℝ 3 U z₀ := by
    have hf' : ContDiffAt ℝ 3 u (φ z₀) := by rw [hcenter]; exact hf
    exact hf'.comp z₀ hφ.contDiffAt
  obtain ⟨R,hR,hRsub⟩ := Metric.nhds_basis_ball.mem_iff.mp (hU.eventually (by norm_num))
  let ρ := min ρ1 (min ρ2 R)
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  have hρ1' : ρ ≤ ρ1 := min_le_left _ _
  have hρ2' : ρ ≤ ρ2 := (min_le_right _ _).trans (min_le_left _ _)
  have hρR : ρ ≤ R := (min_le_right _ _).trans (min_le_right _ _)
  let Cq := max C1 C2
  have hC1 : C1 ≤ Cq := le_max_left _ _
  have hC2 : C2 ≤ Cq := le_max_right _ _
  have hH : ∀ z ∈ ball z₀ ρ, DifferentiableAt ℝ (fderiv ℝ (fderiv ℝ U)) z := by
    intro z hz
    have hU' : ContDiffAt ℝ 3 U z := hRsub (ball_subset_ball hρR hz)
    exact (((hU'.fderiv_right (m := 2) (by norm_num)).fderiv_right
      (m := 1) (by norm_num)).differentiableAt one_ne_zero)
  have hg1 : HolderOnWith Cq α (fderiv ℝ (fun y => fderiv ℝ (fderiv ℝ U) y (r⁻¹ • (1,0))))
      (ball z₀ ρ) := by
    have hh := h1.mono (ball_subset_ball hρ1')
    intro z hz y hy
    exact (hh z hz y hy).trans (mul_le_mul_left (by exact_mod_cast hC1) _)
  have hg2 : HolderOnWith Cq α (fderiv ℝ (fun y => fderiv ℝ (fderiv ℝ U) y (r⁻¹ • (0,1))))
      (ball z₀ ρ) := by
    have hh := h2.mono (ball_subset_ball hρ2')
    intro z hz y hy
    exact (hh z hz y hy).trans (mul_le_mul_left (by exact_mod_cast hC2) _)
  refine ⟨r,ρ,hr,hρ,Real.toNNReal (2*|r| *(Cq:ℝ)),?_⟩
  exact costaPlaneField_derivative_holder _ _ r hr.ne' α Cq hH hg1 hg2


theorem costaLinearSolution_third_holder_corrected (coeff : ℂ → ℝ × ℝ × ℝ) (source u : ℂ → ℝ)
    (x : ℂ) (α : ℝ≥0) (hα : α ≤ 1) (LU LF M c C : ℝ) (B : ℝ≥0)
    (hLU : 0 ≤ LU) (hLF : 0 ≤ LF) (hM : 0 < M) (hc : 0 < c) (hC : 0 < C)
    (hq : ContDiffAt ℝ 2 coeff x) (hF : ContDiffAt ℝ 1 source x)
    (S : Set ℂ) (hS : S ∈ 𝓝 x) (hqLip : LipschitzOnWith B coeff S)
    (hqbound : ∀ y ∈ S, ‖coeff y‖ ≤ M)
    (hellip : ∀ y ∈ S, ∀ ξ : ℝ × ℝ,
      c * (ξ.1^2+ξ.2^2) ≤ (coeff y).1*ξ.1^2+2*(coeff y).2.1*ξ.1*ξ.2+(coeff y).2.2*ξ.2^2 ∧
      (coeff y).1*ξ.1^2+2*(coeff y).2.1*ξ.1*ξ.2+(coeff y).2.2*ξ.2^2 ≤ C*(ξ.1^2+ξ.2^2))
    (he : ∀ y ∈ S, ContDiffAt ℝ 2 u y ∧
      costaLinearOperator coeff source y (fderiv ℝ (fderiv ℝ u) y) = 0)
    (hU : ∀ y ∈ S, ∀ z ∈ S,
      dist (fderiv ℝ (fderiv ℝ u) y) (fderiv ℝ (fderiv ℝ u) z) ≤ LU * dist y z ^ (α:ℝ))
    (hFh : ∀ y ∈ S, ∀ z ∈ S,
      dist (fderiv ℝ source y) (fderiv ℝ source z) ≤ LF * dist y z ^ (α:ℝ))
    (hαpos : 0 < α) (hα1 : (α:ℝ) < 1)
    (O : GilbargTrudinger1983FlatObliqueSchauderHolder) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ K : ℝ≥0,
      HolderOnWith K α (iteratedFDeriv ℝ 3 u) (ball x ρ) := by
  obtain ⟨r,δ,hr,hδ,Cq,hholder⟩ := costaLinearSolution_third_holder_chart_corrected
    coeff source u x α hα LU LF M c C B hLU hLF hM hc hC hq hF S hS hqLip hqbound hellip he hU hFh hαpos hα1 O
  let z₀ : CostaGTPlane := (0,-1/128)
  let p := costaHeightFlatOrigin x r
  let φ := costaHeightFlatChart p r
  let U := u ∘ φ
  let e : CostaGTPlane ≃L[ℝ] ℂ := equivRealProdCLM.symm.trans
    { toFun := fun x => r • x
      invFun := fun x => r⁻¹ • x
      left_inv := fun x => inv_smul_smul₀ hr.ne' x
      right_inv := fun x => smul_inv_smul₀ hr.ne' x
      map_add' := fun x y => smul_add r x y
      map_smul' := fun t x => smul_comm r t x
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  let ψ : ℂ → CostaGTPlane := fun y => -e.symm p + e.symm y
  have hp (y : ℂ) : φ (ψ y) = y := by
    change p + e (-e.symm p + e.symm y) = y
    rw [map_add,map_neg,e.apply_symm_apply,e.apply_symm_apply]
    abel
  have hψ : Continuous ψ := by unfold ψ; fun_prop
  have hxψ : ψ x = z₀ := by
    have hc : φ z₀ = x := (costaHeightFlatOrigin_center x r).2
    have hinj : Function.Injective φ := by
      intro y z hyz
      have h : e y = e z := add_left_cancel hyz
      exact e.injective h
    apply hinj
    rw [hp,hc]
  have hpre : ψ ⁻¹' ball z₀ δ ∈ 𝓝 x :=
    hψ.continuousAt.eventually (by rw [hxψ]; exact ball_mem_nhds _ hδ)
  obtain ⟨ρ,hρ,hsub⟩ := Metric.nhds_basis_ball.mem_iff.mp hpre
  have ht := costaPlaneThirdIterated_holder U (ball z₀ δ) α Cq hholder
  obtain ⟨L,hL⟩ := costaIteratedFDeriv_affine_holder e.symm (-e.symm p) U 3 α Cq (ball z₀ δ) ht
  have heq : (fun y : ℂ => U (-e.symm p + e.symm y)) = u := by
    funext y
    change u (φ (ψ y)) = _
    rw [hp]
  rw [heq] at hL
  exact ⟨ρ,hρ,L,hL.mono hsub⟩


end SteklovLean.Costa
