module

public import SteklovLean.Costa.ArticleMeridianForcing
public import SteklovLean.Costa.ArticleNonlinearContraction
public import SteklovLean.Costa.ArticleUniformCorrected
public import SteklovLean.Costa.FlowSaddleResidual

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open CostaChallenge Metric Set Manifold Bundle
open scoped NNReal Manifold ContDiff Bundle RealInnerProductSpace
set_option maxHeartbeats 22000000
set_option synthInstance.maxHeartbeats 500000
set_option linter.style.haveILetI false
attribute [local instance] boundaryHessianCovectorNormedAddCommGroup boundaryHessianCovectorNormedSpace
  boundaryHessianTensorNormedAddCommGroup boundaryHessianTensorNormedSpace
  weightedRobinSourceNormedAddCommGroup weightedRobinSourceNormedSpace
  weightedHoleTargetNormedAddCommGroup weightedHoleTargetNormedSpace

lemma localSolve_corrected {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (L : X →L[ℝ] Y) (size : Y → ℝ) (F : X → Y)
    {C M s r : ℝ} (hc : 0 < C) (hm : 0 < M) (hr : 0 < r)
    (hsmall : C * M * s ≤ r / 2) (hcontract : C * M * (s + 2*r) ≤ 1/2)
    (hinv : ∀ x, ‖x‖ ≤ C * size (L x))
    (hsol : ∀ x, ‖x‖ ≤ r → F x ∈ L.range)
    (hzero : size (F 0) ≤ M * s)
    (hd : ∀ x y, ‖x‖ ≤ r → ‖y‖ ≤ r →
      size (F x - F y) ≤ M * (s + ‖x‖ + ‖y‖) * ‖x-y‖) :
    ∃ x, ‖x‖ ≤ r ∧ L x + F x = 0 := by
  let S := closedBall (0 : X) r
  have hb (x : S) : ‖x.val‖ ≤ r := by simpa only [dist_zero_right] using mem_closedBall.mp x.property
  let z : S := ⟨0,mem_closedBall_self hr.le⟩
  let G (x : S) : X := (hsol x.val (hb x)).choose
  have hG (x : S) : L (G x) = F x.val := (hsol x.val (hb x)).choose_spec
  have hz : ‖G z‖ ≤ r/2 := by
    refine (hinv _).trans ?_
    rw [hG]
    exact (mul_le_mul_of_nonneg_left hzero hc.le).trans (by rwa [← mul_assoc])
  have hdiff (x y : S) : ‖G x - G y‖ ≤ 1/2 * ‖x.val-y.val‖ := by
    refine (hinv _).trans ?_
    rw [map_sub,hG,hG]
    refine (mul_le_mul_of_nonneg_left (hd _ _ (hb x) (hb y)) hc.le).trans ?_
    rw [← mul_assoc,← mul_assoc]
    exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left
      (by linarith [hb x,hb y] : s + ‖x.val‖ + ‖y.val‖ ≤ s + 2*r)
      (mul_pos hc hm).le).trans hcontract) (norm_nonneg _)
  let T : S → S := fun x => ⟨-G x,by
    rw [show S = closedBall (0 : X) r from rfl,mem_closedBall,dist_zero_right,norm_neg]
    have h := hdiff x z
    change ‖G x - G z‖ ≤ 1/2 * ‖x.val - 0‖ at h
    rw [sub_zero] at h
    linarith [norm_le_norm_sub_add (G x) (G z),hb x]⟩
  have ht : ContractingWith (1/2) T := by
    refine ⟨by norm_num,LipschitzWith.of_dist_le_mul ?_⟩
    intro x y
    change dist (-G x) (-G y) ≤ ((1/2 : ℝ≥0) : ℝ) * dist x.val y.val
    rw [dist_neg_neg,dist_eq_norm,dist_eq_norm]
    simpa using hdiff x y
  letI : Nonempty S := ⟨z⟩
  letI : CompleteSpace S := isClosed_closedBall.completeSpace_coe
  let u := ht.fixedPoint T
  have hu : -G u = u.val := congrArg Subtype.val ht.fixedPoint_isFixedPt
  exact ⟨u.val,hb u,eq_neg_iff_add_eq_zero.mp
    ((congrArg L hu.symm).trans ((map_neg L _).trans (congrArg Neg.neg (hG u))))⟩


variable (H : HoffmanMeeks1985CostaEmbeddedness) (α : ℝ≥0)
  (e t : CostaSmallParameter (costaUniformSequenceCutoff H))
  (D : CostaBackground) (ha : costaChallengeIsArticleBackground D)
lemma contractionScale_corrected (C M c : ℝ) (hC : 0 < C) (hm : 0 < M) (hc : 0 < c) :
    ∃ δ K : ℝ, 0 < δ ∧ 0 < K ∧
    ∀ {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
      [NormedAddCommGroup W] [NormedSpace ℝ W] (s : ℝ), 0 < s → s < δ →
    ∀ (L : V →L[ℝ] W) (X : V → ℝ) (Y : W → ℝ) (F : V → W),
      (∀ x, ‖x‖ ≤ X x ∧ X x ≤ 4 * ‖x‖) →
      (∀ x, ‖x‖ ≤ C * Y (L x)) →
      (∀ u, X u ≤ c → F u ∈ L.range) →
      Y (F 0) ≤ M * s →
      (∀ u v, X u ≤ c → X v ≤ c →
        Y (F u - F v) ≤ M * (s + X u + X v) * X (u - v)) →
      ∃ u, X u ≤ K * s ∧ X u ≤ c ∧ L u + F u = 0 := by
  let B := max 1 (C * (16*M))
  have hb : 0 < B := lt_of_lt_of_le one_pos (le_max_left _ _)
  have hB : C * (16*M) ≤ B ^ 2 :=
    (le_max_right _ _ : C * (16*M) ≤ B).trans
      (by nlinarith [show 1 ≤ B from le_max_left _ _])
  obtain ⟨d,hd,pr⟩ := exists_articleNonlinearContraction_parameters B (c/4) hb (by positivity)
  refine ⟨d,8*B^2,hd,by positivity,?_⟩
  intro V W _ _ _ _ _ s hs ht L X Y F cmp inv hgraph hz hdiff
  let r := 2 * B^2 * s
  have hr : 0 < r := by unfold r; positivity
  have p := pr s hs ht
  have hrc : r ≤ c/4 := p.1
  have small (x : V) (hx : ‖x‖ ≤ r) : X x ≤ c :=
    by linarith [(cmp x).2]
  have diff (x y : V) (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) :
      Y (F x - F y) ≤ 16*M * (s + ‖x‖ + ‖y‖) * ‖x-y‖ := by
    refine (hdiff x y (small x hx) (small y hy)).trans ?_
    have ax := (cmp x).2
    have ay := (cmp y).2
    have az := (cmp (x-y)).2
    have nx := (norm_nonneg x).trans (cmp x).1
    have ny := (norm_nonneg y).trans (cmp y).1
    calc
      _ ≤ M * (4 * (s + ‖x‖ + ‖y‖)) * (4 * ‖x-y‖) := by
        have hxy : s + X x + X y ≤ 4 * (s + ‖x‖ + ‖y‖) := by linarith
        exact mul_le_mul (mul_le_mul_of_nonneg_left hxy hm.le) az
          ((norm_nonneg _).trans (cmp _).1) (by positivity)
      _ = _ := by ring
  have h₁ : C * (16*M) * s ≤ r/2 :=
    (mul_le_mul_of_nonneg_right hB hs.le).trans (by unfold r; linarith)
  have h₂ : C * (16*M) * (s + 2*r) ≤ 1/2 :=
    (mul_le_mul_of_nonneg_right hB (by positivity : 0 ≤ s + 2*r)).trans p.2.2
  have h₀ : Y (F 0) ≤ 16*M * s := hz.trans (by nlinarith [mul_pos hm hs])
  have sol := localSolve_corrected L Y F hC (by positivity : 0 < 16*M) hr h₁ h₂ inv
    (fun x hx => hgraph x (small x hx)) h₀ diff
  obtain ⟨x,hx,he⟩ := sol
  refine ⟨x,?_,small x hx,he⟩
  unfold r at hx
  linarith [(cmp x).2]

/-- The forcing is the full residual after removing the Jacobi–Robin part.
The three local hypotheses are obligations for the geometric expansion. -/

theorem costaArticle_physical_contraction_corrected (N : CostaNoEquivariantKernel)
    (I : GilbargTrudinger1983InteriorSchauder) (D : GilbargTrudinger1983FlatObliqueSchauderHolder)
    (hp : 0 < α) (hl : α < 1) (M c : ℝ) (hm : 0 < M) (hc : 0 < c) :
    ∃ δ K : ℝ, 0 < δ ∧ 0 < K ∧
    ∀ t : CostaSmallParameter (costaUniformSequenceCutoff H), t.val < δ →
    ∀ F : CostaUniformSequenceSource H α t → CostaArticleForcing H α t,
      let X := costaArticleXSize H α t
      let Y := costaArticleForcingSize H α t
      (∀ u, X u ≤ c → costaArticleRobinGraph H α t (F u).2) →
      Y (F 0) ≤ M * t.val →
      (∀ u v, X u ≤ c → X v ≤ c →
        Y (F u - F v) ≤ M * (t.val + X u + X v) * X (u - v)) →
      ∃ u, X u ≤ K * t.val ∧ X u ≤ c ∧
        costaArticleIntrinsicJacobiRobinProductMap H α hl.le t u + F u = 0 := by
  let A := costaArticleRobinGraph_range H α N hp hl
  let E := costa_prop_uniform_article_norm_estimate_corrected N I D H α hp hl.le hl
  let C := E.choose_spec.choose
  have hC : 0 < C := E.choose_spec.choose_spec.2.1
  let P := contractionScale_corrected C M c hC hm hc
  refine ⟨min P.choose (min A.choose E.choose),P.choose_spec.choose,lt_min P.choose_spec.choose_spec.1
    (lt_min A.choose_spec.1 E.choose_spec.choose_spec.1),P.choose_spec.choose_spec.2.1,?_⟩
  intro t ht F X Y hgraph hz hdiff
  have ht' := lt_min_iff.mp (lt_min_iff.mp ht).2
  let L := costaArticleIntrinsicJacobiRobinProductMap H α hl.le t
  have cmp (x : CostaUniformSequenceSource H α t) : ‖x‖ ≤ X x ∧ X x ≤ 4 * ‖x‖ :=
    costaPhysicalHoleWeightedArticleSize_comparison H t.val t.property.1 α x.val
  have inv (x : CostaUniformSequenceSource H α t) : ‖x‖ ≤ C * Y (L x) := by
    refine (cmp x).1.trans ?_
    unfold Y L
    refine le_trans ?_ (le_of_eq (congrArg (fun y => C * y) (costaArticleForcingSize_linear H α t hl.le x).symm))
    exact E.choose_spec.choose_spec.2.2 t ht'.2 x
  letI : CompleteSpace (CostaUniformSequenceSource H α t) := by
    dsimp [CostaUniformSequenceSource]
    infer_instance
  exact P.choose_spec.choose_spec.2.2 t.val t.property.1 (lt_min_iff.mp ht).1 L X Y F cmp inv
    (fun u hu => (A.choose_spec.2 t ht'.1 _).mpr (hgraph u hu)) hz hdiff


theorem costaArticle_contraction_of_initial_angle_corrected (H : HoffmanMeeks1985CostaEmbeddedness)
    (α : ℝ≥0) (N : CostaNoEquivariantKernel)
    (I : GilbargTrudinger1983InteriorSchauder) (D : GilbargTrudinger1983FlatObliqueSchauderHolder)
    (hp : 0 < α) (hl : α < 1) (M c : ℝ) (hm : 0 < M) (hc : 0 < c) :
    ∃ δ K : ℝ, 0 < δ ∧ 0 < K ∧
    ∀ t : CostaSmallParameter (costaUniformSequenceCutoff H), t.val < δ →
    ∀ F : CostaUniformSequenceSource H α t → CostaArticleForcing H α t,
      let X := costaArticleXSize H α t
      let Y := costaArticleForcingSize H α t
      (∀ u, X u ≤ c → costaArticleRobinGraph H α t (F u).2) →
      (F 0).1 = 0 →
      (∀ q, (F 0).2.1 q = t.val⁻¹ * inner ℝ
        (costaTorusGaussNormal q.val) (costaChallengePosition q.val)) →
      (∀ u v, X u ≤ c → X v ≤ c →
        Y (F u - F v) ≤ M * (t.val + X u + X v) * X (u - v)) →
      ∃ u, X u ≤ K * t.val ∧ X u ≤ c ∧
        costaArticleIntrinsicJacobiRobinProductMap H α hl.le t u + F u = 0 := by
  let E := costaArticle_initial_error_bound H
  let A := E.choose
  let d := E.choose_spec.2.choose
  have hd := E.choose_spec.2.choose_spec.1
  have h := E.choose_spec.2.choose_spec.2
  let P := costaArticle_physical_contraction_corrected H α N I D hp hl (max M A) c
    (lt_max_of_lt_left hm) hc
  refine ⟨min d P.choose,P.choose_spec.choose,lt_min hd P.choose_spec.choose_spec.1,
    P.choose_spec.choose_spec.2.1,?_⟩
  intro t ht F X Y hgraph hf hg hdiff
  have cmp (x : CostaUniformSequenceSource H α t) : 0 ≤ X x :=
    (norm_nonneg _).trans (costaPhysicalHoleWeightedArticleSize_comparison H t.val
      t.property.1 α x.val).1
  have hz : X 0 ≤ c := by
    have hb := (costaPhysicalHoleWeightedArticleSize_comparison H t.val t.property.1 α 0).2
    have h0 := congrArg (fun r : ℝ => 4*r) (norm_zero (E := CostaUniformSequenceSource H α t))
    exact hb.trans ((h0.trans (mul_zero _)).le.trans hc.le)
  refine P.choose_spec.choose_spec.2.2 t (lt_min_iff.mp ht).2 F hgraph ?_ ?_
  · exact (h t (lt_min_iff.mp ht).1 α hl.le _ hf hg (hgraph 0 hz)).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) t.property.1.le)
  intro u v hu hv
  exact (hdiff u v hu hv).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (add_nonneg (add_nonneg t.property.1.le (cmp u)) (cmp v))) (cmp _))


local notation "X" => CostaUniformSequenceSource
local notation "Y" => CostaArticleForcing
local notation "W" => costaPhysicalHoleArticleWeightedTarget
local notation "Ω" => CostaPhysicalHoleCarrier

lemma combine_corrected {s k m x y z a b : ℝ} (hs : 0 < s) (hs' : s < 1)
    (hk : 0 < k) (hm : 0 < m) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (ha : a ≤ m * (x+y) * z) (hb : b ≤ k*s^2*z) :
    a+b ≤ (k+m)*(s+x+y)*z := by
  refine (add_le_add ha hb).trans ?_
  rw [← add_mul]
  apply mul_le_mul_of_nonneg_right _ hz
  nlinarith [mul_le_mul_of_nonneg_left (show s^2 ≤ s by nlinarith) hk.le]


lemma splitSize_corrected (u v : Y H α t) (f g : W H t.val t.property.1 α) :
    costaArticleForcingSize H α t ((f,u.2) - (g,v.2)) ≤
      costaPhysicalHoleHolderTargetSumSize H t.val α (f-g).val +
        costaArticleForcingSize H α t (u-v) := by
  have h0 := (norm_nonneg _).trans
    (costaPhysicalHoleHolderTargetSumSize_comparison H t.val α (u-v).1.val).1
  unfold costaArticleForcingSize
  exact add_le_add le_rfl (le_add_of_nonneg_left h0)

/-- A signed interior perturbation with a quadratic difference estimate can be
solved together with the exact transported meridian boundary equation. -/

theorem costaArticle_meridian_nonlinear_solution_corrected
    (N : CostaNoEquivariantKernel) (I : GilbargTrudinger1983InteriorSchauder)
    (O : GilbargTrudinger1983FlatObliqueSchauderHolder)
    (hp : 0 < α) (hl : α < 1) (D : CostaBackground)
    (ha : costaChallengeIsArticleBackground D) (he : costaChallengeEquivariantExtension D)
    (M c : ℝ) (hm : 0 < M) (hc : 0 < c) :
    ∃ δ K : ℝ, 0 < δ ∧ 0 < K ∧
    ∀ e : CostaSmallParameter (costaUniformSequenceCutoff H),
      e.val < δ → ∀ hr : e.val < costaExteriorAtlasRadius H,
      letI := costaExteriorChartedSpace H e.val e.property.1 hr
      letI := costaExteriorChartedSpace_isManifold H e.val e.property.1 hr
      ∀ Q : X H α e → W H e.val e.property.1 α,
      let size := costaArticleXSize H α e
      Q 0 = 0 →
      (∀ u v, size u ≤ c → size v ≤ c →
        costaPhysicalHoleHolderTargetSumSize H e.val α (Q u - Q v).val ≤
          M * (size u + size v) * size (u-v)) →
      ∃ u : X H α e, size u ≤ K * e.val ∧ size u ≤ c ∧
        (costaArticleIntrinsicJacobiRobinProductMap H α hl.le e u).1 + Q u = 0 ∧
        ∀ p : costaRegularExteriorSet e.val, SurfaceModel.IsBoundaryPoint p →
          costaChallengeMeridianEquation D (fun q : costaRegularExteriorSet e.val => D.position q.val)
            (fun q => D.normal q.val) (fun q => costaChallengeWeightedValue H e.val e.property.1 α u.val q.val)
            (fun q => D.theta q.val) p := by
  let A := costaArticle_meridian_forcing H α N hp hl D ha he
  let C := costaArticle_contraction_of_initial_angle_corrected H α N I O hp hl (A.choose + M) c (add_pos A.choose_spec.1 hm) hc
  refine ⟨min 1 (min A.choose_spec.2.choose C.choose),C.choose_spec.choose,
    lt_min one_pos (lt_min A.choose_spec.2.choose_spec.1 C.choose_spec.choose_spec.1),
    C.choose_spec.choose_spec.2.1,?_⟩
  intro e hd hr
  letI := costaExteriorChartedSpace H e.val e.property.1 hr
  letI := costaExteriorChartedSpace_isManifold H e.val e.property.1 hr
  have h := lt_min_iff.mp (lt_min_iff.mp hd).2
  let a := A.choose_spec.2.choose_spec.2 e h.1 hr
  intro Q size hQ hdiff
  let G := a.choose
  let F := fun u => (Q u,(G u).2)

  have hi (q) : (F 0).2.1 q = e.val⁻¹ * inner ℝ
      (costaTorusGaussNormal q.val) (costaChallengePosition q.val) := by
    rw [← ha.1,← ha.2.1]
    exact a.choose_spec.2.2.1 q
  have hx (u : X H α e) : 0 ≤ costaArticleXSize H α e u :=
    (norm_nonneg _).trans (costaPhysicalHoleWeightedArticleSize_comparison H e.val e.property.1 α u.val).1
  have diff (u v : X H α e) (hu : size u ≤ c) (hv : size v ≤ c) :
      costaArticleForcingSize H α e (F u - F v) ≤
        (A.choose + M) * (e.val + size u + size v) * size (u-v) :=
    (splitSize_corrected H α e (G u) (G v) (Q u) (Q v)).trans
      (combine_corrected e.property.1 (lt_min_iff.mp hd).1 A.choose_spec.1 hm
        (hx u) (hx v) (hx _) (hdiff u v hu hv) (a.choose_spec.2.2.2.1 u v))
  let sol := C.choose_spec.choose_spec.2.2 e h.2 F (fun u _ => a.choose_spec.1 u)
    hQ hi diff
  let u := sol.choose
  have eq := sol.choose_spec.2.2
  refine ⟨u,sol.choose_spec.1,sol.choose_spec.2.1,?_,(a.choose_spec.2.2.2.2 u).mp ?_⟩
  · exact congrArg Prod.fst eq
  · intro z
    exact congrArg (fun y : Y H α e => y.2.1 z) eq


theorem costaArticle_meridian_local_solution_corrected
    (N : CostaNoEquivariantKernel) (I : GilbargTrudinger1983InteriorSchauder)
    (O : GilbargTrudinger1983FlatObliqueSchauderHolder)
    (hp : 0 < α) (hl : α < 1) (D : CostaBackground)
    (ha : costaChallengeIsArticleBackground D) (he : costaChallengeEquivariantExtension D)
    (M c : ℝ) (hm : 0 < M) (hc : 0 < c) :
    ∃ δ K : ℝ, 0 < δ ∧ 0 < K ∧
    ∀ e : CostaSmallParameter (costaUniformSequenceCutoff H),
      e.val < δ → ∀ hr : e.val < costaExteriorAtlasRadius H,
      letI := costaExteriorChartedSpace H e.val e.property.1 hr
      letI := costaExteriorChartedSpace_isManifold H e.val e.property.1 hr
      ∀ R : X H α e → C(Ω e.val,ℝ),
      let S := costaArticleXSize H α e
      R 0 = 0 →
      (∀ u, S u ≤ c → ∀ a x, R u (costaPhysicalHoleAction e.val a x) =
        costaArticleCharacter a * R u x) →
      (∀ u v, S u ≤ c → S v ≤ c → CostaArticleLocalResidualBound H α e (R u - R v)
        (M * (S u + S v) * S (u-v))) →
      ∃ u : X H α e, S u ≤ K * e.val ∧ S u ≤ c ∧
        costaWeightedHoleJacobiContinuousOperator H e.val e.property.1 α u.val + R u = 0 ∧
        ∀ p : costaRegularExteriorSet e.val, SurfaceModel.IsBoundaryPoint p →
          costaChallengeMeridianEquation D (fun q : costaRegularExteriorSet e.val => D.position q.val)
            (fun q => D.normal q.val) (fun q => costaChallengeWeightedValue H e.val e.property.1 α u.val q.val)
            (fun q => D.theta q.val) p := by
  let A := costaArticle_meridian_nonlinear_solution_corrected H α N I O hp hl D ha he (2*M) c
    (by positivity) hc
  refine ⟨A.choose,A.choose_spec.choose,A.choose_spec.choose_spec.1,
    A.choose_spec.choose_spec.2.1,?_⟩
  intro e hd hr
  letI := costaExteriorChartedSpace H e.val e.property.1 hr
  letI := costaExteriorChartedSpace_isManifold H e.val e.property.1 hr
  intro R S h0 hs hdiff
  let P := costaArticle_encode_local_residual H α e M c hm hc R h0 hs hdiff
  let Q := P.choose
  let sol := A.choose_spec.choose_spec.2.2 e hd hr Q P.choose_spec.1 P.choose_spec.2.2
  let u := sol.choose
  have hu := sol.choose_spec.2.1
  refine ⟨u,sol.choose_spec.1,hu,?_,sol.choose_spec.2.2.2⟩
  let T := costaPhysicalHoleHolderTargetToContinuous H e.val e.property.1 α
  let J := (costaArticleIntrinsicJacobiRobinProductMap H α hl.le e u).1
  have hj : T J.val = costaWeightedHoleJacobiContinuousOperator H e.val e.property.1 α u.val :=
    costaWeightedHoleJacobi_read H e.val e.property.1
      ((costaUniformSequenceParameter_lt_boundaryRadius H e).trans_le
        (costaWeightedHoleBoundaryRadius_le_value H)) α hl.le u.val
  have hq : T (Q u).val = R u := P.choose_spec.2.1 u hu
  have eq : J.val + (Q u).val = 0 := congrArg Subtype.val sol.choose_spec.2.2.1
  exact (congrArg₂ (· + ·) hj hq).symm.trans ((map_add T _ _).symm.trans
    ((congrArg T eq).trans (map_zero T)))


include ha in
theorem costaArticle_meridian_residual_solution_corrected (he : costaChallengeEquivariantExtension D)
    (N : CostaNoEquivariantKernel) (I : GilbargTrudinger1983InteriorSchauder)
    (O : GilbargTrudinger1983FlatObliqueSchauderHolder) (hp : 0 < α) (hl : α < 1) :
    ∃ δ K : ℝ, 0 < δ ∧ 0 < K ∧
    ∀ e : CostaSmallParameter (costaUniformSequenceCutoff H),
      e.val < δ → ∀ hr : e.val < costaExteriorAtlasRadius H,
      letI := costaExteriorChartedSpace H e.val e.property.1 hr
      letI := costaExteriorChartedSpace_isManifold H e.val e.property.1 hr
      ∃ u : CostaUniformSequenceSource H α e, costaArticleXSize H α e u ≤ K * e.val ∧
        (∀ x : costaCarrierRegularSet e.val,
          costaWeightedHoleJacobiContinuousOperator H e.val e.property.1 α u.val x.val +
            costaRegularCarrierResidual D H e.val e.property.1 α u.val x = 0) ∧
        ∀ p : costaRegularExteriorSet e.val, SurfaceModel.IsBoundaryPoint p →
          costaChallengeMeridianEquation D (fun q : costaRegularExteriorSet e.val => D.position q.val)
            (fun q => D.normal q.val) (fun q => costaChallengeWeightedValue H e.val e.property.1 α u.val q.val)
            (fun q => D.theta q.val) p := by
  obtain ⟨s,hs,M,hm,h⟩ := costaResidual_global_pair H α D ha hl.le
  obtain ⟨δ,K,hδ,hK,sol⟩ := costaArticle_meridian_local_solution_corrected H α N I O hp hl D ha he
    (M+1) (s/2) (by positivity) (by positivity)
  refine ⟨min δ (min s (costaBoundaryNormalRadius H)),K,
    lt_min hδ (lt_min hs (costaBoundaryNormalRadius_pos H)),hK,?_⟩
  intro e he' hr
  letI := costaExteriorChartedSpace H e.val e.property.1 hr
  letI := costaExteriorChartedSpace_isManifold H e.val e.property.1 hr
  obtain ⟨hd,ht⟩ := lt_min_iff.mp he'
  obtain ⟨hts,htr⟩ := lt_min_iff.mp ht
  let S := costaArticleXSize H α e
  have cmp (u : CostaUniformSequenceSource H α e) : ‖u.val‖ ≤ S u :=
    (costaPhysicalHoleWeightedArticleSize_comparison H e.val e.property.1 α u.val).1
  obtain ⟨R,hR,hzero,hsym,hbound⟩ :=
    costaResidual_contraction_data H α D ha e he htr hp (M+1) (s/2) (by positivity) (by
      intro u v hu hv
      have hsum := add_le_add (cmp u) (cmp v)
      have hb := h e.val e.property.1 hts u.val v.val (hsum.trans
        ((add_le_add hu hv).trans_eq (add_halves s)))
      have hle : M * (‖u.val‖+‖v.val‖) * ‖u.val-v.val‖ ≤ (M+1) * (S u + S v) * S (u-v) :=
        mul_le_mul (mul_le_mul (by linarith) hsum (by positivity) (by positivity))
          (cmp (u-v)) (norm_nonneg _) (mul_nonneg (by positivity)
            ((add_nonneg (norm_nonneg _) (norm_nonneg _)).trans hsum))
      exact ⟨fun x => (hb.1 x).trans hle, fun p x y hx hy =>
        (hb.2 p x y hx hy).trans (mul_le_mul_of_nonneg_right hle (Real.rpow_nonneg dist_nonneg _))⟩)
  obtain ⟨u,hu,hc,heq,hbd⟩ := sol e hd hr R hzero hsym hbound
  refine ⟨u,hu,?_,hbd⟩
  intro x
  rw [← hR u hc x]
  exact congrArg (fun f : C(CostaPhysicalHoleCarrier e.val,ℝ) => f x.val) heq


end SteklovLean.Costa
