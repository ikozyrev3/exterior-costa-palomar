module

public import SteklovLean.Costa.FlowResidualContinuity
public import SteklovLean.Costa.PhysicalHoleLiftSymmetry

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open Complex Filter
open scoped RealInnerProductSpace Topology
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

def costaGramTrace (n : V) (D : ℂ →L[ℝ] V) (H : ℂ →L[ℝ] ℂ →L[ℝ] V) (a b : ℂ) :=
  ⟪flowGramNormal (D a) (D b) n, parametricCurvatureJet a b (D,H)⟫

variable (n : V) (D : ℂ →L[ℝ] V) (H : ℂ →L[ℝ] ℂ →L[ℝ] V)

theorem costaGramTrace_swap (a b : ℂ) :
    costaGramTrace n D H b a = costaGramTrace n D H a b := by
  unfold costaGramTrace
  congr 1
  · simp only [flowGramNormal, real_inner_comm (D a) (D b), mul_comm ⟪D b,D b⟫ ⟪D a,D a⟫]
    abel
  · simp only [parametricCurvatureJet, real_inner_comm (D a) (D b)]
    abel

theorem costaGramTrace_neg (a b : ℂ) :
    costaGramTrace n D H (-a) b = costaGramTrace n D H a b := by
  unfold costaGramTrace
  simp only [map_neg, neg_apply, flowGramNormal, parametricCurvatureJet,
    inner_neg_left,inner_neg_right,neg_neg,neg_sq,neg_smul,smul_neg,
    neg_mul,mul_neg, ← neg_sub']

theorem costaGramTrace_plane (e : costaArticleSymmetryGroup) :
    costaGramTrace n D H (costaPhysicalHolePlaneIsometry e 1)
      (costaPhysicalHolePlaneIsometry e I) = costaGramTrace n D H 1 I := by
  have hn (a b : ℂ) : costaGramTrace n D H a (-b) = costaGramTrace n D H a b := by
    rw [costaGramTrace_swap, costaGramTrace_neg, costaGramTrace_swap]
  cases h : costaArticleDihedralEquiv.symm e with
  | r i | sr i =>
    fin_cases i <;> simp [costaPhysicalHolePlaneIsometry, h, costaPlaneQuarterTurnIsometry_apply,
      costaPlaneQuarterTurnIsometry_pow_apply, ZMod.val, costaGramTrace_neg, hn,
      costaGramTrace_swap n D H 1 I]

theorem costaGramTrace_transform (e : costaArticleSymmetryGroup)
    (A : V ≃ₗᵢ[ℝ] V) (χ : ℝ) (D' : ℂ →L[ℝ] V) (H' : ℂ →L[ℝ] ℂ →L[ℝ] V)
    (hd : ∀ v, D' (costaPhysicalHolePlaneIsometry e v) = A (D v))
    (hh : ∀ v w, H' (costaPhysicalHolePlaneIsometry e v) (costaPhysicalHolePlaneIsometry e w) =
      A (H v w)) :
    costaGramTrace (χ • A n) D' H' 1 I = χ * costaGramTrace n D H 1 I := by
  rw [← costaGramTrace_plane _ D' H' e]
  have hn (v w : V) : flowGramNormal (A v) (A w) (χ • A n) =
      χ • A (flowGramNormal v w n) := by
    simp only [flowGramNormal, real_inner_smul_right, A.inner_map_map, map_sub, map_smul]
    module
  have ht : parametricCurvatureJet (costaPhysicalHolePlaneIsometry e 1)
      (costaPhysicalHolePlaneIsometry e I) (D',H') = A (parametricCurvatureJet 1 I (D,H)) := by
    simp only [parametricCurvatureJet, hd, hh, A.inner_map_map, map_sub, map_smul, map_add]
  unfold costaGramTrace
  rw [hd,hd,hn,ht,real_inner_smul_left,A.inner_map_map]

theorem tangent_action (P : ℂ ≃ₗᵢ[ℝ] ℂ) (A : V ≃ₗᵢ[ℝ] V)
    (f g : ℂ → V) (z : ℂ) (hf : DifferentiableAt ℝ f z)
    (hg : DifferentiableAt ℝ g (P z)) (he : (g ∘ P) =ᶠ[𝓝 z] (A ∘ f)) (v : ℂ) :
    fderiv ℝ g (P z) (P v) = A (fderiv ℝ f z v) := by
  have h := he.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp z hg P.differentiableAt, fderiv_comp z A.differentiableAt hf] at h
  have hp : HasFDerivAt P P.toContinuousLinearEquiv.toContinuousLinearMap z := P.toContinuousLinearEquiv.hasFDerivAt
  have ha : HasFDerivAt A A.toContinuousLinearEquiv.toContinuousLinearMap (f z) := A.toContinuousLinearEquiv.hasFDerivAt
  rw [hp.fderiv,ha.fderiv] at h
  exact congrArg (fun L : ℂ →L[ℝ] V => L v) h

theorem costaGramTrace_covariant (e : costaArticleSymmetryGroup) (A : V ≃ₗᵢ[ℝ] V)
    (χ : ℝ) (f g : ℂ → V) (z : ℂ) (hf : ContDiffAt ℝ 2 f z)
    (hg : ContDiffAt ℝ 2 g (costaPhysicalHolePlaneIsometry e z))
    (he : (g ∘ costaPhysicalHolePlaneIsometry e) =ᶠ[𝓝 z] (A ∘ f)) :
    let y := costaPhysicalHolePlaneIsometry e z
    costaGramTrace (χ • A n) (fderiv ℝ g y) (fderiv ℝ (fderiv ℝ g) y) 1 I =
      χ * costaGramTrace n (fderiv ℝ f z) (fderiv ℝ (fderiv ℝ f) z) 1 I := by
  let P := costaPhysicalHolePlaneIsometry e
  intro y
  apply costaGramTrace_transform n _ _ e A χ _ _
    (tangent_action P A f g z (hf.differentiableAt (by norm_num))
      (hg.differentiableAt (by norm_num)) he)
  intro v w
  have hd := (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hd' := (hg.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have h := tangent_action P A (fun x => fderiv ℝ f x w) (fun x => fderiv ℝ g x (P w)) z
    (hd.clm_apply (differentiableAt_const w)) (hd'.clm_apply (differentiableAt_const (P w))) (by
      filter_upwards [hf.eventually (by norm_num), P.continuous.continuousAt.eventually
        (hg.eventually (by norm_num)), he.eventuallyEq_nhds] with x h1 h2 h3
      exact tangent_action P A f g x (h1.differentiableAt (by norm_num))
        (h2.differentiableAt (by norm_num)) h3 w) v
  rw [fderiv_clm_apply hd' (differentiableAt_const (P w)),
    fderiv_clm_apply hd (differentiableAt_const w)] at h
  simpa [P,y] using h

theorem costaGaussNormal_plane_action (e : costaArticleSymmetryGroup) {z : ℂ}
    (hz : z ∈ costaRegularParameters) :
    costaGaussNormal (costaPhysicalHolePlaneIsometry e z) =
      costaArticleCharacter e • e.val (costaGaussNormal z) := by
  change costaTorusGaussNormal (costaTorusProjection (costaPhysicalHolePlaneIsometry e z)) = _
  rw [costaPhysicalHolePlaneIsometry_projection]
  exact costaArticleFullTorusAction_normal e ⟨costaTorusProjection z,
    (mem_costaRegularTorusDomain z).mpr hz⟩

theorem costaArticleScalarJet_action (B : CostaChallenge.CostaBackground)
    (ha : costaChallengeIsArticleBackground B) (e : costaArticleSymmetryGroup)
    (u v : ℂ → ℝ) (z : ℂ) :
    let P := costaPhysicalHolePlaneIsometry e
    let K := costaArticleSectionKernel B
    let F := fun x => K (x,u x)
    let G := fun x => K (x,v x)
    z ∈ costaRegularParameters → costaEuclideanCover z ≠ 0 →
    costaEuclideanCover (P z) ≠ 0 →
    ContDiffAt ℝ 2 u z → ContDiffAt ℝ 2 v (P z) →
    (G ∘ P) =ᶠ[𝓝 z] (e.val ∘ F) →
    costaArticleScalarJet K (P z) (costaTimeJet v (P z)) =
      costaArticleCharacter e * costaArticleScalarJet K z (costaTimeJet u z) := by
  intro P K F G hz hx hy hu hv he
  have hr : P z ∈ costaRegularParameters := by
    apply (mem_costaRegularTorusDomain _).mp
    change costaTorusProjection (costaPhysicalHolePlaneIsometry e z) ∈ costaRegularTorusDomain
    rw [costaPhysicalHolePlaneIsometry_projection, costaArticleFullTorusAction_regular]
    exact (mem_costaRegularTorusDomain z).mpr hz
  have hf : ContDiffAt ℝ 2 K (z,u z) :=
    (costaArticleSectionKernel_smooth B ha hz hx _).of_le (by simp)
  have hg : ContDiffAt ℝ 2 K (P z,v (P z)) :=
    (costaArticleSectionKernel_smooth B ha hr hy _).of_le (by simp)
  rw [costaArticleScalarJet_eq _ _ _ hv hg, costaArticleScalarJet_eq _ _ _ hu hf,
    costaGaussNormal_plane_action e hz]
  exact costaGramTrace_covariant _ e e.val _ F G z
    (hf.comp (g := K) z (contDiffAt_id.prodMk hu)) (hg.comp (g := K) (P z) (contDiffAt_id.prodMk hv)) he

end SteklovLean.Costa
