module

public import SteklovLean.Costa.MeridianConormalProjection
public import SteklovLean.Costa.MeridianThetaTrace

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open Set CostaChallenge Filter Metric Manifold
open scoped ContDiff RealInnerProductSpace Topology Manifold NNReal
set_option maxHeartbeats 2000000

def safe (a : ℝ) := a + Real.smoothTransition (2 - 4*a) * (1 - a)

lemma safe_smooth : ContDiff ℝ ∞ safe :=
  contDiff_id.add ((Real.smoothTransition.contDiff.comp
    (contDiff_const.sub (contDiff_const.mul contDiff_id))).mul (contDiff_const.sub contDiff_id))

lemma safe_pos (a : ℝ) : 0 < safe a := by
  unfold safe
  by_cases h : a ≤ 1/4
  · rw [Real.smoothTransition.one_of_one_le (by linarith)]
    linarith
  by_cases k : 1/2 ≤ a
  · rw [Real.smoothTransition.zero_of_nonpos (by linarith)]
    linarith
  exact add_pos_of_pos_of_nonneg (by linarith)
    (mul_nonneg (Real.smoothTransition.nonneg _) (by linarith))

lemma safe_eq {a : ℝ} (h : 1/2 ≤ a) : safe a = a := by
  unfold safe
  rw [Real.smoothTransition.zero_of_nonpos (by linarith),zero_mul,add_zero]

lemma direction_algebra (s B t r : ℝ) (X x n w R : Space)
    (hs : 0 < s) (ht : 0 < t) (hr : 0 < r)
    (hx : x = s • X) (hw : w - t • n = s • R)
    (hn : ‖x - (s^2*B) • n‖ = s*r) (he : r^2 = 1 - s^2*B^2) :
    x - (s^2*B/t) • w - s • NormedSpace.normalize (x - (s^2*B) • n) =
      s^3 • ((-B/t) • R - (B^2/(r*(1+r))) • (X - (s*B) • n)) := by
  have hy : x - (s^2*B) • n = s • (X - (s*B) • n) := by
    rw [hx,smul_sub,smul_smul,← mul_assoc,sq]
  have h₁ : x - (s^2*B/t) • w = (x - (s^2*B) • n) + s^3 • ((-B/t) • R) := by
    rw [sub_eq_iff_eq_add.mp hw,smul_add,smul_smul,smul_smul,smul_smul,
      div_mul_cancel₀ _ ht.ne',show s^2*B/t*s = -(s^3*(-B/t)) by ring,neg_smul]
    abel
  have h₂ : s - s*((s*r)⁻¹*s) = -(s^3*(B^2/(r*(1+r)))) := by
    field_simp
    nlinarith only [he]
  rw [h₁,NormedSpace.normalize,hn,hy,smul_smul (s*r)⁻¹,smul_smul s ((s*r)⁻¹*s),
      smul_sub (s^3),smul_smul (s^3) (B^2/(r*(1+r)))]
  generalize X - (s*B) • n = Y
  have hh := congrArg (fun a : ℝ => a • Y) h₂
  simp only [sub_smul,neg_smul] at hh
  calc
    _ = s^3 • ((-B/t) • R) + (s • Y - (s*((s*r)⁻¹*s)) • Y) := by abel
    _ = _ := by rw [hh,sub_eq_add_neg]

/-- Local smooth inverse on the image of the Costa differential, extended
smoothly off the saddle neighborhood. -/
theorem costa_saddle_inverse_profile :
    ∃ U : ℂ × Space → ℂ, ContDiff ℝ ∞ U ∧ ∃ δ > 0, ∀ z : ℂ, dist z omega < δ →
      ∀ (p : CostaParameterTorus), p = costaTorusProjection z → ∀ (v : ℂ) (s : ℝ) (w : Space),
        costaEuclideanDifferential (Quotient.out p) v = s • w → v = s • U (z,w) := by
  obtain ⟨r,hr,hr'⟩ := Metric.mem_nhds_iff.mp
    (isOpen_costaRegularParameters.mem_nhds omega_mem_costaRegularParameters)
  let b : ContDiffBump omega := ⟨r/3,r/2,by positivity,by linarith⟩
  let g := fun z => b z • fderiv ℝ costaEuclideanCover z
  have hg : ContDiff ℝ ∞ g := by
    apply contDiff_iff_contDiffAt.mpr
    intro z
    by_cases hz : z ∈ ball omega r
    · exact b.contDiff.contDiffAt.smul
        ((contDiffAt_costaEuclideanCover (hr' hz)).fderiv_right (by simp))
    · apply (contDiffAt_const (c := (0 : ℂ →L[ℝ] CostaAmbient))).congr_of_eventuallyEq
      have h : b.rOut < dist z omega := by
        rw [mem_ball,not_lt] at hz
        change r/2 < _
        linarith
      filter_upwards [(continuous_id.dist continuous_const).continuousAt.eventually_const_lt h]
        with w hw
      change b.rOut < dist w omega at hw
      simp [g,b.zero_of_le_dist hw.le]
      exact zero_smul ℝ (fderiv ℝ costaEuclideanCover w)
  let m := fun z => ‖g z 1‖^2
  have hm : ContDiff ℝ ∞ m := (contDiff_norm_sq ℝ).comp (hg.clm_apply contDiff_const)
  have hm0 : 1/2 < m omega := by
    unfold m g
    rw [b.one_of_mem_closedBall (mem_closedBall_self b.rIn_pos.le),one_smul,
      fderiv_costaEuclideanCover omega_mem_costaRegularParameters,costaEuclideanDifferential_omega_norm,
      norm_one,mul_one]
    nlinarith [Real.pi_gt_three]
  obtain ⟨a,ha,ha'⟩ := Metric.mem_nhds_iff.mp (hm.continuous.continuousAt.eventually_const_lt hm0)
  let C := fun (d : ℂ) (p : ℂ × Space) => inner ℝ p.2 (g p.1 d) / safe (m p.1)
  have hc (d : ℂ) : ContDiff ℝ ∞ (C d) :=
    (contDiff_snd.inner ℝ ((hg.comp contDiff_fst).clm_apply contDiff_const)).div
      ((safe_smooth.comp hm).comp contDiff_fst) (fun _ => (safe_pos _).ne')
  refine ⟨fun p => C 1 p • (1:ℂ) + C Complex.I p • Complex.I,
    ((hc 1).smul contDiff_const).add ((hc Complex.I).smul contDiff_const),
    min a b.rIn,lt_min ha b.rIn_pos,?_⟩
  intro z hz p hp v s w hv
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hz
  have hreg : z ∈ costaRegularParameters := hr' (mem_ball.mpr (by
    change dist z omega < r/3 at h₂
    linarith))
  have hgz : g z = fderiv ℝ costaEuclideanCover z := by
    unfold g
    rw [b.one_of_mem_closedBall (mem_closedBall.mpr h₂.le),one_smul]
  have hlat : Quotient.out p - z ∈ squareLattice :=
    QuotientAddGroup.eq_iff_sub_mem.mp ((Quotient.out_eq p).trans hp)
  have hper := costaEuclideanDifferential_periodic ⟨_,hlat⟩ z
  simp only [add_sub_cancel] at hper
  have he : fderiv ℝ costaEuclideanCover z v = s • w := by
    rw [fderiv_costaEuclideanCover hreg,← hper]
    exact hv
  have hlow : 1/2 < m z := ha' (mem_ball.mpr h₁)
  have heq (d : ℂ) : s * C d (z,w) = inner ℝ v d := by
    change s * (inner ℝ w (g z d) / safe (m z)) = _
    rw [safe_eq hlow.le,← mul_div_assoc,← real_inner_smul_left,← he,hgz,
      costaEuclideanCover_conformal_metric hreg]
    have hme : m z = dotProduct (saddleRealDifferential z 1) (saddleRealDifferential z 1) := by
      unfold m
      rw [hgz,fderiv_costaEuclideanCover hreg,costaEuclideanDifferential_norm_sq]
    rw [← hme,mul_div_cancel_left₀ _ (by linarith : m z ≠ 0)]
  dsimp only
  rw [smul_add,smul_smul,smul_smul,heq,heq]
  apply Complex.ext <;> simp

lemma radial_length (s B : ℝ) (x n : Space) (hs : 0 < s)
    (hx : ‖x‖ = s) (hn : ‖n‖ = 1) (hb : inner ℝ n x = s^2*B)
    (hsmall : |inner ℝ n x| ≤ s/2) :
    let r := Real.sqrt (safe (1 - s^2*B^2))
    0 < r ∧ ‖x - (s^2*B) • n‖ = s*r ∧ r^2 = 1 - s^2*B^2 := by
  intro r
  have hh : (inner ℝ n x)^2 ≤ (s/2)^2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hsmall _
  rw [hb] at hh
  have hl : 1/2 ≤ 1 - s^2*B^2 := by
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos hs)
    nlinarith only [hh,sq_nonneg s]
  have hr : 0 < r := Real.sqrt_pos.mpr (safe_pos _)
  have he : r^2 = 1 - s^2*B^2 := (Real.sq_sqrt (safe_pos _).le).trans (safe_eq hl)
  refine ⟨hr,?_,he⟩
  apply (sq_eq_sq₀ (norm_nonneg _) (mul_pos hs hr).le).mp
  rw [norm_sub_sq_real,hx,real_inner_smul_right,real_inner_comm n x,hb,norm_smul,
    Real.norm_eq_abs,hn,mul_one,sq_abs,mul_pow s r,he]
  ring

/-- Smooth cubic profile for the difference between the exact oblique
direction and the induced Robin conormal in the flat torus coordinate. -/
theorem costa_meridian_direction_profile (H : HoffmanMeeks1985CostaEmbeddedness)
    (D : CostaBackground) (ha : costaChallengeIsArticleBackground D) :
    ∃ P : ℝ × ℂ → ℂ, ContDiff ℝ ∞ P ∧ ∃ δ > 0,
    ∀ s (hs : 0 < s), s < δ →
    ∀ (hr : s < costaExteriorAtlasRadius H) (hn : s < costaBoundaryNormalRadius H),
    letI := costaExteriorChartedSpace H s hs hr
    letI := costaExteriorChartedSpace_isManifold H s hs hr
    let hat := hn.trans_le (costaBoundaryNormalRadius_le H)
    ∀ (q : costaRegularExteriorSet s) (hp : q.val ∈ frontier (costaPhysicalHoleDomain s))
      (y : ℂ), ‖s • y‖ < δ → q.val = costaTorusProjection (omega + s • y) →
      let x := D.position q.val
      let b := inner ℝ (D.normal q.val) x
      ∀ v : Plane, mvfderiv SurfaceModel (fun p : costaRegularExteriorSet s => D.position p.val) q v =
          x - (b/D.theta q.val) • D.field x →
        let V : ℂ := mfderiv SurfaceModel 𝓘(ℝ, ℂ)
          (Subtype.val : costaRegularExteriorSet s → CostaParameterTorus) q v
        V + s • (show ℂ from costaBoundaryMUnitConormal H s hat ⟨q.val,hp⟩) = s^3 • P (s,y) := by
  obtain ⟨U,hU,u,hu,hu'⟩ := costa_saddle_inverse_profile
  obtain ⟨C,hC,c,hc,hc'⟩ := costaChallenge_meridian_direction_cubic H D ha
  obtain ⟨X,N,Z,B,hX,hN,hZ,hB,δ,hδ,h⟩ := costa_saddle_support_profiles D ha
  let n := fun p : ℝ × ℂ => costaVerticalUnitDirection + p.1 • N p
  let F := fun p => -(Z p • X p)
  let w := fun p : ℝ × ℂ => costaVerticalUnitDirection + p.1 • F p
  let T := fun p => inner ℝ (F p - N p) (n p)
  let t := fun p : ℝ × ℂ => 1 + p.1*T p
  have hn : ContDiff ℝ ∞ n := contDiff_const.add (contDiff_fst.smul hN)
  have hf : ContDiff ℝ ∞ F := (hZ.smul hX).neg
  have ht : ContDiff ℝ ∞ T := (hf.sub hN).inner ℝ hn
  have ht' : ContDiff ℝ ∞ t := contDiff_const.add (contDiff_fst.mul ht)
  let r := fun p : ℝ × ℂ => Real.sqrt (safe (1 - p.1^2 * (B p)^2))
  let R := fun p => F p - N p - T p • n p
  let Y := fun p : ℝ × ℂ => X p - (p.1 * B p) • n p
  let P := fun p => (-B p / safe (t p)) • R p - (B p^2 / (r p * (1 + r p))) • Y p
  have hr : ContDiff ℝ ∞ r :=
    (safe_smooth.comp (contDiff_const.sub ((contDiff_fst.pow 2).mul (hB.pow 2)))).sqrt
      (fun _ => (safe_pos _).ne')
  have hrp (p) : 0 < r p := Real.sqrt_pos.mpr (safe_pos _)
  have hP : ContDiff ℝ ∞ P :=
    ((hB.neg.div (safe_smooth.comp ht') (fun _ => (safe_pos _).ne')).smul
      ((hf.sub hN).sub (ht.smul hn))).sub
      (((hB.pow 2).div (hr.mul (contDiff_const.add hr))
        (fun p => (mul_pos (hrp p) (add_pos zero_lt_one (hrp p))).ne')).smul
        (hX.sub ((contDiff_fst.mul hB).smul hn)))
  refine ⟨fun p => U (omega + p.1 • p.2,P p),
    hU.comp ((contDiff_const.add (contDiff_fst.smul contDiff_snd)).prodMk hP),
    min (min δ u) (min (min c (1/(2*C))) (min D.radius (costaPhysicalHoleFrontierRadius H))),
    by have := D.radius_pos; have := costaPhysicalHoleFrontierRadius_pos H; positivity,?_⟩
  intro s hs hsmall hr' hn'
  let := costaExteriorChartedSpace H s hs hr'
  let := costaExteriorChartedSpace_isManifold H s hs hr'
  intro hat q hq' y hy hq x b v hv V
  simp only [lt_min_iff] at hsmall hy
  obtain ⟨_,⟨h₁,h₂⟩,hd,h₄⟩ := hsmall
  obtain ⟨⟨hy,hy'⟩,_⟩ := hy
  have hx : ‖D.position q.val‖ = s := by
    rw [costaPhysicalHoleDomain_frontier_eq_sphere H s hs h₄] at hq'
    rw [ha.1]; exact hq'.2
  let a := D.theta q.val
  let p := (s,y)
  have hreg : q.val ∈ costaRegular := by rw [costaChallenge_regular]; exact q.property.1
  have hpos : x ≠ 0 := norm_pos_iff.mp (hx.symm ▸ hs : 0 < ‖x‖)
  have hi : ‖x‖ < 2 * D.radius := hx.trans_lt (by linarith)
  have hp : x = s • X p ∧ D.normal q.val = n p ∧ x 2 = s^2 * Z p ∧ b = s^2 * B p := by
    unfold b x
    rw [hq]
    exact h s y hy
  obtain ⟨hex,hen,hez,heb⟩ := hp
  have hew : D.field x = w p := by
    rw [D.field_inner x hpos hi.le]
    change costaVerticalUnitDirection - (x 2 / ‖x‖ ^ 2) • x = _
    rw [hez,show ‖x‖ = s from hx,mul_div_cancel_left₀ _ (pow_ne_zero 2 hs.ne'),hex]
    simp [w,p,F,sub_eq_add_neg,smul_comm (Z (s,y)) s]
  have hdiff : w p - n p = s • (F p - N p) := by simp [w,n,p,smul_sub]
  have he : a = 1 + s*T p := by
    have hu : ‖n p‖ = 1 := by rw [← hen,ha.2.1]; exact costaTorusGaussNormal_norm _
    change D.theta q.val = _
    rw [D.theta_eq _ hreg,hen,show D.position q.val = x from rfl,hew]
    unfold T
    rw [← real_inner_smul_left,← hdiff,inner_sub_left,real_inner_self_eq_norm_sq,hu]
    ring
  have her : w p - a • n p = s • (F p - N p - T p • n p) := by
    rw [he,add_smul,one_smul,smul_sub,← hdiff,smul_smul,sub_add_eq_sub_sub]
  have hlow : 1/2 ≤ a := D.theta_bound _ hreg
  have hnq : ‖D.normal q.val‖ = 1 := by rw [ha.2.1]; exact costaTorusGaussNormal_norm _
  have hb : |b| ≤ s/2 := by
    refine (hc' s hs h₁ hr' q hq').1.trans ?_
    have hh := (lt_div_iff₀ (by positivity : 0 < 2*C)).mp h₂
    nlinarith [mul_lt_mul_of_pos_right hh hs]
  obtain ⟨hrp',hlen,heq⟩ := radial_length s (B p) x (D.normal q.val) hs hx hnq heb hb
  let z : CostaPhysicalHoleBoundary s := ⟨q.val,hq'⟩
  let M : ℂ := costaBoundaryMUnitConormal H s hat z
  let A := costaEuclideanDifferential (Quotient.out q.val)
  have hm : A M = -NormedSpace.normalize (x - b • D.normal q.val) := by
    unfold b x
    rw [ha.1,ha.2.1]
    exact costaBoundary_conormal_projection H s hs hn' z
  have hv' : A V = x - (b/a) • D.field x :=
    (costaMeridian_exterior_position_readout H D ha s hs hr' q v).trans hv
  refine hu' (omega + s • y) (by simpa [dist_eq_norm] using hy') q.val hq (V + s • M)
    (s^3) (P p) ?_
  change A (V + s • M) = _
  rw [map_add,map_smul,hv',hm,smul_neg,← sub_eq_add_neg,heb,hew]
  have het : safe (t p) = a := (congrArg safe (show t p = a from he.symm)).trans (safe_eq hlow)
  unfold P Y
  rw [het,← hen]
  change w p - a • n p = s • R p at her
  rw [← hen] at her
  exact direction_algebra s (B p) a (r p) (X p) x (D.normal q.val) (w p)
    (R p) hs (by linarith) hrp' hex her hlen heq

/-- The cubic direction error, with its flat arclength derivative. -/
theorem costa_meridian_direction_first_order (H : HoffmanMeeks1985CostaEmbeddedness)
    (D : CostaBackground) (ha : costaChallengeIsArticleBackground D) :
    ∃ K > 0, ∃ δ > 0, ∀ s (hs : 0 < s), s < δ →
    ∀ (hr : s < costaExteriorAtlasRadius H) (hn : s < costaBoundaryNormalRadius H),
    letI := costaExteriorChartedSpace H s hs hr
    letI := costaExteriorChartedSpace_isManifold H s hs hr
    let hat := hn.trans_le (costaBoundaryNormalRadius_le H)
    let := costaPhysicalBoundaryChartedSpace H s hs hat
    ∃ g G : C(CostaPhysicalHoleBoundary s,ℂ),
      (∀ (p : costaRegularExteriorSet s) (hp : p.val ∈ frontier (costaPhysicalHoleDomain s)),
        let X := fun q : costaRegularExteriorSet s => D.position q.val
        let b := inner ℝ (D.normal p.val) (X p)
        ∀ v : Plane, mvfderiv SurfaceModel X p v = X p - (b / D.theta p.val) • D.field (X p) →
          let V : ℂ := mfderiv SurfaceModel 𝓘(ℝ, ℂ)
            (Subtype.val : costaRegularExteriorSet s → CostaParameterTorus) p v
          g ⟨p.val,hp⟩ = V + s • (show ℂ from costaBoundaryMUnitConormal H s hat ⟨p.val,hp⟩)) ∧
      ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ g ∧
      (∀ q, mvfderiv 𝓘(ℝ, ℝ) g q (costaBoundaryCanonicalTangent H s hs hn q) = G q) ∧
      ∀ α : ℝ≥0, α ≤ 1 → MemHolder α g ∧ MemHolder α G ∧
        costaScaledHolderSize s α g + s * costaScaledHolderSize s α G ≤ K * s^3 := by
  obtain ⟨P,hP,a,ha',h⟩ := costa_meridian_direction_profile H D ha
  let R := fun p : ℝ × ℂ => P (p.1,Real.pi⁻¹ • p.2)
  have hR : ContDiff ℝ ∞ R := hP.comp (f := fun p : ℝ × ℂ => (p.1,Real.pi⁻¹ • p.2)) (by fun_prop)
  obtain ⟨K,hK,b,hb,hg⟩ := costaBoundary_profile_first_order H R hR
  refine ⟨K,hK,min a b,lt_min ha' hb,?_⟩
  intro s hs he hr hn
  let := costaExteriorChartedSpace H s hs hr
  let := costaExteriorChartedSpace_isManifold H s hs hr
  intro hat inst
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp he
  obtain ⟨g,G,hval,hreg,hd,hm⟩ := hg s hs h₂ hn
  refine ⟨s^3 • g,s^3 • G,?_,?_,?_,?_⟩
  · intro p hp X β v hv V
    obtain ⟨y,hy,hq,hg'⟩ := hval ⟨p.val,hp⟩
    have hy' : ‖s • (Real.pi⁻¹ • y)‖ < a := by
      rw [smul_smul,← div_eq_mul_inv,norm_smul,Real.norm_eq_abs,
        abs_of_pos (div_pos hs Real.pi_pos),div_mul_eq_mul_div,div_lt_iff₀ Real.pi_pos]
      nlinarith [Real.pi_gt_three]
    rw [ContinuousMap.smul_apply,hg']
    exact (h s hs h₁ hr hn p hp (Real.pi⁻¹ • y) hy'
      (by rw [smul_smul,← div_eq_mul_inv]; exact hq) v hv).symm
  · exact (show ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (fun _ : CostaPhysicalHoleBoundary s => s^3)
      from contMDiff_const).smul hreg
  · intro q
    have hh := mvfderiv_smul (a := fun _ : CostaPhysicalHoleBoundary s => s^3)
      mdifferentiableAt_const ((hreg q).mdifferentiableAt (by simp))
    change mvfderiv 𝓘(ℝ, ℝ) ((fun _ : CostaPhysicalHoleBoundary s => s^3) • ⇑g) q _ = _
    rw [hh,mvfderiv_const,ContinuousLinearMap.zero_smulRight,add_zero,smul_apply,
      ContinuousMap.smul_apply,← hd]
  · intro α hα
    obtain ⟨mg,mG,hb'⟩ := hm α hα
    refine ⟨mg.smul,mG.smul,?_⟩
    rw [costaScaledHolderSize_const_smul s α g mg,costaScaledHolderSize_const_smul s α G mG,
      Real.norm_eq_abs,abs_of_pos (pow_pos hs 3),mul_left_comm s (s^3),← mul_add,mul_comm K]
    exact mul_le_mul_of_nonneg_left hb' (by positivity)

lemma gradient_size (s A w x y : ℝ) (hs : 0 < s) (hw : 0 ≤ w)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hb : x + s*y ≤ A*s^3)
    (α : ℝ≥0) (hα : α ≤ 1) :
    (1 + Real.pi ^ 2) * w * x +
      ((2 + 2 * (8 * Real.pi) ^ (α : ℝ)) * w * (1 + 8 * Real.pi ^ 2) * x +
        s * ((1 + Real.pi ^ 2) * w * y)) ≤
    ((1 + Real.pi ^ 2) + (2 + 2 * (8 * Real.pi)) * (1 + 8 * Real.pi ^ 2)) * A * s^3 * w := by
  have hr : (8 * Real.pi) ^ (α : ℝ) ≤ 8 * Real.pi :=
    (Real.rpow_le_rpow_of_exponent_le (by linarith [Real.pi_gt_three] :
      1 ≤ 8 * Real.pi) (show (α : ℝ) ≤ 1 by exact_mod_cast hα)).trans_eq (Real.rpow_one _)
  have hx' := (le_add_of_nonneg_right (mul_nonneg hs.le hy)).trans hb
  calc
    _ = (1 + Real.pi ^ 2) * w * (x+s*y) +
        (2 + 2 * (8 * Real.pi) ^ (α : ℝ)) * w * (1 + 8 * Real.pi ^ 2) * x := by ring
    _ ≤ (1 + Real.pi ^ 2) * w * (A*s^3) +
        (2 + 2 * (8 * Real.pi)) * w * (1 + 8 * Real.pi ^ 2) * (A*s^3) := by gcongr
    _ = _ := by ring

/-- Scaled first-order bound for the actual gradient correction. -/
theorem costa_meridian_gradient_first_order (H : HoffmanMeeks1985CostaEmbeddedness)
    (D : CostaBackground) (ha : costaChallengeIsArticleBackground D) :
    ∃ K > 0, ∃ δ > 0, ∀ s (hs : 0 < s), s < δ →
    ∀ (hr : s < costaExteriorAtlasRadius H) (hn : s < costaBoundaryNormalRadius H),
    letI := costaExteriorChartedSpace H s hs hr
    letI := costaExteriorChartedSpace_isManifold H s hs hr
    let hat := hn.trans_le (costaBoundaryNormalRadius_le H)
    let := costaPhysicalBoundaryChartedSpace H s hs hat
    ∀ α : ℝ≥0, α ≤ 1 → ∀ u : CostaPhysicalHoleWeightedSource H s hs α,
    ∃ f J : C(CostaPhysicalHoleBoundary s,ℝ),
      (∀ (p : costaRegularExteriorSet s) (hp : p.val ∈ frontier (costaPhysicalHoleDomain s)),
        let X := fun q : costaRegularExteriorSet s => D.position q.val
        let b := inner ℝ (D.normal p.val) (X p)
        ∀ v : Plane, mvfderiv SurfaceModel X p v = X p - (b / D.theta p.val) • D.field (X p) →
          let V : ℂ := mfderiv SurfaceModel 𝓘(ℝ, ℂ)
            (Subtype.val : costaRegularExteriorSet s → CostaParameterTorus) p v
          let N : ℂ := costaBoundaryMUnitConormal H s hat ⟨p.val,hp⟩
          f ⟨p.val,hp⟩ = costaWeightedSourceBoundaryGradient H s hs α u ⟨p.val,hp⟩ (V + s • N)) ∧
      (∀ q, J q = costaBoundaryArclengthDerivative H s hs hn f q) ∧
      ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 1 f ∧ MemHolder α f ∧ MemHolder α J ∧
      costaScaledHolderSize s α f + s * costaScaledHolderSize s α J ≤ K * s^3 * ‖u‖ := by
  obtain ⟨A,hA,a,ha',hg⟩ := costa_meridian_direction_first_order H D ha
  obtain ⟨b,hb,hG⟩ := costaBoundary_gradient_correction_uniform H
  obtain ⟨c,hc,_,hdiff⟩ := costa_exists_weighted_boundary_gradient_C1_radius H
  refine ⟨((1 + Real.pi ^ 2) + (2 + 2 * (8 * Real.pi)) * (1 + 8 * Real.pi ^ 2)) * A,
    by positivity,min a (min b c),by positivity,?_⟩
  intro s hs he hr hn
  let := costaExteriorChartedSpace H s hs hr
  let := costaExteriorChartedSpace_isManifold H s hs hr
  intro hat inst α hα u
  simp only [lt_min_iff] at he
  obtain ⟨h₁,h₂,h₃⟩ := he
  obtain ⟨P,Q,hp,hd,hder,hm⟩ := hg s hs h₁ hr hn
  obtain ⟨mp,mq,hbound⟩ := hm α hα
  have hd' := hd.of_le (show 1 ≤ (∞ : WithTop ℕ∞) by simp)
  obtain ⟨J,hj,mf,mj,hj'⟩ := hG s hs h₂ hn α hα u P Q hd' mp mq hder
  let G := costaWeightedSourceBoundaryGradient H s hs α u
  let f : C(CostaPhysicalHoleBoundary s,ℝ) :=
    ⟨fun p => G p (P p),G.continuous.clm_apply P.continuous⟩
  refine ⟨f,J,?_,hj,(hdiff s hs h₃ α u).clm_apply hd',mf,mj,hj'.trans
    (gradient_size s A ‖u‖ _ _ hs (norm_nonneg _) (by unfold costaScaledHolderSize; positivity)
      (by unfold costaScaledHolderSize; positivity) hbound α hα)⟩
  intro p hp' X β v hv V N
  change G _ (P _) = _
  rw [hp p hp' v hv]

end SteklovLean.Costa
