module

public import SteklovLean.Costa.ArticleBoundaryMeasureGlue
public import SteklovLean.Costa.SaddleArticleBoundarySquaredLevelHessian

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open Set MeasureTheory
open scoped ContDiff ENNReal
set_option linter.style.haveILetI false

-- The quotient argument of ArticleRobinBoundaryCoverage with a prescribed lift.
theorem circle_of_lift (ε : ℝ) (z : ℝ → ℂ) (hzcont : Continuous z)
    (hfront : ∀ t, costaTorusProjection (z t) ∈ frontier (costaPhysicalHoleDomain ε))
    (hcoordperiod : ∀ t, z (t + 2 * Real.pi) = z t)
    (hcoverage : ∀ q, q ∈ frontier (costaPhysicalHoleDomain ε) →
      ∃ t ∈ Icc 0 (2 * Real.pi), q = costaTorusProjection (z t))
    (hcurveUnique : ∀ s t, costaTorusProjection (z s) = costaTorusProjection (z t) →
      ∃ k : ℤ, s = t + (k : ℝ) * (2 * Real.pi)) :
    ∃ e : AddCircle (2 * Real.pi) ≃ₜ CostaPhysicalHoleBoundary ε,
      ∀ t ∈ Ico 0 (2 * Real.pi), (e (t : AddCircle (2 * Real.pi))).val =
        costaTorusProjection (z t) := by
  let p : ℝ := 2 * Real.pi
  letI : Fact (0 < p) := ⟨by dsimp [p]; positivity⟩
  let γ : ℝ → CostaPhysicalHoleBoundary ε :=
    fun t => ⟨costaTorusProjection (z t), hfront t⟩
  have hγcont : Continuous γ := by
    dsimp [γ]
    exact (isCoveringMap_costaTorusProjection.continuous.comp hzcont).subtype_mk hfront
  have hγperiod : ∀ t : ℝ, γ (t + p) = γ t := by
    intro t
    apply Subtype.ext
    change costaTorusProjection (z (t + p)) = costaTorusProjection (z t)
    rw [hcoordperiod t]
  let F : AddCircle p → CostaPhysicalHoleBoundary ε := AddCircle.liftIco p 0 γ
  have hFcont : Continuous F := by
    dsimp [F]
    apply AddCircle.liftIco_zero_continuous
    · simpa [p] using (hγperiod 0).symm
    · exact hγcont.continuousOn
  have hFsurj : Function.Surjective F := by
    intro q
    obtain ⟨t, ht, hqt⟩ := hcoverage q.val q.property
    by_cases htp : t < p
    · have htIco : t ∈ Ico 0 p := ⟨ht.1, htp⟩
      have htLift : t ∈ Ico 0 (0 + p) := by simpa [p] using htIco
      refine ⟨(t : AddCircle p), ?_⟩
      change AddCircle.liftIco p 0 γ (t : AddCircle p) = q
      rw [AddCircle.liftIco_coe_apply (a := 0) (x := t) htLift]
      apply Subtype.ext
      change costaTorusProjection (z t) = q.val
      exact hqt.symm
    · have htpEq : t = p := le_antisymm ht.2 (le_of_not_gt htp)
      have hγperiod0 : γ 0 = γ p := by
        simpa [p] using (hγperiod 0).symm
      have hqγ : q = γ p := by
        apply Subtype.ext
        simpa [γ, htpEq] using hqt
      refine ⟨0, ?_⟩
      have hFzero : F (0 : AddCircle p) = γ 0 := by
        change AddCircle.liftIco p 0 γ (0 : AddCircle p) = γ 0
        have hp : 0 < p := Fact.out
        exact AddCircle.liftIco_coe_apply (a := 0) (x := 0) (by
          change 0 ∈ Ico 0 (0 + p)
          exact ⟨le_rfl, by simpa using hp⟩)
      calc
        F (0 : AddCircle p) = γ 0 := hFzero
        _ = γ p := hγperiod0
        _ = q := hqγ.symm
  have hFinj : Function.Injective F := by
    intro a b hab
    let x : ℝ := (AddCircle.equivIco p 0 a).val
    let y : ℝ := (AddCircle.equivIco p 0 b).val
    have hx : x ∈ Ico 0 (0 + p) := (AddCircle.equivIco p 0 a).property
    have hy : y ∈ Ico 0 (0 + p) := (AddCircle.equivIco p 0 b).property
    have hcoeA : (x : AddCircle p) = a := AddCircle.coe_equivIco
    have hcoeB : (y : AddCircle p) = b := AddCircle.coe_equivIco
    have hFx : F (x : AddCircle p) = γ x := by
      change AddCircle.liftIco p 0 γ (x : AddCircle p) = γ x
      exact AddCircle.liftIco_coe_apply (a := 0) (x := x) hx
    have hFy : F (y : AddCircle p) = γ y := by
      change AddCircle.liftIco p 0 γ (y : AddCircle p) = γ y
      exact AddCircle.liftIco_coe_apply (a := 0) (x := y) hy
    have hγxy : γ x = γ y := by
      have hrep : F (x : AddCircle p) = F (y : AddCircle p) := by
        calc
          F (x : AddCircle p) = F a := congrArg F hcoeA
          _ = F b := hab
          _ = F (y : AddCircle p) := congrArg F hcoeB.symm
      exact hFx.symm.trans hrep |>.trans hFy
    have hproj : costaTorusProjection (z x) = costaTorusProjection (z y) := by
      simpa [γ] using congrArg Subtype.val hγxy
    obtain ⟨k, hshift⟩ := hcurveUnique x y hproj
    have hshiftP : x = y + (k : ℝ) * p := by simpa [p] using hshift
    have hperiodZero : (((k : ℝ) * p : ℝ) : AddCircle p) = 0 := by
      rw [← zsmul_eq_mul, AddCircle.coe_zsmul, AddCircle.coe_period, zsmul_zero]
    have hquot : (x : AddCircle p) = (y : AddCircle p) := by
      calc
        (x : AddCircle p) = ((y + (k : ℝ) * p : ℝ) : AddCircle p) :=
          congrArg (fun r : ℝ => (r : AddCircle p)) hshiftP
        _ = (y : AddCircle p) + (((k : ℝ) * p : ℝ) : AddCircle p) :=
          AddCircle.coe_add p y ((k : ℝ) * p)
        _ = (y : AddCircle p) := by rw [hperiodZero, add_zero]
    have hxy : x = y := (AddCircle.coe_eq_coe_iff_of_mem_Ico hx hy).mp hquot
    calc
      a = (x : AddCircle p) := hcoeA.symm
      _ = (y : AddCircle p) := congrArg (fun r : ℝ => (r : AddCircle p)) hxy
      _ = b := hcoeB
  have hFhomeo : IsHomeomorph F :=
    (isHomeomorph_iff_continuous_bijective).2 ⟨hFcont, ⟨hFinj, hFsurj⟩⟩
  refine ⟨hFhomeo.homeomorph, ?_⟩
  intro t ht
  have htLift : t ∈ Ico 0 (0 + p) := by simpa [p] using ht
  rw [IsHomeomorph.homeomorph_apply]
  change (AddCircle.liftIco p 0 γ (t : AddCircle p)).val = _
  rw [AddCircle.liftIco_coe_apply (a := 0) (x := t) htLift]

theorem costaArticleBoundary_mass_le (H : HoffmanMeeks1985CostaEmbeddedness) :
    ∃ δ > 0, ∀ s (hs : 0 < s), s < δ → ∀ ha : s < costaBoundaryAtlasRadius H,
      costaPhysicalHoleBoundaryRiemannianMeasure H s hs ha univ ≤
        ENNReal.ofReal (4 * s) := by
  obtain ⟨a,ha',hg⟩ := costaPhysicalHoleBoundary_global_article_curve_eq_implies_period H
  obtain ⟨b,hb,hc⟩ := saddleRescaledSphereLevel_global_article_boundary_chart_size_control
  obtain ⟨c,hc',hr⟩ := saddleRescaledSphereLevel_existsUnique_radial_root
  refine ⟨min a (min b c),lt_min ha' (lt_min hb hc'),?_⟩
  intro s hs hd ha
  obtain ⟨h1,h2,h3⟩ := (show s < a ∧ s < b ∧ s < c by simpa using hd)
  obtain ⟨r,_,_,hl,hcoord,hper,_,hf,hcov,_,hu⟩ := hg s hs h1
  obtain ⟨r',_,_,hl',hsize,_⟩ := hc s hs h2 1 (by simp)
  have he : r = r' := by
    funext t
    obtain ⟨_,_,hx⟩ := hr s hs h3 _ (saddleUnitCircleDirection_norm (y := 1) (by simp) t)
    exact (hx _ (hl t)).trans (hx _ (hl' t)).symm
  subst r'
  let z := fun t => omega + ((s / Real.pi : ℝ) : ℂ) *
    saddleRescaledBoundaryArticleCoordinate s r 1 t
  have hz : ContDiff ℝ ∞ z := contDiff_const.add (contDiff_const.mul hcoord)
  obtain ⟨e,heval⟩ := circle_of_lift s z hz.continuous hf
    (fun t => by dsimp [z]; rw [hper]) hcov hu
  rw [← costaPhysicalHoleBoundaryArticleArclengthMeasure_eq_rie H s hs ha z hz hf e heval,
    costaPhysicalHoleBoundaryArticleArclengthMeasure_mass s e z hz]
  calc
    _ ≤ ∫⁻ _ in Ioc 0 (2 * Real.pi), ENNReal.ofReal (s / Real.pi * 2) ∂volume := by
      apply lintegral_mono
      intro t
      apply ENNReal.ofReal_le_ofReal
      dsimp [z]
      rw [deriv_const_add,deriv_const_mul_field,norm_mul,Complex.norm_real,Real.norm_eq_abs,
        abs_of_pos (div_pos hs Real.pi_pos)]
      exact mul_le_mul_of_nonneg_left (hsize t).2.1 (div_pos hs Real.pi_pos).le
    _ = _ := by
      rw [setLIntegral_const,Real.volume_Ioc,sub_zero,← ENNReal.ofReal_mul (by positivity)]
      congr 1
      field_simp
      ring

theorem costaBoundary_toLp_norm_bound
    {X : Type} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] (s : ℝ) (hs : 0 < s)
    (hmass : μ univ ≤ ENNReal.ofReal (4 * s)) (f : C(X,ℝ)) :
    ‖ContinuousMap.toLp 2 μ ℝ f‖ ≤ Real.sqrt (4*s) * ‖f‖ := by
  have hμ : μ.real univ ≤ 4*s :=
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top hmass).trans
      (ENNReal.toReal_ofReal (by positivity)).le
  apply le_of_sq_le_sq _ (by positivity)
  rw [← real_inner_self_eq_norm_sq,ContinuousMap.inner_toLp,mul_pow,
    Real.sq_sqrt (by positivity)]
  simp only [conj_trivial]
  calc
    _ ≤ ∫ _ : X, ‖f‖ ^ 2 ∂μ := by
      apply integral_mono ((f.continuous.mul f.continuous).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)) (integrable_const _)
      intro q
      rw [← sq]
      exact sq_le_sq.mpr (show |f q| ≤ |‖f‖| by
        rw [abs_of_nonneg (norm_nonneg _),← Real.norm_eq_abs]
        exact f.norm_coe_le_norm q)
    _ ≤ _ := by
      rw [integral_const,smul_eq_mul]
      exact mul_le_mul_of_nonneg_right hμ (sq_nonneg _)

end SteklovLean.Costa
