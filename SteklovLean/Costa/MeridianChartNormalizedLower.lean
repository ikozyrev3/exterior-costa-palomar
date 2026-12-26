module

public import SteklovLean.Costa.FlowHeightCutoffHolder
public import SteklovLean.Costa.FlowHeightLinearization
public import SteklovLean.Costa.MeridianActualChartEllipticity

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open CostaChallenge Complex Set Metric
open scoped NNReal ContDiff RealInnerProductSpace
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 1000000

/-- The chart-acceleration contribution to the physical Hessian, written in
terms of the normalized inverse differential and acceleration. -/
def costaGTNormalizedAccelerationHessian (R : ℂ →L[ℝ] CostaGTPlane)
    (A : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => CostaGTPlane) ℂ)
    (l : ℂ →L[ℝ] ℝ) : ℂ →L[ℝ] ℂ →L[ℝ] ℝ :=
  costaGTFin2HessianCurry (l.compContinuousMultilinearMap
    (A.compContinuousLinearMap (fun _ => R)))

@[simp] theorem costaGTNormalizedAccelerationHessian_apply
    (R : ℂ →L[ℝ] CostaGTPlane)
    (A : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => CostaGTPlane) ℂ)
    (l : ℂ →L[ℝ] ℝ) (x y : ℂ) :
    costaGTNormalizedAccelerationHessian R A l x y = l (A ![R x,R y]) := by
  have hv : (fun i : Fin 2 => R (![x,y] i)) = ![R x,R y] := by
    funext i
    fin_cases i <;> rfl
  simp [costaGTNormalizedAccelerationHessian,ContinuousMultilinearMap.compContinuousLinearMap_apply,
    ContinuousLinearMap.compContinuousMultilinearMap_coe,hv]

/-- Scaling the true physical Hessian with zero chart Hessian exactly
cancels the inverse-chart scales, leaving only normalized acceleration. -/
theorem costaGTNormalizedAccelerationHessian_eq_physical
    (s ρ : ℝ) (hs : s ≠ 0) (E : CostaGTPlane ≃L[ℝ] ℂ)
    (J : CostaGTPlane →L[ℝ] ℝ)
    (A : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => CostaGTPlane) ℂ) :
    (s*ρ^2) • costaGTPhysicalHessianFromJet s E J 0 A =
      -costaGTNormalizedAccelerationHessian ((s*ρ) • E.symm.toContinuousLinearMap)
        (s⁻¹ • A) (costaGTPhysicalGradientFromJet s E J) := by
  ext x y
  simp only [smul_apply,neg_apply,costaGTPhysicalHessianFromJet_apply,
    zero_apply,mul_zero,zero_sub,
    costaGTNormalizedAccelerationHessian_apply,smul_apply,
    smul_apply,ContinuousLinearEquiv.coe_coe]
  have hargs : (![ (s*ρ) • E.symm x, (s*ρ) • E.symm y] : Fin 2 → CostaGTPlane) =
      fun i => (s*ρ) • (![E.symm x,E.symm y] : Fin 2 → CostaGTPlane) i := by
    funext i
    fin_cases i <;> rfl
  rw [hargs,A.map_smul_univ]
  simp only [Fin.prod_const,smul_smul,map_smul,smul_eq_mul]
  field_simp [hs]

/-- Polynomial part of the normalized height operator in independent jets. -/
def costaGTNormalizedHeightFromJets (ρ : ℝ)
    (T : ℂ × ℝ →L[ℝ] Space)
    (H : ℂ × ℝ →L[ℝ] (ℂ × ℝ →L[ℝ] Space))
    (V : Space →L[ℝ] ℂ × ℝ) (l : ℂ →L[ℝ] ℝ)
    (U : ℂ →L[ℝ] ℂ →L[ℝ] ℝ) : ℝ :=
  let w := V (flowCurvatureJet 1 I T H l 0);
  -costaHeightPrincipal T l U + ρ^2 * (w.2 - l w.1)

/-- Input carrier for the scale-free zero-Hessian algebra. -/
abbrev CostaGTNormalizedHeightInputs := ℝ × (ℂ × ℝ →L[ℝ] Space) ×
  (ℂ × ℝ →L[ℝ] (ℂ × ℝ →L[ℝ] Space)) × (Space →L[ℝ] ℂ × ℝ) ×
  (ℂ →L[ℝ] ℝ) × (ℂ →L[ℝ] ℂ →L[ℝ] ℝ)

/-- This expression is smooth in all jets, with no inverse or PDE
hypothesis hidden in the algebraic map. -/
theorem costaGTNormalizedHeightFromJets_contDiff :
    ContDiff ℝ ∞ (fun p : CostaGTNormalizedHeightInputs =>
      costaGTNormalizedHeightFromJets p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2) := by
  let P := CostaGTNormalizedHeightInputs
  have hρ : ContDiff ℝ ∞ (fun p : P => p.1) := contDiff_fst
  have hT : ContDiff ℝ ∞ (fun p : P => p.2.1) := contDiff_snd.fst
  have hH : ContDiff ℝ ∞ (fun p : P => p.2.2.1) := contDiff_snd.snd.fst
  have hV : ContDiff ℝ ∞ (fun p : P => p.2.2.2.1) := contDiff_snd.snd.snd.fst
  have hl : ContDiff ℝ ∞ (fun p : P => p.2.2.2.2.1) := contDiff_snd.snd.snd.snd.fst
  have hU : ContDiff ℝ ∞ (fun p : P => p.2.2.2.2.2) := contDiff_snd.snd.snd.snd.snd
  have ht (v : ℂ) : ContDiff ℝ ∞ (fun p : P => flowJetTangent p.2.2.2.2.1 v) :=
    contDiff_const.prodMk (hl.clm_apply contDiff_const)
  have hd (v : ℂ) : ContDiff ℝ ∞ (fun p : P => p.2.1 (flowJetTangent p.2.2.2.2.1 v)) :=
    hT.clm_apply (ht v)
  have hu (x y : ℂ) : ContDiff ℝ ∞ (fun p : P => p.2.2.2.2.2 x y) :=
    (hU.clm_apply contDiff_const).clm_apply contDiff_const
  have hprincipal : ContDiff ℝ ∞ (fun p : P =>
      costaHeightPrincipal p.2.1 p.2.2.2.2.1 p.2.2.2.2.2) := by
    unfold costaHeightPrincipal
    exact (((((hd I).inner ℝ (hd I)).mul (hu 1 1)).sub
      (((hd 1).inner ℝ (hd I)).mul (hu I 1))).sub
      (((hd 1).inner ℝ (hd I)).mul (hu 1 I))).add
      (((hd 1).inner ℝ (hd 1)).mul (hu I I))
  have hcurv : ContDiff ℝ ∞ (fun p : P =>
      flowCurvatureJet 1 I p.2.1 p.2.2.1 p.2.2.2.2.1 0) := by
    let Z := ((ℂ × ℝ →L[ℝ] Space) × (ℂ × ℝ →L[ℝ] (ℂ × ℝ →L[ℝ] Space))) ×
      ((ℂ →L[ℝ] ℝ) × (ℂ →L[ℝ] ℂ →L[ℝ] ℝ))
    let z : P → Z := fun p => ((p.2.1,p.2.2.1),(p.2.2.2.2.1,0))
    have hz : ContDiff ℝ ∞ z := (hT.prodMk hH).prodMk (hl.prodMk contDiff_const)
    have ho : ContDiff ℝ ∞ (fun q : Z => flowCurvatureJet 1 I q.1.1 q.1.2 q.2.1 q.2.2) :=
      flowCurvatureJet_contDiff (V := Space) (1 : ℂ) I
    have hcomp := ho.comp hz
    simpa [z,Function.comp_def] using hcomp
  have hw : ContDiff ℝ ∞ (fun p : P =>
      p.2.2.2.1 (flowCurvatureJet 1 I p.2.1 p.2.2.1 p.2.2.2.2.1 0)) :=
    hV.clm_apply hcurv
  exact hprincipal.neg.add ((hρ.pow 2).mul (hw.snd.sub (hl.clm_apply hw.fst)))

/-- Uniform Lipschitz control on bounded jet families. -/
theorem costaGTNormalizedHeightFromJets_lipschitz_on_ball (M : ℝ) :
    ∃ L : ℝ≥0, LipschitzOnWith L
      (fun p : CostaGTNormalizedHeightInputs =>
        costaGTNormalizedHeightFromJets p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2)
      (closedBall 0 M) := by
  let P := CostaGTNormalizedHeightInputs
  have h : ContDiffOn ℝ 1 (fun p : P =>
      costaGTNormalizedHeightFromJets p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2)
      (closedBall 0 M) :=
    (costaGTNormalizedHeightFromJets_contDiff.of_le (by simp)).contDiffOn
  let : FiniteDimensional ℝ (ℂ × ℝ →L[ℝ] Space) := inferInstance
  let : FiniteDimensional ℝ (ℂ × ℝ →L[ℝ] (ℂ × ℝ →L[ℝ] Space)) := inferInstance
  let : FiniteDimensional ℝ (Space →L[ℝ] ℂ × ℝ) := inferInstance
  let : FiniteDimensional ℝ (ℂ →L[ℝ] ℝ) := inferInstance
  let : FiniteDimensional ℝ (ℂ →L[ℝ] ℂ →L[ℝ] ℝ) := inferInstance
  let : ProperSpace P := FiniteDimensional.proper ℝ P
  exact h.exists_lipschitzOnWith (by norm_num) (convex_closedBall (0 : P) M)
    (isCompact_closedBall (0 : P) M)

/-- Bounded Hölder input fields yield a Hölder normalized height source,
with the modulus chosen uniformly before the input fields. -/
theorem costaGTNormalizedHeightFromJets_holder_of_inputs
    {X : Type*} [PseudoMetricSpace X] (S : Set X) (α Kρ KT KH KV Kl KU : ℝ≥0) (M : ℝ) :
    ∃ C : ℝ≥0, ∀ (ρ : X → ℝ) (T : X → ℂ × ℝ →L[ℝ] Space)
      (H : X → ℂ × ℝ →L[ℝ] (ℂ × ℝ →L[ℝ] Space))
      (V : X → Space →L[ℝ] ℂ × ℝ) (l : X → ℂ →L[ℝ] ℝ)
      (U : X → ℂ →L[ℝ] ℂ →L[ℝ] ℝ),
      HolderOnWith Kρ α ρ S → HolderOnWith KT α T S → HolderOnWith KH α H S →
      HolderOnWith KV α V S → HolderOnWith Kl α l S → HolderOnWith KU α U S →
      (∀ x ∈ S, ‖ρ x‖ ≤ M ∧ ‖T x‖ ≤ M ∧ ‖H x‖ ≤ M ∧ ‖V x‖ ≤ M ∧
        ‖l x‖ ≤ M ∧ ‖U x‖ ≤ M) →
      HolderOnWith C α (fun x => costaGTNormalizedHeightFromJets (ρ x) (T x) (H x) (V x) (l x) (U x)) S := by
  obtain ⟨L,hL⟩ := costaGTNormalizedHeightFromJets_lipschitz_on_ball M
  refine ⟨L * max Kρ (max KT (max KH (max KV (max Kl KU)))),?_⟩
  intro ρ T H V l U hρ hT hH hV hl hU hb
  let P := fun x => (ρ x,T x,H x,V x,l x,U x)
  have hP : HolderOnWith (max Kρ (max KT (max KH (max KV (max Kl KU))))) α P S :=
    costaHolderOnWith_prod S α Kρ _ ρ (fun x => (T x,H x,V x,l x,U x)) hρ
      (costaHolderOnWith_prod S α KT _ T (fun x => (H x,V x,l x,U x)) hT
        (costaHolderOnWith_prod S α KH _ H (fun x => (V x,l x,U x)) hH
          (costaHolderOnWith_prod S α KV _ V (fun x => (l x,U x)) hV
            (costaHolderOnWith_prod S α Kl KU l U hl hU))))
  have hmaps : MapsTo P S (closedBall 0 M) := by
    intro x hx
    rw [mem_closedBall]
    have hbound := hb x hx
    change dist (ρ x,T x,H x,V x,l x,U x) 0 ≤ M
    simp only [Prod.dist_eq,Prod.fst_zero,Prod.snd_zero]
    rw [dist_zero_right (ρ x),dist_zero_right (T x),dist_zero_right (H x),
      dist_zero_right (V x),dist_zero_right (l x),dist_zero_right (U x)]
    exact max_le hbound.1 (max_le hbound.2.1 (max_le hbound.2.2.1
      (max_le hbound.2.2.2.1 (max_le hbound.2.2.2.2.1 hbound.2.2.2.2.2))))
  have hh := hL.holderOnWith.comp hP hmaps
  simpa [P,Function.comp_def] using hh

/-- Scale-free expression for the zero-chart-Hessian part of the true
height operator. Its arguments are independent fields, not an equation. -/
def costaGTNormalizedZeroHessianSource (ρ : ℝ)
    (R : ℂ →L[ℝ] CostaGTPlane)
    (A : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => CostaGTPlane) ℂ)
    (T : ℂ × ℝ →L[ℝ] Space)
    (H : ℂ × ℝ →L[ℝ] (ℂ × ℝ →L[ℝ] Space))
    (V : Space →L[ℝ] ℂ × ℝ) (l : ℂ →L[ℝ] ℝ) : ℝ :=
  costaGTNormalizedHeightFromJets ρ T H V l (costaGTNormalizedAccelerationHessian R A l)

/-- Exact algebraic normalization of the operator's zero-Hessian term.
No equation of motion, invertibility hypothesis, or geometric conclusion is
assumed; `inverse` is the same total inverse used by the height operator. -/
theorem costaGTNormalizedZeroHessianSource_eq_operator
    (s ρ : ℝ) (hs : s ≠ 0) (E : CostaGTPlane ≃L[ℝ] ℂ)
    (J : CostaGTPlane →L[ℝ] ℝ)
    (A : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => CostaGTPlane) ℂ)
    (F : ℂ × ℝ → Space) (p : ℂ × ℝ) :
    costaGTNormalizedZeroHessianSource ρ ((s*ρ) • E.symm.toContinuousLinearMap)
      (s⁻¹ • A) (fderiv ℝ F p) (s • fderiv ℝ (fderiv ℝ F) p)
      (fderiv ℝ F p).inverse (costaGTPhysicalGradientFromJet s E J) =
        (s*ρ^2) * costaGTChartHeightOperator s E A F p J 0 := by
  let T := fderiv ℝ F p
  let H := fderiv ℝ (fderiv ℝ F) p
  let l := costaGTPhysicalGradientFromJet s E J
  let U := costaGTNormalizedAccelerationHessian ((s*ρ) • E.symm.toContinuousLinearMap) (s⁻¹ • A) l
  let V := costaGTPhysicalHessianFromJet s E J 0 A
  have hV : (s*ρ^2) • V = -U :=
    costaGTNormalizedAccelerationHessian_eq_physical s ρ hs E J A
  have hprincipal : (s*ρ^2) * costaHeightPrincipal T l V = -costaHeightPrincipal T l U := by
    rw [← costaHeightPrincipal_smul T l (s*ρ^2) V,hV]
    simp only [costaHeightPrincipal,neg_apply]
    ring
  have hcurv : flowCurvatureJet 1 I T (s • H) l 0 = s • flowCurvatureJet 1 I T H l 0 := by
    simp only [flowCurvatureJet,flowJetHessian,smul_apply,zero_apply,zero_smul,add_zero]
    module
  have hlower : s * costaHeightLower F p l =
      ((T.inverse (flowCurvatureJet 1 I T (s • H) l 0)).2 -
        l ((T.inverse (flowCurvatureJet 1 I T (s • H) l 0)).1)) := by
    rw [hcurv]
    simp only [map_smul,Prod.smul_snd,Prod.smul_fst,smul_eq_mul]
    change s * ((T.inverse (flowCurvatureJet 1 I T H l 0)).2 -
      l ((T.inverse (flowCurvatureJet 1 I T H l 0)).1)) = _
    ring
  change -costaHeightPrincipal T l U + ρ^2 *
    ((T.inverse (flowCurvatureJet 1 I T (s • H) l 0)).2 -
      l ((T.inverse (flowCurvatureJet 1 I T (s • H) l 0)).1)) =
        (s*ρ^2) * (costaHeightPrincipal T l V + costaHeightLower F p l)
  rw [← hlower]
  nlinarith only [hprincipal]

end SteklovLean.Costa
