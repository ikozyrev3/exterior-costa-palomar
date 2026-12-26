module

public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.Conformal.InnerProduct
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.ContDiff.WithLp
public import Mathlib.Analysis.Calculus.FDeriv.Norm
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Mathlib.Analysis.Complex.Harmonic.Analytic
public import Mathlib.Analysis.Convex.Measure
public import Mathlib.Analysis.Distribution.Sobolev
public import Mathlib.Analysis.Meromorphic.TrailingCoefficient
public import Mathlib.Analysis.Normed.Lp.SmoothApprox
public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.Geometry.Manifold.IntegralCurve.UniformTime
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.DistLEIntegral
public import Mathlib.MeasureTheory.SpecificCodomains.Pi
public import SteklovLean.Costa.CappedDisk
public import SteklovLean.Costa.PhysicalHoleCone

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open Set Topology CostaChallenge CostaChallenge.MarkedCompactificationData
set_option maxHeartbeats 1000000

lemma costaConePoint_eq_smul {z w : ℂ} (hz : ‖z‖ < 1/4) (hw : ‖w‖ < 1/4)
    {t u : unitInterval} (he : costaConePoint z t.val = costaConePoint w u.val) :
    t.val • z = u.val • w := by
  have hb (x : ℂ) (a : unitInterval) : ‖a.val • x‖ ≤ ‖x‖ := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg a.property.1]
    exact mul_le_of_le_one_left (norm_nonneg _) a.property.2
  exact costaConePoint_inj ((hb z t).trans_lt hz) ((hb w u).trans_lt hw) he

lemma costaConePoint_radius_le {s : ℝ} {z w : ℂ}
    (hw : ∀ t ∈ Ico (0:ℝ) 1, costaConePoint w t ∉ costaPhysicalHoleDomain s)
    (hz : costaTorusProjection (omega + z) ∈ costaPhysicalHoleDomain s)
    {t u : unitInterval} (he : t.val • z = u.val • w) : t.val ≤ u.val := by
  by_contra! h
  have ht := u.property.1.trans_lt h
  have hzw : (u.val / t.val) • w = z := by
    rw [div_eq_inv_mul,mul_smul,← he,inv_smul_smul₀ ht.ne']
  apply hw (u.val / t.val) ⟨div_nonneg u.property.1 ht.le,(div_lt_one ht).mpr h⟩
  rwa [costaConePoint,hzw]

/-- Capping the actual physical domain recovers the square torus, for any
parametrization of its frontier by a single embedded circle. -/
theorem costaPhysicalHole_capped_torus (H : HoffmanMeeks1985CostaEmbeddedness) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ s : ℝ, 0 < s → s < δ →
      ∀ [ConnectedSpace (CostaPhysicalHoleCarrier s)]
        (D : MarkedCompactificationData (CostaPhysicalHoleCarrier s) 3 1),
        D.boundary = {p | p.val ∈ frontier (costaPhysicalHoleDomain s)} →
        Nonempty (CappedSpace D ≃ₜ CostaParameterTorus) := by
  obtain ⟨δ,hδ,h⟩ := costaPhysicalHole_segments H
  refine ⟨δ,hδ,?_⟩
  intro s hs he inst D hD
  obtain ⟨hfront,hfill⟩ := h s hs he
  let b := fun w => (D.boundaryParam 0 w).val
  have hb (w) : b w ∈ frontier (costaPhysicalHoleDomain s) := by
    change D.boundaryParam 0 w ∈ {p | p.val ∈ frontier (costaPhysicalHoleDomain s)}
    rw [← hD,D.boundary_eq]
    exact mem_iUnion.mpr ⟨0,w,rfl⟩
  choose z hz hp hout using fun w => hfront (b w) (hb w)
  have hcont : Continuous z := by
    let l : CostaCapCircle → Metric.ball omega (1/4) :=
      fun w => ⟨omega + z w,by simpa [Metric.mem_ball,dist_eq_norm] using hz w⟩
    have hl : Continuous l := by
      apply (isometry_costaTorusProjection_quarter_ball omega).isEmbedding.isInducing.continuous_iff.mpr
      change Continuous (fun w => costaTorusProjection (omega + z w))
      simp_rw [hp]
      exact continuous_subtype_val.comp (D.boundaryParam_continuous 0)
    have hl' : Continuous (fun w => omega + z w) := continuous_subtype_val.comp hl
    simpa [Pi.sub_def] using hl'.sub (continuous_const (y := omega))
  let g : unitInterval × CostaCapCircle → CostaParameterTorus :=
    fun p => costaConePoint (z p.2) p.1.val
  have hg : Continuous g := isCoveringMap_costaTorusProjection.continuous.comp
    (continuous_const.add ((continuous_subtype_val.comp continuous_fst).smul (hcont.comp continuous_snd)))
  obtain ⟨f,hf,hpolar⟩ := costaCapPolar_descend g hg (by intros; simp [g,costaConePoint])
  refine costaCappedSpace_homeomorph D Subtype.val f continuous_subtype_val hf
    Subtype.val_injective ?_ ?_ ?_ ?_
  · intro x y
    obtain ⟨⟨t,w⟩,rfl⟩ := costaCapPolar_surjective x
    obtain ⟨⟨u,v⟩,rfl⟩ := costaCapPolar_surjective y
    rw [hpolar,hpolar]
    intro heq
    have htv := costaConePoint_eq_smul (hz w) (hz v) (t := t) (u := u) heq
    have hmem (a) : costaTorusProjection (omega + z a) ∈ costaPhysicalHoleDomain s :=
      hp a ▸ (D.boundaryParam 0 a).property
    have htu : t = u := Subtype.ext (le_antisymm
      (costaConePoint_radius_le (hout v) (hmem w) htv)
      (costaConePoint_radius_le (hout w) (hmem v) htv.symm))
    subst u
    by_cases ht : t.val = 0
    · exact Subtype.ext (by simp [costaCapPolar,ht])
    have hzw := congrArg (fun x : ℂ => t.val⁻¹ • x) htv
    simp only [inv_smul_smul₀ ht] at hzw
    have he' : b w = b v := by rw [← hp,← hp,hzw]
    rw [D.boundaryParam_injective 0 (Subtype.ext he')]
  · intro w
    rw [← costaCapPolar_one,hpolar]
    change b w = costaTorusProjection (omega + (1:ℝ) • z w)
    rw [one_smul,hp]
  · intro x y
    obtain ⟨⟨t,w⟩,rfl⟩ := costaCapPolar_surjective y
    rw [hpolar]
    intro hxy
    rcases t.property.2.eq_or_lt with ht | ht
    · exact ⟨w,by rw [show t = 1 from Subtype.ext ht,costaCapPolar_one]⟩
    · change x.val = costaConePoint (z w) t.val at hxy
      exact (hout w t.val ⟨t.property.1,ht⟩ (hxy ▸ x.property)).elim
  · intro q
    by_cases hq : q ∈ costaPhysicalHoleDomain s
    · exact Or.inl ⟨⟨q,hq⟩,rfl⟩
    obtain ⟨a,ha,haf,t,ht,rfl⟩ := hfill q hq
    have ham := haf.1
    rw [(costaPhysicalHoleDomain_isClosed s).closure_eq] at ham
    let p : CostaPhysicalHoleCarrier s := ⟨_,ham⟩
    have hpb : p ∈ D.boundary := by rw [hD]; exact haf
    rw [D.boundary_eq] at hpb
    obtain ⟨i,w,hw⟩ := mem_iUnion.mp hpb
    rw [Subsingleton.elim i 0] at hw
    have ha' := costaConePoint_inj (hz w) ha ((hp w).trans (congrArg Subtype.val hw))
    refine Or.inr ⟨costaCapPolar (⟨t,ht.1,ht.2.le⟩,w),?_⟩
    rw [hpolar]
    change costaConePoint (z w) t = _
    rw [ha']

end SteklovLean.Costa
