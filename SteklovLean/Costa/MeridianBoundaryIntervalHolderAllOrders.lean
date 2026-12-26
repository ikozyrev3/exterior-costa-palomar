module

public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
public import Mathlib.Analysis.InnerProductSpace.NormPow
public import SteklovLean.Costa.FlowHeightFlatHolder

/-! Namespaces which are opened below and have no declaration in this slice. -/
namespace CostaChallenge
end CostaChallenge

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open CostaChallenge Complex Set Metric Filter Manifold
open scoped NNReal ENNReal ContDiff Topology Manifold RealInnerProductSpace
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 30000
set_option maxSynthPendingDepth 8

theorem costaGTBoundaryInterval_uniqueDiffOn : UniqueDiffOn ℝ costaGTBoundaryInterval :=
  uniqueDiffOn_Icc (by norm_num)

/-- A smooth map on a compact Hölder image preserves Hölder continuity. -/
theorem costaGTBoundary_localSmooth_holder
    {Y Z : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (α C : ℝ≥0) (hα : 0 < α) (f : ℝ → Y)
    (hf : HolderOnWith C α f costaGTBoundaryInterval) (Φ : Y → Z)
    (hΦ : ∀ z ∈ costaGTBoundaryInterval, ContDiffAt ℝ 1 Φ (f z)) :
    ∃ L : ℝ≥0, HolderOnWith L α (Φ ∘ f) costaGTBoundaryInterval := by
  have hcompact : IsCompact costaGTBoundaryInterval := isCompact_Icc
  have himage : IsCompact (f '' costaGTBoundaryInterval) := hcompact.image_of_continuousOn (hf.continuousOn hα)
  have hloc : LocallyLipschitzOn (f '' costaGTBoundaryInterval) Φ := by
    intro p hp
    obtain ⟨z,hz,rfl⟩ := hp
    obtain ⟨L,U,hU,hLip⟩ := (hΦ z hz).exists_lipschitzOnWith
    exact ⟨L,U,mem_nhdsWithin_of_mem_nhds hU,hLip⟩
  obtain ⟨L,hL⟩ := hloc.exists_lipschitzOnWith_of_compact himage
  exact ⟨L*C,by simpa using hL.holderOnWith.comp hf (by intro z hz; exact ⟨z,hz,rfl⟩)⟩


/-- A Hölder nth within-derivative of the full gradient controls the
(n+1)st within-derivative by bounded uncurrying. -/
theorem costaGTBoundary_nextWithinHolder_of_gradient
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (n : ℕ) (α C : ℝ≥0) (f : ℝ → Y)
    (hD : HolderOnWith C α (iteratedFDerivWithin ℝ n
      (fderivWithin ℝ f costaGTBoundaryInterval) costaGTBoundaryInterval) costaGTBoundaryInterval) :
    ∃ A : ℝ≥0, HolderOnWith A α (iteratedFDerivWithin ℝ (n+1) f costaGTBoundaryInterval)
      costaGTBoundaryInterval := by
  let L := (continuousMultilinearCurryRightEquiv' ℝ n ℝ Y).symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hL : LipschitzOnWith ‖L‖₊ L Set.univ := L.lipschitzWith.lipschitzOnWith
  have hh := hL.holderOnWith.comp hD (by intro z hz; trivial)
  refine ⟨‖L‖₊*C,?_⟩
  intro x hx y hy
  rw [iteratedFDerivWithin_succ_eq_comp_right costaGTBoundaryInterval_uniqueDiffOn hx,
    iteratedFDerivWithin_succ_eq_comp_right costaGTBoundaryInterval_uniqueDiffOn hy]
  simpa [L,Function.comp_def] using hh x hx y hy


/-- Pairing preserves Cⁿ,α jets at any finite order on the closed chart. -/
theorem costaGTBoundary_pair_CnHolder
    {Y Z : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (n : ℕ) (α A B : ℝ≥0) (f : ℝ → Y) (g : ℝ → Z)
    (hf : ContDiffOn ℝ n f costaGTBoundaryInterval)
    (hg : ContDiffOn ℝ n g costaGTBoundaryInterval)
    (hF : HolderOnWith A α (iteratedFDerivWithin ℝ n f costaGTBoundaryInterval) costaGTBoundaryInterval)
    (hG : HolderOnWith B α (iteratedFDerivWithin ℝ n g costaGTBoundaryInterval) costaGTBoundaryInterval) :
    ContDiffOn ℝ n (fun z => (f z,g z)) costaGTBoundaryInterval ∧
    ∃ C : ℝ≥0, HolderOnWith C α (iteratedFDerivWithin ℝ n (fun z => (f z,g z))
      costaGTBoundaryInterval) costaGTBoundaryInterval := by
  let L := (ContinuousMultilinearMap.prodL ℝ (fun _ : Fin n => ℝ) Y Z).toContinuousLinearEquiv.toContinuousLinearMap
  have hpair := costaHolderOnWith_prod costaGTBoundaryInterval α A B
    (iteratedFDerivWithin ℝ n f costaGTBoundaryInterval)
    (iteratedFDerivWithin ℝ n g costaGTBoundaryInterval) hF hG
  have hL : LipschitzOnWith ‖L‖₊ L Set.univ := L.lipschitzWith.lipschitzOnWith
  have hLpair := hL.holderOnWith.comp hpair (by intro z hz; trivial)
  refine ⟨hf.prodMk hg,‖L‖₊*max A B,?_⟩
  intro x hx y hy
  have heq (z : ℝ) (hz : z ∈ costaGTBoundaryInterval) :
      iteratedFDerivWithin ℝ n (fun q => (f q,g q)) costaGTBoundaryInterval z =
        L (iteratedFDerivWithin ℝ n f costaGTBoundaryInterval z,
          iteratedFDerivWithin ℝ n g costaGTBoundaryInterval z) := by
    rw [iteratedFDerivWithin_prodMk (hf z hz) (hg z hz) costaGTBoundaryInterval_uniqueDiffOn hz (by simp)]
    rfl
  rw [heq x hx,heq y hy]
  simpa [L,Function.comp_def] using hLpair x hx y hy


/-- Smooth local composition preserves genuine two-point Cⁿ,α within-jets
on the compact one-sided chart at every finite order. -/
theorem costaGTBoundary_localSmoothComposition_CnHolder
    (n : ℕ) {Y Z : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (α C : ℝ≥0) (hα : 0 < α) (hα1 : α ≤ 1)
    (f : ℝ → Y) (hf : ContDiffOn ℝ n f costaGTBoundaryInterval)
    (hH : HolderOnWith C α (iteratedFDerivWithin ℝ n f costaGTBoundaryInterval)
      costaGTBoundaryInterval)
    (Φ : Y → Z) (hΦ : ∀ z ∈ costaGTBoundaryInterval, ContDiffAt ℝ ∞ Φ (f z)) :
    ContDiffOn ℝ n (Φ ∘ f) costaGTBoundaryInterval ∧
    ∃ A : ℝ≥0, HolderOnWith A α
      (iteratedFDerivWithin ℝ n (Φ ∘ f) costaGTBoundaryInterval) costaGTBoundaryInterval := by
  let S := costaGTBoundaryInterval
  have hu : UniqueDiffOn ℝ S := costaGTBoundaryInterval_uniqueDiffOn
  have hcomp : ContDiffOn ℝ n (Φ ∘ f) S := by
    intro z hz
    exact ((hΦ z hz).of_le (by simp)).comp_contDiffWithinAt z (hf z hz)
  cases n with
  | zero =>
    let E := (continuousMultilinearCurryFin0 ℝ ℝ Y).toContinuousLinearEquiv.toContinuousLinearMap
    have hE : LipschitzOnWith ‖E‖₊ E Set.univ := E.lipschitzWith.lipschitzOnWith
    have hEH := hE.holderOnWith.comp hH (by intro z hz; trivial)
    have hfH : HolderOnWith (‖E‖₊*C) α f S := by
      intro x hx y hy
      simpa [E,Function.comp_def,continuousMultilinearCurryFin0_apply,iteratedFDerivWithin_zero_apply] using hEH x hx y hy
    obtain ⟨B,hB⟩ := costaGTBoundary_localSmooth_holder α (‖E‖₊*C) hα f hfH Φ
      (by intro z hz; exact (hΦ z hz).of_le (by simp))
    let R := (continuousMultilinearCurryFin0 ℝ ℝ Z).symm.toContinuousLinearEquiv.toContinuousLinearMap
    have hR : LipschitzOnWith ‖R‖₊ R Set.univ := R.lipschitzWith.lipschitzOnWith
    have hRH := hR.holderOnWith.comp hB (by intro z hz; trivial)
    refine ⟨hcomp,‖R‖₊*B,?_⟩
    intro x hx y hy
    have heq (z : ℝ) : iteratedFDerivWithin ℝ 0 (Φ ∘ f) S z = R ((Φ ∘ f) z) := by
      apply ContinuousMultilinearMap.ext
      intro v
      simp [R,continuousMultilinearCurryFin0_symm_apply_apply,iteratedFDerivWithin_zero_apply]
    rw [heq x,heq y]
    simpa [R,Function.comp_def] using hRH x hx y hy
  | succ n =>
    let D := fderivWithin ℝ f S
    have hD : ContDiffOn ℝ n D S := by
      intro z hz
      exact (hf z hz).fderivWithin_right hu (by push_cast; simp) hz
    let L := (continuousMultilinearCurryRightEquiv' ℝ n ℝ Y).toContinuousLinearEquiv.toContinuousLinearMap
    have hL : LipschitzOnWith ‖L‖₊ L Set.univ := L.lipschitzWith.lipschitzOnWith
    have hLH := hL.holderOnWith.comp hH (by intro z hz; trivial)
    have hDH : HolderOnWith (‖L‖₊*C) α (iteratedFDerivWithin ℝ n D S) S := by
      intro x hx y hy
      have heq (z : ℝ) (hz : z ∈ S) :
          iteratedFDerivWithin ℝ n D S z = L (iteratedFDerivWithin ℝ (n+1) f S z) := by
        have hh := iteratedFDerivWithin_succ_eq_comp_right (n := n) (f := f) hu hz
        change iteratedFDerivWithin ℝ (n+1) f S z =
          (continuousMultilinearCurryRightEquiv' ℝ n ℝ Y).symm
            (iteratedFDerivWithin ℝ n D S z) at hh
        rw [hh]
        simp [L]
      rw [heq x hx,heq y hy]
      simpa [L,Function.comp_def] using hLH x hx y hy
    have hlow : ContDiffOn ℝ 1 (iteratedFDerivWithin ℝ n f S) S := by
      intro z hz
      exact (hf z hz).iteratedFDerivWithin_right hu (by push_cast; simp [Nat.succ_eq_add_one,add_comm]) hz
    have hcompact : IsCompact S := isCompact_Icc
    have hconv : Convex ℝ S := convex_Icc _ _
    obtain ⟨A,hA⟩ := hlow.exists_lipschitzOnWith one_ne_zero hconv hcompact
    obtain ⟨A',hA'⟩ := HolderOnWith.exists_holderOnWith_of_le ⟨A,hA.holderOnWith⟩ hα1 hcompact.isBounded
    have hfN : ContDiffOn ℝ n f S := hf.of_le (by exact_mod_cast (Nat.le_succ n))
    let J : ℝ → Y × (ℝ →L[ℝ] Y) := fun z => (f z,D z)
    obtain ⟨hJ,CJ,hJH⟩ := costaGTBoundary_pair_CnHolder n α A' (‖L‖₊*C) f D hfN hD hA' hDH
    let Ψ : Y × (ℝ →L[ℝ] Y) → (ℝ →L[ℝ] Z) :=
      fun p => (fderiv ℝ Φ p.1).comp p.2
    have hΨ (z : ℝ) (hz : z ∈ S) : ContDiffAt ℝ ∞ Ψ (J z) := by
      have hΦ' : ContDiffAt ℝ ∞ (fderiv ℝ Φ) (f z) := (hΦ z hz).fderiv_right (m := ∞) (by simp)
      exact (hΦ'.comp (J z) contDiffAt_fst).clm_comp contDiffAt_snd
    obtain ⟨hΨJ,CΨ,hΨJH⟩ := costaGTBoundary_localSmoothComposition_CnHolder n α CJ hα hα1 J hJ hJH Ψ hΨ
    have hgrad (z : ℝ) (hz : z ∈ S) : fderivWithin ℝ (Φ ∘ f) S z = Ψ (J z) := by
      have hfd : HasFDerivWithinAt f (D z) S z := ((hf z hz).differentiableWithinAt (by simp)).hasFDerivWithinAt
      have hh := ((hΦ z hz).differentiableAt (by simp)).hasFDerivAt.comp_hasFDerivWithinAt z hfd
      exact hh.fderivWithin (hu z hz)
    have hgradEq : Set.EqOn (fderivWithin ℝ (Φ ∘ f) S) (Ψ ∘ J) S := fun z hz => hgrad z hz
    have hgradH : HolderOnWith CΨ α (iteratedFDerivWithin ℝ n (fderivWithin ℝ (Φ ∘ f) S) S) S := by
      intro x hx y hy
      rw [iteratedFDerivWithin_congr hgradEq hx n,iteratedFDerivWithin_congr hgradEq hy n]
      exact hΨJH x hx y hy
    obtain ⟨A,hAH⟩ := costaGTBoundary_nextWithinHolder_of_gradient n α CΨ (Φ ∘ f) hgradH
    exact ⟨hcomp,A,by simpa [Nat.succ_eq_add_one] using hAH⟩
termination_by n


/-- A Hölder (n+1)st jet yields a Hölder nth jet of the full within-gradient. -/
theorem costaGTBoundary_gradientWithinHolder_of_next
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (n : ℕ) (α C : ℝ≥0) (f : ℝ → Y)
    (hH : HolderOnWith C α (iteratedFDerivWithin ℝ (n+1) f costaGTBoundaryInterval)
      costaGTBoundaryInterval) :
    ∃ A : ℝ≥0, HolderOnWith A α (iteratedFDerivWithin ℝ n
      (fderivWithin ℝ f costaGTBoundaryInterval) costaGTBoundaryInterval) costaGTBoundaryInterval := by
  let S := costaGTBoundaryInterval
  let D := fderivWithin ℝ f S
  let L := (continuousMultilinearCurryRightEquiv' ℝ n ℝ Y).toContinuousLinearEquiv.toContinuousLinearMap
  have hL : LipschitzOnWith ‖L‖₊ L Set.univ := L.lipschitzWith.lipschitzOnWith
  have hh := hL.holderOnWith.comp hH (by intro z hz; trivial)
  refine ⟨‖L‖₊*C,?_⟩
  intro x hx y hy
  have heq (z : ℝ) (hz : z ∈ S) :
      iteratedFDerivWithin ℝ n D S z = L (iteratedFDerivWithin ℝ (n+1) f S z) := by
    have hz' := iteratedFDerivWithin_succ_eq_comp_right (n := n) (f := f) costaGTBoundaryInterval_uniqueDiffOn hz
    change iteratedFDerivWithin ℝ (n+1) f S z =
      (continuousMultilinearCurryRightEquiv' ℝ n ℝ Y).symm (iteratedFDerivWithin ℝ n D S z) at hz'
    rw [hz']
    simp [L]
  rw [heq x hx,heq y hy]
  simpa [L,Function.comp_def] using hh x hx y hy


/-- One-sixteenth dilation carries a genuine finite-order Hölder within-jet from
 the closed boundary interval to itself. -/
theorem costaGTBoundary_sixteenth_CnHolder
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (n : ℕ) (α C : ℝ≥0) (f : ℝ → Y)
    (hf : ContDiffOn ℝ n f costaGTBoundaryInterval)
    (hH : HolderOnWith C α (iteratedFDerivWithin ℝ n f costaGTBoundaryInterval)
      costaGTBoundaryInterval) :
    let d := (fun x : ℝ => (1/16:ℝ) • x)
    ContDiffOn ℝ n (f ∘ d) costaGTBoundaryInterval ∧
    ∃ A : ℝ≥0, HolderOnWith A α
      (iteratedFDerivWithin ℝ n (f ∘ d) costaGTBoundaryInterval) costaGTBoundaryInterval := by
  intro d
  let S := costaGTBoundaryInterval
  let T := costaGTBoundaryInterval
  let E : ℝ ≃L[ℝ] ℝ := ContinuousLinearEquiv.smulLeft (Units.mk0 (1/16:ℝ) (by norm_num))
  let L : ℝ →L[ℝ] ℝ := E.toContinuousLinearMap
  have hd : d = L := by funext z; simp [d,L,E]
  have hmap : MapsTo d S T := by
    intro x hx
    change x ∈ Icc (-(1/32:ℝ)) (1/32) at hx
    change (1/16:ℝ) * x ∈ Icc (-(1/32:ℝ)) (1/32)
    exact ⟨by linarith [hx.1],by linarith [hx.2]⟩
  have hpre : UniqueDiffOn ℝ (L ⁻¹' T) := E.uniqueDiffOn_preimage_iff.2 costaGTBoundaryInterval_uniqueDiffOn
  have hSpre : S ⊆ L ⁻¹' T := by
    intro z hz
    change L z ∈ T
    rw [← hd]
    exact hmap hz
  have hcomp : ContDiffOn ℝ n (f ∘ L) (L ⁻¹' T) :=
    hf.comp L.contDiff.contDiffOn (fun _ hz => hz)
  have hcompS : ContDiffOn ℝ n (f ∘ d) S := by
    rw [hd]
    exact hcomp.mono hSpre
  let M := ContinuousMultilinearMap.compContinuousLinearMapL (F := Y) (fun _ : Fin n => L)
  have hdist (x y : ℝ) : dist (d x) (d y) ≤ dist x y := by
    change dist ((1/16:ℝ) • x) ((1/16:ℝ) • y) ≤ _
    rw [dist_smul₀]
    norm_num
    nlinarith [dist_nonneg (x := x) (y := y)]
  have hpreH : HolderOnWith C α (fun z => iteratedFDerivWithin ℝ n f T (d z)) S := by
    have hh := costaHolderOnWith_of_dist_bound S α (C:ℝ)
      (fun z => iteratedFDerivWithin ℝ n f T (d z)) (by
        intro x hx y hy
        have hp := Real.rpow_le_rpow dist_nonneg (hdist x y) α.coe_nonneg
        exact (hH.dist_le (hmap hx) (hmap hy)).trans (mul_le_mul_of_nonneg_left hp C.coe_nonneg))
    simpa using hh
  have hM : LipschitzOnWith ‖M‖₊ M Set.univ := M.lipschitzWith.lipschitzOnWith
  have hh := hM.holderOnWith.comp hpreH (by intro z hz; trivial)
  have heq (z : ℝ) (hz : z ∈ S) :
      iteratedFDerivWithin ℝ n (f ∘ d) S z = M (iteratedFDerivWithin ℝ n f T (d z)) := by
    have he := L.iteratedFDerivWithin_comp_right hf costaGTBoundaryInterval_uniqueDiffOn hpre
      (by simpa only [← hd] using hmap hz) (i := n) (by simp)
    have hs := iteratedFDerivWithin_subset hSpre costaGTBoundaryInterval_uniqueDiffOn hpre hcomp hz
    rw [← hd] at he hs
    exact hs.trans he
  refine ⟨hcompS,‖M‖₊*C,?_⟩
  intro x hx y hy
  rw [heq x hx,heq y hy]
  simpa [M,Function.comp_def] using hh x hx y hy


/-- A smooth map has a Hölder within-jet of every finite order on the compact quarter chart. -/
theorem costaGTBoundary_smooth_CnHolder
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (n : ℕ) (α : ℝ≥0) (hα : α ≤ 1) (f : ℝ → Y)
    (hf : ∀ z ∈ costaGTBoundaryInterval, ContDiffAt ℝ ∞ f z) :
    ContDiffOn ℝ n f costaGTBoundaryInterval ∧
    ∃ A : ℝ≥0, HolderOnWith A α (iteratedFDerivWithin ℝ n f costaGTBoundaryInterval)
      costaGTBoundaryInterval := by
  have hcompact : IsCompact costaGTBoundaryInterval := isCompact_Icc
  have hconv : Convex ℝ costaGTBoundaryInterval := convex_Icc _ _
  have hfn : ContDiffOn ℝ n f costaGTBoundaryInterval := by
    intro z hz
    exact ((hf z hz).of_le (by simp)).contDiffWithinAt
  have hder : ContDiffOn ℝ 1 (iteratedFDeriv ℝ n f) costaGTBoundaryInterval := by
    intro z hz
    exact ((hf z hz).iteratedFDeriv_right (i := n) (m := 1) (by simp)).contDiffWithinAt
  obtain ⟨A,hA⟩ := hder.exists_lipschitzOnWith one_ne_zero hconv hcompact
  obtain ⟨A',hA'⟩ := HolderOnWith.exists_holderOnWith_of_le ⟨A,hA.holderOnWith⟩ hα hcompact.isBounded
  refine ⟨hfn,A',?_⟩
  intro x hx y hy
  rw [iteratedFDerivWithin_eq_iteratedFDeriv costaGTBoundaryInterval_uniqueDiffOn
    ((hf x hx).of_le (by simp)) hx,
    iteratedFDerivWithin_eq_iteratedFDeriv costaGTBoundaryInterval_uniqueDiffOn
      ((hf y hy).of_le (by simp)) hy]
  exact hA' x hx y hy


end SteklovLean.Costa
