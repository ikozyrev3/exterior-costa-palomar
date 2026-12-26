module

public import SteklovLean.Costa.MeridianBoundaryHolderBase

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open CostaChallenge Complex Set Metric Filter Manifold
open scoped NNReal ENNReal ContDiff Topology Manifold RealInnerProductSpace
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 30000
set_option maxSynthPendingDepth 8

/-- Pairing preserves Cⁿ,α jets at any finite order on the closed chart. -/
theorem costaGTQuarter_pair_CnHolder
    {Y Z : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (n : ℕ) (α A B : ℝ≥0) (f : CostaGTPlane → Y) (g : CostaGTPlane → Z)
    (hf : ContDiffOn ℝ n f costaGTQuarterHalfSquare)
    (hg : ContDiffOn ℝ n g costaGTQuarterHalfSquare)
    (hF : HolderOnWith A α (iteratedFDerivWithin ℝ n f costaGTQuarterHalfSquare) costaGTQuarterHalfSquare)
    (hG : HolderOnWith B α (iteratedFDerivWithin ℝ n g costaGTQuarterHalfSquare) costaGTQuarterHalfSquare) :
    ContDiffOn ℝ n (fun z => (f z,g z)) costaGTQuarterHalfSquare ∧
    ∃ C : ℝ≥0, HolderOnWith C α (iteratedFDerivWithin ℝ n (fun z => (f z,g z))
      costaGTQuarterHalfSquare) costaGTQuarterHalfSquare := by
  let L := (ContinuousMultilinearMap.prodL ℝ (fun _ : Fin n => CostaGTPlane) Y Z).toContinuousLinearEquiv.toContinuousLinearMap
  have hpair := costaHolderOnWith_prod costaGTQuarterHalfSquare α A B
    (iteratedFDerivWithin ℝ n f costaGTQuarterHalfSquare)
    (iteratedFDerivWithin ℝ n g costaGTQuarterHalfSquare) hF hG
  have hL : LipschitzOnWith ‖L‖₊ L Set.univ := L.lipschitzWith.lipschitzOnWith
  have hLpair := hL.holderOnWith.comp hpair (by intro z hz; trivial)
  refine ⟨hf.prodMk hg,‖L‖₊*max A B,?_⟩
  intro x hx y hy
  have heq (z : CostaGTPlane) (hz : z ∈ costaGTQuarterHalfSquare) :
      iteratedFDerivWithin ℝ n (fun q => (f q,g q)) costaGTQuarterHalfSquare z =
        L (iteratedFDerivWithin ℝ n f costaGTQuarterHalfSquare z,
          iteratedFDerivWithin ℝ n g costaGTQuarterHalfSquare z) := by
    rw [iteratedFDerivWithin_prodMk (hf z hz) (hg z hz) costaGTQuarter_uniqueDiffOn hz (by simp)]
    rfl
  rw [heq x hx,heq y hy]
  simpa [L,Function.comp_def] using hLpair x hx y hy


/-- Smooth local composition preserves genuine two-point Cⁿ,α within-jets
on the compact one-sided chart at every finite order. -/
theorem costaGTQuarter_localSmoothComposition_CnHolder
    (n : ℕ) {Y Z : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (α C : ℝ≥0) (hα : 0 < α) (hα1 : α ≤ 1)
    (f : CostaGTPlane → Y) (hf : ContDiffOn ℝ n f costaGTQuarterHalfSquare)
    (hH : HolderOnWith C α (iteratedFDerivWithin ℝ n f costaGTQuarterHalfSquare)
      costaGTQuarterHalfSquare)
    (Φ : Y → Z) (hΦ : ∀ z ∈ costaGTQuarterHalfSquare, ContDiffAt ℝ ∞ Φ (f z)) :
    ContDiffOn ℝ n (Φ ∘ f) costaGTQuarterHalfSquare ∧
    ∃ A : ℝ≥0, HolderOnWith A α
      (iteratedFDerivWithin ℝ n (Φ ∘ f) costaGTQuarterHalfSquare) costaGTQuarterHalfSquare := by
  let S := costaGTQuarterHalfSquare
  have hu : UniqueDiffOn ℝ S := costaGTQuarter_uniqueDiffOn
  have hcomp : ContDiffOn ℝ n (Φ ∘ f) S := by
    intro z hz
    exact ((hΦ z hz).of_le (by simp)).comp_contDiffWithinAt z (hf z hz)
  cases n with
  | zero =>
    let E := (continuousMultilinearCurryFin0 ℝ CostaGTPlane Y).toContinuousLinearEquiv.toContinuousLinearMap
    have hE : LipschitzOnWith ‖E‖₊ E Set.univ := E.lipschitzWith.lipschitzOnWith
    have hEH := hE.holderOnWith.comp hH (by intro z hz; trivial)
    have hfH : HolderOnWith (‖E‖₊*C) α f S := by
      intro x hx y hy
      simpa [E,Function.comp_def,continuousMultilinearCurryFin0_apply,iteratedFDerivWithin_zero_apply] using hEH x hx y hy
    obtain ⟨B,hB⟩ := costaGTQuarter_localSmooth_holder α (‖E‖₊*C) hα f hfH Φ
      (by intro z hz; exact (hΦ z hz).of_le (by simp))
    let R := (continuousMultilinearCurryFin0 ℝ CostaGTPlane Z).symm.toContinuousLinearEquiv.toContinuousLinearMap
    have hR : LipschitzOnWith ‖R‖₊ R Set.univ := R.lipschitzWith.lipschitzOnWith
    have hRH := hR.holderOnWith.comp hB (by intro z hz; trivial)
    refine ⟨hcomp,‖R‖₊*B,?_⟩
    intro x hx y hy
    have heq (z : CostaGTPlane) : iteratedFDerivWithin ℝ 0 (Φ ∘ f) S z = R ((Φ ∘ f) z) := by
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
    let L := (continuousMultilinearCurryRightEquiv' ℝ n CostaGTPlane Y).toContinuousLinearEquiv.toContinuousLinearMap
    have hL : LipschitzOnWith ‖L‖₊ L Set.univ := L.lipschitzWith.lipschitzOnWith
    have hLH := hL.holderOnWith.comp hH (by intro z hz; trivial)
    have hDH : HolderOnWith (‖L‖₊*C) α (iteratedFDerivWithin ℝ n D S) S := by
      intro x hx y hy
      have heq (z : CostaGTPlane) (hz : z ∈ S) :
          iteratedFDerivWithin ℝ n D S z = L (iteratedFDerivWithin ℝ (n+1) f S z) := by
        have hh := iteratedFDerivWithin_succ_eq_comp_right (n := n) (f := f) hu hz
        change iteratedFDerivWithin ℝ (n+1) f S z =
          (continuousMultilinearCurryRightEquiv' ℝ n CostaGTPlane Y).symm
            (iteratedFDerivWithin ℝ n D S z) at hh
        rw [hh]
        simp [L]
      rw [heq x hx,heq y hy]
      simpa [L,Function.comp_def] using hLH x hx y hy
    have hlow : ContDiffOn ℝ 1 (iteratedFDerivWithin ℝ n f S) S := by
      intro z hz
      exact (hf z hz).iteratedFDerivWithin_right hu (by push_cast; simp [Nat.succ_eq_add_one,add_comm]) hz
    have hcompact : IsCompact S := isCompact_Icc.prod isCompact_Icc
    have hconv : Convex ℝ S := (convex_Icc _ _).prod (convex_Icc _ _)
    obtain ⟨A,hA⟩ := hlow.exists_lipschitzOnWith one_ne_zero hconv hcompact
    obtain ⟨A',hA'⟩ := HolderOnWith.exists_holderOnWith_of_le ⟨A,hA.holderOnWith⟩ hα1 hcompact.isBounded
    have hfN : ContDiffOn ℝ n f S := hf.of_le (by exact_mod_cast (Nat.le_succ n))
    let J : CostaGTPlane → Y × (CostaGTPlane →L[ℝ] Y) := fun z => (f z,D z)
    obtain ⟨hJ,CJ,hJH⟩ := costaGTQuarter_pair_CnHolder n α A' (‖L‖₊*C) f D hfN hD hA' hDH
    let Ψ : Y × (CostaGTPlane →L[ℝ] Y) → (CostaGTPlane →L[ℝ] Z) :=
      fun p => (fderiv ℝ Φ p.1).comp p.2
    have hΨ (z : CostaGTPlane) (hz : z ∈ S) : ContDiffAt ℝ ∞ Ψ (J z) := by
      have hΦ' : ContDiffAt ℝ ∞ (fderiv ℝ Φ) (f z) := (hΦ z hz).fderiv_right (m := ∞) (by simp)
      exact (hΦ'.comp (J z) contDiffAt_fst).clm_comp contDiffAt_snd
    obtain ⟨hΨJ,CΨ,hΨJH⟩ := costaGTQuarter_localSmoothComposition_CnHolder n α CJ hα hα1 J hJ hJH Ψ hΨ
    have hgrad (z : CostaGTPlane) (hz : z ∈ S) : fderivWithin ℝ (Φ ∘ f) S z = Ψ (J z) := by
      have hfd : HasFDerivWithinAt f (D z) S z := ((hf z hz).differentiableWithinAt (by simp)).hasFDerivWithinAt
      have hh := ((hΦ z hz).differentiableAt (by simp)).hasFDerivAt.comp_hasFDerivWithinAt z hfd
      exact hh.fderivWithin (hu z hz)
    have hgradEq : Set.EqOn (fderivWithin ℝ (Φ ∘ f) S) (Ψ ∘ J) S := fun z hz => hgrad z hz
    have hgradH : HolderOnWith CΨ α (iteratedFDerivWithin ℝ n (fderivWithin ℝ (Φ ∘ f) S) S) S := by
      intro x hx y hy
      rw [iteratedFDerivWithin_congr hgradEq hx n,iteratedFDerivWithin_congr hgradEq hy n]
      exact hΨJH x hx y hy
    obtain ⟨A,hAH⟩ := costaGTQuarter_nextWithinHolder_of_gradient n α CΨ (Φ ∘ f) hgradH
    exact ⟨hcomp,A,by simpa [Nat.succ_eq_add_one] using hAH⟩
termination_by n

/-- A Hölder (n+1)st jet yields a Hölder nth jet of the full within-gradient. -/
theorem costaGTQuarter_gradientWithinHolder_of_next
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (n : ℕ) (α C : ℝ≥0) (f : CostaGTPlane → Y)
    (hH : HolderOnWith C α (iteratedFDerivWithin ℝ (n+1) f costaGTQuarterHalfSquare)
      costaGTQuarterHalfSquare) :
    ∃ A : ℝ≥0, HolderOnWith A α (iteratedFDerivWithin ℝ n
      (fderivWithin ℝ f costaGTQuarterHalfSquare) costaGTQuarterHalfSquare) costaGTQuarterHalfSquare := by
  let S := costaGTQuarterHalfSquare
  let D := fderivWithin ℝ f S
  let L := (continuousMultilinearCurryRightEquiv' ℝ n CostaGTPlane Y).toContinuousLinearEquiv.toContinuousLinearMap
  have hL : LipschitzOnWith ‖L‖₊ L Set.univ := L.lipschitzWith.lipschitzOnWith
  have hh := hL.holderOnWith.comp hH (by intro z hz; trivial)
  refine ⟨‖L‖₊*C,?_⟩
  intro x hx y hy
  have heq (z : CostaGTPlane) (hz : z ∈ S) :
      iteratedFDerivWithin ℝ n D S z = L (iteratedFDerivWithin ℝ (n+1) f S z) := by
    have hz' := iteratedFDerivWithin_succ_eq_comp_right (n := n) (f := f) costaGTQuarter_uniqueDiffOn hz
    change iteratedFDerivWithin ℝ (n+1) f S z =
      (continuousMultilinearCurryRightEquiv' ℝ n CostaGTPlane Y).symm (iteratedFDerivWithin ℝ n D S z) at hz'
    rw [hz']
    simp [L]
  rw [heq x hx,heq y hy]
  simpa [L,Function.comp_def] using hh x hx y hy

end SteklovLean.Costa
