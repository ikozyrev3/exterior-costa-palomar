module

public import SteklovLean.Costa.MeridianBoundaryEllipticAllOrders
public import SteklovLean.Costa.MeridianBoundaryHolderAllOrders

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open CostaChallenge Complex Set Metric Filter Manifold
open scoped NNReal ENNReal ContDiff Topology Manifold RealInnerProductSpace
set_option maxHeartbeats 9000000
set_option synthInstance.maxHeartbeats 30000
set_option maxSynthPendingDepth 8

/-- At every finite order, the actual non-degenerate closed-chart elliptic
equation preserves two-point Hölder control while recovering the missing
normal derivative from the tangential jet. -/
theorem costaGTQuarter_gainOrderHolder_of_tangential_and_elliptic
    (k : ℕ) (α Cg Ca Cb Cc Cs : ℝ≥0) (hα : 0 < α) (hα1 : α ≤ 1)
    (f a b c s : CostaGTPlane → ℝ)
    (hf : ContDiffOn ℝ (k+2 : ℕ) f costaGTQuarterHalfSquare)
    (hg : ContDiffOn ℝ (k+2 : ℕ) (fun z => fderivWithin ℝ f costaGTQuarterHalfSquare z (1,0)) costaGTQuarterHalfSquare)
    (hgH : HolderOnWith Cg α (iteratedFDerivWithin ℝ (k+2)
      (fun z => fderivWithin ℝ f costaGTQuarterHalfSquare z (1,0)) costaGTQuarterHalfSquare) costaGTQuarterHalfSquare)
    (ha : ContDiffOn ℝ (k+1 : ℕ) a costaGTQuarterHalfSquare)
    (hb : ContDiffOn ℝ (k+1 : ℕ) b costaGTQuarterHalfSquare)
    (hc : ContDiffOn ℝ (k+1 : ℕ) c costaGTQuarterHalfSquare)
    (hs : ContDiffOn ℝ (k+1 : ℕ) s costaGTQuarterHalfSquare)
    (haH : HolderOnWith Ca α (iteratedFDerivWithin ℝ (k+1) a costaGTQuarterHalfSquare) costaGTQuarterHalfSquare)
    (hbH : HolderOnWith Cb α (iteratedFDerivWithin ℝ (k+1) b costaGTQuarterHalfSquare) costaGTQuarterHalfSquare)
    (hcH : HolderOnWith Cc α (iteratedFDerivWithin ℝ (k+1) c costaGTQuarterHalfSquare) costaGTQuarterHalfSquare)
    (hsH : HolderOnWith Cs α (iteratedFDerivWithin ℝ (k+1) s costaGTQuarterHalfSquare) costaGTQuarterHalfSquare)
    (hnz : ∀ z ∈ costaGTQuarterHalfSquare, c z ≠ 0)
    (heq : ∀ z ∈ costaGTQuarterHalfSquare,
      let D := fderivWithin ℝ (fderivWithin ℝ f costaGTQuarterHalfSquare) costaGTQuarterHalfSquare z
      a z * D (1,0) (1,0) + b z * (D (1,0) (0,1) + D (0,1) (1,0)) +
        c z * D (0,1) (0,1) = s z) :
    ContDiffOn ℝ (k+3 : ℕ) f costaGTQuarterHalfSquare ∧
    ∃ C : ℝ≥0, HolderOnWith C α (iteratedFDerivWithin ℝ (k+3) f costaGTQuarterHalfSquare)
      costaGTQuarterHalfSquare := by
  let S := costaGTQuarterHalfSquare
  let D := fderivWithin ℝ f S
  let g := fun z => D z (1,0)
  let n := fun z => D z (0,1)
  let E1 : (CostaGTPlane →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (1,0)
  let E2 : (CostaGTPlane →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (0,1)
  have hu := costaGTQuarter_uniqueDiffOn
  have hD : ContDiffOn ℝ (k+1 : ℕ) D S := by
    intro z hz
    exact (hf z hz).fderivWithin_right hu (by exact_mod_cast (show k+1+1 ≤ k+2 by omega)) hz
  have hG : ContDiffOn ℝ (k+1 : ℕ) (fderivWithin ℝ g S) S := by
    intro z hz
    exact (hg z hz).fderivWithin_right hu (by exact_mod_cast (show k+1+1 ≤ k+2 by omega)) hz
  have hclosure : closure (interior S) = S := by
    dsimp [S]
    unfold costaGTQuarterHalfSquare
    rw [interior_prod_eq,closure_prod_eq,
      closure_interior_Icc (by norm_num : (-(1/128:ℝ)) ≠ (1/128:ℝ)),
      closure_interior_Icc (by norm_num : (-(1/128:ℝ)) ≠ (0:ℝ))]
  have hgder (z : CostaGTPlane) (hz : z ∈ S) :
      fderivWithin ℝ g S z = E1.comp (fderivWithin ℝ D S z) := by
    have hh := ((hD z hz).differentiableWithinAt (by simp)).hasFDerivWithinAt
    exact (E1.hasFDerivAt.comp_hasFDerivWithinAt z hh).fderivWithin (hu z hz)
  have hnder (z : CostaGTPlane) (hz : z ∈ S) :
      fderivWithin ℝ n S z = E2.comp (fderivWithin ℝ D S z) := by
    have hh := ((hD z hz).differentiableWithinAt (by simp)).hasFDerivWithinAt
    exact (E2.hasFDerivAt.comp_hasFDerivWithinAt z hh).fderivWithin (hu z hz)
  have hsym (z : CostaGTPlane) (hz : z ∈ S) :
      fderivWithin ℝ D S z (1,0) (0,1) = fderivWithin ℝ D S z (0,1) (1,0) := by
    have hf2 : ContDiffWithinAt ℝ 2 f S z := (hf z hz).of_le (by exact_mod_cast (show 2 ≤ k+2 by omega))
    have hh := hf2.isSymmSndFDerivWithinAt (by norm_num) hu (by rw [hclosure]; exact hz) hz
    exact hh.eq (1,0) (0,1)
  let gy := fun z => fderivWithin ℝ g S z (0,1)
  let gx := fun z => fderivWithin ℝ g S z (1,0)
  let nY := fun z => (s z - a z * gx z - (2:ℝ)*b z * gy z) / c z
  have hgx : ContDiffOn ℝ (k+1 : ℕ) gx S := hG.clm_apply contDiffOn_const
  have hgy : ContDiffOn ℝ (k+1 : ℕ) gy S := hG.clm_apply contDiffOn_const
  have hnY : ContDiffOn ℝ (k+1 : ℕ) nY S :=
    ((hs.sub (ha.mul hgx)).sub ((contDiffOn_const.mul hb).mul hgy)).div hc hnz
  let X : CostaGTPlane →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ ℝ
  let Y : CostaGTPlane →L[ℝ] ℝ := ContinuousLinearMap.snd ℝ ℝ ℝ
  let Dn := fun z => gy z • X + nY z • Y
  have hDn : ContDiffOn ℝ (k+1 : ℕ) Dn S := (hgy.smul contDiffOn_const).add (hnY.smul contDiffOn_const)
  have hDnEq (z : CostaGTPlane) (hz : z ∈ S) : fderivWithin ℝ n S z = Dn z := by
    have hnd := hnder z hz
    have hgd := hgder z hz
    have hsym' := hsym z hz
    have he := heq z hz
    have hc0 := hnz z hz
    apply ContinuousLinearMap.ext
    intro v
    have hv : v = v.1 • ((1,0):CostaGTPlane) + v.2 • ((0,1):CostaGTPlane) := by ext <;> simp
    conv_lhs => rw [hv]
    rw [map_add,map_smul,map_smul]
    have hnx : fderivWithin ℝ n S z (1,0) = gy z := by
      dsimp [gy]
      rw [hnd,hgd]
      simpa [E1,E2] using hsym'
    have hny : fderivWithin ℝ n S z (0,1) = nY z := by
      rw [hnd]
      dsimp [nY,gx,gy]
      rw [hgd]
      simp only [ContinuousLinearMap.comp_apply, E1, E2, ContinuousLinearMap.apply_apply]
      change a z * fderivWithin ℝ D S z (1,0) (1,0) +
        b z * (fderivWithin ℝ D S z (1,0) (0,1) + fderivWithin ℝ D S z (0,1) (1,0)) +
        c z * fderivWithin ℝ D S z (0,1) (0,1) = s z at he
      rw [hsym'] at he
      apply (eq_div_iff hc0).2
      nlinarith [he]
    rw [hnx,hny]
    simp [Dn,X,Y,smul_eq_mul]
    ring
  have hf4 := costaGTQuarter_gainOrder_of_tangential_and_elliptic k f a b c s hf hg ha hb hc hs hnz heq
  have hD3 : ContDiffOn ℝ (k+2 : ℕ) D S := by
    intro z hz
    exact (hf4 z hz).fderivWithin_right hu (by exact_mod_cast (show k+2+1 ≤ k+3 by omega)) hz
  have hn3 : ContDiffOn ℝ (k+2 : ℕ) n S := E2.contDiff.comp_contDiffOn hD3
  have hG2 : ContDiffOn ℝ (k+1 : ℕ) (fderivWithin ℝ g S) S := hG
  obtain ⟨CG,hGH⟩ := costaGTQuarter_gradientWithinHolder_of_next (k+1) α Cg g (by simpa [Nat.add_assoc] using hgH)
  obtain ⟨Cgx,hgxH⟩ := costaGTQuarter_linearReading_jetHolder (k+1) α CG (fderivWithin ℝ g S)
    (ContinuousLinearMap.apply ℝ ℝ (1,0)) hG2 hGH
  obtain ⟨Cgy,hgyH⟩ := costaGTQuarter_linearReading_jetHolder (k+1) α CG (fderivWithin ℝ g S)
    (ContinuousLinearMap.apply ℝ ℝ (0,1)) hG2 hGH
  have hgxH' : HolderOnWith Cgx α (iteratedFDerivWithin ℝ (k+1) gx S) S := by
    simpa [gx,Function.comp_def] using hgxH
  have hgyH' : HolderOnWith Cgy α (iteratedFDerivWithin ℝ (k+1) gy S) S := by
    simpa [gy,Function.comp_def] using hgyH
  obtain ⟨hxy,Cxy,hxyH⟩ := costaGTQuarter_pair_CnHolder (k+1) α Cgx Cgy gx gy hgx hgy hgxH' hgyH'
  obtain ⟨hcxy,Ccxy,hcxyH⟩ := costaGTQuarter_pair_CnHolder (k+1) α Cc Cxy c (fun z => (gx z,gy z)) hc hxy hcH hxyH
  obtain ⟨hbcxy,Cbcxy,hbcxyH⟩ := costaGTQuarter_pair_CnHolder (k+1) α Cb Ccxy b (fun z => (c z,gx z,gy z)) hb hcxy hbH hcxyH
  obtain ⟨habcxy,Cabcxy,habcxyH⟩ := costaGTQuarter_pair_CnHolder (k+1) α Ca Cbcxy a (fun z => (b z,c z,gx z,gy z)) ha hbcxy haH hbcxyH
  let J := fun z => (s z,a z,b z,c z,gx z,gy z)
  obtain ⟨hJ,CJ,hJH⟩ := costaGTQuarter_pair_CnHolder (k+1) α Cs Cabcxy s (fun z => (a z,b z,c z,gx z,gy z)) hs habcxy hsH habcxyH
  let Φ : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ → ℝ := fun p =>
    (p.1-p.2.1*p.2.2.2.2.1-(2:ℝ)*p.2.2.1*p.2.2.2.2.2)/p.2.2.2.1
  have hΦ (z : CostaGTPlane) (hz : z ∈ S) : ContDiffAt ℝ ∞ Φ (J z) := by
    have hh : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ =>
        (p.1-p.2.1*p.2.2.2.2.1-(2:ℝ)*p.2.2.1*p.2.2.2.2.2)/p.2.2.2.1) (J z) := by
      exact ((contDiffAt_fst.sub (contDiffAt_snd.fst.mul contDiffAt_snd.snd.snd.snd.fst)).sub
        ((contDiffAt_const.mul contDiffAt_snd.snd.fst).mul contDiffAt_snd.snd.snd.snd.snd)).div
          contDiffAt_snd.snd.snd.fst (hnz z hz)
    exact hh
  obtain ⟨hnY2,CnY,hnYH⟩ := costaGTQuarter_localSmoothComposition_CnHolder (k+1) α CJ hα hα1 J hJ hJH Φ hΦ
  have hnYH' : HolderOnWith CnY α (iteratedFDerivWithin ℝ (k+1) nY S) S := by
    simpa [nY,Φ,J,Function.comp_def] using hnYH
  obtain ⟨hpair2,Cpair2,hpair2H⟩ := costaGTQuarter_pair_CnHolder (k+1) α Cgy CnY gy nY hgy hnY hgyH' hnYH'
  let Ψ : ℝ × ℝ → (CostaGTPlane →L[ℝ] ℝ) := fun p => p.1 • X + p.2 • Y
  have hΨ : ContDiff ℝ ∞ Ψ := (contDiff_fst.smul contDiff_const).add (contDiff_snd.smul contDiff_const)
  obtain ⟨hDn2,CDn,hDnH⟩ := costaGTQuarter_localSmoothComposition_CnHolder (k+1) α Cpair2 hα hα1
    (fun z => (gy z,nY z)) hpair2 hpair2H Ψ (by intro z hz; exact hΨ.contDiffAt)
  have hDnH' : HolderOnWith CDn α (iteratedFDerivWithin ℝ (k+1) Dn S) S := by
    simpa [Dn,Ψ,Function.comp_def] using hDnH
  have hgradN : Set.EqOn (fderivWithin ℝ n S) Dn S := fun z hz => hDnEq z hz
  have hgradNH : HolderOnWith CDn α (iteratedFDerivWithin ℝ (k+1) (fderivWithin ℝ n S) S) S := by
    intro x hx y hy
    rw [iteratedFDerivWithin_congr hgradN hx (k+1),iteratedFDerivWithin_congr hgradN hy (k+1)]
    exact hDnH' x hx y hy
  obtain ⟨Cn,hnH⟩ := costaGTQuarter_nextWithinHolder_of_gradient (k+1) α CDn n hgradNH
  obtain ⟨hgn,Cgn,hgnH⟩ := costaGTQuarter_pair_CnHolder (k+2) α Cg Cn g n hg hn3 hgH hnH
  let L : (ℝ × ℝ) →L[ℝ] (CostaGTPlane →L[ℝ] ℝ) :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight X + (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight Y
  obtain ⟨CD,hDH⟩ := costaGTQuarter_linearReading_jetHolder (k+2) α Cgn (fun z => (g z,n z)) L hgn hgnH
  have hDeq : Set.EqOn D (L ∘ fun z => (g z,n z)) S := by
    intro z hz
    apply ContinuousLinearMap.ext
    intro v
    have hv : v = v.1 • ((1,0):CostaGTPlane) + v.2 • ((0,1):CostaGTPlane) := by ext <;> simp
    have hdv : D z v = v.1 * D z (1,0) + v.2 * D z (0,1) := by
      calc
        D z v = D z (v.1 • ((1,0):CostaGTPlane) + v.2 • ((0,1):CostaGTPlane)) := congrArg (D z) hv
        _ = v.1 * D z (1,0) + v.2 * D z (0,1) := by rw [map_add,map_smul,map_smul]; rfl
    simpa [L,g,n,X,Y,Function.comp_def,smul_eq_mul,mul_comm] using hdv
  have hD3H : HolderOnWith CD α (iteratedFDerivWithin ℝ (k+2) D S) S := by
    intro x hx y hy
    rw [iteratedFDerivWithin_congr hDeq hx (k+2),iteratedFDerivWithin_congr hDeq hy (k+2)]
    exact hDH x hx y hy
  obtain ⟨C,hC⟩ := costaGTQuarter_nextWithinHolder_of_gradient (k+2) α CD f hD3H
  exact ⟨hf4,C,by simpa [Nat.add_assoc] using hC⟩


end SteklovLean.Costa
