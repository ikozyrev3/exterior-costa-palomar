module

public import Mathlib.Analysis.InnerProductSpace.NormPow
public import SteklovLean.Costa.BoundaryChartContDiffThree

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open CostaChallenge Complex Set Metric Filter Manifold
open scoped NNReal ENNReal ContDiff Topology Manifold RealInnerProductSpace
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 30000
set_option maxSynthPendingDepth 8

/-- At every finite order, the exact non-degenerate elliptic equation upgrades
one full order once the tangential derivative and coefficients have the
displayed regularity on the closed one-sided chart. -/
theorem costaGTQuarter_gainOrder_of_tangential_and_elliptic
    (k : ℕ) (f a b c s : CostaGTPlane → ℝ)
    (hf : ContDiffOn ℝ (k+2 : ℕ) f costaGTQuarterHalfSquare)
    (hg : ContDiffOn ℝ (k+2 : ℕ) (fun z => fderivWithin ℝ f costaGTQuarterHalfSquare z (1,0)) costaGTQuarterHalfSquare)
    (ha : ContDiffOn ℝ (k+1 : ℕ) a costaGTQuarterHalfSquare)
    (hb : ContDiffOn ℝ (k+1 : ℕ) b costaGTQuarterHalfSquare)
    (hc : ContDiffOn ℝ (k+1 : ℕ) c costaGTQuarterHalfSquare)
    (hs : ContDiffOn ℝ (k+1 : ℕ) s costaGTQuarterHalfSquare)
    (hnz : ∀ z ∈ costaGTQuarterHalfSquare, c z ≠ 0)
    (heq : ∀ z ∈ costaGTQuarterHalfSquare,
      let D := fderivWithin ℝ (fderivWithin ℝ f costaGTQuarterHalfSquare) costaGTQuarterHalfSquare z
      a z * D (1,0) (1,0) + b z * (D (1,0) (0,1) + D (0,1) (1,0)) +
        c z * D (0,1) (0,1) = s z) :
    ContDiffOn ℝ (k+3 : ℕ) f costaGTQuarterHalfSquare := by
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
  have hn3 : ContDiffOn ℝ (k+2 : ℕ) n S := by
    have hh : ContDiffOn ℝ (((k+1 : ℕ) : ℕ∞ω)+1) n S :=
      (contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn (n := (k+1 : ℕ)) hu).2
        ⟨by simp,Dn,hDn,by
          intro z hz
          rw [← hDnEq z hz]
          exact ((E2.contDiff.comp_contDiffOn hD z hz).differentiableWithinAt
            (by simp)).hasFDerivWithinAt⟩
    have he : (((k+1 : ℕ) : ℕ∞ω) + 1) = ((k+2 : ℕ) : ℕ∞ω) := by push_cast; ring
    rwa [he] at hh
  have hD3 : ContDiffOn ℝ (k+2 : ℕ) D S := by
    have hh : ContDiffOn ℝ (k+2 : ℕ) (fun z => g z • X + n z • Y) S :=
      (hg.smul contDiffOn_const).add (hn3.smul contDiffOn_const)
    apply hh.congr
    intro z hz
    apply ContinuousLinearMap.ext
    intro v
    change D z v = (g z • X + n z • Y) v
    have hv : v = v.1 • ((1,0):CostaGTPlane) + v.2 • ((0,1):CostaGTPlane) := by ext <;> simp
    have hdv : D z v = v.1 * D z (1,0) + v.2 * D z (0,1) := by
      calc
        D z v = D z (v.1 • ((1,0):CostaGTPlane) + v.2 • ((0,1):CostaGTPlane)) := congrArg (D z) hv
        _ = v.1 * D z (1,0) + v.2 * D z (0,1) := by rw [map_add,map_smul,map_smul]; rfl
    simpa [g,n,X,Y,smul_eq_mul,mul_comm] using hdv
  have hF4 : ContDiffOn ℝ (((k+2 : ℕ) : ℕ∞ω)+1) f S :=
    (contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn (n := (k+2 : ℕ)) hu).2
      ⟨by simp,D,hD3,by
        intro z hz
        exact ((hf z hz).differentiableWithinAt (by simp)).hasFDerivWithinAt⟩
  have he : (((k+2 : ℕ) : ℕ∞ω) + 1) = ((k+3 : ℕ) : ℕ∞ω) := by push_cast; ring
  rwa [he] at hF4


end SteklovLean.Costa
