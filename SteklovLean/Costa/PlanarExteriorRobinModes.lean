module

public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import SteklovLean.Costa.PlanarCosineCoefficientBounds
public import SteklovLean.Costa.PlanarLogPolarFourierODE
public import SteklovLean.Costa.PositiveCosineSeries
public import SteklovLean.PositiveModeODE

@[expose] public section

/-! # Half-line Euler modes with the article's unit Robin condition -/
noncomputable section

namespace SteklovLean.Costa

open Filter Set Complex InnerProductSpace
open scoped Topology ComplexConjugate ContDiff

/-! A decaying half-line mode does not need the linear-growth hypothesis used
by the article's Fourier uniqueness argument. This scalar ODE result handles
each strictly positive radial frequency independently. -/


/-- A C² log-radius mode satisfying the planar Euler equation only on the
exterior half-line, with at most linear growth and the unit Robin condition,
vanishes on that half-line. The ODE is not imposed on the interior. -/
theorem exterior_log_mode_zero_of_growth_robin {u : ℝ → ℝ} {n C : ℝ}
    (hn : 1 < n)
    (hd1 : ∀ t, 0 < t → HasDerivAt u (deriv u t) t)
    (hd2 : ∀ t, 0 < t → HasDerivAt (deriv u) (n ^ 2 * u t) t)
    (hendpoint : HasDerivWithinAt u (derivWithin u (Ioi 0) 0) (Ioi 0) 0)
    (hbound : ∀ t, 0 ≤ t → |u t| ≤ C * Real.exp t)
    (hRobin : -derivWithin u (Ioi 0) 0 + u 0 = 0) :
    ∀ t, 0 ≤ t → u t = 0 := by
  obtain ⟨A, B, hrep⟩ := SteklovLean.PositiveModeODE.exists_comb
    (ne_of_gt (lt_trans one_pos hn)) hd1 hd2
  let radialMode : ℝ → ℝ := fun t ↦ A + B * Real.exp (-2 * n * t)
  have hmul (t : ℝ) (ht : 0 < t) :
      Real.exp (-n * t) * u t = radialMode t := by
    rw [hrep t ht]
    have h₁ : Real.exp (-n * t) * Real.exp (n * t) = 1 := by
      rw [← Real.exp_add]
      simp
    have h₂ : Real.exp (-n * t) * Real.exp (-n * t) = Real.exp (-2 * n * t) := by
      rw [← Real.exp_add]
      congr 1
      ring_nf
    dsimp [radialMode]
    calc
      Real.exp (-n * t) * (A * Real.exp (n * t) + B * Real.exp (-n * t)) =
          A * (Real.exp (-n * t) * Real.exp (n * t)) +
            B * (Real.exp (-n * t) * Real.exp (-n * t)) := by ring
      _ = A + B * Real.exp (-2 * n * t) := by rw [h₁, h₂]; ring
  have hboundMode (t : ℝ) (ht : 0 < t) :
      |radialMode t| ≤ C * Real.exp ((1 - n) * t) := by
    rw [← hmul t ht, abs_mul, abs_of_pos (Real.exp_pos (-n * t))]
    calc
      Real.exp (-n * t) * |u t| ≤ Real.exp (-n * t) * (C * Real.exp t) :=
        mul_le_mul_of_nonneg_left (hbound t (le_of_lt ht))
          (le_of_lt (Real.exp_pos _))
      _ = C * Real.exp ((1 - n) * t) := by
        calc
          _ = C * (Real.exp (-n * t) * Real.exp t) := by ring
          _ = C * Real.exp ((1 - n) * t) := by
            rw [← Real.exp_add]
            congr 1
            ring_nf
  have harg : Tendsto (fun t : ℝ ↦ (1 - n) * t) atTop atBot := by
    exact (tendsto_const_mul_atBot_of_neg (by linarith : 1 - n < 0)).2 tendsto_id
  have hexpBound : Tendsto (fun t : ℝ ↦ Real.exp ((1 - n) * t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp harg
  have hboundLimit : Tendsto (fun t : ℝ ↦ C * Real.exp ((1 - n) * t)) atTop (𝓝 0) := by
    simpa using hexpBound.const_mul C
  have hargDecay : Tendsto (fun t : ℝ ↦ (-2 * n) * t) atTop atBot := by
    exact (tendsto_const_mul_atBot_of_neg (by linarith : -2 * n < 0)).2 tendsto_id
  have hexpDecay : Tendsto (fun t : ℝ ↦ Real.exp ((-2 * n) * t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp hargDecay
  have hmodeLimit : Tendsto radialMode atTop (𝓝 A) := by
    have hmulLimit : Tendsto (fun t : ℝ ↦ B * Real.exp ((-2 * n) * t)) atTop (𝓝 0) := by
      simpa using hexpDecay.const_mul B
    simpa [radialMode] using tendsto_const_nhds.add hmulLimit
  have hmodeZero : Tendsto radialMode atTop (𝓝 0) := by
    have hevent : ∀ᶠ t in atTop,
        -(C * Real.exp ((1 - n) * t)) ≤ radialMode t ∧
          radialMode t ≤ C * Real.exp ((1 - n) * t) := by
      filter_upwards [eventually_atTop.2 ⟨1, fun t ht ↦ abs_le.mp
        (hboundMode t (by linarith))⟩] with t ht
      exact ht
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (by simpa using hboundLimit.neg) hboundLimit
      (hevent.mono fun t ht ↦ ht.1) (hevent.mono fun t ht ↦ ht.2)
  have hA : A = 0 := tendsto_nhds_unique hmodeLimit hmodeZero
  let tail : ℝ → ℝ := fun t ↦ B * Real.exp (-n * t)
  have htail : u =ᶠ[𝓝[Ioi 0] 0] tail := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht' : 0 < t := ht
    simpa [tail, hA] using hrep t ht'
  have htailDer : HasDerivAt tail (-n * B) 0 := by
    have hlin : HasDerivAt (fun t : ℝ ↦ -n * t) (-n) 0 := by
      simpa using (hasDerivAt_id 0).const_mul (-n)
    have h := hlin.exp.const_mul B
    simpa [tail, neg_mul, mul_comm, mul_left_comm, mul_assoc] using h
  have huCont : ContinuousWithinAt u (Ioi 0) 0 := hendpoint.continuousWithinAt
  have htailCont : ContinuousAt tail 0 := by fun_prop
  have hlimU : Tendsto u (𝓝[Ioi 0] 0) (𝓝 (u 0)) :=
    huCont.tendsto
  have hlimTail : Tendsto tail (𝓝[Ioi 0] 0) (𝓝 (u 0)) := hlimU.congr' htail
  have hlimTail' : Tendsto tail (𝓝[Ioi 0] 0) (𝓝 (tail 0)) :=
    htailCont.tendsto.mono_left nhdsWithin_le_nhds
  have hvalue : u 0 = tail 0 := tendsto_nhds_unique hlimTail hlimTail'
  have huWithin : HasDerivWithinAt u (derivWithin u (Ioi 0) 0) (Ioi 0) 0 := hendpoint
  have htailWithin : HasDerivWithinAt tail (-n * B) (Ioi 0) 0 :=
    htailDer.hasDerivWithinAt
  have htailWithin' : HasDerivWithinAt tail (derivWithin u (Ioi 0) 0) (Ioi 0) 0 :=
    huWithin.congr_of_eventuallyEq htail.symm hvalue.symm
  have hderiv : derivWithin u (Ioi 0) 0 = -n * B := by
    have h₁ := htailWithin'.derivWithin (uniqueDiffWithinAt_Ioi 0)
    have h₂ := htailWithin.derivWithin (uniqueDiffWithinAt_Ioi 0)
    rw [h₂] at h₁
    exact h₁.symm
  have hvalue' : u 0 = B := by simpa [tail] using hvalue
  rw [hderiv, hvalue'] at hRobin
  have hBmul : (n + 1) * B = 0 := by nlinarith [hRobin]
  have hB : B = 0 := (mul_eq_zero.mp hBmul).resolve_left (by linarith)
  intro t ht
  by_cases ht0 : t = 0
  · simp [ht0, hvalue', hB]
  · have htp : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
    rw [hrep t htp, hA, hB]
    simp


noncomputable def costaBoundaryBump (rIn rOut : ℝ)
    (hrIn : 0 < rIn) (hInOut : rIn < rOut) : ContDiffBump (0 : ℂ) :=
  ⟨rIn, rOut, hrIn, hInOut⟩

noncomputable def costaBoundaryCutoff (b : ContDiffBump (0 : ℂ))
    (z : ℂ) : ℝ := 1 - b z

noncomputable def costaBoundaryExtension (r0 : ℝ)
    (b : ContDiffBump (0 : ℂ)) (f : ℂ → ℝ) (z : ℂ) : ℝ :=
  if r0 < ‖z‖ then costaBoundaryCutoff b z * f z else 0

lemma costaBoundaryCutoff_contDiff (b : ContDiffBump (0 : ℂ)) :
    ContDiff ℝ 2 (costaBoundaryCutoff b) := by
  have hb : ContDiff ℝ 2 (b : ℂ → ℝ) := b.contDiff
  change ContDiff ℝ 2 (fun z : ℂ ↦ 1 - b z)
  exact contDiff_const.sub hb

lemma costaBoundaryCutoff_eq_zero {b : ContDiffBump (0 : ℂ)} {z : ℂ}
    (hz : ‖z‖ ≤ b.rIn) : costaBoundaryCutoff b z = 0 := by
  have hclosed : z ∈ Metric.closedBall (0 : ℂ) b.rIn := by
    simpa [Metric.mem_closedBall, dist_zero_right] using hz
  have hb := b.one_of_mem_closedBall hclosed
  simp [costaBoundaryCutoff, hb]

lemma costaBoundaryCutoff_eq_one {b : ContDiffBump (0 : ℂ)} {z : ℂ}
    (hz : b.rOut ≤ ‖z‖) : costaBoundaryCutoff b z = 1 := by
  have hnot : z ∉ Function.support (b : ℂ → ℝ) := by
    rw [b.support_eq]
    change z ∉ Metric.ball (0 : ℂ) b.rOut
    rw [Metric.mem_ball, dist_zero_right]
    exact not_lt.mpr hz
  have hb : b z = 0 := by
    by_contra hn
    exact hnot (by simpa [Function.mem_support] using hn)
  simp [costaBoundaryCutoff, hb]

lemma costaBoundaryExtension_contDiff {r0 : ℝ}
    {b : ContDiffBump (0 : ℂ)} (hr0 : r0 < b.rIn) {f : ℂ → ℝ}
    (hf : ContDiffOn ℝ 2 f {z : ℂ | r0 < ‖z‖}) :
    ContDiff ℝ 2 (costaBoundaryExtension r0 b f) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases hz : r0 < ‖z‖
  · have hU : IsOpen {w : ℂ | r0 < ‖w‖} :=
      isOpen_lt continuous_const continuous_norm
    have hfz : ContDiffAt ℝ 2 f z := hf.contDiffAt (hU.mem_nhds hz)
    have hprod : ContDiffAt ℝ 2 (fun w ↦ costaBoundaryCutoff b w * f w) z :=
      (costaBoundaryCutoff_contDiff b).contDiffAt.mul hfz
    have heq : costaBoundaryExtension r0 b f =ᶠ[𝓝 z]
        (fun w ↦ costaBoundaryCutoff b w * f w) := by
      filter_upwards [hU.mem_nhds hz] with w hw
      change (if r0 < ‖w‖ then costaBoundaryCutoff b w * f w else 0) = _
      rw [if_pos hw]
    exact hprod.congr_of_eventuallyEq heq
  · have hball : Metric.ball z (b.rIn - r0) ∈ 𝓝 z :=
      Metric.ball_mem_nhds z (by linarith [b.rIn_pos])
    have heq : costaBoundaryExtension r0 b f =ᶠ[𝓝 z]
        (fun _ : ℂ ↦ (0 : ℝ)) := by
      filter_upwards [hball] with w hw
      have hdist : ‖w - z‖ < b.rIn - r0 := by
        simpa [dist_eq_norm] using hw
      have hnorm : ‖w‖ < b.rIn := by
        have htriangle : ‖w‖ ≤ ‖w - z‖ + ‖z‖ := by
          calc
            ‖w‖ = ‖(w - z) + z‖ := by rw [sub_add_cancel]
            _ ≤ ‖w - z‖ + ‖z‖ := norm_add_le _ _
        have hzle : ‖z‖ ≤ r0 := le_of_not_gt hz
        linarith
      have hcut := costaBoundaryCutoff_eq_zero hnorm.le
      simp [costaBoundaryExtension, hcut]
    exact contDiff_const.contDiffAt.congr_of_eventuallyEq heq

lemma costaBoundaryExtension_eq {r0 : ℝ} {b : ContDiffBump (0 : ℂ)}
    (hr0 : r0 < b.rIn) {f : ℂ → ℝ} {z : ℂ}
    (hz : b.rOut ≤ ‖z‖) : costaBoundaryExtension r0 b f z = f z := by
  have hbranch : r0 < ‖z‖ := by linarith [b.rIn_lt_rOut]
  have hcut := costaBoundaryCutoff_eq_one hz
  change (if r0 < ‖z‖ then costaBoundaryCutoff b z * f z else 0) = f z
  rw [if_pos hbranch, hcut]
  ring


lemma costaBoundaryExtension_firstScalar_eq_outer {r0 : ℝ}
    {b : ContDiffBump (0 : ℂ)} (hr0 : r0 < b.rIn) {f : ℂ → ℝ}
    (hf : ContDiffOn ℝ 2 f {z : ℂ | r0 < ‖z‖}) {z : ℂ}
    (houter : b.rOut < ‖z‖) :
    planarLogRadiusFirstScalar (costaBoundaryExtension r0 b f) z =
      planarLogRadiusFirstScalar f z := by
  have hU : IsOpen {w : ℂ | r0 < ‖w‖} :=
    isOpen_lt continuous_const continuous_norm
  have hzCollar : r0 < ‖z‖ := by linarith [hr0, b.rIn_lt_rOut]
  have hfz : ContDiffAt ℝ 2 f z := hf.contDiffAt (hU.mem_nhds hzCollar)
  have hfdF := (hfz.differentiableAt (by norm_num)).hasFDerivAt
  have hgC2 := costaBoundaryExtension_contDiff hr0 hf
  have hgAt : ContDiffAt ℝ 2 (costaBoundaryExtension r0 b f) z :=
    hgC2.contDiffAt (x := z)
  have hfdG := (hgAt.differentiableAt (by norm_num)).hasFDerivAt
  have hV : IsOpen {w : ℂ | b.rOut < ‖w‖} :=
    isOpen_lt continuous_const continuous_norm
  have heq : costaBoundaryExtension r0 b f =ᶠ[𝓝 z] f := by
    filter_upwards [hV.mem_nhds houter] with w hw
    exact costaBoundaryExtension_eq hr0 (le_of_lt hw)
  have hfdEq := hfdF.congr_of_eventuallyEq heq
  have hmap := hfdEq.unique hfdG
  change fderiv ℝ (costaBoundaryExtension r0 b f) z z = fderiv ℝ f z z
  exact congrArg (fun D : ℂ →L[ℝ] ℝ ↦ D z) hmap.symm

lemma costaBoundaryExtension_secondScalar_eq_outer {r0 : ℝ}
    {b : ContDiffBump (0 : ℂ)} (hr0 : r0 < b.rIn) {f : ℂ → ℝ}
    (hf : ContDiffOn ℝ 2 f {z : ℂ | r0 < ‖z‖}) {z : ℂ}
    (houter : b.rOut < ‖z‖) :
    planarLogRadiusSecondScalar (costaBoundaryExtension r0 b f) z =
      planarLogRadiusSecondScalar f z := by
  let U : Set ℂ := {w | r0 < ‖w‖}
  have hU : IsOpen U := isOpen_lt continuous_const continuous_norm
  have hzU : z ∈ U := by dsimp [U]; linarith [hr0, b.rIn_lt_rOut]
  have hfirstF : ContDiffOn ℝ 1 (planarLogRadiusFirstScalar f) U := by
    unfold planarLogRadiusFirstScalar
    exact (hf.fderiv_of_isOpen hU (by norm_num)).clm_apply contDiffOn_id
  have hgC2 := costaBoundaryExtension_contDiff hr0 hf
  have hgOn : ContDiffOn ℝ 2 (costaBoundaryExtension r0 b f) U :=
    hgC2.contDiffOn
  have hfirstG : ContDiffOn ℝ 1
      (planarLogRadiusFirstScalar (costaBoundaryExtension r0 b f)) U := by
    unfold planarLogRadiusFirstScalar
    exact (hgOn.fderiv_of_isOpen hU (by norm_num)).clm_apply contDiffOn_id
  have hV : IsOpen {w : ℂ | b.rOut < ‖w‖} :=
    isOpen_lt continuous_const continuous_norm
  have hfirstEq :
      (fun w ↦ planarLogRadiusFirstScalar (costaBoundaryExtension r0 b f) w) =ᶠ[𝓝 z]
      (fun w ↦ planarLogRadiusFirstScalar f w) := by
    filter_upwards [hV.mem_nhds houter] with w hw
    exact costaBoundaryExtension_firstScalar_eq_outer hr0 hf hw
  have hfFirstAt : ContDiffAt ℝ 1 (planarLogRadiusFirstScalar f) z :=
    hfirstF.contDiffAt (hU.mem_nhds hzU)
  have hgFirstAt : ContDiffAt ℝ 1
      (planarLogRadiusFirstScalar (costaBoundaryExtension r0 b f)) z :=
    hfirstG.contDiffAt (hU.mem_nhds hzU)
  have hfdF := (hfFirstAt.differentiableAt (by norm_num)).hasFDerivAt
  have hfdG := (hgFirstAt.differentiableAt (by norm_num)).hasFDerivAt
  have hfdEq := hfdF.congr_of_eventuallyEq hfirstEq
  have hmap := hfdEq.unique hfdG
  change fderiv ℝ (planarLogRadiusFirstScalar (costaBoundaryExtension r0 b f)) z z =
    fderiv ℝ (planarLogRadiusFirstScalar f) z z
  exact congrArg (fun D : ℂ →L[ℝ] ℝ ↦ D z) hmap.symm

/-- Harmonicity on the open exterior alone gives the actual cosine-coefficient
ODE at every positive log radius. A radius-dependent cutoff produces an
auxiliary punctured-plane `C²` field that agrees with the original field near
the chosen circle; its harmonicity there is inherited by local equality. -/
theorem hasDerivAt_deriv_planarCosineCoefficient_logRadius_eq_of_exteriorHarmonicAt
    {f : ℂ → ℝ}
    (hHarmonic : ∀ z, 1 < ‖z‖ → HarmonicAt f z)
    {t : ℝ} (ht : 0 < t) (n : ℕ) :
    HasDerivAt
      (fun s ↦ deriv (fun x ↦ planarCosineCoefficient f (Real.exp x) n) s)
      ((n : ℝ) ^ 2 * planarCosineCoefficient f (Real.exp t) n) t := by
  let E : Set ℂ := {z | 1 < ‖z‖}
  have hE : IsOpen E := isOpen_lt continuous_const continuous_norm
  have hfExterior : ContDiffOn ℝ 2 f E := by
    intro z hz
    exact (hHarmonic z (by simpa [E] using hz)).1.mono (Set.subset_univ _)
  let r : ℝ := Real.exp t
  have hr : 1 < r := by
    dsimp [r]
    simpa using Real.exp_lt_exp.mpr ht
  have hgap : 0 < r - 1 := by linarith
  let rIn : ℝ := 1 + (r - 1) / 3
  let rOut : ℝ := 1 + 2 * (r - 1) / 3
  have hrIn : 1 < rIn := by dsimp [rIn]; linarith
  have hrInOut : rIn < rOut := by dsimp [rIn, rOut]; linarith
  have hrOut : rOut < r := by dsimp [rOut]; linarith
  have hrInPos : 0 < rIn := by linarith
  let b := costaBoundaryBump rIn rOut hrInPos hrInOut
  let g : ℂ → ℝ := costaBoundaryExtension 1 b f
  have hr0In : 1 < b.rIn := by simpa [b, costaBoundaryBump] using hrIn
  have hgC2 : ContDiffOn ℝ 2 g ({0}ᶜ : Set ℂ) :=
    (costaBoundaryExtension_contDiff hr0In hfExterior).contDiffOn
  have hgharmonic : ∀ θ, HarmonicAt g (planarLogRadiusCirclePoint t θ) := by
    intro θ
    let z := planarLogRadiusCirclePoint t θ
    have hnorm : ‖z‖ = r := by
      simp [z, r, planarLogRadiusCirclePoint, norm_planeCirclePoint,
        abs_of_pos (Real.exp_pos _)]
    have hz : 1 < ‖z‖ := by rw [hnorm]; exact hr
    have hzOuter : b.rOut < ‖z‖ := by
      rw [hnorm]
      simpa [b, costaBoundaryBump] using hrOut
    have hV : IsOpen {w : ℂ | b.rOut < ‖w‖} :=
      isOpen_lt continuous_const continuous_norm
    have heq : g =ᶠ[𝓝 z] f := by
      filter_upwards [hV.mem_nhds hzOuter] with w hw
      exact costaBoundaryExtension_eq hr0In (le_of_lt hw)
    exact (harmonicAt_congr_nhds heq).2 (hHarmonic z hz)
  have hmode := fourierCoeff_planarLogRadiusSecondJet_eq_of_harmonicAt
    hgC2 t (n : ℤ) hgharmonic
  have hsecondJetEq : planarLogRadiusSecondJet g t =
      planarLogRadiusSecondJet f t := by
    funext θ
    let z := planarLogRadiusCirclePoint t θ
    have hnorm : ‖z‖ = r := by
      simp [z, r, planarLogRadiusCirclePoint, norm_planeCirclePoint,
        abs_of_pos (Real.exp_pos _)]
    have hzOuter : b.rOut < ‖z‖ := by
      rw [hnorm]
      simpa [b, costaBoundaryBump] using hrOut
    change (planarLogRadiusSecondScalar g z : ℂ) =
      (planarLogRadiusSecondScalar f z : ℂ)
    have hscalar := costaBoundaryExtension_secondScalar_eq_outer
      hr0In hfExterior hzOuter
    simpa [g] using congrArg (fun x : ℝ ↦ (x : ℂ)) hscalar
  have hreadoutEq :
      (fun θ : AddCircle (1 : ℝ) ↦
        (g (planarLogRadiusCirclePoint t θ) : ℂ)) =
      (fun θ ↦ (f (planarLogRadiusCirclePoint t θ) : ℂ)) := by
    funext θ
    let z := planarLogRadiusCirclePoint t θ
    have hnorm : ‖z‖ = r := by
      simp [z, r, planarLogRadiusCirclePoint, norm_planeCirclePoint,
        abs_of_pos (Real.exp_pos _)]
    have hzOuter : b.rOut < ‖z‖ := by
      rw [hnorm]
      simpa [b, costaBoundaryBump] using hrOut
    change (g z : ℂ) = (f z : ℂ)
    have hval := costaBoundaryExtension_eq (r0 := 1) (b := b) (f := f)
      hr0In (le_of_lt hzOuter)
    simpa [g] using congrArg (fun x : ℝ ↦ (x : ℂ)) hval
  rw [hsecondJetEq, hreadoutEq] at hmode
  obtain ⟨hreadout, hfirst, hsecond, hfirstDeriv, hsecondDeriv⟩ :=
    planarExteriorLogRadiusC2Jets_of_C2On hfExterior
  have hradial := hasDerivAt_deriv_planarCosineCoefficient_logRadius_Ioi_of_pos
    (n := n)
    (by simpa [planarLogRadiusCirclePoint] using hreadout)
    (by simpa [planarLogRadiusCirclePoint] using hfirst)
    (by simpa [planarLogRadiusCirclePoint] using hsecond)
    (by intro θ s hs; simpa [planarLogRadiusCirclePoint] using hfirstDeriv θ s hs)
    (by intro θ s hs; simpa [planarLogRadiusCirclePoint] using hsecondDeriv θ s hs)
    ht
  have hreal :
      (fourierCoeff (planarLogRadiusSecondJet f t) (n : ℤ)).re =
        (n : ℝ) ^ 2 *
          (fourierCoeff (fun θ ↦
            (f (planarLogRadiusCirclePoint t θ) : ℂ)) (n : ℤ)).re := by
    have hn : (((n : ℤ) : ℂ) ^ 2) = (((n : ℝ) ^ 2 : ℝ) : ℂ) := by
      push_cast
      ring
    have hnre : ((((n : ℤ) : ℂ) ^ 2).re) = (n : ℝ) ^ 2 := by
      rw [hn]
      exact Complex.ofReal_re _
    have hnim : ((((n : ℤ) : ℂ) ^ 2).im) = 0 := by
      rw [hn]
      exact Complex.ofReal_im _
    have hre := congrArg Complex.re hmode
    rw [Complex.mul_re] at hre
    rw [hnre, hnim, zero_mul, sub_zero] at hre
    simpa using hre
  have hvalue :
      2 * (fourierCoeff (planarLogRadiusSecondJet f t) (n : ℤ)).re =
        (n : ℝ) ^ 2 * planarCosineCoefficient f (Real.exp t) n := by
    rw [hreal]
    simp only [planarCosineCoefficient, planarLogRadiusCirclePoint]
    ring
  exact hradial.congr_deriv hvalue

/-- Eliminate one actual Costa cosine coefficient using only harmonicity on
the open exterior and its explicit one-sided `C¹` Fourier trace at the unit
circle. The endpoint readout and radial derivative are kept as actual field
data on the closed exterior half-line. -/
theorem planarExteriorCosineCoefficient_zero_of_harmonic_growth_robin_oneSided
    {f : ℂ → ℝ} {ft : ℝ → AddCircle (1 : ℝ) → ℂ}
    (hHarmonic : ∀ z, 1 < ‖z‖ → HarmonicAt f z)
    {C : ℝ} (hbound : ∀ z, 1 ≤ ‖z‖ → |f z| ≤ C * ‖z‖)
    (hreadout : ContinuousOn
      (fun p : ℝ × AddCircle (1 : ℝ) ↦
        (f (planeCirclePoint (Real.exp p.1) p.2) : ℂ))
      (Ici 0 ×ˢ Set.univ))
    (hft : ContinuousOn (fun p : ℝ × AddCircle (1 : ℝ) ↦ ft p.1 p.2)
      (Ici 0 ×ˢ Set.univ)
      )
    (hderiv : ∀ θ s, 0 ≤ s → HasDerivWithinAt
      (fun y : ℝ ↦ (f (planeCirclePoint (Real.exp y) θ) : ℂ))
      (ft s θ) (Ici 0) s)
    (hRobin : ∀ θ,
      -ft 0 θ + (f (planeCirclePoint 1 θ) : ℂ) = 0)
    (n : ℕ) (hn : 1 < (n : ℝ)) :
    ∀ r, 1 ≤ r → planarCosineCoefficient f r n = 0 := by
  let E : Set ℂ := {z | 1 < ‖z‖}
  have hfExterior : ContDiffOn ℝ 2 f E := by
    intro z hz
    exact (hHarmonic z (by simpa [E] using hz)).1.mono (Set.subset_univ _)
  let A : ℝ → ℝ := fun t ↦ planarCosineCoefficient f (Real.exp t) n
  obtain ⟨hreadoutExt, hfirstExt, _, hfirstDerivExt, _⟩ :=
    planarExteriorLogRadiusC2Jets_of_C2On hfExterior
  have hd1 : ∀ t, 0 < t → HasDerivAt A (deriv A t) t := by
    intro t ht
    have hAt := hasDerivAt_planarCosineCoefficient_logRadius_Ioi_of_pos
      (by simpa [planarLogRadiusCirclePoint] using hreadoutExt)
      (by simpa [planarLogRadiusCirclePoint] using hfirstExt)
      (by intro θ s hs; simpa [planarLogRadiusCirclePoint] using hfirstDerivExt θ s hs)
      ht (n := n)
    exact hAt.congr_deriv hAt.deriv.symm
  have hd2 : ∀ t, 0 < t → HasDerivAt (deriv A) ((n : ℝ) ^ 2 * A t) t := by
    intro t ht
    have h := hasDerivAt_deriv_planarCosineCoefficient_logRadius_eq_of_exteriorHarmonicAt
      hHarmonic ht n
    simpa [A] using h
  have hboundaryCoeff := hasDerivWithinAt_planarCosineCoefficient_logRadius_Ici
    hreadout hft hderiv (n := n)
  have hboundaryA : HasDerivWithinAt A
      (2 * (fourierCoeff (ft 0) (n : ℤ)).re) (Ici 0) 0 := by
    simpa [A] using hboundaryCoeff
  have hboundaryIoi : HasDerivWithinAt A
      (2 * (fourierCoeff (ft 0) (n : ℤ)).re) (Ioi 0) 0 :=
    hboundaryA.mono (by intro s hs; change 0 < s at hs; exact le_of_lt hs)
  have hderivWithinEq : derivWithin A (Ioi 0) 0 =
      2 * (fourierCoeff (ft 0) (n : ℤ)).re :=
    hboundaryIoi.derivWithin (uniqueDiffWithinAt_Ioi 0)
  have hendpoint : HasDerivWithinAt A
      (derivWithin A (Ioi 0) 0) (Ioi 0) 0 :=
    hboundaryIoi.congr_deriv hderivWithinEq.symm
  have hboundaryValue : A 0 =
      2 * (fourierCoeff
        (fun θ ↦ (f (planarLogRadiusCirclePoint 0 θ) : ℂ)) (n : ℤ)).re := by
    change 2 * (fourierCoeff
      (fun θ ↦ (f (planeCirclePoint (Real.exp 0) θ) : ℂ)) (n : ℤ)).re = _
    rfl
  have hboundaryReadout : (fun θ : AddCircle (1 : ℝ) ↦ ft 0 θ) =
      (fun θ ↦ (f (planarLogRadiusCirclePoint 0 θ) : ℂ)) := by
    funext θ
    have h := hRobin θ
    have hreal : ft 0 θ =
        (f (planarLogRadiusCirclePoint 0 θ) : ℂ) := by
      have h' : -ft 0 θ + (f (planarLogRadiusCirclePoint 0 θ) : ℂ) = 0 := by
        simpa [planarLogRadiusCirclePoint] using h
      calc
        ft 0 θ = ft 0 θ + 0 := by simp
        _ = ft 0 θ + (-ft 0 θ +
            (f (planarLogRadiusCirclePoint 0 θ) : ℂ)) := by rw [h'.symm]
        _ = (f (planarLogRadiusCirclePoint 0 θ) : ℂ) := by abel
    exact hreal
  have hboundaryCoeffEq : fourierCoeff (ft 0) (n : ℤ) =
      fourierCoeff
        (fun θ ↦ (f (planarLogRadiusCirclePoint 0 θ) : ℂ)) (n : ℤ) := by
    exact congrFun (congrArg (fun g : AddCircle (1 : ℝ) → ℂ ↦ fourierCoeff g)
      hboundaryReadout) (n : ℤ)
  have hRobinMode : -derivWithin A (Ioi 0) 0 + A 0 = 0 := by
    calc
      -derivWithin A (Ioi 0) 0 + A 0 =
          -(2 * (fourierCoeff (ft 0) (n : ℤ)).re) +
            2 * (fourierCoeff
              (fun θ ↦ (f (planarLogRadiusCirclePoint 0 θ) : ℂ)) (n : ℤ)).re := by
                rw [hderivWithinEq, hboundaryValue]
      _ = 0 := by rw [congrArg Complex.re hboundaryCoeffEq]; ring
  have hboundA : ∀ t, 0 ≤ t → |A t| ≤ 2 * C * Real.exp t := by
    intro t ht
    let S : Set (ℝ × AddCircle (1 : ℝ)) := Ici 0 ×ˢ Set.univ
    have hsliceMap : MapsTo (fun θ : AddCircle (1 : ℝ) ↦ (t, θ))
        Set.univ S := by
      intro θ hθ
      exact ⟨ht, Set.mem_univ _⟩
    have hslice : ContinuousOn
        (fun θ : AddCircle (1 : ℝ) ↦
          (f (planarLogRadiusCirclePoint t θ) : ℂ)) Set.univ := by
      convert hreadout.comp (continuous_const.prodMk continuous_id).continuousOn
        hsliceMap using 1
      funext θ
      rfl
    have hcontComplex : Continuous
        (fun θ : AddCircle (1 : ℝ) ↦
          (f (planarLogRadiusCirclePoint t θ) : ℂ)) :=
      continuousOn_univ.mp hslice
    have hcont' : Continuous
        (fun θ : AddCircle (1 : ℝ) ↦
          Complex.re (f (planarLogRadiusCirclePoint t θ) : ℂ)) :=
      Complex.continuous_re.comp hcontComplex
    have hcont : Continuous
        (fun θ : AddCircle (1 : ℝ) ↦ f (planarLogRadiusCirclePoint t θ)) := by
      convert hcont' using 1
    have hexp : 1 ≤ Real.exp t := by
      calc
        1 = Real.exp 0 := by simp
        _ ≤ Real.exp t := Real.exp_le_exp.mpr ht
    have hpoint (θ : AddCircle (1 : ℝ)) :
        |f (planeCirclePoint (Real.exp t) θ)| ≤ C * Real.exp t := by
      have hnrm : 1 ≤ ‖planeCirclePoint (Real.exp t) θ‖ := by
        rw [norm_planeCirclePoint, abs_of_pos (Real.exp_pos t)]
        exact hexp
      calc
        |f (planeCirclePoint (Real.exp t) θ)| ≤
            C * ‖planeCirclePoint (Real.exp t) θ‖ := hbound _ hnrm
        _ = C * Real.exp t := by
          rw [norm_planeCirclePoint, abs_of_pos (Real.exp_pos t)]
    have hcoeff := abs_planarCosineCoefficient_le (n := n) hcont hpoint
    simpa [A, planarLogRadiusCirclePoint] using hcoeff
  intro r hr
  have hrpos : 0 < r := lt_of_lt_of_le zero_lt_one hr
  have hzero := exterior_log_mode_zero_of_growth_robin hn hd1 hd2 hendpoint
    hboundA hRobinMode
  have hz := hzero (Real.log r) (Real.log_nonneg hr)
  simpa [A, Real.exp_log hrpos] using hz


/-- The open-exterior Costa Robin model with explicit one-sided radial `C¹`
trace data on the unit circle. The traces need not arise from an ambient
extension, and no interior regularity is imposed. Harmonicity supplies the
second-order regularity on circles of radius greater than one. -/
theorem planarExterior_harmonic_zero_of_growth_robin_and_symmetry_of_oneSidedC1Trace
    {f : ℂ → ℝ} {ft : ℝ → AddCircle (1 : ℝ) → ℂ}
    (hHarmonic : ∀ z, 1 < ‖z‖ → HarmonicAt f z)
    (hreadoutBoundary : ContinuousOn
      (fun p : ℝ × AddCircle (1 : ℝ) ↦
        (f (planeCirclePoint (Real.exp p.1) p.2) : ℂ))
      (Ici 0 ×ˢ Set.univ))
    (hftBoundary : ContinuousOn (fun p : ℝ × AddCircle (1 : ℝ) ↦ ft p.1 p.2)
      (Ici 0 ×ˢ Set.univ))
    (hderivBoundary : ∀ θ s, 0 ≤ s → HasDerivWithinAt
      (fun y : ℝ ↦ (f (planeCirclePoint (Real.exp y) θ) : ℂ))
      (ft s θ) (Ici 0) s)
    {C : ℝ} (hbound : ∀ z, 1 ≤ ‖z‖ → |f z| ≤ C * ‖z‖)
    (hRobinBoundary : ∀ θ,
      -ft 0 θ + (f (planeCirclePoint 1 θ) : ℂ) = 0)
    (hconj : ∀ z, 1 ≤ ‖z‖ → f (conj z) = f z)
    (hdiag : ∀ z, 1 ≤ ‖z‖ → f (I * conj z) = -f z) :
    ∀ z, 1 ≤ ‖z‖ → f z = 0 := by
  let E : Set ℂ := {z | 1 < ‖z‖}
  have hfExterior : ContDiffOn ℝ 2 f E := by
    intro z hz
    exact (hHarmonic z (by simpa [E] using hz)).1.mono (Set.subset_univ _)
  obtain ⟨hreadoutExt, _, _, _, _⟩ :=
    planarExteriorLogRadiusC2Jets_of_C2On hfExterior
  have hzeroOutside : ∀ z, 1 < ‖z‖ → f z = 0 := by
    intro z hz
    let r : ℝ := ‖z‖
    have hr : 1 < r := hz
    have hrpos : 0 < r := lt_trans zero_lt_one hr
    let φ : ℝ := Complex.arg z
    have hcircle : f ((r : ℂ) * Complex.exp ((φ : ℂ) * I)) = 0 := by
      let v : C(AddCircle (1 : ℝ), ℝ) := ⟨
        fun θ ↦ f (planeCirclePoint r θ), by
          let t : ℝ := Real.log r
          have ht : 0 < t := Real.log_pos hr
          have hmap : MapsTo (fun θ : AddCircle (1 : ℝ) ↦ (t, θ))
              Set.univ (Ioi 0 ×ˢ Set.univ) := by
            intro θ hθ
            exact ⟨ht, Set.mem_univ _⟩
          have hslice : ContinuousOn
              (fun θ : AddCircle (1 : ℝ) ↦
                (f (planarLogRadiusCirclePoint t θ) : ℂ)) Set.univ := by
            exact hreadoutExt.comp (continuous_const.prodMk continuous_id).continuousOn hmap
          have hcomplex : Continuous
              (fun θ : AddCircle (1 : ℝ) ↦
                (f (planarLogRadiusCirclePoint t θ) : ℂ)) :=
            continuousOn_univ.mp hslice
          have hreal := Complex.continuous_re.comp hcomplex
          have hfun : (fun θ : AddCircle (1 : ℝ) ↦ f (planeCirclePoint r θ)) =
              (fun θ ↦ Complex.re (f (planarLogRadiusCirclePoint t θ) : ℂ)) := by
            funext θ
            simp [planarLogRadiusCirclePoint, t, r, Real.exp_log hrpos]
          rw [hfun]
          exact hreal⟩
      have hcurve : ContDiff ℝ 2
          (fun s : ℝ ↦ planeCirclePoint r (s : AddCircle (1 : ℝ))) := by
        change ContDiff ℝ 2
          (fun s : ℝ ↦ (r : ℂ) * fourier 1 (s : AddCircle (1 : ℝ)))
        have hcurveEq : (fun s : ℝ ↦ (r : ℂ) * fourier 1 (s : AddCircle (1 : ℝ))) =
            (fun s : ℝ ↦ (r : ℂ) * Complex.exp
              ((2 * (Real.pi : ℂ) * I) * (s : ℂ))) := by
          funext s
          simp only [fourier_coe_apply]
          norm_num
        rw [hcurveEq]
        have hs : ContDiff ℝ ⊤ (fun s : ℝ ↦ (s : ℂ)) := Complex.ofRealCLM.contDiff
        have he : ContDiff ℝ ⊤ (fun s : ℝ ↦
            Complex.exp ((2 * (Real.pi : ℂ) * I) * (s : ℂ))) :=
          (contDiff_const.mul hs).cexp
        exact (contDiff_const.mul he).of_le (by norm_num)
      have hcircleE (s : ℝ) :
          planeCirclePoint r (s : AddCircle (1 : ℝ)) ∈ E := by
        change 1 < ‖planeCirclePoint r (s : AddCircle (1 : ℝ))‖
        rw [norm_planeCirclePoint, abs_of_pos hrpos]
        exact hr
      have hvC2 : ContDiff ℝ 2
          (fun s : ℝ ↦ v (s : AddCircle (1 : ℝ))) := by
        change ContDiff ℝ 2
          (fun s : ℝ ↦ f (planeCirclePoint r (s : AddCircle (1 : ℝ))))
        exact hfExterior.comp_contDiff hcurve hcircleE
      have hcircleExt (θ : AddCircle (1 : ℝ)) :
          1 ≤ ‖planeCirclePoint r θ‖ := by
        rw [norm_planeCirclePoint, abs_of_pos hrpos]
        exact le_of_lt hr
      have hrot : ∀ w, 1 ≤ ‖w‖ → f (I * w) = -f w := by
        intro w hw
        have h := hdiag (conj w) (by simpa using hw)
        simpa [RCLike.conj_conj, hconj w hw] using h
      have heven (x : AddCircle (1 : ℝ)) : v (-x) = v x := by
        change f (planeCirclePoint r (-x)) = f (planeCirclePoint r x)
        rw [planeCirclePoint_neg]
        exact hconj _ (hcircleExt x)
      have hquarter (x : AddCircle (1 : ℝ)) :
          v (x + ((1 / 4 : ℝ) : AddCircle (1 : ℝ))) = -v x := by
        change f (planeCirclePoint r
          (x + ((1 / 4 : ℝ) : AddCircle (1 : ℝ)))) = -f (planeCirclePoint r x)
        rw [planeCirclePoint_quarter]
        exact hrot _ (hcircleExt x)
      have hseries := hasSum_positive_cosine_angle_C2 v hvC2 heven hquarter φ
      have hmodezero : ∀ k : {m : ℕ // m % 4 = 2},
          planarCosineCoefficient f r k.val = 0 := by
        intro k
        have hnk : 1 < (k.val : ℝ) := by
          have hnat : 1 < k.val := by omega
          exact_mod_cast hnat
        exact planarExteriorCosineCoefficient_zero_of_harmonic_growth_robin_oneSided
          hHarmonic hbound
          (by simpa [planarLogRadiusCirclePoint] using hreadoutBoundary)
          hftBoundary hderivBoundary hRobinBoundary k.val hnk r (le_of_lt hr)
      have hseries0 : HasSum
          (fun _ : {m : ℕ // m % 4 = 2} ↦ (0 : ℝ))
          (v ((φ / (2 * Real.pi : ℝ) : ℝ) : AddCircle (1 : ℝ))) := by
        apply HasSum.congr_fun hseries
        intro k
        have hzmode := hmodezero k
        change 0 = 2 * (fourierCoeff
          (fun s ↦ (f (planeCirclePoint r s) : ℂ)) (k.val : ℤ)).re *
            Real.cos ((k.val : ℝ) * φ)
        have hcoeff : 2 * (fourierCoeff
            (fun s ↦ (f (planeCirclePoint r s) : ℂ)) (k.val : ℤ)).re =
            planarCosineCoefficient f r k.val := rfl
        rw [hcoeff, hzmode]
        simp
      have hvzero := hseries0.unique hasSum_zero
      have hpoint : f (planeCirclePoint r
          ((φ / (2 * Real.pi : ℝ) : ℝ) : AddCircle (1 : ℝ))) = 0 := by
        simpa [v] using hvzero
      simpa only [planeCirclePoint_angle] using hpoint
    have hpolar : (‖z‖ : ℂ) * Complex.exp (Complex.arg z * I) = z :=
      norm_mul_exp_arg_mul_I z
    simpa [r, φ] using hpolar ▸ hcircle
  have hboundaryZero : ∀ θ : AddCircle (1 : ℝ),
      f (planeCirclePoint 1 θ) = 0 := by
    intro θ
    have hreadoutAlongRadius : ContinuousOn
        (fun s : ℝ ↦ (f (planeCirclePoint (Real.exp s) θ) : ℂ)) (Ici 0) := by
      apply hreadoutBoundary.comp (continuous_id.prodMk continuous_const).continuousOn
      intro s hs
      exact ⟨hs, Set.mem_univ _⟩
    have hlim := (hreadoutAlongRadius.continuousWithinAt (by simp : (0 : ℝ) ∈ Ici 0)).tendsto
    have hfilter : 𝓝[Ioi 0] (0 : ℝ) ≤ 𝓝[Ici 0] 0 :=
      nhdsWithin_mono 0 (by intro s hs; change 0 < s at hs; exact le_of_lt hs)
    have hlim' : Tendsto
        (fun s : ℝ ↦ (f (planeCirclePoint (Real.exp s) θ) : ℂ))
        (𝓝[Ioi 0] 0) (𝓝 (f (planeCirclePoint 1 θ) : ℂ)) := by
      simpa using hlim.mono_left hfilter
    have hzeroEvent : ∀ᶠ s in 𝓝[Ioi 0] 0,
        f (planeCirclePoint (Real.exp s) θ) = 0 := by
      filter_upwards [self_mem_nhdsWithin] with s hs
      change 0 < s at hs
      have hn : 1 < ‖planeCirclePoint (Real.exp s) θ‖ := by
        rw [norm_planeCirclePoint, abs_of_pos (Real.exp_pos s)]
        exact Real.one_lt_exp_iff.mpr hs
      exact hzeroOutside _ hn
    have hlimZero : Tendsto
        (fun s : ℝ ↦ (f (planeCirclePoint (Real.exp s) θ) : ℂ))
        (𝓝[Ioi 0] 0) (𝓝 0) := by
      apply tendsto_const_nhds.congr'
      filter_upwards [hzeroEvent] with s hs
      exact_mod_cast hs.symm
    have hzero : (f (planeCirclePoint 1 θ) : ℂ) = 0 :=
      tendsto_nhds_unique hlim' hlimZero
    exact_mod_cast hzero
  intro z hz
  rcases lt_or_eq_of_le hz with hzOuter | hzBoundary
  · exact hzeroOutside z hzOuter
  · have hzNorm : ‖z‖ = 1 := hzBoundary.symm
    let θ : AddCircle (1 : ℝ) :=
      ((Complex.arg z / (2 * Real.pi : ℝ) : ℝ) : AddCircle (1 : ℝ))
    have hplane : planeCirclePoint 1 θ = z := by
      have hpolar := norm_mul_exp_arg_mul_I z
      rw [hzNorm] at hpolar
      calc
        planeCirclePoint 1 θ = (1 : ℂ) * Complex.exp (Complex.arg z * I) := by
          simpa [θ] using planeCirclePoint_angle 1 (Complex.arg z)
        _ = z := hpolar
    rw [← hplane]
    exact hboundaryZero θ


end SteklovLean.Costa
