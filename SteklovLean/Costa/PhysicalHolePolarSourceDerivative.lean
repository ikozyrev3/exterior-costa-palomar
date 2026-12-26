module

public import SteklovLean.Costa.ArticleRadialGraphFTC
public import SteklovLean.Costa.PhysicalHoleRadialFrontierGraph

@[expose] public section

/-! The actual weighted source has the expected radial and angular first
derivatives in the saddle-centered polar chart. The points and derivatives
are taken on the genuine open physical-hole lift. -/

noncomputable section
set_option maxHeartbeats 4000000
namespace SteklovLean.Costa

open scoped ContDiff Topology
open scoped NNReal

def costaPhysicalHoleActualLiftSource
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (α : ℝ≥0) (u : CostaPhysicalHoleWeightedSource hHM ε hε α) : ℂ → ℝ :=
  openLiftReading (costaPhysicalHoleInteriorLift ε)
    (costaPhysicalHoleInteriorReading ε)
    (localWeightedHolderScalarMultiplier (costaPhysicalHoleWeight hHM ε) u.val.1)

/-- The polar unit direction has the usual unit angular velocity. -/
theorem costaPolarUnitDirection_fderiv_one (θ : ℝ) :
    fderiv ℝ costaPolarUnitDirection θ 1 =
      (Complex.I : ℂ) • costaPolarUnitDirection θ := by
  have hdir : costaPolarUnitDirection = saddleUnitCircleDirection 1 := by
    funext t
    simp [costaPolarUnitDirection, saddleUnitCircleDirection, Complex.real_smul]
  rw [hdir]
  rw [saddleUnitCircleDirection_fderiv_one]
  simp [saddleUnitCircleDirection, Complex.real_smul]
  ring_nf
  simp [Complex.I_sq]

/-- The unit angular tangent rotates with velocity minus the radial unit
direction. -/
theorem costaPolarUnitDirection_tangent_hasDerivAt (θ : ℝ) :
    HasDerivAt (fun t : ℝ => (Complex.I : ℂ) • costaPolarUnitDirection t)
      (-costaPolarUnitDirection θ) θ := by
  have hsin : HasDerivAt (fun t : ℝ => -Real.sin t • (1 : ℂ))
      (-Real.cos θ • (1 : ℂ)) θ := by
    simpa using (Real.hasDerivAt_sin θ).neg.smul_const (1 : ℂ)
  have hcos : HasDerivAt (fun t : ℝ => Real.cos t • (Complex.I : ℂ))
      (-Real.sin θ • (Complex.I : ℂ)) θ :=
    (Real.hasDerivAt_cos θ).smul_const (Complex.I : ℂ)
  have hsum := hsin.add hcos
  have hfun : (fun t : ℝ => (Complex.I : ℂ) • costaPolarUnitDirection t) =
      (fun t : ℝ => -Real.sin t • (1 : ℂ) + Real.cos t • (Complex.I : ℂ)) := by
    funext t
    simp [costaPolarUnitDirection, Complex.real_smul]
    ring_nf
    rw [Complex.I_sq]
    ring
  have hderiv : -Real.cos θ • (1 : ℂ) + -Real.sin θ • (Complex.I : ℂ) =
      -costaPolarUnitDirection θ := by
    simp [costaPolarUnitDirection, Complex.real_smul]
    ring
  rw [hfun, ← hderiv]
  exact hsum

/-- Cartesian expansion of the actual polar radial unit vector. -/
theorem costaPolarUnitDirection_radial_expansion (θ : ℝ) :
    costaPolarUnitDirection θ =
      Real.cos θ • (1 : ℂ) + Real.sin θ • (Complex.I : ℂ) := by
  simp [costaPolarUnitDirection, Complex.real_smul]

/-- Cartesian expansion of the actual polar angular unit vector. -/
theorem costaPolarUnitDirection_tangent_expansion (θ : ℝ) :
    (Complex.I : ℂ) • costaPolarUnitDirection θ =
      -Real.sin θ • (1 : ℂ) + Real.cos θ • (Complex.I : ℂ) := by
  simp [costaPolarUnitDirection, Complex.real_smul]
  ring_nf
  rw [Complex.I_sq]
  ring

/-- A pair of real covectors has the same coordinate pairing in the polar
orthonormal frame and in the fixed Cartesian frame. -/
theorem costaPolarCovectorPairing_eq_coordinate_pairing
    (L M : ℂ →L[ℝ] ℝ) (θ : ℝ) :
    L (costaPolarUnitDirection θ) * M (costaPolarUnitDirection θ) +
        L ((Complex.I : ℂ) • costaPolarUnitDirection θ) *
          M ((Complex.I : ℂ) • costaPolarUnitDirection θ) =
      L 1 * M 1 + L Complex.I * M Complex.I := by
  have hLr : L (costaPolarUnitDirection θ) =
      Real.cos θ * L 1 + Real.sin θ * L Complex.I := by
    rw [costaPolarUnitDirection_radial_expansion]
    simp only [map_add, map_smul, smul_eq_mul]
  have hMr : M (costaPolarUnitDirection θ) =
      Real.cos θ * M 1 + Real.sin θ * M Complex.I := by
    rw [costaPolarUnitDirection_radial_expansion]
    simp only [map_add, map_smul, smul_eq_mul]
  have hLt : L ((Complex.I : ℂ) • costaPolarUnitDirection θ) =
      -Real.sin θ * L 1 + Real.cos θ * L Complex.I := by
    rw [costaPolarUnitDirection_tangent_expansion]
    simp only [map_add, map_smul, smul_eq_mul]
  have hMt : M ((Complex.I : ℂ) • costaPolarUnitDirection θ) =
      -Real.sin θ * M 1 + Real.cos θ * M Complex.I := by
    rw [costaPolarUnitDirection_tangent_expansion]
    simp only [map_add, map_smul, smul_eq_mul]
  have htrig := Real.cos_sq_add_sin_sq θ
  rw [hLr, hMr, hLt, hMt]
  calc
    _ = ((Real.cos θ)^2 + (Real.sin θ)^2) * (L 1 * M 1) +
        ((Real.cos θ)^2 + (Real.sin θ)^2) * (L Complex.I * M Complex.I) := by ring
    _ = _ := by rw [htrig]; ring

/-- The trace of a bilinear form is invariant under the actual polar frame
rotation, with no symmetry assumption on the bilinear form. -/
theorem costaPolarBilinearTrace_eq_coordinate_trace
    (H : ℂ →L[ℝ] (ℂ →L[ℝ] ℝ)) (θ : ℝ) :
    H (costaPolarUnitDirection θ) (costaPolarUnitDirection θ) +
        H ((Complex.I : ℂ) • costaPolarUnitDirection θ)
          ((Complex.I : ℂ) • costaPolarUnitDirection θ) =
      H 1 1 + H Complex.I Complex.I := by
  have htrig := Real.cos_sq_add_sin_sq θ
  calc
    _ = ((Real.cos θ)^2 + (Real.sin θ)^2) * H 1 1 +
        ((Real.cos θ)^2 + (Real.sin θ)^2) * H Complex.I Complex.I := by
      rw [costaPolarUnitDirection_tangent_expansion,
        costaPolarUnitDirection_radial_expansion]
      simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul]
      ring
    _ = _ := by rw [htrig]; ring

/-- Along an actual saddle-centered radial ray, the source derivative is the
stored first jet evaluated on the radial unit vector. -/
theorem costaPhysicalHolePolarSource_radial_hasDerivAt
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (α : ℝ≥0) (u : CostaPhysicalHoleWeightedSource hHM ε hε α)
    (r θ : ℝ)
    (hz : omega + r • costaPolarUnitDirection θ ∈ costaPhysicalHoleInteriorLift ε) :
    HasDerivAt
      (fun s : ℝ => costaPhysicalHoleActualLiftSource hHM ε hε α u
        (omega + s • costaPolarUnitDirection θ))
      (u.val.2.1 (costaPhysicalHoleInteriorReading ε
        ⟨omega + r • costaPolarUnitDirection θ, hz⟩)
        (costaPolarUnitDirection θ)) r := by
  let F := costaPhysicalHoleActualLiftSource hHM ε hε α u
  let z : ℂ := omega + r • costaPolarUnitDirection θ
  have hF : ContDiffAt ℝ 2 F z := by
    dsimp [F, costaPhysicalHoleActualLiftSource, z]
    exact (costaPhysicalHoleWeightedSource_contDiffOn hHM ε hε α u).contDiffAt
      ((costaPhysicalHoleInteriorLift_isOpen ε).mem_nhds hz)
  have hline : HasDerivAt
      (fun s : ℝ => omega + s • costaPolarUnitDirection θ)
      (costaPolarUnitDirection θ) r := by
    simpa only [one_smul, id_eq] using!
      ((hasDerivAt_id r).smul_const (costaPolarUnitDirection θ)).const_add omega
  have hchain := (hF.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt r hline
  have hz' : z ∈ costaPhysicalHoleInteriorLift ε := by simpa [z] using hz
  have hfd : fderiv ℝ F z =
      u.val.2.1 (costaPhysicalHoleInteriorReading ε ⟨z, hz'⟩) := by
    dsimp [F, costaPhysicalHoleActualLiftSource]
    exact weightedOpenC2Graph_fderiv α _ _ _ _ u ⟨z, hz'⟩
  have hcoef : (fderiv ℝ F z) (costaPolarUnitDirection θ) =
      u.val.2.1 (costaPhysicalHoleInteriorReading ε ⟨z, hz'⟩)
        (costaPolarUnitDirection θ) := by rw [hfd]
  rw [hcoef] at hchain
  have hAddComm : Real.instAddCommGroup = Real.normedAddCommGroup.toAddCommGroup := by
    ext x y
    rfl
  convert hchain using 1 <;> first
  | exact hAddComm
  | exact hAddComm.symm
  | rfl

/-- The radial derivative of the actual source's radial gradient component is
the genuine Hessian evaluated twice on the radial direction. -/
theorem costaPhysicalHolePolarSource_radialGradient_hasDerivAt
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (α : ℝ≥0) (u : CostaPhysicalHoleWeightedSource hHM ε hε α)
    (r θ : ℝ)
    (hz : omega + r • costaPolarUnitDirection θ ∈ costaPhysicalHoleInteriorLift ε) :
    HasDerivAt
      (fun s : ℝ => ContinuousLinearMap.apply ℝ (E' := ℂ) (Fₗ' := ℝ)
        (costaPolarUnitDirection θ)
        (openLiftReading (costaPhysicalHoleInteriorLift ε)
          (costaPhysicalHoleInteriorReading ε) u.val.2.1
          (omega + s • costaPolarUnitDirection θ)))
      (scaledLocalHolderToContinuous α (costaPhysicalHoleWeight hHM ε)
        (costaPhysicalHoleWeight_pos hHM ε hε) u.val.2.2
        (costaPhysicalHoleInteriorReading ε
          ⟨omega + r • costaPolarUnitDirection θ, hz⟩)
        (costaPolarUnitDirection θ) (costaPolarUnitDirection θ)) r := by
  let F := openLiftReading (costaPhysicalHoleInteriorLift ε)
    (costaPhysicalHoleInteriorReading ε) u.val.2.1
  let z : ℂ := omega + r • costaPolarUnitDirection θ
  let q : costaPhysicalHoleInteriorLift ε := ⟨z, by simpa [z] using hz⟩
  let H := scaledLocalHolderToContinuous α (costaPhysicalHoleWeight hHM ε)
    (costaPhysicalHoleWeight_pos hHM ε hε) u.val.2.2
  have hF : HasFDerivAt F (H (costaPhysicalHoleInteriorReading ε q)) z := by
    dsimp [F, H]
    exact weightedOpenC2Graph_second_derivative α _ _ _ _ u q
  have hline : HasDerivAt
      (fun s : ℝ => omega + s • costaPolarUnitDirection θ)
      (costaPolarUnitDirection θ) r := by
    simpa only [one_smul, id_eq] using!
      ((hasDerivAt_id r).smul_const (costaPolarUnitDirection θ)).const_add omega
  have hgrad := hF.comp_hasDerivAt r hline
  let ev := ContinuousLinearMap.apply ℝ (E' := ℂ) (Fₗ' := ℝ)
    (costaPolarUnitDirection θ)
  have hEval := ev.hasFDerivAt.comp_hasDerivAt r hgrad
  have hAddComm : Real.instAddCommGroup = Real.normedAddCommGroup.toAddCommGroup := by
    ext x y
    rfl
  convert hEval using 1 <;> first
  | exact hAddComm
  | exact hAddComm.symm
  | rfl

/-- Differentiating the angular component of the actual source gradient
includes the Hessian in the tangent direction and the rotation of that
direction along the circle. -/
theorem costaPhysicalHolePolarSource_angularGradientPairing_hasDerivAt
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (α : ℝ≥0) (u : CostaPhysicalHoleWeightedSource hHM ε hε α)
    (r θ : ℝ)
    (hz : omega + r • costaPolarUnitDirection θ ∈ costaPhysicalHoleInteriorLift ε) :
    HasDerivAt
      (fun t : ℝ => ContinuousLinearMap.apply ℝ (E' := ℂ) (Fₗ' := ℝ)
        ((Complex.I : ℂ) • costaPolarUnitDirection t)
        (openLiftReading (costaPhysicalHoleInteriorLift ε)
          (costaPhysicalHoleInteriorReading ε) u.val.2.1
          (omega + r • costaPolarUnitDirection t)))
      (scaledLocalHolderToContinuous α (costaPhysicalHoleWeight hHM ε)
        (costaPhysicalHoleWeight_pos hHM ε hε) u.val.2.2
        (costaPhysicalHoleInteriorReading ε
          ⟨omega + r • costaPolarUnitDirection θ, hz⟩)
        (r • ((Complex.I : ℂ) • costaPolarUnitDirection θ))
        ((Complex.I : ℂ) • costaPolarUnitDirection θ) -
        (openLiftReading (costaPhysicalHoleInteriorLift ε)
          (costaPhysicalHoleInteriorReading ε) u.val.2.1
          (omega + r • costaPolarUnitDirection θ)
          (costaPolarUnitDirection θ))) θ := by
  let F := openLiftReading (costaPhysicalHoleInteriorLift ε)
    (costaPhysicalHoleInteriorReading ε) u.val.2.1
  let z : ℂ := omega + r • costaPolarUnitDirection θ
  let q : costaPhysicalHoleInteriorLift ε := ⟨z, by simpa [z] using hz⟩
  let H := scaledLocalHolderToContinuous α (costaPhysicalHoleWeight hHM ε)
    (costaPhysicalHoleWeight_pos hHM ε hε) u.val.2.2
  have hF : HasFDerivAt F (H (costaPhysicalHoleInteriorReading ε q)) z := by
    dsimp [F, H]
    exact weightedOpenC2Graph_second_derivative α _ _ _ _ u q
  have hdir : HasDerivAt costaPolarUnitDirection
      ((Complex.I : ℂ) • costaPolarUnitDirection θ) θ := by
    have hd := (costaPolarUnitDirection_contDiffAt θ).differentiableAt
      (by norm_num) |>.hasDerivAt
    rw [← fderiv_apply_one_eq_deriv, costaPolarUnitDirection_fderiv_one] at hd
    exact hd
  have hcircle : HasDerivAt
      (fun t : ℝ => omega + r • costaPolarUnitDirection t)
      (r • ((Complex.I : ℂ) • costaPolarUnitDirection θ)) θ := by
    simpa only [one_smul, id_eq] using!
      (hdir.const_smul r).const_add omega
  have hFcircle := hF.comp_hasDerivAt θ hcircle
  have hpair := hFcircle.prodMk (costaPolarUnitDirection_tangent_hasDerivAt θ)
  have heval : IsBoundedBilinearMap ℝ
      (fun p : (ℂ →L[ℝ] ℝ) × ℂ => p.1 p.2) := isBoundedBilinearMap_apply
  have hresult := heval.hasFDerivAt
      (F z, (Complex.I : ℂ) • costaPolarUnitDirection θ) |>.comp_hasDerivAt θ hpair
  have hAddComm : Real.instAddCommGroup = Real.normedAddCommGroup.toAddCommGroup := by
    ext x y
    rfl
  convert hresult using 1 <;> try first
    | rfl
    | exact hAddComm
    | exact hAddComm.symm
  simp [IsBoundedBilinearMap.deriv_apply, z, q, H, F]
  ring

/-- The actual Green vector field's radial component in the saddle-centered
polar chart: `v` times the radial derivative of `u`. -/
def costaPhysicalHolePolarRadialFluxField
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (α : ℝ≥0) (u v : CostaPhysicalHoleWeightedSource hHM ε hε α) : ℝ × ℝ → ℝ :=
  fun p => costaPhysicalHoleActualLiftSource hHM ε hε α v
      (omega + p.2 • costaPolarUnitDirection p.1) *
    ContinuousLinearMap.apply ℝ (E' := ℂ) (Fₗ' := ℝ)
      (costaPolarUnitDirection p.1)
      (openLiftReading (costaPhysicalHoleInteriorLift ε)
        (costaPhysicalHoleInteriorReading ε) u.val.2.1
        (omega + p.2 • costaPolarUnitDirection p.1))

/-- The radial Green field is jointly C1 in angle and radius on the open
physical-hole lift. -/
theorem costaPhysicalHolePolarRadialFluxField_contDiffAt
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (α : ℝ≥0) (u v : CostaPhysicalHoleWeightedSource hHM ε hε α)
    (θ r : ℝ)
    (hz : omega + r • costaPolarUnitDirection θ ∈ costaPhysicalHoleInteriorLift ε) :
    ContDiffAt ℝ 1 (costaPhysicalHolePolarRadialFluxField hHM ε hε α u v)
      (θ, r) := by
  let p : ℝ × ℝ := (θ, r)
  let Z : ℝ × ℝ → ℂ := fun x => omega + x.2 • costaPolarUnitDirection x.1
  let F := costaPhysicalHoleActualLiftSource hHM ε hε α v
  let U := costaPhysicalHoleActualLiftSource hHM ε hε α u
  let G := openLiftReading (costaPhysicalHoleInteriorLift ε)
    (costaPhysicalHoleInteriorReading ε) u.val.2.1
  let D : ℝ → ℂ := costaPolarUnitDirection
  let E : (ℂ →L[ℝ] ℝ) × ℂ → ℝ := fun x => x.1 x.2
  let P : ℝ × ℝ → ℝ := costaPhysicalHolePolarRadialFluxField hHM ε hε α u v
  have hdir : ContDiff ℝ ∞ costaPolarUnitDirection := by
    rw [contDiff_iff_contDiffAt]
    exact fun t => costaPolarUnitDirection_contDiffAt t
  have hZ : ContDiff ℝ ∞ Z := by
    change ContDiff ℝ ∞
      (fun x : ℝ × ℝ => omega + x.2 • costaPolarUnitDirection x.1)
    exact contDiff_const.add (contDiff_snd.smul (hdir.comp contDiff_fst))
  have hz' : Z p ∈ costaPhysicalHoleInteriorLift ε := by
    simpa [Z, p] using hz
  have hFAt : ContDiffAt ℝ 2 F (Z p) := by
    dsimp [F, Z, p]
    exact (costaPhysicalHoleWeightedSource_contDiffOn hHM ε hε α v).contDiffAt
      ((costaPhysicalHoleInteriorLift_isOpen ε).mem_nhds hz)
  have hUAt : ContDiffAt ℝ 2 U (Z p) := by
    dsimp [U, Z, p]
    exact (costaPhysicalHoleWeightedSource_contDiffOn hHM ε hε α u).contDiffAt
      ((costaPhysicalHoleInteriorLift_isOpen ε).mem_nhds hz)
  have hUderiv : ContDiffAt ℝ 1 (fderiv ℝ U) (Z p) :=
    hUAt.fderiv_right (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2)
  have hGeq : fderiv ℝ U =ᶠ[𝓝 (Z p)] G := by
    filter_upwards [(costaPhysicalHoleInteriorLift_isOpen ε).mem_nhds hz'] with z hz₀
    have hfd := weightedOpenC2Graph_fderiv α _ _ _ _ u ⟨z, hz₀⟩
    have hfd' : fderiv ℝ U z =
        u.val.2.1 (costaPhysicalHoleInteriorReading ε ⟨z, hz₀⟩) := by
      simpa [U, costaPhysicalHoleActualLiftSource] using hfd
    calc
      fderiv ℝ U z = u.val.2.1
          (costaPhysicalHoleInteriorReading ε ⟨z, hz₀⟩) := hfd'
      _ = G z := by
        change u.val.2.1 (costaPhysicalHoleInteriorReading ε ⟨z, hz₀⟩) =
          openLiftReading (costaPhysicalHoleInteriorLift ε)
            (costaPhysicalHoleInteriorReading ε) u.val.2.1
            (⟨z, hz₀⟩ : costaPhysicalHoleInteriorLift ε).val
        rw [openLiftReading_mem (costaPhysicalHoleInteriorLift ε)
          (costaPhysicalHoleInteriorReading ε) u.val.2.1 ⟨z, hz₀⟩]
  have hGAt : ContDiffAt ℝ 1 G (Z p) := hUderiv.congr_of_eventuallyEq hGeq.symm
  have hZAt : ContDiffAt ℝ 1 Z p :=
    (hZ.contDiffAt (x := p)).of_le (by norm_num : (1 : ℕ∞ω) ≤ ∞)
  have hDAt : ContDiffAt ℝ 1 D θ :=
    (costaPolarUnitDirection_contDiffAt θ).of_le (by norm_num : (1 : ℕ∞ω) ≤ ∞)
  have hFAt1 : ContDiffAt ℝ 1 F (Z p) :=
    hFAt.of_le (by norm_num : (1 : ℕ∞ω) ≤ 2)
  have hFcomp : ContDiffAt ℝ 1 (fun x : ℝ × ℝ => F (Z x)) p :=
    hFAt1.comp p hZAt
  have hGcomp : ContDiffAt ℝ 1 (fun x : ℝ × ℝ => G (Z x)) p :=
    hGAt.comp p hZAt
  have hDcomp : ContDiffAt ℝ 1 (fun x : ℝ × ℝ => D x.1) p :=
    ContDiffAt.comp (x := p) (f := Prod.fst) (g := D)
      (hg := hDAt) (hf := contDiffAt_fst)
  have hEval : ContDiffAt ℝ 1
      (fun x : ℝ × ℝ => E (G (Z x), D x.1)) p := by
    have hpair := hGcomp.prodMk hDcomp
    have hbil : IsBoundedBilinearMap ℝ
        (fun x : (ℂ →L[ℝ] ℝ) × ℂ => x.1 x.2) := isBoundedBilinearMap_apply
    have heAt : ContDiffAt ℝ 1 E (G (Z p), D θ) :=
      (hbil.contDiff.contDiffAt (x := (G (Z p), D θ))).of_le
        (by norm_num : (1 : ℕ∞ω) ≤ ∞)
    exact heAt.comp p hpair
  change ContDiffAt ℝ 1
    (fun x : ℝ × ℝ => F (Z x) * E (G (Z x), D x.1)) p
  exact hFcomp.mul hEval


/-- Differentiating the actual polar radial flux field gives the product of
the actual radial gradients plus the actual source value times its radial
Hessian entry. -/
theorem costaPhysicalHolePolarRadialFluxField_hasDerivAt
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (α : ℝ≥0) (u v : CostaPhysicalHoleWeightedSource hHM ε hε α)
    (r θ : ℝ)
    (hz : omega + r • costaPolarUnitDirection θ ∈ costaPhysicalHoleInteriorLift ε) :
    HasDerivAt
      (fun s : ℝ => costaPhysicalHolePolarRadialFluxField hHM ε hε α u v (θ, s))
      ((v.val.2.1 (costaPhysicalHoleInteriorReading ε
          ⟨omega + r • costaPolarUnitDirection θ, hz⟩)
          (costaPolarUnitDirection θ)) *
        (u.val.2.1 (costaPhysicalHoleInteriorReading ε
          ⟨omega + r • costaPolarUnitDirection θ, hz⟩)
          (costaPolarUnitDirection θ)) +
        costaPhysicalHoleActualLiftSource hHM ε hε α v
          (omega + r • costaPolarUnitDirection θ) *
        scaledLocalHolderToContinuous α (costaPhysicalHoleWeight hHM ε)
          (costaPhysicalHoleWeight_pos hHM ε hε) u.val.2.2
          (costaPhysicalHoleInteriorReading ε
            ⟨omega + r • costaPolarUnitDirection θ, hz⟩)
          (costaPolarUnitDirection θ) (costaPolarUnitDirection θ)) r := by
  let ray : ℝ → ℂ := fun s => omega + s • costaPolarUnitDirection θ
  let q : costaPhysicalHoleInteriorLift ε := ⟨ray r, by simpa [ray] using hz⟩
  let ev := ContinuousLinearMap.apply ℝ (E' := ℂ) (Fₗ' := ℝ)
    (costaPolarUnitDirection θ)
  have hv := costaPhysicalHolePolarSource_radial_hasDerivAt
    hHM ε hε α v r θ (by simpa [ray] using hz)
  have hu := costaPhysicalHolePolarSource_radialGradient_hasDerivAt
    hHM ε hε α u r θ (by simpa [ray] using hz)
  have hprod := hv.mul hu
  have hgrad : ev (openLiftReading (costaPhysicalHoleInteriorLift ε)
      (costaPhysicalHoleInteriorReading ε) u.val.2.1 (ray r)) =
      u.val.2.1 (costaPhysicalHoleInteriorReading ε q)
        (costaPolarUnitDirection θ) := by
    change ev ((openLiftReading (costaPhysicalHoleInteriorLift ε)
      (costaPhysicalHoleInteriorReading ε) u.val.2.1) q.val) = _
    rw [openLiftReading_mem (costaPhysicalHoleInteriorLift ε)
      (costaPhysicalHoleInteriorReading ε) u.val.2.1 q]
    rfl
  rw [hgrad] at hprod
  change HasDerivAt
    (fun s : ℝ => costaPhysicalHoleActualLiftSource hHM ε hε α v (ray s) *
      ev (openLiftReading (costaPhysicalHoleInteriorLift ε)
        (costaPhysicalHoleInteriorReading ε) u.val.2.1 (ray s))) _ r at hprod
  convert hprod using 1
  simp [costaPhysicalHolePolarRadialFluxField, ray, ev]

/-- Along a fixed-radius circle in the actual saddle-centered chart, the
source derivative is its stored first jet evaluated on the angular velocity. -/
theorem costaPhysicalHolePolarSource_angular_hasDerivAt
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (α : ℝ≥0) (u : CostaPhysicalHoleWeightedSource hHM ε hε α)
    (r θ : ℝ)
    (hz : omega + r • costaPolarUnitDirection θ ∈ costaPhysicalHoleInteriorLift ε) :
    HasDerivAt
      (fun t : ℝ => costaPhysicalHoleActualLiftSource hHM ε hε α u
        (omega + r • costaPolarUnitDirection t))
      (u.val.2.1 (costaPhysicalHoleInteriorReading ε
        ⟨omega + r • costaPolarUnitDirection θ, hz⟩)
        (r • ((Complex.I : ℂ) • costaPolarUnitDirection θ))) θ := by
  let F := costaPhysicalHoleActualLiftSource hHM ε hε α u
  let z : ℂ := omega + r • costaPolarUnitDirection θ
  have hF : ContDiffAt ℝ 2 F z := by
    dsimp [F, costaPhysicalHoleActualLiftSource, z]
    exact (costaPhysicalHoleWeightedSource_contDiffOn hHM ε hε α u).contDiffAt
      ((costaPhysicalHoleInteriorLift_isOpen ε).mem_nhds hz)
  have hdir : HasDerivAt costaPolarUnitDirection
      (fderiv ℝ costaPolarUnitDirection θ 1) θ := by
    exact (costaPolarUnitDirection_contDiffAt θ).differentiableAt
      (by norm_num) |>.hasDerivAt
  rw [costaPolarUnitDirection_fderiv_one] at hdir
  have hcircle : HasDerivAt
      (fun t : ℝ => omega + r • costaPolarUnitDirection t)
      (r • ((Complex.I : ℂ) • costaPolarUnitDirection θ)) θ := by
    simpa only [one_smul, id_eq] using!
      (hdir.const_smul r).const_add omega
  have hchain := (hF.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt θ hcircle
  have hz' : z ∈ costaPhysicalHoleInteriorLift ε := by simpa [z] using hz
  have hfd : fderiv ℝ F z =
      u.val.2.1 (costaPhysicalHoleInteriorReading ε ⟨z, hz'⟩) := by
    dsimp [F, costaPhysicalHoleActualLiftSource]
    exact weightedOpenC2Graph_fderiv α _ _ _ _ u ⟨z, hz'⟩
  have hcoef : (fderiv ℝ F z) (r • ((Complex.I : ℂ) • costaPolarUnitDirection θ)) =
      u.val.2.1 (costaPhysicalHoleInteriorReading ε ⟨z, hz'⟩)
        (r • ((Complex.I : ℂ) • costaPolarUnitDirection θ)) := by rw [hfd]
  rw [hcoef] at hchain
  have hAddComm : Real.instAddCommGroup = Real.normedAddCommGroup.toAddCommGroup := by
    ext x y
    rfl
  convert hchain using 1 <;> first
  | exact hAddComm
  | exact hAddComm.symm
  | rfl


/-- The actual polar angular Green field: the second-source reading times the
first source gradient along the unit angular tangent. -/
def costaPhysicalHolePolarAngularFluxField
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (α : ℝ≥0) (u v : CostaPhysicalHoleWeightedSource hHM ε hε α) : ℝ × ℝ → ℝ :=
  fun p => costaPhysicalHoleActualLiftSource hHM ε hε α v
      (omega + p.2 • costaPolarUnitDirection p.1) *
    ContinuousLinearMap.apply ℝ (E' := ℂ) (Fₗ' := ℝ)
      ((Complex.I : ℂ) • costaPolarUnitDirection p.1)
      (openLiftReading (costaPhysicalHoleInteriorLift ε)
        (costaPhysicalHoleInteriorReading ε) u.val.2.1
        (omega + p.2 • costaPolarUnitDirection p.1))

/-- On the genuine open carrier, both polar Green fluxes are exactly the
closed-carrier source trace paired with the stored actual source gradient.
This identifies the trace to use at the physical frontier without using the
zero extension of an open-lift reading there. -/
theorem costaPhysicalHolePolarGreenFluxFields_eq_carrier
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (α : ℝ≥0) (u v : CostaPhysicalHoleWeightedSource hHM ε hε α)
    (q : costaPhysicalHoleInteriorLift ε) (r θ : ℝ)
    (hq : q.val = omega + r • costaPolarUnitDirection θ) :
    costaPhysicalHolePolarRadialFluxField hHM ε hε α u v (θ, r) =
        costaPhysicalHoleWeightedSourceValue hHM ε hε α v
          (costaPhysicalHoleInteriorReading ε q) *
          u.val.2.1 (costaPhysicalHoleInteriorReading ε q)
            (costaPolarUnitDirection θ) ∧
      costaPhysicalHolePolarAngularFluxField hHM ε hε α u v (θ, r) =
        costaPhysicalHoleWeightedSourceValue hHM ε hε α v
          (costaPhysicalHoleInteriorReading ε q) *
          u.val.2.1 (costaPhysicalHoleInteriorReading ε q)
            ((Complex.I : ℂ) • costaPolarUnitDirection θ) := by
  have hsource : costaPhysicalHoleActualLiftSource hHM ε hε α v q.val =
      costaPhysicalHoleWeightedSourceValue hHM ε hε α v
        (costaPhysicalHoleInteriorReading ε q) := by
    change openLiftReading (costaPhysicalHoleInteriorLift ε)
        (costaPhysicalHoleInteriorReading ε)
        (localWeightedHolderScalarMultiplier (costaPhysicalHoleWeight hHM ε)
          v.val.1) q.val = _
    rw [openLiftReading_mem (costaPhysicalHoleInteriorLift ε)
      (costaPhysicalHoleInteriorReading ε)
      (localWeightedHolderScalarMultiplier (costaPhysicalHoleWeight hHM ε)
        v.val.1) q]
    rfl
  have hgradient : openLiftReading (costaPhysicalHoleInteriorLift ε)
      (costaPhysicalHoleInteriorReading ε) u.val.2.1 q.val =
        u.val.2.1 (costaPhysicalHoleInteriorReading ε q) := by
    rw [openLiftReading_mem (costaPhysicalHoleInteriorLift ε)
      (costaPhysicalHoleInteriorReading ε) u.val.2.1 q]
  constructor
  · change costaPhysicalHoleActualLiftSource hHM ε hε α v
        (omega + r • costaPolarUnitDirection θ) *
      ContinuousLinearMap.apply ℝ (E' := ℂ) (Fₗ' := ℝ)
        (costaPolarUnitDirection θ)
        (openLiftReading (costaPhysicalHoleInteriorLift ε)
          (costaPhysicalHoleInteriorReading ε) u.val.2.1
          (omega + r • costaPolarUnitDirection θ)) = _
    rw [← hq, hsource, hgradient]
    rfl
  · change costaPhysicalHoleActualLiftSource hHM ε hε α v
        (omega + r • costaPolarUnitDirection θ) *
      ContinuousLinearMap.apply ℝ (E' := ℂ) (Fₗ' := ℝ)
        ((Complex.I : ℂ) • costaPolarUnitDirection θ)
        (openLiftReading (costaPhysicalHoleInteriorLift ε)
          (costaPhysicalHoleInteriorReading ε) u.val.2.1
          (omega + r • costaPolarUnitDirection θ)) = _
    rw [← hq, hsource, hgradient]
    rfl

/-- The angular derivative of the actual polar Green field records both the
radial motion of the sampling point and the rotation of the unit tangent. -/
theorem costaPhysicalHolePolarAngularFluxField_hasDerivAt
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (α : ℝ≥0) (u v : CostaPhysicalHoleWeightedSource hHM ε hε α)
    (r θ : ℝ)
    (hz : omega + r • costaPolarUnitDirection θ ∈ costaPhysicalHoleInteriorLift ε) :
    HasDerivAt
      (fun t : ℝ => costaPhysicalHolePolarAngularFluxField hHM ε hε α u v (t, r))
      ((v.val.2.1 (costaPhysicalHoleInteriorReading ε
          ⟨omega + r • costaPolarUnitDirection θ, hz⟩)
          (r • ((Complex.I : ℂ) • costaPolarUnitDirection θ))) *
        (openLiftReading (costaPhysicalHoleInteriorLift ε)
          (costaPhysicalHoleInteriorReading ε) u.val.2.1
          (omega + r • costaPolarUnitDirection θ)
          ((Complex.I : ℂ) • costaPolarUnitDirection θ)) +
        costaPhysicalHoleActualLiftSource hHM ε hε α v
          (omega + r • costaPolarUnitDirection θ) *
        (scaledLocalHolderToContinuous α (costaPhysicalHoleWeight hHM ε)
          (costaPhysicalHoleWeight_pos hHM ε hε) u.val.2.2
          (costaPhysicalHoleInteriorReading ε
            ⟨omega + r • costaPolarUnitDirection θ, hz⟩)
          (r • ((Complex.I : ℂ) • costaPolarUnitDirection θ))
          ((Complex.I : ℂ) • costaPolarUnitDirection θ) -
        (openLiftReading (costaPhysicalHoleInteriorLift ε)
          (costaPhysicalHoleInteriorReading ε) u.val.2.1
          (omega + r • costaPolarUnitDirection θ)
          (costaPolarUnitDirection θ)))) θ := by
  let ray : ℝ → ℂ := fun t => omega + r • costaPolarUnitDirection t
  let ev : (ℂ →L[ℝ] ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.apply ℝ (E' := ℂ) (Fₗ' := ℝ)
      ((Complex.I : ℂ) • costaPolarUnitDirection θ)
  have hv := costaPhysicalHolePolarSource_angular_hasDerivAt
    hHM ε hε α v r θ (by simpa [ray] using hz)
  have hu := costaPhysicalHolePolarSource_angularGradientPairing_hasDerivAt
    hHM ε hε α u r θ (by simpa [ray] using hz)
  have hprod := hv.mul hu
  convert hprod using 1 <;> rfl


/-- The angular Green field is genuinely Fréchet differentiable in both
polar coordinates at every point whose lifted point lies in the open
physical-hole domain. The proof uses the actual C2 source graph and its
continuous Hessian jet. -/
theorem costaPhysicalHolePolarAngularFluxField_contDiffAt
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (α : ℝ≥0) (u v : CostaPhysicalHoleWeightedSource hHM ε hε α)
    (θ r : ℝ)
    (hz : omega + r • costaPolarUnitDirection θ ∈ costaPhysicalHoleInteriorLift ε) :
    ContDiffAt ℝ 1 (costaPhysicalHolePolarAngularFluxField hHM ε hε α u v)
      (θ, r) := by
  let p : ℝ × ℝ := (θ, r)
  let Z : ℝ × ℝ → ℂ := fun x => omega + x.2 • costaPolarUnitDirection x.1
  let F := costaPhysicalHoleActualLiftSource hHM ε hε α v
  let U := costaPhysicalHoleActualLiftSource hHM ε hε α u
  let G := openLiftReading (costaPhysicalHoleInteriorLift ε)
    (costaPhysicalHoleInteriorReading ε) u.val.2.1
  let T : ℝ → ℂ := fun t => (Complex.I : ℂ) • costaPolarUnitDirection t
  let E : (ℂ →L[ℝ] ℝ) × ℂ → ℝ := fun x => x.1 x.2
  let B : ℝ × ℝ → ℝ := costaPhysicalHolePolarAngularFluxField hHM ε hε α u v
  have hdir : ContDiff ℝ ∞ costaPolarUnitDirection := by
    rw [contDiff_iff_contDiffAt]
    exact fun t => costaPolarUnitDirection_contDiffAt t
  have hZ : ContDiff ℝ ∞ Z := by
    change ContDiff ℝ ∞
      (fun x : ℝ × ℝ => omega + x.2 • costaPolarUnitDirection x.1)
    exact contDiff_const.add (contDiff_snd.smul (hdir.comp contDiff_fst))
  have hT : ContDiff ℝ ∞ T := by
    change ContDiff ℝ ∞
      (fun t : ℝ => Complex.I * costaPolarUnitDirection t)
    exact contDiff_const.mul hdir
  have hz' : Z p ∈ costaPhysicalHoleInteriorLift ε := by
    simpa [Z, p] using hz
  have hFAt : ContDiffAt ℝ 2 F (Z p) := by
    dsimp [F, Z, p]
    exact (costaPhysicalHoleWeightedSource_contDiffOn hHM ε hε α v).contDiffAt
      ((costaPhysicalHoleInteriorLift_isOpen ε).mem_nhds hz)
  have hUAt : ContDiffAt ℝ 2 U (Z p) := by
    dsimp [U, Z, p]
    exact (costaPhysicalHoleWeightedSource_contDiffOn hHM ε hε α u).contDiffAt
      ((costaPhysicalHoleInteriorLift_isOpen ε).mem_nhds hz)
  have hUderiv : ContDiffAt ℝ 1 (fderiv ℝ U) (Z p) :=
    hUAt.fderiv_right (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2)
  have hGeq : fderiv ℝ U =ᶠ[𝓝 (Z p)] G := by
    filter_upwards [(costaPhysicalHoleInteriorLift_isOpen ε).mem_nhds hz'] with z hz₀
    have hfd := weightedOpenC2Graph_fderiv α _ _ _ _ u ⟨z, hz₀⟩
    have hfd' : fderiv ℝ U z =
        u.val.2.1 (costaPhysicalHoleInteriorReading ε ⟨z, hz₀⟩) := by
      simpa [U, costaPhysicalHoleActualLiftSource] using hfd
    calc
      fderiv ℝ U z = u.val.2.1
          (costaPhysicalHoleInteriorReading ε ⟨z, hz₀⟩) := hfd'
      _ = G z := by
        change u.val.2.1 (costaPhysicalHoleInteriorReading ε ⟨z, hz₀⟩) =
          openLiftReading (costaPhysicalHoleInteriorLift ε)
            (costaPhysicalHoleInteriorReading ε) u.val.2.1
            (⟨z, hz₀⟩ : costaPhysicalHoleInteriorLift ε).val
        rw [openLiftReading_mem (costaPhysicalHoleInteriorLift ε)
          (costaPhysicalHoleInteriorReading ε) u.val.2.1 ⟨z, hz₀⟩]
  have hGAt : ContDiffAt ℝ 1 G (Z p) := hUderiv.congr_of_eventuallyEq hGeq.symm
  have hZAt : ContDiffAt ℝ 1 Z p :=
    (hZ.contDiffAt (x := p)).of_le (by norm_num : (1 : ℕ∞ω) ≤ ∞)
  have hTAt : ContDiffAt ℝ 1 T θ :=
    (hT.contDiffAt (x := θ)).of_le (by norm_num : (1 : ℕ∞ω) ≤ ∞)
  have hFAt1 : ContDiffAt ℝ 1 F (Z p) :=
    hFAt.of_le (by norm_num : (1 : ℕ∞ω) ≤ 2)
  have hFcomp : ContDiffAt ℝ 1 (fun x : ℝ × ℝ => F (Z x)) p :=
    hFAt1.comp p hZAt
  have hGcomp : ContDiffAt ℝ 1 (fun x : ℝ × ℝ => G (Z x)) p :=
    hGAt.comp p hZAt
  have hTcomp : ContDiffAt ℝ 1 (fun x : ℝ × ℝ => T x.1) p :=
    ContDiffAt.comp (x := p) (f := Prod.fst) (g := T)
      (hg := hTAt) (hf := contDiffAt_fst)
  have hEval : ContDiffAt ℝ 1 (fun x : ℝ × ℝ => E (G (Z x), T x.1)) p := by
    have hpair := hGcomp.prodMk hTcomp
    have hbil : IsBoundedBilinearMap ℝ
        (fun x : (ℂ →L[ℝ] ℝ) × ℂ => x.1 x.2) := isBoundedBilinearMap_apply
    have heAt : ContDiffAt ℝ 1 E (G (Z p), T θ) :=
      (hbil.contDiff.contDiffAt (x := (G (Z p), T θ))).of_le
        (by norm_num : (1 : ℕ∞ω) ≤ ∞)
    have he := heAt.comp p hpair
    change ContDiffAt ℝ 1
      ((fun y : (ℂ →L[ℝ] ℝ) × ℂ => y.1 y.2) ∘
        (fun x : ℝ × ℝ => (G (Z x), T x.1))) p
    exact he
  have hBcont : ContDiffAt ℝ 1 B p := by
    change ContDiffAt ℝ 1 (fun x : ℝ × ℝ => F (Z x) * E (G (Z x), T x.1)) p
    exact hFcomp.mul hEval
  exact hBcont

/-- Fréchet derivative form of the local C1 regularity of the actual angular
Green field. -/
theorem costaPhysicalHolePolarAngularFluxField_hasFDerivAt
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (α : ℝ≥0) (u v : CostaPhysicalHoleWeightedSource hHM ε hε α)
    (θ r : ℝ)
    (hz : omega + r • costaPolarUnitDirection θ ∈ costaPhysicalHoleInteriorLift ε) :
    HasFDerivAt (costaPhysicalHolePolarAngularFluxField hHM ε hε α u v)
      (fderiv ℝ (costaPhysicalHolePolarAngularFluxField hHM ε hε α u v) (θ, r))
      (θ, r) := by
  exact (costaPhysicalHolePolarAngularFluxField_contDiffAt
    hHM ε hε α u v θ r hz).differentiableAt (by norm_num) |>.hasFDerivAt


/-- Pointwise polar divergence identity for the two actual weighted sources.
The identity is proved on the genuine open physical-hole lift, before any
sector or cell integration is used. -/
theorem costaPhysicalHolePolarGreen_bulkIdentity
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (α : ℝ≥0) (u v : CostaPhysicalHoleWeightedSource hHM ε hε α)
    (r θ : ℝ)
    (hz : omega + r • costaPolarUnitDirection θ ∈ costaPhysicalHoleInteriorLift ε) :
    costaPhysicalHolePolarRadialFluxField hHM ε hε α u v (θ, r) +
        r * deriv (fun s : ℝ =>
          costaPhysicalHolePolarRadialFluxField hHM ε hε α u v (θ, s)) r +
        deriv (fun t : ℝ =>
          costaPhysicalHolePolarAngularFluxField hHM ε hε α u v (t, r)) θ =
      r * ((u.val.2.1 (costaPhysicalHoleInteriorReading ε
            ⟨omega + r • costaPolarUnitDirection θ, hz⟩)
            (costaPolarUnitDirection θ)) *
          (v.val.2.1 (costaPhysicalHoleInteriorReading ε
            ⟨omega + r • costaPolarUnitDirection θ, hz⟩)
            (costaPolarUnitDirection θ)) +
        (u.val.2.1 (costaPhysicalHoleInteriorReading ε
            ⟨omega + r • costaPolarUnitDirection θ, hz⟩)
            ((Complex.I : ℂ) • costaPolarUnitDirection θ)) *
          (v.val.2.1 (costaPhysicalHoleInteriorReading ε
            ⟨omega + r • costaPolarUnitDirection θ, hz⟩)
            ((Complex.I : ℂ) • costaPolarUnitDirection θ)) +
        costaPhysicalHoleActualLiftSource hHM ε hε α v
          (omega + r • costaPolarUnitDirection θ) *
          (scaledLocalHolderToContinuous α (costaPhysicalHoleWeight hHM ε)
            (costaPhysicalHoleWeight_pos hHM ε hε) u.val.2.2
            (costaPhysicalHoleInteriorReading ε
              ⟨omega + r • costaPolarUnitDirection θ, hz⟩)
            (costaPolarUnitDirection θ) (costaPolarUnitDirection θ) +
           scaledLocalHolderToContinuous α (costaPhysicalHoleWeight hHM ε)
            (costaPhysicalHoleWeight_pos hHM ε hε) u.val.2.2
            (costaPhysicalHoleInteriorReading ε
              ⟨omega + r • costaPolarUnitDirection θ, hz⟩)
            ((Complex.I : ℂ) • costaPolarUnitDirection θ)
            ((Complex.I : ℂ) • costaPolarUnitDirection θ))) := by
  let q : costaPhysicalHoleInteriorLift ε :=
    ⟨omega + r • costaPolarUnitDirection θ, hz⟩
  let z : ℂ := omega + r • costaPolarUnitDirection θ
  let e : ℂ := costaPolarUnitDirection θ
  let t : ℂ := (Complex.I : ℂ) • costaPolarUnitDirection θ
  let Fv := costaPhysicalHoleActualLiftSource hHM ε hε α v
  let Gu := openLiftReading (costaPhysicalHoleInteriorLift ε)
    (costaPhysicalHoleInteriorReading ε) u.val.2.1
  let Gv := openLiftReading (costaPhysicalHoleInteriorLift ε)
    (costaPhysicalHoleInteriorReading ε) v.val.2.1
  let H := scaledLocalHolderToContinuous α (costaPhysicalHoleWeight hHM ε)
    (costaPhysicalHoleWeight_pos hHM ε hε) u.val.2.2
  have hUread : Gu z = u.val.2.1 (costaPhysicalHoleInteriorReading ε q) := by
    change (openLiftReading (costaPhysicalHoleInteriorLift ε)
      (costaPhysicalHoleInteriorReading ε) u.val.2.1) q.val = _
    rw [openLiftReading_mem (costaPhysicalHoleInteriorLift ε)
      (costaPhysicalHoleInteriorReading ε) u.val.2.1 q]
  have hVread : Gv z = v.val.2.1 (costaPhysicalHoleInteriorReading ε q) := by
    change (openLiftReading (costaPhysicalHoleInteriorLift ε)
      (costaPhysicalHoleInteriorReading ε) v.val.2.1) q.val = _
    rw [openLiftReading_mem (costaPhysicalHoleInteriorLift ε)
      (costaPhysicalHoleInteriorReading ε) v.val.2.1 q]
  have hUread' : openLiftReading (costaPhysicalHoleInteriorLift ε)
      (costaPhysicalHoleInteriorReading ε) u.val.2.1 z =
      u.val.2.1 (costaPhysicalHoleInteriorReading ε q) := by
    simpa only [Gu] using hUread
  have hVread' : openLiftReading (costaPhysicalHoleInteriorLift ε)
      (costaPhysicalHoleInteriorReading ε) v.val.2.1 z =
      v.val.2.1 (costaPhysicalHoleInteriorReading ε q) := by
    simpa only [Gv] using hVread
  have hPvalue : costaPhysicalHolePolarRadialFluxField hHM ε hε α u v (θ, r) =
      Fv z * (Gu z e) := by
    rfl
  have hPrad := (costaPhysicalHolePolarRadialFluxField_hasDerivAt
    hHM ε hε α u v r θ hz).deriv
  have hBang := (costaPhysicalHolePolarAngularFluxField_hasDerivAt
    hHM ε hε α u v r θ hz).deriv
  rw [← hUread, ← hVread] at hPrad
  rw [← hVread] at hBang
  rw [hPvalue, hPrad, hBang]
  simp only [z, e, Fv, Gu, Gv]
  rw [hUread', hVread']
  have hrot : (Complex.I : ℂ) • costaPolarUnitDirection θ =
      costaPolarUnitDirection θ * Complex.I := by
    simp [smul_eq_mul, mul_comm]
  rw [hrot]
  simp only [map_smul, smul_apply, smul_eq_mul]
  ring

/-- The actual polar bulk divergence is the Euclidean gradient pairing plus
the weighted source times the flat Laplacian, evaluated on the physical-hole
carrier. This is the pointwise `LaplacianParts` conversion; no integration or
boundary gluing is part of this statement. -/
theorem costaPhysicalHolePolarGreen_bulkIdentity_eq_article
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (α : ℝ≥0) (u v : CostaPhysicalHoleWeightedSource hHM ε hε α)
    (r θ : ℝ)
    (hz : omega + r • costaPolarUnitDirection θ ∈ costaPhysicalHoleInteriorLift ε) :
    costaPhysicalHolePolarRadialFluxField hHM ε hε α u v (θ, r) +
        r * deriv (fun s : ℝ =>
          costaPhysicalHolePolarRadialFluxField hHM ε hε α u v (θ, s)) r +
        deriv (fun t : ℝ =>
          costaPhysicalHolePolarAngularFluxField hHM ε hε α u v (t, r)) θ =
      r * (
        u.val.2.1 (costaPhysicalHoleInteriorReading ε
          ⟨omega + r • costaPolarUnitDirection θ, hz⟩) 1 *
          v.val.2.1 (costaPhysicalHoleInteriorReading ε
            ⟨omega + r • costaPolarUnitDirection θ, hz⟩) 1 +
        u.val.2.1 (costaPhysicalHoleInteriorReading ε
          ⟨omega + r • costaPolarUnitDirection θ, hz⟩) Complex.I *
          v.val.2.1 (costaPhysicalHoleInteriorReading ε
            ⟨omega + r • costaPolarUnitDirection θ, hz⟩) Complex.I +
        costaPhysicalHoleWeightedSourceValue hHM ε hε α v
          (costaPhysicalHoleInteriorReading ε
            ⟨omega + r • costaPolarUnitDirection θ, hz⟩) *
        costaPhysicalHoleHolderTargetToContinuous hHM ε hε α
          (costaWeightedHoleLaplacian hHM ε hε α u)
          (costaPhysicalHoleInteriorReading ε
            ⟨omega + r • costaPolarUnitDirection θ, hz⟩)) := by
  let q : costaPhysicalHoleInteriorLift ε :=
    ⟨omega + r • costaPolarUnitDirection θ, hz⟩
  let z : ℂ := omega + r • costaPolarUnitDirection θ
  let H := scaledLocalHolderToContinuous α (costaPhysicalHoleWeight hHM ε)
    (costaPhysicalHoleWeight_pos hHM ε hε) u.val.2.2
  have hpair := costaPolarCovectorPairing_eq_coordinate_pairing
    (u.val.2.1 (costaPhysicalHoleInteriorReading ε q))
    (v.val.2.1 (costaPhysicalHoleInteriorReading ε q)) θ
  have htrace := costaPolarBilinearTrace_eq_coordinate_trace
    (H (costaPhysicalHoleInteriorReading ε q)) θ
  have hsource : costaPhysicalHoleActualLiftSource hHM ε hε α v z =
      costaPhysicalHoleWeightedSourceValue hHM ε hε α v
        (costaPhysicalHoleInteriorReading ε q) := by
    change (openLiftReading (costaPhysicalHoleInteriorLift ε)
      (costaPhysicalHoleInteriorReading ε)
      (localWeightedHolderScalarMultiplier (costaPhysicalHoleWeight hHM ε)
        v.val.1)) q.val = _
    rw [openLiftReading_mem (costaPhysicalHoleInteriorLift ε)
      (costaPhysicalHoleInteriorReading ε)
      (localWeightedHolderScalarMultiplier (costaPhysicalHoleWeight hHM ε)
        v.val.1) q]
    rfl
  have hlap : costaPhysicalHoleHolderTargetToContinuous hHM ε hε α
      (costaWeightedHoleLaplacian hHM ε hε α u)
      (costaPhysicalHoleInteriorReading ε q) = H
        (costaPhysicalHoleInteriorReading ε q) 1 1 +
        H (costaPhysicalHoleInteriorReading ε q) Complex.I Complex.I := by
    rw [costaWeightedHoleLaplacian_apply, costaFlatHessianTrace_apply]
  have hbulk := costaPhysicalHolePolarGreen_bulkIdentity
    hHM ε hε α u v r θ hz
  change
    costaPhysicalHolePolarRadialFluxField hHM ε hε α u v (θ, r) +
        r * deriv (fun s : ℝ =>
          costaPhysicalHolePolarRadialFluxField hHM ε hε α u v (θ, s)) r +
        deriv (fun t : ℝ =>
          costaPhysicalHolePolarAngularFluxField hHM ε hε α u v (t, r)) θ = _
    at hbulk
  rw [hbulk]
  rw [hpair, htrace, hsource, hlap]

/-- Annular polar flux balance for the actual weighted Costa source fields.
The complete interpolated annulus is required to lift into the open physical
hole; all values, radial derivatives, and angular Fréchet derivatives are
then the source's actual open-domain jets. -/
theorem costaPhysicalHolePolarGreen_annulusDivergenceBoundaryFlux
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (α : ℝ≥0) (u v : CostaPhysicalHoleWeightedSource hHM ε hε α)
    (a b : ℝ) (ρ R σ S : ℝ → ℝ)
    (_hρnonneg : ∀ t, 0 ≤ ρ t) (_hρleσ : ∀ t, ρ t ≤ σ t)
    (hρ : ∀ t, HasDerivAt ρ (R t) t)
    (hσ : ∀ t, HasDerivAt σ (S t) t)
    (hRcont : Continuous R) (hScont : Continuous S)
    (hDomain : ∀ t (s : unitInterval),
      omega + (ρ t + s.1 * (σ t - ρ t)) • costaPolarUnitDirection t ∈
        costaPhysicalHoleInteriorLift ε) :
    (∫ t in a..b,
      ∫ r in ρ t..σ t,
        costaPhysicalHolePolarRadialFluxField hHM ε hε α u v (t, r) +
          r * (fderiv ℝ (costaPhysicalHolePolarRadialFluxField hHM ε hε α u v)
            (t, r)) (0, 1) +
          (fderiv ℝ (costaPhysicalHolePolarAngularFluxField hHM ε hε α u v)
            (t, r)) (1, 0)) =
      (∫ t in a..b,
        (σ t * costaPhysicalHolePolarRadialFluxField hHM ε hε α u v (t, σ t) -
            S t * costaPhysicalHolePolarAngularFluxField hHM ε hε α u v (t, σ t)) -
          (ρ t * costaPhysicalHolePolarRadialFluxField hHM ε hε α u v (t, ρ t) -
            R t * costaPhysicalHolePolarAngularFluxField hHM ε hε α u v (t, ρ t))) +
        ((∫ r in ρ b..σ b,
            costaPhysicalHolePolarAngularFluxField hHM ε hε α u v (b, r)) -
          ∫ r in ρ a..σ a,
            costaPhysicalHolePolarAngularFluxField hHM ε hε α u v (a, r)) := by
  let P := costaPhysicalHolePolarRadialFluxField hHM ε hε α u v
  let B := costaPhysicalHolePolarAngularFluxField hHM ε hε α u v
  let DP : ℝ × ℝ → ℝ := fun p => (fderiv ℝ P p) (0, 1)
  let DB : ℝ × ℝ → (ℝ × ℝ →L[ℝ] ℝ) := fderiv ℝ B
  let radius : ℝ × unitInterval → ℝ := fun p =>
    ρ p.1 + p.2.1 * (σ p.1 - ρ p.1)
  let chart : ℝ × unitInterval → ℝ × ℝ := fun p => (p.1, radius p)
  have hρcont : Continuous ρ :=
    continuous_iff_continuousAt.mpr fun t => (hρ t).continuousAt
  have hσcont : Continuous σ :=
    continuous_iff_continuousAt.mpr fun t => (hσ t).continuousAt
  have hradius : Continuous radius := by
    dsimp [radius]
    exact (hρcont.comp continuous_fst).add
      ((continuous_subtype_val.comp continuous_snd).mul
        ((hσcont.sub hρcont).comp continuous_fst))
  have hchart : Continuous chart := by
    exact continuous_fst.prodMk hradius
  have hAt (p : ℝ × unitInterval) :
      ContDiffAt ℝ 1 P (chart p) ∧ ContDiffAt ℝ 1 B (chart p) := by
    have hz := hDomain p.1 p.2
    constructor
    · exact costaPhysicalHolePolarRadialFluxField_contDiffAt
        hHM ε hε α u v p.1 (radius p) (by simpa [radius] using hz)
    · exact costaPhysicalHolePolarAngularFluxField_contDiffAt
        hHM ε hε α u v p.1 (radius p) (by simpa [radius] using hz)
  have hPcont : Continuous (fun p : ℝ × unitInterval => P (chart p)) := by
    apply continuous_iff_continuousAt.mpr
    intro p
    exact (hAt p).1.continuousAt.comp hchart.continuousAt
  have hDPcont : Continuous (fun p : ℝ × unitInterval => DP (chart p)) := by
    apply continuous_iff_continuousAt.mpr
    intro p
    have hf := (hAt p).1.continuousAt_fderiv (by norm_num)
    have hc := hf.comp hchart.continuousAt
    change ContinuousAt (fun q : ℝ × unitInterval =>
      (fderiv ℝ P (chart q)) (0, 1)) p
    exact hc.clm_apply continuousAt_const
  have hBcont : Continuous (fun p : ℝ × unitInterval => B (chart p)) := by
    apply continuous_iff_continuousAt.mpr
    intro p
    exact (hAt p).2.continuousAt.comp hchart.continuousAt
  have hDBcont : Continuous (fun p : ℝ × unitInterval => DB (chart p)) := by
    apply continuous_iff_continuousAt.mpr
    intro p
    have hf := (hAt p).2.continuousAt_fderiv (by norm_num)
    exact hf.comp hchart.continuousAt
  have hP : ∀ t (s : unitInterval),
      HasDerivAt (fun r => P (t, r)) (DP (t, radius (t, s)))
        (radius (t, s)) := by
    intro t s
    let r := radius (t, s)
    have hz := hDomain t s
    have hreg := costaPhysicalHolePolarRadialFluxField_contDiffAt
      hHM ε hε α u v t r (by simpa [r, radius] using hz)
    have hline : HasDerivAt (fun x : ℝ => (t, x)) (0, 1) r := by
      simpa using (hasDerivAt_const r t).prodMk (hasDerivAt_id r)
    have hcomp := (hreg.differentiableAt (by norm_num)).hasFDerivAt
      |>.comp_hasDerivAt r hline
    have hcomp' : HasDerivAt (fun x : ℝ => P (t, x))
        ((fderiv ℝ P (t, r)) (0, 1)) r := by
      simpa only [Function.comp_def] using hcomp
    simpa [DP, r] using hcomp'
  have hB : ∀ t (s : unitInterval),
      HasFDerivAt B (DB (chart (t, s))) (chart (t, s)) := by
    intro t s
    exact costaPhysicalHolePolarAngularFluxField_hasFDerivAt
      hHM ε hε α u v t (radius (t, s)) (by
        simpa [radius] using hDomain t s)
  have hbase := costaArticle_radialGraph_annulusDivergenceBoundaryFlux_direct
    a b ρ R σ S P DP B DB _hρnonneg _hρleσ hρ hσ hRcont hScont
    hP
    hPcont hDPcont
    (by
      intro t s
      exact hB t s)
    hBcont hDBcont
  simpa [P, B, DP, DB, radius, chart] using hbase


end SteklovLean.Costa
