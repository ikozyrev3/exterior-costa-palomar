module

public import SteklovLean.Costa.ActualGTJacobiEquation

@[expose] public section

/-! Exact second-order transport from a genuine graph shear to a tangent-normal
article chart. This module supplies the differential adapter needed to write
the actual Costa equation in the fixed GT coordinates. -/

noncomputable section
set_option maxHeartbeats 2000000
namespace SteklovLean.Costa

open Complex InnerProductSpace Laplacian
open Set
open scoped ContDiff Laplacian NNReal Topology

lemma costaFlatEquation_bilinear_rotation (B : ℂ → ℂ → ℝ)
    (ha : ∀ x y z, B (x + y) z = B x z + B y z)
    (hb : ∀ a x z, B (a • x) z = a * B x z)
    (hc : ∀ x y z, B x (y + z) = B x y + B x z)
    (hd : ∀ a x z, B x (a • z) = a * B x z)
    (u : ℂ) (hu : ‖u‖ = 1) :
    B u u + B (Complex.I * u) (Complex.I * u) = B 1 1 + B Complex.I Complex.I := by
  have hn : u.re ^ 2 + u.im ^ 2 = 1 := by
    calc
      _ = Complex.normSq u := by simp [Complex.normSq]; ring
      _ = ‖u‖ ^ 2 := Complex.normSq_eq_norm_sq u
      _ = 1 := by rw [hu]; norm_num
  have hu' : u = u.re • (1 : ℂ) + u.im • Complex.I := by
    apply Complex.ext <;> simp
  have hIu : Complex.I * u = (-u.im) • (1 : ℂ) + u.re • Complex.I := by
    apply Complex.ext <;> simp
  have expand (a b : ℝ) :
      B (a • (1 : ℂ) + b • Complex.I) (a • (1 : ℂ) + b • Complex.I) =
        a ^ 2 * B 1 1 + a * b * B 1 Complex.I +
          b * a * B Complex.I 1 + b ^ 2 * B Complex.I Complex.I := by
    calc
      _ = B (a • (1 : ℂ)) (a • (1 : ℂ) + b • Complex.I) +
          B (b • Complex.I) (a • (1 : ℂ) + b • Complex.I) := ha _ _ _
      _ = a * B 1 (a • (1 : ℂ) + b • Complex.I) +
          b * B Complex.I (a • (1 : ℂ) + b • Complex.I) := by rw [hb, hb]
      _ = a * (B 1 (a • (1 : ℂ)) + B 1 (b • Complex.I)) +
          b * (B Complex.I (a • (1 : ℂ)) + B Complex.I (b • Complex.I)) := by
            rw [hc, hc]
      _ = a * (a * B 1 1 + b * B 1 Complex.I) +
          b * (a * B Complex.I 1 + b * B Complex.I Complex.I) := by rw [hd, hd, hd, hd]
      _ = _ := by ring
  have h1 : B u u = u.re ^ 2 * B 1 1 + u.re * u.im * B 1 Complex.I +
      u.im * u.re * B Complex.I 1 + u.im ^ 2 * B Complex.I Complex.I := by
    calc
      B u u = B (u.re • (1 : ℂ) + u.im • Complex.I)
          (u.re • (1 : ℂ) + u.im • Complex.I) := by conv_lhs => rw [hu']
      _ = _ := expand u.re u.im
  have h2 : B (Complex.I * u) (Complex.I * u) =
      u.im ^ 2 * B 1 1 - u.im * u.re * B 1 Complex.I -
        u.re * u.im * B Complex.I 1 + u.re ^ 2 * B Complex.I Complex.I := by
    calc
      B (Complex.I * u) (Complex.I * u) =
          B ((-u.im) • (1 : ℂ) + u.re • Complex.I)
            ((-u.im) • (1 : ℂ) + u.re • Complex.I) := by conv_lhs => rw [hIu]
      _ = _ := by
        convert expand (-u.im) u.re using 1
        ring
  rw [h1, h2]
  calc
    _ = (u.re ^ 2 + u.im ^ 2) * B 1 1 +
        (u.re ^ 2 + u.im ^ 2) * B Complex.I Complex.I := by ring
    _ = B 1 1 + B Complex.I Complex.I := by rw [hn]; ring

lemma costaFlatEquation_cmlm_bilinear
    (D : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => ℂ) ℝ) :
    (let B : ℂ → ℂ → ℝ := fun x y => D ![x,y];
      (∀ x y z, B (x+y) z = B x z+B y z) ∧
      (∀ a x z, B (a•x) z = a*B x z) ∧
      (∀ x y z, B x (y+z) = B x y+B x z) ∧
      (∀ a x z, B x (a•z) = a*B x z)) := by
  let B : ℂ → ℂ → ℝ := fun x y => D ![x,y]
  have hvec0 (x z : ℂ) : Function.update (![0,z] : Fin 2 → ℂ) 0 x = ![x,z] := by
    funext i
    fin_cases i <;> simp
  have hvec1 (x y : ℂ) : Function.update (![x,0] : Fin 2 → ℂ) 1 y = ![x,y] := by
    funext i
    fin_cases i <;> simp
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x y z
    change D ![x+y,z] = D ![x,z]+D ![y,z]
    rw [← hvec0 (x+y) z, ← hvec0 x z, ← hvec0 y z]
    exact D.map_update_add (![0,z]) 0 x y
  · intro a x z
    change D ![a•x,z] = a*D ![x,z]
    rw [← hvec0 (a•x) z, ← hvec0 x z]
    simpa [smul_eq_mul] using D.map_update_smul (![0,z]) 0 a x
  · intro x y z
    change D ![x,y+z] = D ![x,y]+D ![x,z]
    rw [← hvec1 x (y+z), ← hvec1 x y, ← hvec1 x z]
    exact D.map_update_add (![x,0]) 1 y z
  · intro a x z
    change D ![x,a•z] = a*D ![x,z]
    rw [← hvec1 x (a•z), ← hvec1 x z]
    simpa [smul_eq_mul] using D.map_update_smul (![x,0]) 1 a z

lemma costaFlatEquation_laplacian_add_const_left (f : ℂ → ℝ) (a y : ℂ) :
    Δ (fun z : ℂ => f (a + z)) y = Δ f (a + y) := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane,
    InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane]
  simp [iteratedFDeriv_comp_add_left]

/-- The coordinate trace of the Hessian is unchanged by a rotation of the
unit tangent-normal frame, with the expected square of the physical scale. -/
theorem iteratedFDeriv_trace_comp_similitude
    (f : ℂ → ℝ) (S : Set ℂ) (hS : IsOpen S) (hf : ContDiffOn ℝ 2 f S)
    (base : ℂ) (M : (ℝ × ℝ) →L[ℝ] ℂ) (scale : ℝ) (u : ℂ)
    (hM0 : M (1, 0) = scale • u)
    (hM1 : M (0, 1) = scale • (Complex.I * u))
    (hu : ‖u‖ = 1) (p : ℝ × ℝ) (hp : base + M p ∈ S) :
    iteratedFDeriv ℝ 2 (fun z : ℝ × ℝ => f (base + M z)) p ![(1,0),(1,0)] +
        iteratedFDeriv ℝ 2 (fun z : ℝ × ℝ => f (base + M z)) p ![(0,1),(0,1)] =
      scale ^ 2 * Δ f (base + M p) := by
  let S' : Set ℂ := {z | base + z ∈ S}
  let g : ℂ → ℝ := fun z => f (base + z)
  have hS' : IsOpen S' := by
    apply hS.preimage
    exact continuous_const.add continuous_id
  have hg : ContDiffOn ℝ 2 g S' := by
    change ContDiffOn ℝ 2 (f ∘ fun z : ℂ => base + z) S'
    apply hf.comp (contDiff_const.add contDiff_id).contDiffOn
    intro z hz
    exact hz
  let U : Set (ℝ × ℝ) := M ⁻¹' S'
  have hU : IsOpen U := hS'.preimage M.continuous
  have hpU : p ∈ U := by
    change M p ∈ S'
    exact hp
  have hcompWithin := M.iteratedFDerivWithin_comp_right hg hS'.uniqueDiffOn
    hU.uniqueDiffOn hp (i := 2) (by norm_num)
  have hgAt : ContDiffAt ℝ 2 g (M p) := hg.contDiffAt (hS'.mem_nhds hp)
  have hcompAt : ContDiffAt ℝ 2 (g ∘ M) p :=
    hgAt.comp p M.contDiff.contDiffAt
  have hcomp : iteratedFDeriv ℝ 2 (g ∘ M) p =
      (iteratedFDeriv ℝ 2 g (M p)).compContinuousLinearMap (fun _ => M) := by
    calc
      _ = iteratedFDerivWithin ℝ 2 (g ∘ M) U p :=
        (iteratedFDerivWithin_eq_iteratedFDeriv hU.uniqueDiffOn hcompAt hpU).symm
      _ = (iteratedFDerivWithin ℝ 2 g S' (M p)).compContinuousLinearMap (fun _ => M) :=
        hcompWithin
      _ = _ := by
        rw [iteratedFDerivWithin_eq_iteratedFDeriv hS'.uniqueDiffOn hgAt hp]
  let D := iteratedFDeriv ℝ 2 g (M p)
  let B : ℂ → ℂ → ℝ := fun x y => D ![x,y]
  obtain ⟨hBadd₁, hBsmul₁, hBadd₂, hBsmul₂⟩ := costaFlatEquation_cmlm_bilinear D
  have htrace := congrArg
      (fun H : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => ℝ × ℝ) ℝ =>
        H ![(1,0),(1,0)] + H ![(0,1),(0,1)]) hcomp
  have htrace' :
      iteratedFDeriv ℝ 2 (g ∘ M) p ![(1,0),(1,0)] +
        iteratedFDeriv ℝ 2 (g ∘ M) p ![(0,1),(0,1)] =
      D ![M (1,0), M (1,0)] + D ![M (0,1), M (0,1)] := by
    have hvec0 : (fun i : Fin 2 => M (![(1,0),(1,0)] i)) = ![M (1,0), M (1,0)] := by
      funext i
      fin_cases i <;> rfl
    have hvec1 : (fun i : Fin 2 => M (![(0,1),(0,1)] i)) = ![M (0,1), M (0,1)] := by
      funext i
      fin_cases i <;> rfl
    simpa only [ContinuousMultilinearMap.compContinuousLinearMap_apply, hvec0, hvec1] using htrace
  rw [show (g ∘ M) = (fun z : ℝ × ℝ => f (base + M z)) from rfl,
    hM0, hM1] at htrace'
  have hBsmul₁' (a : ℝ) (x z : ℂ) : B (a • x) z = a * B x z := by
    change D ![a • x, z] = a * D ![x,z]
    exact hBsmul₁ a x z
  have hBsmul₂' (a : ℝ) (x z : ℂ) : B x (a • z) = a * B x z := by
    change D ![x, a • z] = a * D ![x,z]
    exact hBsmul₂ a x z
  have hrotate := costaFlatEquation_bilinear_rotation B hBadd₁ hBsmul₁'
    hBadd₂ hBsmul₂' u hu
  have hrotate' : D ![u,u] + D ![Complex.I*u, Complex.I*u] =
      D ![1,1] + D ![Complex.I,Complex.I] := by simpa [B] using hrotate
  have hscaledB : B (scale • u) (scale • u) + B (scale • (Complex.I*u))
      (scale • (Complex.I*u)) =
      scale ^ 2 * (B u u + B (Complex.I*u) (Complex.I*u)) := by
    calc
      _ = scale * B u (scale • u) + scale * B (Complex.I*u) (scale • (Complex.I*u)) := by
        rw [hBsmul₁' scale u (scale • u), hBsmul₁' scale (Complex.I*u) (scale • (Complex.I*u))]
      _ = scale * (scale * B u u) + scale * (scale * B (Complex.I*u) (Complex.I*u)) := by
        rw [hBsmul₂' scale u u, hBsmul₂' scale (Complex.I*u) (Complex.I*u)]
      _ = _ := by ring
  have hscaled : D ![scale • u,scale • u] + D ![scale • (Complex.I*u),scale • (Complex.I*u)] =
      scale ^ 2 * (D ![u,u] + D ![Complex.I*u,Complex.I*u]) := by
    simpa [B] using hscaledB
  calc
    _ = D ![scale • u,scale • u] + D ![scale • (Complex.I*u),scale • (Complex.I*u)] := htrace'
    _ = scale ^ 2 * (D ![u,u] + D ![Complex.I*u,Complex.I*u]) := hscaled
    _ = scale ^ 2 * (D ![1,1] + D ![Complex.I,Complex.I]) := by rw [hrotate']
    _ = scale ^ 2 * Δ g (M p) := by rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane]
    _ = scale ^ 2 * Δ f (base + M p) := by
      change scale ^ 2 * Δ (fun z : ℂ => f (base + z)) (M p) = _
      rw [costaFlatEquation_laplacian_add_const_left]

/-- If the actual flattened source agrees locally with an article function in
tangent-normal coordinates, its true shear operator is exactly the scaled
article Laplacian. The graph, source, and both open carriers remain explicit. -/
theorem costaFlattenedOperator_eq_similitudeTrace_of_local_eq
    (g : ℝ → ℝ) (U : ℝ × ℝ → ℝ) (f : ℂ → ℝ)
    (S : Set ℂ) (hS : IsOpen S) (hf : ContDiffOn ℝ 2 f S)
    (base : ℂ) (M : (ℝ × ℝ) →L[ℝ] ℂ) (scale : ℝ) (u : ℂ)
    (hM0 : M (1,0) = scale • u)
    (hM1 : M (0,1) = scale • (Complex.I*u))
    (hu : ‖u‖ = 1) (z : ℝ × ℝ)
    (hg : ContDiffAt ℝ 2 g z.1)
    (hU : ContDiffAt ℝ 2 U (costaBoundaryProjectionFlattening g z))
    (hpoint : base + M z ∈ S)
    (hEq : (fun q : ℝ × ℝ => U (costaBoundaryProjectionFlattening g q)) =ᶠ[𝓝 z]
      (fun q => f (base + M q))) :
    costaFlattenedLaplacianOperator g U z = scale ^ 2 * Δ f (base + M z) := by
  have htrace := costaBoundaryProjectionFlattening_laplacian_eq_flattenedOperator g U z hg hU
  have hEqD := hEq.iteratedFDeriv ℝ 2
  have hEqAt := hEqD.self_of_nhds
  have htraceEq :
      iteratedFDeriv ℝ 2 (fun q : ℝ × ℝ => U (costaBoundaryProjectionFlattening g q)) z
          (fun _ : Fin 2 => (1,0)) +
        iteratedFDeriv ℝ 2 (fun q : ℝ × ℝ => U (costaBoundaryProjectionFlattening g q)) z
          (fun _ : Fin 2 => (0,1)) =
      iteratedFDeriv ℝ 2 (fun q : ℝ × ℝ => f (base + M q)) z
          (fun _ : Fin 2 => (1,0)) +
        iteratedFDeriv ℝ 2 (fun q : ℝ × ℝ => f (base + M q)) z
          (fun _ : Fin 2 => (0,1)) :=
    congrArg (fun H : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => ℝ × ℝ) ℝ =>
      H (fun _ : Fin 2 => (1,0)) + H (fun _ : Fin 2 => (0,1))) hEqAt
  have htraceSim := iteratedFDeriv_trace_comp_similitude
    f S hS hf base M scale u hM0 hM1 hu z hpoint
  calc
    costaFlattenedLaplacianOperator g U z =
        iteratedFDeriv ℝ 2 (U ∘ costaBoundaryProjectionFlattening g) z
          (fun _ : Fin 2 => (1,0)) +
        iteratedFDeriv ℝ 2 (U ∘ costaBoundaryProjectionFlattening g) z
          (fun _ : Fin 2 => (0,1)) := htrace.symm
    _ = iteratedFDeriv ℝ 2 (fun q : ℝ × ℝ => f (base + M q)) z
          (fun _ : Fin 2 => (1,0)) +
        iteratedFDeriv ℝ 2 (fun q : ℝ × ℝ => f (base + M q)) z
          (fun _ : Fin 2 => (0,1)) := by
      change
        iteratedFDeriv ℝ 2 (fun q : ℝ × ℝ => U (costaBoundaryProjectionFlattening g q)) z
            (fun _ : Fin 2 => (1,0)) +
          iteratedFDeriv ℝ 2 (fun q : ℝ × ℝ => U (costaBoundaryProjectionFlattening g q)) z
            (fun _ : Fin 2 => (0,1)) = _
      exact htraceEq
    _ = scale ^ 2 * Δ f (base + M z) := by
      have hvec0 : (![ (1,0), (1,0) ] : Fin 2 → ℝ × ℝ) =
          (fun _ : Fin 2 => (1,0)) := by
        funext i
        fin_cases i <;> rfl
      have hvec1 : (![ (0,1), (0,1) ] : Fin 2 → ℝ × ℝ) =
          (fun _ : Fin 2 => (0,1)) := by
        funext i
        fin_cases i <;> rfl
      simpa only [hvec0, hvec1] using htraceSim

/-- The article coordinate cancels the graph height after the actual GT
flattening. The remaining map is exactly the scaled tangent-normal frame. -/
theorem costaGTArticleRescaledCoordinate_flattened_eq_frame
    (γ : ℝ → ℂ) (t₀ ρ : ℝ) (hρ : ρ ≠ 0)
    (c : CostaBoundaryProjectionFlatteningChart γ t₀)
    (q : CostaGTPlane) :
    costaGTArticleRescaledCoordinate γ t₀ ρ c
        (costaBoundaryProjectionFlattening
          (costaGTScaledGraph ρ c.graphFunction) q) =
      γ t₀ + (ρ : ℝ) • costaArticleGraphFrameLinearMap
        ‖deriv γ t₀‖ ((‖deriv γ t₀‖)⁻¹ • deriv γ t₀)
        (Complex.I * ((‖deriv γ t₀‖)⁻¹ • deriv γ t₀)) q := by
  let v : ℝ := ‖deriv γ t₀‖
  let u : ℂ := v⁻¹ • deriv γ t₀
  let n : ℂ := Complex.I * u
  change γ t₀ + costaArticleGraphFrameLinearMap v u n
      (ρ * (costaBoundaryProjectionFlattening
        (costaGTScaledGraph ρ c.graphFunction) q).1,
        ρ * (costaBoundaryProjectionFlattening
          (costaGTScaledGraph ρ c.graphFunction) q).2 +
          c.graphFunction (ρ * (costaBoundaryProjectionFlattening
            (costaGTScaledGraph ρ c.graphFunction) q).1)) = _
  simp only [costaBoundaryProjectionFlattening, costaGTScaledGraph]
  have hmul : ρ * ρ⁻¹ = 1 := mul_inv_cancel₀ hρ
  have hpair :
      (ρ * q.1, ρ * (q.2 - (ρ⁻¹ * c.graphFunction (ρ * q.1))) +
        c.graphFunction (ρ * q.1)) = ρ • q := by
    ext
    · simp
    · calc
        ρ * (q.2 - ρ⁻¹ * c.graphFunction (ρ * q.1)) +
            c.graphFunction (ρ * q.1) =
          ρ * q.2 - (ρ * ρ⁻¹) * c.graphFunction (ρ * q.1) +
            c.graphFunction (ρ * q.1) := by ring
        _ = ρ * q.2 := by rw [hmul]; ring
  rw [hpair]
  exact congrArg (fun w : ℂ => γ t₀ + w)
    ((costaArticleGraphFrameLinearMap v u n).map_smul ρ q)

/-- The actual weighted Costa source satisfies the exact Jacobi equation in
the fixed GT chart after its true graph shear. The second-order operator uses
the chart's actual graph coefficients, while the potential, forcing, carrier,
and tangent-normal frame are the article's physical ones. -/
theorem costaPhysicalHoleRescaledJacobiReadout_contDiffOn_chartPreimage
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (α : ℝ≥0) (u : CostaPhysicalHoleWeightedSource hHM ε hε α) :
    ContDiffOn ℝ 2 (costaPhysicalHoleRescaledJacobiReadout hHM ε hε α u)
      ({y : ℂ | omega + (ε / Real.pi) • y ∈ costaPhysicalHoleInteriorLift ε}) := by
  let A : ℂ → ℂ := fun y => omega + (ε / Real.pi) • y
  let S : Set ℂ := A ⁻¹' costaPhysicalHoleInteriorLift ε
  have hA : ContDiff ℝ ∞ A := by
    dsimp [A]
    fun_prop
  have hread : ContDiffOn ℝ 2
      (openLiftReading (costaPhysicalHoleInteriorLift ε)
        (costaPhysicalHoleInteriorReading ε)
        (localWeightedHolderScalarMultiplier (costaPhysicalHoleWeight hHM ε) u.val.1))
      (costaPhysicalHoleInteriorLift ε) :=
    costaPhysicalHoleWeightedSource_contDiffOn hHM ε hε α u
  change ContDiffOn ℝ 2 (fun y : ℂ => ε⁻¹ *
    openLiftReading (costaPhysicalHoleInteriorLift ε)
      (costaPhysicalHoleInteriorReading ε)
      (localWeightedHolderScalarMultiplier (costaPhysicalHoleWeight hHM ε) u.val.1)
      (A y)) S
  have hmap : Set.MapsTo A S (costaPhysicalHoleInteriorLift ε) := by
    dsimp [S]
    exact Set.mapsTo_preimage A _
  exact contDiffOn_const.mul
    (hread.comp ((hA.contDiffOn.mono (Set.subset_univ S)).of_le
      (m := 2) (by norm_num)) hmap)

theorem costaActualGTWeightedSource_flattenedJacobiEquation
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (α : ℝ≥0) (u : CostaPhysicalHoleWeightedSource hHM ε hε α)
    (γ : ℝ → ℂ) (t₀ ρ δ : ℝ)
    (c : CostaBoundaryProjectionFlatteningChart γ t₀)
    (hρ : 0 < ρ) (hδ : 0 < δ) (hρeq : ρ = 16 * δ)
    (hδsmall : δ ≤ 1 / 128)
    (hclosed : ∀ x ∈ Icc (-(1 / 32 : ℝ)) (1 / 32), ∀ r : ℝ,
      |r - c.graphFunction x| ≤ δ →
        (ε ≤ (costaInvariantTorusSaddleScale ∘ costaTorusProjection)
          (costaArticleGraphAffineMap γ t₀ (ε / Real.pi) omega (x, r)) ↔
          r ≤ c.graphFunction x))
    (hinterior : ∀ x ∈ Icc (-(1 / 32 : ℝ)) (1 / 32), ∀ r : ℝ,
      |r - c.graphFunction x| ≤ δ →
        (ε < (costaInvariantTorusSaddleScale ∘ costaTorusProjection)
          (costaArticleGraphAffineMap γ t₀ (ε / Real.pi) omega (x, r)) ↔
          r < c.graphFunction x))
    (p : CostaGTPlane) (hp : p ∈ costaGTOuterHalfSquareInterior) :
    let g := costaGTScaledGraph ρ c.graphFunction
    let U := costaActualGTWeightedSourceLocalSolution hHM ε hε α u γ t₀ ρ c
    let speed := ‖deriv γ t₀‖
    let V : CostaGTPlane → ℝ := fun q =>
      (ρ * speed) ^ 2 * (ε / Real.pi) ^ 2 *
        costaCompactifiedPotentialCover (costaGTPhysicalArticleMap γ t₀ ε ρ c q)
    costaGTFlatOperator (fun _ => 1) (costaFlattenedLaplacianA12 g)
      (costaFlattenedLaplacianA22 g) (fun _ => 0)
      (costaFlattenedLaplacianB2 g) V U p =
      (ρ * speed) ^ 2 * ((ε / Real.pi) ^ 2 / ε) *
        costaWeightedHoleJacobiContinuousOperator hHM ε hε α u
          (costaPhysicalHoleInteriorReading ε
            ⟨costaGTPhysicalArticleMap γ t₀ ε ρ c p,
              costaGTPhysicalArticleMap_mem_interiorLift ε ρ δ hρ hδ hρeq
                hδsmall γ t₀ c hinterior p hp⟩) := by
  dsimp
  let g : ℝ → ℝ := costaGTScaledGraph ρ c.graphFunction
  let U : CostaGTPlane → ℝ :=
    costaActualGTWeightedSourceLocalSolution hHM ε hε α u γ t₀ ρ c
  let speed : ℝ := ‖deriv γ t₀‖
  let unit : ℂ := speed⁻¹ • deriv γ t₀
  let frame : (ℝ × ℝ) →L[ℝ] ℂ :=
    costaArticleGraphFrameLinearMap speed unit (Complex.I * unit)
  let M : (ℝ × ℝ) →L[ℝ] ℂ := ρ • frame
  let z : CostaGTPlane := costaBoundaryProjectionUnflattening g p
  let V : CostaGTPlane → ℝ := fun q =>
    (ρ * speed) ^ 2 * (ε / Real.pi) ^ 2 *
      costaCompactifiedPotentialCover (costaGTPhysicalArticleMap γ t₀ ε ρ c q)
  have hzflat : costaBoundaryProjectionFlattening g z = p := by
    simp [z, g, costaBoundaryProjectionFlattening,
      costaBoundaryProjectionUnflattening]
  have hpOuter : p ∈ costaGTOuterHalfSquare := interior_subset hp
  have hρle : ρ ≤ 1 / 8 := by
    rw [hρeq]
    nlinarith [hδsmall]
  have hpX : |p.1| ≤ 1 / 32 := by
    rcases hpOuter with ⟨hx, hy⟩
    exact abs_le.mpr hx
  have hρx : |ρ * p.1| ≤ 1 / 32 := by
    rw [abs_mul, abs_of_pos hρ]
    calc
      ρ * |p.1| ≤ (1 / 8) * (1 / 32) :=
        mul_le_mul hρle hpX (by norm_num) (by norm_num)
      _ ≤ 1 / 32 := by norm_num
  have hρxBall : ρ * p.1 ∈ Metric.closedBall 0 (1 / 32 : ℝ) := by
    simpa [Metric.mem_closedBall, dist_eq_norm, Real.norm_eq_abs] using hρx
  have hxTarget : ρ * p.1 ∈ c.parameterChart.target :=
    c.target_uniform_radius hρxBall
  have hgraphAt : ContDiffAt ℝ 2 c.graphFunction (ρ * p.1) :=
    (c.graph_smooth.of_le (by norm_num)).contDiffAt
      (c.parameterChart.open_target.mem_nhds hxTarget)
  have harg : ContDiffAt ℝ 2 (fun x : ℝ => ρ * x) p.1 := by fun_prop
  have hscaledGraph : ContDiffAt ℝ 2
      (fun x : ℝ => ρ⁻¹ * c.graphFunction (ρ * x)) p.1 := by
    exact contDiffAt_const.mul (hgraphAt.comp p.1 harg)
  have hz₁ : z.1 = p.1 := by simp [z, costaBoundaryProjectionUnflattening]
  have hg : ContDiffAt ℝ 2 g z.1 := by
    change ContDiffAt ℝ 2 (fun x : ℝ => ρ⁻¹ * c.graphFunction (ρ * x)) z.1
    simpa [hz₁] using hscaledGraph
  have hT : ContinuousAt (costaBoundaryProjectionFlattening g) z := by
    change ContinuousAt (fun q : CostaGTPlane => (q.1, q.2 - g q.1)) z
    fun_prop
  have hsource : ContDiffOn ℝ 2 U costaGTOuterHalfSquare := by
    exact costaActualGTWeightedSource_contDiffOn hHM ε hε α u γ t₀ ρ δ c
      hρ hδ hρeq hδsmall hclosed hinterior
  have hU : ContDiffAt ℝ 2 U (costaBoundaryProjectionFlattening g z) := by
    rw [hzflat]
    exact (hsource.mono interior_subset p hp).contDiffAt
      (isOpen_interior.mem_nhds hp)
  let A : ℂ → ℂ := fun y => omega + (ε / Real.pi) • y
  let S : Set ℂ := A ⁻¹' costaPhysicalHoleInteriorLift ε
  have hA : ContDiff ℝ ∞ A := by
    dsimp [A]
    fun_prop
  have hS : IsOpen S := by
    apply (costaPhysicalHoleInteriorLift_isOpen ε).preimage
    exact hA.continuous
  let F : ℂ → ℝ := costaPhysicalHoleRescaledJacobiReadout hHM ε hε α u
  have hF : ContDiffOn ℝ 2 F S := by
    simpa [Set.preimage, S, A, F] using
      costaPhysicalHoleRescaledJacobiReadout_contDiffOn_chartPreimage hHM ε hε α u
  have hcoordZ₀ := costaGTArticleRescaledCoordinate_flattened_eq_frame
    γ t₀ ρ (ne_of_gt hρ) c z
  rw [hzflat] at hcoordZ₀
  have hcoordZ : costaGTArticleRescaledCoordinate γ t₀ ρ c p = γ t₀ + M z := by
    change costaGTArticleRescaledCoordinate γ t₀ ρ c p =
      γ t₀ + ρ • costaArticleGraphFrameLinearMap speed unit (Complex.I * unit) z
    exact hcoordZ₀
  have hphysical : costaGTPhysicalArticleMap γ t₀ ε ρ c p ∈
      costaPhysicalHoleInteriorLift ε :=
    costaGTPhysicalArticleMap_mem_interiorLift ε ρ δ hρ hδ hρeq
      hδsmall γ t₀ c hinterior p hp
  have hApoint : A (γ t₀ + M z) ∈ costaPhysicalHoleInteriorLift ε := by
    have hphysicalMap := costaGTPhysicalArticleMap_eq_rescaledCoordinate
      γ t₀ ε ρ c p
    change omega + (ε / Real.pi) • (γ t₀ + M z) ∈
      costaPhysicalHoleInteriorLift ε
    rw [← hcoordZ, ← hphysicalMap]
    exact hphysical
  have hpointS : γ t₀ + M z ∈ S := hApoint
  have hEq : (fun q : CostaGTPlane => U (costaBoundaryProjectionFlattening g q)) =ᶠ[𝓝 z]
      (fun q => F (γ t₀ + M q)) := by
    have hpre : (costaBoundaryProjectionFlattening g) ⁻¹'
        costaGTOuterHalfSquareInterior ∈ 𝓝 z :=
      hT.preimage_mem_nhds (isOpen_interior.mem_nhds (by rw [hzflat]; exact hp))
    filter_upwards [hpre] with q hq
    let p' := costaBoundaryProjectionFlattening g q
    have hactual := costaActualGTWeightedSourceLocalSolution_eq_rescaledReadout
      hHM ε hε α u γ t₀ ρ δ c hρ hδ hρeq hδsmall hinterior p' hq
    have hcoordq₀ := costaGTArticleRescaledCoordinate_flattened_eq_frame
      γ t₀ ρ (ne_of_gt hρ) c q
    have hcoordq : costaGTArticleRescaledCoordinate γ t₀ ρ c p' = γ t₀ + M q := by
      change costaGTArticleRescaledCoordinate γ t₀ ρ c p' =
        γ t₀ + ρ • costaArticleGraphFrameLinearMap speed unit (Complex.I * unit) q
      exact hcoordq₀
    change U p' = F (costaGTArticleRescaledCoordinate γ t₀ ρ c p') at hactual
    rw [← hcoordq]
    exact hactual
  have hflatLap := costaFlattenedOperator_eq_similitudeTrace_of_local_eq
    g U F S hS hF (γ t₀) M (ρ * speed) unit
    (by
      have hframe : frame (1,0) = speed • unit := by
        rw [costaArticleGraphFrameLinearMap_apply]
        simp [speed]
      change ρ • frame (1,0) = (ρ * speed) • unit
      rw [hframe, smul_smul])
    (by
      have hframe : frame (0,1) = speed • (Complex.I * unit) := by
        rw [costaArticleGraphFrameLinearMap_apply]
        simp [speed]
      change ρ • frame (0,1) = (ρ * speed) • (Complex.I * unit)
      rw [hframe, smul_smul])
    c.tangent_direction_unit
    z hg hU hpointS hEq
  have hvalueRaw :
      costaActualGTWeightedSourceLocalSolution hHM ε hε α u γ t₀ ρ c p =
        F (γ t₀ + M z) := by
    have h := costaActualGTWeightedSourceLocalSolution_eq_rescaledReadout
      hHM ε hε α u γ t₀ ρ δ c hρ hδ hρeq hδsmall hinterior p hp
    rw [hcoordZ] at h
    simpa [F] using h
  have hvalue : U p = F (γ t₀ + M z) := hvalueRaw
  have hJacobi := costaActualGTWeightedSourceLocalSolution_rescaledJacobiEquation
    hHM ε hε α u γ t₀ ρ δ c hρ hδ hρeq hδsmall hinterior p hp
  rw [hvalueRaw] at hJacobi
  rw [hcoordZ] at hJacobi
  have hJacobi' :
      Δ F (γ t₀ + M z) + (ε / Real.pi) ^ 2 *
          costaCompactifiedPotentialCover
            (costaGTPhysicalArticleMap γ t₀ ε ρ c p) * F (γ t₀ + M z) =
        (ε / Real.pi) ^ 2 / ε *
          costaWeightedHoleJacobiContinuousOperator hHM ε hε α u
            (costaPhysicalHoleInteriorReading ε ⟨
              costaGTPhysicalArticleMap γ t₀ ε ρ c p, hphysical⟩) := by
    simpa [F] using hJacobi
  have hGT := costaGTFlatOperator_eq_actualShearOperator g V U p
  calc
    costaGTFlatOperator (fun _ => 1) (costaFlattenedLaplacianA12 g)
        (costaFlattenedLaplacianA22 g) (fun _ => 0)
        (costaFlattenedLaplacianB2 g) V U p =
      costaFlattenedLaplacianOperator g U z + V p * U p := by
        simpa [z, costaBoundaryProjectionUnflattening] using hGT
    _ = (ρ * speed) ^ 2 * Δ F (γ t₀ + M z) +
          (ρ * speed) ^ 2 * (ε / Real.pi) ^ 2 *
            costaCompactifiedPotentialCover
              (costaGTPhysicalArticleMap γ t₀ ε ρ c p) * F (γ t₀ + M z) := by
        rw [hflatLap]
        simp [V, hvalue]
    _ = (ρ * speed) ^ 2 *
          (Δ F (γ t₀ + M z) + (ε / Real.pi) ^ 2 *
            costaCompactifiedPotentialCover
              (costaGTPhysicalArticleMap γ t₀ ε ρ c p) * F (γ t₀ + M z)) := by ring
    _ = (ρ * speed) ^ 2 * ((ε / Real.pi) ^ 2 / ε *
          costaWeightedHoleJacobiContinuousOperator hHM ε hε α u
            (costaPhysicalHoleInteriorReading ε ⟨
              costaGTPhysicalArticleMap γ t₀ ε ρ c p, hphysical⟩)) := by
        rw [hJacobi']
    _ = _ := by ring

end SteklovLean.Costa


