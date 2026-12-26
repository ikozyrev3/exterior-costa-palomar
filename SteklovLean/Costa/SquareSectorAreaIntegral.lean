module

public import SteklovLean.Costa.ArticleRadialGraphFTC
public import SteklovLean.Costa.PolarRadialGraphIntegral
public import SteklovLean.Costa.SquareCapSectorExtension

@[expose] public section

/-! Polar area integration in the four tangent charts of the centered square. -/

noncomputable section
namespace SteklovLean.Costa

open MeasureTheory Set

/-- The weighted planar integral over one exact square-cap sector, written in
the sector's tangent coordinate. The radial graph is the true square boundary
and the Jacobian `deriv angle` is retained. -/
theorem costa_integral_on_squarePolarSector_eq_tangentSector
    (j : Fin 4) (g : ℝ × ℝ → ℝ) (hg : Continuous g)
    (hInt : Integrable
      ((costaPolarRadialGraphRegion (fun _ => (1 / 3 : ℝ))
        costaSquarePolarRadius
        (costaSquareCapSectorAngle j (-1))
        (costaSquareCapSectorAngle j 1)).indicator
        (fun p => p.1 * g p))
      (volume.prod volume)) :
    (∫ p in costaPolarRadialGraphRegion (fun _ => (1 / 3 : ℝ))
        costaSquarePolarRadius
        (costaSquareCapSectorAngle j (-1))
        (costaSquareCapSectorAngle j 1), p.1 * g p) =
      ∫ t in (-1 : ℝ)..1,
        deriv (costaSquareCapSectorAngle j) t *
          (∫ r in (1 / 3 : ℝ)..costaSquareCapSectorRadius t,
            r * g (r, costaSquareCapSectorAngle j t)) := by
  let angle : ℝ → ℝ := costaSquareCapSectorAngle j
  let cap : ℝ → ℝ := costaSquarePolarRadius
  let radial : ℝ → unitInterval → ℝ := fun θ s =>
    1 / 3 + s.1 * (cap θ - 1 / 3)
  let inner : ℝ → ℝ := fun θ => (cap θ - 1 / 3) *
    (∫ s : unitInterval, radial θ s * g (radial θ s, θ))
  have hmax : Continuous costaSquarePolarMax := by
    exact (Real.continuous_cos.abs).max (Real.continuous_sin.abs)
  have hcap : Continuous cap := by
    dsimp [cap, costaSquarePolarRadius]
    apply continuous_const.div
      (continuous_const.mul hmax)
    intro θ
    have hM := costaSquarePolarMax_ge_half θ
    have hMpos : 0 < costaSquarePolarMax θ := by linarith
    exact ne_of_gt (mul_pos (by norm_num) hMpos)
  have hradial : Continuous (fun p : ℝ × unitInterval => radial p.1 p.2) := by
    exact continuous_const.add
      ((continuous_subtype_val.comp continuous_snd).mul
        ((hcap.comp continuous_fst).sub continuous_const))
  have hintegrand : Continuous
      (fun p : ℝ × unitInterval =>
        radial p.1 p.2 * g (radial p.1 p.2, p.1)) := by
    exact hradial.mul (hg.comp (hradial.prodMk continuous_fst))
  have hparamIntegral : Continuous (fun θ : ℝ =>
      ∫ s : unitInterval, radial θ s * g (radial θ s, θ)) := by
    have h := continuous_parametric_integral_of_continuous
      (μ := (volume : Measure unitInterval))
      (f := fun θ : ℝ => fun s : unitInterval =>
        radial θ s * g (radial θ s, θ)) hintegrand isCompact_univ
    simpa only [setIntegral_univ] using h
  have hinner : Continuous inner := by
    dsimp [inner]
    exact (hcap.sub continuous_const).mul hparamIntegral
  have hwidth : ∀ θ, (1 / 3 : ℝ) ≤ cap θ := by
    intro θ
    dsimp [cap]
    have h := costaSquarePolarRadius_lower θ
    linarith
  have hfiber (θ : ℝ) :
      (∫ r in Set.Icc (1 / 3 : ℝ) (cap θ), r * g (r, θ)) = inner θ := by
    have hAffine := costaArticle_unitInterval_affineIntegral_eq_intervalIntegral
      (1 / 3 : ℝ) (cap θ) (fun r => r * g (r, θ))
    have hset : (∫ r in Set.Icc (1 / 3 : ℝ) (cap θ), r * g (r, θ)) =
        ∫ r in (1 / 3 : ℝ)..cap θ, r * g (r, θ) := by
      calc
        _ = ∫ r in Set.Ioc (1 / 3 : ℝ) (cap θ), r * g (r, θ) :=
          integral_Icc_eq_integral_Ioc
        _ = ∫ r in (1 / 3 : ℝ)..cap θ, r * g (r, θ) :=
          (intervalIntegral.integral_of_le (hwidth θ)).symm
    calc
      _ = ∫ r in (1 / 3 : ℝ)..cap θ, r * g (r, θ) := hset
      _ = inner θ := by
        dsimp [inner, radial]
        exact hAffine.symm
  have hangleOrder : angle (-1) ≤ angle 1 := by
    dsimp [angle, costaSquareCapSectorAngle]
    have hneg : Real.arctan (-1 : ℝ) = -Real.pi / 4 := by
      rw [Real.arctan_neg, Real.arctan_one]
      ring
    rw [hneg, Real.arctan_one]
    nlinarith [Real.pi_pos]
  have hangleDeriv : Continuous (deriv angle) := by
    dsimp [angle]
    exact (costaSquareCapSectorAngle_deriv_contDiff j).continuous
  have hradialIdentity (t : ℝ) (ht : t ∈ Set.Icc (-1 : ℝ) 1) : cap (angle t) =
      costaSquareCapSectorRadius t := by
    dsimp [cap, angle]
    exact costaSquarePolarRadius_sectorAngle j t ht
  have hinnerInterval (θ : ℝ) : inner θ =
      ∫ r in (1 / 3 : ℝ)..cap θ, r * g (r, θ) := by
    dsimp [inner, radial]
    exact costaArticle_unitInterval_affineIntegral_eq_intervalIntegral
      (1 / 3 : ℝ) (cap θ) (fun r => r * g (r, θ))
  have hsubstitution :
      (∫ t in (-1 : ℝ)..1, inner (angle t) * deriv angle t) =
        ∫ θ in angle (-1)..angle 1, inner θ := by
    exact intervalIntegral.integral_comp_mul_deriv
      (a := (-1 : ℝ)) (b := 1) (f := angle) (f' := deriv angle) (g := inner)
      (fun t _ => by
        have ht := costaSquareCapSectorAngle_hasDerivAt j t
        have hD : deriv angle t = 1 / (1 + t ^ 2) := by
          simpa [angle] using ht.deriv
        rw [hD]
        simpa [angle] using ht)
      hangleDeriv.continuousOn hinner
  have hsetAngle :
      (∫ θ in Set.Icc (angle (-1)) (angle 1), inner θ) =
        ∫ θ in angle (-1)..angle 1, inner θ := by
    calc
      _ = ∫ θ in Set.Ioc (angle (-1)) (angle 1), inner θ :=
        integral_Icc_eq_integral_Ioc
      _ = ∫ θ in angle (-1)..angle 1, inner θ :=
        (intervalIntegral.integral_of_le hangleOrder).symm
  have hgraph := costa_integral_on_polarRadialGraph_eq_iterated
    (fun _ => (1 / 3 : ℝ)) cap
    (angle (-1)) (angle 1) (fun p => p.1 * g p)
    continuous_const hcap hInt
  calc
    _ = ∫ θ in Set.Icc (angle (-1)) (angle 1),
          ∫ r in Set.Icc (1 / 3 : ℝ) (cap θ), r * g (r, θ) := hgraph
    _ = ∫ θ in Set.Icc (angle (-1)) (angle 1), inner θ := by
          apply setIntegral_congr_fun measurableSet_Icc
          intro θ _
          exact hfiber θ
    _ = ∫ θ in angle (-1)..angle 1, inner θ := hsetAngle
    _ = ∫ t in (-1 : ℝ)..1, inner (angle t) * deriv angle t := hsubstitution.symm
    _ = ∫ t in (-1 : ℝ)..1,
          deriv angle t *
            (∫ r in (1 / 3 : ℝ)..costaSquareCapSectorRadius t,
              r * g (r, angle t)) := by
          apply intervalIntegral.integral_congr
          intro t ht
          change inner (angle t) * deriv angle t =
            deriv angle t *
              (∫ r in (1 / 3 : ℝ)..costaSquareCapSectorRadius t,
                r * g (r, angle t))
          rw [mul_comm, hinnerInterval (angle t)]
          have ht' : t ∈ Set.Icc (-1 : ℝ) 1 := by
            simpa only [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] using ht
          change deriv angle t *
              (∫ r in (1 / 3 : ℝ)..cap (angle t), r * g (r, angle t)) =
            deriv angle t *
              (∫ r in (1 / 3 : ℝ)..costaSquareCapSectorRadius t,
                r * g (r, angle t))
          rw [hradialIdentity t ht']

end SteklovLean.Costa
