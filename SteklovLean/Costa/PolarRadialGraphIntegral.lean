module

public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section

/-! Fubini decomposition for measurable regions between radial graphs. -/

noncomputable section
namespace SteklovLean.Costa

open MeasureTheory Set

/-- The closed radial strip over an angular interval. Coordinates are ordered
as `(radius, angle)`, matching Mathlib's polar-coordinate map. -/
def costaPolarRadialGraphRegion (a b : ℝ → ℝ) (lo hi : ℝ) : Set (ℝ × ℝ) :=
  {p | p.2 ∈ Set.Icc lo hi ∧ a p.2 ≤ p.1 ∧ p.1 ≤ b p.2}

theorem costaPolarRadialGraphRegion_measurable
    (a b : ℝ → ℝ) (lo hi : ℝ)
    (ha : Continuous a) (hb : Continuous b) :
    MeasurableSet (costaPolarRadialGraphRegion a b lo hi) := by
  have hangle : MeasurableSet {p : ℝ × ℝ | p.2 ∈ Set.Icc lo hi} :=
    measurableSet_Icc.preimage continuous_snd.measurable
  have hlower : MeasurableSet {p : ℝ × ℝ | a p.2 ≤ p.1} :=
    measurableSet_le (ha.comp continuous_snd).measurable continuous_fst.measurable
  have hupper : MeasurableSet {p : ℝ × ℝ | p.1 ≤ b p.2} :=
    measurableSet_le continuous_fst.measurable (hb.comp continuous_snd).measurable
  change MeasurableSet
    ({p : ℝ × ℝ | p.2 ∈ Set.Icc lo hi} ∩
      ({p | a p.2 ≤ p.1} ∩ {p | p.1 ≤ b p.2}))
  exact hangle.inter (hlower.inter hupper)

/-- Fubini's theorem for a radial strip, retaining the exact interval in each
fiber. Integrability is stated for the indicator on the product Lebesgue
measure; no continuity or integrability of the uncut function outside the
strip is assumed. -/
theorem costa_integral_on_polarRadialGraph_eq_iterated
    (a b : ℝ → ℝ) (lo hi : ℝ) (g : ℝ × ℝ → ℝ)
    (ha : Continuous a) (hb : Continuous b)
    (hg : Integrable
      ((costaPolarRadialGraphRegion a b lo hi).indicator g)
      (volume.prod volume)) :
    (∫ p in costaPolarRadialGraphRegion a b lo hi, g p) =
      ∫ θ in Set.Icc lo hi, ∫ r in Set.Icc (a θ) (b θ), g (r, θ) := by
  let S := costaPolarRadialGraphRegion a b lo hi
  have hS : MeasurableSet S := by
    simpa [S] using costaPolarRadialGraphRegion_measurable a b lo hi ha hb
  have hFubini := MeasureTheory.integral_prod_symm (S.indicator g) hg
  have hfiber (θ : ℝ) (hθ : θ ∈ Set.Icc lo hi) :
      (fun r : ℝ => S.indicator g (r, θ)) =
        (Set.Icc (a θ) (b θ)).indicator (fun r : ℝ => g (r, θ)) := by
    funext r
    have hθ' : lo ≤ θ ∧ θ ≤ hi := by simpa only [Set.mem_Icc] using hθ
    simp [S, costaPolarRadialGraphRegion, Set.indicator, hθ'.1, hθ'.2]
  have hzero (θ : ℝ) (hθ : θ ∉ Set.Icc lo hi) :
      (fun r : ℝ => S.indicator g (r, θ)) = 0 := by
    funext r
    have hθ' : ¬ (lo ≤ θ ∧ θ ≤ hi) := by
      simpa only [Set.mem_Icc] using hθ
    simp [S, costaPolarRadialGraphRegion, Set.indicator, hθ']
  have houter (θ : ℝ) :
      (∫ r, S.indicator g (r, θ)) =
        (Set.Icc lo hi).indicator
          (fun θ => ∫ r in Set.Icc (a θ) (b θ), g (r, θ)) θ := by
    by_cases hθ : θ ∈ Set.Icc lo hi
    · rw [Set.indicator_of_mem hθ, hfiber θ hθ]
      exact integral_indicator measurableSet_Icc
    · rw [Set.indicator_of_notMem hθ, hzero θ hθ]
      simp
  calc
    _ = ∫ p, S.indicator g p := (integral_indicator hS).symm
    _ = ∫ θ, ∫ r, S.indicator g (r, θ) := hFubini
    _ = ∫ θ, (Set.Icc lo hi).indicator
          (fun θ => ∫ r in Set.Icc (a θ) (b θ), g (r, θ)) θ := by
            apply MeasureTheory.integral_congr_ae
            filter_upwards with θ
            exact houter θ
    _ = ∫ θ in Set.Icc lo hi, ∫ r in Set.Icc (a θ) (b θ), g (r, θ) := by
          exact integral_indicator (μ := volume) (s := Set.Icc lo hi)
            (f := fun θ => ∫ r in Set.Icc (a θ) (b θ), g (r, θ))
            measurableSet_Icc

/-- A continuous radial graph in the plane has product Lebesgue measure zero.
This justifies splitting closed radial strips at a shared circle without
counting that interface twice. -/
theorem costaPolarRadialGraph_functionGraph_null
    (c : ℝ → ℝ) (hc : Continuous c) :
    (volume.prod volume) {p : ℝ × ℝ | p.1 = c p.2} = 0 := by
  let G : Set (ℝ × ℝ) := {p | p.1 = c p.2}
  let G' : Set (ℝ × ℝ) := {p | c p.1 = p.2}
  have hG : MeasurableSet G := by
    exact measurableSet_eq_fun continuous_fst.measurable
      (hc.comp continuous_snd).measurable
  have hG' : MeasurableSet G' := by
    exact measurableSet_eq_fun (hc.comp continuous_fst).measurable
      continuous_snd.measurable
  have hG'null : (volume.prod volume) G' = 0 := by
    rw [MeasureTheory.Measure.measure_prod_null hG']
    apply Filter.Eventually.of_forall
    intro θ
    simp [G']
  have hswap :
      Measure.map Prod.swap ((volume : Measure ℝ).prod (volume : Measure ℝ)) =
        (volume : Measure ℝ).prod (volume : Measure ℝ) := by
    exact MeasureTheory.Measure.prod_swap
  calc
    _ = Measure.map Prod.swap (volume.prod volume) G := by rw [hswap]
    _ = (volume.prod volume) (Prod.swap ⁻¹' G) := by
      rw [Measure.map_apply measurable_swap hG]
    _ = (volume.prod volume) G' := by
      congr 1
      ext p
      change p.2 = c p.1 ↔ c p.1 = p.2
      exact eq_comm
    _ = 0 := hG'null

/-- Split a polar radial strip at any continuous intermediate radial graph.
The two closed pieces overlap only on the graph, whose product area is zero;
all radial-order and integrability hypotheses remain explicit. -/
theorem costa_integral_on_polarRadialGraph_split
    (a c b : ℝ → ℝ) (lo hi : ℝ) (g : ℝ × ℝ → ℝ)
    (ha : Continuous a) (hc : Continuous c) (hb : Continuous b)
    (horder : ∀ θ ∈ Set.Icc lo hi, a θ ≤ c θ ∧ c θ ≤ b θ)
    (hg : Integrable
      ((costaPolarRadialGraphRegion a b lo hi).indicator g)
      (volume.prod volume)) :
    (∫ p in costaPolarRadialGraphRegion a b lo hi, g p) =
      (∫ p in costaPolarRadialGraphRegion a c lo hi, g p) +
        ∫ p in costaPolarRadialGraphRegion c b lo hi, g p := by
  let S := costaPolarRadialGraphRegion a b lo hi
  let L := costaPolarRadialGraphRegion a c lo hi
  let U := costaPolarRadialGraphRegion c b lo hi
  let G : Set (ℝ × ℝ) := {p | p.1 = c p.2}
  have hS : MeasurableSet S := by
    simpa [S] using costaPolarRadialGraphRegion_measurable a b lo hi ha hb
  have hL : MeasurableSet L := by
    simpa [L] using costaPolarRadialGraphRegion_measurable a c lo hi ha hc
  have hU : MeasurableSet U := by
    simpa [U] using costaPolarRadialGraphRegion_measurable c b lo hi hc hb
  have hLS : L ⊆ S := by
    intro p hp
    rcases hp with ⟨hpθ, hpa, hpc⟩
    exact ⟨hpθ, hpa, hpc.trans (horder p.2 hpθ).2⟩
  have hUS : U ⊆ S := by
    intro p hp
    rcases hp with ⟨hpθ, hpc, hpb⟩
    exact ⟨hpθ, (horder p.2 hpθ).1.trans hpc, hpb⟩
  have hUnion : L ∪ U = S := by
    ext p
    constructor
    · intro hp
      rcases hp with hp | hp
      · exact hLS hp
      · exact hUS hp
    · rintro ⟨hpθ, hpa, hpb⟩
      rcases le_total p.1 (c p.2) with hleft | hright
      · exact Or.inl ⟨hpθ, hpa, hleft⟩
      · exact Or.inr ⟨hpθ, hright, hpb⟩
  have hGnull : (volume.prod volume) G = 0 := by
    simpa [G] using costaPolarRadialGraph_functionGraph_null c hc
  have hDisjoint : AEDisjoint (volume.prod volume) L U := by
    change (volume.prod volume) (L ∩ U) = 0
    apply measure_mono_null (t := G) ?_ hGnull
    intro p hp
    rcases hp.1 with ⟨_, _, hpc⟩
    rcases hp.2 with ⟨_, hcp, _⟩
    exact le_antisymm hpc hcp
  have hOnS : IntegrableOn g S (volume.prod volume) := by
    have hIndicator : IntegrableOn (S.indicator g) Set.univ
        (volume.prod volume) := by
      simpa [IntegrableOn, S] using hg
    simpa only [Set.inter_univ] using
      (integrableOn_indicator_iff (s := S) (t := Set.univ) (f := g) hS.nullMeasurableSet).mp
        hIndicator
  have hOnL : IntegrableOn g L (volume.prod volume) := hOnS.mono_set hLS
  have hOnU : IntegrableOn g U (volume.prod volume) := hOnS.mono_set hUS
  calc
    _ = ∫ p in L ∪ U, g p := by rw [hUnion]
    _ = (∫ p in L, g p) + ∫ p in U, g p :=
      setIntegral_union₀ hDisjoint hU.nullMeasurableSet hOnL hOnU

end SteklovLean.Costa
