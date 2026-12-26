module

public import SteklovLean.Costa.RescaledMovingHoleDiagonal
public import SteklovLean.Costa.RescaledMovingHoleHarmonicLimit
public import SteklovLean.Costa.RescaledMovingHoleSymmetryLimit

@[expose] public section

/-! Compactness of the actual rescaled Costa jets on countable annular
exhaustions. The compact families and their scale thresholds remain tied to
the source fields from which they were built. -/

noncomputable section
set_option maxHeartbeats 5000000

namespace SteklovLean.Costa

open Filter Topology InnerProductSpace
open scoped BoundedContinuousFunction NNReal Laplacian

/-- Inclusion of one closed annulus into a larger closed annulus. -/
def costaRescaledAnnulusInclusion {a₁ b₁ a₂ b₂ : ℝ}
    (ha : a₂ ≤ a₁) (hb : b₁ ≤ b₂)
    (y : CostaRescaledAnnulus a₁ b₁) : CostaRescaledAnnulus a₂ b₂ :=
  ⟨y.val, ⟨le_trans ha y.property.1, le_trans y.property.2 hb⟩⟩

/-- Repackage the three actual compact families on one annulus, with a common
small-scale threshold and the exact moving-domain inclusion. -/
structure CostaRescaledAnnularJetCompactness
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (a b : ℝ) (α : ℝ≥0) where
  epsilon : ℝ
  epsilon_pos : 0 < epsilon
  value : CostaRescaledHessianDatum hHM α epsilon →
    CostaRescaledAnnulus a b →ᵇ ℝ
  gradient : CostaRescaledHessianDatum hHM α epsilon →
    CostaRescaledAnnulus a b →ᵇ CostaRescaledGradientCLM
  hessian : CostaRescaledHessianDatum hHM α epsilon →
    CostaRescaledAnnulus a b →ᵇ CostaRescaledHessianCLM
  value_eq : ∀ d y, value d y = costaRescaledValueFieldFamily hHM a b α epsilon d y
  gradient_eq : ∀ d y,
    gradient d y = costaRescaledGradientFieldFamily hHM a b α epsilon d y
  hessian_eq : ∀ d y,
    hessian d y = costaRescaledHessianFieldFamily hHM a b α epsilon d y
  value_compact : IsCompact (closure (Set.range value))
  gradient_compact : IsCompact (closure (Set.range gradient))
  hessian_compact : IsCompact (closure (Set.range hessian))
  inside : ∀ ε, 0 < ε → ε < epsilon → ∀ y : ℂ,
    a ≤ ‖y‖ → ‖y‖ ≤ b →
      omega + (ε / Real.pi) • y ∈ costaPhysicalHoleInteriorLift ε

/-- Widen the admissible-scale carrier without changing the physical source. -/
def costaRescaledDatumExtendCap
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (α : ℝ≥0)
    {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂)
    (d : CostaRescaledHessianDatum hHM α ε₁) :
    CostaRescaledHessianDatum hHM α ε₂ where
  ε := d.ε
  hε := d.hε
  hεscale := d.hεscale
  hε₀ := lt_of_lt_of_le d.hε₀ hε
  u := d.u
  hu := d.hu

/-- Put one actual datum in any smaller carrier for which its scale bound has
been proved. -/
def costaRescaledDatumWithBound
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (α : ℝ≥0)
    {ε₁ ε₂ : ℝ} (d : CostaRescaledHessianDatum hHM α ε₁)
    (hε₂ : d.ε < ε₂) : CostaRescaledHessianDatum hHM α ε₂ where
  ε := d.ε
  hε := d.hε
  hεscale := d.hεscale
  hε₀ := hε₂
  u := d.u
  hu := d.hu

/-- Every exterior annulus has compact families for the actual value, full
gradient, and full Hessian fields, under one common small-scale threshold. -/
theorem costaPhysicalHoleRescaledAnnularJetCompactness_exists
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (a b : ℝ)
    (ha : 1 < a) (hab : a ≤ b) (α : ℝ≥0) (hα : 0 < (α : ℝ)) :
    Nonempty (CostaRescaledAnnularJetCompactness hHM a b α) := by
  obtain ⟨εv, hεv, Bv₀, hBv₀, hcompactV₀⟩ :=
    costaPhysicalHoleRescaledValue_field_closure_compact_on_annulus
      hHM a b ha hab α hα
  obtain ⟨εg, hεg, Bg₀, hBg₀, hcompactG₀⟩ :=
    costaPhysicalHoleRescaledGradient_field_closure_compact_on_annulus
      hHM a b ha hab α hα
  obtain ⟨εh, hεh, Bh₀, hBh₀, hcompactH₀⟩ :=
    costaPhysicalHoleRescaledHessian_field_closure_compact_on_annulus
      hHM a b ha hab α hα
  obtain ⟨εdom, hεdom, hann⟩ :=
    costaPhysicalHoleInteriorLift_contains_rescaled_annulus_eventually
      hHM a b ha hab
  let ε₀ : ℝ := min εdom (min εv (min εg εh))
  have hε₀ : 0 < ε₀ := lt_min hεdom (lt_min hεv (lt_min hεg hεh))
  have hεv' : ε₀ ≤ εv :=
    le_trans (min_le_right _ _) (min_le_left _ _)
  have hεg' : ε₀ ≤ εg :=
    le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
  have hεh' : ε₀ ≤ εh :=
    le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))
  let restrictV : CostaRescaledHessianDatum hHM α ε₀ →
      CostaRescaledHessianDatum hHM α εv :=
    fun d => costaRescaledDatumExtendCap hHM α hεv' d
  let restrictG : CostaRescaledHessianDatum hHM α ε₀ →
      CostaRescaledHessianDatum hHM α εg :=
    fun d => costaRescaledDatumExtendCap hHM α hεg' d
  let restrictH : CostaRescaledHessianDatum hHM α ε₀ →
      CostaRescaledHessianDatum hHM α εh :=
    fun d => costaRescaledDatumExtendCap hHM α hεh' d
  let Bv : CostaRescaledHessianDatum hHM α ε₀ →
      CostaRescaledAnnulus a b →ᵇ ℝ := fun d => Bv₀ (restrictV d)
  let Bg : CostaRescaledHessianDatum hHM α ε₀ →
      CostaRescaledAnnulus a b →ᵇ CostaRescaledGradientCLM :=
    fun d => Bg₀ (restrictG d)
  let Bh : CostaRescaledHessianDatum hHM α ε₀ →
      CostaRescaledAnnulus a b →ᵇ CostaRescaledHessianCLM :=
    fun d => Bh₀ (restrictH d)
  have hBv : ∀ d y, Bv d y = costaRescaledValueFieldFamily hHM a b α ε₀ d y := by
    intro d y
    change Bv₀ (restrictV d) y = _
    rw [hBv₀ (restrictV d) y]
    rfl
  have hBg : ∀ d y, Bg d y = costaRescaledGradientFieldFamily hHM a b α ε₀ d y := by
    intro d y
    change Bg₀ (restrictG d) y = _
    rw [hBg₀ (restrictG d) y]
    rfl
  have hBh : ∀ d y, Bh d y = costaRescaledHessianFieldFamily hHM a b α ε₀ d y := by
    intro d y
    change Bh₀ (restrictH d) y = _
    rw [hBh₀ (restrictH d) y]
    rfl
  have hsubV : Set.range Bv ⊆ Set.range Bv₀ := by
    rintro f ⟨d, rfl⟩
    exact ⟨restrictV d, rfl⟩
  have hsubG : Set.range Bg ⊆ Set.range Bg₀ := by
    rintro f ⟨d, rfl⟩
    exact ⟨restrictG d, rfl⟩
  have hsubH : Set.range Bh ⊆ Set.range Bh₀ := by
    rintro f ⟨d, rfl⟩
    exact ⟨restrictH d, rfl⟩
  have hcompactV : IsCompact (closure (Set.range Bv)) :=
    hcompactV₀.of_isClosed_subset isClosed_closure (closure_mono hsubV)
  have hcompactG : IsCompact (closure (Set.range Bg)) :=
    hcompactG₀.of_isClosed_subset isClosed_closure (closure_mono hsubG)
  have hcompactH : IsCompact (closure (Set.range Bh)) :=
    hcompactH₀.of_isClosed_subset isClosed_closure (closure_mono hsubH)
  refine ⟨{
    epsilon := ε₀
    epsilon_pos := hε₀
    value := Bv
    gradient := Bg
    hessian := Bh
    value_eq := hBv
    gradient_eq := hBg
    hessian_eq := hBh
    value_compact := hcompactV
    gradient_compact := hcompactG
    hessian_compact := hcompactH
    inside := ?_
  }⟩
  intro ε hε hε₀' y hylo hyhi
  exact hann ε hε (lt_of_lt_of_le hε₀' (min_le_left _ _)) y hylo hyhi

/-- One subsequence gives uniformly convergent actual value, full-gradient,
and full-Hessian jets on every annulus in a countable family. Annuli may have
different small-scale thresholds. The returned bounded-continuous fields agree
with the original rescaled fields eventually at each fixed annulus. -/
theorem costaPhysicalHoleRescaledAnnularJets_exists_diagonal_subsequence
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (α : ℝ≥0)
    (εcap : ℝ) (a b : ℕ → ℝ)
    (D : ∀ i, CostaRescaledAnnularJetCompactness hHM (a i) (b i) α)
    (hinner : ∀ i j, i ≤ j → a j ≤ a i)
    (houter : ∀ i j, i ≤ j → b i ≤ b j)
    (sequence : ℕ → CostaRescaledHessianDatum hHM α εcap)
    (hε : Tendsto (fun n => (sequence n).ε) atTop (𝓝 0)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∃ Fv : ∀ i, ℕ → CostaRescaledAnnulus (a i) (b i) →ᵇ ℝ,
      ∃ Fg : ∀ i, ℕ → CostaRescaledAnnulus (a i) (b i) →ᵇ CostaRescaledGradientCLM,
      ∃ Fh : ∀ i, ℕ → CostaRescaledAnnulus (a i) (b i) →ᵇ CostaRescaledHessianCLM,
      ∃ Lv : ∀ i, CostaRescaledAnnulus (a i) (b i) →ᵇ ℝ,
      ∃ Lg : ∀ i, CostaRescaledAnnulus (a i) (b i) →ᵇ CostaRescaledGradientCLM,
      ∃ Lh : ∀ i, CostaRescaledAnnulus (a i) (b i) →ᵇ CostaRescaledHessianCLM,
        (∀ i, Tendsto (fun n => Fv i (φ n)) atTop (𝓝 (Lv i))) ∧
        (∀ i, Tendsto (fun n => Fg i (φ n)) atTop (𝓝 (Lg i))) ∧
        (∀ i, Tendsto (fun n => Fh i (φ n)) atTop (𝓝 (Lh i))) ∧
        (∀ i, ∀ᶠ n in atTop, ∀ y,
          Fv i (φ n) y = costaRescaledValueFieldFamily hHM (a i) (b i)
            α εcap (sequence (φ n)) y) ∧
        (∀ i, ∀ᶠ n in atTop, ∀ y,
          Fg i (φ n) y = costaRescaledGradientFieldFamily hHM (a i) (b i)
            α εcap (sequence (φ n)) y) ∧
        (∀ i, ∀ᶠ n in atTop, ∀ y,
          Fh i (φ n) y = costaRescaledHessianFieldFamily hHM (a i) (b i)
            α εcap (sequence (φ n)) y) ∧
        (∀ i j (hij : i ≤ j) y,
          Lv i y = Lv j (costaRescaledAnnulusInclusion
            (hinner i j hij) (houter i j hij) y)) ∧
        (∀ i j (hij : i ≤ j) y,
          Lg i y = Lg j (costaRescaledAnnulusInclusion
            (hinner i j hij) (houter i j hij) y)) ∧
        (∀ i j (hij : i ≤ j) y,
          Lh i y = Lh j (costaRescaledAnnulusInclusion
            (hinner i j hij) (houter i j hij) y)) := by
  let β : ℕ → Type := fun i =>
    (CostaRescaledAnnulus (a i) (b i) →ᵇ ℝ) ×
      ((CostaRescaledAnnulus (a i) (b i) →ᵇ CostaRescaledGradientCLM) ×
        (CostaRescaledAnnulus (a i) (b i) →ᵇ CostaRescaledHessianCLM))
  let K : ∀ i, Set (β i) := fun i =>
    closure (Set.range (D i).value) ×ˢ
      (closure (Set.range (D i).gradient) ×ˢ closure (Set.range (D i).hessian))
  have hK (i : ℕ) : IsCompact (K i) :=
    (D i).value_compact.prod ((D i).gradient_compact.prod (D i).hessian_compact)
  have hboundEvent (i : ℕ) :
      ∀ᶠ n in atTop, (sequence n).ε < (D i).epsilon := by
    have hmem : (0 : ℝ) ∈ Set.Iio (D i).epsilon := (D i).epsilon_pos
    have h := hε.eventually (isOpen_Iio.mem_nhds hmem)
    simpa only [Set.mem_Iio] using h
  let N : ℕ → ℕ := fun i => (eventually_atTop.1 (hboundEvent i)).choose
  have hN (i n : ℕ) (hn : N i ≤ n) : (sequence n).ε < (D i).epsilon :=
    (eventually_atTop.1 (hboundEvent i)).choose_spec n hn
  let pack : ∀ i (d : CostaRescaledHessianDatum hHM α εcap),
      d.ε < (D i).epsilon → β i := fun i d hd =>
    let d' := costaRescaledDatumWithBound hHM α d hd
    ((D i).value d', ((D i).gradient d', (D i).hessian d'))
  let x : ℕ → ∀ i, β i := fun n i =>
    if hd : (sequence n).ε < (D i).epsilon then
      pack i (sequence n) hd
    else
      pack i (sequence (N i)) (hN i (N i) le_rfl)
  have hx : ∀ i, ∀ᶠ n in atTop, x n i ∈ K i := by
    intro i
    filter_upwards [eventually_atTop.2 ⟨N i, fun n hn => hN i n hn⟩] with n hn
    have hd := hn
    have hxvalue : x n i = pack i (sequence n) hd := by
      simp [x, hd]
    rw [hxvalue]
    change (pack i (sequence n) hd).1 ∈ closure (Set.range (D i).value) ∧
      (pack i (sequence n) hd).2.1 ∈ closure (Set.range (D i).gradient) ∧
      (pack i (sequence n) hd).2.2 ∈ closure (Set.range (D i).hessian)
    exact ⟨subset_closure ⟨costaRescaledDatumWithBound hHM α (sequence n) hd, rfl⟩,
      ⟨subset_closure ⟨costaRescaledDatumWithBound hHM α (sequence n) hd, rfl⟩,
        subset_closure ⟨costaRescaledDatumWithBound hHM α (sequence n) hd, rfl⟩⟩⟩
  have hfirst (i : ℕ) : FirstCountableTopology (β i) := by
    dsimp [β]
    letI : FirstCountableTopology (CostaRescaledAnnulus (a i) (b i) →ᵇ ℝ) :=
      inferInstance
    letI : FirstCountableTopology
        (CostaRescaledAnnulus (a i) (b i) →ᵇ CostaRescaledGradientCLM) := inferInstance
    letI : FirstCountableTopology
        (CostaRescaledAnnulus (a i) (b i) →ᵇ CostaRescaledHessianCLM) := inferInstance
    letI : FirstCountableTopology
        ((CostaRescaledAnnulus (a i) (b i) →ᵇ CostaRescaledGradientCLM) ×
          (CostaRescaledAnnulus (a i) (b i) →ᵇ CostaRescaledHessianCLM)) :=
      TopologicalSpace.instFirstCountableTopologyProd
    exact TopologicalSpace.instFirstCountableTopologyProd
  letI : ∀ i, FirstCountableTopology (β i) := hfirst
  obtain ⟨y, φ, hφ, hcoord⟩ :=
    exists_subseq_tendsto_pi_of_eventually_mem K hK x hx
  let Fv : ∀ i, ℕ → CostaRescaledAnnulus (a i) (b i) →ᵇ ℝ :=
    fun i n => (x n i).1
  let Fg : ∀ i, ℕ → CostaRescaledAnnulus (a i) (b i) →ᵇ CostaRescaledGradientCLM :=
    fun i n => (x n i).2.1
  let Fh : ∀ i, ℕ → CostaRescaledAnnulus (a i) (b i) →ᵇ CostaRescaledHessianCLM :=
    fun i n => (x n i).2.2
  let Lv : ∀ i, CostaRescaledAnnulus (a i) (b i) →ᵇ ℝ := fun i => (y i).1
  let Lg : ∀ i, CostaRescaledAnnulus (a i) (b i) →ᵇ CostaRescaledGradientCLM :=
    fun i => (y i).2.1
  let Lh : ∀ i, CostaRescaledAnnulus (a i) (b i) →ᵇ CostaRescaledHessianCLM :=
    fun i => (y i).2.2
  have hlimV (i : ℕ) : Tendsto (fun n => Fv i (φ n)) atTop (𝓝 (Lv i)) := by
    exact (continuous_fst.continuousAt.tendsto.comp (hcoord i))
  have hlimG (i : ℕ) : Tendsto (fun n => Fg i (φ n)) atTop (𝓝 (Lg i)) := by
    exact ((continuous_fst.comp continuous_snd).continuousAt.tendsto.comp (hcoord i))
  have hlimH (i : ℕ) : Tendsto (fun n => Fh i (φ n)) atTop (𝓝 (Lh i)) := by
    exact ((continuous_snd.comp continuous_snd).continuousAt.tendsto.comp (hcoord i))
  have hφtop : Tendsto φ atTop atTop := hφ.tendsto_atTop
  have htail (i : ℕ) : ∀ᶠ n in atTop, N i ≤ φ n :=
    hφtop.eventually (eventually_ge_atTop (N i))
  have htailV (i n : ℕ) (hn : N i ≤ φ n) (z : CostaRescaledAnnulus (a i) (b i)) :
      Fv i (φ n) z = costaRescaledValueFieldFamily hHM (a i) (b i) α εcap
        (sequence (φ n)) z := by
    have hd := hN i (φ n) hn
    have hxvalue : x (φ n) i = pack i (sequence (φ n)) hd := by
      simp [x, hd]
    change (x (φ n) i).1 z = _
    rw [hxvalue]
    change (D i).value (costaRescaledDatumWithBound hHM α
      (sequence (φ n)) hd) z = _
    rw [(D i).value_eq _ z]
    rfl
  have htailG (i n : ℕ) (hn : N i ≤ φ n) (z : CostaRescaledAnnulus (a i) (b i)) :
      Fg i (φ n) z = costaRescaledGradientFieldFamily hHM (a i) (b i) α εcap
        (sequence (φ n)) z := by
    have hd := hN i (φ n) hn
    have hxvalue : x (φ n) i = pack i (sequence (φ n)) hd := by
      simp [x, hd]
    change (x (φ n) i).2.1 z = _
    rw [hxvalue]
    change (D i).gradient (costaRescaledDatumWithBound hHM α
      (sequence (φ n)) hd) z = _
    rw [(D i).gradient_eq _ z]
    rfl
  have htailH (i n : ℕ) (hn : N i ≤ φ n) (z : CostaRescaledAnnulus (a i) (b i)) :
      Fh i (φ n) z = costaRescaledHessianFieldFamily hHM (a i) (b i) α εcap
        (sequence (φ n)) z := by
    have hd := hN i (φ n) hn
    have hxvalue : x (φ n) i = pack i (sequence (φ n)) hd := by
      simp [x, hd]
    change (x (φ n) i).2.2 z = _
    rw [hxvalue]
    change (D i).hessian (costaRescaledDatumWithBound hHM α
      (sequence (φ n)) hd) z = _
    rw [(D i).hessian_eq _ z]
    rfl
  have hcompatibleV (i j : ℕ) (hij : i ≤ j)
      (z : CostaRescaledAnnulus (a i) (b i)) :
      Lv i z = Lv j (costaRescaledAnnulusInclusion
        (hinner i j hij) (houter i j hij) z) := by
    let zj := costaRescaledAnnulusInclusion (hinner i j hij) (houter i j hij) z
    have hleft : Tendsto (fun n => Fv i (φ n) z) atTop (𝓝 (Lv i z)) :=
      (continuous_eval_const z).continuousAt.tendsto.comp (hlimV i)
    have hright : Tendsto (fun n => Fv j (φ n) zj) atTop (𝓝 (Lv j zj)) :=
      (continuous_eval_const zj).continuousAt.tendsto.comp (hlimV j)
    have heq : (fun n => Fv i (φ n) z) =ᶠ[atTop]
        fun n => Fv j (φ n) zj := by
      filter_upwards [htail i, htail j] with n hi hj
      calc
        Fv i (φ n) z = costaRescaledValueFieldFamily hHM (a i) (b i) α εcap
            (sequence (φ n)) z := htailV i n hi z
        _ = costaRescaledValueFieldFamily hHM (a j) (b j) α εcap
            (sequence (φ n)) zj := by rfl
        _ = Fv j (φ n) zj := (htailV j n hj zj).symm
    exact tendsto_nhds_unique (hleft.congr' heq) hright
  have hcompatibleG (i j : ℕ) (hij : i ≤ j)
      (z : CostaRescaledAnnulus (a i) (b i)) :
      Lg i z = Lg j (costaRescaledAnnulusInclusion
        (hinner i j hij) (houter i j hij) z) := by
    let zj := costaRescaledAnnulusInclusion (hinner i j hij) (houter i j hij) z
    have hleft : Tendsto (fun n => Fg i (φ n) z) atTop (𝓝 (Lg i z)) :=
      (continuous_eval_const z).continuousAt.tendsto.comp (hlimG i)
    have hright : Tendsto (fun n => Fg j (φ n) zj) atTop (𝓝 (Lg j zj)) :=
      (continuous_eval_const zj).continuousAt.tendsto.comp (hlimG j)
    have heq : (fun n => Fg i (φ n) z) =ᶠ[atTop]
        fun n => Fg j (φ n) zj := by
      filter_upwards [htail i, htail j] with n hi hj
      calc
        Fg i (φ n) z = costaRescaledGradientFieldFamily hHM (a i) (b i) α εcap
            (sequence (φ n)) z := htailG i n hi z
        _ = costaRescaledGradientFieldFamily hHM (a j) (b j) α εcap
            (sequence (φ n)) zj := by rfl
        _ = Fg j (φ n) zj := (htailG j n hj zj).symm
    exact tendsto_nhds_unique (hleft.congr' heq) hright
  have hcompatibleH (i j : ℕ) (hij : i ≤ j)
      (z : CostaRescaledAnnulus (a i) (b i)) :
      Lh i z = Lh j (costaRescaledAnnulusInclusion
        (hinner i j hij) (houter i j hij) z) := by
    let zj := costaRescaledAnnulusInclusion (hinner i j hij) (houter i j hij) z
    have hleft : Tendsto (fun n => Fh i (φ n) z) atTop (𝓝 (Lh i z)) :=
      (continuous_eval_const z).continuousAt.tendsto.comp (hlimH i)
    have hright : Tendsto (fun n => Fh j (φ n) zj) atTop (𝓝 (Lh j zj)) :=
      (continuous_eval_const zj).continuousAt.tendsto.comp (hlimH j)
    have heq : (fun n => Fh i (φ n) z) =ᶠ[atTop]
        fun n => Fh j (φ n) zj := by
      filter_upwards [htail i, htail j] with n hi hj
      calc
        Fh i (φ n) z = costaRescaledHessianFieldFamily hHM (a i) (b i) α εcap
            (sequence (φ n)) z := htailH i n hi z
        _ = costaRescaledHessianFieldFamily hHM (a j) (b j) α εcap
            (sequence (φ n)) zj := by rfl
        _ = Fh j (φ n) zj := (htailH j n hj zj).symm
    exact tendsto_nhds_unique (hleft.congr' heq) hright
  refine ⟨φ, hφ, Fv, Fg, Fh, Lv, Lg, Lh, hlimV, hlimG, hlimH,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    filter_upwards [htail i] with n hn z
    exact htailV i n hn z
  · intro i
    filter_upwards [htail i] with n hn z
    exact htailG i n hn z
  · intro i
    filter_upwards [htail i] with n hn z
    exact htailH i n hn z
  · exact hcompatibleV
  · exact hcompatibleG
  · exact hcompatibleH

/-- A fixed annulus limit from the countable diagonal family has the expected
first derivative. The local sequence starts after the annulus-specific scale
threshold, and its limit is the same limit selected by the global diagonal. -/
theorem costaRescaledAnnularLimit_value_has_gradient
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (a b : ℝ)
    (ha : 1 < a) (hab : a ≤ b) (α : ℝ≥0)
    (D : CostaRescaledAnnularJetCompactness hHM a b α)
    (εcap : ℝ) (sequence : ℕ → CostaRescaledHessianDatum hHM α εcap)
    (hε : Tendsto (fun n => (sequence n).ε) atTop (𝓝 0))
    (φ : ℕ → ℕ) (hφ : StrictMono φ)
    (Fv : ℕ → CostaRescaledAnnulus a b →ᵇ ℝ)
    (Fg : ℕ → CostaRescaledAnnulus a b →ᵇ CostaRescaledGradientCLM)
    (limitV : CostaRescaledAnnulus a b →ᵇ ℝ)
    (limitG : CostaRescaledAnnulus a b →ᵇ CostaRescaledGradientCLM)
    (hlimV : Tendsto (fun n => Fv (φ n)) atTop (𝓝 limitV))
    (hlimG : Tendsto (fun n => Fg (φ n)) atTop (𝓝 limitG))
    (hactualV : ∀ᶠ n in atTop, ∀ y,
      Fv (φ n) y = costaRescaledValueFieldFamily hHM a b α εcap
        (sequence (φ n)) y)
    (hactualG : ∀ᶠ n in atTop, ∀ y,
      Fg (φ n) y = costaRescaledGradientFieldFamily hHM a b α εcap
        (sequence (φ n)) y) :
    ∀ x : ℂ, a < ‖x‖ → ‖x‖ < b →
      HasFDerivAt
        (fun z : ℂ => if hz : a ≤ ‖z‖ ∧ ‖z‖ ≤ b then limitV ⟨z, hz⟩ else 0)
        ((if hx : a ≤ ‖x‖ ∧ ‖x‖ ≤ b then limitG ⟨x, hx⟩ else 0)) x := by
  have hboundEvent : ∀ᶠ n in atTop, (sequence n).ε < D.epsilon := by
    have hmem : (0 : ℝ) ∈ Set.Iio D.epsilon := D.epsilon_pos
    have h := hε.eventually (isOpen_Iio.mem_nhds hmem)
    simpa only [Set.mem_Iio] using h
  let N : ℕ := (eventually_atTop.1 hboundEvent).choose
  have hN (n : ℕ) (hn : N ≤ n) : (sequence n).ε < D.epsilon :=
    (eventually_atTop.1 hboundEvent).choose_spec n hn
  have hφtop : Tendsto φ atTop atTop := hφ.tendsto_atTop
  have htail : ∀ᶠ n in atTop, N ≤ φ n :=
    hφtop.eventually (eventually_ge_atTop N)
  let k : ℕ := (eventually_atTop.1 htail).choose
  have hk (n : ℕ) (hn : k ≤ n) : N ≤ φ n :=
    (eventually_atTop.1 htail).choose_spec n hn
  let shift : ℕ → ℕ := fun n => n + k
  have hshift : Tendsto (fun n => φ (shift n)) atTop atTop :=
    hφtop.comp (tendsto_add_atTop_nat k)
  let tail : ℕ → CostaRescaledHessianDatum hHM α D.epsilon := fun n =>
    costaRescaledDatumWithBound hHM α (sequence (φ (shift n)))
      (hN (φ (shift n)) (hk (shift n) (by simp [shift])))
  have hεtail : Tendsto (fun n => (tail n).ε) atTop (𝓝 0) := by
    change Tendsto (fun n => (sequence (φ (n + k))).ε) atTop (𝓝 0)
    exact hε.comp hshift
  have hlimVshift : Tendsto (fun n => Fv (φ (shift n))) atTop (𝓝 limitV) :=
    hlimV.comp (tendsto_add_atTop_nat k)
  have hlimGshift : Tendsto (fun n => Fg (φ (shift n))) atTop (𝓝 limitG) :=
    hlimG.comp (tendsto_add_atTop_nat k)
  obtain ⟨MV, hMV⟩ := (eventually_atTop.1 hactualV)
  obtain ⟨MG, hMG⟩ := (eventually_atTop.1 hactualG)
  have hEqV : (fun n => D.value (tail n)) =ᶠ[atTop]
      fun n => Fv (φ (shift n)) := by
    filter_upwards [eventually_atTop.2 ⟨MV, fun n hn => hMV (shift n) (by
      dsimp [shift]
      omega)⟩]
      with n hn
    ext y
    calc
      D.value (tail n) y = costaRescaledValueFieldFamily hHM a b α D.epsilon
          (tail n) y := D.value_eq (tail n) y
      _ = costaRescaledValueFieldFamily hHM a b α εcap
          (sequence (φ (shift n))) y := by rfl
      _ = Fv (φ (shift n)) y := (hn y).symm
  have hEqG : (fun n => D.gradient (tail n)) =ᶠ[atTop]
      fun n => Fg (φ (shift n)) := by
    filter_upwards [eventually_atTop.2 ⟨MG, fun n hn => hMG (shift n) (by
      dsimp [shift]
      omega)⟩]
      with n hn
    ext y v
    calc
      (D.gradient (tail n) y) v =
          (costaRescaledGradientFieldFamily hHM a b α D.epsilon (tail n) y) v := by
        rw [D.gradient_eq]
      _ = (costaRescaledGradientFieldFamily hHM a b α εcap
          (sequence (φ (shift n))) y) v := by rfl
      _ = (Fg (φ (shift n)) y) v := by rw [(hn y).symm]
  have hlimVtail : Tendsto (fun n => D.value (tail n)) atTop (𝓝 limitV) :=
    hlimVshift.congr' hEqV.symm
  have hlimGtail : Tendsto (fun n => D.gradient (tail n)) atTop (𝓝 limitG) :=
    hlimGshift.congr' hEqG.symm
  have hmoving : ∀ n x, a ≤ ‖x‖ → ‖x‖ ≤ b →
      omega + ((tail n).ε / Real.pi) • x ∈
        costaPhysicalHoleInteriorLift (tail n).ε := by
    intro n x hxlo hxhi
    exact D.inside (tail n).ε (tail n).hε (tail n).hε₀ x hxlo hxhi
  have hderiv := costaPhysicalHoleRescaledValue_limit_has_gradient_on_open_annulus
    hHM a b ha hab α D.epsilon tail D.value D.gradient
    D.value_eq D.gradient_eq limitV limitG hlimVtail hlimGtail hmoving
  exact hderiv

/-- Uniform normalization of each annular gradient limit. The bound comes
from the actual rescaled-gradient estimate and the datum's `‖u‖ ≤ 1`, passed
through the same eventual identification and uniform limit used to define the
annular field. -/
theorem costaRescaledAnnularLimit_gradient_norm_le
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (a b : ℝ)
    (α : ℝ≥0)
    (D : CostaRescaledAnnularJetCompactness hHM a b α)
    (εcap : ℝ) (sequence : ℕ → CostaRescaledHessianDatum hHM α εcap)
    (hε : Tendsto (fun n => (sequence n).ε) atTop (𝓝 0))
    (φ : ℕ → ℕ) (hφ : StrictMono φ)
    (Fg : ℕ → CostaRescaledAnnulus a b →ᵇ CostaRescaledGradientCLM)
    (limitG : CostaRescaledAnnulus a b →ᵇ CostaRescaledGradientCLM)
    (hlimG : Tendsto (fun n => Fg (φ n)) atTop (𝓝 limitG))
    (hactualG : ∀ᶠ n in atTop, ∀ y,
      Fg (φ n) y = costaRescaledGradientFieldFamily hHM a b α εcap
        (sequence (φ n)) y) :
    ∀ y, ‖limitG y‖ ≤ 1 / Real.pi := by
  have hboundEvent : ∀ᶠ n in atTop, (sequence n).ε < D.epsilon := by
    have hmem : (0 : ℝ) ∈ Set.Iio D.epsilon := D.epsilon_pos
    have h := hε.eventually (isOpen_Iio.mem_nhds hmem)
    simpa only [Set.mem_Iio] using h
  let N : ℕ := (eventually_atTop.1 hboundEvent).choose
  have hN (n : ℕ) (hn : N ≤ n) : (sequence n).ε < D.epsilon :=
    (eventually_atTop.1 hboundEvent).choose_spec n hn
  have hφtop : Tendsto φ atTop atTop := hφ.tendsto_atTop
  have htail : ∀ᶠ n in atTop, N ≤ φ n :=
    hφtop.eventually (eventually_ge_atTop N)
  obtain ⟨M, hactual⟩ := (eventually_atTop.1 hactualG)
  have hactualTail : ∀ᶠ n in atTop, M ≤ n :=
    eventually_ge_atTop M
  intro y
  have hpoint : Tendsto (fun n => Fg (φ n) y) atTop (𝓝 (limitG y)) :=
    (continuous_eval_const y).continuousAt.tendsto.comp hlimG
  have hnorm : Tendsto (fun n => ‖Fg (φ n) y‖) atTop
      (𝓝 ‖limitG y‖) :=
    continuous_norm.continuousAt.tendsto.comp hpoint
  have hbound : ∀ᶠ n in atTop, ‖Fg (φ n) y‖ ≤ 1 / Real.pi := by
    filter_upwards [htail, hactualTail] with n hnscale hnactual
    have hεinner : (sequence (φ n)).ε < D.epsilon := hN (φ n) hnscale
    have hyinside : omega + ((sequence (φ n)).ε / Real.pi) • y.val ∈
        costaPhysicalHoleInteriorLift (sequence (φ n)).ε := by
      exact D.inside (sequence (φ n)).ε (sequence (φ n)).hε hεinner
        y.val y.property.1 y.property.2
    have hgrad := costaPhysicalHoleRescaledJacobiReadout_fderiv_norm_le
      hHM (sequence (φ n)).ε (sequence (φ n)).hε α
      (sequence (φ n)).u y.val hyinside
    have hactualBound :
        ‖costaRescaledGradientFieldFamily hHM a b α εcap
          (sequence (φ n)) y‖ ≤ 1 / Real.pi := by
      change ‖fderiv ℝ (costaPhysicalHoleRescaledJacobiReadout hHM
        (sequence (φ n)).ε (sequence (φ n)).hε α (sequence (φ n)).u) y.val‖ ≤ _
      exact hgrad.trans (div_le_div_of_nonneg_right (sequence (φ n)).hu
        Real.pi_pos.le)
    rw [hactual n hnactual y]
    exact hactualBound
  exact isClosed_Iic.mem_of_tendsto hnorm hbound

/-- Uniform normalization of each annular Hessian limit. The estimate is
inherited from the second derivative of the actual rescaled readout and
passed through the same eventual identification and uniform limit. -/
theorem costaRescaledAnnularLimit_hessian_norm_le
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (a b : ℝ)
    (α : ℝ≥0)
    (D : CostaRescaledAnnularJetCompactness hHM a b α)
    (εcap : ℝ) (sequence : ℕ → CostaRescaledHessianDatum hHM α εcap)
    (hε : Tendsto (fun n => (sequence n).ε) atTop (𝓝 0))
    (φ : ℕ → ℕ) (hφ : StrictMono φ)
    (Fh : ℕ → CostaRescaledAnnulus a b →ᵇ CostaRescaledHessianCLM)
    (limitH : CostaRescaledAnnulus a b →ᵇ CostaRescaledHessianCLM)
    (hlimH : Tendsto (fun n => Fh (φ n)) atTop (𝓝 limitH))
    (hactualH : ∀ᶠ n in atTop, ∀ y,
      Fh (φ n) y = costaRescaledHessianFieldFamily hHM a b α εcap
        (sequence (φ n)) y) :
    ∀ y, ‖limitH y‖ ≤ 1 / Real.pi ^ 2 := by
  have hboundEvent : ∀ᶠ n in atTop, (sequence n).ε < D.epsilon := by
    have hmem : (0 : ℝ) ∈ Set.Iio D.epsilon := D.epsilon_pos
    have h := hε.eventually (isOpen_Iio.mem_nhds hmem)
    simpa only [Set.mem_Iio] using h
  let N : ℕ := (eventually_atTop.1 hboundEvent).choose
  have hN (n : ℕ) (hn : N ≤ n) : (sequence n).ε < D.epsilon :=
    (eventually_atTop.1 hboundEvent).choose_spec n hn
  have hφtop : Tendsto φ atTop atTop := hφ.tendsto_atTop
  have htail : ∀ᶠ n in atTop, N ≤ φ n :=
    hφtop.eventually (eventually_ge_atTop N)
  obtain ⟨M, hactual⟩ := (eventually_atTop.1 hactualH)
  have hactualTail : ∀ᶠ n in atTop, M ≤ n := eventually_ge_atTop M
  intro y
  have hpoint : Tendsto (fun n => Fh (φ n) y) atTop (𝓝 (limitH y)) :=
    (continuous_eval_const y).continuousAt.tendsto.comp hlimH
  have hnorm : Tendsto (fun n => ‖Fh (φ n) y‖) atTop
      (𝓝 ‖limitH y‖) :=
    (continuous_norm.tendsto (limitH y)).comp hpoint
  have hbound : ∀ᶠ n in atTop, ‖Fh (φ n) y‖ ≤ 1 / Real.pi ^ 2 := by
    filter_upwards [htail, hactualTail] with n hnscale hnactual
    have hεinner : (sequence (φ n)).ε < D.epsilon := hN (φ n) hnscale
    have hyinside : omega + ((sequence (φ n)).ε / Real.pi) • y.val ∈
        costaPhysicalHoleInteriorLift (sequence (φ n)).ε := by
      exact D.inside (sequence (φ n)).ε (sequence (φ n)).hε hεinner
        y.val y.property.1 y.property.2
    have hsecond := costaPhysicalHoleRescaledJacobiReadout_second_fderiv_norm_le
      hHM (sequence (φ n)).ε (sequence (φ n)).hε
      (sequence (φ n)).hεscale α (sequence (φ n)).u y.val hyinside
    have hactualBound :
        ‖costaRescaledHessianFieldFamily hHM a b α εcap
          (sequence (φ n)) y‖ ≤ 1 / Real.pi ^ 2 := by
      change ‖fderiv ℝ (fun z => fderiv ℝ
        (costaPhysicalHoleRescaledJacobiReadout hHM
          (sequence (φ n)).ε (sequence (φ n)).hε α (sequence (φ n)).u) z)
        y.val‖ ≤ _
      exact hsecond.trans (div_le_div_of_nonneg_right
        (sequence (φ n)).hu (sq_nonneg Real.pi))
    rw [hactual n hnactual y]
    exact hactualBound
  exact isClosed_Iic.mem_of_tendsto hnorm hbound

/-- The same threshold-shift argument identifies the second derivative of a
fixed annulus limit selected by the global diagonal. -/
theorem costaRescaledAnnularLimit_gradient_has_hessian
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (a b : ℝ)
    (ha : 1 < a) (hab : a ≤ b) (α : ℝ≥0)
    (D : CostaRescaledAnnularJetCompactness hHM a b α)
    (εcap : ℝ) (sequence : ℕ → CostaRescaledHessianDatum hHM α εcap)
    (hε : Tendsto (fun n => (sequence n).ε) atTop (𝓝 0))
    (φ : ℕ → ℕ) (hφ : StrictMono φ)
    (Fg : ℕ → CostaRescaledAnnulus a b →ᵇ CostaRescaledGradientCLM)
    (Fh : ℕ → CostaRescaledAnnulus a b →ᵇ CostaRescaledHessianCLM)
    (limitG : CostaRescaledAnnulus a b →ᵇ CostaRescaledGradientCLM)
    (limitH : CostaRescaledAnnulus a b →ᵇ CostaRescaledHessianCLM)
    (hlimG : Tendsto (fun n => Fg (φ n)) atTop (𝓝 limitG))
    (hlimH : Tendsto (fun n => Fh (φ n)) atTop (𝓝 limitH))
    (hactualG : ∀ᶠ n in atTop, ∀ y,
      Fg (φ n) y = costaRescaledGradientFieldFamily hHM a b α εcap
        (sequence (φ n)) y)
    (hactualH : ∀ᶠ n in atTop, ∀ y,
      Fh (φ n) y = costaRescaledHessianFieldFamily hHM a b α εcap
        (sequence (φ n)) y) :
    ∀ x : ℂ, a < ‖x‖ → ‖x‖ < b →
      HasFDerivAt
        (fun z : ℂ => if hz : a ≤ ‖z‖ ∧ ‖z‖ ≤ b then limitG ⟨z, hz⟩ else 0)
        ((if hx : a ≤ ‖x‖ ∧ ‖x‖ ≤ b then limitH ⟨x, hx⟩ else 0)) x := by
  have hboundEvent : ∀ᶠ n in atTop, (sequence n).ε < D.epsilon := by
    have hmem : (0 : ℝ) ∈ Set.Iio D.epsilon := D.epsilon_pos
    have h := hε.eventually (isOpen_Iio.mem_nhds hmem)
    simpa only [Set.mem_Iio] using h
  let N : ℕ := (eventually_atTop.1 hboundEvent).choose
  have hN (n : ℕ) (hn : N ≤ n) : (sequence n).ε < D.epsilon :=
    (eventually_atTop.1 hboundEvent).choose_spec n hn
  have hφtop : Tendsto φ atTop atTop := hφ.tendsto_atTop
  have htail : ∀ᶠ n in atTop, N ≤ φ n :=
    hφtop.eventually (eventually_ge_atTop N)
  let k : ℕ := (eventually_atTop.1 htail).choose
  have hk (n : ℕ) (hn : k ≤ n) : N ≤ φ n :=
    (eventually_atTop.1 htail).choose_spec n hn
  let shift : ℕ → ℕ := fun n => n + k
  have hshift : Tendsto (fun n => φ (shift n)) atTop atTop :=
    hφtop.comp (tendsto_add_atTop_nat k)
  let tail : ℕ → CostaRescaledHessianDatum hHM α D.epsilon := fun n =>
    costaRescaledDatumWithBound hHM α (sequence (φ (shift n)))
      (hN (φ (shift n)) (hk (shift n) (by simp [shift])))
  have hlimGshift : Tendsto (fun n => Fg (φ (shift n))) atTop (𝓝 limitG) :=
    hlimG.comp (tendsto_add_atTop_nat k)
  have hlimHshift : Tendsto (fun n => Fh (φ (shift n))) atTop (𝓝 limitH) :=
    hlimH.comp (tendsto_add_atTop_nat k)
  obtain ⟨MG, hMG⟩ := (eventually_atTop.1 hactualG)
  obtain ⟨MH, hMH'⟩ := (eventually_atTop.1 hactualH)
  have hEqG : (fun n => D.gradient (tail n)) =ᶠ[atTop]
      fun n => Fg (φ (shift n)) := by
    filter_upwards [eventually_atTop.2 ⟨MG, fun n hn => hMG (shift n) (by
      dsimp [shift]
      omega)⟩] with n hn
    apply BoundedContinuousFunction.ext
    intro y
    calc
      D.gradient (tail n) y = costaRescaledGradientFieldFamily hHM a b α D.epsilon
          (tail n) y := D.gradient_eq (tail n) y
      _ = costaRescaledGradientFieldFamily hHM a b α εcap
          (sequence (φ (shift n))) y := by rfl
      _ = Fg (φ (shift n)) y := (hn y).symm
  have hEqH : (fun n => D.hessian (tail n)) =ᶠ[atTop]
      fun n => Fh (φ (shift n)) := by
    filter_upwards [eventually_atTop.2 ⟨MH, fun n hn => hMH' (shift n) (by
      dsimp [shift]
      omega)⟩] with n hn
    apply BoundedContinuousFunction.ext
    intro y
    calc
      D.hessian (tail n) y = costaRescaledHessianFieldFamily hHM a b α D.epsilon
          (tail n) y := D.hessian_eq (tail n) y
      _ = costaRescaledHessianFieldFamily hHM a b α εcap
          (sequence (φ (shift n))) y := by rfl
      _ = Fh (φ (shift n)) y := (hn y).symm
  have hlimGtail : Tendsto (fun n => D.gradient (tail n)) atTop (𝓝 limitG) :=
    hlimGshift.congr' hEqG.symm
  have hlimHtail : Tendsto (fun n => D.hessian (tail n)) atTop (𝓝 limitH) :=
    hlimHshift.congr' hEqH.symm
  have hmoving : ∀ n x, a ≤ ‖x‖ → ‖x‖ ≤ b →
      omega + ((tail n).ε / Real.pi) • x ∈
        costaPhysicalHoleInteriorLift (tail n).ε := by
    intro n x hxlo hxhi
    exact D.inside (tail n).ε (tail n).hε (tail n).hε₀ x hxlo hxhi
  exact costaPhysicalHoleRescaledGradient_limit_has_hessian_on_open_annulus
    hHM a b ha hab α D.epsilon tail D.gradient D.hessian
    D.gradient_eq D.hessian_eq limitG limitH hlimGtail hlimHtail hmoving

/-- A diagonal limit is harmonic on each fixed annulus when the actual
weighted Jacobi residual tends to zero. As above, the annulus-specific tail
starts after the compactness threshold; the extra cap hypothesis ensures the
weighted source is defined on every term of that tail. -/
theorem costaRescaledAnnularLimit_harmonic
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (a b : ℝ)
    (ha : 1 < a) (hab : a ≤ b) (α : ℝ≥0) (hα : α ≤ 1)
    (D : CostaRescaledAnnularJetCompactness hHM a b α)
    (εcap : ℝ) (hcap : εcap ≤ costaWeightedSourceValueHolderRadius hHM)
    (sequence : ℕ → CostaRescaledHessianDatum hHM α εcap)
    (hε : Tendsto (fun n => (sequence n).ε) atTop (𝓝 0))
    (hY : Tendsto (fun n => ‖costaWeightedHoleJacobi hHM
      (sequence n).ε (sequence n).hε
      ((sequence n).hε₀.trans_le hcap) α hα ((sequence n).u)‖)
      atTop (𝓝 0))
    (φ : ℕ → ℕ) (hφ : StrictMono φ)
    (Fv : ℕ → CostaRescaledAnnulus a b →ᵇ ℝ)
    (Fg : ℕ → CostaRescaledAnnulus a b →ᵇ CostaRescaledGradientCLM)
    (Fh : ℕ → CostaRescaledAnnulus a b →ᵇ CostaRescaledHessianCLM)
    (limitV : CostaRescaledAnnulus a b →ᵇ ℝ)
    (limitG : CostaRescaledAnnulus a b →ᵇ CostaRescaledGradientCLM)
    (limitH : CostaRescaledAnnulus a b →ᵇ CostaRescaledHessianCLM)
    (hlimV : Tendsto (fun n => Fv (φ n)) atTop (𝓝 limitV))
    (hlimG : Tendsto (fun n => Fg (φ n)) atTop (𝓝 limitG))
    (hlimH : Tendsto (fun n => Fh (φ n)) atTop (𝓝 limitH))
    (hactualV : ∀ᶠ n in atTop, ∀ y,
      Fv (φ n) y = costaRescaledValueFieldFamily hHM a b α εcap
        (sequence (φ n)) y)
    (hactualG : ∀ᶠ n in atTop, ∀ y,
      Fg (φ n) y = costaRescaledGradientFieldFamily hHM a b α εcap
        (sequence (φ n)) y)
    (hactualH : ∀ᶠ n in atTop, ∀ y,
      Fh (φ n) y = costaRescaledHessianFieldFamily hHM a b α εcap
        (sequence (φ n)) y) :
    ∀ x : ℂ, a < ‖x‖ → ‖x‖ < b →
      Δ (fun z : ℂ => if hz : a ≤ ‖z‖ ∧ ‖z‖ ≤ b then limitV ⟨z, hz⟩ else 0) x = 0 := by
  have hboundEvent : ∀ᶠ n in atTop, (sequence n).ε < D.epsilon := by
    have hmem : (0 : ℝ) ∈ Set.Iio D.epsilon := D.epsilon_pos
    have h := hε.eventually (isOpen_Iio.mem_nhds hmem)
    simpa only [Set.mem_Iio] using h
  let N : ℕ := (eventually_atTop.1 hboundEvent).choose
  have hN (n : ℕ) (hn : N ≤ n) : (sequence n).ε < D.epsilon :=
    (eventually_atTop.1 hboundEvent).choose_spec n hn
  have hφtop : Tendsto φ atTop atTop := hφ.tendsto_atTop
  have htail : ∀ᶠ n in atTop, N ≤ φ n :=
    hφtop.eventually (eventually_ge_atTop N)
  let k : ℕ := (eventually_atTop.1 htail).choose
  have hk (n : ℕ) (hn : k ≤ n) : N ≤ φ n :=
    (eventually_atTop.1 htail).choose_spec n hn
  let shift : ℕ → ℕ := fun n => n + k
  have hshift : Tendsto (fun n => φ (shift n)) atTop atTop :=
    hφtop.comp (tendsto_add_atTop_nat k)
  let tail : ℕ → CostaRescaledHessianDatum hHM α D.epsilon := fun n =>
    costaRescaledDatumWithBound hHM α (sequence (φ (shift n)))
      (hN (φ (shift n)) (hk (shift n) (by simp [shift])))
  have hεtail : Tendsto (fun n => (tail n).ε) atTop (𝓝 0) := by
    change Tendsto (fun n => (sequence (φ (n + k))).ε) atTop (𝓝 0)
    exact hε.comp hshift
  have hρtail (n : ℕ) : (tail n).ε < costaWeightedSourceValueHolderRadius hHM := by
    change (sequence (φ (shift n))).ε < costaWeightedSourceValueHolderRadius hHM
    exact ((sequence (φ (shift n))).hε₀).trans_le hcap
  have hYtail : Tendsto (fun n => ‖costaWeightedHoleJacobi hHM
      (tail n).ε (tail n).hε (hρtail n) α hα ((tail n).u)‖)
      atTop (𝓝 0) := by
    change Tendsto (fun n => ‖costaWeightedHoleJacobi hHM
      (sequence (φ (shift n))).ε (sequence (φ (shift n))).hε
      (((sequence (φ (shift n))).hε₀).trans_le hcap) α hα
      ((sequence (φ (shift n))).u)‖) atTop (𝓝 0)
    exact hY.comp hshift
  have hlimVshift : Tendsto (fun n => Fv (φ (shift n))) atTop (𝓝 limitV) :=
    hlimV.comp (tendsto_add_atTop_nat k)
  have hlimGshift : Tendsto (fun n => Fg (φ (shift n))) atTop (𝓝 limitG) :=
    hlimG.comp (tendsto_add_atTop_nat k)
  have hlimHshift : Tendsto (fun n => Fh (φ (shift n))) atTop (𝓝 limitH) :=
    hlimH.comp (tendsto_add_atTop_nat k)
  obtain ⟨MV, hMV⟩ := (eventually_atTop.1 hactualV)
  obtain ⟨MG, hMG⟩ := (eventually_atTop.1 hactualG)
  obtain ⟨MH, hMH'⟩ := (eventually_atTop.1 hactualH)
  have hEqV : (fun n => D.value (tail n)) =ᶠ[atTop]
      fun n => Fv (φ (shift n)) := by
    filter_upwards [eventually_atTop.2 ⟨MV, fun n hn => hMV (shift n) (by
      dsimp [shift]
      omega)⟩] with n hn
    apply BoundedContinuousFunction.ext
    intro y
    calc
      D.value (tail n) y = costaRescaledValueFieldFamily hHM a b α D.epsilon
          (tail n) y := D.value_eq (tail n) y
      _ = costaRescaledValueFieldFamily hHM a b α εcap
          (sequence (φ (shift n))) y := by rfl
      _ = Fv (φ (shift n)) y := (hn y).symm
  have hEqG : (fun n => D.gradient (tail n)) =ᶠ[atTop]
      fun n => Fg (φ (shift n)) := by
    filter_upwards [eventually_atTop.2 ⟨MG, fun n hn => hMG (shift n) (by
      dsimp [shift]
      omega)⟩] with n hn
    apply BoundedContinuousFunction.ext
    intro y
    calc
      D.gradient (tail n) y = costaRescaledGradientFieldFamily hHM a b α D.epsilon
          (tail n) y := D.gradient_eq (tail n) y
      _ = costaRescaledGradientFieldFamily hHM a b α εcap
          (sequence (φ (shift n))) y := by rfl
      _ = Fg (φ (shift n)) y := (hn y).symm
  have hEqH : (fun n => D.hessian (tail n)) =ᶠ[atTop]
      fun n => Fh (φ (shift n)) := by
    filter_upwards [eventually_atTop.2 ⟨MH, fun n hn => hMH' (shift n) (by
      dsimp [shift]
      omega)⟩] with n hn
    apply BoundedContinuousFunction.ext
    intro y
    calc
      D.hessian (tail n) y = costaRescaledHessianFieldFamily hHM a b α D.epsilon
          (tail n) y := D.hessian_eq (tail n) y
      _ = costaRescaledHessianFieldFamily hHM a b α εcap
          (sequence (φ (shift n))) y := by rfl
      _ = Fh (φ (shift n)) y := (hn y).symm
  have hlimVtail : Tendsto (fun n => D.value (tail n)) atTop (𝓝 limitV) :=
    hlimVshift.congr' hEqV.symm
  have hlimGtail : Tendsto (fun n => D.gradient (tail n)) atTop (𝓝 limitG) :=
    hlimGshift.congr' hEqG.symm
  have hlimHtail : Tendsto (fun n => D.hessian (tail n)) atTop (𝓝 limitH) :=
    hlimHshift.congr' hEqH.symm
  have hmoving : ∀ n x, a ≤ ‖x‖ → ‖x‖ ≤ b →
      omega + ((tail n).ε / Real.pi) • x ∈
        costaPhysicalHoleInteriorLift (tail n).ε := by
    intro n x hxlo hxhi
    exact D.inside (tail n).ε (tail n).hε (tail n).hε₀ x hxlo hxhi
  exact costaPhysicalHoleRescaledLimit_harmonic_on_open_annulus
    hHM a b ha hab α D.epsilon tail D.value D.gradient D.hessian
    D.value_eq D.gradient_eq D.hessian_eq limitV limitG limitH
    hlimVtail hlimGtail hlimHtail hmoving hεtail hρtail hα hYtail

/-- The annular diagonal theorem with compactness data supplied by the actual
weighted-source estimates on every member of a countable annulus family. -/
theorem costaPhysicalHoleRescaledAnnularJets_exists_diagonal_subsequence_of_annuli
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (α : ℝ≥0)
    (hα : 0 < (α : ℝ)) (εcap : ℝ) (a b : ℕ → ℝ)
    (ha : ∀ i, 1 < a i) (hab : ∀ i, a i ≤ b i)
    (hinner : ∀ i j, i ≤ j → a j ≤ a i)
    (houter : ∀ i j, i ≤ j → b i ≤ b j)
    (sequence : ℕ → CostaRescaledHessianDatum hHM α εcap)
    (hε : Tendsto (fun n => (sequence n).ε) atTop (𝓝 0)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∃ Fv : ∀ i, ℕ → CostaRescaledAnnulus (a i) (b i) →ᵇ ℝ,
      ∃ Fg : ∀ i, ℕ → CostaRescaledAnnulus (a i) (b i) →ᵇ CostaRescaledGradientCLM,
      ∃ Fh : ∀ i, ℕ → CostaRescaledAnnulus (a i) (b i) →ᵇ CostaRescaledHessianCLM,
      ∃ Lv : ∀ i, CostaRescaledAnnulus (a i) (b i) →ᵇ ℝ,
      ∃ Lg : ∀ i, CostaRescaledAnnulus (a i) (b i) →ᵇ CostaRescaledGradientCLM,
      ∃ Lh : ∀ i, CostaRescaledAnnulus (a i) (b i) →ᵇ CostaRescaledHessianCLM,
        (∀ i, Tendsto (fun n => Fv i (φ n)) atTop (𝓝 (Lv i))) ∧
        (∀ i, Tendsto (fun n => Fg i (φ n)) atTop (𝓝 (Lg i))) ∧
        (∀ i, Tendsto (fun n => Fh i (φ n)) atTop (𝓝 (Lh i))) ∧
        (∀ i, ∀ᶠ n in atTop, ∀ y,
          Fv i (φ n) y = costaRescaledValueFieldFamily hHM (a i) (b i)
            α εcap (sequence (φ n)) y) ∧
        (∀ i, ∀ᶠ n in atTop, ∀ y,
          Fg i (φ n) y = costaRescaledGradientFieldFamily hHM (a i) (b i)
            α εcap (sequence (φ n)) y) ∧
        (∀ i, ∀ᶠ n in atTop, ∀ y,
          Fh i (φ n) y = costaRescaledHessianFieldFamily hHM (a i) (b i)
            α εcap (sequence (φ n)) y) ∧
        (∀ i j (hij : i ≤ j) y,
          Lv i y = Lv j (costaRescaledAnnulusInclusion
            (hinner i j hij) (houter i j hij) y)) ∧
        (∀ i j (hij : i ≤ j) y,
          Lg i y = Lg j (costaRescaledAnnulusInclusion
            (hinner i j hij) (houter i j hij) y)) ∧
        (∀ i j (hij : i ≤ j) y,
          Lh i y = Lh j (costaRescaledAnnulusInclusion
            (hinner i j hij) (houter i j hij) y)) := by
  let D : ∀ i, CostaRescaledAnnularJetCompactness hHM (a i) (b i) α :=
    fun i => Classical.choice (costaPhysicalHoleRescaledAnnularJetCompactness_exists
      hHM (a i) (b i) (ha i) (hab i) α hα)
  exact costaPhysicalHoleRescaledAnnularJets_exists_diagonal_subsequence
    hHM α εcap a b D hinner houter sequence hε

/-- Inner radius in a fixed exhaustion of the exterior of the unit disk. -/
def costaRescaledExteriorAnnulusInner (m : ℕ) : ℝ :=
  1 + 1 / ((m : ℝ) + 1)

/-- Outer radius in a fixed exhaustion of the exterior of the unit disk. -/
def costaRescaledExteriorAnnulusOuter (m : ℕ) : ℝ := (m : ℝ) + 2

lemma costaRescaledExteriorAnnulusInner_gt_one (m : ℕ) :
    1 < costaRescaledExteriorAnnulusInner m := by
  rw [costaRescaledExteriorAnnulusInner]
  have hm : 0 < (m : ℝ) + 1 := by positivity
  have : 0 < 1 / ((m : ℝ) + 1) := by positivity
  linarith

lemma costaRescaledExteriorAnnulusInner_le_outer (m : ℕ) :
    costaRescaledExteriorAnnulusInner m ≤ costaRescaledExteriorAnnulusOuter m := by
  rw [costaRescaledExteriorAnnulusInner, costaRescaledExteriorAnnulusOuter]
  have hm : 0 ≤ (m : ℝ) := by positivity
  have hm1 : 0 < (m : ℝ) + 1 := by positivity
  have hinv : 1 / ((m : ℝ) + 1) ≤ 1 := by
    apply (div_le_iff₀ hm1).2
    nlinarith
  linarith

/-- The inner radii decrease along this exhaustion. -/
lemma costaRescaledExteriorAnnulusInner_antitone {i j : ℕ} (hij : i ≤ j) :
    costaRescaledExteriorAnnulusInner j ≤ costaRescaledExteriorAnnulusInner i := by
  dsimp [costaRescaledExteriorAnnulusInner]
  have hden : (i : ℝ) + 1 ≤ (j : ℝ) + 1 := by
    exact_mod_cast Nat.add_le_add_right hij 1
  have hpos : 0 < (i : ℝ) + 1 := by positivity
  have hrecip := one_div_le_one_div_of_le hpos hden
  linarith

/-- The outer radii increase along this exhaustion. -/
lemma costaRescaledExteriorAnnulusOuter_monotone {i j : ℕ} (hij : i ≤ j) :
    costaRescaledExteriorAnnulusOuter i ≤ costaRescaledExteriorAnnulusOuter j := by
  dsimp [costaRescaledExteriorAnnulusOuter]
  exact_mod_cast Nat.add_le_add_right hij 2

/-- Every point strictly outside the unit circle belongs to a member of the
chosen annular exhaustion. -/
theorem costaRescaledExteriorAnnuli_cover (z : ℂ) (hz : 1 < ‖z‖) :
    ∃ m : ℕ,
      costaRescaledExteriorAnnulusInner m ≤ ‖z‖ ∧
        ‖z‖ ≤ costaRescaledExteriorAnnulusOuter m := by
  let r : ℝ := ‖z‖
  have hr : 1 < r := hz
  have hmargin : 0 < r - 1 := by dsimp [r]; linarith
  obtain ⟨m, hm⟩ := exists_nat_gt (max (1 / (r - 1)) r)
  have hmrecip : 1 / (r - 1) < (m : ℝ) := lt_of_le_of_lt (le_max_left _ _) hm
  have hmr : r < (m : ℝ) := lt_of_le_of_lt (le_max_right _ _) hm
  have hprod : 1 < (r - 1) * ((m : ℝ) + 1) := by
    have hprod' : 1 < (m : ℝ) * (r - 1) := (div_lt_iff₀ hmargin).mp hmrecip
    nlinarith [hprod', hmargin]
  have hm1pos : 0 < (m : ℝ) + 1 := by positivity
  have hsmall : 1 / ((m : ℝ) + 1) < r - 1 :=
    (div_lt_iff₀ hm1pos).2 hprod
  refine ⟨m, ?_, ?_⟩
  · dsimp [r, costaRescaledExteriorAnnulusInner]
    linarith
  · dsimp [r, costaRescaledExteriorAnnulusOuter]
    linarith

/-- The actual moving-hole jets have one synchronously convergent
subsequence on the explicit annular exhaustion of all of `|z|>1`. -/
theorem costaPhysicalHoleRescaledExteriorJets_exists_diagonal_subsequence
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (α : ℝ≥0)
    (hα : 0 < (α : ℝ)) (εcap : ℝ)
    (sequence : ℕ → CostaRescaledHessianDatum hHM α εcap)
    (hε : Tendsto (fun n => (sequence n).ε) atTop (𝓝 0)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∃ Fv : ∀ i, ℕ → CostaRescaledAnnulus
        (costaRescaledExteriorAnnulusInner i) (costaRescaledExteriorAnnulusOuter i) →ᵇ ℝ,
      ∃ Fg : ∀ i, ℕ → CostaRescaledAnnulus
        (costaRescaledExteriorAnnulusInner i) (costaRescaledExteriorAnnulusOuter i) →ᵇ
          CostaRescaledGradientCLM,
      ∃ Fh : ∀ i, ℕ → CostaRescaledAnnulus
        (costaRescaledExteriorAnnulusInner i) (costaRescaledExteriorAnnulusOuter i) →ᵇ
          CostaRescaledHessianCLM,
      ∃ Lv : ∀ i, CostaRescaledAnnulus
        (costaRescaledExteriorAnnulusInner i) (costaRescaledExteriorAnnulusOuter i) →ᵇ ℝ,
      ∃ Lg : ∀ i, CostaRescaledAnnulus
        (costaRescaledExteriorAnnulusInner i) (costaRescaledExteriorAnnulusOuter i) →ᵇ
          CostaRescaledGradientCLM,
      ∃ Lh : ∀ i, CostaRescaledAnnulus
        (costaRescaledExteriorAnnulusInner i) (costaRescaledExteriorAnnulusOuter i) →ᵇ
          CostaRescaledHessianCLM,
        (∀ i, Tendsto (fun n => Fv i (φ n)) atTop (𝓝 (Lv i))) ∧
        (∀ i, Tendsto (fun n => Fg i (φ n)) atTop (𝓝 (Lg i))) ∧
        (∀ i, Tendsto (fun n => Fh i (φ n)) atTop (𝓝 (Lh i))) ∧
        (∀ i, ∀ᶠ n in atTop, ∀ y,
          Fv i (φ n) y = costaRescaledValueFieldFamily hHM
            (costaRescaledExteriorAnnulusInner i)
            (costaRescaledExteriorAnnulusOuter i) α εcap (sequence (φ n)) y) ∧
        (∀ i, ∀ᶠ n in atTop, ∀ y,
          Fg i (φ n) y = costaRescaledGradientFieldFamily hHM
            (costaRescaledExteriorAnnulusInner i)
            (costaRescaledExteriorAnnulusOuter i) α εcap (sequence (φ n)) y) ∧
        (∀ i, ∀ᶠ n in atTop, ∀ y,
          Fh i (φ n) y = costaRescaledHessianFieldFamily hHM
            (costaRescaledExteriorAnnulusInner i)
            (costaRescaledExteriorAnnulusOuter i) α εcap (sequence (φ n)) y) ∧
        (∀ i j (hij : i ≤ j) y,
          Lv i y = Lv j (costaRescaledAnnulusInclusion
            (costaRescaledExteriorAnnulusInner_antitone hij)
            (costaRescaledExteriorAnnulusOuter_monotone hij) y)) ∧
        (∀ i j (hij : i ≤ j) y,
          Lg i y = Lg j (costaRescaledAnnulusInclusion
            (costaRescaledExteriorAnnulusInner_antitone hij)
            (costaRescaledExteriorAnnulusOuter_monotone hij) y)) ∧
        (∀ i j (hij : i ≤ j) y,
          Lh i y = Lh j (costaRescaledAnnulusInclusion
            (costaRescaledExteriorAnnulusInner_antitone hij)
            (costaRescaledExteriorAnnulusOuter_monotone hij) y)) := by
  apply costaPhysicalHoleRescaledAnnularJets_exists_diagonal_subsequence_of_annuli
    hHM α hα εcap costaRescaledExteriorAnnulusInner costaRescaledExteriorAnnulusOuter
  · exact costaRescaledExteriorAnnulusInner_gt_one
  · exact costaRescaledExteriorAnnulusInner_le_outer
  · exact hε

/-- Every exterior point lies in the strict interior of some annulus in the
chosen exhaustion. The successor makes both inequalities strict. -/
theorem costaRescaledExteriorAnnuli_cover_open (z : ℂ) (hz : 1 < ‖z‖) :
    ∃ m : ℕ,
      costaRescaledExteriorAnnulusInner m < ‖z‖ ∧
        ‖z‖ < costaRescaledExteriorAnnulusOuter m := by
  obtain ⟨m, hlo, hhi⟩ := costaRescaledExteriorAnnuli_cover z hz
  have hinner : costaRescaledExteriorAnnulusInner (m + 1) <
      costaRescaledExteriorAnnulusInner m := by
    dsimp [costaRescaledExteriorAnnulusInner]
    have hden : (m : ℝ) + 1 < ((m + 1 : ℕ) : ℝ) + 1 := by
      exact_mod_cast (Nat.add_lt_add_right (Nat.lt_succ_self m) 1)
    have hpos : 0 < (m : ℝ) + 1 := by positivity
    have hrecip := one_div_lt_one_div_of_lt hpos hden
    linarith
  have houter : costaRescaledExteriorAnnulusOuter m <
      costaRescaledExteriorAnnulusOuter (m + 1) := by
    dsimp [costaRescaledExteriorAnnulusOuter]
    exact_mod_cast (Nat.add_lt_add_right (Nat.lt_succ_self m) 2)
  exact ⟨m + 1, lt_of_lt_of_le hinner hlo, lt_of_le_of_lt hhi houter⟩

/-- The carrier of points in the exterior of the unit disk. -/
abbrev CostaRescaledExteriorPoint := {z : ℂ // 1 < ‖z‖}

/-- Choose one annulus from the exhaustion containing an exterior point in its
strict interior. -/
noncomputable def costaRescaledExteriorAnnulusIndex
    (z : CostaRescaledExteriorPoint) : ℕ :=
  Classical.choose (costaRescaledExteriorAnnuli_cover_open z.1 z.2)

lemma costaRescaledExteriorAnnulusIndex_bounds
    (z : CostaRescaledExteriorPoint) :
    costaRescaledExteriorAnnulusInner (costaRescaledExteriorAnnulusIndex z) < ‖z.1‖ ∧
      ‖z.1‖ < costaRescaledExteriorAnnulusOuter
        (costaRescaledExteriorAnnulusIndex z) :=
  Classical.choose_spec (costaRescaledExteriorAnnuli_cover_open z.1 z.2)

/-- A coherent family of annular limits defines a scalar field on the full
exterior by evaluating on any chosen annulus containing the point. -/
noncomputable def costaRescaledExteriorLimitValue
    (L : ∀ i, CostaRescaledAnnulus
      (costaRescaledExteriorAnnulusInner i)
      (costaRescaledExteriorAnnulusOuter i) →ᵇ ℝ)
    (z : CostaRescaledExteriorPoint) : ℝ :=
  L (costaRescaledExteriorAnnulusIndex z)
    ⟨z.1, ⟨le_of_lt (costaRescaledExteriorAnnulusIndex_bounds z).1,
      le_of_lt (costaRescaledExteriorAnnulusIndex_bounds z).2⟩⟩

/-- The globally glued scalar limit inherits the article's linear growth
bound from the actual normalized weighted sources. On each fixed annulus the
moving-domain inclusion and the true saddle-weight estimate give
`|uε(y)| ≤ (3/2)|y|`; uniform convergence then passes the same estimate to the
chosen annular limit and hence to the glued field. -/
theorem costaPhysicalHoleRescaledExteriorLimit_value_norm_le_of_diagonal
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (α : ℝ≥0) (εcap : ℝ)
    (sequence : ℕ → CostaRescaledHessianDatum hHM α εcap)
    (hε : Tendsto (fun n => (sequence n).ε) atTop (𝓝 0))
    (φ : ℕ → ℕ) (hφ : StrictMono φ)
    (Fv : ∀ i, ℕ → CostaRescaledAnnulus
      (costaRescaledExteriorAnnulusInner i)
      (costaRescaledExteriorAnnulusOuter i) →ᵇ ℝ)
    (Lv : ∀ i, CostaRescaledAnnulus
      (costaRescaledExteriorAnnulusInner i)
      (costaRescaledExteriorAnnulusOuter i) →ᵇ ℝ)
    (hlimV : ∀ i, Tendsto (fun n => Fv i (φ n)) atTop (𝓝 (Lv i)))
    (hactualV : ∀ i, ∀ᶠ n in atTop, ∀ y,
      Fv i (φ n) y = costaRescaledValueFieldFamily hHM
        (costaRescaledExteriorAnnulusInner i)
        (costaRescaledExteriorAnnulusOuter i) α εcap (sequence (φ n)) y) :
    ∀ z, |costaRescaledExteriorLimitValue Lv z| ≤ (3 / 2 : ℝ) * ‖z.1‖ := by
  intro z
  let i := costaRescaledExteriorAnnulusIndex z
  have hi := costaRescaledExteriorAnnulusIndex_bounds z
  let y : CostaRescaledAnnulus (costaRescaledExteriorAnnulusInner i)
      (costaRescaledExteriorAnnulusOuter i) :=
    ⟨z.1, ⟨le_of_lt hi.1, le_of_lt hi.2⟩⟩
  obtain ⟨εgeo, hεgeo, hinside⟩ :=
    costaPhysicalHoleInteriorLift_contains_rescaled_annulus_eventually hHM
      (costaRescaledExteriorAnnulusInner i)
      (costaRescaledExteriorAnnulusOuter i)
      (costaRescaledExteriorAnnulusInner_gt_one i)
      (costaRescaledExteriorAnnulusInner_le_outer i)
  let δscale : ℝ := costaArticleScaleRadius hHM / (‖z.1‖ + 1)
  have hδscale : 0 < δscale := by
    dsimp [δscale]
    exact div_pos (costaArticleScaleRadius_pos hHM) (by positivity)
  have hscaleBoundEvent : ∀ᶠ n in atTop, (sequence n).ε < δscale := by
    have hmem : (0 : ℝ) ∈ Set.Iio δscale := hδscale
    have h := hε.eventually (isOpen_Iio.mem_nhds hmem)
    simpa only [Set.mem_Iio] using h
  have hgeoBoundEvent : ∀ᶠ n in atTop, (sequence n).ε < εgeo := by
    have hmem : (0 : ℝ) ∈ Set.Iio εgeo := hεgeo
    have h := hε.eventually (isOpen_Iio.mem_nhds hmem)
    simpa only [Set.mem_Iio] using h
  have hscaleSmallEvent : ∀ᶠ n in atTop, (sequence (φ n)).ε < δscale :=
    hφ.tendsto_atTop.eventually hscaleBoundEvent
  have hgeoBound : ∀ᶠ n in atTop, (sequence (φ n)).ε < εgeo :=
    hφ.tendsto_atTop.eventually hgeoBoundEvent
  have hscaleBound : ∀ᶠ n in atTop,
      (sequence (φ n)).ε * ‖z.1‖ ≤ costaArticleScaleRadius hHM := by
    filter_upwards [hscaleSmallEvent] with n hn
    have hden : 0 < ‖z.1‖ + 1 := by positivity
    have hprod : (sequence (φ n)).ε * (‖z.1‖ + 1) <
        costaArticleScaleRadius hHM :=
      (lt_div_iff₀ hden).mp (by simpa [δscale] using hn)
    have hnorm : 0 ≤ ‖z.1‖ := norm_nonneg _
    have hεpos : 0 ≤ (sequence (φ n)).ε := (sequence (φ n)).hε.le
    have hmono := mul_le_mul_of_nonneg_left
      (show ‖z.1‖ ≤ ‖z.1‖ + 1 by linarith) hεpos
    nlinarith
  have hfamilyBound : ∀ᶠ n in atTop,
      |Fv i (φ n) y| ≤ (3 / 2 : ℝ) * ‖z.1‖ := by
    filter_upwards [hscaleBound, hgeoBound, hactualV i] with n hnScale hnGeo hnActual
    have hyinside := hinside (sequence (φ n)).ε (sequence (φ n)).hε hnGeo
      y.val y.property.1 y.property.2
    have hsource := costaPhysicalHoleRescaledJacobiReadout_norm_le_local
      hHM (sequence (φ n)).ε (sequence (φ n)).hε α (sequence (φ n)).u
      y.val hyinside hnScale
    have hlocal :
        ‖costaRescaledValueFieldFamily hHM
          (costaRescaledExteriorAnnulusInner i)
          (costaRescaledExteriorAnnulusOuter i) α εcap
          (sequence (φ n)) y‖ ≤
          (3 / 2 : ℝ) * ‖z.1‖ * ‖(sequence (φ n)).u‖ := by
      simpa [costaRescaledValueFieldFamily, y] using hsource
    calc
      |Fv i (φ n) y| = ‖Fv i (φ n) y‖ := by rw [Real.norm_eq_abs]
      _ = ‖costaRescaledValueFieldFamily hHM
          (costaRescaledExteriorAnnulusInner i)
          (costaRescaledExteriorAnnulusOuter i) α εcap
          (sequence (φ n)) y‖ := by rw [hnActual y]
      _ ≤ (3 / 2 : ℝ) * ‖z.1‖ * ‖(sequence (φ n)).u‖ := hlocal
      _ ≤ (3 / 2 : ℝ) * ‖z.1‖ * 1 :=
        mul_le_mul_of_nonneg_left (sequence (φ n)).hu (by positivity)
      _ = (3 / 2 : ℝ) * ‖z.1‖ := by ring
  have hpoint : Tendsto (fun n => Fv i (φ n) y) atTop (𝓝 (Lv i y)) :=
    (continuous_eval_const y).continuousAt.tendsto.comp (hlimV i)
  have habs : Tendsto (fun n => |Fv i (φ n) y|) atTop (𝓝 |Lv i y|) :=
    continuous_abs.continuousAt.tendsto.comp hpoint
  have hlimitBound := isClosed_Iic.mem_of_tendsto habs hfamilyBound
  change |Lv i y| ≤ (3 / 2 : ℝ) * ‖z.1‖
  exact hlimitBound

/-- Compatibility makes the glued exterior value independent of which
annulus contains the point. -/
theorem costaRescaledExteriorLimitValue_eq_on_annulus
    (L : ∀ i, CostaRescaledAnnulus
      (costaRescaledExteriorAnnulusInner i)
      (costaRescaledExteriorAnnulusOuter i) →ᵇ ℝ)
    (hcompat : ∀ i j (hij : i ≤ j) y,
      L i y = L j (costaRescaledAnnulusInclusion
        (costaRescaledExteriorAnnulusInner_antitone hij)
        (costaRescaledExteriorAnnulusOuter_monotone hij) y))
    (z : CostaRescaledExteriorPoint) (i : ℕ)
    (hi : costaRescaledExteriorAnnulusInner i < ‖z.1‖ ∧
      ‖z.1‖ < costaRescaledExteriorAnnulusOuter i) :
    costaRescaledExteriorLimitValue L z =
      L i ⟨z.1, ⟨le_of_lt hi.1, le_of_lt hi.2⟩⟩ := by
  let j := costaRescaledExteriorAnnulusIndex z
  let yj : CostaRescaledAnnulus
      (costaRescaledExteriorAnnulusInner j)
      (costaRescaledExteriorAnnulusOuter j) :=
    ⟨z.1, ⟨le_of_lt (costaRescaledExteriorAnnulusIndex_bounds z).1,
      le_of_lt (costaRescaledExteriorAnnulusIndex_bounds z).2⟩⟩
  let yi : CostaRescaledAnnulus
      (costaRescaledExteriorAnnulusInner i)
      (costaRescaledExteriorAnnulusOuter i) :=
    ⟨z.1, ⟨le_of_lt hi.1, le_of_lt hi.2⟩⟩
  change L j yj = L i yi
  rcases Nat.le_total j i with hji | hij
  · have hpoint : costaRescaledAnnulusInclusion
        (costaRescaledExteriorAnnulusInner_antitone hji)
        (costaRescaledExteriorAnnulusOuter_monotone hji) yj = yi := by
      apply Subtype.ext
      rfl
    calc
      L j yj = L i (costaRescaledAnnulusInclusion
          (costaRescaledExteriorAnnulusInner_antitone hji)
          (costaRescaledExteriorAnnulusOuter_monotone hji) yj) := hcompat j i hji yj
      _ = L i yi := by rw [hpoint]
  · have hpoint : costaRescaledAnnulusInclusion
        (costaRescaledExteriorAnnulusInner_antitone hij)
        (costaRescaledExteriorAnnulusOuter_monotone hij) yi = yj := by
      apply Subtype.ext
      rfl
    calc
      L j yj = L j (costaRescaledAnnulusInclusion
          (costaRescaledExteriorAnnulusInner_antitone hij)
          (costaRescaledExteriorAnnulusOuter_monotone hij) yi) := by rw [hpoint]
      _ = L i yi := (hcompat i j hij yi).symm

/-- Glue a compatible family of annular gradient limits into a covector field
on the entire open exterior. -/
noncomputable def costaRescaledExteriorLimitGradient
    (L : ∀ i, CostaRescaledAnnulus
      (costaRescaledExteriorAnnulusInner i)
      (costaRescaledExteriorAnnulusOuter i) →ᵇ CostaRescaledGradientCLM)
    (z : CostaRescaledExteriorPoint) : CostaRescaledGradientCLM :=
  L (costaRescaledExteriorAnnulusIndex z)
    ⟨z.1, ⟨le_of_lt (costaRescaledExteriorAnnulusIndex_bounds z).1,
      le_of_lt (costaRescaledExteriorAnnulusIndex_bounds z).2⟩⟩

/-- Annular compatibility makes the glued exterior gradient agree with every
annular representative at every point lying in that annulus. -/
theorem costaRescaledExteriorLimitGradient_eq_on_annulus
    (L : ∀ i, CostaRescaledAnnulus
      (costaRescaledExteriorAnnulusInner i)
      (costaRescaledExteriorAnnulusOuter i) →ᵇ CostaRescaledGradientCLM)
    (hcompat : ∀ i j (hij : i ≤ j) y,
      L i y = L j (costaRescaledAnnulusInclusion
        (costaRescaledExteriorAnnulusInner_antitone hij)
        (costaRescaledExteriorAnnulusOuter_monotone hij) y))
    (z : CostaRescaledExteriorPoint) (i : ℕ)
    (hi : costaRescaledExteriorAnnulusInner i < ‖z.1‖ ∧
      ‖z.1‖ < costaRescaledExteriorAnnulusOuter i) :
    costaRescaledExteriorLimitGradient L z =
      L i ⟨z.1, ⟨le_of_lt hi.1, le_of_lt hi.2⟩⟩ := by
  let j := costaRescaledExteriorAnnulusIndex z
  let yj : CostaRescaledAnnulus
      (costaRescaledExteriorAnnulusInner j)
      (costaRescaledExteriorAnnulusOuter j) :=
    ⟨z.1, ⟨le_of_lt (costaRescaledExteriorAnnulusIndex_bounds z).1,
      le_of_lt (costaRescaledExteriorAnnulusIndex_bounds z).2⟩⟩
  let yi : CostaRescaledAnnulus
      (costaRescaledExteriorAnnulusInner i)
      (costaRescaledExteriorAnnulusOuter i) :=
    ⟨z.1, ⟨le_of_lt hi.1, le_of_lt hi.2⟩⟩
  change L j yj = L i yi
  rcases Nat.le_total j i with hji | hij
  · have hpoint : costaRescaledAnnulusInclusion
        (costaRescaledExteriorAnnulusInner_antitone hji)
        (costaRescaledExteriorAnnulusOuter_monotone hji) yj = yi := by
      apply Subtype.ext
      rfl
    calc
      L j yj = L i (costaRescaledAnnulusInclusion
          (costaRescaledExteriorAnnulusInner_antitone hji)
          (costaRescaledExteriorAnnulusOuter_monotone hji) yj) := hcompat j i hji yj
      _ = L i yi := by rw [hpoint]
  · have hpoint : costaRescaledAnnulusInclusion
        (costaRescaledExteriorAnnulusInner_antitone hij)
        (costaRescaledExteriorAnnulusOuter_monotone hij) yi = yj := by
      apply Subtype.ext
      rfl
    calc
      L j yj = L j (costaRescaledAnnulusInclusion
          (costaRescaledExteriorAnnulusInner_antitone hij)
          (costaRescaledExteriorAnnulusOuter_monotone hij) yi) := by rw [hpoint]
      _ = L i yi := (hcompat i j hij yi).symm

/-- A uniform bound for compatible annular gradient fields passes unchanged
to their glued exterior field. -/
theorem costaRescaledExteriorLimitGradient_norm_le
    (L : ∀ i, CostaRescaledAnnulus
      (costaRescaledExteriorAnnulusInner i)
      (costaRescaledExteriorAnnulusOuter i) →ᵇ CostaRescaledGradientCLM)
    (hcompat : ∀ i j (hij : i ≤ j) y,
      L i y = L j (costaRescaledAnnulusInclusion
        (costaRescaledExteriorAnnulusInner_antitone hij)
        (costaRescaledExteriorAnnulusOuter_monotone hij) y))
    (C : ℝ) (hbound : ∀ i y, ‖L i y‖ ≤ C) :
    ∀ z, ‖costaRescaledExteriorLimitGradient L z‖ ≤ C := by
  intro z
  let i := costaRescaledExteriorAnnulusIndex z
  have hi := costaRescaledExteriorAnnulusIndex_bounds z
  rw [costaRescaledExteriorLimitGradient_eq_on_annulus L hcompat z i hi]
  exact hbound i ⟨z.1, ⟨le_of_lt hi.1, le_of_lt hi.2⟩⟩

/-- Glue compatible annular Hessian limits into a full operator-valued
Hessian field on the open exterior. -/
noncomputable def costaRescaledExteriorLimitHessian
    (L : ∀ i, CostaRescaledAnnulus
      (costaRescaledExteriorAnnulusInner i)
      (costaRescaledExteriorAnnulusOuter i) →ᵇ CostaRescaledHessianCLM)
    (z : CostaRescaledExteriorPoint) : CostaRescaledHessianCLM :=
  L (costaRescaledExteriorAnnulusIndex z)
    ⟨z.1, ⟨le_of_lt (costaRescaledExteriorAnnulusIndex_bounds z).1,
      le_of_lt (costaRescaledExteriorAnnulusIndex_bounds z).2⟩⟩

/-- Annular compatibility identifies the glued Hessian with each local
representative wherever both are defined. -/
theorem costaRescaledExteriorLimitHessian_eq_on_annulus
    (L : ∀ i, CostaRescaledAnnulus
      (costaRescaledExteriorAnnulusInner i)
      (costaRescaledExteriorAnnulusOuter i) →ᵇ CostaRescaledHessianCLM)
    (hcompat : ∀ i j (hij : i ≤ j) y,
      L i y = L j (costaRescaledAnnulusInclusion
        (costaRescaledExteriorAnnulusInner_antitone hij)
        (costaRescaledExteriorAnnulusOuter_monotone hij) y))
    (z : CostaRescaledExteriorPoint) (i : ℕ)
    (hi : costaRescaledExteriorAnnulusInner i < ‖z.1‖ ∧
      ‖z.1‖ < costaRescaledExteriorAnnulusOuter i) :
    costaRescaledExteriorLimitHessian L z =
      L i ⟨z.1, ⟨le_of_lt hi.1, le_of_lt hi.2⟩⟩ := by
  let j := costaRescaledExteriorAnnulusIndex z
  let yj : CostaRescaledAnnulus
      (costaRescaledExteriorAnnulusInner j)
      (costaRescaledExteriorAnnulusOuter j) :=
    ⟨z.1, ⟨le_of_lt (costaRescaledExteriorAnnulusIndex_bounds z).1,
      le_of_lt (costaRescaledExteriorAnnulusIndex_bounds z).2⟩⟩
  let yi : CostaRescaledAnnulus
      (costaRescaledExteriorAnnulusInner i)
      (costaRescaledExteriorAnnulusOuter i) :=
    ⟨z.1, ⟨le_of_lt hi.1, le_of_lt hi.2⟩⟩
  change L j yj = L i yi
  rcases Nat.le_total j i with hji | hij
  · have hpoint : costaRescaledAnnulusInclusion
        (costaRescaledExteriorAnnulusInner_antitone hji)
        (costaRescaledExteriorAnnulusOuter_monotone hji) yj = yi := by
      apply Subtype.ext
      rfl
    calc
      L j yj = L i (costaRescaledAnnulusInclusion
          (costaRescaledExteriorAnnulusInner_antitone hji)
          (costaRescaledExteriorAnnulusOuter_monotone hji) yj) := hcompat j i hji yj
      _ = L i yi := by rw [hpoint]
  · have hpoint : costaRescaledAnnulusInclusion
        (costaRescaledExteriorAnnulusInner_antitone hij)
        (costaRescaledExteriorAnnulusOuter_monotone hij) yi = yj := by
      apply Subtype.ext
      rfl
    calc
      L j yj = L j (costaRescaledAnnulusInclusion
          (costaRescaledExteriorAnnulusInner_antitone hij)
          (costaRescaledExteriorAnnulusOuter_monotone hij) yi) := by rw [hpoint]
      _ = L i yi := (hcompat i j hij yi).symm

/-- A uniform annular Hessian estimate passes unchanged to the glued field. -/
theorem costaRescaledExteriorLimitHessian_norm_le
    (L : ∀ i, CostaRescaledAnnulus
      (costaRescaledExteriorAnnulusInner i)
      (costaRescaledExteriorAnnulusOuter i) →ᵇ CostaRescaledHessianCLM)
    (hcompat : ∀ i j (hij : i ≤ j) y,
      L i y = L j (costaRescaledAnnulusInclusion
        (costaRescaledExteriorAnnulusInner_antitone hij)
        (costaRescaledExteriorAnnulusOuter_monotone hij) y))
    (C : ℝ) (hbound : ∀ i y, ‖L i y‖ ≤ C) :
    ∀ z, ‖costaRescaledExteriorLimitHessian L z‖ ≤ C := by
  intro z
  let i := costaRescaledExteriorAnnulusIndex z
  have hi := costaRescaledExteriorAnnulusIndex_bounds z
  rw [costaRescaledExteriorLimitHessian_eq_on_annulus L hcompat z i hi]
  exact hbound i ⟨z.1, ⟨le_of_lt hi.1, le_of_lt hi.2⟩⟩

/-- If the annular value limits have their compatible annular gradient limits
as derivatives, then the glued scalar exterior limit has the glued gradient
as its derivative everywhere on the open exterior. The annulus is chosen
locally around each exterior point, so this conclusion never uses a derivative
at the limiting boundary circle. -/
theorem costaRescaledCompatibleAnnularValues_exterior_has_gradient
    (Lv : ∀ i, CostaRescaledAnnulus
      (costaRescaledExteriorAnnulusInner i)
      (costaRescaledExteriorAnnulusOuter i) →ᵇ ℝ)
    (Lg : ∀ i, CostaRescaledAnnulus
      (costaRescaledExteriorAnnulusInner i)
      (costaRescaledExteriorAnnulusOuter i) →ᵇ CostaRescaledGradientCLM)
    (hcompatV : ∀ i j (hij : i ≤ j) y,
      Lv i y = Lv j (costaRescaledAnnulusInclusion
        (costaRescaledExteriorAnnulusInner_antitone hij)
        (costaRescaledExteriorAnnulusOuter_monotone hij) y))
    (hcompatG : ∀ i j (hij : i ≤ j) y,
      Lg i y = Lg j (costaRescaledAnnulusInclusion
        (costaRescaledExteriorAnnulusInner_antitone hij)
        (costaRescaledExteriorAnnulusOuter_monotone hij) y))
    (hlocal : ∀ i x,
      costaRescaledExteriorAnnulusInner i < ‖x‖ →
      ‖x‖ < costaRescaledExteriorAnnulusOuter i →
      HasFDerivAt
        (fun z : ℂ => if hz :
          costaRescaledExteriorAnnulusInner i ≤ ‖z‖ ∧
            ‖z‖ ≤ costaRescaledExteriorAnnulusOuter i then
          Lv i ⟨z, hz⟩ else 0)
        (if hx : costaRescaledExteriorAnnulusInner i ≤ ‖x‖ ∧
            ‖x‖ ≤ costaRescaledExteriorAnnulusOuter i then
          Lg i ⟨x, hx⟩ else 0) x) :
    ∀ (x : ℂ) (hx : 1 < ‖x‖),
      HasFDerivAt
        (fun z : ℂ => if hz : 1 < ‖z‖ then
          costaRescaledExteriorLimitValue Lv ⟨z, hz⟩ else 0)
        (costaRescaledExteriorLimitGradient Lg ⟨x, hx⟩) x := by
  intro x hx
  let z : CostaRescaledExteriorPoint := ⟨x, hx⟩
  let i := costaRescaledExteriorAnnulusIndex z
  have hi := costaRescaledExteriorAnnulusIndex_bounds z
  let f : ℂ → ℝ := fun w => if hw : 1 < ‖w‖ then
    costaRescaledExteriorLimitValue Lv ⟨w, hw⟩ else 0
  let g : ℂ → ℝ := fun w => if hw :
      costaRescaledExteriorAnnulusInner i ≤ ‖w‖ ∧
        ‖w‖ ≤ costaRescaledExteriorAnnulusOuter i then
    Lv i ⟨w, hw⟩ else 0
  have hs : IsOpen {w : ℂ |
      costaRescaledExteriorAnnulusInner i < ‖w‖ ∧
        ‖w‖ < costaRescaledExteriorAnnulusOuter i} := by
    apply IsOpen.inter
    · exact isOpen_lt continuous_const continuous_norm
    · exact isOpen_lt continuous_norm continuous_const
  have hxann : x ∈ {w : ℂ |
      costaRescaledExteriorAnnulusInner i < ‖w‖ ∧
        ‖w‖ < costaRescaledExteriorAnnulusOuter i} := hi
  have hfg : f =ᶠ[𝓝 x] g := by
    filter_upwards [hs.mem_nhds hxann] with w hw
    have hwext : 1 < ‖w‖ :=
      lt_trans (costaRescaledExteriorAnnulusInner_gt_one i) hw.1
    have hwclosed : costaRescaledExteriorAnnulusInner i ≤ ‖w‖ ∧
        ‖w‖ ≤ costaRescaledExteriorAnnulusOuter i :=
      ⟨le_of_lt hw.1, le_of_lt hw.2⟩
    simp only [f, g, dif_pos hwext, dif_pos hwclosed]
    exact costaRescaledExteriorLimitValue_eq_on_annulus Lv hcompatV
      ⟨w, hwext⟩ i hw
  have hderiv := hlocal i x hi.1 hi.2
  have hxclosed : costaRescaledExteriorAnnulusInner i ≤ ‖x‖ ∧
      ‖x‖ ≤ costaRescaledExteriorAnnulusOuter i :=
    ⟨le_of_lt hi.1, le_of_lt hi.2⟩
  have hderivLocal : HasFDerivAt g
      (Lg i ⟨x, hxclosed⟩) x := by
    simpa only [dif_pos hxclosed] using hderiv
  have hderivGlobal : HasFDerivAt f
      (Lg i ⟨x, hxclosed⟩) x :=
    hderivLocal.congr_of_eventuallyEq hfg
  have hgrad := costaRescaledExteriorLimitGradient_eq_on_annulus
    Lg hcompatG ⟨x, hx⟩ i hi
  have htarget : Lg i ⟨x, ⟨le_of_lt hi.1, le_of_lt hi.2⟩⟩ =
      costaRescaledExteriorLimitGradient Lg ⟨x, hx⟩ := hgrad.symm
  rw [← htarget]
  exact hderivGlobal

/-- Compatible annular gradient limits whose derivatives are their Hessian
limits glue to a differentiable gradient field on the full exterior. -/
theorem costaRescaledCompatibleAnnularGradients_exterior_has_hessian
    (Lg : ∀ i, CostaRescaledAnnulus
      (costaRescaledExteriorAnnulusInner i)
      (costaRescaledExteriorAnnulusOuter i) →ᵇ CostaRescaledGradientCLM)
    (Lh : ∀ i, CostaRescaledAnnulus
      (costaRescaledExteriorAnnulusInner i)
      (costaRescaledExteriorAnnulusOuter i) →ᵇ CostaRescaledHessianCLM)
    (hcompatG : ∀ i j (hij : i ≤ j) y,
      Lg i y = Lg j (costaRescaledAnnulusInclusion
        (costaRescaledExteriorAnnulusInner_antitone hij)
        (costaRescaledExteriorAnnulusOuter_monotone hij) y))
    (hcompatH : ∀ i j (hij : i ≤ j) y,
      Lh i y = Lh j (costaRescaledAnnulusInclusion
        (costaRescaledExteriorAnnulusInner_antitone hij)
        (costaRescaledExteriorAnnulusOuter_monotone hij) y))
    (hlocal : ∀ i x,
      costaRescaledExteriorAnnulusInner i < ‖x‖ →
      ‖x‖ < costaRescaledExteriorAnnulusOuter i →
      HasFDerivAt
        (fun z : ℂ => if hz :
          costaRescaledExteriorAnnulusInner i ≤ ‖z‖ ∧
            ‖z‖ ≤ costaRescaledExteriorAnnulusOuter i then
          Lg i ⟨z, hz⟩ else 0)
        (if hx : costaRescaledExteriorAnnulusInner i ≤ ‖x‖ ∧
            ‖x‖ ≤ costaRescaledExteriorAnnulusOuter i then
          Lh i ⟨x, hx⟩ else 0) x) :
    ∀ (x : ℂ) (hx : 1 < ‖x‖),
      HasFDerivAt
        (fun z : ℂ => if hz : 1 < ‖z‖ then
          costaRescaledExteriorLimitGradient Lg ⟨z, hz⟩ else 0)
        (costaRescaledExteriorLimitHessian Lh ⟨x, hx⟩) x := by
  intro x hx
  let z : CostaRescaledExteriorPoint := ⟨x, hx⟩
  let i := costaRescaledExteriorAnnulusIndex z
  have hi := costaRescaledExteriorAnnulusIndex_bounds z
  let f : ℂ → CostaRescaledGradientCLM := fun w => if hw : 1 < ‖w‖ then
    costaRescaledExteriorLimitGradient Lg ⟨w, hw⟩ else 0
  let g : ℂ → CostaRescaledGradientCLM := fun w => if hw :
      costaRescaledExteriorAnnulusInner i ≤ ‖w‖ ∧
        ‖w‖ ≤ costaRescaledExteriorAnnulusOuter i then
    Lg i ⟨w, hw⟩ else 0
  have hs : IsOpen {w : ℂ |
      costaRescaledExteriorAnnulusInner i < ‖w‖ ∧
        ‖w‖ < costaRescaledExteriorAnnulusOuter i} := by
    apply IsOpen.inter
    · exact isOpen_lt continuous_const continuous_norm
    · exact isOpen_lt continuous_norm continuous_const
  have hxann : x ∈ {w : ℂ |
      costaRescaledExteriorAnnulusInner i < ‖w‖ ∧
        ‖w‖ < costaRescaledExteriorAnnulusOuter i} := hi
  have hfg : f =ᶠ[𝓝 x] g := by
    filter_upwards [hs.mem_nhds hxann] with w hw
    have hwext : 1 < ‖w‖ :=
      lt_trans (costaRescaledExteriorAnnulusInner_gt_one i) hw.1
    have hwclosed : costaRescaledExteriorAnnulusInner i ≤ ‖w‖ ∧
        ‖w‖ ≤ costaRescaledExteriorAnnulusOuter i :=
      ⟨le_of_lt hw.1, le_of_lt hw.2⟩
    simp only [f, g, dif_pos hwext, dif_pos hwclosed]
    exact costaRescaledExteriorLimitGradient_eq_on_annulus Lg hcompatG
      ⟨w, hwext⟩ i hw
  have hderiv := hlocal i x hi.1 hi.2
  have hxclosed : costaRescaledExteriorAnnulusInner i ≤ ‖x‖ ∧
      ‖x‖ ≤ costaRescaledExteriorAnnulusOuter i :=
    ⟨le_of_lt hi.1, le_of_lt hi.2⟩
  have hderivLocal : HasFDerivAt g (Lh i ⟨x, hxclosed⟩) x := by
    simpa only [dif_pos hxclosed] using hderiv
  have hderivGlobal : HasFDerivAt f (Lh i ⟨x, hxclosed⟩) x :=
    hderivLocal.congr_of_eventuallyEq hfg
  have hgrad := costaRescaledExteriorLimitHessian_eq_on_annulus
    Lh hcompatH ⟨x, hx⟩ i hi
  have htarget : Lh i ⟨x, ⟨le_of_lt hi.1, le_of_lt hi.2⟩⟩ =
      costaRescaledExteriorLimitHessian Lh ⟨x, hx⟩ := hgrad.symm
  rw [← htarget]
  exact hderivGlobal

/-- The synchronized actual exterior gradient is differentiable on the whole
open exterior, with the compatible limit of the actual rescaled Hessians as
its derivative. -/
theorem costaPhysicalHoleRescaledExteriorLimit_gradient_has_hessian_of_diagonal
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (α : ℝ≥0)
    (hαpos : 0 < (α : ℝ)) (εcap : ℝ)
    (sequence : ℕ → CostaRescaledHessianDatum hHM α εcap)
    (hε : Tendsto (fun n => (sequence n).ε) atTop (𝓝 0))
    (φ : ℕ → ℕ) (hφ : StrictMono φ)
    (Fg : ∀ i, ℕ → CostaRescaledAnnulus
      (costaRescaledExteriorAnnulusInner i)
      (costaRescaledExteriorAnnulusOuter i) →ᵇ CostaRescaledGradientCLM)
    (Fh : ∀ i, ℕ → CostaRescaledAnnulus
      (costaRescaledExteriorAnnulusInner i)
      (costaRescaledExteriorAnnulusOuter i) →ᵇ CostaRescaledHessianCLM)
    (Lg : ∀ i, CostaRescaledAnnulus
      (costaRescaledExteriorAnnulusInner i)
      (costaRescaledExteriorAnnulusOuter i) →ᵇ CostaRescaledGradientCLM)
    (Lh : ∀ i, CostaRescaledAnnulus
      (costaRescaledExteriorAnnulusInner i)
      (costaRescaledExteriorAnnulusOuter i) →ᵇ CostaRescaledHessianCLM)
    (hlimG : ∀ i, Tendsto (fun n => Fg i (φ n)) atTop (𝓝 (Lg i)))
    (hlimH : ∀ i, Tendsto (fun n => Fh i (φ n)) atTop (𝓝 (Lh i)))
    (hactualG : ∀ i, ∀ᶠ n in atTop, ∀ y,
      Fg i (φ n) y = costaRescaledGradientFieldFamily hHM
        (costaRescaledExteriorAnnulusInner i)
        (costaRescaledExteriorAnnulusOuter i) α εcap (sequence (φ n)) y)
    (hactualH : ∀ i, ∀ᶠ n in atTop, ∀ y,
      Fh i (φ n) y = costaRescaledHessianFieldFamily hHM
        (costaRescaledExteriorAnnulusInner i)
        (costaRescaledExteriorAnnulusOuter i) α εcap (sequence (φ n)) y)
    (hcompatG : ∀ i j (hij : i ≤ j) y,
      Lg i y = Lg j (costaRescaledAnnulusInclusion
        (costaRescaledExteriorAnnulusInner_antitone hij)
        (costaRescaledExteriorAnnulusOuter_monotone hij) y))
    (hcompatH : ∀ i j (hij : i ≤ j) y,
      Lh i y = Lh j (costaRescaledAnnulusInclusion
        (costaRescaledExteriorAnnulusInner_antitone hij)
        (costaRescaledExteriorAnnulusOuter_monotone hij) y)) :
    ∀ (x : ℂ) (hx : 1 < ‖x‖),
      HasFDerivAt
        (fun z : ℂ => if hz : 1 < ‖z‖ then
          costaRescaledExteriorLimitGradient Lg ⟨z, hz⟩ else 0)
        (costaRescaledExteriorLimitHessian Lh ⟨x, hx⟩) x := by
  let D : ∀ i, CostaRescaledAnnularJetCompactness hHM
      (costaRescaledExteriorAnnulusInner i)
      (costaRescaledExteriorAnnulusOuter i) α :=
    fun i => Classical.choice
      (costaPhysicalHoleRescaledAnnularJetCompactness_exists hHM
        (costaRescaledExteriorAnnulusInner i)
        (costaRescaledExteriorAnnulusOuter i)
        (costaRescaledExteriorAnnulusInner_gt_one i)
        (costaRescaledExteriorAnnulusInner_le_outer i) α hαpos)
  apply costaRescaledCompatibleAnnularGradients_exterior_has_hessian
    Lg Lh hcompatG hcompatH
  intro i x hxi hxo
  exact costaRescaledAnnularLimit_gradient_has_hessian hHM
    (costaRescaledExteriorAnnulusInner i)
    (costaRescaledExteriorAnnulusOuter i)
    (costaRescaledExteriorAnnulusInner_gt_one i)
    (costaRescaledExteriorAnnulusInner_le_outer i)
    α (D i) εcap sequence hε φ hφ (Fg i) (Fh i) (Lg i) (Lh i)
    (hlimG i) (hlimH i) (hactualG i) (hactualH i) x hxi hxo

/-- The actual Costa diagonal limit is C¹ on the full open exterior: its
value and gradient limits are taken along the same synchronized subsequence,
identified with the true moving-hole fields, and compatible across the
annular exhaustion. No boundary-circle regularity or Robin condition is
asserted here. -/
theorem costaPhysicalHoleRescaledExteriorLimit_value_has_gradient_of_diagonal
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (α : ℝ≥0)
    (hαpos : 0 < (α : ℝ)) (εcap : ℝ)
    (sequence : ℕ → CostaRescaledHessianDatum hHM α εcap)
    (hε : Tendsto (fun n => (sequence n).ε) atTop (𝓝 0))
    (φ : ℕ → ℕ) (hφ : StrictMono φ)
    (Fv : ∀ i, ℕ → CostaRescaledAnnulus
      (costaRescaledExteriorAnnulusInner i)
      (costaRescaledExteriorAnnulusOuter i) →ᵇ ℝ)
    (Fg : ∀ i, ℕ → CostaRescaledAnnulus
      (costaRescaledExteriorAnnulusInner i)
      (costaRescaledExteriorAnnulusOuter i) →ᵇ CostaRescaledGradientCLM)
    (Lv : ∀ i, CostaRescaledAnnulus
      (costaRescaledExteriorAnnulusInner i)
      (costaRescaledExteriorAnnulusOuter i) →ᵇ ℝ)
    (Lg : ∀ i, CostaRescaledAnnulus
      (costaRescaledExteriorAnnulusInner i)
      (costaRescaledExteriorAnnulusOuter i) →ᵇ CostaRescaledGradientCLM)
    (hlimV : ∀ i, Tendsto (fun n => Fv i (φ n)) atTop (𝓝 (Lv i)))
    (hlimG : ∀ i, Tendsto (fun n => Fg i (φ n)) atTop (𝓝 (Lg i)))
    (hactualV : ∀ i, ∀ᶠ n in atTop, ∀ y,
      Fv i (φ n) y = costaRescaledValueFieldFamily hHM
        (costaRescaledExteriorAnnulusInner i)
        (costaRescaledExteriorAnnulusOuter i) α εcap (sequence (φ n)) y)
    (hactualG : ∀ i, ∀ᶠ n in atTop, ∀ y,
      Fg i (φ n) y = costaRescaledGradientFieldFamily hHM
        (costaRescaledExteriorAnnulusInner i)
        (costaRescaledExteriorAnnulusOuter i) α εcap (sequence (φ n)) y)
    (hcompatV : ∀ i j (hij : i ≤ j) y,
      Lv i y = Lv j (costaRescaledAnnulusInclusion
        (costaRescaledExteriorAnnulusInner_antitone hij)
        (costaRescaledExteriorAnnulusOuter_monotone hij) y))
    (hcompatG : ∀ i j (hij : i ≤ j) y,
      Lg i y = Lg j (costaRescaledAnnulusInclusion
        (costaRescaledExteriorAnnulusInner_antitone hij)
        (costaRescaledExteriorAnnulusOuter_monotone hij) y)) :
    ∀ (x : ℂ) (hx : 1 < ‖x‖),
      HasFDerivAt
        (fun z : ℂ => if hz : 1 < ‖z‖ then
          costaRescaledExteriorLimitValue Lv ⟨z, hz⟩ else 0)
        (costaRescaledExteriorLimitGradient Lg ⟨x, hx⟩) x := by
  let D : ∀ i, CostaRescaledAnnularJetCompactness hHM
      (costaRescaledExteriorAnnulusInner i)
      (costaRescaledExteriorAnnulusOuter i) α :=
    fun i => Classical.choice
      (costaPhysicalHoleRescaledAnnularJetCompactness_exists hHM
        (costaRescaledExteriorAnnulusInner i)
        (costaRescaledExteriorAnnulusOuter i)
        (costaRescaledExteriorAnnulusInner_gt_one i)
        (costaRescaledExteriorAnnulusInner_le_outer i) α hαpos)
  apply costaRescaledCompatibleAnnularValues_exterior_has_gradient
    Lv Lg hcompatV hcompatG
  intro i x hxi hxo
  exact costaRescaledAnnularLimit_value_has_gradient hHM
    (costaRescaledExteriorAnnulusInner i)
    (costaRescaledExteriorAnnulusOuter i)
    (costaRescaledExteriorAnnulusInner_gt_one i)
    (costaRescaledExteriorAnnulusInner_le_outer i)
    α (D i) εcap sequence hε φ hφ
    (Fv i) (Fg i) (Lv i) (Lg i) (hlimV i) (hlimG i)
    (hactualV i) (hactualG i) x hxi hxo

/-- The normalized exterior gradient of the actual Costa diagonal is bounded
by `1/π` everywhere. The estimate is inherited from the actual rescaled
source gradients and the datum normalization `‖u‖ ≤ 1`, then glued across the
exhaustion. -/
theorem costaPhysicalHoleRescaledExteriorLimit_gradient_norm_le_of_diagonal
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (α : ℝ≥0)
    (hαpos : 0 < (α : ℝ)) (εcap : ℝ)
    (sequence : ℕ → CostaRescaledHessianDatum hHM α εcap)
    (hε : Tendsto (fun n => (sequence n).ε) atTop (𝓝 0))
    (φ : ℕ → ℕ) (hφ : StrictMono φ)
    (Fg : ∀ i, ℕ → CostaRescaledAnnulus
      (costaRescaledExteriorAnnulusInner i)
      (costaRescaledExteriorAnnulusOuter i) →ᵇ CostaRescaledGradientCLM)
    (Lg : ∀ i, CostaRescaledAnnulus
      (costaRescaledExteriorAnnulusInner i)
      (costaRescaledExteriorAnnulusOuter i) →ᵇ CostaRescaledGradientCLM)
    (hlimG : ∀ i, Tendsto (fun n => Fg i (φ n)) atTop (𝓝 (Lg i)))
    (hactualG : ∀ i, ∀ᶠ n in atTop, ∀ y,
      Fg i (φ n) y = costaRescaledGradientFieldFamily hHM
        (costaRescaledExteriorAnnulusInner i)
        (costaRescaledExteriorAnnulusOuter i) α εcap (sequence (φ n)) y)
    (hcompatG : ∀ i j (hij : i ≤ j) y,
      Lg i y = Lg j (costaRescaledAnnulusInclusion
        (costaRescaledExteriorAnnulusInner_antitone hij)
        (costaRescaledExteriorAnnulusOuter_monotone hij) y)) :
    ∀ z, ‖costaRescaledExteriorLimitGradient Lg z‖ ≤ 1 / Real.pi := by
  let D : ∀ i, CostaRescaledAnnularJetCompactness hHM
      (costaRescaledExteriorAnnulusInner i)
      (costaRescaledExteriorAnnulusOuter i) α :=
    fun i => Classical.choice
      (costaPhysicalHoleRescaledAnnularJetCompactness_exists hHM
        (costaRescaledExteriorAnnulusInner i)
        (costaRescaledExteriorAnnulusOuter i)
        (costaRescaledExteriorAnnulusInner_gt_one i)
        (costaRescaledExteriorAnnulusInner_le_outer i) α hαpos)
  apply costaRescaledExteriorLimitGradient_norm_le Lg hcompatG (1 / Real.pi)
  intro i y
  exact costaRescaledAnnularLimit_gradient_norm_le hHM
    (costaRescaledExteriorAnnulusInner i)
    (costaRescaledExteriorAnnulusOuter i) α (D i) εcap sequence hε φ hφ
    (Fg i) (Lg i) (hlimG i) (hactualG i) y

/-- The normalized exterior Hessian of the actual Costa diagonal is bounded
by `1/π²` everywhere, by passing the actual second-derivative estimate through
the annular limits and gluing the compatible fields. -/
theorem costaPhysicalHoleRescaledExteriorLimit_hessian_norm_le_of_diagonal
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (α : ℝ≥0)
    (hαpos : 0 < (α : ℝ)) (εcap : ℝ)
    (sequence : ℕ → CostaRescaledHessianDatum hHM α εcap)
    (hε : Tendsto (fun n => (sequence n).ε) atTop (𝓝 0))
    (φ : ℕ → ℕ) (hφ : StrictMono φ)
    (Fh : ∀ i, ℕ → CostaRescaledAnnulus
      (costaRescaledExteriorAnnulusInner i)
      (costaRescaledExteriorAnnulusOuter i) →ᵇ CostaRescaledHessianCLM)
    (Lh : ∀ i, CostaRescaledAnnulus
      (costaRescaledExteriorAnnulusInner i)
      (costaRescaledExteriorAnnulusOuter i) →ᵇ CostaRescaledHessianCLM)
    (hlimH : ∀ i, Tendsto (fun n => Fh i (φ n)) atTop (𝓝 (Lh i)))
    (hactualH : ∀ i, ∀ᶠ n in atTop, ∀ y,
      Fh i (φ n) y = costaRescaledHessianFieldFamily hHM
        (costaRescaledExteriorAnnulusInner i)
        (costaRescaledExteriorAnnulusOuter i) α εcap (sequence (φ n)) y)
    (hcompatH : ∀ i j (hij : i ≤ j) y,
      Lh i y = Lh j (costaRescaledAnnulusInclusion
        (costaRescaledExteriorAnnulusInner_antitone hij)
        (costaRescaledExteriorAnnulusOuter_monotone hij) y)) :
    ∀ z, ‖costaRescaledExteriorLimitHessian Lh z‖ ≤ 1 / Real.pi ^ 2 := by
  let D : ∀ i, CostaRescaledAnnularJetCompactness hHM
      (costaRescaledExteriorAnnulusInner i)
      (costaRescaledExteriorAnnulusOuter i) α :=
    fun i => Classical.choice
      (costaPhysicalHoleRescaledAnnularJetCompactness_exists hHM
        (costaRescaledExteriorAnnulusInner i)
        (costaRescaledExteriorAnnulusOuter i)
        (costaRescaledExteriorAnnulusInner_gt_one i)
        (costaRescaledExteriorAnnulusInner_le_outer i) α hαpos)
  apply costaRescaledExteriorLimitHessian_norm_le Lh hcompatH
    (1 / Real.pi ^ 2)
  intro i y
  exact costaRescaledAnnularLimit_hessian_norm_le hHM
    (costaRescaledExteriorAnnulusInner i)
    (costaRescaledExteriorAnnulusOuter i) α (D i) εcap sequence hε φ hφ
    (Fh i) (Lh i) (hlimH i) (hactualH i) y

/-- The bounded exterior gradient makes the limiting value Lipschitz along
each ray with unit direction, uniformly down to radius one. -/
theorem costaRescaledExteriorLimitValue_radial_lipschitz
    (Lv : ∀ i, CostaRescaledAnnulus
      (costaRescaledExteriorAnnulusInner i)
      (costaRescaledExteriorAnnulusOuter i) →ᵇ ℝ)
    (Lg : ∀ i, CostaRescaledAnnulus
      (costaRescaledExteriorAnnulusInner i)
      (costaRescaledExteriorAnnulusOuter i) →ᵇ CostaRescaledGradientCLM)
    (hderivExterior : ∀ z (hz : 1 < ‖z‖),
      HasFDerivAt
        (fun w : ℂ => if hw : 1 < ‖w‖ then
          costaRescaledExteriorLimitValue Lv ⟨w, hw⟩ else 0)
        (costaRescaledExteriorLimitGradient Lg ⟨z, hz⟩) z)
    (C : ℝ) (hbound : ∀ z,
      ‖costaRescaledExteriorLimitGradient Lg z‖ ≤ C)
    (y : ℂ) (hy : ‖y‖ = 1) (r s : ℝ)
    (hr : 1 < r) (hs : 1 < s) :
    ‖costaRescaledExteriorLimitValue Lv ⟨s • y, by
        change 1 < ‖(s : ℂ) * y‖
        have hsNorm : ‖(s : ℂ)‖ = s :=
          RCLike.norm_of_nonneg (le_of_lt (by linarith : 0 < s))
        rw [norm_mul, hsNorm, hy, mul_one]
        exact hs⟩ -
      costaRescaledExteriorLimitValue Lv ⟨r • y, by
        change 1 < ‖(r : ℂ) * y‖
        have hrNorm : ‖(r : ℂ)‖ = r :=
          RCLike.norm_of_nonneg (le_of_lt (by linarith : 0 < r))
        rw [norm_mul, hrNorm, hy, mul_one]
        exact hr⟩‖ ≤ C * |s - r| := by
  let f : ℂ → ℝ := fun z => if hz : 1 < ‖z‖ then
    costaRescaledExteriorLimitValue Lv ⟨z, hz⟩ else 0
  let x₀ : ℂ := r • y
  let x₁ : ℂ := s • y
  let S : Set ℂ := segment ℝ x₀ x₁
  have hsegmentExterior : ∀ z ∈ S, 1 < ‖z‖ := by
    intro z hz
    change z ∈ segment ℝ x₀ x₁ at hz
    rw [segment_eq_image_lineMap] at hz
    rcases hz with ⟨t, ht, rfl⟩
    have hcoeff : 1 < (1 - t) * r + t * s := by
      have ht0 : 0 ≤ t := ht.1
      have ht1 : t ≤ 1 := ht.2
      nlinarith [mul_nonneg ht0 (sub_nonneg.mpr (le_of_lt hs)),
        mul_nonneg (sub_nonneg.mpr ht1) (sub_nonneg.mpr (le_of_lt hr))]
    have hline : AffineMap.lineMap x₀ x₁ t =
        ((1 - t) * r + t * s) • y := by
      rw [AffineMap.lineMap_apply_module]
      rw [smul_smul, smul_smul, ← add_smul]
    have hcoeffpos : 0 < (1 - t) * r + t * s := by linarith [hcoeff]
    rw [hline]
    change 1 < ‖(((1 - t) * r + t * s : ℝ) : ℂ) * y‖
    have hcoeffNorm :
        ‖(((1 - t) * r + t * s : ℝ) : ℂ)‖ = (1 - t) * r + t * s :=
      RCLike.norm_of_nonneg hcoeffpos.le
    rw [norm_mul, hcoeffNorm, hy, mul_one]
    exact hcoeff
  have hderiv (z : ℂ) (hz : z ∈ S) : DifferentiableAt ℝ f z := by
    have h := hderivExterior z (hsegmentExterior z hz)
    simpa [f] using h.differentiableAt
  have hderivBound (z : ℂ) (hz : z ∈ S) : ‖fderiv ℝ f z‖ ≤ C := by
    have hexterior := hsegmentExterior z hz
    have h := hderivExterior z hexterior
    have hfd : fderiv ℝ f z = costaRescaledExteriorLimitGradient Lg ⟨z, hexterior⟩ := by
      simpa [f] using h.fderiv
    rw [hfd]
    exact hbound ⟨z, hexterior⟩
  have hmv := (convex_segment x₀ x₁).norm_image_sub_le_of_norm_fderiv_le
    hderiv hderivBound (left_mem_segment ℝ x₀ x₁)
      (right_mem_segment ℝ x₀ x₁)
  have hrnorm : ‖x₀‖ > 1 := by
    dsimp [x₀]
    have hrNorm : ‖(r : ℂ)‖ = r :=
      RCLike.norm_of_nonneg (le_of_lt (by linarith : 0 < r))
    rw [norm_mul, hrNorm, hy, mul_one]
    exact hr
  have hsnorm : ‖x₁‖ > 1 := by
    dsimp [x₁]
    have hsNorm : ‖(s : ℂ)‖ = s :=
      RCLike.norm_of_nonneg (le_of_lt (by linarith : 0 < s))
    rw [norm_mul, hsNorm, hy, mul_one]
    exact hs
  have hdist : ‖x₁ - x₀‖ = |s - r| := by
    dsimp [x₀, x₁]
    have hcastNorm : ‖((s - r : ℝ) : ℂ)‖ = |s - r| :=
      RCLike.norm_ofReal (s - r)
    rw [← sub_mul, ← Complex.ofReal_sub, norm_mul, hcastNorm, hy, mul_one]
  have hvalue₁ : f x₁ =
      costaRescaledExteriorLimitValue Lv ⟨s • y, by
        change 1 < ‖(s : ℂ) * y‖
        have hsNorm : ‖(s : ℂ)‖ = s :=
          RCLike.norm_of_nonneg (le_of_lt (by linarith : 0 < s))
        rw [norm_mul, hsNorm, hy, mul_one]
        exact hs⟩ := by
    change (if hz : 1 < ‖x₁‖ then
      costaRescaledExteriorLimitValue Lv ⟨x₁, hz⟩ else 0) = _
    rw [dif_pos hsnorm]
  have hvalue₀ : f x₀ =
      costaRescaledExteriorLimitValue Lv ⟨r • y, by
        change 1 < ‖(r : ℂ) * y‖
        have hrNorm : ‖(r : ℂ)‖ = r :=
          RCLike.norm_of_nonneg (le_of_lt (by linarith : 0 < r))
        rw [norm_mul, hrNorm, hy, mul_one]
        exact hr⟩ := by
    change (if hz : 1 < ‖x₀‖ then
      costaRescaledExteriorLimitValue Lv ⟨x₀, hz⟩ else 0) = _
    rw [dif_pos hrnorm]
  calc
    _ = ‖f x₁ - f x₀‖ := by rw [← hvalue₁, ← hvalue₀]
    _ ≤ C * ‖x₁ - x₀‖ := hmv
    _ = C * |s - r| := by rw [hdist]


/-- A bounded Hessian makes the limiting exterior gradient Lipschitz along
each ray, uniformly down to the unit circle. -/
theorem costaRescaledExteriorLimitGradient_radial_lipschitz
    (Lg : ∀ i, CostaRescaledAnnulus
      (costaRescaledExteriorAnnulusInner i)
      (costaRescaledExteriorAnnulusOuter i) →ᵇ CostaRescaledGradientCLM)
    (Lh : ∀ i, CostaRescaledAnnulus
      (costaRescaledExteriorAnnulusInner i)
      (costaRescaledExteriorAnnulusOuter i) →ᵇ CostaRescaledHessianCLM)
    (hderivExterior : ∀ z (hz : 1 < ‖z‖),
      HasFDerivAt
        (fun w : ℂ => if hw : 1 < ‖w‖ then
          costaRescaledExteriorLimitGradient Lg ⟨w, hw⟩ else 0)
        (costaRescaledExteriorLimitHessian Lh ⟨z, hz⟩) z)
    (C : ℝ) (hbound : ∀ z,
      ‖costaRescaledExteriorLimitHessian Lh z‖ ≤ C)
    (y : ℂ) (hy : ‖y‖ = 1) (r s : ℝ)
    (hr : 1 < r) (hs : 1 < s) :
    ‖costaRescaledExteriorLimitGradient Lg ⟨s • y, by
        change 1 < ‖(s : ℂ) * y‖
        have hsNorm : ‖(s : ℂ)‖ = s :=
          RCLike.norm_of_nonneg (le_of_lt (by linarith : 0 < s))
        rw [norm_mul, hsNorm, hy, mul_one]
        exact hs⟩ -
      costaRescaledExteriorLimitGradient Lg ⟨r • y, by
        change 1 < ‖(r : ℂ) * y‖
        have hrNorm : ‖(r : ℂ)‖ = r :=
          RCLike.norm_of_nonneg (le_of_lt (by linarith : 0 < r))
        rw [norm_mul, hrNorm, hy, mul_one]
        exact hr⟩‖ ≤ C * |s - r| := by
  let f : ℂ → CostaRescaledGradientCLM := fun z => if hz : 1 < ‖z‖ then
    costaRescaledExteriorLimitGradient Lg ⟨z, hz⟩ else 0
  let x₀ : ℂ := r • y
  let x₁ : ℂ := s • y
  let S : Set ℂ := segment ℝ x₀ x₁
  have hsegmentExterior : ∀ z ∈ S, 1 < ‖z‖ := by
    intro z hz
    change z ∈ segment ℝ x₀ x₁ at hz
    rw [segment_eq_image_lineMap] at hz
    rcases hz with ⟨t, ht, rfl⟩
    have hcoeff : 1 < (1 - t) * r + t * s := by
      have ht0 : 0 ≤ t := ht.1
      have ht1 : t ≤ 1 := ht.2
      nlinarith [mul_nonneg ht0 (sub_nonneg.mpr (le_of_lt hs)),
        mul_nonneg (sub_nonneg.mpr ht1) (sub_nonneg.mpr (le_of_lt hr))]
    have hline : AffineMap.lineMap x₀ x₁ t =
        ((1 - t) * r + t * s) • y := by
      rw [AffineMap.lineMap_apply_module]
      rw [smul_smul, smul_smul, ← add_smul]
    have hcoeffpos : 0 < (1 - t) * r + t * s := by linarith [hcoeff]
    rw [hline]
    change 1 < ‖(((1 - t) * r + t * s : ℝ) : ℂ) * y‖
    have hcoeffNorm :
        ‖(((1 - t) * r + t * s : ℝ) : ℂ)‖ = (1 - t) * r + t * s :=
      RCLike.norm_of_nonneg hcoeffpos.le
    rw [norm_mul, hcoeffNorm, hy, mul_one]
    exact hcoeff
  have hderiv (z : ℂ) (hz : z ∈ S) : DifferentiableAt ℝ f z := by
    have h := hderivExterior z (hsegmentExterior z hz)
    simpa [f] using h.differentiableAt
  have hderivBound (z : ℂ) (hz : z ∈ S) : ‖fderiv ℝ f z‖ ≤ C := by
    have hexterior := hsegmentExterior z hz
    have h := hderivExterior z hexterior
    have hfd : fderiv ℝ f z = costaRescaledExteriorLimitHessian Lh ⟨z, hexterior⟩ := by
      simpa [f] using h.fderiv
    rw [hfd]
    exact hbound ⟨z, hexterior⟩
  have hmv := (convex_segment x₀ x₁).norm_image_sub_le_of_norm_fderiv_le
    hderiv hderivBound (left_mem_segment ℝ x₀ x₁)
      (right_mem_segment ℝ x₀ x₁)
  have hrnorm : ‖x₀‖ > 1 := by
    dsimp [x₀]
    have hrNorm : ‖(r : ℂ)‖ = r :=
      RCLike.norm_of_nonneg (le_of_lt (by linarith : 0 < r))
    rw [norm_mul, hrNorm, hy, mul_one]
    exact hr
  have hsnorm : ‖x₁‖ > 1 := by
    dsimp [x₁]
    have hsNorm : ‖(s : ℂ)‖ = s :=
      RCLike.norm_of_nonneg (le_of_lt (by linarith : 0 < s))
    rw [norm_mul, hsNorm, hy, mul_one]
    exact hs
  have hdist : ‖x₁ - x₀‖ = |s - r| := by
    dsimp [x₀, x₁]
    have hcastNorm : ‖((s - r : ℝ) : ℂ)‖ = |s - r| :=
      RCLike.norm_ofReal (s - r)
    rw [← sub_mul, ← Complex.ofReal_sub, norm_mul, hcastNorm, hy, mul_one]
  have hvalue₁ : f x₁ =
      costaRescaledExteriorLimitGradient Lg ⟨s • y, by
        change 1 < ‖(s : ℂ) * y‖
        have hsNorm : ‖(s : ℂ)‖ = s :=
          RCLike.norm_of_nonneg (le_of_lt (by linarith : 0 < s))
        rw [norm_mul, hsNorm, hy, mul_one]
        exact hs⟩ := by
    change (if hz : 1 < ‖x₁‖ then
      costaRescaledExteriorLimitGradient Lg ⟨x₁, hz⟩ else 0) = _
    rw [dif_pos hsnorm]
  have hvalue₀ : f x₀ =
      costaRescaledExteriorLimitGradient Lg ⟨r • y, by
        change 1 < ‖(r : ℂ) * y‖
        have hrNorm : ‖(r : ℂ)‖ = r :=
          RCLike.norm_of_nonneg (le_of_lt (by linarith : 0 < r))
        rw [norm_mul, hrNorm, hy, mul_one]
        exact hr⟩ := by
    change (if hz : 1 < ‖x₀‖ then
      costaRescaledExteriorLimitGradient Lg ⟨x₀, hz⟩ else 0) = _
    rw [dif_pos hrnorm]
  calc
    _ = ‖f x₁ - f x₀‖ := by rw [← hvalue₁, ← hvalue₀]
    _ ≤ C * ‖x₁ - x₀‖ := hmv
    _ = C * |s - r| := by rw [hdist]

/-- The canonical sequence of radii approaching the unit circle from outside. -/
def costaExteriorTraceRadius (n : ℕ) : ℝ :=
  1 + 1 / ((n : ℝ) + 1)

theorem costaExteriorTraceRadius_gt_one (n : ℕ) :
    1 < costaExteriorTraceRadius n := by
  have hden : 0 < (n : ℝ) + 1 := by positivity
  have hinv : 0 < 1 / ((n : ℝ) + 1) := div_pos (by norm_num) hden
  simp [costaExteriorTraceRadius]
  linarith

def costaRescaledExteriorRayValue
    (Lv : ∀ i, CostaRescaledAnnulus
      (costaRescaledExteriorAnnulusInner i)
      (costaRescaledExteriorAnnulusOuter i) →ᵇ ℝ)
    (y : ℂ) (hy : ‖y‖ = 1) (n : ℕ) : ℝ :=
  costaRescaledExteriorLimitValue Lv
    ⟨costaExteriorTraceRadius n • y, by
      change 1 < ‖(costaExteriorTraceRadius n : ℂ) * y‖
      have hr : 0 < costaExteriorTraceRadius n :=
        lt_trans zero_lt_one (costaExteriorTraceRadius_gt_one n)
      have hrNorm : ‖(costaExteriorTraceRadius n : ℂ)‖ =
          costaExteriorTraceRadius n := RCLike.norm_of_nonneg hr.le
      rw [norm_mul, hrNorm, hy, mul_one]
      exact costaExteriorTraceRadius_gt_one n⟩

/-- A globally bounded exterior gradient gives a radial trace along the
canonical radii `1 + 1/(n+1)`. The trace is constructed as the limit of the
actual exterior values, rather than supplied as boundary data. -/
theorem costaRescaledExteriorLimitValue_radial_trace_exists
    (Lv : ∀ i, CostaRescaledAnnulus
      (costaRescaledExteriorAnnulusInner i)
      (costaRescaledExteriorAnnulusOuter i) →ᵇ ℝ)
    (Lg : ∀ i, CostaRescaledAnnulus
      (costaRescaledExteriorAnnulusInner i)
      (costaRescaledExteriorAnnulusOuter i) →ᵇ CostaRescaledGradientCLM)
    (hderivExterior : ∀ z (hz : 1 < ‖z‖),
      HasFDerivAt
        (fun w : ℂ => if hw : 1 < ‖w‖ then
          costaRescaledExteriorLimitValue Lv ⟨w, hw⟩ else 0)
        (costaRescaledExteriorLimitGradient Lg ⟨z, hz⟩) z)
    (C : ℝ) (hC : 0 ≤ C)
    (hbound : ∀ z,
      ‖costaRescaledExteriorLimitGradient Lg z‖ ≤ C)
    (y : ℂ) (hy : ‖y‖ = 1) :
    ∃ trace : ℝ, Tendsto (costaRescaledExteriorRayValue Lv y hy)
      atTop (𝓝 trace) := by
  let radial : ℝ → ℝ := fun r => if hr : 1 < r then
    costaRescaledExteriorLimitValue Lv ⟨r • y, by
      change 1 < ‖(r : ℂ) * y‖
      have hrpos : 0 < r := by linarith
      have hrNorm : ‖(r : ℂ)‖ = r := RCLike.norm_of_nonneg hrpos.le
      rw [norm_mul, hrNorm, hy, mul_one]
      exact hr⟩ else 0
  let radii : ℕ → ℝ := costaExteriorTraceRadius
  have hradial : LipschitzOnWith (Real.toNNReal C) radial (Set.Ioi 1) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro r hr s hs
    change 1 < r at hr
    change 1 < s at hs
    have hrad := costaRescaledExteriorLimitValue_radial_lipschitz
      Lv Lg hderivExterior C hbound y hy r s hr hs
    have hCcoe : (Real.toNNReal C : ℝ) = C := by
      rw [Real.toNNReal_of_nonneg hC]
      rfl
    change dist (radial r) (radial s) ≤ (Real.toNNReal C : ℝ) * dist r s
    rw [Real.dist_eq, Real.dist_eq]
    have hrad' : |radial s - radial r| ≤ C * |s - r| := by
      simpa [radial, Real.norm_eq_abs, dif_pos hr, dif_pos hs] using hrad
    rw [hCcoe, abs_sub_comm (radial r) (radial s), abs_sub_comm r s]
    exact hrad'
  have hradii_lim : Tendsto radii atTop (𝓝 1) := by
    have hinv := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    have hconst : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) :=
      tendsto_const_nhds
    have h := hconst.add hinv
    change Tendsto (fun n : ℕ => 1 + 1 / ((n : ℝ) + 1)) atTop (𝓝 1)
    simpa using h
  have hradii_cauchy : CauchySeq radii := hradii_lim.cauchySeq
  have hradii_range : Set.range radii ⊆ Set.Ioi 1 := by
    rintro r ⟨n, rfl⟩
    exact costaExteriorTraceRadius_gt_one n
  have hvalue_cauchy : CauchySeq (radial ∘ radii) :=
    hradial.cauchySeq_comp hradii_cauchy hradii_range
  obtain ⟨trace, htrace⟩ := cauchySeq_tendsto_of_complete hvalue_cauchy
  refine ⟨trace, ?_⟩
  have hvalue_eq : (radial ∘ radii) = costaRescaledExteriorRayValue Lv y hy := by
    funext n
    change radial (costaExteriorTraceRadius n) =
      costaRescaledExteriorRayValue Lv y hy n
    change (if hr : 1 < costaExteriorTraceRadius n then
        costaRescaledExteriorLimitValue Lv ⟨costaExteriorTraceRadius n • y, by
          change 1 < ‖(costaExteriorTraceRadius n : ℂ) * y‖
          have hrpos : 0 < costaExteriorTraceRadius n :=
            lt_trans zero_lt_one (costaExteriorTraceRadius_gt_one n)
          have hrNorm : ‖(costaExteriorTraceRadius n : ℂ)‖ =
              costaExteriorTraceRadius n := RCLike.norm_of_nonneg hrpos.le
          rw [norm_mul, hrNorm, hy, mul_one]
          exact hr⟩ else 0) = _
    rw [dif_pos (costaExteriorTraceRadius_gt_one n)]
    rfl
  simpa only [hvalue_eq] using htrace

/-- The exterior gradient sampled at the canonical radii. -/
def costaRescaledExteriorRayGradient
    (Lg : ∀ i, CostaRescaledAnnulus
      (costaRescaledExteriorAnnulusInner i)
      (costaRescaledExteriorAnnulusOuter i) →ᵇ CostaRescaledGradientCLM)
    (y : ℂ) (hy : ‖y‖ = 1) (n : ℕ) : CostaRescaledGradientCLM :=
  costaRescaledExteriorLimitGradient Lg
    ⟨costaExteriorTraceRadius n • y, by
      change 1 < ‖(costaExteriorTraceRadius n : ℂ) * y‖
      have hr : 0 < costaExteriorTraceRadius n :=
        lt_trans zero_lt_one (costaExteriorTraceRadius_gt_one n)
      have hrNorm : ‖(costaExteriorTraceRadius n : ℂ)‖ =
          costaExteriorTraceRadius n := RCLike.norm_of_nonneg hr.le
      rw [norm_mul, hrNorm, hy, mul_one]
      exact costaExteriorTraceRadius_gt_one n⟩

/-- The uniform second-derivative estimate gives a genuine radial trace of
the exterior gradient at the unit circle. This trace is constructed from
values strictly outside the circle, not supplied as boundary data. -/
theorem costaRescaledExteriorLimitGradient_radial_trace_exists
    (Lg : ∀ i, CostaRescaledAnnulus
      (costaRescaledExteriorAnnulusInner i)
      (costaRescaledExteriorAnnulusOuter i) →ᵇ CostaRescaledGradientCLM)
    (Lh : ∀ i, CostaRescaledAnnulus
      (costaRescaledExteriorAnnulusInner i)
      (costaRescaledExteriorAnnulusOuter i) →ᵇ CostaRescaledHessianCLM)
    (hderivExterior : ∀ z (hz : 1 < ‖z‖),
      HasFDerivAt
        (fun w : ℂ => if hw : 1 < ‖w‖ then
          costaRescaledExteriorLimitGradient Lg ⟨w, hw⟩ else 0)
        (costaRescaledExteriorLimitHessian Lh ⟨z, hz⟩) z)
    (C : ℝ) (hC : 0 ≤ C)
    (hbound : ∀ z,
      ‖costaRescaledExteriorLimitHessian Lh z‖ ≤ C)
    (y : ℂ) (hy : ‖y‖ = 1) :
    ∃ trace : CostaRescaledGradientCLM,
      Tendsto (costaRescaledExteriorRayGradient Lg y hy) atTop (𝓝 trace) := by
  let radial : ℝ → CostaRescaledGradientCLM := fun r => if hr : 1 < r then
    costaRescaledExteriorLimitGradient Lg ⟨r • y, by
      change 1 < ‖(r : ℂ) * y‖
      have hrpos : 0 < r := by linarith
      have hrNorm : ‖(r : ℂ)‖ = r := RCLike.norm_of_nonneg hrpos.le
      rw [norm_mul, hrNorm, hy, mul_one]
      exact hr⟩ else 0
  let radii : ℕ → ℝ := costaExteriorTraceRadius
  have hradial : LipschitzOnWith (Real.toNNReal C) radial (Set.Ioi 1) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro r hr s hs
    change 1 < r at hr
    change 1 < s at hs
    have hrad := costaRescaledExteriorLimitGradient_radial_lipschitz
      Lg Lh hderivExterior C hbound y hy r s hr hs
    have hCcoe : (Real.toNNReal C : ℝ) = C := by
      rw [Real.toNNReal_of_nonneg hC]
      rfl
    change dist (radial r) (radial s) ≤
      (Real.toNNReal C : ℝ) * dist r s
    have hrad' :
        dist (radial r) (radial s) ≤ C * |s - r| := by
      rw [dist_eq_norm, norm_sub_rev]
      simpa [radial, dif_pos hr, dif_pos hs] using hrad
    rw [Real.dist_eq, abs_sub_comm r s, hCcoe]
    exact hrad'
  have hradii_lim : Tendsto radii atTop (𝓝 1) := by
    have hinv := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    have hconst : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) :=
      tendsto_const_nhds
    have h := hconst.add hinv
    change Tendsto (fun n : ℕ => 1 + 1 / ((n : ℝ) + 1)) atTop (𝓝 1)
    simpa using h
  have hradii_cauchy : CauchySeq radii := hradii_lim.cauchySeq
  have hradii_range : Set.range radii ⊆ Set.Ioi 1 := by
    rintro r ⟨n, rfl⟩
    exact costaExteriorTraceRadius_gt_one n
  have hgradient_cauchy : CauchySeq (radial ∘ radii) :=
    hradial.cauchySeq_comp hradii_cauchy hradii_range
  obtain ⟨trace, htrace⟩ := cauchySeq_tendsto_of_complete hgradient_cauchy
  refine ⟨trace, ?_⟩
  have hgradient_eq :
      (radial ∘ radii) = costaRescaledExteriorRayGradient Lg y hy := by
    funext n
    change radial (costaExteriorTraceRadius n) =
      costaRescaledExteriorRayGradient Lg y hy n
    change (if hr : 1 < costaExteriorTraceRadius n then
        costaRescaledExteriorLimitGradient Lg
          ⟨costaExteriorTraceRadius n • y, by
            change 1 < ‖(costaExteriorTraceRadius n : ℂ) * y‖
            have hrpos : 0 < costaExteriorTraceRadius n :=
              lt_trans zero_lt_one (costaExteriorTraceRadius_gt_one n)
            have hrNorm : ‖(costaExteriorTraceRadius n : ℂ)‖ =
                costaExteriorTraceRadius n := RCLike.norm_of_nonneg hrpos.le
            rw [norm_mul, hrNorm, hy, mul_one]
            exact costaExteriorTraceRadius_gt_one n⟩ else 0) = _
    rw [dif_pos (costaExteriorTraceRadius_gt_one n)]
    rfl
  simpa only [hgradient_eq] using htrace


/-- The radial trace has the sharp modulus inherited from the exterior
gradient bound: at radius `r > 1`, its distance from the trace is at most
`C (r-1)`. -/
theorem costaRescaledExteriorLimitValue_radial_trace_dist_le
    (Lv : ∀ i, CostaRescaledAnnulus
      (costaRescaledExteriorAnnulusInner i)
      (costaRescaledExteriorAnnulusOuter i) →ᵇ ℝ)
    (Lg : ∀ i, CostaRescaledAnnulus
      (costaRescaledExteriorAnnulusInner i)
      (costaRescaledExteriorAnnulusOuter i) →ᵇ CostaRescaledGradientCLM)
    (hderivExterior : ∀ z (hz : 1 < ‖z‖),
      HasFDerivAt
        (fun w : ℂ => if hw : 1 < ‖w‖ then
          costaRescaledExteriorLimitValue Lv ⟨w, hw⟩ else 0)
        (costaRescaledExteriorLimitGradient Lg ⟨z, hz⟩) z)
    (C : ℝ) (hC : 0 ≤ C)
    (hbound : ∀ z,
      ‖costaRescaledExteriorLimitGradient Lg z‖ ≤ C)
    (y : ℂ) (hy : ‖y‖ = 1) :
    ∃ trace : ℝ,
      Tendsto (costaRescaledExteriorRayValue Lv y hy) atTop (𝓝 trace) ∧
      ∀ r : ℝ, ∀ hr : 1 < r,
        dist (costaRescaledExteriorLimitValue Lv ⟨r • y, by
          change 1 < ‖(r : ℂ) * y‖
          have hrpos : 0 < r := by linarith
          have hrNorm : ‖(r : ℂ)‖ = r := RCLike.norm_of_nonneg hrpos.le
          rw [norm_mul, hrNorm, hy, mul_one]
          exact hr⟩) trace ≤ C * (r - 1) := by
  obtain ⟨trace, htrace⟩ := costaRescaledExteriorLimitValue_radial_trace_exists
    Lv Lg hderivExterior C hC hbound y hy
  let radial : ℝ → ℝ := fun s => if hs : 1 < s then
    costaRescaledExteriorLimitValue Lv ⟨s • y, by
      change 1 < ‖(s : ℂ) * y‖
      have hspos : 0 < s := by linarith
      have hsNorm : ‖(s : ℂ)‖ = s := RCLike.norm_of_nonneg hspos.le
      rw [norm_mul, hsNorm, hy, mul_one]
      exact hs⟩ else 0
  let radii : ℕ → ℝ := costaExteriorTraceRadius
  have hCcoe : (Real.toNNReal C : ℝ) = C := by
    rw [Real.toNNReal_of_nonneg hC]
    rfl
  have hradial : LipschitzOnWith (Real.toNNReal C) radial (Set.Ioi 1) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro r hr s hs
    change 1 < r at hr
    change 1 < s at hs
    have hrad := costaRescaledExteriorLimitValue_radial_lipschitz
      Lv Lg hderivExterior C hbound y hy r s hr hs
    change dist (radial r) (radial s) ≤ (Real.toNNReal C : ℝ) * dist r s
    rw [Real.dist_eq, Real.dist_eq]
    have hrad' : |radial s - radial r| ≤ C * |s - r| := by
      simpa [radial, Real.norm_eq_abs, dif_pos hr, dif_pos hs] using hrad
    rw [hCcoe, abs_sub_comm (radial r) (radial s), abs_sub_comm r s]
    exact hrad'
  have hradii_lim : Tendsto radii atTop (𝓝 1) := by
    have hinv := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    have hconst : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) :=
      tendsto_const_nhds
    have h := hconst.add hinv
    change Tendsto (fun n : ℕ => 1 + 1 / ((n : ℝ) + 1)) atTop (𝓝 1)
    simpa using h
  have hradiiExterior (n : ℕ) : 1 < radii n := by
    change 1 < costaExteriorTraceRadius n
    exact costaExteriorTraceRadius_gt_one n
  have hcanonical : Tendsto (fun n => radial (radii n)) atTop (𝓝 trace) := by
    have hEq : (radial ∘ radii) = costaRescaledExteriorRayValue Lv y hy := by
      funext n
      change radial (costaExteriorTraceRadius n) =
        costaRescaledExteriorRayValue Lv y hy n
      change (if hs : 1 < costaExteriorTraceRadius n then
          costaRescaledExteriorLimitValue Lv ⟨costaExteriorTraceRadius n • y, by
            change 1 < ‖(costaExteriorTraceRadius n : ℂ) * y‖
            have hspos : 0 < costaExteriorTraceRadius n :=
              lt_trans zero_lt_one (costaExteriorTraceRadius_gt_one n)
            have hsNorm : ‖(costaExteriorTraceRadius n : ℂ)‖ =
                costaExteriorTraceRadius n := RCLike.norm_of_nonneg hspos.le
            rw [norm_mul, hsNorm, hy, mul_one]
            exact hs⟩ else 0) = _
      rw [dif_pos (costaExteriorTraceRadius_gt_one n)]
      rfl
    have h' : Tendsto (radial ∘ radii) atTop (𝓝 trace) := by
      simpa only [hEq] using htrace
    simpa only [Function.comp_def] using h'
  refine ⟨trace, htrace, ?_⟩
  intro r hr
  have hdistLim : Tendsto (fun n => dist (radial r) (radial (radii n)))
      atTop (𝓝 (dist (radial r) trace)) :=
    tendsto_const_nhds.dist hcanonical
  have hinputDist : Tendsto (fun n => dist r (radii n)) atTop (𝓝 (dist r 1)) :=
    tendsto_const_nhds.dist hradii_lim
  have hright : Tendsto (fun n => C * dist r (radii n)) atTop
      (𝓝 (C * dist r 1)) := by
    simpa using hinputDist.const_mul C
  have hpointwise (n : ℕ) :
      dist (radial r) (radial (radii n)) ≤ C * dist r (radii n) := by
    have h := hradial.dist_le_mul r hr (radii n) (hradiiExterior n)
    simpa [hCcoe] using h
  have hle : dist (radial r) trace ≤ C * dist r 1 :=
    le_of_tendsto_of_tendsto' hdistLim hright hpointwise
  have hradial_eq : radial r = costaRescaledExteriorLimitValue Lv
      ⟨r • y, by
        change 1 < ‖(r : ℂ) * y‖
        have hrpos : 0 < r := by linarith
        have hrNorm : ‖(r : ℂ)‖ = r := RCLike.norm_of_nonneg hrpos.le
        rw [norm_mul, hrNorm, hy, mul_one]
        exact hr⟩ := by
    dsimp [radial]
    rw [dif_pos hr]
  rw [← hradial_eq]
  calc
    dist (radial r) trace ≤ C * dist r 1 := hle
    _ = C * (r - 1) := by
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hr)]


/-- Compatible annular harmonic limits glue to a harmonic function on the
entire exterior. The global function is extended by zero inside the unit
circle only to give the Laplacian a total ambient function. -/
theorem costaRescaledCompatibleAnnularHarmonics_exterior_harmonic
    (L : ∀ i, CostaRescaledAnnulus
      (costaRescaledExteriorAnnulusInner i)
      (costaRescaledExteriorAnnulusOuter i) →ᵇ ℝ)
    (hcompat : ∀ i j (hij : i ≤ j) y,
      L i y = L j (costaRescaledAnnulusInclusion
        (costaRescaledExteriorAnnulusInner_antitone hij)
        (costaRescaledExteriorAnnulusOuter_monotone hij) y))
    (hlocal : ∀ i x,
      costaRescaledExteriorAnnulusInner i < ‖x‖ →
      ‖x‖ < costaRescaledExteriorAnnulusOuter i →
      Δ (fun z : ℂ => if hz :
          costaRescaledExteriorAnnulusInner i ≤ ‖z‖ ∧
            ‖z‖ ≤ costaRescaledExteriorAnnulusOuter i then
          L i ⟨z, hz⟩ else 0) x = 0) :
    ∀ x : ℂ, 1 < ‖x‖ →
      Δ (fun z : ℂ => if hz : 1 < ‖z‖ then
        costaRescaledExteriorLimitValue L ⟨z, hz⟩ else 0) x = 0 := by
  intro x hx
  let z : CostaRescaledExteriorPoint := ⟨x, hx⟩
  let i := costaRescaledExteriorAnnulusIndex z
  have hi := costaRescaledExteriorAnnulusIndex_bounds z
  let f : ℂ → ℝ := fun w => if hw : 1 < ‖w‖ then
    costaRescaledExteriorLimitValue L ⟨w, hw⟩ else 0
  let g : ℂ → ℝ := fun w => if hw :
      costaRescaledExteriorAnnulusInner i ≤ ‖w‖ ∧
        ‖w‖ ≤ costaRescaledExteriorAnnulusOuter i then
    L i ⟨w, hw⟩ else 0
  have hs : IsOpen {w : ℂ |
      costaRescaledExteriorAnnulusInner i < ‖w‖ ∧
        ‖w‖ < costaRescaledExteriorAnnulusOuter i} := by
    apply IsOpen.inter
    · exact isOpen_lt continuous_const continuous_norm
    · exact isOpen_lt continuous_norm continuous_const
  have hxann : x ∈ {w : ℂ |
      costaRescaledExteriorAnnulusInner i < ‖w‖ ∧
        ‖w‖ < costaRescaledExteriorAnnulusOuter i} := by
    exact hi
  have hfg : f =ᶠ[𝓝 x] g := by
    filter_upwards [hs.mem_nhds hxann] with w hw
    have hwext : 1 < ‖w‖ := by
      exact lt_trans (costaRescaledExteriorAnnulusInner_gt_one i) hw.1
    have hwclosed : costaRescaledExteriorAnnulusInner i ≤ ‖w‖ ∧
        ‖w‖ ≤ costaRescaledExteriorAnnulusOuter i :=
      ⟨le_of_lt hw.1, le_of_lt hw.2⟩
    simp only [f, g, dif_pos hwext, dif_pos hwclosed]
    exact costaRescaledExteriorLimitValue_eq_on_annulus L hcompat
      ⟨w, hwext⟩ i hw
  have hlap := (laplacian_congr_nhds hfg).eq_of_nhds
  change Δ f x = 0
  rw [hlap]
  exact hlocal i x hi.1 hi.2

/-- The Costa diagonal extraction's compatible value limit is harmonic on the
whole exterior when the actual weighted Jacobi residual vanishes. The local
annular compactness witnesses, all synchronized jet limits, and their
eventual identification with the actual moving-hole fields are explicit. -/
theorem costaPhysicalHoleRescaledExteriorLimit_harmonic_of_diagonal
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (α : ℝ≥0)
    (hαpos : 0 < (α : ℝ)) (hα : α ≤ 1) (εcap : ℝ)
    (hcap : εcap ≤ costaWeightedSourceValueHolderRadius hHM)
    (sequence : ℕ → CostaRescaledHessianDatum hHM α εcap)
    (hε : Tendsto (fun n => (sequence n).ε) atTop (𝓝 0))
    (hY : Tendsto (fun n => ‖costaWeightedHoleJacobi hHM
      (sequence n).ε (sequence n).hε
      ((sequence n).hε₀.trans_le hcap) α hα ((sequence n).u)‖)
      atTop (𝓝 0))
    (φ : ℕ → ℕ) (hφ : StrictMono φ)
    (Fv : ∀ i, ℕ → CostaRescaledAnnulus
      (costaRescaledExteriorAnnulusInner i)
      (costaRescaledExteriorAnnulusOuter i) →ᵇ ℝ)
    (Fg : ∀ i, ℕ → CostaRescaledAnnulus
      (costaRescaledExteriorAnnulusInner i)
      (costaRescaledExteriorAnnulusOuter i) →ᵇ CostaRescaledGradientCLM)
    (Fh : ∀ i, ℕ → CostaRescaledAnnulus
      (costaRescaledExteriorAnnulusInner i)
      (costaRescaledExteriorAnnulusOuter i) →ᵇ CostaRescaledHessianCLM)
    (Lv : ∀ i, CostaRescaledAnnulus
      (costaRescaledExteriorAnnulusInner i)
      (costaRescaledExteriorAnnulusOuter i) →ᵇ ℝ)
    (Lg : ∀ i, CostaRescaledAnnulus
      (costaRescaledExteriorAnnulusInner i)
      (costaRescaledExteriorAnnulusOuter i) →ᵇ CostaRescaledGradientCLM)
    (Lh : ∀ i, CostaRescaledAnnulus
      (costaRescaledExteriorAnnulusInner i)
      (costaRescaledExteriorAnnulusOuter i) →ᵇ CostaRescaledHessianCLM)
    (hlimV : ∀ i, Tendsto (fun n => Fv i (φ n)) atTop (𝓝 (Lv i)))
    (hlimG : ∀ i, Tendsto (fun n => Fg i (φ n)) atTop (𝓝 (Lg i)))
    (hlimH : ∀ i, Tendsto (fun n => Fh i (φ n)) atTop (𝓝 (Lh i)))
    (hactualV : ∀ i, ∀ᶠ n in atTop, ∀ y,
      Fv i (φ n) y = costaRescaledValueFieldFamily hHM
        (costaRescaledExteriorAnnulusInner i)
        (costaRescaledExteriorAnnulusOuter i) α εcap (sequence (φ n)) y)
    (hactualG : ∀ i, ∀ᶠ n in atTop, ∀ y,
      Fg i (φ n) y = costaRescaledGradientFieldFamily hHM
        (costaRescaledExteriorAnnulusInner i)
        (costaRescaledExteriorAnnulusOuter i) α εcap (sequence (φ n)) y)
    (hactualH : ∀ i, ∀ᶠ n in atTop, ∀ y,
      Fh i (φ n) y = costaRescaledHessianFieldFamily hHM
        (costaRescaledExteriorAnnulusInner i)
        (costaRescaledExteriorAnnulusOuter i) α εcap (sequence (φ n)) y)
    (hcompatV : ∀ i j (hij : i ≤ j) y,
      Lv i y = Lv j (costaRescaledAnnulusInclusion
        (costaRescaledExteriorAnnulusInner_antitone hij)
        (costaRescaledExteriorAnnulusOuter_monotone hij) y)) :
    ∀ x : ℂ, 1 < ‖x‖ →
      Δ (fun z : ℂ => if hz : 1 < ‖z‖ then
        costaRescaledExteriorLimitValue Lv ⟨z, hz⟩ else 0) x = 0 := by
  let D : ∀ i, CostaRescaledAnnularJetCompactness hHM
      (costaRescaledExteriorAnnulusInner i)
      (costaRescaledExteriorAnnulusOuter i) α :=
    fun i => Classical.choice
      (costaPhysicalHoleRescaledAnnularJetCompactness_exists hHM
        (costaRescaledExteriorAnnulusInner i)
        (costaRescaledExteriorAnnulusOuter i)
        (costaRescaledExteriorAnnulusInner_gt_one i)
        (costaRescaledExteriorAnnulusInner_le_outer i) α hαpos)
  apply costaRescaledCompatibleAnnularHarmonics_exterior_harmonic Lv hcompatV
  intro i x hxi hxo
  exact costaRescaledAnnularLimit_harmonic hHM
    (costaRescaledExteriorAnnulusInner i)
    (costaRescaledExteriorAnnulusOuter i)
    (costaRescaledExteriorAnnulusInner_gt_one i)
    (costaRescaledExteriorAnnulusInner_le_outer i)
    α hα (D i) εcap hcap sequence hε hY φ hφ
    (Fv i) (Fg i) (Fh i) (Lv i) (Lg i) (Lh i)
    (hlimV i) (hlimG i) (hlimH i)
    (hactualV i) (hactualG i) (hactualH i) x hxi hxo

/-- The article action on an annulus, repackaged as an action on its subtype
carrier. The plane map is a genuine linear isometry, so it preserves both
annulus bounds. -/
noncomputable def costaRescaledAnnulusArticleAction {a b : ℝ}
    (e : costaArticleSymmetryGroup) (y : CostaRescaledAnnulus a b) :
    CostaRescaledAnnulus a b := by
  let A := costaPhysicalHolePlaneIsometry e
  refine ⟨A y.1, ?_⟩
  constructor
  · simpa only [A.norm_map] using y.2.1
  · simpa only [A.norm_map] using y.2.2

/-- A value limit selected by the Costa diagonal has the article symmetry on
each fixed annulus. The annulus-specific tail is taken only after its actual
moving-domain threshold, while eventual equality keeps the original diagonal
limit. -/
theorem costaRescaledAnnularLimit_article_action_of_diagonal
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (a b : ℝ)
    (α : ℝ≥0)
    (D : CostaRescaledAnnularJetCompactness hHM a b α)
    (εcap : ℝ) (sequence : ℕ → CostaRescaledHessianDatum hHM α εcap)
    (hε : Tendsto (fun n => (sequence n).ε) atTop (𝓝 0))
    (φ : ℕ → ℕ) (hφ : StrictMono φ)
    (Fv : ℕ → CostaRescaledAnnulus a b →ᵇ ℝ)
    (limitV : CostaRescaledAnnulus a b →ᵇ ℝ)
    (hlimV : Tendsto (fun n => Fv (φ n)) atTop (𝓝 limitV))
    (hactualV : ∀ᶠ n in atTop, ∀ y,
      Fv (φ n) y = costaRescaledValueFieldFamily hHM a b α εcap
        (sequence (φ n)) y)
    (hequiv : ∀ n, (sequence n).u ∈
      costaPhysicalHoleArticleWeightedSource hHM (sequence n).ε
        (sequence n).hε α) :
    ∀ e y, limitV (costaRescaledAnnulusArticleAction e y) =
      costaArticleCharacter e * limitV y := by
  have hboundEvent : ∀ᶠ n in atTop, (sequence n).ε < D.epsilon := by
    have hmem : (0 : ℝ) ∈ Set.Iio D.epsilon := D.epsilon_pos
    have h := hε.eventually (isOpen_Iio.mem_nhds hmem)
    simpa only [Set.mem_Iio] using h
  let N : ℕ := (eventually_atTop.1 hboundEvent).choose
  have hN (n : ℕ) (hn : N ≤ n) : (sequence n).ε < D.epsilon :=
    (eventually_atTop.1 hboundEvent).choose_spec n hn
  have hφtop : Tendsto φ atTop atTop := hφ.tendsto_atTop
  have htail : ∀ᶠ n in atTop, N ≤ φ n :=
    hφtop.eventually (eventually_ge_atTop N)
  let k : ℕ := (eventually_atTop.1 htail).choose
  have hk (n : ℕ) (hn : k ≤ n) : N ≤ φ n :=
    (eventually_atTop.1 htail).choose_spec n hn
  let shift : ℕ → ℕ := fun n => n + k
  have hshift : Tendsto shift atTop atTop := tendsto_add_atTop_nat k
  let tail : ℕ → CostaRescaledHessianDatum hHM α D.epsilon := fun n =>
    costaRescaledDatumWithBound hHM α (sequence (φ (shift n)))
      (hN (φ (shift n)) (hk (shift n) (by simp [shift])))
  have hlimVshift : Tendsto (fun n => Fv (φ (shift n))) atTop
      (𝓝 limitV) := hlimV.comp hshift
  have hactualVshift : ∀ᶠ n in atTop, ∀ y,
      Fv (φ (shift n)) y = costaRescaledValueFieldFamily hHM a b α εcap
        (sequence (φ (shift n))) y := hshift.eventually hactualV
  have hEq : (fun n => D.value (tail n)) =ᶠ[atTop]
      fun n => Fv (φ (shift n)) := by
    filter_upwards [hactualVshift] with n hn
    ext y
    calc
      D.value (tail n) y = costaRescaledValueFieldFamily hHM a b α
          D.epsilon (tail n) y := D.value_eq (tail n) y
      _ = costaRescaledValueFieldFamily hHM a b α εcap
          (sequence (φ (shift n))) y := by rfl
      _ = Fv (φ (shift n)) y := (hn y).symm
  have hlimTail : Tendsto (fun n => D.value (tail n)) atTop
      (𝓝 limitV) := hlimVshift.congr' hEq.symm
  have hequivTail : ∀ n, (tail n).u ∈
      costaPhysicalHoleArticleWeightedSource hHM (tail n).ε
        (tail n).hε α := fun n => hequiv (φ (shift n))
  have hmoving : ∀ n x, a ≤ ‖x‖ → ‖x‖ ≤ b →
      omega + ((tail n).ε / Real.pi) • x ∈
        costaPhysicalHoleInteriorLift (tail n).ε := by
    intro n x hxlo hxhi
    exact D.inside (tail n).ε (tail n).hε (tail n).hε₀ x hxlo hxhi
  have hlocal := costaPhysicalHoleRescaledLimit_article_action_on_annulus
    hHM a b α D.epsilon tail D.value D.value_eq limitV hlimTail
    hequivTail hmoving
  intro e y
  let A := costaPhysicalHolePlaneIsometry e
  let yA : CostaRescaledAnnulus a b := costaRescaledAnnulusArticleAction e y
  have h := hlocal e y.val y.property.1 y.property.2
  change limitV yA = costaArticleCharacter e * limitV y
  simpa [yA, costaRescaledAnnulusArticleAction, A] using h

/-- Compatible annular limits inherit the article action on the entire
exterior. This gluing lemma does not identify the limiting boundary trace. -/
theorem costaRescaledCompatibleAnnularValues_exterior_article_action
    (L : ∀ i, CostaRescaledAnnulus
      (costaRescaledExteriorAnnulusInner i)
      (costaRescaledExteriorAnnulusOuter i) →ᵇ ℝ)
    (hcompat : ∀ i j (hij : i ≤ j) y,
      L i y = L j (costaRescaledAnnulusInclusion
        (costaRescaledExteriorAnnulusInner_antitone hij)
        (costaRescaledExteriorAnnulusOuter_monotone hij) y))
    (hlocal : ∀ i e y,
      L i (costaRescaledAnnulusArticleAction e y) =
        costaArticleCharacter e * L i y) :
    ∀ e z, costaRescaledExteriorLimitValue L
      ⟨costaPhysicalHolePlaneIsometry e z.1, by
        rw [(costaPhysicalHolePlaneIsometry e).norm_map]
        exact z.2⟩ = costaArticleCharacter e *
          costaRescaledExteriorLimitValue L z := by
  intro e z
  let i := costaRescaledExteriorAnnulusIndex z
  have hi := costaRescaledExteriorAnnulusIndex_bounds z
  let zA : CostaRescaledExteriorPoint :=
    ⟨costaPhysicalHolePlaneIsometry e z.1, by
      rw [(costaPhysicalHolePlaneIsometry e).norm_map]
      exact z.2⟩
  have hiA : costaRescaledExteriorAnnulusInner i < ‖zA.1‖ ∧
      ‖zA.1‖ < costaRescaledExteriorAnnulusOuter i := by
    simpa [zA] using hi
  let y : CostaRescaledAnnulus
      (costaRescaledExteriorAnnulusInner i)
      (costaRescaledExteriorAnnulusOuter i) :=
    ⟨z.1, ⟨le_of_lt hi.1, le_of_lt hi.2⟩⟩
  calc
    costaRescaledExteriorLimitValue L zA =
        L i ⟨zA.1, ⟨le_of_lt hiA.1, le_of_lt hiA.2⟩⟩ :=
      costaRescaledExteriorLimitValue_eq_on_annulus L hcompat zA i hiA
    _ = costaArticleCharacter e * L i y := by
      simpa [y, costaRescaledAnnulusArticleAction] using hlocal i e y
    _ = costaArticleCharacter e * costaRescaledExteriorLimitValue L z := by
      rw [(costaRescaledExteriorLimitValue_eq_on_annulus L hcompat z i hi).symm]

/-- The Costa diagonal's glued exterior value inherits the article symmetry
from actual equivariant weighted sources on each annulus. -/
theorem costaPhysicalHoleRescaledExteriorLimit_article_action_of_diagonal
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (α : ℝ≥0)
    (hαpos : 0 < (α : ℝ)) (εcap : ℝ)
    (sequence : ℕ → CostaRescaledHessianDatum hHM α εcap)
    (hε : Tendsto (fun n => (sequence n).ε) atTop (𝓝 0))
    (φ : ℕ → ℕ) (hφ : StrictMono φ)
    (Fv : ∀ i, ℕ → CostaRescaledAnnulus
      (costaRescaledExteriorAnnulusInner i)
      (costaRescaledExteriorAnnulusOuter i) →ᵇ ℝ)
    (Lv : ∀ i, CostaRescaledAnnulus
      (costaRescaledExteriorAnnulusInner i)
      (costaRescaledExteriorAnnulusOuter i) →ᵇ ℝ)
    (hlimV : ∀ i, Tendsto (fun n => Fv i (φ n)) atTop (𝓝 (Lv i)))
    (hactualV : ∀ i, ∀ᶠ n in atTop, ∀ y,
      Fv i (φ n) y = costaRescaledValueFieldFamily hHM
        (costaRescaledExteriorAnnulusInner i)
        (costaRescaledExteriorAnnulusOuter i) α εcap (sequence (φ n)) y)
    (hcompatV : ∀ i j (hij : i ≤ j) y,
      Lv i y = Lv j (costaRescaledAnnulusInclusion
        (costaRescaledExteriorAnnulusInner_antitone hij)
        (costaRescaledExteriorAnnulusOuter_monotone hij) y))
    (hequiv : ∀ n, (sequence n).u ∈
      costaPhysicalHoleArticleWeightedSource hHM (sequence n).ε
        (sequence n).hε α) :
    ∀ e z, costaRescaledExteriorLimitValue Lv
      ⟨costaPhysicalHolePlaneIsometry e z.1, by
        rw [(costaPhysicalHolePlaneIsometry e).norm_map]
        exact z.2⟩ = costaArticleCharacter e *
          costaRescaledExteriorLimitValue Lv z := by
  let D : ∀ i, CostaRescaledAnnularJetCompactness hHM
      (costaRescaledExteriorAnnulusInner i)
      (costaRescaledExteriorAnnulusOuter i) α :=
    fun i => Classical.choice
      (costaPhysicalHoleRescaledAnnularJetCompactness_exists hHM
        (costaRescaledExteriorAnnulusInner i)
        (costaRescaledExteriorAnnulusOuter i)
        (costaRescaledExteriorAnnulusInner_gt_one i)
        (costaRescaledExteriorAnnulusInner_le_outer i) α hαpos)
  apply costaRescaledCompatibleAnnularValues_exterior_article_action Lv hcompatV
  intro i e y
  exact costaRescaledAnnularLimit_article_action_of_diagonal
    hHM (costaRescaledExteriorAnnulusInner i)
    (costaRescaledExteriorAnnulusOuter i)
    α (D i) εcap sequence hε
    φ hφ (Fv i) (Lv i) (hlimV i) (hactualV i) hequiv e y

end SteklovLean.Costa
