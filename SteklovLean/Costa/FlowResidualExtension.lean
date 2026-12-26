module

public import SteklovLean.Costa.ArticleMeridianNonlinear
public import SteklovLean.Costa.FlowSignedResidual

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open Filter Metric Set Topology
open scoped NNReal
set_option synthInstance.maxHeartbeats 180000
set_option maxHeartbeats 1200000

/-- A local estimate centered also at missing points gives a continuous
extension. Its constant and radius may depend on the center. -/
theorem extend_local_power {E : Type} [MetricSpace E] {S : Set E}
    (hs : Dense S) (f : C(S,ℝ)) (α : ℝ) (ha : 0 < α)
    (h : ∀ p ∉ S, ∃ r > 0, ∃ C : ℝ, ∀ x y : S, x.val ∈ ball p r → y.val ∈ ball p r →
      ‖f x - f y‖ ≤ C * dist x.val y.val ^ α) :
    ∃ F : C(E,ℝ), ∀ x : S, F x.val = f x := by
  let i : S → E := Subtype.val
  have hi : IsDenseInducing i := hs.isDenseInducing_val
  refine ⟨⟨hi.extend f,hi.continuous_extend_of_cauchy ?_⟩,hi.extend_eq f.continuous⟩
  intro p
  by_cases hp : p ∈ S
  · have he : comap i (𝓝 p) = 𝓝 (⟨p,hp⟩ : S) := (hi.nhds_eq_comap ⟨p,hp⟩).symm
    rw [he]
    exact (f.continuous.continuousAt (x := ⟨p,hp⟩)).tendsto.cauchy_map
  obtain ⟨r,hr,C,hC⟩ := h p hp
  let l := comap i (𝓝 p)
  have ht : Tendsto i l (𝓝 p) := tendsto_comap
  have hx : Tendsto (fun a : S × S => i a.1) (l ×ˢ l) (𝓝 p) := ht.comp tendsto_fst
  have hy : Tendsto (fun a : S × S => i a.2) (l ×ˢ l) (𝓝 p) := ht.comp tendsto_snd
  have hd := ((hx.dist hy).rpow_const (Or.inr ha.le)).const_mul C
  rw [dist_self,Real.zero_rpow ha.ne',mul_zero] at hd
  refine cauchy_map_iff.mpr ⟨hi.comap_nhds_neBot p,tendsto_uniformity_iff_dist_tendsto_zero.mpr ?_⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hd
    (Eventually.of_forall fun _ => dist_nonneg) ?_
  filter_upwards [hx.eventually (ball_mem_nhds p hr),hy.eventually (ball_mem_nhds p hr)]
    with a h1 h2
  rw [dist_eq_norm]
  exact hC _ _ h1 h2

variable (H : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε) (α : ℝ≥0)
local notation "Ω" => CostaPhysicalHoleCarrier ε

def costaCarrierRegularSet (s : ℝ) : Set (CostaPhysicalHoleCarrier s) :=
  {x | x.val ∈ costaRegularTorusDomain}

include hε in
theorem costaCarrierRegularSet_dense (hr : ε < costaBoundaryNormalRadius H) :
    Dense (costaCarrierRegularSet ε) := by
  intro q
  rw [closure_subtype]
  have he : Subtype.val '' costaCarrierRegularSet ε =
      costaPhysicalHoleDomain ε ∩ costaRegularTorusDomain := by
    ext x
    exact ⟨fun ⟨y,hy,hxy⟩ => hxy ▸ ⟨y.property,hy⟩, fun h => ⟨⟨x,h.1⟩,h.2,rfl⟩⟩
  rw [he]
  have hm : q.val ∈ closure (interior (costaPhysicalHoleDomain ε)) := by
    rw [costaPhysicalHoleDomain_closure_interior H ε hε hr]
    exact q.property
  refine closure_minimal ?_ isClosed_closure hm
  intro x hx
  exact closure_mono (Set.inter_subset_inter interior_subset (Set.Subset.refl _)) (isOpen_interior.inter_closure
    (show x ∈ interior (costaPhysicalHoleDomain ε) ∩ closure costaRegularTorusDomain from
      ⟨hx,dense_costaRegularTorusDomain x⟩))

open CostaChallenge
variable (D : CostaBackground) (ha : costaChallengeIsArticleBackground D)
local notation "X" => CostaPhysicalHoleWeightedSource H ε hε α
local notation "S" => costaCarrierRegularSet ε
local notation "w" => costaPhysicalHoleWeight H ε

include ha in
theorem costaRegularCarrierResidual_extend (hr : ε < costaBoundaryNormalRadius H)
    (hp : 0 < α) (u : X)
    (h : ∀ p ∉ S, ∃ r > 0, ∃ C : ℝ, ∀ x y : S, x.val ∈ ball p r → y.val ∈ ball p r →
      ‖costaRegularCarrierResidual D H ε hε α u x - costaRegularCarrierResidual D H ε hε α u y‖ ≤
        C * dist x.val y.val ^ (α : ℝ)) :
    ∃ R : C(Ω,ℝ), (∀ x : S, R x.val = costaRegularCarrierResidual D H ε hε α u x) ∧
      (∀ z : costaPhysicalHoleInteriorLift ε, z.val ∈ costaRegularParameters →
        R (costaPhysicalHoleInteriorReading ε z) = costaSourceResidual H ε hε α D u z) := by
  obtain ⟨R,hR⟩ := extend_local_power (costaCarrierRegularSet_dense H ε hε hr)
    ⟨_,costaRegularCarrierResidual_continuous D ha H ε hε α u⟩ α hp h
  refine ⟨R,hR,?_⟩
  intro z hz
  exact (hR ⟨_,(mem_costaRegularTorusDomain z.val).mpr hz⟩).trans
    (costaRegularCarrierResidual_lift D H ε hε α u z hz)

theorem pass_ball {E : Type} [MetricSpace E] {s : Set E} (hs : Dense s)
    (p : E) (r : ℝ) (F : E → ℝ) (hf : Continuous F) (B A α : ℝ) (ha : 0 ≤ α)
    (h : ∀ x y : s, x.val ∈ ball p r → y.val ∈ ball p r →
      B * ‖F x.val - F y.val‖ ≤ A * dist x.val y.val ^ α) :
    ∀ x ∈ ball p r, ∀ y ∈ ball p r, B * ‖F x - F y‖ ≤ A * dist x y ^ α := by
  intro x hx y hy
  have hpair : (x,y) ∈ closure ((ball p r ∩ s) ×ˢ (ball p r ∩ s)) := by
    rw [closure_prod_eq]
    exact ⟨isOpen_ball.inter_closure ⟨hx,hs x⟩,isOpen_ball.inter_closure ⟨hy,hs y⟩⟩
  let T := {a : E × E | B * ‖F a.1 - F a.2‖ ≤ A * dist a.1 a.2 ^ α}
  have hc : IsClosed T := isClosed_le
    (continuous_const.mul ((hf.comp continuous_fst).sub (hf.comp continuous_snd)).norm)
    (continuous_const.mul (continuous_fst.dist continuous_snd |>.rpow_const (fun _ => Or.inr ha)))
  apply closure_minimal _ hc hpair
  exact fun a h' => h ⟨_,h'.1.2⟩ ⟨_,h'.2.2⟩ h'.1.1 h'.2.1


/-- Only regular arguments are needed for the weighted estimates. Ball
centers may be punctures and no loss in the bound occurs on extension. -/
def CostaRegularResidualBound (f : S → ℝ) (A : ℝ) : Prop :=
  (∀ x : S, w x.val * ‖f x‖ ≤ A) ∧
  ∀ p : Ω, ∀ x y : S, x.val ∈ ball p (w p / (8 * Real.pi)) →
    y.val ∈ ball p (w p / (8 * Real.pi)) →
    w p ^ (1 + (α : ℝ)) * ‖f x - f y‖ ≤ A * dist x.val y.val ^ (α : ℝ)

variable (t : CostaSmallParameter (costaUniformSequenceCutoff H))

theorem costaRegularResidualBound_transfer (hr : t.val < costaBoundaryNormalRadius H)
    (F : C(CostaPhysicalHoleCarrier t.val,ℝ)) (A : ℝ)
    (h : CostaRegularResidualBound H t.val α (fun x => F x.val) A) :
    CostaArticleLocalResidualBound H α t F A := by
  have hd := costaCarrierRegularSet_dense H t.val t.property.1 hr
  constructor
  · intro x
    have hc := isClosed_le ((costaPhysicalHoleWeight H t.val).continuous.mul F.continuous.norm)
      (continuous_const (y := A))
    exact closure_minimal (fun y hy => h.1 ⟨y,hy⟩) hc (hd x)
  · intro p
    exact pass_ball hd p _ F F.continuous _ A α α.coe_nonneg (h.2 p)

include ha in
theorem costaResidual_extend_of_regular_bound (hr : ε < costaBoundaryNormalRadius H)
    (hp : 0 < α) (u : X) (A : ℝ)
    (h : CostaRegularResidualBound H ε α (costaRegularCarrierResidual D H ε hε α u) A) :
    ∃ R : C(Ω,ℝ), ∀ x : S, R x.val = costaRegularCarrierResidual D H ε hε α u x := by
  have he : ∀ p ∉ S, ∃ r > 0, ∃ C : ℝ, ∀ x y : S, x.val ∈ ball p r → y.val ∈ ball p r →
      ‖costaRegularCarrierResidual D H ε hε α u x - costaRegularCarrierResidual D H ε hε α u y‖ ≤
        C * dist x.val y.val ^ (α : ℝ) := by
    intro p _
    have hw := costaPhysicalHoleWeight_pos H ε hε p
    refine ⟨w p / (8 * Real.pi),by positivity,A / w p ^ (1 + (α : ℝ)),?_⟩
    intro x y hx hy
    rw [div_mul_eq_mul_div, le_div_iff₀ (Real.rpow_pos_of_pos hw _),mul_comm]
    exact h.2 p x y hx hy
  obtain ⟨R,hR,_⟩ := costaRegularCarrierResidual_extend H ε hε α D ha hr hp u he
  exact ⟨R,hR⟩

attribute [local instance] boundaryHessianCovectorNormedAddCommGroup boundaryHessianCovectorNormedSpace
  boundaryHessianTensorNormedAddCommGroup boundaryHessianTensorNormedSpace
  weightedRobinSourceNormedAddCommGroup weightedRobinSourceNormedSpace
local notation "Y" => CostaUniformSequenceSource H α t
local notation "N" => costaArticleXSize H α t

include ha in
theorem costaResidual_contraction_data (he : costaChallengeEquivariantExtension D)
    (hr : t.val < costaBoundaryNormalRadius H) (hp : 0 < α)
    (M c : ℝ) (hc : 0 < c)
    (h : ∀ u v : Y, N u ≤ c → N v ≤ c →
      CostaRegularResidualBound H t.val α (fun x => costaRegularCarrierResidual D H t.val t.property.1 α u.val x - costaRegularCarrierResidual D H t.val t.property.1 α v.val x)
        (M * (N u + N v) * N (u-v))) :
    ∃ R : Y → C(CostaPhysicalHoleCarrier t.val,ℝ),
      (∀ u, N u ≤ c → ∀ x : costaCarrierRegularSet t.val, R u x.val = costaRegularCarrierResidual D H t.val t.property.1 α u.val x) ∧
      R 0 = 0 ∧
      (∀ u, N u ≤ c → ∀ a x, R u (costaPhysicalHoleAction t.val a x) =
        costaArticleCharacter a * R u x) ∧
      (∀ u v, N u ≤ c → N v ≤ c → CostaArticleLocalResidualBound H α t (R u - R v)
        (M * (N u + N v) * N (u-v))) := by
  classical
  have hz : N 0 ≤ c := by
    have hb := (costaPhysicalHoleWeightedArticleSize_comparison H t.val t.property.1 α 0).2
    have e := congrArg (fun r : ℝ => 4*r) (norm_zero (E := Y))
    exact hb.trans ((e.trans (mul_zero _)).le.trans hc.le)
  have gz (x : costaCarrierRegularSet t.val) : costaRegularCarrierResidual D H t.val t.property.1 α (0 : Y).val x = 0 :=
    costaRegularCarrierResidual_zero D H t.val t.property.1 α x
  have ext (u : Y) : ∃ F : C(CostaPhysicalHoleCarrier t.val,ℝ),
      N u ≤ c → ∀ x : costaCarrierRegularSet t.val, F x.val = costaRegularCarrierResidual D H t.val t.property.1 α u.val x := by
    by_cases hu : N u ≤ c
    · have hb := h u 0 hu hz
      simp only [gz,sub_zero] at hb
      obtain ⟨F,hF⟩ := costaResidual_extend_of_regular_bound H t.val t.property.1 α D ha hr hp u.val _ hb
      exact ⟨F,fun _ => hF⟩
    · exact ⟨0,fun h' => (hu h').elim⟩
  choose R hR using ext
  refine ⟨R,hR,?_,?_,?_⟩
  · ext x
    have hd := costaCarrierRegularSet_dense H t.val t.property.1 hr
    exact closure_minimal (fun y hy => (hR 0 hz ⟨y,hy⟩).trans (gz ⟨y,hy⟩))
      (isClosed_eq (R 0).continuous (continuous_const (y := (0:ℝ)))) (hd x)
  · intro u hu a x
    apply costaSourceResidual_extension_signed D ha he a H t.val t.property.1 α hr u.val u.property (R u) _ x
    intro z hreg
    exact (hR u hu ⟨_,(mem_costaRegularTorusDomain z.val).mpr hreg⟩).trans
      (costaRegularCarrierResidual_lift D H t.val t.property.1 α u.val z hreg)
  · intro u v hu hv
    apply costaRegularResidualBound_transfer H α t hr
    simp only [ContinuousMap.sub_apply,hR u hu,hR v hv]
    exact h u v hu hv

end SteklovLean.Costa
