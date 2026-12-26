module

public import Mathlib.Topology.Sequences

@[expose] public section

/-! A countable diagonal compactness lemma for annular blow-up fields.

Each annulus in an exhaustion has its own compact family and its own scale
threshold. The original sequence therefore need only lie in each compact
family eventually. Replacing its finite coordinatewise prefixes lets product
compactness produce one subsequence, while eventual equality transfers the
coordinate limits back to the original sequence. -/

noncomputable section

namespace SteklovLean.Costa

open Filter Topology

/-- Coordinatewise eventual compact containment suffices for a single
subsequence converging in every coordinate of a countable product. The
subsequence converges for the original sequence, not just for its finite-prefix
modification. -/
theorem exists_subseq_tendsto_pi_of_eventually_mem
    {ι : Type*} [Countable ι]
    {β : ι → Type*} [∀ i, TopologicalSpace (β i)]
    [∀ i, FirstCountableTopology (β i)]
    (K : ∀ i, Set (β i)) (hK : ∀ i, IsCompact (K i))
    (x : ℕ → ∀ i, β i)
    (hx : ∀ i, ∀ᶠ n in atTop, x n i ∈ K i) :
    ∃ y : ∀ i, β i, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ i, Tendsto (fun n => x (φ n) i) atTop (𝓝 (y i)) := by
  let N : ι → ℕ := fun i => (eventually_atTop.1 (hx i)).choose
  have hN (i : ι) : ∀ n, N i ≤ n → x n i ∈ K i :=
    (eventually_atTop.1 (hx i)).choose_spec
  let z : ℕ → ∀ i, β i :=
    fun n i => if hn : N i ≤ n then x n i else x (N i) i
  have hz (n : ℕ) (i : ι) : z n i ∈ K i := by
    dsimp [z]
    split_ifs with hn
    · exact hN i n hn
    · exact hN i (N i) le_rfl
  let P : Set (∀ i, β i) := Set.pi Set.univ K
  have hP : IsCompact P := isCompact_univ_pi hK
  have hzP (n : ℕ) : z n ∈ P := by
    intro i _
    exact hz n i
  obtain ⟨y, _, φ, hφ, hlim⟩ := hP.tendsto_subseq hzP
  refine ⟨y, φ, hφ, ?_⟩
  intro i
  have hφtop : Tendsto φ atTop atTop := hφ.tendsto_atTop
  have hevent : ∀ᶠ n in atTop, N i ≤ φ n :=
    hφtop.eventually (eventually_ge_atTop (N i))
  have heq : (fun n => z (φ n) i) =ᶠ[atTop] fun n => x (φ n) i := by
    filter_upwards [hevent] with n hn
    simp [z, hn]
  exact ((continuous_apply i).continuousAt.tendsto.comp hlim).congr' heq

/-- Countably many eventual requirements can be met along one strictly
increasing sequence of indices. This is useful when the geometric scale
threshold and a fixed-coordinate convergence threshold both depend on the
boundary radius being selected. -/
theorem exists_strictMono_subseq_forall_eventually
    {P : ℕ → ℕ → Prop} (hP : ∀ i, ∀ᶠ n in atTop, P i n) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∀ i, P i (ψ i) := by
  let N : ℕ → ℕ := fun i => (eventually_atTop.1 (hP i)).choose
  have hN (i n : ℕ) (hin : N i ≤ n) : P i n :=
    (eventually_atTop.1 (hP i)).choose_spec n hin
  let ψ : ℕ → ℕ := Nat.rec (N 0)
    (fun i prev => max (N (i + 1)) (prev + 1))
  have hNle (i : ℕ) : N i ≤ ψ i := by
    induction i with
    | zero => simp [ψ]
    | succ i _ =>
        dsimp [ψ]
        exact le_max_left _ _
  have hstep (i : ℕ) : ψ i < ψ (i + 1) := by
    dsimp [ψ]
    exact lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_max_right _ _)
  refine ⟨ψ, strictMono_nat_of_lt_succ hstep, ?_⟩
  intro i
  exact hN i (ψ i) (hNle i)

end SteklovLean.Costa
