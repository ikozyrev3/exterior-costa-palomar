module

public import SteklovLean.Costa.Palomar.TheoremA

/-! The proof of the target of `Challenge`. The definitions are in `Definitions`, with the text of `Challenge`. -/

@[expose] public section
noncomputable section
namespace CostaChallenge

/-- The target. -/
theorem theorem_A : CostaTheoremA := SteklovLean.Costa.costaTheoremA_palomar

end CostaChallenge
