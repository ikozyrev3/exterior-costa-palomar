module

public import SteklovLean.Costa.Statement.ChallengeBridge

@[expose] public section

/-! The standalone background is realized by the actual square-lattice data
and cutoff flow, under the embeddedness premise used for the extension. -/
noncomputable section
namespace SteklovLean.Costa
open Complex
open scoped ContDiff RealInnerProductSpace

/-- Records that every deformation field in the standalone background is
one of the article's actual cutoff choices, evaluated on the canonical Costa
position and normal. This prevents an existence statement from choosing an
unrelated ambient flow. -/
def costaChallengeIsArticleBackground (D : CostaChallenge.CostaBackground) : Prop :=
  D.position = costaChallengePosition ∧
  D.normal = costaTorusGaussNormal ∧
  D.endSign = costaArticleEndLabel ∧
  D.innerCutoff = costaArticleInnerCutoffProfile D.radius ∧
  D.outerCutoff = costaArticleOuterCutoffProfile D.outerRadius ∧
  D.field = costaArticleCutoffField D.radius D.outerRadius D.normalExtension
    costaArticleEndLabel ∧
  D.flow = costaArticleCutoffFlowAmbientMap D.radius D.outerRadius D.radius_pos
    D.radius_gap D.normalExtension D.normalExtension_smooth ∧
  D.theta = fun p ↦ inner ℝ (D.field (D.position p)) (D.normal p)

def costaChallengeEquivariantExtension (D : CostaChallenge.CostaBackground) : Prop :=
  ∀ e : costaArticleSymmetryGroup, ∀ x : CostaAmbient,
    D.normalExtension (e.val x) = costaArticleCharacter e • e.val (D.normalExtension x)


end SteklovLean.Costa


