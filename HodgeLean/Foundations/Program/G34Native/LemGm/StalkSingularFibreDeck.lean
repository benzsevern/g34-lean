module

public import HodgeLean.Foundations.Program.G34Native.LemGm.StalkSingularDeckEnd
public import HodgeLean.Foundations.Library.SheafLocalSystem.FibreDeckIdentityProof
import HodgeLean.Foundations.Program.G34Native.LemGm.ActualDeckEndStalk

@[expose] public section

/-!
# g3b1b's fibre identity at the hinge (`StalkSingularDeckEnd.ActualFibreDeckIdentityAt`)

PAPER: weil-qsqrt3-v1.5.tex §8.1, lem:gm l.466-473 (the stalk of `R¹a_*K` at `b` is `H¹(C_b; K)` with `G` acting
through the deck maps; proof l.472, Leray `R¹a_*K = R¹π̄_*(p_*K)`).
`ActualFibreDeckIdentityAt b g` for every `b` and `g`.

`actualFibreDeckIdentityAt b g` is the generic `FibreDeckIdentityProof.fibreDeckIdentity` at the hinge
`a : 𝒞 → B` (`actualCompactFamily`, proper and separated), the deck homeomorphism `compactDeckIso g⁻¹` over `a`, the
point `b`, coefficients `ℚ` and degree `1`. With it, `StalkSingularDeckEnd.actualFibreClassDeck_of_deckEnd` and
`StalkSingularDeckEnd.isotypicR1_fibreIdentification_of_deckEnd` need only unit G3b-B (`ActualDeckEndStalkAt`).
-/

noncomputable section

open CategoryTheory TopologicalSpace HodgeLean.Foundations.Program
open HodgeLean.Foundations.Library.SheafLocalSystem

namespace HodgeLean.Foundations.Program.G34Native.LemGm

namespace StalkSingularFibreDeck

open StalkSingularDeckEnd

/-- **g3b1b's fibre identity at the hinge, for every `b` and `g`**: `FibreDeckIdentity` for the deck homeomorphism
`compactDeckIso g⁻¹` of `𝒞` over `a`, at `b`, in degree `1`, with coefficients `ℚ`. Source: The Stacks Project
(2026 online edition), Tag 015M (the comparison of a composite of derived functors; citation not checked against
the text) and Tag 09V5 (proper base change; checked against source in F1's port), through
`FibreDeckIdentityProof.fibreDeckIdentity`. -/
theorem actualFibreDeckIdentityAt (b : boundary_punctured 17) (g : PrintedReflectionGroup) :
    ActualFibreDeckIdentityAt b g :=
  FibreDeckIdentityProof.fibreDeckIdentity (compactDeckIso g⁻¹) (compactDeckIso_hom_comp g⁻¹) b
    actualCompactFamily.isProperMap actualCompactFamily.isSeparatedMap (AddCommGrpCat.of ℚ) (compactDeck_hacyc g⁻¹)
    (compactDeck_hacycy g⁻¹ b) 1

/-- Deck equivariance of the fibre class comparison at every point of the printed compact family.
Source: G34 v1.5 (`weil-qsqrt3-v1.5.tex`), §8.1, Lemma 8.1 `lem:gm` and its proof, l.466–473
(checked against source, for the deck action and the Leray identification). The Lean comparison uses
`ActualDeckEndStalk.actualFibreClassDeck_of_fibreDeckIdentity` and `actualFibreDeckIdentityAt`. -/
theorem actualFibreClassDeck : ActualFibreClassDeck :=
  ActualDeckEndStalk.actualFibreClassDeck_of_fibreDeckIdentity actualFibreDeckIdentityAt

end StalkSingularFibreDeck

end HodgeLean.Foundations.Program.G34Native.LemGm

#print axioms HodgeLean.Foundations.Program.G34Native.LemGm.StalkSingularFibreDeck.actualFibreClassDeck
