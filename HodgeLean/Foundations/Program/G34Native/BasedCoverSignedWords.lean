module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.BasedCoverSignedWordsProofs

@[expose] public section

open Set Topology

namespace HodgeLean.Foundations.Program.G34Native

/-! Implication from a based word identity and generator labels to a deck label
on the sheet reached by lifting the stem. -/

/-- Evaluate a loop after rebasing along the lift from the labelled sheet.
Source: Mathlib's `monodromy_trans_apply`, `monodromy_toPermFiber`, and
`fundamentalGroupToMulOpposite_apply_eq_iff`. -/
theorem based_cover_monodromy_signed_word {U X G ι : Type*}
    [TopologicalSpace U] [TopologicalSpace X] [Group G] [MulAction G U]
    {p : U → X} (cover : IsQuotientCoveringMap p G)
    {y z : X} (x : p ⁻¹' {y}) (stem : Path.Homotopic.Quotient y z)
    (basis : ι → FundamentalGroup X y) (labels : ι → G)
    (word : List (ι × Bool)) (target : FundamentalGroup X z)
    (hlabels : ∀ i, cover.fundamentalGroupToMulOpposite x (basis i) = MulOpposite.op (labels i))
    (hword : FundamentalGroup.fromPath ((stem.trans target.asHom).trans stem.symm) =
      BasedCoverSignedWords.eval basis word) :
    (cover.fundamentalGroupToMulOpposite (cover.isCoveringMap.monodromy stem x) target).unop =
      BasedCoverSignedWords.eval labels word.reverse :=
  based_cover_monodromy_signed_word_aux cover x stem basis labels word target hlabels hword

example {U X G ι : Type*} [TopologicalSpace U] [TopologicalSpace X] [Group G] [MulAction G U]
    {p : U → X} (cover : IsQuotientCoveringMap p G)
    {y z : X} (x : p ⁻¹' {y}) (stem : Path.Homotopic.Quotient y z)
    (basis : ι → FundamentalGroup X y) (labels : ι → G)
    (word : List (ι × Bool)) (target : FundamentalGroup X z)
    (hlabels : ∀ i, cover.fundamentalGroupToMulOpposite x (basis i) = MulOpposite.op (labels i))
    (hword : FundamentalGroup.fromPath ((stem.trans target.asHom).trans stem.symm) =
      BasedCoverSignedWords.eval basis word) :
    (cover.fundamentalGroupToMulOpposite (cover.isCoveringMap.monodromy stem x) target).unop =
      BasedCoverSignedWords.eval labels word.reverse :=
  based_cover_monodromy_signed_word cover x stem basis labels word target hlabels hword

end HodgeLean.Foundations.Program.G34Native
