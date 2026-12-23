module

public import HodgeLean.Foundations.Library.Hilbert.ProjectiveFlatteningRanksStepsProofs

/-! # One-step inputs of the high-rank statements of projective flattening

Implication from an open immersion of bases, a quasi-compact quasi-separated projection and a
quasi-coherent module to invertibility of the degree-zero base change map of the pushforward
(`pushforwardBaseChangeMap_isIso_of_isOpenImmersion`). It is the restriction step that the
bodies of `projectiveFlattening_fibreSectionsEventually_aux` and
`projectiveFlattening_flatTestSectionsEventually_aux` use to pass from an affine open of the
base to the whole base.

Not claimed: base change along a flat morphism that is not an open immersion, or any statement
in positive cohomological degree.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace HodgeLean.Foundations.Library.Hilbert

/-- Pushforward along a quasi-compact quasi-separated morphism commutes with restriction to an
open subscheme of the base, for quasi-coherent modules: the degree-zero base change map along an
open immersion is an isomorphism.
Source: Stacks Project (2026), Lemma 30.5.2 (Tag 02KH), degree zero, applied to the flat
morphism given by an open immersion, citation not checked against the text. -/
theorem pushforwardBaseChangeMap_isIso_of_isOpenImmersion {X Y X' Y' : Scheme.{u}}
    (p : X ⟶ Y) (p' : X' ⟶ Y') (a : X' ⟶ X) (b : Y' ⟶ Y) [IsOpenImmersion b]
    [QuasiCompact p] [QuasiSeparated p] (h : IsPullback a p' p b)
    (M : X.Modules) [M.IsQuasicoherent] :
    IsIso (Scheme.Modules.pushforwardBaseChangeMap p p' a b h.w.symm M) :=
  ProjectiveFlatteningRanksStepsProofs.pushforwardBaseChangeMap_isIso_of_isOpenImmersion_aux
    p p' a b h M

/-- The statement read at the identity of the base. -/
example {X Y : Scheme.{u}} (p : X ⟶ Y) [QuasiCompact p] [QuasiSeparated p]
    (M : X.Modules) [M.IsQuasicoherent] :
    IsIso (Scheme.Modules.pushforwardBaseChangeMap p p (𝟙 X) (𝟙 Y)
      (IsPullback.id_horiz p).w.symm M) :=
  pushforwardBaseChangeMap_isIso_of_isOpenImmersion p p (𝟙 X) (𝟙 Y) (IsPullback.id_horiz p) M

#print axioms pushforwardBaseChangeMap_isIso_of_isOpenImmersion

end HodgeLean.Foundations.Library.Hilbert
