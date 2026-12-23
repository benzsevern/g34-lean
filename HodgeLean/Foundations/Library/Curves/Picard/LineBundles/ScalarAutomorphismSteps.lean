module

public import HodgeLean.Foundations.Library.Curves.Picard.LineBundles.ScalarAutomorphismStepsProofs

/-! # Scalar automorphisms of invertible lines

An automorphism of an invertible line determines a unit automorphism. On a complex
point, the induced action is detected by evaluation of its scalar. -/

@[expose] public noncomputable section

open AlgebraicGeometry AlgebraicGeometry.ComplexPoint CategoryTheory

namespace HodgeLean.Foundations.Curves.Picard.LineBundles

/-- An automorphism of the actual invertible line is the action of a unique unit automorphism.
Source: Birkenhake–Lange, *Complex Abelian Varieties*, 2nd ed. (2004), Lemma 4.6.3 (checked against source), for
scalar uniqueness on the abelian fibre; `scalarActionIso` and `Line.contraction` for the general statement. -/
theorem existsUnique_scalarActionIso {Y : Scheme} (L : Line Y)
    (e : L.module ≅ L.module) :
    ∃! a : unit Y ≅ unit Y, e = scalarActionIso L.module a :=
  ScalarAutomorphismStepsProofs.existsUnique_scalarActionIso_aux L e

/-- The line action pulled back to a complex point is the identity exactly when its
regular scalar evaluates to one.
Source: Birkenhake–Lange, *Complex Abelian Varieties*, 2nd ed. (2004), Lemma 4.6.3 (checked against source), for
normalization on fibres; `scalarActionIso_pullback` and `frameScalar` for the general statement. -/
theorem pullback_scalarActionIso_eq_refl_iff_evaluate
    {T : Over (Spec ↧ℂ)} (L : Line T.left) (a : unit T.left ≅ unit T.left)
    (x : ComplexPoint T) :
    (Scheme.Modules.pullback x.left).mapIso (scalarActionIso L.module a) =
      Iso.refl _ ↔
      Point.evaluate ⊤ (frameScalar a ⊤ : Γ(T.left, ⊤)) x = 1 :=
  ScalarAutomorphismStepsProofs.pullback_scalarActionIso_eq_refl_iff_evaluate_aux L a x

#print axioms existsUnique_scalarActionIso
#print axioms pullback_scalarActionIso_eq_refl_iff_evaluate

end HodgeLean.Foundations.Curves.Picard.LineBundles
