module

public import HodgeLean.Foundations.Library.Families.ThetaAmpleDegreeOneDefs
public import HodgeLean.Foundations.Library.Families.RelativeSymmetricLineTorsion

/-! # Scalars of inversion on a flat line -/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory
open HodgeLean.Foundations.Curves.Picard.LineBundles
open HodgeLean.Foundations.Library.Families.RelativeSymmetricLineTorsion (fixedLineAction)

namespace HodgeLean.Foundations.Library.Families.SymmetricFlatLine

/-- In coordinates at a half-period, move the input to the negative lift by the
period `-l`, then apply the inversion coordinate multiplier `a`.
Source: Birkenhake–Lange, *Complex Abelian Varieties*, 2nd ed. (2004), Lemma 4.6.3 and
Proposition 4.7.2 (checked against source). -/
def inversionHalfPeriodMultiplier {Λ : Type*} [AddCommGroup Λ]
    (χ : AddChar Λ ℂ) (a : ℂ) (l : Λ) : ℂ :=
  a * χ (-l)

example {Λ : Type*} [AddCommGroup Λ] (χ : AddChar Λ ℂ) :
    inversionHalfPeriodMultiplier χ 1 0 = 1 := by
  rw [inversionHalfPeriodMultiplier, neg_zero, AddChar.map_zero_eq_one, one_mul]

/-- The automorphism of the pulled-back line over a fixed complex point has
scalar `c` in a fibre frame. The scalar is read on the frame vector.
Source: Birkenhake–Lange, *Complex Abelian Varieties*, 2nd ed. (2004), Lemma 4.6.3
(checked against source). -/
def fixedLineActionHasScalar {Y : Scheme} (L : Line Y) (i : Y ⟶ Y)
    (p : Spec (CommRingCat.of ℂ) ⟶ Y) (hp : p ≫ i = p)
    (ιL : (Scheme.Modules.pullback i).obj L.module ≅ L.module) (c : ℂ) : Prop :=
  ∃ e : (L.pullback p).module ≅ unit (Spec (CommRingCat.of ℂ)),
    (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom
      (frameScalar (e.symm ≪≫ fixedLineAction L i p hp ιL ≪≫ e) ⊤ : Γ(Spec (CommRingCat.of ℂ), ⊤)) = c

example {Y : Scheme} (L : Line Y) (i : Y ⟶ Y)
    (p : Spec (CommRingCat.of ℂ) ⟶ Y) (hp : p ≫ i = p)
    (ιL : (Scheme.Modules.pullback i).obj L.module ≅ L.module)
    (e : (L.pullback p).module ≅ unit (Spec (CommRingCat.of ℂ))) :
    fixedLineActionHasScalar L i p hp ιL
      ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom
        (frameScalar (e.symm ≪≫ fixedLineAction L i p hp ιL ≪≫ e) ⊤ : Γ(Spec (CommRingCat.of ℂ), ⊤))) :=
  ⟨e, rfl⟩

#print axioms inversionHalfPeriodMultiplier
#print axioms fixedLineActionHasScalar

end HodgeLean.Foundations.Library.Families.SymmetricFlatLine
