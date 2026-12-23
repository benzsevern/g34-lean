module

public import HodgeLean.Foundations.Library.Families.SymmetricFlatLineInversionProofs

/-! # Inversion in marked flat coordinates

Implication from a normalized inversion and flat cocycle coordinates on a
complex abelian variety. The character criterion uses unitary coordinates. -/

public section

open HodgeLean.Foundations.Library.Families.ComplexRosatiPullbackRatio (anOpen anUnit pbUnit)
open HodgeLean.Foundations.Library.Families.RelativeSymmetricLineTorsion (fixedLineAction)
open AlgebraicGeometry CategoryTheory
open HodgeLean.Foundations.Curves.Picard.LineBundles
open HodgeLean.Foundations.Program
open HodgeLean.Foundations.Library.Families.ThetaAmpleComparison
open scoped CategoryTheory.MonObj

namespace HodgeLean.Foundations.Library.Families.SymmetricFlatLine

/-- S3. The given origin-normalized inversion has a holomorphic multiplier in
the marked flat coordinates. At a half-period its action on the algebraic
fibre has the scalar obtained by moving the input to the negative lift.
Source: Birkenhake–Lange, *Complex Abelian Varieties*, 2nd ed. (2004), Lemma 4.6.3 and
Proposition 4.7.2 (checked against source). -/
theorem exists_inversionMultiplier
    (X : Over (Spec ↧ℂ)) [GrpObj X] [IsCommMonObj X] [IsIntegral X.left]
    [Smooth X.hom] [IsProjective X.hom] (L : Line X.left)
    (ιL : (Scheme.Modules.pullback ι[X].left).obj L.module ≅ L.module)
    (hnormal : ∃ h0 : η[X].left ≫ ι[X].left = η[X].left,
      fixedLineAction L ι[X].left η[X].left h0 ιL = Iso.refl _) :
    let u := markedUniformization X
    ∀ (χ : AddChar (Fin u.rank → ℤ) ℂ)
      (coords : HasCocycleCoordinates X L.module u (fun l _ ↦ χ l)),
      ∃ a : b5_V (Fin u.rank → ℤ) u.filtration → ℂ,
        Differentiable ℂ a ∧ (∀ z, a z ≠ 0) ∧ a 0 = 1 ∧
        (∀ l z, a (z + b5_lattice _ u.filtration l) * χ (-l) = χ l * a z) ∧
        (∀ (W : X.left.Opens) (s : Γ(L.module, W)) (z : b5_V _ u.filtration)
            (hz : z ∈ u.domain 0 (anOpen (ι[X].left ⁻¹ᵁ W)))
            (hneg : -z ∈ u.domain 0 (anOpen W)),
          (coords.sections (anOpen (ι[X].left ⁻¹ᵁ W))
            (anUnit L.module _ (ιL.hom.app _ (pbUnit ι[X] L.module W s)))).val ⟨z, hz⟩ =
            a z * (coords.sections (anOpen W) (anUnit L.module W s)).val ⟨-z, hneg⟩) ∧
        ∀ (l : Fin u.rank → ℤ) (p : ComplexPoint X) (hp : p.left ≫ ι[X].left = p.left),
        p = u.cover ((2 : ℂ)⁻¹ • b5_lattice _ u.filtration l) →
        fixedLineActionHasScalar L ι[X].left p.left hp ιL
          (inversionHalfPeriodMultiplier χ (a ((2 : ℂ)⁻¹ • b5_lattice _ u.filtration l)) l) :=
  exists_inversionMultiplier_aux X L ιL hnormal

/-- S4. The half-period scalar in unitary flat coordinates is the character of
the doubled lift. Triviality of this character is equivalent to the identity
action at every inversion-fixed complex point.
Source: Birkenhake–Lange, *Complex Abelian Varieties*, 2nd ed. (2004), Lemma 4.6.3 and
Proposition 4.7.2 (checked against source). -/
theorem inversionMultiplier_eq_char_and_fixedLineAction_iff
    (X : Over (Spec ↧ℂ)) [GrpObj X] [IsCommMonObj X] [IsIntegral X.left]
    [Smooth X.hom] [IsProjective X.hom] (L : Line X.left)
    (ιL : (Scheme.Modules.pullback ι[X].left).obj L.module ≅ L.module) :
    let u := markedUniformization X
    ∀ χ : AddChar (Fin u.rank → ℤ) ℂ, (∀ l, ‖χ l‖ = 1) →
      ∀ a : b5_V (Fin u.rank → ℤ) u.filtration → ℂ,
      Differentiable ℂ a → a 0 = 1 →
      (∀ l z, a (z + b5_lattice _ u.filtration l) * χ (-l) = χ l * a z) →
      (∀ (l : Fin u.rank → ℤ) (p : ComplexPoint X) (hp : p.left ≫ ι[X].left = p.left),
        p = u.cover ((2 : ℂ)⁻¹ • b5_lattice _ u.filtration l) →
        fixedLineActionHasScalar L ι[X].left p.left hp ιL
          (inversionHalfPeriodMultiplier χ (a ((2 : ℂ)⁻¹ • b5_lattice _ u.filtration l)) l)) →
      (∀ l, inversionHalfPeriodMultiplier χ (a ((2 : ℂ)⁻¹ • b5_lattice _ u.filtration l)) l =
        χ l) ∧
      ((∀ (p : ComplexPoint X) (hp : p.left ≫ ι[X].left = p.left),
        fixedLineAction L ι[X].left p.left hp ιL = Iso.refl _) ↔ ∀ l, χ l = 1) :=
  inversionMultiplier_eq_char_and_fixedLineAction_iff_aux X L ιL

#print axioms exists_inversionMultiplier
#print axioms inversionMultiplier_eq_char_and_fixedLineAction_iff

end HodgeLean.Foundations.Library.Families.SymmetricFlatLine
