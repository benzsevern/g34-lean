module
-- shake: keep-all

public import HodgeLean.Foundations.Library.Hilbert.RelativeHilbertSectionQuotientProofs

/-! # Relative section quotients for the Hilbert functor

Implication from fibre surjectivity, finite local freeness, fibre dimension
and degree-zero base change to the Grassmannian quotient inputs. These
inputs come from regularity and cohomology for the chosen twist.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory
open HodgeLean.Foundations.Algebraic
open HodgeLean.Foundations.Algebraic.ConstantRank (FiniteLocallyFree fibreLinearMap)

open AlgebraicGeometry.Scheme.Modules (pushforwardBaseChangeMap)

namespace HodgeLean.Foundations.Library.Hilbert

/-- A map of quasi-coherent modules with finite type target is an epimorphism
if it is surjective on every residue-field fibre.
Source: Stacks Project, Algebra, Tag 07RC, and Modules, Lemma 17.9.4. -/
theorem epi_of_surjective_residue_sections
    {Y : Scheme.{0}} {E F : Y.Modules} (q : E ⟶ F)
    (hE : E.IsQuasicoherent) (hF : F.IsQuasicoherent) (hfin : F.IsFiniteType)
    (hfibre : ∀ y : Y, Function.Surjective (fibreLinearMap q y)) :
    Epi q :=
  epi_of_surjective_residue_sections_aux q hE hF hfin hfibre

example
    {Y : Scheme.{0}} {E F : Y.Modules} (q : E ⟶ F)
    (hE : E.IsQuasicoherent) (hF : F.IsQuasicoherent) (hfin : F.IsFiniteType)
    (hfibre : ∀ y : Y, Function.Surjective (fibreLinearMap q y)) :
    Epi q :=
  epi_of_surjective_residue_sections q hE hF hfin hfibre

/-- The fibre dimension selects the rank of each local free chart, also
over a nonreduced scheme.
Source: Stacks Project, Modules, Definition 17.14.1 and Section 17.26. -/
theorem locallyFreeOfRank_of_residue_finrank
    {Y : Scheme.{0}} (F : Y.Modules) (k : ℕ) (hfree : FiniteLocallyFree F)
    (hrank : ∀ y : Y, Module.finrank (Γ(Spec (Y.residueField y), ⊤))
      Γ((Scheme.Modules.pullback (Y.fromSpecResidueField y)).obj F, ⊤) = k) :
    f5_IsLocallyFreeOfRank k F :=
  locallyFreeOfRank_of_residue_finrank_aux F k hfree hrank

example
    {Y : Scheme.{0}} (F : Y.Modules) (k : ℕ) (hfree : FiniteLocallyFree F)
    (hrank : ∀ y : Y, Module.finrank (Γ(Spec (Y.residueField y), ⊤))
      Γ((Scheme.Modules.pullback (Y.fromSpecResidueField y)).obj F, ⊤) = k) :
    f5_IsLocallyFreeOfRank k F :=
  locallyFreeOfRank_of_residue_finrank F k hfree hrank

/-- If base change is invertible on the target, there exists an isomorphism of
targets commuting with the section arrows after transport of the source.
The canonical comparison supplies the witness.
Source: Stacks Project, Cohomology, Remark 20.28.3 (Tag 08HY), ordinary adjunction analogue. -/
theorem pushforwardQuotient_baseChange
    {X Y X' Y' : Scheme.{0}}
    (p : X ⟶ Y) (p' : X' ⟶ Y') (a : X' ⟶ X) (b : Y' ⟶ Y)
    (w : p' ≫ b = a ≫ p) {M N : X.Modules} (q : M ⟶ N)
    (hN : IsIso (pushforwardBaseChangeMap p p' a b w N)) :
    f5sheaf_QuotIso
      ((Scheme.Modules.pullback b).map ((Scheme.Modules.pushforward p).map q))
      (pushforwardBaseChangeMap p p' a b w M ≫
        (Scheme.Modules.pushforward p').map ((Scheme.Modules.pullback a).map q)) :=
  pushforwardQuotient_baseChange_aux p p' a b w q hN

example
    {X Y X' Y' : Scheme.{0}}
    (p : X ⟶ Y) (p' : X' ⟶ Y') (a : X' ⟶ X) (b : Y' ⟶ Y)
    (w : p' ≫ b = a ≫ p) {M N : X.Modules} (q : M ⟶ N)
    (hN : IsIso (pushforwardBaseChangeMap p p' a b w N)) :
    f5sheaf_QuotIso
      ((Scheme.Modules.pullback b).map ((Scheme.Modules.pushforward p).map q))
      (pushforwardBaseChangeMap p p' a b w M ≫
        (Scheme.Modules.pushforward p').map ((Scheme.Modules.pullback a).map q)) :=
  pushforwardQuotient_baseChange p p' a b w q hN

end HodgeLean.Foundations.Library.Hilbert
