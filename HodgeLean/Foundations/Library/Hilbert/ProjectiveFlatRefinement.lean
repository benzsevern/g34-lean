module

public import HodgeLean.Foundations.Library.Hilbert.ProjectiveFlatRefinementProofs
import HodgeLean.Foundations.Library.Hilbert.ProjectiveFlatteningRanksDefs
import HodgeLean.Foundations.Program.G32Native.PolynomialProjProjective

/-! # Affine chart descent for embedded flat refinement

The statements describe the implication from flatness on the affine test
base to flatness of the same embedded family at a finite coefficient stage.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open HodgeLean.Foundations.Curves.Picard.Families (Product productMap)
open scoped TensorProduct

namespace HodgeLean.Foundations.Library.Hilbert

/-- The quotient algebra on the inverse image of an affine chart is the
scalar extension of the original chart quotient. The equivalence sends the
class of each chart section to the class of its actual pullback.
Source: Stacks Project (2026), Lemmas 26.17.2, 26.17.3 and 29.2.1, checked against source. -/
theorem affineChartQuotient_baseChange
    {X Y S T : Scheme} [IsAffine S] [IsAffine T]
    {f : Y ⟶ X} {p : X ⟶ S} {q : Y ⟶ T} {g : T ⟶ S}
    (sq : IsPullback f q p g) (I : X.IdealSheafData) (U : X.affineOpens)
    (hV : IsAffineOpen (f ⁻¹ᵁ U.1)) :
    let V : Y.affineOpens := ⟨f ⁻¹ᵁ U.1, hV⟩
    letI : Algebra Γ(S, ⊤) Γ(T, ⊤) := g.appTop.hom.toAlgebra
    letI : Algebra Γ(S, ⊤) Γ(X, U.1) := (p.appLE ⊤ U.1
      (by rw [Scheme.Hom.preimage_top]; exact le_top)).hom.toAlgebra
    letI : Algebra Γ(T, ⊤) Γ(Y, V.1) := (q.appLE ⊤ V.1
      (by rw [Scheme.Hom.preimage_top]; exact le_top)).hom.toAlgebra
    ∃ e : (Γ(T, ⊤) ⊗[Γ(S, ⊤)] (Γ(X, U.1) ⧸ I.ideal U))
        ≃ₐ[Γ(T, ⊤)] (Γ(Y, V.1) ⧸ (I.comap f).ideal V),
      ∀ a : Γ(X, U.1), e (1 ⊗ₜ[Γ(S, ⊤)] Ideal.Quotient.mk (I.ideal U) a) =
        Ideal.Quotient.mk ((I.comap f).ideal V) (f.app U.1 a) :=
  ProjectiveFlatRefinementProofs.affineChartQuotient_baseChange_aux sq I U hV

#print axioms affineChartQuotient_baseChange

/-- A finite family of finitely presented chart algebras that become flat
over the test algebra is flat over a single finitely generated coefficient
subalgebra of that test algebra.
Source: Stacks Project (2026), Lemma 10.168.1(3) (02JO) and Lemma 32.8.7 (04AI), checked against source. -/
theorem exists_fg_subalgebra_flat_tensorProduct_family
    {ι R A : Type*} [Finite ι] [CommRing R] [CommRing A] [Algebra R A]
    [IsNoetherianRing R] (B : ι → Type*) [∀ i, CommRing (B i)] [∀ i, Algebra R (B i)]
    (hfp : ∀ i, Algebra.FinitePresentation R (B i))
    (hflat : ∀ i, Module.Flat A (A ⊗[R] B i)) :
    ∃ A₀ : Subalgebra R A, A₀.FG ∧ ∀ i, Module.Flat A₀ (A₀ ⊗[R] B i) :=
  ProjectiveFlatRefinementProofs.exists_fg_subalgebra_flat_tensorProduct_family_aux B hfp hflat

#print axioms exists_fg_subalgebra_flat_tensorProduct_family

/-- A finitely presented closed family in a quasi-compact ambient product
with flat pullback to an affine test base has an affine Noetherian flat
refinement of finite type over the original base.
Source: Stacks Project (2026), Lemma 32.8.7 (04AI), checked against source. -/
theorem embeddedFlat_exists_finiteType_refinement
    (X : Over (Spec ↧ℂ)) (hqc : QuasiCompact X.hom)
    {S T : Over (Spec ↧ℂ)} [IsAffine S.left] [IsLocallyNoetherian S.left]
    [IsAffine T.left] (g : T ⟶ S) (I : (Product X S).IdealSheafData)
    (hfp : LocallyOfFinitePresentation (I.subschemeι ≫ pullback.snd X.hom S.hom))
    (hflat : Flat ((I.comap (productMap X g)).subschemeι ≫ pullback.snd X.hom T.hom)) :
    ∃ (S' : Over (Spec ↧ℂ)) (_ : IsAffine S'.left) (_ : IsLocallyNoetherian S'.left)
      (f : T ⟶ S') (h : S' ⟶ S),
      f ≫ h = g ∧ LocallyOfFiniteType h.left ∧
        Flat ((I.comap (productMap X h)).subschemeι ≫ pullback.snd X.hom S'.hom) :=
  ProjectiveFlatRefinementProofs.embeddedFlat_exists_finiteType_refinement_aux X hqc g I hfp hflat

#print axioms embeddedFlat_exists_finiteType_refinement

end HodgeLean.Foundations.Library.Hilbert
