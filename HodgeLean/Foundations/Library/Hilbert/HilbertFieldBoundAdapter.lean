module

public import HodgeLean.Foundations.Library.Hilbert.HilbertFieldBoundAdapterProofs

/-! # Hilbert field-bound adapter

Implication from the absolute projective bound to the field-valued input
for relative Hilbert degree assembly.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial ProjSpaceCech
open AlgebraicGeometry.Scheme.Modules
open HodgeLean.Foundations.Curves.Picard.Families (Product)
open HodgeLean.Foundations.Algebraic
open HodgeLean.Foundations.Library.Hilbert.ProjectiveFieldTransferChecks (EventualRank DegreeBoundAt)

namespace HodgeLean.Foundations.Library.Hilbert

attribute [local instance] MvPolynomial.gradedAlgebra

/-- Identify the field point with standard projective space and descend the polynomial
test from an algebraic closure.
Source: Stacks Project, Lemma 30.5.2 (02KH), checked against source. -/
theorem hilbertFieldPoint_eventualRank {n : ℕ} {P : Polynomial ℚ}
    {K : Type} [Field K] (s : Spec (.of K) ⟶ Spec ↧ℂ)
    (J : (Product (degreeProjectiveSpace n) (Over.mk s)).IdealSheafData)
    (hP : HasGeometricHilbertPolynomial (degreeProjectiveSpace n) (Over.mk s)
      (projectiveDegreeTwist n) P J) :
    ∃ e : Proj (homogeneousSubmodule (Fin (n + 1)) K) ≅
        Product (degreeProjectiveSpace n) (Over.mk s),
      e.hom ≫ pullback.snd (degreeProjectiveSpace n).hom s = ProjSpace.π K n ∧
        (∀ d : ℕ, Nonempty
          ((Scheme.Modules.pullback (e.hom ≫ pullback.fst (degreeProjectiveSpace n).hom s)).obj
            (projectiveDegreeTwist n d) ≅ (ProjSpace.twistingSheaf K n).tensorPow d)) ∧
        EventualRank K (J.comap e.hom) P :=
  HilbertFieldBoundAdapterProofs.hilbertFieldPoint_eventualRank_aux s J hP

#print axioms hilbertFieldPoint_eventualRank

/-- Transport the bound on the standard projective model back to the field point.
Source: Nitsure, Construction of Hilbert and Quot Schemes, arXiv:math/0504590 v1, §5,
Use of m-Regularity, checked against source. -/
theorem hilbertFieldPoint_degreeBound {n : ℕ} {P : Polynomial ℚ} {d : ℕ}
    {K : Type} [Field K] (s : Spec (.of K) ⟶ Spec ↧ℂ)
    (J : (Product (degreeProjectiveSpace n) (Over.mk s)).IdealSheafData)
    (e : Proj (homogeneousSubmodule (Fin (n + 1)) K) ≅
      Product (degreeProjectiveSpace n) (Over.mk s))
    (he : e.hom ≫ pullback.snd (degreeProjectiveSpace n).hom s = ProjSpace.π K n)
    (twistIso : Nonempty
      ((Scheme.Modules.pullback (e.hom ≫ pullback.fst (degreeProjectiveSpace n).hom s)).obj
        (projectiveDegreeTwist n d) ≅ (ProjSpace.twistingSheaf K n).tensorPow d))
    (h : DegreeBoundAt K (J.comap e.hom) P d) :
    let p := pullback.snd (degreeProjectiveSpace n).hom s
    let q := hilbertTwistRestriction J (projectiveDegreeTwist n d)
    let F := (pushforward J.subschemeι).obj
      ((Scheme.Modules.pullback J.subschemeι).obj
        ((Scheme.Modules.pullback (CategoryTheory.Limits.pullback.fst (degreeProjectiveSpace n).hom s)).obj
          (projectiveDegreeTwist n d)))
    Epi ((pullbackPushforwardAdjunction p).counit.app (kernel q)) ∧
      (∀ (C : (CategoryTheory.Limits.pullback (degreeProjectiveSpace n).hom s).OrderedAffineCover) (i : ℕ),
        Subsingleton ((toOModulePresheaf (R := K) p (kernel q)).HSucc C i) ∧
        Subsingleton ((toOModulePresheaf (R := K) p F).HSucc C i)) ∧
      Module.finrank Γ(Spec (.of K), ⊤) Γ((pushforward p).obj F, ⊤) =
        ⌊P.eval (d : ℚ)⌋₊ :=
  HilbertFieldBoundAdapterProofs.hilbertFieldPoint_degreeBound_aux s J e he twistIso h

#print axioms hilbertFieldPoint_degreeBound

/-- Use the absolute projective bound at the same degree in the relative Hilbert assembly.
Source: Nitsure, Construction of Hilbert and Quot Schemes, arXiv:math/0504590 v1, §5,
Use of m-Regularity, checked against source. -/
theorem uniformHilbertDegreeFieldBound_of_projective (n : ℕ) (P : Polynomial ℚ) (D : ℕ)
    (hD : ∀ (K : Type) [Field K] [CharZero K]
      (J : (Proj (homogeneousSubmodule (Fin (n + 1)) K)).IdealSheafData),
      EventualRank K J P → ∀ d ≥ D, DegreeBoundAt K J P d) :
    UniformHilbertDegreeFieldBound n P :=
  HilbertFieldBoundAdapterProofs.uniformHilbertDegreeFieldBound_of_projective_aux n P D hD

#print axioms uniformHilbertDegreeFieldBound_of_projective

end HodgeLean.Foundations.Library.Hilbert
