module

public import HodgeLean.Foundations.Library.Hilbert.ProjectiveFlatteningDefs
public import HodgeLean.Ported.NYLL.SchemeTheory.ProjectiveSpace.TwistingSheafHomogeneousRatios

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open HodgeLean.Foundations.Algebraic
open HodgeLean.Foundations.Curves.Picard.Families (Product productMap)

namespace HodgeLean.Foundations.Library.Hilbert

attribute [local instance] MvPolynomial.gradedAlgebra

/-- Degree piece of the quotient by the given homogeneous equations.
Source: Stacks Project, Tag 0AG2, Equation 27.9.0.2 (checked against source). -/
abbrev projectiveGradedQuotient {R : Type*} [CommRing R] (n : ℕ)
    (I : Ideal (MvPolynomial (Fin (n + 1)) R)) (d : ℕ) :=
  let H := MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R d
  H ⧸ (I.restrictScalars R).comap H.subtype

/-- The ideal sheaf on projective space has the localizations of the supplied
homogeneous ideal on every standard chart, in the given projective coordinates.
Source: Stacks Project, Tag 01YR, §30.14 and Tag 01M3, §27.8 (checked against source). -/
def ProjectiveGradedPresents (n : ℕ) {S : Over (Spec ↧ℂ)} [IsAffine S.left]
    (I : Ideal (MvPolynomial (Fin (n + 1)) Γ(S.left, ⊤)))
    (J : (Product (degreeProjectiveSpace n) S).IdealSheafData) : Prop :=
  let R := Γ(S.left, ⊤)
  let X := degreeProjectiveSpace n
  letI : Algebra ℂ R := (Spec.preimage (S.left.isoSpec.inv ≫ S.hom)).hom.toAlgebra
  I.IsHomogeneous (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R) ∧
    ∃ e : Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R) ≅ Product X S,
      e.hom ≫ pullback.fst X.hom S.hom = ProjSpace.map ℂ R n ∧
      e.hom ≫ pullback.snd X.hom S.hom = ProjSpace.π R n ≫ S.left.isoSpec.inv ∧
      ∀ (i : Fin (n + 1)) (d : ℕ)
        (f : MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R d),
        ProjSpace.homogeneousRatioSection R n d f i ∈
          (J.comap e.hom).ideal ⟨ProjSpace.standardOpen R n i,
            Proj.isAffineOpen_basicOpen _ _ (ProjSpace.X_mem_one R n i) Nat.one_pos⟩ ↔
          ∃ k : ℕ, MvPolynomial.X i ^ k * f.val ∈ I

example : Subsingleton (projectiveGradedQuotient 1
    (⊤ : Ideal (MvPolynomial (Fin (1 + 1)) ℂ)) 2) := by
  apply Submodule.Quotient.subsingleton_iff.mpr
  exact top_unique (fun _ _ => Submodule.mem_top)

example {S : Over (Spec ↧ℂ)} [IsAffine S.left] :
    let R := Γ(S.left, ⊤)
    let X := degreeProjectiveSpace 1
    letI : Algebra ℂ R := (Spec.preimage (S.left.isoSpec.inv ≫ S.hom)).hom.toAlgebra
    ∀ (e : Proj (MvPolynomial.homogeneousSubmodule (Fin 2) R) ≅ Product X S),
      e.hom ≫ pullback.fst X.hom S.hom = ProjSpace.map ℂ R 1 →
      e.hom ≫ pullback.snd X.hom S.hom = ProjSpace.π R 1 ≫ S.left.isoSpec.inv →
      ProjectiveGradedPresents 1 (⊤ : Ideal (MvPolynomial (Fin 2) R))
        (⊤ : (Product X S).IdealSheafData) := by
  dsimp only
  intro e hfst hsnd
  refine ⟨Ideal.IsHomogeneous.top _, e, hfst, hsnd, ?_⟩
  intro i d f
  let R := Γ(S.left, ⊤)
  let U : (Proj (MvPolynomial.homogeneousSubmodule (Fin 2) R)).affineOpens :=
    ⟨ProjSpace.standardOpen R 1 i,
      Proj.isAffineOpen_basicOpen _ _ (ProjSpace.X_mem_one R 1 i) Nat.one_pos⟩
  let J : (Product (degreeProjectiveSpace 1) S).IdealSheafData := ⊤
  have htop : (J.comap e.hom).ideal U = ⊤ :=
    (congrArg (fun L => L.ideal U) (Scheme.IdealSheafData.comap_top e.hom)).trans
      (congrFun Scheme.IdealSheafData.ideal_top U)
  change ProjSpace.homogeneousRatioSection R 1 d f i ∈ (J.comap e.hom).ideal U ↔
    ∃ k : ℕ, MvPolynomial.X i ^ k * f.val ∈ (⊤ : Ideal (MvPolynomial (Fin 2) R))
  rw [htop]
  exact ⟨fun _ => ⟨0, Submodule.mem_top⟩, fun _ => Submodule.mem_top⟩

#print axioms projectiveGradedQuotient
#print axioms ProjectiveGradedPresents

end HodgeLean.Foundations.Library.Hilbert
