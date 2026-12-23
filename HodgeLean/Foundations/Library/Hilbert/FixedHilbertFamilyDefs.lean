module
-- shake: keep-all

public import HodgeLean.Foundations.Library.Curves.Picard.Families.PullbackHelpers
public import HodgeLean.Foundations.Algebraic.GrassmannianSheafFree
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open HodgeLean.Foundations.Algebraic
open HodgeLean.Foundations.Curves.Picard.Families (Product productMap)

namespace HodgeLean.Foundations.Library.Hilbert

/-- Eventual section dimensions of the supplied twists on every geometric fibre
of the actual embedded subscheme. For a polarized projective scheme, supply the
modules of sections of the nonnegative powers of the chosen polarization.
Source: Nitsure, Construction of Hilbert and Quot Schemes, §2, Hilbert polynomial. -/
def HasGeometricHilbertPolynomial (X T : Over (Spec ↧ℂ)) (twist : ℕ → X.left.Modules)
    (P : Polynomial ℚ) (I : (Product X T).IdealSheafData) : Prop :=
  ∀ (K : Type) [Field K] [IsAlgClosed K] (s : Spec (CommRingCat.of K) ⟶ Spec ↧ℂ)
    (t : Over.mk s ⟶ T),
    let J := I.comap (productMap X t)
    let p := J.subschemeι ≫ pullback.snd X.hom s
    let j := J.subschemeι ≫ pullback.fst X.hom s
    ∃ N : ℕ, ∀ d ≥ N,
      let M := (Scheme.Modules.pushforward p).obj ((Scheme.Modules.pullback j).obj (twist d))
      Module.Finite Γ(Spec (CommRingCat.of K), ⊤) Γ(M, ⊤) ∧
        (Module.finrank Γ(Spec (CommRingCat.of K), ⊤) Γ(M, ⊤) : ℚ) = P.eval (d : ℚ)

example (X T : Over (Spec ↧ℂ)) (twist : ℕ → X.left.Modules)
    (P : Polynomial ℚ) (I : (Product X T).IdealSheafData) : Prop :=
  HasGeometricHilbertPolynomial X T twist P I

/-- A closed subscheme class with flat, finitely presented projection and the
specified geometric-fibre polynomial. The class is indexed by its ideal sheaf.
Source: Stacks Project, Tag 0CZX, and Nitsure, Construction of Hilbert and Quot Schemes, §5. -/
def IsFixedHilbertFamily (X T : Over (Spec ↧ℂ)) (twist : ℕ → X.left.Modules)
    (P : Polynomial ℚ) (I : (Product X T).IdealSheafData) : Prop :=
  let p := I.subschemeι ≫ pullback.snd X.hom T.hom
  Flat p ∧ LocallyOfFinitePresentation p ∧ QuasiCompact p ∧ QuasiSeparated p ∧
    HasGeometricHilbertPolynomial X T twist P I

example {X T : Over (Spec ↧ℂ)} {twist : ℕ → X.left.Modules}
    {P : Polynomial ℚ} {I : (Product X T).IdealSheafData}
    (h : IsFixedHilbertFamily X T twist P I) :
    Flat (I.subschemeι ≫ pullback.snd X.hom T.hom) :=
  h.1

/-- The structure-sheaf map of the closed subscheme defined by an ideal.
Source: Stacks Project, Tag 0CZX, Hilbert-to-Quot comparison. -/
def closedSubschemeStructureMap {X : Scheme.{0}} (I : X.IdealSheafData) :
    f5sheaf_unit X ⟶ (Scheme.Modules.pushforward I.subschemeι).obj (f5sheaf_unit I.subscheme) :=
  SheafOfModules.unitToPushforwardObjUnit I.subschemeι.toRingCatSheafHom

example {X : Scheme.{0}} (I : X.IdealSheafData) :
    f5sheaf_unit X ⟶ (Scheme.Modules.pushforward I.subschemeι).obj (f5sheaf_unit I.subscheme) :=
  closedSubschemeStructureMap I

end HodgeLean.Foundations.Library.Hilbert
