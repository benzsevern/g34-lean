module
-- shake: keep-all

public import HodgeLean.Foundations.Library.Hilbert.FixedHilbertFamilyDefs
public import HodgeLean.Foundations.Library.Hilbert.GrassmannianDegreeQuotientDefs
public import Mathlib.AlgebraicGeometry.ResidueField
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-! # Fibre Hilbert polynomials at one geometric point (U5 lemma A, definitions)

PAPER: weil-qsqrt3-v1.5.tex l.357 (relative Hilbert schemes, citing Voisin II §3.3.2 pp.90-94).
The paper is silent; standard source Hartshorne III Thm 9.9, citation not checked against the text.

* `FibreHasHilbertPolynomial`: the condition that `HasGeometricHilbertPolynomial` imposes at one
  geometric point, stated for the fibre ideal over `Spec K`;
* `residueGeometricPoint T x`: the geometric point of `T` at `x` given by an algebraic closure of
  the residue field `κ(x)`.

`hasGeometricHilbertPolynomial_iff_fibre` unfolds `HasGeometricHilbertPolynomial` into the fibre
condition at every geometric point.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open HodgeLean.Foundations.Curves.Picard.Families (Product productMap)

namespace HodgeLean.Foundations.Library.Hilbert

/-- The fibre condition of `HasGeometricHilbertPolynomial` at one geometric point
`s : Spec K ⟶ Spec ℂ`: the twisted section spaces of the fibre subscheme `J` are eventually finite
over `K` with dimension `P d`.
Source: Nitsure, Construction of Hilbert and Quot Schemes (2005), arXiv:math/0504590v1, §2
(Hilbert polynomial of a fibre), citation not checked against the text. -/
def FibreHasHilbertPolynomial (X : Over (Spec ↧ℂ)) (twist : ℕ → X.left.Modules)
    (P : Polynomial ℚ) (K : Type) [Field K] (s : Spec (CommRingCat.of K) ⟶ Spec ↧ℂ)
    (J : (Product X (Over.mk s)).IdealSheafData) : Prop :=
  let p := J.subschemeι ≫ pullback.snd X.hom s
  let j := J.subschemeι ≫ pullback.fst X.hom s
  ∃ N : ℕ, ∀ d ≥ N,
    let M := (Scheme.Modules.pushforward p).obj ((Scheme.Modules.pullback j).obj (twist d))
    Module.Finite Γ(Spec (CommRingCat.of K), ⊤) Γ(M, ⊤) ∧
      (Module.finrank Γ(Spec (CommRingCat.of K), ⊤) Γ(M, ⊤) : ℚ) = P.eval (d : ℚ)

example (X : Over (Spec ↧ℂ)) (twist : ℕ → X.left.Modules) (P : Polynomial ℚ) (K : Type)
    [Field K] (s : Spec (CommRingCat.of K) ⟶ Spec ↧ℂ)
    (J : (Product X (Over.mk s)).IdealSheafData) : Prop :=
  FibreHasHilbertPolynomial X twist P K s J

/-- The map `Spec κ(x)‾ ⟶ T` through the residue field at `x`.
Source: Stacks Project, Tag 01J5 (the canonical morphism `Spec κ(x) ⟶ X`), composed with an
algebraic closure of `κ(x)`, citation not checked against the text. -/
def residueGeometricPointMap (T : Over (Spec ↧ℂ)) (x : T.left) :
    Spec (CommRingCat.of (AlgebraicClosure (T.left.residueField x))) ⟶ T.left :=
  Spec.map (CommRingCat.ofHom
      (algebraMap (T.left.residueField x) (AlgebraicClosure (T.left.residueField x)))) ≫
    T.left.fromSpecResidueField x

example (T : Over (Spec ↧ℂ)) (x : T.left) :
    Spec (CommRingCat.of (AlgebraicClosure (T.left.residueField x))) ⟶ T.left :=
  residueGeometricPointMap T x

/-- The residue geometric point at `x` lies over `x`. -/
theorem residueGeometricPointMap_apply (T : Over (Spec ↧ℂ)) (x : T.left)
    (z : Spec (CommRingCat.of (AlgebraicClosure (T.left.residueField x)))) :
    residueGeometricPointMap T x z = x :=
  T.left.fromSpecResidueField_apply x _

/-- The geometric point of `T` at `x` given by an algebraic closure of `κ(x)`, as a map over `ℂ`.
Source: Stacks Project, Tag 01J5 (the canonical morphism `Spec κ(x) ⟶ X`), composed with an
algebraic closure of `κ(x)`, citation not checked against the text. -/
def residueGeometricPoint (T : Over (Spec ↧ℂ)) (x : T.left) :
    Over.mk (residueGeometricPointMap T x ≫ T.hom) ⟶ T :=
  Over.homMk (residueGeometricPointMap T x) rfl

example (T : Over (Spec ↧ℂ)) (x : T.left) :
    Over.mk (residueGeometricPointMap T x ≫ T.hom) ⟶ T :=
  residueGeometricPoint T x

/-- `HasGeometricHilbertPolynomial` is the fibre condition at every geometric point. -/
theorem hasGeometricHilbertPolynomial_iff_fibre (X T : Over (Spec ↧ℂ))
    (twist : ℕ → X.left.Modules) (P : Polynomial ℚ) (I : (Product X T).IdealSheafData) :
    HasGeometricHilbertPolynomial X T twist P I ↔
      ∀ (K : Type) [Field K] [IsAlgClosed K] (s : Spec (CommRingCat.of K) ⟶ Spec ↧ℂ)
        (t : Over.mk s ⟶ T), FibreHasHilbertPolynomial X twist P K s (I.comap (productMap X t)) :=
  Iff.rfl

end HodgeLean.Foundations.Library.Hilbert
