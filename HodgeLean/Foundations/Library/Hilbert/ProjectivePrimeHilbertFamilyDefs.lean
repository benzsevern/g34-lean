module

public import HodgeLean.Foundations.Program.G34Native.MarkedRelativeHilbertSpacesDefs
public import Mathlib.Topology.KrullDimension

/-! # Fibre twists from an ample line bundle over the complex point

The test object is an embedded closed subscheme of a fibre, with the twists
induced by powers of an ample line bundle on that subscheme.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open HodgeLean.Foundations.Program.G34Native (IsRelativeHilbertFamily)

namespace HodgeLean.Foundations.Library.Hilbert

/-- On the closed fibre subscheme the supplied twists are powers of one invertible sheaf, and a
positive power gives a closed projective embedding. Source: Hartshorne, Algebraic Geometry (1977),
II Theorem 7.6 (citation not checked against the text); G34 v1.5, §6, proof of Lemma 6.1 (checked
against source). -/
def FibreTwistsAmple {S X : Scheme.{0}} (f : X ⟶ S) (t : Spec ↧ℂ ⟶ S)
    (J : (pullback f t).IdealSheafData) (twist : ℕ → X.Modules) : Prop :=
  let q := J.subschemeι ≫ pullback.fst f t
  ∃ L : J.subscheme.Modules, L.IsInvertible ∧
    (∀ d, Nonempty (((Scheme.Modules.pullback q).obj (twist d)) ≅ L.tensorPow d)) ∧
    ∃ (k n : ℕ) (j : J.subscheme ⟶ (degreeProjectiveSpace n).left),
      0 < k ∧ IsClosedImmersion j ∧
      j ≫ (degreeProjectiveSpace n).hom = J.subschemeι ≫ pullback.snd f t ∧
      Nonempty (((Scheme.Modules.pullback q).obj (twist k)) ≅
        (Scheme.Modules.pullback j).obj (projectiveDegreeTwist n 1))

example {S X : Scheme.{0}} (f : X ⟶ S) (t : Spec ↧ℂ ⟶ S)
    (J : (pullback f t).IdealSheafData) (twist : ℕ → X.Modules)
    (h : FibreTwistsAmple f t J twist) :
    ∃ L : J.subscheme.Modules, L.IsInvertible := h.elim fun L hL ↦ ⟨L, hL.1⟩

/-- The integral projective subscheme over a complex test point has a Hilbert polynomial of its
dimension at all geometric points after extending the test field. Source: Hartshorne, Algebraic
Geometry (1977), I Theorem 7.5 and III Theorem 9.9 (citation not checked against the text); G34
v1.5, §6, proof of Lemma 6.1 (checked against source). -/
def IntegralFibreHilbertFamilies : Prop :=
  ∀ {S X : Scheme.{0}} (f : X ⟶ S) (t : Spec ↧ℂ ⟶ S)
    (J : (pullback f t).IdealSheafData) [IsIntegral J.subscheme]
    (twist : ℕ → X.Modules), FibreTwistsAmple f t J twist →
    ∀ d : ℕ, topologicalKrullDim J.subscheme = d →
    ∃ P : Polynomial ℚ, P ≠ 0 ∧ P.natDegree = d ∧ IsRelativeHilbertFamily f t twist P J

#print axioms FibreTwistsAmple
#print axioms IntegralFibreHilbertFamilies

end HodgeLean.Foundations.Library.Hilbert
