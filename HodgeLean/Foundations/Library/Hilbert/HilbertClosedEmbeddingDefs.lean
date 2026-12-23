module
-- shake: keep-all

public import Mathlib.AlgebraicGeometry.Pullbacks

/-! # Base changes of an embedding over a base scheme

Two morphisms used by the closed-embedding reduction of relative Hilbert families: the base change
`X ×_S T ⟶ Y ×_S T` of a morphism `e : X ⟶ Y` over `S`, and the comparison `X ×_S T' ⟶ X ×_S T`
along a morphism of test schemes `u : T' ⟶ T`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace HodgeLean.Foundations.Library.Hilbert

/-- The base change of a morphism `e : X ⟶ Y` over `S` (that is, `e ≫ g = f`)
along a test morphism `t : T ⟶ S`: the induced morphism
`X ×_S T ⟶ Y ×_S T`, the identity on the `T` factor.
Source: Hartshorne, Algebraic Geometry (GTM 52, Springer 1977), II §3, Thm. 3.3
(fibre products) and Exercise II.3.11(a) (closed immersions are
stable under base extension), citation not checked against the text. -/
def closedEmbeddingBaseChange {X Y S T : Scheme.{u}} (f : X ⟶ S) (g : Y ⟶ S) (e : X ⟶ Y)
    (hfe : e ≫ g = f) (t : T ⟶ S) : pullback f t ⟶ pullback g t :=
  pullback.map f t g t e (𝟙 T) (𝟙 S) (by rw [Category.comp_id, hfe]) (by simp)

/-- The comparison `X ×_S T' ⟶ X ×_S T` induced by a morphism of test schemes
`u : T' ⟶ T` over `S`, the identity on the `X` factor; it is the morphism
along which `IsRelativeHilbertFamily` restricts ideals to geometric points.
Source: Hartshorne, Algebraic Geometry (GTM 52, Springer 1977), II §3, Thm. 3.3
(universal property of the fibre product), citation not checked against the text. -/
def pullbackBaseComparison {X S T T' : Scheme.{u}} (f : X ⟶ S) (t : T ⟶ S) (u : T' ⟶ T) :
    pullback f (u ≫ t) ⟶ pullback f t :=
  pullback.map f (u ≫ t) f t (𝟙 X) u (𝟙 S) (by simp) (by simp)

end HodgeLean.Foundations.Library.Hilbert
