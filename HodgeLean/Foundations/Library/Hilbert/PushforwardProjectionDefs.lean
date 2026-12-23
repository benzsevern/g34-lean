module

public import HodgeLean.Ported.NYLL.SchemeTheory.Modules.Tensor.PullbackMonoidal

/-! # The projection morphism of a morphism of schemes

For a morphism of schemes `f : Z ⟶ X`, an `O_Z`-module `G` and an `O_X`-module `L`, the
projection morphism `f_* G ⊗ L ⟶ f_* (G ⊗ f^* L)` is the adjoint of
`f^* (f_* G ⊗ L) ≅ f^* f_* G ⊗ f^* L ⟶ G ⊗ f^* L`, built from the tensor comparison of the
monoidal pullback and the counit of `f^* ⊣ f_*`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory MonoidalCategory

namespace HodgeLean.Foundations.Library.Hilbert

universe u

/-- The projection morphism `f_* G ⊗ L ⟶ f_* (G ⊗ f^* L)` of a morphism of schemes.
Source: Hartshorne, Algebraic Geometry (1977), Ch. II, Exercise 5.1(d), the projection
formula map (citation not checked against the text). -/
def pushforwardProjectionMap {X Z : Scheme.{u}} (f : Z ⟶ X) (G : Z.Modules) (L : X.Modules) :
    (Scheme.Modules.pushforward f).obj G ⊗ L ⟶
      (Scheme.Modules.pushforward f).obj (G ⊗ (Scheme.Modules.pullback f).obj L) :=
  (Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv _ _
    ((Functor.Monoidal.μIso (Scheme.Modules.pullback f) _ L).inv ≫
      ((Scheme.Modules.pullbackPushforwardAdjunction f).counit.app G ▷
        (Scheme.Modules.pullback f).obj L))

end HodgeLean.Foundations.Library.Hilbert
