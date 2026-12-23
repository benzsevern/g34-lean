module

public import HodgeLean.Foundations.Library.Hilbert.PushforwardProjectionProofs

/-! # The projection formula for an invertible sheaf

For any morphism of schemes `f : Z ⟶ X` (in particular a closed immersion `i : Z ⟶ X`, over
any scheme `X`), any `O_Z`-module `G` and any invertible `O_X`-module `L`, the projection
morphism `f_* G ⊗ L ⟶ f_* (G ⊗ f^* L)` is an isomorphism. At `G = f^* O_X` this gives
`f_* (f^* L) ≅ f_* (f^* O_X) ⊗ L`, compatible with the units of `f^* ⊣ f_*`, which pins the
isomorphism down and makes it natural in `L`.

Claimed: these two statements. Not claimed: the projection formula for modules that are not
locally free of finite rank, or any cohomological projection formula.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory MonoidalCategory

namespace HodgeLean.Foundations.Library.Hilbert

universe u

/-- For every morphism `f` and every module `L` there is a morphism
`f_* (f^* O_X) ⊗ L ⟶ f_* (f^* L)` compatible with the units of `f^* ⊣ f_*`: the projection
morphism followed by the tensor comparison of `f^*`.
Source: Hartshorne, Algebraic Geometry (1977), Ch. II, Exercise 5.1(d), the projection
formula map (citation not checked against the text). -/
theorem pushforwardPullbackUnit_tensor_hom {X Z : Scheme.{u}} (f : Z ⟶ X) (L : X.Modules) :
    ∃ ψ : (Scheme.Modules.pushforward f).obj
          ((Scheme.Modules.pullback f).obj (𝟙_ X.Modules)) ⊗ L ⟶
        (Scheme.Modules.pushforward f).obj ((Scheme.Modules.pullback f).obj L),
      ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app (𝟙_ X.Modules) ▷ L) ≫ ψ =
        (λ_ L).hom ≫ (Scheme.Modules.pullbackPushforwardAdjunction f).unit.app L :=
  PushforwardProjectionProofs.pushforwardPullbackUnit_tensor_hom_aux f L


#print axioms pushforwardPullbackUnit_tensor_hom

/-- The tensor comparison of the pullback sends `f^* a ⊗ f^* b` to `f^* (a ⊗ b)` on sections: the
monoidal structure of `f^*` is the one induced by `f^{-1}` and extension of scalars. Source:
Hartshorne, Algebraic Geometry (1977), Ch. II, §5, definition of `f^*` as `f^{-1}F ⊗ O_X` before
Prop. 5.2, which commutes with tensor products (citation not checked against the text). -/
theorem pullback_unit_tensorSections {X Z : Scheme.{u}} (f : Z ⟶ X) (A B : X.Modules)
    {V : X.Opens} (a : Γ(A, V)) (b : Γ(B, V)) :
    ((Scheme.Modules.pushforward f).map
        (Functor.LaxMonoidal.μ (Scheme.Modules.pullback f) A B)).app V
      (Scheme.Modules.tensorSections (L := (Scheme.Modules.pullback f).obj A)
        (M := (Scheme.Modules.pullback f).obj B) (U := f ⁻¹ᵁ V)
        (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app A).app V a)
        (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app B).app V b)) =
      ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app (A ⊗ B)).app V
        (Scheme.Modules.tensorSections a b) :=
  PushforwardProjectionProofs.pullback_unit_tensorSections_aux f A B a b

#print axioms pullback_unit_tensorSections

/-- The pullback of a local frame is a local frame on the preimage.
Source: Hartshorne, Algebraic Geometry (1977), Ch. II, §5, definition of `f^*` before Prop. 5.2,
with `f^* O_Y = O_X` (citation not checked against the text). -/
theorem pullback_isFrameOn {X Z : Scheme.{u}} (f : Z ⟶ X) {L : X.Modules} {U W : X.Opens}
    {s : Γ(L, U)} (hs : Scheme.Modules.IsFrameOn s W) :
    Scheme.Modules.IsFrameOn (M := (Scheme.Modules.pullback f).obj L) (U := f ⁻¹ᵁ U)
      (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app L).app U s) (f ⁻¹ᵁ W) :=
  PushforwardProjectionProofs.pullback_isFrameOn_aux f hs

#print axioms pullback_isFrameOn

/-- The projection morphism of an invertible sheaf is an isomorphism.
Source: Hartshorne, Algebraic Geometry (1977), Ch. II, Exercise 5.1(d) (projection formula for
a locally free sheaf of finite rank; citation not checked against the text). -/
theorem pushforwardProjectionMap_isIso {X Z : Scheme.{u}} (f : Z ⟶ X) (G : Z.Modules)
    (L : X.Modules) (hL : L.IsInvertible) :
    IsIso (pushforwardProjectionMap f G L) :=
  PushforwardProjectionProofs.pushforwardProjectionMap_isIso_aux f G L hL


#print axioms pushforwardProjectionMap_isIso

/-- Projection formula `f_* (f^* L) ≅ f_* (f^* O_X) ⊗ L` for an invertible sheaf `L`, compatible
with the units of `f^* ⊣ f_*`.
Source: Hartshorne, Algebraic Geometry (1977), Ch. II, Exercise 5.1(d) (projection formula for
a locally free sheaf of finite rank; citation not checked against the text). -/
theorem pushforwardPullbackUnit_tensor_iso {X Z : Scheme.{u}} (f : Z ⟶ X)
    (L : X.Modules) (hL : L.IsInvertible) :
    ∃ ψ : (Scheme.Modules.pushforward f).obj
          ((Scheme.Modules.pullback f).obj (𝟙_ X.Modules)) ⊗ L ≅
        (Scheme.Modules.pushforward f).obj ((Scheme.Modules.pullback f).obj L),
      ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app (𝟙_ X.Modules) ▷ L) ≫ ψ.hom =
        (λ_ L).hom ≫ (Scheme.Modules.pullbackPushforwardAdjunction f).unit.app L :=
  PushforwardProjectionProofs.pushforwardPullbackUnit_tensor_iso_aux f L hL


#print axioms pushforwardPullbackUnit_tensor_iso

/-- For a closed immersion `i` and an invertible sheaf `L`, every morphism
`i_* (i^* O_X) ⊗ L ⟶ i_* (i^* L)` compatible with the units of `i^* ⊣ i_*` is an isomorphism
(the unit at `O_X` is an epimorphism, so such a morphism is the projection isomorphism).
Source: Hartshorne, Algebraic Geometry (1977), Ch. II, Exercise 5.1(d) and Prop. 5.9 (closed
subschemes and ideal sheaves; citation not checked against the text). -/
theorem closedImmersion_unit_tensor_isIso {X Z : Scheme.{u}} (i : Z ⟶ X)
    [IsClosedImmersion i] (L : X.Modules) (hL : L.IsInvertible)
    (ψ : (Scheme.Modules.pushforward i).obj
          ((Scheme.Modules.pullback i).obj (𝟙_ X.Modules)) ⊗ L ⟶
        (Scheme.Modules.pushforward i).obj ((Scheme.Modules.pullback i).obj L))
    (hψ : ((Scheme.Modules.pullbackPushforwardAdjunction i).unit.app (𝟙_ X.Modules) ▷ L) ≫ ψ =
        (λ_ L).hom ≫ (Scheme.Modules.pullbackPushforwardAdjunction i).unit.app L) :
    IsIso ψ :=
  PushforwardProjectionProofs.closedImmersion_unit_tensor_isIso_aux i L hL ψ hψ


#print axioms closedImmersion_unit_tensor_isIso

end HodgeLean.Foundations.Library.Hilbert
