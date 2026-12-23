module
-- shake: keep-all

public import HodgeLean.Foundations.Library.BaseChange.SectionUnitOnOpens
public import HodgeLean.Foundations.Library.Hilbert.RelativeHilbertSectionQuotientDefs
public import Mathlib.LinearAlgebra.TensorProduct.Lift

@[expose] public section

noncomputable section
open AlgebraicGeometry CategoryTheory
open scoped TensorProduct

namespace HodgeLean.Foundations.Library.BaseChange

/-- A commuting square carries the upper preimage of a chart into the
left preimage of the original open.
Source: Functoriality of inverse images and the equality of composites. -/
theorem pushforwardBaseChange_preimage_le
    {X Y X' Y' : Scheme.{0}}
    (p : X ⟶ Y) (p' : X' ⟶ Y') (a : X' ⟶ X) (b : Y' ⟶ Y)
    (w : p' ≫ b = a ≫ p) (U : Y.Opens) (V : Y'.Opens) (h : V ≤ b ⁻¹ᵁ U) :
    p' ⁻¹ᵁ V ≤ a ⁻¹ᵁ (p ⁻¹ᵁ U) :=
  (p'.preimage_mono h).trans (le_of_eq
    (congrArg (fun k : X' ⟶ Y => k ⁻¹ᵁ U) w))

/-- The pure-tensor law for the canonical degree-zero comparison on a pair of opens.
Source: Stacks Project, Cohomology of Schemes, Tag 02KE. -/
def IsPushforwardBaseChangeChartTensor
    {X Y X' Y' : Scheme.{0}}
    (p : X ⟶ Y) (p' : X' ⟶ Y') (a : X' ⟶ X) (b : Y' ⟶ Y)
    (w : p' ≫ b = a ≫ p) (N : X.Modules)
    (U : Y.Opens) (V : Y'.Opens) (h : V ≤ b ⁻¹ᵁ U) :
    letI : Algebra Γ(Y, U) Γ(Y', V) := (b.appLE U V h).hom.toAlgebra
    (Γ(Y', V) ⊗[Γ(Y, U)] Γ((Scheme.Modules.pushforward p).obj N, U) →ₗ[Γ(Y', V)]
      Γ((Scheme.Modules.pushforward p').obj ((Scheme.Modules.pullback a).obj N), V)) → Prop :=
  letI : Algebra Γ(Y, U) Γ(Y', V) := (b.appLE U V h).hom.toAlgebra
  fun t => ∀ (r : Γ(Y', V)) (s : Γ((Scheme.Modules.pushforward p).obj N, U)),
    t (r ⊗ₜ[Γ(Y, U)] s) =
      r • (show Γ((Scheme.Modules.pushforward p').obj ((Scheme.Modules.pullback a).obj N), V) from
        sectionUnitOn a N (p ⁻¹ᵁ U) (p' ⁻¹ᵁ V)
          (pushforwardBaseChange_preimage_le p p' a b w U V h) s)

example
    {X Y X' Y' : Scheme.{0}}
    (p : X ⟶ Y) (p' : X' ⟶ Y') (a : X' ⟶ X) (b : Y' ⟶ Y)
    (w : p' ≫ b = a ≫ p) (N : X.Modules)
    (U : Y.Opens) (V : Y'.Opens) (h : V ≤ b ⁻¹ᵁ U) :
    letI : Algebra Γ(Y, U) Γ(Y', V) := (b.appLE U V h).hom.toAlgebra
    ∀ (t : Γ(Y', V) ⊗[Γ(Y, U)] Γ((Scheme.Modules.pushforward p).obj N, U) →ₗ[Γ(Y', V)]
        Γ((Scheme.Modules.pushforward p').obj ((Scheme.Modules.pullback a).obj N), V)),
      IsPushforwardBaseChangeChartTensor p p' a b w N U V h t →
        ∀ (r : Γ(Y', V)) (s : Γ((Scheme.Modules.pushforward p).obj N, U)),
          t (r ⊗ₜ[Γ(Y, U)] s) =
            r • (show Γ((Scheme.Modules.pushforward p').obj ((Scheme.Modules.pullback a).obj N), V) from
              sectionUnitOn a N (p ⁻¹ᵁ U) (p' ⁻¹ᵁ V)
                (pushforwardBaseChange_preimage_le p p' a b w U V h) s) :=
  fun _ ht => ht

end HodgeLean.Foundations.Library.BaseChange
