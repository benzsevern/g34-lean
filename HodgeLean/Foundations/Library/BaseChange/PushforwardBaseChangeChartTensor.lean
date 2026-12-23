module
-- shake: keep-all

public import HodgeLean.Foundations.Library.BaseChange.PushforwardBaseChangeChartTensorProofs

/-! # Chart coordinates for degree-zero base change

The implication from bijective affine chart tensor maps supplies the ordinary
pushforward comparison.
-/

@[expose] public section

noncomputable section
open AlgebraicGeometry CategoryTheory
open scoped TensorProduct

namespace HodgeLean.Foundations.Library.BaseChange

/-- In source tensor coordinates, the canonical comparison acts by the
left pullback unit and restriction on each pure tensor.
Source: Stacks Project, Cohomology of Schemes, Tag 02KE. -/
theorem pushforwardBaseChangeMap_affineChartTensor
    {X Y X' Y' : Scheme.{0}}
    (p : X ⟶ Y) (p' : X' ⟶ Y') (a : X' ⟶ X) (b : Y' ⟶ Y)
    (w : p' ≫ b = a ≫ p) (N : X.Modules)
    (hqc : ((Scheme.Modules.pushforward p).obj N).IsQuasicoherent)
    (U : Y.affineOpens) (V : Y'.affineOpens) (h : V.1 ≤ b ⁻¹ᵁ U.1) :
    letI : Algebra Γ(Y, U.1) Γ(Y', V.1) := (b.appLE U.1 V.1 h).hom.toAlgebra
    ∃ e : Γ(Y', V.1) ⊗[Γ(Y, U.1)] Γ((Scheme.Modules.pushforward p).obj N, U.1) ≃ₗ[Γ(Y', V.1)]
        Γ((Scheme.Modules.pullback b).obj ((Scheme.Modules.pushforward p).obj N), V.1),
      (∀ s : Γ((Scheme.Modules.pushforward p).obj N, U.1),
        e (1 ⊗ₜ[Γ(Y, U.1)] s) = sectionUnitOn b ((Scheme.Modules.pushforward p).obj N) U.1 V.1 h s) ∧
      IsPushforwardBaseChangeChartTensor p p' a b w N U.1 V.1 h
        (((Scheme.Modules.pushforwardBaseChangeMap p p' a b w N).val.app (Opposite.op V.1)).hom.comp e.toLinearMap) :=
  pushforwardBaseChangeMap_affineChartTensor_aux p p' a b w N hqc U V h

example
    {X Y X' Y' : Scheme.{0}}
    (p : X ⟶ Y) (p' : X' ⟶ Y') (a : X' ⟶ X) (b : Y' ⟶ Y)
    (w : p' ≫ b = a ≫ p) (N : X.Modules)
    (hqc : ((Scheme.Modules.pushforward p).obj N).IsQuasicoherent)
    (U : Y.affineOpens) (V : Y'.affineOpens) (h : V.1 ≤ b ⁻¹ᵁ U.1) :
    letI : Algebra Γ(Y, U.1) Γ(Y', V.1) := (b.appLE U.1 V.1 h).hom.toAlgebra
    ∃ e : Γ(Y', V.1) ⊗[Γ(Y, U.1)] Γ((Scheme.Modules.pushforward p).obj N, U.1) ≃ₗ[Γ(Y', V.1)]
        Γ((Scheme.Modules.pullback b).obj ((Scheme.Modules.pushforward p).obj N), V.1),
      (∀ s : Γ((Scheme.Modules.pushforward p).obj N, U.1),
        e (1 ⊗ₜ[Γ(Y, U.1)] s) = sectionUnitOn b ((Scheme.Modules.pushforward p).obj N) U.1 V.1 h s) ∧
      IsPushforwardBaseChangeChartTensor p p' a b w N U.1 V.1 h
        (((Scheme.Modules.pushforwardBaseChangeMap p p' a b w N).val.app (Opposite.op V.1)).hom.comp e.toLinearMap) :=
  pushforwardBaseChangeMap_affineChartTensor p p' a b w N hqc U V h

/-- Bijective geometric section tensor maps on affine chart pairs make
the canonical comparison invertible.
Source: Stacks Project, Cohomology of Schemes, Tag 02KE, and locality of sheaf isomorphisms. -/
theorem pushforwardBaseChangeMap_isIso_of_affineChartTensor
    {X Y X' Y' : Scheme.{0}}
    (p : X ⟶ Y) (p' : X' ⟶ Y') (a : X' ⟶ X) (b : Y' ⟶ Y)
    (w : p' ≫ b = a ≫ p) (N : X.Modules)
    (hcharts : ∀ (U : Y.affineOpens) (V : Y'.affineOpens) (h : V.1 ≤ b ⁻¹ᵁ U.1),
      letI : Algebra Γ(Y, U.1) Γ(Y', V.1) := (b.appLE U.1 V.1 h).hom.toAlgebra
      ∃ e : Γ(Y', V.1) ⊗[Γ(Y, U.1)] Γ((Scheme.Modules.pushforward p).obj N, U.1) ≃ₗ[Γ(Y', V.1)]
          Γ((Scheme.Modules.pullback b).obj ((Scheme.Modules.pushforward p).obj N), V.1),
        IsPushforwardBaseChangeChartTensor p p' a b w N U.1 V.1 h
          (((Scheme.Modules.pushforwardBaseChangeMap p p' a b w N).val.app (Opposite.op V.1)).hom.comp e.toLinearMap))
    (hTensor : ∀ (U : Y.affineOpens) (V : Y'.affineOpens) (h : V.1 ≤ b ⁻¹ᵁ U.1),
      letI : Algebra Γ(Y, U.1) Γ(Y', V.1) := (b.appLE U.1 V.1 h).hom.toAlgebra
      ∃ t : Γ(Y', V.1) ⊗[Γ(Y, U.1)] Γ((Scheme.Modules.pushforward p).obj N, U.1) →ₗ[Γ(Y', V.1)]
        Γ((Scheme.Modules.pushforward p').obj ((Scheme.Modules.pullback a).obj N), V.1),
        IsPushforwardBaseChangeChartTensor p p' a b w N U.1 V.1 h t ∧ Function.Bijective t) :
    IsIso (Scheme.Modules.pushforwardBaseChangeMap p p' a b w N) :=
  pushforwardBaseChangeMap_isIso_of_affineChartTensor_aux p p' a b w N hcharts hTensor

example
    {X Y X' Y' : Scheme.{0}}
    (p : X ⟶ Y) (p' : X' ⟶ Y') (a : X' ⟶ X) (b : Y' ⟶ Y)
    (w : p' ≫ b = a ≫ p) (N : X.Modules)
    (hcharts : ∀ (U : Y.affineOpens) (V : Y'.affineOpens) (h : V.1 ≤ b ⁻¹ᵁ U.1),
      letI : Algebra Γ(Y, U.1) Γ(Y', V.1) := (b.appLE U.1 V.1 h).hom.toAlgebra
      ∃ e : Γ(Y', V.1) ⊗[Γ(Y, U.1)] Γ((Scheme.Modules.pushforward p).obj N, U.1) ≃ₗ[Γ(Y', V.1)]
          Γ((Scheme.Modules.pullback b).obj ((Scheme.Modules.pushforward p).obj N), V.1),
        IsPushforwardBaseChangeChartTensor p p' a b w N U.1 V.1 h
          (((Scheme.Modules.pushforwardBaseChangeMap p p' a b w N).val.app (Opposite.op V.1)).hom.comp e.toLinearMap))
    (hTensor : ∀ (U : Y.affineOpens) (V : Y'.affineOpens) (h : V.1 ≤ b ⁻¹ᵁ U.1),
      letI : Algebra Γ(Y, U.1) Γ(Y', V.1) := (b.appLE U.1 V.1 h).hom.toAlgebra
      ∃ t : Γ(Y', V.1) ⊗[Γ(Y, U.1)] Γ((Scheme.Modules.pushforward p).obj N, U.1) →ₗ[Γ(Y', V.1)]
        Γ((Scheme.Modules.pushforward p').obj ((Scheme.Modules.pullback a).obj N), V.1),
        IsPushforwardBaseChangeChartTensor p p' a b w N U.1 V.1 h t ∧ Function.Bijective t) :
    IsIso (Scheme.Modules.pushforwardBaseChangeMap p p' a b w N) :=
  pushforwardBaseChangeMap_isIso_of_affineChartTensor p p' a b w N hcharts hTensor

end HodgeLean.Foundations.Library.BaseChange
