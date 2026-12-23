module

public import HodgeLean.Foundations.Library.Families.RelativeAbelianPolarizationDefs
public import Mathlib.RingTheory.Noetherian.Nilpotent
import HodgeLean.Ported.NYLL.SchemeTheory.Modules.Invertible.Invertible

@[expose] public section

/-! # Tensor factors and axis restrictions for the relative cube -/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
open HodgeLean.Foundations.Program
open scoped CategoryTheory.MonObj

universe u

namespace HodgeLean.Foundations.Library.Families.RelativeAbelianPolarization

/-- The tensor of four line pullbacks on the same test scheme.
Source: Lan (2021), §3.2, Proposition 3.2.3.1 (normalization checked against source). -/
def cubeTensor {S : Scheme.{u}} {X T : Over S} (L : X.left.Modules)
    (a b c d : T ⟶ X) : T.left.Modules :=
  let P (x : T ⟶ X) := (Scheme.Modules.pullback x.left).obj L
  (P a ⊗ P b) ⊗ (P c ⊗ P d)

example {S : Scheme.{u}} {X T : Over S} (L : X.left.Modules) (a : T ⟶ X) :
    let N := (Scheme.Modules.pullback a.left).obj L
    cubeTensor L a a a a = (N ⊗ N) ⊗ (N ⊗ N) := rfl

/-- Triviality along the three embeddings that set the other coordinates to the identity.
Source: Lan (2021), §3.2, Proposition 3.2.3.1 (checked against source). -/
def CubeAxesTrivial {S : Scheme.{u}} (A : RelativeAbelianScheme S)
    (D : ((A.total ⨯ A.total) ⨯ A.total).left.Modules) : Prop :=
  letI := A.group
  let U := (A.total ⨯ A.total) ⨯ A.total
  let i₁ : A.total ⟶ U := prod.lift (prod.lift (𝟙 A.total) 1) 1
  let i₂ : A.total ⟶ U := prod.lift (prod.lift 1 (𝟙 A.total)) 1
  let i₃ : A.total ⟶ U := prod.lift (prod.lift 1 1) (𝟙 A.total)
  Nonempty ((Scheme.Modules.pullback i₁.left).obj D ≅ 𝟙_ _) ∧
    Nonempty ((Scheme.Modules.pullback i₂.left).obj D ≅ 𝟙_ _) ∧
    Nonempty ((Scheme.Modules.pullback i₃.left).obj D ≅ 𝟙_ _)

example {S : Scheme.{u}} (A : RelativeAbelianScheme S) :
    CubeAxesTrivial A (𝟙_ _) :=
  ⟨⟨Scheme.Modules.pullbackUnitIso _⟩, ⟨Scheme.Modules.pullbackUnitIso _⟩,
    ⟨Scheme.Modules.pullbackUnitIso _⟩⟩

end HodgeLean.Foundations.Library.Families.RelativeAbelianPolarization
