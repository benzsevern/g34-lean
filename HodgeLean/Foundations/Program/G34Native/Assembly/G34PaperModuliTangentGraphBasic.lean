module

public import HodgeLean.Foundations.Program.G34Native.Assembly.G34PaperModuliTangentGraphDefs
public import Mathlib.Data.Quot
import HodgeLean.Foundations.Program.G34Native.G34PaperModuliTangentThetaPersist

/-! # Theta-type persistence on pointed lifts and the graph comparison transport

The theta type of a pointed square-zero lift follows from its marked reduction, so the
levelled graph comparison transports across the theta-type refinement.
-/

@[expose] public section

open AlgebraicGeometry
open HodgeLean.Foundations.Library.Families.WeilModuli

namespace HodgeLean.Foundations.Program.G34Native.G34PaperModuliTangentGraph

open G34PaperModuliTangentSupport

local notation "SquareZero[" V "]" => TrivSqZeroExt ℂ V

section DeformationComparison

variable {sig N n : ℕ} {δ : Fin (2 * sig) → ℕ} [∀ i, NeZero (δ i)]

local notation "WeilPairFor[" a "," b "]" =>
  WeilPair (QuadraticAlgebra ℤ a b) star sig (2 * sig) (N + 1) n
local notation "Theta" => PolarisedAbelianScheme.ThetaTypeLocally (N := N) (n := n) δ
local notation "PELPair[" a "," b "]" => WeilPairFor[a, b] Theta

/-- Lift the theta-type property from the marked reduction of a pointed Weil pair. Source: Mumford
(1966), *On the equations defining abelian varieties I*, §1 (citation not checked against the text).
See also Lan (2021), *Arithmetic compactifications of PEL-type Shimura varieties*, Rem. 1.3.2.17 and
Cor. 1.3.1.12 (citation not checked against the text). -/
theorem thetaTypeLocally_of_pointed_trivSqZeroExt
    {a b : ℤ} (u : PELPair[a, b] ℂ)
    (V : Type) [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
    [Module ℂᵐᵒᵖ V] [IsCentralScalar ℂ V] (v : PointedWeilPairs (forgetTheta u) V) :
    Theta (SquareZero[V]) v.1.1.val := by
  obtain ⟨c, hpb, -⟩ := v.2
  exact G34PaperModuliTangentThetaPersist.thetaTypeLocally_of_trivSqZeroExt_fst
    δ V v.1.1.val u.1.val c hpb u.1.prop

private def forgetPointedTheta {a b : ℤ} {u : PELPair[a, b] ℂ}
    {V : Type} [AddCommGroup V] [Module ℂ V] [Module ℂᵐᵒᵖ V] [IsCentralScalar ℂ V]
    (v : PointedWeilPairs u V) : PointedWeilPairs (forgetTheta u) V :=
  ⟨forgetTheta v.1, v.2⟩

private def forgetThetaEquiv {a b : ℤ} (u : PELPair[a, b] ℂ)
    (V : Type) [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
    [Module ℂᵐᵒᵖ V] [IsCentralScalar ℂ V] :
    PointedWeilPairClasses u V ≃ PointedWeilPairClasses (forgetTheta u) V where
  toFun := Quot.map forgetPointedTheta (by
    intro x y h
    exact h)
  invFun := Quot.map
    (fun v : PointedWeilPairs (forgetTheta u) V ↦
      (⟨⟨⟨v.1.1.val, thetaTypeLocally_of_pointed_trivSqZeroExt u V v⟩, v.1.2⟩, v.2⟩ :
        PointedWeilPairs u V))
    (by
      intro x y h
      exact h)
  left_inv x := Quot.inductionOn x fun ⟨⟨⟨_, _⟩, _⟩, _⟩ ↦ rfl
  right_inv x := Quot.inductionOn x fun ⟨⟨⟨_, _⟩, _⟩, _⟩ ↦ rfl

/-- Transport the levelled graph comparison across the theta-type refinement.
The coefficient pullback keeps the same underlying polarized Weil morphism.
Source: G34 v1.5 §2.1, subsec:moduli l.149-150 (checked against source): points of the moduli are
polarized Weil-type abelian varieties with level structure; the theta-type refinement is the
`PolarisedAbelianScheme.Satisfying` condition of the FLT port at 6e837e75, and its persistence on
pointed lifts is `thetaTypeLocally_of_pointed_trivSqZeroExt`. -/
theorem graphComparison_of_withoutTheta {a b : ℤ} (u : PELPair[a, b] ℂ)
    (h : PointedWeilPairGraphComparison a b (forgetTheta u)) :
    PointedWeilPairGraphComparison a b u := by
  obtain ⟨γ, hmap⟩ := h
  refine ⟨fun V ↦ (forgetThetaEquiv u V).trans (γ V), ?_⟩
  intro V W _ _ _ _ _ _ _ _ _ _ φ v w hpb
  exact hmap V W φ (forgetPointedTheta v) (forgetPointedTheta w) hpb

#print axioms thetaTypeLocally_of_pointed_trivSqZeroExt
#print axioms graphComparison_of_withoutTheta

end DeformationComparison

end HodgeLean.Foundations.Program.G34Native.G34PaperModuliTangentGraph
