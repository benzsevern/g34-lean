module

public import HodgeLean.Foundations.Program.G34Native.Assembly.G34PaperModuliTangentSupportDefs
public import Mathlib.RingTheory.Ideal.Cotangent
public import HodgeLean.Foundations.Program.G34Native.Assembly.G34PaperHmwcDefs
import HodgeLean.Foundations.Program.G34Native.Assembly.G34PaperModuliTangentGraph
import HodgeLean.Foundations.Program.G34Native.Assembly.G34PaperModuliTangentMatrix
import HodgeLean.Foundations.Program.G34Native.Assembly.G34PaperModuliTangentPairs

/-! # Proof obligations for the marked Weil tangent comparison -/

@[expose] public section

open AlgebraicGeometry CategoryTheory NeronModelInfra

namespace HodgeLean.Foundations.Program.G34Native.G34PaperModuliTangentSupport

open HodgeLean.Foundations.Library.Families.WeilModuli
open HodgeLean.Papers G34PaperHmwc G34PaperModuli

local notation "CSpec" => Spec (CommRingCat.of ℂ)

section PointedComparison

variable {O : Type} [CommRing O] {conj : O → O} {sig g N n : ℕ}
  {δ : Fin g → ℕ} [∀ i, NeZero (δ i)] {Y : Scheme.{0}} {f : Y ⟶ CSpec}

local notation "Theta" => PolarisedAbelianScheme.ThetaTypeLocally (N := N) (n := n) δ
local notation "Pair" => WeilPair O conj sig g (N + 1) n Theta

set_option maxHeartbeats 400000 in
theorem paperOrigin_pointedWeilPairs_equiv_aux (hn : 3 ≤ n)
    (ptK : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ CSpec),
      Pair S → SchemeHomOver s f) (hFine : WeilPair.IsFineModuli O conj sig g (N + 1) n Theta Y f ptK)
    (u : Pair ℂ) (U : Y.Opens) (pt : CSpec ⟶ U.toScheme)
    (hpt : pt ≫ U.ι = (ptK ℂ (𝟙 CSpec) u).1) :
    PointedWeilPairComparison ptK u U pt :=
  G34PaperModuliTangentPairs.thetaWeilPair_classifyingComparison ptK hFine u U pt hpt

#print axioms paperOrigin_pointedWeilPairs_equiv_aux

end PointedComparison

set_option maxHeartbeats 400000 in
theorem paperOrigin_polarizedGraph_equiv_aux {n : ℕ} (hn : 3 ≤ n) (D : MarkedFibres n) :
    let origin : wtr_Domain 4 := ⟨0, wtr_zero_mem 4⟩
    let u := objPair D.obj D.thetaType D.w origin
    PolarizedGraphCoordinates (-3) 0 u := by
  intro origin u
  exact G34PaperModuliTangentGraph.polarizedGraphCoordinates_of_pairedGraphs (-3) 0 u
    (G34PaperModuliTangentGraph.graphComparison_of_withoutTheta u
      (G34PaperModuliTangentGraph.pointedWeilPairClasses_equiv_pairedGraphs_withoutTheta hn D))

#print axioms paperOrigin_polarizedGraph_equiv_aux

set_option maxHeartbeats 400000 in
theorem cotangentDual_equiv_matrix_of_tangentPoints_aux
    {X : Scheme.{0}} (f : X ⟶ CSpec) (pt : CSpec ⟶ X) (hpt : pt ≫ f = 𝟙 _)
    (s : ℕ) (h : NaturalMatrixCoordinates f pt s) :
    let R := X.presheaf.stalk (pt (IsLocalRing.closedPoint ℂ))
    let k := IsLocalRing.ResidueField R
    Nonempty ((IsLocalRing.CotangentSpace R →ₗ[k] k) ≃ₗ[k] Matrix (Fin s) (Fin s) k) := by
  exact G34PaperModuliTangentMatrix.cotangentDualMatrixEquiv f pt hpt s h

#print axioms cotangentDual_equiv_matrix_of_tangentPoints_aux

end HodgeLean.Foundations.Program.G34Native.G34PaperModuliTangentSupport
