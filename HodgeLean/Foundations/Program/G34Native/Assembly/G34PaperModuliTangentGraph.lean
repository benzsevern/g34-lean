module

public import HodgeLean.Foundations.Program.G34Native.Assembly.G34PaperModuliTangentGraphProofs
public import HodgeLean.Foundations.Program.G34Native.Assembly.G34PaperModuliTangentGraphBasic
public import Mathlib.Data.Quot

/-! # Polarized graph lifts in paired character bases

The marked graph comparison follows from first-order PEL classification
with ordered level and the persistence of the local theta type.
-/

@[expose] public section

open AlgebraicGeometry
open HodgeLean.Foundations.Library.Families.WeilModuli

namespace HodgeLean.Foundations.Program.G34Native.G34PaperModuliTangentGraph

open G34PaperModuliTangentSupport G34PaperHmwc G34PaperModuli HodgeLean.Papers

local notation "SquareZero[" V "]" => TrivSqZeroExt ℂ V

section DeformationComparison

variable {sig N n : ℕ} {δ : Fin (2 * sig) → ℕ} [∀ i, NeZero (δ i)]

local notation "WeilPairFor[" a "," b "]" =>
  WeilPair (QuadraticAlgebra ℤ a b) star sig (2 * sig) (N + 1) n
local notation "Theta" => PolarisedAbelianScheme.ThetaTypeLocally (N := N) (n := n) δ
local notation "PELPair[" a "," b "]" => WeilPairFor[a, b] Theta
/-- The first-order PEL comparison for the marked Weil tangent assembly, with the symmetric presenting
line and ordered level retained. Source: G34 v1.5 §2.1 (checked against source). For the PEL
classification, see Lan (2021), *Arithmetic compactifications of PEL-type Shimura varieties*, Cor.
2.2.4.10–12 and Thm. 2.2.4.13 (checked against source). -/
theorem pointedWeilPairClasses_equiv_pairedGraphs_withoutTheta
    {n : ℕ} (hn : 3 ≤ n) (D : MarkedFibres n) :
    let origin : wtr_Domain 4 := ⟨0, wtr_zero_mem 4⟩
    let u := objPair D.obj D.thetaType D.w origin
    PointedWeilPairGraphComparison (-3) 0 (forgetTheta u) :=
  pointedWeilPairClasses_equiv_pairedGraphs_withoutTheta_aux hn D

#print axioms pointedWeilPairClasses_equiv_pairedGraphs_withoutTheta

end DeformationComparison

end HodgeLean.Foundations.Program.G34Native.G34PaperModuliTangentGraph
