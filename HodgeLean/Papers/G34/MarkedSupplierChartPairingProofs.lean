module

public import HodgeLean.Papers.G34.MarkedSignedOccurrenceDegreesDefs
public import HodgeLean.Foundations.Program.G34Native.SupplierChartPairingOfSimple

/-! # Pairing of the marked supplier charts (proofs)

Proof of unit G4 (b).
-/

@[expose] public section

noncomputable section

open HodgeLean.Foundations HodgeLean.Foundations.Program HodgeLean.Papers

namespace HodgeLean.Papers.G34
open HodgeLean.Foundations.Program.G34Native
open MarkedSupplierProjectors

attribute [local instance] Classical.decEq

theorem markedRoots_real_aux (s : PrintedCoverIndex) :
    ∀ g ∈ OrderedSupplierRank.roots s, ∃ w : PrintedReflectionGroup, w * g * w⁻¹ = g⁻¹ := by
  intro g hg
  let root := (markedPrintedGeometricPrymFamily.cover s).root
  have hroot : root = s.tuple :=
    (congrArg GaloisCurveCover.root (markedPrintedGeometricPrymFamily_cover s)).trans
      (markedPrintedCover_marking s).1
  have hnMat : g34h_Nielsen (fun i => printedMatrix (root i)) := by
    rw [hroot]
    exact printedComponent_matrix_nielsen s.tuple s.component
  change g ∈ List.ofFn root at hg
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hg
  have hsquare : root i * root i = 1 := by
    apply printedMatrix_injective
    rw [map_mul, map_one]
    exact printedNielsen_matrix_sq root hnMat i
  exact ⟨1, by simpa only [one_mul, inv_one, mul_one] using
    (inv_eq_of_mul_eq_one_right hsquare).symm⟩

theorem markedRoots_prod_aux (s : PrintedCoverIndex) :
    (OrderedSupplierRank.roots s).prod = 1 := by
  let root := (markedPrintedGeometricPrymFamily.cover s).root
  have hroot : root = s.tuple :=
    (congrArg GaloisCurveCover.root (markedPrintedGeometricPrymFamily_cover s)).trans
      (markedPrintedCover_marking s).1
  have hn : b4_Nielsen root := by
    rw [hroot]
    exact b4_nielsen_of_sameComponent s.component printedMonodromy_nielsen
  exact hn.1

theorem markedSupplierChartPairing_nonempty_aux (b : support) :
    Nonempty (SupplierChartPairing (OrderedSupplierRank.chart b)) :=
  supplierChartPairing_of_real _ (markedRoots_real_aux printedCoverBase)
    (markedRoots_prod_aux printedCoverBase)

end HodgeLean.Papers.G34
