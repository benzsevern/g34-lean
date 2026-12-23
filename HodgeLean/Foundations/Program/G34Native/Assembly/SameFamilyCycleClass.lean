module

public import HodgeLean.Foundations.Program.G34Native.Assembly.Spread
public import HodgeLean.Foundations.Library.Hilbert.HilbertFibreCycle
import Other.AlgebraicGeometry.Cycle.ClassOnCycles

/-! # Effectiveness of restricted Hilbert fundamental cycles

Assembly from explicit premises.
Implication from the nonnegative coefficients of restricted fundamental cycles.
Assembly instrument: assumes the listed premises; it is not evidence that they hold.
-/

@[expose] public noncomputable section

open AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open HodgeLean.Foundations HodgeLean.Foundations.Program HodgeLean.RealDefs
open HodgeLean.Foundations.Library.Hilbert HodgeLean.Papers

namespace HodgeLean.Foundations.Program.G34Native.Spread

set_option maxHeartbeats 400000 in
/-- Assembly from explicit premises. Restricted Hilbert fibres have effective fundamental-cycle classes.
Source: G34 v1.5, §6, Lemma 6.1 (checked against source).
Assembly instrument: assumes the listed premises; it is not evidence that they hold. -/
theorem restrictedCycleClassEffective (A : g32t_Sixfold) [IsNoetherian A.X.left]
    [CompactSpace A.X.left] (J : A.X.left.IdealSheafData) :
    Spread.fibreCycleClass A (codimensionFundamentalCycle J (f1_weilDegree A)) ∈
      f1_effectiveClasses A (f1_weilDegree A) := by
  classical
  let d := f1_weilDegree A
  let cycle := codimensionFundamentalCycle J d
  let coefficients := compactCycleToFinsupp cycle.val
  change Finsupp.linearCombination ℤ
    (fun x ↦ if hx : Order.coheight x = d then cycleComponentSheafClass A.X x hx else 0)
      coefficients ∈ f1_effectiveClasses A d
  rw [Finsupp.linearCombination_apply]
  refine sum_mem fun x hx ↦ ?_
  have hcodim := cycle.property x (Finsupp.mem_support_iff.mp hx)
  have hgenerator : cycleComponentSheafClass A.X x hcodim ∈ f1_effectiveClasses A d :=
    AddSubmonoid.subset_closure ⟨x, hcodim, rfl⟩
  have hnonneg : 0 ≤ coefficients x := (codimensionFundamentalCycle_coefficients J d).1 x
  change coefficients x •
    (if hx : Order.coheight x = d then cycleComponentSheafClass A.X x hx else 0) ∈
      f1_effectiveClasses A d
  rw [dif_pos hcodim]
  have hsmul : coefficients x • cycleComponentSheafClass A.X x hcodim =
      (coefficients x).toNat • cycleComponentSheafClass A.X x hcodim :=
    (congrArg (fun n : ℤ ↦ n • cycleComponentSheafClass A.X x hcodim)
      (Int.toNat_of_nonneg hnonneg)).symm.trans (natCast_zsmul _ _)
  rw [hsmul]
  exact nsmul_mem hgenerator _

end HodgeLean.Foundations.Program.G34Native.Spread
