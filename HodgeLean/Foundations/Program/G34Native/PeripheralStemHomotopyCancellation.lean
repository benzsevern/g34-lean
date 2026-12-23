module

public import HodgeLean.Foundations.Program.G34Native.PeripheralStemPrefixDifference
public import HodgeLean.Foundations.Program.G34Native.PeripheralCrossingStemDifference

@[expose] public section

/-! # Recovering retained stem homotopies from loop differences -/
set_option maxHeartbeats 400000
noncomputable section
open CategoryTheory
namespace HodgeLean.Foundations.Program.G34Native

/-- A based loop difference determines the homotopy of the original paths. -/
theorem peripheral_stem_homotopy_of_difference {X : Type} [TopologicalSpace X]
    {o z : X} (k q : Path o z) (u : Path o o)
    (h : FundamentalGroup.fromPath ⟦q.trans k.symm⟧ =
      FundamentalGroup.fromPath ⟦u⟧) :
    q.Homotopic (u.trans k) := by
  have he : (⟦q.trans k.symm⟧ : Path.Homotopic.Quotient o o) = ⟦u⟧ := by
    exact congrArg (fun e => e.asHom) h
  let K : FundamentalGroupoid.mk o ⟶ FundamentalGroupoid.mk z := ⟦k⟧
  let Q : FundamentalGroupoid.mk o ⟶ FundamentalGroupoid.mk z := ⟦q⟧
  let U : FundamentalGroupoid.mk o ⟶ FundamentalGroupoid.mk o := ⟦u⟧
  change Q ≫ Groupoid.inv K = U at he
  have he' := congrArg (fun p => p ≫ K) he
  have hq : (⟦q⟧ : Path.Homotopic.Quotient o z) = ⟦u.trans k⟧ := by
    change Q = U ≫ K
    simpa only [Category.assoc, Groupoid.inv_comp, Category.comp_id] using he'
  exact Quotient.exact hq

/-- Extending a crossing by two fixed stem portions retains a homotopy,
with the transported boundary loop as an explicit based prefix. -/
theorem peripheral_crossing_extended_stem_homotopy {X : Type} [TopologicalSpace X]
    {o x y z : X} (a : Path o x) (p q : Path x y) (b : Path y z)
    (c : Path y y) (h : (p.trans c).Homotopic q) :
    ((a.trans q).trans b).Homotopic
      (((a.trans p).trans (c.trans (a.trans p).symm)).trans ((a.trans p).trans b)) := by
  apply peripheral_stem_homotopy_of_difference
  exact peripheral_crossing_extended_stem_difference a p q b c h

/-- The loop-prefix criterion retains exactly the homotopy information. -/
theorem peripheral_stem_prefix_homotopy_iff {X : Type} [TopologicalSpace X]
    {o z : X} (k q : Path o z) (u : Path o o) :
    q.Homotopic (u.trans k) ↔
      FundamentalGroup.fromPath ⟦q.trans k.symm⟧ = FundamentalGroup.fromPath ⟦u⟧ :=
  ⟨peripheral_stem_prefix_difference k q u, peripheral_stem_homotopy_of_difference k q u⟩

#print axioms peripheral_crossing_extended_stem_homotopy
#print axioms peripheral_stem_prefix_homotopy_iff
#print axioms peripheral_stem_homotopy_of_difference
end HodgeLean.Foundations.Program.G34Native
