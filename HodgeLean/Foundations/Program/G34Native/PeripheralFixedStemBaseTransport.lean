module

public import HodgeLean.Foundations.Program.G34Native.PeripheralFixedPathMap
public import HodgeLean.Foundations.Program.G34Native.PeripheralStandardModelTransport

@[expose] public section

/-! # The common transport loop on a fixed local stem -/
set_option maxHeartbeats 400000
noncomputable section
open CategoryTheory
namespace HodgeLean.Foundations.Program.G34Native

/-- A fixed local stem contributes only the difference of the mapped and original
base connectors, with that loop preceding the retained stem. -/
theorem peripheral_fixed_stem_base_transport {X : Type} [TopologicalSpace X]
    (f : C(X, X)) {o v z : X} (ho : f o = o) (hv : f v = v) (hz : f z = z)
    (t : Path o v) (k : Path v z) (hk : ∀ u, f (k u) = k u) :
    (((t.trans k).map f.continuous).cast ho.symm hz.symm).Homotopic
      ((((t.map f.continuous).cast ho.symm hv.symm).trans t.symm).trans (t.trans k)) := by
  rw [Path.map_trans, Path.cast_trans _ _ ho.symm hv.symm hz.symm,
    peripheral_path_map_fixed f hv hz k hk]
  suffices heq : (⟦((t.map f.continuous).cast ho.symm hv.symm).trans k⟧ :
      Path.Homotopic.Quotient o z) =
      ⟦(((t.map f.continuous).cast ho.symm hv.symm).trans t.symm).trans (t.trans k)⟧ from
    Quotient.exact heq
  let T : FundamentalGroupoid.mk o ⟶ FundamentalGroupoid.mk v := ⟦t⟧
  let Q : FundamentalGroupoid.mk o ⟶ FundamentalGroupoid.mk v :=
    ⟦(t.map f.continuous).cast ho.symm hv.symm⟧
  let K : FundamentalGroupoid.mk v ⟶ FundamentalGroupoid.mk z := ⟦k⟧
  change Q ≫ K = (Q ≫ Groupoid.inv T) ≫ T ≫ K
  simp [Groupoid.inv_eq_inv, Category.assoc]

end HodgeLean.Foundations.Program.G34Native
