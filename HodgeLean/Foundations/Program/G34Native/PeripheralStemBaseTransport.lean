module

public import HodgeLean.Foundations.Program.G34Native.PeripheralStemHomotopyCancellation

@[expose] public section

/-! # Transport of stem prefixes between regular base points -/
set_option maxHeartbeats 400000
noncomputable section
open CategoryTheory
namespace HodgeLean.Foundations.Program.G34Native

/-- Transport a local stem prefix while retaining the difference of the two
connecting paths as one common outer loop. -/
theorem peripheral_stem_prefix_base_transport {X : Type} [TopologicalSpace X]
    {o v z : X} (t t' : Path o v) (k q : Path v z) (l : Path v v)
    (h : q.Homotopic (l.trans k)) :
    (t'.trans q).Homotopic
      (((t'.trans t.symm).trans (t.trans (l.trans t.symm))).trans (t.trans k)) := by
  suffices heq : (⟦t'.trans q⟧ : Path.Homotopic.Quotient o z) =
      ⟦(((t'.trans t.symm).trans (t.trans (l.trans t.symm))).trans (t.trans k))⟧ from
    Quotient.exact heq
  let T : FundamentalGroupoid.mk o ⟶ FundamentalGroupoid.mk v := ⟦t⟧
  let T' : FundamentalGroupoid.mk o ⟶ FundamentalGroupoid.mk v := ⟦t'⟧
  let K : FundamentalGroupoid.mk v ⟶ FundamentalGroupoid.mk z := ⟦k⟧
  let Q : FundamentalGroupoid.mk v ⟶ FundamentalGroupoid.mk z := ⟦q⟧
  let L : FundamentalGroupoid.mk v ⟶ FundamentalGroupoid.mk v := ⟦l⟧
  have he : Q = L ≫ K := Quotient.sound h
  change T' ≫ Q = ((T' ≫ Groupoid.inv T) ≫ (T ≫ L ≫ Groupoid.inv T)) ≫ (T ≫ K)
  rw [he]
  simp [Groupoid.inv_eq_inv, Category.assoc]

/-- A continuous self-map fixing both bases transports a local prefix with
one explicit common loop, even when the connecting path crosses its support. -/
theorem peripheral_mapped_stem_prefix_base_transport {X : Type} [TopologicalSpace X]
    (f : C(X, X)) {o v z : X} (ho : f o = o) (hv : f v = v) (hz : f z = z)
    (t : Path o v) (k : Path v z) (l : Path v v)
    (h : ((k.map f.continuous).cast hv.symm hz.symm).Homotopic (l.trans k)) :
    (((t.trans k).map f.continuous).cast ho.symm hz.symm).Homotopic
      (((((t.map f.continuous).cast ho.symm hv.symm).trans t.symm).trans
        (t.trans (l.trans t.symm))).trans (t.trans k)) := by
  rw [Path.map_trans, Path.cast_trans _ _ ho.symm hv.symm hz.symm]
  exact peripheral_stem_prefix_base_transport t
    ((t.map f.continuous).cast ho.symm hv.symm) k
    ((k.map f.continuous).cast hv.symm hz.symm) l h

end HodgeLean.Foundations.Program.G34Native
