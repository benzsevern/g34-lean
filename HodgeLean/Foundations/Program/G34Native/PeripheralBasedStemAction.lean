module

public import HodgeLean.Foundations.Program.G34Native.PeripheralAnnulusFixedLoops

@[expose] public section

/-! # Exact stem differences for induced peripheral loop actions -/
set_option maxHeartbeats 400000
noncomputable section
open CategoryTheory
namespace HodgeLean.Foundations.Program.G34Native

/-- Changing a stem to the same circle retains its exact common conjugator.
Source: Hatcher, Algebraic Topology, §1.1, change of base point along a path. -/
theorem peripheral_stem_difference_action {X : Type} [TopologicalSpace X]
    {y z : X} (k l : Path y z) (c : Path z z) :
    FundamentalGroup.fromPath ⟦l.trans (c.trans l.symm)⟧ =
      (FundamentalGroup.fromPath ⟦l.trans k.symm⟧)⁻¹ *
        FundamentalGroup.fromPath ⟦k.trans (c.trans k.symm)⟧ *
          FundamentalGroup.fromPath ⟦l.trans k.symm⟧ := by
  let K : FundamentalGroupoid.mk y ⟶ FundamentalGroupoid.mk z := ⟦k⟧
  let L : FundamentalGroupoid.mk y ⟶ FundamentalGroupoid.mk z := ⟦l⟧
  let C : FundamentalGroupoid.mk z ⟶ FundamentalGroupoid.mk z := ⟦c⟧
  apply End.ext
  change L ≫ C ≫ Groupoid.inv L =
    (L ≫ Groupoid.inv K) ≫ (K ≫ C ≫ Groupoid.inv K) ≫ Groupoid.inv (L ≫ Groupoid.inv K)
  simp [Groupoid.inv_eq_inv, Category.assoc]

/-- For a pointwise fixed peripheral circle, the induced based action is exactly
conjugation by the retained difference between the mapped and original stems. -/
theorem PeripheralBasedHomeomorph.induced_stem_circle {r : ℕ}
    {b : Fin r → OnePoint ℂ} {y z : {v : OnePoint ℂ // v ∉ Set.range b}}
    (E : PeripheralBasedHomeomorph b y) (hz : E.punctured z = z)
    (k : Path y z) (c : Path z z)
    (hc : ∀ t, E.sphere (c t : OnePoint ℂ) = c t) :
    E.induced (FundamentalGroup.fromPath ⟦k.trans (c.trans k.symm)⟧) =
      (FundamentalGroup.fromPath
        ⟦((k.map E.punctured.continuous).cast E.punctured_base.symm hz.symm).trans k.symm⟧)⁻¹ *
      FundamentalGroup.fromPath ⟦k.trans (c.trans k.symm)⟧ *
        FundamentalGroup.fromPath
          ⟦((k.map E.punctured.continuous).cast E.punctured_base.symm hz.symm).trans k.symm⟧ := by
  rw [← peripheral_stem_difference_action k
    ((k.map E.punctured.continuous).cast E.punctured_base.symm hz.symm) c]
  rw [PeripheralBasedHomeomorph.induced, FundamentalGroup.mapOfEq_apply]
  change FundamentalGroup.fromPath
    ⟦((k.trans (c.trans k.symm)).map E.punctured.continuous).cast
      E.punctured_base.symm E.punctured_base.symm⟧ = FundamentalGroup.fromPath ⟦_⟧
  apply congrArg (fun p : Path y y => FundamentalGroup.fromPath ⟦p⟧)
  rw [Path.map_trans, Path.map_trans, ← Path.map_symm]
  have hcmap : c.map E.punctured.continuous = c.cast hz hz := by
    apply Path.ext
    funext t
    apply Subtype.ext
    exact hc t
  rw [hcmap]
  rfl

end HodgeLean.Foundations.Program.G34Native
