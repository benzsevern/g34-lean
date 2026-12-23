module

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
public import Mathlib.Topology.Homeomorph.Lemmas

@[expose] public section

/-! # Ambient and based transport for punctured configurations -/

set_option maxHeartbeats 400000
noncomputable section

namespace HodgeLean.Foundations.Program.G34Native

/-- A homeomorphism of ambient spaces restricts to the complements of corresponding marks. -/
def peripheralComplementHomeomorph {X Y ι : Type} [TopologicalSpace X]
    [TopologicalSpace Y] (b : ι → X) (e : X ≃ₜ Y) :
    {x : X // x ∉ Set.range b} ≃ₜ {y : Y // y ∉ Set.range (e ∘ b)} where
  toFun x := ⟨e x, by
    rintro ⟨i, hi⟩
    exact x.2 ⟨i, e.injective hi⟩⟩
  invFun y := ⟨e.symm y, by
    rintro ⟨i, hi⟩
    apply y.2
    exact ⟨i, (congrArg e hi).trans (e.apply_symm_apply y)⟩⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x)
  right_inv y := Subtype.ext (e.apply_symm_apply y)
  continuous_toFun := (e.continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (e.symm.continuous.comp continuous_subtype_val).subtype_mk _

/-- Mapping two arcs preserves their literal adjacent-loop class, including its orientation. -/
theorem peripheral_adjacent_class_map {X Y : Type} [TopologicalSpace X]
    [TopologicalSpace Y] {x z : X} (P Q : Path x z) (f : C(X, Y)) :
    FundamentalGroup.fromPath ⟦(P.map f.continuous).trans (Q.map f.continuous).symm⟧ =
      FundamentalGroup.map f x (FundamentalGroup.fromPath ⟦P.trans Q.symm⟧) := by
  change FundamentalGroup.fromPath ⟦(P.map f.continuous).trans (Q.map f.continuous).symm⟧ =
    FundamentalGroup.fromPath ⟦(P.trans Q.symm).map f.continuous⟧
  rw [Path.map_trans, Path.map_symm]

/-- The adjacent-loop equation also retains a specified target base point. -/
theorem peripheral_adjacent_class_mapOfEq {X Y : Type} [TopologicalSpace X]
    [TopologicalSpace Y] {x z : X} {y : Y} (P Q : Path x z)
    (f : C(X, Y)) (hy : f x = y) :
    FundamentalGroup.fromPath
        ⟦((P.map f.continuous).cast hy.symm rfl).trans
          ((Q.map f.continuous).cast hy.symm rfl).symm⟧ =
      FundamentalGroup.mapOfEq f hy (FundamentalGroup.fromPath ⟦P.trans Q.symm⟧) := by
  rw [FundamentalGroup.mapOfEq_apply]
  change FundamentalGroup.fromPath
      ⟦((P.map f.continuous).cast hy.symm rfl).trans
        ((Q.map f.continuous).cast hy.symm rfl).symm⟧ =
    FundamentalGroup.fromPath ⟦((P.trans Q.symm).map f.continuous).cast hy.symm hy.symm⟧
  rw [Path.map_trans, ← Path.map_symm]
  rfl

#print axioms peripheral_adjacent_class_mapOfEq
#print axioms peripheralComplementHomeomorph
#print axioms peripheral_adjacent_class_map

end HodgeLean.Foundations.Program.G34Native
