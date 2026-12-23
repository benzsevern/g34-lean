module

public import HodgeLean.Foundations.Motives.CorrespondenceExteriorPort.NormalConeB5ImmersionCharts

@[expose] public section

/-! # Exterior product normalization helpers
-/


noncomputable section
namespace HodgeLean.Adapters
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace

set_option backward.isDefEq.respectTransparency false in

theorem a3b5_sourceOpen_holChart (X Y : Over (Spec ↧ℂ)) (i : Y ⟶ X)
    [IsClosedImmersion i.left] (A : Y.left.Opens) (m d : ℕ)
    [SmoothOfRelativeDimension d X.hom]
    [SmoothOfRelativeDimension m (A.ι ≫ Y.hom)]
    [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom]
    (z : ComplexPoint (openScheme Y A)) :
    ∃ e : OpenPartialHomeomorph (ComplexPoint X) ((Fin m → ℂ) × (Fin (d - m) → ℂ)),
      Point.map i (Point.map (openInclusion Y A) z) ∈ e.source ∧
      (∀ y ∈ e.source, y ∈ Set.range (Point.map i) ↔ (e y).2 = 0) ∧
      a3b4_IsHolChart X.hom e := by
  let B := closedImmersionSourceOpenTarget i.left A
  let O := openScheme X B
  let k : openScheme Y A ⟶ O :=
    Over.homMk (closedImmersionSourceOpenLift i.left A) (by
      change closedImmersionSourceOpenLift i.left A ≫ (B.ι ≫ X.hom) = A.ι ≫ Y.hom
      rw [← Category.assoc, closedImmersionSourceOpenLift_ι, Category.assoc, i.w])
  let j : O ⟶ X := openInclusion X B
  haveI : IsClosedImmersion k.left := inferInstanceAs
    (IsClosedImmersion (closedImmersionSourceOpenLift i.left A))
  haveI : Etale j.left := inferInstanceAs (Etale B.ι)
  haveI : SmoothOfRelativeDimension d O.hom := by
    change SmoothOfRelativeDimension d (B.ι ≫ X.hom)
    simpa only [Nat.zero_add] using smoothOfRelativeDimension_comp 0 d B.ι X.hom
  haveI : SmoothOfRelativeDimension m (openScheme Y A).hom :=
    inferInstanceAs (SmoothOfRelativeDimension m (A.ι ≫ Y.hom))
  have hS : Point.map j ⁻¹' Set.range (Point.map i) = Set.range (Point.map k) := by
    rw [range_map_of_closedImmersion i, range_map_of_closedImmersion k]
    ext a
    change (Point.map j a).underlying ∈ Set.range i.left ↔
      a.underlying ∈ Set.range (closedImmersionSourceOpenLift i.left A)
    rw [Point.underlying_map, range_closedImmersionSourceOpenLift]
    rfl
  obtain ⟨e, he, hflat, hhol⟩ := a3b5_lifted_closedImmersion_holChart O (openScheme Y A) X
    k j m d (isOpenEmbedding_map_open X B) (Set.range (Point.map i)) hS z
  refine ⟨e, ?_, hflat, hhol⟩
  have heq : k ≫ j = openInclusion Y A ≫ i := by
    apply Over.OverMorphism.ext
    exact closedImmersionSourceOpenLift_ι i.left A
  have hp := congrArg (fun t => Point.map t z) heq
  simpa only [Point.map_comp_apply] using hp ▸ he

#print axioms a3b5_sourceOpen_holChart
end HodgeLean.Adapters
