module

public import HodgeLean.Foundations.Library.BaseChange.DoubleCechFirstQuadrant

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory
namespace AlgebraicGeometry.Scheme.Modules
universe u
variable {A : Type u} [CommRing A] {Y : Scheme.{u}}
    (g : Y ⟶ Spec (.of A)) (M : Y.Modules) (K : Y.OrderedAffineCover)

/-- Extension by zero of the native concentrated row has no nonzero vertical degrees. -/
theorem orderedCechRowBicomplex_vertical_zero
    (a b : ℤ) (hb : b ≠ 0) :
    Limits.IsZero (((orderedCechRowBicomplex g M K).X a).X b) := by
  by_cases ha : a < 0
  · exact orderedCechRowBicomplex_firstQuadrant g M K a b (Or.inl ha)
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ a by omega)
    let B := orderedCechRowBicomplexNat g M K
    let T := ((ComplexShape.embeddingUpNat.extendFunctor (ModuleCat.{u} A)).mapHomologicalComplex
      (ComplexShape.up ℕ)).obj B
    have hz : Limits.IsZero (((B.X n).extend ComplexShape.embeddingUpNat).X b) := by
      by_cases hbneg : b < 0
      · apply HomologicalComplex.isZero_extend_X
        intro m
        change (m : ℤ) ≠ b
        omega
      · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ b by omega)
        have hs : Limits.IsZero ((B.X n).X m) := by
          change Limits.IsZero
            (((HomologicalComplex.single (ModuleCat.{u} A) (ComplexShape.up ℕ) 0).obj
              ((orderedCechComplexNat g M K).X n)).X m)
          exact HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℕ) 0 _ m
            (by omega)
        exact hs.of_iso ((B.X n).extendXIso ComplexShape.embeddingUpNat
          (i := m) (i' := (m : ℤ)) rfl)
    exact hz.of_iso ((HomologicalComplex.eval _ _ b).mapIso
      (T.extendXIso ComplexShape.embeddingUpNat (i := n) (i' := (n : ℤ)) rfl))

#print axioms orderedCechRowBicomplex_vertical_zero
end AlgebraicGeometry.Scheme.Modules
