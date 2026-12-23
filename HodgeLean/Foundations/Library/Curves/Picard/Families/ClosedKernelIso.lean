module

public import HodgeLean.Foundations.Library.Curves.Picard.Families.IdealIsoClassification

@[expose] public section

/-! # Actual immersion kernel transport through ambient scheme isomorphisms
-/

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace HodgeLean.Foundations.Curves.Picard.Families
universe u
set_option maxHeartbeats 200000
set_option synthInstance.maxHeartbeats 200000

theorem closed_kernel_iso {X Y Z : Scheme.{u}} (i : X ⟶ Y)
    [IsClosedImmersion i] (e : Z ≅ Y) :
    (i ≫ e.inv).ker = i.ker.comap e.hom := by
  have h : pullback.fst e.hom i = pullback.snd e.hom i ≫ (i ≫ e.inv) := by
    rw [← pullback.condition_assoc]
    simp
  rw [← Scheme.IdealSheafData.ker_fst_of_isClosedImmersion, h]
  exact (Scheme.Hom.ker_comp_of_isIso (pullback.snd e.hom i) (i ≫ e.inv)).symm

end HodgeLean.Foundations.Curves.Picard.Families
