module

public import HodgeLean.Adapters.NormalConeB4Defs
public import HodgeLean.Adapters.NormalConeB2

@[expose] public section

/-! # Normal-cone specialization helpers
-/

set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 4000

noncomputable section
namespace HodgeLean.Adapters
open CategoryTheory Limits AlgebraicGeometry

universe u

def a3b4b_puncturedPoint (k : Type u) [Field k] (c : k) (hc : c ≠ 0) :
    Spec (CommRingCat.of k) ⟶ Spec (CommRingCat.of (LaurentPolynomial k)) :=
  Spec.map (CommRingCat.ofHom (LaurentPolynomial.eval₂ (RingHom.id k) (Units.mk0 c hc)))

theorem a3b4b_puncturedPoint_comp (k : Type u) [Field k] (c : k) (hc : c ≠ 0) :
    a3b4b_puncturedPoint k c hc ≫ a3b2_punctured k = a3b2_point k c := by
  rw [a3b4b_puncturedPoint, a3b2_punctured, a3b2_point, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  congr 2
  ext q
  · simp
  · simp

theorem a3b4b_puncturedPoint_toBase (k : Type u) [Field k] (c : k) (hc : c ≠ 0) :
    a3b4b_puncturedPoint k c hc ≫ a3b2_puncturedToBase k = 𝟙 _ := by
  rw [← a3b2_punctured_lineToBase, reassoc_of% a3b4b_puncturedPoint_comp, a3b2_point,
    a3b2_lineToBase, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  convert Spec.map_id (CommRingCat.of k)
  ext a
  simp

variable {k : Type u} [Field k] {X : Scheme.{u}} {p : X ⟶ Spec (CommRingCat.of k)}
  {I : X.IdealSheafData}

theorem a3b4b_punctured_ext (D : A3b2Deformation k X p I) {T : Scheme.{u}} (a₁ a₂ : T ⟶ D.M)
    (ℓ : T ⟶ Spec (CommRingCat.of (LaurentPolynomial k)))
    (h₁ : a₁ ≫ D.toLine = ℓ ≫ a3b2_punctured k) (h₂ : a₂ ≫ D.toLine = ℓ ≫ a3b2_punctured k)
    (hX : a₁ ≫ D.toX = a₂ ≫ D.toX) : a₁ = a₂ := by
  have := a3b2_punctured_isIso D
  have h : pullback.lift a₁ ℓ h₁ = pullback.lift a₂ ℓ h₂ := by
    rw [← cancel_mono (a3b2_puncturedComparison D)]
    apply pullback.hom_ext
    · simp [a3b2_puncturedComparison, hX]
    · simp [a3b2_puncturedComparison]
  calc a₁ = pullback.lift a₁ ℓ h₁ ≫ pullback.fst _ _ := (pullback.lift_fst _ _ _).symm
    _ = pullback.lift a₂ ℓ h₂ ≫ pullback.fst _ _ := by rw [h]
    _ = a₂ := pullback.lift_fst _ _ _

theorem a3b4b_punctured_lift (D : A3b2Deformation k X p I) {T : Scheme.{u}} (a : T ⟶ X)
    (ℓ : T ⟶ Spec (CommRingCat.of (LaurentPolynomial k)))
    (h : a ≫ p = ℓ ≫ a3b2_puncturedToBase k) :
    ∃ m : T ⟶ D.M, m ≫ D.toX = a ∧ m ≫ D.toLine = ℓ ≫ a3b2_punctured k := by
  have := a3b2_punctured_isIso D
  have hc1 : a3b2_puncturedComparison D ≫ pullback.fst p (a3b2_puncturedToBase k) =
      pullback.fst D.toLine (a3b2_punctured k) ≫ D.toX := pullback.lift_fst _ _ _
  have hc2 : a3b2_puncturedComparison D ≫ pullback.snd p (a3b2_puncturedToBase k) =
      pullback.snd D.toLine (a3b2_punctured k) := pullback.lift_snd _ _ _
  refine ⟨pullback.lift a ℓ h ≫ inv (a3b2_puncturedComparison D) ≫ pullback.fst _ _, ?_, ?_⟩
  · rw [Category.assoc, Category.assoc, ← hc1, IsIso.inv_hom_id_assoc, pullback.lift_fst]
  · rw [Category.assoc, Category.assoc, pullback.condition, ← hc2, Category.assoc,
      IsIso.inv_hom_id_assoc, pullback.lift_snd_assoc]

end HodgeLean.Adapters
