module

public import HodgeLean.Foundations.Motives.CorrespondenceNaturalCochainCutoffLift

@[expose] public section

/-! # The actual cutoff factorization recovers the original cochain map
-/
noncomputable section
open CategoryTheory CategoryTheory.Limits
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 200000
set_option maxRecDepth 4000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

/-- Composing the supported cutoff factorization with the actual inclusion gives the original map. -/
theorem naturalCochainCutoffLift_inclusion {D : Type*} [Category* D]
    [HasZeroMorphisms D] [HasZeroObject D] (K L : CochainComplex D ℕ) (p : ℕ)
    (hK : ∀ i : ℕ, i < p → IsZero (K.X i)) (f : K ⟶ L) :
    naturalCochainCutoffLift K L p hK f ≫ naturalCochainCutoffInclusion L p = f := by
  apply HomologicalComplex.Hom.ext
  funext n
  rw [HomologicalComplex.comp_f]
  let e : (ComplexShape.up ℕ).Embedding (ComplexShape.up ℕ) :=
    ComplexShape.embeddingUp'Add (1 : ℕ) p
  letI : e.IsTruncGE := deRhamUpNatCutoffIsTruncGE p
  have hLift : e.HasLift (HomologicalComplex.restrictionMap f e) := by
    intro j hj i hi
    have hip : i < p := by
      by_contra h
      apply ComplexShape.Embedding.BoundaryGE.notMem (e := e) hj hi (i - p)
      change i - p + p = i
      omega
    exact (hK i hip).eq_of_src _ _
  by_cases hn : ∃ j : ℕ, j + p = n
  · obtain ⟨j, rfl⟩ := hn
    change (e.liftExtend (HomologicalComplex.restrictionMap f e) hLift).f (j + p) ≫
      (HomologicalComplex.stupidTruncInclusion L e).f (j + p) = f.f (j + p)
    have he : e.f j = j + p := rfl
    rw [e.liftExtend_f _ _ he, HomologicalComplex.stupidTruncInclusion_f L e he]
    simp only [HomologicalComplex.restrictionXIso, eqToIso_refl, Iso.refl_inv,
      Category.id_comp, HomologicalComplex.restrictionMap_f,
      HomologicalComplex.stupidTruncXIso, Iso.trans_hom, Iso.refl_hom,
      Category.comp_id, Category.assoc, Iso.inv_hom_id, Iso.inv_hom_id_assoc]
    change (𝟙 (K.X (j + p))) ≫ f.f (j + p) = f.f (j + p)
    exact Category.id_comp _
  · have hnp : n < p := by
      by_contra h
      exact hn ⟨n - p, by omega⟩
    exact (hK n hnp).eq_of_src _ _

end HodgeLean.Foundations.Motives
