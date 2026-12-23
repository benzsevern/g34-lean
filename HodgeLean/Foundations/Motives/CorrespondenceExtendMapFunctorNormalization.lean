module

public import HodgeLean.Foundations.Motives.CorrespondenceExtendMapNaturality
public import HodgeLean.Foundations.Library.Topology.RationalSheafComparisonExtend

@[expose] public section

/-! # Applying an additive functor to an extended mapped complex morphism
-/
noncomputable section
open CategoryTheory
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 200000
set_option maxRecDepth 4000

set_option backward.isDefEq.respectTransparency false in
/-- An extended mapped morphism has the canonical extension normalization after applying another additive functor. -/
theorem map_extendMappedComplexHom_normalization
    {C D E : Type*} [Category* C] [Category* D] [Category* E]
    [Abelian C] [Abelian D] [Abelian E]
    (F : C ⥤ D) (G : D ⥤ E) [F.Additive] [G.Additive]
    {K : CochainComplex D ℕ} {L : CochainComplex C ℕ}
    (u : K ⟶ (F.mapHomologicalComplex (.up ℕ)).obj L) :
    (G.mapHomologicalComplex (.up ℤ)).map (extendMappedComplexHom F ComplexShape.embeddingUpNat u) ≫
        (HomologicalComplex.mapExtendCanonicalIso (F ⋙ G) L ComplexShape.embeddingUpNat).hom =
      (HomologicalComplex.mapExtendCanonicalIso G K ComplexShape.embeddingUpNat).hom ≫
        HomologicalComplex.extendMap ((G.mapHomologicalComplex (.up ℕ)).map u) ComplexShape.embeddingUpNat := by
  unfold extendMappedComplexHom
  rw [(G.mapHomologicalComplex (.up ℤ)).map_comp, HodgeLean.Topology.RationalSheafComparison.mapExtendCanonicalIso_comp F G L]
  simp only [Category.assoc, Iso.inv_hom_id_map_assoc]
  rw [HomologicalComplex.mapExtendCanonicalIso_naturality]

end HodgeLean.Foundations.Motives
