module

public import HodgeLean.Foundations.Program.SchoenTransferQ2RawNormalization

@[expose] public section

/-! The fixed global-section regrading and its naturality. -/
noncomputable section
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 2000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory TopologicalSpace AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open AlgebraicTopology.Singular HodgeLean.Topology.RationalSheafComparison
namespace HodgeLean.Foundations.Program.Q2

/-- Global sections and extension by zero use the canonical homology identifications. -/
def globalSectionsRegradeIso (X : TopCat.{0})
    (K : CochainComplex (TopCat.Sheaf AddCommGrpCat X) ℕ) (n : ℕ) :
    (TopCat.Sheaf.globalSectionsComplexInt X
      (K.extend ComplexShape.embeddingUpNat)).homology (n : ℤ) ≅
    (((TopCat.Sheaf.IsFlasque.BoundedBelowComplex.globalSectionsFunctor X).mapHomologicalComplex
      (.up ℕ)).obj K).homology n :=
  HomologicalComplex.homologyMapIso (HomologicalComplex.mapExtendCanonicalIso
      (TopCat.Sheaf.IsFlasque.BoundedBelowComplex.globalSectionsFunctor X)
      K ComplexShape.embeddingUpNat) (n : ℤ) ≪≫
    (((TopCat.Sheaf.IsFlasque.BoundedBelowComplex.globalSectionsFunctor X).mapHomologicalComplex
      (.up ℕ)).obj K).extendHomologyIso ComplexShape.embeddingUpNat (j := n) rfl

/-- Extension by zero preserves the naturality of the global-section comparison. -/
theorem globalSectionsRegradeIso_naturality (X : TopCat.{0})
    {K L : CochainComplex (TopCat.Sheaf AddCommGrpCat X) ℕ} (f : K ⟶ L) (n : ℕ) :
    HomologicalComplex.homologyMap
        (((TopCat.Sheaf.IsFlasque.BoundedBelowComplex.globalSectionsFunctor X).mapHomologicalComplex
          (.up ℤ)).map (HomologicalComplex.extendMap f ComplexShape.embeddingUpNat)) (n : ℤ) ≫
      (globalSectionsRegradeIso X L n).hom =
    (globalSectionsRegradeIso X K n).hom ≫
      HomologicalComplex.homologyMap
        (((TopCat.Sheaf.IsFlasque.BoundedBelowComplex.globalSectionsFunctor X).mapHomologicalComplex
          (.up ℕ)).map f) n := by
  dsimp only [globalSectionsRegradeIso, Iso.trans_hom, HomologicalComplex.homologyMapIso]
  rw [← Category.assoc, ← HomologicalComplex.homologyMap_comp,
    HomologicalComplex.mapExtendCanonicalIso_naturality,
    HomologicalComplex.homologyMap_comp, Category.assoc,
    HomologicalComplex.extendHomologyIso_hom_naturality]
  simp only [Category.assoc]

/-- The legacy global-section isomorphism has the canonical extension map as its hom. -/
theorem singularGlobalSectionsIso_hom (X : Over (Spec ↧ℂ)) :
    (HodgeLean.Foundations.globalSectionsSingularCochainComplexIntIsoExtendField ℚ X).hom =
      (HomologicalComplex.mapExtendCanonicalIso
        (TopCat.Sheaf.IsFlasque.BoundedBelowComplex.globalSectionsFunctor
          (TopCat.of (ComplexPoint X)))
        (singularCochainSheafComplex ℚ (TopCat.of (ComplexPoint X)))
        ComplexShape.embeddingUpNat).hom := by
  change (HomologicalComplex.mapExtendCanonicalIso
      (TopCat.Sheaf.IsFlasque.BoundedBelowComplex.globalSectionsFunctor
        (TopCat.of (ComplexPoint X)))
      (singularCochainSheafComplex ℚ (TopCat.of (ComplexPoint X)))
      ComplexShape.embeddingUpNat).hom ≫
    HomologicalComplex.extendMap (𝟙 _) ComplexShape.embeddingUpNat = _
  rw [HomologicalComplex.extendMap_id, Category.comp_id]

/-- The inverse canonical regrading commutes with maps on cohomology. -/
theorem globalSectionsRegradeIso_inv_naturality (Y : TopCat.{0})
    {K L : CochainComplex (TopCat.Sheaf AddCommGrpCat Y) ℕ} (f : K ⟶ L) (n : ℕ)
    (a : (((TopCat.Sheaf.IsFlasque.BoundedBelowComplex.globalSectionsFunctor Y).mapHomologicalComplex
      (.up ℕ)).obj K).homology n) :
    (globalSectionsRegradeIso Y L n).inv
        (HomologicalComplex.homologyMap
          (((TopCat.Sheaf.IsFlasque.BoundedBelowComplex.globalSectionsFunctor Y).mapHomologicalComplex
            (.up ℕ)).map f) n a) =
      HomologicalComplex.homologyMap
        (((TopCat.Sheaf.IsFlasque.BoundedBelowComplex.globalSectionsFunctor Y).mapHomologicalComplex
          (.up ℤ)).map (HomologicalComplex.extendMap f ComplexShape.embeddingUpNat)) (n : ℤ)
        ((globalSectionsRegradeIso Y K n).inv a) := by
  let eL := (globalSectionsRegradeIso Y L n).addCommGroupIsoToAddEquiv
  let eK := (globalSectionsRegradeIso Y K n).addCommGroupIsoToAddEquiv
  have H := ConcreteCategory.congr_hom (globalSectionsRegradeIso_naturality Y f n) (eK.symm a)
  change eL (HomologicalComplex.homologyMap
      (((TopCat.Sheaf.IsFlasque.BoundedBelowComplex.globalSectionsFunctor Y).mapHomologicalComplex
        (.up ℤ)).map (HomologicalComplex.extendMap f ComplexShape.embeddingUpNat)) (n : ℤ)
        (eK.symm a)) =
    HomologicalComplex.homologyMap
      (((TopCat.Sheaf.IsFlasque.BoundedBelowComplex.globalSectionsFunctor Y).mapHomologicalComplex
        (.up ℕ)).map f) n (eK (eK.symm a)) at H
  rw [AddEquiv.apply_symm_apply] at H
  have H' := congrArg eL.symm H
  rw [AddEquiv.symm_apply_apply] at H'
  exact H'.symm

/-- The topological comparison uses canonical inverse regrading of the raw section class. -/
theorem comparison_regrade_sections (Y : TopCat.{0})
    (hY : ∀ (x : Y) (U : Opens Y), x ∈ U →
      ∃ V : Opens Y, x ∈ V ∧ ContractibleSpace V ∧ V ≤ U)
    (n : ℕ) (v : Cohomology ℚ Y n) :
    comparison Y hY n v =
      resolutionCohomologyEquiv Y n
        (HomologicalComplex.homologyMap
          (((TopCat.Sheaf.IsFlasque.BoundedBelowComplex.globalSectionsFunctor Y).mapHomologicalComplex
            (.up ℤ)).map (HomologicalComplex.extendMap
              (singularToConstantInjectiveResolution Y hY) ComplexShape.embeddingUpNat)) (n : ℤ)
          ((globalSectionsRegradeIso Y (singularCochainSheafComplex ℚ Y) n).inv
            (HomologicalComplex.homologyMap (topOpenToGlobalSingularCochainSheafComplex ℚ Y) n
              (ordinarySingularCohomologyEquivGlobalRaw ℚ Y n v)))) := by
  change resolutionCohomologyEquiv Y n
      ((globalSectionsRegradeIso Y (resolution Y).cocomplex n).inv
        (HomologicalComplex.homologyMap (comparisonComplex Y hY) n
          ((((SingularCochainComplex ℚ Y).sc n).mapHomologyIso
            (forget₂ (ModuleCat ℚ) AddCommGrpCat)).inv v))) = _
  erw [comparisonComplex, HomologicalComplex.homologyMap_comp]
  simp only [ConcreteCategory.comp_apply]
  erw [singularGlobalComparison_homology Y n v]
  exact congrArg (resolutionCohomologyEquiv Y n)
    (globalSectionsRegradeIso_inv_naturality Y
      (singularToConstantInjectiveResolution Y hY) n
      (HomologicalComplex.homologyMap (topOpenToGlobalSingularCochainSheafComplex ℚ Y) n
        (ordinarySingularCohomologyEquivGlobalRaw ℚ Y n v)))

end HodgeLean.Foundations.Program.Q2
