module

public import HodgeLean.Foundations.Library.Curves.Picard.LineBundles.TensorCancellation
public import HodgeLean.Foundations.Library.Curves.Picard.LineBundles.ScalarTensorActions

@[expose] public section

/-! # Comparing actual inverse lines and contractions

Tensor cancellation supplies an isomorphism and a scalar adjusts the contraction.
-/

set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory AlgebraicGeometry
namespace HodgeLean.Foundations.Curves.Picard.LineBundles
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 400000

/-- Actual tensor inverses of a line have isomorphic underlying modules. -/
def inverseLineComparison {X : Scheme} (I L M : Line X)
    (u : tensor I.module L.module ≅ unit X) (v : tensor I.module M.module ≅ unit X) :
    L.module ≅ M.module :=
  cancelTensorRight L M I
    (tensorSymmetry L.module I.module ≪≫ u ≪≫ v.symm ≪≫ tensorSymmetry I.module M.module)

/-- An actual inverse-line isomorphism adjusted to the specified contractions. -/
def inverseContractionIso {X : Scheme} (I L M : Line X)
    (u : tensor I.module L.module ≅ unit X) (v : tensor I.module M.module ≅ unit X) :
    L.module ≅ M.module :=
  let e : L.module ≅ M.module := inverseLineComparison I L M u v
  let d : unit X ≅ unit X := u.symm ≪≫ tensorIso (Iso.refl I.module) e ≪≫ v
  scalarActionIso L.module d.symm ≪≫ e

/-- The adjusted actual inverse-line isomorphism preserves the specified contractions. -/
theorem inverseContractionIso_respects {X : Scheme} (I L M : Line X)
    (u : tensor I.module L.module ≅ unit X) (v : tensor I.module M.module ≅ unit X) :
    tensorMap (𝟙 I.module) (inverseContractionIso I L M u v).hom ≫ v.hom = u.hom := by
  dsimp only [inverseContractionIso]
  generalize he : inverseLineComparison I L M u v = e
  let d : unit X ≅ unit X := u.symm ≪≫ tensorIso (Iso.refl I.module) e ≪≫ v
  have hd : tensorMap (𝟙 I.module) e.hom ≫ v.hom = u.hom ≫ d.hom := by
    simp only [d, Iso.trans_hom, Iso.symm_hom, tensorIso_hom, Iso.refl_hom,
      Category.assoc, Iso.hom_inv_id_assoc]
  change tensorMap (𝟙 I.module) ((scalarActionIso L.module d.symm).hom ≫ e.hom) ≫ v.hom = u.hom
  rw [tensorMap_comp_right, Category.assoc, hd, ← Category.assoc,
    scalarActionIso_tensor_right, scalarActionIso_naturality d.symm u.hom,
    scalarActionIso_unit d.symm]
  simp only [Iso.symm_hom, Category.assoc, Iso.inv_hom_id, Category.comp_id]

end HodgeLean.Foundations.Curves.Picard.LineBundles
