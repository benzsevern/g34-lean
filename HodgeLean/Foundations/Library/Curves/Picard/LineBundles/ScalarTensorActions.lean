module

public import HodgeLean.Foundations.Library.Curves.Picard.LineBundles.ScalarActionSections

@[expose] public section

/-! # Actual scalar actions in tensor factors

The pure-section formula retains multiplication in the second tensor factor.
-/

set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory AlgebraicGeometry
namespace HodgeLean.Foundations.Curves.Picard.LineBundles
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 400000

/-- Tensor multiplication reads the scalar action in its second actual module factor. -/
theorem scalarActionIso_tensor_right {X : Scheme} (M N : X.Modules)
    (a : unit X ≅ unit X) :
    tensorMap (𝟙 M) (scalarActionIso N a).hom = (scalarActionIso (tensor M N) a).hom := by
  apply tensor_hom_ext
  intro U s t
  rw [tensorMap_section, scalarActionIso_app, scalarActionIso_app, tensorSection_smul_right]
  rfl

/-- Tensoring on the right preserves composition of actual module morphisms. -/
theorem tensorMap_comp_right {X : Scheme} (M : X.Modules) {P Q R : X.Modules}
    (f : P ⟶ Q) (g : Q ⟶ R) :
    tensorMap (𝟙 M) (f ≫ g) = tensorMap (𝟙 M) f ≫ tensorMap (𝟙 M) g := by
  rw [tensorMap_comp, Category.id_comp]

/-- Tensor maps on the two actual factors commute. -/
theorem tensorMap_interchange {X : Scheme} {M N P Q : X.Modules}
    (f : M ⟶ N) (g : P ⟶ Q) :
    tensorMap f (𝟙 P) ≫ tensorMap (𝟙 N) g =
      tensorMap (𝟙 M) g ≫ tensorMap f (𝟙 Q) := by
  rw [tensorMap_comp, tensorMap_comp]
  simp only [Category.id_comp, Category.comp_id]

end HodgeLean.Foundations.Curves.Picard.LineBundles
