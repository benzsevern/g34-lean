module

public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Monoidal
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Sheafification
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree
public import Mathlib.Topology.Sheaves.Sheaf

@[expose] public section

/-! # Actual tensor sheaves on ringed topological spaces -/
noncomputable section
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory Opposite
open scoped TensorProduct
namespace HodgeLean.Foundations.LefschetzOneOne.RingedTensor
universe u
variable {T : TopCat.{u}}

/-- Forget commutativity only when passing to the module-sheaf category. -/
abbrev scalarSheaf (R : TopCat.Sheaf CommRingCat.{u} T) :=
  (sheafCompose _ (forget₂ CommRingCat.{u} RingCat.{u})).obj R

variable (R : TopCat.Sheaf CommRingCat.{u} T)
/-- Sheafification of the sectionwise tensor over the specified commutative ring sheaf. -/
def tensor (M N : SheafOfModules.{u} (scalarSheaf R)) : SheafOfModules.{u} (scalarSheaf R) :=
  (PresheafOfModules.sheafification (𝟙 (scalarSheaf R).obj)).obj
    (PresheafOfModulesOfCommRing.Monoidal.tensorObj (R := R.obj) M.val N.val)

/-- The actual sheafification unit for the tensor presheaf. -/
def tensorPresheafUnit (M N : SheafOfModules.{u} (scalarSheaf R)) :
    PresheafOfModulesOfCommRing.Monoidal.tensorObj (R := R.obj) M.val N.val ⟶
      (tensor R M N).val :=
  (PresheafOfModules.sheafificationAdjunction (𝟙 (scalarSheaf R).obj)).unit.app _

/-- Pure sections in the actual sheafified tensor. -/
def pure (M N : SheafOfModules.{u} (scalarSheaf R)) (U : TopologicalSpace.Opens T)
    (s : M.val.obj (op U)) (t : N.val.obj (op U)) : (tensor R M N).val.obj (op U) :=
  (tensorPresheafUnit R M N).app (op U) (s ⊗ₜ[R.obj.obj (op U)] t)

variable {R} {M N P Q : SheafOfModules.{u} (scalarSheaf R)}
/-- Tensor the specified pair of actual module morphisms. -/
def map (f : M ⟶ N) (g : P ⟶ Q) : tensor R M P ⟶ tensor R N Q :=
  (PresheafOfModules.sheafification (𝟙 (scalarSheaf R).obj)).map
    (PresheafOfModulesOfCommRing.Monoidal.tensorHom f.val g.val)

/-- Tensor morphisms retain their specified action on pure sections. -/
theorem map_pure (f : M ⟶ N) (g : P ⟶ Q) (U : TopologicalSpace.Opens T)
    (s : M.val.obj (op U)) (t : P.val.obj (op U)) :
    (map f g).val.app (op U) (pure R M P U s t) =
      pure R N Q U (f.val.app (op U) s) (g.val.app (op U) t) := by
  have hn := (PresheafOfModules.sheafificationAdjunction (𝟙 (scalarSheaf R).obj)).unit.naturality
    (PresheafOfModulesOfCommRing.Monoidal.tensorHom f.val g.val)
  exact (congrArg (fun h ↦ h.app (op U) (s ⊗ₜ[R.obj.obj (op U)] t)) hn).symm

/-- Actual pure sections determine every morphism from the tensor sheaf. -/
theorem hom_ext {f g : tensor R M N ⟶ P}
    (h : ∀ (U : TopologicalSpace.Opens T) (s : M.val.obj (op U)) (t : N.val.obj (op U)),
      f.val.app (op U) (pure R M N U s t) = g.val.app (op U) (pure R M N U s t)) : f = g := by
  apply (PresheafOfModules.sheafificationHomEquiv (𝟙 (scalarSheaf R).obj)).injective
  apply PresheafOfModules.hom_ext
  intro U
  apply ModuleCat.MonoidalCategory.tensor_ext
  intro s t
  exact h U.unop s t

/-- The actual tensor map preserves identities. -/
theorem map_id (M N : SheafOfModules.{u} (scalarSheaf R)) :
    map (𝟙 M) (𝟙 N) = 𝟙 (tensor R M N) := by
  apply hom_ext
  intro U s t
  rw [map_pure]
  rfl

/-- The actual tensor map preserves composition. -/
theorem map_comp {M₁ M₂ M₃ N₁ N₂ N₃ : SheafOfModules.{u} (scalarSheaf R)}
    (a : M₁ ⟶ M₂) (b : M₂ ⟶ M₃) (c : N₁ ⟶ N₂) (d : N₂ ⟶ N₃) :
    map a c ≫ map b d = map (a ≫ b) (c ≫ d) := by
  apply hom_ext
  intro U s t
  change (map b d).val.app (op U) ((map a c).val.app (op U) (pure R M₁ N₁ U s t)) = _
  rw [map_pure, map_pure, map_pure]
  rfl

/-- Isomorphisms induce an actual tensor isomorphism. -/
def iso (e : M ≅ N) (f : P ≅ Q) : tensor R M P ≅ tensor R N Q where
  hom := map e.hom f.hom
  inv := map e.inv f.inv
  hom_inv_id := by rw [map_comp, e.hom_inv_id, f.hom_inv_id, map_id]
  inv_hom_id := by rw [map_comp, e.inv_hom_id, f.inv_hom_id, map_id]

/-- The actual tensor with the structure module on the left is the original module. -/
def unitIso (M : SheafOfModules.{u} (scalarSheaf R)) :
    tensor R (SheafOfModules.unit (scalarSheaf R)) M ≅ M :=
  (PresheafOfModules.sheafification (𝟙 (scalarSheaf R).obj)).mapIso
    (MonoidalCategory.leftUnitor (show PresheafOfModulesOfCommRing R.obj from M.val)) ≪≫
  asIso ((PresheafOfModules.sheafificationAdjunction (𝟙 (scalarSheaf R).obj)).counit.app M)

#print axioms tensor
#print axioms tensorPresheafUnit
#print axioms pure
#print axioms map
#print axioms map_pure
#print axioms hom_ext
#print axioms map_id
#print axioms map_comp
#print axioms iso
#print axioms unitIso
end HodgeLean.Foundations.LefschetzOneOne.RingedTensor
