module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Free
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.Topology.Algebra.Module.Basic

@[expose] public section

/-! # Linear coefficient maps for specified global section families -/
noncomputable section
set_option maxHeartbeats 200000
open CategoryTheory Opposite
open scoped BigOperators
namespace HodgeLean.Foundations.LefschetzOneOne

/-- Evaluate a specified finite family of global sections with local scalar coefficients. -/
def globalSectionGeneratorMap
    {C : Type*} [Category C] {J : GrothendieckTopology C}
    {R : Sheaf J RingCat} (M : SheafOfModules R)
    {I : Type*} [Fintype I] (s : I → M.sections) (X : Cᵒᵖ) :
    (I → R.obj.obj X) →ₗ[R.obj.obj X] M.val.obj X where
  toFun a := ∑ i, a i • (s i).eval X
  map_add' := by intros; simp [add_smul, Finset.sum_add_distrib]
  map_smul' := by intros; simp [Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum]

/-- Basis coefficients retain the specified global generator, including its index and scale. -/
@[simp] theorem globalSectionGeneratorMap_single
    {C : Type*} [Category C] {J : GrothendieckTopology C}
    {R : Sheaf J RingCat} (M : SheafOfModules R)
    {I : Type*} [Fintype I] [DecidableEq I] (s : I → M.sections) (X : Cᵒᵖ)
    (i : I) (a : R.obj.obj X) :
    globalSectionGeneratorMap M s X (Pi.single i a) = a • (s i).eval X := by
  simp [globalSectionGeneratorMap, Pi.single_apply, ite_smul]

/-- The original presheaf restriction commutes with the coefficient map for
the same global family, without selecting new sections on the smaller open. -/
theorem globalSectionGeneratorMap_restrict
    {C : Type*} [Category C] {J : GrothendieckTopology C}
    {R : Sheaf J RingCat} (M : SheafOfModules R)
    {I : Type*} [Fintype I] (s : I → M.sections)
    {X Y : Cᵒᵖ} (f : X ⟶ Y) (a : I → R.obj.obj X) :
    M.val.restrictₛₗ f (globalSectionGeneratorMap M s X a) =
      globalSectionGeneratorMap M s Y (fun i => R.obj.map f (a i)) := by
  simp [globalSectionGeneratorMap, PresheafOfModules.sections_property]

/-- Retaining the old global generators preserves surjectivity of their
coefficient map, even when entries in either family repeat. -/
theorem globalSectionGeneratorMap_surjective_of_range
    {C : Type*} [Category C] {J : GrothendieckTopology C}
    {R : Sheaf J RingCat} (M : SheafOfModules R)
    {I K : Type*} [Fintype I] [Fintype K]
    (s : I → M.sections) (t : K → M.sections) (X : Cᵒᵖ)
    (hs : Function.Surjective (globalSectionGeneratorMap M s X))
    (hst : Set.range s ⊆ Set.range t) :
    Function.Surjective (globalSectionGeneratorMap M t X) := by
  classical
  intro y
  obtain ⟨a, rfl⟩ := hs y
  have hy : globalSectionGeneratorMap M s X a ∈ (globalSectionGeneratorMap M t X).range := by
    change (∑ i, a i • (s i).eval X) ∈ _
    apply Submodule.sum_mem
    intro i _
    apply Submodule.smul_mem
    obtain ⟨j, hj⟩ := hst ⟨i, rfl⟩
    exact ⟨Pi.single j 1, by simp [hj]⟩
  exact hy

/-- A family whose local values vanish has the entire coefficient space as
its relation kernel; this includes every empty family. -/
theorem globalSectionGeneratorMap_isClosed_ker_of_zero
    {C : Type*} [Category C] {J : GrothendieckTopology C}
    {R : Sheaf J RingCat} (M : SheafOfModules R)
    {I : Type*} [Fintype I] (s : I → M.sections) (X : Cᵒᵖ)
    [TopologicalSpace (R.obj.obj X)] (hs : ∀ i, (s i).eval X = 0) :
    IsClosed ((globalSectionGeneratorMap M s X).ker : Set (I → R.obj.obj X)) := by
  have hq : globalSectionGeneratorMap M s X = 0 := by
    ext a
    simp [globalSectionGeneratorMap, hs]
  simp [hq]

/-- A module-sheaf morphism sends the specified original global generator
family to its actual image coefficient map on each object. -/
theorem globalSectionGeneratorMap_map
    {C : Type*} [Category C] {J : GrothendieckTopology C}
    {R : Sheaf J RingCat} {M N : SheafOfModules R} (f : M ⟶ N)
    {I : Type*} [Fintype I] (s : I → M.sections) (X : Cᵒᵖ) (a : I → R.obj.obj X) :
    globalSectionGeneratorMap N (fun i => SheafOfModules.sectionsMap f (s i)) X a =
      f.val.app X (globalSectionGeneratorMap M s X a) := by
  change (∑ i, a i • f.val.app X ((s i).eval X)) =
    f.val.app X (∑ i, a i • (s i).eval X)
  simp

/-- Sectionwise lifting through the original morphism preserves generation
by the images of a specified global family. -/
theorem globalSectionGeneratorMap_surjective_of_map
    {C : Type*} [Category C] {J : GrothendieckTopology C}
    {R : Sheaf J RingCat} {M N : SheafOfModules R} (f : M ⟶ N)
    {I : Type*} [Fintype I] (s : I → M.sections) (X : Cᵒᵖ)
    (hs : Function.Surjective (globalSectionGeneratorMap M s X))
    (hf : Function.Surjective (f.val.app X)) :
    Function.Surjective (globalSectionGeneratorMap N
      (fun i => SheafOfModules.sectionsMap f (s i)) X) := by
  intro y
  obtain ⟨z, rfl⟩ := hf y
  obtain ⟨a, ha⟩ := hs z
  exact ⟨a, by rw [globalSectionGeneratorMap_map, ha]⟩

end HodgeLean.Foundations.LefschetzOneOne
