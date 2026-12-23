module

public import HodgeLean.Foundations.LefschetzOneOne.GagaStalkMapReflection
public import HodgeLean.Foundations.LefschetzOneOne.GagaEpiLineLocalSplitting
public import HodgeLean.Foundations.LefschetzOneOne.GagaComplexSpecialization
public import HodgeLean.Foundations.LefschetzOneOne.GagaSchemeLocalEpi

@[expose] public section

/-! # Actual Zariski splittings detected by analytic line isomorphisms -/
noncomputable section
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory AlgebraicGeometry
namespace HodgeLean.Foundations.LefschetzOneOne
variable (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]

/-- An algebraic line arrow with invertible analytification has actual right inverses on Zariski neighbourhoods of every scheme point. -/
theorem algebraic_line_map_local_frame_splittings_of_analytic
    (M N : Curves.Picard.LineBundles.Line X.left) (f : M.module ⟶ N.module)
    [IsIso ((analytifyModules X).map f)] (x : X.left) :
    ∃ V : X.left.Opens, x ∈ V ∧ ∃ s : N.module.over V ⟶ M.module.over V,
      s ≫ f.over V = 𝟙 (N.module.over V) ∧
      Nonempty (M.module.over V ≅ SheafOfModules.unit (X.left.ringCatSheaf.over V)) ∧
      Nonempty (N.module.over V ≅ SheafOfModules.unit (X.left.ringCatSheaf.over V)) := by
  obtain ⟨p, hxp⟩ := exists_complexPoint_specialization X x
  obtain ⟨A, hpA, ⟨eM⟩⟩ := M.trivial p.underlying
  obtain ⟨B, hpB, ⟨eN⟩⟩ := N.trivial p.underlying
  let U := A ⊓ B
  have hp : p.underlying ∈ U := ⟨hpA, hpB⟩
  let e := restrictOverFrame (Curves.Picard.LineBundles.frameOver eN)
    (inf_le_right : U ≤ B)
  letI := StalkBaseChange.algebraic_line_stalkMap_isIso_of_analytic X p M N f
  have hf : Function.Surjective
      ((sheafModuleStalkFunctor X.left.ringCatSheaf p.underlying).map f) :=
    ((ConcreteCategory.isIso_iff_bijective _).mp inferInstance).2
  obtain ⟨V, hVU, hpV, s, hs⟩ := moduleSheaf_locally_split_of_stalk_surjective f U
    e p.underlying hp hf
  exact ⟨V, hxp.mem_open V.isOpen hpV, s, hs,
    ⟨restrictOverFrame (Curves.Picard.LineBundles.frameOver eM) (hVU.trans inf_le_left)⟩,
    ⟨restrictOverFrame e hVU⟩⟩

/-- An algebraic line arrow with invertible analytification has actual right inverses on Zariski neighbourhoods of every scheme point. -/
theorem algebraic_line_map_local_right_inverses_of_analytic
    (M N : Curves.Picard.LineBundles.Line X.left) (f : M.module ⟶ N.module)
    [IsIso ((analytifyModules X).map f)] (x : X.left) :
    ∃ V : X.left.Opens, x ∈ V ∧ ∃ s : N.module.over V ⟶ M.module.over V,
      s ≫ f.over V = 𝟙 (N.module.over V) := by
  obtain ⟨V, hx, s, hs, _, _⟩ :=
    algebraic_line_map_local_frame_splittings_of_analytic X M N f x
  exact ⟨V, hx, s, hs⟩

#print axioms algebraic_line_map_local_frame_splittings_of_analytic
#print axioms algebraic_line_map_local_right_inverses_of_analytic
end HodgeLean.Foundations.LefschetzOneOne
