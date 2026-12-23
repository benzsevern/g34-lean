module

public import HodgeLean.Foundations.Library.BaseChange.NativeTwoAffine

@[expose] public section

/-! # Comparing two-chart and ordered-cover vanishing

The ordered cover associated to two opens has exactly one edge. Its first
cohomology is computed by the same alternating restriction map.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
open CategoryTheory
namespace AlgebraicGeometry
namespace Scheme.TwoAffineOpenCover
variable {X : Scheme.{u}} (𝒱 : X.TwoAffineOpenCover)

/-- The unique increasing edge of the ordered two-chart cover. -/
def orderedEdge : 𝒱.toOrderedAffineCover.Idx 1 :=
  ⟨fun i => ⟨i⟩, by intro i j hij; exact hij⟩

/-- Every increasing edge of this two-chart cover contains both vertices. -/
theorem orderedEdge_unique (s : 𝒱.toOrderedAffineCover.Idx 1) :
    s = 𝒱.orderedEdge := by
  apply Subtype.ext
  funext i
  apply ULift.ext
  have h : (s.val 0).down < (s.val 1).down := s.property (by decide : (0 : Fin 2) < 1)
  fin_cases i <;> apply Fin.ext <;> dsimp [orderedEdge] <;> omega

/-- The edge intersection is the original overlap. -/
theorem orderedEdge_inter : 𝒱.toOrderedAffineCover.inter 𝒱.orderedEdge = 𝒱.U0 ⊓ 𝒱.U1 := by
  apply le_antisymm
  · exact le_inf (iInf_le _ 0) (iInf_le _ 1)
  · apply le_iInf
    intro j
    fin_cases j
    · exact inf_le_left
    · exact inf_le_right
end Scheme.TwoAffineOpenCover

namespace OModulePresheaf
variable {R : Type u} [CommRing R] {X : Scheme.{u}} {f : X ⟶ Spec (.of R)}
  (F : OModulePresheaf f) (𝒱 : X.TwoAffineOpenCover)

/-- Surjectivity of the original two-chart difference implies surjectivity
of the ordered-cover differential in degree zero. -/
theorem ordered_d_zero_surjective_of_twoChart
    (hd : Function.Surjective (F.twoChartSections 𝒱).cechDiff) :
    Function.Surjective (F.d 𝒱.toOrderedAffineCover 0) := by
  intro z
  let K := 𝒱.toOrderedAffineCover
  have hinter := 𝒱.orderedEdge_inter
  obtain ⟨s, hs⟩ := hd (F.res (le_of_eq hinter.symm) (z 𝒱.orderedEdge))
  let v : ∀ i : K.ι, F.obj (K.U i) := fun i =>
    Fin.cases (motive := fun j : Fin 2 => F.obj (K.U ⟨j⟩)) s.1
      (fun j => Fin.cases (motive := fun j : Fin 1 => F.obj (K.U ⟨j.succ⟩))
        s.2 (fun i => Fin.elim0 i) j) i.down
  let c : F.cochain K 0 := fun t => F.res (K.inter_le t 0) (v (t.val 0))
  refine ⟨c, ?_⟩
  funext t
  rw [𝒱.orderedEdge_unique t]
  rw [F.d_apply]
  rw [Fin.sum_univ_two]
  simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_zsmul, neg_one_zsmul]
  change F.res _ (F.res _ s.2) + -(F.res _ (F.res _ s.1)) = z 𝒱.orderedEdge
  rw [F.res_res, F.res_res]
  have hh := congrArg (F.res (le_of_eq hinter)) hs
  rw [TwoChartCech.Sections.cechDiff_apply, map_sub, F.res_res] at hh
  have hid : (le_of_eq hinter).trans (le_of_eq hinter.symm) = le_refl _ := Subsingleton.elim _ _
  rw [hid, F.res_refl_apply] at hh
  rw [F.twoChartSections_r1_apply, F.twoChartSections_r0_apply, F.res_res, F.res_res] at hh
  change F.res _ s.2 - F.res _ s.1 = z 𝒱.orderedEdge at hh
  simpa only [sub_eq_add_neg] using hh

/-- Vanishing of the two-chart cokernel gives vanishing of H¹ for
its associated ordered cover, with the kernel-modulo-image definition. -/
theorem ordered_H1_subsingleton_of_twoChart
    (hH1 : Subsingleton (F.twoChartSections 𝒱).H1) :
    Subsingleton (F.HSucc 𝒱.toOrderedAffineCover 0) := by
  have hd : Function.Surjective (F.twoChartSections 𝒱).cechDiff :=
    LinearMap.range_eq_top.mp (Submodule.Quotient.subsingleton_iff.mp hH1)
  apply Submodule.Quotient.subsingleton_iff.mpr
  rw [LinearMap.range_eq_top.mpr (F.ordered_d_zero_surjective_of_twoChart 𝒱 hd),
    Submodule.comap_top]

#print axioms Scheme.TwoAffineOpenCover.orderedEdge
#print axioms Scheme.TwoAffineOpenCover.orderedEdge_unique
#print axioms Scheme.TwoAffineOpenCover.orderedEdge_inter
#print axioms ordered_d_zero_surjective_of_twoChart
#print axioms ordered_H1_subsingleton_of_twoChart
end OModulePresheaf
end AlgebraicGeometry
