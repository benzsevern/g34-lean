module

public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.GroupTheory.QuotientGroup.Defs

public section

namespace HodgeLean.Foundations.Library.Hurwitz

/-- In a split exact sequence, put the fibre factor before the section factor.
Source: the split exact sequence calculation in `sectionQuotient_surjective_of_range_eq_ker`
at the base revision. -/
theorem factor_of_range_eq_ker
    {A B C : Type*} [Group A] [Group B] [Group C]
    (i : A →* B) (p : B →* C) (s : C →* B)
    (hs : p.comp s = MonoidHom.id C) (hexact : i.range = p.ker)
    (g : B) :
    ∃ a : A, g = i a * s (p g) := by
  have hs' : p (s (p g)) = p g := DFunLike.congr_fun hs (p g)
  have hg : g * (s (p g))⁻¹ ∈ i.range := by
    rw [hexact]
    change p (g * (s (p g))⁻¹) = 1
    rw [map_mul, map_inv, hs', mul_inv_cancel]
  obtain ⟨a, ha⟩ := hg
  refine ⟨a, ?_⟩
  rw [ha, mul_assoc, inv_mul_cancel, mul_one]

example {G : Type*} [Group G] (g : G) : ∃ a : G, g = (1 : G →* G) a * g :=
  factor_of_range_eq_ker (1 : G →* G) (MonoidHom.id G) (MonoidHom.id G)
    rfl (by rw [MonoidHom.range_one, MonoidHom.ker_id]) g

/-- In a split exact sequence, quotienting by the section leaves the image of the fibre.
Source: the split exact sequence argument and Mathlib `QuotientGroup.mk'`. -/
theorem sectionQuotient_surjective_of_range_eq_ker
    {A B C : Type*} [Group A] [Group B] [Group C]
    (i : A →* B) (p : B →* C) (s : C →* B)
    (hs : p.comp s = MonoidHom.id C) (hexact : i.range = p.ker) :
    Function.Surjective
      ((QuotientGroup.mk' (Subgroup.normalClosure (s.range : Set B))).comp i) := by
  let N := Subgroup.normalClosure (s.range : Set B)
  let q := QuotientGroup.mk' N
  intro b
  obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective N b
  obtain ⟨a, ha⟩ := factor_of_range_eq_ker i p s hs hexact g
  have hq : q (s (p g)) = 1 :=
    (QuotientGroup.eq_one_iff _).2 (Subgroup.subset_normalClosure ⟨p g, rfl⟩)
  refine ⟨a, ?_⟩
  change q (i a) = q g
  rw [ha, map_mul, hq, mul_one]

end HodgeLean.Foundations.Library.Hurwitz
