module

public import Mathlib.Algebra.Homology.DerivedCategory.KInjective

@[expose] public section

noncomputable section
open CategoryTheory
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 200000

/-- An actual map to a K-injective complex lifts through a quasi-isomorphism up to homotopy. -/
theorem exists_KInjective_comparison_lift
    {C : Type*} [Category* C] [Abelian C]
    {K L I : CochainComplex C ℤ} [I.IsKInjective]
    (f : K ⟶ L) [QuasiIso f] (u : K ⟶ I) :
    ∃ v : L ⟶ I, Nonempty (Homotopy (f ≫ v) u) := by
  letI := HasDerivedCategory.standard C
  let Q := HomotopyCategory.quotient C (.up ℤ)
  letI : IsIso (DerivedCategory.Qh.map (Q.map f)) :=
    (NatIso.isIso_map_iff (DerivedCategory.quotientCompQhIso C) f).mpr inferInstance
  obtain ⟨v, hv⟩ := (CochainComplex.IsKInjective.Qh_map_bijective (Q.obj L) I).surjective
    (inv (DerivedCategory.Qh.map (Q.map f)) ≫ DerivedCategory.Qh.map (Q.map u))
  obtain ⟨v, rfl⟩ := Q.map_surjective v
  refine ⟨v, ⟨HomotopyCategory.homotopyOfEq _ _ ?_⟩⟩
  apply (CochainComplex.IsKInjective.Qh_map_bijective (Q.obj K) I).injective
  simp only [Functor.map_comp]
  change DerivedCategory.Qh.map (Q.map f) ≫ DerivedCategory.Qh.map (Q.map v) =
    DerivedCategory.Qh.map (Q.map u)
  rw [hv, IsIso.hom_inv_id_assoc]

end HodgeLean.Foundations.Motives
