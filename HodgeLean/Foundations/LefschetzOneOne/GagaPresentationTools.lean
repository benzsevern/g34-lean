module

public import HodgeLean.Foundations.LefschetzOneOne.GagaPresentationDefs
public import Mathlib.CategoryTheory.Abelian.Basic

@[expose] public section

/-! # Categorical tools for analytic presentations

These constructions retain the quotient projection and the chosen relation arrow.
-/
noncomputable section
set_option maxHeartbeats 200000
open CategoryTheory CategoryTheory.Limits
namespace HodgeLean.Foundations.LefschetzOneOne.PresentationTools

variable {C : Type*} [Category* C] [Abelian C]

/-- Two epimorphisms, onto a module and its kernel, give its specified presentation. -/
def presentationIso {P Q M : C} (q : Q ⟶ M) [Epi q]
    (r : P ⟶ kernel q) [Epi r] : cokernel (r ≫ kernel.ι q) ≅ M :=
  cokernelEpiComp r (kernel.ι q) ≪≫
    (cokernelIsCokernel (kernel.ι q)).coconePointUniqueUpToIso
      (Abelian.epiIsCokernelOfKernel (KernelFork.ofι (kernel.ι q) (kernel.condition q)) (kernelIsKernel q))

/-- The presentation comparison sends the actual quotient projection to the generator map. -/
theorem presentationIso_projection {P Q M : C} (q : Q ⟶ M) [Epi q]
    (r : P ⟶ kernel q) [Epi r] :
    cokernel.π (r ≫ kernel.ι q) ≫ (presentationIso q r).hom = q := by
  simp only [presentationIso, Iso.trans_hom, cokernelEpiComp_hom, ← Category.assoc,
    cokernel.π_desc]
  exact IsColimit.comp_coconePointUniqueUpToIso_hom
    (cokernelIsCokernel (kernel.ι q))
    (Abelian.epiIsCokernelOfKernel (KernelFork.ofι (kernel.ι q) (kernel.condition q)) (kernelIsKernel q))
    WalkingParallelPair.one

section Coproduct
omit [Abelian C]
variable {D : Type*} [Category* D] (F : C ⥤ D)
    {ι : Type*} (A : ι → C) [HasCoproduct A] {B : C}

/-- Injectivity on the summands detects equality of arrows out of their coproduct. -/
theorem map_injective_from_summands
    (h : ∀ i, Function.Injective (fun f : A i ⟶ B ↦ F.map f)) :
    Function.Injective (fun f : (∐ A) ⟶ B ↦ F.map f) := by
  intro f g hfg
  change F.map f = F.map g at hfg
  apply Sigma.hom_ext
  intro i
  apply h i
  change F.map (Sigma.ι A i ≫ f) = F.map (Sigma.ι A i ≫ g)
  rw [F.map_comp, F.map_comp, hfg]

/-- Lifts on each summand give a lift on the coproduct when the functor preserves it. -/
theorem map_surjective_from_summands [PreservesColimit (Discrete.functor A) F]
    (h : ∀ i, Function.Surjective (fun f : A i ⟶ B ↦ F.map f)) :
    Function.Surjective (fun f : (∐ A) ⟶ B ↦ F.map f) := by
  intro g
  choose f hf using fun i ↦ h i (F.map (Sigma.ι A i) ≫ g)
  refine ⟨Sigma.desc f, ?_⟩
  change F.map (Sigma.desc f) = g
  apply (isColimitOfPreserves F (coproductIsCoproduct A)).hom_ext
  rintro ⟨i⟩
  change F.map (Sigma.ι A i) ≫ F.map (Sigma.desc f) = F.map (Sigma.ι A i) ≫ g
  rw [← F.map_comp, Sigma.ι_comp_desc]
  exact hf i

/-- Component comparison also detects arrows into a coproduct that is a biproduct. -/
theorem map_injective_into_finite_sum [HasZeroMorphisms C]
    [HasBiproduct A] {S : C}
    (h : ∀ i, Function.Injective (fun f : S ⟶ A i ↦ F.map f)) :
    Function.Injective (fun f : S ⟶ (∐ A) ↦ F.map f) := by
  intro f g hfg
  change F.map f = F.map g at hfg
  apply (cancel_mono (biproduct.isoCoproduct A).inv).1
  apply biproduct.hom_ext
  intro i
  apply h i
  change F.map ((f ≫ (biproduct.isoCoproduct A).inv) ≫ biproduct.π A i) =
    F.map ((g ≫ (biproduct.isoCoproduct A).inv) ≫ biproduct.π A i)
  simp only [F.map_comp, hfg]

end Coproduct

#print axioms presentationIso
#print axioms presentationIso_projection
#print axioms map_injective_from_summands
#print axioms map_surjective_from_summands
#print axioms map_injective_into_finite_sum
end HodgeLean.Foundations.LefschetzOneOne.PresentationTools
