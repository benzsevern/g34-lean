module

public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.IntegralGlobalComparison

@[expose] public section

/-! Actual elements of kernels of additive cochain maps. -/
noncomputable section
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
open CategoryTheory CategoryTheory.Limits
namespace HodgeLean.Foundations.LefschetzOneOne.StageTwo.IntegralSingular

/-- A concrete degreewise kernel element gives an element of the categorical kernel complex. -/
def kernelElement {F G : CochainComplex AddCommGrpCat.{0} ℕ} (q : F ⟶ G)
    (n : ℕ) (φ : F.X n) (hφ : q.f n φ = 0) : (kernel q).X n :=
  (asIso (kernelComparison q (HomologicalComplex.eval AddCommGrpCat (.up ℕ) n)) ≪≫
    AddCommGrpCat.kernelIsoKer (q.f n)).inv ⟨φ, hφ⟩

/-- The categorical kernel element maps to the specified concrete cochain.
Source: Bredon, Sheaf Theory, second edition, III.1. -/
theorem kernelElement_map {F G : CochainComplex AddCommGrpCat.{0} ℕ} (q : F ⟶ G)
    (n : ℕ) (φ : F.X n) (hφ : q.f n φ = 0) :
    (kernel.ι q).f n (kernelElement q n φ hφ) = φ := by
  let ev := HomologicalComplex.eval AddCommGrpCat (.up ℕ) n
  let E : (kernel q).X n ≅ AddCommGrpCat.of (q.f n).hom.ker :=
    asIso (kernelComparison q ev) ≪≫ AddCommGrpCat.kernelIsoKer (q.f n)
  let z := kernelElement q n φ hφ
  have hz : E.hom z = (⟨φ, hφ⟩ : (q.f n).hom.ker) := by simp [z, kernelElement, E, ev]
  calc
    _ = kernel.ι (ev.map q) ((kernelComparison q ev) z) :=
      (ConcreteCategory.congr_hom (kernelComparison_comp_ι q ev) z).symm
    _ = ((AddCommGrpCat.kernelIsoKer (q.f n)).hom ((kernelComparison q ev) z)).val :=
      (ConcreteCategory.congr_hom (AddCommGrpCat.kernelIsoKer_hom_comp_subtype
        (q.f n)) ((kernelComparison q ev) z)).symm
    _ = φ := congrArg Subtype.val hz

#print axioms kernelElement_map
end HodgeLean.Foundations.LefschetzOneOne.StageTwo.IntegralSingular
