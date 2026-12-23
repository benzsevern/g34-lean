module

public import HodgeLean.Ported.NYLL.SchemeTheory.Cohomology.Cech.OrderedAffineCoverCech
public import HodgeLean.Ported.NYLL.SchemeTheory.Modules.Descent.GlueOfCocycle
public import HodgeLean.Ported.Stacks.StacksFrontier.CategoryTheory.Sites.CechComplex
public import Mathlib.Algebra.Homology.ConcreteCategory

/-! The ideal-section Čech complex and the defect of lifted line transition units. -/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace

namespace HodgeLean.Foundations.Library.Families.AbelianDeformLine

open Scheme.Modules.GlueOfCocycle (rO)
open Stacks.CategoryTheory.CechComplex (inter inter_eq_iInf)

universe u

variable {X Y : Scheme.{u}}

/-- Sections of the kernel of the restriction to the closed subscheme.
Source: G34 v1.5 §2.1 (moduli setting) Unit 6. -/
abbrev idealSections (i : X ⟶ Y) (U : Y.Opens) := RingHom.ker (i.app U).hom

/-- Restriction of kernel sections as a presheaf of additive groups, viewed as integral modules.
Source: G34 v1.5 §2.1 (moduli setting) Unit 6. -/
def idealPresheaf (i : X ⟶ Y) : Y.Opensᵒᵖ ⥤ ModuleCat.{u} ℤ where
  obj U := ModuleCat.of ℤ (idealSections i U.unop)
  map {U V} e := ModuleCat.ofHom (AddMonoidHom.toIntLinearMap {
    toFun := fun s => ⟨(Y.presheaf.map e).hom s.val, by
      change (i.app V.unop).hom ((Y.presheaf.map e).hom s.val) = 0
      have hn := ConcreteCategory.congr_hom (i.naturality e) s.val
      change (i.app V.unop).hom ((Y.presheaf.map e).hom s.val) =
        (X.presheaf.map ((Opens.map i.base).map e.unop).op).hom ((i.app U.unop).hom s.val) at hn
      rw [hn, show (i.app U.unop).hom s.val = 0 from s.property, map_zero]⟩
    map_zero' := Subtype.ext (map_zero (Y.presheaf.map e).hom)
    map_add' := fun s t => Subtype.ext (map_add (Y.presheaf.map e).hom s.val t.val) })
  map_id U := by
    refine ConcreteCategory.hom_ext _ _ fun s => Subtype.ext ?_
    change (Y.presheaf.map (𝟙 U)).hom s.val = s.val
    simp only [Y.presheaf.map_id, CommRingCat.id_apply]
  map_comp e f := by
    refine ConcreteCategory.hom_ext _ _ fun s => Subtype.ext ?_
    change (Y.presheaf.map (e ≫ f)).hom s.val =
      (Y.presheaf.map f).hom ((Y.presheaf.map e).hom s.val)
    simp only [Y.presheaf.map_comp, CommRingCat.comp_apply]

/-- The all-tuples Čech complex on the chosen affine cover of the thickening.
Source: G34 v1.5 §2.1 (moduli setting) Unit 6. -/
abbrev idealCech (i : X ⟶ Y) (K : Y.OrderedAffineCover) :=
  (cechComplexFunctor K.U).obj (idealPresheaf i)

/-- The multiplicative failure of a lifted cocycle equation, expressed additively by subtracting one.
Source: G34 v1.5 §2.1 (moduli setting) Unit 6. -/
def unitDefect {R : Type*} [CommRing R] (g₀₁ g₁₂ g₀₂ : Rˣ) : R :=
  (↑(g₀₁ * g₁₂ * g₀₂⁻¹) : R) - 1

/-- Units on the lifted double overlaps which reduce to the prescribed line cocycle.
Source: G34 v1.5 §2.1 (moduli setting) Unit 6. -/
structure LiftedTransitions (i : X ⟶ Y) (K : Y.OrderedAffineCover)
    (g : Scheme.Modules.UnitCocycle (fun a => i ⁻¹ᵁ K.U a)) where
  unit : ∀ a b, Γ(Y, K.U a ⊓ K.U b)ˣ
  reduce : ∀ a b, (i.app (K.U a ⊓ K.U b)).hom ↑(unit a b) = g.u a b

/-- A degree-two cycle represents the defect when each component is the normalized
triple product of the lifted units, minus one.
Source: G34 v1.5 §2.1 (moduli setting) Unit 6. -/
def LiftedTransitions.RepresentsDefect {i : X ⟶ Y} {K : Y.OrderedAffineCover}
    {g : Scheme.Modules.UnitCocycle (fun a => i ⁻¹ᵁ K.U a)} (e : LiftedTransitions i K g)
    (z : (idealCech i K).cycles 2) : Prop :=
  ∀ s : Fin 3 → K.ι,
    let restrictPair (a b : Fin 3) : Γ(Y, K.U (s a) ⊓ K.U (s b)) →+* Γ(Y, inter K.U s) :=
      rO (by
        rw [inter_eq_iInf]
        exact le_inf (iInf_le _ a) (iInf_le _ b))
    let component := (Stacks.CategoryTheory.CechComplex.π K.U (idealPresheaf i) 2 s).hom
      (((idealCech i K).iCycles 2).hom z)
    component.val = unitDefect
      (Units.map (restrictPair 0 1).toMonoidHom (e.unit (s 0) (s 1)))
      (Units.map (restrictPair 1 2).toMonoidHom (e.unit (s 1) (s 2)))
      (Units.map (restrictPair 0 2).toMonoidHom (e.unit (s 0) (s 2)))

/-- Pullback of kernel cochains along a morphism of thickenings with a chart assignment.
In each degree it pulls back the component on the assigned intersection.
Source: G34 v1.5 §2.1 (moduli setting, checked against source). -/
structure IdealCechPullback {X' Y' : Scheme.{u}} (i : X ⟶ Y) (i' : X' ⟶ Y')
    (f : Y' ⟶ Y) (K : Y.OrderedAffineCover) (K' : Y'.OrderedAffineCover) where
  chart : K'.ι → K.ι
  mapsTo (a : K'.ι) : K'.U a ≤ f ⁻¹ᵁ K.U (chart a)
  tupleMapsTo (n : ℕ) (s : Fin (n + 1) → K'.ι) :
    inter K'.U s ≤ f ⁻¹ᵁ inter K.U (chart ∘ s)
  cochain : idealCech i K ⟶ idealCech i' K'
  component_apply (n : ℕ) (s : Fin (n + 1) → K'.ι) (z : (idealCech i K).X n) :
    ((Stacks.CategoryTheory.CechComplex.π K'.U (idealPresheaf i') n s).hom
      ((cochain.f n).hom z)).val =
    (f.appLE (inter K.U (chart ∘ s)) (inter K'.U s) (tupleMapsTo n s)).hom
      ((Stacks.CategoryTheory.CechComplex.π K.U (idealPresheaf i) n (chart ∘ s)).hom z).val

/-- The induced map on kernel-section Čech cohomology.
Source: G34 v1.5 §2.1 (moduli setting, checked against source). -/
abbrev IdealCechPullback.onH {X' Y' : Scheme.{u}} {i : X ⟶ Y} {i' : X' ⟶ Y'}
    {f : Y' ⟶ Y} {K : Y.OrderedAffineCover} {K' : Y'.OrderedAffineCover}
    (F : IdealCechPullback i i' f K K') (n : ℕ) :
    (idealCech i K).homology n →ₗ[ℤ] (idealCech i' K').homology n :=
  (HomologicalComplex.homologyMap (K := idealCech i K) (L := idealCech i' K') F.cochain n).hom

#print axioms idealPresheaf
#print axioms unitDefect
#print axioms LiftedTransitions.RepresentsDefect
#print axioms IdealCechPullback.component_apply
#print axioms IdealCechPullback.onH

end HodgeLean.Foundations.Library.Families.AbelianDeformLine
