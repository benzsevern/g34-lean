module

public import HodgeLean.Foundations.Library.Families.AbelianDeformCohomologyDefs

/-! The chart constructor for Čech pullbacks of the structure sheaf complex: a chart
assignment whose charts map into the chosen target charts determines the pullback
cochain map, componentwise by pullback of sections. -/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite
open Stacks.CategoryTheory.CechComplex (inter inter_eq_iInf interMap π)

namespace HodgeLean.Foundations.Library.Families.AbelianDeformCohomology

universe u

variable {k : Type u} [Field k]

local notation "B" => Spec (CommRingCat.of k)

/-- The Čech pullback of a base-preserving morphism determined by a chart assignment `chart` whose
source charts map into the assigned target charts. On the tuple `s` the cochain component is
pullback of sections from `inter K.U (chart ∘ s)` to `inter L.U s`. Source: G34 v1.5 §2.1 (moduli
setting, as cited for `CechPullback` in `AbelianDeformCohomologyDefs.lean`). -/
noncomputable def cechPullbackOfCharts {X Y : Over B} (f : Y ⟶ X)
    (K : X.left.OrderedAffineCover) (L : Y.left.OrderedAffineCover)
    (chart : L.ι → K.ι) (mapsTo : ∀ i, L.U i ≤ f.left ⁻¹ᵁ K.U (chart i)) :
    CechPullback f K L := by
  have tupleMapsTo (n : ℕ) (s : Fin (n + 1) → L.ι) :
      inter L.U s ≤ f.left ⁻¹ᵁ inter K.U (chart ∘ s) := by
    rw [inter_eq_iInf, inter_eq_iInf]
    intro y hy
    change y ∈ ((⨅ i, L.U (s i) : Y.left.Opens) : Set Y.left) at hy
    change f.left y ∈ ((⨅ i, K.U (chart (s i)) : X.left.Opens) : Set X.left)
    rw [TopologicalSpace.Opens.coe_iInf, Set.mem_iInter] at hy ⊢
    exact fun i => mapsTo (s i) (hy i)
  let pull (n : ℕ) (s : Fin (n + 1) → L.ι) :
      (structureSections X).obj (op (inter K.U (chart ∘ s))) ⟶
        (structureSections Y).obj (op (inter L.U s)) :=
    letI := Scheme.TwoAffineOpenCover.algebraOfHom X.hom (inter K.U (chart ∘ s))
    letI := Scheme.TwoAffineOpenCover.algebraOfHom Y.hom (inter L.U s)
    ModuleCat.ofHom
      (AbelianDeformMorphism.pullSections f.left f.w (tupleMapsTo n s)).toLinearMap
  let component (n : ℕ) : (structureCech X K).X n ⟶ (structureCech Y L).X n :=
    Stacks.CategoryTheory.CechComplex.lift L.U (structureSections Y) fun s =>
      π K.U (structureSections X) n (chart ∘ s) ≫ pull n s
  have component_π (n : ℕ) (s : Fin (n + 1) → L.ι) :
      component n ≫ π L.U (structureSections Y) n s =
        π K.U (structureSections X) n (chart ∘ s) ≫ pull n s :=
    Stacks.CategoryTheory.CechComplex.lift_comp_π L.U (structureSections Y) _ s
  refine ⟨chart, mapsTo, tupleMapsTo, ⟨component, ?_⟩, ?_⟩
  · intro n m hnm
    change n + 1 = m at hnm
    subst m
    apply Stacks.CategoryTheory.CechComplex.hom_ext L.U (structureSections Y)
    intro s
    rw [Category.assoc, Category.assoc, Stacks.CategoryTheory.CechComplex.d_comp_π,
      component_π, ← Category.assoc, Stacks.CategoryTheory.CechComplex.d_comp_π,
      Preadditive.comp_sum, Preadditive.sum_comp]
    simp only [Preadditive.comp_zsmul, Preadditive.zsmul_comp]
    refine Finset.sum_congr rfl (fun i _ => congrArg (fun a => (-1 : ℤ) ^ (i : ℕ) • a) ?_)
    rw [← Category.assoc, component_π, Category.assoc, Category.assoc]
    apply congrArg (fun a => π K.U (structureSections X) n (chart ∘ (s ∘ i.succAbove)) ≫ a)
    apply ConcreteCategory.hom_ext
    intro a
    change ((f.left.appLE _ _ (tupleMapsTo n (s ∘ i.succAbove)) ≫
      Y.left.presheaf.map (interMap L.U s i.succAbove).op).hom a) =
        ((X.left.presheaf.map (interMap K.U (chart ∘ s) i.succAbove).op ≫
          f.left.appLE _ _ (tupleMapsTo (n + 1) s)).hom a)
    rw [Scheme.Hom.appLE_map, Scheme.Hom.map_appLE]
    rfl
  · intro n s z
    exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (component_π n s)) z

example {X Y : Over B} (f : Y ⟶ X) (K : X.left.OrderedAffineCover)
    (L : Y.left.OrderedAffineCover) (chart : L.ι → K.ι)
    (mapsTo : ∀ i, L.U i ≤ f.left ⁻¹ᵁ K.U (chart i)) :
    (cechPullbackOfCharts f K L chart mapsTo).chart = chart :=
  rfl

end HodgeLean.Foundations.Library.Families.AbelianDeformCohomology
