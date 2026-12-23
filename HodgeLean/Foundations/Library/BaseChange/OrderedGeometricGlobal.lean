module

public import HodgeLean.Foundations.Library.BaseChange.GeometricCechEquiv
public import HodgeLean.Foundations.Library.BaseChange.OrderedGlobalSections
public import HodgeLean.Foundations.Library.BaseChange.ChartKernel

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct
namespace AlgebraicGeometry.Scheme.Modules
universe u

/-- The original global-section comparison is bijective whenever canonical
scalar extension preserves the original ordered Čech kernel.
Source: Hartshorne, Algebraic Geometry, III.12.1 and III.12.11. -/
theorem ordered_geometric_global_bijective
    {R A : Type u} [CommRing R] [CommRing A] [Algebra R A]
    {X Y : Scheme.{u}} (f : X ⟶ Spec (.of R)) [IsSeparated f]
    (g : Y ⟶ Spec (.of A)) (p : Y ⟶ X) [IsAffineHom p]
    (hp : IsPullback p g f (Scheme.TwoAffineOpenCover.specMap R A))
    (M : X.Modules) [M.IsQuasicoherent] (K : X.OrderedAffineCover)
    (hk : Function.Bijective
      (TwoChartCech.kerBaseChangeHom ((toOModulePresheaf f M).d K 0) A)) :
    Function.Bijective (geometricSectionComparison f g p hp.w M ⊤) := by
  let E := globalSectionsEquivOrderedH0 f M K
  let EA := E.baseChange R A _ _
  let G := geometricCechH0Equiv f g p hp M K
  let T := toOrderedH0 g ((pullback p).obj M) (K.affinePullback p)
  have hs : T.comp (geometricSectionComparison f g p hp.w M ⊤) =
      G.toLinearMap.comp
        ((TwoChartCech.kerBaseChangeHom ((toOModulePresheaf f M).d K 0) A).comp
          EA.toLinearMap) := by
    letI : Module R ((toOModulePresheaf g ((pullback p).obj M)).H0
        (K.affinePullback p)) := Module.compHom _ (algebraMap R A)
    letI : IsScalarTower R A ((toOModulePresheaf g ((pullback p).obj M)).H0
        (K.affinePullback p)) := IsScalarTower.of_compHom R A _
    apply TensorProduct.AlgebraTensorModule.ext
    intro a s
    apply Subtype.ext
    funext t
    change (toOModulePresheaf g ((pullback p).obj M)).res _
      (geometricSectionComparison f g p hp.w M ⊤ (a ⊗ₜ[R] s)) =
      (toOModulePresheaf g ((pullback p).obj M)).res _
        (geometricSectionComparison f g p hp.w M (K.inter t)
          (a ⊗ₜ[R] ((toOModulePresheaf f M).res _ s)))
    have h := LinearMap.congr_fun
      (geometricSectionComparison_restrict f g p hp.w M
        (le_top : K.inter t ≤ ⊤)) (a ⊗ₜ[R] s)
    simp only [LinearMap.comp_apply, LinearMap.baseChange_tmul] at h
    change (toOModulePresheaf g ((pullback p).obj M)).res _
      (geometricSectionComparison f g p hp.w M ⊤ (a ⊗ₜ[R] s)) = _ at h
    exact ((toOModulePresheaf g ((pullback p).obj M)).res_res
      (le_of_eq (K.affinePullback_inter p t))
      (p.preimage_mono (le_top : K.inter t ≤ ⊤)) _).symm.trans
        (congrArg ((toOModulePresheaf g ((pullback p).obj M)).res
          (le_of_eq (K.affinePullback_inter p t))) h)
  have hb := G.bijective.comp (hk.comp EA.bijective)
  have ht := toOrderedH0_bijective g ((pullback p).obj M) (K.affinePullback p)
  constructor
  · intro x y hxy
    apply hb.injective
    have hh := congrArg T hxy
    change (T.comp (geometricSectionComparison f g p hp.w M ⊤)) x =
      (T.comp (geometricSectionComparison f g p hp.w M ⊤)) y at hh
    rw [hs] at hh
    exact hh
  · intro y
    obtain ⟨x, hx⟩ := hb.surjective (T y)
    refine ⟨x, ht.injective ?_⟩
    exact (LinearMap.congr_fun hs x).trans hx

#print axioms ordered_geometric_global_bijective
end AlgebraicGeometry.Scheme.Modules
