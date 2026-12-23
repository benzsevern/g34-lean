module

public import HodgeLean.Foundations.Library.Hilbert.ContractionHomogeneous
public import Mathlib.Algebra.Module.LocalizedModule.Submodule

@[expose] public section

/-! # Localization in a fixed homogeneous degree -/
noncomputable section
open MvPolynomial
namespace HodgeLean.Foundations.Library.Hilbert

/-- Coefficient extension restricted to one homogeneous degree. -/
def homogeneousCoefficientMap
    {R A σ : Type*} [CommRing R] [CommRing A] [Algebra R A] (d : ℕ) :
    homogeneousSubmodule σ R d →ₗ[R] homogeneousSubmodule σ A d :=
  { toFun := fun p => ⟨map (algebraMap R A) p.val,
      p.property.map (algebraMap R A)⟩
    map_add' := fun _ _ => Subtype.ext (map_add _ _ _)
    map_smul' := fun r p => Subtype.ext
      ((mapAlgHom (Algebra.ofId R A)).toLinearMap.map_smul r p.val) }

/-- Fixed-degree coefficient extension is a localization of modules.
Source: MvPolynomial.algebraTensorAlgEquiv and homogeneousComponent_eq_self. -/
theorem homogeneousCoefficientMap_isLocalized
    {R A σ : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (S : Submonoid R) [IsLocalization S A] (d : ℕ) :
    IsLocalizedModule S (homogeneousCoefficientMap (σ := σ) (A := A) d) := by
  let f : MvPolynomial σ R →ₗ[R] MvPolynomial σ A :=
    (mapAlgHom (Algebra.ofId R A)).toLinearMap
  have hf : IsBaseChange A f := .of_equiv (algebraTensorAlgEquiv R A).toLinearEquiv
    (fun p => by simp [f])
  letI : IsLocalizedModule S f := (isLocalizedModule_iff_isBaseChange S A f).mpr hf
  constructor
  · intro s
    convert ((IsLocalization.map_units A s).map
      (Algebra.lsmul R (A := A) R (homogeneousSubmodule σ A d))) using 1
    congr 1
    apply LinearMap.ext
    intro p
    exact (IsScalarTower.algebraMap_smul A (s : R) p).symm
  · intro p
    obtain ⟨⟨q, s⟩, hs⟩ := IsLocalizedModule.surj S f p.val
    refine ⟨⟨⟨homogeneousComponent d q, homogeneousComponent_mem d q⟩, s⟩, ?_⟩
    apply Subtype.ext
    change (s : R) • p.val = map (algebraMap R A) (homogeneousComponent d q)
    rw [← coefficient_map_homogeneousComponent]
    change (s : R) • p.val = homogeneousComponent d (f q)
    rw [← hs]
    ext a
    simp only [coeff_smul, coeff_homogeneousComponent]
    split_ifs with h
    · rfl
    · have hz : p.val.coeff a = 0 := by
        have he := congrArg (fun q : MvPolynomial σ A => q.coeff a) (homogeneousComponent_eq_self p.property)
        simpa only [coeff_homogeneousComponent, if_neg h] using he.symm
      rw [hz, smul_zero]
  · intro p q hpq
    obtain ⟨s, hs⟩ := IsLocalizedModule.exists_of_eq (S := S) (f := f)
      (congrArg Subtype.val hpq)
    exact ⟨s, Subtype.ext hs⟩

#print axioms homogeneousCoefficientMap_isLocalized
end HodgeLean.Foundations.Library.Hilbert
