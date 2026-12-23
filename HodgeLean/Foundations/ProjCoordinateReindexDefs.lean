module

public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Functor
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

@[expose] public section

noncomputable section

namespace HodgeLean.Foundations

universe u v

open CategoryTheory AlgebraicGeometry MvPolynomial

attribute [local instance] MvPolynomial.gradedAlgebra

/-- Reindex projective coordinates along `e`. The forward scheme map uses inverse renaming
on the polynomial ring, and the inverse scheme map uses forward renaming.
Source: Hartshorne, *Algebraic Geometry*, §II.2; Mathlib `Proj.map` and
`MvPolynomial.IsHomogeneous.rename_isHomogeneous`. -/
def projCoordinateReindex {R : Type u} {ι κ : Type v} [CommRing R] (e : ι ≃ κ) :
    Proj (homogeneousSubmodule ι R) ≅ Proj (homogeneousSubmodule κ R) := by
  let f : homogeneousSubmodule ι (R) →+*ᵍ
      homogeneousSubmodule κ (R) :=
    { (rename e).toRingHom with
      map_mem := fun h => h.rename_isHomogeneous }
  let g : homogeneousSubmodule κ (R) →+*ᵍ
      homogeneousSubmodule ι (R) :=
    { (rename e.symm).toRingHom with
      map_mem := fun h => h.rename_isHomogeneous }
  have hf : HomogeneousIdeal.irrelevant (homogeneousSubmodule κ (R)) ≤
      (HomogeneousIdeal.irrelevant (homogeneousSubmodule ι (R))).map f := by
    intro x hx
    rw [← show f (g x) = x by simp [f, g]]
    apply Ideal.mem_map_of_mem
    rw [HomogeneousIdeal.mem_irrelevant_iff] at hx
    change GradedRing.proj (homogeneousSubmodule ι (R)) 0 (g x) = 0
    rw [GradedRing.proj_apply] at hx ⊢
    rw [← g.map_directSumDecompose, hx, map_zero]
  have hg : HomogeneousIdeal.irrelevant (homogeneousSubmodule ι (R)) ≤
      (HomogeneousIdeal.irrelevant (homogeneousSubmodule κ (R))).map g := by
    intro x hx
    rw [← show g (f x) = x by simp [f, g]]
    apply Ideal.mem_map_of_mem
    rw [HomogeneousIdeal.mem_irrelevant_iff] at hx
    change GradedRing.proj (homogeneousSubmodule κ (R)) 0 (f x) = 0
    rw [GradedRing.proj_apply] at hx ⊢
    rw [← f.map_directSumDecompose, hx, map_zero]
  let hom := Proj.map g hg
  let inv := Proj.map f hf
  refine ⟨hom, inv, ?_, ?_⟩
  · rw [← Proj.map_comp]
    have hgf : g.comp f = GradedRingHom.id _ := by
      ext x
      simp [f, g]
    simpa only [hgf] using
      (Proj.map_id (𝒜 := homogeneousSubmodule ι (R)))
  · rw [← Proj.map_comp]
    have hfg : f.comp g = GradedRingHom.id _ := by
      ext x
      simp [f, g]
    simpa only [hfg] using
      (Proj.map_id (𝒜 := homogeneousSubmodule κ (R)))

example {R : Type u} {ι κ : Type v} [CommRing R] (e : ι ≃ κ) :
    Proj (homogeneousSubmodule ι R) ⟶ Proj (homogeneousSubmodule κ R) :=
  (projCoordinateReindex e).hom

end HodgeLean.Foundations
