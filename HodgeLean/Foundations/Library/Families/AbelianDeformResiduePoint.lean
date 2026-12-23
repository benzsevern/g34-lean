module

public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-! The rational point supporting an Artinian small extension. -/

public section

namespace HodgeLean.Foundations.Library.Families.AbelianDeformResiduePoint

/-- For a surjection onto a nonzero algebra, the rational residue point of the source
factors through the target, with kernel the source's maximal ideal. -/
theorem exists_residuePoint_of_small
    {k R' R : Type*} [Field k] [CommRing R'] [IsLocalRing R'] [CommRing R] [Nontrivial R]
    [Algebra k R'] [Algebra k R] (π : R' →ₐ[k] R) (hπ : Function.Surjective π)
    (hres : Function.Bijective (algebraMap k (IsLocalRing.ResidueField R'))) :
    ∃ ρ : R →ₐ[k] k,
      RingHom.ker ((ρ : R →+* k).comp (π : R' →+* R)) = IsLocalRing.maximalIdeal R' := by
  let q := IsScalarTower.toAlgHom k R' (IsLocalRing.ResidueField R')
  have hq : RingHom.ker q.toRingHom = IsLocalRing.maximalIdeal R' := IsLocalRing.ker_residue
  have hker : RingHom.ker π.toRingHom ≤ RingHom.ker q.toRingHom := by
    rw [hq]
    exact IsLocalRing.le_maximalIdeal (RingHom.ker_ne_top π.toRingHom)
  let ρ := AlgHom.liftOfSurjective π hπ q hker
  let e := (AlgEquiv.ofBijective (Algebra.ofId k (IsLocalRing.ResidueField R')) hres).symm
  refine ⟨e.toAlgHom.comp ρ, ?_⟩
  ext x
  rw [← hq, RingHom.mem_ker, RingHom.mem_ker]
  change e (ρ (π x)) = 0 ↔ q x = 0
  rw [show ρ (π x) = q x from AlgHom.liftOfSurjective_apply π hπ q hker x, ← e.map_zero]
  exact e.injective.eq_iff

#print axioms exists_residuePoint_of_small

end HodgeLean.Foundations.Library.Families.AbelianDeformResiduePoint
