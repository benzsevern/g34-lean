module

public import HodgeLean.Adapters.DegreeOneLatticeLoops
public import HodgeLean.Foundations.Program.VariationHodgeDefs

@[expose] public section

open CategoryTheory
open HodgeLean.Foundations.Program HodgeLean.Foundations.Singular
open AlgebraicTopology.Singular

namespace HodgeLean.Foundations.Library.Hilbert

theorem relativeFibreClass_transport_of_pathPullback_aux
    {M : Type*} [TopologicalSpace M] {P : Type*} [TopologicalSpace P]
    (L : d1_LocalSystem M) (π : P → M) (hπ : Continuous π)
    (Y : M → TopCat.{0}) (k : ℕ)
    (mark : ∀ m, Cohomology ℚ (Y m) k ≃ₗ[ℚ] L.fiber m)
    (cls : ∀ p, L.fiber (π p))
    (hpullback : ∀ {p q} (γ : Path p q),
      ∃ (E : TopCat.{0}) (ip : Y (π p) ⟶ E) (iq : Y (π q) ⟶ E)
        (back : Y (π q) ⟶ Y (π p)) (a : Cohomology ℚ E k),
        Nonempty (TopCat.Homotopy (back ≫ ip) iq) ∧
        (∀ v : Cohomology ℚ (Y (π p)) k,
          L.transport (Path.Homotopic.Quotient.mk (γ.map hπ)) (mark (π p) v) =
            mark (π q) (cohomologyMap ℚ k back v)) ∧
        mark (π p) (cohomologyMap ℚ k ip a) = cls p ∧
        mark (π q) (cohomologyMap ℚ k iq a) = cls q) :
    ∀ {p q} (γ : Path p q),
      L.transport (Path.Homotopic.Quotient.mk (γ.map hπ)) (cls p) = cls q := by
  intro p q γ
  obtain ⟨E, ip, iq, back, a, ⟨homotopy⟩, hmark, hp, hq⟩ := hpullback γ
  have hrestriction :
      cohomologyMap ℚ k back (cohomologyMap ℚ k ip a) = cohomologyMap ℚ k iq a := by
    rw [← LinearMap.comp_apply, ← cohomologyMap_comp,
      HodgeLean.Adapters.cohomologyMap_eq_of_homotopy homotopy k]
  rw [← hp, hmark (cohomologyMap ℚ k ip a), hrestriction, hq]

#print axioms relativeFibreClass_transport_of_pathPullback_aux

end HodgeLean.Foundations.Library.Hilbert
