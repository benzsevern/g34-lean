module

public import HodgeLean.Foundations.Library.Hilbert.RelativeFibreClassTransport
public import HodgeLean.Foundations.Library.AlgebraicGeometry.SingularCycles.Basic

@[expose] public section

open CategoryTheory AlgebraicTopology.Singular
open HodgeLean.Foundations.Program HodgeLean.Foundations.Singular

namespace HodgeLean.Foundations.Library.Hilbert

theorem relativeFibreClass_pathPullback_of_supportedClass_aux
    {M : Type*} [TopologicalSpace M] {P : Type*} [TopologicalSpace P]
    (L : d1_LocalSystem M) (π : P → M) (hπ : Continuous π)
    (Y : M → TopCat.{0}) (k : ℕ)
    (mark : ∀ m, Cohomology ℚ (Y m) k ≃ₗ[ℚ] L.fiber m)
    (cls : ∀ p, L.fiber (π p))
    (T : TopCat.{0}) (S : Set T) (c : CohomologyWithSupport ℚ T S k)
    (j : ∀ p, Y (π p) ⟶ T)
    (hfibre : ∀ p, mark (π p) (forgetSupport ℚ (Y (π p)) ((j p) ⁻¹' S) k
      (cohomologyWithSupportMap ℚ k (j p) S c)) = cls p)
    (hpath : ∀ {p q} (γ : Path p q),
      ∃ (E : TopCat.{0}) (r : E ⟶ T)
        (ip : Y (π p) ⟶ E) (iq : Y (π q) ⟶ E)
        (back : Y (π q) ⟶ Y (π p))
        (cylinder : C(unitInterval × Y (π p), E)),
        ip ≫ r = j p ∧ iq ≫ r = j q ∧
        (∀ x : Y (π p), cylinder (0, x) = ip x) ∧
        (∀ x : Y (π q), cylinder (1, back x) = iq x) ∧
        (∀ v : Cohomology ℚ (Y (π p)) k,
          L.transport (Path.Homotopic.Quotient.mk (γ.map hπ)) (mark (π p) v) =
            mark (π q) (cohomologyMap ℚ k back v))) :
    ∀ {p q} (γ : Path p q),
      ∃ (E : TopCat.{0}) (ip : Y (π p) ⟶ E) (iq : Y (π q) ⟶ E)
        (back : Y (π q) ⟶ Y (π p)) (a : Cohomology ℚ E k),
        Nonempty (TopCat.Homotopy (back ≫ ip) iq) ∧
        (∀ v : Cohomology ℚ (Y (π p)) k,
          L.transport (Path.Homotopic.Quotient.mk (γ.map hπ)) (mark (π p) v) =
            mark (π q) (cohomologyMap ℚ k back v)) ∧
        mark (π p) (cohomologyMap ℚ k ip a) = cls p ∧
        mark (π q) (cohomologyMap ℚ k iq a) = cls q := by
  intro p q γ
  obtain ⟨E, r, ip, iq, back, cylinder, hp, hq, hzero, hone, hmark⟩ := hpath γ
  let a := forgetSupport ℚ E (r ⁻¹' S) k (cohomologyWithSupportMap ℚ k r S c)
  refine ⟨E, ip, iq, back, a, ?_, hmark, ?_, ?_⟩
  · exact ⟨{
      toFun := fun tx => cylinder (tx.1, back tx.2)
      continuous_toFun := cylinder.continuous.comp
        (continuous_fst.prodMk (back.hom.continuous.comp continuous_snd))
      map_zero_left := fun x => hzero (back x)
      map_one_left := hone }⟩
  · dsimp only [a]
    rw [AlgebraicGeometry.SingularCycles.pullback_forget r S k c,
      ← LinearMap.comp_apply, ← cohomologyMap_comp, hp,
      ← AlgebraicGeometry.SingularCycles.pullback_forget (j p) S k c]
    exact hfibre p
  · dsimp only [a]
    rw [AlgebraicGeometry.SingularCycles.pullback_forget r S k c,
      ← LinearMap.comp_apply, ← cohomologyMap_comp, hq,
      ← AlgebraicGeometry.SingularCycles.pullback_forget (j q) S k c]
    exact hfibre q

#print axioms relativeFibreClass_pathPullback_of_supportedClass_aux

end HodgeLean.Foundations.Library.Hilbert
