module

public import HodgeLean.Foundations.Algebraic.GrassmannianDefs

@[expose] public section

/-! # Grassmannian representability: the Plücker charts

The Plücker coordinates are homogeneous of degree one and generate the Plücker coordinate ring,
so their basic opens cover the Grassmannian.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MvPolynomial

namespace HodgeLean.Foundations.Algebraic

attribute [local instance] MvPolynomial.gradedAlgebra

theorem f5rep_pluckerCoord_mem (k n : ℕ) (I : f5_PluckerIndex k n) :
    f5_pluckerCoord k n I ∈ f5_pluckerGrading k n 1 :=
  ⟨X I, isHomogeneous_X _ _, rfl⟩

theorem f5rep_adjoin_pluckerCoord (k n : ℕ) :
    Algebra.adjoin (f5_pluckerGrading k n 0) (Set.range (f5_pluckerCoord k n)) = ⊤ := by
  rw [eq_top_iff]
  rintro x -
  obtain ⟨p, rfl⟩ := AlgHom.rangeRestrict_surjective (f5_pluckerHom k n) x
  change f5_pluckerSurj k n p ∈ _
  induction p using MvPolynomial.induction_on with
  | C a =>
    have : f5_pluckerSurj k n (C a) = algebraMap (f5_pluckerGrading k n 0) _
        ⟨f5_pluckerSurj k n (C a), ⟨C a, isHomogeneous_C _ _, rfl⟩⟩ := rfl
    rw [this]; exact Subalgebra.algebraMap_mem _ _
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p i hp => rw [map_mul]; exact mul_mem hp (Algebra.subset_adjoin ⟨i, rfl⟩)

theorem f5rep_charts_cover (k n : ℕ) : (⨆ I, f5_chart k n I) = ⊤ :=
  Proj.iSup_basicOpen_eq_top' _ _ (fun I => ⟨1, f5rep_pluckerCoord_mem k n I⟩)
    (f5rep_adjoin_pluckerCoord k n)

end HodgeLean.Foundations.Algebraic
