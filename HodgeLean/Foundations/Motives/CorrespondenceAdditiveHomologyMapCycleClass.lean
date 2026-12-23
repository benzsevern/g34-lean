module

public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import Mathlib.Algebra.Homology.ShortComplex.Ab

@[expose] public section

noncomputable section
open CategoryTheory
namespace HodgeLean.Foundations.Motives

/-- The actual map on additive cohomology sends a cycle class to the class of the mapped cycle. -/
theorem additiveComplex_homologyMap_homologyπ
    {K L : CochainComplex AddCommGrpCat.{0} ℤ} (f : K ⟶ L) (n : ℤ) (z : K.cycles n) :
    HomologicalComplex.homologyMap f n (K.homologyπ n z) =
      L.homologyπ n (HomologicalComplex.cyclesMap f n z) :=
  ConcreteCategory.congr_hom (HomologicalComplex.homologyπ_naturality f n) z

end HodgeLean.Foundations.Motives
