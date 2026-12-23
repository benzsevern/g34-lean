module

public import HodgeLean.Foundations.Library.Topology.ConstantQuotientLiftsProofs

/-! # Lifts from sheaf extensions with constant integer quotient

Local lifts of the integer generator and their overlap equations give a global
morphism under the short exact sequence. The signed boundary comparison uses
an actual lift into the singular sheaf complex and a contractible-open basis.
-/

@[expose] public noncomputable section

open AlgebraicTopology.Singular CategoryTheory Opposite TopologicalSpace
open HodgeLean.Foundations.Program HodgeLean.Foundations.LefschetzOneOne.StageTwo

namespace HodgeLean.Topology.RationalSheafComparison

/-- Glue local images of lifts of the integer generator. The images have the
same overlap defects as the source lifts, after mapping the kernel by `j`.
Source: Mathlib, `Topology/Sheaves/SheafCondition/UniqueGluing.lean`,
`TopCat.Sheaf.existsUnique_gluing'` (v4.36.0 seed, checked against source). -/
theorem exists_sheafMorphism_of_local_lifts_of_one
    {T : TopCat.{0}} {ι : Type} (U : ι → Opens T) (hU : ∀ x : T, ∃ i, x ∈ U i)
    {A M F G : TopCat.Sheaf AddCommGrpCat T}
    (f : A ⟶ M)
    (g : M ⟶ (TopCat.Sheaf.constantFunctor T).obj (AddCommGrpCat.of (ULift ℤ)))
    (hfg : f ≫ g = 0) (hS : (ShortComplex.mk f g hfg).ShortExact)
    (j : A ⟶ F) (d : F ⟶ G) (hj : j ≫ d = 0)
    (w : (TopCat.Sheaf.constantFunctor T).obj (AddCommGrpCat.of (ULift ℤ)) ⟶ G)
    (s : ∀ i, M.obj.obj (op (U i))) (b : ∀ i, F.obj.obj (op (U i)))
    (hs : ∀ i, g.hom.app (op (U i)) (s i) =
      (toSheafify (Opens.grothendieckTopology T)
        ((Functor.const _).obj (AddCommGrpCat.of (ULift ℤ)))).app (op (U i)) ⟨1⟩)
    (hb : ∀ i, d.hom.app (op (U i)) (b i) =
      w.hom.app (op (U i)) (g.hom.app (op (U i)) (s i)))
    (hab : ∀ i k, ∃ a : A.obj.obj (op (U i ⊓ U k)),
      M.obj.map (homOfLE (inf_le_left : U i ⊓ U k ≤ U i)).op (s i) -
        M.obj.map (homOfLE (inf_le_right : U i ⊓ U k ≤ U k)).op (s k) =
          f.hom.app (op (U i ⊓ U k)) a ∧
      F.obj.map (homOfLE (inf_le_left : U i ⊓ U k ≤ U i)).op (b i) -
        F.obj.map (homOfLE (inf_le_right : U i ⊓ U k ≤ U k)).op (b k) =
          j.hom.app (op (U i ⊓ U k)) a) :
    ∃ m : M ⟶ F, f ≫ m = j ∧ m ≫ d = g ≫ w :=
  ConstantQuotientLiftsProofs.exists_sheafMorphism_of_local_lifts_of_one_aux
    U hU f g hfg hS j d hj w s b hs hb hab

/-- A lift of the degree-one singular quotient map with differential the
negative sheafified cocycle identifies the compared degree-two class with the
connecting map applied to the extension class.
Source: Bredon, *Sheaf Theory*, 2nd ed. (1997), III.1, Theorem 1.1
(checked against source in the comparison supplier); Weibel,
*An Introduction to Homological Algebra* (1994), §3.4 (citation not checked against the text). -/
theorem comparison_homologyπ_eq_boundary_of_lift
    (T : TopCat.{0})
    (hT : ∀ (x : T) (U : Opens T), x ∈ U → ∃ V : Opens T, x ∈ V ∧ ContractibleSpace V ∧ V ≤ U)
    {M : TopCat.Sheaf AddCommGrpCat T}
    (f : (singularZeroQuotientSequence T).X₃ ⟶ M)
    (g : M ⟶ (TopCat.Sheaf.constantFunctor T).obj (AddCommGrpCat.of (ULift ℤ)))
    (hfg : f ≫ g = 0) (hS : (ShortComplex.mk f g hfg).ShortExact)
    (a : (SingularCochainComplex ℚ T).cycles 2)
    (m : M ⟶ singularCochainSheaf ℚ T 1)
    (hm : f ≫ m = singularQuotientToOne T)
    (hd : m ≫ (singularCochainSheafComplex ℚ T).d 1 2 =
      g ≫ (-((integerHomIso T).inv.app (singularCochainSheaf ℚ T 2))
        ((singularGlobalComparison T).f 2 ((SingularCochainComplex ℚ T).iCycles 2 a)))) :
    comparison T hT 2 ((SingularCochainComplex ℚ T).homologyπ 2 a) =
      Sheaf.H.δ.{0} (singularZeroQuotient_shortExact T) 1 2 rfl
        (ShortComplex.ShortExact.extClass.{0} hS) :=
  ConstantQuotientLiftsProofs.comparison_homologyπ_eq_boundary_of_lift_aux
    T hT f g hfg hS a m hm hd

#print axioms exists_sheafMorphism_of_local_lifts_of_one
#print axioms comparison_homologyπ_eq_boundary_of_lift

end HodgeLean.Topology.RationalSheafComparison
