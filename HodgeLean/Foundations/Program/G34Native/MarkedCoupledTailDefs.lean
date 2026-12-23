module
-- shake: keep-all

public import HodgeLean.Foundations.Library.Abelian.OrderedProductGeneratorModel
public import HodgeLean.Foundations.Library.Abelian.ProjectionLefschetzAction
public import HodgeLean.Foundations.Program.G34Native.MarkedJacobianQuotientDefs

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry MonoidalCategory
open HodgeLean.Adapters HodgeLean.RealDefs HodgeLean.Foundations
open scoped TensorProduct CategoryTheory.MonObj

namespace HodgeLean.Foundations.Program.G34Native.MarkedCoupledTail

open MarkedSupplierProjectors

attribute [local instance] Classical.decEq

/-- The supplier factors of the marked transported cover in the fixed signed order.
Source: Weil classes on abelian sixfolds and eightfolds of Weil type for Q(sqrt(-3)), v1.5,
§4 Proposition 4.6, spaces, classes and degrees. -/
def markedFactors (e : Fin 17 → ℕ) (he : ∀ j, 0 < e j)
    (t : ↥(marked_smoothing_domain (smoothing_power_neighborhood marked_plumbing_neighborhood e))) :
    Fin (Fintype.card (SignedCopies support (Expansion.weight expansion))) →
      AbelianQuotient.Variety :=
  fun j => (MarkedJacobianQuotient.projection e he t j).Q

/-- The wedge of an ordered frame, intended for the sum of the unselected eigenspaces.
Source: Weil classes on abelian sixfolds and eightfolds of Weil type for Q(sqrt(-3)), v1.5, §4 Proposition 4.6, spaces, classes and degrees. -/
def complementWedge {M : Type*} [AddCommGroup M] [Module ℂ M]
    {n : ℕ} (frame : Fin n → M) : ExteriorAlgebra ℂ M :=
  exteriorPower.ιMulti ℂ n frame

/-- The ordered external product of the complementary determinant generators.
Source: Weil classes on abelian sixfolds and eightfolds of Weil type for Q(sqrt(-3)), v1.5, §4 Proposition 4.6, spaces, classes and degrees. -/
def tailExterior {r : ℕ} (Q : Fin r → AbelianQuotient.Variety)
    (d : Fin r → ℕ) (frame : ∀ j, Fin (d j) → ℂ ⊗[ℚ] HQ (Q j).X 1) :
    ExteriorAlgebra ℂ (∀ j, ℂ ⊗[ℚ] HQ (Q j).X 1) :=
  (List.ofFn fun j : Fin r => ExteriorAlgebra.map
    (LinearMap.single ℂ (fun i : Fin r => ℂ ⊗[ℚ] HQ (Q i).X 1) j)
    (complementWedge (frame j))).prod

/-- The Betti tail class in the given occurrence order.
Source: Weil classes on abelian sixfolds and eightfolds of Weil type for Q(sqrt(-3)), v1.5, §4 Proposition 4.6, spaces, classes and degrees. -/
def tailClass {r : ℕ} (Q : Fin r → AbelianQuotient.Variety)
    (k : ℕ) (d : Fin r → ℕ) (frame : ∀ j, Fin (d j) → ℂ ⊗[ℚ] HQ (Q j).X 1) :
    ℂ ⊗[ℚ] HQ (orderedProductVariety Q).X (2 * k) :=
  orderedProduct_class Q k (tailExterior Q d frame)

/-- The tail coupled to the head exterior power by the complex cross product.
Source: Weil classes on abelian sixfolds and eightfolds of Weil type for Q(sqrt(-3)), v1.5, §4 Proposition 4.6, equation for the correspondence class. -/
def coupledClass {r : ℕ} (P : AbelianQuotient.Variety) (Q : Fin r → AbelianQuotient.Variety)
    (W : Submodule ℂ (ℂ ⊗[ℚ] HQ P.X 1)) (n c k : ℕ) (hc : n + 2 * k = 2 * c)
    (d : Fin r → ℕ) (frame : ∀ j, Fin (d j) → ℂ ⊗[ℚ] HQ (Q j).X 1) :
    ⋀[ℂ]^n W →ₗ[ℂ] ℂ ⊗[ℚ] HQ (orderedProductVariety (Fin.cons P Q)).X (2 * c) :=
  let B := orderedProductVariety Q
  letI := (torusCohomology_cupProductOf P.X).finite
  let realize :=
    (((cupProductOf P.X).cupWedgeMap n).baseChange ℂ ∘ₗ
      (HodgeBlocks.WeilAction.exteriorPowerBaseChangeEquiv n).symm.toLinearMap) ∘ₗ
        exteriorPower.map n W.subtype
  (HQ.castEquiv (P.X ⊗ B.X) hc).toLinearMap.baseChange ℂ ∘ₗ
    (cq8_crossC P.X B.X n (2 * k)).flip (tailClass Q k d frame) ∘ₗ realize

/-- The Lefschetz action transported along the projection pullback of a retracted factor.
Source: Weil classes on abelian sixfolds and eightfolds of Weil type for Q(sqrt(-3)), v1.5, §4 Proposition 4.6, Step 2. -/
def factorAction {J A : AbelianQuotient.Variety} (pol : HQ J.X 2)
    (inc : AbelianQuotient.Hom A J) (proj : AbelianQuotient.Hom J A)
    (degree : ℕ) (hpos : 0 < degree) (hret : inc.hom ≫ proj.hom = 𝟙 A.X ^ degree) :
    Module.End ℂ (ℂ ⊗[ℚ] HQ J.X 1) → Module.End ℂ (ℂ ⊗[ℚ] HQ A.X 1) :=
  (projectionPullback_lefschetz_intertwines pol inc proj degree hpos hret).choose

/-- The chosen action intertwines the ambient action via the specified pullback.
Source: Weil classes on abelian sixfolds and eightfolds of Weil type for Q(sqrt(-3)), v1.5, §4 Proposition 4.6, Step 2. -/
theorem factorAction_intertwines {J A : AbelianQuotient.Variety} (pol : HQ J.X 2)
    (inc : AbelianQuotient.Hom A J) (proj : AbelianQuotient.Hom J A)
    (degree : ℕ) (hpos : 0 < degree) (hret : inc.hom ≫ proj.hom = 𝟙 A.X ^ degree)
    (u : Module.End ℂ (ℂ ⊗[ℚ] HQ J.X 1)) (hu : u ∈ g32p_lefschetz J.X pol) :
    u ∘ₗ (homPullback proj.hom 1).baseChange ℂ =
      (homPullback proj.hom 1).baseChange ℂ ∘ₗ factorAction pol inc proj degree hpos hret u :=
  (projectionPullback_lefschetz_intertwines pol inc proj degree hpos hret).choose_spec u hu

example (e : Fin 17 → ℕ) (he : ∀ j, 0 < e j)
    (s : ↥(marked_smoothing_domain (smoothing_power_neighborhood marked_plumbing_neighborhood e))) :
    ∀ j, markedFactors e he s j = (MarkedJacobianQuotient.projection e he s j).Q := fun _ => rfl

example : complementWedge (Fin.elim0 : Fin 0 → ℂ) = 1 :=
  ExteriorAlgebra.ιMulti_zero_apply _

example :
    tailExterior (Fin.elim0 : Fin 0 → AbelianQuotient.Variety) Fin.elim0
      (fun j => j.elim0) = 1 := by
  rw [tailExterior, List.ofFn_zero, List.prod_nil]

example :
    tailClass (Fin.elim0 : Fin 0 → AbelianQuotient.Variety) 0 Fin.elim0
      (fun j => j.elim0) =
      orderedProduct_class (Fin.elim0 : Fin 0 → AbelianQuotient.Variety) 0 1 := by
  rw [tailClass, tailExterior, List.ofFn_zero, List.prod_nil]

set_option maxHeartbeats 400000 in
set_option maxRecDepth 4000 in
example (P : AbelianQuotient.Variety) :
    coupledClass P (Fin.elim0 : Fin 0 → AbelianQuotient.Variety) ⊥ 0 0 0 rfl
      Fin.elim0 (fun j => j.elim0) 0 = 0 :=
  LinearMap.map_zero _

example {J A : AbelianQuotient.Variety} (pol : HQ J.X 2)
    (inc : AbelianQuotient.Hom A J) (proj : AbelianQuotient.Hom J A)
    (degree : ℕ) (hpos : 0 < degree) (hret : inc.hom ≫ proj.hom = 𝟙 A.X ^ degree)
    (u : Module.End ℂ (ℂ ⊗[ℚ] HQ J.X 1)) (hu : u ∈ g32p_lefschetz J.X pol)
    (v : ℂ ⊗[ℚ] HQ A.X 1) :
    u ((homPullback proj.hom 1).baseChange ℂ v) =
      (homPullback proj.hom 1).baseChange ℂ (factorAction pol inc proj degree hpos hret u v) :=
  DFunLike.congr_fun (factorAction_intertwines pol inc proj degree hpos hret u hu) v

#print axioms markedFactors
#print axioms complementWedge
#print axioms tailExterior
#print axioms tailClass
#print axioms coupledClass
#print axioms factorAction
#print axioms factorAction_intertwines

end HodgeLean.Foundations.Program.G34Native.MarkedCoupledTail
