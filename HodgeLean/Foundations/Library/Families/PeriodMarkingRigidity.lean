module

public import HodgeLean.Foundations.Library.Families.PeriodMarkingRigidityProofs

/-! # Rigidity of integral period markings

A continuous family of marked loops in a product makes evaluation against a transported
degree-one class locally constant. Over a preconnected base, the identity at the reference
point determines the comparison. The geometric inputs for the prescribed ordinary G34
family concern its exact classifying map and the straight loops of its fixed lattice.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory HodgeLean.Adapters HodgeLean.RealDefs
open HodgeLean.Foundations.Library.Hilbert.FlatFamilyFibreClassProps (homeoHom)
open HodgeLean.Topology.RationalSheafComparison (sheafPullback sheafPullback_comp sheafPullback_id)

namespace HodgeLean.Foundations.Library.Families.PeriodMarkingRigidity

/-- Evaluating a transported degree-one class on a continuously transported integral lattice vector
is locally constant. Source: Voisin, *Hodge Theory and Complex Algebraic Geometry I* (2002), §9.1
(citation not checked against the text); `loopPeriod_eq_of_homotopy` and `loopPeriod_comp`. -/
theorem isLocallyConstant_transportedPeriod
    {B : Type} [TopologicalSpace B] [LocallyPathConnectedSpace B]
    (X : B → Over (Spec (CommRingCat.of ℂ)))
    [∀ b, GrpObj (X b)] [∀ b, IsIntegral (X b).left]
    [∀ b, Smooth (X b).hom] [∀ b, IsProjective (X b).hom]
    (origin : B) (τ : ∀ b, ComplexPoint (X origin) ≃ₜ ComplexPoint (X b))
    (v : ∀ b, abelianPeriodLattice (X b))
    (hloop : Continuous (fun z : B × UnitAddCircle ↦ (τ z.1).symm
      (abelianLatticeLoop (X z.1) (v z.1) z.2)))
    (x : HQ (X origin) 1) :
    IsLocallyConstant (fun b ↦ abelianPeriodEquiv (X b)
      (sheafPullback (homeoHom (τ b).symm) 1 x) (v b)) :=
  isLocallyConstant_transportedPeriod_aux X origin τ v hloop x

/-- The reference and fibre period pairings agree in a normalized continuous transport over a
preconnected base. Source: Voisin, *Hodge Theory and Complex Algebraic Geometry I* (2002), §9.1
(citation not checked against the text); `IsLocallyConstant.apply_eq_of_preconnectedSpace` and
functoriality of pullback. -/
theorem period_eq_of_continuousMarkedLoops
    {B : Type} [TopologicalSpace B] [LocallyPathConnectedSpace B] [PreconnectedSpace B]
    (X : B → Over (Spec (CommRingCat.of ℂ)))
    [∀ b, GrpObj (X b)] [∀ b, IsIntegral (X b).left]
    [∀ b, Smooth (X b).hom] [∀ b, IsProjective (X b).hom]
    (origin : B) (τ : ∀ b, ComplexPoint (X origin) ≃ₜ ComplexPoint (X b))
    (hτ : τ origin = Homeomorph.refl _) (v : ∀ b, abelianPeriodLattice (X b))
    (hloop : Continuous (fun z : B × UnitAddCircle ↦ (τ z.1).symm
      (abelianLatticeLoop (X z.1) (v z.1) z.2)))
    (b : B) (x : HQ (X b) 1) :
    abelianPeriodEquiv (X origin) (sheafPullback (homeoHom (τ b)) 1 x) (v origin) =
      abelianPeriodEquiv (X b) x (v b) := by
  let y : HQ (X origin) 1 := sheafPullback (homeoHom (τ b)) 1 x
  have hlc := isLocallyConstant_transportedPeriod X origin τ v hloop y
  have h := hlc.apply_eq_of_preconnectedSpace origin b
  have hid : homeoHom (τ origin).symm = 𝟙 _ := by
    rw [hτ]
    exact TopCat.ext fun _ ↦ rfl
  have hy : sheafPullback (homeoHom (τ origin).symm) 1 y = y :=
    (congrArg (fun f ↦ sheafPullback f 1 y) hid).trans (sheafPullback_id _ 1 y)
  have hcomp : homeoHom (τ b).symm ≫ homeoHom (τ b) = 𝟙 _ :=
    TopCat.ext fun t ↦ (τ b).apply_symm_apply t
  have hx : sheafPullback (homeoHom (τ b).symm) 1 y = x :=
    (sheafPullback_comp (homeoHom (τ b).symm) (homeoHom (τ b)) 1 x).symm.trans
      ((congrArg (fun f ↦ sheafPullback f 1 x) hcomp).trans (sheafPullback_id _ 1 x))
  calc
    abelianPeriodEquiv (X origin) y (v origin) =
        abelianPeriodEquiv (X origin) (sheafPullback (homeoHom (τ origin).symm) 1 y) (v origin) :=
      (congrArg (fun w : HQ (X origin) 1 ↦ abelianPeriodEquiv (X origin) w (v origin)) hy).symm
    _ = abelianPeriodEquiv (X b) (sheafPullback (homeoHom (τ b).symm) 1 y) (v b) := h
    _ = abelianPeriodEquiv (X b) x (v b) :=
      congrArg (fun w : HQ (X b) 1 ↦ abelianPeriodEquiv (X b) w (v b)) hx

section G34

open HodgeLean.Papers HodgeLean.Foundations.Program
open HodgeLean.Foundations.Program.G34Native
open HodgeLean.Foundations.Program.G34Native.G34PaperHmwc

local notation "F" => boundary_g34_universalFamily
local macro "FixedMarkings" : term =>
  `(weilPeriodIntegralMarking 3 1 (by norm_num) (F).univ boundary_g34_universalFamily_fibres)

/-- The exact classifying map of the theta-framed fibres is continuous in the given ordinary model.
Source: Severn, G34 v1.5, §2.1 `subsec:moduli`, TeX 149–151 (checked against source). -/
theorem continuous_ordinaryClassifyingMap_of_markedFibres
    {n : ℕ} (M : OrdinaryModel n) (D : MarkedFibres n) (hn : 3 ≤ n) :
    Continuous (G34PDBridge.paperClassifyingMap M.pt D.obj D.thetaType) :=
  continuous_ordinaryClassifyingMap_of_markedFibres_aux M D hn

/-- The straight loop of each prescribed period vector varies continuously in the total
ordinary family through the canonical fibre isomorphisms.
Source: Severn, G34 v1.5, §2.1 `subsec:moduli`, TeX 149–151 and proof of `thm:transfer`,
TeX 369–371 (checked against source), for the family on the fixed lattice. -/
theorem continuous_ordinaryMarkedLoop
    {n : ℕ} (M : OrdinaryModel n) [Smooth M.πM] (D : MarkedFibres n) (hn : 3 ≤ n)
    (l : weil_period_Lattice (Fin 4 ⊕ Fin 4)) :
    let S := Over.mk M.πM
    let A := M.family hn
    let q := G34PDBridge.paperClassifyingMap M.pt D.obj D.thetaType
    Continuous (fun z : (wtr_Domain 4) × UnitAddCircle ↦
      G34PDBridge.fibreIncl S A (q z.1)
        (Point.map (D.ordinaryIso M hn z.1).inv
          (abelianLatticeLoop ((F).univ z.1).X (FixedMarkings z.1 l) z.2))) :=
  continuous_ordinaryMarkedLoop_aux M D hn l

#print axioms isLocallyConstant_transportedPeriod
#print axioms period_eq_of_continuousMarkedLoops
#print axioms continuous_ordinaryClassifyingMap_of_markedFibres
#print axioms continuous_ordinaryMarkedLoop

end G34

end HodgeLean.Foundations.Library.Families.PeriodMarkingRigidity
