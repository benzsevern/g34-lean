module
-- shake: keep-all

import HodgeLean.Foundations.Program.G34Native.MarkedPhiSlitTransport
import HodgeLean.Foundations.Program.G34Native.MarkedPhiBasisCycles
import HodgeLean.Foundations.Program.G34Native.MarkedPhiCycleInputs
import HodgeLean.Foundations.Program.G34Native.MarkedReferencePrymMeridian
import HodgeLean.Foundations.Program.G34Native.MarkedLeafBraid
import HodgeLean.Foundations.Program.G34Native.MarkedPhiIntertwine
import HodgeLean.Foundations.Program.G34Native.MarkedPrintedLogarithms

public import HodgeLean.Foundations.Program.G34Native.MarkedPhiSlitTransportChecksProofs

noncomputable section
open CategoryTheory
open scoped BigOperators Matrix TensorProduct UpperHalfPlane
open HodgeLean.Papers HodgeLean.RealDefs HodgeLean.Adapters

namespace HodgeLean.Foundations.Program.G34Native

local notation "Index" => (Fin 4 ⊕ Fin 4)
local notation "Braid" => (FundamentalGroup _
  (marked_plumbing_configuration marked_plumbing_basepoint))

private theorem matrix_eq_of_returning_cycle_displacements
    {K : Type*} [Field K] (ι : ParabolicK →+* K) (R : Braid →* Matrix Index Index K)
    {g : Fin 17 → Braid}
    (hfixed : ∀ j i, Matrix.toLin' (R (g j))
      (Pi.basisFun K Index (Sum.inl i)) = Pi.basisFun K Index (Sum.inl i))
    (hslide : ∀ j i, Matrix.toLin' (R (g j))
        (Pi.basisFun K Index (Sum.inr i)) - Pi.basisFun K Index (Sum.inr i) =
      ∑ k : Fin 4, ι (g34b_X j k i) • Pi.basisFun K Index (Sum.inl k)) :
    ∀ j, R (g j) = 1 + (g34b_N j).map ι := by
  intro j
  apply Matrix.toLin'.injective
  apply LinearMap.ext
  intro x
  have h := marked_plumbing_positive_matrix_of_cycles ι (LinearEquiv.refl K (Index → K))
    (fun j ↦ Matrix.toLin' (R (g j))) hfixed hslide j x
  change Matrix.toLin' (R (g j)) x = _ at h
  rw [h]
  have hblock : (g34b_N j).map ι =
      Matrix.fromBlocks 0 ((g34b_X j).map ι) 0 0 := by
    simp only [g34b_N, Matrix.fromBlocks_map, Matrix.map_zero _ (map_zero ι)]
  rw [hblock]
  simp only [Matrix.toLin'_apply, Matrix.add_mulVec, Matrix.one_mulVec,
    Matrix.fromBlocks_mulVec, Matrix.zero_mulVec, zero_add, add_zero]

-- At the integral level each local square compares two lattice transports.
example {B : Type*} [TopologicalSpace B]
    (H G : b2_LatticeLocalSystem B)
    (piece : MorphismProperty (FundamentalGroupoid B))
    (F : ∀ b : B, G.functor.obj (FundamentalGroupoid.mk b) ⟶
      H.functor.obj (FundamentalGroupoid.mk b))
    (Cycle : B → AddCommGrpCat)
    (cycles : ∀ b, Cycle b ⟶ G.functor.obj (FundamentalGroupoid.mk b))
    (hspan : ∀ b, Epi (cycles b))
    (hpiece : ∀ (b d : B) (p : Path.Homotopic.Quotient b d),
      piece (show FundamentalGroupoid.mk b ⟶ FundamentalGroupoid.mk d from p) →
      let a : FundamentalGroupoid.mk b ⟶ FundamentalGroupoid.mk d := p
      cycles b ≫ (F b ≫ H.functor.map a) = cycles b ≫ (G.functor.map a ≫ F d))
    {b d : B} (p : Path.Homotopic.Quotient b d) (hp : piece.multiplicativeClosure
      (show FundamentalGroupoid.mk b ⟶ FundamentalGroupoid.mk d from p)) :
    let a : FundamentalGroupoid.mk b ⟶ FundamentalGroupoid.mk d := p
    F b ≫ H.functor.map a = G.functor.map a ≫ F d :=
  path_comparison_of_chart_pieces H.functor G.functor piece F Cycle cycles hspan hpiece p hp

-- The complex evaluation uses the same character-field coefficients.
set_option maxHeartbeats 400000 in
example
    (mark : (Index → ℂ) ≃ₗ[ℂ] Module.End.eigenspace
      ((markedPrintedGeometricPrymFamily.toPrymFamily.fiber printedCoverBase).W.J.baseChange ℂ)
      (HodgeBlocks.WeilAction.omegaC 3))
    (transport : Braid →* (Module.End.eigenspace
      ((markedPrintedGeometricPrymFamily.toPrymFamily.fiber printedCoverBase).W.J.baseChange ℂ)
      (HodgeBlocks.WeilAction.omegaC 3) ≃ₗ[ℂ] _))
    (hfixed : ∀ j i, transport (markedPhiPositiveBraid j)
      (mark (Pi.basisFun ℂ Index (Sum.inl i))) =
        mark (Pi.basisFun ℂ Index (Sum.inl i)))
    (hslide : ∀ j i, transport (markedPhiPositiveBraid j)
        (mark (Pi.basisFun ℂ Index (Sum.inr i))) -
      mark (Pi.basisFun ℂ Index (Sum.inr i)) =
        ∑ k : Fin 4, hp_embed (g34b_X j k i) • mark (Pi.basisFun ℂ Index (Sum.inl k))) :
    ∃ ρ : Braid →* Matrix Index Index ℂ,
      (∀ b x, mark (Matrix.toLin' (ρ b) x) = transport b (mark x)) ∧
      ∀ j, ρ (markedPhiPositiveBraid j) = 1 + (g34b_N j).map hp_embed :=
  marked_plumbing_geometric_matrix_action mark transport
    (marked_plumbing_positive_matrix_of_cycles hp_embed mark
      (fun j ↦ (transport (markedPhiPositiveBraid j)).toLinearMap) hfixed hslide)

section

variable {W : TopologicalSpace.Opens (Fin 17 → ℂ)}
    {s : marked_smoothing_domain W → PrintedCoverIndex}
    (D : MarkedDiagonalIntegralData W s)
    (c : Fin 17 → ℕ) (rev : Bool)
    (f : C(boundary_punctured 17, {q : marked_plumbing_neighborhood // ∀ j, q.val j ≠ 0}))
    (hbase : f (boundary_cover 17 (fun _ ↦ D.reference)) = marked_plumbing_basepoint)

local notation "refPoint" => (boundary_cover 17 (fun _ ↦ D.reference))
local notation "braidMap" => (markedPhiBoundaryBraid f hbase)
local notation "meridian" => (fun j ↦ braidMap (FundamentalGroup.fromPath
  (Path.Homotopic.Quotient.mk (boundary_loop (fun _ ↦ D.reference) j))))
private def inverseMeridianMultiplicity (c : Fin 17 → ℕ) (rev : Bool) (j : Fin 17) : ℤ :=
  (if rev then (1 : ℤ) else -1) * (c j : ℤ)
-- The inverse braid action is read over the full rational fibre.
set_option maxHeartbeats 400000 in
private theorem firstReturnMeridianSquareZero
    (hpower : ∀ (b : boundary_punctured 17),
      (∀ k : Fin 17, ‖b.val k‖ = ‖(refPoint).val k‖) →
      ∀ k : Fin 17,
        (f b).val.val k =
          (let u := b.val k / (refPoint).val k
           if rev then starRingEnd ℂ u else u) ^ c k)
    (e : D.variation.L.fiber refPoint ≃ₗ[ℚ] (Index → ParabolicK))
    (R : Braid →* Matrix Index Index ParabolicK)
    (returns : Fin 17 → ℕ)
    (hcount : ∀ j, c j = markedRootPlumbingHurwitzPeriod j * returns j)
    (hreturn : ∀ j,
      R (markedPhiPositiveBraid j ^ markedRootPlumbingHurwitzPeriod j) =
        1 + g34b_N j)
    (hbased : ∀ g : FundamentalGroup (boundary_punctured 17) refPoint,
      ∀ x, e (D.variation.L.transport (FundamentalGroup.toPath g) x) =
        Matrix.toLin' (R (braidMap g)⁻¹) (e x)) :
    ∀ j : Fin 17,
      ((boundary_monodromy D.variation (fun _ ↦ D.reference) j).toLinearMap - 1) ^ 2 = 0 := by
  have horiented (j : Fin 17) :
      meridian j = (if rev then (markedPhiPositiveBraid j)⁻¹ else markedPhiPositiveBraid j) ^ c j :=
    marked_plumbing_signed_meridian (fun _ ↦ D.reference) c rev f hbase hpower j
  refine marked_plumbing_monodromy_sq_zero_of_rational_comparison D e (inverseMeridianMultiplicity returns rev) (htransport := ?_)
  intro j x
  have hj := hbased (FundamentalGroup.fromPath
    (Path.Homotopic.Quotient.mk (boundary_loop (fun _ ↦ D.reference) j))) x
  change e (boundary_monodromy D.variation (fun _ ↦ D.reference) j x) =
    Matrix.toLin' (R (meridian j)⁻¹) (e x) at hj
  rw [hj]
  have hinv : (meridian j)⁻¹ =
      (if !rev then (markedPhiPositiveBraid j)⁻¹ else markedPhiPositiveBraid j) ^ c j := by
    calc
      _ = ((if rev then (markedPhiPositiveBraid j)⁻¹ else markedPhiPositiveBraid j) ^ c j)⁻¹ :=
        congrArg Inv.inv (horiented j)
      _ = _ := by
        cases rev
        · exact (inv_pow (markedPhiPositiveBraid j) (c j)).symm
        · exact (congrArg Inv.inv (inv_pow (markedPhiPositiveBraid j) (c j))).trans (inv_inv _)
  let firstReturn := markedPhiPositiveBraid j ^ markedRootPlumbingHurwitzPeriod j
  have hreturnInv : (meridian j)⁻¹ =
      (if !rev then firstReturn⁻¹ else firstReturn) ^ returns j := by
    rw [hinv, hcount j]
    dsimp only [firstReturn]
    split_ifs <;> simp only [pow_mul, inv_pow]
  have hsq := oriented_pow_sub_one_of_sq_zero R firstReturn (g34b_N j)
    (hreturn j) (g34b_h1 j j) (returns j) (!rev)
  rw [← hreturnInv] at hsq
  have hsign : ((if !rev then (-1 : ℤ) else 1) * (returns j : ℤ)) = inverseMeridianMultiplicity returns rev j := by
    cases rev <;> rfl
  have hscalar : inverseMeridianMultiplicity returns rev j • g34b_N j =
      (inverseMeridianMultiplicity returns rev j : ParabolicK) • g34b_N j := by
    exact (Int.cast_smul_eq_zsmul ParabolicK (inverseMeridianMultiplicity returns rev j) (g34b_N j)).symm
  have hmat : R (meridian j)⁻¹ = 1 + (inverseMeridianMultiplicity returns rev j : ParabolicK) • g34b_N j := by
    rw [← sub_add_cancel (R (meridian j)⁻¹) 1, hsq, hsign, hscalar, add_comm]
  rw [hmat]
  simp only [map_add, Matrix.toLin'_one, map_smul, LinearMap.add_apply,
    LinearMap.smul_apply, LinearMap.id_apply]

-- The quotient calculation supplies the two columns of the returning matrix.
set_option maxHeartbeats 400000 in
example
    (hpower : ∀ (b : boundary_punctured 17),
      (∀ k : Fin 17, ‖b.val k‖ = ‖(refPoint).val k‖) →
      ∀ k : Fin 17,
        (f b).val.val k =
          (let u := b.val k / (refPoint).val k
           if rev then starRingEnd ℂ u else u) ^ c k)
    (e : D.variation.L.fiber refPoint ≃ₗ[ℚ] (Index → ParabolicK))
    (R : Braid →* Matrix Index Index ParabolicK)
    (returns : Fin 17 → ℕ)
    (hcount : ∀ j, c j = markedRootPlumbingHurwitzPeriod j * returns j)
    (hinterval : ∀ j i (h : printedIntervalCycleParameterIncrement j i ∈
        pc_Z printedParabolicTuple),
      Matrix.toLin' (R ((markedPhiPositiveBraid j) ^ markedRootPlumbingHurwitzPeriod j)) (Pi.basisFun ParabolicK Index i) -
        Pi.basisFun ParabolicK Index i =
        printedParabolicBasis.equivFun
          (Submodule.Quotient.mk ⟨printedIntervalCycleParameterIncrement j i, h⟩))
    (hbased : ∀ g : FundamentalGroup (boundary_punctured 17) refPoint,
      ∀ x, e (D.variation.L.transport (FundamentalGroup.toPath g) x) =
        Matrix.toLin' (R (braidMap g)⁻¹) (e x)) :
    ∀ j : Fin 17,
      ((boundary_monodromy D.variation (fun _ ↦ D.reference) j).toLinearMap - 1) ^ 2 = 0 := by
  apply firstReturnMeridianSquareZero D c rev f hbase hpower e R returns hcount ?_ hbased
  have hcolumns :
      (∀ j i, Matrix.toLin' (R ((markedPhiPositiveBraid j) ^ markedRootPlumbingHurwitzPeriod j))
        (Pi.basisFun ParabolicK Index (Sum.inl i)) = Pi.basisFun ParabolicK Index (Sum.inl i)) ∧
      (∀ j i, Matrix.toLin' (R ((markedPhiPositiveBraid j) ^ markedRootPlumbingHurwitzPeriod j))
          (Pi.basisFun ParabolicK Index (Sum.inr i)) - Pi.basisFun ParabolicK Index (Sum.inr i) =
        ∑ k : Fin 4, g34b_X j k i • Pi.basisFun ParabolicK Index (Sum.inl k)) := by
    let coordinates := printedParabolicBasis.equivFun.toLinearMap
    have hcoord (i : Index) :
        coordinates (printedParabolicBasis i) = Pi.basisFun ParabolicK Index i := by
      funext t
      simp only [coordinates, LinearEquiv.coe_coe, Module.Basis.equivFun_self,
        Pi.basisFun_apply, Pi.single_apply, eq_comm]
    constructor
    · intro j i
      obtain ⟨h, hh⟩ := printed_interval_cycle_displacement j (Sum.inl i)
      apply sub_eq_zero.mp
      rw [hinterval j (Sum.inl i) h, hh]
      exact coordinates.map_zero
    · intro j i
      obtain ⟨h, hh⟩ := printed_interval_cycle_displacement j (Sum.inr i)
      rw [hinterval j (Sum.inr i) h, hh]
      change coordinates
        (∑ k : Fin 4, g34b_X j k i • printedParabolicBasis (Sum.inl k)) = _
      simp only [map_sum, map_smul, hcoord]
  intro j
  have hmap : (g34b_N j).map (RingHom.id ParabolicK) = g34b_N j := by
    apply Matrix.ext
    intro k l
    rfl
  simpa only [hmap] using
    matrix_eq_of_returning_cycle_displacements (RingHom.id ParabolicK) R
      (g := fun k ↦ markedPhiPositiveBraid k ^ markedRootPlumbingHurwitzPeriod k)
      hcolumns.1 (by simpa only [RingHom.id_apply] using hcolumns.2) j

open MarkedPaperBase (rootPolydisc)
open MarkedPhiPaperScope (rootInclusion)

local notation "returnBraid" =>
  (fun j : Fin 17 ↦ markedPhiPositiveBraid j ^ markedRootPlumbingHurwitzPeriod j)
local notation "ReturnGroup" => Subgroup.closure (Set.range returnBraid)
set_option quotPrecheck false in
local notation "firstReturn" =>
  (fun j : Fin 17 ↦ (⟨returnBraid j, Subgroup.subset_closure ⟨j, rfl⟩⟩ : ReturnGroup))

set_option hygiene false in
local notation "liftBraid" =>
  (fun g : FundamentalGroup (boundary_punctured 17) refPoint ↦
    (⟨braidMap g, hreturns g⟩ : ReturnGroup))
local notation "returnMeridian" => (fun j ↦ liftBraid (FundamentalGroup.fromPath
  (Path.Homotopic.Quotient.mk (boundary_loop (fun _ ↦ D.reference) j))))

variable (R : ReturnGroup →* Matrix Index Index ParabolicK)
local notation "ρ" =>
  (MonoidHom.comp (RingHom.toMonoidHom
    (RingHom.mapMatrix hp_embed : Matrix Index Index ParabolicK →+* Matrix Index Index ℂ)) R)

local notation "complexTransportFunctor" => MarkedPhiSlitTransportChecksProofs.complexTransportFunctor

/-- The path comparison uses chart pieces in the radius-restricted punctured polydisc
and the printed first-return columns of the return subgroup. The chart winds `k_j * c_j` times around the smoothing
coordinate, and the logarithm has coefficient `c_j` in units of the printed return logarithm.

Source: G34 v1.5, §8.1(ii), Lemma 8.2 and Appendix A, return-power table. -/
public theorem markedPhiPrintedPathComposite
    (hcover : IsCoveringMap MarkedFullBaseGlobalSheet.projection)
    (hmono : MarkedCompactTotal.PrintedFibreMonodromyAgreement)
    (hreturns : ∀ g : FundamentalGroup (boundary_punctured 17) refPoint,
      braidMap g ∈ ReturnGroup)
    (r : ℝ) (hr1 : r ≤ 1) (href : ∀ k, ‖(refPoint).val k‖ < r)
    (M P : FundamentalGroupoid (boundary_punctured 17) ⥤ ModuleCat ℂ)
    (F : ∀ b, M.obj (FundamentalGroupoid.mk b) ⟶ (complexTransportFunctor D.variation.L).obj (FundamentalGroupoid.mk b))
    (G : ∀ b, P.obj (FundamentalGroupoid.mk b) ⟶ M.obj (FundamentalGroupoid.mk b))
    (CycleM CycleP : boundary_punctured 17 → ModuleCat ℂ)
    (cyclesM : ∀ b, CycleM b ⟶ M.obj (FundamentalGroupoid.mk b))
    (cyclesP : ∀ b, CycleP b ⟶ P.obj (FundamentalGroupoid.mk b))
    (hspanM : ∀ w : rootPolydisc 17 r, Epi (cyclesM (rootInclusion hr1 w)))
    (hspanP : ∀ w : rootPolydisc 17 r, Epi (cyclesP (rootInclusion hr1 w)))
    (hF : ∀ (w w' : rootPolydisc 17 r)
      (p : Path.Homotopic.Quotient (rootInclusion hr1 w) (rootInclusion hr1 w')),
      MarkedPhiFullBasePieces.piece
        (show FundamentalGroupoid.mk (rootInclusion hr1 w) ⟶
          FundamentalGroupoid.mk (rootInclusion hr1 w') from p) →
      let a : FundamentalGroupoid.mk (rootInclusion hr1 w) ⟶
        FundamentalGroupoid.mk (rootInclusion hr1 w') := p
      cyclesM (rootInclusion hr1 w) ≫
          (F (rootInclusion hr1 w) ≫ (complexTransportFunctor D.variation.L).map a) =
        cyclesM (rootInclusion hr1 w) ≫ (M.map a ≫ F (rootInclusion hr1 w')))
    (hG : ∀ (w w' : rootPolydisc 17 r)
      (p : Path.Homotopic.Quotient (rootInclusion hr1 w) (rootInclusion hr1 w')),
      MarkedPhiFullBasePieces.piece
        (show FundamentalGroupoid.mk (rootInclusion hr1 w) ⟶
          FundamentalGroupoid.mk (rootInclusion hr1 w') from p) →
      let a : FundamentalGroupoid.mk (rootInclusion hr1 w) ⟶
        FundamentalGroupoid.mk (rootInclusion hr1 w') := p
      cyclesP (rootInclusion hr1 w) ≫ (G (rootInclusion hr1 w) ≫ M.map a) =
        cyclesP (rootInclusion hr1 w) ≫ (P.map a ≫ G (rootInclusion hr1 w')))
    (pmark : (Index → ℂ) →ₗ[ℂ] P.obj (FundamentalGroupoid.mk refPoint))
    (m : (Index → ℂ) ≃ₗ[ℂ] M.obj (FundamentalGroupoid.mk refPoint))
    (hm : (G refPoint).hom ∘ₗ pmark = m.toLinearMap)
    (hP : ∀ g : FundamentalGroup (boundary_punctured 17) refPoint,
      (P.map (FundamentalGroup.toPath g)).hom ∘ₗ pmark =
        pmark ∘ₗ Matrix.toLin' (ρ (liftBraid g)⁻¹))
    (hpower : ∀ w : rootPolydisc 17 r,
      (∀ k : Fin 17, ‖(rootInclusion hr1 w).val k‖ = ‖(refPoint).val k‖) →
      ∀ k : Fin 17,
        (f (rootInclusion hr1 w)).val.val k =
          (let u := (rootInclusion hr1 w).val k / (refPoint).val k
           if rev then starRingEnd ℂ u else u) ^ (markedRootPlumbingHurwitzPeriod k * c k))
    (hc : ∀ j, 0 < c j)
    (hfixed :
      (∀ j i, Matrix.toLin' (R (firstReturn j))
        (Pi.basisFun ParabolicK Index (Sum.inl i)) = Pi.basisFun ParabolicK Index (Sum.inl i)) ∧
      R (firstReturn 2)
        (Sum.inl 1) (Sum.inr 1) = (3 : ParabolicK))
    (hslide : ∀ j i, Matrix.toLin' (R (firstReturn j))
        (Pi.basisFun ParabolicK Index (Sum.inr i)) - Pi.basisFun ParabolicK Index (Sum.inr i) =
      ∑ k : Fin 4, g34b_X j k i • Pi.basisFun ParabolicK Index (Sum.inl k))
    (i : (Index → ℂ) ≃ₗ[ℂ] (marked_diagonal_operator D).eigenspace (2 * hp_embed g34b_ω + 1))
    (hmark : (F refPoint).hom ∘ₗ m.toLinearMap =
      (Module.End.eigenspace (marked_diagonal_operator D) (2 * hp_embed g34b_ω + 1)).subtype
        ∘ₗ i.toLinearMap)
    (hsq : ∀ j, ((boundary_monodromy D.variation (fun _ ↦ D.reference) j).toLinearMap - 1) ^ 2 = 0) :
    ∀ j, ρ (returnMeridian j) - 1 = g34b_Mlog hp_embed (if rev then -1 else 1) c j :=
  MarkedPhiSlitTransportChecksProofs.markedPhiPrintedPathComposite_aux hcover hmono (D := D) (c := c) (rev := rev) (f := f) (hbase := hbase) (R := R)
    hreturns r hr1 href M P F G CycleM CycleP cyclesM cyclesP hspanM hspanP hF hG pmark m hm hP hpower hc
    hfixed hslide i hmark hsq

#print axioms markedPhiPrintedPathComposite

example : markedRootPlumbingHurwitzPeriod 2 * markedRootPlumbingCenterOrder = 12 := by
  decide +kernel

end

-- The chart itself distinguishes the two winding signs at coordinate 5.
set_option maxHeartbeats 400000 in
example :
    let z₀ : Fin 17 → ℍ := fun _ ↦ UpperHalfPlane.I
    ∃ (f : C(boundary_punctured 17, {q : marked_plumbing_neighborhood // ∀ j, q.val j ≠ 0}))
      (hbase : f (boundary_cover 17 z₀) = marked_plumbing_basepoint),
      (∀ j, markedPhiBoundaryBraid f hbase (FundamentalGroup.fromPath
          (Path.Homotopic.Quotient.mk (boundary_loop z₀ j))) =
        (markedPhiPositiveBraid j)⁻¹ ^ (2 : ℕ)) ∧
      FundamentalGroup.mapOfEq f hbase (FundamentalGroup.fromPath
          (Path.Homotopic.Quotient.mk (boundary_loop z₀ (5 : Fin 17)))) ≠
        (FundamentalGroup.fromPath
          (Path.Homotopic.Quotient.mk (marked_plumbing_positiveLoop (5 : Fin 17)))) ^ (2 : ℕ) := by
  dsimp only
  let z₀ : Fin 17 → ℍ := fun _ ↦ UpperHalfPlane.I
  let r := boundary_cover 17 z₀
  let u := fun (b : boundary_punctured 17) (k : Fin 17) ↦ b.val k / r.val k
  have hne (b : boundary_punctured 17) (k : Fin 17) : b.val k ≠ 0 :=
    norm_pos_iff.mp (show 0 < ‖b.val k‖ from (b.property k).1)
  have hu (b : boundary_punctured 17) (k : Fin 17) : u b k ≠ 0 :=
    div_ne_zero (hne b k) (hne r k)
  let q := fun (b : boundary_punctured 17) (k : Fin 17) ↦
    (starRingEnd ℂ (u b k / (‖u b k‖ : ℂ))) ^ (2 : ℕ)
  have hnorm (b : boundary_punctured 17) (k : Fin 17) : ‖q b k‖ = 1 := by
    change ‖(starRingEnd ℂ (u b k / (‖u b k‖ : ℂ))) ^ (2 : ℕ)‖ = 1
    rw [norm_pow, Complex.norm_conj, norm_div, Complex.norm_real,
      Real.norm_of_nonneg (norm_nonneg _), div_self (norm_ne_zero_iff.mpr (hu b k)), one_pow]
  let f : C(boundary_punctured 17, {q : marked_plumbing_neighborhood // ∀ j, q.val j ≠ 0}) :=
    ⟨fun b ↦ ⟨⟨q b, by
      apply Set.mem_iInter.mpr
      intro k
      change ‖q b k‖ < (1001 / 1000 : ℝ)
      rw [hnorm]
      norm_num⟩, fun k ↦ norm_pos_iff.mp (by rw [hnorm]; exact zero_lt_one)⟩, by
      refine (continuous_pi fun k ↦ ?_).subtype_mk _ |>.subtype_mk _
      have h : Continuous (fun b ↦ u b k) :=
        ((continuous_apply k).comp continuous_subtype_val).div_const _
      exact (Complex.continuous_conj.comp
        (h.div (Complex.continuous_ofReal.comp h.norm)
          (fun b ↦ Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hu b k))))).pow 2⟩
  have hbase : f r = marked_plumbing_basepoint := by
    apply Subtype.ext
    apply Subtype.ext
    funext k
    change q r k = 1
    dsimp only [q, u]
    rw [div_self (hne r k)]
    simp
  have hpower (b : boundary_punctured 17)
      (htorus : ∀ k : Fin 17, ‖b.val k‖ = ‖r.val k‖) (k : Fin 17) :
      (f b).val.val k = (starRingEnd ℂ (b.val k / r.val k)) ^ (2 : ℕ) := by
    have hunit : ‖u b k‖ = 1 := by
      change ‖b.val k / r.val k‖ = 1
      rw [norm_div, htorus k, div_self (norm_ne_zero_iff.mpr (hne r k))]
    change q b k = (starRingEnd ℂ (u b k)) ^ (2 : ℕ)
    dsimp only [q]
    rw [hunit, Complex.ofReal_one, div_one]
  refine ⟨f, hbase, marked_plumbing_signed_meridian z₀ (fun _ ↦ 2) true f hbase hpower, ?_⟩
  exact MarkedPhiSlitTransportProofs.reversedChartDiffers z₀ (fun _ ↦ 2) f hbase hpower 5 (by decide)

#print axioms path_comparison_of_chart_pieces
#print axioms marked_plumbing_positive_matrix_of_cycles
#print axioms marked_plumbing_signed_meridian
#print axioms MarkedPhiSlitTransportProofs.reversedChartDiffers

section

open MarkedReferencePrymEndpoint (boundaryAnchor MatchingMonodromy)
open MarkedReferencePrymMeridian (marking)

local notation "Data" => MarkedDiagonalIntegralData
  (markedRootPlumbingChart markedRootPlumbingExponent)
  (markedRootPlumbingSelector markedRootPlumbingExponent)
local notation "β(" D ", " c ", " rev ")" =>
  (markedPhiReferenceTorusBraid (fun _ ↦ MarkedDiagonalIntegralDataOf.reference D) c rev)

-- Supply `hbased` from the coordinate comparisons in the endpoint marking.
set_option maxHeartbeats 400000 in
example (D : Data) (h : MatchingMonodromy D) (c : Fin 17 → ℕ) (rev : Bool)
    (R : Braid →* Matrix Index Index ParabolicK)
    (hmeridian : ∀ j x, marking D h (boundary_monodromy D.variation (fun _ ↦ D.reference) j x) =
      Matrix.toLin' (R (β(D, c, rev) (FundamentalGroup.fromPath
        (Path.Homotopic.Quotient.mk (boundary_loop (fun _ ↦ D.reference) j))))⁻¹)
        (marking D h x)) :
    ∀ (g : FundamentalGroup (boundary_punctured 17) (boundaryAnchor D)) x,
      marking D h (D.variation.L.transport (FundamentalGroup.toPath g) x) =
        Matrix.toLin' (R (β(D, c, rev) g)⁻¹) (marking D h x) :=
  boundary_based_matrix_action_of_meridians 17 (fun _ ↦ D.reference) D.variation.L
    (β(D, c, rev)) R (marking D h) hmeridian

#print axioms boundary_based_matrix_action_of_meridians

end

end HodgeLean.Foundations.Program.G34Native
