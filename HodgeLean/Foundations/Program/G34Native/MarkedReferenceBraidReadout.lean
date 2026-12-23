module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.MarkedReferenceBraidReadoutProofs
public import HodgeLean.Foundations.Program.G34Native.MarkedReferenceBraidReadoutWords

/-! The braid action on the reference fibre group (G34 v1.5, Lemma 8.1) in the form
the `hbraid` binders ask for. Ten statements:

* `marked_plumbing_cross_ratio_winding`: the dihedral cross-ratio of the `j`-th
  plumbing interval winds `δ_jk` times along the `k`-th plumbing turn;
* `marked_plumbing_twist_winding`: a homomorphism from the labelled braid group to
  `Multiplicative (Fin 17 → ℚ)` sending the `j`-th plumbing turn to the `j`-th
  basis vector (body filled here from the cross-ratio winding, `cross_ratio_unit` and
  `nonzero_winding_hom`);
* `marked_plumbing_appendix_braid_representation`: a homomorphism on the labelled
  braid group whose inverse value on each powered plumbing turn is the Appendix A
  matrix `1 - 6 N_j` (body filled here from the winding target and `g34b_h1`);
* `marked_reference_appendix_cocycles`: crossed cocycles on the reference fibre group
  with the printed action and the printed local values on the twenty Appendix classes
  (body filled here from main's reference slit presentation; it inhabits the binders
  `ρ u hu` of the next two statements);
* `reference_transport_point_push_pullback`: the Dettweiler–Wewers pullback on the
  compact lift, per basis cycle, read in explicit Appendix A cells;
* `marked_reference_point_push_readout`: implication from explicit Appendix A cells
  `A : AppendixCells` with their cell conditions `hv he ht` to, on the actual family
  `printedCommonWindowFamily`, crossed cocycles on the reference fibre group with the
  printed local values, and for every compact lift a cellular representative of each
  transported basis cycle of `A.coordinatesOf hv he ht` whose value at the lasso `t` is
  the cocycle value at every point-push preimage of the Appendix class `t` (body filled
  here from the cocycles and the pullback statement);
* `marked_reference_braid_of_point_push`: implication from a matrix action with
  the Appendix A local values and that readout to the cocycle pullback `hbraid`
  over any cover family, in main's coordinates (body: the next statement at
  `Q := markedReferencePrymParabolicCoordinates`, so it is a special case of it);
* `marked_reference_braid_of_point_push_coordinates`: the same in arbitrary
  `ParabolicK`-linear coordinates `Q` (body filled here, main's route with `Q`);
* `marked_reference_cocycle_pullback_braid`: implication from explicit cells `A hv he ht`
  to C1's leaf conclusion (`∃ R`, the cocycle pullback braid action on the reference
  fibre) read in `A.coordinatesOf hv he ht`, over every assembly with the plumbing radius
  and the reference anchor (body filled here from the appendix representation, the
  readout and the point-push implication in coordinates `Q := A.coordinatesOf hv he ht`);
* `marked_reference_cells_braid_local_values`: the binder `hlocalOf` of
  `MarkedPhiPoweredTransportSplit.assemble` read in `A.coordinatesOf hv he ht`: every `R` with
  the cocycle pullback braid equation in those coordinates has `R(β loop j)⁻¹ = 1 - 6 N_j`
  (body filled here from the readout and `meridian_class_matrix`).

Switch-over: statements 3 and 5 no longer take the selected lassos
`SelectedCellAppendixLassos D hr href`, whose coordinate field pins them to the `Classical.choose`
in `markedReferencePrymParabolicCoordinates`. They take explicit cells
`(A : AppendixCells) hv he ht` (module `MarkedReferenceAppendixCells`, imported from above;
`MarkedReferencePrymCoordinatesDefs` is unchanged) and read coordinates from
`A.coordinatesOf hv he ht`. The binders are supplied by `appendix_cells_nonempty` and
`appendix_cells_attachments`, and two explicit families give coordinates that differ by one unit
scalar (`appendix_cells_coordinates_unit`), which commutes with every `1 - 6 N_j`; so the conclusion
of statement 5 holds with the same `R` for every choice of `A` (Checks module).

Scope: nothing is claimed about the period lattice comparison or the complex
eigensummand marking. -/

@[expose] public section

noncomputable section
open HodgeLean.Papers HodgeLean.RealDefs HodgeLean.Adapters
open Topology HodgeLean.Foundations.Library.Hurwitz
open scoped UpperHalfPlane

namespace HodgeLean.Foundations.Program.G34Native.MarkedReferenceBraidReadout

open HodgeLean.Foundations.Program HodgeLean.Foundations.WeilHermitian
open MarkedCompactTotal (PrintedFibreMonodromyAgreement printedCommonWindowFamily)
open MarkedReferencePrymEndpoint (boundaryAnchor comparison index MatchingMonodromy)
open MarkedReferenceMeridianGeometry (CompactLift atAnchor)
open MarkedReferenceAppendixCells (AppendixCells)
open MarkedFullBaseGlobalSheet (centreCover centreInfinity referenceParameter)
open MarkedFullBaseTransportedSlitsChecks (poweredAppendixClasses)
open MarkedFullBaseMeridianMotion (referenceMeridianEndpoint)

set_option quotPrecheck false in
local notation "Π" => FundamentalGroup (centreCover referenceParameter).puncturedBase
  (centreInfinity referenceParameter)
local notation "V" => Fin 6 → ParabolicK
local notation "I" => (Fin 4 ⊕ Fin 4)
local notation "Braid" => (FundamentalGroup _
  (marked_plumbing_configuration marked_plumbing_basepoint))
local notation "Data" => MarkedDiagonalIntegralData
  (markedRootPlumbingChart markedRootPlumbingExponent)
  (markedRootPlumbingSelector markedRootPlumbingExponent)
local notation "P" => (markedPrintedGeometricPrymFamily.toPrymFamily.fiber printedCoverBase)

-- The labels of the interval `5` (labels `5 .. 6`): first point `4`, the point `3`
-- before it, last point `5`, the point `6` after it.
example :
    (Fin.ofNat 20 (MarkedPlumbingAtlasDefs.plumbingLeft 5 + 19)) = 4 ∧
      (Fin.ofNat 20 (MarkedPlumbingAtlasDefs.plumbingLeft 5 + 18)) = 3 ∧
      (Fin.ofNat 20 (MarkedPlumbingAtlasDefs.plumbingRight 5 + 19)) = 5 ∧
      (Fin.ofNat 20 (MarkedPlumbingAtlasDefs.plumbingRight 5)) = 6 := by
  decide

-- The trivial homomorphism fails: its value on every turn is `0`, while
-- `Pi.single 0 1` has entry `1` at `0`.
example :
    ¬ ∀ j : Fin 17, (1 : Braid →* Multiplicative (Fin 17 → ℚ)) (markedPhiPositiveBraid j) =
      Multiplicative.ofAdd (Pi.single j 1) := by
  intro hall
  have h0 := congrArg (fun x : Multiplicative (Fin 17 → ℚ) ↦ Multiplicative.toAdd x 0) (hall 0)
  rw [MonoidHom.one_apply, toAdd_one, toAdd_ofAdd, Pi.single_eq_same] at h0
  exact zero_ne_one h0

set_option maxHeartbeats 400000 in
/-- A matrix action of the labelled braid group whose inverse value on the powered
plumbing turn `τ_j ^ c_j` is the Appendix A matrix `1 - 6 N_j`. The values are
consistent because `N_j N_k = 0` (`g34b_h1`): with the winding `w` of
`marked_plumbing_twist_winding`, `R g = 1 + ∑ j, (6 / c_j * w(g)_j) • N_j`.
Source: G34 v1.5, §8, Lemma 8.1 and (H1), Lemma 8.2 (the loop of `q_j` is the full
twist `τ_j`), and Appendix A (the `N_j`, `c_j` and the centre order 6); F. Brown,
"Multiple zeta values and periods of moduli spaces M̄₀,ₙ", Ann. Sci. Éc. Norm. Supér.
(4) 42 (2009), §2 (dihedral coordinates), through `marked_plumbing_twist_winding`. -/
theorem marked_plumbing_appendix_braid_representation :
    ∃ R : Braid →* Matrix I I ParabolicK, ∀ j : Fin 17,
      R (markedPhiPositiveBraid j ^ markedRootPlumbingExponent j)⁻¹ =
        1 + (-(markedRootPlumbingCenterOrder : ParabolicK)) • g34b_N j :=
  marked_plumbing_appendix_braid_representation_aux

-- The trivial braid action fails at the turn `j = 2`: the `(b₂, b₆)` entry of
-- `1 - 6 N_2` has rational part `-18`.
set_option maxHeartbeats 400000 in
set_option maxRecDepth 4096 in
example :
    ¬ ∀ j : Fin 17, (1 : Braid →* Matrix I I ParabolicK)
      (markedPhiPositiveBraid j ^ markedRootPlumbingExponent j)⁻¹ =
        1 + (-(markedRootPlumbingCenterOrder : ParabolicK)) • g34b_N j := by
  intro hall
  have hentry :
      ((1 + (-(markedRootPlumbingCenterOrder : ParabolicK)) • g34b_N 2)
        (Sum.inl 1) (Sum.inr 1)).re = -18 := by
    decide +kernel
  have h2 := congrArg (fun M : Matrix I I ParabolicK ↦ (M (Sum.inl 1) (Sum.inr 1)).re) (hall 2)
  simp only [MonoidHom.one_apply] at h2
  rw [hentry, Matrix.one_apply_ne (by decide)] at h2
  norm_num at h2

example : ∃ R : Braid →* Matrix I I ParabolicK, ∀ j : Fin 17,
    R (markedPhiPositiveBraid j ^ markedRootPlumbingExponent j)⁻¹ =
      1 + (-(markedRootPlumbingCenterOrder : ParabolicK)) • g34b_N j :=
  marked_plumbing_appendix_braid_representation

-- Any witness has a nonzero local value: `u (Sum.inr 1)` at the class `2` is
-- `pc_c … 2`, whose prefix transport `pc_Q 2 *ᵥ pc_c … 2 = parabolicRootAt 2` has first
-- coordinate `1` (`parabolicParameters_Qc`), computed without the statement.
set_option maxHeartbeats 400000 in
example :
    pc_c printedParabolicTuple
      (parabolicParameters (printedParabolicLambda (Sum.inr 1))) 2 ≠ 0 := by
  intro h0
  have hQ := parabolicParameters_Qc (printedParabolicLambda (Sum.inr 1)) 2
  rw [h0, Matrix.mulVec_zero] at hQ
  have hroot :
      parabolicSignedValues (printedParabolicLambda (Sum.inr 1)) 2 = parabolicRootAt 2 := by
    change (1 : ParabolicK) • parabolicRootAt 2 = _
    exact one_smul _ _
  have h1 := congrFun (hQ.trans hroot) 0
  rw [Pi.zero_apply, show parabolicRootAt 2 0 = 1 from rfl] at h1
  exact zero_ne_one h1

set_option maxHeartbeats 400000 in
/-- The Dettweiler–Wewers pullback on the compact lift, read in explicit Appendix A cells: for
crossed cocycles `u` with the printed action and the printed local values, the transport along the
compact lift of the `j`-th boundary meridian sends the basis cycle `i` of the explicit coordinates
`A.coordinatesOf hv he ht` to a cycle with a cellular representative `p` whose value at the lasso
`t` is `u i` at every point-push preimage of the Appendix class `t` (the preimage, because
`atAnchor` takes the inverse endpoint and `MarkedReferencePrymMotion.transport` pulls back). This is
the input of `marked_reference_point_push_readout`, with `A.coordinatesOf hv he ht` in place of the
choose-based coordinates and `(A.coordinatesOf hv he ht).symm (Pi.single i 1)` in place of
`markedPrymBasisCycle i`. Source: G34 v1.5, §8, Lemma 8.1 (monodromy along a braid is the pullback
of parabolic cocycles, with `h_β = 1` on the marked family), §7, Lemma 7.2 (a cocycle is fixed by
its values on the lassos) and Appendix A; M. Dettweiler and S. Wewers, "Variation of local systems
and parabolic cohomology", Israel J. Math. 156 (2006), 157-185, §2, Lemma 2.2 and Theorem 2.5. -/
theorem reference_transport_point_push_pullback
    (hcover : IsCoveringMap MarkedFullBaseGlobalSheet.projection)
    (hmono : PrintedFibreMonodromyAgreement)
    (hP : IsCoveringMap (puncturedConfigurationMap (printedCommonWindowFamily hcover hmono)))
    (D : Data) (h : MatchingMonodromy D)
    (hr : D.radius = markedRootPlumbingRadius)
    (href : boundaryAnchor D = referenceParameter)
    (A : AppendixCells) (hv : Function.Injective A.cells.vert)
    (he : hg8_Cells (Subtype.val ⁻¹' hg8_skel0 A.cells : Set (hg8_skel1 A.cells))
      hg8_Iends (hg8_edge1 A.cells))
    (ht : hg8_Cells (hg8_skel1 A.cells) hg8_bd A.cells.tri)
    (ρ : Π →* Multiplicative (AddAut V)) (u : I → Π → V)
    (hu : (∀ i a b, u i (a * b) = u i a + (ρ a).toAdd (u i b)) ∧
      (∀ t v, (ρ (poweredAppendixClasses t)).toAdd v = (printedParabolicTuple t).mulVec v) ∧
      (∀ i t, u i (poweredAppendixClasses t) =
        pc_c printedParabolicTuple (parabolicParameters (printedParabolicLambda i)) t))
    (j : Fin 17) (L : CompactLift (printedCommonWindowFamily hcover hmono) hP j) (i : I) :
    ∃ p : pc_Z printedParabolicTuple,
      ((WithJ.equiv ⟨(P).W.J, (P).W.J_sq⟩).symm.trans
          ((A.coordinatesOf hv he ht).restrictScalars ℚ))
        (comparison D h
          ((MarkedReferencePrymMotion.transport (a := index D) (b := index D)
            (atAnchor D hr href L).val (atAnchor D hr href L).property)
          ((comparison D h).symm
          ((WithJ.equiv ⟨(P).W.J, (P).W.J_sq⟩)
          ((A.coordinatesOf hv he ht).symm (Pi.single i 1)))))) =
        printedParabolicBasis.equivFun (Submodule.Quotient.mk p) ∧
      ∀ t (q : Π), referenceMeridianEndpoint j q = poweredAppendixClasses t →
        pc_c printedParabolicTuple p.val t = u i q :=
  reference_transport_point_push_pullback_aux hcover hmono hP D h hr href A hv he ht ρ u hu j L i

-- The basis cycle the statement transports is a nonzero vector: its explicit coordinates are
-- `Pi.single i 1`.
example (A : AppendixCells) (hv : Function.Injective A.cells.vert)
    (he : hg8_Cells (Subtype.val ⁻¹' hg8_skel0 A.cells : Set (hg8_skel1 A.cells))
      hg8_Iends (hg8_edge1 A.cells))
    (ht : hg8_Cells (hg8_skel1 A.cells) hg8_bd A.cells.tri) (i : I) :
    (A.coordinatesOf hv he ht).symm (Pi.single i 1) ≠ 0 := by
  intro h0
  have h1 := congrArg (A.coordinatesOf hv he ht) h0
  rw [LinearEquiv.apply_symm_apply, map_zero] at h1
  have h2 := congrFun h1 i
  rw [Pi.single_eq_same, Pi.zero_apply] at h2
  exact one_ne_zero h2

set_option maxHeartbeats 400000 in
/-- The point-push readout on the actual family, in explicit Appendix A cells. The reference fibre
group carries crossed cocycles `u i` for the printed monodromy with the parabolic parameters of the
basis vectors on the Appendix A classes; transport along the compact lift of the `j`-th boundary
meridian sends each basis cycle of the coordinates `A.coordinatesOf hv he ht` to a cycle whose
cellular value at the lasso `t` is `u i` at every point-push preimage of the Appendix class `t` (the
preimage, because the compact lift acts on the fibre through `atAnchor`, which takes the inverse
endpoint, and `MarkedReferencePrymMotion.transport` pulls back). Implication from explicit cells
`A : AppendixCells` with their cell conditions `hv he ht` (supplied by `appendix_cells_nonempty` and
`appendix_cells_attachments`), read through `A.coordinatesOf`. Source: G34 v1.5, §8, Lemma 8.1
(monodromy along a braid is the pullback of parabolic cocycles, with `h_β = 1` on the marked
family), §7 (the cocycle description, Lemma 7.2) and Appendix A; M. Dettweiler and S. Wewers,
"Variation of local systems and parabolic cohomology", Israel J. Math. 156 (2006), 157-185, §2,
Lemma 2.2 and Theorem 2.5; through `marked_reference_appendix_cocycles` and
`reference_transport_point_push_pullback`. -/
theorem marked_reference_point_push_readout
    (hcover : IsCoveringMap MarkedFullBaseGlobalSheet.projection)
    (hmono : PrintedFibreMonodromyAgreement)
    (hP : IsCoveringMap (puncturedConfigurationMap (printedCommonWindowFamily hcover hmono)))
    (D : Data) (h : MatchingMonodromy D)
    (hr : D.radius = markedRootPlumbingRadius)
    (href : boundaryAnchor D = referenceParameter)
    (A : AppendixCells) (hv : Function.Injective A.cells.vert)
    (he : hg8_Cells (Subtype.val ⁻¹' hg8_skel0 A.cells : Set (hg8_skel1 A.cells))
      hg8_Iends (hg8_edge1 A.cells))
    (ht : hg8_Cells (hg8_skel1 A.cells) hg8_bd A.cells.tri) :
    ∃ (ρ : Π →* Multiplicative (AddAut V)) (u : I → Π → V),
      ((∀ i a b, u i (a * b) = u i a + (ρ a).toAdd (u i b)) ∧
        (∀ t v, (ρ (poweredAppendixClasses t)).toAdd v = (printedParabolicTuple t).mulVec v) ∧
        (∀ i t, u i (poweredAppendixClasses t) =
          pc_c printedParabolicTuple (parabolicParameters (printedParabolicLambda i)) t)) ∧
      ∀ (j : Fin 17) (L : CompactLift (printedCommonWindowFamily hcover hmono) hP j),
        ∃ p : I → pc_Z printedParabolicTuple,
          (∀ i,
            ((WithJ.equiv ⟨(P).W.J, (P).W.J_sq⟩).symm.trans
              ((A.coordinatesOf hv he ht).restrictScalars ℚ))
              (comparison D h
              ((MarkedReferencePrymMotion.transport (a := index D) (b := index D)
                (atAnchor D hr href L).val (atAnchor D hr href L).property)
              ((comparison D h).symm
              ((WithJ.equiv ⟨(P).W.J, (P).W.J_sq⟩)
              ((A.coordinatesOf hv he ht).symm (Pi.single i 1)))))) =
              printedParabolicBasis.equivFun (Submodule.Quotient.mk (p i))) ∧
          ∀ i t (q : Π),
            referenceMeridianEndpoint j q = poweredAppendixClasses t →
            pc_c printedParabolicTuple (p i).val t = u i q :=
  marked_reference_point_push_readout_aux hcover hmono hP D h hr href A hv he ht
    (fun ρ u hu j L i ↦
      reference_transport_point_push_pullback hcover hmono hP D h hr href A hv he ht ρ u hu j L i)

-- The trivial witness `ρ = 1`, `u = 0` is rejected by the local values: the
-- cocycle value of `Sum.inr 1` on the class `2` has first coordinate `1` after the
-- prefix transport (`parabolicParameters_Qc`).
set_option maxHeartbeats 400000 in
example :
    ¬ ((∀ i (a b : Π), (fun (_ : I) (_ : Π) ↦ (0 : V)) i (a * b) =
        (fun (_ : I) (_ : Π) ↦ (0 : V)) i a +
          ((1 : Π →* Multiplicative (AddAut V)) a).toAdd ((fun (_ : I) (_ : Π) ↦ (0 : V)) i b)) ∧
      (∀ t v, ((1 : Π →* Multiplicative (AddAut V)) (poweredAppendixClasses t)).toAdd v =
        (printedParabolicTuple t).mulVec v) ∧
      (∀ i t, (fun (_ : I) (_ : Π) ↦ (0 : V)) i (poweredAppendixClasses t) =
        pc_c printedParabolicTuple (parabolicParameters (printedParabolicLambda i)) t)) := by
  intro hall
  have h0 : (0 : V) =
      pc_c printedParabolicTuple (parabolicParameters (printedParabolicLambda (Sum.inr 1))) 2 :=
    hall.2.2 (Sum.inr 1) 2
  have hQ := parabolicParameters_Qc (printedParabolicLambda (Sum.inr 1)) 2
  rw [← h0, Matrix.mulVec_zero] at hQ
  have hroot :
      parabolicSignedValues (printedParabolicLambda (Sum.inr 1)) 2 = parabolicRootAt 2 := by
    change (1 : ParabolicK) • parabolicRootAt 2 = _
    exact one_smul _ _
  have h1 := congrFun (hQ.trans hroot) 0
  rw [Pi.zero_apply, show parabolicRootAt 2 0 = 1 from rfl] at h1
  exact zero_ne_one h1

set_option maxHeartbeats 400000 in
/-- Implication from a matrix action with the Appendix A local values and the
point-push readout to the cocycle pullback braid action on the reference fibre, for
every boundary meridian and every compact lift.
Source: G34 v1.5, §8, Lemma 8.1 and Appendix A;
`point_push_cocycle_on_lasso`, `point_push_meridian_parameters` and
`marked_reference_prym_braid_of_cellular_values`. -/
theorem marked_reference_braid_of_point_push
    (D : Data) (h : MatchingMonodromy D) (c : Fin 17 → ℕ) (rev : Bool)
    (R : Braid →* Matrix I I ParabolicK)
    (hr : D.radius = markedRootPlumbingRadius)
    (href : boundaryAnchor D = referenceParameter)
    (F : TopologicalCoverFamily centreCover)
    (hF : IsCoveringMap (puncturedConfigurationMap F))
    (hR : ∀ j : Fin 17,
      R ((markedPhiReferenceTorusBraid (fun _ ↦ MarkedDiagonalIntegralDataOf.reference D) c rev)
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
          (boundary_loop (fun _ ↦ MarkedDiagonalIntegralDataOf.reference D) j))))⁻¹ =
        1 + (-(markedRootPlumbingCenterOrder : ParabolicK)) • g34b_N j)
    (ρ : Π →* Multiplicative (AddAut V)) (u : I → Π → V)
    (hu : (∀ i a b, u i (a * b) = u i a + (ρ a).toAdd (u i b)) ∧
      (∀ t v, (ρ (poweredAppendixClasses t)).toAdd v = (printedParabolicTuple t).mulVec v) ∧
      (∀ i t, u i (poweredAppendixClasses t) =
        pc_c printedParabolicTuple (parabolicParameters (printedParabolicLambda i)) t))
    (hpush : ∀ (j : Fin 17) (L : CompactLift F hF j),
      ∃ p : I → pc_Z printedParabolicTuple,
        (∀ i,
          markedReferencePrymRationalCoordinates (comparison D h
            ((MarkedReferencePrymMotion.transport (a := index D) (b := index D)
              (atAnchor D hr href L).val (atAnchor D hr href L).property)
            ((comparison D h).symm
            ((WithJ.equiv
            (⟨(markedPrintedGeometricPrymFamily.toPrymFamily.fiber printedCoverBase).W.J,
            (markedPrintedGeometricPrymFamily.toPrymFamily.fiber printedCoverBase).W.J_sq⟩
            : {T : Module.End ℚ
            (HQ (markedPrintedGeometricPrymFamily.toPrymFamily.fiber printedCoverBase).X 1)
            // T ∘ₗ T = (-3 : ℚ) • LinearMap.id})
            (markedPrymBasisCycle i)))))) =
            printedParabolicBasis.equivFun (Submodule.Quotient.mk (p i))) ∧
        ∀ i t (q : Π),
          referenceMeridianEndpoint j q = poweredAppendixClasses t →
          pc_c printedParabolicTuple (p i).val t = u i q) :
    ∀ (j : Fin 17) (L : CompactLift F hF j) y,
      markedReferencePrymRationalCoordinates (comparison D h
        ((MarkedReferencePrymMotion.transport (a := index D) (b := index D)
          (atAnchor D hr href L).val (atAnchor D hr href L).property) y)) =
        Matrix.toLin' (R ((markedPhiReferenceTorusBraid
          (fun _ ↦ MarkedDiagonalIntegralDataOf.reference D) c rev)
          (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
            (boundary_loop (fun _ ↦ MarkedDiagonalIntegralDataOf.reference D) j))))⁻¹)
          (markedReferencePrymRationalCoordinates (comparison D h y)) :=
  marked_reference_braid_of_point_push_aux D h c rev R hr href F hF hR ρ u hu hpush

-- At the zero vector both sides vanish whatever the action, so the content sits in
-- the transported basis cycles.
example
    (D : Data) (h : MatchingMonodromy D) (c : Fin 17 → ℕ) (rev : Bool)
    (R : Braid →* Matrix I I ParabolicK) (j : Fin 17) :
    Matrix.toLin' (R ((markedPhiReferenceTorusBraid
      (fun _ ↦ MarkedDiagonalIntegralDataOf.reference D) c rev)
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
        (boundary_loop (fun _ ↦ MarkedDiagonalIntegralDataOf.reference D) j))))⁻¹)
      (markedReferencePrymRationalCoordinates (comparison D h 0)) = 0 := by
  rw [map_zero, map_zero, map_zero]

set_option maxHeartbeats 400000 in
/-- Statement 4 in arbitrary coordinates: for every `ParabolicK`-linear coordinate isomorphism `Q`
of the reference fibre (in particular `A.coordinatesOf hv he ht` for explicit Appendix cells),
a matrix action with the Appendix A local values and the point-push readout of the basis cycles
`Q.symm (Pi.single i 1)` give the cocycle pullback braid action read through `Q`, for every
boundary meridian and every compact lift. Main's `marked_reference_prym_braid_of_cellular_values`
with its fixed coordinates replaced by `Q`.
Source: G34 v1.5, §8, Lemma 8.1 and Appendix A; `point_push_cocycle_on_lasso`,
`point_push_meridian_parameters`, `printed_interval_cycle_displacement`,
`MarkedReferencePrymMotion.transport_quadratic` and
`MarkedReferenceMeridianPointPushProofs.coordinates_of_basis_values` (the route of
`marked_reference_prym_braid_of_cellular_values`). -/
theorem marked_reference_braid_of_point_push_coordinates
    (Q : WithJ (a := -3) (HQ (P).X 1) ⟨(P).W.J, (P).W.J_sq⟩ ≃ₗ[ParabolicK] (I → ParabolicK))
    (D : Data) (h : MatchingMonodromy D) (c : Fin 17 → ℕ) (rev : Bool)
    (R : Braid →* Matrix I I ParabolicK)
    (hr : D.radius = markedRootPlumbingRadius)
    (href : boundaryAnchor D = referenceParameter)
    (F : TopologicalCoverFamily centreCover)
    (hF : IsCoveringMap (puncturedConfigurationMap F))
    (hR : ∀ j : Fin 17,
      R ((markedPhiReferenceTorusBraid (fun _ ↦ MarkedDiagonalIntegralDataOf.reference D) c rev)
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
          (boundary_loop (fun _ ↦ MarkedDiagonalIntegralDataOf.reference D) j))))⁻¹ =
        1 + (-(markedRootPlumbingCenterOrder : ParabolicK)) • g34b_N j)
    (ρ : Π →* Multiplicative (AddAut V)) (u : I → Π → V)
    (hu : (∀ i a b, u i (a * b) = u i a + (ρ a).toAdd (u i b)) ∧
      (∀ t v, (ρ (poweredAppendixClasses t)).toAdd v = (printedParabolicTuple t).mulVec v) ∧
      (∀ i t, u i (poweredAppendixClasses t) =
        pc_c printedParabolicTuple (parabolicParameters (printedParabolicLambda i)) t))
    (hpush : ∀ (j : Fin 17) (L : CompactLift F hF j),
      ∃ p : I → pc_Z printedParabolicTuple,
        (∀ i,
          ((WithJ.equiv ⟨(P).W.J, (P).W.J_sq⟩).symm.trans (Q.restrictScalars ℚ))
            (comparison D h
            ((MarkedReferencePrymMotion.transport (a := index D) (b := index D)
              (atAnchor D hr href L).val (atAnchor D hr href L).property)
            ((comparison D h).symm
            ((WithJ.equiv ⟨(P).W.J, (P).W.J_sq⟩) (Q.symm (Pi.single i 1)))))) =
            printedParabolicBasis.equivFun (Submodule.Quotient.mk (p i))) ∧
        ∀ i t (q : Π),
          referenceMeridianEndpoint j q = poweredAppendixClasses t →
          pc_c printedParabolicTuple (p i).val t = u i q) :
    ∀ (j : Fin 17) (L : CompactLift F hF j) y,
      ((WithJ.equiv ⟨(P).W.J, (P).W.J_sq⟩).symm.trans (Q.restrictScalars ℚ))
        (comparison D h
        ((MarkedReferencePrymMotion.transport (a := index D) (b := index D)
          (atAnchor D hr href L).val (atAnchor D hr href L).property) y)) =
        Matrix.toLin' (R ((markedPhiReferenceTorusBraid
          (fun _ ↦ MarkedDiagonalIntegralDataOf.reference D) c rev)
          (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
            (boundary_loop (fun _ ↦ MarkedDiagonalIntegralDataOf.reference D) j))))⁻¹)
          (((WithJ.equiv ⟨(P).W.J, (P).W.J_sq⟩).symm.trans (Q.restrictScalars ℚ))
            (comparison D h y)) :=
  marked_reference_braid_of_point_push_coordinates_aux Q D h c rev R hr href F hF hR ρ u hu hpush

-- Main's coordinates are the instance `Q := markedReferencePrymParabolicCoordinates`: the rational
-- coordinates of the statement are then `markedReferencePrymRationalCoordinates` by `rfl`.
example (x : HQ (P).X 1) :
    ((WithJ.equiv ⟨(P).W.J, (P).W.J_sq⟩).symm.trans
      (markedReferencePrymParabolicCoordinates.restrictScalars ℚ)) x =
      markedReferencePrymRationalCoordinates x := rfl

set_option maxHeartbeats 400000 in
/-- The cocycle pullback braid action on the reference fibre, in the form of C1's leaf
`cocycle_pullback_braid_aux` and of the binder `hbraidEx` of
`MarkedPhiPoweredTransportSplit.assemble`, read in explicit Appendix A cells: for every assembly
`D` with the plumbing radius and the reference anchor, over the actual family, with the
coordinates `A.coordinatesOf hv he ht` in place of the choose-based ones. Implication from
explicit cells `A` with `hv he ht` (supplied by `appendix_cells_nonempty` and
`appendix_cells_attachments`); by `appendix_cells_coordinates_unit` the equation, with the same
`R`, does not depend on the choice of `A` (compiled check in the Checks module).
Source: G34 v1.5, §8, Lemma 8.1 and Appendix A; `marked_plumbing_appendix_braid_representation`,
`marked_reference_point_push_readout`, `marked_reference_braid_of_point_push_coordinates` and
`local_of_positive`. -/
theorem marked_reference_cocycle_pullback_braid (D : Data)
    (hr : D.radius = markedRootPlumbingRadius)
    (href : boundaryAnchor D = referenceParameter)
    (hcover : IsCoveringMap MarkedFullBaseGlobalSheet.projection)
    (hmono : PrintedFibreMonodromyAgreement)
    (hP : IsCoveringMap (puncturedConfigurationMap (printedCommonWindowFamily hcover hmono)))
    (A : AppendixCells) (hv : Function.Injective A.cells.vert)
    (he : hg8_Cells (Subtype.val ⁻¹' hg8_skel0 A.cells : Set (hg8_skel1 A.cells))
      hg8_Iends (hg8_edge1 A.cells))
    (ht : hg8_Cells (hg8_skel1 A.cells) hg8_bd A.cells.tri) :
    ∃ R : Braid →* Matrix I I ParabolicK, ∀ (j : Fin 17)
        (E : CompactLift (printedCommonWindowFamily hcover hmono) hP j) y,
      ((WithJ.equiv ⟨(P).W.J, (P).W.J_sq⟩).symm.trans
          ((A.coordinatesOf hv he ht).restrictScalars ℚ))
        (comparison D (MarkedReferencePrymEndpoint.marked_reference_prym_based_match D)
        (MarkedReferencePrymMotion.transport (a := index D) (b := index D)
        (atAnchor D hr href E).val (atAnchor D hr href E).property y)) =
        Matrix.toLin' (R ((markedPhiReferenceTorusBraid
          (fun _ ↦ MarkedDiagonalIntegralDataOf.reference D) markedRootPlumbingExponent false)
          (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
            (boundary_loop (fun _ ↦ MarkedDiagonalIntegralDataOf.reference D) j))))⁻¹)
          (((WithJ.equiv ⟨(P).W.J, (P).W.J_sq⟩).symm.trans
              ((A.coordinatesOf hv he ht).restrictScalars ℚ))
            (comparison D (MarkedReferencePrymEndpoint.marked_reference_prym_based_match D) y)) :=
  marked_reference_cocycle_pullback_braid_aux D hr href hcover hmono hP A hv he ht
    (marked_reference_point_push_readout hcover hmono hP D
      (MarkedReferencePrymEndpoint.marked_reference_prym_based_match D) hr href A hv he ht)

-- The action the body uses is not the trivial one: with the `R` of
-- `marked_plumbing_appendix_braid_representation`, `local_of_positive` gives its inverse
-- value on the boundary meridian `2` of any assembly, whose `(b₂, b₆)` entry has rational
-- part `-18`, while the identity entry is `0`.
set_option maxHeartbeats 400000 in
set_option maxRecDepth 4096 in
example (D : Data) : ∃ R : Braid →* Matrix I I ParabolicK,
    R ((markedPhiReferenceTorusBraid
      (fun _ ↦ MarkedDiagonalIntegralDataOf.reference D) markedRootPlumbingExponent false)
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
        (boundary_loop (fun _ ↦ MarkedDiagonalIntegralDataOf.reference D) 2))))⁻¹ ≠ 1 := by
  obtain ⟨R, hR⟩ := marked_plumbing_appendix_braid_representation
  refine ⟨R, fun h1 ↦ ?_⟩
  have hentry :
      ((1 + (-(markedRootPlumbingCenterOrder : ParabolicK)) • g34b_N 2)
        (Sum.inl 1) (Sum.inr 1)).re = -18 := by
    decide +kernel
  rw [← local_of_positive D R hR 2, h1, Matrix.one_apply_ne (by decide)] at hentry
  norm_num at hentry

set_option maxHeartbeats 400000 in
/-- The binder `hlocalOf` of `MarkedPhiPoweredTransportSplit.assemble`, read in explicit
Appendix A cells: every matrix action `R` for which the cocycle pullback braid equation holds in
the coordinates `A.coordinatesOf hv he ht`, for every boundary meridian, compact lift and cycle,
has the Appendix A local value `1 - 6 N_j` on each boundary meridian. The transported basis cycle
`(A.coordinatesOf hv he ht).symm e_i` has the class of the `i`-th column of `1 - 6 N_j`
(`marked_reference_point_push_readout` and `meridian_class_matrix`), and the equation evaluated at
that cycle reads the `i`-th column of `R(β loop j)⁻¹`; the columns agree, so the matrices do.
Implication from explicit cells `A` with `hv he ht`, through `marked_reference_point_push_readout`.
Source: G34 v1.5, §8, Lemma 8.1 and Appendix A (the matrices `1 - 6 N_j`);
`marked_reference_point_push_readout`, `point_push_cocycle_on_lasso`,
`point_push_meridian_parameters` and `meridian_class_matrix`. -/
theorem marked_reference_cells_braid_local_values (D : Data)
    (hr : D.radius = markedRootPlumbingRadius)
    (href : boundaryAnchor D = referenceParameter)
    (hcover : IsCoveringMap MarkedFullBaseGlobalSheet.projection)
    (hmono : PrintedFibreMonodromyAgreement)
    (hP : IsCoveringMap (puncturedConfigurationMap (printedCommonWindowFamily hcover hmono)))
    (A : AppendixCells) (hv : Function.Injective A.cells.vert)
    (he : hg8_Cells (Subtype.val ⁻¹' hg8_skel0 A.cells : Set (hg8_skel1 A.cells))
      hg8_Iends (hg8_edge1 A.cells))
    (ht : hg8_Cells (hg8_skel1 A.cells) hg8_bd A.cells.tri) :
    ∀ R : Braid →* Matrix I I ParabolicK,
      (∀ (j : Fin 17) (E : CompactLift (printedCommonWindowFamily hcover hmono) hP j) y,
        ((WithJ.equiv ⟨(P).W.J, (P).W.J_sq⟩).symm.trans
            ((A.coordinatesOf hv he ht).restrictScalars ℚ))
          (comparison D (MarkedReferencePrymEndpoint.marked_reference_prym_based_match D)
          (MarkedReferencePrymMotion.transport (a := index D) (b := index D)
          (atAnchor D hr href E).val (atAnchor D hr href E).property y)) =
          Matrix.toLin' (R ((markedPhiReferenceTorusBraid
            (fun _ ↦ MarkedDiagonalIntegralDataOf.reference D) markedRootPlumbingExponent false)
            (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
              (boundary_loop (fun _ ↦ MarkedDiagonalIntegralDataOf.reference D) j))))⁻¹)
            (((WithJ.equiv ⟨(P).W.J, (P).W.J_sq⟩).symm.trans
                ((A.coordinatesOf hv he ht).restrictScalars ℚ))
              (comparison D (MarkedReferencePrymEndpoint.marked_reference_prym_based_match D) y))) →
      ∀ j : Fin 17, R ((markedPhiReferenceTorusBraid
          (fun _ ↦ MarkedDiagonalIntegralDataOf.reference D) markedRootPlumbingExponent false)
          (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
            (boundary_loop (fun _ ↦ MarkedDiagonalIntegralDataOf.reference D) j))))⁻¹ =
        1 + (-(markedRootPlumbingCenterOrder : ParabolicK)) • g34b_N j :=
  marked_reference_cells_braid_local_values_aux D hr href hcover hmono hP A hv he ht
    (marked_reference_point_push_readout hcover hmono hP D
      (MarkedReferencePrymEndpoint.marked_reference_prym_based_match D) hr href A hv he ht)

-- The conclusion is not the identity: at the meridian `2` the `(b₂, b₆)` entry of the forced value
-- `1 - 6 N_2` has rational part `-18`, while the identity entry is `0`; computed by the kernel
-- without the statement.
set_option maxHeartbeats 400000 in
set_option maxRecDepth 4096 in
example :
    ((1 + (-(markedRootPlumbingCenterOrder : ParabolicK)) • g34b_N 2)
        (Sum.inl 1) (Sum.inr 1)).re = -18 ∧
      ((1 : Matrix I I ParabolicK) (Sum.inl 1) (Sum.inr 1)).re = 0 := by
  refine ⟨by decide +kernel, ?_⟩
  rw [Matrix.one_apply_ne (by decide)]
  rfl

set_option maxHeartbeats 400000 in
/-- The slot reading of the explicit Appendix A coordinates on closed lifts. Let `x` be a class of
the reference Prym fibre and `p` any parameter tuple whose class has the explicit coordinates of `x`
(`A.coordinatesOf hv he ht x = printedParabolicBasis.equivFun [p]`). Let `(ρ, u)` be a crossed
cocycle on the reference fibre group with the printed action and the slot values `pc_c p t` on the
powered Appendix classes, and let `γ` be a class on which `ρ` acts trivially and whose pullback to
the printed cover (along `referenceMove`, as for `appendixBaseClasses`) lifts from the start sheet
`A.sheet` to a closed path `lift`, traced by the circle loop `loop` in the compact surface. Then for
every cellular class `z` of `A.cells` with the singular class of `loop`, the negated root coordinate
of `u γ` is the factor character of `x` at `z`, that is `x` paired with the period of `z`
(`cellularKCharacters`, `toCellularCharacters_apply`, `attachedPeriodEquiv`). A single slot is not a
closed class (each `T_t` is a reflection), so the reading is stated on closed lifts; there it does
not depend on the representative `p`, since a coboundary `v` changes `u γ` by `(1 - ρ γ) v = 0`. The
loop is the lift of `γ`, not of `γ⁻¹`: this pins the orientation (`u γ⁻¹ = -u γ` when `ρ γ` is
trivial). Consumer: the route of `reference_transport_point_push_pullback` (its transport-side sign).
Source: G34 v1.5, §7, Proposition 7.1, Step 3 of the proof (TeX line 386: `H¹(C, K)` is the parabolic
cohomology of the pushed-forward local system) and Lemma 7.2 with its proof (TeX line 402: a cocycle
is read through its values on chosen lifts of the cells to the Galois cover; the loop `ℓ_i` runs out
along `e_{i-1}` and back along `e_i`), checked against source; Appendix A (the tuple); Hatcher,
Algebraic Topology, §§1.3, 2.1 (lifts of loops through a covering and their cellular classes),
citation not checked against the text. -/
theorem appendix_cells_slot_reading
    (A : AppendixCells) (hv : Function.Injective A.cells.vert)
    (he : hg8_Cells (Subtype.val ⁻¹' hg8_skel0 A.cells : Set (hg8_skel1 A.cells))
      hg8_Iends (hg8_edge1 A.cells))
    (ht : hg8_Cells (hg8_skel1 A.cells) hg8_bd A.cells.tri)
    (x : WithJ (HQ (P).X 1) ⟨(P).W.J, (P).W.J_sq⟩) (p : pc_Z printedParabolicTuple)
    (hp : A.coordinatesOf hv he ht x =
      printedParabolicBasis.equivFun (Submodule.Quotient.mk p))
    (ρ : Π →* Multiplicative (AddAut V)) (u : Π → V)
    (hu : (∀ a b, u (a * b) = u a + (ρ a).toAdd (u b)) ∧
      (∀ t v, (ρ (poweredAppendixClasses t)).toAdd v = (printedParabolicTuple t).mulVec v) ∧
      (∀ t, u (poweredAppendixClasses t) = pc_c printedParabolicTuple p.val t))
    (γ : Π) (hγ : ∀ v, (ρ γ).toAdd v = v)
    (β : Path MarkedReferenceAppendixCells.appendixBasepoint
      MarkedReferenceAppendixCells.appendixBasepoint)
    (hβ : FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk β) =
      FundamentalGroup.map ⟨MarkedReferenceAppendixCells.referenceMove.symm,
        MarkedReferenceAppendixCells.referenceMove.symm.continuous⟩
        (centreInfinity referenceParameter) γ)
    (lift : Path (A.sheet : (markedPrintedCover printedCoverBase).puncturedSurface) A.sheet)
    (hlift : ∀ s, (markedPrintedCover printedCoverBase).puncturedMap (lift s) = β s)
    (loop : C(UnitAddCircle, (markedPrintedCover printedCoverBase).C))
    (hloop : ∀ s : unitInterval, loop ((s : ℝ) : UnitAddCircle) =
      ((lift s : (markedPrintedCover printedCoverBase).puncturedSurface) :
        (markedPrintedCover printedCoverBase).C))
    (z : hg2_H1 ℤ (markedPrintedCover printedCoverBase).root)
    (hz : hg8_H1map A.cells z =
      ((AlgebraicTopology.Singular.SingularChainComplex ℤ
        (TopCat.of (markedPrintedCover printedCoverBase).C)).sc 1).moduleCatHomologyClass
          (loopCycle ℤ loop)) :
    -printedRootFunctional (u γ) =
      (printedCurveFactor (markedPrintedCover printedCoverBase)).cellularKCharacters
        (markedPrintedCover printedCoverBase) A.cells hv he ht x z :=
  appendix_cells_slot_reading_aux A hv he ht x p hp ρ u hu γ hγ β hβ lift hlift loop hloop z hz

/-- The printed parameters of the basis vector `Sum.inr 1` at the classes `2` and `3`: `a₂ = 1`,
`a₃ = 0` (Appendix A, the basis table). -/
private theorem lambda_inr_one_two_three :
    printedParabolicLambda (Sum.inr 1) 2 = 1 ∧ printedParabolicLambda (Sum.inr 1) 3 = 0 :=
  ⟨rfl, rfl⟩

set_option maxHeartbeats 400000 in
/-- The root coordinate of the printed root `v₁` (the root of the classes `2` and `3`) is
`⟨v₀, v₁⟩ = 1 - ω`, computed from the printed roots. -/
private theorem root_coordinate_two :
    printedRootFunctional (parabolicRootAt 2) = 1 - g34b_ω := by
  change g34h_root (-1 - g34b_ω) 0 ⬝ᵥ g34h_root g34b_ω 1 = _
  simp only [dotProduct, Fin.sum_univ_succ, Fin.sum_univ_zero, g34h_root]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_succ,
    Matrix.cons_val, Fin.succ_zero_eq_one]
  linear_combination (-1 : ParabolicK) * parabolic_omega_relation

set_option maxHeartbeats 400000 in
/-- Evaluated instance of the left side of the slot reading, computed from the cocycle law
alone, without the statement: on every cocycle system with the printed values of the basis
vector `Sum.inr 1`, the closed class `γ = c₂ c₃` (both classes carry the reflection `s₂`, so
`ρ γ` is trivial) has `u γ = v₁` and root coordinate `1 - ω`, while the reversed class `γ⁻¹`
reads `ω - 1`. So the orientation of the lift changes the value (real parts `3/2` and `-3/2`). -/
private theorem slot_reading_left_at_two (ρ : Π →* Multiplicative (AddAut V)) (u : Π → V)
    (hu : (∀ a b, u (a * b) = u a + (ρ a).toAdd (u b)) ∧
      (∀ t v, (ρ (poweredAppendixClasses t)).toAdd v = (printedParabolicTuple t).mulVec v) ∧
      (∀ t, u (poweredAppendixClasses t) =
        pc_c printedParabolicTuple (parabolicParameters (printedParabolicLambda (Sum.inr 1))) t)) :
    (∀ v, (ρ (poweredAppendixClasses 2 * poweredAppendixClasses 3)).toAdd v = v) ∧
      printedRootFunctional (u (poweredAppendixClasses 2 * poweredAppendixClasses 3)) =
        1 - g34b_ω ∧
      printedRootFunctional (u (poweredAppendixClasses 2 * poweredAppendixClasses 3)⁻¹) =
        g34b_ω - 1 ∧
      (1 - g34b_ω).re = 3 / 2 := by
  have hρ : ∀ v, (ρ (poweredAppendixClasses 2 * poweredAppendixClasses 3)).toAdd v = v := by
    intro v
    rw [map_mul, toAdd_mul, AddAut.add_apply, hu.2.1, hu.2.1, Matrix.mulVec_mulVec]
    change (g34h_refl g34b_ω 1 * g34h_refl g34b_ω 1).mulVec v = v
    rw [printedParabolicReflection_square 1, Matrix.one_mulVec]
  have hval : u (poweredAppendixClasses 2 * poweredAppendixClasses 3) = parabolicRootAt 2 := by
    rw [hu.1, hu.2.2, hu.2.2, parabolicParameters_c, parabolicParameters_c, parabolicValues,
      parabolicValues, lambda_inr_one_two_three.1, lambda_inr_one_two_three.2, one_smul,
      zero_smul, map_zero, add_zero]
  have hinv := MarkedReferenceMeridianPointPushProofs.cocycle_inv_trivial ρ u hu.1 _ hρ
  refine ⟨hρ, ?_, ?_, ?_⟩
  · rw [hval, root_coordinate_two]
  · rw [hinv, hval, map_neg, root_coordinate_two, neg_sub]
  · rw [parabolic_omega_coordinates]
    norm_num [QuadraticAlgebra.re_one]

-- The instance on the cocycles of `marked_reference_appendix_cocycles` (the binders `ρ u hu` of
-- the slot reading are inhabited, with `p` the printed parameters of `Sum.inr 1`): the closed
-- class `c₂ c₃` acts trivially and its two orientations read `1 - ω` and `ω - 1`.
set_option maxHeartbeats 400000 in
example : ∃ (ρ : Π →* Multiplicative (AddAut V)) (u : Π → V),
    (∀ v, (ρ (poweredAppendixClasses 2 * poweredAppendixClasses 3)).toAdd v = v) ∧
      printedRootFunctional (u (poweredAppendixClasses 2 * poweredAppendixClasses 3)) =
        1 - g34b_ω ∧
      printedRootFunctional (u (poweredAppendixClasses 2 * poweredAppendixClasses 3)⁻¹) =
        g34b_ω - 1 := by
  obtain ⟨ρ, u, hu⟩ := marked_reference_appendix_cocycles
  obtain ⟨h1, h2, h3, -⟩ := slot_reading_left_at_two ρ (u (Sum.inr 1))
    ⟨hu.1 (Sum.inr 1), hu.2.1, hu.2.2 (Sum.inr 1)⟩
  exact ⟨ρ, u (Sum.inr 1), h1, h2, h3⟩

#print axioms appendix_cells_slot_reading
#print axioms appendix_cells_slot_reading_aux
#print axioms marked_reference_cells_braid_local_values
#print axioms marked_reference_cells_braid_local_values_aux
#print axioms marked_reference_appendix_cocycles
#print axioms marked_reference_braid_of_point_push
#print axioms marked_reference_braid_of_point_push_aux
#print axioms marked_plumbing_appendix_braid_representation
#print axioms marked_reference_cocycle_pullback_braid
#print axioms marked_reference_braid_of_point_push_coordinates
#print axioms marked_reference_point_push_readout
#print axioms reference_transport_point_push_pullback

open MarkedPhiPoweredTransportSplit (rootData)
open MarkedReferencePrymMeridian (marking)
open MarkedReferencePrymMotion (factorMark transport)
open HodgeLean.Foundations.Library.Families.CompactChartContinuation
open scoped Matrix TensorProduct

local notation "Geo" => markedPrintedGeometricPrymFamily
local notation "C(" a ")" => (GeometricPrymFamily.cover Geo a)

set_option maxHeartbeats 400000 in
/-- Apply C1 to the printed common-window family in the selected Appendix A frame.
The lattice comparison, complex eigensummand comparison and local-value implication
are explicit inputs.
Source: G34, *Weil classes on abelian sixfolds and eightfolds of Weil type for ℚ(√−3)* v1.5,
§8.1, Lemmas 8.1–8.2 and Appendix A (checked against source). -/
theorem assemble_printed_reference
    (D : MarkedDiagonalIntegralData MarkedPrintedUnitSlit.chart MarkedPrintedUnitSlit.select)
    (hr : D.radius = markedRootPlumbingRadius)
    (href : boundaryAnchor (rootData D) = referenceParameter)
    (hcover : IsCoveringMap MarkedFullBaseGlobalSheet.projection)
    (hmono : PrintedFibreMonodromyAgreement)
    (hP : IsCoveringMap (puncturedConfigurationMap (printedCommonWindowFamily hcover hmono)))
    (hlocalOf :
          let D := rootData D
          let hm := MarkedReferencePrymEndpoint.marked_reference_prym_based_match D
          let hr : D.radius = markedRootPlumbingRadius := hr
          let href := href
          let β := markedPhiReferenceTorusBraid (fun _ ↦ D.reference) markedRootPlumbingExponent false
          let loop := fun j : Fin 17 ↦ FundamentalGroup.fromPath
            (Path.Homotopic.Quotient.mk (boundary_loop (fun _ ↦ D.reference) j))
          ∀ R : Braid →* Matrix I I ParabolicK,
            (∀ (j : Fin 17) (E : CompactLift (printedCommonWindowFamily hcover hmono) hP j) y,
              markedReferencePrymRationalCoordinates (comparison D hm (transport (a := index D) (b := index D)
                (atAnchor D hr href E).val (atAnchor D hr href E).property y)) =
                Matrix.toLin' (R (β (loop j))⁻¹) (markedReferencePrymRationalCoordinates (comparison D hm y))) →
            ∀ j, R (β (loop j))⁻¹ =
              1 + (-(markedRootPlumbingCenterOrder : ParabolicK)) • g34b_N j)
    (hlat :
          let D := rootData D
          let hr : D.radius = markedRootPlumbingRadius := hr
          let href := href
          let vhs := fun j : Fin 17 ↦ boundary_monodromy D.variation (fun _ ↦ D.reference) j
          let loop := fun j : Fin 17 ↦ FundamentalGroup.fromPath
            (Path.Homotopic.Quotient.mk (boundary_loop (fun _ ↦ D.reference) j))
          ∃ (H : b2_LatticeLocalSystem (boundary_punctured 17))
            (m : H.fiber (boundaryAnchor D) ≃+
              (GeometricPrymFamily.factor Geo (index D)).lattice (C(index D)))
            (e : D.variation.L.fiber (boundaryAnchor D) ≃ₗ[ℚ] b2b_dual (H.fiber (boundaryAnchor D))),
            (∀ j x, e (vhs j x) =
              (b2b_dualLocalSystem H).transport (FundamentalGroup.toPath (loop j)) (e x)) ∧
            (∀ x l, CurveFactorData.h1 (C(index D)) (GeometricPrymFamily.factor Geo (index D))
              (D.compare (boundaryAnchor D) D.reference_pos x) (m l) = e x l) ∧
            ∀ (j : Fin 17) (E : CompactLift (printedCommonWindowFamily hcover hmono) hP j) l,
              factorMark (a := index D) (b := index D)
                (atAnchor D hr href E).val (atAnchor D hr href E).property (m l) =
              m ((H.transport (FundamentalGroup.toPath (loop j))).symm l))
    (hcomplex :
          let D := D
          let hm := MarkedReferencePrymEndpoint.marked_reference_prym_based_match (rootData D)
          let monodromy := fun j : Fin 17 ↦
            (boundary_monodromy D.variation (fun _ ↦ D.reference) j).toLinearMap
          let E := (marked_diagonal_operator D).eigenspace (2 * hp_embed g34b_ω + 1)
          let N := fun j : Fin 17 ↦ Matrix.toLin'
            (g34b_Mlog hp_embed 1 (fun _ ↦ markedRootPlumbingCenterOrder) j)
          (∀ j x, marking (rootData D) hm
              (boundary_monodromy D.variation (fun _ ↦ D.reference) j x) = marking (rootData D) hm x +
              ((-(markedRootPlumbingCenterOrder : ℤ) : ℤ) : ParabolicK) •
                Matrix.toLin' (g34b_N j) (marking (rootData D) hm x)) →
            ∃ i : (Fin 4 ⊕ Fin 4 → ℂ) ≃ₗ[ℂ] E, ∀ j,
              (monodromy j).baseChange ℂ ∘ₗ (E.subtype ∘ₗ i.toLinearMap) =
                (E.subtype ∘ₗ i.toLinearMap) ∘ₗ (1 - N j)) :
    let monodromy := fun j : Fin 17 ↦
      (boundary_monodromy D.variation (fun _ ↦ D.reference) j).toLinearMap
    let E := (marked_diagonal_operator D).eigenspace (2 * hp_embed g34b_ω + 1)
    let N := fun j : Fin 17 ↦ Matrix.toLin'
      (g34b_Mlog hp_embed 1 (fun _ ↦ markedRootPlumbingCenterOrder) j)
    (∀ j, (monodromy j - 1) ^ 2 = 0) ∧
      ∃ i : (Fin 4 ⊕ Fin 4 → ℂ) ≃ₗ[ℂ] E, ∀ j,
        (monodromy j).baseChange ℂ ∘ₗ (E.subtype ∘ₗ i.toLinearMap) =
          (E.subtype ∘ₗ i.toLinearMap) ∘ₗ (1 - N j) :=
  assemble_printed_reference_aux D hr href hcover hmono hP hlocalOf hlat hcomplex

#print axioms assemble_printed_reference

end HodgeLean.Foundations.Program.G34Native.MarkedReferenceBraidReadout
