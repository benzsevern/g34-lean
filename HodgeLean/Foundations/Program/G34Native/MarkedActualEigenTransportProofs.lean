module
public import HodgeLean.Foundations.Program.G34Native.MarkedActualEigenTransportDefs

import all HodgeLean.Foundations.Program.G34Native.MarkedActualEigenTransportDefs
import HodgeLean.Foundations.Program.WeilPeriod.WeilMemberHodgeDimensions
import HodgeLean.Foundations.Program.G34Native.PrintedParabolicRepresentation

noncomputable section

open CategoryTheory
open HodgeLean.Foundations.Program HodgeLean.Papers HodgeLean.RealDefs HodgeLean.Adapters
open scoped TensorProduct UpperHalfPlane

namespace HodgeLean.Foundations.Program.G34Native.MarkedActualEigenTransport

open MarkedFullBasePrymTransport (periods filtration form integralAssembly integralData)
open MarkedPrintedUnitSlit (point select)

local notation "B" => boundary_punctured 17
local notation "o" => FundamentalGroupoid.mk
local notation "hcover" => MarkedFullBaseGlobalSheet.global_projection_isCoveringMap
local notation "hmono" => MarkedCompactTotal.printed_fibre_monodromy_agreement_actual
local notation "walks" => printedCommonWindow_hasWalks hcover hmono
local notation "H" => periods hcover hmono walks
local notation "Fil" => filtration hcover hmono walks
local notation "Q" => form hcover hmono walks
local notation "Prym" => markedPrintedGeometricPrymFamily.toPrymFamily

variable
    (hT1_12 : b2_IsPolarizedTorusFamily (Fin 17 → ℂ) H Fil Q)

set_option hygiene false in
local notation "VHS" => b2b_vhs (Fin 17 → ℂ) H Fil Q hT1_12

variable
    (hT2 : ∀ (b : B) (hb : ∀ j, 0 < (b.val j).re),
      ((VHS).F 1 b).map (((integralAssembly hcover hmono walks hT1_12).choose b hb).toLinearMap.baseChange ℂ) =
        b60c_F ((Prym).fiber (select (point b hb))))
    (hT3 : ∀ (b : B) (hb : ∀ j, 0 < (b.val j).re) x y,
      let k := select (point b hb)
      let compare := (integralAssembly hcover hmono walks hT1_12).choose b hb
      (VHS).Q b x y =
        polarizationForm (torusCohomology_cupProductOf ((Prym).fiber k).X)
          ((Prym).nondegenerate k) (compare x) (compare y))

local notation "data" => integralData hcover hmono walks hT1_12 hT2 hT3
local notation "D" => Subtype.val data
local notation "T" => MarkedPhiSlitTransportChecksProofs.complexTransportFunctor
  (d1_PolarizedVHS.L (MarkedDiagonalIntegralDataOf.variation D))
local notation "lambda" => (2 * hp_embed g34b_ω + 1)
local notation "ref" => boundary_cover 17 (fun _ ↦ MarkedDiagonalIntegralDataOf.reference D)

set_option maxHeartbeats 400000 in
/-- The printed Prym operator at the reference has the chosen eigenvalue, evaluated
from the dimension of its positive Hodge eigenspace.
Source: G34 v1.5, §3.2, Lemma 3.3, §8.2, proof of Lemma 8.3, and §9, Lemma 9.1. -/
public theorem printedPrymReference_hasEigenvalue :
    let k := select ⟨_, (D).chart_mem ref (D).reference_pos⟩
    ((Prym).fiber k).W.Jc.HasEigenvalue lambda := by
  let k := select ⟨_, (D).chart_mem ref (D).reference_pos⟩
  let P := (Prym).fiber k
  have hroot : lambda = HodgeBlocks.WeilAction.omegaC 3 := by
    rw [parabolic_embedding_omega, skelg34_omega]
    norm_num [HodgeBlocks.WeilAction.omegaC] <;> ring
  change P.W.Jc.HasEigenvalue lambda
  rw [hroot]
  have hdim := (weil_member_hodge_dimensions P (g34h_fiber_polarized Prym k)).2.1
  have hpos : 0 < Module.finrank ℂ ↥(P.W.Vs ⊓ b60c_F P) := hdim.symm ▸ (by decide : 0 < 4)
  obtain ⟨x, hx⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hpos
  apply Module.End.hasEigenvalue_of_hasEigenvector
  exact Module.End.hasEigenvector_iff.mpr ⟨x.property.1, fun hzero ↦ hx (Subtype.ext hzero)⟩

#print axioms printedPrymReference_hasEigenvalue

private theorem baseChange_intertwines
    {V W : Type*} [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]
    (C : V ≃ₗ[ℚ] W) (A : Module.End ℚ V) (J : Module.End ℚ W)
    (h : ∀ y, C (A y) = J (C y)) (x : ℂ ⊗[ℚ] V) :
    let e := LinearEquiv.baseChange ℚ ℂ V W C
    e (A.baseChange ℂ x) = J.baseChange ℂ (e x) := by
  let e := LinearEquiv.baseChange ℚ ℂ V W C
  change e (A.baseChange ℂ x) = J.baseChange ℂ (e x)
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul a y =>
      simp only [e, LinearMap.baseChange_tmul, LinearEquiv.baseChange_tmul, h y]
  | add x y hx hy => simp only [map_add, hx, hy]

set_option maxHeartbeats 400000 in
/-- The reference comparison identifies the actual complexified action with the printed Prym action.
Source: G34 v1.5, §3.2, Lemmas 3.3 and 3.5. -/
public theorem actualComplexAction_reference_intertwines :
    let k := select ⟨_, (D).chart_mem ref (D).reference_pos⟩
    let e := LinearEquiv.baseChange ℚ ℂ _ _ ((D).compare ref (D).reference_pos)
    ∀ x, e (actualComplexAction hT1_12 hT2 hT3 ref x) = ((Prym).fiber k).W.Jc (e x) := by
  exact baseChange_intertwines
    ((D).compare ref (D).reference_pos)
    ((actualRationalAction_exists hT1_12 hT2 hT3).choose ref)
    ((Prym).fiber (select ⟨_, (D).chart_mem ref (D).reference_pos⟩)).W.J
    ((actualRationalAction_exists hT1_12 hT2 hT3).choose_spec.2 ref (D).reference_pos)

#print axioms actualComplexAction_reference_intertwines

set_option maxHeartbeats 400000 in
public theorem actualComplexAction_comm_aux (b d : B) (p : o b ⟶ o d) :
    ((T).map p).hom ∘ₗ actualComplexAction hT1_12 hT2 hT3 b =
      actualComplexAction hT1_12 hT2 hT3 d ∘ₗ ((T).map p).hom :=
  complexAction_comm hT1_12 hT2 hT3 b d p

set_option maxHeartbeats 400000 in
public theorem actualEigenReference_nonzero_aux :
    Nontrivial ((actualEigenTransport hT1_12 hT2 hT3).obj (o ref)) := by
  let k := select ⟨_, (D).chart_mem ref (D).reference_pos⟩
  let C := (D).compare ref (D).reference_pos
  let e := LinearEquiv.baseChange ℚ ℂ _ _ C
  let J := ((Prym).fiber k).W.Jc
  have hJ : J.HasEigenvalue lambda := printedPrymReference_hasEigenvalue hT1_12 hT2 hT3
  obtain ⟨y, hy⟩ := hJ.exists_hasEigenvector
  obtain ⟨hymem, hy0⟩ := Module.End.hasEigenvector_iff.mp hy
  have hyJ := Module.End.mem_eigenspace_iff.mp hymem
  let x := e.symm y
  have he : e x = y := e.apply_symm_apply y
  have hxJ : actualComplexAction hT1_12 hT2 hT3 ref x = lambda • x := by
    apply e.injective
    rw [actualComplexAction_reference_intertwines hT1_12 hT2 hT3 x, map_smul, he, hyJ]
  have hx : x ≠ 0 := by
    intro h
    apply hy0
    rw [← he, h, map_zero]
  let v : (actualEigenTransport hT1_12 hT2 hT3).obj (o ref) :=
    ⟨x, Module.End.mem_eigenspace_iff.mpr hxJ⟩
  exact nontrivial_of_ne v 0 (fun h ↦ hx (congrArg Subtype.val h))

set_option maxHeartbeats 400000 in
public theorem actualEigenTransport_isZero_aux (μ : ℂ) (hμ : ∀ b : B, ¬ (actualComplexAction hT1_12 hT2 hT3 b).HasEigenvalue μ) :
    Limits.IsZero (actualEigenTransportAt hT1_12 hT2 hT3 μ) := by
  apply Functor.isZero
  intro b
  apply ModuleCat.isZero_iff_subsingleton.mpr
  have hbot : (actualComplexAction hT1_12 hT2 hT3 b.as).eigenspace μ = ⊥ :=
    not_ne_iff.mp (fun h ↦ hμ b.as (Module.End.hasEigenvalue_iff.mpr h))
  change Subsingleton ↥((actualComplexAction hT1_12 hT2 hT3 b.as).eigenspace μ)
  rw [hbot]
  infer_instance

#print axioms actualComplexAction_comm_aux
#print axioms actualEigenReference_nonzero_aux
#print axioms actualEigenTransport_isZero_aux


end HodgeLean.Foundations.Program.G34Native.MarkedActualEigenTransport
