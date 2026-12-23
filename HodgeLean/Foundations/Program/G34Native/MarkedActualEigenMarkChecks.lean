module
public import HodgeLean.Foundations.Program.G34Native.MarkedActualEigenMark

import HodgeLean.Foundations.Program.G34Native.MarkedPhiSlitTransportChecks
import all HodgeLean.Foundations.Program.G34Native.MarkedPhiSlitTransportChecksProofs
import HodgeLean.Foundations.Program.G34Native.PrintedParabolicRepresentation

noncomputable section

open CategoryTheory
open HodgeLean.Foundations.Program HodgeLean.Papers HodgeLean.RealDefs HodgeLean.Adapters
open scoped BigOperators Matrix TensorProduct UpperHalfPlane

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

local notation "V" => ((Fin 4 ⊕ Fin 4) → ℂ)
local notation "E" => Module.End.eigenspace (marked_diagonal_operator D) lambda
local notation "M" => actualEigenTransport hT1_12 hT2 hT3
local notation "F" => actualEigenInclusion hT1_12 hT2 hT3

set_option maxHeartbeats 400000 in
/-- Evaluate the square on the constant-one reference coordinate vector.
Source: G34 v1.5, §8.2, proof of Lemma 8.3, for the chosen eigenspace. -/
public theorem actualEigenMark_square_at_one (i : V ≃ₗ[ℂ] E) :
    ((F).app (o ref)).hom (actualEigenMark hT1_12 hT2 hT3 i (fun _ ↦ 1)) =
      (i (fun _ ↦ 1)).val :=
  LinearMap.congr_fun (actualEigenMark_square hT1_12 hT2 hT3 i) (fun _ ↦ 1)

set_option maxHeartbeats 400000 in
/-- A zero marking fails the square already on the constant-one reference vector.
Source: G34 v1.5, §8.2, proof of Lemma 8.3, for the chosen eigenspace. -/
public theorem actualEigenMark_zero_fails_square (i : V ≃ₗ[ℂ] E) :
    ((F).app (o ref)).hom ∘ₗ (0 : V →ₗ[ℂ] (M).obj (o ref)) ≠
      (E).subtype ∘ₗ i.toLinearMap := by
  intro h
  have hval : (i (fun _ ↦ 1)).val = 0 := by
    have hx := (LinearMap.congr_fun h (fun _ ↦ 1)).symm
    change (i (fun _ ↦ 1)).val =
      ((F).app (o ref)).hom (0 : (M).obj (o ref)) at hx
    rw [map_zero] at hx
    exact hx
  have hi : i (fun _ ↦ 1) = i 0 := by
    apply Subtype.ext
    rw [map_zero]
    exact hval
  exact one_ne_zero (congrFun (i.injective hi) (Sum.inl 0))

/-- Independently evaluate an eigenspace inclusion at a concrete vector.
Source: Mathlib, `Module.End.mem_eigenspace_iff` and `Submodule.subtype`. -/
public theorem actualEigenMark_identity_eigenspace_one :
    ∃ x : Module.End.eigenspace (LinearMap.id : Module.End ℂ ℂ) 1,
      (Module.End.eigenspace (LinearMap.id : Module.End ℂ ℂ) 1).subtype x = 1 := by
  refine ⟨⟨1, ?_⟩, rfl⟩
  rw [Module.End.mem_eigenspace_iff, LinearMap.id_apply, one_smul]

set_option maxHeartbeats 400000 in
example (i : V ≃ₗ[ℂ] E) : actualEigenMark hT1_12 hT2 hT3 i (fun _ ↦ 1) ≠ 0 := by
  intro h
  have hzero := (actualEigenMark hT1_12 hT2 hT3 i).map_zero
  exact one_ne_zero (congrFun ((actualEigenMark hT1_12 hT2 hT3 i).injective (h.trans hzero.symm)) (Sum.inl 0))

/-- The leaf and printed path use the same complex eigenvalue at the reference.
Source: G34 v1.5, Appendix A, the complex embedding of the character field. -/
public theorem actualEigenMark_reference_eigenvalue_eq : hp_embed QuadraticAlgebra.omega = lambda := by
  have h : hp_embed QuadraticAlgebra.omega = Complex.I * (Real.sqrt 3 : ℂ) := by
    simp [hp_embed]
  rw [h, parabolic_embedding_omega, skelg34_omega]
  ring

/-- Evaluate both routes of the conjugacy for a swap and a signed diagonal.
Source: G34 v1.5, §3.2, proof of Lemma 3.5, for the operator comparison tested here. -/
public theorem reference_signed_conjugacy_at_first :
    let e := LinearEquiv.prodComm ℂ ℂ ℂ
    let J := (lambda • LinearMap.fst ℂ ℂ ℂ).prod
      ((-lambda) • LinearMap.snd ℂ ℂ ℂ)
    let A := ((-lambda) • LinearMap.fst ℂ ℂ ℂ).prod
      (lambda • LinearMap.snd ℂ ℂ ℂ)
    A (1, 0) = (-lambda, 0) ∧
      (e.symm.toLinearMap ∘ₗ J ∘ₗ e.toLinearMap) (1, 0) = (-lambda, 0) ∧
      (-lambda, (0 : ℂ)) ≠ (0, 0) ∧ (-lambda, (0 : ℂ)) ≠ (1, 0) ∧
      (-lambda, (0 : ℂ)) ≠ (lambda, 0) := by
  have hroot : lambda = Complex.I * (Real.sqrt 3 : ℂ) := by
    rw [← actualEigenMark_reference_eigenvalue_eq]
    simp [hp_embed]
  have hsq : lambda ^ 2 = -3 := by
    rw [hroot]
    have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
    have hs' : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by exact_mod_cast hs
    rw [mul_pow, Complex.I_sq, hs']
    norm_num
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · change (-lambda * 1, lambda * 0) = _
    rw [mul_one, mul_zero]
  · change (-lambda * 1, lambda * 0) = _
    rw [mul_one, mul_zero]
  · intro h
    have hcoord : -lambda = 0 := congrArg Prod.fst h
    have hn : (3 : ℂ) = 0 := by
      linear_combination hsq + lambda * hcoord
    exact (by norm_num : (3 : ℂ) ≠ 0) hn
  · intro h
    have hcoord : -lambda = 1 := congrArg Prod.fst h
    have hn : (4 : ℂ) = 0 := by
      linear_combination hsq + (lambda - 1) * hcoord
    exact (by norm_num : (4 : ℂ) ≠ 0) hn
  · intro h
    have hcoord : -lambda = lambda := congrArg Prod.fst h
    have hn : (6 : ℂ) = 0 := by
      linear_combination 2 * hsq + lambda * hcoord
    exact (by norm_num : (6 : ℂ) ≠ 0) hn

section

local notation "Braid" => (FundamentalGroup _
  (marked_plumbing_configuration marked_plumbing_basepoint))

variable (c : Fin 17 → ℕ) (rev : Bool)
    (f : C(B, {q : marked_plumbing_neighborhood // ∀ j, q.val j ≠ 0}))
    (hbase : f (boundary_cover 17
      (fun _ ↦ MarkedDiagonalIntegralDataOf.reference
        (integralData hcover hmono walks hT1_12 hT2 hT3).val)) = marked_plumbing_basepoint)
    (R : Braid →* Matrix (Fin 4 ⊕ Fin 4) (Fin 4 ⊕ Fin 4) ParabolicK)

local notation "braidMap" => (markedPhiBoundaryBraid f hbase)
local notation "meridian" => (fun j ↦ braidMap (FundamentalGroup.fromPath
  (Path.Homotopic.Quotient.mk (boundary_loop (fun _ ↦ MarkedDiagonalIntegralDataOf.reference D) j))))
local notation "ρ" =>
  (MonoidHom.comp (RingHom.toMonoidHom
    (RingHom.mapMatrix hp_embed : Matrix (Fin 4 ⊕ Fin 4) (Fin 4 ⊕ Fin 4) ParabolicK →+*
      Matrix (Fin 4 ⊕ Fin 4) (Fin 4 ⊕ Fin 4) ℂ)) R)

set_option maxHeartbeats 400000 in
/-- Apply the actual reference mark and its square at the printed path consumer.
Source: G34 v1.5, §8.2, proof of Lemma 8.3, for the chosen eigenspace. -/
public theorem actualEigenMark_printedPathComposite (P : FundamentalGroupoid B ⥤ ModuleCat ℂ)
    (leafMark : V ≃ₗ[ℂ] (marked_diagonal_operator D).eigenspace
      (hp_embed QuadraticAlgebra.omega))
    (G : ∀ b, P.obj (FundamentalGroupoid.mk b) ⟶ (M).obj (FundamentalGroupoid.mk b))
    (CycleM CycleP : boundary_punctured 17 → ModuleCat ℂ)
    (cyclesM : ∀ b, CycleM b ⟶ (M).obj (FundamentalGroupoid.mk b))
    (cyclesP : ∀ b, CycleP b ⟶ P.obj (FundamentalGroupoid.mk b))
    (hspanM : ∀ b, Epi (cyclesM b))
    (hspanP : ∀ b, Epi (cyclesP b))
    (hF : ∀ (b d : boundary_punctured 17) (p : Path.Homotopic.Quotient b d), MarkedPhiFullBasePieces.piece (show FundamentalGroupoid.mk b ⟶ FundamentalGroupoid.mk d from p) →
      let a : FundamentalGroupoid.mk b ⟶ FundamentalGroupoid.mk d := p
      cyclesM b ≫ ((F).app (o b) ≫ (T).map a) = cyclesM b ≫ ((M).map a ≫ (F).app (o d)))
    (hG : ∀ (b d : boundary_punctured 17) (p : Path.Homotopic.Quotient b d), MarkedPhiFullBasePieces.piece (show FundamentalGroupoid.mk b ⟶ FundamentalGroupoid.mk d from p) →
      let a : FundamentalGroupoid.mk b ⟶ FundamentalGroupoid.mk d := p
      cyclesP b ≫ (G b ≫ (M).map a) = cyclesP b ≫ (P.map a ≫ G d))
    (pmark : ((Fin 4 ⊕ Fin 4) → ℂ) →ₗ[ℂ] P.obj (FundamentalGroupoid.mk ref))
    (hm : (G ref).hom ∘ₗ pmark =
      (actualEigenMark hT1_12 hT2 hT3 (leafMark.trans (LinearEquiv.ofEq _ _
        (congrArg (Module.End.eigenspace (marked_diagonal_operator D)) actualEigenMark_reference_eigenvalue_eq)))).toLinearMap)
    (hP : ∀ g : FundamentalGroup (boundary_punctured 17) ref,
      (P.map (FundamentalGroup.toPath g)).hom ∘ₗ pmark =
        pmark ∘ₗ Matrix.toLin' (ρ (braidMap g)⁻¹))
    (hpower : ∀ (b : boundary_punctured 17),
      (∀ k : Fin 17, ‖b.val k‖ = ‖(ref).val k‖) →
      ∀ k : Fin 17,
        (f b).val.val k =
          (let u := b.val k / (ref).val k
           if rev then starRingEnd ℂ u else u) ^ c k)
    (hc : ∀ j, 0 < c j)
    (hfixed : ∀ j i, Matrix.toLin' (R (markedPhiPositiveBraid j))
      (Pi.basisFun ParabolicK (Fin 4 ⊕ Fin 4) (Sum.inl i)) = Pi.basisFun ParabolicK (Fin 4 ⊕ Fin 4) (Sum.inl i))
    (hslide : ∀ j i, Matrix.toLin' (R (markedPhiPositiveBraid j))
        (Pi.basisFun ParabolicK (Fin 4 ⊕ Fin 4) (Sum.inr i)) - Pi.basisFun ParabolicK (Fin 4 ⊕ Fin 4) (Sum.inr i) =
      ∑ k : Fin 4, g34b_X j k i • Pi.basisFun ParabolicK (Fin 4 ⊕ Fin 4) (Sum.inl k))
    (hsq : ∀ j, ((boundary_monodromy (D).variation (fun _ ↦ (D).reference) j).toLinearMap - 1) ^ 2 = 0) :
    ∀ j, ρ (meridian j) - 1 = g34b_Mlog hp_embed (if rev then -1 else 1) c j := by
  let i : V ≃ₗ[ℂ] E := leafMark.trans (LinearEquiv.ofEq _ _
    (congrArg (Module.End.eigenspace (marked_diagonal_operator D)) actualEigenMark_reference_eigenvalue_eq))
  exact MarkedPhiSlitTransportChecksProofs.markedPhiPathCompositeCheck
    («D» := D) (c := c) (rev := rev) (f := f) (hbase := hbase) (R := R)
    M P MarkedPhiFullBasePieces.piece (fun p ↦ MarkedPhiFullBasePieces.hpieces hcover hmono p)
    (fun b ↦ (F).app (o b)) G
    CycleM CycleP cyclesM cyclesP hspanM hspanP hF hG pmark
    (actualEigenMark hT1_12 hT2 hT3 i) hm hP hpower hc hfixed hslide i
    (actualEigenMark_square hT1_12 hT2 hT3 i) hsq

#print axioms actualEigenMark_reference_eigenvalue_eq
#print axioms actualEigenMark_printedPathComposite

end

#print axioms reference_signed_conjugacy_at_first
#print axioms actualEigenMark_square_at_one
#print axioms actualEigenMark_zero_fails_square
#print axioms actualEigenMark_identity_eigenspace_one

end HodgeLean.Foundations.Program.G34Native.MarkedActualEigenTransport
