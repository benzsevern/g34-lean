module

public import HodgeLean.Foundations.Program.G34Native.AppendixClosedLiftWord
import HodgeLean.Foundations.Program.G34Native.EquivariantCellularCharacters
import HodgeLean.Foundations.Program.G34Native.PrintedRankOneReflection
import HodgeLean.Foundations.Program.PrymParabolicComparisonLemmas
import HodgeLean.Foundations.Program.PrymParabolicSaturatedComparison

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicTopology AlgebraicTopology.Singular Matrix
open HodgeLean.Foundations.Program
open HodgeLean.Foundations.Program.G34Native.MarkedReferenceAppendixCells

namespace HodgeLean.Foundations.Program.G34Native.AppendixWordShapiro

open AppendixClosedLiftWord (Word wordClass edgeChain regularEdge nextSheet)

local notation "C₀" => markedPrintedCover printedCoverBase
local notation "Π₀" => FundamentalGroup (GaloisCurveCover.puncturedBase C₀) appendixBasepoint
local notation "V" => Fin 6 → ParabolicK
local notation "T" => printedCoverParabolicTuple printedCoverBase

namespace Proofs

local notation "σ" => printedParabolicRepresentation
local notation "g" => GaloisCurveCover.root (printedCover printedCoverBase)

private theorem wordClass_cons (i : Fin 20) (inv : Bool) (w : Word) :
    wordClass ((i, inv) :: w) =
      wordClass w * (if inv then (appendixBaseClasses i)⁻¹ else appendixBaseClasses i) := by
  simp [wordClass, BasedCoverSignedWords.eval, List.prod_append]

set_option maxHeartbeats 400000 in
private theorem slot_square (i : Fin 20) : g i * g i = 1 := by
  have hr : g i = printedMonodromy i :=
    (congrFun (markedPrintedCover_root_eq printedCoverBase) i).symm.trans
      (congrFun (markedPrintedCover_marking printedCoverBase).1 i)
  rw [hr, printedMonodromy, ← pow_two, printedGenerator_sq]

private theorem slot_inverse (i : Fin 20) : (g i)⁻¹ = g i :=
  inv_eq_of_mul_eq_one_right (slot_square i)

private theorem slot_negates (p : pc_Z T) (i : Fin 20) :
    σ (g i) *ᵥ pc_c T p.val i = -pc_c T p.val i := by
  have hs : σ (g i) * σ (g i) = 1 := by rw [← map_mul, slot_square, map_one]
  change σ (g i) *ᵥ ((1 - σ (g i)) *ᵥ p.val i) =
    -((1 - σ (g i)) *ᵥ p.val i)
  rw [Matrix.mulVec_mulVec, mul_sub, mul_one, hs, ← Matrix.neg_mulVec, neg_sub]

set_option maxHeartbeats 400000 in
private theorem positive_pair (p : pc_Z T) (i : Fin 20) (x : PrintedReflectionGroup) :
    hg_shapiroCochain σ g p.val (regularEdge i x) -
      hg_shapiroCochain σ g p.val (regularEdge (finRotate 20 i) (x * g i)) =
    σ x *ᵥ pc_c T p.val i := by
  let F (k : Fin 20) := σ (hg_Q g k)⁻¹ *ᵥ pc_F T p.val k
  have hF : F (finRotate 20 i) = σ (g i)⁻¹ *ᵥ (F i + p.val i) - p.val i :=
    hg_shapiro_rotate σ g p.val p.property i
  have hrotate : σ (g i) *ᵥ F (finRotate 20 i) = F i + pc_c T p.val i := by
    change σ (g i) *ᵥ F (finRotate 20 i) = F i + ((1 - σ (g i)) *ᵥ p.val i)
    rw [hF, Matrix.mulVec_sub, hg_σ_mulVec_inv, Matrix.sub_mulVec, Matrix.one_mulVec,
      add_sub_assoc]
  change -(σ x *ᵥ F i) - -(σ (x * g i) *ᵥ F (finRotate 20 i)) = _
  rw [map_mul, ← Matrix.mulVec_mulVec, hrotate, Matrix.mulVec_add]
  abel

set_option maxHeartbeats 400000 in
private theorem letter_value (A : AppendixCells) (p : pc_Z T)
    (ρ : Π₀ →* Multiplicative (AddAut V)) (u : Π₀ → V)
    (hu : ∀ a b, u (a * b) = u a + (ρ a).toAdd (u b))
    (hρ : ∀ i v, (ρ (appendixBaseClasses i)).toAdd v = (T i).mulVec v)
    (hp : ∀ i, u (appendixBaseClasses i) = pc_c T p.val i)
    (hzero : u 1 = 0) (i : Fin 20) (inv : Bool) :
    let l := if inv then (appendixBaseClasses i)⁻¹ else appendixBaseClasses i
    let m := (C₀).puncturedMap_isQuotientCoveringMap.fundamentalGroupToMulOpposite A.sheet
    (m l).unop = g i ∧
      (∀ v, (ρ l).toAdd v = σ (g i)⁻¹ *ᵥ v) ∧ u l = pc_c T p.val i := by
  dsimp only
  have hm : ((C₀).puncturedMap_isQuotientCoveringMap.fundamentalGroupToMulOpposite
      A.sheet (appendixBaseClasses i)).unop = g i := by
    rw [A.monodromy, MulOpposite.unop_op, markedPrintedCover_root_eq]
  have haction (v : V) : (ρ (appendixBaseClasses i)).toAdd v = σ (g i) *ᵥ v := hρ i v
  cases inv
  · simp only [Bool.false_eq_true, ↓reduceIte, slot_inverse]
    exact ⟨hm, haction, hp i⟩
  · have hinv (v : V) :
        (ρ (appendixBaseClasses i)⁻¹).toAdd v = σ (g i) *ᵥ v := by
      have h := haction ((ρ (appendixBaseClasses i)⁻¹).toAdd v)
      have hcomp : (ρ (appendixBaseClasses i)).toAdd
          ((ρ (appendixBaseClasses i)⁻¹).toAdd v) = v := by
        rw [← AddAut.add_apply, ← toAdd_mul, ← map_mul, mul_inv_cancel,
          map_one, toAdd_one, AddAut.zero_apply]
      rw [hcomp] at h
      have hh := congrArg (fun w : V ↦ σ (g i)⁻¹ *ᵥ w) h
      rw [hg_σ_inv_mulVec, slot_inverse] at hh
      exact hh.symm
    simp only [↓reduceIte]
    refine ⟨?_, fun v ↦ ?_, ?_⟩
    · rw [map_inv, MulOpposite.unop_inv, hm, slot_inverse]
    · rw [hinv, slot_inverse]
    · have h := hu (appendixBaseClasses i)⁻¹ (appendixBaseClasses i)
      rw [inv_mul_cancel, hzero, hinv, hp, slot_negates] at h
      have hsub : u (appendixBaseClasses i)⁻¹ - pc_c T p.val i = 0 :=
        (sub_eq_add_neg _ _).trans h.symm
      exact sub_eq_zero.mp hsub

set_option maxHeartbeats 400000 in
private theorem pair_word (A : AppendixCells) (p : pc_Z T)
    (ρ : Π₀ →* Multiplicative (AddAut V)) (u : Π₀ → V)
    (hu : ∀ a b, u (a * b) = u a + (ρ a).toAdd (u b))
    (hρ : ∀ i v, (ρ (appendixBaseClasses i)).toAdd v = (T i).mulVec v)
    (hp : ∀ i, u (appendixBaseClasses i) = pc_c T p.val i)
    (w : Word) :
    let m := (C₀).puncturedMap_isQuotientCoveringMap.fundamentalGroupToMulOpposite A.sheet
    let P := Finsupp.linearCombination ℤ (hg_shapiroCochain σ g p.val)
    (∀ v, (ρ (wordClass w)).toAdd v = σ ((m (wordClass w)).unop)⁻¹ *ᵥ v) ∧
      ∀ x, P (edgeChain x w) = -(σ (x * (m (wordClass w)).unop) *ᵥ u (wordClass w)) := by
  let m := (C₀).puncturedMap_isQuotientCoveringMap.fundamentalGroupToMulOpposite A.sheet
  let P := Finsupp.linearCombination ℤ (hg_shapiroCochain σ g p.val)
  change (∀ v, (ρ (wordClass w)).toAdd v = σ ((m (wordClass w)).unop)⁻¹ *ᵥ v) ∧
    ∀ x, P (edgeChain x w) = -(σ (x * (m (wordClass w)).unop) *ᵥ u (wordClass w))
  have hzero : u 1 = 0 := by
    have h := hu 1 1
    rw [mul_one, map_one, toAdd_one, AddAut.zero_apply] at h
    exact add_left_cancel (a := u 1) (by rw [add_zero]; exact h.symm)
  induction w with
  | nil =>
    refine ⟨fun v ↦ ?_, fun x ↦ ?_⟩
    · simp only [show wordClass [] = 1 from rfl, map_one, MulOpposite.unop_one, inv_one,
        toAdd_one, AddAut.zero_apply, Matrix.one_mulVec]
    · simp only [show wordClass [] = 1 from rfl, edgeChain, map_zero, hzero,
        Matrix.mulVec_zero, neg_zero]
  | cons letter w ih =>
    obtain ⟨i, inv⟩ := letter
    obtain ⟨hm, ha, hval⟩ := letter_value A p ρ u hu hρ hp hzero i inv
    let l := if inv then (appendixBaseClasses i)⁻¹ else appendixBaseClasses i
    change (m l).unop = g i at hm
    change (∀ v, (ρ l).toAdd v = σ (g i)⁻¹ *ᵥ v) at ha
    change u l = pc_c T p.val i at hval
    have hend : (m (wordClass ((i, inv) :: w))).unop = g i * (m (wordClass w)).unop := by
      rw [wordClass_cons, map_mul, MulOpposite.unop_mul, hm]
    refine ⟨fun v ↦ ?_, fun x ↦ ?_⟩
    · rw [hend, wordClass_cons, map_mul, toAdd_mul, AddAut.add_apply, ha, ih.1,
        _root_.mul_inv_rev, map_mul, Matrix.mulVec_mulVec]
    · have hnext : nextSheet x (i, inv) = x * g i := by
        rw [nextSheet, markedPrintedCover_root_eq, slot_inverse, ite_self]
      have hfirst :
          hg_shapiroCochain σ g p.val (regularEdge (if inv then finRotate 20 i else i) x) -
            hg_shapiroCochain σ g p.val
              (regularEdge (if inv then i else finRotate 20 i) (x * g i)) =
            σ x *ᵥ pc_c T p.val i := by
        cases inv
        · exact positive_pair p i x
        · have hr : x * g i * g i = x := by rw [mul_assoc, slot_square, mul_one]
          have h := positive_pair p i (x * g i)
          rw [hr, map_mul, ← Matrix.mulVec_mulVec, slot_negates, Matrix.mulVec_neg] at h
          exact (neg_sub _ _).symm.trans ((congrArg Neg.neg h).trans (neg_neg _))
      rw [edgeChain, map_add, map_sub]
      simp only [P, Finsupp.linearCombination_single, one_smul]
      change _ + P (edgeChain (nextSheet x (i, inv)) w) = _
      let d := (m (wordClass w)).unop
      have hcancel (v : V) : σ ((x * g i) * d) *ᵥ (σ d⁻¹ *ᵥ v) =
          σ (x * g i) *ᵥ v := by
        rw [map_mul, ← Matrix.mulVec_mulVec, hg_σ_mulVec_inv]
      have hsign : σ (x * g i) *ᵥ pc_c T p.val i = -(σ x *ᵥ pc_c T p.val i) := by
        rw [map_mul, ← Matrix.mulVec_mulVec, slot_negates, Matrix.mulVec_neg]
      rw [hnext, hfirst, ih.2, hend, ← mul_assoc, wordClass_cons, hu, hval, ih.1,
        Matrix.mulVec_add, neg_add, hcancel, hsign, neg_neg, add_comm]

set_option maxHeartbeats 400000 in
private theorem printed_pair (roots : Fin 20 → PrintedReflectionGroup)
    (hroots : roots = g) (p : pc_Z T) (z : LinearMap.ker (hg2_bd1 ℤ roots)) :
    printedRootCharacter roots
        (printedTupleCellularEquiv printedCoverBase roots hroots (Submodule.Quotient.mk p))
        (Submodule.Quotient.mk z) =
      printedRootFunctional ((Finsupp.linearCombination ℤ (hg_shapiroCochain σ g p.val)) z.val) := by
  subst roots
  change printedRootFunctional (equivariantCellularCharacters σ g
    (Submodule.Quotient.mk (hg4_shapiroZ σ g p)) (Submodule.Quotient.mk z)) = _
  rw [equivariantCellularCharacters_mk, hg6_evalVec_mk]
  apply congrArg printedRootFunctional
  change hg6_pairVec (hg_shapiroCochain σ g p.val) z.val = _
  simp only [hg6_pairVec, Finsupp.linearCombination_apply, Int.cast_smul_eq_zsmul]

set_option maxHeartbeats 400000 in
theorem appendix_closed_word_shapiro_aux
    (A : AppendixCells) (w : Word)
    (hfix : (C₀).puncturedMap_isQuotientCoveringMap.fundamentalGroupToMulOpposite
      A.sheet (wordClass w) = 1)
    (p : pc_Z T) (ρ : Π₀ →* Multiplicative (AddAut V)) (u : Π₀ → V)
    (hu : ∀ a b, u (a * b) = u a + (ρ a).toAdd (u b))
    (hρ : ∀ i v, (ρ (appendixBaseClasses i)).toAdd v = (T i).mulVec v)
    (hp : ∀ i, u (appendixBaseClasses i) = pc_c T p.val i)
    (z : LinearMap.ker (hg2_bd1 ℤ (C₀).root)) (hz : z.1 = edgeChain 1 w) :
    printedRootCharacter (C₀).root
        (printedTupleCellularEquiv printedCoverBase (C₀).root
          (markedPrintedCover_root_eq printedCoverBase) (Submodule.Quotient.mk p))
        (Submodule.Quotient.mk z) =
      -printedRootFunctional (u (wordClass w)) := by
  have hpair := (pair_word A p ρ u hu hρ hp w).2 1
  rw [hfix, MulOpposite.unop_one, mul_one, map_one, one_mulVec] at hpair
  rw [printed_pair (C₀).root (markedPrintedCover_root_eq printedCoverBase) p z,
    hz, hpair, map_neg]

#print axioms appendix_closed_word_shapiro_aux

end Proofs

end HodgeLean.Foundations.Program.G34Native.AppendixWordShapiro
