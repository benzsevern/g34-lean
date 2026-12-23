module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.MarkedReferenceMeridianPointPush
public import HodgeLean.Foundations.Program.G34Native.MarkedCompactCommonWindow
public import HodgeLean.Foundations.Program.G34Native.MarkedPhiSlitTransport
public import HodgeLean.Foundations.Program.G34Native.BoundaryMonodromyCertificate
public import HodgeLean.Foundations.Program.G34Native.MarkedReferenceAppendixCells
public import HodgeLean.Foundations.Program.G34Native.MarkedPlumbingCrossRatioWinding
import HodgeLean.Foundations.Program.ParabolicCohomologyLemmas
import HodgeLean.Foundations.Library.AlgebraicTopology.NonzeroWinding
import HodgeLean.Foundations.Program.G34Native.PeripheralBasedLoopMap
import HodgeLean.Foundations.Program.G34Native.MarkedCoverSlitPresentation
import HodgeLean.Foundations.Program.G34Native.MarkedReferenceMeridianGeometry
import HodgeLean.Foundations.Program.G34Native.AppendixWordShapiro
import all HodgeLean.Foundations.Program.G34Native.AppendixBraidRetrace
import HodgeLean.Foundations.Program.G34Native.MarkedFullBaseE2ReferenceInputs
import HodgeLean.Foundations.Program.G34Native.MarkedReferenceAppendixCellsProofs
import all HodgeLean.Foundations.Program.G34Native.MarkedFullBaseTransportedSlitsChecks
import all HodgeLean.Foundations.Program.G34Native.MarkedFullBaseTransportedSlitsProofs

/-! # Reference Appendix cocycles and closed-word character evaluation -/

@[expose] public section

noncomputable section
open HodgeLean.Papers HodgeLean.RealDefs HodgeLean.Adapters
open Topology HodgeLean.Foundations.Library.Hurwitz
open scoped UpperHalfPlane

namespace HodgeLean.Foundations.Program.G34Native.MarkedReferenceBraidReadout

open HodgeLean.Foundations.Program HodgeLean.Foundations.WeilHermitian
open MarkedReferenceAppendixCells (AppendixCells appendixBaseClasses)
open MarkedFullBaseGlobalSheet (centreCover centreInfinity referenceParameter)
open MarkedFullBaseTransportedSlitsChecks (poweredAppendixClasses)

set_option quotPrecheck false in
local notation "Π" => FundamentalGroup (centreCover referenceParameter).puncturedBase
  (centreInfinity referenceParameter)
local notation "V" => Fin 6 → ParabolicK
local notation "I" => (Fin 4 ⊕ Fin 4)

set_option quotPrecheck false in
local notation "Aff" => SemidirectProduct (Multiplicative V) (Multiplicative (AddAut V))
  (MulAutMultiplicative V).symm.toMonoidHom

private theorem ofFn_rev_eq_reverse {β : Type} (f : Fin 20 → β) :
    (List.ofFn fun j ↦ f j.rev) = (List.ofFn f).reverse := by
  apply List.ext_getElem (by simp only [List.length_ofFn, List.length_reverse])
  intro n h₁ h₂
  simp only [List.getElem_ofFn, List.getElem_reverse, List.length_ofFn]
  congr 1
  ext
  simp only [Fin.val_rev]
  simp only [List.length_ofFn] at h₁
  omega

private theorem ofFn_take_succ {β : Type} (f : Fin 20 → β) (k : ℕ) (hk : k < 20) :
    (List.ofFn f).take (k + 1) = (List.ofFn f).take k ++ [f ⟨k, hk⟩] := by
  rw [List.take_add_one, List.getElem?_ofFn, dif_pos hk]
  rfl

set_option maxHeartbeats 400000 in
theorem marked_reference_appendix_cocycles_aux :
    ∃ (ρ : Π →* Multiplicative (AddAut V)) (u : I → Π → V),
      (∀ i a b, u i (a * b) = u i a + (ρ a).toAdd (u i b)) ∧
        (∀ t v, (ρ (poweredAppendixClasses t)).toAdd v = (printedParabolicTuple t).mulVec v) ∧
        (∀ i t, u i (poweredAppendixClasses t) =
          pc_c printedParabolicTuple (parabolicParameters (printedParabolicLambda i)) t) := by
  have hsq (t : Fin 20) : printedParabolicTuple t * printedParabolicTuple t = 1 :=
    printedParabolicReflection_square ⟨(t : ℕ) / 2, by omega⟩
  obtain ⟨τ, hτ⟩ : ∃ τ : Fin 20 → AddAut V, ∀ t v, τ t v = (printedParabolicTuple t).mulVec v :=
    ⟨fun t ↦
      { toFun := fun v ↦ (printedParabolicTuple t).mulVec v
        invFun := fun v ↦ (printedParabolicTuple t).mulVec v
        left_inv := fun v ↦ by
          change (printedParabolicTuple t).mulVec ((printedParabolicTuple t).mulVec v) = v
          rw [Matrix.mulVec_mulVec, hsq, Matrix.one_mulVec]
        right_inv := fun v ↦ by
          change (printedParabolicTuple t).mulVec ((printedParabolicTuple t).mulVec v) = v
          rw [Matrix.mulVec_mulVec, hsq, Matrix.one_mulVec]
        map_add' := fun v w ↦ Matrix.mulVec_add _ v w }, fun _ _ ↦ rfl⟩
  let val (i : I) (t : Fin 20) : Aff :=
    ⟨Multiplicative.ofAdd
      (pc_c printedParabolicTuple (parabolicParameters (printedParabolicLambda i)) t),
      Multiplicative.ofAdd (τ t)⟩
  -- each affine value is an involution
  have hinv (i : I) (t : Fin 20) : val i t * val i t = 1 := by
    apply SemidirectProduct.ext
    · apply Multiplicative.toAdd.injective
      change pc_c printedParabolicTuple (parabolicParameters (printedParabolicLambda i)) t +
          τ t (pc_c printedParabolicTuple (parabolicParameters (printedParabolicLambda i)) t) =
        0
      rw [hτ, pc_c, Matrix.mulVec_mulVec, ← Matrix.add_mulVec, mul_sub, mul_one, hsq,
        sub_add_sub_cancel, sub_self, Matrix.zero_mulVec]
    · apply Multiplicative.toAdd.injective
      refine AddEquiv.ext fun v ↦ ?_
      change τ t (τ t v) = v
      rw [hτ, hτ, Matrix.mulVec_mulVec, hsq, Matrix.one_mulVec]
  -- the partial products in the forward order
  have hprefix (i : I) : ∀ k (hk : k ≤ 20),
      Multiplicative.toAdd ((List.ofFn (val i)).take k).prod.left =
          pc_Fn printedParabolicTuple (parabolicParameters (printedParabolicLambda i)) k ∧
        ∀ v, (Multiplicative.toAdd ((List.ofFn (val i)).take k).prod.right) v =
          ((List.ofFn printedParabolicTuple).take k).prod.mulVec v := by
    intro k
    induction k with
    | zero =>
      intro _
      simp only [List.take_zero, List.prod_nil, pc_Fn_zero]
      exact ⟨rfl, fun v ↦ (Matrix.one_mulVec v).symm⟩
    | succ k ih =>
      intro hk
      obtain ⟨hl, hr⟩ := ih (by omega)
      rw [ofFn_take_succ _ k hk, ofFn_take_succ _ k hk, List.prod_append, List.prod_append,
        List.prod_singleton, List.prod_singleton]
      refine ⟨?_, fun v ↦ ?_⟩
      · rw [show k + 1 = ((⟨k, hk⟩ : Fin 20) : ℕ) + 1 from rfl, pc_Fn_succ, ← hl,
          pc_Q_eq_take, ← hr]
        rfl
      · change (Multiplicative.toAdd ((List.ofFn (val i)).take k).prod.right + τ ⟨k, hk⟩) v = _
        rw [AddAut.add_apply, hτ, hr, Matrix.mulVec_mulVec]
  have hforward (i : I) : (List.ofFn (val i)).prod = 1 := by
    obtain ⟨hl, hr⟩ := hprefix i 20 le_rfl
    rw [List.take_of_length_le (by rw [List.length_ofFn])] at hl hr
    rw [List.take_of_length_le (by rw [List.length_ofFn]), printedParabolicTuple_product] at hr
    apply SemidirectProduct.ext
    · apply Multiplicative.toAdd.injective
      rw [hl, pc_Fn_r]
      exact LinearMap.mem_ker.mp (printedParabolicParameters_mem i)
    · apply Multiplicative.toAdd.injective
      refine AddEquiv.ext fun v ↦ ?_
      exact (hr v).trans (Matrix.one_mulVec v)
  have hrel (i : I) : (List.ofFn fun j ↦ val i j.rev).prod = 1 := by
    rw [ofFn_rev_eq_reverse, List.prod_reverse_noncomm, List.map_ofFn]
    have hself : (fun x : Aff ↦ x⁻¹) ∘ val i = val i :=
      funext fun t ↦ inv_eq_of_mul_eq_one_right (hinv i t)
    rw [hself, hforward, inv_one]
  -- the sphere presentation of the fibre group, with the powered Appendix classes
  obtain ⟨y, γ, -, hu, -, hR⟩ := MarkedCoverSlitPresentation.exists_reference
  obtain ⟨hy, hsrc⟩ := MarkedFullBaseTransportedSlits.appendix_source_classes_compare y
    (fun j ↦ γ j.rev) (by simpa only [Fin.rev_rev] using hR)
  obtain ⟨g, hg⟩ := peripheral_pi1_equivOfEq
    MarkedFullBaseTransportedSlits.poweredReferencePuncturedChart y _ hy
  have hsym (t : Fin 20) : g.symm (poweredAppendixClasses t) = γ t.rev :=
    g.symm_apply_eq.mpr ((DFunLike.congr_fun hg (γ t.rev)).trans (hsrc t)).symm
  choose φ hφ using fun i ↦ (hu Aff (fun j ↦ val i j.rev) (hrel i)).exists
  have hright : (List.ofFn fun j : Fin 20 ↦ Multiplicative.ofAdd (τ j.rev)).prod = 1 := by
    have h := congrArg SemidirectProduct.rightHom (hrel (Sum.inl 0))
    rwa [map_list_prod, List.map_ofFn, map_one] at h
  have hρ (i : I) :
      SemidirectProduct.rightHom.comp (φ i) =
        SemidirectProduct.rightHom.comp (φ (Sum.inl 0)) :=
    (hu _ _ hright).unique (fun j ↦ by rw [MonoidHom.comp_apply, hφ]; rfl)
      (fun j ↦ by rw [MonoidHom.comp_apply, hφ]; rfl)
  refine ⟨(SemidirectProduct.rightHom.comp (φ (Sum.inl 0))).comp g.symm.toMonoidHom,
    fun i a ↦ Multiplicative.toAdd (φ i (g.symm a)).left, fun i a b ↦ ?_, fun t v ↦ ?_,
    fun i t ↦ ?_⟩
  · have hRi : (φ i (g.symm a)).right = (φ (Sum.inl 0) (g.symm a)).right :=
      DFunLike.congr_fun (hρ i) (g.symm a)
    change Multiplicative.toAdd (φ i (g.symm (a * b))).left = _
    rw [map_mul, map_mul, SemidirectProduct.mul_left, toAdd_mul]
    change _ + (Multiplicative.toAdd (φ i (g.symm a)).right) _ = _
    rw [hRi]
    rfl
  · change (Multiplicative.toAdd (φ (Sum.inl 0) (g.symm (poweredAppendixClasses t))).right) v = _
    rw [hsym, hφ, Fin.rev_rev]
    exact hτ t v
  · change Multiplicative.toAdd (φ i (g.symm (poweredAppendixClasses t))).left = _
    rw [hsym, hφ, Fin.rev_rev]
    rfl

local notation "P" => (markedPrintedGeometricPrymFamily.toPrymFamily.fiber printedCoverBase)

local notation "C₀" => markedPrintedCover printedCoverBase
local notation "T" => printedCoverParabolicTuple printedCoverBase

set_option maxHeartbeats 400000 in
private theorem reference_word (γ : Π) :
    ∃ w : AppendixClosedLiftWord.Word,
      AppendixClosedLiftWord.wordClass w = MarkedReferenceAppendixCells.referenceClassEquiv γ := by
  let E := MarkedReferenceAppendixCells.referenceClassEquiv
  have hγ : γ ∈ Subgroup.closure (Set.range poweredAppendixClasses) := by
    rw [MarkedFullBaseReferenceMonodromy.reference_powered_appendix_generates]
    exact Subgroup.mem_top γ
  induction hγ using Subgroup.closure_induction_left with
  | one =>
    exact ⟨[], (map_one E).symm⟩
  | mul_left a ha b _ ih =>
    obtain ⟨i, rfl⟩ := ha
    obtain ⟨w, hw⟩ := ih
    refine ⟨w ++ [(i, false)], ?_⟩
    have hslot : E (poweredAppendixClasses i) = appendixBaseClasses i := rfl
    rw [map_mul, hslot, ← hw]
    simp only [AppendixClosedLiftWord.wordClass, BasedCoverSignedWords.eval, List.reverse_append,
      List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append, List.map_cons,
      List.prod_cons, Bool.false_eq_true, ↓reduceIte]
  | inv_mul_cancel a ha b _ ih =>
    obtain ⟨i, rfl⟩ := ha
    obtain ⟨w, hw⟩ := ih
    refine ⟨w ++ [(i, true)], ?_⟩
    have hslot : E (poweredAppendixClasses i) = appendixBaseClasses i := rfl
    rw [map_mul, map_inv, hslot, ← hw]
    simp only [AppendixClosedLiftWord.wordClass, BasedCoverSignedWords.eval, List.reverse_append,
      List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append, List.map_cons,
      List.prod_cons, ↓reduceIte]

set_option maxHeartbeats 400000 in
private theorem coordinate_word_character
    (A : AppendixCells) (hv : Function.Injective A.cells.vert)
    (he : hg8_Cells (Subtype.val ⁻¹' hg8_skel0 A.cells : Set (hg8_skel1 A.cells))
      hg8_Iends (hg8_edge1 A.cells))
    (ht : hg8_Cells (hg8_skel1 A.cells) hg8_bd A.cells.tri)
    (x : WithJ (HQ (P).X 1) ⟨(P).W.J, (P).W.J_sq⟩) (p : pc_Z printedParabolicTuple)
    (hp : A.coordinatesOf hv he ht x =
      printedParabolicBasis.equivFun (Submodule.Quotient.mk p))
    (p' : pc_Z T) (hp' : parabolicTupleEqEquiv printedCoverParabolicTuple_base
      (Submodule.Quotient.mk p') = Submodule.Quotient.mk p)
    (z : hg2_H1 ℤ (C₀).root) :
    printedRootCharacter (C₀).root
      (printedTupleCellularEquiv printedCoverBase (C₀).root
        (markedPrintedCover_root_eq printedCoverBase) (Submodule.Quotient.mk p')) z =
      (printedCurveFactor C₀).cellularKCharacters C₀ A.cells hv he ht x z := by
  let geometric := printedFactorCellularEquiv C₀
    (markedPrintedGeometricPrymFamily.nielsen printedCoverBase) A.cells hv he ht A.deck
  let cellular := printedTupleCellularEquiv printedCoverBase (C₀).root
    (markedPrintedCover_root_eq printedCoverBase)
  have hcoord : geometric x = cellular (Submodule.Quotient.mk p') := by
    change printedParabolicBasis.equivFun (parabolicTupleEqEquiv printedCoverParabolicTuple_base
      (cellular.symm (geometric x))) = _ at hp
    have h := printedParabolicBasis.equivFun.injective hp
    rw [← hp'] at h
    have hpreimage : cellular.symm (geometric x) = Submodule.Quotient.mk p' :=
      (parabolicTupleEqEquiv printedCoverParabolicTuple_base).injective h
    calc
      geometric x = cellular (cellular.symm (geometric x)) :=
        (cellular.apply_symm_apply (geometric x)).symm
      _ = cellular (Submodule.Quotient.mk p') := congrArg cellular hpreimage
  have hchar := congrArg (fun f ↦ f z)
    (printedFactorCellularEquiv_character C₀
      (markedPrintedGeometricPrymFamily.nielsen printedCoverBase) A.cells hv he ht A.deck x)
  change printedRootCharacter (C₀).root (geometric x) z = _ at hchar
  rw [hcoord] at hchar
  exact hchar

set_option maxHeartbeats 400000 in
private theorem reference_word_shapiro
    (A : AppendixCells) (w : AppendixClosedLiftWord.Word) (γ : Π)
    (hw : AppendixClosedLiftWord.wordClass w = MarkedReferenceAppendixCells.referenceClassEquiv γ)
    (hfix : (C₀).puncturedMap_isQuotientCoveringMap.fundamentalGroupToMulOpposite
      A.sheet (AppendixClosedLiftWord.wordClass w) = 1)
    (p : pc_Z printedParabolicTuple) (p' : pc_Z T) (hvalues : p'.val = p.val)
    (ρ : Π →* Multiplicative (AddAut V)) (u : Π → V)
    (hu : (∀ a b, u (a * b) = u a + (ρ a).toAdd (u b)) ∧
      (∀ t v, (ρ (poweredAppendixClasses t)).toAdd v = (printedParabolicTuple t).mulVec v) ∧
      (∀ t, u (poweredAppendixClasses t) = pc_c printedParabolicTuple p.val t))
    (q : LinearMap.ker (hg2_bd1 ℤ (C₀).root)) (hq : q.val = AppendixClosedLiftWord.edgeChain 1 w) :
    printedRootCharacter (C₀).root
      (printedTupleCellularEquiv printedCoverBase (C₀).root
        (markedPrintedCover_root_eq printedCoverBase) (Submodule.Quotient.mk p'))
        (Submodule.Quotient.mk q) = -printedRootFunctional (u γ) := by
  let f := MarkedReferenceAppendixCells.referenceClassEquiv.symm.toMonoidHom
  have hf (c : Π) : f (MarkedReferenceAppendixCells.referenceClassEquiv c) = c :=
    MarkedReferenceAppendixCells.referenceClassEquiv.symm_apply_apply c
  have hclass (i : Fin 20) : f (appendixBaseClasses i) = poweredAppendixClasses i :=
    hf _
  have hρ₀ (i : Fin 20) (v : V) :
      ((ρ.comp f) (appendixBaseClasses i)).toAdd v = (T i).mulVec v := by
    change (ρ (f (appendixBaseClasses i))).toAdd v = (T i).mulVec v
    rw [hclass, printedCoverParabolicTuple_base]
    exact hu.2.1 i v
  have hp₀ (i : Fin 20) : (u ∘ f) (appendixBaseClasses i) = pc_c T p'.val i := by
    change u (f (appendixBaseClasses i)) = pc_c T p'.val i
    rw [hclass, hvalues]
    exact (hu.2.2 i).trans (congrArg (fun M ↦ pc_c M p.val i)
      printedCoverParabolicTuple_base.symm)
  have hshapiro := AppendixWordShapiro.appendix_closed_word_shapiro A w hfix p' (ρ.comp f) (u ∘ f)
    (fun a b ↦ by
      simpa only [Function.comp_apply, map_mul, MonoidHom.comp_apply] using hu.1 (f a) (f b))
    hρ₀ hp₀ q hq
  have hread : (u ∘ f) (AppendixClosedLiftWord.wordClass w) = u γ :=
    (congrArg (u ∘ f) hw).trans (congrArg u (hf γ))
  rwa [hread] at hshapiro

#print axioms marked_reference_appendix_cocycles_aux
#print axioms reference_word
#print axioms coordinate_word_character
#print axioms reference_word_shapiro

end HodgeLean.Foundations.Program.G34Native.MarkedReferenceBraidReadout
