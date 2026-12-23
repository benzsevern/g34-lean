module

public import HodgeLean.Adapters.NormalConeB3Defs
public import Mathlib.AlgebraicGeometry.Fiber
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.FieldTheory.AlgebraicClosure
import HodgeLean.Foundations.Library.Algebra.FieldDimension
import HodgeLean.Foundations.Library.Hilbert.HilbertClosedEmbeddingProofs
import HodgeLean.Foundations.Motives.CorrespondenceFiniteRank
import HodgeLean.Foundations.Motives.CorrespondenceNormalConePort.NormalConeB4bImage
import HodgeConjecture.Lemmas.RingTheory.TranscendenceDegreeKrullDimension
import Mathlib.RingTheory.KrullDimension.NonZeroDivisors

/-! # Coheight of flat closed families from geometric generic fibre dimensions -/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits Topology HodgeLean.Adapters

namespace HodgeLean.Foundations.Library.Hilbert.FlatGenericFibreCoheight

private theorem strictMono_of_embedding {X Y : Scheme.{0}} (f : X ⟶ Y) (hf : IsEmbedding f) :
    StrictMono (fun x : X ↦ f x) := by
  intro a b hab
  exact lt_of_le_not_ge (Scheme.le_iff_specializes.mpr
    ((Scheme.le_iff_specializes.mp hab.le).map f.continuous)) fun h ↦
      hab.not_ge (Scheme.le_iff_specializes.mpr
        (hf.isInducing.specializes_iff.mp (Scheme.le_iff_specializes.mp h)))

private theorem krullDim_le_of_componentDimensions {X : Scheme.{0}} {e : ℕ}
    (h : ∀ C : irreducibleComponents X, topologicalKrullDim C.val ≤ (e : WithBot ℕ∞)) :
    Order.krullDim X ≤ e := by
  refine sSup_le ?_
  rintro _ ⟨l, rfl⟩
  obtain ⟨C, hC, hsub⟩ := exists_mem_irreducibleComponents_subset_of_isIrreducible
    (closure ({l.last} : Set X)) isIrreducible_singleton.closure
  have : QuasiSober C := (isClosed_of_mem_irreducibleComponents C hC).isClosedEmbedding_subtypeVal.quasiSober
  let lift (i : Fin (l.length + 1)) : C := ⟨l i, hsub (specializes_iff_mem_closure.mp
    (Scheme.le_iff_specializes.mp (l.monotone (Fin.le_last i))))⟩
  let lC : LTSeries C :=
    { length := l.length
      toFun := lift
      step := fun i ↦ l.step i }
  have hdim := Order.LTSeries.length_le_krullDim lC
  let E := irreducibleSetEquivPoints (α := C)
  let E' : TopologicalSpace.IrreducibleCloseds C ≃o C :=
    { toEquiv := E.toEquiv
      map_rel_iff' := by
        intro a b
        change (E b : X) ⤳ (E a : X) ↔ a ≤ b
        exact (subtype_specializes_iff (E b) (E a)).symm.trans E.map_rel_iff }
  have horder : Order.krullDim C = topologicalKrullDim C :=
    (Order.krullDim_eq_of_orderIso E').symm
  exact hdim.trans (horder.trans_le (h ⟨C, hC⟩))

private theorem krullDim_le_of_flat_surjective {X Y : Scheme.{0}} (p : X ⟶ Y)
    [Flat p] [Surjective p] : Order.krullDim Y ≤ Order.krullDim X := by
  have hlift (l : LTSeries Y) (x : X) (hx : p x = l.head) : l.length ≤ Order.coheight x := by
    induction l using RelSeries.inductionOn generalizing x with
    | singleton _ => exact zero_le
    | cons l y hy ih =>
      have hsp : l.head ⤳ p x := Scheme.le_iff_specializes.mp (hx.symm ▸ hy.le)
      obtain ⟨x', hxx', hp⟩ := Flat.generalizingMap p hsp
      have hlt : x < x' := lt_of_le_not_ge (Scheme.le_iff_specializes.mpr hxx') fun he ↦ by
        have hback := (Scheme.le_iff_specializes.mp he).map p.continuous
        rw [hx, hp] at hback
        exact hy.not_ge (Scheme.le_iff_specializes.mpr hback)
      rw [RelSeries.cons_length, Nat.cast_add, Nat.cast_one]
      exact (add_le_add (ih x' hp) le_rfl).trans (Order.coheight_add_one_le hlt)
  refine sSup_le ?_
  rintro _ ⟨l, rfl⟩
  obtain ⟨x, hx⟩ := p.surjective l.head
  exact (WithBot.coe_le_coe.mpr (hlift l x hx)).trans (Order.coheight_le_krullDim x)

private theorem residueFibre_krullDim_le {X S : Scheme.{0}} (f : X ⟶ S) (s : S) (e : ℕ)
    (h : ∀ C : irreducibleComponents (pullback f
        (Spec.map (CommRingCat.ofHom (algebraMap (S.residueField s)
          (AlgebraicClosure (S.residueField s)))) ≫ S.fromSpecResidueField s) : Scheme.{0}),
      topologicalKrullDim C.val ≤ (e : WithBot ℕ∞)) :
    Order.krullDim (f.fiber s) ≤ e := by
  let K := AlgebraicClosure (S.residueField s)
  let a : Spec (.of K) ⟶ Spec (S.residueField s) := Spec.map (CommRingCat.ofHom
    (algebraMap (S.residueField s) (AlgebraicClosure (S.residueField s))))
  have : Flat a := Flat.SpecMap_iff.mpr (RingHom.flat_algebraMap_iff.mpr inferInstance)
  have : Surjective a := ⟨fun y ↦ ⟨IsLocalRing.closedPoint K, Subsingleton.elim _ y⟩⟩
  let p := pullback.fst (f.fiberToSpecResidueField s) a
  have : Flat p := inferInstanceAs (Flat (pullback.fst (f.fiberToSpecResidueField s) a))
  have : Surjective p := inferInstanceAs (Surjective (pullback.fst (f.fiberToSpecResidueField s) a))
  have H := (IsPullback.of_hasPullback (f.fiberToSpecResidueField s) a).paste_horiz
    (IsPullback.of_hasPullback f (S.fromSpecResidueField s))
  have hcomp := krullDim_le_of_componentDimensions h
  refine (krullDim_le_of_flat_surjective p).trans ?_
  rw [← Scheme.topologicalKrullDim_eq_orderKrullDim,
    H.isoPullback.hom.homeomorph.isHomeomorph.topologicalKrullDim_eq,
    Scheme.topologicalKrullDim_eq_orderKrullDim]
  exact hcomp

private theorem smooth_coheight_of_height_le {k : Type} [Field k] {Y : Scheme.{0}}
    (f : Y ⟶ Spec (.of k)) {r e : ℕ} [SmoothOfRelativeDimension r f]
    (x : Y) (hx : Order.height x ≤ e) : ((r - e : ℕ) : ℕ∞) ≤ Order.coheight x := by
  obtain ⟨U, hU, hxU, hf⟩ :=
    HodgeLean.Papers.YunG2.Draft.FieldDimension.SmoothOfRelativeDimension.exists_affine_isStandardSmoothOfRelativeDimension
      (d := r) f x
  let y : U.toScheme := ⟨x, hxU⟩
  let R := Γ(Y, U)
  let : Algebra k R := overSpecAlgebra (Over.mk f) U
  let P := hU.primeIdealOf y
  let : P.asIdeal.IsPrime := P.isPrime
  have hs := HodgeLean.Papers.YunG2.Draft.FieldDimension.algebraMap_isStandardSmoothOfRelativeDimension
    (Over.mk f) hf
  obtain ⟨g, hgC, hg⟩ := hs.exists_etale_mvPolynomial
  let A := MvPolynomial (Fin r) k
  let : Algebra A R := g.toAlgebra
  let : IsScalarTower k A R := IsScalarTower.of_algebraMap_eq' hgC.symm
  let : Algebra.Etale A R := RingHom.etale_algebraMap.mp hg
  let : Algebra.FiniteType k R := Algebra.FiniteType.trans (R := k) (S := A)
    (A := R) inferInstance inferInstance
  have hsum : (P.asIdeal.height : WithBot ℕ∞) + ringKrullDim (R ⧸ P.asIdeal) = r := by
    rw [Algebra.QuasiFinite.height_eq_height_under (R := A),
      Algebra.QuasiFinite.ringKrullDim_quotient_eq (k := k) (R := A)]
    exact PolynomialCatenary.MvPolynomial.height_add_ringKrullDim_quotient_eq_fin _
  have hquot : ringKrullDim (R ⧸ P.asIdeal) = (Order.coheight P : WithBot ℕ∞) := by
    rw [ringKrullDim_quotient, Order.coheight_eq_krullDim_Ici]
    rfl
  have hP : Order.coheight P ≤ e := by
    let E := (specOrderIsoPrimeSpectrum R).symm
    have hE := Order.height_orderIso E (OrderDual.toDual P)
    change Order.height (hU.isoSpec.hom y) = Order.coheight P at hE
    have hY := Order.height_le_height_apply_of_strictMono (fun z : Spec R ↦ hU.fromSpec z)
      (strictMono_of_embedding hU.fromSpec hU.fromSpec.isOpenEmbedding.isEmbedding) (hU.isoSpec.hom y)
    change Order.height (hU.isoSpec.hom y) ≤ Order.height (hU.fromSpec (hU.primeIdealOf y)) at hY
    rw [hU.fromSpec_primeIdealOf] at hY
    exact hE ▸ hY.trans hx
  have hpheight : P.asIdeal.height = Order.coheight x :=
    (hU.primeIdealOf_height_eq_coheight y).trans (coheight_eq_of_isOpenImmersion (x := y) U.ι).symm
  rw [hquot, hpheight, ← WithBot.coe_add] at hsum
  have hn : Order.coheight x + Order.coheight P = (r : ℕ∞) := WithBot.coe_inj.mp hsum
  rw [ENat.natCast_sub, tsub_le_iff_right, ← hn]
  exact add_le_add le_rfl hP

/-- Component generic points of a flat closed family map to component generic points of its
base. A bound on the dimension of every component of the geometric generic fibres gives the
corresponding lower coheight bound on the support of the total image cycle.
Source: Stacks Project (2026 online edition), Lemma 29.8.7 (Tag 01RM), §33.20 (Tag 06LF),
and §29.35 (Tag 01V4), checked against source. Use: G34 v1.5, Lemma 6.1 (`lem:locus`),
TeX lines 357 and 359, checked against source. -/
theorem imageCycle_coheight_of_geometricGenericFibre {X Y S : Scheme.{0}}
    (i : X ⟶ Y) (f : Y ⟶ S) [IsClosedImmersion i] [IsNoetherian Y] [Flat (i ≫ f)]
    (r e : ℕ) [SmoothOfRelativeDimension r f]
    (h : ∀ s ∈ genericPoints S, ∀ C : irreducibleComponents (pullback (i ≫ f)
        (Spec.map (CommRingCat.ofHom (algebraMap (S.residueField s)
          (AlgebraicClosure (S.residueField s)))) ≫ S.fromSpecResidueField s) : Scheme.{0}),
      topologicalKrullDim C.val ≤ (e : WithBot ℕ∞)) :
    (∀ x ∈ genericPoints X, (i ≫ f) x ∈ genericPoints S) ∧
      ∀ ξ ∈ (a3b3_imageCycle i inferInstance).support, ((r - e : ℕ) : ℕ∞) ≤ Order.coheight ξ := by
  have hgeneric := Motives.flat_image_mem_genericPoints (i ≫ f)
  refine ⟨hgeneric, fun ξ hξ ↦ ?_⟩
  obtain ⟨v, rfl⟩ := (a3b4b_imageCycle_support_of_isClosedImmersion i inferInstance ξ).mp
    (Set.mem_iUnion₂.mpr ⟨ξ, hξ, subset_closure rfl⟩)
  obtain ⟨C, hC, hsub⟩ := exists_mem_irreducibleComponents_subset_of_isIrreducible
    (closure ({v} : Set X)) isIrreducible_singleton.closure
  let x := hC.1.genericPoint
  have hx : x ∈ genericPoints X := by
    change closure ({x} : Set X) ∈ irreducibleComponents X
    rw [hC.1.closure_genericPoint (isClosed_of_mem_irreducibleComponents C hC)]
    exact hC
  have hxv : x ⤳ v := (hC.1.isGenericPoint_genericPoint
    (isClosed_of_mem_irreducibleComponents C hC)).specializes (hsub (subset_closure rfl))
  refine le_trans ?_ (Order.coheight_anti (Scheme.le_iff_specializes.mpr (hxv.map i.continuous)))
  let s := (i ≫ f) x
  let z := (i ≫ f).asFiber x
  let j := closedEmbeddingBaseChange (i ≫ f) f i rfl (S.fromSpecResidueField s)
  have : IsClosedImmersion j := HilbertClosedEmbeddingProofs.closedEmbeddingBaseChange_isClosedImmersion
    (i ≫ f) f i rfl (S.fromSpecResidueField s)
  have hj : f.fiberι s (j z) = i x := by
    change (j ≫ f.fiberι s) z = i x
    rw [show j ≫ f.fiberι s = (i ≫ f).fiberι s ≫ i from
      HilbertClosedEmbeddingProofs.closedEmbeddingBaseChange_fst _ _ _ _ _]
    exact congrArg (fun w : X ↦ i w) ((i ≫ f).fiberι_asFiber x)
  have hjdim : Order.height (j z) ≤ e := by
    have hheight : Order.height z = Order.height (j z) := by
      apply Order.height_eq_of_strictMono (fun w ↦ j w)
        (strictMono_of_embedding j j.isClosedEmbedding.isEmbedding)
      intro w q hq
      have hmem : q ∈ Set.range j := j.isClosedEmbedding.isClosed_range.stableUnderSpecialization
        (Scheme.le_iff_specializes.mp hq.le) ⟨w, rfl⟩
      obtain ⟨w', rfl⟩ := hmem
      refine ⟨w', lt_of_le_not_ge ?_ ?_, rfl⟩
      · exact Scheme.le_iff_specializes.mpr (j.isClosedEmbedding.isInducing.specializes_iff.mp
          (Scheme.le_iff_specializes.mp hq.le))
      · intro hback
        exact hq.not_ge (Scheme.le_iff_specializes.mpr
          ((Scheme.le_iff_specializes.mp hback).map j.continuous))
    rw [← hheight]
    exact WithBot.coe_le_coe.mp ((Order.height_le_krullDim z).trans
      (residueFibre_krullDim_le (i ≫ f) s e (h s (hgeneric x hx))))
  rw [← hj]
  have hSmooth : SmoothOfRelativeDimension r (f.fiberToSpecResidueField s) :=
    inferInstanceAs (SmoothOfRelativeDimension r (pullback.snd f (S.fromSpecResidueField s)))
  have hb := @smooth_coheight_of_height_le (S.residueField s) inferInstance (f.fiber s)
    (f.fiberToSpecResidueField s) r e hSmooth (j z) hjdim
  exact hb.trans (Order.coheight_le_coheight_apply_of_strictMono (fun w ↦ f.fiberι s w)
      (strictMono_of_embedding (f.fiberι s) (f.fiberι s).isEmbedding) (j z))

#print axioms imageCycle_coheight_of_geometricGenericFibre

end HodgeLean.Foundations.Library.Hilbert.FlatGenericFibreCoheight
