module

public import HodgeLean.Foundations.Program.G34Native.Assembly.G34PaperHmwcDefs
public import HodgeLean.Foundations.Library.Hilbert.ProjectivePrimeHilbertFamilyDefs
import HodgeLean.Foundations.Library.Hilbert.HilbertFibreCycle
import HodgeLean.Foundations.ChowCorrespondenceGraph
import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_Scheme_Modules_nonempty_pullback_tensorPow_iso

/-! # The degree and polarization of the reduced prime test subscheme

Implication from the smooth eightfold Hilbert model to the degree-four
projective presentation of its reduced Weil-codimension prime closures.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open HodgeLean.Adapters HodgeLean.Foundations.Program HodgeLean.Foundations.Library.Hilbert
open HodgeLean.Papers HodgeLean.RealDefs HodgeLean.Foundations
open NeronModelInfra GoodReductionJacobian

namespace HodgeLean.Foundations.Program.G34Native.G34PaperHmwc
namespace G34PaperHmwcPrimeFibre

local notation "B" => wtr_Domain 4
local notation "F" => boundary_g34_universalFamily
local notation "CSpec" => Spec (CommRingCat.of ℂ)

variable {M : Over CSpec} {A : RelativeAbelianScheme M.left} {q : B → ComplexPoint M}
  {fibreIso : ∀ m, (b1_complexFiber A (q m)).total ≅ ((F).univ m).X}

/-- The reduced closure on the moduli fibre identified with the marked Weil-codimension point.
Source: G34 v1.5, §6, proof of Lemma 6.1 (checked against source). -/
def primeIdeal (m : B) (x : ((F).univ m).X.left) :
    (pullback A.total.hom (q m).left).IdealSheafData :=
  ccm3_primeIdeal _ ((fibreIso m).inv.left x)

/-- The twists of the Hilbert representative come from the polarization of the Hilbert model.
Source: G34 v1.5, §6, proof of Lemma 6.1 (checked against source). -/
abbrev polarizationTwists (H : HilbertModel M A q fibreIso) (d : ℕ) : A.total.left.Modules := by
  letI := H.finiteType
  letI := H.quasiCompact
  letI := H.separated
  exact (Scheme.Modules.pullback H.spaces.polarization).obj
    (projectiveDegreeTwist H.spaces.polarizationDim d)

private theorem fibre_embedding {X : Scheme.{0}} (f : X ⟶ M.left) (n : ℕ)
    (pol : X ⟶ (degreeProjectiveSpace n).left)
    (hpol : f ≫ M.hom = pol ≫ (degreeProjectiveSpace n).hom)
    [IsClosedImmersion (pullback.lift f pol hpol)] (t : ComplexPoint M) :
    IsClosedImmersion (pullback.fst f t.left ≫ pol) ∧
      (pullback.fst f t.left ≫ pol) ≫ (degreeProjectiveSpace n).hom = pullback.snd f t.left := by
  let π := (degreeProjectiveSpace n).hom
  let e := pullback.lift f pol hpol
  let g := pullback.fst M.hom π
  have ht : t.left ≫ M.hom = 𝟙 CSpec := Over.w t
  have hw : (π ≫ t.left) ≫ M.hom = 𝟙 _ ≫ π := by
    rw [Category.assoc, ht, Category.comp_id, Category.id_comp]
  let b := pullback.lift (π ≫ t.left) (𝟙 _) hw
  have hb : IsPullback b π g t.left := by
    have outer : IsPullback (b ≫ pullback.snd M.hom π) π π (t.left ≫ M.hom) := by
      rw [pullback.lift_snd, ht]
      exact IsPullback.of_horiz_isIso ⟨(Category.id_comp π).trans (Category.comp_id π).symm⟩
    exact IsPullback.of_right outer (pullback.lift_fst _ _ _) (IsPullback.of_hasPullback M.hom π).flip
  let j := pullback.fst f t.left ≫ pol
  have hbase : j ≫ π = pullback.snd f t.left := by
    change (pullback.fst f t.left ≫ pol) ≫ π = _
    calc
      _ = pullback.fst f t.left ≫ (f ≫ M.hom) :=
        (Category.assoc _ _ _).trans (congrArg (pullback.fst f t.left ≫ ·) hpol.symm)
      _ = pullback.snd f t.left ≫ (t.left ≫ M.hom) := pullback.condition_assoc _
      _ = _ := (congrArg (pullback.snd f t.left ≫ ·) ht).trans (Category.comp_id _)
  have hcomm : j ≫ b = pullback.fst f t.left ≫ e := by
    apply pullback.hom_ext
    · change (j ≫ b) ≫ g = (pullback.fst f t.left ≫ e) ≫ g
      simp only [Category.assoc]
      rw [show b ≫ g = π ≫ t.left from pullback.lift_fst _ _ _,
        show e ≫ g = f from pullback.lift_fst _ _ _,
        ← Category.assoc j π, hbase, pullback.condition]
    · change (j ≫ b) ≫ pullback.snd M.hom π =
        (pullback.fst f t.left ≫ e) ≫ pullback.snd M.hom π
      calc
        _ = j ≫ (𝟙 _) := (Category.assoc _ _ _).trans (congrArg (j ≫ ·) (pullback.lift_snd _ _ _))
        _ = j := Category.comp_id _
        _ = _ := ((Category.assoc _ _ _).trans
          (congrArg (pullback.fst f t.left ≫ ·) (pullback.lift_snd _ _ _))).symm
  have outer : IsPullback (j ≫ π) (pullback.fst f t.left) t.left (e ≫ g) := by
    rw [hbase, pullback.lift_fst]
    exact (IsPullback.of_hasPullback f t.left).flip
  exact ⟨MorphismProperty.of_isPullback (P := @IsClosedImmersion)
    (IsPullback.of_right outer hcomm hb.flip).flip inferInstance, hbase⟩

/-- The polarizing twists on the reduced prime test subscheme come from the closed
fibre embedding given by the Hilbert model.
Source: G34 v1.5, §6, proof of Lemma 6.1 (checked against source). -/
theorem primeIdeal_twistsAmple (H : HilbertModel M A q fibreIso)
    (m : B) (x : ((F).univ m).X.left) :
    FibreTwistsAmple A.total.hom (q m).left (primeIdeal (fibreIso := fibreIso) m x)
      (polarizationTwists H) := by
  letI := H.finiteType
  letI := H.quasiCompact
  letI := H.separated
  let J := primeIdeal (fibreIso := fibreIso) m x
  let n := H.spaces.polarizationDim
  let pol := H.spaces.polarization
  let qJ := J.subschemeι ≫ pullback.fst A.total.hom (q m).left
  let j := qJ ≫ pol
  let L := ProjSpace.twistingSheaf ℂ n
  haveI := H.spaces.projectiveEmbedding
  obtain ⟨hclosed, hover⟩ :=
    fibre_embedding A.total.hom n pol H.spaces.polarizationOverBase (q m)
  letI := hclosed
  haveI : IsClosedImmersion j := by
    change IsClosedImmersion ((J.subschemeι ≫ pullback.fst A.total.hom (q m).left) ≫ pol)
    rw [Category.assoc]
    infer_instance
  have hj : j ≫ (degreeProjectiveSpace n).hom = J.subschemeι ≫ pullback.snd A.total.hom (q m).left := by
    change ((J.subschemeι ≫ pullback.fst A.total.hom (q m).left) ≫ pol) ≫
      (degreeProjectiveSpace n).hom = _
    calc
      _ = J.subschemeι ≫ ((pullback.fst A.total.hom (q m).left ≫ pol) ≫
          (degreeProjectiveSpace n).hom) := by simp only [Category.assoc]
      _ = _ := congrArg (J.subschemeι ≫ ·) hover
  refine ⟨(Scheme.Modules.pullback j).obj L, (ProjSpace.isInvertible_twistingSheaf ℂ n).pullback j,
    fun d ↦ ?_, 1, n, j, Nat.zero_lt_one, ‹IsClosedImmersion j›, hj, ?_⟩
  · obtain ⟨e⟩ := Scheme.Modules.nonempty_pullback_tensorPow_iso j L d
    exact ⟨(Scheme.Modules.pullbackComp qJ pol).app (projectiveDegreeTwist n d) ≪≫ e⟩
  · exact ⟨(Scheme.Modules.pullbackComp qJ pol).app (projectiveDegreeTwist n 1)⟩

/-- The reduced prime test subscheme has dimension four at Weil codimension four.
Source: G34 v1.5, Theorem A and §6, Lemma 6.1 (checked against source). -/
theorem primeIdeal_dimension (H : HilbertModel M A q fibreIso) (m : B)
    (x : ((F).univ m).X.left) (hx : Order.coheight x = f1_weilDegree ((F).univ m)) :
    topologicalKrullDim (primeIdeal (fibreIso := fibreIso) m x).subscheme = 4 := by
  letI := H.finiteType
  letI := H.quasiCompact
  letI := H.separated
  let X : Scheme.{0} := pullback A.total.hom (q m).left
  let s := pullback.snd A.total.hom (q m).left
  let n := H.spaces.polarizationDim
  let pol := H.spaces.polarization
  let j := pullback.fst A.total.hom (q m).left ≫ pol
  let y : X := (fibreIso m).inv.left x
  let J := primeIdeal (fibreIso := fibreIso) m x
  haveI : SmoothOfRelativeDimension 8 s :=
    MorphismProperty.of_isPullback (P := @SmoothOfRelativeDimension 8)
      (IsPullback.of_hasPullback A.total.hom (q m).left) H.fibreDimension
  haveI := H.spaces.projectiveEmbedding
  haveI : IsClosedImmersion j :=
    (fibre_embedding A.total.hom _ pol H.spaces.polarizationOverBase (q m)).1
  have hy : Order.coheight y = 4 :=
    (coheight_eq_of_isOpenImmersion (x := x) (fibreIso m).inv.left).trans
      (hx.trans (congrArg (fun k : ℕ ↦ (k : ℕ∞)) (G34PDBridge.weilDegree_eq m)))
  have hJ : Set.range J.subschemeι = closure ({y} : Set X) := by
    rw [J.range_subschemeι]
    change ((ccm3_primeIdeal X y).support : Set X) = _
    rw [ccm3_primeIdeal, Scheme.IdealSheafData.coe_support_vanishingIdeal]
    rfl
  have hr : Set.range (J.subschemeι ≫ j) = closure ({j y} : Set (degreeProjectiveSpace n).left) := by
    change Set.range (j ∘ J.subschemeι) = _
    rw [Set.range_comp, hJ, ← j.isClosedEmbedding.closure_image_eq, Set.image_singleton]
  let e := (J.subschemeι ≫ j).isClosedEmbedding.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hr)
  exact (IsHomeomorph.topologicalKrullDim_eq e e.isHomeomorph).trans
    (projectivePoint_closure_dimension s 8 j y 4 hy (by decide))

#print axioms primeIdeal
#print axioms primeIdeal_twistsAmple
#print axioms primeIdeal_dimension

end G34PaperHmwcPrimeFibre
end HodgeLean.Foundations.Program.G34Native.G34PaperHmwc
