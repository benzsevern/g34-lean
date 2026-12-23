module

public import HodgeLean.Foundations.Program.G34Native.Assembly.G34PaperHmwcDefs
public import HodgeLean.Foundations.Library.Families.WeilAnalyticGeneratorDefs

/-! # Descent of the joint marked comparison to the ordinary glued family

The transport above the classifying map has to use the same fibre identifications as the
prescribed zero, full level, cubic line and order action. The route (ii) descent identifies
the comparison on the ordinary glued family with the comparison from this transport.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NeronModelInfra GoodReductionJacobian
open HodgeLean.Papers HodgeLean.RealDefs HodgeLean.Foundations.Program
open HodgeLean.Foundations HodgeLean.Foundations.Library.Families.WeilAnalyticGenerator

namespace HodgeLean.Foundations.Program.G34Native.G34PaperHmwc

local notation "B" => wtr_Domain 4
local notation "F" => boundary_g34_universalFamily
local notation "CSpec" => Spec (CommRingCat.of ℂ)
local notation "origin" => (Subtype.mk 0 (wtr_zero_mem 4) : B)

open G34PaperModuliA2W

open BoundaryPeriodTorus in
/-- The prescribed framed fibres before installing the order action. These fields retain
the point and cubic comparisons used by the `MarkedFibres` interface.
Source: G34 v1.5, §2.1 (subsec:moduli, TeX lines 149–150, checked against source);
Birkenhake–Lange, 2nd ed. (2004), Th. 8.3.2. -/
structure PrescribedFramedFibres (n : ℕ) where
  obj : B → FramedPolarisedAbelianScheme 8 g34N n ℂ
  adapted : ∀ m, (obj m).IsThetaAdapted g34Delta g34FrameIndex
  objIso : ∀ m, Over.mk (obj m).f ≅ ((F).univ m).X
  zero : ∀ m, ((obj m).L.one (𝟙 CSpec)).1 ≫ (objIso m).hom.left =
    (theta m (QuotientAddGroup.mk ((filtration m).mkQ (graphQuotientLift 0)))).left
  level : ∀ m (i : Fin (2 * 8)),
    let v := (n : ℂ)⁻¹ • graphPeriodShift m
      (Pi.basisFun ℤ ((Fin 4 ⊕ Fin 4) × Fin 2)
        (Fintype.equivOfCardEq (by decide) i))
    ((obj m).P i).1 ≫ (objIso m).hom.left =
      (theta m (QuotientAddGroup.mk ((filtration m).mkQ (graphQuotientLift v)))).left
  cubic : ∀ m,
    let c := graphCubeFrameAt m
    let j := (c.chart.2.2 ⟨m, c.center_mem⟩).choose
    Nonempty (((Scheme.Modules.pullback (objIso m).inv.left).obj (obj m).pol) ≅
      (Scheme.Modules.pullback (j ≫ (ProjSpace.projectiveSpaceIso ℂ c.n).hom)).obj
        (ProjSpace.twistingSheaf ℂ c.n))

/-- The theta type of these prescribed framed objects.
Source: G34 v1.5, §2.1 (subsec:moduli, TeX lines 149–150, checked against source);
`thetaTypeLocally_of_thetaAdapted_complex`. -/
theorem PrescribedFramedFibres.thetaType {n : ℕ} (D : PrescribedFramedFibres n) (m : B) :
    PolarisedAbelianScheme.ThetaTypeLocally g34Delta ℂ (D.obj m).toPolarisedAbelianScheme :=
  thetaTypeLocally_of_thetaAdapted_complex g34Delta g34Delta_prod g34FrameIndex
    (D.obj m) (D.adapted m)

/-- The analytic generators of the prescribed framed fibres, with the native comparison
on the algebraization of each individual analytic map.
Source: G34 v1.5, Definition 2.1 (def:weiltype, TeX lines 139–141) and §2.1 (subsec:moduli,
TeX lines 149–150), checked against source. -/
structure PrescribedAnalyticGenerators {n : ℕ} (D : PrescribedFramedFibres n) where
  map : ∀ m, ComplexPoint (Over.mk (D.obj m).f) → ComplexPoint (Over.mk (D.obj m).f)
  data : ∀ m, AnalyticGenerator 4 (D.obj m).toPolarisedAbelianScheme (map m)
  native : ∀ m (a : Over.mk (D.obj m).f ⟶ Over.mk (D.obj m).f), Point.map a = map m →
    CupProductOfNatural.sheafPullbackLinear
      (TopCat.ofHom (Point.continuousMap ((D.objIso m).inv ≫ a ≫ (D.objIso m).hom))) 1 =
      ((F).univ m).W.J

/-- One normalized trivialization with locally constant comparison in the prescribed marking.
Source: G34 v1.5, §6, Lemma 6.1 (lem:locus, TeX lines 352–362, checked against source);
the single-transport interface used by A2-W U2. -/
structure MarkedPullbackTransport (M : Over CSpec) (A : RelativeAbelianScheme M.left)
    (q : B → ComplexPoint M)
    (e : ∀ m, (b1_complexFiber A (q m)).total ≅ ((F).univ m).X) where
  fibre : ∀ m, ComplexPoint (b1_complexFiber A (q origin)).total ≃ₜ
    ComplexPoint (b1_complexFiber A (q m)).total
  total : B × ComplexPoint (b1_complexFiber A (q origin)).total ≃ₜ
    {x : B × ComplexPoint (Over.mk (A.total.hom ≫ M.hom)) //
      Point.map (G34PDBridge.totalProj M A) x.2 = q x.1}
  at_origin : fibre origin = Homeomorph.refl _
  on_fibre : ∀ m y, (total (m, y)).1 = (m, G34PDBridge.fibreIncl M A (q m) (fibre m y))
  locallyConstant : IsLocallyConstant (G34PaperModuliA2W.markedComparison M A q e fibre)

/-- The route (ii) transport above the ordinary classifying map of the given framed fibres.
Its fibre isomorphisms are forced by pullback and the canonical glued-family comparison.
Source: G34 v1.5, §2.1 (subsec:moduli, TeX lines 149–150) and §6 (thm:transfer, TeX line 371),
checked against source. -/
structure MarkedRouteCover (M : Over CSpec) (A : RelativeAbelianScheme M.left)
    (q : B → ComplexPoint M) (e : ∀ m, (b1_complexFiber A (q m)).total ≅ ((F).univ m).X) where
  base : Over CSpec
  forget : base ⟶ M
  point : B → ComplexPoint base
  point_eq : q = fun m ↦ point m ≫ forget
  transport : MarkedPullbackTransport base (b1_baseChange A forget.left) point
    (fun m ↦ pullbackClassifyingFibreIso forget A (q m) (point m) (congrFun point_eq m) (e m))

set_option maxHeartbeats 400000 in
/-- Descend one normalized marked transport to the exact ordinary comparison used by
`G34PaperHmwcProofs.exists_markedRoute_aux`.
Source: G34 v1.5, §2.1 (subsec:moduli, TeX lines 149–150) and §6 (thm:transfer, TeX line 371),
checked against source; HM-A2c and A2-W U2. -/
theorem ordinaryComparison_of_markedCover {M : Over CSpec} {A : RelativeAbelianScheme M.left}
    {q : B → ComplexPoint M} {e : ∀ m, (b1_complexFiber A (q m)).total ≅ ((F).univ m).X}
    (C : MarkedRouteCover M A q e) : G34PDBridge.G34HModFamilyFibreIso M A q e := by
  let e' := fun m ↦ pullbackClassifyingFibreIso C.forget A (q m) (C.point m)
    (congrFun C.point_eq m) (e m)
  let T := C.transport
  have hcover := G34HModFamilyIso.g34HModFamilyFibreIso_of_trivialization C.base
    (b1_baseChange A C.forget.left) C.point e' T.fibre T.total T.on_fibre
    (G34PaperModuliA2W.g34FibreIsoMarked_of_locallyConstant C.base
      (b1_baseChange A C.forget.left) C.point e' T.fibre T.at_origin T.locallyConstant)
  have hdesc := G34PDBridge.g34HModFamilyFibreIso_of_baseChange M C.base C.forget A C.point e' hcover
  have hpaste (m : B) : b1_complexFiber_baseChangeIso A C.forget (C.point m) ≪≫ e' m =
      eqToIso (congrArg (fun p : ComplexPoint M ↦ (b1_complexFiber A p).total)
        (congrFun C.point_eq m).symm) ≪≫ e m :=
    Iso.self_symm_id_assoc _ _
  refine G34HModForgetFrameCarrier.g34HModFamilyFibreIso_of_eq_point M A q
    (fun m ↦ C.point m ≫ C.forget) C.point_eq e ?_
  simpa only [hpaste] using hdesc

/-- The single geometric input before algebraizing the retained order action. The marked
transport uses the fibre comparisons of the same objects that carry the analytic generator.
Source: G34 v1.5, §2.1 (subsec:moduli, TeX lines 149–150) and §6
(thm:transfer, TeX line 371), checked against source. -/
structure MarkedAnalyticCover {n : ℕ} (hn : 3 ≤ n) (M : OrdinaryModel n) where
  framed : PrescribedFramedFibres n
  generators : PrescribedAnalyticGenerators framed
  cover : MarkedRouteCover (Over.mk M.πM) (M.family hn)
    (G34PDBridge.paperClassifyingMap M.pt framed.obj framed.thetaType)
    (G34HModForgetFrameCarrier.classifyingFibreIso (M.family hn) (M.testIso hn)
      framed.obj framed.thetaType framed.objIso)

set_option maxHeartbeats 400000 in
/-- Install the algebraic order action on the prescribed framed objects and retain their
canonical comparison all the way through route (ii).
Source: G34 v1.5, Definition 2.1 (def:weiltype, TeX lines 139–141), §2.1
(subsec:moduli, TeX lines 149–150) and §6 (thm:transfer, TeX line 371), checked against source. -/
theorem MarkedAnalyticCover.installOrder {n : ℕ} {hn : 3 ≤ n} {M : OrdinaryModel n}
    (C : MarkedAnalyticCover hn M) (hA : Algebraization) :
    ∃ D : MarkedFibres n, G34PDBridge.G34HModFamilyFibreIso (Over.mk M.πM) (M.family hn)
      (G34PDBridge.paperClassifyingMap M.pt D.obj D.thetaType) (D.ordinaryIso M hn) := by
  choose w hw using fun m ↦ hA.realize (C.framed.obj m).toPolarisedAbelianScheme
    (C.generators.map m) (C.generators.data m)
  let D : MarkedFibres n :=
    ⟨C.framed.obj, C.framed.adapted, C.framed.objIso, C.framed.zero, C.framed.level,
      C.framed.cubic, w, fun m ↦ C.generators.native m (generator (w m)) (hw m)⟩
  have hcomparison := ordinaryComparison_of_markedCover C.cover
  exact ⟨D, hcomparison⟩

end HodgeLean.Foundations.Program.G34Native.G34PaperHmwc

#print axioms HodgeLean.Foundations.Program.G34Native.G34PaperHmwc.ordinaryComparison_of_markedCover
#print axioms HodgeLean.Foundations.Program.G34Native.G34PaperHmwc.PrescribedFramedFibres.thetaType
#print axioms HodgeLean.Foundations.Program.G34Native.G34PaperHmwc.MarkedAnalyticCover.installOrder
