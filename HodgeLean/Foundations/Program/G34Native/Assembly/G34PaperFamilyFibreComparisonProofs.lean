module

public import HodgeLean.Foundations.Program.G34Native.Assembly.G34PaperFamilyInversion
import HodgeLean.Foundations.Library.Families.ComplexRosatiSlice
import HodgeLean.Foundations.Library.Families.ModulesPullbackTriv
import HodgeLean.Foundations.Library.Families.PeriodMarkingRigidity
import HodgeLean.Foundations.Library.Families.RelativePolarizationHalfPeriod
import HodgeLean.Foundations.Library.Families.RelativePolarizationFibreFactorsDefs
import HodgeLean.Foundations.Library.Families.RelativeTorusProduct
import HodgeLean.Foundations.Program.G34Native.Assembly.G34HModFamilyIsoRoute
import HodgeLean.Foundations.Program.G34Native.Assembly.G34PaperContinuedMarking
import HodgeLean.Foundations.Program.G34Native.Assembly.G34PaperModuliChecks
import Mathlib.Analysis.LocallyConvex.WithSeminorms

/-! # Proofs for the G34 paper-family fibre comparison
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open CategoryTheory.CartesianMonoidalCategory TopologicalSpace HodgeLean.Papers
open GoodReductionJacobian NeronModelInfra HodgeLean.Foundations.Library.Families.SatisfyingUniversalFamily
open HodgeLean.Foundations.Program HodgeLean.Foundations.Library.Families
open HodgeLean.Foundations.Library.Families.RelativePolarizationMarking
open HodgeLean.Foundations.Library.Families.ThetaAmpleComparison
open scoped CategoryTheory.MonObj TensorProduct

namespace HodgeLean.Foundations.Program.G34Native.G34PaperFamilyFibreComparison

open G34PaperHmwc G34PaperModuli G34PaperLocalMarkedPeriod
open HodgeLean.Foundations

local notation "F" => boundary_g34_universalFamily

local instance {n : ℕ} {M : OrdinaryModel n} (K : WeilModel M) (D : MarkedFibres n)
    (hn : 3 ≤ n) (x : ComplexPoint (K.paper D)) : IsIntegral (paperFibre K D hn x).left :=
  b1_baseChange_isIntegral_of_field (K.paperFamily D hn) x.left

open HodgeLean.Adapters PeriodMarkingRigidity in
private theorem ordinaryClassifyingMap_markedTransport {n : ℕ} (hn : 3 ≤ n)
    (M : OrdinaryModel n) [Smooth M.πM] (D : MarkedFibres n) :
    let S := Over.mk M.πM
    let A := M.family hn
    let q := G34PDBridge.paperClassifyingMap M.pt D.obj D.thetaType
    let origin : wtr_Domain 4 := ⟨0, wtr_zero_mem 4⟩
    Continuous q ∧
      ∀ φ : ∀ m : wtr_Domain 4, ComplexPoint (b1_complexFiber A (q origin)).total ≃ₜ
          ComplexPoint (b1_complexFiber A (q m)).total,
        φ origin = Homeomorph.refl _ →
        (∃ Φ : (wtr_Domain 4) × ComplexPoint (b1_complexFiber A (q origin)).total ≃ₜ
            {x : (wtr_Domain 4) × ComplexPoint (Over.mk (A.total.hom ≫ S.hom)) //
              Point.map (G34PDBridge.totalProj S A) x.2 = q x.1},
          ∀ m y, (Φ (m, y)).1 = (m, G34PDBridge.fibreIncl S A (q m) (φ m y))) →
        G34HModFamilyIso.G34FibreIsoMarked S A q (D.ordinaryIso M hn) φ := by
  dsimp only
  refine ⟨continuous_ordinaryClassifyingMap_of_markedFibres M D hn, ?_⟩
  intro φ hφ ⟨Φ, hΦ⟩
  letI := G34HModFamilyIso.contractibleSpace_domain
  letI : LocallyPathConnectedSpace (wtr_Domain 4) := (wtr_Domain 4).isOpen.locallyPathConnectedSpace
  let S := Over.mk M.πM
  let A := M.family hn
  let q := G34PDBridge.paperClassifyingMap M.pt D.obj D.thetaType
  let origin : wtr_Domain 4 := ⟨0, wtr_zero_mem 4⟩
  let X (m : wtr_Domain 4) := ((F).univ m).X
  let e := D.ordinaryIso M hn
  let τ := G34HModFamilyIso.g34FibreTransport S A q e φ
  have hτ : τ origin = Homeomorph.refl _ :=
    G34PaperModuliA2W.g34FibreTransport_origin S A q e φ hφ
  intro m x l
  let v (b : wtr_Domain 4) :=
    weilPeriodIntegralMarking 3 1 (by norm_num) (F).univ boundary_g34_universalFamily_fibres b l
  let p (z : (wtr_Domain 4) × UnitAddCircle) :=
    Point.map (e z.1).inv (abelianLatticeLoop (X z.1) (v z.1) z.2)
  have hp : Continuous (fun z : (wtr_Domain 4) × UnitAddCircle ↦
      G34PDBridge.fibreIncl S A (q z.1) (p z)) :=
    continuous_ordinaryMarkedLoop M D hn l
  let g (z : (wtr_Domain 4) × UnitAddCircle) :=
    Φ (z.1, (φ z.1).symm (p z))
  have hg (z : (wtr_Domain 4) × UnitAddCircle) :
      (g z).1 = (z.1, G34PDBridge.fibreIncl S A (q z.1) (p z)) := by
    change (Φ (z.1, (φ z.1).symm (p z))).1 = _
    rw [hΦ, (φ z.1).apply_symm_apply]
  have hcont : Continuous g := by
    apply continuous_induced_rng.mpr
    change Continuous (fun z ↦ (g z).1)
    simp only [hg]
    exact continuous_fst.prodMk hp
  -- Read the fixed marked loop in the reference fibre using the inverse product map.
  have hread (z : (wtr_Domain 4) × UnitAddCircle) :
      Point.isoMapHomeomorph (e origin) (Φ.symm (g z)).2 =
        (τ z.1).symm (abelianLatticeLoop (X z.1) (v z.1) z.2) := by
    change Point.isoMapHomeomorph (e origin) (Φ.symm (Φ (z.1, (φ z.1).symm (p z)))).2 = _
    rw [Φ.symm_apply_apply]
    rfl
  have hloop : Continuous (fun z : (wtr_Domain 4) × UnitAddCircle ↦ (τ z.1).symm
      (abelianLatticeLoop (X z.1) (v z.1) z.2)) := by
    have hc : Continuous (fun z : (wtr_Domain 4) × UnitAddCircle ↦
        Point.isoMapHomeomorph (e origin) (Φ.symm (g z)).2) :=
      (Point.isoMapHomeomorph (e origin)).continuous.comp
        (continuous_snd.comp (Φ.symm.continuous.comp hcont))
    exact hc.congr hread
  exact period_eq_of_continuousMarkedLoops X origin τ hτ v hloop m x

#print axioms ordinaryClassifyingMap_markedTransport

/-- The exact ordinary comparison gives the fixed degree-one transport on the whole period
domain. Its pullback to the paper component carries that transport and commutes with inversion.
Source: Severn, G34 v1.5, Definition 2.1 `def:weiltype` and §2.1 `subsec:moduli`, TeX 139–141 and 149–151,
and proof of `thm:transfer`, TeX 369–371 (checked against source). -/
theorem paperFamily_fibreComparison_aux {n : ℕ} (hn : 3 ≤ n)
    (M : OrdinaryModel n) [Smooth M.πM] (D : MarkedFibres n) :
    G34PDBridge.G34HModFamilyFibreIso (Over.mk M.πM) (M.family hn)
      (G34PDBridge.paperClassifyingMap M.pt D.obj D.thetaType) (D.ordinaryIso M hn) ∧
    ∀ (K : WeilModel M)
      (hc : Continuous (weilClassifyingMap K.ptK D.obj D.thetaType D.w)),
      G34PDBridge.G34HModFamilyFibreIso (K.paper D) (K.paperFamily D hn)
        (K.paperPoint D hc) (K.paperIso D hn hc) ∧
      ∀ m : wtr_Domain 4,
        let X := ((F).univ m).X
        let Y := paperFibre K D hn (K.paperPoint D hc m)
        letI : GrpObj X := ((F).univ m).grp
        let e := K.paperIso D hn hc m
        ι[Y] ≫ e.hom = e.hom ≫ ι[X] := by
  letI : Smooth (Over.mk M.πM).hom := inferInstanceAs (Smooth M.πM)
  obtain ⟨hq, hmarked⟩ := ordinaryClassifyingMap_markedTransport hn M D
  have hroute := G34HModFamilyIso.g34HModFamilyFibreIso_of_marked (Over.mk M.πM)
    (M.family hn) (G34PDBridge.paperClassifyingMap M.pt D.obj D.thetaType) hq
    (D.ordinaryIso M hn) hmarked
  refine ⟨hroute, fun K hc ↦ ⟨?_, ?_⟩⟩
  · let hmem := weilClassifyingMap_mem_component K.ptK D.obj D.thetaType D.w hc
    have hcont := continuous_paperModuliClassifyingMap_of_continuous K.ptK D.obj D.thetaType D.w hmem hc
    exact G34PaperModuliChecks.g34HModFamilyFibreIso_paperModuli_of_classifyingFibreIso
      K.ptK K.forget K.forget_over K.forget_point D.obj D.thetaType D.w hmem hcont (M.family hn)
      (M.testIso hn) D.objIso hroute
  · exact paperFamily_paperIso_inv_comm hn K D hc

#print axioms paperFamily_fibreComparison_aux

private theorem paperFibrePresentation_symmetric_of_inversion {n : ℕ} {M : OrdinaryModel n}
    (K : WeilModel M) (D : MarkedFibres n) (hn : 3 ≤ n)
    (x : ComplexPoint (K.paper D)) (P : PaperFibrePresentation K D x) : P.IsSymmetric hn := by
  obtain ⟨e⟩ := ComplexRosatiUnits.nonempty_iso_of_locIsoOnBase_field
    P.pair.1.val.f P.pair.2.symmetric
  let f := (P.fibreIso hn).hom.left
  let i := ι[paperFibre K D hn x].left
  let j := Polarisation.negMor P.pair.1.val.f P.pair.1.val.L
  let L := P.pair.1.val.pol
  have h := paperFibrePresentation_gluedFamily_inversion_aux K D hn x P
  show Nonempty ((Scheme.Modules.pullback i).obj ((Scheme.Modules.pullback f).obj L) ≅
    (Scheme.Modules.pullback f).obj L)
  exact ⟨ModulesPullbackTriv.pc i f (f ≫ j) h L ≪≫
    (Scheme.Modules.pullbackComp f j).symm.app L ≪≫ (Scheme.Modules.pullback f).mapIso e⟩

/-- In one product normalized at the seed, the actual line of every presenting pair is
symmetric on its fibre and has the cubic form and sign in the continued seed coordinates.
Source: Severn, G34 v1.5, Definition 2.1 `def:weiltype`, §2.1 `subsec:moduli` and `lem:constancy`, TeX
139–141, 149–151 and 209–214 (checked against source), and
`relTorus_exists_normalizedIntegralProductMarking`. -/
theorem paperFamily_actualLine_in_product_aux {n : ℕ} {M : OrdinaryModel n}
    (K : WeilModel M) (D : MarkedFibres n) (hn : 3 ≤ n)
    [LocallyOfFiniteType (K.paper D).hom] [QuasiCompact (K.paper D).hom]
    [IsSeparated (K.paper D).hom] [Smooth (K.paper D).hom]
    (U : Opens (ComplexPoint (K.paper D))) [ContractibleSpace U] [T2Space U]
    [ParacompactSpace U] (y : U) (seed : PaperFibreMarking K D hn y.val)
    (hP : ∀ b : U, IsProjective (paperFibre K D hn b.val).hom) :
    ∃ (product : letI := seed.projective
      IntegralProductMarking (K.paperFamily D hn) (fun b : U ↦ b.val)
        (paperFibre K D hn y.val) hP),
      (∀ x, product.fibre y x = x) ∧
      (∀ b x z, product.fibre b (x * z) = product.fibre b x * product.fibre b z) ∧
      ∀ (b : U) (P : PaperFibrePresentation K D b.val),
        P.IsSymmetric hn ∧
        ∃ mark : PaperFibreMarking K D hn b.val, mark.presentation = P ∧
          ∀ l,
            letI : IsProjective (paperFibre K D hn y.val).hom := seed.projective
            letI : IsProjective (paperFibre K D hn b.val).hom := hP b
            mark.lattice l = product.lattice b ((product.lattice y).symm (seed.lattice l)) := by
  letI : IsProjective (paperFibre K D hn y.val).hom := seed.projective
  let e := Iso.refl (paperFibre K D hn y.val)
  letI : IsMonHom e.hom := by
    change IsMonHom (𝟙 (paperFibre K D hn y.val))
    infer_instance
  obtain ⟨product, hbase, hmul⟩ := relTorus_exists_normalizedIntegralProductMarking
    (K.paper D) (K.paperFamily D hn) (fun b : U ↦ b.val) continuous_subtype_val y
    hP (paperFibre K D hn y.val) e
  have hbase' : ∀ p, product.fibre y p = p := by
    intro p
    simpa only [e, Iso.refl_inv, Point.map_id] using hbase p
  refine ⟨product, hbase', hmul, fun b P ↦ ?_⟩
  have hSymmetric := paperFibrePresentation_symmetric_of_inversion K D hn b.val P
  exact ⟨hSymmetric, G34PaperContinuedMarking.continuedPresentingFibreMarking K D hn U y seed hP
    product hbase' hmul RelativePolarizationMarking.relativeSymmetricLine_markedHalfPeriodComparison
    b P hSymmetric⟩

#print axioms paperFamily_actualLine_in_product_aux

end HodgeLean.Foundations.Program.G34Native.G34PaperFamilyFibreComparison
