module

public import HodgeLean.Foundations.Program.G34Native.Assembly.G34PaperContinuedMarkingProofs
import HodgeLean.Foundations.Library.Families.MarkedUniformizationPeriodCoordinates

/-! # Continuation of a G34 paper-fibre marking

The normalized product and half-period comparison give the continued seed marking
of the specified symmetric presentation. -/

public noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace HodgeLean.Adapters
open HodgeLean.Foundations.Program HodgeLean.Foundations.Curves.Picard.LineBundles
open HodgeLean.Foundations.Library.Families.RelativePolarizationMarking
open HodgeLean.Foundations.Library.Families.ThetaAmpleComparison
open scoped CategoryTheory.MonObj

namespace HodgeLean.Foundations.Program.G34Native.G34PaperContinuedMarking

open G34PaperHmwc G34PaperLocalMarkedPeriod G34PaperQuotient

local notation "I" => ((Fin 4 ⊕ Fin 4) × Fin 2)
local notation "Λ" => weil_period_Lattice (Fin 4 ⊕ Fin 4)
local notation "E" => weil_period_E (weil_period_diag 3 1)
local notation "O" => QuadraticAlgebra ℤ (-3) 0

local instance {n : ℕ} {M : OrdinaryModel n} (K : WeilModel M) (D : MarkedFibres n)
    (hn : 3 ≤ n) (x : ComplexPoint (K.paper D)) : IsIntegral (paperFibre K D hn x).left :=
  b1_baseChange_isIntegral_of_field (K.paperFamily D hn) x.left

/-- One relative reference line restricts to the pulled-back marked polarization
of every presenting pair over the chart.
Source: Severn, G34 v1.5, `def:weiltype`, `subsec:moduli` and `lem:constancy`,
TeX 139–141, 149–151 and 209–214 (checked against source). -/
theorem exists_paperReferenceLine {n : ℕ} {M : OrdinaryModel n}
    (K : WeilModel M) (D : MarkedFibres n) (hn : 3 ≤ n)
    (U : Opens (ComplexPoint (K.paper D))) :
    ∃ L : Line (K.paperFamily D hn).total.left, ∀ (s : U) (P : PaperFibrePresentation K D s.val),
      Nonempty ((fibreLine (K.paperFamily D hn) L s.val).module ≅
        (Scheme.Modules.pullback (P.fibreIso hn).hom.left).obj P.pair.1.val.pol) :=
  exists_paperReferenceLine_aux K D hn U

/-- The actual cubic line has degree-one factors with the form and retained
refinement of the seed in the continued coordinates.
Source: Severn, G34 v1.5, `def:weiltype`, `subsec:moduli` and `lem:constancy`,
TeX 139–141, 149–151 and 209–214 (checked against source). -/
theorem continuedReferenceLine_cubicFactors {n : ℕ} {M : OrdinaryModel n}
    (K : WeilModel M) (D : MarkedFibres n) (hn : 3 ≤ n)
    [LocallyOfFiniteType (K.paper D).hom] [QuasiCompact (K.paper D).hom]
    [IsSeparated (K.paper D).hom] [Smooth (K.paper D).hom]
    (U : Opens (ComplexPoint (K.paper D))) [ContractibleSpace U] [T2Space U]
    [ParacompactSpace U] (y : U) (seed : PaperFibreMarking K D hn y.val)
    (hP : ∀ b : U, IsProjective (paperFibre K D hn b.val).hom)
    (product : letI := seed.projective
      IntegralProductMarking (K.paperFamily D hn) (fun b : U ↦ b.val)
        (paperFibre K D hn y.val) hP)
    (hbase : ∀ x, product.fibre y x = x)
    (hmul : ∀ b x z, product.fibre b (x * z) = product.fibre b x * product.fibre b z)
    (hHalfPeriod : relativeSymmetricLine_markedHalfPeriodComparison_target)
    (L : Line (K.paperFamily D hn).total.left)
    (hLine : ∀ (s : U) (P : PaperFibrePresentation K D s.val),
      Nonempty ((fibreLine (K.paperFamily D hn) L s.val).module ≅
        (Scheme.Modules.pullback (P.fibreIso hn).hom.left).obj P.pair.1.val.pol)) :
    letI : ∀ s : U, IsProjective (paperFibre K D hn s.val).hom := hP
    ∀ (u : ∀ s : U, MarkedUniformization (paperFibre K D hn s.val))
      (ν : ∀ s : U, Λ ≃+ (Fin (u s).rank → ℤ)),
      (∀ (s : U) l (t : ℝ),
        (u s).cover ((t : ℂ) • b5_lattice _ (u s).filtration (ν s l)) =
          abelianLatticeLoop (paperFibre K D hn s.val) (continuedLattice K D hn U y seed hP product s l)
            (t : UnitAddCircle)) →
      ∀ (b : U) (P : PaperFibrePresentation K D b.val), P.IsSymmetric hn →
        ∃ (Q : LinearMap.BilinForm ℤ (Fin (u b).rank → ℤ))
          (χ : AddChar (Fin (u b).rank → ℤ) ℂ),
          b2_IsRiemannForm _ (u b).filtration Q ∧
          Nonempty (HasCharacterFactorCoordinates (paperFibre K D hn b.val)
            ((Scheme.Modules.pullback (P.fibreIso hn).hom.left).obj P.pair.1.val.pol)
            (u b) Q χ 1) ∧
          (∀ l m, Q (ν b l) (ν b m) = 3 * E l m) ∧
          ∀ l, χ (ν b l) * (b5_chi _ Q (ν b l) : ℂ) =
            if lineRefinement l = 0 then 1 else -1 :=
  continuedReferenceLine_cubicFactors_aux K D hn U y seed hP product hbase hmul hHalfPeriod L hLine

/-- The continued lattice intertwines the order generator and carries the ordered
level basis to the presenting level sections.
Source: Severn, G34 v1.5, `def:weiltype`, `subsec:moduli` and `lem:constancy`,
TeX 139–141, 149–151 and 209–214 (checked against source). -/
theorem continuedLattice_order_level {n : ℕ} {M : OrdinaryModel n}
    (K : WeilModel M) (D : MarkedFibres n) (hn : 3 ≤ n)
    [LocallyOfFiniteType (K.paper D).hom] [QuasiCompact (K.paper D).hom]
    [IsSeparated (K.paper D).hom] [Smooth (K.paper D).hom]
    (U : Opens (ComplexPoint (K.paper D))) [ContractibleSpace U] [T2Space U]
    [ParacompactSpace U] (y : U) (seed : PaperFibreMarking K D hn y.val)
    (hP : ∀ b : U, IsProjective (paperFibre K D hn b.val).hom)
    (product : letI := seed.projective
      IntegralProductMarking (K.paperFamily D hn) (fun b : U ↦ b.val)
        (paperFibre K D hn y.val) hP)
    (hbase : ∀ x, product.fibre y x = x)
    (hmul : ∀ b x z, product.fibre b (x * z) = product.fibre b x * product.fibre b z)
    (b : U) (P : PaperFibrePresentation K D b.val) :
    let lattice := continuedLattice K D hn U y seed hP product b
    (let j : O := ⟨0, 1⟩
     let a : Over.mk P.pair.1.val.f ⟶ Over.mk P.pair.1.val.f :=
       Over.homMk (P.pair.2.act j) (P.pair.2.act_over j)
     let e := P.fibreIso hn
     RespectsGenerator (fun g t ↦ Point.map (e.hom ≫ a ≫ e.inv) (g t))
       (fun l (t : UnitAddCircle) ↦ abelianLatticeLoop (paperFibre K D hn b.val) (lattice l) t)) ∧
    ∀ i : Fin (2 * 8),
      let e := P.fibreIso hn
      let p := P.pair.1.val.P i
      let l := Pi.basisFun ℤ I (Fintype.equivOfCardEq (by decide) i)
      Point.map e.inv (Over.homMk p.1 p.2) =
        abelianLatticeLoop (paperFibre K D hn b.val) (lattice l) (((n : ℝ)⁻¹ : ℝ) : UnitAddCircle) :=
  continuedLattice_order_level_aux K D hn U y seed hP product hbase hmul b P

/-- Assemble the continued marking with the specified presentation and the
continued seed lattice.
Source: Severn, G34 v1.5, `def:weiltype`, `subsec:moduli` and `lem:constancy`,
TeX 139–141, 149–151 and 209–214 (checked against source). -/
theorem continuedPresentingFibreMarking {n : ℕ} {M : OrdinaryModel n}
    (K : WeilModel M) (D : MarkedFibres n) (hn : 3 ≤ n)
    [LocallyOfFiniteType (K.paper D).hom] [QuasiCompact (K.paper D).hom]
    [IsSeparated (K.paper D).hom] [Smooth (K.paper D).hom]
    (U : Opens (ComplexPoint (K.paper D))) [ContractibleSpace U] [T2Space U]
    [ParacompactSpace U] (y : U) (seed : PaperFibreMarking K D hn y.val)
    (hP : ∀ b : U, IsProjective (paperFibre K D hn b.val).hom)
    (product : letI := seed.projective
      IntegralProductMarking (K.paperFamily D hn) (fun b : U ↦ b.val)
        (paperFibre K D hn y.val) hP)
    (hbase : ∀ x, product.fibre y x = x)
    (hmul : ∀ b x z, product.fibre b (x * z) = product.fibre b x * product.fibre b z)
    (hHalfPeriod : relativeSymmetricLine_markedHalfPeriodComparison_target)
    (b : U) (P : PaperFibrePresentation K D b.val) (hSymmetric : P.IsSymmetric hn) :
    ∃ mark : PaperFibreMarking K D hn b.val, mark.presentation = P ∧
      ∀ l,
        letI : IsProjective (paperFibre K D hn y.val).hom := seed.projective
        letI : IsProjective (paperFibre K D hn b.val).hom := hP b
        mark.lattice l = product.lattice b ((product.lattice y).symm (seed.lattice l)) := by
  letI : ∀ s : U, IsProjective (paperFibre K D hn s.val).hom := hP
  have hc (s : U) := exists_markedUniformization_periodCoordinates (paperFibre K D hn s.val)
  choose u ν hloop using hc
  let coords (s : U) : Λ ≃+ (Fin (u s).rank → ℤ) :=
    (continuedLattice K D hn U y seed hP product s).trans (ν s)
  have hcycles (s : U) (l : Λ) (t : ℝ) :
      (u s).cover ((t : ℂ) • b5_lattice _ (u s).filtration (coords s l)) =
        abelianLatticeLoop (paperFibre K D hn s.val) (continuedLattice K D hn U y seed hP product s l)
          (t : UnitAddCircle) :=
    hloop s (continuedLattice K D hn U y seed hP product s l) t
  obtain ⟨L, hLine⟩ := exists_paperReferenceLine K D hn U
  obtain ⟨Q, χ, hQ, hCubic, hForm, hSign⟩ :=
    continuedReferenceLine_cubicFactors K D hn U y seed hP product hbase hmul hHalfPeriod
      L hLine u coords hcycles b P hSymmetric
  obtain ⟨hOrder, hLevel⟩ := continuedLattice_order_level
    K D hn U y seed hP product hbase hmul b P
  exact ⟨{
    presentation := P
    projective := hP b
    lattice := continuedLattice K D hn U y seed hP product b
    uniformization := u b
    coordinates := coords b
    coverCycles := hcycles b
    order := hOrder
    level := hLevel
    form := Q
    character := χ
    riemann := hQ
    cubic := hCubic
    polarization := hForm
    refinement := hSign }, rfl, fun _ ↦ rfl⟩

#print axioms exists_paperReferenceLine
#print axioms continuedReferenceLine_cubicFactors
#print axioms continuedLattice_order_level
#print axioms continuedPresentingFibreMarking

end HodgeLean.Foundations.Program.G34Native.G34PaperContinuedMarking
