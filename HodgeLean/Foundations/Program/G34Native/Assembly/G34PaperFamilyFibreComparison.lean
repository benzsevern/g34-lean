module

public import HodgeLean.Foundations.Program.G34Native.Assembly.G34PaperFamilyFibreComparisonProofs

/-! # G34 paper-family fibre comparison

The comparison uses the prescribed marked fibres over the whole G34 period domain.
The local product compares the actual line of a presenting Weil pair at each point.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace HodgeLean.Papers
open HodgeLean.Foundations.Program HodgeLean.Foundations.Library.Families
open HodgeLean.Foundations.Library.Families.RelativePolarizationMarking
open scoped CategoryTheory.MonObj

namespace HodgeLean.Foundations.Program.G34Native.G34PaperFamilyFibreComparison

open G34PaperHmwc G34PaperModuli G34PaperLocalMarkedPeriod

local notation "F" => boundary_g34_universalFamily

local instance {n : ℕ} {M : OrdinaryModel n} (K : WeilModel M) (D : MarkedFibres n)
    (hn : 3 ≤ n) (x : ComplexPoint (K.paper D)) : IsIntegral (paperFibre K D hn x).left :=
  b1_baseChange_isIntegral_of_field (K.paperFamily D hn) x.left

/-- The exact ordinary comparison gives the fixed degree-one transport on the whole period
domain. Its pullback to the paper component carries that transport and commutes with inversion.
Source: Severn, G34 v1.5, Definition 2.1 `def:weiltype` and §2.1 `subsec:moduli`, TeX 139–141 and 149–151,
and proof of `thm:transfer`, TeX 369–371 (checked against source). -/
theorem paperFamily_fibreComparison {n : ℕ} (hn : 3 ≤ n)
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
        ι[Y] ≫ e.hom = e.hom ≫ ι[X] :=
  paperFamily_fibreComparison_aux hn M D

#print axioms paperFamily_fibreComparison

/-- In one product normalized at the seed, the actual line of every presenting pair is
symmetric on its fibre and has the cubic form and sign in the continued seed coordinates.
Source: Severn, G34 v1.5, Definition 2.1 `def:weiltype`, §2.1 `subsec:moduli` and `lem:constancy`, TeX
139–141, 149–151 and 209–214 (checked against source), and
`relTorus_exists_normalizedIntegralProductMarking`. -/
theorem paperFamily_actualLine_in_product {n : ℕ} {M : OrdinaryModel n}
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
            mark.lattice l = product.lattice b ((product.lattice y).symm (seed.lattice l)) :=
  paperFamily_actualLine_in_product_aux K D hn U y seed hP

#print axioms paperFamily_actualLine_in_product

end HodgeLean.Foundations.Program.G34Native.G34PaperFamilyFibreComparison
