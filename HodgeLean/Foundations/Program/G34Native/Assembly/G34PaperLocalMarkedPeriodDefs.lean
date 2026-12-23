module

public import HodgeLean.Foundations.Program.G34Native.Assembly.G34PaperQuotientDefs
public import HodgeLean.Foundations.Library.Families.RelativePolarizationMarkingDefs

/-! # Markings on the actual G34 paper family

The local marking compares the lattice, ordered level and retained line of the same Weil
pair at each paper point.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace
open HodgeLean.Adapters HodgeLean.Papers HodgeLean.Foundations.Analytic
open HodgeLean.Foundations.Program HodgeLean.Foundations.Library.Families
open HodgeLean.Foundations.Library.Families.WeilModuli
open HodgeLean.Foundations.Library.Families.ThetaAmpleComparison
open scoped CategoryTheory.MonObj ContDiff Manifold

namespace HodgeLean.Foundations.Program.G34Native.G34PaperLocalMarkedPeriod

open G34PaperHmwc G34PaperModuli G34PaperModuliA2W G34PaperQuotient

local notation "I" => ((Fin 4 ⊕ Fin 4) × Fin 2)
local notation "Λ" => weil_period_Lattice (Fin 4 ⊕ Fin 4)
local notation "E" => weil_period_E (weil_period_diag 3 1)
local notation "ω₀" => (weil_period_omega : Λ →ₗ[ℤ] Λ)
local notation "V" => (Fin (4 ^ 2) → ℂ)
local notation "O" => QuadraticAlgebra ℤ (-3) 0
local notation "Pair" => WeilPair O star 4 8 (g34N + 1)
local notation "Theta" => PolarisedAbelianScheme.ThetaTypeLocally g34Delta

variable {n : ℕ} {M : OrdinaryModel n} (K : WeilModel M) (D : MarkedFibres n)

/-- A Weil pair representing the specified complex point of the paper component.
Source: G34 v1.5, `subsec:moduli`, TeX 149–150 (checked against source), and
`WeilPair.IsFineModuli.pt_surjective`. -/
structure PaperFibrePresentation (x : ComplexPoint (K.paper D)) where
  pair : Pair n Theta ℂ
  classifies : (K.ptK ℂ (𝟙 _) pair).1 = x.left ≫ (paperModuliOpens K.ptK D.obj D.thetaType D.w).ι

variable {K D} in
/-- Transport a representing pair back to the actual fibre of the paper family.
Source: G34 v1.5, proof of `thm:transfer`, TeX 371 (checked against source), and
`WeilModel.forget_point` and `OrdinaryModel.testIso`. -/
def PaperFibrePresentation.fibreIso {x : ComplexPoint (K.paper D)}
    (P : PaperFibrePresentation K D x) (hn : 3 ≤ n) :
    (b1_complexFiber (K.paperFamily D hn) x).total ≅ Over.mk P.pair.1.val.f := by
  let c := paperForget K.ptK D.obj D.thetaType D.w K.forget K.forget_over
  let u := M.pt ℂ (𝟙 _) P.pair.1
  let q : ComplexPoint (Over.mk M.πM) := Over.homMk u.1 u.2
  have hq : q = x ≫ c := by
    apply Over.OverMorphism.ext
    change u.1 = x.left ≫ ((paperModuliOpens K.ptK D.obj D.thetaType D.w).ι ≫ K.forget)
    rw [← Category.assoc, ← P.classifies]
    exact (K.forget_point ℂ (𝟙 _) P.pair).symm
  exact pullbackClassifyingFibreIso c (M.family hn) q x hq (M.testIso hn ℂ (𝟙 _) P.pair.1)

/-- The actual paper-family fibre at the specified complex point.
Source: G34 v1.5, proof of `thm:transfer`, TeX 371 (checked against source), and
`WeilModel.paperFamily`. -/
abbrev paperFibre (hn : 3 ≤ n) (x : ComplexPoint (K.paper D)) : Over (Spec ↧ℂ) :=
  (b1_complexFiber (K.paperFamily D hn) x).total

local instance (hn : 3 ≤ n) (x : ComplexPoint (K.paper D)) : IsIntegral (paperFibre K D hn x).left :=
  b1_baseChange_isIntegral_of_field (K.paperFamily D hn) x.left

variable {K D} in
/-- The actual line of the presenting pair is symmetric after pullback to the paper fibre.
Source: Birkenhake–Lange, *Complex Abelian Varieties*, 2nd ed. (2004), Lemma 4.6.3
(checked against source in `RelativePolarizationFixedTorsionDefs`). -/
def PaperFibrePresentation.IsSymmetric {x : ComplexPoint (K.paper D)}
    (P : PaperFibrePresentation K D x) (hn : 3 ≤ n) : Prop :=
  let L := (Scheme.Modules.pullback (P.fibreIso hn).hom.left).obj P.pair.1.val.pol
  Nonempty (((Scheme.Modules.pullback ι[paperFibre K D hn x].left).obj L) ≅ L)

/-- The order clause in a marking intertwines the specified action with multiplication by
the native square-root generator on the fixed lattice.
Source: G34 v1.5, `lem:constancy`, TeX 209–214 (checked against source), and
`MarkedFibres.generator`. -/
def RespectsGenerator {X : Type} (act : X → X) (mark : Λ → X) : Prop :=
  ∀ l, act (mark l) = mark (ω₀ l)

/-- A normalized lattice marking of one actual paper fibre. The actual cubic is in the
same cover coordinates as the marked cycles, with form `3E` and the retained refinement.
Source: G34 v1.5, `subsec:moduli` and `lem:constancy`, TeX 149–150 and 209–214
(checked against source). Birkenhake–Lange, *Complex Abelian Varieties*, 2nd ed. (2004),
Theorem 2.2.3 and Lemma 4.6.3 (checked against source in `RelativePolarizationMarkingDefs`). -/
structure PaperFibreMarking (hn : 3 ≤ n) (x : ComplexPoint (K.paper D)) where
  presentation : PaperFibrePresentation K D x
  projective : IsProjective (paperFibre K D hn x).hom
  lattice : Λ ≃+ abelianPeriodLattice (paperFibre K D hn x)
  uniformization : letI := projective; MarkedUniformization (paperFibre K D hn x)
  coordinates : Λ ≃+ (Fin uniformization.rank → ℤ)
  coverCycles : ∀ l (t : ℝ),
    uniformization.cover ((t : ℂ) • b5_lattice _ uniformization.filtration (coordinates l)) =
      abelianLatticeLoop (paperFibre K D hn x) (lattice l) (t : UnitAddCircle)
  order :
    let P := presentation.pair
    let j : O := ⟨0, 1⟩
    let a : Over.mk P.1.val.f ⟶ Over.mk P.1.val.f := Over.homMk (P.2.act j) (P.2.act_over j)
    let e := presentation.fibreIso hn
    RespectsGenerator (fun g t ↦ Point.map (e.hom ≫ a ≫ e.inv) (g t))
      (fun l (t : UnitAddCircle) ↦ abelianLatticeLoop (paperFibre K D hn x) (lattice l) t)
  level : ∀ i : Fin (2 * 8),
    let e := presentation.fibreIso hn
    let P := presentation.pair.1.val.P i
    let l := Pi.basisFun ℤ I (Fintype.equivOfCardEq (by decide) i)
    Point.map e.inv (Over.homMk P.1 P.2) =
      abelianLatticeLoop (paperFibre K D hn x) (lattice l) (((n : ℝ)⁻¹ : ℝ) : UnitAddCircle)
  form : LinearMap.BilinForm ℤ (Fin uniformization.rank → ℤ)
  character : AddChar (Fin uniformization.rank → ℤ) ℂ
  riemann : b2_IsRiemannForm _ uniformization.filtration form
  cubic : letI := projective
    Nonempty (HasCharacterFactorCoordinates (paperFibre K D hn x)
      ((Scheme.Modules.pullback (presentation.fibreIso hn).hom.left).obj presentation.pair.1.val.pol)
      uniformization form character 1)
  polarization : ∀ l m, form (coordinates l) (coordinates m) = 3 * E l m
  refinement : ∀ l, character (coordinates l) * (b5_chi _ form (coordinates l) : ℂ) =
    if lineRefinement l = 0 then 1 else -1

/-- A local period map in the continuation of one normalized ordered marking. The graph
is the filtration of the marked cover of each actual fibre.
Source: G34 v1.5, `subsec:moduli`, `lem:constancy` and proof of `thm:transfer`,
TeX 149–150, 209–214 and 369–371 (checked against source). -/
structure PaperLocalMarkedPeriodChart (hn : 3 ≤ n)
    [LocallyOfFiniteType (K.paper D).hom] [QuasiCompact (K.paper D).hom]
    [IsSeparated (K.paper D).hom] (U : Opens (ComplexPoint (K.paper D)))
    (y : U) (seed : PaperFibreMarking K D hn y.val) where
  fibre : ∀ b : U, PaperFibreMarking K D hn b.val
  product : letI := seed.projective
    RelativePolarizationMarking.IntegralProductMarking (K.paperFamily D hn)
      (fun b : U ↦ b.val) (paperFibre K D hn y.val) (fun b ↦ (fibre b).projective)
  continued : ∀ (b : U) l,
    letI : IsProjective (paperFibre K D hn y.val).hom := seed.projective
    letI : IsProjective (paperFibre K D hn b.val).hom := (fibre b).projective
    (fibre b).lattice l = product.lattice b ((product.lattice y).symm (seed.lattice l))
  period : U → wtr_Domain 4
  graph : ∀ b : U,
    letI : IsProjective (paperFibre K D hn b.val).hom := (fibre b).projective
    (fibre b).uniformization.filtration = (BoundaryPeriodTorus.filtration (period b)).map
      ((fibre b).coordinates.toIntLinearEquiv.toLinearMap.baseChange ℂ)
  holomorphic : an_IsHom (anrem_openSpace (f4_analytification (K.paper D)) U.isOpen)
    (an_manifoldSpace V (wtr_Domain 4)) period

/-- Target for a neighborhood on which a marking at any point continues over the whole
neighborhood. This allows transport both into and out of the point being tested for coverage.
Source: G34 v1.5, `lem:constancy` and proof of `thm:transfer`, TeX 209–214 and 369–371
(checked against source). -/
def paperFamily_hasLocalMarkedPeriodChart_target (hn : 3 ≤ n)
    [LocallyOfFiniteType (K.paper D).hom] [QuasiCompact (K.paper D).hom]
    [IsSeparated (K.paper D).hom] (x : ComplexPoint (K.paper D)) : Prop :=
  ∃ U : Opens (ComplexPoint (K.paper D)),
    x ∈ U ∧ IsPathConnected (U : Set (ComplexPoint (K.paper D))) ∧
    ∀ (y : U) (seed : PaperFibreMarking K D hn y.val),
      Nonempty (PaperLocalMarkedPeriodChart K D hn U y seed)

#print axioms PaperFibrePresentation
#print axioms paperFibre
#print axioms RespectsGenerator
#print axioms PaperFibrePresentation.fibreIso
#print axioms PaperFibrePresentation.IsSymmetric
#print axioms PaperFibreMarking
#print axioms PaperLocalMarkedPeriodChart
#print axioms paperFamily_hasLocalMarkedPeriodChart_target

end HodgeLean.Foundations.Program.G34Native.G34PaperLocalMarkedPeriod
