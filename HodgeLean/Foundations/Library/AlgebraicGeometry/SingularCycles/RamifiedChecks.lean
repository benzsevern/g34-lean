module

public import HodgeLean.Foundations.Library.AlgebraicGeometry.SingularCycles.RamifiedDefs
public import HodgeLean.RealDefs.Port.AlgebraicTopology.LocalHomology.ChartFundamentalClassGenerator
public import HodgeLean.Foundations.Port.AlgebraicTopology.Singular.CohomologyZero
public import Mathlib.RingTheory.AdjoinRoot
public import HodgeLean.RealDefs.DegreeZero
public import HodgeLean.Foundations.Program.SchoenTowerL1bActionDeckHomology
public import Mathlib.RingTheory.Flat.TorsionFree

@[expose] public section

/-! # Independent ramified and collected-component tests

Only definitions and existing results are imported. Tests change a sign,
a normalization factor, prime collection, the dimension filter, or a weight.
The affine-line squaring map retains its nonreduced fibre equation.
-/

noncomputable section
open Convexity CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicTopology.Singular TopologicalSpace
open HodgeLean.Adapters
open scoped BigOperators Classical Simplicial
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 400000
namespace AlgebraicGeometry.SingularCycles

abbrev RamifiedChecks.C1 := Fin 1 → ℂ
def RamifiedChecks.identityChart : OpenPartialHomeomorph RamifiedChecks.C1 RamifiedChecks.C1 :=
  (Homeomorph.refl RamifiedChecks.C1).toOpenPartialHomeomorph
def RamifiedChecks.generator := localClassOfChart 1 RamifiedChecks.identityChart (0 : RamifiedChecks.C1) (by trivial)
theorem RamifiedChecks.generator_ne_zero : RamifiedChecks.generator ≠ 0 :=
  localClassOfChart_ne_zero 1 RamifiedChecks.identityChart 0 (by trivial)
def RamifiedChecks.localGenerator :=
  neighborhoodOrientation 1 RamifiedChecks.identityChart (0 : RamifiedChecks.C1) (by trivial)
    Set.univ isOpen_univ (by trivial)
def RamifiedChecks.localIdentity := isolatedPairMap (𝟙 (TopCat.of RamifiedChecks.C1)) Set.univ (0 : RamifiedChecks.C1)
  (fun _ _ h => h)
theorem RamifiedChecks.identity_degree : relativeHomologyMap ℚ 2 RamifiedChecks.localIdentity RamifiedChecks.localGenerator = RamifiedChecks.generator := by
  change (neighborhoodPointComplementRelativeHomologyIso Set.univ (0 : RamifiedChecks.C1)
    isOpen_univ (by trivial) 2).hom.hom
    ((neighborhoodPointComplementRelativeHomologyIso Set.univ (0 : RamifiedChecks.C1)
      isOpen_univ (by trivial) 2).inv.hom RamifiedChecks.generator) = RamifiedChecks.generator
  exact ConcreteCategory.congr_hom (Iso.inv_hom_id _) RamifiedChecks.generator

/-- A negative sign gives the wrong local degree on the actual identity pair map.
Source: Hatcher, Algebraic Topology, §3.3; complex chart orientation. -/
theorem finite_flat_local_degree_wrong_sign :
    relativeHomologyMap ℚ 2 RamifiedChecks.localIdentity RamifiedChecks.localGenerator ≠ (-1 : ℚ) • RamifiedChecks.generator := by
  rw [RamifiedChecks.identity_degree]
  intro h
  have hh : (2 : ℚ) • RamifiedChecks.generator = 0 := by
    have hn : RamifiedChecks.generator = -RamifiedChecks.generator := by simpa using h
    simpa [two_smul] using (eq_neg_iff_add_eq_zero.mp hn)
  exact RamifiedChecks.generator_ne_zero ((smul_eq_zero.mp hh).resolve_left (by norm_num))

example : relativeHomologyMap ℚ 2 RamifiedChecks.localIdentity RamifiedChecks.localGenerator ≠ (-1 : ℚ) • RamifiedChecks.generator :=
  finite_flat_local_degree_wrong_sign

/-- Rescaling the identity pullback coclass changes its evaluation from one to two.
Source: Hatcher, Algebraic Topology, §3.1, evaluation naturality. -/
theorem finite_flat_local_coclass_wrong_factor :
    relativeCohomologyEquivDualHomology ℚ _ 2
      (relativeCohomologyMap ℚ 2 RamifiedChecks.localIdentity
        (normalizedRelativeCoclass RamifiedChecks.generator RamifiedChecks.generator_ne_zero)) RamifiedChecks.localGenerator ≠ 2 := by
  rw [relativeCohomologyEquivDualHomology_relativeCohomologyMap, RamifiedChecks.identity_degree,
    normalizedRelativeCoclass_pairing_self]
  norm_num

example : relativeCohomologyEquivDualHomology ℚ _ 2
    (relativeCohomologyMap ℚ 2 RamifiedChecks.localIdentity
      (normalizedRelativeCoclass RamifiedChecks.generator RamifiedChecks.generator_ne_zero)) RamifiedChecks.localGenerator ≠ 2 :=
  finite_flat_local_coclass_wrong_factor

abbrev RamifiedChecks.P := Spec (CommRingCat.of ℂ)
abbrev RamifiedChecks.q : RamifiedChecks.P ⟶ Spec (CommRingCat.of ℂ) := 𝟙 RamifiedChecks.P
abbrev RamifiedChecks.CP := ComplexPoint (Over.mk RamifiedChecks.q)
def RamifiedChecks.pt : RamifiedChecks.CP := 𝟙 (Over.mk RamifiedChecks.q)
def RamifiedChecks.p : RamifiedChecks.P := RamifiedChecks.pt.underlying
local instance RamifiedChecks.cp_unique : Unique RamifiedChecks.CP where
  default := RamifiedChecks.pt
  uniq x := by
    exact Over.mkIdTerminal.hom_ext x RamifiedChecks.pt

def RamifiedChecks.repeated : RamifiedChecks.P →₀ ℚ := collectPrimes (fun _ : Bool => RamifiedChecks.p)
  (fun i => if i then (2 : ℚ) else 3)
theorem RamifiedChecks.repeated_eq : RamifiedChecks.repeated = Finsupp.single RamifiedChecks.p 5 := by
  norm_num [RamifiedChecks.repeated, collectPrimes, ← Finsupp.single_add]
theorem RamifiedChecks.repeated_cycle : collectedCycle RamifiedChecks.repeated =
    Function.locallyFinsuppWithin.single RamifiedChecks.p (5 : ℚ) := by
  rw [RamifiedChecks.repeated_eq]
  simp [collectedCycle]

/-- Retaining only the last occurrence loses part of the collected coefficient.
Source: Fulton, Intersection Theory, second edition, §1.5. -/
theorem collected_coefficients_wrong_last : collectedCycle RamifiedChecks.repeated RamifiedChecks.p ≠ 2 := by
  rw [RamifiedChecks.repeated_cycle]
  norm_num

example : collectedCycle RamifiedChecks.repeated RamifiedChecks.p ≠ 2 := collected_coefficients_wrong_last

/-- Omitting the dimension filter fails even for a nonzero cycle and an identity map.
Source: Stacks Project, Tag 02R4. -/
theorem proper_collected_pushforward_wrong_dimension :
    AlgebraicCycle.map (𝟙 RamifiedChecks.P) (fun _ => (0 : ℕ)) (fun _ => (1 : ℕ))
      (collectedCycle RamifiedChecks.repeated) ≠ collectedCycle RamifiedChecks.repeated := by
  have hz : AlgebraicCycle.map (𝟙 RamifiedChecks.P) (fun _ => (0 : ℕ)) (fun _ => (1 : ℕ))
      (collectedCycle RamifiedChecks.repeated) = 0 := by
    ext z
    simp [AlgebraicCycle.map, AlgebraicCycle.mapCoeff, Function.locallyFinsupp.map]
  rw [hz, RamifiedChecks.repeated_cycle]
  intro h
  have hh := congrArg (fun c : AlgebraicCycle RamifiedChecks.P ℚ => c RamifiedChecks.p) h
  norm_num at hh

example : AlgebraicCycle.map (𝟙 RamifiedChecks.P) (fun _ => (0 : ℕ)) (fun _ => (1 : ℕ))
    (collectedCycle RamifiedChecks.repeated) ≠ collectedCycle RamifiedChecks.repeated :=
  proper_collected_pushforward_wrong_dimension

theorem RamifiedChecks.primeSupport_full : primeSupport RamifiedChecks.q RamifiedChecks.p = Set.univ := by
  ext x
  simp only [primeSupport, a3b4_cycleSupport]
  have hxp : x.underlying = RamifiedChecks.p := congrArg Point.underlying (Subsingleton.elim x RamifiedChecks.pt)
  simp [hxp, subset_closure (Set.mem_singleton RamifiedChecks.p)]

def RamifiedChecks.cancelled : RamifiedChecks.P →₀ ℚ := collectPrimes (fun _ : Bool => RamifiedChecks.p)
  (fun i => if i then (2 : ℚ) else -2)
theorem RamifiedChecks.cancelled_eq : RamifiedChecks.cancelled = 0 := by simp [RamifiedChecks.cancelled, collectPrimes]

/-- Taking support before collection retains a prime that cancellation removes.
Source: Fulton, Intersection Theory, second edition, §§1.5 and 19.1. -/
theorem collected_support_wrong_union :
    a3b4_cycleSupport RamifiedChecks.q (collectedCycle RamifiedChecks.cancelled) ≠ primeSupport RamifiedChecks.q RamifiedChecks.p := by
  rw [RamifiedChecks.cancelled_eq, RamifiedChecks.primeSupport_full]
  simp only [collectedCycle, Finsupp.support_zero, Finset.sum_empty]
  have hz : a3b4_cycleSupport RamifiedChecks.q (0 : AlgebraicCycle RamifiedChecks.P ℚ) = ∅ := by
    ext x
    simp [a3b4_cycleSupport]
  rw [hz]
  exact Set.empty_ne_univ

example : a3b4_cycleSupport RamifiedChecks.q (collectedCycle RamifiedChecks.cancelled) ≠ primeSupport RamifiedChecks.q RamifiedChecks.p :=
  collected_support_wrong_union

-- This test helper realizes whole-support classes directly on the relative complex.
def RamifiedChecks.wholeEquiv (X : TopCat.{0}) (n : ℕ) :
    CohomologyWithSupport ℚ X Set.univ n ≃ₗ[ℚ] Cohomology ℚ X n := by
  let A := TopPair.ofSubset (X := X) (∅ : Set X)
  have hzero : ((chainPairFunctor ℚ).obj A).hom = 0 := by
    apply HomologicalComplex.hom_ext
    intro i
    change (SSet.chainComplexMap (TopCat.toSSet.map A.map) (ModuleCat.of ℚ ℚ)).f i = 0
    apply SSet.chainComplex_hom_ext
    intro σ
    let f := (A.snd.toSSetObjEquiv _) σ
    exact (f StdSimplex.barycenter).2.elim
  have hi : IsIso (relativeChainProjection ℚ A) := cokernel.π_of_zero hzero
  let B := TopPair.ofSubset (X := X) (Set.univ : Set X)ᶜ
  haveI : IsIso (relativeChainProjection ℚ B) := by
    dsimp [B]
    rw [Set.compl_univ]
    exact hi
  let e := HomologicalComplex.homologyMapIso
    (HomologicalComplex.linearDualIso (asIso (relativeChainProjection ℚ B))) n
  exact LinearEquiv.ofBijective (forgetSupport ℚ X Set.univ n)
    ((ConcreteCategory.isIso_iff_bijective e.hom).mp e.isIso_hom)

def RamifiedChecks.unitSupported : CohomologyWithSupport ℚ (a3b4_an RamifiedChecks.q) (primeSupport RamifiedChecks.q RamifiedChecks.p) 0 :=
  RamifiedChecks.primeSupport_full.symm ▸ (RamifiedChecks.wholeEquiv (a3b4_an RamifiedChecks.q) 0).symm
    (cohomologyUnitZero ℚ (a3b4_an RamifiedChecks.q))

theorem RamifiedChecks.unit_forget : forgetSupport ℚ (a3b4_an RamifiedChecks.q) (primeSupport RamifiedChecks.q RamifiedChecks.p) 0 RamifiedChecks.unitSupported =
    cohomologyUnitZero ℚ (a3b4_an RamifiedChecks.q) := by
  have h (S : Set (a3b4_an RamifiedChecks.q)) (hS : S = Set.univ) :
      forgetSupport ℚ (a3b4_an RamifiedChecks.q) S 0
        (hS.symm ▸ (RamifiedChecks.wholeEquiv (a3b4_an RamifiedChecks.q) 0).symm
          (cohomologyUnitZero ℚ (a3b4_an RamifiedChecks.q))) =
        cohomologyUnitZero ℚ (a3b4_an RamifiedChecks.q) := by
    subst S
    exact (RamifiedChecks.wholeEquiv (a3b4_an RamifiedChecks.q) 0).apply_symm_apply _
  exact h _ RamifiedChecks.primeSupport_full

def RamifiedChecks.oneWeight : RamifiedChecks.P →₀ ℚ := Finsupp.single RamifiedChecks.p 2
theorem RamifiedChecks.support_at (t : RamifiedChecks.oneWeight.support) : primeSupport RamifiedChecks.q t.1 = Set.univ := by
  have ht : t.1 = RamifiedChecks.p := by simpa [RamifiedChecks.oneWeight] using t.2
  rw [ht, RamifiedChecks.primeSupport_full]
def RamifiedChecks.components (t : RamifiedChecks.oneWeight.support) :
    CohomologyWithSupport ℚ (a3b4_an RamifiedChecks.q) (primeSupport RamifiedChecks.q t.1) 0 :=
  (RamifiedChecks.support_at t).symm ▸ (RamifiedChecks.wholeEquiv (a3b4_an RamifiedChecks.q) 0).symm
    (cohomologyUnitZero ℚ (a3b4_an RamifiedChecks.q))
theorem RamifiedChecks.components_forget (t : RamifiedChecks.oneWeight.support) :
    forgetSupport ℚ (a3b4_an RamifiedChecks.q) (primeSupport RamifiedChecks.q t.1) 0 (RamifiedChecks.components t) =
      cohomologyUnitZero ℚ (a3b4_an RamifiedChecks.q) := by
  have h (S : Set (a3b4_an RamifiedChecks.q)) (hS : S = Set.univ) :
      forgetSupport ℚ (a3b4_an RamifiedChecks.q) S 0
        (hS.symm ▸ (RamifiedChecks.wholeEquiv (a3b4_an RamifiedChecks.q) 0).symm
          (cohomologyUnitZero ℚ (a3b4_an RamifiedChecks.q))) =
        cohomologyUnitZero ℚ (a3b4_an RamifiedChecks.q) := by
    subst S
    exact (RamifiedChecks.wholeEquiv (a3b4_an RamifiedChecks.q) 0).apply_symm_apply _
  exact h _ (RamifiedChecks.support_at t)

theorem RamifiedChecks.assembled_absolute :
    forgetSupport ℚ (a3b4_an RamifiedChecks.q) (a3b4_cycleSupport RamifiedChecks.q (collectedCycle RamifiedChecks.oneWeight)) 0
      (assembledClass RamifiedChecks.q RamifiedChecks.oneWeight 0 RamifiedChecks.components) =
      (2 : ℚ) • cohomologyUnitZero ℚ (a3b4_an RamifiedChecks.q) := by
  rw [assembledClass, SupportedClasses.forget_weightedSum_aux]
  let t : RamifiedChecks.oneWeight.support := ⟨RamifiedChecks.p, by simp [RamifiedChecks.oneWeight]⟩
  letI : Unique RamifiedChecks.oneWeight.support := {
    default := t
    uniq := fun s => by
      apply Subtype.ext
      change s.1 = RamifiedChecks.p
      simpa [RamifiedChecks.oneWeight] using s.2 }
  rw [Fintype.sum_unique]
  rw [RamifiedChecks.components_forget]
  congr 1
  have ht : (default : RamifiedChecks.oneWeight.support).1 = RamifiedChecks.p := by
    simpa [RamifiedChecks.oneWeight] using (default : RamifiedChecks.oneWeight.support).2
  rw [ht]
  simp [RamifiedChecks.oneWeight]

/-- Dropping a surviving coefficient changes the absolute image of the actual assembly.
Source: Hatcher, Algebraic Topology, §3.1; `SupportedClasses.forget_weightedSum_aux`. -/
theorem assembled_forget_wrong_weight :
    forgetSupport ℚ (a3b4_an RamifiedChecks.q) (a3b4_cycleSupport RamifiedChecks.q (collectedCycle RamifiedChecks.oneWeight)) 0
      (assembledClass RamifiedChecks.q RamifiedChecks.oneWeight 0 RamifiedChecks.components) ≠ cohomologyUnitZero ℚ (a3b4_an RamifiedChecks.q) := by
  rw [RamifiedChecks.assembled_absolute]
  intro h
  have hh : ((2 : ℚ) - 1) • cohomologyUnitZero ℚ (a3b4_an RamifiedChecks.q) = 0 := by
    rw [sub_smul, one_smul, h, sub_self]
  norm_num at hh
  exact cohomologyUnitZero_ne_zero ℚ (a3b4_an RamifiedChecks.q) hh

example : forgetSupport ℚ (a3b4_an RamifiedChecks.q) (a3b4_cycleSupport RamifiedChecks.q (collectedCycle RamifiedChecks.oneWeight)) 0
    (assembledClass RamifiedChecks.q RamifiedChecks.oneWeight 0 RamifiedChecks.components) ≠ cohomologyUnitZero ℚ (a3b4_an RamifiedChecks.q) :=
  assembled_forget_wrong_weight

local instance : Unique ((Fin 0 → ℂ) × (Fin 0 → ℂ)) where
  default := (0, 0)
  uniq _ := Subsingleton.elim _ _

def RamifiedChecks.pointNormalChart : OpenPartialHomeomorph RamifiedChecks.CP ((Fin 0 → ℂ) × (Fin 0 → ℂ)) :=
  (Homeomorph.homeomorphOfUnique _ _).toOpenPartialHomeomorph

theorem RamifiedChecks.one_cycle : collectedCycle RamifiedChecks.oneWeight =
    Function.locallyFinsuppWithin.single RamifiedChecks.p (2 : ℚ) := by
  simp [collectedCycle, RamifiedChecks.oneWeight]
theorem RamifiedChecks.one_support : a3b4_cycleSupport RamifiedChecks.q (collectedCycle RamifiedChecks.oneWeight) = Set.univ := by
  rw [RamifiedChecks.one_cycle]
  ext x
  have hx : x.underlying = RamifiedChecks.p := congrArg Point.underlying (Subsingleton.elim x RamifiedChecks.pt)
  simp [a3b4_cycleSupport, hx]
theorem RamifiedChecks.one_multiplicity : a3b4_multiplicity RamifiedChecks.q (collectedCycle RamifiedChecks.oneWeight) RamifiedChecks.pt = 2 := by
  rw [RamifiedChecks.one_cycle]
  have hlocal : ∃ U : Set RamifiedChecks.CP, IsOpen U ∧ RamifiedChecks.pt ∈ U ∧
      U ∩ a3b4_cycleSupport RamifiedChecks.q (Function.locallyFinsuppWithin.single RamifiedChecks.p (2 : ℚ)) ⊆
        Point.underlying ⁻¹' closure ({RamifiedChecks.p} : Set RamifiedChecks.P) := by
    refine ⟨Set.univ, isOpen_univ, Set.mem_univ _, ?_⟩
    intro z hz
    have he : z.underlying = RamifiedChecks.p := congrArg Point.underlying (Subsingleton.elim z RamifiedChecks.pt)
    rw [Set.mem_preimage, he]
    exact subset_closure (Set.mem_singleton RamifiedChecks.p)
  have hs : (a3b2_support_finite
      (Function.locallyFinsuppWithin.single RamifiedChecks.p (2 : ℚ))).toFinset = {RamifiedChecks.p} := by
    ext z
    simp [Subsingleton.elim RamifiedChecks.p (default : RamifiedChecks.P)]
  unfold a3b4_multiplicity
  rw [hs, Finset.sum_singleton, ite_eq_left hlocal]
  simp
theorem RamifiedChecks.zero_not_normalized :
    ¬ a3b4_IsCycleClass RamifiedChecks.q (collectedCycle RamifiedChecks.oneWeight) 0 0 := by
  intro hc
  have hflat : ∀ z ∈ RamifiedChecks.pointNormalChart.source,
      z ∈ a3b4_cycleSupport RamifiedChecks.q (collectedCycle RamifiedChecks.oneWeight) ↔ (RamifiedChecks.pointNormalChart z).2 = 0 := by
    intro z _
    rw [RamifiedChecks.one_support]
    exact ⟨fun _ => Subsingleton.elim _ _, fun _ => Set.mem_univ _⟩
  have he : a3b4_IsHolChart RamifiedChecks.q RamifiedChecks.pointNormalChart := by
    constructor <;> intro j <;> exact Fin.elim0 j
  obtain ⟨W, hW, hWo, hxW, hnorm⟩ := hc 0 RamifiedChecks.pointNormalChart hflat RamifiedChecks.pt
    (by simp [RamifiedChecks.pointNormalChart]) (by rw [RamifiedChecks.one_support]; trivial) he
  rw [map_zero, RamifiedChecks.one_multiplicity] at hnorm
  have hn := HodgeLean.RealDefs.chartNormalProjectionCoclass_ne_zero
    (Fin 0 → ℂ) 0 RamifiedChecks.pointNormalChart _ hflat hWo hW hxW (Subsingleton.elim _ _)
  exact hn ((smul_eq_zero.mp hnorm.symm).resolve_left (by norm_num))

/-- A regular separated nonzero prime with weight two cannot use the unit-weight assembly.
Source: Fulton, Intersection Theory, second edition, §19.1. -/
theorem assembled_normalized_on_locus_wrong_unit :
    RamifiedChecks.pt ∈ regularSeparatedLocus RamifiedChecks.q RamifiedChecks.oneWeight 0 ∧
    forgetSupport ℚ (a3b4_an RamifiedChecks.q) (a3b4_cycleSupport RamifiedChecks.q (collectedCycle RamifiedChecks.oneWeight)) 0
      (assembledClass RamifiedChecks.q RamifiedChecks.oneWeight 0 RamifiedChecks.components) ≠ cohomologyUnitZero ℚ (a3b4_an RamifiedChecks.q) := by
  refine ⟨?_, assembled_forget_wrong_weight⟩
  let t : RamifiedChecks.oneWeight.support := ⟨RamifiedChecks.p, by simp [RamifiedChecks.oneWeight]⟩
  refine ⟨t, ?_, ?_, 0, RamifiedChecks.pointNormalChart, ?_, ?_, ?_⟩
  · rw [RamifiedChecks.primeSupport_full]
    trivial
  · intro s hst hs
    have hsp : s.1 = RamifiedChecks.p := by simpa [RamifiedChecks.oneWeight] using s.2
    exact hst (Subtype.ext hsp)
  · constructor <;> intro j <;> exact Fin.elim0 j
  · simp [RamifiedChecks.pointNormalChart]
  · intro z hz
    rw [RamifiedChecks.primeSupport_full]
    exact ⟨fun _ => Subsingleton.elim _ _, fun _ => trivial⟩

example : RamifiedChecks.pt ∈ regularSeparatedLocus RamifiedChecks.q RamifiedChecks.oneWeight 0 ∧
    forgetSupport ℚ (a3b4_an RamifiedChecks.q) (a3b4_cycleSupport RamifiedChecks.q (collectedCycle RamifiedChecks.oneWeight)) 0
      (assembledClass RamifiedChecks.q RamifiedChecks.oneWeight 0 RamifiedChecks.components) ≠ cohomologyUnitZero ℚ (a3b4_an RamifiedChecks.q) :=
  assembled_normalized_on_locus_wrong_unit

example : RamifiedChecks.pt ∈ regularSeparatedLocus RamifiedChecks.q RamifiedChecks.oneWeight 0 ∧
    ¬ a3b4_IsCycleClass RamifiedChecks.q (collectedCycle RamifiedChecks.oneWeight) 0 0 :=
  ⟨assembled_normalized_on_locus_wrong_unit.1, RamifiedChecks.zero_not_normalized⟩

-- An actual affine curve morphism and its nonreduced zero-fibre algebra.
def RamifiedChecks.squareHom : Polynomial ℂ →+* Polynomial ℂ :=
  Polynomial.eval₂RingHom Polynomial.C (Polynomial.X ^ 2)
def RamifiedChecks.squareCurve : Spec (CommRingCat.of (Polynomial ℂ)) ⟶
    Spec (CommRingCat.of (Polynomial ℂ)) := Spec.map (CommRingCat.ofHom RamifiedChecks.squareHom)
abbrev RamifiedChecks.squareFibre := Polynomial ℂ ⧸ Ideal.span {(Polynomial.X : Polynomial ℂ) ^ 2}

example : RamifiedChecks.squareHom Polynomial.X = (Polynomial.X : Polynomial ℂ) ^ 2 := by
  simp [RamifiedChecks.squareHom]

example : (Ideal.span {(Polynomial.X : Polynomial ℂ)}).map RamifiedChecks.squareHom =
    Ideal.span {(Polynomial.X : Polynomial ℂ) ^ 2} := by
  rw [Ideal.map_span, Set.image_singleton]
  simp [RamifiedChecks.squareHom]

example : Module.length ℂ RamifiedChecks.squareFibre = (2 : ℕ∞) := by
  haveI : Module.Finite ℂ RamifiedChecks.squareFibre :=
    (Polynomial.monic_X.pow 2 : (Polynomial.X ^ 2 : Polynomial ℂ).Monic).finite_quotient
  rw [Module.length_eq_finrank, finrank_quotient_span_eq_natDegree]
  simp

example : (TopPair.Hom.fst (isolatedPairMap
    (TopCat.ofHom ⟨fun z : ℂ => z ^ 2, by fun_prop⟩) Set.univ 0
    (by intro z _ hz; simpa using hz))) ⟨(2 : ℂ), by trivial⟩ = (4 : ℂ) := by
  change (2 : ℂ) ^ 2 = 4
  norm_num

def RamifiedChecks.originIdeal : Ideal (Polynomial ℂ) := RingHom.ker (Polynomial.evalRingHom (0 : ℂ))
local instance : RamifiedChecks.originIdeal.IsPrime := RingHom.ker_isPrime _
theorem RamifiedChecks.origin_eq : RamifiedChecks.originIdeal = Ideal.span {(Polynomial.X : Polynomial ℂ)} := by
  simpa [RamifiedChecks.originIdeal] using Polynomial.ker_evalRingHom (0 : ℂ)
theorem RamifiedChecks.origin_ne_bot : RamifiedChecks.originIdeal ≠ ⊥ := by
  rw [RamifiedChecks.origin_eq, ne_eq, Ideal.span_singleton_eq_bot]
  exact Polynomial.X_ne_zero
abbrev RamifiedChecks.localOrigin := Localization.AtPrime RamifiedChecks.originIdeal
local instance : IsDiscreteValuationRing RamifiedChecks.localOrigin :=
  IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain _ RamifiedChecks.origin_ne_bot _
def RamifiedChecks.localFibreIdeal : Ideal RamifiedChecks.localOrigin :=
  (RamifiedChecks.originIdeal.map RamifiedChecks.squareHom).map (algebraMap (Polynomial ℂ) RamifiedChecks.localOrigin)
theorem RamifiedChecks.local_fibre_ideal : RamifiedChecks.localFibreIdeal = IsLocalRing.maximalIdeal RamifiedChecks.localOrigin ^ 2 := by
  have hs : RamifiedChecks.originIdeal.map RamifiedChecks.squareHom = RamifiedChecks.originIdeal ^ 2 := by
    rw [RamifiedChecks.origin_eq, Ideal.map_span, Set.image_singleton, Ideal.span_singleton_pow]
    simp [RamifiedChecks.squareHom]
  rw [RamifiedChecks.localFibreIdeal, hs, Ideal.map_pow, IsLocalization.AtPrime.map_eq_maximalIdeal]
abbrev RamifiedChecks.actualLocalFibre := RamifiedChecks.localOrigin ⧸ RamifiedChecks.localFibreIdeal
local instance : Nontrivial RamifiedChecks.actualLocalFibre := by
  apply Ideal.Quotient.nontrivial_iff.mpr
  rw [RamifiedChecks.local_fibre_ideal]
  exact ne_top_of_le_ne_top (IsLocalRing.maximalIdeal.isMaximal RamifiedChecks.localOrigin).ne_top
    (Ideal.pow_le_self (by norm_num))
local instance : IsLocalRing RamifiedChecks.actualLocalFibre :=
  IsLocalRing.of_surjective' (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective

-- The square map's actual localized fibre, with its nilpotents, has self-length two.
example : Module.length RamifiedChecks.actualLocalFibre RamifiedChecks.actualLocalFibre = (2 : ℕ∞) := by
  rw [← Module.length_eq_of_surjective (R := RamifiedChecks.actualLocalFibre) (S := RamifiedChecks.localOrigin)
    Ideal.Quotient.mk_surjective]
  change Module.length RamifiedChecks.localOrigin (RamifiedChecks.localOrigin ⧸ RamifiedChecks.localFibreIdeal) = 2
  rw [RamifiedChecks.local_fibre_ideal]
  exact IsDiscreteValuationRing.length_quotient_pow_maximalIdeal RamifiedChecks.localOrigin 2

example : RamifiedChecks.squareCurve ≠ 𝟙 _ := by
  intro h
  have hh : CommRingCat.ofHom RamifiedChecks.squareHom = 𝟙 (CommRingCat.of (Polynomial ℂ)) :=
    Spec.map_injective (by
      change Spec.map (CommRingCat.ofHom RamifiedChecks.squareHom) = _ at h
      simpa only [← Spec.map_id] using h)
  have hx := congrArg (fun h : CommRingCat.of (Polynomial ℂ) ⟶
      CommRingCat.of (Polynomial ℂ) => h.hom Polynomial.X) hh
  have hd := congrArg Polynomial.natDegree hx
  have hx2 : RamifiedChecks.squareHom Polynomial.X = Polynomial.X ^ 2 := by simp [RamifiedChecks.squareHom]
  simp only [CommRingCat.hom_ofHom, CommRingCat.hom_id, RingHom.id_apply,
    Polynomial.natDegree_X] at hd
  rw [hx2] at hd
  norm_num at hd

-- Squaring on the actual point-complement pair, with its punctured map.
def RamifiedChecks.squarePair : pointComplementPair (0 : ℂ) ⟶ pointComplementPair (0 : ℂ) :=
  TopPair.ofHom
    (TopCat.ofHom ⟨fun z : ℂ => z ^ (2 : ℕ), by fun_prop⟩)
    (TopCat.ofHom ⟨fun z => ⟨z.1 ^ (2 : ℕ), pow_ne_zero _ z.2⟩, by fun_prop⟩)
    (by ext; rfl)

theorem RamifiedChecks.square_pair_degree :
    relativeHomologyMap ℤ (2 : ℕ) RamifiedChecks.squarePair
      (HodgeLean.Foundations.Program.b6m_surfaceLocalClass ℤ (0 : ℂ)) =
    (2 : ℤ) • HodgeLean.Foundations.Program.b6m_surfaceLocalClass ℤ (0 : ℂ) := by
  obtain ⟨n, hn⟩ :=
    (HodgeLean.Foundations.Program.b6m_surfaceLocalClass_smul_bijective ℤ (0 : ℂ)).2
      (relativeHomologyMap ℤ (2 : ℕ) RamifiedChecks.squarePair
        (HodgeLean.Foundations.Program.b6m_surfaceLocalClass ℤ (0 : ℂ)))
  have hn' : relativeHomologyMap ℤ (2 : ℕ) RamifiedChecks.squarePair
      (HodgeLean.Foundations.Program.b6m_surfaceLocalClass ℤ (0 : ℂ)) =
      n • HodgeLean.Foundations.Program.b6m_surfaceLocalClass ℤ (0 : ℂ) := by
    rw [← int_smul_eq_zsmul (ModuleCat.isModule _) n]
    exact hn.symm
  have h := HodgeLean.Foundations.Program.s2v_l1b_action_deck_local_sign
    RamifiedChecks.squarePair (fun z : ℂ => (2 : ℂ) * z) (by fun_prop) ?_ (2 : ℤ) ?_ n hn'
  · rw [hn', ← h]
  · intro z
    change Complex.exp ((2 : ℂ) * z) = Complex.exp z ^ (2 : ℕ)
    simpa only [nsmul_eq_mul, Nat.cast_ofNat] using Complex.exp_nat_mul z (2 : ℕ)
  · intro z
    push_cast
    ring

/-- Squaring has homological local degree two on the integral source RamifiedChecks.generator.
Source: Hatcher, Algebraic Topology, §2.2; logarithmic lift z ↦ 2z. -/
theorem finite_flat_local_degree_square_homology :
    relativeHomologyMap ℤ (2 : ℕ) RamifiedChecks.squarePair
      (HodgeLean.Foundations.Program.b6m_surfaceLocalClass ℤ (0 : ℂ)) =
    (2 : ℤ) • HodgeLean.Foundations.Program.b6m_surfaceLocalClass ℤ (0 : ℂ) :=
  RamifiedChecks.square_pair_degree

example := finite_flat_local_degree_square_homology

local instance : Nontrivial RamifiedChecks.squareFibre := by
  haveI : Module.Finite ℂ RamifiedChecks.squareFibre :=
    (Polynomial.monic_X.pow (2 : ℕ) : (Polynomial.X ^ (2 : ℕ) : Polynomial ℂ).Monic).finite_quotient
  apply (Module.length_pos_iff (R := ℂ)).mp
  rw [Module.length_eq_finrank, finrank_quotient_span_eq_natDegree]
  norm_num

/-- The doubled origin is not flat over the affine line: X² kills its unit.
Source: Stacks Project, Tag 00HD; flat modules over a domain are torsion free. -/
theorem finite_flat_local_degree_nonflat_exclusion :
    ¬ Module.Flat (Polynomial ℂ) RamifiedChecks.squareFibre := by
  intro hf
  letI := hf
  have hi := Module.Flat.isSMulRegular_of_isRegular
    (M := RamifiedChecks.squareFibre) (isRegular_iff_ne_zero.mpr
      (pow_ne_zero (2 : ℕ) (Polynomial.X_ne_zero (R := ℂ))))
  have hz : ((Polynomial.X : Polynomial ℂ) ^ (2 : ℕ)) • (1 : RamifiedChecks.squareFibre) =
      ((Polynomial.X : Polynomial ℂ) ^ (2 : ℕ)) • (0 : RamifiedChecks.squareFibre) := by
    rw [smul_zero, Algebra.smul_def, mul_one]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
  exact one_ne_zero (hi hz)

example : ¬ Module.Flat (Polynomial ℂ) RamifiedChecks.squareFibre :=
  finite_flat_local_degree_nonflat_exclusion

#print axioms finite_flat_local_degree_square_homology
#print axioms finite_flat_local_degree_nonflat_exclusion

end AlgebraicGeometry.SingularCycles
