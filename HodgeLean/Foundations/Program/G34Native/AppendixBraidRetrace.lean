module

public import HodgeLean.Foundations.Program.G34Native.AppendixCellsClosedLift

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicTopology AlgebraicTopology.Singular
open HodgeLean.Papers HodgeLean.RealDefs HodgeLean.Adapters
open HodgeLean.Foundations.Program
open HodgeLean.Foundations.Program.G34Native.MarkedReferenceAppendixCells
open HodgeLean.Foundations.WeilHermitian

namespace HodgeLean.Foundations.Program.G34Native

open MarkedFullBaseGlobalSheet (centreCover centreInfinity referenceParameter)
open MarkedFullBaseTransportedSlitsChecks (poweredAppendixClasses)

local notation "C₀" => markedPrintedCover printedCoverBase
local notation "Cref" => centreCover referenceParameter
set_option quotPrecheck false in
local notation "Π" => FundamentalGroup (Cref).puncturedBase (centreInfinity referenceParameter)
local notation "Π₀" => FundamentalGroup (GaloisCurveCover.puncturedBase C₀) appendixBasepoint
local notation "V" => (Fin 6 → ParabolicK)
local notation "T" => printedCoverParabolicTuple printedCoverBase
local notation "edgeAt" t => (Sum.inr (Sum.inl (t, 1)) :
  hg2_Edge PrintedReflectionGroup 20)
set_option quotPrecheck false in
local notation "pull" => FundamentalGroup.map
  ⟨referenceMove.symm, referenceMove.symm.continuous⟩ (centreInfinity referenceParameter)

private theorem mapOfEq_homeomorph_inverse {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y) {a : X} {b : Y}
    (h : e a = b) (k : e.symm b = a) (q : FundamentalGroup X a) :
    FundamentalGroup.mapOfEq ⟨e.symm, e.symm.continuous⟩ k
      (FundamentalGroup.mapOfEq ⟨e, e.continuous⟩ h q) = q := by
  obtain ⟨p, hp⟩ := Path.Homotopic.Quotient.mk_surjective q.toPath
  have hq : FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p) = q :=
    congrArg FundamentalGroup.fromPath hp
  rw [← hq, FundamentalGroup.mapOfEq_apply, FundamentalGroup.mapOfEq_apply]
  change FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
    ((((p.map e.continuous).cast h.symm h.symm).map e.symm.continuous).cast k.symm k.symm)) = _
  exact congrArg (fun p : Path a a ↦ FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p))
    (Path.ext (funext fun s ↦ e.symm_apply_apply (p s)))

private theorem mapOfEq_rfl {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (a : X) (q : FundamentalGroup X a) :
    FundamentalGroup.mapOfEq f rfl q = FundamentalGroup.map f a q := by
  rw [FundamentalGroup.mapOfEq_apply, Path.Homotopic.Quotient.cast_rfl_rfl] <;> rfl

private theorem tupleEquiv_mk {S U : Fin 20 → Matrix (Fin 6) (Fin 6) ParabolicK}
    (h : S = U) (a : Fin 20 → Fin 6 → ParabolicK) (ha : a ∈ pc_Z S) (hb : a ∈ pc_Z U) :
    parabolicTupleEqEquiv h (Submodule.Quotient.mk ⟨a, ha⟩) =
      Submodule.Quotient.mk ⟨a, hb⟩ := by
  subst U
  rfl

private theorem cocycle_comp {G H W : Type*} [Group G] [Group H] [AddCommGroup W]
    (f : G →* H) (ρ : H →* Multiplicative (AddAut W)) (u : H → W)
    (hu : ∀ a b, u (a * b) = u a + (ρ a).toAdd (u b)) (a b : G) :
    (u ∘ f) (a * b) = (u ∘ f) a + ((ρ.comp f) a).toAdd ((u ∘ f) b) :=
  (congrArg u (map_mul f a b)).trans (hu (f a) (f b))

set_option maxHeartbeats 400000 in
/-- On a two-arc retrace, the integral edge cycle gives both the singular class of the
tracing loop and the signed factor character in the reference-fibre coordinates.
Source: G34 v1.5, §7, Proposition 7.1 Step 3 and Lemma 7.2 with Figure 1
(checked against source); the three Appendix closed-lift comparisons. -/
theorem appendix_cells_slot_reading_retrace
    (A : AppendixCells) (hv : Function.Injective A.cells.vert)
    (he : hg8_Cells (Subtype.val ⁻¹' hg8_skel0 A.cells : Set (hg8_skel1 A.cells))
      hg8_Iends (hg8_edge1 A.cells))
    (ht : hg8_Cells (hg8_skel1 A.cells) hg8_bd A.cells.tri)
    (x : WithJ (HQ ((printedCurveFactor C₀).fiber C₀).X 1)
      ⟨((printedCurveFactor C₀).fiber C₀).W.J, ((printedCurveFactor C₀).fiber C₀).W.J_sq⟩)
    (p : pc_Z printedParabolicTuple)
    (hp : A.coordinatesOf hv he ht x =
      printedParabolicBasis.equivFun (Submodule.Quotient.mk p))
    (ρ : Π →* Multiplicative (AddAut V)) (u : Π → V)
    (hu : (∀ a b, u (a * b) = u a + (ρ a).toAdd (u b)) ∧
      (∀ t v, (ρ (poweredAppendixClasses t)).toAdd v = (printedParabolicTuple t).mulVec v) ∧
      (∀ t, u (poweredAppendixClasses t) = pc_c printedParabolicTuple p.val t))
    (γ : Π) (t t' : Fin 20)
    (hγ : FundamentalGroup.fromPath ⟦(A.base.arc t).trans (A.base.arc t').symm⟧ = pull γ)
    (hfix : (C₀).puncturedMap_isQuotientCoveringMap.isCoveringMap.monodromy
      ⟦(A.base.arc t).trans (A.base.arc t').symm⟧ A.sheet = A.sheet)
    (loop : C(UnitAddCircle, (C₀).C))
    (hloop : ∀ s : unitInterval,
      loop (((s : ℝ) / 2 : ℝ) : UnitAddCircle) = A.cells.edge (edgeAt t) s ∧
      loop (((1 + (s : ℝ)) / 2 : ℝ) : UnitAddCircle) =
        A.cells.edge (edgeAt t') (unitInterval.symm s)) :
    ∃ z : LinearMap.ker (hg2_bd1 ℤ (C₀).root),
      z.val = Finsupp.single (edgeAt t) 1 - Finsupp.single (edgeAt t') 1 ∧
      hg8_H1map A.cells (Submodule.Quotient.mk z) =
        ((SingularChainComplex ℤ (TopCat.of (C₀).C)).sc 1).moduleCatHomologyClass
          (loopCycle ℤ loop) ∧
      ∀ z' : hg2_H1 ℤ (C₀).root,
        hg8_H1map A.cells z' =
          ((SingularChainComplex ℤ (TopCat.of (C₀).C)).sc 1).moduleCatHomologyClass
            (loopCycle ℤ loop) →
        -printedRootFunctional (u γ) =
          (printedCurveFactor C₀).cellularKCharacters C₀ A.cells hv he ht x z' := by
  obtain ⟨z, hz⟩ := (appendix_cells_closed_lift_cycle A hv t t' hfix).2
  have hsing := (appendix_cells_closed_lift_period A hv he ht t t' z hz loop hloop).1
  refine ⟨z, hz, hsing, fun z' hz' ↦ ?_⟩
  have hcycle : z' = Submodule.Quotient.mk z :=
    (attached_H1_comparison A.cells hv he ht).injective (hz'.trans hsing.symm)
  rw [hcycle]
  let f := FundamentalGroup.mapOfEq ⟨referenceMove, referenceMove.continuous⟩
    (referenceMove.apply_symm_apply (centreInfinity referenceParameter))
  have hf (q : Π) : f (pull q) = q := by
    rw [← mapOfEq_rfl]
    exact mapOfEq_homeomorph_inverse referenceMove.symm rfl
      (referenceMove.apply_symm_apply (centreInfinity referenceParameter)) q
  have hclass (i : Fin 20) : f (appendixBaseClasses i) = poweredAppendixClasses i :=
    hf _
  let p' : pc_Z T := ⟨p.val, by simpa only [printedCoverParabolicTuple_base] using p.property⟩
  have hp' : parabolicTupleEqEquiv printedCoverParabolicTuple_base
      (Submodule.Quotient.mk p') = Submodule.Quotient.mk p :=
    tupleEquiv_mk printedCoverParabolicTuple_base p.val p'.property p.property
  have hρ₀ (i : Fin 20) (v : V) :
      ((ρ.comp f) (appendixBaseClasses i)).toAdd v = (T i).mulVec v := by
    change (ρ (f (appendixBaseClasses i))).toAdd v = (T i).mulVec v
    rw [hclass, printedCoverParabolicTuple_base]
    exact hu.2.1 i v
  have hp₀ (i : Fin 20) : (u ∘ f) (appendixBaseClasses i) = pc_c T p'.val i := by
    change u (f (appendixBaseClasses i)) = pc_c T p.val i
    rw [hclass, printedCoverParabolicTuple_base]
    exact hu.2.2 i
  have hshapiro := appendix_cells_closed_lift_shapiro A t t' z hz p' (ρ.comp f) (u ∘ f)
    (cocycle_comp f ρ u hu.1) hρ₀ hp₀
  let δ : Π₀ := FundamentalGroup.fromPath ⟦(A.base.arc t).trans (A.base.arc t').symm⟧
  have hδ : δ = pull γ := hγ
  have hread : (u ∘ f) δ = u γ :=
    (congrArg (u ∘ f) hδ).trans (congrArg u (hf γ))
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
  have hchar := congrArg (fun g ↦ g (Submodule.Quotient.mk z))
    (printedFactorCellularEquiv_character C₀
      (markedPrintedGeometricPrymFamily.nielsen printedCoverBase) A.cells hv he ht A.deck x)
  change printedRootCharacter (C₀).root (geometric x) (Submodule.Quotient.mk z) = _ at hchar
  rw [hcoord] at hchar
  exact (congrArg (fun v : V ↦ -printedRootFunctional v) hread).symm.trans
    (hshapiro.symm.trans hchar)

#print axioms appendix_cells_slot_reading_retrace

end HodgeLean.Foundations.Program.G34Native
