module

public import HodgeLean.Foundations.Program.G34Native.AppendixCellsArcLift
public import HodgeLean.Foundations.Program.G34Native.AttachedPeriodComparison
public import HodgeLean.Foundations.Program.G34Native.PrintedRootCharacter
import Mathlib.Topology.Homotopy.Lifting
public import HodgeLean.Foundations.Program.CellularLoopPeriods

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicTopology AlgebraicTopology.Singular Matrix
open HodgeLean.Foundations.Program
open HodgeLean.Foundations.Program.G34Native.MarkedReferenceAppendixCells
open scoped Manifold ContDiff

namespace HodgeLean.Foundations.Program.G34Native.AppendixCellsClosedLiftProofs

local notation "C₀" => markedPrintedCover printedCoverBase
local notation "edgeAt" t => (Sum.inr (Sum.inl (t, 1)) :
  hg2_Edge PrintedReflectionGroup 20)
local notation "Π₀" => FundamentalGroup (GaloisCurveCover.puncturedBase C₀) appendixBasepoint
local notation "V" => (Fin 6 → ParabolicK)
local notation "T" => printedCoverParabolicTuple printedCoverBase

set_option maxHeartbeats 400000 in
theorem appendix_cells_closed_lift_cycle_aux
    (A : AppendixCells) (hv : Function.Injective A.cells.vert)
    (t t' : Fin 20)
    (hfix : (C₀).puncturedMap_isQuotientCoveringMap.isCoveringMap.monodromy
      ⟦(A.base.arc t).trans (A.base.arc t').symm⟧ A.sheet = A.sheet) :
    A.cells.edge (edgeAt t) 1 = A.cells.edge (edgeAt t') 1 ∧
      ∃ z : LinearMap.ker (hg2_bd1 ℤ (C₀).root),
        z.val = Finsupp.single (edgeAt t) 1 - Finsupp.single (edgeAt t') 1 := by
  let cov := (C₀).puncturedMap_isQuotientCoveringMap.isCoveringMap
  let P : @Path (C₀).puncturedBase _ appendixBasepoint A.base.other := A.base.arc t
  let Q : @Path (C₀).puncturedBase _ appendixBasepoint A.base.other := A.base.arc t'
  have hfix' : cov.monodromy
      ((Path.Homotopic.Quotient.mk P).trans (Path.Homotopic.Quotient.mk Q.symm))
      A.sheet = A.sheet := hfix
  have hend : cov.monodromy ⟦P⟧ A.sheet = cov.monodromy ⟦Q⟧ A.sheet :=
    (cov.monodromy_bijective ⟦Q.symm⟧).injective
      ((cov.monodromy_trans_apply ⟦P⟧ ⟦Q.symm⟧ A.sheet).symm.trans
        (hfix'.trans (hg3_transport_retrace cov Q A.sheet).symm))
  obtain ⟨L, hL, -⟩ := appendix_cells_arc_lift_punctured A t
  obtain ⟨M, hM, -⟩ := appendix_cells_arc_lift_punctured A t'
  have hpunc : (cov.monodromy ⟦P⟧ A.sheet : (C₀).puncturedSurface) =
      (cov.monodromy ⟦Q⟧ A.sheet : (C₀).puncturedSurface) :=
    congrArg Subtype.val hend
  have heq : A.cells.edge (edgeAt t) 1 = A.cells.edge (edgeAt t') 1 :=
    ((hL 1).symm.trans (congrArg Subtype.val L.target)).trans
      ((congrArg Subtype.val hpunc).trans ((congrArg Subtype.val M.target).symm.trans (hM 1)))
  have htarget : hg2_tgt (C₀).root (edgeAt t) = hg2_tgt (C₀).root (edgeAt t') :=
    hv (((A.cells.ends _).2.symm.trans heq).trans (A.cells.ends _).2)
  refine ⟨heq, ⟨_, LinearMap.mem_ker.mpr ?_⟩, rfl⟩
  simp only [map_sub, hg2_bd1, LinearMap.sub_apply, Finsupp.lmapDomain_apply,
    Finsupp.mapDomain_single, hg2_src, htarget, sub_self]

set_option maxHeartbeats 400000 in
theorem appendix_cells_closed_lift_period_aux
    (A : AppendixCells) (hv : Function.Injective A.cells.vert)
    (he : hg8_Cells (Subtype.val ⁻¹' hg8_skel0 A.cells : Set (hg8_skel1 A.cells))
      hg8_Iends (hg8_edge1 A.cells))
    (ht : hg8_Cells (hg8_skel1 A.cells) hg8_bd A.cells.tri)
    (t t' : Fin 20) (z : LinearMap.ker (hg2_bd1 ℤ (C₀).root))
    (hz : z.val = Finsupp.single (edgeAt t) 1 - Finsupp.single (edgeAt t') 1)
    (loop : C(UnitAddCircle, (C₀).C))
    (hloop : ∀ s : unitInterval,
      loop (((s : ℝ) / 2 : ℝ) : UnitAddCircle) = A.cells.edge (edgeAt t) s ∧
      loop (((1 + (s : ℝ)) / 2 : ℝ) : UnitAddCircle) =
        A.cells.edge (edgeAt t') (unitInterval.symm s)) :
    hg8_H1map A.cells (Submodule.Quotient.mk z) =
        ((SingularChainComplex ℤ (TopCat.of (C₀).C)).sc 1).moduleCatHomologyClass
          (HodgeLean.Adapters.loopCycle ℤ loop) ∧
      ∀ γ : b3_SmoothLoop ℂ (C₀).C,
        b6m_loopClass (C₀).C γ =
            ((SingularChainComplex ℤ (TopCat.of (C₀).C)).sc 1).moduleCatHomologyClass
              (HodgeLean.Adapters.loopCycle ℤ loop) →
          attachedPeriodEquiv C₀ A.cells hv he ht (Submodule.Quotient.mk z) =
            b3_latticePeriod ℂ (C₀).C γ := by
  refine ⟨hg8_H1map_two_edge_loop A.cells (edgeAt t) (edgeAt t') z hz loop hloop, ?_⟩
  intro γ hγ
  rw [attachedPeriodEquiv_apply]
  exact hg8_period_two_edge_loop (C₀).C A.cells (edgeAt t) (edgeAt t') z hz loop hloop γ hγ

set_option maxHeartbeats 400000 in
private theorem prefixPath_mul (A : AppendixCells) (i j : Fin 20) :
    FundamentalGroup.fromPath ⟦(A.base.arc i).trans (A.base.arc j).symm⟧ *
        FundamentalGroup.fromPath ⟦(A.base.arc 0).trans (A.base.arc i).symm⟧ =
      FundamentalGroup.fromPath ⟦(A.base.arc 0).trans (A.base.arc j).symm⟧ := by
  let P : Path.Homotopic.Quotient appendixBasepoint A.base.other := ⟦A.base.arc 0⟧
  let Q : Path.Homotopic.Quotient appendixBasepoint A.base.other := ⟦A.base.arc i⟧
  let R : Path.Homotopic.Quotient appendixBasepoint A.base.other := ⟦A.base.arc j⟧
  change FundamentalGroup.fromPath ((P.trans Q.symm).trans (Q.trans R.symm)) =
    FundamentalGroup.fromPath (P.trans R.symm)
  have hpath : (P.trans Q.symm).trans (Q.trans R.symm) = P.trans R.symm :=
    calc
      _ = P.trans (Q.symm.trans (Q.trans R.symm)) :=
        Path.Homotopic.Quotient.trans_assoc P Q.symm (Q.trans R.symm)
      _ = P.trans ((Q.symm.trans Q).trans R.symm) :=
        congrArg P.trans (Path.Homotopic.Quotient.trans_assoc Q.symm Q R.symm).symm
      _ = P.trans ((Path.Homotopic.Quotient.refl A.base.other).trans R.symm) :=
        congrArg (fun q ↦ P.trans (q.trans R.symm)) (Path.Homotopic.Quotient.symm_trans Q)
      _ = _ := congrArg P.trans (Path.Homotopic.Quotient.refl_trans R.symm)
  exact congrArg FundamentalGroup.fromPath hpath

set_option maxHeartbeats 400000 in
/-- Evaluate the printed Shapiro cochain independently on two oriented integral edges.
Source: `hg4_shapiroZ`, `hg6_evalVec_mk` and `hg2_pair`. -/
theorem printed_shapiro_edges (g : Fin 20 → PrintedReflectionGroup)
    (hg : g = (printedCover printedCoverBase).root) (i j : Fin 20)
    (z : LinearMap.ker (hg2_bd1 ℤ g))
    (hz : z.val = Finsupp.single (edgeAt i) 1 - Finsupp.single (edgeAt j) 1)
    (p : pc_Z T) :
    printedRootCharacter g (printedTupleCellularEquiv printedCoverBase g hg
        (Submodule.Quotient.mk p)) (Submodule.Quotient.mk z) =
      printedRootFunctional
        (-(printedParabolicRepresentation (hg_Q g i)⁻¹ *ᵥ pc_F T p.val i) -
         -(printedParabolicRepresentation (hg_Q g j)⁻¹ *ᵥ pc_F T p.val j)) := by
  subst g
  let σ := printedParabolicRepresentation
  let g := (printedCover printedCoverBase).root
  change printedRootFunctional (equivariantCellularCharacters σ g
    (Submodule.Quotient.mk (hg4_shapiroZ σ g p)) (Submodule.Quotient.mk z)) = _
  rw [equivariantCellularCharacters_mk, hg6_evalVec_mk, hz]
  apply congrArg printedRootFunctional
  funext k
  have hpair (c : hg_Edge PrintedReflectionGroup 20 → V)
      (w : hg2_Edge PrintedReflectionGroup 20 →₀ ℤ) :
      hg6_pairVec c w k = hg2_pair ParabolicK (fun ε => c ε k) w := by
    simp only [hg6_pairVec, hg2_pair, Finsupp.sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [hpair]
  let c : hg2_Edge PrintedReflectionGroup 20 → ParabolicK :=
    fun ε ↦ (hg4_shapiroZ σ g p).val ε k
  change hg2_pair ParabolicK c _ = _
  have hlin (w : hg2_Edge PrintedReflectionGroup 20 →₀ ℤ) :
      hg2_pair ParabolicK c w = Finsupp.linearCombination ℤ c w := by
    simp only [hg2_pair, Finsupp.linearCombination_apply, zsmul_eq_mul]
  rw [hlin, map_sub]
  simp only [Finsupp.linearCombination_single, one_smul]
  change (-(σ 1 *ᵥ (σ (hg_Q g i)⁻¹ *ᵥ pc_F T p.val i))) k -
    (-(σ 1 *ᵥ (σ (hg_Q g j)⁻¹ *ᵥ pc_F T p.val j))) k = _
  rw [map_one, Matrix.one_mulVec, Matrix.one_mulVec] <;> rfl

set_option maxHeartbeats 400000 in
private theorem closed_edge_prefix_eq (g : Fin 20 → PrintedReflectionGroup)
    (t t' : Fin 20) (z : LinearMap.ker (hg2_bd1 ℤ g))
    (hz : z.val = Finsupp.single (edgeAt t) 1 - Finsupp.single (edgeAt t') 1) :
    hg_Q g t = hg_Q g t' := by
  have h := LinearMap.mem_ker.mp z.property
  rw [hz, map_sub, sub_eq_zero] at h
  simp only [hg2_bd1, LinearMap.sub_apply, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single,
    hg2_src, sub_left_inj] at h
  have htarget := Finsupp.single_left_injective (one_ne_zero : (1 : ℤ) ≠ 0) h
  change Sum.inr (Sum.inl (1 * (hg_Q g t)⁻¹)) =
    (Sum.inr (Sum.inl (1 * (hg_Q g t')⁻¹)) : hg2_Vert g) at htarget
  exact inv_injective (mul_left_cancel (Sum.inl.inj (Sum.inr.inj htarget)))

set_option maxHeartbeats 400000 in
private theorem prefix_cocycle
    (A : AppendixCells) (p : pc_Z T) (ρ : Π₀ →* Multiplicative (AddAut V)) (u : Π₀ → V)
    (hu : ∀ a b, u (a * b) = u a + (ρ a).toAdd (u b))
    (hρ : ∀ i v, (ρ (appendixBaseClasses i)).toAdd v = (T i).mulVec v)
    (hp : ∀ i, u (appendixBaseClasses i) = pc_c T p.val i) (i : Fin 20) :
    let β := FundamentalGroup.fromPath ⟦(A.base.arc 0).trans (A.base.arc i).symm⟧
    let M := printedParabolicRepresentation
      (hg_Q (printedCover printedCoverBase).root i)⁻¹
    (∀ v, (ρ β).toAdd v = M *ᵥ v) ∧ u β = -(M *ᵥ pc_F T p.val i) := by
  let β (i : Fin 20) : Π₀ := FundamentalGroup.fromPath ⟦(A.base.arc 0).trans (A.base.arc i).symm⟧
  let σ := printedParabolicRepresentation
  let g := (printedCover printedCoverBase).root
  let M (i : Fin 20) := σ (hg_Q g i)⁻¹
  change (∀ v, (ρ (β i)).toAdd v = M i *ᵥ v) ∧ u (β i) = -(M i *ᵥ pc_F T p.val i)
  induction i using Fin.induction with
  | zero =>
    have hβ : β 0 = 1 := by
      let P : Path.Homotopic.Quotient appendixBasepoint A.base.other := ⟦A.base.arc 0⟧
      change FundamentalGroup.fromPath (P.trans P.symm) =
        FundamentalGroup.fromPath (Path.Homotopic.Quotient.refl appendixBasepoint)
      exact congrArg FundamentalGroup.fromPath (Path.Homotopic.Quotient.trans_symm P)
    have hM : M 0 = 1 := by
      change σ (hg_Q g ⟨0, by decide⟩)⁻¹ = 1
      rw [hg_Q_zero, inv_one, map_one]
    have hone : u 1 = 0 := by
      have h := hu 1 1
      rw [mul_one, map_one, toAdd_one, AddAut.zero_apply] at h
      exact add_left_cancel (a := u 1) (by rw [add_zero]; exact h.symm)
    refine ⟨fun v ↦ ?_, ?_⟩
    · rw [hβ, hM, map_one, toAdd_one, AddAut.zero_apply, Matrix.one_mulVec]
    · rw [hβ, hone, hM, Matrix.one_mulVec, pc_F_eq_Fn, Fin.val_zero, pc_Fn_zero, neg_zero]
  | succ j ih =>
    have hj : finRotate 20 j.castSucc = j.succ := by
      apply Fin.ext
      rw [hg_finRotate_val]
      simp only [Fin.val_castSucc, Fin.val_succ]
      split_ifs <;> omega
    have hβ : β j.succ = appendixBaseClasses j.castSucc * β j.castSucc := by
      have h := A.base.arc_class j.castSucc
      rw [hj] at h
      rw [← h]
      exact (prefixPath_mul A j.castSucc j.succ).symm
    have hT : T j.castSucc = σ (g j.castSucc) := rfl
    have hsq : T j.castSucc * T j.castSucc = 1 := by
      rw [printedCoverParabolicTuple_base]
      exact printedParabolicReflection_square ⟨(j.castSucc : ℕ) / 2, by omega⟩
    have hInv : σ (g j.castSucc)⁻¹ = T j.castSucc := by
      rw [← hg_σ_inv, ← hT]
      exact Matrix.inv_eq_right_inv hsq
    have hM : M j.succ = T j.castSucc * M j.castSucc := by
      change σ (hg_Q g j.succ)⁻¹ = _
      have hQ : hg_Q g j.succ = hg_Q g j.castSucc * g j.castSucc :=
        hg_Q_succ g j.castSucc (by
          simp only [Fin.val_castSucc]
          omega)
      rw [hQ, _root_.mul_inv_rev, map_mul, hInv] <;> rfl
    refine ⟨fun v ↦ ?_, ?_⟩
    · rw [hβ, map_mul, toAdd_mul, AddAut.add_apply, ih.1, hρ, hM, Matrix.mulVec_mulVec]
    · rw [hβ, hu, hp, hρ, ih.2, Matrix.mulVec_neg, Matrix.mulVec_mulVec, ← hM]
      have hF : pc_F T p.val j.succ = pc_F T p.val j.castSucc +
          pc_Q T j.castSucc *ᵥ pc_c T p.val j.castSucc := by
        simpa only [pc_F_eq_Fn, Fin.val_castSucc, Fin.val_succ] using
          pc_Fn_succ T p.val j.castSucc
      have hMQ : M j.succ * pc_Q T j.castSucc = T j.castSucc := by
        rw [hM, mul_assoc]
        change T j.castSucc * (σ (hg_Q g j.castSucc)⁻¹ * pc_Q (pc_tuple σ g) j.castSucc) = _
        rw [hg_pc_Q, hg_σ_inv_mul, mul_one]
      have hc : T j.castSucc *ᵥ pc_c T p.val j.castSucc = -pc_c T p.val j.castSucc := by
        rw [pc_c, Matrix.mulVec_mulVec, mul_sub, mul_one, hsq, ← Matrix.neg_mulVec, neg_sub]
      rw [hF, Matrix.mulVec_add, Matrix.mulVec_mulVec, hMQ, hc, neg_add, neg_neg, add_comm]

set_option maxHeartbeats 400000 in
theorem appendix_cells_closed_lift_shapiro_aux
    (A : AppendixCells) (t t' : Fin 20)
    (z : LinearMap.ker (hg2_bd1 ℤ (C₀).root))
    (hz : z.val = Finsupp.single (edgeAt t) 1 - Finsupp.single (edgeAt t') 1)
    (p : pc_Z T) (ρ : Π₀ →* Multiplicative (AddAut V)) (u : Π₀ → V)
    (hu : ∀ a b, u (a * b) = u a + (ρ a).toAdd (u b))
    (hρ : ∀ i v, (ρ (appendixBaseClasses i)).toAdd v = (T i).mulVec v)
    (hp : ∀ i, u (appendixBaseClasses i) = pc_c T p.val i) :
    printedRootCharacter (C₀).root
        (printedTupleCellularEquiv printedCoverBase (C₀).root
          (markedPrintedCover_root_eq printedCoverBase) (Submodule.Quotient.mk p))
        (Submodule.Quotient.mk z) =
      -printedRootFunctional (u (FundamentalGroup.fromPath
        ⟦(A.base.arc t).trans (A.base.arc t').symm⟧)) := by
  let β (i : Fin 20) : Π₀ := FundamentalGroup.fromPath ⟦(A.base.arc 0).trans (A.base.arc i).symm⟧
  let δ : Π₀ := FundamentalGroup.fromPath ⟦(A.base.arc t).trans (A.base.arc t').symm⟧
  have hword : δ * β t = β t' := prefixPath_mul A t t'
  have hroot := markedPrintedCover_root_eq printedCoverBase
  have hQ := closed_edge_prefix_eq (C₀).root t t' z hz
  rw [hroot] at hQ
  obtain ⟨ha, hval⟩ := prefix_cocycle A p ρ u hu hρ hp t
  obtain ⟨ha', hval'⟩ := prefix_cocycle A p ρ u hu hρ hp t'
  let Q (i : Fin 20) := hg_Q (printedCover printedCoverBase).root i
  let σ := printedParabolicRepresentation
  change Q t = Q t' at hQ
  change ∀ v : V, (ρ (β t)).toAdd v = σ (Q t)⁻¹ *ᵥ v at ha
  change ∀ v : V, (ρ (β t')).toAdd v = σ (Q t')⁻¹ *ᵥ v at ha'
  change u (β t) = -(σ (Q t)⁻¹ *ᵥ pc_F T p.val t) at hval
  change u (β t') = -(σ (Q t')⁻¹ *ᵥ pc_F T p.val t') at hval'
  have hact : ρ (β t) = ρ (β t') := by
    change (ρ (β t)).toAdd = (ρ (β t')).toAdd
    apply AddEquiv.ext
    intro v
    exact (ha v).trans ((congrArg (fun q : PrintedReflectionGroup ↦ σ q⁻¹ *ᵥ v) hQ).trans
      (ha' v).symm)
  have hδ : ρ δ = 1 := by
    apply mul_right_cancel (b := ρ (β t))
    rw [← map_mul, hword, one_mul, hact]
  have hvalue : u (β t') = u δ + u (β t) := by
    rw [← hword, hu, hδ, toAdd_one, AddAut.zero_apply]
  rw [printed_shapiro_edges (C₀).root hroot t t' z hz p]
  change printedRootFunctional _ = -printedRootFunctional (u δ)
  rw [hroot]
  change printedRootFunctional
    (-(σ (Q t)⁻¹ *ᵥ pc_F T p.val t) - -(σ (Q t')⁻¹ *ᵥ pc_F T p.val t')) =
      -printedRootFunctional (u δ)
  rw [← hval, ← hval', hvalue]
  rw [show u (β t) - (u δ + u (β t)) = -u δ by abel, map_neg]

#print axioms printed_shapiro_edges

end HodgeLean.Foundations.Program.G34Native.AppendixCellsClosedLiftProofs
