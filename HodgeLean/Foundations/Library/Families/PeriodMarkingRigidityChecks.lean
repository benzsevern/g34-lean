module

public import HodgeLean.Foundations.Library.Families.PeriodMarkingRigidity
import Mathlib.Analysis.LocallyConvex.WithSeminorms

/-! # Ordinary G34 application of integral period marking rigidity -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory HodgeLean.Adapters HodgeLean.RealDefs HodgeLean.Papers
open HodgeLean.Foundations.Program HodgeLean.Foundations.Program.G34Native
open HodgeLean.Foundations.Program.G34Native.G34PaperHmwc

namespace HodgeLean.Foundations.Library.Families.PeriodMarkingRigidityChecks

open PeriodMarkingRigidity

local notation "F" => boundary_g34_universalFamily
local macro "FixedMarkings" : term =>
  `(weilPeriodIntegralMarking 3 1 (by norm_num) (F).univ boundary_g34_universalFamily_fibres)

/-- U7e's ordinary classifying map and its marked transport for every product trivialization
normalized at the origin.
Source: Severn, G34 v1.5, Definition 2.1 `def:weiltype`, §2.1 `subsec:moduli` and proof of
`thm:transfer`, TeX 139–141, 149–151 and 369–371 (checked against source). -/
theorem ordinaryClassifyingMap_markedTransport_check {n : ℕ} (hn : 3 ≤ n)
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
  let p (z : (wtr_Domain 4) × UnitAddCircle) :=
    Point.map (e z.1).inv (abelianLatticeLoop (X z.1) (FixedMarkings z.1 l) z.2)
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
  have hread (z : (wtr_Domain 4) × UnitAddCircle) :
      Point.isoMapHomeomorph (e origin) (Φ.symm (g z)).2 =
        (τ z.1).symm (abelianLatticeLoop (X z.1) (FixedMarkings z.1 l) z.2) := by
    change Point.isoMapHomeomorph (e origin) (Φ.symm (Φ (z.1, (φ z.1).symm (p z)))).2 = _
    rw [Φ.symm_apply_apply]
    rfl
  have hloop : Continuous (fun z : (wtr_Domain 4) × UnitAddCircle ↦ (τ z.1).symm
      (abelianLatticeLoop (X z.1) (FixedMarkings z.1 l) z.2)) := by
    have hc : Continuous (fun z : (wtr_Domain 4) × UnitAddCircle ↦
        Point.isoMapHomeomorph (e origin) (Φ.symm (g z)).2) :=
      (Point.isoMapHomeomorph (e origin)).continuous.comp
        (continuous_snd.comp (Φ.symm.continuous.comp hcont))
    exact hc.congr hread
  exact period_eq_of_continuousMarkedLoops X origin τ hτ (fun b ↦ FixedMarkings b l) hloop m x

#print axioms ordinaryClassifyingMap_markedTransport_check

end HodgeLean.Foundations.Library.Families.PeriodMarkingRigidityChecks
