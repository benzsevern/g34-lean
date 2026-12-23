module

public import HodgeLean.Foundations.Program.G34Native.Assembly.G34CTrimClassifyingChartDefs
public import HodgeLean.Foundations.Program.G34Native.Assembly.G34HModPaperSide
import HodgeLean.Foundations.Program.G34Native.Assembly.G34CTrimClassifyingChartProofs
import HodgeLean.Foundations.Program.G34Native.Assembly.G34PaperModuliU4aReductionSteps

/-! # Proofs for the holomorphy steps of the G34 ordinary classifier (L3.3')
-/

public section

open AlgebraicGeometry AlgebraicGeometry.ComplexPoint CategoryTheory
open HodgeLean.Papers HodgeLean.Foundations.Analytic HodgeLean.Foundations.Program NeronModelInfra

namespace HodgeLean.Foundations.Program.G34Native.G34Q0HoloSteps

open G34PaperHmwc G34PaperModuli G34PaperModuliA2W

local notation "B" => wtr_Domain 4
local notation "CSpec" => Spec (CommRingCat.of ℂ)

/-- Proofs for H1: on the chosen ordinary model, the paper classifying map of `D` is
continuous and every regular function on an affine open evaluates holomorphically along it.
Source: G34 v1.5, §2.1 `subsec:moduli`, TeX 148–150, and §6 proof of Theorem `thm:transfer`,
TeX 369 (checked against source). -/
theorem chosenModel_paperClassifyingMap_affineEvaluations_aux {n : ℕ} (hn : 3 ≤ n)
    (D : MarkedFibres n) (hchart : ∀ b : B, Nonempty (CTrimClassifyingChart D b)) :
    Continuous (G34PDBridge.paperClassifyingMap (g34ChosenOrdinaryModel n hn).pt D.obj
      D.thetaType) ∧
    ∀ (U : (g34ChosenOrdinaryModel n hn).M.Opens), IsAffineOpen U →
      ∀ a : Γ((g34ChosenOrdinaryModel n hn).M, U),
        (an_manifoldSpace (Fin (4 ^ 2) → ℂ) B).IsHolFun
          (fun m : G34PDBridge.paperClassifyingMap (g34ChosenOrdinaryModel n hn).pt D.obj
              D.thetaType ⁻¹' Point.overOpen U ↦
            Point.evaluate U a (G34PDBridge.paperClassifyingMap (g34ChosenOrdinaryModel n hn).pt
              D.obj D.thetaType m)) := by
  have hEq : G34PDBridge.paperClassifyingMap (g34ChosenOrdinaryModel n hn).pt D.obj D.thetaType =
      G34CTrimClassifyingChartProofs.ordinaryPoint D hn := rfl
  rw [hEq]
  let C : ∀ b, CTrimClassifyingChart D b := fun b ↦ (hchart b).some
  have hc : Continuous (G34CTrimClassifyingChartProofs.ordinaryPoint D hn) := by
    refine continuous_iff_continuousAt.2 fun x ↦ ?_
    exact (G34CTrimClassifyingChartProofs.continuousOn_ordinaryPoint (C x)).continuousAt
      ((C x).U.isOpen.mem_nhds (C x).mem)
  refine ⟨hc, ?_⟩
  intro V _ a
  apply SingularCycles.holFun_of_local
  intro x
  let Cx := C x.1
  let O : Set B :=
    (Cx.U : Set B) ∩ G34CTrimClassifyingChartProofs.ordinaryPoint D hn ⁻¹' Point.overOpen V
  have hO : IsOpen O := Cx.U.isOpen.inter ((Point.isOpen_overOpen V).preimage hc)
  have hOU : O ⊆ Cx.U := fun y hy ↦ hy.1
  refine ⟨O, fun y hy ↦ hy.2, hO, ⟨Cx.mem, x.2⟩, ?_⟩
  have hW : ∀ y : O, (ComplexPoint.affineSpecEquiv Cx.B).symm (Cx.q ⟨y.1, y.2.1⟩) ∈
      Point.overOpen ((G34CTrimClassifyingChartProofs.chartModelMap Cx).left ⁻¹ᵁ V) := by
    intro y
    have h := y.2.2
    rw [Set.mem_preimage, G34CTrimClassifyingChartProofs.ordinaryPoint_eq_map Cx y.1 y.2.1,
      Point.mem_overOpen_map_iff] at h
    exact h
  have key := G34CTrimClassifyingChartProofs.isHolFun_evaluate_affineSpecEquiv_symm
    (an_manifoldSpace (Fin (4 ^ 2) → ℂ) B) hO (fun y : O ↦ Cx.q ⟨y.1, y.2.1⟩)
    (fun r ↦ anb_isHolFun_restrict (an_manifoldSpace (Fin (4 ^ 2) → ℂ) B).atlas hOU
      (Cx.holomorphic r))
    _ ((G34CTrimClassifyingChartProofs.chartModelMap Cx).left.app V a) hW
  have hfun : (fun y : O ↦
      Point.evaluate ((G34CTrimClassifyingChartProofs.chartModelMap Cx).left ⁻¹ᵁ V)
        ((G34CTrimClassifyingChartProofs.chartModelMap Cx).left.app V a)
        ((ComplexPoint.affineSpecEquiv Cx.B).symm (Cx.q ⟨y.1, y.2.1⟩))) =
      fun y : O ↦ Point.evaluate V a (G34CTrimClassifyingChartProofs.ordinaryPoint D hn y.1) := by
    funext y
    rw [G34CTrimClassifyingChartProofs.ordinaryPoint_eq_map Cx y.1 y.2.1, Point.evaluate_map]
  rw [hfun] at key
  exact key

/-- Proofs for H2: the paper classifying maps of one family into two theta-type fine
moduli differ by the point map of a morphism over `ℂ`.
Source: G34 v1.5, §2.1 `subsec:moduli`, TeX 148–150 (checked against source); FLT port at
6e837e75, `PolarisedAbelianScheme.Satisfying.IsFineModuli` and
`Scheme.existsUnique_hom_over_of_forall_schemeHomOver`. -/
theorem exists_pointMap_paperClassifyingMap_eq_aux {g N n : ℕ} {δ : Fin g → ℕ}
    [∀ i, NeZero (δ i)] {M M' : Scheme.{0}} {πM : M ⟶ CSpec} {πM' : M' ⟶ CSpec}
    {pt : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ CSpec),
      PolarisedAbelianScheme.Satisfying g (N + 1) n (PolarisedAbelianScheme.ThetaTypeLocally δ) S →
        SchemeHomOver s πM}
    {pt' : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ CSpec),
      PolarisedAbelianScheme.Satisfying g (N + 1) n (PolarisedAbelianScheme.ThetaTypeLocally δ) S →
        SchemeHomOver s πM'}
    (h : PolarisedAbelianScheme.Satisfying.IsFineModuli g (N + 1) n
      (PolarisedAbelianScheme.ThetaTypeLocally δ) M πM pt)
    (h' : PolarisedAbelianScheme.Satisfying.IsFineModuli g (N + 1) n
      (PolarisedAbelianScheme.ThetaTypeLocally δ) M' πM' pt')
    (obj : B → FramedPolarisedAbelianScheme g N n ℂ)
    (hQ : ∀ m, PolarisedAbelianScheme.ThetaTypeLocally δ ℂ (obj m).toPolarisedAbelianScheme) :
    ∃ f : Over.mk πM ⟶ Over.mk πM',
      G34PDBridge.paperClassifyingMap pt' obj hQ =
        Point.map f ∘ G34PDBridge.paperClassifyingMap pt obj hQ := by
  obtain ⟨f, hf⟩ := G34PaperModuliA2W.exists_thetaClassifyingHom δ h h'
  refine ⟨f, funext fun m ↦ ?_⟩
  exact Over.OverMorphism.ext (hf ⟨(obj m).toPolarisedAbelianScheme, hQ m⟩).symm

end HodgeLean.Foundations.Program.G34Native.G34Q0HoloSteps
