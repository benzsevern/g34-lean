module

public import HodgeLean.Foundations.Program.G34Native.Assembly.G34PaperHmwcFramedDefs
import HodgeLean.Foundations.Program.G34Native.Assembly.G34PaperModuliU4acHighLevel
import HodgeLean.Foundations.Program.WeilSpreadingFrame
import Mathlib.Topology.Homotopy.Lifting

/-! # HMOD.1 origin block: checks that do not use the statements

Checks of the split of `exists_originMatchedThetaLift` that do not import the statement modules:

* `framedFields_of_markedFibres_rfl_check`: the conclusion of U3b `framedFields_of_markedFibres` at `h = rfl`,
  evaluated from the fields `zero`, `level`, `cubic` of `D` without the statement.
* `ordinaryPt_ne_of_not_iso`, `framedPt_ne_of_not_iso`: falsifiers for U2b and U3a. Non-isomorphic objects have
  distinct classifying points (as `ThetaFramedCarrierChecks.pt_ne_of_not_iso`), so the conclusions of U2b and U3a
  do not hold for arbitrary objects. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NeronModelInfra GoodReductionJacobian
open HodgeLean.Papers HodgeLean.RealDefs HodgeLean.Foundations HodgeLean.Adapters
open HodgeLean.Foundations.Program HodgeLean.Foundations.Analytic

namespace HodgeLean.Foundations.Program.G34Native.G34PaperHmwcOriginChecks

open G34PaperModuliA2W G34PaperHmwc G34HModForgetFrameCarrier

local notation "B" => wtr_Domain 4
local notation "F" => boundary_g34_universalFamily
local notation "CSpec" => Spec (CommRingCat.of ℂ)
local notation "origin" => (Subtype.mk 0 (wtr_zero_mem 4) : B)

/-- Evaluation of U3b at `h = rfl`: the three framed fields at `m` for `eqToIso rfl ≪≫ D.objIso m` are the fields
`zero`, `level`, `cubic` of `D`, without U3b.
Source: G34 v1.5 (`weil-qsqrt3-v1.5.tex`), §2.1 (subsec:moduli, TeX line 150; checked against
source); fields of `MarkedFibres` (`G34PaperHmwcDefs.lean:82`) and the definitions `FramedZeroAt`, `FramedLevelAt`,
`FramedCubicAt` (`G34PaperHmwcFramedDefs.lean`). -/
theorem framedFields_of_markedFibres_rfl_check {n : ℕ} (D : MarkedFibres n) (m : B) :
    FramedZeroAt m (D.obj m) (eqToIso (congrArg (fun Y : FramedPolarisedAbelianScheme 8 g34N n ℂ ↦ Over.mk Y.f)
      (rfl : D.obj m = D.obj m)) ≪≫ D.objIso m) ∧
    (∀ i, FramedLevelAt m (D.obj m) (eqToIso (congrArg
      (fun Y : FramedPolarisedAbelianScheme 8 g34N n ℂ ↦ Over.mk Y.f) (rfl : D.obj m = D.obj m)) ≪≫
        D.objIso m) i) ∧
    FramedCubicAt m (D.obj m) (eqToIso (congrArg (fun Y : FramedPolarisedAbelianScheme 8 g34N n ℂ ↦ Over.mk Y.f)
      (rfl : D.obj m = D.obj m)) ≪≫ D.objIso m) := by
  simp only [eqToIso_refl, Iso.refl_trans]
  exact ⟨D.zero m, D.level m, D.cubic m⟩

/-- Falsifier for U2b: polarised abelian schemes over `ℂ` that are not isomorphic have distinct points in the
ordinary model, so U2b's isomorphism needs its hypothesis `hc`.
Source: FLT port of anthropics/fermats-last-theorem at 6e837e75, `PolarisedAbelianScheme.Satisfying.IsFineModuli`
(field `pt_injective`; checked against source); the same step as `ThetaFramedCarrierChecks.pt_ne_of_not_iso`. -/
theorem ordinaryPt_ne_of_not_iso {n : ℕ} (M : OrdinaryModel n)
    (X X' : PolarisedAbelianScheme.Satisfying 8 (g34N + 1) n
      (PolarisedAbelianScheme.ThetaTypeLocally g34Delta) ℂ)
    (h : ¬ PolarisedAbelianScheme.Satisfying.Iso X X') : M.pt ℂ (𝟙 _) X ≠ M.pt ℂ (𝟙 _) X' :=
  fun hpt ↦ h (M.fine.pt_injective ℂ (𝟙 _) X X' hpt)

/-- Falsifier for U3a: framed objects over `ℂ` that are not isomorphic have distinct points in the framed fine
moduli, so the framed object at a point of the lift is pinned up to isomorphism and `obj origin = X₀` needs `h₀`.
Source: FLT port of anthropics/fermats-last-theorem at 6e837e75, `FramedPolarisedAbelianScheme.IsFineModuli`
(field `pt_injective`; checked against source); the same step as `ThetaFramedCarrierChecks.pt_ne_of_not_iso`. -/
theorem framedPt_ne_of_not_iso {n : ℕ} {H : Scheme.{0}} {πH : H ⟶ CSpec}
    {ptH : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ CSpec),
      FramedPolarisedAbelianScheme 8 g34N n S → SchemeHomOver s πH}
    (hH : FramedPolarisedAbelianScheme.IsFineModuli 8 g34N n H πH ptH)
    (X X' : FramedPolarisedAbelianScheme 8 g34N n ℂ) (h : ¬ FramedPolarisedAbelianScheme.Iso X X') :
    ptH ℂ (𝟙 _) X ≠ ptH ℂ (𝟙 _) X' :=
  fun hpt ↦ h (hH.pt_injective ℂ (𝟙 _) X X' hpt)

#print axioms framedFields_of_markedFibres_rfl_check
#print axioms ordinaryPt_ne_of_not_iso
#print axioms framedPt_ne_of_not_iso

/-- The forget-frame covering lifts the holomorphic classifying map of `D` through the specified
framed point at the origin. The lift supplies the holomorphy and origin clauses used upstream
of `markedAnalyticCover_of_originMatch`.
Source: G34 v1.5, §2.1 (subsec:moduli, TeX lines 148–150, checked against source);
`forgetFrame_analyticCovering_of_three_le` and Mathlib
`IsCoveringMap.existsUnique_continuousMap_lifts`. -/
theorem pointedHolomorphicThetaLift_at_markedFibres_check {n : ℕ} (hn : 3 ≤ n) (M : OrdinaryModel n)
    [LocallyOfFiniteType (Over.mk M.πM).hom] [QuasiCompact (Over.mk M.πM).hom]
    [IsSeparated (Over.mk M.πM).hom]
    {H : Scheme.{0}} {πH : H ⟶ CSpec}
    {ptH : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ CSpec),
      FramedPolarisedAbelianScheme 8 g34N n S → SchemeHomOver s πH}
    (hH : FramedPolarisedAbelianScheme.IsFineModuli 8 g34N n H πH ptH)
    {Hθ : Scheme.{0}} (ι : Hθ ⟶ H) (hι : IsClosedImmersion ι)
    [LocallyOfFiniteType (Over.mk (ι ≫ πH)).hom] [QuasiCompact (Over.mk (ι ≫ πH)).hom]
    [IsSeparated (Over.mk (ι ≫ πH)).hom]
    (hιθ : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ CSpec)
      (X : FramedPolarisedAbelianScheme 8 g34N n S),
      X.IsThetaAdapted g34Delta g34FrameIndex ↔
        ∃ y : Spec (CommRingCat.of S) ⟶ Hθ, y ≫ ι = (ptH S s X).1)
    (κ : Over.mk (ι ≫ πH) ⟶ Over.mk M.πM)
    (hκ : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ CSpec)
      (X : FramedPolarisedAbelianScheme 8 g34N n S)
      (hX : PolarisedAbelianScheme.ThetaTypeLocally g34Delta S X.toPolarisedAbelianScheme)
      (y : Spec (CommRingCat.of S) ⟶ Hθ), y ≫ ι = (ptH S s X).1 →
        y ≫ κ.left = (M.pt S s ⟨X.toPolarisedAbelianScheme, hX⟩).1)
    (D : MarkedFibres n)
    (hhol : an_IsHom (an_manifoldSpace (Fin (4 ^ 2) → ℂ) B) (f4_analytification (Over.mk M.πM))
      (G34PDBridge.paperClassifyingMap M.pt D.obj D.thetaType))
    (y₀ : ComplexPoint (Over.mk (ι ≫ πH)))
    (hy₀ : y₀.left ≫ ι = (ptH ℂ (𝟙 _) (D.obj origin)).1) :
    ∃ q' : B → ComplexPoint (Over.mk (ι ≫ πH)),
      an_IsHom (an_manifoldSpace (Fin (4 ^ 2) → ℂ) B) (f4_analytification (Over.mk (ι ≫ πH))) q' ∧
      q' origin = y₀ ∧
      (q' origin).left ≫ ι = (ptH ℂ (𝟙 _) (D.obj origin)).1 ∧
      G34PDBridge.paperClassifyingMap M.pt D.obj D.thetaType = fun m ↦ q' m ≫ κ := by
  let c := G34PDBridge.paperClassifyingMap M.pt D.obj D.thetaType
  have hpoint : Point.map κ y₀ = c origin :=
    Over.OverMorphism.ext (hκ ℂ (𝟙 _) (D.obj origin) (D.thetaType origin) y₀.left hy₀)
  obtain ⟨hcover, -, hLift⟩ :=
    forgetFrame_analyticCovering_of_three_le hn g34Delta g34FrameIndex hH ι hι hιθ M.fine κ hκ
  letI : SimplyConnectedSpace B := wtr_domain_simplyConnectedSpace 4
  letI : LocallyPathConnectedSpace B :=
    (wtr_Domain 4).isOpen.isOpenEmbedding_subtypeVal.locallyPathConnectedSpace
  obtain ⟨q', ⟨hOrigin, hComp⟩, -⟩ :=
    hcover.existsUnique_continuousMap_lifts ⟨c, hhol.1⟩ origin y₀ hpoint
  refine ⟨q', hLift _ q' q'.continuous ?_, hOrigin, ?_, hComp.symm⟩
  · rw [hComp]
    exact hhol
  · rw [hOrigin]
    exact hy₀

#print axioms pointedHolomorphicThetaLift_at_markedFibres_check

end HodgeLean.Foundations.Program.G34Native.G34PaperHmwcOriginChecks

end
