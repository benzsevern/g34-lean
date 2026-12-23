module

public import HodgeLean.Foundations.Program.G34Native.Assembly.G34PaperHmwcFiniteModelProofs
public import HodgeLean.Foundations.Program.G34Native.Assembly.G34PaperHmwcFlatSlotFamilyProofs
public import HodgeLean.Foundations.Program.G34Native.Assembly.G34PaperHmwcWordClassProofs
public import HodgeLean.Foundations.Program.G34Native.Assembly.G34PaperHmwcMarkedRoute
public import HodgeLean.Foundations.Library.Families.WeilAnalyticGenerator
public import HodgeLean.Foundations.Program.G34Native.Assembly.G34PaperHmwcDefs
import HodgeLean.Foundations.Program.G34Native.Assembly.G34PaperHmwcHCont
import HodgeLean.Foundations.Library.Hilbert.RelativeHilbertUniversalPullback
import HodgeLean.Foundations.Library.Hilbert.GeometricFibreDimensionChecks
import HodgeLean.Foundations.Library.Hilbert.FlatGenericFibreCoheight
import HodgeLean.Foundations.Library.Hilbert.SlotFibreIdeal
public import HodgeLean.Foundations.Program.G34Native.Assembly.G34PaperHmwcHilbertReduction
public import HodgeLean.Foundations.Library.Families.SatisfyingGluedFamilyPolarization
public import HodgeLean.Foundations.Library.Hilbert.RelativeHilbertPresentation
import HodgeLean.Foundations.Program.G34Native.Assembly.G34ResolvedHilbertWords
import HodgeLean.Foundations.Program.G34Native.Assembly.G34PaperQuotient
import HodgeLean.Foundations.Program.G34Native.Assembly.G34PaperHmwcFramedOpenChecks
import HodgeLean.Foundations.Program.G34Native.Assembly.G34PaperHmwcOriginOpenChecks
import HodgeLean.Foundations.Program.G34Native.Assembly.G34PaperHmwcOriginChecks
import HodgeLean.Foundations.Program.G34Native.Assembly.G34Q0HoloSteps
import HodgeLean.Foundations.Program.G34Native.Assembly.G34Q0HoloStepsOpenChecks
import HodgeLean.Foundations.Program.G34Native.Assembly.G34CTrimOrdinaryChart
import HodgeLean.Foundations.Program.G34Native.Assembly.G34CTrimNativeWitness
import HodgeLean.Foundations.Program.G34Native.Assembly.G34PaperModuliU4aReductionSteps
import HodgeLean.Foundations.Program.G34Native.Assembly.G34NativeJoint
import HodgeLean.Foundations.Library.Analytic.GAGALineCompletionSteps
import HodgeLean.Foundations.Library.Families.ForgetFrameCoverBaseInstances
import HodgeLean.Foundations.Library.Families.ForgetFrameCoverSmooth
import HodgeLean.Foundations.Library.Families.ThetaFramedForget

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NeronModelInfra GoodReductionJacobian
open HodgeLean.Papers HodgeLean.RealDefs HodgeLean.Foundations.Program
open HodgeLean.Foundations.Library.Hilbert HodgeLean.Foundations.Library.Families.WeilModuli
open scoped ContDiff Manifold

namespace HodgeLean.Foundations.Program.G34Native.G34PaperHmwc

open G34PaperModuli G34PaperModuliA2W

local notation "B" => wtr_Domain 4
local notation "F" => boundary_g34_universalFamily
local notation "CSpec" => Spec (CommRingCat.of ℂ)
local notation "origin" => (Subtype.mk 0 (wtr_zero_mem 4) : B)

namespace G34PaperHmwcProofs

/-- Joint geometric input for the marked route. The prescribed framed fibres carry the
native analytic generator and the normalized transport over their ordinary classifying map.
Source: G34 v1.5, Definition 2.1 (def:weiltype, TeX lines 139–141), §2.1 (subsec:moduli,
TeX lines 149–150) and §6 (thm:transfer, TeX line 371), checked against source. -/
theorem exists_markedAnalyticCover_aux {n : ℕ} (hn : 3 ≤ n) (M : OrdinaryModel n) :
    Nonempty (MarkedAnalyticCover hn M) := by
  classical
  have : LocallyOfFinitePresentation M.πM := M.finitePresentation
  have : QuasiCompact (Over.mk M.πM).hom := M.quasiCompact
  have : IsSeparated (Over.mk M.πM).hom := M.separated
  have : LocallyOfFiniteType (Over.mk M.πM).hom := (inferInstance : LocallyOfFiniteType M.πM)
  -- The native marked fibres (`exists_nativeJointMarkedFibres` with its symmetry and Rosati inputs).
  obtain ⟨D⟩ : Nonempty (MarkedFibres n) := by
    have G := HodgeLean.Foundations.Library.Analytic.GAGALineCompletion.gagaLineGlobalSectionSurjectivity
    apply G34RetainedCubic.exists_nativeJointMarkedFibres hn
    · intro m hLevel hCubic
      obtain ⟨C⟩ := G34RetainedCubic.jointGraph_analyticSymmetry m hLevel hCubic
      exact C.nonempty_iso G
    · intro m hLevel hCubic a ha _ b
      obtain ⟨C⟩ := G34RetainedCubic.jointGraph_analyticGeneratorRosati m hLevel hCubic a ha b
      exact C.nonempty_iso G
  -- Holomorphy of the paper classifying map of `D`: H1 at the chosen model, then H2 to `M`.
  have hholc : HodgeLean.Foundations.Analytic.an_IsHom
      (HodgeLean.Foundations.Analytic.an_manifoldSpace (Fin (4 ^ 2) → ℂ) B)
      (HodgeLean.Foundations.Analytic.f4_analytification (Over.mk M.πM))
      (G34PDBridge.paperClassifyingMap M.pt D.obj D.thetaType) := by
    have : LocallyOfFinitePresentation (g34ChosenOrdinaryModel n hn).πM :=
      (g34ChosenOrdinaryModel n hn).finitePresentation
    have : QuasiCompact (Over.mk (g34ChosenOrdinaryModel n hn).πM).hom :=
      (g34ChosenOrdinaryModel n hn).quasiCompact
    have : IsSeparated (Over.mk (g34ChosenOrdinaryModel n hn).πM).hom :=
      (g34ChosenOrdinaryModel n hn).separated
    have : LocallyOfFiniteType (Over.mk (g34ChosenOrdinaryModel n hn).πM).hom :=
      (inferInstance : LocallyOfFiniteType (g34ChosenOrdinaryModel n hn).πM)
    obtain ⟨hc, hcoords⟩ := G34Q0HoloSteps.chosenModel_paperClassifyingMap_affineEvaluations hn D
      (exists_cTrimClassifyingChart hn D (cTrimNativeWitness_nonempty hn D))
    exact G34Q0HoloStepsOpenChecks.transfer_of_pointMap (g34ChosenOrdinaryModel n hn) M D
      (isHom_of_affineEvaluations _ _ _ hc hcoords)
  -- The smooth theta cover of `M`: FLT's framed moduli, the theta locus and the forget-frame map.
  obtain ⟨H, πH, ptH, Hθ, ι, _, _, _, hH, hιc, -, -, -, h1, h2, h3, hιθ, -, -⟩ :=
    HodgeLean.Foundations.Library.Families.forgetFrameCover_baseInstances_at_flt_moduli_complex
      g34Delta g34Delta_prod g34FrameIndex hn
  have := h1
  have := h2
  have := h3
  have hprim := Complex.isPrimitiveRoot_exp (g34N + 1) (Nat.succ_ne_zero g34N)
  obtain ⟨c, hcπ, hκ⟩ := HodgeLean.Foundations.Library.Families.forgetFrame_classifyingMap g34Delta
    g34Delta_prod g34FrameIndex _ hprim.pow_eq_one
    (fun j hj0 hjN ↦ isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr (hprim.pow_ne_one_of_pos_of_lt hj0.ne' hjN).symm))
    hH ι (fun S _ s X y hy ↦ (hιθ S s X).2 ⟨y, hy⟩) M.fine
  let κ : Over.mk (ι ≫ πH) ⟶ Over.mk M.πM := Over.homMk c hcπ
  have : Smooth (Over.mk (ι ≫ πH)).hom :=
    HodgeLean.Foundations.Library.Families.forgetFrameCover_smooth hn g34Delta g34FrameIndex hH ι hιc hιθ
      M.fine κ hκ
  -- The pointed holomorphic lift through the framed point of `D.obj origin`.
  obtain ⟨y, hy⟩ := (hιθ ℂ (𝟙 _) (D.obj origin)).1 (D.adapted origin)
  let y₀ : ComplexPoint (Over.mk (ι ≫ πH)) := Over.homMk y
    (show y ≫ ι ≫ πH = 𝟙 _ by rw [← Category.assoc, hy]; exact (ptH ℂ (𝟙 _) (D.obj origin)).2)
  obtain ⟨q', hhol, -, hq'0, hcq⟩ :=
    G34PaperHmwcOriginChecks.pointedHolomorphicThetaLift_at_markedFibres_check hn M hH ι hιc hιθ κ hκ D hholc
      y₀ hy
  -- U3a: framed objects along the lift with `obj origin = D.obj origin`.
  obtain ⟨obj, hθ, hq', h₀⟩ :=
    G34PaperHmwcOriginSteps.exists_framedObjects_along_thetaLift hH ι hιθ q' (D.obj origin) hq'0
  -- An identification `objIso₁` with the native value at `origin` (U2b gives one at every `m`).
  have hne : ∀ m, Nonempty (Over.mk (obj m).f ≅ ((F).univ m).X) := fun m ↦ by
    obtain ⟨e, he, -⟩ := G34PaperHmwcOriginSteps.polarisedAbelianSchemeIso_of_paperClassifyingMap_eq M ι κ hκ
      obj hθ q' hq' D.obj D.thetaType hcq m
    exact ⟨(Over.isoMk e he : Over.mk (obj m).f ≅ Over.mk (D.obj m).f) ≪≫ D.objIso m⟩
  obtain ⟨objIso₁, h₁⟩ : ∃ objIso₁ : ∀ m, Over.mk (obj m).f ≅ ((F).univ m).X,
      objIso₁ origin =
        eqToIso (congrArg (fun Y : FramedPolarisedAbelianScheme 8 g34N n ℂ ↦ Over.mk Y.f) h₀) ≪≫
          D.objIso origin :=
    ⟨Function.update (fun m ↦ (hne m).some) origin _, Function.update_self _ _ _⟩
  -- U1 with U3b and U4 at the native origin value, then U3b for the origin fields.
  obtain ⟨objIso, hor, hzero, hlc⟩ := G34PaperHmwcOriginOpenChecks.pointedReMarking_at_native_origin hn M ι κ
    hκ D obj hθ q' hq' hhol hcq h₀ objIso₁ h₁
  obtain ⟨-, hl0, hc0⟩ := G34PaperHmwcOriginSteps.framedFields_of_markedFibres D origin (obj origin) h₀
  exact FramedOpenChecks.markedAnalyticCover_of_originMatch hn M hH ι κ hκ obj hθ
    (G34PaperHmwcOriginOpenChecks.hsym_of_paperClassifyingMap_eq M ι κ hκ D obj hθ q' hq' hcq)
    q' hq' hhol objIso hzero hlc (fun i ↦ by rw [hor, h₁]; exact hl0 i) (by rw [hor, h₁]; exact hc0)

/-- Continuity of the lift that carries the Weil action on the same marked fibres.
Source: G34 v1.5, §2.1 and §6, theorem thm:transfer (checked against source); Deligne–Milne (1982),
I §6, proof of Proposition 6.1. -/
theorem continuous_weilClassifyingMap_at_markedRoute_aux {n : ℕ} (hn : 3 ≤ n) {M : OrdinaryModel n}
    (K : WeilModel M) (D : MarkedFibres n)
    (hroute : G34PDBridge.G34HModFamilyFibreIso (Over.mk M.πM) (M.family hn)
      (G34PDBridge.paperClassifyingMap M.pt D.obj D.thetaType) (D.ordinaryIso M hn)) :
    Continuous (weilClassifyingMap K.ptK D.obj D.thetaType D.w) := by
  exact G34PaperHmwcHCont.continuous_markedWeilClassifyingMap hn K D hroute

/-- Relative Hilbert representability in the embedded paper universal family.
Source: G34 v1.5, §6, proof of Lemma 6.1, first paragraph (checked against source). -/
theorem exists_paperHilbertSpaces_aux {n : ℕ} (hn : 3 ≤ n) {M : OrdinaryModel n}
    (K : WeilModel M) (D : MarkedFibres n)
    (hc : Continuous (weilClassifyingMap K.ptK D.obj D.thetaType D.w)) :
    Nonempty (HilbertModel (K.paper D) (K.paperFamily D hn) (K.paperPoint D hc) (K.paperIso D hn hc)) := by
  exact G34PaperHmwcHilbertReduction.exists_of_inputs hn K D hc
    (M.fine.gluedFamily_polarizationBlock hn g34Delta
      (G34HModForgetFrameCarrier.thetaTypeLocally_stable g34Delta)
      (G34HModForgetFrameCarrier.isUnit_natCast_of_three_le hn))
    absoluteProjectiveHilbert_input
    relativeHilbertRepresentative_of_closedEmbedding

end G34PaperHmwcProofs

end HodgeLean.Foundations.Program.G34Native.G34PaperHmwc

#print axioms HodgeLean.Foundations.Program.G34Native.G34PaperHmwc.G34PaperHmwcProofs.exists_finiteWeilModel_aux
#print axioms HodgeLean.Foundations.Program.G34Native.G34PaperHmwc.G34PaperHmwcProofs.exists_markedAnalyticCover_aux
#print axioms HodgeLean.Foundations.Program.G34Native.G34PaperHmwc.G34PaperHmwcProofs.continuous_weilClassifyingMap_at_markedRoute_aux
#print axioms HodgeLean.Foundations.Program.G34Native.G34PaperHmwc.G34PaperHmwcProofs.exists_paperHilbertSpaces_aux
#print axioms HodgeLean.Foundations.Program.G34Native.G34PaperHmwc.G34PaperHmwcProofs.flatHilbertSlotFamily_aux
#print axioms HodgeLean.Foundations.Program.G34Native.G34PaperHmwc.G34PaperHmwcProofs.wordClass_transportFrame_aux
