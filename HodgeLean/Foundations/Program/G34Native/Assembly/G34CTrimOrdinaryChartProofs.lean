module

public import HodgeLean.Foundations.Program.G34Native.Assembly.G34CTrimOrdinaryChartDefs
public import HodgeLean.Foundations.Program.G34Native.Assembly.G34CTrimClassifyingChart
public import HodgeLean.Foundations.Program.G34Native.Assembly.G34PaperModuliU4aReductionSteps
public import HodgeLean.Foundations.Program.G34Native.Assembly.G34RetainedCubicDirectB
public import HodgeLean.Foundations.Program.G34Native.Assembly.G34RetainedCubicCompare
public import HodgeLean.Foundations.Library.Analytic.ComplexAnalyticSpaceBase

/-! # Bodies for the (III) path of U4a-1: ordinary classifiers and C-trim charts

P1, the ordinary clause of C3a without the Weil data; P2, a C-trim classifying chart from it;
P3, a chart at a centre from the native witness there (B4, theta type, rank transport, the
retained open read in the period domain); P4, U4a-1 from native witnesses at every centre
through C3b and the presentation reduction. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits HodgeLean.Papers
open HodgeLean.Foundations.Analytic
open HodgeLean.Foundations.Library.Hilbert
open HodgeLean.Foundations.Library.Hilbert.EmbeddedFramedLocus
open HodgeLean.Foundations.Library.Hilbert.EmbeddedFramedLocus.CTrimJointMap
open HodgeLean.Foundations.Program.G34Native.BoundaryPeriodTorus (GraphCubeFrameData graphCubeFrameAt)
open scoped ContDiff Manifold

namespace HodgeLean.Foundations.Program.G34Native.G34CTrimOrdinaryChartProofs

open G34PaperHmwc G34PaperModuliA2W G34PaperModuli G34CTrimAffineClassifiersProofs G34RetainedCubic

local notation "Theta" => PolarisedAbelianScheme.ThetaTypeLocally g34Delta
local notation "PAS" => PolarisedAbelianScheme.Satisfying 8 (g34N + 1)
local notation "Model" => (Fin (4 ^ 2) → ℂ)

/-- A polarised model at a frame rank `N = g34N`, read at rank `g34N`: theta type and polarised
pullbacks to fibres given at rank `g34N` and read at rank `N`.
Source: Lean 4 core, `Eq.rec` (the cast along `N = g34N`). -/
theorem polarisedModel_of_chartRank {S : Type} [CommRing S] [Algebra ℂ S] {N n : ℕ} (hN : N = g34N)
    {W : Type} (q : W → S →ₐ[ℂ] ℂ) (F_S : FramedPolarisedAbelianScheme 8 N n S)
    (F : W → FramedPolarisedAbelianScheme 8 g34N n ℂ)
    (hθ : Theta S F_S.toPolarisedAbelianScheme)
    (hpb : ∀ w, PolarisedAbelianScheme.IsPullback (q w).toRingHom F_S.toPolarisedAbelianScheme
      (g34_atChartRank hN (F w)).toPolarisedAbelianScheme) :
    ∃ X : PolarisedAbelianScheme 8 (g34N + 1) n S, Theta S X ∧
      ∀ w, PolarisedAbelianScheme.IsPullback (q w).toRingHom X (F w).toPolarisedAbelianScheme := by
  subst hN
  exact ⟨_, hθ, hpb⟩

/-- The retained set `{q₀ · s ≠ 0}` of an open `W₀` of the cube chart's domain, read as an open of
the period domain.
Source: Mathlib v4.36.0, `IsOpen.isOpenMap_subtype_val`. -/
def retainedPeriodOpen {b : wtr_Domain 4} {W₀ : TopologicalSpace.Opens (graphCubeFrameAt b).domain}
    {R₀ : Type} [CommRing R₀] [Algebra ℂ R₀] (q₀ : W₀ → R₀ →ₐ[ℂ] ℂ) (s : R₀)
    (hopen : IsOpen {w : W₀ | q₀ w s ≠ 0}) : TopologicalSpace.Opens (wtr_Domain 4) where
  carrier := {p | ∃ h : p ∈ (graphCubeFrameAt b).domain,
    ∃ h' : (⟨p, h⟩ : (graphCubeFrameAt b).domain) ∈ W₀, q₀ ⟨⟨p, h⟩, h'⟩ s ≠ 0}
  is_open' := by
    have heq : {p | ∃ h : p ∈ (graphCubeFrameAt b).domain,
        ∃ h' : (⟨p, h⟩ : (graphCubeFrameAt b).domain) ∈ W₀, q₀ ⟨⟨p, h⟩, h'⟩ s ≠ 0} =
        Subtype.val '' (Subtype.val '' {w : W₀ | q₀ w s ≠ 0}) := by
      ext p
      constructor
      · rintro ⟨h, h', hs⟩
        exact ⟨⟨p, h⟩, ⟨⟨⟨p, h⟩, h'⟩, hs, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨⟨⟨p', h⟩, h'⟩, hs, rfl⟩, rfl⟩
        exact ⟨h, h', hs⟩
    rw [heq]
    exact (graphCubeFrameAt b).domain.isOpen.isOpenMap_subtype_val _
      (W₀.isOpen.isOpenMap_subtype_val _ hopen)

/-- A retained point lies in the retained period open.
Source: Lean 4 core, `Exists.intro`. -/
theorem mem_retainedPeriodOpen_of {b : wtr_Domain 4}
    {W₀ : TopologicalSpace.Opens (graphCubeFrameAt b).domain}
    {R₀ : Type} [CommRing R₀] [Algebra ℂ R₀] {q₀ : W₀ → R₀ →ₐ[ℂ] ℂ} {s : R₀}
    (hopen : IsOpen {w : W₀ | q₀ w s ≠ 0}) {y : W₀} (hy : q₀ y s ≠ 0) :
    y.val.val ∈ retainedPeriodOpen q₀ s hopen :=
  ⟨y.val.property, y.property, hy⟩

/-- The retained point of `W₀` over a period of the retained period open.
Source: Lean 4 core, `Exists.fst`. -/
def retainedPoint {b : wtr_Domain 4} {W₀ : TopologicalSpace.Opens (graphCubeFrameAt b).domain}
    {R₀ : Type} [CommRing R₀] [Algebra ℂ R₀] {q₀ : W₀ → R₀ →ₐ[ℂ] ℂ} {s : R₀}
    (hopen : IsOpen {w : W₀ | q₀ w s ≠ 0}) (w : retainedPeriodOpen q₀ s hopen) :
    {y : W₀ // q₀ y s ≠ 0} :=
  have hw : ∃ h : w.1 ∈ (graphCubeFrameAt b).domain,
      ∃ h' : (⟨w.1, h⟩ : (graphCubeFrameAt b).domain) ∈ W₀, q₀ ⟨⟨w.1, h⟩, h'⟩ s ≠ 0 := w.2
  ⟨⟨⟨w.1, hw.fst⟩, hw.snd.fst⟩, hw.snd.snd⟩

example {b : wtr_Domain 4} {W₀ : TopologicalSpace.Opens (graphCubeFrameAt b).domain}
    {R₀ : Type} [CommRing R₀] [Algebra ℂ R₀] {q₀ : W₀ → R₀ →ₐ[ℂ] ℂ} {s : R₀}
    (hopen : IsOpen {w : W₀ | q₀ w s ≠ 0}) (w : retainedPeriodOpen q₀ s hopen) :
    (retainedPoint hopen w).val.val.val = w.val :=
  rfl

/-- Retained evaluations holomorphic on the retained set of `W₀` are holomorphic on the retained
period open, for the manifold structure of the period domain.
Source: Mathlib v4.36.0, `contMDiffAt_subtype_iff` and `ContMDiffAt.congr_of_eventuallyEq`;
`anb_manifold_isHolFun_iff`. -/
theorem retainedPoint_holomorphic {b : wtr_Domain 4}
    {W₀ : TopologicalSpace.Opens (graphCubeFrameAt b).domain}
    {R₀ : Type} [CommRing R₀] [Algebra ℂ R₀] {q₀ : W₀ → R₀ →ₐ[ℂ] ℂ} {s : R₀}
    (hopen : IsOpen {w : W₀ | q₀ w s ≠ 0}) {B : Type} [CommRing B] [Algebra ℂ B]
    (q_s : {y : W₀ // q₀ y s ≠ 0} → B →ₐ[ℂ] ℂ)
    (hq : ∀ r : B, (an_manifoldSpace Model W₀).IsHolFun
      (fun x : {w : W₀ | q₀ w s ≠ 0} ↦ q_s x r)) (r : B) :
    (an_manifoldSpace Model (wtr_Domain 4)).IsHolFun
      (fun w : (retainedPeriodOpen q₀ s hopen : Set (wtr_Domain 4)) ↦ q_s (retainedPoint hopen w) r) := by
  classical
  let g : W₀ → ℂ := fun y ↦ if h : q₀ y s ≠ 0 then q_s ⟨y, h⟩ r else 0
  let G : wtr_Domain 4 → ℂ := fun p ↦
    if h : p ∈ retainedPeriodOpen q₀ s hopen then q_s (retainedPoint hopen ⟨p, h⟩) r else 0
  have hg : ContMDiffOn 𝓘(ℂ, Model) 𝓘(ℂ, ℂ) ω g {w : W₀ | q₀ w s ≠ 0} := by
    refine (anb_manifold_isHolFun_iff g hopen).1 ?_
    have hfun : (fun x : {w : W₀ | q₀ w s ≠ 0} ↦ g x) =
        fun x : {w : W₀ | q₀ w s ≠ 0} ↦ q_s x r := by
      funext x
      exact dite_eq_left x.2
    rw [hfun]
    exact hq r
  have hfun : (fun w : (retainedPeriodOpen q₀ s hopen : Set (wtr_Domain 4)) ↦
      q_s (retainedPoint hopen w) r) =
      fun w : (retainedPeriodOpen q₀ s hopen : Set (wtr_Domain 4)) ↦ G w := by
    funext w
    change _ = (if h : (w : wtr_Domain 4) ∈ retainedPeriodOpen q₀ s hopen then
      q_s (retainedPoint hopen ⟨w, h⟩) r else 0)
    rw [dite_eq_left (show (w : wtr_Domain 4) ∈ retainedPeriodOpen q₀ s hopen from w.2)]
    rfl
  rw [hfun]
  refine (anb_manifold_isHolFun_iff G (retainedPeriodOpen q₀ s hopen).isOpen).2 ?_
  intro p hp
  let y := retainedPoint hopen ⟨p, hp⟩
  have hy : ContMDiffAt 𝓘(ℂ, Model) 𝓘(ℂ, ℂ) ω g y.val :=
    (hg y.val y.property).contMDiffAt (hopen.mem_nhds y.property)
  have hyG : ContMDiffAt 𝓘(ℂ, Model) 𝓘(ℂ, ℂ) ω (fun z : W₀ ↦ G z.val.val) y.val := by
    refine hy.congr_of_eventuallyEq ?_
    filter_upwards [hopen.mem_nhds y.property] with z hz
    have hzU : z.val.val ∈ retainedPeriodOpen q₀ s hopen := mem_retainedPeriodOpen_of hopen hz
    change (if h : z.val.val ∈ retainedPeriodOpen q₀ s hopen then
      q_s (retainedPoint hopen ⟨z.val.val, h⟩) r else 0) =
        if h : q₀ z s ≠ 0 then q_s ⟨z, h⟩ r else 0
    rw [dite_eq_left hzU, dite_eq_left hz]
    exact congrArg (fun y ↦ q_s y r) (Subtype.ext (Subtype.ext (Subtype.ext rfl)))
  have hD : ContMDiffAt 𝓘(ℂ, Model) 𝓘(ℂ, ℂ) ω
      (fun z : (graphCubeFrameAt b).domain ↦ G z.val) y.val.val :=
    contMDiffAt_subtype_iff.1 hyG
  exact (contMDiffAt_subtype_iff.1 hD).contMDiffWithinAt

/-- Proofs for P1, the ordinary classifier. -/
theorem g34_cTrim_ordinaryClassifier_aux {n : ℕ} (Mo : OrdinaryModel n) (D : MarkedFibres n)
    {B : Type} [CommRing B] [Algebra ℂ B]
    (X_B : PolarisedAbelianScheme 8 (g34N + 1) n B) (hThetaB : Theta B X_B)
    {U : Type} (m : U → wtr_Domain 4) (q_B : U → B →ₐ[ℂ] ℂ)
    (hpb : ∀ w, PolarisedAbelianScheme.IsPullback (q_B w).toRingHom X_B
      (D.obj (m w)).toPolarisedAbelianScheme) :
    ∃ u : PAS n Theta B, u.val = X_B ∧
      ∀ w, (Mo.pt ℂ (𝟙 _) (objPair D.obj D.thetaType D.w (m w)).1).1 =
        (coefficientSpecMap (q_B w)).left ≫ (Mo.pt B (coefficientSpec B).hom u).1 := by
  refine ⟨⟨X_B, hThetaB⟩, rfl, fun w ↦ ?_⟩
  exact Mo.fine.pt_pullback B ℂ (q_B w).toRingHom (coefficientSpec B).hom (𝟙 _)
    (coefficientSpecMap_comp_hom (q_B w)) _ (objPair D.obj D.thetaType D.w (m w)).1 (hpb w)

/-- Proofs for P2, a C-trim classifying chart from ordinary classifier inputs. -/
theorem cTrimClassifyingChart_of_ordinary_aux {n : ℕ} (hn : 3 ≤ n) (D : MarkedFibres n)
    {b : wtr_Domain 4} {B : Type} [CommRing B] [Algebra ℂ B] [Algebra.FiniteType ℂ B]
    (X_B : PolarisedAbelianScheme 8 (g34N + 1) n B) (hThetaB : Theta B X_B)
    (U : TopologicalSpace.Opens (wtr_Domain 4)) (hb : b ∈ U) (q_B : U → B →ₐ[ℂ] ℂ)
    (hhol : ∀ x : B, (an_manifoldSpace Model (wtr_Domain 4)).IsHolFun
      (fun w : (U : Set (wtr_Domain 4)) ↦ q_B w x))
    (hpb : ∀ w : U, PolarisedAbelianScheme.IsPullback (q_B w).toRingHom X_B
      (D.obj w.1).toPolarisedAbelianScheme) :
    Nonempty (CTrimClassifyingChart D b) := by
  obtain ⟨u, -, hpt⟩ := g34_cTrim_ordinaryClassifier_aux (g34ChosenOrdinaryModel n hn) D X_B
    hThetaB (fun w : U ↦ w.1) q_B hpb
  exact ⟨CTrimClassifyingChart.mk hn B U hb q_B hhol u hpt⟩

/-- Proofs for P3 at one centre: a C-trim classifying chart from the native witness. -/
theorem cTrimClassifyingChart_of_nativeWitness_aux {n : ℕ} (hn : 3 ≤ n) {D : MarkedFibres n}
    {b : wtr_Domain 4} (W : CTrimNativeWitness D b) :
    Nonempty (CTrimClassifyingChart D b) := by
  have hB4 := retainedCubic_directB W.flatChart hn
    (fun w ↦ g34_atChartRank (g34_graphCubeFrameAt_rank b) (W.F w)) W.δ W.label W.marks W.frame
    W.holomorphic
  obtain ⟨s, q_s, F_S, C, hmarks, hbase⟩ := hB4
  have hθ := retainedCubic_thetaType_of_evaluatedFrame
    (F := fun w ↦ g34_atChartRank (g34_graphCubeFrameAt_rank b) (W.F w)) C hmarks W.e
    (fun w ↦ W.adapted w.val)
  have hmodel := polarisedModel_of_chartRank (g34_graphCubeFrameAt_rank b) q_s F_S
    (fun w ↦ W.F w.val) hθ (fun w ↦ isPullback_of_framedBaseChangeAlong (hbase w))
  obtain ⟨X, hX, hpb⟩ := hmodel
  have hev := g34_retainedEvaluations_holomorphic W.holomorphic s q_s C.evaluationsOver
  obtain ⟨hopen, hq⟩ := hev
  have hb : b ∈ retainedPeriodOpen W.q₀ s hopen := by
    have h := mem_retainedPeriodOpen_of hopen C.centre
    rwa [W.centre] at h
  refine cTrimClassifyingChart_of_ordinary_aux hn D X hX (retainedPeriodOpen W.q₀ s hopen) hb
    (fun w ↦ q_s (retainedPoint hopen w)) (retainedPoint_holomorphic hopen q_s hq) fun w ↦ ?_
  have h := hpb (retainedPoint hopen w)
  rw [W.polarised] at h
  exact h

/-- Proofs for P3: a C-trim classifying chart at every period from native witnesses. -/
theorem exists_cTrimClassifyingChart_aux {n : ℕ} (hn : 3 ≤ n) (D : MarkedFibres n)
    (hW : ∀ b : wtr_Domain 4, Nonempty (CTrimNativeWitness D b)) :
    ∀ b : wtr_Domain 4, Nonempty (CTrimClassifyingChart D b) := by
  exact fun b ↦ (hW b).elim fun W ↦ cTrimClassifyingChart_of_nativeWitness_aux hn W

/-- Proofs for P4: U4a-1 from native witnesses at every period. -/
theorem g34HolomorphicClassifyingMap_of_nativeWitnesses_aux {n : ℕ} (hn : 3 ≤ n)
    (D : MarkedFibres n) (hW : ∀ b : wtr_Domain 4, Nonempty (CTrimNativeWitness D b)) :
    g34HolomorphicClassifyingMap_target n hn := by
  exact g34HolomorphicClassifyingMap_of_presentation
    (g34ClassifyingAffineCoordinates_of_cTrimCharts D hn (exists_cTrimClassifyingChart_aux hn D hW))

#print axioms polarisedModel_of_chartRank
#print axioms retainedPoint_holomorphic
#print axioms g34_cTrim_ordinaryClassifier_aux
#print axioms cTrimClassifyingChart_of_ordinary_aux
#print axioms cTrimClassifyingChart_of_nativeWitness_aux
#print axioms exists_cTrimClassifyingChart_aux
#print axioms g34HolomorphicClassifyingMap_of_nativeWitnesses_aux

end HodgeLean.Foundations.Program.G34Native.G34CTrimOrdinaryChartProofs
