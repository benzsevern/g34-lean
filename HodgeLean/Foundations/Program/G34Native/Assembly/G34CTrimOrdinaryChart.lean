module

public import HodgeLean.Foundations.Program.G34Native.Assembly.G34CTrimOrdinaryChartProofs

/-! # G34 C1.3, (III) path: U4a-1 through the ordinary clause of C3a

Implications only. P1: a polarised family of theta type over a `ℂ`-algebra whose evaluations are
polarised pullbacks to the marked fibres classifies them in any ordinary fine presentation (the
ordinary clause of C3a, without its Weil structure and intertwining binders). P2: on an open
`U ∋ b` with holomorphic evaluations of a finite-type algebra this is a C-trim classifying chart
at `b`, with no Weil model. P3: the C1.3 native witness at `b` (`CTrimNativeWitness`) gives a
chart at `b`, and native witnesses at every period give charts at every period. P4: they give
U4a-1, `g34HolomorphicClassifyingMap_target`, through C3b and the presentation reduction. No
native witness is constructed here. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory HodgeLean.Papers
open HodgeLean.Foundations.Analytic
open HodgeLean.Foundations.Library.Hilbert.EmbeddedFramedLocus
open scoped ContDiff Manifold

namespace HodgeLean.Foundations.Program.G34Native

open G34PaperHmwc G34PaperModuliA2W G34PaperModuli G34CTrimOrdinaryChartProofs

local notation "Theta" => PolarisedAbelianScheme.ThetaTypeLocally g34Delta
local notation "PAS" => PolarisedAbelianScheme.Satisfying 8 (g34N + 1)
local notation "Model" => (Fin (4 ^ 2) → ℂ)

/-- P1, the ordinary classifier: a theta-type polarised family `X_B` over a `ℂ`-algebra `B`
whose base changes along the evaluations `q_B w` are the polarised parts of the marked fibres
`D.obj (m w)` is a point `u` of the theta-type moduli functor over `B` with carrier `X_B`, whose
ordinary classifying point in `Mo` pulls back along each `Spec (q_B w)` to the classifying point
of the marked fibre. The ordinary clause of C3a (`g34_cTrim_affineClassifiers`) without
`action_B` and `hact`.
Source: G34 v1.5 (weil-qsqrt3-v1.5.tex), §2.1 (subsec:moduli, TeX line 150, the fine moduli of
polarized abelian varieties with level structure), checked against source. -/
theorem g34_cTrim_ordinaryClassifier {n : ℕ} (Mo : OrdinaryModel n) (D : MarkedFibres n)
    {B : Type} [CommRing B] [Algebra ℂ B]
    (X_B : PolarisedAbelianScheme 8 (g34N + 1) n B) (hThetaB : Theta B X_B)
    {U : Type} (m : U → wtr_Domain 4) (q_B : U → B →ₐ[ℂ] ℂ)
    (hpb : ∀ w, PolarisedAbelianScheme.IsPullback (q_B w).toRingHom X_B
      (D.obj (m w)).toPolarisedAbelianScheme) :
    ∃ u : PAS n Theta B, u.val = X_B ∧
      ∀ w, (Mo.pt ℂ (𝟙 _) (objPair D.obj D.thetaType D.w (m w)).1).1 =
        (coefficientSpecMap (q_B w)).left ≫ (Mo.pt B (coefficientSpec B).hom u).1 :=
  g34_cTrim_ordinaryClassifier_aux Mo D X_B hThetaB m q_B hpb

/-- P2: a theta-type polarised family over a finite-type `ℂ`-algebra, evaluations holomorphic on
an open `U ∋ b` of the period domain, and polarised pullbacks to the marked fibres along them
give a C-trim classifying chart at `b` (the chart construction of
`cTrimClassifyingChart_of_affineClassifiers` without a Weil model).
Source: G34 v1.5 (weil-qsqrt3-v1.5.tex), §2.1 (subsec:moduli, TeX line 150) and §6 (TeX lines
350 and 369, the holomorphic local period map), checked against source. -/
theorem cTrimClassifyingChart_of_ordinary {n : ℕ} (hn : 3 ≤ n) (D : MarkedFibres n)
    {b : wtr_Domain 4} {B : Type} [CommRing B] [Algebra ℂ B] [Algebra.FiniteType ℂ B]
    (X_B : PolarisedAbelianScheme 8 (g34N + 1) n B) (hThetaB : Theta B X_B)
    (U : TopologicalSpace.Opens (wtr_Domain 4)) (hb : b ∈ U) (q_B : U → B →ₐ[ℂ] ℂ)
    (hhol : ∀ x : B, (an_manifoldSpace Model (wtr_Domain 4)).IsHolFun
      (fun w : (U : Set (wtr_Domain 4)) ↦ q_B w x))
    (hpb : ∀ w : U, PolarisedAbelianScheme.IsPullback (q_B w).toRingHom X_B
      (D.obj w.1).toPolarisedAbelianScheme) :
    Nonempty (CTrimClassifyingChart D b) :=
  cTrimClassifyingChart_of_ordinary_aux hn D X_B hThetaB U hb q_B hhol hpb

/-- P3 at one centre: the C1.3 native witness at `b` gives a C-trim classifying chart at `b`
(B4 on the witness, theta type of its framed model, the rank transport to `g34N`, the retained
open read as an open of the period domain, then P2).
Source: G34 v1.5 (weil-qsqrt3-v1.5.tex), §2.1 (subsec:moduli, TeX lines 149–150) and §6
(thm:transfer, TeX lines 369–371), checked against source. -/
theorem cTrimClassifyingChart_of_nativeWitness {n : ℕ} (hn : 3 ≤ n) {D : MarkedFibres n}
    {b : wtr_Domain 4} (W : CTrimNativeWitness D b) :
    Nonempty (CTrimClassifyingChart D b) :=
  cTrimClassifyingChart_of_nativeWitness_aux hn W

/-- P3: native witnesses at every period give a C-trim classifying chart at every period, the
hypothesis of C3b (`g34ClassifyingAffineCoordinates_of_cTrimCharts`).
Source: G34 v1.5 (weil-qsqrt3-v1.5.tex), §2.1 (subsec:moduli, TeX line 150) and §6 (TeX line
369), checked against source. -/
theorem exists_cTrimClassifyingChart {n : ℕ} (hn : 3 ≤ n) (D : MarkedFibres n)
    (hW : ∀ b : wtr_Domain 4, Nonempty (CTrimNativeWitness D b)) :
    ∀ b : wtr_Domain 4, Nonempty (CTrimClassifyingChart D b) :=
  exists_cTrimClassifyingChart_aux hn D hW

/-- P4: native witnesses at every period give U4a-1, the holomorphic classifying map of the G34
fibres into every theta-type fine moduli, through P3, C3b and the presentation reduction.
Source: G34 v1.5 (weil-qsqrt3-v1.5.tex), §2.1 (subsec:moduli, TeX lines 148–150) and §6 (TeX
line 369), checked against source. -/
theorem g34HolomorphicClassifyingMap_of_nativeWitnesses {n : ℕ} (hn : 3 ≤ n) (D : MarkedFibres n)
    (hW : ∀ b : wtr_Domain 4, Nonempty (CTrimNativeWitness D b)) :
    g34HolomorphicClassifyingMap_target n hn :=
  g34HolomorphicClassifyingMap_of_nativeWitnesses_aux hn D hW

example {n : ℕ} {D : MarkedFibres n} {b : wtr_Domain 4} (C : CTrimClassifyingChart D b) :
    b ∈ C.U :=
  C.mem

#print axioms g34_cTrim_ordinaryClassifier
#print axioms cTrimClassifyingChart_of_ordinary
#print axioms cTrimClassifyingChart_of_nativeWitness
#print axioms exists_cTrimClassifyingChart
#print axioms g34HolomorphicClassifyingMap_of_nativeWitnesses

end HodgeLean.Foundations.Program.G34Native
