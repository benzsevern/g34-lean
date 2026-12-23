module

public import HodgeLean.Foundations.Program.G34Native.Assembly.G34NativeWitnessUnitsProofs

/-! # G34 native witness units

Implication from the prescribed marked fibres to the local inputs of the native witness. The coefficient and frame
comparisons use the same retained graph chart. U10 and O1.5 are named consumers. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits HodgeLean.Papers
open AlgebraicGeometry.Scheme.Modules MvPolynomial
open HodgeLean.Foundations.Algebraic
open HodgeLean.Foundations.Library.Hilbert
open HodgeLean.Foundations.Library.Hilbert.EmbeddedFramedLocus
open HodgeLean.Foundations.Library.Hilbert.EmbeddedFramedLocus.CTrimJointMap
open HodgeLean.Foundations.Program.G34Native.BoundaryPeriodTorus
open scoped ContDiff Manifold

namespace HodgeLean.Foundations.Program.G34Native.G34RetainedCubic

open G34PaperHmwc G34PaperModuliA2W G34CTrimAffineClassifiersProofs

local notation "N[" b "]" => GraphCubeFrameData.n (graphCubeFrameAt b)
local notation "Model" => (Fin (4 ^ 2) → ℂ)
local notation "Cover" => ((Fin 4 ⊕ Fin 4) → ℂ)
local notation "centre[" b "]" =>
  Subtype.mk b (GraphCubeFrameData.center_mem (graphCubeFrameAt b))
local notation "chartF[" b ", " F "]" => g34_atChartRank (g34_graphCubeFrameAt_rank b) F

/-- U1. Compare the actual polarization with the hyperplane pullback along the retained chart.
Source: G34 v1.5 (weil-qsqrt3-v1.5.tex), §2.1 (subsec:moduli), TeX line 150,
checked against source for the marked family.
The exact line comparison uses the cubic field and the overlap isomorphism. -/
theorem markedFibres_retainedLine
    {n : ℕ} (D : MarkedFibres n) {b : wtr_Domain 4} (w : (graphCubeFrameAt b).domain) :
    Nonempty (((Scheme.Modules.pullback ((D.objIso w.val).hom.left ≫ retainedCubicImmersion w)).obj
      (ProjSpace.twistingSheaf ℂ N[b])) ≅ (D.obj w.val).pol) :=
  G34NativeWitnessUnitsProofs.markedFibres_retainedLine_aux D w

/-- U2. The degree and Hilbert polynomial are uniform on the domain of the retained chart.
Source: G34 v1.5 (weil-qsqrt3-v1.5.tex), §2.1 (subsec:moduli), TeX line 150,
checked against source for the marked family. -/
theorem markedFibres_retainedDegreeData
    {n : ℕ} (hn : 3 ≤ n) (D : MarkedFibres n) (b : wtr_Domain 4) :
    ∃ d k : ℕ, RetainedNativeDegree b d k :=
  G34NativeWitnessUnitsProofs.markedFibres_retainedDegreeData_aux hn D b

/-- U3. Read the marked homogeneous values and the fixed sample minor holomorphically.
Source: G34 v1.5 (weil-qsqrt3-v1.5.tex), §6 (thm:transfer), TeX lines 369–371,
checked against source for the local period family. -/
theorem retainedCubicMarkValues_holomorphic
    {b : wtr_Domain 4} (n : ℕ) {d k : ℕ}
    (sample : Fin k → Cover) (pivot : Fin k → RetainedCubicMonomial N[b] d) :
    (∀ j, ContMDiff 𝓘(ℂ, Model) 𝓘(ℂ, Fin (N[b] + 1) → ℂ) ω
      (fun w : (graphCubeFrameAt b).domain ↦ retainedCubicMarkValues n w j)) ∧
    ∀ a l, ContMDiff 𝓘(ℂ, Model) 𝓘(ℂ, ℂ) ω
      (fun w : (graphCubeFrameAt b).domain ↦ retainedCubicSampleMinor sample pivot w a l) :=
  G34NativeWitnessUnitsProofs.retainedCubicMarkValues_holomorphic_aux n sample pivot

/-- U4. The joint substitution in the normalized degree entries and seventeen marks has a
finite-type detecting algebra whose evaluations are holomorphic at every coefficient.
Source: G34 v1.5 (weil-qsqrt3-v1.5.tex), §6 (thm:transfer), TeX lines 369–371,
checked against source for the local period family. -/
theorem retainedCubic_exists_detectingCoefficients_holomorphic
    {b : wtr_Domain 4} (n : ℕ) {d k s : ℕ}
    (W : TopologicalSpace.Opens (graphCubeFrameAt b).domain) (hb : centre[b] ∈ W)
    (sample : Fin k → Cover) (pivot : Fin k → RetainedCubicMonomial N[b] d)
    (B : Fin s → Fin k → (graphCubeFrameAt b).domain → ℂ)
    (hB : ∀ j l, ContMDiffOn 𝓘(ℂ, Model) 𝓘(ℂ, ℂ) ω (B j l) W)
    (c : Fin 17 → Fin (N[b] + 1))
    (hc : ∀ (w : W) j, retainedCubicMarkValues n w.val j (c j) ≠ 0)
    {R : Type} [CommRing R] [Algebra ℂ R] [Algebra.FiniteType ℂ R]
    (q : W → R →ₐ[ℂ] ℂ)
    (hq : ∀ r, MDifferentiable 𝓘(ℂ, Model) 𝓘(ℂ, ℂ) (fun w : W ↦ q w r))
    (δ : R)
    (hδ : ∀ w : W, MvPolynomial.eval₂ (q w).toRingHom
      (retainedCubicJointEntries c (retainedCubicSampleMinor sample pivot w.val).det
        (fun j l ↦ B j l w.val) (retainedCubicMarkValues n w.val))
      (retainedCubicJointDenominator N[b] s k δ) ≠ 0) :
    ∃ (R₀ : Type) (ring : CommRing R₀), letI := ring
      ∃ (alg : Algebra ℂ R₀), letI := alg
        ∃ (a₀ : R →ₐ[ℂ] R₀) (q₀ : W → R₀ →ₐ[ℂ] ℂ)
          (A : A3MarkedPivots N[b] a₀ q q₀ ⟨centre[b], hb⟩)
          (rows : Fin s ≃ Fin A.degreeRows) (cols : Fin k ≃ Fin A.degreeColumns),
          Algebra.FiniteType ℂ R₀ ∧ A.c = c ∧
          A.v = (fun w ↦ retainedCubicMarkValues n w.val) ∧
          A.p = (fun w ↦ retainedCubicMarkImage n w.val) ∧
          (∀ w j l, A.BAt w (rows j) (cols l) = B j l w.val) ∧
          ∀ x, MDifferentiable 𝓘(ℂ, Model) 𝓘(ℂ, ℂ) (fun w : W ↦ q₀ w x) :=
  G34NativeWitnessUnitsProofs.retainedCubic_exists_detectingCoefficients_holomorphic_aux n W hb sample pivot B hB c hc q hq δ hδ

/-- U5. Choose the coefficient chart at the centre with the normalized quotient, ordered marks,
and holomorphic evaluations on the same open.
Source: G34 v1.5 (weil-qsqrt3-v1.5.tex), §2.1 (subsec:moduli), TeX line 150,
checked against source for the marked family. -/
theorem retainedCubic_nativeCoefficientChart
    {b : wtr_Domain 4} (n : ℕ) {d k : ℕ} (hDegree : RetainedNativeDegree b d k) :
    Nonempty (RetainedNativeCoefficientChart b n d k) :=
  G34NativeWitnessUnitsProofs.retainedCubic_nativeCoefficientChart_aux n hDegree

/-- U6. The evaluated ideal of this quotient gives the flat chart with its ordered ambient sections.
Source: G34 v1.5 (weil-qsqrt3-v1.5.tex), §6 (lem:locus, TeX lines 352–354 and
357–359, and thm:transfer, lines 369–371), checked against source for the Hilbert-scheme setting. -/
theorem retainedCubic_nativeFlatChart
    {b : wtr_Domain 4} {n d k : ℕ} (hDegree : RetainedNativeDegree b d k)
    (C : RetainedNativeCoefficientChart b n d k) :
    Nonempty (RetainedCubicFlatChart C.pivots C.i) :=
  G34NativeWitnessUnitsProofs.retainedCubic_nativeFlatChart_aux hDegree C

/-- U7a. A vanishing combination of pulled-back coordinate sections vanishes on every
graph lift, with the same coefficients in the retained homogeneous coordinates.
Source: G34 v1.5 (weil-qsqrt3-v1.5.tex), §2.1 (subsec:moduli), TeX line 150,
checked against source for the marked family. -/
theorem retainedCubic_coordinateCombination_vanishes
    {n : ℕ} (D : MarkedFibres n) {b : wtr_Domain 4} (w : (graphCubeFrameAt b).domain)
    (eL : (Scheme.Modules.pullback ((D.objIso w.val).hom.left ≫ retainedCubicImmersion w)).obj
      (ProjSpace.twistingSheaf ℂ N[b]) ≅ (D.obj w.val).pol)
    (a : Fin (N[b] + 1) → ℂ)
    (hzero :
      let X := D.obj w.val
      let j := (D.objIso w.val).hom.left ≫ retainedCubicImmersion w
      let σ := fun i ↦ eL.hom.app ⊤
        (((Scheme.Modules.pullbackPushforwardAdjunction j).unit.app
          (ProjSpace.twistingSheaf ℂ N[b])).app ⊤ (ProjSpace.twistingCoordinateSection ℂ N[b] i))
      (∑ i, ((X.f.appLE ⊤ ⊤ le_rfl).hom ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom (a i))) •
        σ i) = 0)
    (z : Cover) :
    (∑ i, a i * (graphCubeFrameAt b).values (w, z) i) = 0 :=
  G34NativeWitnessUnitsProofs.retainedCubic_coordinateCombination_vanishes_aux D w eL a hzero z

/-- U7b. The coordinate sections transported through the exact line isomorphism give a
basis and present the specified retained immersion.
Source: G34 v1.5 (weil-qsqrt3-v1.5.tex), §2.1 (subsec:moduli), TeX line 150,
checked against source for the marked family.
The comparison also uses FLT (2026), at 6e837e75, the pullback of a projective presentation. -/
theorem markedFibres_retainedSectionBasis
    {n : ℕ} (D : MarkedFibres n) {b : wtr_Domain 4} (w : (graphCubeFrameAt b).domain)
    (eL : (Scheme.Modules.pullback ((D.objIso w.val).hom.left ≫ retainedCubicImmersion w)).obj
      (ProjSpace.twistingSheaf ℂ N[b]) ≅ (D.obj w.val).pol) :
    let X := D.obj w.val
    let j := (D.objIso w.val).hom.left ≫ retainedCubicImmersion w
    ∃ P : X.pol.ProjPresentation X.f N[b],
      P.toProj = j ∧
      (∀ i, P.σ i = eL.hom.app ⊤
        (((Scheme.Modules.pullbackPushforwardAdjunction j).unit.app
          (ProjSpace.twistingSheaf ℂ N[b])).app ⊤ (ProjSpace.twistingCoordinateSection ℂ N[b] i))) ∧
      Scheme.Modules.IsSectionBasis X.f X.pol P.σ :=
  G34NativeWitnessUnitsProofs.markedFibres_retainedSectionBasis_aux D w eL

/-- U8. Install the retained frame while keeping the original polarized fibre. Its comparison
with the graph fibre is the rank transport followed by the original marked isomorphism.
Source: G34 v1.5 (weil-qsqrt3-v1.5.tex), §6 (thm:transfer), TeX lines 369–371,
checked against source for the local period family. -/
theorem markedFibres_reframeAtChart
    {n : ℕ} (D : MarkedFibres n) {b : wtr_Domain 4} (w : (graphCubeFrameAt b).domain) :
    ∃ (F : FramedPolarisedAbelianScheme 8 g34N n ℂ)
      (_ : F.toPolarisedAbelianScheme = (D.obj w.val).toPolarisedAbelianScheme)
      (hbase : Over.mk (chartF[b, F]).f = Over.mk (D.obj w.val).f),
      (chartF[b, F]).frame.toProj =
        ((eqToIso hbase) ≪≫ D.objIso w.val).hom.left ≫ retainedCubicImmersion w :=
  G34NativeWitnessUnitsProofs.markedFibres_reframeAtChart_aux D w

/-- U9. The prescribed comparison from U8 sends each ordered label to the fixed retained mark.
Source: G34 v1.5 (weil-qsqrt3-v1.5.tex), §2.1 (subsec:moduli), TeX line 150,
checked against source for the marked family. -/
theorem markedFibres_retainedLabel
    {n : ℕ} (D : MarkedFibres n) {b : wtr_Domain 4} (w : (graphCubeFrameAt b).domain)
    (F : FramedPolarisedAbelianScheme 8 g34N n ℂ)
    (hPolarised : F.toPolarisedAbelianScheme = (D.obj w.val).toPolarisedAbelianScheme)
    (hbase : Over.mk (chartF[b, F]).f = Over.mk (D.obj w.val).f) (j : Fin 17) :
    orderedMark (chartF[b, F]) j ≫
      ((eqToIso hbase) ≪≫ D.objIso w.val).hom.left ≫ retainedCubicImmersion w =
      retainedCubicMarkImage n w j :=
  G34NativeWitnessUnitsProofs.markedFibres_retainedLabel_aux D w F hPolarised hbase j

example (b : wtr_Domain 4) : (centre[b]).val = b := rfl

#print axioms markedFibres_retainedLine
#print axioms markedFibres_retainedDegreeData
#print axioms retainedCubicMarkValues_holomorphic
#print axioms retainedCubic_exists_detectingCoefficients_holomorphic
#print axioms retainedCubic_nativeCoefficientChart
#print axioms retainedCubic_nativeFlatChart
#print axioms retainedCubic_coordinateCombination_vanishes
#print axioms markedFibres_retainedSectionBasis
#print axioms markedFibres_reframeAtChart
#print axioms markedFibres_retainedLabel

end HodgeLean.Foundations.Program.G34Native.G34RetainedCubic
