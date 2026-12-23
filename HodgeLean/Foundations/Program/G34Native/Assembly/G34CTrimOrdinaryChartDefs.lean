module

public import HodgeLean.Foundations.Program.G34Native.Assembly.G34CTrimClassifyingChartDefs
public import HodgeLean.Foundations.Program.G34Native.Assembly.G34CTrimAffineClassifiersProofs
public import HodgeLean.Foundations.Program.G34Native.Assembly.G34CTrimInterface
public import HodgeLean.Foundations.Program.G34Native.Assembly.G34RetainedCubicSpecializationDefs

/-! # G34 C1.3, (III) path: the native witness at a centre

B4's inputs at a period `b` (`retainedCubic_directB`): A3's pivots and A6's flat chart on an open
`W₀` of the cube chart's domain around a point over `b`, framed fibres `F w` at the frame rank
`g34N` whose polarised parts are those of the marked fibres `D.obj w`, their identifications
`δ w` with the universal fibres meeting the retained cubic immersion and marks, holomorphic
coefficient evaluations, and a theta-adapted frame index for the fibres read at the chart rank.
The frames of `F w` come from the cube chart at `b` and are not required to be those of
`D.obj w`: only the polarised parts enter the ordinary clause of a C-trim chart. Not a
construction and no instance is claimed. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory HodgeLean.Papers
open HodgeLean.Foundations.Library.Hilbert
open HodgeLean.Foundations.Library.Hilbert.EmbeddedFramedLocus
open HodgeLean.Foundations.Library.Hilbert.EmbeddedFramedLocus.CTrimJointMap
open HodgeLean.Foundations.Program.G34Native.BoundaryPeriodTorus (GraphCubeFrameData graphCubeFrameAt)
open scoped Manifold

namespace HodgeLean.Foundations.Program.G34Native

open G34PaperHmwc G34PaperModuliA2W G34CTrimAffineClassifiersProofs G34RetainedCubic

local notation "N(" b ")" => GraphCubeFrameData.n (graphCubeFrameAt b)
local notation "Model" => (Fin (4 ^ 2) → ℂ)

/-- The C1.3 native witness at the period `b` for the marked fibres `D`: B4's inputs
(`retainedCubic_directB`) on an open `W₀` of the cube chart's domain containing a point `w₀` over
`b`, for framed fibres `F w` whose polarised parts are those of `D.obj w`, together with a frame
index for which the fibres, read at the chart rank, are theta adapted
(`retainedCubic_thetaType_of_evaluatedFrame`).
Source: G34 v1.5 (weil-qsqrt3-v1.5.tex), §2.1 (subsec:moduli, TeX lines 149–150) and §6
(thm:transfer, TeX lines 369–371), checked against source. -/
structure CTrimNativeWitness {n : ℕ} (D : MarkedFibres n) (b : wtr_Domain 4) : Type 1 where
  /-- The Grassmannian degree data of A5. -/
  d : ℕ
  k : ℕ
  /-- The open of the cube chart's domain. -/
  W₀ : TopologicalSpace.Opens (graphCubeFrameAt b).domain
  /-- The coefficient algebras of A3. -/
  R : Type
  R₀ : Type
  [commRingR : CommRing R]
  [commRingR₀ : CommRing R₀]
  [algebraR : Algebra ℂ R]
  [algebraR₀ : Algebra ℂ R₀]
  [finiteTypeR₀ : Algebra.FiniteType ℂ R₀]
  a₀ : R →ₐ[ℂ] R₀
  q : W₀ → R →ₐ[ℂ] ℂ
  q₀ : W₀ → R₀ →ₐ[ℂ] ℂ
  /-- The point of `W₀` over the centre. -/
  w₀ : W₀
  centre : w₀.val.val = b
  /-- A3's pivots and A6's flat chart. -/
  A₃ : A3MarkedPivots (N(b)) a₀ q q₀ w₀
  i : coefficientSpec R₀ ⟶ projectiveDegreeGrassmannian (N(b)) d k
  flatChart : RetainedCubicFlatChart A₃ i
  /-- The framed fibres on `W₀`, with the polarised parts of the marked fibres. -/
  F : W₀ → FramedPolarisedAbelianScheme 8 g34N n ℂ
  polarised : ∀ w, (F w).toPolarisedAbelianScheme = (D.obj w.val.val).toPolarisedAbelianScheme
  δ : ∀ w, Over.mk (g34_atChartRank (g34_graphCubeFrameAt_rank b) (F w)).f ≅
    (boundary_g34_universalFamily.univ w.val.val).X
  label : ∀ w j, orderedMark (g34_atChartRank (g34_graphCubeFrameAt_rank b) (F w)) j ≫
    (δ w).hom.left ≫ retainedCubicImmersion (b := b) w.val =
      retainedCubicMarkImage (b := b) n w.val j
  marks : ∀ w j, A₃.p w j = retainedCubicMarkImage (b := b) n w.val j
  frame : ∀ w, (g34_atChartRank (g34_graphCubeFrameAt_rank b) (F w)).frame.toProj =
    (δ w).hom.left ≫ retainedCubicImmersion (b := b) w.val
  holomorphic : ∀ x, MDifferentiable 𝓘(ℂ, Model) 𝓘(ℂ, ℂ) (fun w : W₀ ↦ q₀ w x)
  /-- The theta-adapted frame index at the chart rank. -/
  e : Fin (N(b) + 1) ≃ ((i : Fin 8) → ZMod (g34Delta i))
  adapted : ∀ w, (g34_atChartRank (g34_graphCubeFrameAt_rank b) (F w)).IsThetaAdapted g34Delta e

attribute [instance] CTrimNativeWitness.commRingR CTrimNativeWitness.commRingR₀
  CTrimNativeWitness.algebraR CTrimNativeWitness.algebraR₀ CTrimNativeWitness.finiteTypeR₀

example {n : ℕ} {D : MarkedFibres n} {b : wtr_Domain 4} (W : CTrimNativeWitness D b) :
    W.w₀.val.val = b :=
  W.centre

#print axioms CTrimNativeWitness

end HodgeLean.Foundations.Program.G34Native
