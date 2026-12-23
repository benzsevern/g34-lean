module

public import HodgeLean.Foundations.Program.G34Native.Assembly.G34PaperHmwcDefs
public import HodgeLean.Foundations.Library.Families.RelativeDegreeOneFramesDefs
public import HodgeLean.Foundations.Library.Analytic.HolomorphicPullback
public import HodgeLean.Foundations.Program.WeilPeriod.WeilPeriodFibreMarking

/-! # Charts and the marking for the exact G34 paper inverse -/

@[expose] public section

noncomputable section
set_option maxRecDepth 4000

open AlgebraicGeometry CategoryTheory
open HodgeLean.Papers HodgeLean.RealDefs HodgeLean.Foundations.Analytic
open HodgeLean.Foundations.Program HodgeLean.Foundations.CupProductOfNatural
open HodgeLean.Foundations.Library.Families
open scoped ContDiff Manifold TensorProduct

namespace HodgeLean.Foundations.Program.G34Native.G34PaperInverseCharts

open G34PaperHmwc G34PaperModuli

local notation "B" => wtr_Domain 4
local notation "V" => (Fin (4 ^ 2) → ℂ)

local notation "Λ" => weil_period_Lattice (Fin 4 ⊕ Fin 4)

/-- The holomorphic manifold atlas used on an open target of the exact paper map.
Source: G34 v1.5, §2.1, Moduli, and §6, proof of `thm:transfer` (checked against source). -/
structure PaperInverseManifoldAtlas (T : Type) [TopologicalSpace T] where
  charted : ChartedSpace V T
  manifold : letI := charted
    IsManifold 𝓘(ℂ, V) ω T
  hausdorff : T2Space T
  secondCountable : SecondCountableTopology T

/-- The analytic space of the chosen manifold charts with their original topology.
Source: G34 v1.5, §2.1, Moduli (checked against source), and `an_manifoldSpace`. -/
def PaperInverseManifoldAtlas.analyticSpace {T : Type} [TopologicalSpace T]
    (atlas : PaperInverseManifoldAtlas T) : an_ReducedSpace T := by
  letI := atlas.charted
  letI := atlas.manifold
  letI := atlas.hausdorff
  letI := atlas.secondCountable
  exact an_manifoldSpace V T

variable {n : ℕ} {M : OrdinaryModel n} (K : WeilModel M) (D : MarkedFibres n)
    (hc : Continuous (weilClassifyingMap K.ptK D.obj D.thetaType D.w))
    (e : OpenPartialHomeomorph B (ComplexPoint (K.paper D)))

/-- Identify the actual paper fibre at `y` with the retained Weil graph fibre
in the branch selected by `e`.
Source: G34 v1.5, §6, proof of `thm:transfer` (checked against source), and `WeilModel.paperIso`. -/
def paperInverseFibreIso (hn : 3 ≤ n) (he : Set.EqOn (K.paperPoint D hc) e e.source)
    (y : e.target) :
    (b1_complexFiber (K.paperFamily D hn) y.val).total ≅
      (weil_period_fibre 3 1 (by norm_num) (e.symm y)).X := by
  let m := e.symm y
  have h : K.paperPoint D hc m = y.val :=
    (he (e.map_target y.property)).trans (e.right_inv y.property)
  exact eqToIso (congrArg (fun z : ComplexPoint (K.paper D) ↦
      (b1_complexFiber (K.paperFamily D hn) z).total) h.symm) ≪≫
    K.paperIso D hn hc m ≪≫
    eqToIso (congrArg (fun P : wtr_Variety 4 ↦ P.X)
      (congrFun boundary_g34_universalFamily_fibres m))

/-- One product marking on the exact paper-family pullback to the open target of `e`.
Its degree-one comparison uses the continued paper marking and reads the graph of `e.symm`
on the actual transported Hodge plane.
Source: G34 v1.5, §2.1 and §6, proof of `thm:transfer` (checked against source). -/
structure PaperInverseMarkedGraph (hn : 3 ≤ n)
    (he : Set.EqOn (K.paperPoint D hc) e e.source) where
  reference : Over (Spec ↧ℂ)
  finite : Module.Finite ℚ (HQ reference 1)
  fibre : ∀ y : e.target,
    ComplexPoint reference ≃ₜ ComplexPoint (b1_complexFiber (K.paperFamily D hn) y.val).total
  product : e.target × ComplexPoint reference ≃ₜ
    {x : e.target × ComplexPoint (Over.mk ((K.paperFamily D hn).total.hom ≫ (K.paper D).hom)) //
      Point.map (relTorus_totalProj (K.paper D) (K.paperFamily D hn)) x.2 = x.1.val}
  onFibre : ∀ y z, (product (y, z)).1 =
    (y, relTorus_fibreIncl (K.paper D) (K.paperFamily D hn) y.val (fibre y z))
  projective : ∀ y : e.target, IsProjective (b1_complexFiber (K.paperFamily D hn) y.val).total.hom
  coordinates : (ℂ ⊗[ℚ] HQ reference 1) ≃ₗ[ℂ] (ℂ ⊗[ℤ] Λ)
  respectsMarking : ∀ y : e.target,
    coordinates.symm.toLinearMap =
      (sheafPullbackLinear (TopCat.ofHom ⟨fibre y, (fibre y).continuous⟩) 1).baseChange ℂ ∘ₗ
      (sheafPullbackLinear (TopCat.ofHom
        (Point.continuousMap (paperInverseFibreIso K D hc e hn he y).hom)) 1).baseChange ℂ ∘ₗ
      (weil_period_homologyEquiv 3 1 (by norm_num) (e.symm y)).toLinearMap
  graph : ∀ y : e.target, (RelativeDegreeOneFrames.transportedDegreeOneHodgePlane
    (K.paperFamily D hn) y.val (projective y) (fibre y)).map coordinates.toLinearMap =
      BoundaryPeriodTorus.filtration (e.symm y)

#print axioms PaperInverseManifoldAtlas.analyticSpace
#print axioms paperInverseFibreIso
#print axioms PaperInverseMarkedGraph

end HodgeLean.Foundations.Program.G34Native.G34PaperInverseCharts
