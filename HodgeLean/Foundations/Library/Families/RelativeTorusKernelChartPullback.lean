module

public import HodgeLean.Foundations.Library.Families.RelativeTorusKernelChartPullbackProofs
public import Mathlib.Topology.Homotopy.Contractible

/-! # Charts of pulled-back exponential kernels

Implications from an embedded pullback of a kernel chart, a projective central fibre of a smooth
complex base, and a continuous pullback with projective fibres over a contractible base.
-/

public section

open AlgebraicGeometry CategoryTheory Set TopologicalSpace
open HodgeLean.Foundations.Program
open scoped CategoryTheory.MonObj

namespace HodgeLean.Foundations.Library.Families

open RelativeDegreeOnePeriodCoordinates (fibreDimension)
open RelativeTorusExponential (PullbackPoints fibreLattice pointInPullback)
open RelativeTorusGluedProduct (KernelChart)
open RelativeTorusKernelChartPullback (complexPointExponential complexPointKernel)
open RelativeTorusLieCharts (fibreExpHom)

namespace RelativeTorusGluedProduct.KernelChart

/-- Pull a kernel chart back along a continuous map. The total-space embedding identifies the
pulled-back fibre inclusions and the returned chart retains both bases pointwise. Source:
Husemoller, *Fibre Bundles*, 3rd ed. (1994), Ch. 2, pullback bundles (citation not checked against
the text), and Mathlib's `Opens.comap` and `Topology.IsEmbedding.continuous_iff`. -/
theorem comap
    {B B' T T' I : Type*} [TopologicalSpace B] [TopologicalSpace B']
    [TopologicalSpace T] [TopologicalSpace T'] [Fintype I]
    {V G : B → Type*} [∀ b, AddCommGroup (V b)] [∀ b, Module ℝ (V b)]
    [∀ b, AddCommGroup (G b)] [∀ b, TopologicalSpace (G b)]
    {pr : T → B} {pr' : T' → B'} (q : C(B', B))
    {incl : ∀ b, G b ≃ₜ pr ⁻¹' {b}} (incl' : ∀ b, G (q b) ≃ₜ pr' ⁻¹' {b})
    (j : T' → B' × T) (hj : Topology.IsEmbedding j)
    (hj_incl : ∀ b x, j (incl' b x : T') = (b, (incl (q b) x : T)))
    {exp : ∀ b, V b →+ G b} {K : ∀ b, Submodule ℤ (V b)}
    {U : Opens B} (D : KernelChart («ι» := I) incl exp K U) :
    ∃ D' : KernelChart («ι» := I) incl' (fun b ↦ exp (q b)) (fun b ↦ K (q b))
      (Opens.comap q U),
      (∀ b, D'.integral b = D.integral ⟨q b, b.property⟩) ∧
      ∀ b, D'.real b = D.real ⟨q b, b.property⟩ :=
  comap_aux q incl' j hj hj_incl D

end RelativeTorusGluedProduct.KernelChart

/-- Near a projective fibre over a smooth complex base, the literal exponential has a
full kernel chart with index set given by the central lattice rank.
Source: Birkenhake–Lange, *Complex Abelian Varieties*, 2nd ed. (2004), §1.1, Lemma 1.1.1
(checked against source), and `exists_fibrewiseKernelBasis` and
`RelativeTorusLieCharts.analyticLieCharts_hasExponentialChart`. -/
theorem relTorus_exists_kernelCharts_complexPoints
    (M : Over (Spec ↧ℂ)) [Smooth M.hom] (A : RelativeAbelianScheme M.left)
    (σ₀ : ComplexPoint M)
    (hP₀ : IsProjective (b1_complexFiber A σ₀).total.hom)
    (incl : ∀ σ, Additive (ComplexPoint (b1_complexFiber A σ).total) ≃ₜ
      Point.map (relTorus_totalProj M A) ⁻¹' {σ})
    (hincl : ∀ σ x, (incl σ x : ComplexPoint (Over.mk (A.total.hom ≫ M.hom))) =
      relTorus_fibreIncl M A σ x) :
    ∃ U : Opens (ComplexPoint M), σ₀ ∈ U ∧
      Nonempty (KernelChart («ι» := Fin (2 * fibreDimension A σ₀)) incl
        (complexPointExponential A) (complexPointKernel A) U) :=
  relTorus_exists_kernelCharts_complexPoints_aux M A σ₀ hP₀ incl hincl

/-- The kernel charts of the complex base pull back to a chart cover on a continuous
contractible parameter space. The reference point fixes the common finite index set.
Source: Birkenhake–Lange, *Complex Abelian Varieties*, 2nd ed. (2004), §1.1, Lemma 1.1.1
(checked against source), and the pullback of `KernelChart` along a continuous map. -/
theorem relTorus_exists_continuousPullbackKernelCharts
    (M : Over (Spec ↧ℂ)) [Smooth M.hom] (A : RelativeAbelianScheme M.left)
    {B : Type} [TopologicalSpace B] [ContractibleSpace B]
    (q : B → ComplexPoint M) (hq : Continuous q) (b₀ : B)
    (hP : ∀ b, IsProjective (b1_complexFiber A (q b)).total.hom)
    (incl : ∀ b, Additive (ComplexPoint (b1_complexFiber A (q b)).total) ≃ₜ
      (fun z : PullbackPoints M A q ↦ z.1.1) ⁻¹' {b})
    (hincl : ∀ b x, (incl b x : PullbackPoints M A q) = pointInPullback A q b x) :
    ∃ U : B → Opens B, (∀ b, b ∈ U b) ∧
      Nonempty (∀ a, KernelChart («ι» := Fin (2 * fibreDimension A (q b₀))) incl
        (fun b ↦ fibreExpHom A (q b) (hP b))
        (fun b ↦ fibreLattice A (q b) (hP b)) (U a)) :=
  relTorus_exists_continuousPullbackKernelCharts_aux M A q hq b₀ hP incl hincl

#print axioms RelativeTorusGluedProduct.KernelChart.comap
#print axioms relTorus_exists_kernelCharts_complexPoints
#print axioms relTorus_exists_continuousPullbackKernelCharts

end HodgeLean.Foundations.Library.Families
