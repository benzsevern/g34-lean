module

public import HodgeLean.Foundations.Library.Families.RelativeTorusExponentialDefs
public import HodgeLean.Adapters.DegreeOneLatticeLoops

/-! # Lattice loops in a continuous product marking
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Manifold TopologicalSpace
open HodgeLean.Adapters HodgeLean.Foundations HodgeLean.Foundations.Program
open scoped CategoryTheory.MonObj

namespace HodgeLean.Foundations.Library.Families.RelativeTorusExponential

open RelativeDegreeOnePeriodCoordinates (fibreDimension)

/-- The circle loop of an element of the actual fibre lattice.
Source: Birkenhake–Lange, *Complex Abelian Varieties*, 2nd ed. (2004), §1.1
(checked against source), and `abelianLatticeLoop`. -/
def fibreLoop {M : Over (Spec ↧ℂ)} (A : RelativeAbelianScheme M.left)
    (σ : ComplexPoint M) (hP : IsProjective (b1_complexFiber A σ).total.hom)
    (l : fibreLattice A σ hP) : C(UnitAddCircle, ComplexPoint (b1_complexFiber A σ).total) :=
  let : IsProjective (b1_complexFiber A σ).total.hom := hP
  let : IsIntegral (b1_complexFiber A σ).total.left := b1_baseChange_isIntegral_of_field A σ.left
  abelianLatticeLoop (b1_complexFiber A σ).total l

private theorem fibreLoop_real {M : Over (Spec ↧ℂ)} (A : RelativeAbelianScheme M.left)
    (σ : ComplexPoint M) (hP : IsProjective (b1_complexFiber A σ).total.hom)
    (l : fibreLattice A σ hP) (t : ℝ) :
    fibreLoop A σ hP l (t : UnitAddCircle) =
      fibreExp A σ hP (t • (l : Fin (fibreDimension A σ) → ℂ)) := by
  let : IsProjective (b1_complexFiber A σ).total.hom := hP
  let : IsIntegral (b1_complexFiber A σ).total.left := b1_baseChange_isIntegral_of_field A σ.left
  change (oneParameterSubgroup (b1_complexFiber A σ).total (fibreDimension A σ) _ t).toMul = _
  rw [fibreExp, complexExponential_smul]

/-- A jointly continuous family of circle maps gives homotopic endpoint loops along a path
in its parameter space. Source: Hatcher, *Algebraic Topology* (2002), §0, definition of a
homotopy (checked against source for the definition), and Mathlib `ContinuousMap.Homotopy`. -/
theorem endpointLoops_homotopic {U T : Type} [TopologicalSpace U] [TopologicalSpace T]
    (loop : U → C(UnitAddCircle, T)) (hc : Continuous (fun x : U × UnitAddCircle ↦ loop x.1 x.2))
    {a b : U} (path : Path a b) :
    Nonempty (ContinuousMap.Homotopy (loop a) (loop b)) :=
  ⟨{ toFun := fun x ↦ loop (path x.1) x.2
     continuous_toFun := hc.comp ((path.continuous.comp continuous_fst).prodMk continuous_snd)
     map_zero_left := fun z ↦ congrArg (fun u ↦ loop u z) path.source
     map_one_left := fun z ↦ congrArg (fun u ↦ loop u z) path.target }⟩

/-- In a product marking, the exponential loops of a continuous kernel section vary
continuously in the reference fibre. Source: Conrad, *Abelian Varieties: Geometry, Parameter
Spaces, and Arithmetic* (2005), §7.1, Def. 7.1.3 (checked against source). -/
theorem continuous_referenceLoops {E B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace B] [ChartedSpace E B]
    {M X : Over (Spec ↧ℂ)} (A : RelativeAbelianScheme M.left) (q : B → ComplexPoint M)
    (hP : ∀ b, IsProjective (b1_complexFiber A (q b)).total.hom)
    (φ : ∀ b, ComplexPoint X ≃ₜ ComplexPoint (b1_complexFiber A (q b)).total)
    (Φ : B × ComplexPoint X ≃ₜ PullbackPoints M A q)
    (hΦ : ∀ b y, (Φ (b, y)).1 = (b, relTorus_fibreIncl M A (q b) (φ b y)))
    {U : Set B} {centre : U} {r : ℕ} (D : LocalExponential E A q hP centre r)
    {T : Type} [TopologicalSpace T] (u : T → U) (hu : Continuous u)
    (s : T → Fin r → ℂ) (hs : Continuous s)
    (hl : ∀ b : T, D.frame (u b) (s b) ∈ fibreLattice A (q (u b)) (hP (u b))) :
    Continuous (fun p : T × UnitAddCircle ↦
      (φ (u p.1)).symm (fibreLoop A (q (u p.1)) (hP (u p.1))
        ⟨D.frame (u p.1) (s p.1), hl p.1⟩ p.2)) := by
  rw [← (IsOpenQuotientMap.id.prodMap QuotientAddGroup.isOpenQuotientMap_mk).continuous_comp_iff]
  let f : T × ℝ → U × (Fin r → ℂ) := fun p ↦ (u p.1, p.2 • s p.1)
  have hc : Continuous f :=
    (hu.comp continuous_fst).prodMk (continuous_snd.smul (hs.comp continuous_fst))
  apply Continuous.congr (continuous_snd.comp (Φ.symm.continuous.comp (D.continuous_exp.comp hc)))
  intro p
  let b := u p.1
  let y := (φ b).symm (fibreExp A (q b) (hP b) (p.2 • D.frame b (s p.1)))
  have hy : φ b y = fibreExp A (q b) (hP b) (p.2 • D.frame b (s p.1)) :=
    (φ b).apply_symm_apply _
  have he : Φ (b, y) = pointInPullback A q b
      (fibreExp A (q b) (hP b) (D.frame b (p.2 • s p.1))) := by
    apply Subtype.ext
    rw [hΦ, hy]
    have hsmul : D.frame b (p.2 • s p.1) = p.2 • D.frame b (s p.1) :=
      LinearMap.map_smul_of_tower (D.frame b).toLinearMap p.2 (s p.1)
    exact Prod.ext rfl (congrArg (fun v ↦ relTorus_fibreIncl M A (q b)
      (fibreExp A (q b) (hP b) v)) hsmul.symm)
  have hvalue : Φ.symm (pointInPullback A q b
      (fibreExp A (q b) (hP b) (D.frame b (p.2 • s p.1)))) = (b.1, y) :=
    (congrArg Φ.symm he).symm.trans (Φ.symm_apply_apply _)
  have hloop := fibreLoop_real A (q b) (hP b) ⟨D.frame b (s p.1), hl p.1⟩ p.2
  exact (congrArg Prod.snd hvalue).trans (congrArg (φ b).symm hloop.symm)

#print axioms fibreLoop
#print axioms endpointLoops_homotopic
#print axioms continuous_referenceLoops

end HodgeLean.Foundations.Library.Families.RelativeTorusExponential
