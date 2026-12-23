module

public import HodgeLean.Foundations.Library.Families.RelativeDegreeOneFramesDefs
public import HodgeLean.Adapters.DegreeOneLatticeProofs
public import Mathlib.Geometry.Manifold.ContMDiff.Constructions

/-! # Marked degree-one period coordinates
The fibrewise period isomorphism sends a basis of complex-linear functionals to a frame of the
marked Hodge plane. Analyticity of its scalar coordinates is a separate input.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Manifold TopologicalSpace
open HodgeLean.Adapters HodgeLean.RealDefs HodgeLean.Foundations.Program
open HodgeLean.Foundations.Analytic
open HodgeLean.Foundations.CupProductOfNatural (sheafPullbackLinear)
open HodgeLean.Topology.RationalSheafComparison (sheafPullback sheafPullback_comp sheafPullback_id)
open scoped ContDiff TensorProduct

namespace HodgeLean.Foundations.Library.Families.RelativeDegreeOnePeriodCoordinates

/-- The dimension of an abelian fibre, using its integrality over the field of the point.
Source: `b1_baseChange_isIntegral_of_field` and the dimension used by `abelianPeriodComplexEquiv`. -/
abbrev fibreDimension {M : Over (Spec ↧ℂ)} (A : RelativeAbelianScheme M.left)
    (σ : ComplexPoint M) : ℕ :=
  let : IsIntegral (b1_complexFiber A σ).total.left :=
    b1_baseChange_isIntegral_of_field A σ.left
  dim (b1_complexFiber A σ).total.left

/-- A complex-linear functional on the fibre, viewed as a complexified Betti class of the
reference space via the inverse period isomorphism and the supplied marking.
Source: Birkenhake–Lange, *Complex Abelian Varieties*, 2nd ed. (2004), §1.1 and Thm. 1.4.1,
(checked against source), and `abelianPeriodComplexEquiv`. -/
def markedPeriodClass {M X : Over (Spec ↧ℂ)} (A : RelativeAbelianScheme M.left)
    (σ : ComplexPoint M) (hP : IsProjective (b1_complexFiber A σ).total.hom)
    (φ : ComplexPoint X ≃ₜ ComplexPoint (b1_complexFiber A σ).total) :
    degreeOneLatticeHolomorphic (fibreDimension A σ) →ₗ[ℂ]
      ℂ ⊗[ℚ] HQ X 1 :=
  let Y := (b1_complexFiber A σ).total
  let : IsProjective Y.hom := hP
  let : IsIntegral Y.left := b1_baseChange_isIntegral_of_field A σ.left
  let f : (ℂ ⊗[ℚ] HQ Y 1) →ₗ[ℂ] (ℂ ⊗[ℚ] HQ X 1) :=
    (sheafPullbackLinear (X := Y) (Y := X) (TopCat.ofHom ⟨φ, φ.continuous⟩) 1).baseChange ℂ
  f.comp ((abelianPeriodComplexEquiv Y).symm.toLinearMap.comp
    (degreeOneLatticeHolomorphic (fibreDimension A σ)).subtype)

private theorem baseChange_marking_injective {X Y : Over (Spec ↧ℂ)}
    (φ : ComplexPoint X ≃ₜ ComplexPoint Y) :
    Function.Injective ((sheafPullbackLinear (X := Y) (Y := X)
      (TopCat.ofHom ⟨φ, φ.continuous⟩) 1).baseChange ℂ) := by
  let i : TopCat.of (ComplexPoint X) ≅ TopCat.of (ComplexPoint Y) := TopCat.isoOfHomeo φ
  let f := sheafPullbackLinear (X := Y) (Y := X) i.hom 1
  let g := sheafPullbackLinear (X := X) (Y := Y) i.inv 1
  have h : g.comp f = LinearMap.id := by
    apply LinearMap.ext
    intro v
    change sheafPullback i.inv 1
      (sheafPullback i.hom 1 v) = v
    rw [← sheafPullback_comp i.inv i.hom 1 v, i.inv_hom_id]
    exact sheafPullback_id (TopCat.of (ComplexPoint Y)) 1 v
  have hC : (g.baseChange ℂ).comp (f.baseChange ℂ) = LinearMap.id := by
    rw [← LinearMap.baseChange_comp, h, LinearMap.baseChange_id]
  have hleft : Function.LeftInverse (g.baseChange ℂ) (f.baseChange ℂ) :=
    fun v ↦ LinearMap.congr_fun hC v
  exact hleft.injective

set_option maxRecDepth 2048 in
/-- The marked classes of a fibrewise basis are independent and span the transported plane.
Source: `complexHolomorphicH1_eq`, `Module.Basis.span_eq` and functoriality of pullback. -/
theorem markedPeriodBasis_frame {M X : Over (Spec ↧ℂ)} (A : RelativeAbelianScheme M.left)
    (σ : ComplexPoint M) (hP : IsProjective (b1_complexFiber A σ).total.hom)
    (φ : ComplexPoint X ≃ₜ ComplexPoint (b1_complexFiber A σ).total)
    {r : ℕ} (β : Module.Basis (Fin r) ℂ
      (degreeOneLatticeHolomorphic (fibreDimension A σ))) :
    LinearIndependent ℂ (markedPeriodClass (X := X) A σ hP φ ∘ β) ∧
      Submodule.span ℂ (Set.range (markedPeriodClass (X := X) A σ hP φ ∘ β)) =
        RelativeDegreeOneFrames.transportedDegreeOneHodgePlane A σ hP φ := by
  let Y := (b1_complexFiber A σ).total
  let : IsProjective Y.hom := hP
  let : IsIntegral Y.left := b1_baseChange_isIntegral_of_field A σ.left
  let H := degreeOneLatticeHolomorphic (fibreDimension A σ)
  let p : (ℂ ⊗[ℚ] HQ Y 1) ≃ₗ[ℂ] DegreeOneLatticeDual (fibreDimension A σ) :=
    abelianPeriodComplexEquiv Y
  let f : (ℂ ⊗[ℚ] HQ Y 1) →ₗ[ℂ] (ℂ ⊗[ℚ] HQ X 1) :=
    (sheafPullbackLinear (X := Y) (Y := X) (TopCat.ofHom ⟨φ, φ.continuous⟩) 1).baseChange ℂ
  have hf : Function.Injective f := baseChange_marking_injective (X := X) (Y := Y) φ
  have hinj : Function.Injective (markedPeriodClass (X := X) A σ hP φ) := by
    unfold markedPeriodClass
    exact hf.comp (p.symm.injective.comp (Submodule.injective_subtype H))
  refine ⟨β.linearIndependent.map' _ (LinearMap.ker_eq_bot.mpr hinj), ?_⟩
  rw [Set.range_comp, ← Submodule.map_span, β.span_eq, Submodule.map_top]
  change LinearMap.range (f.comp (p.symm.toLinearMap.comp H.subtype)) =
    (complexHolomorphicH1 Y).map f
  have hplane : H.map p.symm.toLinearMap = complexHolomorphicH1 Y := by
    rw [Submodule.map_equiv_eq_comap_symm, LinearEquiv.symm_symm, complexHolomorphicH1_eq]
  rw [LinearMap.range_comp, LinearMap.range_comp, Submodule.range_subtype, hplane]

/-- In a fixed product marking, a local fibrewise basis of invariant one-forms gives scalar
period coordinates by evaluating the marked Betti classes in `d1_coord`.
Source: Griffiths, *Periods of Integrals on Algebraic Manifolds II* (1968), §1(a), Thm. 1.1
(checked against source), and the lattice period comparison. -/
def HasLocalMarkedPeriodCoordinates
    (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E]
    {B : Type} [TopologicalSpace B] [ChartedSpace E B]
    {M X : Over (Spec ↧ℂ)} [Module.Finite ℚ (HQ X 1)] (A : RelativeAbelianScheme M.left)
    (q : B → ComplexPoint M)
    (φ : ∀ b, ComplexPoint X ≃ₜ ComplexPoint (b1_complexFiber A (q b)).total)
    (hP : ∀ b, IsProjective (b1_complexFiber A (q b)).total.hom) : Prop :=
  ∀ b₀, ∃ U : Set B, IsOpen U ∧ b₀ ∈ U ∧
    ∃ (r : ℕ) (β : ∀ b : U, Module.Basis (Fin r) ℂ
        (degreeOneLatticeHolomorphic (fibreDimension A (q b))))
      (a : Fin r → Fin (Module.finrank ℂ (ℂ ⊗[ℚ] HQ X 1)) → B → ℂ),
      (∀ i j, ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, ℂ) ω (a i j) U) ∧
      ∀ (b : U) i j,
        a i j b = d1_coord (ℂ ⊗[ℚ] HQ X 1) (markedPeriodClass (X := X) A (q b) (hP b) (φ b) (β b i)) j

set_option maxRecDepth 2048 in
/-- Assemble local holomorphic frames from holomorphic period coordinates.
Source: Griffiths, *Periods of Integrals on Algebraic Manifolds II* (1968), §1(a), Thm. 1.1
(checked against source), for the period-coordinate description. The assembly uses the
fibrewise comparison `complexHolomorphicH1_eq`. -/
theorem localFrames_of_periodCoordinates (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E]
    {B : Type} [TopologicalSpace B] [ChartedSpace E B]
    {M X : Over (Spec ↧ℂ)} [Module.Finite ℚ (HQ X 1)] (A : RelativeAbelianScheme M.left)
    (q : B → ComplexPoint M)
    (φ : ∀ b, ComplexPoint X ≃ₜ ComplexPoint (b1_complexFiber A (q b)).total)
    (hP : ∀ b, IsProjective (b1_complexFiber A (q b)).total.hom)
    (h : HasLocalMarkedPeriodCoordinates E A q φ hP) :
    d1_IsHolomorphicFamilyOn E
      (fun b ↦ RelativeDegreeOneFrames.transportedDegreeOneHodgePlane A (q b) (hP b) (φ b))
      Set.univ := by
  intro b₀ _
  obtain ⟨U, hU, hb₀, r, β, a, ha, hβ⟩ := h b₀
  let c := d1_coord (ℂ ⊗[ℚ] HQ X 1)
  let s : Fin r → B → ℂ ⊗[ℚ] HQ X 1 := fun i b ↦ c.symm (fun j ↦ a i j b)
  refine ⟨U, hU, hb₀, Set.subset_univ U, r, s, fun i ↦ ?_, fun b hb ↦ ?_⟩
  · unfold d1_IsHolomorphicOn
    have hs : c ∘ s i = fun b j ↦ a i j b :=
      funext fun b ↦ c.apply_symm_apply _
    rw [hs]
    exact contMDiffOn_pi_module_iff.mpr (ha i)
  · let z : U := ⟨b, hb⟩
    let L := markedPeriodClass (X := X) A (q z) (hP z) (φ z)
    have hs : (fun i ↦ s i b) = L ∘ β z := by
      funext i
      have hc := congrArg c.symm (funext (hβ z i))
      rw [c.symm_apply_apply] at hc
      exact hc
    rw [hs]
    exact markedPeriodBasis_frame A (q z) (hP z) (φ z) (β z)

/-- The scalar periods of a local basis of invariant one-forms vary holomorphically in the
marking from one continuous product trivialization of the pulled-back family.
Source: Griffiths, *Periods of Integrals on Algebraic Manifolds II* (1968), §1(a), Thm. 1.1
(checked against source). -/
def relTorus_degreeOne_hasLocalPeriodCoordinates_target : Prop :=
  ∀ {E B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace B] [ChartedSpace E B] [T2Space B] [SecondCountableTopology B]
    [IsManifold 𝓘(ℂ, E) ω B]
    (M : Over (Spec ↧ℂ)) [LocallyOfFiniteType M.hom] [QuasiCompact M.hom] [IsSeparated M.hom]
    (A : RelativeAbelianScheme M.left) (q : B → ComplexPoint M),
    an_IsHom (an_manifoldSpace E B) (f4_analytification M) q →
    ∀ (X : Over (Spec ↧ℂ)) [Module.Finite ℚ (HQ X 1)]
      (φ : ∀ b, ComplexPoint X ≃ₜ ComplexPoint (b1_complexFiber A (q b)).total),
      (∃ Φ : B × ComplexPoint X ≃ₜ
          {x : B × ComplexPoint (Over.mk (A.total.hom ≫ M.hom)) //
            Point.map (relTorus_totalProj M A) x.2 = q x.1},
        ∀ b y, (Φ (b, y)).1 = (b, relTorus_fibreIncl M A (q b) (φ b y))) →
      ∀ (hP : ∀ b, IsProjective (b1_complexFiber A (q b)).total.hom),
        HasLocalMarkedPeriodCoordinates E A q φ hP

#print axioms fibreDimension
#print axioms markedPeriodClass
#print axioms markedPeriodBasis_frame
#print axioms HasLocalMarkedPeriodCoordinates
#print axioms localFrames_of_periodCoordinates
#print axioms relTorus_degreeOne_hasLocalPeriodCoordinates_target

end HodgeLean.Foundations.Library.Families.RelativeDegreeOnePeriodCoordinates
