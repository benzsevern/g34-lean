module

public import HodgeLean.Foundations.Library.Families.AbelianDeformGeneratorPackagingSteps
public import HodgeLean.Foundations.Library.Families.AbelianDeformGeneratorUnit7Coherent
import all HodgeLean.Foundations.Library.Families.AbelianDeformGeneratorPackagingStepsProofs
import all HodgeLean.Foundations.Library.Families.AbelianDeformGeneratorUnit7Coherent
meta import Batteries.Tactic.OpenPrivate

/-! # Supporting steps for the degree-one Čech transport

Two pieces used by the body of `invariant_degreeOne_cech_transport_aux`:

* one identification of the coordinate coefficients with `Lie ⊗ I` that carries the
  coefficient form of the differential of every endomorphism with a tangent-point law to
  `D ⊗ id` (the identification of `exists_coefficients_iso_lie_rTensor` does not depend on
  the endomorphism);
* the canonical identification of degree-one Čech cohomology of two ordered affine covers of
  a separated scheme over a field, with its behaviour under refinements and chart pullbacks.
-/

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped MonoidalCategory CategoryTheory.MonObj TensorProduct

namespace HodgeLean.Foundations.Library.Families.AbelianDeformUnpolarized.AbelianDeformGeneratorUnit7TransportProofs

open AbelianDeformAffineCoordinatesProofs (commGroupOfPoints affineOver affineOverMap affineOpenOver)
open AbelianDeformGeneratorFacesSteps (IsCoefficientDifferential)
open AbelianDeformPolarisation (Lie tangentPoint identityStalkAlgebra)
open AbelianDeformCohomology (CechPullback structureCech cechPullbackOfCharts
  structureCech_affineRefinement_bijective structureCech_pullback_chartIndependent
  cechPullback_onH_comp)
open GoodReductionJacobian (RelativeGroupLaw)

open private exists_pullback_refinement
  from HodgeLean.Foundations.Library.Families.AbelianDeformGeneratorUnit7Coherent

open private AugDer augDerModule isCentralScalar_of_op_eq isScalarTower_op_of_central
  chartTangent_bijective tangentCoordinates tangentPush tangentCoordinates_push chartCoordinates
  one_left_eq_one_val one_val_comp_of_tangentPoint finite_augDer_of_coordinates dualTensor_comp
  coefficientDifferential_squareZeroPoint chartTangent
  from HodgeLean.Foundations.Library.Families.AbelianDeformGeneratorPackagingStepsProofs

universe u

local notation "sectionAlg" => Scheme.TwoAffineOpenCover.algebraOfHom
local macro "fibreGroup[" G:term ", " L:term ", " h:term "]" : term =>
  `(@CommGrp.mk _ _ _ _ (Over.mk ($G).hom) ($L).grpObjOverMk $h)

attribute [local instance] augDerModule

/-- One identification of the coordinate coefficients with `Lie ⊗ I` carries the coefficient form of
the differential of every endomorphism with a tangent-point law to `D ⊗ id`. Source: SGA 3
(Demazure–Grothendieck, 1970 edition), Exp. II, §3 and 4.11 (Lie algebra as derivations at the unit,
citation not checked against the text); G34 v1.5 §2.1 (closed-fibre tangent, checked against
source); the construction of `exists_coefficients_iso_lie_rTensor_aux`. -/
theorem exists_coefficients_iso_lie_rTensor_forall
    {k I : Type u} [Field k] [AddCommGroup I] [Module k I]
    (G : Over (Spec (CommRingCat.of k))) (L : RelativeGroupLaw k G.hom)
    (hcomm : letI := L.grpObjOverMk; IsCommMonObj (Over.mk G.hom))
    {U : (fibreGroup[G, L, hcomm]).X.left.Opens} (hU : IsAffineOpen U)
    (ε : letI := sectionAlg (fibreGroup[G, L, hcomm]).X.hom U
      Γ((fibreGroup[G, L, hcomm]).X.left, U) →ₐ[k] k)
    (hunit : letI := sectionAlg (fibreGroup[G, L, hcomm]).X.hom U
      ∀ (A : Type u) [CommRing A] [Algebra k A],
        letI := commGroupOfPoints (affineOver k A) (fibreGroup[G, L, hcomm])
        affineOverMap ((Algebra.ofId k A).comp ε) ≫
          affineOpenOver (fibreGroup[G, L, hcomm]).X hU = 1)
    (coordinates : letI := sectionAlg (fibreGroup[G, L, hcomm]).X.hom U
      AugmentationDerivationCoordinates (I := I) ε) :
    letI := sectionAlg (fibreGroup[G, L, hcomm]).X.hom U
    ∃ c : coordinates.coefficients ≅ ModuleCat.of k (Lie G L ⊗[k] I),
      ∀ (g : G ⟶ G) (D : Lie G L →ₗ[k] Lie G L),
        (∀ v, (tangentPoint G L (D v)).val = (tangentPoint G L v).val ≫ g.left) →
        ∀ τ : coordinates.coefficients ⟶ coordinates.coefficients,
          IsCoefficientDifferential (fibreGroup[G, L, hcomm]) (Over.homMk g.left (Over.w g))
            hU ε hunit coordinates τ →
          τ ≫ c.hom = c.hom ≫ ModuleCat.ofHom (LinearMap.rTensor I D) := by
  let := sectionAlg (fibreGroup[G, L, hcomm]).X.hom U
  have hone := one_left_eq_one_val G L hcomm
  have hj : (affineOverMap ((Algebra.ofId k k).comp ε) ≫
      affineOpenOver (fibreGroup[G, L, hcomm]).X hU).left = (L.one (𝟙 _)).val := by
    rw [hunit k]
    exact hone
  let := identityStalkAlgebra G L
  let : Module Γ((fibreGroup[G, L, hcomm]).X.left, U) (k ⊗[k] I) :=
    Module.compHom _ ((Algebra.ofId k k).comp ε).toRingHom
  rcases subsingleton_or_nontrivial I with hI | hI
  · have : Subsingleton (k ⊗[k] I) := (TensorProduct.lid k I).toEquiv.subsingleton
    have : Subsingleton coordinates.coefficients := ⟨fun v w => by
      have h : coordinates.equiv k (1 ⊗ₜ v) = coordinates.equiv k (1 ⊗ₜ w) :=
        Derivation.ext fun _ => Subsingleton.elim _ _
      exact (TensorProduct.lid k _).symm.injective ((coordinates.equiv k).injective h)⟩
    have : Subsingleton (Lie G L ⊗[k] I) := subsingleton_of_forall_eq 0 fun s => by
      induction s using TensorProduct.inductionOn with
      | tmul l i => rw [Subsingleton.elim i 0, TensorProduct.tmul_zero]
      | add s₁ s₂ h₁ h₂ => rw [h₁, h₂, add_zero]
    exact ⟨(LinearEquiv.ofSubsingleton coordinates.coefficients (Lie G L ⊗[k] I)).toModuleIso,
      fun _ _ _ τ _ => ModuleCat.hom_ext (LinearMap.ext fun _ => Subsingleton.elim _ _)⟩
  · let : Module kᵐᵒᵖ (k ⊗[k] I) := Module.compHom _ (RingEquiv.toOpposite k).symm.toRingHom
    have := isCentralScalar_of_op_eq (k := k) (k ⊗[k] I) (fun _ _ => rfl)
    have := isScalarTower_op_of_central (k := k) (k ⊗[k] I)
    have := isScalarTower_op_of_central (k := k) k
    have hΔ : Module.Finite k (AugDer ((Algebra.ofId k k).comp ε) k) :=
      finite_augDer_of_coordinates ε coordinates
    have hsurj := ((tangentCoordinates G L k).bijective.comp (chartTangent_bijective _
      (affineOpenOver _ hU) ((Algebra.ofId k k).comp ε) hj (hunit k) k)).2
    have hLie : Module.Finite k (Lie G L) := Module.Finite.of_surjective
      (chartCoordinates G L hcomm (affineOpenOver _ hU) ((Algebra.ofId k k).comp ε) hj k) hsurj
    have : Module.Finite k (IsLocalRing.CotangentSpace (G.left.presheaf.stalk
        (((L.one (𝟙 _)).val).base (IsLocalRing.closedPoint k)))) :=
      (_root_.Module.finite_dual_iff (K := k)).mp hLie
    let δ : coordinates.coefficients ≃ₗ[k] AugDer ((Algebra.ofId k k).comp ε) (k ⊗[k] I) :=
      LinearEquiv.ofBijective
        { toFun := fun v => coordinates.equiv k (1 ⊗ₜ v)
          map_add' := fun v w => by rw [TensorProduct.tmul_add, map_add]
          map_smul' := fun c v => Derivation.ext fun x => by
            change coordinates.equiv k (1 ⊗ₜ (c • v)) x = c • coordinates.equiv k (1 ⊗ₜ v) x
            rw [coordinates.equiv_tmul, coordinates.equiv_tmul, map_smul,
              TensorProduct.tmul_smul] }
        ((coordinates.equiv k).bijective.comp (TensorProduct.lid k _).symm.bijective)
    let Ψ := LinearEquiv.ofBijective
      (chartCoordinates G L hcomm (affineOpenOver _ hU) ((Algebra.ofId k k).comp ε) hj
        (k ⊗[k] I))
      ((tangentCoordinates G L _).bijective.comp (chartTangent_bijective _
        (affineOpenOver _ hU) ((Algebra.ofId k k).comp ε) hj (hunit k) (k ⊗[k] I)))
    refine ⟨(δ ≪≫ₗ Ψ ≪≫ₗ ((dualTensorHomEquiv k _ (k ⊗[k] I)).symm ≪≫ₗ
      TensorProduct.congr (LinearEquiv.refl k _) (TensorProduct.lid k I))).toModuleIso,
      fun g D hD τ hτ => ?_⟩
    have hg := one_val_comp_of_tangentPoint G L g D hD
    have hm₀ : (letI := commGroupOfPoints (affineOver k k) (fibreGroup[G, L, hcomm])
        (1 : affineOver k k ⟶ (fibreGroup[G, L, hcomm]).X) ≫
          (Over.homMk g.left (Over.w g) :
            (fibreGroup[G, L, hcomm]).X ⟶ (fibreGroup[G, L, hcomm]).X) = 1) := by
      let := commGroupOfPoints (affineOver k k) (fibreGroup[G, L, hcomm])
      apply Over.OverMorphism.ext
      rw [Over.comp_left]
      change _ ≫ g.left = _
      rw [hone, hg]
    obtain ⟨θ, hθ⟩ := tangentCoordinates_push G L g hg
    have hDθ : ∀ v, D v = v ∘ₗ θ := by
      intro v
      have h1 : tangentPoint G L (D v) = tangentPush G L g hg (tangentPoint G L v) :=
        TangentPoints.ext (hD v)
      have h2 := congrArg (tangentCoordinates G L k) h1
      change tangentCoordinates G L k ((tangentCoordinates G L k).symm (D v)) =
        tangentCoordinates G L k (tangentPush G L g hg ((tangentCoordinates G L k).symm v)) at h2
      rw [Equiv.apply_symm_apply, hθ, Equiv.apply_symm_apply] at h2
      exact h2
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro v₀
    have h2a := coefficientDifferential_squareZeroPoint (fibreGroup[G, L, hcomm])
      (Over.homMk g.left (Over.w g)) hU ε hunit hm₀ coordinates τ hτ v₀
    have hT : chartTangent _ (affineOpenOver _ hU) _ hj (k ⊗[k] I) (δ (τ.hom v₀)) =
        tangentPush G L g hg
          (chartTangent _ (affineOpenOver _ hU) _ hj (k ⊗[k] I) (δ v₀)) :=
      TangentPoints.ext (congrArg CommaMorphism.left h2a)
    have hstep : Ψ (δ (τ.hom v₀)) = Ψ (δ v₀) ∘ₗ θ := by
      change tangentCoordinates G L _ (chartTangent _ (affineOpenOver _ hU) _ hj (k ⊗[k] I)
        (δ (τ.hom v₀))) = tangentCoordinates G L _ (chartTangent _ (affineOpenOver _ hU) _ hj
          (k ⊗[k] I) (δ v₀)) ∘ₗ θ
      rw [hT, hθ]
    change ((dualTensorHomEquiv k _ (k ⊗[k] I)).symm ≪≫ₗ
        TensorProduct.congr (LinearEquiv.refl k _) (TensorProduct.lid k I)) (Ψ (δ (τ.hom v₀))) =
      LinearMap.rTensor I D (((dualTensorHomEquiv k _ (k ⊗[k] I)).symm ≪≫ₗ
        TensorProduct.congr (LinearEquiv.refl k _) (TensorProduct.lid k I)) (Ψ (δ v₀)))
    rw [hstep]
    exact dualTensor_comp θ D hDθ _

section CoverTransport

variable {k : Type u} [Field k]

local notation "B" => Spec (CommRingCat.of k)
local notation "H[" A ";" K ";" n "]" =>
  HomologicalComplex.homology (C := ModuleCat k) (structureCech A K) n

/-- Every open lies in its preimage under the identity. -/
private theorem le_id_preimage {X : Over B} (U : X.left.Opens) : U ≤ (𝟙 X.left) ⁻¹ᵁ U := by
  rw [Scheme.Hom.id_preimage]

/-- Two ordered affine covers have a common refinement. -/
private theorem exists_common_refinement {X : Over B} (K L : X.left.OrderedAffineCover) :
    ∃ J : X.left.OrderedAffineCover,
      Nonempty (CechPullback (𝟙 X) K J) ∧ Nonempty (CechPullback (𝟙 X) L J) := by
  obtain ⟨J, hJ⟩ := AbelianDeformCohomology.exists_orderedAffineCover_subordinate L
    (fun p : L.ι × K.ι => L.U p.1 ⊓ K.U p.2) (by
      intro x
      obtain ⟨i, hi⟩ := AbelianDeformCohomology.orderedAffineCover_chart_at L x
      obtain ⟨i', hi'⟩ := AbelianDeformCohomology.orderedAffineCover_chart_at K x
      exact ⟨(i, i'), TopologicalSpace.Opens.mem_inf.mpr ⟨hi, hi'⟩⟩)
  choose c hc using hJ
  exact ⟨J, ⟨cechPullbackOfCharts (𝟙 X) K J (fun j => (c j).2) fun j =>
      (hc j).trans (inf_le_right.trans (le_id_preimage _))⟩,
    ⟨cechPullbackOfCharts (𝟙 X) L J (fun j => (c j).1) fun j =>
      (hc j).trans (inf_le_left.trans (le_id_preimage _))⟩⟩

/-- A refinement map in degree one, as a linear equivalence.
Source: The Stacks Project (2026), §20.15, Lemma 20.15.1, Tag 01FD. -/
private noncomputable def refinementEquiv {X : Over B} [IsSeparated X.hom]
    {K L : X.left.OrderedAffineCover} (R : CechPullback (𝟙 X) K L) : H[X; K; 1] ≃ₗ[k] H[X; L; 1] :=
  LinearEquiv.ofBijective (R.onH 1) (structureCech_affineRefinement_bijective X R 1 one_pos)

/-- The canonical identification of degree-one Čech cohomology of two ordered affine covers
of a separated scheme, read through a common refinement.
Source: The Stacks Project (2026), §20.15, Lemma 20.15.1, Tag 01FD (Čech refinement, as in
`IsPullbackOperator`). -/
noncomputable def coverTransport {X : Over B} [IsSeparated X.hom]
    (K L : X.left.OrderedAffineCover) : H[X; K; 1] ≃ₗ[k] H[X; L; 1] :=
  (refinementEquiv (Classical.choose_spec (exists_common_refinement K L)).1.some).trans
    (refinementEquiv (Classical.choose_spec (exists_common_refinement K L)).2.some).symm

/-- The refinement of a cover onto itself by the identity charts. -/
private noncomputable def idCharts {X : Over B} (K : X.left.OrderedAffineCover) :
    CechPullback (𝟙 X) K K :=
  cechPullbackOfCharts (𝟙 X) K K id fun i => le_id_preimage (K.U i)

/-- Refinement maps compose. -/
private theorem onH_refinement_comp {X : Over B} {K L M : X.left.OrderedAffineCover}
    (R : CechPullback (𝟙 X) K L) (S : CechPullback (𝟙 X) L M) (T : CechPullback (𝟙 X) K M)
    (w : H[X; K; 1]) : S.onH 1 (R.onH 1 w) = T.onH 1 w :=
  (cechPullback_onH_comp R S T (Category.id_comp (𝟙 X)).symm 1 w).symm

/-- The identity charts act as the identity in degree one. -/
private theorem onH_idCharts {X : Over B} [IsSeparated X.hom] (K : X.left.OrderedAffineCover)
    (w : H[X; K; 1]) : (idCharts K).onH 1 w = w :=
  (structureCech_affineRefinement_bijective X (idCharts K) 1 one_pos).1
    (onH_refinement_comp (idCharts K) (idCharts K) (idCharts K) w)

/-- The canonical identification is characterized on any common refinement.
Source: The Stacks Project (2026), §20.15, Lemma 20.15.1, Tag 01FD. -/
theorem coverTransport_spec {X : Over B} [IsSeparated X.hom]
    {K L J : X.left.OrderedAffineCover} (R : CechPullback (𝟙 X) K J)
    (S : CechPullback (𝟙 X) L J) (w : H[X; K; 1]) :
    S.onH 1 (coverTransport K L w) = R.onH 1 w := by
  let R₀ := (Classical.choose_spec (exists_common_refinement K L)).1.some
  let R₀' := (Classical.choose_spec (exists_common_refinement K L)).2.some
  have h0 : R₀'.onH 1 (coverTransport K L w) = R₀.onH 1 w :=
    (refinementEquiv R₀').apply_symm_apply (R₀.onH 1 w)
  obtain ⟨J₁, ⟨A⟩, ⟨B'⟩⟩ := exists_common_refinement (Classical.choose (exists_common_refinement K L)) J
  obtain ⟨T₁⟩ := AbelianDeformGeneratorUnit7Coherent.nonempty_cechPullback_comp R₀' A (𝟙 X)
    (Category.id_comp _).symm
  obtain ⟨T₂⟩ := AbelianDeformGeneratorUnit7Coherent.nonempty_cechPullback_comp R₀ A (𝟙 X)
    (Category.id_comp _).symm
  apply (structureCech_affineRefinement_bijective X B' 1 one_pos).1
  rw [onH_refinement_comp S B' T₁, onH_refinement_comp R B' T₂, ← onH_refinement_comp R₀' A T₁,
    h0, onH_refinement_comp R₀ A T₂]

/-- The canonical identification is the map of any refinement.
Source: The Stacks Project (2026), §20.15, Lemma 20.15.1, Tag 01FD. -/
theorem coverTransport_eq_onH {X : Over B} [IsSeparated X.hom]
    {K L : X.left.OrderedAffineCover} (Q : CechPullback (𝟙 X) K L) (w : H[X; K; 1]) :
    coverTransport K L w = Q.onH 1 w := by
  have h := coverTransport_spec Q (idCharts L) w
  rwa [onH_idCharts] at h

/-- The canonical identification of a cover with itself is the identity.
Source: `structureCech_affineRefinement_bijective` (`AbelianDeformCohomologyCoordinates`). -/
theorem coverTransport_self {X : Over B} [IsSeparated X.hom] (K : X.left.OrderedAffineCover)
    (w : H[X; K; 1]) : coverTransport K K w = w :=
  (coverTransport_eq_onH (idCharts K) w).trans (onH_idCharts K w)

/-- Canonical identifications compose.
Source: The Stacks Project (2026), §20.15, Lemma 20.15.1, Tag 01FD. -/
theorem coverTransport_trans {X : Over B} [IsSeparated X.hom]
    (K L M : X.left.OrderedAffineCover) (w : H[X; K; 1]) :
    coverTransport L M (coverTransport K L w) = coverTransport K M w := by
  obtain ⟨J₁, ⟨R₁⟩, ⟨S₁⟩⟩ := exists_common_refinement K L
  obtain ⟨J₂, ⟨A⟩, ⟨C⟩⟩ := exists_common_refinement J₁ M
  obtain ⟨TK⟩ := AbelianDeformGeneratorUnit7Coherent.nonempty_cechPullback_comp R₁ A (𝟙 X)
    (Category.id_comp _).symm
  obtain ⟨TL⟩ := AbelianDeformGeneratorUnit7Coherent.nonempty_cechPullback_comp S₁ A (𝟙 X)
    (Category.id_comp _).symm
  apply (structureCech_affineRefinement_bijective X C 1 one_pos).1
  rw [coverTransport_spec TL C, coverTransport_spec TK C, ← onH_refinement_comp S₁ A TL,
    coverTransport_spec R₁ S₁, onH_refinement_comp R₁ A TK]

/-- Chart pullbacks of one endomorphism commute with the canonical identifications.
Source: The Stacks Project (2026), §20.15, Lemma 20.15.1, Tag 01FD. -/
theorem coverTransport_onH {X : Over B} [IsSeparated X.hom] {g : X ⟶ X}
    {L₁ L₂ L₁' L₂' : X.left.OrderedAffineCover} (P : CechPullback g L₁ L₂)
    (P' : CechPullback g L₁' L₂') (w : H[X; L₁; 1]) :
    coverTransport L₂ L₂' (P.onH 1 w) = P'.onH 1 (coverTransport L₁ L₁' w) := by
  obtain ⟨M₁, ⟨a⟩, ⟨a'⟩⟩ := exists_common_refinement L₁ L₁'
  obtain ⟨M₂, ⟨b⟩, ⟨b'⟩⟩ := exists_common_refinement L₂ L₂'
  obtain ⟨N, ⟨G⟩, ⟨c⟩⟩ := exists_pullback_refinement g M₁ M₂
  obtain ⟨Pb⟩ := AbelianDeformGeneratorUnit7Coherent.nonempty_cechPullback_comp P b g
    (Category.id_comp _).symm
  obtain ⟨Pbc⟩ := AbelianDeformGeneratorUnit7Coherent.nonempty_cechPullback_comp Pb c g
    (Category.id_comp _).symm
  obtain ⟨P'b⟩ := AbelianDeformGeneratorUnit7Coherent.nonempty_cechPullback_comp P' b' g
    (Category.id_comp _).symm
  obtain ⟨P'bc⟩ := AbelianDeformGeneratorUnit7Coherent.nonempty_cechPullback_comp P'b c g
    (Category.id_comp _).symm
  obtain ⟨aG⟩ := AbelianDeformGeneratorUnit7Coherent.nonempty_cechPullback_comp a G g
    (Category.comp_id _).symm
  obtain ⟨a'G⟩ := AbelianDeformGeneratorUnit7Coherent.nonempty_cechPullback_comp a' G g
    (Category.comp_id _).symm
  apply (structureCech_affineRefinement_bijective X b' 1 one_pos).1
  apply (structureCech_affineRefinement_bijective X c 1 one_pos).1
  rw [coverTransport_spec b b', ← cechPullback_onH_comp P b Pb (Category.id_comp _).symm,
    ← cechPullback_onH_comp Pb c Pbc (Category.id_comp _).symm,
    structureCech_pullback_chartIndependent Pbc aG 1,
    cechPullback_onH_comp a G aG (Category.comp_id _).symm,
    ← coverTransport_spec a a' w, ← cechPullback_onH_comp a' G a'G (Category.comp_id _).symm,
    structureCech_pullback_chartIndependent a'G P'bc 1,
    cechPullback_onH_comp P'b c P'bc (Category.id_comp _).symm,
    cechPullback_onH_comp P' b' P'b (Category.id_comp _).symm]

/-- A chart pullback of `g` between two covers is the pullback operator of `g` on a third
cover, conjugated by the canonical identifications.
Source: The Stacks Project (2026), §20.15, Lemma 20.15.1, Tag 01FD. -/
theorem onH_eq_coverTransport_pullbackOperator {X : Over B} [IsSeparated X.hom]
    {K L₁ L₂ : X.left.OrderedAffineCover} {g : X ⟶ X} {T : H[X; K; 1] →ₗ[k] H[X; K; 1]}
    (hT : AbelianDeformGeneratorUnit7Coherent.IsPullbackOperator K g T)
    (P : CechPullback g L₁ L₂) (w : H[X; L₁; 1]) :
    P.onH 1 w = coverTransport K L₂ (T (coverTransport L₁ K w)) := by
  obtain ⟨J, ⟨Pg⟩, ⟨Q⟩⟩ := exists_pullback_refinement g K K
  have h := coverTransport_onH P Pg w
  rw [hT J Pg Q, ← coverTransport_eq_onH Q] at h
  rw [← coverTransport_self L₂ (P.onH 1 w), ← coverTransport_trans L₂ J L₂, h,
    coverTransport_trans]

end CoverTransport

end HodgeLean.Foundations.Library.Families.AbelianDeformUnpolarized.AbelianDeformGeneratorUnit7TransportProofs
