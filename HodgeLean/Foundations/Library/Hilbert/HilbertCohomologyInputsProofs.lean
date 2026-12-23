module
-- shake: keep-all

public import HodgeConjecture.Definitions.AlgebraicGeometry.ProjectiveSpace
public import HodgeLean.Ported.NYLL.SchemeTheory.Cohomology.Sheaves.ModuleSheafPresheaf
public import HodgeLean.Ported.NYLL.SchemeTheory.Modules.Invertible.Invertible
public import HodgeLean.Ported.NYLL.SchemeTheory.Modules.Tensor.TensorPowers
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Noetherian
import HodgeLean.Foundations.Program.SchoenProjectiveBaseIso
import HodgeLean.Foundations.Library.BaseChange.FlatKernel
import HodgeLean.Ported.NYLL.SchemeTheory.Cohomology.Sheaves.ModuleSheafAffSES
import HodgeLean.Ported.NYLL.SchemeTheory.Modules.Quasicoherent.QuasicoherentKernelGlobal
import HodgeLean.Ported.NYLL.SchemeTheory.Modules.FiniteType.FiniteTypeKernel
import HodgeLean.Ported.NYLL.SchemeTheory.Modules.Frames.IsFrameOnPullbackIsoUnit
import HodgeLean.Ported.NYLL.SchemeTheory.Modules.Tensor.InvertibleExactness
import HodgeLean.Ported.NYLL.SchemeTheory.Modules.Tensor.TensorPowerFrames
import HodgeLean.Foundations.Library.BaseChange.LineAffineFlat
import HodgeLean.Foundations.Library.BaseChange.LineCoherence
import HodgeLean.Foundations.Library.BaseChange.AffinePushforwardLocalization
import HodgeLean.Foundations.Library.BaseChange.FiniteCoherentPushforward

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.Scheme.Modules

universe u

namespace HodgeLean.Foundations.Library.Hilbert

namespace HilbertCohomologyInputsProofs

/-- Tensor powers of an invertible sheaf are invertible: the tensor powers of
local frames are local frames. -/
theorem isInvertible_tensorPow {X : Scheme.{u}} {L : X.Modules} (hL : L.IsInvertible)
    (d : ℕ) : (L.tensorPow d).IsInvertible := by
  obtain ⟨U, σ, hσ, hcover⟩ := hL.exists_frame_cover
  refine ⟨fun x => ?_⟩
  have hx : x ∈ ⨆ j, U j := by
    rw [hcover]
    trivial
  obtain ⟨j, hj⟩ := TopologicalSpace.Opens.mem_iSup.mp hx
  exact ⟨U j, hj,
    ((hσ j).tensorPowSection_monoidalV2 d).nonempty_pullback_iso_unit (U j) le_rfl le_rfl⟩

/-- An invertible sheaf as a line, with the same module. -/
private def lineOfInvertible {X : Scheme.{0}} {E : X.Modules} (hE : E.IsInvertible) :
    HodgeLean.Foundations.Curves.Picard.LineBundles.Line X where
  module := E
  trivial x := by
    obtain ⟨W, hx, ⟨e⟩⟩ := hE.exists_trivialization x
    exact ⟨W, hx, ⟨(Scheme.Modules.restrictFunctorIsoPullback W.ι).app _ ≪≫ e⟩⟩

/-- The three Grothendieck-complex inputs for an invertible sheaf on a scheme
flat over `Spec R`. -/
theorem invertible_inputs {R : Type} [CommRing R] {X : Scheme.{0}}
    (f : X ⟶ Spec (.of R)) [Flat f] {E : X.Modules} (hE : E.IsInvertible) :
    E.IsQuasicoherent ∧ E.IsFiniteType ∧
      ∀ U : X.Opens, IsAffineOpen U → Module.Flat R (sectionModuleOverBase f E U) := by
  let ℓ := lineOfInvertible hE
  haveI : ℓ.module.IsQuasicoherent :=
    HodgeLean.Foundations.Curves.Picard.LineBundles.Line.isQuasicoherent ℓ
  exact ⟨HodgeLean.Foundations.Curves.Picard.LineBundles.Line.isQuasicoherent ℓ,
    HodgeLean.Foundations.Curves.Picard.LineBundles.Line.isFiniteType ℓ,
    fun U hU =>
      HodgeLean.Foundations.Curves.Picard.LineBundles.Line.flat_affine_sections_over_base
        f ℓ U hU⟩

/-- The structure maps from the base agree along a morphism: the action of the
base on the sections of a pushforward is the action through the composite. -/
theorem constToPresheaf_comp_app {R : Type} [CommRing R] {X Z : Scheme.{0}}
    (f : X ⟶ Spec (.of R)) (i : Z ⟶ X) (U : X.Opens) :
    (i ≫ f).constToPresheaf.app (Opposite.op (i ⁻¹ᵁ U)) =
      f.constToPresheaf.app (Opposite.op U) ≫ i.app U := by
  have key : (i ≫ f).appLE ⊤ (i ⁻¹ᵁ U) le_top = f.appLE ⊤ U le_top ≫ i.app U := by
    rw [Scheme.Hom.app_eq_appLE]
    exact (Scheme.Hom.appLE_comp_appLE i f ⊤ U (i ⁻¹ᵁ U) le_top le_rfl).symm
  change (Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫ (i ≫ f).appLE ⊤ (i ⁻¹ᵁ U) le_top =
    ((Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫ f.appLE ⊤ U le_top) ≫ i.app U
  rw [key, Category.assoc]

/-- Sections of a pushforward over the base are the sections upstairs over the
base through the composite: the identity on elements, `R`-linear because the
base acts on `Γ(U, i_* N) = Γ(i⁻¹ U, N)` through `i ≫ f`.
Source: Hartshorne, Algebraic Geometry, GTM 52 (1977), II §1 (definition of the
direct image sheaf, `(i_* N)(U) = N(i⁻¹ U)`). -/
def pushforwardSectionEquiv {R : Type} [CommRing R] {X Z : Scheme.{0}}
    (f : X ⟶ Spec (.of R)) (i : Z ⟶ X) (N : Z.Modules) (U : X.Opens) :
    sectionModuleOverBase (i ≫ f) N (i ⁻¹ᵁ U) ≃ₗ[R]
      sectionModuleOverBase f ((Scheme.Modules.pushforward i).obj N) U where
  toFun x := x
  invFun x := x
  map_add' _ _ := rfl
  map_smul' r x := by
    have h := constToPresheaf_comp_app f i U
    exact congrArg (fun φ => (φ.hom r) • (show Γ(N, i ⁻¹ᵁ U) from x)) h
  left_inv _ := rfl
  right_inv _ := rfl

example {R : Type} [CommRing R] {X Z : Scheme.{0}} (f : X ⟶ Spec (.of R)) (i : Z ⟶ X)
    (N : Z.Modules) (U : X.Opens) (x : sectionModuleOverBase (i ≫ f) N (i ⁻¹ᵁ U)) :
    (pushforwardSectionEquiv f i N U x : Γ(N, i ⁻¹ᵁ U)) = (x : Γ(N, i ⁻¹ᵁ U)) :=
  rfl

end HilbertCohomologyInputsProofs

theorem affineNoetherianBase_projective_aux {S X : Scheme.{0}} [IsAffine S]
    [IsLocallyNoetherian S] (g : X ⟶ S) [IsProjective g] :
    IsNoetherianRing Γ(S, ⊤) ∧ IsProjective (g ≫ S.isoSpec.hom) :=
  ⟨IsLocallyNoetherian.component_noetherian ⟨⊤, isAffineOpen_top S⟩,
    HodgeLean.Foundations.Program.s2_projective_comp_base_iso g S.isoSpec.hom⟩

theorem invertibleTwist_flatSections_aux {R : Type} [CommRing R] {X Y Z : Scheme.{0}}
    (f : X ⟶ Spec (.of R)) [Flat f] (g : X ⟶ Y) {L : Y.Modules} (hL : L.IsInvertible)
    (d : ℕ) (i : Z ⟶ X) [IsClosedImmersion i] (hi : Flat (i ≫ f)) :
    let M := (Scheme.Modules.pullback g).obj (L.tensorPow d)
    let F := (Scheme.Modules.pushforward i).obj ((Scheme.Modules.pullback i).obj M)
    (M.IsQuasicoherent ∧ M.IsFiniteType ∧
      ∀ U : X.Opens, IsAffineOpen U → Module.Flat R (sectionModuleOverBase f M U)) ∧
    (F.IsQuasicoherent ∧ F.IsFiniteType ∧
      ∀ U : X.Opens, IsAffineOpen U → Module.Flat R (sectionModuleOverBase f F U)) := by
  intro M F
  have hM : M.IsInvertible :=
    (HilbertCohomologyInputsProofs.isInvertible_tensorPow hL d).pullback g
  have hN : ((Scheme.Modules.pullback i).obj M).IsInvertible := hM.pullback i
  haveI : Flat (i ≫ f) := hi
  obtain ⟨hNq, hNf, hNflat⟩ := HilbertCohomologyInputsProofs.invertible_inputs (i ≫ f) hN
  haveI := hNq
  haveI := hNf
  refine ⟨HilbertCohomologyInputsProofs.invertible_inputs f hM, ?_, ?_, ?_⟩
  · exact Scheme.Modules.isQuasicoherent_affinePushforward i _
  · exact Scheme.Modules.isFiniteType_finitePushforward i _
  · intro U hU
    haveI := hNflat (i ⁻¹ᵁ U) (hU.preimage i)
    exact Module.Flat.of_linearEquiv
      (HilbertCohomologyInputsProofs.pushforwardSectionEquiv f i _ U).symm

theorem kernel_flatSections_of_epi_aux {R : Type u} [CommRing R] {X : Scheme.{u}}
    [IsLocallyNoetherian X] (f : X ⟶ Spec (.of R)) {M N : X.Modules}
    [M.IsQuasicoherent] [M.IsFiniteType] [N.IsQuasicoherent] (q : M ⟶ N) [Epi q]
    (hM : ∀ U : X.Opens, IsAffineOpen U → Module.Flat R (sectionModuleOverBase f M U))
    (hN : ∀ U : X.Opens, IsAffineOpen U → Module.Flat R (sectionModuleOverBase f N U)) :
    (kernel q).IsQuasicoherent ∧ (kernel q).IsFiniteType ∧
      ∀ U : X.Opens, IsAffineOpen U →
        Module.Flat R (sectionModuleOverBase f (kernel q) U) := by
  refine ⟨Scheme.Modules.isQuasicoherent_kernel q,
    SheafOfModules.isFiniteType_kernel_on_locallyNoetherian q, ?_⟩
  intro U hU
  let S : ShortComplex X.Modules := ShortComplex.mk (kernel.ι q) q (kernel.condition q)
  have hS : S.ShortExact :=
    { exact := ShortComplex.exact_of_f_is_kernel S (kernelIsKernel q) }
  let E := Scheme.Modules.toOModulePresheafAffSES f S hS
  let V : X.affineOpens := ⟨U, hU⟩
  haveI : Module.Flat R ((toOModulePresheaf f M).obj U) := hM U hU
  haveI : Module.Flat R ((toOModulePresheaf f N).obj U) := hN U hU
  haveI : Module.Flat R (LinearMap.ker (E.proj.app V)) :=
    TwoChartCech.flat_kernel_of_surjective (E.proj.app V) (E.surjective V)
  let e : (toOModulePresheaf f (kernel q)).obj U ≃ₗ[R] LinearMap.ker (E.proj.app V) :=
    (LinearEquiv.ofInjective (E.inc.app V) (E.injective V)).trans
      (LinearEquiv.ofEq _ _ (E.exact V))
  exact Module.Flat.of_linearEquiv e

#print axioms affineNoetherianBase_projective_aux
#print axioms kernel_flatSections_of_epi_aux
#print axioms invertibleTwist_flatSections_aux

end HodgeLean.Foundations.Library.Hilbert
