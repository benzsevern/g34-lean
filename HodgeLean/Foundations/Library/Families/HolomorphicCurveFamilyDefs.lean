module
-- shake: keep-all

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Geometry.Manifold.ContMDiff.Constructions
public import Mathlib.Geometry.Manifold.ContMDiff.Atlas
public import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

@[expose] public section

noncomputable section

open scoped Manifold ContDiff

namespace HodgeLean.Foundations.Library.Families.HolomorphicCurveFamily

/-- **A holomorphic family of curves in fibred charts.** A complex-analytic atlas on a total
space `X` over a base `B` whose base coordinate is `β : B → E`, modelled on `E × ℂ`, such that
every chart has the base coordinate of the projection as its first component (so the projection
is a holomorphic submersion and each fibre is a complex curve), and such that each given fibre
homeomorphism `e b : C b ≃ₜ π⁻¹(b)` is holomorphic into `X` (so, being a bijection of Riemann
surfaces onto the fibre, it is a biholomorphism onto it). The first two fields are the
`[ChartedSpace]` and `[IsManifold]` instances that `b63e_loop_period_analytic` takes for the G32
product total, the field `fibred` is its hypothesis `hA`, and `holomorphic_fibre` is its
hypothesis `hincl`.
Source: Voisin, *Hodge Theory I*, §9.1.1 (a family of complex manifolds is a proper holomorphic
submersion; its fibres are complex submanifolds) and §9.1.2; Kodaira, *Complex Manifolds and
Deformation of Complex Structures*, §2.1 (local coordinates `(t, z)` adapted to a family). -/
structure HolomorphicFamilyAtlas (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E]
    {B X : Type} [TopologicalSpace X] (β : B → E) (π : X → B)
    (C : B → Type) [∀ b, TopologicalSpace (C b)] [∀ b, ChartedSpace ℂ (C b)]
    (e : ∀ b, C b ≃ₜ {x // π x = b}) where
  /-- The charts of the total space. -/
  [chart : ChartedSpace (E × ℂ) X]
  /-- Their transition maps are complex analytic. -/
  [manifold : IsManifold 𝓘(ℂ, E × ℂ) ω X]
  /-- Every chart has the base coordinate of the projection as its first component. -/
  fibred : ∀ φ ∈ atlas (E × ℂ) X, ∀ y ∈ φ.source, (φ y).1 = β (π y)
  /-- Every fibre homeomorphism is holomorphic into the total space. -/
  holomorphic_fibre : ∀ b, ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, E × ℂ) ω (fun x : C b ↦ (e b x).val)

/-- The product family `E × ℂ → E` with fibres `ℂ`, through the fibre inclusion `z ↦ (b, z)`.
Source: Mathlib `Homeomorph`; the subspace topology on a fibre of `Prod.fst`. -/
def productFibre (E : Type) [TopologicalSpace E] (b : E) :
    ℂ ≃ₜ {x : E × ℂ // x.1 = b} where
  toFun z := ⟨(b, z), rfl⟩
  invFun x := x.val.2
  left_inv _ := rfl
  right_inv x := Subtype.ext (Prod.ext x.property.symm rfl)
  continuous_toFun := (continuous_const.prodMk continuous_id).subtype_mk _
  continuous_invFun := continuous_snd.comp continuous_subtype_val

example (E : Type) [TopologicalSpace E] (b : E) (z : ℂ) :
    (productFibre E b z).val = (b, z) := rfl

/-- **Non-vacuity: the product family carries a holomorphic family atlas**, its model space's
own single chart.
Source: Mathlib `chartedSpaceSelf`; `contDiff_const.prodMk contDiff_id`. -/
example (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] :
    Nonempty (HolomorphicFamilyAtlas E id (Prod.fst : E × ℂ → E) (fun _ ↦ ℂ) (productFibre E)) :=
  ⟨{ fibred := fun φ hφ y _ ↦ by
        rw [chartedSpaceSelf_atlas] at hφ
        rw [hφ]
        rfl
     holomorphic_fibre := fun b ↦ (contDiff_const.prodMk contDiff_id).contMDiff }⟩

/-- The projection of the part `π⁻¹(U)` of a total space onto `U`.
Source: Mathlib subspace topology on `{x // π x ∈ U}`. -/
def restrictProjection {B X : Type} (π : X → B) (U : Set B) (x : {y // π y ∈ U}) : U :=
  ⟨π x.val, x.property⟩

example {B X : Type} (π : X → B) (U : Set B) (x : {y // π y ∈ U}) :
    (restrictProjection π U x).val = π x.val := rfl

/-- A fibre homeomorphism `C_b ≃ₜ π⁻¹(b)`, for `b ∈ U`, read as a fibre homeomorphism of the
restricted total `π⁻¹(U) → U`.
Source: Mathlib `Homeomorph`, `Continuous.subtype_mk`. -/
def restrictFibre {B X Cb : Type} [TopologicalSpace X] [TopologicalSpace Cb] (π : X → B)
    (U : Set B) (b : U) (e : Cb ≃ₜ {x // π x = b.val}) :
    Cb ≃ₜ {x : {y // π y ∈ U} // restrictProjection π U x = b} where
  toFun z := ⟨⟨(e z).val, by rw [(e z).property]; exact b.property⟩,
    Subtype.ext (e z).property⟩
  invFun x := e.symm ⟨x.val.val, congrArg Subtype.val x.property⟩
  left_inv z := e.symm_apply_apply z
  right_inv x := by
    obtain ⟨⟨y, hy⟩, hx⟩ := x
    have h : π y = b.val := congrArg Subtype.val hx
    apply Subtype.ext
    apply Subtype.ext
    change (e (e.symm ⟨y, h⟩)).val = y
    rw [e.apply_symm_apply]
  continuous_toFun := ((continuous_subtype_val.comp e.continuous).subtype_mk _).subtype_mk _
  continuous_invFun := e.symm.continuous.comp
    ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _)

example {B X Cb : Type} [TopologicalSpace X] [TopologicalSpace Cb] (π : X → B)
    (U : Set B) (b : U) (e : Cb ≃ₜ {x // π x = b.val}) (z : Cb) :
    (restrictFibre π U b e z).val.val = (e z).val := rfl

end HodgeLean.Foundations.Library.Families.HolomorphicCurveFamily
