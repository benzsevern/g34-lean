module
-- shake: keep-all

public import HodgeLean.Foundations.Library.Families.HolomorphicCurveFamilyDefs
public import HodgeLean.Foundations.Program.CurveJacobianDefs

@[expose] public section

noncomputable section

open scoped Manifold ContDiff
open HodgeLean.Foundations.Library.Families.HolomorphicCurveFamily

namespace HodgeLean.Foundations.Program.HolomorphicRelativeFrames

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {B X : Type} [TopologicalSpace X] {β : B → E} {π : X → B}
    {C : B → Type} [∀ b, TopologicalSpace (C b)] [∀ b, ChartedSpace ℂ (C b)]
    [∀ b, IsManifold 𝓘(ℂ, ℂ) ω (C b)]
    {e : ∀ b, C b ≃ₜ {x // π x = b}}

/-- **Relative holomorphic `1`-forms over `U`** of a holomorphic family of curves in fibred
charts: families `θ b ∈ Ω¹(C b)` of fibrewise holomorphic forms, one on every fibre, such that in
every chart `φ` of the atlas the coefficient of `θ` against the fibre coordinate `(φ ·).2` is a
function `a(t, z)` analytic jointly in the base coordinate `t` and the fibre coordinate `z` over
the part of the chart above `U`. Off `U` only fibrewise holomorphy is asked. This is the
`HolomorphicFamilyAtlas` form of `b63e_relForm` (`PrymVariationFramesDefs.lean`), the relative
forms of the G32 product total.
Source: Griffiths, *Periods of integrals on algebraic manifolds I*, Amer. J. Math. 90 (1968),
§1 (relative holomorphic forms of a family); Voisin, *Hodge Theory and Complex Algebraic Geometry
I*, §9.1 (families of complex manifolds and relative differentials); Forster, *Lectures on
Riemann Surfaces*, §9 (a holomorphic `1`-form is `f(z) dz` in a chart). -/
def relForm (A : HolomorphicFamilyAtlas E β π C e) (U : Set B) :
    Submodule ℂ ((b : B) → TangentBundle 𝓘(ℂ, ℂ) (C b) → ℂ) where
  carrier := {θ | (∀ b, θ b ∈ b3_HolForm ℂ (C b)) ∧
    ∀ φ ∈ A.chart.atlas, ∃ a : E × ℂ → ℂ,
      AnalyticOn ℂ a (φ.target ∩ Prod.fst ⁻¹' (β '' U)) ∧
        ∀ b ∈ U, ∀ x : C b, (e b x).val ∈ φ.source → ∀ v : TangentSpace 𝓘(ℂ, ℂ) x,
          θ b ⟨x, v⟩ = a (φ (e b x).val) * (show ℂ from
            mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (fun z : C b ↦ (φ (e b z).val).2) x v)}
  add_mem' := by
    rintro θ η ⟨hθ, hθ'⟩ ⟨hη, hη'⟩
    refine ⟨fun b ↦ (b3_HolForm ℂ _).add_mem (hθ b) (hη b), fun φ hφ ↦ ?_⟩
    obtain ⟨a, ha, haθ⟩ := hθ' φ hφ
    obtain ⟨c, hc, hcη⟩ := hη' φ hφ
    refine ⟨a + c, ha.add hc, fun b hb x hx v ↦ ?_⟩
    show θ b ⟨x, v⟩ + η b ⟨x, v⟩ = _
    rw [haθ b hb x hx v, hcη b hb x hx v]
    exact (add_mul _ _ _).symm
  zero_mem' := ⟨fun _ ↦ (b3_HolForm ℂ _).zero_mem, fun _ _ ↦
    ⟨0, analyticOn_const, fun _ _ _ _ _ ↦ (zero_mul _).symm⟩⟩
  smul_mem' := by
    rintro k θ ⟨hθ, hθ'⟩
    refine ⟨fun b ↦ (b3_HolForm ℂ _).smul_mem k (hθ b), fun φ hφ ↦ ?_⟩
    obtain ⟨a, ha, haθ⟩ := hθ' φ hφ
    refine ⟨fun p ↦ k * a p, analyticOn_const.mul ha, fun b hb x hx v ↦ ?_⟩
    show k * θ b ⟨x, v⟩ = _
    rw [haθ b hb x hx v]
    exact (mul_assoc _ _ _).symm

example (A : HolomorphicFamilyAtlas E β π C e) (U : Set B) :
    (0 : (b : B) → TangentBundle 𝓘(ℂ, ℂ) (C b) → ℂ) ∈ relForm A U :=
  Submodule.zero_mem _

/-- The holomorphic form on the fibre `C b` given by a relative form.
Source: Griffiths, *Periods of integrals on algebraic manifolds I*, Amer. J. Math. 90 (1968),
§1 (restriction of a relative form to a fibre); `b63e_relFormAt`. -/
def relFormAt {A : HolomorphicFamilyAtlas E β π C e} {U : Set B} (θ : relForm A U) (b : B) :
    b3_HolForm ℂ (C b) :=
  ⟨θ.val b, θ.property.1 b⟩

example (A : HolomorphicFamilyAtlas E β π C e) (U : Set B) (b : B) :
    relFormAt (0 : relForm A U) b = 0 := rfl

end HodgeLean.Foundations.Program.HolomorphicRelativeFrames
