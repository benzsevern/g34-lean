module

public import HodgeLean.Foundations.Library.Hilbert.HomogeneousLocalization

@[expose] public section

/-! # Coefficient base change in a homogeneous degree -/
noncomputable section
open MvPolynomial
namespace HodgeLean.Foundations.Library.Hilbert

/-- Projection to a homogeneous degree, with its codomain restricted. -/
def homogeneousProjection {R σ : Type*} [CommRing R] (d : ℕ) :
    MvPolynomial σ R →ₗ[R] homogeneousSubmodule σ R d :=
  (homogeneousComponent d).codRestrict _ (homogeneousComponent_mem d)

/-- Coefficient base change commutes with a homogeneous degree.
Source: MvPolynomial.algebraTensorAlgEquiv and coefficient_map_homogeneousComponent. -/
theorem homogeneousCoefficientMap_isBaseChange
    {R A σ : Type*} [CommRing R] [CommRing A] [Algebra R A] (d : ℕ) :
    IsBaseChange A (homogeneousCoefficientMap (σ := σ) (R := R) (A := A) d) := by
  let f : MvPolynomial σ R →ₗ[R] MvPolynomial σ A :=
    (mapAlgHom (Algebra.ofId R A)).toLinearMap
  have hf : IsBaseChange A f := .of_equiv (algebraTensorAlgEquiv R A).toLinearEquiv
    (fun p => by simp [f])
  let pR := homogeneousProjection (σ := σ) (R := R) d
  let pA := homogeneousProjection (σ := σ) (R := A) d
  let iA := (homogeneousSubmodule σ A d).subtype
  let fd := homogeneousCoefficientMap (σ := σ) (R := R) (A := A) d
  have comm (p : MvPolynomial σ R) : pA (f p) = fd (pR p) :=
    Subtype.ext (coefficient_map_homogeneousComponent _ p d)
  apply IsBaseChange.of_lift_unique
  intro Q _ _ _ _ g
  let l := hf.lift (g.comp pR)
  have hl (p : MvPolynomial σ R) : l (f p) = g (pR p) :=
    congrArg (fun t : MvPolynomial σ R →ₗ[R] Q => t p) (hf.lift_comp (g.comp pR))
  refine ⟨l.comp iA, ?_, ?_⟩
  · apply LinearMap.ext
    intro p
    change l (f p.val) = g p
    rw [hl]
    congr 1
    exact Subtype.ext (homogeneousComponent_eq_self p.property)
  · intro k hk
    have he : k.comp pA = l := by
      apply hf.algHom_ext'
      apply LinearMap.ext
      intro p
      change k (pA (f p)) = l (f p)
      rw [comm, hl]
      exact congrArg (fun t : homogeneousSubmodule σ R d →ₗ[R] Q => t (pR p)) hk
    apply LinearMap.ext
    intro p
    have hp : pA p.val = p := Subtype.ext (homogeneousComponent_eq_self p.property)
    have he' := congrArg (fun t : MvPolynomial σ A →ₗ[A] Q => t p.val) he
    change k p = l p.val
    simpa only [LinearMap.comp_apply, hp] using he'

#print axioms homogeneousCoefficientMap_isBaseChange
end HodgeLean.Foundations.Library.Hilbert
