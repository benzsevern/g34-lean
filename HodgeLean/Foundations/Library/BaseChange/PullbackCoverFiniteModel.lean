module

public import HodgeLean.Foundations.Library.BaseChange.UniversalConeComparison
public import HodgeLean.Foundations.Library.BaseChange.ProjectiveCechProjectiveComparison
public import HodgeLean.Foundations.Library.BaseChange.GeometricCechEquiv

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits
namespace AlgebraicGeometry.Scheme.Modules
universe u
attribute [local instance] Scheme.TwoAffineOpenCover.isAffineHom_fst

/-- One finite projective complex computes every scalar extension on the
actual inverse-image affine cover. The comparisons use the original chain
map and the original adjunction-unit section maps.
Source: Hartshorne, Algebraic Geometry, III.12.1 and III.12.3;
Stacks Project, Tag 07VJ, Remark 30.22.2. -/
theorem projective_flat_finite_model_on_pullback_cover
    {R : Type u} [CommRing R] [IsNoetherianRing R] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of R)) [IsProjective f]
    (M : X.Modules) [M.IsQuasicoherent] [M.IsFiniteType]
    (hflat : ∀ (U : X.Opens), IsAffineOpen U →
      Module.Flat R (sectionModuleOverBase f M U)) :
    ∃ (K : X.OrderedAffineCover) (P : ℕ → ModuleCat.{u} R)
      (e : ∀ i, P i →ₗ[R] P (i + 1)),
      (∀ i, (e (i + 1)).comp (e i) = 0) ∧
      (∀ i, Module.Finite R (P i) ∧ Module.Projective R (P i)) ∧
      (∃ N, ∀ i, N ≤ i → Subsingleton (P i)) ∧
      ∀ (A : Type u) [CommRing A] [Algebra R A],
        let p := pullback.fst f (Scheme.TwoAffineOpenCover.specMap R A)
        let F := toOModulePresheaf
          (pullback.snd f (Scheme.TwoAffineOpenCover.specMap R A))
          ((pullback p).obj M)
        Nonempty (LinearMap.ker ((e 0).baseChange A) ≃ₗ[A]
          F.H0 (K.affinePullback p)) ∧
        ∀ q, Nonempty
          ((LinearMap.ker ((e (q + 1)).baseChange A) ⧸
            (LinearMap.range ((e q).baseChange A)).comap
              (LinearMap.ker ((e (q + 1)).baseChange A)).subtype) ≃ₗ[A]
            F.HSucc (K.affinePullback p) q) := by
  obtain ⟨K, P, e, v, he, hv, hP, hbd, hlift, hinit⟩ :=
    projective_cech_finite_projective_comparison f M hflat
  refine ⟨K, P, e, he, hP, hbd, ?_⟩
  intro A _ _
  let F := toOModulePresheaf f M
  let C : ℕ → ModuleCat.{u} R := fun i => ModuleCat.of R (F.cochain K i)
  have hpflat (i : ℕ) : Module.Flat R (P i) := by
    letI := (hP i).2
    exact Module.Flat.of_projective
  have hCbd : ∃ N, ∀ i, N ≤ i → Subsingleton (C i) :=
    ⟨Fintype.card K.ι, fun i hi => F.cochain_subsingleton_of_card_le K i hi⟩
  have H := HodgeLean.Foundations.Library.BaseChange.universal_cone_comparison_bijective
    (A := A) C P (F.d K) e v (F.d_comp_d K) he hv
    (orderedCech_flat f M hflat K) hpflat hCbd hbd hlift hinit
  let p := pullback.fst f (Scheme.TwoAffineOpenCover.specMap R A)
  let g := pullback.snd f (Scheme.TwoAffineOpenCover.specMap R A)
  have hp : IsPullback p g f (Scheme.TwoAffineOpenCover.specMap R A) :=
    IsPullback.of_hasPullback _ _
  constructor
  · exact ⟨(LinearEquiv.ofBijective _ H.1).trans
      (geometricCechH0Equiv f g p hp M K)⟩
  · intro q
    exact ⟨(LinearEquiv.ofBijective _ (H.2 q)).trans
      (geometricCechHSuccEquiv f g p hp M K q)⟩

#print axioms projective_flat_finite_model_on_pullback_cover
end AlgebraicGeometry.Scheme.Modules
