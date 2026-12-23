module
-- shake: keep-all

public import HodgeLean.Foundations.Library.Hilbert.HilbertCohomologyInputsProofs

/-! # Hypotheses of the Grothendieck complex for twisted Hilbert families

Implication from an affine locally Noetherian base, a projective morphism,
an invertible sheaf, a flat closed subscheme and a quasicoherent epimorphism
to the inputs that the finite projective Čech model on the base
(`Scheme.Modules.projective_flat_finite_model_on_pullback_cover`) and its
degree-zero base change (`Scheme.Modules.projective_flat_H1_baseChange_aux`)
take: a Noetherian coefficient ring, a projective morphism to the spectrum of
the ring of global sections, and quasicoherent sheaves of finite type whose
sections on every affine open are flat over that ring.

Claimed: three general statements. The first transports a projective
morphism to an affine locally Noetherian scheme into a projective morphism to
the spectrum of its Noetherian ring of global sections. The second gives the
three inputs for the pullback of a tensor power of an invertible sheaf to a
flat scheme over the base, and for its restriction to a closed subscheme flat
over the base, pushed forward. The third gives them for the kernel of a
quasicoherent epimorphism between two such sheaves on a locally Noetherian
scheme. The application to the twisted restriction of a complex Hilbert
family is in `HilbertCohomologyInputsChecks`.

Not claimed: any cohomology vanishing, any base change of cohomology, or
anything about non-flat closed subschemes; the falsification example in the
checks module shows the flatness hypothesis is not automatic.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.Scheme.Modules

universe u

namespace HodgeLean.Foundations.Library.Hilbert

/-- A projective morphism to an affine locally Noetherian scheme `S` becomes a
projective morphism to `Spec Γ(S, ⊤)`, and `Γ(S, ⊤)` is a Noetherian ring.
Source: Nitsure, Construction of Hilbert and Quot Schemes, arXiv:math/0504590v1,
§3, setup of Theorem 3.7 (`S` Noetherian, `π : X ⟶ S` proper; here `π` is
projective, as main's finite projective Čech model needs), which this supplies
on an affine base; Hartshorne, Algebraic Geometry, GTM 52 (1977),
II.3.2 (an affine scheme is locally Noetherian exactly when its ring is
Noetherian) and II §4 with Exercise II.4.9 (projective morphisms and their
composites); main's `HodgeLean.Foundations.Program.s2_projective_comp_base_iso`
(composition with an isomorphism of bases); Stacks Project, Tag 01T6. -/
theorem affineNoetherianBase_projective {S X : Scheme.{0}} [IsAffine S]
    [IsLocallyNoetherian S] (g : X ⟶ S) [IsProjective g] :
    IsNoetherianRing Γ(S, ⊤) ∧ IsProjective (g ≫ S.isoSpec.hom) :=
  affineNoetherianBase_projective_aux g

example {S X : Scheme.{0}} [IsAffine S] [IsLocallyNoetherian S] (g : X ⟶ S)
    [IsProjective g] : IsNoetherianRing Γ(S, ⊤) :=
  (affineNoetherianBase_projective g).1

/-- For a flat morphism `f : X ⟶ Spec R`, a morphism `g : X ⟶ Y` and an
invertible sheaf `L` on `Y`, the twist `M = g^* (L^{⊗ d})` and, for a closed
immersion `i : Z ⟶ X` with `Z` flat over `R`, the restriction `i_* i^* M`
are quasicoherent, of finite type, and have `R`-flat sections on every affine
open of `X`.
Source: Hartshorne, Algebraic Geometry, II.5.7-II.5.8(c) (pullbacks of
quasicoherent and finite type sheaves, pushforward along a closed immersion),
II.6 (an invertible sheaf is locally free of rank one); main's
`Line.flat_affine_sections_over_base` (the sections of a line bundle on an
affine open of a scheme flat over `Spec R` are `R`-flat) together with
Stacks Project, Tag 01U2 (flat morphisms and flat modules); the sections of
`i_* N` over `U` are those of `N` over `i⁻¹ U` with the base acting through
`i ≫ f` (`HilbertCohomologyInputsProofs.pushforwardSectionEquiv`). In
Nitsure, Construction of Hilbert and Quot Schemes, arXiv:math/0504590v1, §3,
this is the hypothesis of Theorem 3.7 that `F` is coherent and flat over `S`. -/
theorem invertibleTwist_flatSections {R : Type} [CommRing R] {X Y Z : Scheme.{0}}
    (f : X ⟶ Spec (.of R)) [Flat f] (g : X ⟶ Y) {L : Y.Modules} (hL : L.IsInvertible)
    (d : ℕ) (i : Z ⟶ X) [IsClosedImmersion i] (hi : Flat (i ≫ f)) :
    let M := (Scheme.Modules.pullback g).obj (L.tensorPow d)
    let F := (Scheme.Modules.pushforward i).obj ((Scheme.Modules.pullback i).obj M)
    (M.IsQuasicoherent ∧ M.IsFiniteType ∧
      ∀ U : X.Opens, IsAffineOpen U → Module.Flat R (sectionModuleOverBase f M U)) ∧
    (F.IsQuasicoherent ∧ F.IsFiniteType ∧
      ∀ U : X.Opens, IsAffineOpen U → Module.Flat R (sectionModuleOverBase f F U)) :=
  invertibleTwist_flatSections_aux f g hL d i hi

example {R : Type} [CommRing R] (d : ℕ) :
    let X := Spec (.of R)
    let M := (Scheme.Modules.pullback (𝟙 X)).obj
      (Scheme.Modules.tensorPow (SheafOfModules.unit X.ringCatSheaf) d)
    M.IsQuasicoherent ∧ M.IsFiniteType ∧
      ∀ U : X.Opens, IsAffineOpen U → Module.Flat R (sectionModuleOverBase (𝟙 X) M U) :=
  (invertibleTwist_flatSections (𝟙 (Spec (.of R))) (𝟙 _)
    (Scheme.Modules.isInvertible_unit _) d (𝟙 _) inferInstance).1

/-- The kernel of a quasicoherent epimorphism `q : M ⟶ N` on a locally
Noetherian scheme over `Spec R`, with `M` of finite type and `M`, `N` having
`R`-flat sections on every affine open, is quasicoherent, of finite type, and
has `R`-flat sections on every affine open.
Source: Hartshorne, Algebraic Geometry, II.5.7 (kernels of quasicoherent and
coherent sheaves) and II.5.6 (on an affine open, an epimorphism of
quasicoherent sheaves is surjective on sections); Atiyah-Macdonald,
Introduction to Commutative Algebra, Exercise 2.25 (the kernel of a surjection
of flat modules is flat); Stacks Project, Tag 00HM. In Nitsure, Construction of
Hilbert and Quot Schemes, arXiv:math/0504590v1, §5, paragraph "Use of
m-Regularity", this is the statement that the kernel `G` is coherent and flat
over `S`. The flat-sections conclusion can fail: see
`closedPointTwo_sections_not_flat` in `HilbertCohomologyInputsChecks`. -/
theorem kernel_flatSections_of_epi {R : Type u} [CommRing R] {X : Scheme.{u}}
    [IsLocallyNoetherian X] (f : X ⟶ Spec (.of R)) {M N : X.Modules}
    [M.IsQuasicoherent] [M.IsFiniteType] [N.IsQuasicoherent] (q : M ⟶ N) [Epi q]
    (hM : ∀ U : X.Opens, IsAffineOpen U → Module.Flat R (sectionModuleOverBase f M U))
    (hN : ∀ U : X.Opens, IsAffineOpen U → Module.Flat R (sectionModuleOverBase f N U)) :
    (kernel q).IsQuasicoherent ∧ (kernel q).IsFiniteType ∧
      ∀ U : X.Opens, IsAffineOpen U →
        Module.Flat R (sectionModuleOverBase f (kernel q) U) :=
  kernel_flatSections_of_epi_aux f q hM hN

example {R : Type u} [CommRing R] {X : Scheme.{u}} [IsLocallyNoetherian X]
    (f : X ⟶ Spec (.of R)) (M : X.Modules) [M.IsQuasicoherent] [M.IsFiniteType]
    (hM : ∀ U : X.Opens, IsAffineOpen U → Module.Flat R (sectionModuleOverBase f M U)) :
    (kernel (𝟙 M)).IsQuasicoherent :=
  (kernel_flatSections_of_epi f (𝟙 M) hM hM).1

end HodgeLean.Foundations.Library.Hilbert
