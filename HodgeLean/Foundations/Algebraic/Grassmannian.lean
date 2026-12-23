module

public import HodgeLean.Foundations.Algebraic.GrassmannianProofs
public import HodgeLean.Foundations.Library.Analytic.Analytification

@[expose] public section

/-!
# Grassmannians over the integers

Every statement here is about the one constructed scheme `f5_grassmannian k n`, `Proj` of the
Plücker coordinate ring (`GrassmannianDefs`), or about its base change
`f5_grassmannianOver k n S s`. This specification records implications from the standard
Plücker and affine-chart theory of EGA I, §9.7--9.8:

* it represents Mathlib's quotient Grassmannian functor, by a natural isomorphism of functors on
  `ℤ`-algebras (`f5_grassmannian_representation`);
* its Plücker charts cover it and are affine spaces of dimension `k(n-k)` over `Spec ℤ`;
* its Plücker morphism is a closed immersion, it is projective and proper over `Spec ℤ`, and its
  base change to any scheme is projective;
* it carries a universal locally free rank-`k` quotient of the free sheaf of rank `n`, with the
  universal property among all schemes over `Spec ℤ`;
* for `k = 1` it is projective space with `n` homogeneous coordinates, over `Spec ℤ`;
* its complex points, the underlying set of its F4 analytification, are the rank-`k` quotients
  of `ℂⁿ`, with the complex points of each Plücker chart being the quotients on which the
  corresponding coordinate vectors span;
* the checks `k = 0`, `k = n` (a point), `k > n` (empty) and `k = 1, n = 2` (the Plücker
  morphism is an isomorphism).

It does not identify the F4 analytification with an independently defined analytic
Grassmannian, and it does not construct bounded Quot schemes or a relative Hilbert scheme.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace HodgeLean.Foundations.Algebraic

/-- The constructed Grassmannian represents the quotient Grassmannian functor of the free
module `ℤⁿ`: its functor of affine points is naturally isomorphic to
`A ↦ G(k, A ⊗ ℤⁿ; A)`.
Source: Grothendieck, EGA I, §9.7.4 and §9.8; Stacks Project, Tags 089R and 089T. -/
theorem f5_grassmannian_representation (k n : ℕ) :
    Nonempty (f5_pointsFunctor (f5_grassmannian k n) ≅
      Module.Grassmannian.functor (R := ℤ) (M := Fin n → ℤ) k) :=
  f5_grassmannian_representation_aux k n

example (k n : ℕ) (A : CommAlgCat ℤ) :
    Nonempty ((f5_pointsFunctor (f5_grassmannian k n)).obj A ⟶
      (Module.Grassmannian.functor (R := ℤ) (M := Fin n → ℤ) k).obj A) :=
  ⟨(f5_grassmannian_representation k n).some.hom.app A⟩

/-- The Plücker charts cover the Grassmannian.
Source: Grothendieck, EGA I, §9.7.3; Stacks Project, Tag 089T. -/
theorem f5_grassmannian_charts_cover (k n : ℕ) :
    (⨆ I, f5_chart k n I) = ⊤ :=
  f5_grassmannian_charts_cover_aux k n

example (k n : ℕ) (x : (f5_grassmannian k n).left) : ∃ I, x ∈ f5_chart k n I := by
  have hx : x ∈ (⨆ I, f5_chart k n I) := by
    rw [f5_grassmannian_charts_cover]; trivial
  exact TopologicalSpace.Opens.mem_iSup.mp hx

/-- The Plücker chart of index `I` is affine space of dimension `k(n-k)` over `Spec ℤ`.
Source: Grothendieck, EGA I, §9.7.3; Stacks Project, Tag 089T. -/
theorem f5_grassmannian_chart_affineSpace (k n : ℕ) (I : f5_PluckerIndex k n) :
    ∃ e : (f5_chart k n I).toScheme ≅
        AffineSpace (Fin (f5_chartDimension k n)) (Spec (CommRingCat.of ℤ)),
      e.hom ≫ (AffineSpace (Fin (f5_chartDimension k n)) (Spec (CommRingCat.of ℤ)) ↘
          Spec (CommRingCat.of ℤ)) =
        (f5_chart k n I).ι ≫ (f5_grassmannian k n).hom :=
  f5_grassmannian_chart_affineSpace_aux k n I

example (I : f5_PluckerIndex 1 2) :
    Nonempty ((f5_chart 1 2 I).toScheme ≅ AffineSpace (Fin 1) (Spec (CommRingCat.of ℤ))) :=
  ⟨(f5_grassmannian_chart_affineSpace 1 2 I).choose⟩

/-- The Plücker morphism of the Grassmannian is a closed immersion.
Source: Grothendieck, EGA I, §9.8.4; Stacks Project, Tag 089V. -/
theorem f5_grassmannian_plucker_isClosedImmersion (k n : ℕ) :
    IsClosedImmersion (f5_plucker k n) :=
  f5_grassmannian_plucker_isClosedImmersion_aux k n

example (k n : ℕ) : IsProper (f5_plucker k n) :=
  haveI := f5_grassmannian_plucker_isClosedImmersion k n
  inferInstance

/-- The Grassmannian is projective over `Spec ℤ`, through its Plücker morphism.
Source: Grothendieck, EGA I, §9.8.4; EGA II, §5.5; Stacks Project, Tag 089V. -/
theorem f5_grassmannian_projective (k n : ℕ) :
    IsProjective (f5_grassmannian k n).hom :=
  f5_grassmannian_projective_aux k n

example (k n : ℕ) : IsSeparated (f5_grassmannian k n).hom :=
  haveI := f5_grassmannian_projective k n
  inferInstance

/-- The Grassmannian is proper over `Spec ℤ`.
Source: Grothendieck, EGA II, §5.5.3 (projective morphisms are proper); Stacks Project,
Tag 089V. -/
theorem f5_grassmannian_proper (k n : ℕ) :
    IsProper (f5_grassmannian k n).hom :=
  f5_grassmannian_proper_aux k n

example (k n : ℕ) : UniversallyClosed (f5_grassmannian k n).hom :=
  haveI := f5_grassmannian_proper k n
  inferInstance

/-- The Grassmannian carries a universal quotient of the free sheaf of rank `n`, locally free of
rank `k`, which represents such quotients on every scheme over `Spec ℤ`.
Source: Grothendieck, EGA I, §9.7.4 and §9.8; Stacks Project, Tag 089R. -/
theorem f5_grassmannian_universalQuotient (k n : ℕ) :
    ∃ (Q : (f5_grassmannian k n).left.Modules) (π : SheafOfModules.free (Fin n) ⟶ Q),
      f5_IsUniversalQuotient k n Q π :=
  f5_grassmannian_universalQuotient_aux k n

example (k n : ℕ) : ∃ Q : (f5_grassmannian k n).left.Modules, f5_IsLocallyFreeOfRank k Q := by
  obtain ⟨Q, _, h⟩ := f5_grassmannian_universalQuotient k n
  exact ⟨Q, h.2.1⟩

/-- The Grassmannian of rank-one quotients of `ℤⁿ` is projective space with `n` homogeneous
coordinates, as schemes over `Spec ℤ`.
Source: Grothendieck, EGA I, §9.8.2; EGA II, §4.1; Hartshorne, *Algebraic Geometry*, II.7. -/
theorem f5_grassmannian_rank_one (n : ℕ) :
    Nonempty (f5_grassmannian 1 n ≅
      Over.mk (ProjectiveSpace.toBase (Fin n) (Spec (CommRingCat.of ℤ)))) :=
  f5_grassmannian_rank_one_aux n

example : Nonempty ((f5_grassmannian 1 2).left ≅
    ProjectiveSpace (Fin 2) (Spec (CommRingCat.of ℤ))) :=
  ⟨(Over.forget _).mapIso (f5_grassmannian_rank_one 2).some⟩

/-- The base change of the Grassmannian to any scheme `S` over `Spec ℤ` is projective over `S`.
Source: Grothendieck, EGA I, §9.7.5; EGA II, §5.5.5 (base change of projective morphisms). -/
theorem f5_grassmannianOver_projective (k n : ℕ) (S : Scheme.{0})
    (s : S ⟶ Spec (CommRingCat.of ℤ)) :
    IsProjective (f5_grassmannianOver k n S s).hom :=
  f5_grassmannianOver_projective_aux k n S s

/-- The F4 analytification of the complex Grassmannian. -/
example (k n : ℕ) :
    Analytic.an_ReducedSpace
      (ComplexPoint (f5_grassmannianOver k n (Spec ↧ℂ) f5_complexStructure)) :=
  haveI := f5_grassmannianOver_projective k n (Spec ↧ℂ) f5_complexStructure
  Analytic.f4_analytification _

/-- The complex points of the complex Grassmannian, which form the underlying set of its F4
analytification, are the rank-`k` quotients of `ℂⁿ` in Mathlib's quotient convention. Under
this correspondence a point lies in the complex Plücker chart of index `I` exactly when the
images of the coordinate vectors `eᵢ`, `i ∈ I`, span its quotient.
Source: Griffiths--Harris, *Principles of Algebraic Geometry*, Ch. 1, §5; EGA I, §9.7.3. -/
theorem f5_grassmannian_complex_points (k n : ℕ) :
    ∃ e : ComplexPoint (f5_grassmannianOver k n (Spec ↧ℂ) f5_complexStructure) ≃
        Module.Grassmannian ℂ (Fin n → ℂ) k,
      ∀ (I : f5_PluckerIndex k n) z, z ∈ Point.overOpen (f5_complexChart k n I) ↔
        Submodule.span ℂ ((e z : Submodule ℂ (Fin n → ℂ)).mkQ ''
          ((fun i => Pi.single i 1) '' (I.1 : Set (Fin n)))) = ⊤ :=
  f5_grassmannian_complex_points_aux k n

example (k n : ℕ) :
    Nonempty (ComplexPoint (f5_grassmannianOver k n (Spec ↧ℂ) f5_complexStructure) ≃
      Module.Grassmannian ℂ (Fin n → ℂ) k) :=
  ⟨(f5_grassmannian_complex_points k n).choose⟩

/-- The Grassmannian of rank-zero quotients is a point over `Spec ℤ`.
Source: Grothendieck, EGA I, §9.7.3 (the case `k = 0`). -/
theorem f5_grassmannian_rank_zero (n : ℕ) :
    Nonempty (f5_grassmannian 0 n ≅ Over.mk (𝟙 (Spec (CommRingCat.of ℤ)))) :=
  f5_grassmannian_rank_zero_aux n

example : Nonempty ((f5_grassmannian 0 3).left ≅ Spec (CommRingCat.of ℤ)) :=
  ⟨(Over.forget _).mapIso (f5_grassmannian_rank_zero 3).some⟩

/-- The Grassmannian of rank-`n` quotients of `ℤⁿ` is a point over `Spec ℤ`.
Source: Grothendieck, EGA I, §9.7.3 (the case `k = n`). -/
theorem f5_grassmannian_full_rank (n : ℕ) :
    Nonempty (f5_grassmannian n n ≅ Over.mk (𝟙 (Spec (CommRingCat.of ℤ)))) :=
  f5_grassmannian_full_rank_aux n

example : Nonempty ((f5_grassmannian 2 2).left ≅ Spec (CommRingCat.of ℤ)) :=
  ⟨(Over.forget _).mapIso (f5_grassmannian_full_rank 2).some⟩

/-- If `k > n`, the Grassmannian of rank-`k` quotients of `ℤⁿ` is empty.
Source: Stacks Project, Tag 089R (a rank-`k` quotient of an `n`-generated module has `k ≤ n`
over a nonzero ring). -/
theorem f5_grassmannian_isEmpty (k n : ℕ) (hnk : n < k) :
    IsEmpty (f5_grassmannian k n).left :=
  f5_grassmannian_isEmpty_aux k n hnk

example : IsEmpty (f5_grassmannian 3 2).left := f5_grassmannian_isEmpty 3 2 (by omega)

/-- For rank-one quotients of `ℤ²`, the Plücker morphism is an isomorphism onto the projective
line on the two Plücker indices.
Source: Grothendieck, EGA I, §9.8.2. -/
theorem f5_grassmannian_one_two_plucker :
    IsIso (f5_plucker 1 2) :=
  f5_grassmannian_one_two_plucker_aux

example : Nonempty ((f5_grassmannian 1 2).left ≅
    ProjectiveSpace (f5_PluckerIndex 1 2) (Spec (CommRingCat.of ℤ))) :=
  haveI := f5_grassmannian_one_two_plucker
  ⟨asIso (f5_plucker 1 2)⟩

end HodgeLean.Foundations.Algebraic
