module

public import HodgeLean.Foundations.Program.RelativeAbelianSchemeAPIProofs

@[expose] public section

/-! # relative abelian schemes: fibres, base change and the group law

Each theorem is the matching `_aux` theorem of `RelativeAbelianSchemeAPIProofs.lean`.
The objects are constructed in `RelativeAbelianSchemeAPIDefs.lean`: `b1_baseChange A g` is the
pullback `A ×_S T` with the image of the group law under the braided functor `Over.pullback g`;
`b1_fiber A s` is the base change along `Spec κ(s) ⟶ S` (Mathlib's `Scheme.Hom.fiber`);
`b1_complexFiber A σ` is the base change along a complex point `σ` of an `S` over `Spec ℂ`.

**Claimed.** Fibres over field points are integral (from geometric integrality); the unit,
multiplication and inverse of a base change are the base changes of those of `A`, read through
the projection to `A`; base change is transitive and commutes with taking fibres, through
isomorphisms of group objects that respect the projection to `A`; complex points of the fibre
over `σ` are the sections of `A` over `σ`, multiplicatively; projectivity (the repository's
`IsProjective`, an explicit closed immersion into `ℙ^d`) is stable under base change. The
smoothness, properness and commutativity of fibres and base changes are constructed in the
definitions file, not claimed here.

**Not claimed.** No relative polarization: Mathlib at this pin has no tensor product of
`O_X`-modules, invertible sheaves, Picard group, twisting sheaf `O(1)` or ampleness, so a relatively
ample class cannot be written down. No dual abelian scheme, no isogeny, no analytic statement about
the family.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace HodgeLean.Foundations.Program

universe u

variable {S T U : Scheme.{u}}

/-- **Base change to a field is integral.** For a field `K` and `y : Spec K ⟶ S`, the base
change `A ×_S Spec K` is an integral scheme.
Source: Mumford, *Geometric Invariant Theory*, Def. 6.1; Mathlib `GeometricallyIntegral`,
`geometrically`. -/
theorem b1_baseChange_isIntegral_of_field {K : Type u} [Field K]
    (A : RelativeAbelianScheme S) (y : Spec (.of K) ⟶ S) :
    IsIntegral (b1_baseChange A y).total.left :=
  b1_baseChange_isIntegral_of_field_aux A y

example {K : Type u} [Field K] (A : RelativeAbelianScheme S) (y : Spec (.of K) ⟶ S) :
    IsIntegral (b1_baseChange A y).total.left :=
  b1_baseChange_isIntegral_of_field A y

/-- **Fibres are integral.** The scheme-theoretic fibre `A_s` over `Spec κ(s)` is integral.
Source: Mumford, *Geometric Invariant Theory*, Def. 6.1; Mathlib `Scheme.Hom.fiber`. -/
theorem b1_fiber_isIntegral (A : RelativeAbelianScheme S) (s : S) :
    IsIntegral (b1_fiber A s).total.left :=
  b1_fiber_isIntegral_aux A s

example (A : RelativeAbelianScheme S) (s : S) : IsIntegral (A.total.hom.fiber s) :=
  b1_fiber_isIntegral A s

/-- **The unit is base changed.** The unit section of `A ×_S T`, followed by the projection to
`A`, is `g` followed by the unit section of `A`.
Source: Mumford, *Geometric Invariant Theory*, §6.1; Mathlib `Over.ε_pullback_left`. -/
theorem b1_baseChange_one_fst (A : RelativeAbelianScheme S) (g : T ⟶ S) :
    η[(b1_baseChange A g).total].left ≫ pullback.fst A.total.hom g = g ≫ η[A.total].left :=
  b1_baseChange_one_fst_aux A g

example (A : RelativeAbelianScheme S) (s : S) :
    η[(b1_fiber A s).total].left ≫ A.total.hom.fiberι s =
      S.fromSpecResidueField s ≫ η[A.total].left :=
  b1_baseChange_one_fst A _

/-- **The multiplication is base changed.** The multiplication of `A ×_S T`, followed by the
projection to `A`, is the projection of `(A ×_S T) ×_T (A ×_S T)` to `A ×_S A` followed by the
multiplication of `A`.
Source: Mumford, *Geometric Invariant Theory*, §6.1; Mathlib `Over.μ_pullback_left_fst_fst`. -/
theorem b1_baseChange_mul_fst (A : RelativeAbelianScheme S) (g : T ⟶ S) :
    μ[(b1_baseChange A g).total].left ≫ pullback.fst A.total.hom g =
      pullback.map (pullback.snd A.total.hom g) (pullback.snd A.total.hom g)
          A.total.hom A.total.hom (pullback.fst A.total.hom g) (pullback.fst A.total.hom g) g
          pullback.condition.symm pullback.condition.symm ≫ μ[A.total].left :=
  b1_baseChange_mul_fst_aux A g

example (A : RelativeAbelianScheme S) (g : T ⟶ S) :
    μ[(b1_baseChange A g).total].left ≫ pullback.fst A.total.hom g =
      pullback.map (pullback.snd A.total.hom g) (pullback.snd A.total.hom g)
          A.total.hom A.total.hom (pullback.fst A.total.hom g) (pullback.fst A.total.hom g) g
          pullback.condition.symm pullback.condition.symm ≫ μ[A.total].left :=
  b1_baseChange_mul_fst A g

/-- **The inverse is base changed.** The inverse of `A ×_S T`, followed by the projection to
`A`, is the projection followed by the inverse of `A`.
Source: Mumford, *Geometric Invariant Theory*, §6.1; Mathlib `Functor.obj.ι_def`. -/
theorem b1_baseChange_inv_fst (A : RelativeAbelianScheme S) (g : T ⟶ S) :
    ι[(b1_baseChange A g).total].left ≫ pullback.fst A.total.hom g =
      pullback.fst A.total.hom g ≫ ι[A.total].left :=
  b1_baseChange_inv_fst_aux A g

example (A : RelativeAbelianScheme S) (s : S) :
    ι[(b1_fiber A s).total].left ≫ A.total.hom.fiberι s =
      A.total.hom.fiberι s ≫ ι[A.total].left :=
  b1_baseChange_inv_fst A _

/-- **Base change is transitive.** For `h : U ⟶ T` and `g : T ⟶ S`, the iterated base change is
isomorphic to the base change along `h ≫ g` by an isomorphism of group objects that respects
the projections to `A`.
Source: Hartshorne, *Algebraic Geometry*, II.3.3 (pasting of fibre products); Mathlib
`Over.pullbackComp`. -/
theorem b1_baseChange_comp_iso (A : RelativeAbelianScheme S) (g : T ⟶ S) (h : U ⟶ T) :
    ∃ e : (b1_baseChange (b1_baseChange A g) h).total ≅ (b1_baseChange A (h ≫ g)).total,
      IsMonHom e.hom ∧
        e.hom.left ≫ pullback.fst A.total.hom (h ≫ g) =
          pullback.fst (pullback.snd A.total.hom g) h ≫ pullback.fst A.total.hom g :=
  b1_baseChange_comp_iso_aux A g h

/-- The complex fibre at the complex point of a closed point `s` is the base change of the
fibre `A_s` along `Spec ℂ ≅ Spec κ(s)`, as group objects. -/
example (S : Over (Spec ↧ℂ)) [LocallyOfFiniteType S.hom] (A : RelativeAbelianScheme S.left)
    (s : S.left) (hs : IsClosed {s}) :
    ∃ e : (b1_baseChange (b1_fiber A s) (Spec.map (residueFieldIsoBase S.hom s hs).hom)).total ≅
        (b1_complexFiber A (b1_closedPoint S s hs)).total, IsMonHom e.hom := by
  obtain ⟨e, he, -⟩ := b1_baseChange_comp_iso A (S.left.fromSpecResidueField s)
    (Spec.map (residueFieldIsoBase S.hom s hs).hom)
  exact ⟨e, he⟩

/-- **Fibres of a base change.** For `g : T ⟶ S` and `t : T`, the fibre of `A ×_S T` at `t` is
isomorphic, as a group object over `Spec κ(t)`, to the base change of the fibre `A_{g t}` along
`Spec κ(t) ⟶ Spec κ(g t)`, by an isomorphism that respects the projections to `A`.
Source: Hartshorne, *Algebraic Geometry*, II.3.3 and Ex. II.3.10; Mathlib
`isPullback_fiberToSpecResidueField_of_isPullback`. -/
theorem b1_fiber_baseChange_iso (A : RelativeAbelianScheme S) (g : T ⟶ S) (t : T) :
    ∃ e : (b1_fiber (b1_baseChange A g) t).total ≅
        (b1_baseChange (b1_fiber A (g t)) (Spec.map (g.residueFieldMap t))).total,
      IsMonHom e.hom ∧
        e.hom.left ≫ pullback.fst (A.total.hom.fiberToSpecResidueField (g t))
            (Spec.map (g.residueFieldMap t)) ≫ A.total.hom.fiberι (g t) =
          pullback.fst (pullback.snd A.total.hom g) (T.fromSpecResidueField t) ≫
            pullback.fst A.total.hom g :=
  b1_fiber_baseChange_iso_aux A g t

example (A : RelativeAbelianScheme S) (g : T ⟶ S) (t : T) :
    Nonempty ((b1_fiber (b1_baseChange A g) t).total ≅
      (b1_baseChange (b1_fiber A (g t)) (Spec.map (g.residueFieldMap t))).total) :=
  let ⟨e, _⟩ := b1_fiber_baseChange_iso A g t; ⟨e⟩

/-- **Complex points of the complex fibre are sections over `σ`.** The point map is bijective.
Source: Hartshorne, *Algebraic Geometry*, II.3.3 (universal property of the fibre product). -/
theorem b1_complexFiberPointMap_bijective {S : Over (Spec ↧ℂ)}
    (A : RelativeAbelianScheme S.left) (σ : ComplexPoint S) :
    Function.Bijective (b1_complexFiberPointMap A σ) :=
  b1_complexFiberPointMap_bijective_aux A σ

example {S : Over (Spec ↧ℂ)} (A : RelativeAbelianScheme S.left) (σ : ComplexPoint S) :
    Function.Injective (b1_complexFiberPointMap A σ) :=
  (b1_complexFiberPointMap_bijective A σ).1

/-- **The point map is multiplicative.** The group law on complex points of the fibre (from its
base-changed group object) goes to the group law on `S`-sections `Spec ℂ ⟶ A` over `σ` (from the
group object `A` over `S`).
Source: Mumford, *Abelian Varieties*, §4 (group law on points); Mathlib `Hom.group`. -/
theorem b1_complexFiberPointMap_mul {S : Over (Spec ↧ℂ)}
    (A : RelativeAbelianScheme S.left) (σ : ComplexPoint S)
    (P Q : ComplexPoint (b1_complexFiber A σ).total) :
    b1_complexFiberPointMap A σ (P * Q) =
      b1_complexFiberPointMap A σ P * b1_complexFiberPointMap A σ Q :=
  b1_complexFiberPointMap_mul_aux A σ P Q

example {S : Over (Spec ↧ℂ)} (A : RelativeAbelianScheme S.left) (σ : ComplexPoint S)
    (P Q : ComplexPoint (b1_complexFiber A σ).total) :
    b1_complexFiberPointMap A σ (P * Q) =
      b1_complexFiberPointMap A σ P * b1_complexFiberPointMap A σ Q :=
  b1_complexFiberPointMap_mul A σ P Q

/-- **The complex points of the fibre over `σ`, as a commutative group.** The group
`ComplexPoint (b1_complexFiber A σ).total` (commutative, from the base-changed commutative group
object) is isomorphic to the group of `S`-sections of `A` over `σ`, through the point map.
Source: Mumford, *Abelian Varieties*, §4; Hartshorne, *Algebraic Geometry*, II.3.3. -/
def b1_fiber_complexPoints_group {S : Over (Spec ↧ℂ)} (A : RelativeAbelianScheme S.left)
    (σ : ComplexPoint S) :
    ComplexPoint (b1_complexFiber A σ).total ≃* (Over.mk σ.left ⟶ A.total) :=
  MulEquiv.ofBijective
    ({ toFun := b1_complexFiberPointMap A σ, map_mul' := b1_complexFiberPointMap_mul A σ } :
      ComplexPoint (b1_complexFiber A σ).total →ₙ* (Over.mk σ.left ⟶ A.total))
    (b1_complexFiberPointMap_bijective A σ)

example {S : Over (Spec ↧ℂ)} (A : RelativeAbelianScheme S.left) (σ : ComplexPoint S)
    (P : ComplexPoint (b1_complexFiber A σ).total) :
    b1_fiber_complexPoints_group A σ P = b1_complexFiberPointMap A σ P := rfl

example {S : Over (Spec ↧ℂ)} (A : RelativeAbelianScheme S.left) (σ : ComplexPoint S) :
    CommGroup (ComplexPoint (b1_complexFiber A σ).total) := inferInstance

/-- **Projectivity is stable under base change.** If `A ⟶ S` has a closed immersion into some
`ℙ^d_S` over `S`, then `A ×_S T ⟶ T` has one into `ℙ^d_T` over `T`. The hypothesis `hA` is the
projectivity of the family; it is not a property of every relative abelian scheme.
Source: Hartshorne, *Algebraic Geometry*, II.4.8(c) and II.4.9; upstream `IsProjective`,
`ProjectiveSpace` at `2ead713`. -/
theorem b1_baseChange_isProjective (A : RelativeAbelianScheme S) (g : T ⟶ S)
    (hA : IsProjective A.total.hom) : IsProjective (b1_baseChange A g).total.hom :=
  b1_baseChange_isProjective_aux A g hA

/-- The adapter: over a complex point of a projective family, the fibre is a repository variety
`Over (Spec ℂ)` with `GrpObj` and `IsCommMonObj` (constructed), and `IsIntegral`, `Smooth` and
`IsProjective`, so the repository's complex-point results apply (here: compactness and the
topological group structure of the analytic points). -/
example {S : Over (Spec ↧ℂ)} (A : RelativeAbelianScheme S.left) (σ : ComplexPoint S)
    (hA : IsProjective A.total.hom) :
    IsIntegral (b1_complexFiber A σ).total.left ∧ Smooth (b1_complexFiber A σ).total.hom ∧
      IsProjective (b1_complexFiber A σ).total.hom ∧
      CompactSpace (ComplexPoint (b1_complexFiber A σ).total) ∧
      IsTopologicalGroup (ComplexPoint (b1_complexFiber A σ).total) := by
  have : IsProjective (b1_complexFiber A σ).total.hom := b1_baseChange_isProjective A σ.left hA
  exact ⟨b1_baseChange_isIntegral_of_field A σ.left, inferInstance, this, inferInstance,
    inferInstance⟩

example {S : Over (Spec ↧ℂ)} (A : RelativeAbelianScheme S.left) (σ : ComplexPoint S) :
    GrpObj (b1_complexFiber A σ).total := inferInstance

end HodgeLean.Foundations.Program
