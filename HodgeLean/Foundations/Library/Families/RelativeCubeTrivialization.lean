module

public import HodgeLean.Foundations.Library.Families.RelativeCubeTrivializationDefs
import HodgeLean.Foundations.Library.Families.RelativeCubeTrivializationProofs

/-! # Trivialization of relative cube lines

Implications from axis and geometric triviality, finite-presentation descent,
and agreement at the identity section. -/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
open HodgeLean.Foundations.Program
open scoped CategoryTheory.MonObj

universe u

namespace HodgeLean.Foundations.Library.Families.RelativeAbelianPolarization

/-- An invertible line trivial on the three axes and on a nilpotent base quotient
is trivial on the entire cube.
Source: Stacks Project (2026), §37.4, Lemma 37.4.1 (Tag 0C6R), and Lan (2021),
Proposition 3.2.3.1 (checked against source). -/
public theorem cubeLine_trivial_of_nilpotent_reduction {R : Type u} [CommRing R] (A : RelativeAbelianScheme (Spec (CommRingCat.of R)))
    (D : ((A.total ⨯ A.total) ⨯ A.total).left.Modules)
    (hD : D.IsInvertible) (haxes : CubeAxesTrivial A D)
    (I : Ideal R) (hI : IsNilpotent I)
    (hred : let U := (A.total ⨯ A.total) ⨯ A.total
      let j := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))
      Nonempty ((Scheme.Modules.pullback (pullback.fst U.hom j)).obj D ≅ 𝟙_ _)) :
    Nonempty (D ≅ 𝟙_ _) :=
  cubeLine_trivial_of_nilpotent_reduction_aux A D hD haxes I hI hred

#print axioms cubeLine_trivial_of_nilpotent_reduction

/-- Geometric triviality and a trivialization on an identity axis give a trivialization
over the reduced Noetherian base.
Source: Stacks Project (2026), §30.22 (Tag 07VJ), and Lan (2021),
Proposition 3.2.3.1 (checked against source). -/
public theorem cubeLine_trivial_on_noetherian_reduction {R : Type u} [CommRing R] [IsNoetherianRing R]
    (A : RelativeAbelianScheme (Spec (CommRingCat.of R)))
    (D : ((A.total ⨯ A.total) ⨯ A.total).left.Modules)
    (hD : D.IsInvertible)
    (haxis : letI := A.group
      let i : A.total ⟶ (A.total ⨯ A.total) ⨯ A.total :=
        prod.lift (prod.lift (𝟙 A.total) 1) 1
      Nonempty ((Scheme.Modules.pullback i.left).obj D ≅ 𝟙_ _))
    (hgeom : ∀ (k : Type u) [Field k] [IsAlgClosed k]
      (s : Spec (CommRingCat.of k) ⟶ Spec (CommRingCat.of R)),
      let U := (A.total ⨯ A.total) ⨯ A.total
      Nonempty ((Scheme.Modules.pullback (pullback.fst U.hom s)).obj D ≅ 𝟙_ _)) :
    let U := (A.total ⨯ A.total) ⨯ A.total
    let j := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (nilradical R)))
    Nonempty ((Scheme.Modules.pullback (pullback.fst U.hom j)).obj D ≅ 𝟙_ _) :=
  cubeLine_trivial_on_noetherian_reduction_aux A D hD haxis hgeom

#print axioms cubeLine_trivial_on_noetherian_reduction

/-- Both cube tensors on an affine open of the base come by pullback from the same
abelian scheme and line over a Noetherian ring.
Source: Lan (2021), §1.3, Remark 1.3.1.2, Theorem 1.3.1.3 and
Proposition 3.2.3.1 (checked against source). -/
public theorem exists_noetherian_cube_model_on_affine {S : Scheme.{u}} (A : RelativeAbelianScheme S) {L : A.total.left.Modules}
    (hL : L.IsInvertible) (V : S.Opens) (hV : IsAffineOpen V) :
    letI := A.group
    let U := (A.total ⨯ A.total) ⨯ A.total
    let x : U ⟶ A.total := prod.fst ≫ prod.fst
    let y : U ⟶ A.total := prod.fst ≫ prod.snd
    let z : U ⟶ A.total := prod.snd
    let F := Scheme.Modules.pullback (U.hom ⁻¹ᵁ V).ι
    ∃ (R₀ : Type u) (_ : CommRing R₀) (_ : IsNoetherianRing R₀)
      (σ : V.toScheme ⟶ Spec (CommRingCat.of R₀))
      (A₀ : RelativeAbelianScheme (Spec (CommRingCat.of R₀)))
      (L₀ : A₀.total.left.Modules) (_ : L₀.IsInvertible),
      letI := A₀.group
      let U₀ := (A₀.total ⨯ A₀.total) ⨯ A₀.total
      let x₀ : U₀ ⟶ A₀.total := prod.fst ≫ prod.fst
      let y₀ : U₀ ⟶ A₀.total := prod.fst ≫ prod.snd
      let z₀ : U₀ ⟶ A₀.total := prod.snd
      ∃ p : (U.hom ⁻¹ᵁ V).toScheme ⟶ U₀.left,
        IsPullback p (U.hom ∣_ V) U₀.hom σ ∧
        Nonempty (F.obj (cubeTensor L ((x * y) * z) x y z) ≅
          (Scheme.Modules.pullback p).obj (cubeTensor L₀ ((x₀ * y₀) * z₀) x₀ y₀ z₀)) ∧
        Nonempty (F.obj (cubeTensor L (x * y) (x * z) (y * z) 1) ≅
          (Scheme.Modules.pullback p).obj (cubeTensor L₀ (x₀ * y₀) (x₀ * z₀) (y₀ * z₀) 1)) :=
  exists_noetherian_cube_model_on_affine_aux A hL V hV

#print axioms exists_noetherian_cube_model_on_affine

/-- Base-local isomorphisms of cube lines glue when the two lines agree along
the identity section.
Source: Lan (2021), §3.2, Proposition 3.2.3.1, and Theorem 1.3.1.3 (checked against source). -/
public theorem cubeLines_iso_of_locallyIsoOver {S : Scheme.{u}} (A : RelativeAbelianScheme S)
    (M N : ((A.total ⨯ A.total) ⨯ A.total).left.Modules)
    (hM : M.IsInvertible) (hN : N.IsInvertible)
    (hrig : letI := A.group
      let T := Over.mk (𝟙 S)
      let e : T ⟶ (A.total ⨯ A.total) ⨯ A.total := prod.lift (prod.lift 1 1) 1
      Nonempty ((Scheme.Modules.pullback e.left).obj M ≅ (Scheme.Modules.pullback e.left).obj N))
    (hloc : Scheme.Modules.LocallyIsoOver ((A.total ⨯ A.total) ⨯ A.total).hom M N) :
    Nonempty (M ≅ N) :=
  cubeLines_iso_of_locallyIsoOver_aux A M N hM hN hrig hloc

#print axioms cubeLines_iso_of_locallyIsoOver

end HodgeLean.Foundations.Library.Families.RelativeAbelianPolarization
