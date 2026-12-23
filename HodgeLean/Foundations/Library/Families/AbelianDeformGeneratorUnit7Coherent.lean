module

public import HodgeLean.Foundations.Library.Families.AbelianDeformCohomologyCoordinates
public import HodgeLean.Foundations.Library.Families.AbelianDeformCohomologyCoordinatesProofs
public import HodgeLean.Foundations.Library.Families.AbelianDeformCohomologyVanishing
public import HodgeLean.Foundations.Library.Families.AbelianDeformCohomologyVanishingDefs
public import HodgeLean.Foundations.Library.Families.AbelianDeformCohomologyCechSupport
public import HodgeLean.Foundations.Library.Families.AbelianDeformCohomology

/-! # Degree-one pullback operators of endomorphisms

For an endomorphism `f` of a separated scheme over a field and an ordered affine cover `K`,
the degree-one pullback operator on `H¹` of `K` is read through any chart pullback of `f`
onto a cover `J` together with any refinement of `K` onto `J`. It exists, is unique, and
is the identity for `𝟙`, contravariant for composition and additive for the pointwise group
law of a smooth proper geometrically integral commutative group.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory
open CategoryTheory.CartesianMonoidalCategory (fst snd lift toUnit)
open scoped MonoidalCategory CategoryTheory.MonObj

namespace HodgeLean.Foundations.Library.Families.AbelianDeformGeneratorUnit7Coherent

open AbelianDeformCohomology

universe u

variable {k : Type u} [Field k]

local notation "B" => Spec (CommRingCat.of k)
local notation "H[" A ";" K ";" n "]" =>
  HomologicalComplex.homology (C := ModuleCat k) (structureCech A K) n

/-- A linear operator on degree-one cohomology of `K` agrees with the pullback along `f`
after every refinement of `K` onto a cover carrying a chart pullback of `f`.
Source: The Stacks Project (2026), §20.15, Lemma 20.15.1, Tag 01FD (checked against
source; Čech pullback and the refinement discussion). -/
def IsPullbackOperator {X : Over B} (K : X.left.OrderedAffineCover) (f : X ⟶ X)
    (T : H[X; K; 1] →ₗ[k] H[X; K; 1]) : Prop :=
  ∀ (J : X.left.OrderedAffineCover) (P : CechPullback f K J) (Q : CechPullback (𝟙 X) K J)
    (w : H[X; K; 1]), P.onH 1 w = Q.onH 1 (T w)

/-- A cover of the source refining a given cover there and the preimage of a target cover.
Source: `exists_orderedAffineCover_subordinate` and `cechPullbackOfCharts`
(`AbelianDeformCohomologyCechSupport`, `AbelianDeformCohomologyVanishingDefs`). -/
private theorem exists_pullback_refinement {X Y : Over B} (f : Y ⟶ X)
    (K : X.left.OrderedAffineCover) (L : Y.left.OrderedAffineCover) :
    ∃ J : Y.left.OrderedAffineCover,
      Nonempty (CechPullback f K J) ∧ Nonempty (CechPullback (𝟙 Y) L J) := by
  obtain ⟨J, hJ⟩ := exists_orderedAffineCover_subordinate L
    (fun p : L.ι × K.ι => L.U p.1 ⊓ f.left ⁻¹ᵁ K.U p.2) (by
      intro x
      obtain ⟨i, hi⟩ := orderedAffineCover_chart_at L x
      obtain ⟨i', hi'⟩ := orderedAffineCover_chart_at K (f.left x)
      exact ⟨(i, i'), TopologicalSpace.Opens.mem_inf.mpr ⟨hi, hi'⟩⟩)
  choose c hc using hJ
  exact ⟨J, ⟨cechPullbackOfCharts f K J (fun j => (c j).2) fun j => (hc j).trans inf_le_right⟩,
    ⟨cechPullbackOfCharts (𝟙 Y) L J (fun j => (c j).1) fun j => (hc j).trans inf_le_left⟩⟩

/-- Chart pullbacks compose: two composable chart pullbacks give one along any morphism
equal to the composite.
Source: `cechPullbackOfCharts` (`AbelianDeformCohomologyVanishingDefs`). -/
theorem nonempty_cechPullback_comp {X Y Z : Over B} {f : Y ⟶ X} {g : Z ⟶ Y}
    {K : X.left.OrderedAffineCover} {L : Y.left.OrderedAffineCover}
    {M : Z.left.OrderedAffineCover} (F : CechPullback f K L) (G : CechPullback g L M)
    (h : Z ⟶ X) (hh : h = g ≫ f) : Nonempty (CechPullback h K M) := by
  subst hh
  exact ⟨cechPullbackOfCharts (g ≫ f) K M (F.chart ∘ G.chart) fun i =>
    (G.mapsTo i).trans fun _ hz => F.mapsTo (G.chart i) hz⟩

/-- On a separated scheme the refinement map in degree one is injective.
Source: `structureCech_affineRefinement_bijective` (`AbelianDeformCohomologyCoordinates`). -/
private theorem refinement_injective (X : Over B) [IsSeparated X.hom]
    {K L : X.left.OrderedAffineCover} (R : CechPullback (𝟙 X) K L) :
    Function.Injective (R.onH 1) :=
  (structureCech_affineRefinement_bijective X R 1 one_pos).1

/-- Every endomorphism of a separated scheme has a degree-one pullback operator.
Source: `structureCech_affineRefinement_bijective`, `structureCech_pullback_chartIndependent`
and `cechPullback_onH_comp` (`AbelianDeformCohomologyCoordinates`). -/
theorem exists_isPullbackOperator {X : Over B} [IsSeparated X.hom]
    (K : X.left.OrderedAffineCover) (f : X ⟶ X) :
    ∃ T : H[X; K; 1] →ₗ[k] H[X; K; 1], IsPullbackOperator K f T := by
  obtain ⟨J₁, ⟨P₁⟩, ⟨Q₁⟩⟩ := exists_pullback_refinement f K K
  let e := LinearEquiv.ofBijective (Q₁.onH 1)
    (structureCech_affineRefinement_bijective X Q₁ 1 one_pos)
  refine ⟨e.symm.toLinearMap ∘ₗ P₁.onH 1, fun J P Q w => ?_⟩
  obtain ⟨J₂, ⟨R₁⟩, ⟨R⟩⟩ := exists_pullback_refinement (𝟙 X) J₁ J
  obtain ⟨S⟩ := nonempty_cechPullback_comp P R f (Category.id_comp f).symm
  obtain ⟨S'⟩ := nonempty_cechPullback_comp Q R (𝟙 X ≫ 𝟙 X) rfl
  apply refinement_injective X R
  have hQ₁ : Q₁.onH 1 ((e.symm.toLinearMap ∘ₗ P₁.onH 1) w) = P₁.onH 1 w :=
    e.apply_symm_apply (P₁.onH 1 w)
  rw [← cechPullback_onH_comp P R S (Category.id_comp f).symm,
    ← cechPullback_onH_comp Q R S' rfl,
    cechPullback_onH_comp P₁ R₁ S (Category.id_comp f).symm, ← hQ₁,
    ← cechPullback_onH_comp Q₁ R₁ S' rfl]

/-- The degree-one pullback operator is unique.
Source: `structureCech_affineRefinement_bijective` (`AbelianDeformCohomologyCoordinates`). -/
theorem IsPullbackOperator.unique {X : Over B} [IsSeparated X.hom]
    {K : X.left.OrderedAffineCover} {f : X ⟶ X} {T T' : H[X; K; 1] →ₗ[k] H[X; K; 1]}
    (hT : IsPullbackOperator K f T) (hT' : IsPullbackOperator K f T') : T = T' := by
  obtain ⟨J, ⟨P⟩, ⟨Q⟩⟩ := exists_pullback_refinement f K K
  ext w
  exact refinement_injective X Q ((hT J P Q w).symm.trans (hT' J P Q w))

/-- The identity has the identity pullback operator.
Source: `structureCech_pullback_chartIndependent` (`AbelianDeformCohomologyCoordinates`). -/
theorem isPullbackOperator_id {X : Over B} (K : X.left.OrderedAffineCover) :
    IsPullbackOperator K (𝟙 X) LinearMap.id := fun J P Q w =>
  LinearMap.congr_fun (structureCech_pullback_chartIndependent P Q 1) w

/-- Pullback operators are contravariant: `f ≫ g` pulls back by `T_f ∘ T_g`.
Source: `cechPullback_onH_comp` (`AbelianDeformCohomologyCoordinates`). -/
theorem IsPullbackOperator.comp {X : Over B} [IsSeparated X.hom]
    {K : X.left.OrderedAffineCover} {f g : X ⟶ X} {Tf Tg : H[X; K; 1] →ₗ[k] H[X; K; 1]}
    (hf : IsPullbackOperator K f Tf) (hg : IsPullbackOperator K g Tg) :
    IsPullbackOperator K (f ≫ g) (Tf ∘ₗ Tg) := fun J P Q w => by
  obtain ⟨J₁, ⟨P₁⟩, ⟨Q₁⟩⟩ := exists_pullback_refinement g K K
  obtain ⟨J₂, ⟨P₂⟩, ⟨R⟩⟩ := exists_pullback_refinement f J₁ J
  obtain ⟨S⟩ := nonempty_cechPullback_comp P R (f ≫ g) (Category.id_comp _).symm
  obtain ⟨U⟩ := nonempty_cechPullback_comp Q₁ P₂ f (Category.comp_id f).symm
  obtain ⟨Q₂⟩ := nonempty_cechPullback_comp Q R (𝟙 X) (Category.id_comp _).symm
  apply refinement_injective X R
  rw [← cechPullback_onH_comp P R S (Category.id_comp _).symm,
    cechPullback_onH_comp P₁ P₂ S rfl, hg J₁ P₁ Q₁ w,
    ← cechPullback_onH_comp Q₁ P₂ U (Category.comp_id f).symm, hf J₂ U Q₂ (Tg w),
    cechPullback_onH_comp Q R Q₂ (Category.id_comp _).symm, LinearMap.comp_apply]

/-- On a smooth proper geometrically integral commutative group over a field of
characteristic zero, the pointwise product pulls back by the sum of the operators.
Source: Conrad, *Abelian Varieties* (2015), §5.1, proof of Proposition 5.1.1 (checked
against source), through `abelian_Cech_addition_degreeOne` and `abelian_Cech_kunneth`. -/
theorem IsPullbackOperator.mul [CharZero k] {X : Over B} [GrpObj X] [IsCommMonObj X]
    [Smooth X.hom] [IsProper X.hom] [GeometricallyIntegral X.hom]
    {K : X.left.OrderedAffineCover} {f g : X ⟶ X} {Tf Tg : H[X; K; 1] →ₗ[k] H[X; K; 1]}
    (hf : IsPullbackOperator K f Tf) (hg : IsPullbackOperator K g Tg) :
    IsPullbackOperator K (f * g) (Tf + Tg) := fun J P Q w => by
  obtain ⟨Pk, h₁, h₂, h₃⟩ := exists_kunneth_addition_cover X K
  obtain ⟨D⟩ := abelian_Cech_kunneth X K Pk h₁ h₂
  choose c hc using h₃
  let m : CechPullback μ[X] K Pk := cechPullbackOfCharts μ[X] K Pk c hc
  obtain ⟨J₁, ⟨Lf⟩, ⟨R⟩⟩ := exists_pullback_refinement (lift f g) Pk J
  obtain ⟨S⟩ := nonempty_cechPullback_comp m Lf (f * g) rfl
  obtain ⟨Uf⟩ := nonempty_cechPullback_comp D.first Lf f (CartesianMonoidalCategory.lift_fst f g).symm
  obtain ⟨Ug⟩ := nonempty_cechPullback_comp D.second Lf g (CartesianMonoidalCategory.lift_snd f g).symm
  obtain ⟨Q₂⟩ := nonempty_cechPullback_comp Q R (𝟙 X) (Category.id_comp _).symm
  apply refinement_injective X R
  rw [← cechPullback_onH_comp P R S (Category.id_comp _).symm,
    cechPullback_onH_comp m Lf S rfl, abelian_Cech_addition_degreeOne X D m w, map_add,
    ← cechPullback_onH_comp D.first Lf Uf (CartesianMonoidalCategory.lift_fst f g).symm,
    ← cechPullback_onH_comp D.second Lf Ug (CartesianMonoidalCategory.lift_snd f g).symm,
    hf J₁ Uf Q₂ w, hg J₁ Ug Q₂ w, ← map_add,
    cechPullback_onH_comp Q R Q₂ (Category.id_comp _).symm, LinearMap.add_apply]

#print axioms exists_pullback_refinement
#print axioms nonempty_cechPullback_comp
#print axioms refinement_injective
#print axioms exists_isPullbackOperator
#print axioms IsPullbackOperator.unique
#print axioms isPullbackOperator_id
#print axioms IsPullbackOperator.comp
#print axioms IsPullbackOperator.mul

end HodgeLean.Foundations.Library.Families.AbelianDeformGeneratorUnit7Coherent
