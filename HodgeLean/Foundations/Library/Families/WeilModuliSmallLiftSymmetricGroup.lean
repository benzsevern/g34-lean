module

public import HodgeLean.Ported.FLT.Definitions.Def_AlgebraicGeometry_PolarisedAbelianScheme
public import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_isHomeomorph_of_isPullback_of_surjective_of_isNilpotent_ker
public import HodgeLean.Ported.FLT.Theorems.Thm_GoodReductionJacobian_RelativeGroupLaw_exists_isCommutative_comp_eq_mul_of_smallExtension

/-! # The abelian group law on a specified Weil small lift -/

@[expose] public section

open AlgebraicGeometry CategoryTheory GoodReductionJacobian NeronModelInfra

namespace HodgeLean.Foundations.Library.Families.WeilModuliSmallLiftSymmetric

/-- The kernel of a small extension with a nontrivial target is square-zero.
Source: Lan (2021 revision), §2.2.1, the small-extension kernel condition (checked against source),
*Arithmetic compactifications of PEL-type Shimura varieties*. -/
theorem ker_sq_of_small {T' T : Type} [CommRing T'] [IsLocalRing T']
    [CommRing T] [Nontrivial T] (π : T' →+* T)
    (hsmall : RingHom.ker π * IsLocalRing.maximalIdeal T' = ⊥) :
    (RingHom.ker π) ^ 2 = ⊥ := by
  apply le_antisymm _ bot_le
  calc
    (RingHom.ker π) ^ 2 = RingHom.ker π * RingHom.ker π := pow_two _
    _ ≤ RingHom.ker π * IsLocalRing.maximalIdeal T' :=
      Ideal.mul_mono le_rfl (IsLocalRing.le_maximalIdeal (RingHom.ker_ne_top π))
    _ = ⊥ := hsmall

/-- The chosen proper smooth small lift carries a commutative group law of the original
relative dimension, with multiplication compatible along the specified pullback map.
Source: FLT port at 6e837e75, `RelativeGroupLaw.exists_isCommutative_comp_eq_mul_of_smallExtension`
and `isHomeomorph_of_isPullback_of_surjective_of_isNilpotent_ker` (checked against the local port). -/
theorem exists_groupLaw_of_smallLift {g d n : ℕ}
    {T' T : Type} [CommRing T'] [IsLocalRing T'] [IsArtinianRing T']
    [CommRing T] [Nontrivial T] (π : T' →+* T) (hπ : Function.Surjective π)
    (hsmall : RingHom.ker π * IsLocalRing.maximalIdeal T' = ⊥)
    (X : PolarisedAbelianScheme g d n T)
    {Y : Scheme.{0}} {fY : Y ⟶ Spec (CommRingCat.of T')} {c : X.A ⟶ Y}
    (hpb : IsPullback c X.f fY (Spec.map (CommRingCat.ofHom π)))
    (hsmooth : Smooth fY) (hproper : IsProper fY) :
    ∃ (L : RelativeGroupLaw T' fY) (_ : L.IsCommutative) (_ : AbelianSchemePropertyBundle T' fY),
      (∀ y : ↥(Spec (CommRingCat.of T')), topologicalKrullDim ↥(fY.base ⁻¹' {y}) = g) ∧
      ∀ {Z : Scheme.{0}} (t : Z ⟶ Spec (CommRingCat.of T)) (P Q : SchemeHomOver t X.f),
        (X.L.mul t P Q).1 ≫ c =
          (L.mul (t ≫ Spec.map (CommRingCat.ofHom π))
            ⟨P.1 ≫ c, by rw [Category.assoc, hpb.w, ← Category.assoc, P.2]⟩
            ⟨Q.1 ≫ c, by rw [Category.assoc, hpb.w, ← Category.assoc, Q.2]⟩).1 := by
  let σ := Spec.map (CommRingCat.ofHom π)
  have hker : IsNilpotent (RingHom.ker π) := ⟨2, ker_sq_of_small π hsmall⟩
  obtain ⟨L, hcomm, hbundle, hmul⟩ :=
    RelativeGroupLaw.exists_isCommutative_comp_eq_mul_of_smallExtension T' T π hπ hker hsmall
      X.f X.L X.comm X.bundle fY hsmooth hproper c hpb
  obtain ⟨_, _, hσ⟩ := isHomeomorph_of_isPullback_of_surjective_of_isNilpotent_ker π hπ hker
    (𝟙 (Spec (CommRingCat.of T'))) (𝟙 (Spec (CommRingCat.of T))) σ IsPullback.of_id_snd
  have hc := (isHomeomorph_of_isPullback_of_surjective_of_isNilpotent_ker π hπ hker fY X.f c hpb).2.2
  refine ⟨L, hcomm, hbundle, ?_, hmul⟩
  intro y
  obtain ⟨x, rfl⟩ := hσ.surjective y
  have hw (z : X.A) : fY.base (c.base z) = σ.base (X.f.base z) := by
    exact congrArg (fun k : X.A ⟶ Spec (CommRingCat.of T') => k.base z) hpb.w
  have e : ↥(X.f.base ⁻¹' {x}) ≃ₜ ↥(fY.base ⁻¹' {σ.base x}) := by
    refine (hc.homeomorph c.base).subtype fun z => ?_
    change X.f.base z = x ↔ fY.base (c.base z) = σ.base x
    rw [hw]
    exact hσ.injective.eq_iff.symm
  exact (IsHomeomorph.topologicalKrullDim_eq e e.isHomeomorph).symm.trans (X.dim_fibre x)

#print axioms ker_sq_of_small
#print axioms exists_groupLaw_of_smallLift

end HodgeLean.Foundations.Library.Families.WeilModuliSmallLiftSymmetric
