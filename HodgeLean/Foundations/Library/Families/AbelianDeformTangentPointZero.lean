module

public import HodgeLean.Foundations.Library.Families.AbelianDeformPolarisationDefs

/-! # The zero tangent vector and the base point of the dual numbers

* The dual-number point of the zero tangent vector is the constant point at the identity.
* The base point `Spec k ⟶ Spec k[ε]` is a closed immersion with nilpotent kernel, so
  uniqueness of infinitesimal lifts applies along it.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory GoodReductionJacobian

namespace HodgeLean.Foundations.Library.Families.AbelianDeformTangentPointZero

open AbelianDeformPolarisation (tangentPoint identityStalkAlgebra)

universe u

variable {k : Type u} [Field k]

/-- The zero linear map between square-zero extensions factors through the base point.
Source: FLT port at 6e837e75, `SquareZero.specMap` (`Def_AlgebraicGeometry_SquareZeroDeformation`). -/
theorem specMap_zero_eq (V W : Type u) [AddCommGroup V]
    [Module k V] [Module kᵐᵒᵖ V] [IsCentralScalar k V] [AddCommGroup W] [Module k W]
    [Module kᵐᵒᵖ W] [IsCentralScalar k W] :
    SquareZero.specMap k (0 : V →ₗ[k] W) = SquareZero.toBase k W ≫ SquareZero.basePoint k V := by
  rw [SquareZero.specMap, SquareZero.toBase, SquareZero.basePoint, ← Spec.map_comp]
  congr 1
  refine CommRingCat.hom_ext (RingHom.ext fun a => ?_)
  change TrivSqZeroExt.map (0 : V →ₗ[k] W) a =
    algebraMap k (TrivSqZeroExt k W) (TrivSqZeroExt.fstHom k k V a)
  ext <;> simp [TrivSqZeroExt.algebraMap_eq_inl]

/-- The dual-number point of the zero tangent vector is the constant point at the identity.
Source: FLT port at 6e837e75, naturality clause of
`Scheme.exists_tangentPoints_equiv_linearMap_cotangentSpace` applied to the zero map. -/
theorem tangentPoint_zero_val (X : Over (Spec (CommRingCat.of k)))
    (G : RelativeGroupLaw k X.hom) :
    (tangentPoint X G 0).val = SquareZero.toBase k k ≫ (G.one (𝟙 _)).val := by
  let _ := identityStalkAlgebra X G
  have hspec := Classical.choose_spec
    (Scheme.exists_tangentPoints_equiv_linearMap_cotangentSpace X.hom ((G.one (𝟙 _)).val)
      (G.one (𝟙 _)).2)
  set γ := Classical.choose
    (Scheme.exists_tangentPoints_equiv_linearMap_cotangentSpace X.hom ((G.one (𝟙 _)).val)
      (G.one (𝟙 _)).2)
  have hp : tangentPoint X G 0 = (γ k).symm 0 := rfl
  have h0 : (tangentPoint X G 0).map (0 : k →ₗ[k] k) = tangentPoint X G 0 := by
    apply (γ k).injective
    rw [hspec, LinearMap.zero_comp, hp, Equiv.apply_symm_apply]
  rw [← h0, TangentPoints.map_coe, specMap_zero_eq, Category.assoc,
    (tangentPoint X G 0).property.2]

/-- The base point of the dual numbers is a closed immersion.
Source: Mathlib, `IsClosedImmersion.spec_of_surjective` (the first projection `k[ε] → k`
is surjective). -/
theorem isClosedImmersion_basePoint : IsClosedImmersion (SquareZero.basePoint k k) :=
  IsClosedImmersion.spec_of_surjective _ fun a => ⟨TrivSqZeroExt.inl a, rfl⟩

/-- The kernel of the base point of the dual numbers is nilpotent (its square vanishes).
Source: Mathlib, `Scheme.ker_of_isAffine` and `Scheme.IdealSheafData.equivOfIsAffine`. -/
theorem isNilpotent_ker_basePoint : IsNilpotent (SquareZero.basePoint k k).ker := by
  rw [Scheme.ker_of_isAffine]
  have hI : IsNilpotent (RingHom.ker (SquareZero.basePoint k k).appTop.hom) := by
    refine ⟨2, ?_⟩
    have hfst : ∀ x ∈ RingHom.ker (SquareZero.basePoint k k).appTop.hom,
        ((Scheme.ΓSpecIso (CommRingCat.of (TrivSqZeroExt k k))).hom.hom x).fst = 0 := by
      intro x hx
      have h := congrArg (fun f => f.hom x) (Scheme.ΓSpecIso_naturality
        (CommRingCat.ofHom (TrivSqZeroExt.fstHom k k k).toRingHom))
      have hx' : (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom k k k).toRingHom)).appTop.hom x
          = 0 := RingHom.mem_ker.mp hx
      simp only [CommRingCat.hom_comp, RingHom.comp_apply, hx', map_zero] at h
      exact h.symm
    rw [pow_two, Ideal.zero_eq_bot, eq_bot_iff, Ideal.mul_le]
    intro x hx y hy
    rw [Ideal.mem_bot]
    apply (Scheme.ΓSpecIso (CommRingCat.of (TrivSqZeroExt k k))).commRingCatIsoToRingEquiv.injective
    change (Scheme.ΓSpecIso (CommRingCat.of (TrivSqZeroExt k k))).hom.hom (x * y) =
      (Scheme.ΓSpecIso (CommRingCat.of (TrivSqZeroExt k k))).hom.hom 0
    rw [map_mul, map_zero]
    refine TrivSqZeroExt.ext ?_ ?_
    · simp [hfst x hx]
    · simp [hfst x hx, hfst y hy]
  rw [← Scheme.IdealSheafData.equivOfIsAffine_symm_apply]
  exact hI.map Scheme.IdealSheafData.equivOfIsAffine.symm

end HodgeLean.Foundations.Library.Families.AbelianDeformTangentPointZero
