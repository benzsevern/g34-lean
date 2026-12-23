module

public import HodgeLean.Foundations.Library.Families.ForgetFrameEtaleDefs
public import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_PolarisedAbelianScheme_exists_faithfullyFlat_isThetaAdapted_isPullback_of_thetaTypeLocally
public import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_PolarisedAbelianScheme_thetaTypeLocally_of_isPullback
public import Mathlib.RingTheory.RootsOfUnity.Complex

/-! # A2-W unit U5 (S2): affine-local theta-adapted frames for the forget-frame map (body)

PAPER: weil-qsqrt3-v1.5.tex subsec:moduli l.148-150, lem:locus l.354-360 (the faithfully flat cover of each affine
  open of `M`). - `forgetFrame_affineLocalSection`: `forgetFrame_affineLocalSection_target`. A map `m : Spec R ⟶ M` is
  the point of a theta-type object `X` over `R` (`pt_surjective`); FLT gives a faithfully flat `R → R'` and a
  theta-adapted framed object over `R'` whose underlying object is the pullback of `X`; its point `y : Spec R' ⟶ Hθ`
  (from `hιθ`) satisfies `y ≫ c.left = Spec.map (R → R') ≫ m` by `hc` and `pt_pullback`. The root of unity is
  `exp (2πi/(N+1))` in `ℂ`.

Claimed: `forgetFrame_affineLocalSection_target` from FLT's theorems.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian

namespace HodgeLean.Foundations.Library.Families.ThetaModuliSmooth

/-- **Affine-local theta-adapted frames.** At the binders of the base's `forgetFrame_etale_aux`, every
`m : Spec R ⟶ M` lifts to `Hθ` after a faithfully flat extension `R → R'`: `y ≫ c.left = Spec.map (R → R') ≫ m`.
Source: G34 v1.5 (`weil-qsqrt3-v1.5.tex`), §2.2 subsec:moduli l.150 (checked against source; the theta-type moduli
and its universal object); FLT port at 6e837e75 (2026),
`AlgebraicGeometry.PolarisedAbelianScheme.exists_faithfullyFlat_isThetaAdapted_isPullback_of_thetaTypeLocally` and
`AlgebraicGeometry.PolarisedAbelianScheme.thetaTypeLocally_of_isPullback` (statements; checked against source), with
the fields `pt_surjective` and `pt_pullback` of `AlgebraicGeometry.PolarisedAbelianScheme.Satisfying.IsFineModuli`.
-/
theorem forgetFrame_affineLocalSection : forgetFrame_affineLocalSection_target := by
  intro g N n hn δ _ e H πH ptH hH Hθ ι hιc hιθ M πM pt hM c hc R _ m
  have hδd : ∏ i, δ i = N + 1 := by
    simpa only [Fintype.card_fin, Fintype.card_pi, ZMod.card] using (Fintype.card_congr e).symm
  have hN : N + 1 ≠ 0 := Nat.succ_ne_zero N
  have hprim := Complex.isPrimitiveRoot_exp (N + 1) hN
  obtain ⟨ζ, hζ, hζu⟩ : ∃ ζ : ℂ, ζ ^ (N + 1) = 1 ∧ ∀ j : ℕ, 0 < j → j < N + 1 → IsUnit (1 - ζ ^ j) :=
    ⟨_, hprim.pow_eq_one, fun j hj0 hjN ↦
      isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr (hprim.pow_ne_one_of_pos_of_lt hj0.ne' hjN).symm)⟩
  obtain ⟨X, hX⟩ := hM.pt_surjective R (m ≫ πM) ⟨m, rfl⟩
  have hX1 : (pt R (m ≫ πM) X).1 = m := congrArg Subtype.val hX
  obtain ⟨R', _, _, hff, X', hX'θ, hpb⟩ :=
    PolarisedAbelianScheme.exists_faithfullyFlat_isThetaAdapted_isPullback_of_thetaTypeLocally δ hδd e ℂ ζ hζ hζu
      R (m ≫ πM) X.val X.prop
  have hX'' : PolarisedAbelianScheme.ThetaTypeLocally δ R' X'.toPolarisedAbelianScheme :=
    PolarisedAbelianScheme.thetaTypeLocally_of_isPullback δ (algebraMap R R') X.val _ hpb X.prop
  obtain ⟨y, hy⟩ := (hιθ R' (Spec.map (CommRingCat.ofHom (algebraMap R R')) ≫ m ≫ πM) X').mp hX'θ
  refine ⟨R', inferInstance, inferInstance, hff, y, ?_⟩
  rw [hc R' _ X' hX'' y hy, hM.pt_pullback R R' (algebraMap R R') (m ≫ πM) _ rfl X
    ⟨X'.toPolarisedAbelianScheme, hX''⟩ hpb, hX1]

end HodgeLean.Foundations.Library.Families.ThetaModuliSmooth
