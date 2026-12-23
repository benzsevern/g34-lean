module

public import HodgeLean.Foundations.Library.Families.SatisfyingUniversalFamilyDefs
public import HodgeLean.Ported.FLT.Definitions.Def_AlgebraicGeometry_ThetaAdaptedFrame
public import Mathlib.Algebra.TrivSqZeroExt.Basic
public import Mathlib.Basic.Complex.Basic
import HodgeLean.Foundations.Library.Families.WeilModuliSmallLiftTheta
import Mathlib.RingTheory.Artinian.Module

/-! # Theta type over complex trivial square-zero extensions -/

public section

open AlgebraicGeometry CategoryTheory
open HodgeLean.Foundations.Library.Families

namespace HodgeLean.Foundations.Program.G34Native.G34PaperModuliTangentThetaPersist

set_option maxHeartbeats 400000 in
/-- Theta type persists across the augmentation of a finite trivial square-zero extension.
The augmentation ideal is the maximal ideal, and its square is zero.
Source: Mumford (1966), *On the equations defining abelian varieties I*, §1
(citation not checked against the text in the parent specification). Specializes
`WeilModuli.thetaTypeLocally_smallLift_holds` to `TrivSqZeroExt.fstHom`. -/
theorem thetaTypeLocally_of_trivSqZeroExt_fst
    {g N n : ℕ} (δ : Fin g → ℕ) [∀ i, NeZero (δ i)]
    (V : Type) [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
    [Module ℂᵐᵒᵖ V] [IsCentralScalar ℂ V]
    (X' : PolarisedAbelianScheme g (N + 1) n (TrivSqZeroExt ℂ V))
    (X : PolarisedAbelianScheme g (N + 1) n ℂ) (c : X.A ⟶ X'.A)
    (hpb : SatisfyingUniversalFamily.IsLocalPullbackHom
      (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom ℂ ℂ V).toRingHom)) X' X c)
    (hθ : PolarisedAbelianScheme.ThetaTypeLocally δ ℂ X) :
    PolarisedAbelianScheme.ThetaTypeLocally δ (TrivSqZeroExt ℂ V) X' := by
  let R := TrivSqZeroExt ℂ V
  have hunit (x : R) : IsUnit x ↔ x.fst ≠ 0 :=
    TrivSqZeroExt.isUnit_iff_isUnit_fst.trans isUnit_iff_ne_zero
  have : IsLocalRing R := IsLocalRing.of_nonunits_add fun x y hx hy ↦ by
    have hx0 : x.fst = 0 := not_ne_iff.mp ((not_congr (hunit x)).mp hx)
    have hy0 : y.fst = 0 := not_ne_iff.mp ((not_congr (hunit y)).mp hy)
    exact fun h ↦ (hunit (x + y)).mp h (by rw [TrivSqZeroExt.fst_add, hx0, hy0, add_zero])
  let f : (ℂ × V) →ₗ[ℂ] R :=
    { toFun := fun x ↦ ⟨x.1, x.2⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have : Module.Finite ℂ R :=
    Module.Finite.of_surjective f fun x ↦ ⟨(x.fst, x.snd), TrivSqZeroExt.ext rfl rfl⟩
  have : IsArtinianRing R := IsArtinianRing.of_finite ℂ R
  let π := TrivSqZeroExt.fstHom ℂ ℂ V
  have hsmall : RingHom.ker π.toRingHom * IsLocalRing.maximalIdeal R = ⊥ := by
    rw [eq_bot_iff]
    refine Ideal.mul_le.mpr fun x hx y hy ↦ ?_
    have hx0 := RingHom.mem_ker.mp hx
    change x.fst = 0 at hx0
    have hy0 : y.fst = 0 :=
      not_ne_iff.mp ((not_congr (hunit y)).mp ((IsLocalRing.mem_maximalIdeal y).mp hy))
    have hinr (z : R) (hz : z.fst = 0) : z = TrivSqZeroExt.inr z.snd :=
      TrivSqZeroExt.ext hz rfl
    rw [Ideal.mem_bot, hinr x hx0, hinr y hy0, TrivSqZeroExt.inr_mul_inr]
  exact WeilModuliSmallLiftTheta.thetaTypeLocally_of_frame_lift
    WeilModuliSmallLiftTheta.thetaAdaptedFrame_lift_of_sq_eq_bot δ R ℂ π
    (fun z ↦ ⟨TrivSqZeroExt.inl z, rfl⟩) hsmall X' X c hpb hθ

#print axioms thetaTypeLocally_of_trivSqZeroExt_fst

end HodgeLean.Foundations.Program.G34Native.G34PaperModuliTangentThetaPersist
