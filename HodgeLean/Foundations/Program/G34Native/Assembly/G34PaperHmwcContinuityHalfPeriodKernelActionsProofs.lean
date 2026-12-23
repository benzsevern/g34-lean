module

public import HodgeLean.Foundations.Program.G34Native.Assembly.G34PaperHmwcContinuityDefs
import HodgeLean.Foundations.Program.G34Native.Assembly.G34PaperHmwcContinuitySteps
import HodgeLean.Foundations.Library.AlgebraicGeometry.RelativeGroupLawKernelFiniteEtale
import HodgeLean.Foundations.Library.Curves.Picard.LineBundles.ScalarAutomorphismSteps
import HodgeLean.Foundations.Library.Families.WeilModuliU2LSteps

/-! # Normalized action on the relative HMWC two-torsion kernel -/

namespace HodgeLean.Foundations.Program.G34Native.G34PaperHmwcContinuityHalfPeriodKernelActionsProofs

open HodgeLean.Foundations.Program.G34Native.G34PaperHmwcContinuity
open AlgebraicGeometry AlgebraicGeometry.ComplexPoint CategoryTheory GoodReductionJacobian
open NeronModelInfra
open HodgeLean.Foundations.Curves.Picard.LineBundles
open HodgeLean.Foundations.Library HodgeLean.Foundations.Library.Families
open HodgeLean.Foundations.Library.Families.RelativeSymmetricLineTorsion
open HodgeLean.Foundations.Library.Families.ThetaAmpleComparison

set_option maxHeartbeats 400000 in
/-- The multiplication-by-two kernel on the symmetric affine chart is finite étale, and
the normalized inversion induces an action whose value squares to one at each complex point.
Source: G34 v1.5, §2.1, TeX line 150 and §6, proof of thm:transfer, TeX lines 369–371
(checked against source). -/
public theorem halfPeriodKernelActions : HalfPeriodKernelActions := by
  intro n hn C U D E
  let X := E.family.X
  let neg := Polarisation.negMor X.f X.L
  let L := lineOfInvertible X.pol_isInvertible
  let t := X.L.schemeKerStr 2
  let j := RelativeGroupLawKernel.kerι X.L 2
  have htwo : IsUnit ((2 : ℕ) : E.family.S) := by
    have hcomplex : IsUnit ((2 : ℕ) : ℂ) :=
      (Nat.cast_ne_zero.2 (by decide : (2 : ℕ) ≠ 0)).isUnit
    simpa only [map_natCast] using hcomplex.map (Spec.preimage E.family.s).hom
  obtain ⟨hfinite, hetale⟩ :=
    RelativeGroupLawKernelFiniteEtale.isFinite_etale_schemeKerStr X.L X.comm X.bundle 2 htwo
  have inv_val {T : Scheme} {s : T ⟶ Spec E.family.S} (x : SchemeHomOver s X.f) :
      (X.L.inv s x).1 = x.1 ≫ neg := by
    have hx : schemeHomOverComp x.1 x.2 (Polarisation.idPt X.f) = x :=
      Subtype.ext (Category.comp_id _)
    have h := WeilModuliU2LSteps.inv_natural X.L X.f s x.1 x.2 (Polarisation.idPt X.f)
    rw [hx] at h
    exact congrArg Subtype.val h.symm
  have hneg : neg ≫ neg = 𝟙 X.A := by
    let x := Polarisation.idPt X.f
    let _ := X.L.pointGroup X.f
    calc
      neg ≫ neg = (X.L.inv X.f (X.L.inv X.f x)).1 := (inv_val (X.L.inv X.f x)).symm
      _ = x.1 := congrArg Subtype.val (inv_inv x)
      _ = 𝟙 X.A := rfl
  have hj : j ≫ neg = j := by
    let x : SchemeHomOver t X.f := ⟨j, RelativeGroupLawKernel.kerι_over X.L 2⟩
    have htorsion : X.L.nsmul t 2 x = X.L.one t :=
      (RelativeGroupLawKernel.mem_torsionSubset_iff X.L 2 t x).2
        CategoryTheory.Limits.pullback.condition
    let _ := X.L.pointGroup t
    have hxx : x * x = 1 := by
      change X.L.mul t x x = X.L.one t
      simpa only [RelativeGroupLaw.nsmul_succ, RelativeGroupLaw.nsmul_zero, X.L.one_mul]
        using htorsion
    exact (inv_val x).symm.trans (congrArg Subtype.val (inv_eq_of_mul_eq_one_left hxx))
  let K := L.pullback j
  let e := fixedLineAction L neg j hj E.inversion.iso
  obtain ⟨a, ha, _⟩ := existsUnique_scalarActionIso K e
  letI := framedAffine_pushforwardUnit_isIso E.family
  have hesq : e ≪≫ e = Iso.refl K.module :=
    fixedLineAction_trans_self_of_normalizedInversion X.f L neg hneg
      (X.L.one (𝟙 _)).1 (X.L.one (𝟙 _)).2 E.inversion j hj
  have hcomp :
      scalarActionIso K.module (a ≪≫ a) = scalarActionIso K.module a ≪≫ scalarActionIso K.module a := by
    have htensor : tensorMap a.hom (𝟙 K.module) ≫ tensorMap a.hom (𝟙 K.module) =
        tensorMap (a.hom ≫ a.hom) (𝟙 K.module) := by
      simpa only [Category.comp_id] using tensorMap_comp a.hom a.hom (𝟙 K.module) (𝟙 K.module)
    apply Iso.ext
    simp only [scalarActionIso, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, tensorIso_hom,
      Category.assoc, Iso.hom_inv_id_assoc, reassoc_of% htensor]
  have hrefl : scalarActionIso K.module (Iso.refl _) = Iso.refl K.module := by
    apply Iso.ext
    simp only [scalarActionIso, Iso.trans_hom, Iso.symm_hom, tensorIso_hom, Iso.refl_hom,
      tensorMap_id, Category.id_comp, Iso.inv_hom_id]
  have hasq : a ≪≫ a = Iso.refl _ := by
    obtain ⟨_, _, hunique⟩ := existsUnique_scalarActionIso K (Iso.refl K.module)
    have haction : Iso.refl K.module = scalarActionIso K.module (a ≪≫ a) :=
      hesq.symm.trans ((congrArg (fun b ↦ b ≪≫ b) ha).trans hcomp.symm)
    exact (hunique _ haction).trans (hunique _ hrefl.symm).symm
  have hscalar : (frameScalar a ⊤ : Γ(X.L.schemeKer 2, ⊤)) ^ 2 = 1 := by
    rw [pow_two, ← Units.val_mul, ← frameScalar_trans, hasq]
    exact congrArg Units.val (frameScalar_refl (X := X.L.schemeKer 2) ⊤)
  refine ⟨⟨hfinite, hetale, hj, a, ha, ?_⟩⟩
  intro x
  rw [ComplexPoint.evaluate_top_eq_appTop, ← map_pow, ← map_pow, hscalar, map_one, map_one]

#print axioms halfPeriodKernelActions

end HodgeLean.Foundations.Program.G34Native.G34PaperHmwcContinuityHalfPeriodKernelActionsProofs
