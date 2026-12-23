module

public import HodgeLean.Ported.FLT.Definitions.Def_AlgebraicGeometry_PolarisationRosati
public import HodgeLean.Ported.FLT.Definitions.Def_AlgebraicGeometry_SquareZeroDeformation
import HodgeLean.Foundations.Library.Families.SquareZeroSymmetricSquare
import HodgeLean.Foundations.Library.Families.FLTAbelianSchemeAdapter
import all HodgeLean.Foundations.Library.Families.RelativeAbelianStabilizerSquareZeroProofs
import all HodgeLean.Foundations.Library.Families.WeilModuliSmallLiftSymmetricLine
import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_Scheme_Modules_IsInvertible_nonempty_iso_tensorUnit_of_field
import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_Scheme_Modules_IsInvertible_nonempty_iso_unit_of_pullback_squareZero
import Mathlib.Algebra.TrivSqZeroExt.Ideal

/-! # Proof target for tensor squares of symmetric lifts -/

@[expose] public section

open AlgebraicGeometry CategoryTheory GoodReductionJacobian
open scoped CategoryTheory.MonObj MonoidalCategory

namespace HodgeLean.Foundations.Library.Families.WeilModuliSquareZeroSymmetricSquare

set_option maxHeartbeats 400000 in
theorem tensor_square_iso_of_symmetric_lifts_aux
    {V : Type} [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
    [Module ℂᵐᵒᵖ V] [IsCentralScalar ℂ V]
    {g d n : ℕ} (X : PolarisedAbelianScheme g d n (TrivSqZeroExt ℂ V))
    {Z : Scheme.{0}} {f₀ : Z ⟶ Spec (CommRingCat.of ℂ)} (c : Z ⟶ X.A)
    (hc : IsPullback c f₀ X.f (SquareZero.basePoint ℂ V))
    (M N : X.A.Modules) (hM : Scheme.Modules.IsInvertible M) (hN : Scheme.Modules.IsInvertible N)
    (hsM : Polarisation.IsSymmetric X.f X.L M) (hsN : Polarisation.IsSymmetric X.f X.L N)
    (h₀ : Nonempty ((Scheme.Modules.pullback c).obj M ≅ (Scheme.Modules.pullback c).obj N)) :
    Nonempty (M ⊗ M ≅ N ⊗ N) := by
  let B := TrivSqZeroExt ℂ V
  let π : B →+* ℂ := (TrivSqZeroExt.fstHom ℂ ℂ V).toRingHom
  let I := TrivSqZeroExt.kerIdeal ℂ V
  have hπ : Function.Surjective π := TrivSqZeroExt.fst_surjective
  have hI : I ^ 2 = ⊥ := TrivSqZeroExt.kerIdeal_sq ℂ V
  let σ := SquareZero.basePoint ℂ V
  letI : IsClosedImmersion σ := IsClosedImmersion.spec_of_surjective (CommRingCat.ofHom π) hπ
  have hsq : σ.ker ^ 2 = ⊥ :=
    RelativeAbelianStabilizerSquareZero.specMap_ker_sq_eq_bot π hπ hI
  let A := relativeAbelianSchemeOfBundle X.L X.comm X.bundle
  letI := X.L.grpObjOverMk
  have hinv : ι[A.total].left = Polarisation.negMor X.f X.L :=
    congrArg Subtype.val X.L.grpObjOverMk_inv_eq
  have globalSymmetry (P : X.A.Modules) (hP : Polarisation.IsSymmetric X.f X.L P) :
      Nonempty ((Scheme.Modules.pullback ι[A.total].left).obj P ≅ P) := by
    rw [hinv]
    exact WeilModuliSmallLiftSymmetricLine.iso_of_locIsoOnLocalBase hP
  let eqv := π.quotientKerEquivOfSurjective hπ
  let j := Spec.map (CommRingCat.ofHom eqv.symm.toRingHom)
  let q := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))
  have hj : j ≫ σ = q := by
    change Spec.map (CommRingCat.ofHom eqv.symm.toRingHom) ≫
      Spec.map (CommRingCat.ofHom π) = _
    rw [← Spec.map_comp]
    congr 1
    exact CommRingCat.hom_ext (RingHom.ext fun b =>
      eqv.symm_apply_apply (Ideal.Quotient.mk I b))
  have rigidify (P : X.A.Modules) (hP : Scheme.Modules.IsInvertible P) :
      Nonempty ((Scheme.Modules.pullback η[A.total].left).obj P ≅
        𝟙_ (Spec (CommRingCat.of B)).Modules) := by
    let E := (Scheme.Modules.pullback η[A.total].left).obj P
    have hE : Scheme.Modules.IsInvertible E := hP.pullback _
    obtain ⟨e₀⟩ := Scheme.Modules.IsInvertible.nonempty_iso_tensorUnit_of_field ℂ
      ((Scheme.Modules.pullback σ).obj E) (hE.pullback σ)
    exact Scheme.Modules.IsInvertible.nonempty_iso_unit_of_pullback_squareZero I hI E hE
      ⟨(Scheme.Modules.pullbackCongr hj.symm).app E ≪≫
        (Scheme.Modules.pullbackComp j σ).symm.app E ≪≫
        (Scheme.Modules.pullback j).mapIso e₀ ≪≫ Scheme.Modules.pullbackUnitIso j⟩
  exact SquareZeroSymmetricSquare.tensor_square_iso_of_symmetric_lifts_of_affine_square_zero
    A hsq hc M N hM hN (rigidify M hM) (rigidify N hN)
    (globalSymmetry M hsM) (globalSymmetry N hsN) h₀

#print axioms tensor_square_iso_of_symmetric_lifts_aux

end HodgeLean.Foundations.Library.Families.WeilModuliSquareZeroSymmetricSquare
