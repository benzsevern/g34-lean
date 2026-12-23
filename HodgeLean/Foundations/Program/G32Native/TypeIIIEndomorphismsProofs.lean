module

public import HodgeLean.Foundations.Program.G32Native.GeneralTypeIIIDefs
public import HodgeLean.Foundations.Program.G32Native.PELGenericTangentBaseChange
public import HodgeLean.Foundations.Program.QuaternionicPEL.PELGenericGroupLie
public import HodgeLean.Foundations.Abdulali.RationalCentralizer
public import HodgeLean.Foundations.Abdulali.DefiniteQuaternion
import HodgeLean.Foundations.Program.QuaternionicPEL.PELEndomorphismCommutant
import HodgeLean.Foundations.Program.QuaternionicPEL.PELGroupCommutant
import HodgeLean.Foundations.Library.LinearAlgebra.OrthogonalTensorCommutant

public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open scoped CategoryTheory.MonObj TensorProduct Quaternion
open HodgeLean.RealDefs HodgeLean.Adapters HodgeLean.Foundations
open HodgeLean.Foundations.Abdulali

namespace HodgeLean.Foundations.Program.GeneralTypeIII

variable (A : Over (Spec ↧ℂ)) [GrpObj A] [IsCommMonObj A]
  [IsIntegral A.left] [Smooth A.hom] [IsProjective A.hom]

local instance : Module.Finite ℚ (HQ A 1) := (torusCohomology_cupProductOf A).finite

private theorem typeIII_hodgeLie_of_eq_pieces {V : Type*} [AddCommGroup V] [Module ℚ V]
    {H K : ℤ × ℤ → Submodule ℂ (ℂ ⊗[ℚ] V)}
    (hH : DirectSum.IsInternal H) (hK : DirectSum.IsInternal K) (h : H = K) :
    (hodgeLieAlgebra H hH).toSubmodule = (hodgeLieAlgebra K hK).toSubmodule := by
  subst K
  rfl

private theorem finrank_le_four_of_orthogonal_tensor_commutant
    {V : Type*} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
    (L W : Submodule ℚ (Module.End ℚ V))
    (e : ((Fin 2 → ℂ) ⊗[ℂ] (Fin 6 → ℂ)) ≃ₗ[ℂ] (ℂ ⊗[ℚ] V))
    (B : LinearMap.BilinForm ℂ (Fin 6 → ℂ)) (hSymm : B.IsSymm) (hnd : B.Nondegenerate)
    (hW : ∀ X ∈ W, ∀ Y ∈ L, X * Y = Y * X)
    (hL : ∀ T : Module.End ℂ (Fin 6 → ℂ),
      (∀ u v, B (T u) v + B u (T v) = 0) →
        ∃ Y ∈ complexSpan L, e.symm.conj Y = T.lTensor (Fin 2 → ℂ)) :
    Module.finrank ℚ W ≤ 4 := by
  let R : Module.End ℂ (Fin 2 → ℂ) →ₗ[ℂ] Module.End ℂ ((Fin 2 → ℂ) ⊗[ℂ] (Fin 6 → ℂ)) :=
    LinearMap.rTensorHom (Fin 6 → ℂ)
  have hle : (complexSpan W).map e.symm.conj.toLinearMap ≤ R.range := by
    rintro _ ⟨X, hX, rfl⟩
    obtain ⟨M, hM, _⟩ := Library.LinearAlgebra.orthogonal_lTensor_commutant
      (by decide : 3 ≤ 6) B hSymm hnd (e.symm.conj X) (by
        intro T hT
        obtain ⟨Y, hY, heY⟩ := hL T hT
        have hXY : X * Y = Y * X := by
          have hleY : complexSpan W ≤ (Subalgebra.centralizer ℂ {Y}).toSubmodule := by
            rw [complexSpan, Submodule.span_le]
            rintro _ ⟨Q, hQ, rfl⟩
            apply (Subalgebra.mem_centralizer_iff ℂ).mpr
            intro Z hZ
            have hZY : Z = Y := Set.mem_singleton_iff.mp hZ
            subst Z
            exact (commutes_complexSpan_iff L Q).mp (fun T hT => (hW Q hQ T hT).symm) Y hY
          exact ((Subalgebra.mem_centralizer_iff ℂ).mp (hleY hX) Y (Set.mem_singleton Y)).symm
        rw [← heY]
        change e.symm.conjRingEquiv X * e.symm.conjRingEquiv Y =
          e.symm.conjRingEquiv Y * e.symm.conjRingEquiv X
        rw [← map_mul, ← map_mul, hXY])
    exact ⟨M, hM.symm⟩
  have hrank : Module.finrank ℂ (complexSpan W) = Module.finrank ℚ W := by
    rw [complexSpan_eq_map]
    change Module.finrank ℂ ((W.baseChange ℂ).map (endBaseChangeEquiv V).toLinearMap) = _
    rw [LinearEquiv.finrank_map_eq, Submodule.baseChange, LinearMap.finrank_range_of_inj,
      Module.finrank_baseChange]
    rw [LinearMap.baseChange_eq_lTensor]
    exact Module.Flat.lTensor_preserves_injective_linearMap _ W.injective_subtype
  calc
    Module.finrank ℚ W = Module.finrank ℂ ((complexSpan W).map e.symm.conj.toLinearMap) := by
      rw [LinearEquiv.finrank_map_eq, hrank]
    _ ≤ Module.finrank ℂ R.range := Submodule.finrank_mono hle
    _ ≤ Module.finrank ℂ (Module.End ℂ (Fin 2 → ℂ)) := R.finrank_range_le
    _ = 4 := by simp [Module.finrank_linearMap]

theorem typeIII_end0_of_generic_group_aux
    (pol : HQ A 2) (hdim : TopologicalSpace.dim A.left = 6)
    (hpol : Symplectic.IsNondegenerate
      (polarizationVec (torusCohomology_cupProductOf A) pol))
    (b : ℚ) (hb : b < 0) (rho : ℍ[ℚ, -3, 0, b] →ₐ[ℚ] AbelianEnd0 A)
    (hadj : ∀ d x y,
      polarizationForm (torusCohomology_cupProductOf A) hpol
        ((abelianEnd0Action A (rho d)).unop x) y =
      polarizationForm (torusCohomology_cupProductOf A) hpol x
        ((abelianEnd0Action A (rho (star d))).unop y))
    {n : ℕ} (basis : Module.Basis (Fin n) ℚ (HQ A 1))
    (hGroup : g2_hodgeGroup
      (abelianVarietyCohomologyOf (finiteBetti_abelian A)
        (spec_bettiDeRhamIso_abelian A) (hodgeDecomposition_of_abelian A)
        (torusCohomology_cupProductOf A)).weight1.H
      (abelianVarietyCohomologyOf (finiteBetti_abelian A)
        (spec_bettiDeRhamIso_abelian A) (hodgeDecomposition_of_abelian A)
        (torusCohomology_cupProductOf A)).weight1.isInternal basis =
      pelGenericGroup
        (LinearMap.toMatrix₂ (Algebra.TensorProduct.basis ℂ basis)
          (Algebra.TensorProduct.basis ℂ basis)
          ((polarizationForm (torusCohomology_cupProductOf A) hpol).baseChange ℂ))
        (Set.range fun i : Fin 4 =>
          LinearMap.toMatrix (Algebra.TensorProduct.basis ℂ basis)
            (Algebra.TensorProduct.basis ℂ basis)
            ((abelianEnd0Action A
              (rho (QuaternionAlgebra.basisOneIJK (-3 : ℚ) 0 b i))).unop.baseChange ℂ))) :
    Function.Bijective rho := by
  let E := polarizationForm (torusCohomology_cupProductOf A) hpol
  let action : AbelianEnd0 A →ₗ[ℚ] Module.End ℚ (HQ A 1) :=
    (MulOpposite.opLinearEquiv ℚ).symm.toLinearMap.comp (abelianEnd0Action A).toLinearMap
  let q := QuaternionAlgebra.basisOneIJK (-3 : ℚ) 0 b
  let F : Fin 4 → Module.End ℚ (HQ A 1) := fun i => action (rho (q i))
  let ρ : ℍ[ℚ, -3, 0, b] →ₐ[ℚ] Module.End ℚ (HQ A 1) :=
    { toFun := fun d => (abelianEnd0Action A (rho (star d))).unop
      map_one' := by simp
      map_zero' := by simp
      map_add' := by intro d d'; simp
      map_mul' := by intro d d'; simp
      commutes' := by
        intro r
        rw [show star (algebraMap ℚ ℍ[ℚ, -3, 0, b] r) = algebraMap ℚ ℍ[ℚ, -3, 0, b] r from
          QuaternionAlgebra.star_coe r, rho.commutes, (abelianEnd0Action A).commutes]
        rfl }
  have hdimV : Module.finrank ℚ (HQ A 1) = 12 := by
    rw [(torusCohomology_cupProductOf A).finrank_eq, hdim]
  let : Nontrivial (HQ A 1) := Module.finrank_pos_iff.mp (by rw [hdimV]; decide)
  let : Nontrivial (AbelianEnd0 A) := (abelianEnd0Action A).toRingHom.domain_nontrivial
  have hrho : Function.Injective rho := by
    apply (injective_iff_map_eq_zero rho).mpr
    intro d hd
    by_contra hn
    have hunit := (definiteQuaternion_isUnit b hb d hn).map rho
    rw [hd] at hunit
    exact not_isUnit_zero hunit
  have hskew : skewCentralizerOfFamily E F =
      skewCentralizerOfFamily E (fun i => ρ (q i)) := by
    ext X
    rw [mem_skewCentralizerOfFamily, mem_skewCentralizerOfFamily]
    refine and_congr_right fun _ => forall_congr' fun i => ?_
    let r : ℚ := 2 * (q i).re + 0 * (q i).imI
    have hstar : ρ (q i) = algebraMap ℚ (Module.End ℚ (HQ A 1)) r - F i := by
      change action (rho (star (q i))) = _
      rw [QuaternionAlgebra.star_eq_two_re_sub, map_sub, map_sub]
      change action (rho (algebraMap ℚ ℍ[ℚ, -3, 0, b] r)) - F i = _
      rw [rho.commutes]
      change (abelianEnd0Action A (algebraMap ℚ (AbelianEnd0 A) r)).unop - F i = _
      rw [(abelianEnd0Action A).commutes] <;> rfl
    rw [hstar, mul_sub, sub_mul, Algebra.commutes r X, sub_right_inj]
  let S := abelianVarietyCohomologyOf (finiteBetti_abelian A) (spec_bettiDeRhamIso_abelian A)
    (hodgeDecomposition_of_abelian A) (torusCohomology_cupProductOf A)
  have hLie : (hodgeLieAlgebra S.weight1.H S.weight1.isInternal).toSubmodule =
      skewCentralizerOfFamily E F :=
    hodgeLie_of_generic_group S.weight1.H S.weight1.isInternal basis _ _ hGroup
      (pelGenericGroup_tangent basis E F)
  have hLattice := typeIII_hodgeLie_of_eq_pieces S.weight1.isInternal
    (spec_latticeHodgePieces_isInternal A) (spec_g4_cohomologyHodgePiece_one_eq A)
  have hRosati : ∀ d x y, E (ρ d x) y = E x (ρ (star d) y) :=
    fun d x y => hadj (star d) x y
  obtain ⟨_, _, e, B, _, _, _, hSymm, hnd, _, _, hnormal⟩ :=
    rational_quaternion_skew_centralizer hdimV b (ne_of_lt hb) ρ E
      (isAlt_polarizationForm _ _) (nondegenerate_polarizationForm _ _) hRosati
  have hbound : Module.finrank ℚ action.range ≤ 4 := by
    apply finrank_le_four_of_orthogonal_tensor_commutant
      (skewCentralizerOfFamily E (fun i => ρ (q i))) action.range e B hSymm hnd
    · rintro X ⟨d, rfl⟩ Y hY
      have hcomm := (end0_range_iff_commutant A (action d)).mp ⟨d, rfl⟩
      have hY' : Y ∈ (hodgeLieAlgebra (latticeHodgePieces A)
          (spec_latticeHodgePieces_isInternal A)).toSubmodule := by
        rw [← hLattice, hLie, hskew]
        exact hY
      exact ((Subalgebra.mem_centralizer_iff ℚ).mp hcomm Y hY').symm
    · intro T hT
      let Y := e.conj (T.lTensor (Fin 2 → ℂ))
      have hY : e.symm.conj Y = T.lTensor (Fin 2 → ℂ) := e.conj_symm_conj _
      refine ⟨Y, (hnormal Y).mpr ⟨T, ⟨hT, hY⟩, ?_⟩, hY⟩
      intro U hU
      refine LinearMap.ext fun v => ?_
      have hv := LinearMap.congr_fun (hU.2.symm.trans hY) ((1 : Fin 2 → ℂ) ⊗ₜ[ℂ] v)
      let coords := TensorProduct.comm ℂ (Fin 2 → ℂ) (Fin 6 → ℂ) ≪≫ₗ
        TensorProduct.piScalarRight ℂ ℂ (Fin 6 → ℂ) (Fin 2)
      simpa [coords, LinearMap.lTensor_tmul] using
        congrArg (fun z => coords z 0) hv
  have haction : Function.Injective action := p1r_unop_abelianEnd0Action_injective A
  let : Module.Finite ℚ (AbelianEnd0 A) :=
    Module.Finite.of_injective action haction
  have hle : Module.finrank ℚ (AbelianEnd0 A) ≤ 4 := by
    rwa [LinearMap.finrank_range_of_inj haction] at hbound
  have hD : Module.finrank ℚ ℍ[ℚ, -3, 0, b] = 4 :=
    QuaternionAlgebra.finrank_eq_four (-3 : ℚ) 0 b
  have hEq : Module.finrank ℚ ℍ[ℚ, -3, 0, b] = Module.finrank ℚ (AbelianEnd0 A) :=
    le_antisymm (LinearMap.finrank_le_finrank_of_injective (f := rho.toLinearMap) hrho) (hD ▸ hle)
  exact ⟨hrho, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    hEq (f := rho.toLinearMap)).mp hrho⟩

end HodgeLean.Foundations.Program.GeneralTypeIII
