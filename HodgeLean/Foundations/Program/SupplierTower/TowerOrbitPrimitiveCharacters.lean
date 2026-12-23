module

public import HodgeLean.Foundations.Program.SchoenTransferE2ChainDefs
public import HodgeLean.Foundations.Program.SchoenTransferCharacterSuppliers
public import HodgeLean.Foundations.Program.G34Native.SupplierChartData
public import HodgeLean.Foundations.Program.SupplierChartDefs
public import HodgeLean.Foundations.Program.G32Native.PrimitiveCharacters
public import HodgeLean.Foundations.Program.SupplierTower.SchoenTransferE2ChainDefs
public import HodgeLean.Foundations.Program.SupplierTower.SchoenTransferE1CurveRepresentation

@[expose] public section

/-! # Supplier-chart retype of `G32Native.PrimitiveCharacters`
Group-generic copies, over `S : SupplierChartData G`, of `primitive_character_map` from
`HodgeLean.Foundations.Program.G32Native.PrimitiveCharacters`, which are stated over `g32p_Supplier`. The proofs are the
originals with the supplier retyped; the originals are unchanged.
-/
noncomputable section
set_option maxHeartbeats 200000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 2048
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open scoped TensorProduct BigOperators
open HodgeLean.RealDefs HodgeLean.Adapters HodgeLean.Foundations
open HodgeLean.Foundations.Program
namespace HodgeLean.Foundations.Program.SupplierTower

open HodgeLean.Foundations.Program
open HodgeLean.Foundations.Program.G32Native.TowerOrbit

/-- The supplied linear primitive comparison transports every cyclotomic character space. -/
theorem primitive_character_map
    {G : Type} [Group G] [Finite G] (S : SupplierChartData G) (Y : Over (Spec ↧ℂ))
    [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    (a : (S.H ⧸ S.χ.ker) → (Y ⟶ Y))
    (e : (S.H ⧸ S.χ.ker) ≃* Multiplicative (ZMod S.m))
    {V : Type*} [AddCommGroup V] [Module ℚ V] (d : ℕ)
    (b : V ≃ₗ[ℚ] (Fin d → cyc_Field S.m))
    (F : V →ₗ[ℚ] HQ Y 1) (hf : Function.Injective F)
    (himage : LinearMap.range F = LinearMap.ker
      (Polynomial.aeval (homPullback (a (e.symm (Multiplicative.ofAdd 1))) 1)
        (Polynomial.cyclotomic S.m ℚ)))
    (hscalar : ∀ (u : S.H) v,
      homPullback (a ((QuotientGroup.mk u)⁻¹)) 1 (F v) =
        F (cyc_scalar b (SupplierDeterminant.supplier_fieldValue S u) v)) :
    ∀ t : cyc_Field S.m →ₐ[ℚ] ℂ,
      (cyc_eigenspace b t).map (F.baseChange ℂ) =
        SupplierTower.s4_e2_curveSpace S Y a e t := by
  intro t
  have hinj : Function.Injective (F.baseChange ℂ) :=
    Module.Flat.lTensor_preserves_injective_linearMap F hf
  have hr : LinearMap.range (F.baseChange ℂ) = (LinearMap.range F).baseChange ℂ := by
    let E := LinearEquiv.ofInjective F hf
    have hF : F = (LinearMap.range F).subtype ∘ₗ E.toLinearMap := rfl
    rw [hF, LinearMap.baseChange_comp, LinearMap.range_comp_of_range_eq_top]
    · rfl
    · exact LinearMap.range_eq_top.mpr (E.baseChange ℚ ℂ _ _).surjective
  rw [himage] at hr
  have hc (u : S.H) :
      (homPullback (a ((QuotientGroup.mk u)⁻¹)) 1).baseChange ℂ ∘ₗ F.baseChange ℂ =
        F.baseChange ℂ ∘ₗ (cyc_scalar b (SupplierDeterminant.supplier_fieldValue S u)).baseChange ℂ := by
    have h : homPullback (a ((QuotientGroup.mk u)⁻¹)) 1 ∘ₗ F =
        F ∘ₗ cyc_scalar b (SupplierDeterminant.supplier_fieldValue S u) :=
      LinearMap.ext (hscalar u)
    simpa only [LinearMap.baseChange_comp] using congrArg (LinearMap.baseChange ℂ) h
  apply le_antisymm
  · rintro _ ⟨v, hv, rfl⟩
    refine ⟨hr ▸ ⟨v, rfl⟩, ?_⟩
    apply (Submodule.mem_iInf _).mpr
    intro u
    apply Module.End.mem_eigenspace_iff.mpr
    have hs := Module.End.mem_eigenspace_iff.mp
      ((Submodule.mem_iInf _).mp hv (SupplierDeterminant.supplier_fieldValue S u))
    exact (LinearMap.congr_fun (hc u) v).trans (by
      change F.baseChange ℂ ((cyc_scalar b (SupplierDeterminant.supplier_fieldValue S u)).baseChange ℂ v) = _
      rw [hs, map_smul])
  · rintro v ⟨hv, heig⟩
    obtain ⟨w, rfl⟩ := hr.symm ▸ hv
    refine ⟨w, ?_, rfl⟩
    rw [g32y_cyclotomic_eigenspace_generator]
    apply Module.End.mem_eigenspace_iff.mpr
    apply hinj
    rw [map_smul]
    obtain ⟨u, hu⟩ := S.surjective (Multiplicative.ofAdd 1)
    have hfu : SupplierDeterminant.supplier_fieldValue S u = IsCyclotomicExtension.zeta S.m ℚ (cyc_Field S.m) := by
      simp only [SupplierDeterminant.supplier_fieldValue, hu, toAdd_ofAdd,
        ZMod.val_one'' (n := S.m) (by have := S.three_le; omega), pow_one]
    rw [← hfu]
    exact (LinearMap.congr_fun (hc u) w).symm.trans
      (Module.End.mem_eigenspace_iff.mp ((Submodule.mem_iInf _).mp heig u))

#print axioms SupplierTower.primitive_character_map

end HodgeLean.Foundations.Program.SupplierTower
