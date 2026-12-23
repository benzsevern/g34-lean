module

public import HodgeLean.Foundations.Program.G34Native.SupplierRetainedOrbitCycleComparisonDefs
public import HodgeLean.Foundations.Program.CompensationEightfoldDefs
public import HodgeLean.Foundations.Program.SchoenTransferCorrespondence
public import Mathlib.LinearAlgebra.TensorProduct.Tower

import HodgeLean.Foundations.Program.CycleFoundationsSpans
import HodgeLean.Foundations.Program.PrymContractionCycleSpanInterfaces
import HodgeLean.Foundations.Program.PrymContractionScalarInterfaces

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint MonoidalCategory
open CategoryTheory.CartesianMonoidalCategory
open HodgeLean.Adapters HodgeLean.RealDefs
open scoped CategoryTheory.MonObj TensorProduct

namespace HodgeLean.Foundations.Program

set_option maxHeartbeats 400000 in
theorem supplier_embedding_of_chart_character_aux
    {G : Type} [Group G] (S : SupplierChartData G) (χ : S.H →* ℂˣ)
    (hker : χ.ker = S.χ.ker) :
    ∃ e : cyc_Field S.m →ₐ[ℚ] ℂ,
      ∀ u : S.H, e (SupplierDeterminant.supplier_fieldValue S u) = (χ u : ℂ) := by
  obtain ⟨g, hg⟩ := S.surjective (Multiplicative.ofAdd 1)
  have hsame (u : S.H) : χ u = 1 ↔ S.χ u = 1 := by
    change u ∈ χ.ker ↔ u ∈ S.χ.ker
    rw [hker]
  have hpow (n : ℕ) : (χ g : ℂ) ^ n = 1 ↔ S.χ g ^ n = 1 := by
    rw [← Units.val_pow_eq_pow_val, ← map_pow, ← map_pow]
    exact Units.val_eq_one.trans (hsame (g ^ n))
  have horder : orderOf (S.χ g) = S.m := by
    rw [hg, orderOf_ofAdd_eq_addOrderOf, ZMod.addOrderOf_one]
  have hroot : IsPrimitiveRoot (χ g : ℂ) S.m := by
    apply IsPrimitiveRoot.iff_orderOf.mpr
    apply Nat.dvd_antisymm
    · have hgpow : S.χ g ^ S.m = 1 :=
        (congrArg (fun n : ℕ => S.χ g ^ n) horder).symm.trans
          (pow_orderOf_eq_one (S.χ g))
      exact orderOf_dvd_iff_pow_eq_one.mpr ((hpow S.m).mpr hgpow)
    · have hdiv : orderOf (S.χ g) ∣ orderOf (χ g : ℂ) :=
        orderOf_dvd_iff_pow_eq_one.mpr
          ((hpow (orderOf (χ g : ℂ))).mp (pow_orderOf_eq_one (χ g : ℂ)))
      exact Eq.mp (congrArg (fun n : ℕ => n ∣ orderOf (χ g : ℂ)) horder) hdiv
  let hz := IsCyclotomicExtension.zeta_spec S.m ℚ (cyc_Field S.m)
  let pb := hz.powerBasis ℚ
  have hgen : pb.gen = IsCyclotomicExtension.zeta S.m ℚ (cyc_Field S.m) :=
    IsPrimitiveRoot.powerBasis_gen _ _
  have hmin : Polynomial.aeval (χ g : ℂ) (minpoly ℚ pb.gen) = 0 := by
    rw [hgen, ← Polynomial.cyclotomic_eq_minpoly_rat hz (NeZero.pos S.m),
      Polynomial.cyclotomic_eq_minpoly_rat hroot (NeZero.pos S.m)]
    exact minpoly.aeval ℚ _
  refine ⟨pb.lift (χ g : ℂ) hmin, fun u => ?_⟩
  let n := (S.χ u).toAdd.val
  have hu : S.χ (g ^ n) = S.χ u := by
    rw [map_pow, hg, ← ofAdd_nsmul, nsmul_eq_mul, mul_one]
    exact congrArg Multiplicative.ofAdd (ZMod.natCast_zmod_val (S.χ u).toAdd)
  have hχ : χ (g ^ n) = χ u := by
    have hmem : S.χ (g ^ n / u) = 1 := by rw [map_div, hu, div_self']
    exact div_eq_one.mp (by simpa only [map_div] using (hsame (g ^ n / u)).mpr hmem)
  change pb.lift (χ g : ℂ) hmin
    (IsCyclotomicExtension.zeta S.m ℚ (cyc_Field S.m) ^ n) = (χ u : ℂ)
  rw [← hgen, map_pow, PowerBasis.lift_gen, ← hχ, map_pow, Units.val_pow_eq_pow_val]

set_option maxHeartbeats 400000 in
theorem cfd_cross_cup_projection_complex_aux
    (A B : Over (Spec ↧ℂ))
    [GrpObj A] [IsCommMonObj A] [IsIntegral A.left] [Smooth A.hom] [IsProjective A.hom]
    [GrpObj B] [IsCommMonObj B] [IsIntegral B.left] [Smooth B.hom] [IsProjective B.hom]
    (d c p q v : ℕ) (hd : TopologicalSpace.dim B.left = d)
    (I : HQ B (2 * d) ≃ₗ[ℚ] ℚ)
    (hc : 2 * q + v = 2 * c) (hv : v + 2 * p = 2 * d)
    (h : 2 * c + 2 * p = 2 * q + 2 * d)
    (x : ℂ ⊗[ℚ] HQ A (2 * q)) (z : ℂ ⊗[ℚ] HQ B v) (y : ℂ ⊗[ℚ] HQ B (2 * p)) :
    (cfd_projection A B d I (2 * q)).baseChange ℂ
      ((cupProductOf (A ⊗ B)).cupC h
        ((HQ.castEquiv (A ⊗ B) hc).toLinearMap.baseChange ℂ
          (cq8_crossC A B (2 * q) v x z))
        ((homPullback (snd A B) (2 * p)).baseChange ℂ y)) =
      TensorProduct.AlgebraTensorModule.rid ℚ ℂ ℂ
        (I.toLinearMap.baseChange ℂ ((cupProductOf B).cupC hv z y)) • x := by
  induction x using TensorProduct.inductionOn with
  | add x x' hx hx' =>
      simp only [map_add, LinearMap.add_apply, hx, hx', smul_add]
  | tmul a x =>
      induction z using TensorProduct.inductionOn with
      | add z z' hz hz' =>
          simp only [map_add, LinearMap.add_apply, hz, hz', add_smul]
      | tmul b z =>
          induction y using TensorProduct.inductionOn with
          | add y y' hy hy' =>
              simp only [map_add, hy, hy', add_smul]
          | tmul t y =>
              have hr := s4_corrAction_cross_degree A B d hd I c p q v h hv hc x z y
              simp only [cq8_crossC, LinearMap.compl₁₂_apply, LinearMap.baseChange_tmul,
                CupProduct.cupC_tmul, LinearEquiv.coe_coe, CupProduct.castEquiv_cup,
                TensorProduct.AlgebraTensorModule.rid_tmul, cfd_corrAction,
                LinearMap.comp_apply] at hr ⊢
              rw [hr, TensorProduct.tmul_smul, TensorProduct.smul_tmul']
              congr 1
              simp only [Algebra.smul_def, smul_eq_mul]
              ac_rfl

set_option maxHeartbeats 400000 in
set_option maxRecDepth 2000 in
theorem cfd_correspondence_span_complex_aux
    (A B : Over (Spec ↧ℂ))
    [GrpObj A] [IsCommMonObj A] [IsIntegral A.left] [Smooth A.hom] [IsProjective A.hom]
    [GrpObj B] [IsCommMonObj B] [IsIntegral B.left] [Smooth B.hom] [IsProjective B.hom]
    (d c p q : ℕ) (hd : TopologicalSpace.dim B.left = d)
    (I : HQ B (2 * d) ≃ₗ[ℚ] ℚ) (h : 2 * c + 2 * p = 2 * q + 2 * d)
    (Γ : ℂ ⊗[ℚ] HQ (A ⊗ B) (2 * c)) (y : ℂ ⊗[ℚ] HQ B (2 * p))
    (hΓ : Γ ∈ (algebraicCycleClassSpan (A ⊗ B) c).baseChange ℂ)
    (hy : y ∈ (algebraicCycleClassSpan B p).baseChange ℂ) :
    (cfd_projection A B d I (2 * q)).baseChange ℂ
      ((cupProductOf (A ⊗ B)).cupC h Γ
        ((homPullback (snd A B) (2 * p)).baseChange ℂ y)) ∈
      (algebraicCycleClassSpan A q).baseChange ℂ := by
  let P := (cfd_projection A B d I (2 * q)).baseChange ℂ
  let F := ((cupProductOf (A ⊗ B)).cupC h).compl₂
    ((homPullback (snd A B) (2 * p)).baseChange ℂ)
  change (F.compr₂ P) Γ y ∈ _
  refine g32c_baseChange_bilinear_mem (F.compr₂ P) _ _ _ ?_ Γ hΓ y hy
  intro a b ξ hξ w hw
  rw [← g32c_cycleSpan_eq] at hξ hw ⊢
  have hm := cfd_correspondence_span A B d hd I c p q h ξ hξ w hw
  rw [LinearMap.compr₂_apply]
  dsimp only [P, F]
  rw [LinearMap.compl₂_apply, LinearMap.baseChange_tmul, CupProduct.cupC_tmul,
    LinearMap.baseChange_tmul]
  exact Submodule.tmul_mem_baseChange_of_mem (a * b) hm

#print axioms supplier_embedding_of_chart_character_aux
#print axioms cfd_cross_cup_projection_complex_aux
#print axioms cfd_correspondence_span_complex_aux

end HodgeLean.Foundations.Program
