module

public import HodgeLean.Foundations.Program.SignedSchoenContractionProofs
import HodgeLean.Foundations.LefschetzOneOne.DivisorSpan
import HodgeLean.Foundations.Motives.CorrespondenceProofs

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint MonoidalCategory
open CategoryTheory.CartesianMonoidalCategory
open HodgeLean.Adapters HodgeLean.RealDefs
open scoped CategoryTheory.MonObj TensorProduct

attribute [local irreducible] cupProductOf homPullback algebraicCycleClassSpan

namespace HodgeLean.Foundations.Program

/-! # Character matching and complex Schoen contraction

Implications from the chosen cyclic chart and from a separated kernel and
retained cycle class on the actual product. The signed lattice identity,
geometric factors and Milne input data have their own interfaces.
-/

set_option maxHeartbeats 400000 in
/-- Match the cyclotomic chart to a complex character on the same subgroup.
Source: G34 v1.5, §4.1; the primitive-root power-basis lift over ℚ. -/
theorem supplier_embedding_of_chart_character
    {G : Type} [Group G] (S : SupplierChartData G) (χ : S.H →* ℂˣ)
    (hker : χ.ker = S.χ.ker) :
    ∃ e : cyc_Field S.m →ₐ[ℚ] ℂ,
      ∀ u : S.H, e (SupplierDeterminant.supplier_fieldValue S u) = (χ u : ℂ) :=
  supplier_embedding_of_chart_character_aux S χ hker

example {G : Type} [Group G] (S : SupplierChartData G)
    (χ : S.H →* ℂˣ) (hker : χ.ker = S.χ.ker)
    (u : S.H) (hu : (S.χ u).toAdd.val = 1)
    (hχ : IsPrimitiveRoot (χ u : ℂ) 3) :
    ∃ e eInv : cyc_Field S.m →ₐ[ℚ] ℂ,
      e (IsCyclotomicExtension.zeta S.m ℚ (cyc_Field S.m)) = (χ u : ℂ) ∧
      eInv (IsCyclotomicExtension.zeta S.m ℚ (cyc_Field S.m)) = (χ u : ℂ)⁻¹ ∧
      e (IsCyclotomicExtension.zeta S.m ℚ (cyc_Field S.m)) ≠
        eInv (IsCyclotomicExtension.zeta S.m ℚ (cyc_Field S.m)) := by
  have hkerInv : (χ⁻¹).ker = S.χ.ker := by
    rw [← hker]
    ext g
    simp only [MonoidHom.mem_ker, MonoidHom.inv_apply, inv_eq_one]
  obtain ⟨e, he⟩ := supplier_embedding_of_chart_character S χ hker
  obtain ⟨eInv, heInv⟩ := supplier_embedding_of_chart_character S χ⁻¹ hkerInv
  have hroot : SupplierDeterminant.supplier_fieldValue S u =
      IsCyclotomicExtension.zeta S.m ℚ (cyc_Field S.m) := by
    rw [SupplierDeterminant.supplier_fieldValue, hu, pow_one]
  have he₁ := he u
  have he₂ := heInv u
  rw [hroot] at he₁ he₂
  rw [MonoidHom.inv_apply, Units.val_inv_eq_inv_val] at he₂
  refine ⟨e, eInv, he₁, he₂, ?_⟩
  rw [he₁, he₂]
  intro heq
  have hpow : (χ u : ℂ) ^ 2 = 1 := by
    rw [pow_two]
    calc
      (χ u : ℂ) * (χ u : ℂ) = (χ u : ℂ) * (χ u : ℂ)⁻¹ := congrArg ((χ u : ℂ) * ·) heq
      _ = 1 := mul_inv_cancel₀ (hχ.ne_zero (by decide))
  exact (by decide : ¬ 3 ∣ 2) (hχ.dvd_of_pow_eq_one 2 hpow)

set_option maxHeartbeats 400000 in
/-- Evaluate the separated kernel after cupping with the retained input.
Source: G34 v1.5, Proposition 4.6, step 3; `s4_corrAction_cross_degree`. -/
theorem cfd_cross_cup_projection_complex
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
        (I.toLinearMap.baseChange ℂ ((cupProductOf B).cupC hv z y)) • x :=
  cfd_cross_cup_projection_complex_aux A B d c p q v hd I hc hv h x z y

set_option maxHeartbeats 400000 in
set_option maxRecDepth 4000 in
example
    (A B : Over (Spec ↧ℂ))
    [GrpObj A] [IsCommMonObj A] [IsIntegral A.left] [Smooth A.hom] [IsProjective A.hom]
    [GrpObj B] [IsCommMonObj B] [IsIntegral B.left] [Smooth B.hom] [IsProjective B.hom]
    (hd : TopologicalSpace.dim B.left = 1) (I : HQ B 2 ≃ₗ[ℚ] ℚ)
    (t : HQ B 2) (ht : I t = 1)
    (x : ℂ ⊗[ℚ] HQ A 2) (hx : x ≠ 0) :
    let z := Complex.I ⊗ₜ[ℚ] t
    let y := (1 : ℂ) ⊗ₜ[ℚ] cupUnit B
    let out := (cfd_projection A B 1 I 2).baseChange ℂ
      ((cupProductOf (A ⊗ B)).cupC (rfl : 4 + 0 = 2 + 2)
        ((HQ.castEquiv (A ⊗ B) (rfl : 2 + 2 = 4)).toLinearMap.baseChange ℂ
          (cq8_crossC A B 2 2 x z))
        ((homPullback (snd A B) 0).baseChange ℂ y))
    out = Complex.I • x ∧ out ≠ 0 := by
  have he := cfd_cross_cup_projection_complex A B 1 2 0 1 2 hd I rfl rfl rfl
    x (Complex.I ⊗ₜ[ℚ] t) ((1 : ℂ) ⊗ₜ[ℚ] cupUnit B)
  have hc : (cupProductOf B).cup (rfl : 2 + 0 = 2) t (cupUnit B) = t :=
    (cupProductOf B).cup_one t
  have htrace : TensorProduct.AlgebraTensorModule.rid ℚ ℂ ℂ
      (I.toLinearMap.baseChange ℂ
        ((cupProductOf B).cupC (rfl : 2 + 0 = 2)
          (Complex.I ⊗ₜ[ℚ] t) ((1 : ℂ) ⊗ₜ[ℚ] cupUnit B))) = Complex.I := by
    rw [CupProduct.cupC_tmul, mul_one, hc, LinearMap.baseChange_tmul,
      TensorProduct.AlgebraTensorModule.rid_tmul]
    change (I t) • Complex.I = Complex.I
    rw [ht, one_smul]
  rw [htrace] at he
  dsimp only
  exact ⟨he, he.trans_ne (smul_ne_zero Complex.I_ne_zero hx)⟩

set_option maxHeartbeats 400000 in
/-- Transport the algebraic correspondence action to complex coefficients.
Source: Fulton, Intersection Theory, §16.1; `cfd_correspondence_span`. -/
theorem cfd_correspondence_span_complex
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
      (algebraicCycleClassSpan A q).baseChange ℂ :=
  cfd_correspondence_span_complex_aux A B d c p q hd I h Γ y hΓ hy

open HodgeLean.Foundations.Motives in
set_option maxHeartbeats 400000 in
set_option maxRecDepth 4000 in
example
    (A : Over (Spec ↧ℂ))
    [GrpObj A] [IsCommMonObj A] [IsIntegral A.left] [Smooth A.hom] [IsProjective A.hom]
    (d : ℕ) (hd : TopologicalSpace.dim A.left = d) (hp : 1 ≤ d)
    (I : HQ A (2 * d) ≃ₗ[ℚ] ℚ)
    (a : HQ A 2) (ha : a ∈ algebraicCycleClassSpan A 1) (ha₀ : a ≠ 0)
    (hnorm : cfd_corrAction A A d I d 1 1 (by omega)
        (realize (A ⊗ A) d (diagonal A)) a =
      cohomAction A A d d 1 1 d hp (by omega) (diagonal A) a) :
    let Δ := realize (A ⊗ A) d (diagonal A)
    let y := Complex.I ⊗ₜ[ℚ] a
    let out := (cfd_projection A A d I 2).baseChange ℂ
      ((cupProductOf (A ⊗ A)).cupC (by omega : 2 * d + 2 = 2 + 2 * d)
        ((1 : ℂ) ⊗ₜ[ℚ] Δ) ((homPullback (snd A A) 2).baseChange ℂ y))
    out = y ∧ out ≠ 0 ∧ out ∈ (algebraicCycleClassSpan A 1).baseChange ℂ := by
  let Δ := realize (A ⊗ A) d (diagonal A)
  have hΔ : Δ ∈ algebraicCycleClassSpan (A ⊗ A) d :=
    HodgeLean.Foundations.LefschetzOneOne.cycleClass_mem_algebraicCycleClassSpan _ _ _
  have hid : cfd_corrAction A A d I d 1 1 (by omega) Δ a = a :=
    hnorm.trans ((diagonal_identity_aux A d 1 hd hp).2.2 a)
  have hmem := cfd_correspondence_span_complex A A d d 1 1 hd I (by omega)
    ((1 : ℂ) ⊗ₜ[ℚ] Δ) (Complex.I ⊗ₜ[ℚ] a)
    (Submodule.tmul_mem_baseChange_of_mem _ hΔ) (Submodule.tmul_mem_baseChange_of_mem _ ha)
  have heval : (cfd_projection A A d I 2).baseChange ℂ
      ((cupProductOf (A ⊗ A)).cupC (by omega : 2 * d + 2 = 2 + 2 * d)
        ((1 : ℂ) ⊗ₜ[ℚ] Δ)
        ((homPullback (snd A A) 2).baseChange ℂ (Complex.I ⊗ₜ[ℚ] a))) =
      Complex.I ⊗ₜ[ℚ] a := by
    simpa only [LinearMap.baseChange_tmul, CupProduct.cupC_tmul, one_mul,
      cfd_corrAction, LinearMap.comp_apply] using
      congrArg (fun b : HQ A 2 => Complex.I ⊗ₜ[ℚ] b) hid
  have ha₁ : (1 : ℂ) ⊗ₜ[ℚ] a ≠ 0 :=
    fun h => ha₀ ((Module.FaithfullyFlat.one_tmul_eq_zero_iff ℚ (HQ A 2) (A := ℂ) a).mp h)
  have hy₀ : Complex.I ⊗ₜ[ℚ] a ≠ 0 := by
    simpa only [TensorProduct.smul_tmul', smul_eq_mul, mul_one] using
      (smul_ne_zero Complex.I_ne_zero ha₁)
  dsimp only
  exact ⟨heval, heval.trans_ne hy₀, hmem⟩

end HodgeLean.Foundations.Program
