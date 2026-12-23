module

public import HodgeLean.Foundations.Program.CompensationAssemblyProofs
public import HodgeLean.Foundations.Program.CompensationAssemblySpan2
public import HodgeLean.Foundations.Library.Curves.CubicS13
public import HodgeLean.Papers.WeilIsogenyInterfaces

@[expose] public section

/-! # First compensation assembly stage

Implication from smooth cycle comparison to span preservation, normalized projection
integration, and the discriminant and polarization inputs of G34 Proposition 10.2.
The complex surface statement is a linear model, with no geometric realization claimed.
The C5 identity is linear algebra; its geometric transport and the surface witnesses are not treated here.
-/

noncomputable section
set_option maxHeartbeats 200000
set_option maxRecDepth 2048
set_option synthInstance.maxHeartbeats 10000
attribute [local instance 100] LieRing.ofAssociativeRing
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint MonoidalCategory
open CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj TensorProduct
open HodgeLean.RealDefs HodgeLean.Adapters HodgeLean.Foundations.Symplectic
open HodgeLean.Foundations.HermitianForm HodgeLean.Papers ComplexConjugate
namespace HodgeLean.Foundations.Program

/-- A positive rational nondegenerate polarization exists on every abelian curve.
Source: Birkenhake–Lange, Complex Abelian Varieties, second edition, §4.3 and §5.2. -/
theorem cq_curve_polarization (E : Over (Spec ↧ℂ))
    [GrpObj E] [IsCommMonObj E] [IsIntegral E.left] [Smooth E.hom] [IsProjective E.hom]
    (hdim : TopologicalSpace.dim E.left = 1) :
    ∃ (pol : HQ E 2) (hpol : IsNondegenerate
      (polarizationVec (torusCohomology_cupProductOf E) pol)),
      PolarizationPositive (finiteBetti_abelian E) (spec_bettiDeRhamIso_abelian E)
        (hodgeDecomposition_of_abelian E) (torusCohomology_cupProductOf E) hpol :=
  cq_curve_polarization_aux E hdim

example := @cq_curve_polarization

/-- The projection to the surface factor is smooth by base change.
Source: EGA IV, 17.3.3; Mathlib stability of Smooth under base change. -/
theorem cq_projection_smooth (A Y : Over (Spec ↧ℂ))
    [GrpObj A] [IsCommMonObj A] [IsIntegral A.left] [Smooth A.hom] [IsProjective A.hom]
    [GrpObj Y] [IsCommMonObj Y] [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom] :
    Smooth (snd A Y).left :=
  cq_projection_smooth_aux A Y

example := @cq_projection_smooth

/-- Smooth pullback preserves the rational algebraic cycle-class span.
Source: Fulton, Intersection Theory, second edition, §1.7 and §19.1; ccm6_homPullback_cycleClass. -/
theorem cq_smooth_pullback_span {X Z : Over (Spec ↧ℂ)}
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    [IsIntegral Z.left] [Smooth Z.hom] [IsProjective Z.hom]
    (f : X ⟶ Z) [Smooth f.left] (q : ℕ) :
    (algebraicCycleClassSpan Z q).map (homPullback f (2 * q)) ≤
      algebraicCycleClassSpan X q :=
  cq_smooth_pullback_span_aux f q

example := @cq_smooth_pullback_span

/-- The rational norm-form relation gives equality in the discriminant quotient.
Source: van Geemen, An introduction to the Hodge conjecture for abelian varieties, §5; mem_normSubgroup_iff. -/
theorem cq_norm_class_bridge (a b : ℚ) (ha : a ≠ 0) (hb : b ≠ 0)
    (h : SameNormClass 3 a b) :
    cq_ratClass a ha = cq_ratClass b hb :=
  cq_norm_class_bridge_aux a b ha hb h

example := @cq_norm_class_bridge

/-- A polarized Weil sixfold has a negative rational discriminant representative.
Source: van Geemen, An introduction to the Hodge conjecture for abelian varieties, §5, signature (3,3); G34 v1.5, Proposition 10.2. -/
theorem cq_sixfold_negative_class (P : g32t_Sixfold) (h : g32t_PolarizedWeil P) :
    ∃ (t : ℚ) (ht : t < 0), g32t_disc h = cq_ratClass t (ne_of_lt ht) :=
  cq_sixfold_negative_class_aux P h

example := @cq_sixfold_negative_class

/-- The complexification of a negative rational plane has paired isotropic conjugate lines.
Source: G34 v1.5, proof of Proposition 10.2, contraction of the two Weil lines; explicit vector (sqrt(D) i,1). -/
theorem cq_complex_surface_witness (D : ℚ) (hD : 0 < D) :
    ∃ w : Fin 2 → ℂ, w ≠ 0 ∧
      -(w 0 * w 0 + (D : ℂ) * w 1 * w 1) = 0 ∧
      -(w 0 * conj (w 0) + (D : ℂ) * w 1 * conj (w 1)) ≠ 0 :=
  cq_complex_surface_witness_aux D hD

example := @cq_complex_surface_witness

/-- The top eigenline of the direct sum is the wedge of the two top eigenlines.
Source: Bourbaki, Algebra, Chapter III, §7, exterior powers of a direct sum; G34 v1.5, proof of Proposition 10.2. -/
theorem cq_eigenline_kunneth {V T : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [AddCommGroup T] [Module ℂ T] [FiniteDimensional ℂ T]
    (J : Module.End ℂ V) (K : Module.End ℂ T) (c : ℂ)
    (hJ : Module.finrank ℂ (Module.End.eigenspace J c) = 6)
    (hK : Module.finrank ℂ (Module.End.eigenspace K c) = 2) :
    LinearMap.range (exteriorPower.map 8
      (Module.End.eigenspace (J.prodMap K) c).subtype) =
      HodgeBlocks.wedgeType
        ((Module.End.eigenspace J c).map (LinearMap.inl ℂ V T))
        ((Module.End.eigenspace K c).map (LinearMap.inr ℂ V T)) 6 2 :=
  cq_eigenline_kunneth_aux J K c hJ hK

example := @cq_eigenline_kunneth

/-- The one-plus-rotation surface map is invertible and preserves algebraic spans.
Source: G34 v1.5, proof of Proposition 10.2, two independent classes; (1+ρ)(-ρ)=1; ccm6_homPullback_cycleClass. -/
theorem cq_surface_end_action (E : Over (Spec ↧ℂ))
    [GrpObj E] [IsCommMonObj E] [IsIntegral E.left] [Smooth E.hom] [IsProjective E.hom]
    (ρ : E ⟶ E) [IsMonHom ρ]
    (hρ : 𝟙 E * ρ * (ρ ≫ ρ) = 1)
    (hdim : TopologicalSpace.dim E.left = 1) :
    IsIso (cq_surfaceEnd E ρ) ∧
      (∀ q : ℕ, (algebraicCycleClassSpan (E ⊗ E) q).map
        (homPullback (cq_surfaceEnd E ρ) (2 * q)) ≤
          algebraicCycleClassSpan (E ⊗ E) q) ∧
      homPullback (cq_surfaceEnd E ρ) 1 ∘ₗ homPullback (fst E E) 1 =
        homPullback (fst E E) 1 ∘ₗ (LinearMap.id + homPullback ρ 1) :=
  cq_surface_end_action_aux E ρ hρ hdim

example := @cq_surface_end_action

/-! ## Nonzero-rank instance checks -/

example : Module.finrank ℂ (Module.End.eigenspace
    (Complex.I • (LinearMap.id : Module.End ℂ (Fin 6 → ℂ))) Complex.I) = 6 := by
  have he : Module.End.eigenspace
      (Complex.I • (LinearMap.id : Module.End ℂ (Fin 6 → ℂ))) Complex.I = ⊤ := by
    ext x
    simp only [Module.End.mem_eigenspace_iff, LinearMap.smul_apply, LinearMap.id_apply,
      Submodule.mem_top]
  rw [he]
  simp

example : Module.finrank ℂ (Module.End.eigenspace
    (Complex.I • (LinearMap.id : Module.End ℂ (Fin 2 → ℂ))) Complex.I) = 2 := by
  have he : Module.End.eigenspace
      (Complex.I • (LinearMap.id : Module.End ℂ (Fin 2 → ℂ))) Complex.I = ⊤ := by
    ext x
    simp only [Module.End.mem_eigenspace_iff, LinearMap.smul_apply, LinearMap.id_apply,
      Submodule.mem_top]
  rw [he]
  simp

example : (Complex.I • (LinearMap.id : Module.End ℂ (Fin 2 → ℂ))) ≠ 0 := by
  intro h
  apply Complex.I_ne_zero
  have hv := congrArg (fun f : Module.End ℂ (Fin 2 → ℂ) => f (fun _ => 1) 0) h
  simpa only [LinearMap.smul_apply, LinearMap.id_apply, Pi.smul_apply,
    smul_eq_mul, mul_one, LinearMap.zero_apply, Pi.zero_apply] using hv

example :
    let w : Fin 2 → ℂ := ![Complex.I, 1]
    w ≠ 0 ∧ -(w 0 * w 0 + w 1 * w 1) = 0 ∧
      -(w 0 * conj (w 0) + w 1 * conj (w 1)) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have := congrFun h 1
    norm_num at this
  · norm_num [Complex.I_mul_I]
  · norm_num [Complex.I_mul_I]

/-! ## Independent cross-product and normalized tensor checks -/

example (A Y : Over (Spec ↧ℂ))
    [GrpObj A] [IsCommMonObj A] [IsIntegral A.left] [Smooth A.hom] [IsProjective A.hom]
    [GrpObj Y] [IsCommMonObj Y] [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom] :
    cq_cross A Y 0 0 (cupUnit A) (cupUnit Y) ≠ 0 := by
  change (cupProductOf (A ⊗ Y)).cup rfl
    (homPullback (fst A Y) 0 (cupUnit A))
    (homPullback (snd A Y) 0 (cupUnit Y)) ≠ 0
  rw [spec_homPullback_unit, spec_homPullback_unit]
  have cq_h := cupProductOf_constants (A ⊗ Y) 1 1
  simp only [one_smul, mul_one] at cq_h
  rw [cq_h]
  exact cupProductOf_unit_ne_zero (A ⊗ Y)

/-- The normalized (6,4) tensor contraction sends a nonzero vector tensored with
integration's inverse of 1 to that same nonzero vector. This checks the surviving
summand in the tensor model independently of geometric integration.
Source: Hatcher, Algebraic Topology, §3.3, normalized integration on the top factor. -/
example (A Y : Over (Spec ↧ℂ))
    (I : HQ Y 4 ≃ₗ[ℚ] ℚ) (a : HQ A 6) (ha : a ≠ 0) :
    let cq_P := (TensorProduct.rid ℚ (HQ A 6)).toLinearMap ∘ₗ
      TensorProduct.map (LinearMap.id : HQ A 6 →ₗ[ℚ] HQ A 6) I.toLinearMap
    cq_P (a ⊗ₜ[ℚ] I.symm 1) = a ∧ cq_P (a ⊗ₜ[ℚ] I.symm 1) ≠ 0 := by
  dsimp
  simpa only [LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.id_apply,
    LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply, TensorProduct.rid_tmul,
    one_smul] using (And.intro rfl ha : a = a ∧ a ≠ 0)

example :
    (TensorProduct.rid ℚ (Fin 2 → ℚ))
      ((![1, 0] : Fin 2 → ℚ) ⊗ₜ[ℚ] (1 : ℚ)) ≠ 0 := by
  rw [TensorProduct.rid_tmul, one_smul]
  intro h
  have cq_h := congrFun h 0
  norm_num at cq_h

/-! ## Arithmetic and codimension-three chain checks -/

example (Q : g32t_Sixfold) (hQ : g32t_PolarizedWeil Q) :
    ∃ (t : ℚ) (ht : t < 0) (m : ℕ) (_ : 0 < m) (htm : t * (-m : ℚ) ≠ 0),
      g32t_disc hQ = cq_ratClass t (ne_of_lt ht) ∧
      cq_ratClass (t * (-m : ℚ)) htm = 1 := by
  obtain ⟨t, ht, hd⟩ := cq_sixfold_negative_class Q hQ
  obtain ⟨m, hm, -, hs⟩ := g34c_split_class t ht
  have htm : t * (-m : ℚ) ≠ 0 :=
    mul_ne_zero (ne_of_lt ht) (neg_ne_zero.mpr (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hm)))
  refine ⟨t, ht, m, hm, htm, hd, ?_⟩
  have he := cq_norm_class_bridge (t * (-m : ℚ)) 1 htm one_ne_zero hs
  simpa only [cq_ratClass, Units.mk0_one, QuotientGroup.mk_one] using he

example (A Y : Over (Spec ↧ℂ))
    [GrpObj A] [IsCommMonObj A] [IsIntegral A.left] [Smooth A.hom] [IsProjective A.hom]
    [GrpObj Y] [IsCommMonObj Y] [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    (hA : TopologicalSpace.dim A.left = 6) (hY : TopologicalSpace.dim Y.left = 2) :
    ∃ P : HQ (A ⊗ Y) 10 →ₗ[ℚ] HQ A 6,
      ∀ z ∈ algebraicCycleClassSpan (A ⊗ Y) 5, P z ∈ algebraicCycleClassSpan A 3 := by
  obtain ⟨I, P, -, -, -, hP⟩ := cq_span_projection_pushforward A Y hA hY
  exact ⟨P, fun _ hz => hP (Submodule.mem_map_of_mem hz)⟩

/-! ## A geometric input witness independent of this draft's statements -/

example : Nonempty (GrpObj Curves.E) ∧ IsCommMonObj Curves.E ∧
    IsIntegral Curves.E.left ∧ Smooth Curves.E.hom ∧ IsProjective Curves.E.hom ∧
    TopologicalSpace.dim Curves.E.left = 1 ∧ Module.finrank ℚ (HQ Curves.E 1) = 2 := by
  have hc : IsCommMonObj Curves.E :=
    isCommMonObj_of_complexSelfProductIntegral Curves.E
      (complexSelfProductIntegral_of_isIntegral Curves.E)
  refine ⟨⟨inferInstance⟩, hc, inferInstance, inferInstance, inferInstance,
    Curves.E_dim, ?_⟩
  rw [Curves.finrank_HQ_cubic]
  norm_num

example :
    let R : Matrix (Fin 2) (Fin 2) ℚ := !![0, -1; 1, -1]
    1 + R + R ^ 2 = 0 ∧ R ≠ 1 ∧ (1 + 2 • R) ^ 2 = (-3 : ℚ) • 1 := by
  refine ⟨?_, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [sq]
  · intro h
    have := congrFun (congrFun h 0) 0
    norm_num at this
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [sq, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply] <;> norm_num

end HodgeLean.Foundations.Program
