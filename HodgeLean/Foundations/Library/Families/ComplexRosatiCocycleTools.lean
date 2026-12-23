module

public import HodgeLean.Foundations.Library.Families.ThetaAmpleDegreeOneDefs
public import HodgeLean.Foundations.Library.Families.ThetaAmpleDegreeOneLattice
public import HodgeLean.Foundations.DivisorClassHodgeAnalysis

/-! # Cocycle coordinates: factor regularity, transport along isomorphisms, unitary multipliers

Tools for the units R2, R4 and R5:
* `characterFactor_differentiable`, `characterFactor_ne_zero`: the character factor of a marked
  uniformization is holomorphic and nowhere zero in the cover variable, the hypotheses that the
  restated R2 and R5 ask of a factor;
* `hasCocycleCoordinatesOfIso`: cocycle coordinates move along an isomorphism of analytic modules;
* `eq_one_of_unitary_multiplier`: an entire function, not identically zero, that is multiplied by
  unitary constants under the lattice has all multipliers equal to one (Liouville on the cover).
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open HodgeLean.Foundations.Analytic HodgeLean.Foundations.AutomorphyLineBundle
open HodgeLean.Foundations.LefschetzOneOne HodgeLean.Foundations.Program
open HodgeLean.Foundations.Library.Families.ThetaAmpleComparison

namespace HodgeLean.Foundations.Library.Families.ComplexRosatiCocycleTools

variable {X : Over (Spec ↧ℂ)} [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]

/-- A complex-valued additive character of an additive group has no zero value.
Source: `AddChar.map_add_eq_mul` (`ψ a · ψ (-a) = ψ 0 = 1`). -/
theorem addChar_ne_zero {A : Type*} [AddGroup A] (ψ : AddChar A ℂ) (a : A) : ψ a ≠ 0 :=
  left_ne_zero_of_mul_eq_one (b := ψ (-a))
    (by rw [← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one])

/-- The canonical factor `b5_factor` of a bilinear form is holomorphic in the cover variable (no
Riemann form condition is needed). Source: Birkenhake–Lange, *Complex Abelian Varieties*, 2nd ed.
(2004), Thm. 2.2.3 (citation not checked against the text); the body of `b5_factor_holomorphic_aux`,
which does not use its Riemann form hypothesis. -/
theorem b5_factor_differentiable (u : MarkedUniformization X)
    (Q : LinearMap.BilinForm ℤ (Fin u.rank → ℤ)) (l : Fin u.rank → ℤ) :
    Differentiable ℂ (b5_factor (Fin u.rank → ℤ) u.filtration u.weightOne Q l) := by
  let φ : b5_V (Fin u.rank → ℤ) u.filtration →ₗ[ℂ] ℂ :=
    { toFun := fun z ↦ b5_H (Fin u.rank → ℤ) u.filtration u.weightOne Q
        (b5_lattice (Fin u.rank → ℤ) u.filtration l) z
      map_add' := by
        intro z w
        simp only [b5_H, map_add, LinearMap.add_apply]
        ring
      map_smul' := by
        intro c z
        simp only [b5_H, map_smul, LinearMap.smul_apply, smul_eq_mul, RingHom.id_apply]
        ring }
  have hd : Differentiable ℂ (fun z ↦ b5_H (Fin u.rank → ℤ) u.filtration u.weightOne Q
      (b5_lattice (Fin u.rank → ℤ) u.filtration l) z) :=
    (LinearMap.toContinuousLinearMap φ).differentiable
  unfold b5_factor
  exact (((hd.const_mul Real.pi).add_const
    ((Real.pi / 2) * b5_H (Fin u.rank → ℤ) u.filtration u.weightOne Q
      (b5_lattice (Fin u.rank → ℤ) u.filtration l)
      (b5_lattice (Fin u.rank → ℤ) u.filtration l))).cexp).const_mul _

/-- **The character factor is holomorphic** in the cover variable. Source: Birkenhake–Lange,
*Complex Abelian Varieties*, 2nd ed. (2004), Thm. 2.2.3 (citation not checked against the text);
definition of `MarkedUniformization.characterFactor`. -/
theorem characterFactor_differentiable (u : MarkedUniformization X)
    (Q : LinearMap.BilinForm ℤ (Fin u.rank → ℤ)) (χ : AddChar (Fin u.rank → ℤ) ℂ) (k : ℕ)
    (l : Fin u.rank → ℤ) : Differentiable ℂ (u.characterFactor Q χ k l) :=
  ((b5_factor_differentiable u Q l).pow k).const_mul _

/-- **The character factor has no zero.** Source: Birkenhake–Lange, *Complex Abelian Varieties*, 2nd
ed. (2004), Thm. 2.2.3 (citation not checked against the text); definition of
`MarkedUniformization.characterFactor`. -/
theorem characterFactor_ne_zero (u : MarkedUniformization X)
    (Q : LinearMap.BilinForm ℤ (Fin u.rank → ℤ)) (χ : AddChar (Fin u.rank → ℤ) ℂ) (k : ℕ)
    (l : Fin u.rank → ℤ) (z : b5_V (Fin u.rank → ℤ) u.filtration) :
    u.characterFactor Q χ k l z ≠ 0 :=
  mul_ne_zero (addChar_ne_zero _ l)
    (pow_ne_zero k (mul_ne_zero (b5_chi (Fin u.rank → ℤ) Q l).coe_ne_zero (Complex.exp_ne_zero _)))

/-- **Transport of cocycle coordinates.** Cocycle coordinates of `N` give cocycle coordinates of
`M`, for the same factor, along an isomorphism of the analytified modules: compose the coordinates
with the isomorphism on each open.
Source: definition of `HasCocycleCoordinates`; Mathlib `PresheafOfModules.naturality_apply`. -/
def hasCocycleCoordinatesOfIso {M N : X.left.Modules} {u : MarkedUniformization X}
    {e : (Fin u.rank → ℤ) → b5_V (Fin u.rank → ℤ) u.filtration → ℂ}
    (ψ : (analytifyModules X).obj M ≅ (analytifyModules X).obj N)
    (h : HasCocycleCoordinates X N u e) : HasCocycleCoordinates X M u e where
  sections U := ((SheafOfModules.evaluation (analyticRing X) (op U)).mapIso ψ).toLinearEquiv.toAddEquiv.trans
    (h.sections U)
  restrict {U V} hVU s z := by
    change (h.sections V (ψ.hom.val.app (op V)
        (((analytifyModules X).obj M).val.map (homOfLE hVU).op s))).val z =
      (h.sections U (ψ.hom.val.app (op U) s)).val ⟨z.val, hVU z.2⟩
    rw [PresheafOfModules.naturality_apply]
    exact h.restrict hVU _ z
  smul U g s z := by
    have hs : (ψ.hom.val.app (op U)).hom (g • s) = g • (ψ.hom.val.app (op U)).hom s :=
      map_smul (ψ.hom.val.app (op U)).hom g s
    change (h.sections U ((ψ.hom.val.app (op U)).hom (g • s))).val z =
      (show (f4_analytification X).atlas.holSubring (U : Set (ComplexPoint X)) from g).val
        ⟨u.cover (z.val + 0), z.2⟩ * (h.sections U ((ψ.hom.val.app (op U)).hom s)).val z
    rw [hs]
    exact h.smul U g _ z

/-- The transported coordinates are the coordinates of the image under the isomorphism.
Source: definition of `hasCocycleCoordinatesOfIso`. -/
theorem hasCocycleCoordinatesOfIso_sections {M N : X.left.Modules} {u : MarkedUniformization X}
    {e : (Fin u.rank → ℤ) → b5_V (Fin u.rank → ℤ) u.filtration → ℂ}
    (ψ : (analytifyModules X).obj M ≅ (analytifyModules X).obj N)
    (h : HasCocycleCoordinates X N u e) (U : Opens (ComplexPoint X))
    (s : ((analytifyModules X).obj M).val.obj (op U)) :
    (hasCocycleCoordinatesOfIso ψ h).sections U s =
      h.sections U ((ψ.hom.val.app (op U)).hom s) := rfl

/-- **Liouville for unitary multipliers.** Let `f` be entire on the cover of a marked uniformization,
not identically zero, with `f (z + λ_l) = c l · f z` for constants `c l` of absolute value one.
Then every `c l` is one: `‖f‖` is lattice-periodic, hence bounded, so `f` is constant.
Source: Birkenhake–Lange, *Complex Abelian Varieties*, 2nd ed. (2004), §1.1 and Thm. 2.2.3
(uniqueness; citation not checked against the text); `dca_periodic_isBounded`, Mathlib
`Differentiable.apply_eq_apply_of_bounded`. -/
theorem eq_one_of_unitary_multiplier (u : MarkedUniformization X)
    (f : b5_V (Fin u.rank → ℤ) u.filtration → ℂ) (hf : Differentiable ℂ f)
    {z₀ : b5_V (Fin u.rank → ℤ) u.filtration} (hz₀ : f z₀ ≠ 0) (c : (Fin u.rank → ℤ) → ℂ)
    (hc : ∀ l, ‖c l‖ = 1)
    (hshift : ∀ l z, f (z + b5_lattice (Fin u.rank → ℤ) u.filtration l) = c l * f z)
    (l : Fin u.rank → ℤ) : c l = 1 := by
  let g : b5_V (Fin u.rank → ℤ) u.filtration → ℂ := fun w ↦ ((‖f w‖ : ℝ) : ℂ)
  have hper : ∀ (m : u.lattice) (z : b5_V (Fin u.rank → ℤ) u.filtration),
      g (z + (m : b5_V (Fin u.rank → ℤ) u.filtration)) = g z := by
    intro m z
    obtain ⟨k, hk⟩ := LinearMap.mem_range.mp m.2
    change ((‖f (z + (m : b5_V (Fin u.rank → ℤ) u.filtration))‖ : ℝ) : ℂ) = ((‖f z‖ : ℝ) : ℂ)
    rw [← hk, hshift k z, norm_mul, hc k, one_mul]
  have hcont : Continuous g := Complex.continuous_ofReal.comp hf.continuous.norm
  have hb : Bornology.IsBounded (Set.range g) :=
    @dca_periodic_isBounded u.dim u.lattice (MarkedUniformization.instDiscreteTopologyLattice u)
      (MarkedUniformization.instIsZLatticeLattice u) g hcont hper
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hb
  have hfb : Bornology.IsBounded (Set.range f) := by
    refine isBounded_iff_forall_norm_le.mpr ⟨C, ?_⟩
    rintro _ ⟨z, rfl⟩
    have hz : ‖((‖f z‖ : ℝ) : ℂ)‖ ≤ C := hC _ ⟨z, rfl⟩
    rwa [Complex.norm_real, norm_norm] at hz
  have hconst := hf.apply_eq_apply_of_bounded hfb
  have h1 : c l * f z₀ = 1 * f z₀ := by
    rw [one_mul, ← hshift l z₀]
    exact hconst _ _
  exact mul_right_cancel₀ hz₀ h1

end HodgeLean.Foundations.Library.Families.ComplexRosatiCocycleTools

#print axioms HodgeLean.Foundations.Library.Families.ComplexRosatiCocycleTools.addChar_ne_zero
#print axioms HodgeLean.Foundations.Library.Families.ComplexRosatiCocycleTools.b5_factor_differentiable
#print axioms HodgeLean.Foundations.Library.Families.ComplexRosatiCocycleTools.characterFactor_differentiable
#print axioms HodgeLean.Foundations.Library.Families.ComplexRosatiCocycleTools.characterFactor_ne_zero
#print axioms HodgeLean.Foundations.Library.Families.ComplexRosatiCocycleTools.hasCocycleCoordinatesOfIso
#print axioms HodgeLean.Foundations.Library.Families.ComplexRosatiCocycleTools.eq_one_of_unitary_multiplier
