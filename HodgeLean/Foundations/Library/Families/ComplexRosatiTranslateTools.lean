module

public import HodgeLean.Foundations.Library.Families.ComplexRosatiUnitsDefs
public import HodgeLean.Foundations.Library.Families.ComplexRosatiCocycleTools
public import HodgeLean.Foundations.Program.TorusAlgebraizationB52TwistedTranslation
public import HodgeLean.Foundations.Program.TorusAlgebraizationB52Hermitian
public import HodgeLean.Foundations.Program.TorusAlgebraization

/-! # Translation characters for the Rosati units R3 and R6

Tools for the units R3 and R6:
* `translateCorrection`, `translate_factor_eq`: the factor `e (z + x') · e(z)⁻¹` of
  `t_x^* L ⊗ L^∨`, for the character factor `e` of `L`, is cohomologous to the translation character
  of `x'` through the coboundary `z ↦ exp(-π H(x', z))`;
* `norm_translationCharacter`: for a Riemann form the translation character is unitary;
* `pointMap_translate`: on complex points, the translation by `x` is left multiplication by `x` in
  the Yoneda group of the FLT group law;
* `bilin_adjoint_of_translationCharacter`: equal translation characters after a lattice map give
  adjointness for the form (the integrality-plus-linearity argument of §R.2).
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open NeronModelInfra GoodReductionJacobian CerednikDrinfeld.QM
open HodgeLean.Foundations.Program
open HodgeLean.Foundations.Library.Families.ThetaAmpleComparison
open HodgeLean.Foundations.Library.Families.ComplexRosatiUnits
open scoped CategoryTheory.MonObj

namespace HodgeLean.Foundations.Library.Families.ComplexRosatiTranslateTools

variable {X : Over (Spec ↧ℂ)} [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]

/-- The coboundary `z ↦ exp(-π H(x', z))` that turns the factor of `t_x^* L ⊗ L^∨` into the
translation character of `x'`. Source: Birkenhake–Lange, *Complex Abelian Varieties*, 2nd ed.
(2004), Lemma 2.3.2 (citation not checked against the text); the private `correction` of
`ThetaAmpleTranslatedFactor` in degree one. -/
def translateCorrection (u : MarkedUniformization X) (Q : LinearMap.BilinForm ℤ (Fin u.rank → ℤ))
    (x' : b5_V (Fin u.rank → ℤ) u.filtration) (z : b5_V (Fin u.rank → ℤ) u.filtration) : ℂ :=
  Complex.exp (-(Real.pi * b5_H (Fin u.rank → ℤ) u.filtration u.weightOne Q x' z))

/-- The correction coboundary is entire.
Source: `b52_seedForPoint` (the linear form `π H(x', ·)`). -/
theorem translateCorrection_differentiable (u : MarkedUniformization X)
    (Q : LinearMap.BilinForm ℤ (Fin u.rank → ℤ)) (x' : b5_V (Fin u.rank → ℤ) u.filtration) :
    Differentiable ℂ (translateCorrection u Q x') :=
  (b52_seedForPoint (Fin u.rank → ℤ) u.filtration u.weightOne Q x').differentiable.neg.cexp

/-- The correction coboundary has no zero.
Source: Mathlib `Complex.exp_ne_zero`. -/
theorem translateCorrection_ne_zero (u : MarkedUniformization X)
    (Q : LinearMap.BilinForm ℤ (Fin u.rank → ℤ)) (x' z : b5_V (Fin u.rank → ℤ) u.filtration) :
    translateCorrection u Q x' z ≠ 0 :=
  Complex.exp_ne_zero _

/-- **The factor of `t_x^* L ⊗ L^∨`.** For the degree-one character factor `e`, the factor
`e l (z + x') · (e l z)⁻¹`, twisted by `translateCorrection`, is the translation character of `x'`.
Source: Birkenhake–Lange, *Complex Abelian Varieties*, 2nd ed. (2004), Lemma 2.3.2 (citation not
checked against the text); `b5_factor_add_right`, `b52_translationCharacter`. -/
theorem translate_factor_eq (u : MarkedUniformization X)
    (Q : LinearMap.BilinForm ℤ (Fin u.rank → ℤ)) (χ : AddChar (Fin u.rank → ℤ) ℂ)
    (x' : b5_V (Fin u.rank → ℤ) u.filtration) (l : Fin u.rank → ℤ)
    (z : b5_V (Fin u.rank → ℤ) u.filtration) :
    u.characterFactor Q χ 1 l (z + x') * (u.characterFactor Q χ 1 l z)⁻¹ *
        translateCorrection u Q x' (z + b5_lattice (Fin u.rank → ℤ) u.filtration l) /
          translateCorrection u Q x' z =
      b52_translationCharacter (Fin u.rank → ℤ) u.filtration u.weightOne Q 1 x' l := by
  have h0 := ComplexRosatiCocycleTools.characterFactor_ne_zero u Q χ 1 l z
  have hg0 := translateCorrection_ne_zero u Q x' z
  have hshift : u.characterFactor Q χ 1 l (z + x') = u.characterFactor Q χ 1 l z *
      Complex.exp (Real.pi * b5_H (Fin u.rank → ℤ) u.filtration u.weightOne Q
        (b5_lattice (Fin u.rank → ℤ) u.filtration l) x') := by
    unfold MarkedUniformization.characterFactor
    rw [pow_one, pow_one, b5_factor_add_right, mul_assoc]
  have hg : translateCorrection u Q x' (z + b5_lattice (Fin u.rank → ℤ) u.filtration l) =
      translateCorrection u Q x' z * Complex.exp (-(Real.pi * b5_H (Fin u.rank → ℤ) u.filtration
        u.weightOne Q x' (b5_lattice (Fin u.rank → ℤ) u.filtration l))) := by
    unfold translateCorrection
    rw [b5_H_add_right, mul_add, neg_add, Complex.exp_add]
  rw [hshift, hg]
  have hcancel : u.characterFactor Q χ 1 l z *
      Complex.exp (Real.pi * b5_H (Fin u.rank → ℤ) u.filtration u.weightOne Q
        (b5_lattice (Fin u.rank → ℤ) u.filtration l) x') * (u.characterFactor Q χ 1 l z)⁻¹ *
      (translateCorrection u Q x' z * Complex.exp (-(Real.pi * b5_H (Fin u.rank → ℤ) u.filtration
        u.weightOne Q x' (b5_lattice (Fin u.rank → ℤ) u.filtration l)))) /
          translateCorrection u Q x' z =
      Complex.exp (Real.pi * b5_H (Fin u.rank → ℤ) u.filtration u.weightOne Q
        (b5_lattice (Fin u.rank → ℤ) u.filtration l) x') *
        Complex.exp (-(Real.pi * b5_H (Fin u.rank → ℤ) u.filtration
          u.weightOne Q x' (b5_lattice (Fin u.rank → ℤ) u.filtration l))) := by
    field_simp
  rw [hcancel, ← Complex.exp_add]
  change _ = Complex.exp _
  congr 1
  push_cast
  ring

/-- **The translation character is unitary** for a Riemann form. Source: Birkenhake–Lange, *Complex
Abelian Varieties*, 2nd ed. (2004), §2.2 (citation not checked against the text);
`b52_translationCharacter_exp_im`, `b5_hermitian`. -/
theorem norm_translationCharacter (u : MarkedUniformization X)
    (Q : LinearMap.BilinForm ℤ (Fin u.rank → ℤ))
    (hQ : b2_IsRiemannForm (Fin u.rank → ℤ) u.filtration Q)
    (x' : b5_V (Fin u.rank → ℤ) u.filtration) (l : Fin u.rank → ℤ) :
    ‖b52_translationCharacter (Fin u.rank → ℤ) u.filtration u.weightOne Q 1 x' l‖ = 1 := by
  rw [b52_translationCharacter_exp_im _ _ _ _ (b5_hermitian _ _ u.weightOne Q hQ)]
  exact Complex.norm_exp_ofReal_mul_I _

/-- **Translation on complex points.** For a complex FLT polarised abelian scheme with the Yoneda
group object of its group law, the translation by a complex point `x` acts on complex points as left
multiplication by `x`.
Source: FLT port of anthropics/fermats-last-theorem at 6e837e75, `Polarisation.addMor`,
`RelativeGroupLaw.mul_natural` and `RelativeGroupLaw.overHomEquivSchemeHomOver_mul` (checked
against source). -/
theorem pointMap_translate {g d n : ℕ} (Y : PolarisedAbelianScheme g d n ℂ)
    (x : SchemeHomOver (𝟙 (Spec (CommRingCat.of ℂ))) Y.f) (p : ComplexPoint (Over.mk Y.f)) :
    letI := Y.L.grpObjOverMk
    Point.map (Over.homMk (U := Over.mk Y.f) (V := Over.mk Y.f) (translate Y x)
      (translate_over Y x)) p =
      (overHomEquivSchemeHomOver (Over.mk (𝟙 (Spec (CommRingCat.of ℂ)))) Y.f).symm x * p := by
  letI := Y.L.grpObjOverMk
  apply (overHomEquivSchemeHomOver (Over.mk (𝟙 (Spec (CommRingCat.of ℂ)))) Y.f).injective
  rw [Y.L.overHomEquivSchemeHomOver_mul, Equiv.apply_symm_apply]
  have hp : p.left ≫ Y.f = 𝟙 (Spec (CommRingCat.of ℂ)) := Over.w p
  have hc : x.1 ≫ Y.f = p.left ≫ Y.f := by rw [x.2, hp]
  have hψ : pullback.lift x.1 p.left hc ≫ (pullback.fst Y.f Y.f ≫ Y.f) = 𝟙 _ := by
    rw [pullback.lift_fst_assoc, x.2]
  have hnat := Y.L.mul_natural (pullback.fst Y.f Y.f ≫ Y.f) (𝟙 _) (pullback.lift x.1 p.left hc) hψ
    ⟨pullback.fst Y.f Y.f, rfl⟩ ⟨pullback.snd Y.f Y.f, pullback.condition.symm⟩
  have h1 : GoodReductionJacobian.schemeHomOverComp (pullback.lift x.1 p.left hc) hψ
      (⟨pullback.fst Y.f Y.f, rfl⟩ : SchemeHomOver (pullback.fst Y.f Y.f ≫ Y.f) Y.f) = x :=
    Subtype.ext (pullback.lift_fst _ _ _)
  have h2 : GoodReductionJacobian.schemeHomOverComp (pullback.lift x.1 p.left hc) hψ
      (⟨pullback.snd Y.f Y.f, pullback.condition.symm⟩ :
        SchemeHomOver (pullback.fst Y.f Y.f ≫ Y.f) Y.f) =
      overHomEquivSchemeHomOver (Over.mk (𝟙 (Spec (CommRingCat.of ℂ)))) Y.f p :=
    Subtype.ext (pullback.lift_snd _ _ _)
  rw [h1, h2] at hnat
  refine Eq.trans ?_ hnat
  apply Subtype.ext
  change p.left ≫ translate Y x = pullback.lift x.1 p.left hc ≫ Polarisation.addMor Y.f Y.L
  rw [ComplexRosatiUnits.translate, ← Category.assoc]
  congr 1
  apply pullback.hom_ext
  · rw [Category.assoc, pullback.lift_fst, pullback.lift_fst, ← Category.assoc, hp]
    exact Category.id_comp _
  · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd]
    exact Category.comp_id _

/-- Equal values of `exp(2πi ·)` on two reals differ by an integer.
Source: Mathlib `Complex.exp_eq_exp_iff_exists_int`. -/
theorem exists_int_of_exp_eq {a b : ℝ}
    (h : Complex.exp (((2 * Real.pi * ((1 : ℕ) : ℝ) * a : ℝ) : ℂ) * Complex.I) =
      Complex.exp (((2 * Real.pi * ((1 : ℕ) : ℝ) * b : ℝ) : ℂ) * Complex.I)) :
    ∃ n : ℤ, a = b + n := by
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp h
  refine ⟨n, ?_⟩
  have him := congrArg Complex.im hn
  simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    Complex.add_im, Complex.intCast_re, Complex.intCast_im, Complex.mul_re, Complex.re_ofNat,
    Complex.im_ofNat, mul_zero, mul_one, zero_mul, add_zero, sub_zero, zero_add, Nat.cast_one]
    at him
  have hpi : (2 * Real.pi) ≠ 0 := by positivity
  apply mul_left_cancel₀ hpi
  linear_combination him

/-- A real number whose real multiples are all integers is zero.
Source: elementary (take the multiple `1 / (2 D)`). -/
theorem eq_zero_of_forall_mul_int {D : ℝ} (h : ∀ t : ℝ, ∃ n : ℤ, t * D = n) : D = 0 := by
  by_contra hD
  obtain ⟨n, hn⟩ := h (1 / (2 * D))
  have h2 : ((2 * n : ℤ) : ℝ) = 1 := by
    push_cast
    rw [← hn]
    field_simp
  have h3 : (2 * n : ℤ) = 1 := by exact_mod_cast h2
  omega

/-- **Integrality plus linearity.** If the translation characters satisfy
`ψ_{x'} (T l) = ψ_{ρ x'} l` for every `x'` and `l`, then `Im H(λ_{T l}, x') = Im H(λ_l, ρ x')`: the
difference is an integer, and it is real-linear in `x'`. Source: `b52_translationCharacter_exp_im`,
`b52_H_real_bilinear`. -/
theorem im_H_eq_of_translationCharacter (u : MarkedUniformization X)
    (Q : LinearMap.BilinForm ℤ (Fin u.rank → ℤ))
    (hQ : b2_IsRiemannForm (Fin u.rank → ℤ) u.filtration Q)
    (ρ : b5_V (Fin u.rank → ℤ) u.filtration →ₗ[ℂ] b5_V (Fin u.rank → ℤ) u.filtration)
    (T : (Fin u.rank → ℤ) →ₗ[ℤ] (Fin u.rank → ℤ))
    (hchar : ∀ (x' : b5_V (Fin u.rank → ℤ) u.filtration) (l : Fin u.rank → ℤ),
      b52_translationCharacter (Fin u.rank → ℤ) u.filtration u.weightOne Q 1 x' (T l) =
        b52_translationCharacter (Fin u.rank → ℤ) u.filtration u.weightOne Q 1 (ρ x') l)
    (l : Fin u.rank → ℤ) (x' : b5_V (Fin u.rank → ℤ) u.filtration) :
    (b5_H (Fin u.rank → ℤ) u.filtration u.weightOne Q
        (b5_lattice (Fin u.rank → ℤ) u.filtration (T l)) x').im =
      (b5_H (Fin u.rank → ℤ) u.filtration u.weightOne Q
        (b5_lattice (Fin u.rank → ℤ) u.filtration l) (ρ x')).im := by
  have hherm := b5_hermitian _ _ u.weightOne Q hQ
  have hbil := b52_H_real_bilinear (Fin u.rank → ℤ) u.filtration u.weightOne Q
  have key : ∀ t : ℝ, ∃ n : ℤ, t * ((b5_H (Fin u.rank → ℤ) u.filtration u.weightOne Q
      (b5_lattice (Fin u.rank → ℤ) u.filtration (T l)) x').im -
        (b5_H (Fin u.rank → ℤ) u.filtration u.weightOne Q
          (b5_lattice (Fin u.rank → ℤ) u.filtration l) (ρ x')).im) = n := by
    intro t
    have h := hchar (t • x') l
    rw [b52_translationCharacter_exp_im _ _ _ _ hherm,
      b52_translationCharacter_exp_im _ _ _ _ hherm] at h
    obtain ⟨n, hn⟩ := exists_int_of_exp_eq h
    refine ⟨n, ?_⟩
    rw [LinearMap.map_smul_of_tower, hbil.smul_right, hbil.smul_right, Complex.smul_im,
      Complex.smul_im, smul_eq_mul, smul_eq_mul] at hn
    linear_combination hn
  linear_combination eq_zero_of_forall_mul_int key

/-- **Adjointness from translation characters.** If `ψ_{x'} ∘ T = ψ_{ρ x'}` for every `x'`, where
`ρ` carries `λ_m` to `λ_{T' m}`, then `Q (T' l) m = Q l (T m)` for the Riemann form `Q`. Source:
`b5_imaginary_lattice`, `b5_hermitian`. -/
theorem bilin_adjoint_of_translationCharacter (u : MarkedUniformization X)
    (Q : LinearMap.BilinForm ℤ (Fin u.rank → ℤ))
    (hQ : b2_IsRiemannForm (Fin u.rank → ℤ) u.filtration Q)
    (ρ : b5_V (Fin u.rank → ℤ) u.filtration →ₗ[ℂ] b5_V (Fin u.rank → ℤ) u.filtration)
    (T T' : (Fin u.rank → ℤ) →ₗ[ℤ] (Fin u.rank → ℤ))
    (hT' : ∀ m, ρ (b5_lattice (Fin u.rank → ℤ) u.filtration m) =
      b5_lattice (Fin u.rank → ℤ) u.filtration (T' m))
    (hchar : ∀ (x' : b5_V (Fin u.rank → ℤ) u.filtration) (l : Fin u.rank → ℤ),
      b52_translationCharacter (Fin u.rank → ℤ) u.filtration u.weightOne Q 1 x' (T l) =
        b52_translationCharacter (Fin u.rank → ℤ) u.filtration u.weightOne Q 1 (ρ x') l)
    (l m : Fin u.rank → ℤ) : Q (T' l) m = Q l (T m) := by
  have hlat := b5_imaginary_lattice (Fin u.rank → ℤ) u.filtration u.weightOne Q hQ
  have hanti : ∀ a c : Fin u.rank → ℤ, (Q a c : ℝ) = -(Q c a : ℝ) := by
    intro a c
    rw [← hlat, ← hlat, ← b5_hermitian _ _ u.weightOne Q hQ
      (b5_lattice (Fin u.rank → ℤ) u.filtration a) (b5_lattice (Fin u.rank → ℤ) u.filtration c),
      Complex.star_def, Complex.conj_im]
  have h1 : (Q (T m) l : ℝ) = Q m (T' l) := by
    rw [← hlat, ← hlat, ← hT']
    exact im_H_eq_of_translationCharacter u Q hQ ρ T hchar m _
  have h2 : (Q (T' l) m : ℝ) = Q l (T m) := by
    rw [hanti (T' l) m, ← h1, hanti (T m) l, neg_neg]
  exact_mod_cast h2

end HodgeLean.Foundations.Library.Families.ComplexRosatiTranslateTools

end

#print axioms HodgeLean.Foundations.Library.Families.ComplexRosatiTranslateTools.translate_factor_eq
#print axioms HodgeLean.Foundations.Library.Families.ComplexRosatiTranslateTools.norm_translationCharacter
#print axioms HodgeLean.Foundations.Library.Families.ComplexRosatiTranslateTools.pointMap_translate
#print axioms HodgeLean.Foundations.Library.Families.ComplexRosatiTranslateTools.bilin_adjoint_of_translationCharacter
