module

public import HodgeLean.Foundations.Library.Families.ThetaAppellHumbertClassification
public import HodgeLean.Foundations.Program.TorusAlgebraizationB52TwistedTranslation
import HodgeLean.Foundations.Program.TorusAlgebraization
import HodgeLean.Foundations.Program.TorusAlgebraizationB52CharacterRealization

/-! # Removing the character twist on a common translated cover -/

public section

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open HodgeLean.Foundations.Analytic HodgeLean.Foundations.AutomorphyLineBundle
open HodgeLean.Foundations.LefschetzOneOne HodgeLean.Foundations.Program
open HodgeLean.Foundations.Library.Families.PolarisedAbelianSchemeOfGrpObj
open scoped TensorProduct

namespace HodgeLean.Foundations.Library.Families.ThetaAmpleComparison

variable {X : Over (Spec ↧ℂ)} [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (u : MarkedUniformization X)

variable (Q : LinearMap.BilinForm ℤ (Fin u.rank → ℤ)) (k : ℕ)
    (a : b5_V (Fin u.rank → ℤ) u.filtration) (χ : AddChar (Fin u.rank → ℤ) ℂ)

local notation "Λ" => (Fin u.rank → ℤ)
local notation "V" => (b5_V (Fin u.rank → ℤ) u.filtration)

private def correction (z : V) : ℂ :=
  Complex.exp (-((k : ℂ) * Real.pi * b5_H Λ u.filtration u.weightOne Q a z))

private theorem correction_ne_zero (z : V) : correction u Q k a z ≠ 0 :=
  Complex.exp_ne_zero _

private theorem correction_holomorphic :
    Differentiable ℂ (fun z : V ↦ correction u Q k a z) := by
  simpa only [correction, b52_seedForPoint_apply, mul_assoc, Pi.neg_apply] using
    (((b52_seedForPoint Λ u.filtration u.weightOne Q a).differentiable.const_mul (k : ℂ)).neg.cexp)

private theorem correction_factor
    (hχ : k • χ + b52_translationCharacter Λ u.filtration u.weightOne Q k a = 0)
    (l : Λ) (z : V) :
    correction u Q k a (z + b5_lattice Λ u.filtration l) *
        ((k • χ) l * b5_factor Λ u.filtration u.weightOne Q l (z + a) ^ k) =
      b5_factor Λ u.filtration u.weightOne Q l z ^ k * correction u Q k a z := by
  let B := b5_H Λ u.filtration u.weightOne Q
  let period := b5_lattice Λ u.filtration l
  have hcross : Complex.exp (-((k : ℂ) * Real.pi * B a period)) *
      Complex.exp (Real.pi * B period a) ^ k =
        b52_translationCharacter Λ u.filtration u.weightOne Q k a l := by
    rw [← Complex.exp_nat_mul, ← Complex.exp_add]
    change Complex.exp _ = Complex.exp _
    congr 1
    ring
  have hchar : (k • χ) l * b52_translationCharacter Λ u.filtration u.weightOne Q k a l = 1 :=
    congrArg (fun ψ : AddChar Λ ℂ ↦ ψ l) hχ
  unfold correction
  rw [b5_factor_add_right, mul_pow, b5_H_add_right, mul_add, neg_add, Complex.exp_add]
  calc
    _ = ((k • χ) l * (Complex.exp (-((k : ℂ) * Real.pi * B a period)) *
          Complex.exp (Real.pi * B period a) ^ k)) *
          (b5_factor Λ u.filtration u.weightOne Q l z ^ k * correction u Q k a z) := by
      unfold correction
      ring
    _ = _ := by rw [hcross, hchar, one_mul, correction]

private def translatedDomainEquiv (U : Opens (ComplexPoint X)) : u.domain a U ≃ u.domain 0 U where
  toFun z := ⟨z.val + a, by
    change u.cover (z.val + a + 0) ∈ U
    rw [add_zero]
    exact z.2⟩
  invFun z := ⟨z.val - a, by
    change u.cover (z.val - a + a) ∈ U
    have hz : u.cover (z.val + 0) ∈ U := z.2
    simpa only [sub_add_cancel, add_zero] using hz⟩
  left_inv z := Subtype.ext (add_sub_cancel_right z.val a)
  right_inv z := Subtype.ext (sub_add_cancel z.val a)

private theorem translatedDomainEquiv_shift (U : Opens (ComplexPoint X))
    (l : Λ) (z : u.domain a U) :
    translatedDomainEquiv u a U (u.shift l z) =
      u.shift l (translatedDomainEquiv u a U z) :=
  Subtype.ext (add_right_comm _ _ _)

private def translateSectionsOn (U : Opens (ComplexPoint X))
    (hχ : k • χ + b52_translationCharacter Λ u.filtration u.weightOne Q k a = 0) :
    u.characterSectionsOn Q χ k U ≃ₗ[ℂ] u.factorSectionsOn Q k a U := by
  let e := translatedDomainEquiv u a U
  let g := correction u Q k a
  have hg := correction_ne_zero u Q k a
  let fwd (s : u.characterSectionsOn Q χ k U) : u.factorSectionsOn Q k a U := by
    refine ⟨fun z ↦ g z.val * s.val (e z), ?_, ?_⟩
    · obtain ⟨G, hG, hEq⟩ := s.property.1
      refine ⟨fun z ↦ g z * G (z + a), ?_, fun z ↦ congrArg (g z.val * ·) (hEq (e z))⟩
      exact (correction_holomorphic u Q k a).differentiableOn.mul
        (hG.comp (differentiable_id.add_const a).differentiableOn (fun z hz ↦ (e ⟨z, hz⟩).2))
    · intro l z
      change g (z.val + b5_lattice Λ u.filtration l) *
        s.val (translatedDomainEquiv u a U (u.shift l z)) = _
      rw [translatedDomainEquiv_shift u a U l z, s.property.2, ← mul_assoc]
      change (correction u Q k a (z.val + b5_lattice Λ u.filtration l) *
          ((k • χ) l * b5_factor Λ u.filtration u.weightOne Q l (z.val + a) ^ k)) *
        s.val (e z) = b5_factor Λ u.filtration u.weightOne Q l z.val ^ k * (g z.val * s.val (e z))
      rw [correction_factor u Q k a χ hχ, mul_assoc]
  let bwd (s : u.factorSectionsOn Q k a U) : u.characterSectionsOn Q χ k U := by
    refine ⟨fun w ↦ (g (e.symm w).val)⁻¹ * s.val (e.symm w), ?_, ?_⟩
    · obtain ⟨G, hG, hEq⟩ := s.property.1
      refine ⟨fun z ↦ (g (z - a))⁻¹ * G (z - a), ?_,
        fun z ↦ congrArg ((g (e.symm z).val)⁻¹ * ·) (hEq (e.symm z))⟩
      exact (((correction_holomorphic u Q k a).inv hg).differentiableOn.mul
        hG).comp (differentiable_id.sub_const a).differentiableOn
        (fun z hz ↦ (e.symm ⟨z, hz⟩).2)
    · intro l w
      let z := e.symm w
      have hez : e z = w := e.apply_symm_apply w
      have hshift : e.symm (u.shift l w) = u.shift l z := by
        apply e.injective
        exact (e.apply_symm_apply _).trans (by rw [translatedDomainEquiv_shift u a U l z, hez])
      change (g (e.symm (u.shift l w)).val)⁻¹ * s.val (e.symm (u.shift l w)) = _
      rw [hshift, s.property.2]
      let period := b5_lattice Λ u.filtration l
      let factor := b5_factor Λ u.filtration u.weightOne Q
      have h : g (z.val + period) * ((k • χ) l * factor l (z.val + a) ^ k) =
          factor l z.val ^ k * g z.val := correction_factor u Q k a χ hχ l z.val
      have hw : w.val = z.val + a := (congrArg Subtype.val hez).symm
      change (g (z.val + b5_lattice Λ u.filtration l))⁻¹ *
          (b5_factor Λ u.filtration u.weightOne Q l z.val ^ k * s.val z) =
        ((k • χ) l * b5_factor Λ u.filtration u.weightOne Q l w.val ^ k) *
          ((g z.val)⁻¹ * s.val z)
      rw [hw]
      change (g (z.val + period))⁻¹ * (factor l z.val ^ k * s.val z) =
        ((k • χ) l * factor l (z.val + a) ^ k) * ((g z.val)⁻¹ * s.val z)
      have hgShift : g (z.val + period) ≠ 0 := hg _
      have hgBase : g z.val ≠ 0 := hg _
      apply mul_left_cancel₀ hgShift
      rw [← mul_assoc, mul_inv_cancel₀ hgShift, one_mul, ← mul_assoc, h,
        mul_assoc, ← mul_assoc (g z.val), mul_inv_cancel₀ hgBase, one_mul]
  exact
    { toFun := fwd
      invFun := bwd
      left_inv := fun s ↦ Subtype.ext (funext fun z ↦ by
        change (g (e.symm z).val)⁻¹ * (g (e.symm z).val * s.val (e (e.symm z))) = s.val z
        rw [e.apply_symm_apply, ← mul_assoc, inv_mul_cancel₀ (hg _), one_mul])
      right_inv := fun s ↦ Subtype.ext (funext fun z ↦ by
        change g z.val * ((g (e.symm (e z)).val)⁻¹ * s.val (e.symm (e z))) = s.val z
        rw [e.symm_apply_apply, ← mul_assoc, mul_inv_cancel₀ (hg _), one_mul])
      map_add' := fun s t ↦ Subtype.ext (funext fun z ↦ mul_add (g z.val) (s.val (e z)) (t.val (e z)))
      map_smul' := fun c s ↦ Subtype.ext (funext fun z ↦ mul_left_comm (g z.val) c (s.val (e z))) }

private def translateFactorCoordinates (L : X.left.Modules)
    (h : HasCharacterFactorCoordinates X L u Q χ k)
    (hχ : k • χ + b52_translationCharacter Λ u.filtration u.weightOne Q k a = 0) :
    HasFactorCoordinates X L u Q k a where
  sections U := (h.sections U).trans (translateSectionsOn u Q k a χ U hχ).toAddEquiv
  restrict {U W} hi s z := by
    let w := translatedDomainEquiv u a W z
    change correction u Q k a z.val *
        (h.sections W (((analytifyModules X).obj L).val.map (homOfLE hi).op s)).val w =
      correction u Q k a z.val * (h.sections U s).val ⟨w.val, hi w.2⟩
    rw [h.restrict hi s w]
  smul U g s z := by
    let w := translatedDomainEquiv u a U z
    let scalar := (show (f4_analytification X).atlas.holSubring (U : Set (ComplexPoint X)) from g).val
    change correction u Q k a z.val * (h.sections U (g • s)).val w =
      scalar ⟨u.cover (z.val + a), z.2⟩ * (correction u Q k a z.val * (h.sections U s).val w)
    have heval : (⟨u.cover (w.val + 0), w.2⟩ : U) = ⟨u.cover (z.val + a), z.2⟩ := by
      apply Subtype.ext
      exact congrArg u.cover (add_zero (z.val + a))
    rw [h.smul U g s w, heval, mul_left_comm]

namespace ThetaAmpleTranslatedFactor

/-- Reverse the common translation and carry the coordinates across the actual line isomorphism.
Source: Birkenhake–Lange, *Complex Abelian Varieties*, 2nd ed. (2004), Lem. 2.4.5
(checked against source). -/
def originalCoverCoordinates {M L : X.left.Modules} (i : M ≅ L)
    (h : HasFactorCoordinates X M u Q k a)
    (hχ : k • χ + b52_translationCharacter Λ u.filtration u.weightOne Q k a = 0) :
    HasCharacterFactorCoordinates X L u Q χ k := by
  let j := (analytifyModules X).mapIso i.symm
  let atOpen (U : Opens (ComplexPoint X)) :=
    (SheafOfModules.evaluation (analyticRing X) (op U)).mapIso j
  let e (U : Opens (ComplexPoint X)) :
      ((analytifyModules X).obj L).val.obj (op U) ≃ₗ[(analyticRing X).obj.obj (op U)]
        ((analytifyModules X).obj M).val.obj (op U) :=
    LinearEquiv.ofBijective (atOpen U).hom.hom (ConcreteCategory.bijective_of_isIso (atOpen U).hom)
  refine
    { sections := fun U ↦ (e U).toAddEquiv.trans
        ((h.sections U).trans (translateSectionsOn u Q k a χ U hχ).symm.toAddEquiv)
      restrict := ?_
      smul := ?_ }
  · intro U W hi s z
    let w := (translatedDomainEquiv u a W).symm z
    have hj := DFunLike.congr_fun
      (congrArg ModuleCat.Hom.hom (j.hom.val.naturality (homOfLE hi).op)) s
    change e W (((analytifyModules X).obj L).val.map (homOfLE hi).op s) =
      ((analytifyModules X).obj M).val.map (homOfLE hi).op (e U s) at hj
    change (correction u Q k a w.val)⁻¹ * (h.sections W
      (e W (((analytifyModules X).obj L).val.map (homOfLE hi).op s))).val w =
      (correction u Q k a w.val)⁻¹ * (h.sections U (e U s)).val ⟨w.val, hi w.2⟩
    rw [hj]
    exact congrArg ((correction u Q k a w.val)⁻¹ * ·) (h.restrict hi (e U s) w)
  · intro U g s z
    let w := (translatedDomainEquiv u a U).symm z
    have hw : (⟨u.cover (w.val + a), w.2⟩ : U) = ⟨u.cover (z.val + 0), z.2⟩ :=
      Subtype.ext (congrArg u.cover ((sub_add_cancel z.val a).trans (add_zero _).symm))
    change (correction u Q k a w.val)⁻¹ * (h.sections U (e U (g • s))).val w =
      _ * ((correction u Q k a w.val)⁻¹ * (h.sections U (e U s)).val w)
    have hs : e U (g • s) = g • e U s := (e U).map_smul g s
    rw [hs, h.smul U g (e U s) w, hw, mul_left_comm]

end ThetaAmpleTranslatedFactor

/-- In a fixed uniformization, one translated cover uses the standard positive factor for the
ample line and its third power.
Source: Birkenhake–Lange, *Complex Abelian Varieties*, 2nd ed. (2004), Thm. 2.2.3,
Lemmas 2.4.5 and 2.4.7 and Props. 2.4.8 and 4.5.2 (checked against source). -/
theorem exists_positiveTranslatedFactor (hAppellHumbert : PositiveAppellHumbertClassification)
    (L : X.left.Modules) (hL : Scheme.Modules.IsInvertible L) (hAmp : IsAmpleBySections L X.hom) :
    ∃ (Q : LinearMap.BilinForm ℤ Λ) (a : V),
      b2_IsRiemannForm Λ u.filtration Q ∧
      Nonempty (HasFactorCoordinates X L u Q 1 a) ∧
      Nonempty (HasFactorCoordinates X (L.tensorPow 3) u Q 3 a) := by
  obtain ⟨Q, χ, hQ, hχ, ⟨hFirst⟩, ⟨hCube⟩⟩ := hAppellHumbert X L hL hAmp u
  have hUnit (l : Λ) : ‖(-χ) l‖ = 1 := by
    simp only [AddChar.neg_apply', norm_inv, hχ, inv_one]
  obtain ⟨a, ha⟩ := b52_translationCharacter_surjective_unitary Λ u.filtration u.weightOne Q
    (b5_hermitian Λ u.filtration u.weightOne Q hQ) (b5_positive Λ u.filtration u.weightOne Q hQ)
    1 one_ne_zero (-χ) hUnit
  have h1 : 1 • χ + b52_translationCharacter Λ u.filtration u.weightOne Q 1 a = 0 := by
    rw [one_nsmul, ha, add_neg_cancel]
  have h3 : 3 • χ + b52_translationCharacter Λ u.filtration u.weightOne Q 3 a = 0 := by
    rw [← Nat.one_mul 3, b52_translationCharacter_mul_degree, ha, Nat.one_mul,
      ← smul_add, add_neg_cancel, smul_zero]
  exact ⟨Q, a, hQ, ⟨translateFactorCoordinates u Q 1 a χ L hFirst h1⟩,
    ⟨translateFactorCoordinates u Q 3 a χ (L.tensorPow 3) hCube h3⟩⟩

end HodgeLean.Foundations.Library.Families.ThetaAmpleComparison

#print axioms HodgeLean.Foundations.Library.Families.ThetaAmpleComparison.exists_positiveTranslatedFactor

#print axioms HodgeLean.Foundations.Library.Families.ThetaAmpleComparison.ThetaAmpleTranslatedFactor.originalCoverCoordinates
