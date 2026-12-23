module

public import HodgeLean.Foundations.Library.Families.ComplexRosatiCocycleStepsProofs

/-! # Steps of the Rosati units R2, R4 and R5: general statements

Named general statements that the bodies of R2, R4 and R5 in `ComplexRosatiUnitsProofs` reduce to:
* R4(a) `exists_ratio_of_hasCocycleCoordinates`: two cocycle coordinate systems of one invertible
  module differ by an entire nowhere-zero coboundary;
* R5(a) `nonempty_analytify_tensor_iso`: analytification commutes with `⊗` of invertible modules;
* R5(b)(i) `exists_tensor_frame_pure`: the sheafified tensor product of two framed modules is framed
  by the pure tensor of the frame sections;
* R5(b) `hasCocycleCoordinates_of_analyticTensor`, R5(c)
  `hasCocycleCoordinates_of_analyticTensor_unit`: cocycle coordinates of an analytic tensor product
  and of an analytic tensor inverse;
* R2(b) `exists_hasCocycleCoordinates`: every invertible module has cocycle coordinates for some
  holomorphic nowhere-zero factor;
* R2(a) `exists_pullback_ratio`: analytification versus pullback, as a coboundary between a factor
  of `φ^* M` and the pulled-back factor.
Claimed: implication from the hypotheses of each statement to its conclusion, for every smooth
projective integral complex variety with a marked uniformization. Not claimed: anything for
factors that are not holomorphic and nowhere zero in the cover variable (false in general).
-/

@[expose] public section

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory MonoidalCategory Opposite TopologicalSpace
open HodgeLean.Foundations.Analytic HodgeLean.Foundations.AutomorphyLineBundle
open HodgeLean.Foundations.LefschetzOneOne HodgeLean.Foundations.Program
open HodgeLean.Foundations.Library.Families.ThetaAmpleComparison

namespace HodgeLean.Foundations.Library.Families.ComplexRosatiCocycleSteps

/-- R4(a). Two cocycle coordinate systems of one invertible module, for factors holomorphic and
nowhere zero in `z`, differ by an entire nowhere-zero function `f` with
`f (z + λ_l) · e₁ l z = e₂ l z · f z`: on a frame `t`, `f` is the ratio of the two coordinates of
`t`, which does not depend on the frame and glues over the cover. Source: Birkenhake–Lange, *Complex
Abelian Varieties*, 2nd ed. (2004), §2.1 (factors of automorphy of isomorphic bundles differ by a
coboundary `f (z + λ) / f z`), citation not checked against the text. -/
theorem exists_ratio_of_hasCocycleCoordinates {X : Over (Spec ↧ℂ)} [IsIntegral X.left]
    [Smooth X.hom] [IsProjective X.hom] (u : MarkedUniformization X) {M : X.left.Modules}
    (hM : Scheme.Modules.IsInvertible M)
    {e₁ e₂ : (Fin u.rank → ℤ) → b5_V (Fin u.rank → ℤ) u.filtration → ℂ}
    (he₁ : ∀ l, Differentiable ℂ (e₁ l)) (he₁0 : ∀ l z, e₁ l z ≠ 0)
    (he₂ : ∀ l, Differentiable ℂ (e₂ l)) (he₂0 : ∀ l z, e₂ l z ≠ 0)
    (c₁ : HasCocycleCoordinates X M u e₁) (c₂ : HasCocycleCoordinates X M u e₂) :
    ∃ f : b5_V (Fin u.rank → ℤ) u.filtration → ℂ, Differentiable ℂ f ∧ (∀ z, f z ≠ 0) ∧
      ∀ l z, f (z + b5_lattice (Fin u.rank → ℤ) u.filtration l) * e₁ l z = e₂ l z * f z :=
  ComplexRosatiCocycleStepsProofs.exists_ratio_of_hasCocycleCoordinates_aux u hM he₁ he₁0 he₂ he₂0
    c₁ c₂

example : ∃ f : (Fin 1 → ℂ) → ℂ, Differentiable ℂ f ∧ (∀ z, f z ≠ 0) ∧
    ∀ z : Fin 1 → ℂ, f z * 1 = 1 * f z :=
  ⟨fun _ ↦ 1, differentiable_const _, fun _ ↦ one_ne_zero, fun _ ↦ (mul_one _).trans (one_mul _).symm⟩

/-- R5(a). Analytification commutes with the tensor product of two invertible modules: the
analytified `M ⊗ N` is the analytic tensor product of the analytified modules. Source: Serre,
*Géométrie algébrique et géométrie analytique*, Ann. Inst. Fourier 6 (1956), §3 (analytification
commutes with tensor products of coherent sheaves), citation not checked against the text;
`analytifyTensorIso` (the same comparison for the line tensor `Picard.LineBundles.tensor`). -/
theorem nonempty_analytify_tensor_iso {X : Over (Spec ↧ℂ)} [IsIntegral X.left]
    [Smooth X.hom] [IsProjective X.hom] {M N : X.left.Modules}
    (hM : Scheme.Modules.IsInvertible M) (hN : Scheme.Modules.IsInvertible N) :
    Nonempty ((analytifyModules X).obj (M ⊗ N) ≅
      analyticTensor X ((analytifyModules X).obj M) ((analytifyModules X).obj N)) :=
  ComplexRosatiCocycleStepsProofs.nonempty_analytify_tensor_iso_aux hM hN

example {X : Over (Spec ↧ℂ)} [IsIntegral X.left]
    [Smooth X.hom] [IsProjective X.hom] (M : X.left.Modules) :
    (analytifyModules X).obj M ≅ (analytifyModules X).obj M := Iso.refl _

/-- R5(b)(i). The sheafified tensor product of two modules that have frames on an open `U` has a
frame on `U` whose frame section is the pure tensor of the two frame sections. Source: Stacks
Project, Tag 01CR and Tag 01CB (a tensor product of two invertible modules is invertible;
sheafification commutes with restriction to an open), citation not checked against the text;
Hartshorne, *Algebraic Geometry* (1977), II.5 (tensor product of locally free sheaves), citation not
checked against the text. -/
theorem exists_tensor_frame_pure {T : TopCat.{u}} {R : TopCat.Sheaf CommRingCat.{u} T}
    {M N : SheafOfModules.{u} (RingedTensor.scalarSheaf R)} {U : Opens T}
    (eM : M.over U ≅ SheafOfModules.unit ((RingedTensor.scalarSheaf R).over U))
    (eN : N.over U ≅ SheafOfModules.unit ((RingedTensor.scalarSheaf R).over U)) :
    ∃ e : (RingedTensor.tensor R M N).over U ≅
        SheafOfModules.unit ((RingedTensor.scalarSheaf R).over U),
      localFrameSection e =
        RingedTensor.pure R M N U (localFrameSection eM) (localFrameSection eN) :=
  ComplexRosatiCocycleStepsProofs.exists_tensor_frame_pure_aux eM eN

/-- R5(b). An analytic module isomorphic to the analytic tensor product of two invertible modules with
cocycle coordinates, for factors holomorphic and nowhere zero in `z`, has cocycle coordinates for the
product factor. Source: Birkenhake–Lange, *Complex Abelian Varieties*, 2nd ed. (2004), §2.1 (the
factor of automorphy of a tensor product of line bundles is the product of the factors), citation not
checked against the text. -/
theorem hasCocycleCoordinates_of_analyticTensor {X : Over (Spec ↧ℂ)} [IsIntegral X.left]
    [Smooth X.hom] [IsProjective X.hom] (u : MarkedUniformization X)
    {M N P : X.left.Modules} (hM : Scheme.Modules.IsInvertible M)
    (hN : Scheme.Modules.IsInvertible N)
    (ψ : (analytifyModules X).obj P ≅
      analyticTensor X ((analytifyModules X).obj M) ((analytifyModules X).obj N))
    {e e' : (Fin u.rank → ℤ) → b5_V (Fin u.rank → ℤ) u.filtration → ℂ}
    (he : ∀ l, Differentiable ℂ (e l)) (he0 : ∀ l z, e l z ≠ 0)
    (he' : ∀ l, Differentiable ℂ (e' l)) (he0' : ∀ l z, e' l z ≠ 0)
    (hcM : HasCocycleCoordinates X M u e) (hcN : HasCocycleCoordinates X N u e') :
    Nonempty (HasCocycleCoordinates X P u (fun l z ↦ e l z * e' l z)) :=
  ComplexRosatiCocycleStepsProofs.hasCocycleCoordinates_of_analyticTensor_aux u hM hN ψ he he0 he' he0' hcM hcN

example (a b : ℂ) (ha : a ≠ 0) (hb : b ≠ 0) : a * b ≠ 0 := mul_ne_zero ha hb

/-- R5(c). An invertible module whose analytic tensor product with an invertible module with cocycle
coordinates is the analytified unit has cocycle coordinates for the inverse factor, when the factor
is holomorphic and nowhere zero in `z`. Source: Birkenhake–Lange, *Complex Abelian Varieties*, 2nd
ed. (2004), §2.1 (the factor of automorphy of the inverse line bundle is the inverse factor),
citation not checked against the text. -/
theorem hasCocycleCoordinates_of_analyticTensor_unit {X : Over (Spec ↧ℂ)} [IsIntegral X.left]
    [Smooth X.hom] [IsProjective X.hom]
    (u : MarkedUniformization X) {M P : X.left.Modules} (hM : Scheme.Modules.IsInvertible M)
    (hP : Scheme.Modules.IsInvertible P)
    (ψ : analyticTensor X ((analytifyModules X).obj M) ((analytifyModules X).obj P) ≅
      (analytifyModules X).obj (𝟙_ X.left.Modules))
    {e : (Fin u.rank → ℤ) → b5_V (Fin u.rank → ℤ) u.filtration → ℂ}
    (he : ∀ l, Differentiable ℂ (e l)) (he0 : ∀ l z, e l z ≠ 0)
    (hc : HasCocycleCoordinates X M u e) :
    Nonempty (HasCocycleCoordinates X P u (fun l z ↦ (e l z)⁻¹)) :=
  ComplexRosatiCocycleStepsProofs.hasCocycleCoordinates_of_analyticTensor_unit_aux u hM hP ψ he he0 hc

example (a : ℂ) (ha : a ≠ 0) : a⁻¹ ≠ 0 := inv_ne_zero ha

/-- R2(b). Every invertible module has cocycle coordinates for some factor holomorphic and nowhere
zero in `z`: its analytic line pulls back to a trivial line on the cover, and a global frame there
gives the factor. Source: Birkenhake–Lange, *Complex Abelian Varieties*, 2nd ed. (2004), §1.1 and
Appendix B (`H¹(V, 𝒪_V^*) = 0`, so every line bundle on `V/Λ` comes from a factor of automorphy),
citation not checked against the text. -/
theorem exists_hasCocycleCoordinates {X : Over (Spec ↧ℂ)} [IsIntegral X.left]
    [Smooth X.hom] [IsProjective X.hom] (u : MarkedUniformization X)
    {M : X.left.Modules} (hM : Scheme.Modules.IsInvertible M) :
    ∃ e : (Fin u.rank → ℤ) → b5_V (Fin u.rank → ℤ) u.filtration → ℂ,
      (∀ l, Differentiable ℂ (e l)) ∧ (∀ l z, e l z ≠ 0) ∧
        Nonempty (HasCocycleCoordinates X M u e) :=
  ComplexRosatiCocycleStepsProofs.exists_hasCocycleCoordinates_aux u hM

example : Differentiable ℂ (fun _ : Fin 1 → ℂ ↦ (1 : ℂ)) := differentiable_const _

/-- R2(a). Analytification versus pullback, in factor form. If `M` has cocycle coordinates for `e` and
`φ^* M` has cocycle coordinates for `e'` (both holomorphic and nowhere zero in `z`), then `e'` is
cohomologous to the pulled-back factor `(l, z) ↦ e (T l) (ρ z + c)` along the affine lift of `φ`.
Source: Birkenhake–Lange, *Complex Abelian Varieties*, 2nd ed. (2004), §2.1 and Lemma 2.3.2 (pullback
of factors of automorphy; equivalent factors give isomorphic bundles), citation not checked against
the text. -/
theorem exists_pullback_ratio {X : Over (Spec ↧ℂ)} [IsIntegral X.left]
    [Smooth X.hom] [IsProjective X.hom] (u : MarkedUniformization X) (φ : X ⟶ X)
    (ρ : b5_V (Fin u.rank → ℤ) u.filtration →ₗ[ℂ] b5_V (Fin u.rank → ℤ) u.filtration)
    (c : b5_V (Fin u.rank → ℤ) u.filtration) (T : (Fin u.rank → ℤ) →+ (Fin u.rank → ℤ))
    (hφ : ∀ z, Point.map φ (u.cover z) = u.cover (ρ z + c))
    (hT : ∀ l, ρ (b5_lattice _ u.filtration l) = b5_lattice _ u.filtration (T l))
    {M : X.left.Modules} (hM : Scheme.Modules.IsInvertible M)
    {e e' : (Fin u.rank → ℤ) → b5_V (Fin u.rank → ℤ) u.filtration → ℂ}
    (he : ∀ l, Differentiable ℂ (e l)) (he0 : ∀ l z, e l z ≠ 0)
    (he' : ∀ l, Differentiable ℂ (e' l)) (he0' : ∀ l z, e' l z ≠ 0)
    (h : HasCocycleCoordinates X M u e)
    (h' : HasCocycleCoordinates X ((Scheme.Modules.pullback φ.left).obj M) u e') :
    ∃ f : b5_V (Fin u.rank → ℤ) u.filtration → ℂ, Differentiable ℂ f ∧ (∀ z, f z ≠ 0) ∧
      ∀ l z, f (z + b5_lattice (Fin u.rank → ℤ) u.filtration l) * e' l z =
        e (T l) (ρ z + c) * f z :=
  ComplexRosatiCocycleStepsProofs.exists_pullback_ratio_aux u φ ρ c T hφ hT hM he he0 he' he0' h h'

example (a : ℂ) : a * 1 = 1 * a := (mul_one a).trans (one_mul a).symm

end HodgeLean.Foundations.Library.Families.ComplexRosatiCocycleSteps

end
