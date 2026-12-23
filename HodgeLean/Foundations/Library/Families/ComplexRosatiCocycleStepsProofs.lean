module

public import HodgeLean.Foundations.Library.Families.ThetaAmpleDegreeOneDefs
public import HodgeLean.Foundations.LefschetzOneOne.GagaAnalytifyTensor
public import HodgeLean.Foundations.LefschetzOneOne.GagaAnalytifyTensorLines
public import HodgeLean.Ported.NYLL.SchemeTheory.Modules.Tensor.Monoidal
public import HodgeLean.Foundations.Library.Families.ThetaAmpleDegreeOne
public import HodgeLean.Foundations.Library.Families.ComplexRosatiCocycleUnit
public import HodgeLean.Foundations.Library.Families.ComplexRosatiCocycleFrames
public import HodgeLean.Foundations.Library.Families.ComplexRosatiCocycleCover
public import HodgeLean.Foundations.Library.Families.ComplexRosatiCocycleTensor
public import HodgeLean.Foundations.Library.Families.RingedTensorFrame
public import HodgeLean.Foundations.Library.Families.ComplexRosatiPullbackRatio

@[expose] public section

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory MonoidalCategory Opposite TopologicalSpace
open HodgeLean.Foundations.Analytic HodgeLean.Foundations.AutomorphyLineBundle
open HodgeLean.Foundations.LefschetzOneOne HodgeLean.Foundations.Program
open HodgeLean.Foundations.Library.Families.ThetaAmpleComparison

namespace HodgeLean.Foundations.Library.Families.ComplexRosatiCocycleStepsProofs

/-- R4(a). Two cocycle coordinate systems of one invertible module, for factors holomorphic and
nowhere zero in `z`, differ by an entire nowhere-zero function `f` with
`f (z + λ_l) · e₁ l z = e₂ l z · f z`. Source: Birkenhake–Lange, *Complex Abelian Varieties*, 2nd
ed. (2004), §2.1 (factors of automorphy of isomorphic bundles differ by a coboundary
`f (z + λ) / f z`), citation not checked against the text. -/
theorem exists_ratio_of_hasCocycleCoordinates_aux {X : Over (Spec ↧ℂ)} [IsIntegral X.left]
    [Smooth X.hom] [IsProjective X.hom] (u : MarkedUniformization X) {M : X.left.Modules}
    (hM : Scheme.Modules.IsInvertible M)
    {e₁ e₂ : (Fin u.rank → ℤ) → b5_V (Fin u.rank → ℤ) u.filtration → ℂ}
    (he₁ : ∀ l, Differentiable ℂ (e₁ l)) (he₁0 : ∀ l z, e₁ l z ≠ 0)
    (he₂ : ∀ l, Differentiable ℂ (e₂ l)) (he₂0 : ∀ l z, e₂ l z ≠ 0)
    (c₁ : HasCocycleCoordinates X M u e₁) (c₂ : HasCocycleCoordinates X M u e₂) :
    ∃ f : b5_V (Fin u.rank → ℤ) u.filtration → ℂ, Differentiable ℂ f ∧ (∀ z, f z ≠ 0) ∧
      ∀ l z, f (z + b5_lattice (Fin u.rank → ℤ) u.filtration l) * e₁ l z = e₂ l z * f z :=
  ComplexRosatiCocycleFrames.exists_ratio_of_hasCocycleCoordinates u hM he₁ he₁0 he₂ he₂0 c₁ c₂

/-- R5(a). Analytification commutes with the tensor product of two invertible modules: the
analytified `M ⊗ N` is the analytic tensor product of the analytified modules. Source: Serre,
*Géométrie algébrique et géométrie analytique*, Ann. Inst. Fourier 6 (1956), §3 (analytification
commutes with tensor products of coherent sheaves), citation not checked against the text;
`analytifyTensorIso` (the same comparison for the line tensor `Picard.LineBundles.tensor`). -/
theorem nonempty_analytify_tensor_iso_aux {X : Over (Spec ↧ℂ)} [IsIntegral X.left]
    [Smooth X.hom] [IsProjective X.hom] {M N : X.left.Modules}
    (hM : Scheme.Modules.IsInvertible M) (hN : Scheme.Modules.IsInvertible N) :
    Nonempty ((analytifyModules X).obj (M ⊗ N) ≅
      analyticTensor X ((analytifyModules X).obj M) ((analytifyModules X).obj N)) := by
  let L₁ : HodgeLean.Foundations.Curves.Picard.LineBundles.Line X.left :=
    ⟨M, fun x ↦ by
      obtain ⟨U, hx, ⟨i⟩⟩ := hM.exists_trivialization x
      exact ⟨U, hx, ⟨(Scheme.Modules.restrictFunctorIsoPullback U.ι).app M ≪≫ i⟩⟩⟩
  let L₂ : HodgeLean.Foundations.Curves.Picard.LineBundles.Line X.left :=
    ⟨N, fun x ↦ by
      obtain ⟨U, hx, ⟨i⟩⟩ := hN.exists_trivialization x
      exact ⟨U, hx, ⟨(Scheme.Modules.restrictFunctorIsoPullback U.ι).app N ≪≫ i⟩⟩⟩
  exact ⟨(analytifyModules X).mapIso (Scheme.Modules.tensorIsoSheafify M N).symm ≪≫
    analytifyTensorIso X L₁ L₂⟩

/-- R2(b). Every invertible module has cocycle coordinates for some factor holomorphic and nowhere
zero in `z`: its analytic line pulls back to a trivial line on the cover, and a global frame there
gives the factor. Source: Birkenhake–Lange, *Complex Abelian Varieties*, 2nd ed. (2004), §1.1 and
Appendix B (`H¹(V, 𝒪_V^*) = 0`, so every line bundle on `V/Λ` comes from a factor of automorphy),
citation not checked against the text. -/
theorem exists_hasCocycleCoordinates_aux {X : Over (Spec ↧ℂ)} [IsIntegral X.left]
    [Smooth X.hom] [IsProjective X.hom] (u : MarkedUniformization X)
    {M : X.left.Modules} (hM : Scheme.Modules.IsInvertible M) :
    ∃ e : (Fin u.rank → ℤ) → b5_V (Fin u.rank → ℤ) u.filtration → ℂ,
      (∀ l, Differentiable ℂ (e l)) ∧ (∀ l z, e l z ≠ 0) ∧
        Nonempty (HasCocycleCoordinates X M u e) :=
  ComplexRosatiCocycleCover.exists_hasCocycleCoordinates u hM

/-- R5(b)(i). The sheafified tensor product of two modules that have frames on an open `U` has a
frame on `U` whose frame section is the pure tensor of the two frame sections. Source: Stacks
Project, Tag 01CR and Tag 01CB (a tensor product of two invertible modules is invertible;
sheafification commutes with restriction to an open), citation not checked against the text;
Hartshorne, *Algebraic Geometry* (1977), II.5 (tensor product of locally free sheaves), citation not
checked against the text. -/
theorem exists_tensor_frame_pure_aux {T : TopCat.{u}} {R : TopCat.Sheaf CommRingCat.{u} T}
    {M N : SheafOfModules.{u} (RingedTensor.scalarSheaf R)} {U : Opens T}
    (eM : M.over U ≅ SheafOfModules.unit ((RingedTensor.scalarSheaf R).over U))
    (eN : N.over U ≅ SheafOfModules.unit ((RingedTensor.scalarSheaf R).over U)) :
    ∃ e : (RingedTensor.tensor R M N).over U ≅
        SheafOfModules.unit ((RingedTensor.scalarSheaf R).over U),
      localFrameSection e =
        RingedTensor.pure R M N U (localFrameSection eM) (localFrameSection eN) :=
  RingedTensorFrame.exists_tensor_frame_pure eM eN

/-- R5(b). An analytic module isomorphic to the analytic tensor product of two invertible modules with
cocycle coordinates, for factors holomorphic and nowhere zero in `z`, has cocycle coordinates for the
product factor. Source: Birkenhake–Lange, *Complex Abelian Varieties*, 2nd ed. (2004), §2.1 (the
factor of automorphy of a tensor product of line bundles is the product of the factors), citation not
checked against the text. -/
theorem hasCocycleCoordinates_of_analyticTensor_aux {X : Over (Spec ↧ℂ)} [IsIntegral X.left]
    [Smooth X.hom] [IsProjective X.hom] (u : MarkedUniformization X)
    {M N P : X.left.Modules} (hM : Scheme.Modules.IsInvertible M)
    (hN : Scheme.Modules.IsInvertible N)
    (ψ : (analytifyModules X).obj P ≅
      analyticTensor X ((analytifyModules X).obj M) ((analytifyModules X).obj N))
    {e e' : (Fin u.rank → ℤ) → b5_V (Fin u.rank → ℤ) u.filtration → ℂ}
    (he : ∀ l, Differentiable ℂ (e l)) (he0 : ∀ l z, e l z ≠ 0)
    (he' : ∀ l, Differentiable ℂ (e' l)) (he0' : ∀ l z, e' l z ≠ 0)
    (hcM : HasCocycleCoordinates X M u e) (hcN : HasCocycleCoordinates X N u e') :
    Nonempty (HasCocycleCoordinates X P u (fun l z ↦ e l z * e' l z)) := by
  have hQ := ComplexRosatiCocycleTensor.isInvertible_tensor hM hN
  obtain ⟨e'', he'', he0'', ⟨c''⟩⟩ := exists_hasCocycleCoordinates_aux u hQ
  exact ComplexRosatiCocycleTensor.hasCocycleCoordinates_of_analyticTensor_of_frames u hM hN hQ ψ
    (nonempty_analytify_tensor_iso_aux hM hN).some he he0 he' he0' he'' he0'' hcM hcN c''
    (fun eA eB ↦ exists_tensor_frame_pure_aux eA eB)

/-- R5(c). An invertible module whose analytic tensor product with an invertible module with cocycle
coordinates is the analytified unit has cocycle coordinates for the inverse factor, when the factor
is holomorphic and nowhere zero in `z`. Source: Birkenhake–Lange, *Complex Abelian Varieties*, 2nd
ed. (2004), §2.1 (the factor of automorphy of the inverse line bundle is the inverse factor),
citation not checked against the text; assembled from R2(b), R5(b),
`nonempty_hasCocycleCoordinates_unit`, R4(a) and `HasCocycleCoordinates.nonempty_twist`. -/
theorem hasCocycleCoordinates_of_analyticTensor_unit_aux {X : Over (Spec ↧ℂ)} [IsIntegral X.left]
    [Smooth X.hom] [IsProjective X.hom]
    (u : MarkedUniformization X) {M P : X.left.Modules} (hM : Scheme.Modules.IsInvertible M)
    (hP : Scheme.Modules.IsInvertible P)
    (ψ : analyticTensor X ((analytifyModules X).obj M) ((analytifyModules X).obj P) ≅
      (analytifyModules X).obj (𝟙_ X.left.Modules))
    {e : (Fin u.rank → ℤ) → b5_V (Fin u.rank → ℤ) u.filtration → ℂ}
    (he : ∀ l, Differentiable ℂ (e l)) (he0 : ∀ l z, e l z ≠ 0)
    (hc : HasCocycleCoordinates X M u e) :
    Nonempty (HasCocycleCoordinates X P u (fun l z ↦ (e l z)⁻¹)) := by
  obtain ⟨e'', he'', he0'', ⟨c''⟩⟩ := exists_hasCocycleCoordinates_aux u hP
  obtain ⟨cU⟩ := hasCocycleCoordinates_of_analyticTensor_aux u hM hP ψ.symm he he0 he'' he0'' hc c''
  obtain ⟨c1⟩ := ComplexRosatiCocycleUnit.nonempty_hasCocycleCoordinates_unit u
  have hU : Scheme.Modules.IsInvertible (𝟙_ X.left.Modules) :=
    Scheme.Modules.isInvertible_unit X.left
  obtain ⟨f, hf, hf0, hrel⟩ := exists_ratio_of_hasCocycleCoordinates_aux u hU
    (fun l ↦ (he l).mul (he'' l)) (fun l z ↦ mul_ne_zero (he0 l z) (he0'' l z))
    (fun _ ↦ differentiable_const 1) (fun _ _ ↦ one_ne_zero) cU c1
  obtain ⟨c'⟩ := c''.nonempty_twist P u e'' f hf hf0
  have hfac : (fun l z ↦ e'' l z * f (z + b5_lattice (Fin u.rank → ℤ) u.filtration l) / f z) =
      fun l z ↦ (e l z)⁻¹ := by
    funext l z
    have h : f (z + b5_lattice (Fin u.rank → ℤ) u.filtration l) * (e l z * e'' l z) = 1 * f z :=
      hrel l z
    rw [div_eq_iff (hf0 z), eq_comm, inv_mul_eq_iff_eq_mul₀ (he0 l z)]
    linear_combination -h
  exact hfac ▸ ⟨c'⟩

/-- R2(a). Analytification versus pullback, in factor form. If `M` has cocycle coordinates for `e` and
`φ^* M` has cocycle coordinates for `e'` (both holomorphic and nowhere zero in `z`), then `e'` is
cohomologous to the pulled-back factor `(l, z) ↦ e (T l) (ρ z + c)` along the affine lift of `φ`.
Source: Birkenhake–Lange, *Complex Abelian Varieties*, 2nd ed. (2004), §2.1 and Lemma 2.3.2 (pullback
of factors of automorphy; equivalent factors give isomorphic bundles), citation not checked against
the text. -/
theorem exists_pullback_ratio_aux {X : Over (Spec ↧ℂ)} [IsIntegral X.left]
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
  ComplexRosatiPullbackRatio.exists_pullback_ratio u φ ρ c T hφ hT hM he he0 he' he0' h h'

end HodgeLean.Foundations.Library.Families.ComplexRosatiCocycleStepsProofs

end

#print axioms HodgeLean.Foundations.Library.Families.ComplexRosatiCocycleStepsProofs.nonempty_analytify_tensor_iso_aux
#print axioms HodgeLean.Foundations.Library.Families.ComplexRosatiCocycleStepsProofs.hasCocycleCoordinates_of_analyticTensor_unit_aux
#print axioms HodgeLean.Foundations.Library.Families.ComplexRosatiCocycleStepsProofs.exists_hasCocycleCoordinates_aux
