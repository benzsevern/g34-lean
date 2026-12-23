module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.MarkedRelativeHilbertSpacesDefs

/-! # Algebraic moduli carriers (H-mod unit HM0)

The general carrier of a family of complex projective varieties over a complex manifold: a
quasi-compact separated scheme `M` of finite type over `ℂ`, a relatively projective abelian scheme
over it, a holomorphic classifying map `q` and fibre isomorphisms. The fields are those of
`MarkedRelativeHilbertSpaces` other than `hilbert`, so the bridge
`AlgebraicModuliCarrier.toMarkedRelativeHilbertSpaces` is field projection.

DEPARTS: paper takes ℳ = Γ(ℓ)\ℋₙ as a smooth connected quasi-projective variety with a universal
abelian scheme f : 𝒜 → ℳ, cited to van Geemen §§5.5–5.11 with no construction (`subsec:moduli`
l.150); here `AlgebraicModuliCarrier` asks for a finite-type separated scheme `M` over `ℂ` with a
relatively projective abelian scheme `A`, a holomorphic classifying map `q` and fibre
isomorphisms `fibreIso`, and `AlgebraicModuliCarrier.IsUniformizing` states the uniformization
of `q` separately; the construction (fine moduli by the FLT port HM-A1, universal family over a
non-affine base HM-A2u, PEL locus HM-A3, uniformization HM-B5) is not.
-/

@[expose] public noncomputable section

open AlgebraicGeometry AlgebraicGeometry.ComplexPoint CategoryTheory CategoryTheory.Limits
open HodgeLean.Foundations.Analytic HodgeLean.Foundations.Library.Hilbert HodgeLean.Papers
open scoped ContDiff Manifold

namespace HodgeLean.Foundations.Program.G34Native

/-- An algebraic moduli carrier for a family `fib` of complex varieties over a complex manifold `X`:
a quasi-compact separated scheme of finite type over `ℂ` with a relatively projective abelian
scheme, a holomorphic classifying map, and an isomorphism of each classified fibre with the given
one. Source: Mumford, *Geometric Invariant Theory*, 3rd ed. (1994), Thm. 7.9 and Prop. 6.13 (fine
moduli of polarized abelian schemes with level structure; citation not checked against the text);
van Geemen, LNM 1594 (1994), §§5.5–5.11 (citation not checked against the text); G34 v1.5
(`weil-qsqrt3-v1.5.tex`), §2.2 `subsec:moduli` (checked against source). -/
structure AlgebraicModuliCarrier (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] (X : Type) [TopologicalSpace X] [T2Space X]
    [SecondCountableTopology X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ω X]
    (fib : X → Over (Spec ↧ℂ)) where
  M : Over (Spec ↧ℂ)
  [finiteType : LocallyOfFiniteType M.hom]
  [quasiCompact : QuasiCompact M.hom]
  [separated : IsSeparated M.hom]
  A : RelativeAbelianScheme M.left
  polarizationDim : ℕ
  polarization : A.total.left ⟶ (degreeProjectiveSpace polarizationDim).left
  polarizationOverBase : A.total.hom ≫ M.hom =
    polarization ≫ (degreeProjectiveSpace polarizationDim).hom
  projectiveEmbedding : IsClosedImmersion
    (pullback.lift A.total.hom polarization polarizationOverBase)
  q : X → ComplexPoint M
  holomorphic : an_IsHom (an_manifoldSpace E X) (f4_analytification M) q
  fibreIso : ∀ x, (b1_complexFiber A (q x)).total ≅ fib x

attribute [instance] AlgebraicModuliCarrier.finiteType AlgebraicModuliCarrier.quasiCompact
  AlgebraicModuliCarrier.separated

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {X : Type} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X] [ChartedSpace E X]
  [IsManifold 𝓘(ℂ, E) ω X] {fib : X → Over (Spec ↧ℂ)}

/-- The classifying map uniformizes an open part of the carrier: a local homeomorphism onto an
open subset of the complex points (the quotient map by a torsion-free arithmetic group). The
topology on `ComplexPoint C.M` is the analytic one carried by `f4_analytification`.
Source: van Geemen, LNM 1594 (1994), §5.5 (citation not checked against the text); G34 v1.5
(`weil-qsqrt3-v1.5.tex`), §2.2 `subsec:moduli` (checked against source). -/
def AlgebraicModuliCarrier.IsUniformizing (C : AlgebraicModuliCarrier E X fib) : Prop :=
  IsOpen (Set.range C.q) ∧ IsLocalHomeomorph C.q

/-- The marked relative Hilbert spaces of a G34 moduli carrier: the carrier supplies every field
except the relative Hilbert schemes, which are the argument `hilbert`.
Source: G34 v1.5 (`weil-qsqrt3-v1.5.tex`), §2.2 and Lemma 6.1
(checked against source). -/
def AlgebraicModuliCarrier.toMarkedRelativeHilbertSpaces {F : wtr_UniversalFamily 4 1}
    (C : AlgebraicModuliCarrier (Fin (4 ^ 2) → ℂ) (wtr_Domain 4) (fun m ↦ (F.univ m).X))
    (hilbert : ∀ (P : Polynomial ℚ) (_hP : P.natDegree = 4),
      RelativeHilbertRepresentative C.A.total.hom
        (fun d ↦ (Scheme.Modules.pullback C.polarization).obj
          (projectiveDegreeTwist C.polarizationDim d)) P) :
    MarkedRelativeHilbertSpaces F C.M C.A C.q where
  polarizationDim := C.polarizationDim
  polarization := C.polarization
  polarizationOverBase := C.polarizationOverBase
  projectiveEmbedding := C.projectiveEmbedding
  fibreIso := C.fibreIso
  hilbert := hilbert

end HodgeLean.Foundations.Program.G34Native
