module
-- shake: keep-all

public import HodgeLean.Foundations.Library.Families.RelativeTorusTrivializationProofs

@[expose] public section

/-! # Trivialization of a pulled-back relative abelian family over a contractible base

statement: for a relative abelian scheme `A` over a smooth `M` over `ℂ` and a continuous
map `q : B → M(ℂ)` from a contractible paracompact Hausdorff space, the pulled-back family
`B ×_{M(ℂ)} A(ℂ)` (as a subspace of `B × A(ℂ)`) is homeomorphic over `B` to `B × A_{q b₀}(ℂ)`,
fibrewise through homeomorphisms `φ b : A_{q b₀}(ℂ) ≃ₜ A_{q b}(ℂ)` with `φ b₀ = id`.
It is an implication from smoothness and properness of `A → M`: Ehresmann's theorem makes
`A(ℂ) → M(ℂ)` a locally trivial fibre bundle, its pullback along `q` is a bundle over `B`, and a
bundle over a contractible paracompact space is trivial. Nothing is claimed about the marking of
degree-one cohomology along `φ`; that is a separate condition on the data
(`G34HModFamilyIso.G34FibreIsoMarked` in the G34 assembly). -/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open HodgeLean.Foundations.Program

namespace HodgeLean.Foundations.Library.Families

/-- **Trivialization of the pulled-back family.** Over a contractible paracompact Hausdorff base `B`
mapping continuously to `M(ℂ)`, the pulled-back family of complex points of a relative abelian
scheme over a smooth `M` is trivial, with fibre the complex points of the fibre at `q b₀`. Source:
Voisin, Hodge Theory and Complex Algebraic Geometry I, 2002, Proposition 9.3 (Ehresmann's theorem
for proper submersions; citation not checked against the text); Husemoller, Fibre Bundles, 3rd ed.
(1994), Ch. 4, Corollary 10.3 (bundles over contractible paracompact spaces are trivial; citation
not checked against the text). -/
theorem relTorus_pullback_trivialization (M : Over (Spec (CommRingCat.of ℂ)))
    [Smooth M.hom] (A : RelativeAbelianScheme M.left) {B : Type} [TopologicalSpace B]
    [ContractibleSpace B] [T2Space B] [ParacompactSpace B] (q : B → ComplexPoint M)
    (hq : Continuous q) (b₀ : B) :
    ∃ (φ : ∀ b, ComplexPoint (b1_complexFiber A (q b₀)).total ≃ₜ
        ComplexPoint (b1_complexFiber A (q b)).total)
      (Φ : B × ComplexPoint (b1_complexFiber A (q b₀)).total ≃ₜ
        {x : B × ComplexPoint (Over.mk (A.total.hom ≫ M.hom)) //
          Point.map (relTorus_totalProj M A) x.2 = q x.1}),
      φ b₀ = Homeomorph.refl _ ∧
      ∀ b y, (Φ (b, y)).1 = (b, relTorus_fibreIncl M A (q b) (φ b y)) :=
  relTorus_pullback_trivialization_aux M A q hq b₀

example (M : Over (Spec (CommRingCat.of ℂ))) [Smooth M.hom] (A : RelativeAbelianScheme M.left)
    {B : Type} [TopologicalSpace B] [ContractibleSpace B] [T2Space B] [ParacompactSpace B]
    (q : B → ComplexPoint M) (hq : Continuous q) (b₀ : B) :
    ∃ φ : ∀ b, ComplexPoint (b1_complexFiber A (q b₀)).total ≃ₜ
        ComplexPoint (b1_complexFiber A (q b)).total, φ b₀ = Homeomorph.refl _ := by
  obtain ⟨φ, -, hφ, -⟩ := relTorus_pullback_trivialization M A q hq b₀
  exact ⟨φ, hφ⟩

end HodgeLean.Foundations.Library.Families
