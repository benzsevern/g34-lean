module

public import HodgeLean.Foundations.Program.G34Native.Assembly.G34RetainedCubicDirectBProofs

/-! # G34 C1.3(b), B4 — the framed model on the common ideal

Implication from A7's flat chart, the labelled prescribed fibres, their frame
identification with the retained cubic immersion and holomorphic evaluations
to a framed polarised eightfold on one principal shrink of the chart. It is
returned in the exact form the joint map `ctrim_joint_map` takes: the
binders `A3, s, q_s, F_S, F, A7, hmarks` of that consumer, here
`A₃, s, q_s, F_S, fun w ↦ F w.val, C` and the first conjunct. The second
conjunct is the framed comparison of J's first helper on the same fibre maps.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits HodgeLean.Papers
open HodgeLean.Foundations.Curves.Picard.Families (Product productMap)
open HodgeLean.Foundations.Library.Hilbert
open HodgeLean.Foundations.Library.Hilbert.EmbeddedFramedLocus
open HodgeLean.Foundations.Library.Hilbert.EmbeddedFramedLocus.CTrimJointMap
open HodgeLean.Foundations.Program.G34Native.BoundaryPeriodTorus (GraphCubeFrameData graphCubeFrameAt)
open scoped Manifold

namespace HodgeLean.Foundations.Program.G34Native.G34RetainedCubic

local notation "N(" b ")" => GraphCubeFrameData.n (graphCubeFrameAt b)
local notation "spec(" a ")" => Spec.map (CommRingCat.ofHom (AlgHom.toRingHom a))
local notation "Model" => (Fin (4 ^ 2) → ℂ)
local notation "Retained(" q ", " s ")" => {w // q w s ≠ 0}

/-- On one principal shrink of A7's chart, the flat tautological family carries a
framed polarised eightfold: the pullback of `𝒪(1)` with its ordered coordinate
sections, the compared law and the sixteen ordered level sections. With A7's fibre
isomorphisms it forms the joint map's `A7` input, its ordered marks meet the
restricted ambient sections (`hmarks`), and each fibre map is a framed base change.
Source: G34 v1.5 (weil-qsqrt3-v1.5.tex), §2.1 (subsec:moduli), TeX line 150,
and §6 (thm:transfer), TeX line 371, checked against source. -/
theorem retainedCubic_directB
    {b : wtr_Domain 4} {d k n : ℕ} {W₀ : TopologicalSpace.Opens (graphCubeFrameAt b).domain}
    {R R₀ : Type} [CommRing R] [CommRing R₀] [Algebra ℂ R] [Algebra ℂ R₀] [Algebra.FiniteType ℂ R₀]
    {a₀ : R →ₐ[ℂ] R₀} {q : W₀ → R →ₐ[ℂ] ℂ} {q₀ : W₀ → R₀ →ₐ[ℂ] ℂ} {w₀ : W₀}
    {A₃ : A3MarkedPivots (N(b)) a₀ q q₀ w₀}
    {i : coefficientSpec R₀ ⟶ projectiveDegreeGrassmannian (N(b)) d k}
    (A : RetainedCubicFlatChart A₃ i) (hn : 3 ≤ n)
    (F : W₀ → FramedPolarisedAbelianScheme 8 (N(b)) n ℂ)
    (δ : ∀ w, Over.mk (F w).f ≅ (boundary_g34_universalFamily.univ w.val.val).X)
    (hlabel : ∀ w j, orderedMark (F w) j ≫ (δ w).hom.left ≫ retainedCubicImmersion (b := b) w.val =
      retainedCubicMarkImage (b := b) n w.val j)
    (hp : ∀ w j, A₃.p w j = retainedCubicMarkImage (b := b) n w.val j)
    (hframe : ∀ w, (F w).frame.toProj = (δ w).hom.left ≫ retainedCubicImmersion (b := b) w.val)
    (hhol : ∀ x, MDifferentiable 𝓘(ℂ, Model) 𝓘(ℂ, ℂ) (fun w : W₀ ↦ q₀ w x)) :
    ∃ (s : R₀) (q_s : Retained(q₀, s) → Localization.Away s →ₐ[ℂ] ℂ)
      (F_S : FramedPolarisedAbelianScheme 8 (N(b)) n (Localization.Away s))
      (C : A7MarkedEmbeddedFibres A₃ s q_s F_S (fun w ↦ F w.val)),
      (∀ j, orderedMark F_S j ≫ C.model.hom ≫ C.J.subschemeι = C.η j) ∧
      ∀ w, FramedBaseChangeAlong (q_s w).toRingHom F_S (F w.val)
        ((C.e w).hom ≫ pullback.fst F_S.f (spec(q_s w))) :=
  G34RetainedCubicDirectBProofs.retainedCubic_directB_aux A hn F δ hlabel hp hframe hhol

example {S : Type} [CommRing S] {N n : ℕ} (F_S : FramedPolarisedAbelianScheme 8 N n S) :
    orderedMark F_S 0 = (F_S.L.one (𝟙 _)).1 := rfl

#print axioms retainedCubic_directB

end HodgeLean.Foundations.Program.G34Native.G34RetainedCubic
