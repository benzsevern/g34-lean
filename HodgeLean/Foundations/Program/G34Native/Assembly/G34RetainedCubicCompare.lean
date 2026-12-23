module

public import HodgeLean.Foundations.Program.G34Native.Assembly.G34RetainedCubicCompareProofs

/-! # G34 C1.3(c), unit C — classifying points at the evaluated framed model

Implication from B4's output on one principal shrink of A7's chart (the record
`C : A7MarkedEmbeddedFibres`, its `hmarks` equation and the labelled retained cubic
identification `δ, hlabel, hframe` of the prescribed fibres) to two results at the
coefficient ring `S = Localization.Away s`, before any order refinement:

- `retainedCubic_compareOnEvaluations`: the embedded framed comparison with identity
  refinement on the A7 fibre maps `j w`, at any evaluated framed model `Z w` of the
  framed family (a structured FLT pullback along `q_s w`). One FLT classifier takes
  `Z w` and the prescribed fibre to the specialized point of the family, and an
  isomorphism of the two carriers keeps the base map, the frame, the seventeen ordered
  marks, the retained cubic embedding and its mark images.
- `retainedCubic_thetaType_of_evaluatedFrame`: theta type of the framed family over the
  ring itself, from theta-adapted prescribed fibres. The closed theta-adapted locus pulls
  back to a finitely generated ideal of `S`; it dies at every retained evaluation and the
  evaluations jointly detect elements of `S` (A7's `detects`, so `S` is reduced), hence
  it vanishes.

Not claimed: the application after the order refinement (through J and C2b); the
existence of the B4 framed model (that is B4's proof).
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits HodgeLean.Papers
open HodgeLean.Foundations.Library.Hilbert
open HodgeLean.Foundations.Library.Hilbert.EmbeddedFramedLocus
open HodgeLean.Foundations.Library.Hilbert.EmbeddedFramedLocus.CTrimJointMap
open HodgeLean.Foundations.Program.G34Native.BoundaryPeriodTorus (GraphCubeFrameData graphCubeFrameAt)
open HodgeLean.Foundations.Program.G34Native.G34PaperModuliA2W (g34Delta)

attribute [local instance] MvPolynomial.gradedAlgebra

namespace HodgeLean.Foundations.Program.G34Native.G34RetainedCubic

local notation "N(" b ")" => GraphCubeFrameData.n (graphCubeFrameAt b)
local notation "Retained(" q ", " s ")" => {w // q w s ≠ 0}

/-- At every retained evaluation `q_s w` of B4's shrink, one FLT classifier sends the
evaluated framed model `Z w` and the prescribed fibre `F w` to the specialized point of
the framed family. The carriers are isomorphic over `Spec ℂ`, compatibly with the frame,
the seventeen ordered marks, the retained cubic immersion and its mark images.
Source: G34 v1.5 (weil-qsqrt3-v1.5.tex), §2.1 (subsec:moduli), TeX line 150, and §6
(proof of thm:transfer, "The fibres over the ball"), TeX lines 369–371, checked against
source; FLT, fermats-last-theorem (2026), at 6e837e75, Thm.
`FramedPolarisedAbelianScheme.exists_isImmersion_proj_represents_embedded_of_isNoetherianRing`
(checked against the port). -/
theorem retainedCubic_compareOnEvaluations
    {b : wtr_Domain 4} {n : ℕ} {W₀ : TopologicalSpace.Opens (graphCubeFrameAt b).domain}
    {R R₀ : Type} [CommRing R] [CommRing R₀] [Algebra ℂ R] [Algebra ℂ R₀] [Algebra.FiniteType ℂ R₀]
    {a₀ : R →ₐ[ℂ] R₀} {q : W₀ → R →ₐ[ℂ] ℂ} {q₀ : W₀ → R₀ →ₐ[ℂ] ℂ} {w₀ : W₀}
    {A₃ : A3MarkedPivots (N(b)) a₀ q q₀ w₀} {s : R₀}
    {q_s : Retained(q₀, s) → Localization.Away s →ₐ[ℂ] ℂ}
    {F_S : FramedPolarisedAbelianScheme 8 (N(b)) n (Localization.Away s)}
    {F : W₀ → FramedPolarisedAbelianScheme 8 (N(b)) n ℂ}
    (hn : 3 ≤ n) (C : A7MarkedEmbeddedFibres A₃ s q_s F_S (fun w ↦ F w.val))
    (hmarks : ∀ j, orderedMark F_S j ≫ C.model.hom ≫ C.J.subschemeι = C.η j)
    (δ : ∀ w, Over.mk (F w).f ≅ (boundary_g34_universalFamily.univ w.val.val).X)
    (hlabel : ∀ w j, orderedMark (F w) j ≫ (δ w).hom.left ≫ retainedCubicImmersion (b := b) w.val =
      retainedCubicMarkImage (b := b) n w.val j)
    (hframe : ∀ w, (F w).frame.toProj = (δ w).hom.left ≫ retainedCubicImmersion (b := b) w.val)
    (Z : Retained(q₀, s) → FramedPolarisedAbelianScheme 8 (N(b)) n ℂ)
    (hZ : ∀ w, FramedPolarisedAbelianScheme.IsPullback (q_s w).toRingHom F_S (Z w)) :
    ∃ (H : Scheme) (M : ℕ)
      (ι : H ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (M + 1)) ℂ))
      (_ : IsImmersion ι)
      (pt : ∀ (T : Type) [CommRing T] [Algebra ℂ T],
        FramedPolarisedAbelianScheme 8 (N(b)) n T →
          {h : (coefficientSpec T).left ⟶ H //
            h ≫ ι ≫ ProjSpace.π ℂ M = (coefficientSpec T).hom}),
      ∀ w : Retained(q₀, s),
        (pt ℂ (Z w)).1 = (coefficientSpecMap (q_s w)).left ≫ (pt (Localization.Away s) F_S).1 ∧
        (pt ℂ (F w.val)).1 =
          (coefficientSpecMap (q_s w)).left ≫ (pt (Localization.Away s) F_S).1 ∧
        ∃ e : (Z w).A ≅ (F w.val).A,
          e.hom ≫ (F w.val).f = (Z w).f ∧
          e.hom ≫ (F w.val).frame.toProj = (Z w).frame.toProj ∧
          (∀ l, orderedMark (Z w) l ≫ e.hom = orderedMark (F w.val) l) ∧
          e.hom ≫ (δ w.val).hom.left ≫ retainedCubicImmersion (b := b) w.val.val =
            (Z w).frame.toProj ∧
          ∀ l, orderedMark (Z w) l ≫ e.hom ≫ (δ w.val).hom.left ≫
              retainedCubicImmersion (b := b) w.val.val =
            retainedCubicMarkImage (b := b) n w.val.val l :=
  G34RetainedCubicCompareProofs.retainedCubic_compareOnEvaluations_aux hn C hmarks δ hlabel hframe Z hZ

/-- B4's framed family is of theta type `(3, …, 3)` over the coefficient ring once the
prescribed retained fibres are theta adapted for one frame index `e`: the closed
theta-adapted locus pulls back to an ideal of `S` that vanishes at every retained
evaluation, and A7's joint detection makes it zero.
Source: FLT, fermats-last-theorem (2026), at 6e837e75, Thm.
`FramedPolarisedAbelianScheme.exists_ideal_fg_forall_isPullback_isThetaAdapted_iff_map_eq_bot` and
Thm. `FramedPolarisedAbelianScheme.thetaTypeLocally_of_isThetaAdapted` (checked against the port);
G34 v1.5 (weil-qsqrt3-v1.5.tex), §2.1 (subsec:moduli), TeX line 150, checked against source. -/
theorem retainedCubic_thetaType_of_evaluatedFrame
    {b : wtr_Domain 4} {n : ℕ} {W₀ : TopologicalSpace.Opens (graphCubeFrameAt b).domain}
    {R R₀ : Type} [CommRing R] [CommRing R₀] [Algebra ℂ R] [Algebra ℂ R₀]
    {a₀ : R →ₐ[ℂ] R₀} {q : W₀ → R →ₐ[ℂ] ℂ} {q₀ : W₀ → R₀ →ₐ[ℂ] ℂ} {w₀ : W₀}
    {A₃ : A3MarkedPivots (N(b)) a₀ q q₀ w₀} {s : R₀}
    {q_s : Retained(q₀, s) → Localization.Away s →ₐ[ℂ] ℂ}
    {F_S : FramedPolarisedAbelianScheme 8 (N(b)) n (Localization.Away s)}
    {F : W₀ → FramedPolarisedAbelianScheme 8 (N(b)) n ℂ}
    (C : A7MarkedEmbeddedFibres A₃ s q_s F_S (fun w ↦ F w.val))
    (hmarks : ∀ j, orderedMark F_S j ≫ C.model.hom ≫ C.J.subschemeι = C.η j)
    (e : Fin (N(b) + 1) ≃ ((i : Fin 8) → ZMod (g34Delta i)))
    (hAdapted : ∀ w : Retained(q₀, s), (F w.val).IsThetaAdapted g34Delta e) :
    PolarisedAbelianScheme.ThetaTypeLocally g34Delta (Localization.Away s)
      F_S.toPolarisedAbelianScheme :=
  G34RetainedCubicCompareProofs.retainedCubic_thetaType_of_evaluatedFrame_aux C hmarks e hAdapted

example {S : Type} [CommRing S] {N n : ℕ} (F_S : FramedPolarisedAbelianScheme 8 N n S) :
    orderedMark F_S 0 = (F_S.L.one (𝟙 _)).1 := rfl

#print axioms retainedCubic_compareOnEvaluations
#print axioms retainedCubic_thetaType_of_evaluatedFrame

end HodgeLean.Foundations.Program.G34Native.G34RetainedCubic
