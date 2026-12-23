module
-- shake: keep-all

public import HodgeLean.Foundations.Library.BaseChange.ProjectiveChartTensorProofs

/-! # Projective degree-zero comparison on affine base charts

Implication from chart-local projectivity, flatness and fibre vanishing to
the canonical chart tensor comparison of a cartesian square. The chart
comparison supplies the degree-zero input used for flat coherent twists.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.Scheme.Modules (pushforward)
open scoped TensorProduct

namespace HodgeLean.Foundations.Library.BaseChange

/-- Transport the geometric section comparison on a spectrum chart pair to
the pure-tensor law for the original cartesian square.
Source: Hartshorne, Algebraic Geometry (1977), III §12, Corollary 12.9
and Theorem 12.11, for the projective degree-zero application. The
coordinate transport is a Lean bridge. -/
theorem projectiveChartTensor_bijective
    {X Y X' Y' : Scheme.{0}}
    (p : X ⟶ Y) (p' : X' ⟶ Y') (a : X' ⟶ X) (b : Y' ⟶ Y)
    (w : p' ≫ b = a ≫ p) (cart : IsPullback p' a b p) (N : X.Modules)
    (U : Y.affineOpens) (V : Y'.affineOpens) (h : V.1 ≤ b ⁻¹ᵁ U.1)
    [IsNoetherianRing Γ(Y, U.1)]
    [IsProjective (Limits.pullback.snd p U.2.fromSpec)]
    [((Scheme.Modules.pullback (Limits.pullback.fst p U.2.fromSpec)).obj N).IsQuasicoherent]
    [((Scheme.Modules.pullback (Limits.pullback.fst p U.2.fromSpec)).obj N).IsFiniteType]
    (hFlat :
      let f := Limits.pullback.snd p U.2.fromSpec
      let L := (Scheme.Modules.pullback (Limits.pullback.fst p U.2.fromSpec)).obj N
      ∀ W : (Limits.pullback p U.2.fromSpec).Opens, IsAffineOpen W →
        Module.Flat Γ(Y, U.1) (Scheme.Modules.sectionModuleOverBase f L W))
    (hFibre :
      let f := Limits.pullback.snd p U.2.fromSpec
      let L := (Scheme.Modules.pullback (Limits.pullback.fst p U.2.fromSpec)).obj N
      ∃ K : ∀ (m : Ideal Γ(Y, U.1)) [m.IsMaximal],
        (Limits.pullback f
          (Scheme.TwoAffineOpenCover.specMap Γ(Y, U.1) m.ResidueField)).OrderedAffineCover,
      ∀ (m : Ideal Γ(Y, U.1)) [m.IsMaximal],
        Subsingleton ((Scheme.Modules.toOModulePresheaf
          (Limits.pullback.snd f
            (Scheme.TwoAffineOpenCover.specMap Γ(Y, U.1) m.ResidueField))
          ((Scheme.Modules.pullback (Limits.pullback.fst f
            (Scheme.TwoAffineOpenCover.specMap Γ(Y, U.1) m.ResidueField))).obj L)).HSucc
          (K m) 0)) :
    letI : Algebra Γ(Y, U.1) Γ(Y', V.1) := (b.appLE U.1 V.1 h).hom.toAlgebra
    ∃ t : Γ(Y', V.1) ⊗[Γ(Y, U.1)] Γ((pushforward p).obj N, U.1) →ₗ[Γ(Y', V.1)]
        Γ((pushforward p').obj ((Scheme.Modules.pullback a).obj N), V.1),
      IsPushforwardBaseChangeChartTensor p p' a b w N U.1 V.1 h t ∧ Function.Bijective t :=
  projectiveChartTensor_bijective_aux p p' a b w cart N U V h hFlat hFibre

example
    {X Y X' Y' : Scheme.{0}}
    (p : X ⟶ Y) (p' : X' ⟶ Y') (a : X' ⟶ X) (b : Y' ⟶ Y)
    (w : p' ≫ b = a ≫ p) (cart : IsPullback p' a b p) (N : X.Modules)
    (U : Y.affineOpens) (V : Y'.affineOpens) (h : V.1 ≤ b ⁻¹ᵁ U.1)
    [IsNoetherianRing Γ(Y, U.1)]
    [IsProjective (Limits.pullback.snd p U.2.fromSpec)]
    [((Scheme.Modules.pullback (Limits.pullback.fst p U.2.fromSpec)).obj N).IsQuasicoherent]
    [((Scheme.Modules.pullback (Limits.pullback.fst p U.2.fromSpec)).obj N).IsFiniteType]
    (hFlat :
      let f := Limits.pullback.snd p U.2.fromSpec
      let L := (Scheme.Modules.pullback (Limits.pullback.fst p U.2.fromSpec)).obj N
      ∀ W : (Limits.pullback p U.2.fromSpec).Opens, IsAffineOpen W →
        Module.Flat Γ(Y, U.1) (Scheme.Modules.sectionModuleOverBase f L W))
    (hFibre :
      let f := Limits.pullback.snd p U.2.fromSpec
      let L := (Scheme.Modules.pullback (Limits.pullback.fst p U.2.fromSpec)).obj N
      ∃ K : ∀ (m : Ideal Γ(Y, U.1)) [m.IsMaximal],
        (Limits.pullback f
          (Scheme.TwoAffineOpenCover.specMap Γ(Y, U.1) m.ResidueField)).OrderedAffineCover,
      ∀ (m : Ideal Γ(Y, U.1)) [m.IsMaximal],
        Subsingleton ((Scheme.Modules.toOModulePresheaf
          (Limits.pullback.snd f
            (Scheme.TwoAffineOpenCover.specMap Γ(Y, U.1) m.ResidueField))
          ((Scheme.Modules.pullback (Limits.pullback.fst f
            (Scheme.TwoAffineOpenCover.specMap Γ(Y, U.1) m.ResidueField))).obj L)).HSucc
          (K m) 0)) :
    letI : Algebra Γ(Y, U.1) Γ(Y', V.1) := (b.appLE U.1 V.1 h).hom.toAlgebra
    ∃ t : Γ(Y', V.1) ⊗[Γ(Y, U.1)] Γ((pushforward p).obj N, U.1) →ₗ[Γ(Y', V.1)]
        Γ((pushforward p').obj ((Scheme.Modules.pullback a).obj N), V.1),
      IsPushforwardBaseChangeChartTensor p p' a b w N U.1 V.1 h t ∧ Function.Bijective t :=
  projectiveChartTensor_bijective p p' a b w cart N U V h hFlat hFibre

end HodgeLean.Foundations.Library.BaseChange
