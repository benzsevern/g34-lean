module
-- shake: keep-all

public import HodgeLean.Foundations.Library.Analytic.Analytification
public import HodgeLean.Foundations.Library.Hilbert.GrassmannianDegreeQuotientDefs
public import HodgeLean.Foundations.Program.CycleSpreadingDefs
public import HodgeLean.Foundations.Program.RelativeAbelianSchemeAPIDefs

@[expose] public noncomputable section

open AlgebraicGeometry AlgebraicGeometry.ComplexPoint CategoryTheory CategoryTheory.Limits
open HodgeLean.Foundations.Analytic HodgeLean.Foundations.Library.Hilbert HodgeLean.Papers
open scoped ContDiff Manifold

namespace HodgeLean.Foundations.Program.G34Native

/-- The flat embedded families with fixed geometric Hilbert polynomial for a projective
family over a moduli base. The twists are the powers of its projective polarization.
Source: G34 v1.5, Lemma 6.1, first paragraph of the proof. -/
def IsRelativeHilbertFamily {S X T : Scheme.{0}} (f : X ⟶ S) (t : T ⟶ S)
    (twist : ℕ → X.Modules) (P : Polynomial ℚ) (I : (pullback f t).IdealSheafData) : Prop :=
  let p := I.subschemeι ≫ pullback.snd f t
  Flat p ∧ LocallyOfFinitePresentation p ∧ QuasiCompact p ∧ QuasiSeparated p ∧
    ∀ (K : Type) [Field K] [IsAlgClosed K] (z : Spec (CommRingCat.of K) ⟶ T),
      let a := pullback.map f (z ≫ t) f t (𝟙 X) z (𝟙 S) (by simp) (by simp)
      let J := I.comap a
      let pz := J.subschemeι ≫ pullback.snd f (z ≫ t)
      let jz := J.subschemeι ≫ pullback.fst f (z ≫ t)
      ∃ N : ℕ, ∀ d ≥ N,
        let M := (Scheme.Modules.pushforward pz).obj ((Scheme.Modules.pullback jz).obj (twist d))
        Module.Finite Γ(Spec (CommRingCat.of K), ⊤) Γ(M, ⊤) ∧
          (Module.finrank Γ(Spec (CommRingCat.of K), ⊤) Γ(M, ⊤) : ℚ) = P.eval (d : ℚ)

example {S X T : Scheme.{0}} {f : X ⟶ S} {t : T ⟶ S} {twist : ℕ → X.Modules}
    {P : Polynomial ℚ} {I : (pullback f t).IdealSheafData}
    (h : IsRelativeHilbertFamily f t twist P I) : Flat (I.subschemeι ≫ pullback.snd f t) :=
  h.1

/-- A relative Hilbert scheme with its universal embedded family. The representing
bijection onto the flat fixed-polynomial ideals is specified by pullback of the universal ideal along each test map.
Source: G34 v1.5, Lemma 6.1, first two paragraphs of the proof. -/
structure RelativeHilbertRepresentative {S X : Scheme.{0}} (f : X ⟶ S)
    (twist : ℕ → X.Modules) (P : Polynomial ℚ) where
  space : Over S
  projective : IsProjective space.hom
  universal : (pullback f space.hom).IdealSheafData
  flatFamily : IsRelativeHilbertFamily f space.hom twist P universal
  represents (T : Over S) :
    Function.Injective
      (fun g : T ⟶ space =>
        universal.comap (pullback.map f T.hom f space.hom (𝟙 X) g.left (𝟙 S)
          (by simp) (by simp only [Category.comp_id, Over.w]))) ∧
      ∀ I : (pullback f T.hom).IdealSheafData,
        IsRelativeHilbertFamily f T.hom twist P I ↔
          ∃ g : T ⟶ space,
            universal.comap (pullback.map f T.hom f space.hom (𝟙 X) g.left (𝟙 S)
              (by simp) (by simp only [Category.comp_id, Over.w])) = I

example {S X : Scheme.{0}} {f : X ⟶ S} {twist : ℕ → X.Modules}
    {P : Polynomial ℚ} (H : RelativeHilbertRepresentative f twist P) :
    IsRelativeHilbertFamily f H.space.hom twist P H.universal :=
  H.flatFamily

/-- The moduli-side relative Hilbert schemes and the marked pullback of their ambient
family. Each marked fibre is identified over ℂ with the corresponding moduli fibre.
Source: G34 v1.5, §2.2 and Lemma 6.1. -/
structure MarkedRelativeHilbertSpaces (F : wtr_UniversalFamily 4 1)
    (M : Over (Spec ↧ℂ))
    [LocallyOfFiniteType M.hom] [QuasiCompact M.hom] [IsSeparated M.hom]
    (A : RelativeAbelianScheme M.left)
    (q : wtr_Domain 4 → ComplexPoint M) where
  polarizationDim : ℕ
  polarization : A.total.left ⟶ (degreeProjectiveSpace polarizationDim).left
  polarizationOverBase : A.total.hom ≫ M.hom =
    polarization ≫ (degreeProjectiveSpace polarizationDim).hom
  projectiveEmbedding : IsClosedImmersion
    (pullback.lift A.total.hom polarization polarizationOverBase)
  fibreIso (m : wtr_Domain 4) :
    (b1_complexFiber A (q m)).total ≅ (F.univ m).X
  hilbert (P : Polynomial ℚ) (hP : P.natDegree = 4) :
    RelativeHilbertRepresentative A.total.hom
      (fun d ↦ (Scheme.Modules.pullback polarization).obj
        (projectiveDegreeTwist polarizationDim d)) P

example {F : wtr_UniversalFamily 4 1} {M : Over (Spec ↧ℂ)}
    [LocallyOfFiniteType M.hom] [QuasiCompact M.hom] [IsSeparated M.hom]
    {A : RelativeAbelianScheme M.left} {q : wtr_Domain 4 → ComplexPoint M}
    (H : MarkedRelativeHilbertSpaces F M A q)
    (P : Polynomial ℚ) (hP : P.natDegree = 4) : IsProjective (H.hilbert P hP).space.hom :=
  (H.hilbert P hP).projective

end HodgeLean.Foundations.Program.G34Native
