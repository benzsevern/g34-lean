module
-- shake: keep-all

public import HodgeLean.Foundations.Library.Hilbert.HilbertClosedEmbeddingProofs

/-! # Closed-embedding reduction of relative Hilbert families (H-hilb unit U10)

Implication from a closed immersion `e : X ⟶ Y` over a base `S` (with
`e ≫ g = f`) to two statements used by the relative Hilbert scheme of a
closed subscheme of `ℙᴺ × S` (`relativeHilbertRepresentative_of_closedEmbedding`).

Claimed. First, for every test morphism `t : T ⟶ S`, the ideal sheaves on
`X ×_S T` are in order-preserving bijection with the ideal sheaves on
`Y ×_S T` that contain the kernel of the base change
`e_T : X ×_S T ⟶ Y ×_S T`, by `I ↦ I.map e_T` and `J ↦ J.comap e_T`, and
this bijection commutes with the restriction along every morphism of test
schemes `u : T' ⟶ T`. Second, under that bijection the predicate
`IsRelativeHilbertFamily` (flat, locally of finite presentation,
quasi-compact, quasi-separated, and fixed geometric Hilbert polynomial) for
the family over `X` with twists `twistX` is equivalent to the same predicate
for the family over `Y` with twists `twistY`, whenever each `twistX d` is
isomorphic to the pullback of `twistY d` along `e`.

Not claimed: any representability, projectivity, containment locus or
statement about a non-closed embedding; the checks module records that the
restriction to ideals above the kernel cannot be dropped.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace HodgeLean.Foundations.Library.Hilbert

/-- For a closed immersion `e : X ⟶ Y` over `S` and a test morphism
`t : T ⟶ S`, the ideal sheaves on `X ×_S T` correspond, as ordered sets, to
the ideal sheaves on `Y ×_S T` above the kernel of the base change `e_T`:
the correspondence is `I ↦ I.map e_T`, with inverse `J ↦ J.comap e_T`, and
it is natural in `T` (restriction along any `u : T' ⟶ T` with `u ≫ t = t'`, on
both sides).
Source: Hartshorne, Algebraic Geometry (GTM 52, Springer 1977), Prop. II.5.9
(closed subschemes correspond to quasi-coherent ideal
sheaves) and Exercise II.3.11(a) (closed immersions are stable under base
extension), citation not checked against the text; consumer step G34 v1.5 (weil-qsqrt3-v1.5.tex),
Lemma 6.1 (`lem:locus`), proof, first paragraph (relative Hilbert schemes of
the fibres, TeX line 357). -/
theorem idealSheafData_closedImmersion_equiv {X Y S T : Scheme.{u}} (f : X ⟶ S)
    (g : Y ⟶ S) (e : X ⟶ Y) [IsClosedImmersion e] (hfe : e ≫ g = f) (t : T ⟶ S) :
    ∃ E : (pullback f t).IdealSheafData ≃o
        {J : (pullback g t).IdealSheafData // (closedEmbeddingBaseChange f g e hfe t).ker ≤ J},
      (∀ I, (E I : (pullback g t).IdealSheafData) =
        I.map (closedEmbeddingBaseChange f g e hfe t)) ∧
      (∀ J, E.symm J = J.1.comap (closedEmbeddingBaseChange f g e hfe t)) ∧
      ∀ {T' : Scheme.{u}} (t' : T' ⟶ S) (u : T' ⟶ T) (hu : u ≫ t = t')
          (I : (pullback f t).IdealSheafData),
        (I.comap (pullback.map f t' f t (𝟙 X) u (𝟙 S) (by simp) (by simp [hu]))).map
            (closedEmbeddingBaseChange f g e hfe t') =
          (I.map (closedEmbeddingBaseChange f g e hfe t)).comap
            (pullback.map g t' g t (𝟙 Y) u (𝟙 S) (by simp) (by simp [hu])) :=
  idealSheafData_closedImmersion_equiv_aux f g e hfe t

example {X S T : Scheme.{u}} (f : X ⟶ S) (t : T ⟶ S) (I : (pullback f t).IdealSheafData) :
    (I.map (𝟙 _)).comap (𝟙 _) = I := by
  rw [Scheme.IdealSheafData.map_id, Scheme.IdealSheafData.comap_id]

/-- For a closed immersion `e : X ⟶ Y` over `S` and twists on `X` isomorphic to the pullbacks of
twists on `Y`, an ideal `I` on `X ×_S T` is a relative Hilbert family with polynomial `P` exactly
when its image `I.map e_T` on `Y ×_S T` is one: flatness, finite presentation, quasi-compactness and
quasi-separatedness of the subscheme over `T`, and the geometric Hilbert polynomial of every
geometric fibre, are unchanged. Source: Nitsure, Construction of Hilbert and Quot Schemes,
arXiv:math/0504590v1, §5, the reduction from a closed subscheme of `ℙᴺ_S` to `ℙᴺ_S` (Theorem 5.1 and
the paragraph after it), citation not checked against the text; Hartshorne, Algebraic Geometry (GTM
52, Springer 1977), III §9 (flatness) and Proposition II.5.8(c) and Exercise II.5.5 (direct images
along closed immersions), citation not checked against the text; consumer step G34 v1.5
(weil-qsqrt3-v1.5.tex), Lemma 6.1 (`lem:locus`), proof, first paragraph. -/
theorem isRelativeHilbertFamily_closedImmersion_iff {X Y S T : Scheme.{0}} (f : X ⟶ S)
    (g : Y ⟶ S) (e : X ⟶ Y) [IsClosedImmersion e] (hfe : e ≫ g = f) (t : T ⟶ S)
    (twistX : ℕ → X.Modules) (twistY : ℕ → Y.Modules)
    (htwist : ∀ d, Nonempty (twistX d ≅ (Scheme.Modules.pullback e).obj (twistY d)))
    (P : Polynomial ℚ) (I : (pullback f t).IdealSheafData) :
    Program.G34Native.IsRelativeHilbertFamily f t twistX P I ↔
      Program.G34Native.IsRelativeHilbertFamily g t twistY P
        (I.map (closedEmbeddingBaseChange f g e hfe t)) :=
  isRelativeHilbertFamily_closedImmersion_iff_aux f g e hfe t twistX twistY htwist P I

example {X : Scheme.{0}} (twist : ℕ → X.Modules) :
    ∀ d, Nonempty (twist d ≅ (Scheme.Modules.pullback (𝟙 X)).obj (twist d)) :=
  fun d ↦ ⟨((Scheme.Modules.pullbackId X).app (twist d)).symm⟩

end HodgeLean.Foundations.Library.Hilbert
