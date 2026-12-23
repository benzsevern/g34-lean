module
-- shake: keep-all

public import HodgeLean.Foundations.Program.FoundationVocabDefs
public import HodgeConjecture.Definitions.AlgebraicGeometry.ComplexPoint.Basic
public import HodgeConjecture.Lemmas.AlgebraicGeometry.Smooth.AffineRelativeDimension
public import Mathlib.AlgebraicGeometry.FunctionField
public import Mathlib.AlgebraicGeometry.Geometrically.Integral
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.PullbackCarrier

/-! # Local constancy of the relative dimension near a geometrically integral fibre (H-mod U1 (L))

A smooth morphism `f : X ⟶ Y` is smooth of *some* relative dimension near each point of `X`, and
the relative dimension is locally constant on `X`, not on `Y`. This file shows that it is constant
over a Zariski neighbourhood of a complex point `y` of `Y` when `f` is universally closed and
geometrically integral, and applies it to relative abelian schemes, which gives step (L)
`relTorus_localDimension` of the H-mod U1 split.
- `exists_smoothOfRelativeDimension_nbhd_of_fibre`: the fibre `X ×_Y Spec ℂ` over a complex point
  is integral (geometric integrality) and smooth over `ℂ`, hence smooth of one relative dimension `r`
  (upstream `Smooth.exists_smoothOfRelativeDimension`); every standard smooth chart of `f` through a
  point of the fibre has relative dimension `r`, because its base change is a nonempty open of the
  fibre and the relative dimension of a smooth integral complex scheme is its dimension (upstream
  `SmoothOfRelativeDimension.dim_eq`).
- `exists_open_smoothOfRelativeDimension_of_isClosedMap`: if every point over `y` has an open
  neighbourhood on which `f` is smooth of relative dimension `r`, and `f` is a closed map, then the
  complement `W` of the image of the points without such a neighbourhood is an open around `y`, and
  `X ×_Y V → V` is smooth of relative dimension `r` for every open `V ≤ W` (local at the source,
  Mathlib `IsZariskiLocalAtSource.of_iSup_eq_top`).
- `exists_open_smoothOfRelativeDimension`: the two together, for `f` smooth, universally closed and
  geometrically integral.
- `relTorus_exists_open_relDim`: the statement of (L) for a relative abelian scheme `A → M`.
Nothing is claimed about the value of `r` beyond its constancy. -/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open HodgeLean.Foundations.Program

namespace HodgeLean.Foundations.Library.Families.RelativeDimensionLocus

/-- **Constant relative dimension over a neighbourhood, from a closed map.** Let `f : X ⟶ Y` be a
morphism whose underlying map is closed, `y : Y` a point, and suppose every point of `X` over `y`
has an open neighbourhood `U` with `U ⟶ Y` smooth of relative dimension `r`. Then there is an open
`W ∋ y` such that `X ×_Y V → V` is smooth of relative dimension `r` for every open `V ≤ W`: take `W`
the complement of the image of the closed set of points without such a neighbourhood.
Source: Grothendieck, EGA IV₄, Publ. Math. IHÉS 32 (1967), Proposition 17.10.2 (local constancy of
the relative dimension; checked against source); Mathlib `IsZariskiLocalAtSource.of_iSup_eq_top`,
`isPullback_morphismRestrict`, `IsPullback.paste_vert`. -/
theorem exists_open_smoothOfRelativeDimension_of_isClosedMap {X Y : Scheme} (f : X ⟶ Y)
    (hf : IsClosedMap f) (r : ℕ) (y : Y)
    (h : ∀ a : X, f a = y → ∃ U : X.Opens, a ∈ U ∧ SmoothOfRelativeDimension r (U.ι ≫ f)) :
    ∃ W : Y.Opens, y ∈ W ∧
      ∀ V : Y.Opens, V ≤ W → SmoothOfRelativeDimension r (pullback.snd f V.ι) := by
  let S : Set X := {a | ∃ U : X.Opens, a ∈ U ∧ SmoothOfRelativeDimension r (U.ι ≫ f)}
  have hS : IsOpen S := isOpen_iff_forall_mem_open.2 fun a ⟨U, haU, hU⟩ ↦
    ⟨U, fun b hb ↦ ⟨U, hb, hU⟩, U.isOpen, haU⟩
  let W : Y.Opens := ⟨(f '' Sᶜ)ᶜ, (hf _ hS.isClosed_compl).isOpen_compl⟩
  refine ⟨W, ?_, fun V hV ↦ ?_⟩
  · rintro ⟨a, ha, hay⟩
    exact ha (h a hay)
  · have hloc : IsZariskiLocalAtSource (@SmoothOfRelativeDimension r) :=
      @HasRingHomProperty.instIsZariskiLocalAtSource _ _ inferInstance
    have hmem : ∀ p, pullback.fst f V.ι p ∈ S := by
      intro p
      by_contra hp
      have hq : f (pullback.fst f V.ι p) = V.ι (pullback.snd f V.ι p) := by
        rw [← Scheme.Hom.comp_apply, pullback.condition, Scheme.Hom.comp_apply]
      have hV' : V.ι (pullback.snd f V.ι p) ∈ W := hV (pullback.snd f V.ι p).2
      exact hV' ⟨_, hp, hq⟩
    choose U hU hUr using hmem
    have hbc := smoothOfRelativeDimension_isStableUnderBaseChange r
    refine IsZariskiLocalAtSource.of_iSup_eq_top (P := @SmoothOfRelativeDimension r)
      (fun p ↦ pullback.fst f V.ι ⁻¹ᵁ U p) ?_ fun p ↦ ?_
    · exact top_le_iff.mp fun p _ ↦ TopologicalSpace.Opens.mem_iSup.2 ⟨p, hU p⟩
    · exact MorphismProperty.of_isPullback (P := @SmoothOfRelativeDimension r)
        ((isPullback_morphismRestrict (pullback.fst f V.ι) (U p)).paste_vert
          (IsPullback.of_hasPullback f V.ι)) (hUr p)

/-- **The relative dimension along a geometrically integral fibre.** Let `f : X ⟶ Y` be smooth and
geometrically integral, and `y : Spec ℂ ⟶ Y` a complex point. There is `r` such that every point `a`
of `X` over `y` has an open neighbourhood `U` with `U ⟶ Y` smooth of relative dimension `r`: the
fibre `X ×_Y Spec ℂ` is integral and smooth over `ℂ`, so smooth of one relative dimension `r`, and a
standard smooth chart of `f` of relative dimension `n` through `a` base changes to a nonempty open of
the fibre, smooth over `ℂ` of relative dimensions `n` and `r`, so `n = r` (both are its dimension).
Source: Grothendieck, EGA IV₄, Publ. Math. IHÉS 32 (1967), Proposition 17.10.2 (checked against source);
HodgeConjecture `Smooth.exists_smoothOfRelativeDimension`, `SmoothOfRelativeDimension.dim_eq`,
`smoothOfRelativeDimension_resLE_of_isStandardSmooth` (at `2ead713`); Mathlib
`GeometricallyIntegral`, `Smooth.exists_isStandardSmooth`, `Scheme.Pullback.exists_preimage_pullback`. -/
theorem exists_smoothOfRelativeDimension_nbhd_of_fibre {X Y : Scheme.{0}} (f : X ⟶ Y) [Smooth f]
    [GeometricallyIntegral f] (y : Spec (CommRingCat.of ℂ) ⟶ Y) :
    ∃ r : ℕ, ∀ (a : X) (t : Spec (CommRingCat.of ℂ)), f a = y t →
      ∃ U : X.Opens, a ∈ U ∧ SmoothOfRelativeDimension r (U.ι ≫ f) := by
  have : IsIntegral (pullback f y) :=
    GeometricallyIntegral.geometrically_isIntegral y _ _ (IsPullback.of_hasPullback f y)
  obtain ⟨r, hr⟩ := Smooth.exists_smoothOfRelativeDimension (pullback.snd f y)
  refine ⟨r, fun a t hat ↦ ?_⟩
  obtain ⟨U', hU', U, hU, haU, e, hs⟩ := Smooth.exists_isStandardSmooth f a
  obtain ⟨n, hn⟩ := RingHom.IsStandardSmooth.exists_isStandardSmoothOfRelativeDimension hs
  have h₁ : SmoothOfRelativeDimension n (f.resLE U' U e) :=
    smoothOfRelativeDimension_resLE_of_isStandardSmooth f hU' hU e hn
  have h₂ : SmoothOfRelativeDimension n (U.ι ≫ f) := by
    rw [← Scheme.Hom.resLE_comp_ι f e]
    exact smoothOfRelativeDimension_comp n 0 (f.resLE U' U e) U'.ι
  refine ⟨U, haU, ?_⟩
  obtain ⟨z, hz, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := f) (g := y) a t hat
  let O : (pullback f y).Opens := pullback.fst f y ⁻¹ᵁ U
  have : Nonempty O := ⟨⟨z, show pullback.fst f y z ∈ U from hz ▸ haU⟩⟩
  have hOn : SmoothOfRelativeDimension n (O.ι ≫ pullback.snd f y) :=
    have hbc := smoothOfRelativeDimension_isStableUnderBaseChange n
    MorphismProperty.of_isPullback (P := @SmoothOfRelativeDimension n)
      ((isPullback_morphismRestrict (pullback.fst f y) U).paste_vert
        (IsPullback.of_hasPullback f y)) h₂
  have hloc : IsZariskiLocalAtSource (@SmoothOfRelativeDimension r) :=
    @HasRingHomProperty.instIsZariskiLocalAtSource _ _ inferInstance
  have hOr : SmoothOfRelativeDimension r (O.ι ≫ pullback.snd f y) :=
    IsZariskiLocalAtSource.comp hr O.ι
  have : Smooth (O.ι ≫ pullback.snd f y) := SmoothOfRelativeDimension.smooth r _
  have e₁ := SmoothOfRelativeDimension.dim_eq (O.ι ≫ pullback.snd f y) n
  have e₂ := SmoothOfRelativeDimension.dim_eq (O.ι ≫ pullback.snd f y) r
  exact (e₁.symm.trans e₂) ▸ h₂

/-- **Constant relative dimension near a complex point.** For `f : X ⟶ Y` smooth, universally
closed and geometrically integral, and a complex point `y : Spec ℂ ⟶ Y`, there are an open
`W ⊆ Y` containing the image of `y` and `r` such that `X ×_Y V → V` is smooth of relative
dimension `r` for every open `V ≤ W`.
Source: Grothendieck, EGA IV₄, Publ. Math. IHÉS 32 (1967), Proposition 17.10.2 (checked against source);
`exists_smoothOfRelativeDimension_nbhd_of_fibre`,
`exists_open_smoothOfRelativeDimension_of_isClosedMap`; Mathlib `Scheme.Hom.isClosedMap`. -/
theorem exists_open_smoothOfRelativeDimension {X Y : Scheme.{0}} (f : X ⟶ Y) [Smooth f]
    [UniversallyClosed f] [GeometricallyIntegral f] (y : Spec (CommRingCat.of ℂ) ⟶ Y)
    (t : Spec (CommRingCat.of ℂ)) :
    ∃ (W : Y.Opens) (r : ℕ), y t ∈ W ∧
      ∀ V : Y.Opens, V ≤ W → SmoothOfRelativeDimension r (pullback.snd f V.ι) := by
  obtain ⟨r, hr⟩ := exists_smoothOfRelativeDimension_nbhd_of_fibre f y
  obtain ⟨W, hW, hWV⟩ := exists_open_smoothOfRelativeDimension_of_isClosedMap f f.isClosedMap r
    (y t) fun a ha ↦ hr a t ha
  exact ⟨W, r, hW, hWV⟩

/-- **(L) for relative abelian schemes.** For a relative abelian scheme `A → M` over a complex
scheme `M` and a complex point `σ` of `M`, there are an open `W ⊆ M` with `σ` over `W` and `r` such
that `A ×_M V → V` is smooth of relative dimension `r` for every open `V ≤ W`. The structure map is
smooth, proper and geometrically integral (`RelativeAbelianScheme`), so
`exists_open_smoothOfRelativeDimension` applies at `σ`. Source: Mumford, Abelian Varieties, 1970
edition, §6 (the fibres of an abelian scheme are abelian varieties, hence irreducible; citation not
checked against the text); Grothendieck, EGA IV₄, Publ. Math. IHÉS 32 (1967), Proposition 17.10.2
(checked against source); `exists_open_smoothOfRelativeDimension`. -/
theorem relTorus_exists_open_relDim (M : Over (Spec (CommRingCat.of ℂ)))
    (A : RelativeAbelianScheme M.left) (σ : ComplexPoint M) :
    ∃ (W : M.left.Opens) (r : ℕ), σ ∈ Point.overOpen W ∧
      ∀ V : M.left.Opens, V ≤ W → SmoothOfRelativeDimension r (pullback.snd A.total.hom V.ι) := by
  have := A.smooth
  have := A.proper
  have := A.geometricallyIntegral
  obtain ⟨W, r, hW, hWV⟩ :=
    exists_open_smoothOfRelativeDimension A.total.hom σ.left (IsLocalRing.closedPoint ℂ)
  exact ⟨W, r, hW, hWV⟩

end HodgeLean.Foundations.Library.Families.RelativeDimensionLocus

#print axioms HodgeLean.Foundations.Library.Families.RelativeDimensionLocus.exists_open_smoothOfRelativeDimension_of_isClosedMap
#print axioms HodgeLean.Foundations.Library.Families.RelativeDimensionLocus.exists_smoothOfRelativeDimension_nbhd_of_fibre
#print axioms HodgeLean.Foundations.Library.Families.RelativeDimensionLocus.exists_open_smoothOfRelativeDimension
#print axioms HodgeLean.Foundations.Library.Families.RelativeDimensionLocus.relTorus_exists_open_relDim
