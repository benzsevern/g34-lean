module

public import HodgeLean.Foundations.Library.Hilbert.FlatFibreGysinProofs

@[expose] public section

/-! # Fibre restriction of normalized cycle classes over a smooth base (P-d unit PD1)

Two statements, with the one-step inputs they are derived from:

* `f4_openImmersion_isHolFun`: holomorphic functions for the analytification of an open
  subscheme `U ⊆ Z` are holomorphic for that of `Z` on open sets inside `U(ℂ)`.
* `imageCycle_restrict_open_apply`: the image cycle of `K ×_Z U` is the restriction of that of
  `K` (coefficients agree at points of `U`).
* `a3b4_IsCycleClass_restrict_open`: the normalized cycle class of the image cycle of a closed
  subscheme `K ⊆ Z` restricts, along the complex points of an open subscheme `U ⊆ Z`, to a
  normalized cycle class of the image cycle of `K ∩ U` in `U`.
* `fibreGysin_of_flat_smoothBase`: for `Z` smooth over a smooth complex base `S` and `K ⊆ Z` flat
  over `S`, the normalized class of `K` restricts, along the complex points of the fibre
  `Z_s = Z ×_S s` over a complex point `s` of `S`, to a normalized class of the fibre cycle of
  `K_s` in `Z_s`, generic lengths and nonreduced fibres included. This generalizes
  `HodgeLean.Adapters.a3b4a_hypersurfaceGysin` (base `𝔸¹`) to a smooth base of any dimension.

Scope: implication from the normalized class of `K` on `Z`; the class on the fibre is the pullback
of the given class, not a new choice. Not claimed here: the comparison with sheaf-theoretic or
Hilbert-ideal classes (units PD2, PD3), and anything about families of fibres along paths
(PD5). The open restriction is derived from `f4_openImmersion_isHolFun` and
`imageCycle_restrict_open_apply`. The fibre statement is derived, by induction on the relative
dimension of the base, from the open restriction, the base `𝔸¹` case, and the one-step inputs
`smoothBase_exists_open_relDim`, `smoothBase_exists_line_coordinate`,
`etaleBase_section_isOpenImmersion` and `lineFibre_coheight` (stated at the end of this file).
Every one-step input has a body in `FlatFibreGysinProofs`.

DEPARTS: paper cites the local constancy of fibre classes of a flat family of subschemes
(G34 v1.5 `lem:locus` l.359; Voisin II, proof of Theorem 3.33, p. 94); here P-d gives its own
proof: `fibreGysin_of_flat_smoothBase` (PD1, Gysin restriction over a smooth base by induction on
its dimension from the base `𝔸¹` case `a3b4a_hypersurfaceGysin`), the supported fibre class
`flatFamily_supportedFibreClass` (PD2), the natural singular comparison `g34_pd3nat_supply` (PD3),
the explicit lattice-cylinder marking `G34PD4LatticeCylinder.g34_latticeCylinder_hmark` in place
of an Ehresmann trivialization (PD4) and `complexPointsPullbackHomeomorph` (complex points of
fibre products), assembled in `g34_pd7_holds`.
-/

noncomputable section
namespace HodgeLean.Foundations.Library.Hilbert
open CategoryTheory Limits AlgebraicGeometry AlgebraicTopology.Singular HodgeLean.Adapters
open HodgeLean.Foundations.Analytic Topology

/-- Holomorphic functions extend along open immersions: a function on an open set `W` of complex
points of `Z` lying in the image of an open subscheme `U` is holomorphic for the analytification of
`Z` when its pullback to `U(ℂ)` is holomorphic for the analytification of `U`. Source: Serre,
*Géométrie algébrique et géométrie analytique*, Ann. Inst. Fourier 6 (1956), §2, no. 5
(analytification is local: an open subscheme gives an open subspace), citation not checked against
the text; Grauert–Remmert, *Coherent Analytic Sheaves* (1984), §1.1.5. -/
theorem f4_openImmersion_isHolFun {Z : Scheme.{0}} {q : Z ⟶ Spec (CommRingCat.of ℂ)}
    [IsNoetherian Z] [LocallyOfFiniteType q] [QuasiCompact q] [IsSeparated q] (U : Z.Opens)
    (W : Set (ComplexPoint (Over.mk q))) (hWo : IsOpen W)
    (hW : W ⊆ Set.range (a3b4_anMap (q' := q) U.ι rfl)) (g : W → ℂ) :
    haveI := flatFibre_open_isNoetherian U
    haveI : LocallyOfFiniteType (Over.mk q).hom := ‹LocallyOfFiniteType q›
    haveI : QuasiCompact (Over.mk q).hom := ‹QuasiCompact q›
    haveI : IsSeparated (Over.mk q).hom := ‹IsSeparated q›
    haveI : LocallyOfFiniteType (Over.mk (U.ι ≫ q)).hom :=
      inferInstanceAs (LocallyOfFiniteType (U.ι ≫ q))
    haveI : QuasiCompact (Over.mk (U.ι ≫ q)).hom := inferInstanceAs (QuasiCompact (U.ι ≫ q))
    haveI : IsSeparated (Over.mk (U.ι ≫ q)).hom := inferInstanceAs (IsSeparated (U.ι ≫ q))
    (f4_analytification (Over.mk (U.ι ≫ q))).IsHolFun
        (fun y : (a3b4_anMap (q' := q) U.ι rfl) ⁻¹' W => g ⟨_, y.2⟩) →
      (f4_analytification (Over.mk q)).IsHolFun g :=
  f4_openImmersion_isHolFun_aux U W hWo hW g

example {Z : Scheme.{0}} {q : Z ⟶ Spec (CommRingCat.of ℂ)}
    [IsNoetherian Z] [LocallyOfFiniteType q] [QuasiCompact q] [IsSeparated q] (U : Z.Opens)
    (W : Set (ComplexPoint (Over.mk q))) (hWo : IsOpen W)
    (hW : W ⊆ Set.range (a3b4_anMap (q' := q) U.ι rfl)) (g : W → ℂ) :
    haveI := flatFibre_open_isNoetherian U
    haveI : LocallyOfFiniteType (Over.mk q).hom := ‹LocallyOfFiniteType q›
    haveI : QuasiCompact (Over.mk q).hom := ‹QuasiCompact q›
    haveI : IsSeparated (Over.mk q).hom := ‹IsSeparated q›
    haveI : LocallyOfFiniteType (Over.mk (U.ι ≫ q)).hom :=
      inferInstanceAs (LocallyOfFiniteType (U.ι ≫ q))
    haveI : QuasiCompact (Over.mk (U.ι ≫ q)).hom := inferInstanceAs (QuasiCompact (U.ι ≫ q))
    haveI : IsSeparated (Over.mk (U.ι ≫ q)).hom := inferInstanceAs (IsSeparated (U.ι ≫ q))
    (f4_analytification (Over.mk (U.ι ≫ q))).IsHolFun
        (fun y : (a3b4_anMap (q' := q) U.ι rfl) ⁻¹' W => g ⟨_, y.2⟩) →
      (f4_analytification (Over.mk q)).IsHolFun g :=
  f4_openImmersion_isHolFun U W hWo hW g

/-- Image cycles restrict to open subschemes: the coefficient of the image cycle of `K ×_Z U ⟶ U` at
a point `w` of `U` is the coefficient of the image cycle of `K ⟶ Z` at `w`. Source: Fulton,
*Intersection Theory*, second edition (1998), §1.5 (the cycle `[K]` and its restriction to an open
set), citation not checked against the text; Stacks Project, Tag 01JU (base change of closed
immersions along open immersions). -/
theorem imageCycle_restrict_open_apply {Z K : Scheme.{0}} [IsNoetherian Z] (U : Z.Opens)
    (i : K ⟶ Z) (hi : IsClosedImmersion i) (w : (U : Scheme.{0})) :
    a3b3_imageCycle (pullback.snd i U.ι) (flatFibre_open_isNoetherian U) w =
      a3b3_imageCycle i inferInstance (U.ι w) :=
  imageCycle_restrict_open_apply_aux U i hi w

example {Z K : Scheme.{0}} [IsNoetherian Z] (U : Z.Opens)
    (i : K ⟶ Z) (hi : IsClosedImmersion i) (w : (U : Scheme.{0})) :
    a3b3_imageCycle (pullback.snd i U.ι) (flatFibre_open_isNoetherian U) w =
      a3b3_imageCycle i inferInstance (U.ι w) :=
  imageCycle_restrict_open_apply U i hi w

/-- Normalized cycle classes restrict to open subschemes: the restriction along `U(ℂ) ⊆ Z(ℂ)` of a
normalized class of the image cycle of `K` is a normalized class of the image cycle of `K ×_Z U` in
`U`. Source: Fulton, *Intersection Theory*, second edition (1998), §19.1 (the class `cl(V)` is local
on `Z`) and §1.5 (restriction of cycles to opens), citation not checked against the text; the
predicate is `HodgeLean.Adapters.a3b4_IsCycleClass`. -/
theorem a3b4_IsCycleClass_restrict_open
    {Z K : Scheme.{0}} {q : Z ⟶ Spec (CommRingCat.of ℂ)} [IsNoetherian Z]
    [LocallyOfFiniteType q] [QuasiCompact q] [IsSeparated q]
    (U : Z.Opens) (i : K ⟶ Z) (hi : IsClosedImmersion i) (c : ℕ)
    (β : RelativeCohomology ℚ (TopPair.ofSubset (X := a3b4_an q)
      (a3b4_cycleSupport q (a3b3_imageCycle i inferInstance))ᶜ) (2 * c))
    (hβ : a3b4_IsCycleClass q (a3b3_imageCycle i inferInstance) c β) :
    haveI := flatFibre_open_isNoetherian U
    ∃ hS, a3b4_IsCycleClass (U.ι ≫ q)
      (a3b3_imageCycle (pullback.snd i U.ι) (flatFibre_open_isNoetherian U)) c
      (relativeCohomologyMap ℚ (2 * c)
        (a3b4_supportPairMap (a3b4_anMap (q' := q) U.ι rfl) _ _ hS) β) :=
  a3b4_IsCycleClass_restrict_open_aux U i hi c β hβ

example
    {Z K : Scheme.{0}} {q : Z ⟶ Spec (CommRingCat.of ℂ)} [IsNoetherian Z]
    [LocallyOfFiniteType q] [QuasiCompact q] [IsSeparated q]
    (U : Z.Opens) (i : K ⟶ Z) (hi : IsClosedImmersion i) (c : ℕ)
    (β : RelativeCohomology ℚ (TopPair.ofSubset (X := a3b4_an q)
      (a3b4_cycleSupport q (a3b3_imageCycle i inferInstance))ᶜ) (2 * c))
    (hβ : a3b4_IsCycleClass q (a3b3_imageCycle i inferInstance) c β) :
    haveI := flatFibre_open_isNoetherian U
    ∃ hS, a3b4_IsCycleClass (U.ι ≫ q)
      (a3b3_imageCycle (pullback.snd i U.ι) (flatFibre_open_isNoetherian U)) c
      (relativeCohomologyMap ℚ (2 * c)
        (a3b4_supportPairMap (a3b4_anMap (q' := q) U.ι rfl) _ _ hS) β) :=
  a3b4_IsCycleClass_restrict_open U i hi c β hβ

/-- Fibre restriction over a smooth base: for `Z` smooth over a smooth complex scheme `S` and a
closed subscheme `K ⊆ Z` flat over `S` of codimension at least `c`, the restriction of the
normalized class of `K` to the fibre `Z_s` over a complex point `s` is the normalized class of the
fibre cycle `[K_s]` in `Z_s`. Source: Fulton, *Intersection Theory*, second edition (1998), §10.1
(families of cycles: for `K` flat over a smooth base the fibre cycle `[K_s]` is the Gysin pullback
`s^![K]`) and §19.2 (the cycle map commutes with Gysin pullback), citation not checked against the
text; the base `𝔸¹` case is `HodgeLean.Adapters.a3b4a_hypersurfaceGysin`. -/
theorem fibreGysin_of_flat_smoothBase
    {Z K S : Scheme.{0}} {q : Z ⟶ Spec (CommRingCat.of ℂ)} [IsNoetherian Z]
    [LocallyOfFiniteType q] [QuasiCompact q] [IsSeparated q]
    (h : Z ⟶ S) [Smooth h] (qS : S ⟶ Spec (CommRingCat.of ℂ)) [Smooth qS] (hq : h ≫ qS = q)
    (i : K ⟶ Z) (hi : IsClosedImmersion i) (hK : K ⟶ S) (hiK : i ≫ h = hK)
    (hflat : Flat hK) (c : ℕ)
    (hc : ∀ ξ ∈ (a3b3_imageCycle i inferInstance).support, (c : ℕ∞) ≤ Order.coheight ξ)
    (β : RelativeCohomology ℚ (TopPair.ofSubset (X := a3b4_an q)
      (a3b4_cycleSupport q (a3b3_imageCycle i inferInstance))ᶜ) (2 * c))
    (hβ : a3b4_IsCycleClass q (a3b3_imageCycle i inferInstance) c β)
    (s : Spec (CommRingCat.of ℂ) ⟶ S) (hs : s ≫ qS = 𝟙 _) :
    haveI := flatFibre_point_locallyOfFiniteType qS s hs
    haveI := flatFibre_point_quasiCompact s
    haveI := flatFibre_point_isSeparated qS s hs
    ∃ hS, a3b4_IsCycleClass (pullback.fst h s ≫ q)
      (a3b3_imageCycle (flatFibreMap i h hK hiK s) (flatFibre_isNoetherian h qS s hs)) c
      (relativeCohomologyMap ℚ (2 * c)
        (a3b4_supportPairMap (a3b4_anMap (q' := q) (pullback.fst h s) rfl) _ _ hS) β) :=
  fibreGysin_of_flat_smoothBase_aux h qS hq i hi hK hiK hflat c hc β hβ s hs

example
    {Z K S : Scheme.{0}} {q : Z ⟶ Spec (CommRingCat.of ℂ)} [IsNoetherian Z]
    [LocallyOfFiniteType q] [QuasiCompact q] [IsSeparated q]
    (h : Z ⟶ S) [Smooth h] (qS : S ⟶ Spec (CommRingCat.of ℂ)) [Smooth qS] (hq : h ≫ qS = q)
    (i : K ⟶ Z) (hi : IsClosedImmersion i) (hK : K ⟶ S) (hiK : i ≫ h = hK)
    (hflat : Flat hK) (c : ℕ)
    (hc : ∀ ξ ∈ (a3b3_imageCycle i inferInstance).support, (c : ℕ∞) ≤ Order.coheight ξ)
    (β : RelativeCohomology ℚ (TopPair.ofSubset (X := a3b4_an q)
      (a3b4_cycleSupport q (a3b3_imageCycle i inferInstance))ᶜ) (2 * c))
    (hβ : a3b4_IsCycleClass q (a3b3_imageCycle i inferInstance) c β)
    (s : Spec (CommRingCat.of ℂ) ⟶ S) (hs : s ≫ qS = 𝟙 _) :
    haveI := flatFibre_point_locallyOfFiniteType qS s hs
    haveI := flatFibre_point_quasiCompact s
    haveI := flatFibre_point_isSeparated qS s hs
    ∃ hS, a3b4_IsCycleClass (pullback.fst h s ≫ q)
      (a3b3_imageCycle (flatFibreMap i h hK hiK s) (flatFibre_isNoetherian h qS s hs)) c
      (relativeCohomologyMap ℚ (2 * c)
        (a3b4_supportPairMap (a3b4_anMap (q' := q) (pullback.fst h s) rfl) _ _ hS) β) :=
  fibreGysin_of_flat_smoothBase h qS hq i hi hK hiK hflat c hc β hβ s hs

/-- A smooth complex scheme has constant relative dimension near any complex point: some open
neighbourhood of the point is smooth of relative dimension `n` over `ℂ`. Source: Hartshorne,
*Algebraic Geometry* (1977), III §10 (smooth morphisms of relative dimension `n`; the relative
dimension is locally constant), citation not checked against the text; Bosch–Lütkebohmert–Raynaud,
*Néron Models* (1990), §2.2 Proposition 11, citation not checked against the text. -/
theorem smoothBase_exists_open_relDim {S : Scheme.{0}} (qS : S ⟶ Spec (CommRingCat.of ℂ))
    [Smooth qS] (s : Spec (CommRingCat.of ℂ) ⟶ S) (hs : s ≫ qS = 𝟙 _) :
    ∃ (V : S.Opens) (s' : Spec (CommRingCat.of ℂ) ⟶ V) (n : ℕ),
      s' ≫ V.ι = s ∧ SmoothOfRelativeDimension n (V.ι ≫ qS) :=
  smoothBase_exists_open_relDim_aux qS s hs

example {S : Scheme.{0}} (qS : S ⟶ Spec (CommRingCat.of ℂ))
    [Smooth qS] (s : Spec (CommRingCat.of ℂ) ⟶ S) (hs : s ≫ qS = 𝟙 _) :
    ∃ (V : S.Opens) (s' : Spec (CommRingCat.of ℂ) ⟶ V) (n : ℕ),
      s' ≫ V.ι = s ∧ SmoothOfRelativeDimension n (V.ι ≫ qS) :=
  smoothBase_exists_open_relDim qS s hs

/-- One local coordinate: near a complex point of a complex scheme smooth of relative dimension
`n + 1`, there is a function `t` to the affine line that is smooth of relative dimension `n`.
Source: Bosch–Lütkebohmert–Raynaud, *Néron Models* (1990), §2.2 Proposition 11 (smooth of relative
dimension `n` is locally étale over `𝔸ⁿ`; take the first coordinate), citation not checked against
the text. -/
theorem smoothBase_exists_line_coordinate {S : Scheme.{0}}
    (qS : S ⟶ Spec (CommRingCat.of ℂ)) (n : ℕ) [SmoothOfRelativeDimension (n + 1) qS]
    (s : Spec (CommRingCat.of ℂ) ⟶ S) (hs : s ≫ qS = 𝟙 _) :
    ∃ (V : S.Opens) (s' : Spec (CommRingCat.of ℂ) ⟶ V) (t : (V : Scheme.{0}) ⟶ a3b2_line ℂ),
      s' ≫ V.ι = s ∧ t ≫ a3b2_lineToBase ℂ = V.ι ≫ qS ∧ SmoothOfRelativeDimension n t :=
  smoothBase_exists_line_coordinate_aux qS n s hs

example {S : Scheme.{0}}
    (qS : S ⟶ Spec (CommRingCat.of ℂ)) (n : ℕ) [SmoothOfRelativeDimension (n + 1) qS]
    (s : Spec (CommRingCat.of ℂ) ⟶ S) (hs : s ≫ qS = 𝟙 _) :
    ∃ (V : S.Opens) (s' : Spec (CommRingCat.of ℂ) ⟶ V) (t : (V : Scheme.{0}) ⟶ a3b2_line ℂ),
      s' ≫ V.ι = s ∧ t ≫ a3b2_lineToBase ℂ = V.ι ≫ qS ∧ SmoothOfRelativeDimension n t :=
  smoothBase_exists_line_coordinate qS n s hs

/-- A complex point of a complex scheme étale over `ℂ` is an open immersion: a section of an
unramified morphism is an open immersion. Source: Grothendieck, EGA IV, fourth part (1967),
Corollaire 17.4.1.2, citation not checked against the text. -/
theorem etaleBase_section_isOpenImmersion {S : Scheme.{0}}
    (qS : S ⟶ Spec (CommRingCat.of ℂ)) [SmoothOfRelativeDimension 0 qS]
    (s : Spec (CommRingCat.of ℂ) ⟶ S) (hs : s ≫ qS = 𝟙 _) : IsOpenImmersion s :=
  etaleBase_section_isOpenImmersion_aux qS s hs

example {S : Scheme.{0}}
    (qS : S ⟶ Spec (CommRingCat.of ℂ)) [SmoothOfRelativeDimension 0 qS]
    (s : Spec (CommRingCat.of ℂ) ⟶ S) (hs : s ≫ qS = 𝟙 _) : IsOpenImmersion s :=
  etaleBase_section_isOpenImmersion qS s hs

/-- Codimension of a flat fibre over the line: if `K ⊆ Z` is flat over `𝔸¹` and every component of
`K` has codimension at least `c` in `Z`, then every component of the fibre `K_s` has codimension at
least `c` in `Z_s`. Source: Hartshorne, *Algebraic Geometry* (1977), III Proposition 9.5 (dimension
of fibres of a flat morphism), citation not checked against the text; Fulton, *Intersection Theory*,
second edition (1998), §10.1, citation not checked against the text. -/
theorem lineFibre_coheight
    {Z K : Scheme.{0}} {q : Z ⟶ Spec (CommRingCat.of ℂ)} [IsNoetherian Z]
    [LocallyOfFiniteType q] [QuasiCompact q] [IsSeparated q]
    (h : Z ⟶ a3b2_line ℂ) [Smooth h] (hq : h ≫ a3b2_lineToBase ℂ = q)
    (i : K ⟶ Z) (hi : IsClosedImmersion i) (hK : K ⟶ a3b2_line ℂ) (hiK : i ≫ h = hK)
    (hflat : Flat hK) (c : ℕ)
    (hc : ∀ ξ ∈ (a3b3_imageCycle i inferInstance).support, (c : ℕ∞) ≤ Order.coheight ξ)
    (s : ℂ) :
    ∀ ξ ∈ (a3b3_imageCycle (a3b4a_fibreMap i h hK hiK s)
      (a3b4a_fibre_isNoetherian h s)).support, (c : ℕ∞) ≤ Order.coheight ξ :=
  lineFibre_coheight_aux h hq i hi hK hiK hflat c hc s

example
    {Z K : Scheme.{0}} {q : Z ⟶ Spec (CommRingCat.of ℂ)} [IsNoetherian Z]
    [LocallyOfFiniteType q] [QuasiCompact q] [IsSeparated q]
    (h : Z ⟶ a3b2_line ℂ) [Smooth h] (hq : h ≫ a3b2_lineToBase ℂ = q)
    (i : K ⟶ Z) (hi : IsClosedImmersion i) (hK : K ⟶ a3b2_line ℂ) (hiK : i ≫ h = hK)
    (hflat : Flat hK) (c : ℕ)
    (hc : ∀ ξ ∈ (a3b3_imageCycle i inferInstance).support, (c : ℕ∞) ≤ Order.coheight ξ)
    (s : ℂ) :
    ∀ ξ ∈ (a3b3_imageCycle (a3b4a_fibreMap i h hK hiK s)
      (a3b4a_fibre_isNoetherian h s)).support, (c : ℕ∞) ≤ Order.coheight ξ :=
  lineFibre_coheight h hq i hi hK hiK hflat c hc s

end HodgeLean.Foundations.Library.Hilbert
