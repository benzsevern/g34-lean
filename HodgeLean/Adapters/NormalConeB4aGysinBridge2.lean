module

public import HodgeLean.Adapters.NormalConeB4aGysinBridge2Proofs
public import HodgeLean.Adapters.NormalConeB4aGysinBridge
public import HodgeLean.Adapters.NormalConeB4aGysinEvaluationLocal
public import Mathlib.RingTheory.KrullDimension.PID
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.RingTheory.DiscreteValuationRing.TFAE

@[expose] public section

/-! # Reformulated bridge of A3-B4a

Statements replacing steps 2, 3, 6 and 7 of the A3-B4a Gysin bridge
(`NormalConeB4aGysinBridge.lean`) and amending the inputs of its step 8. The target, the open helper
`a3b4a_gysin_normal_evaluation` (`NormalConeB4aGysinIntersection.lean`), is unchanged, and so are
the bridge steps 1, 4, 5, 6 and 8, whose bodies are checked; this file uses steps 4, 5 and 6.

What is claimed, as six statements:
* `a3b4g_closed_immersion_affine_germ_lifts`: germs on a closed subscheme lift together to ambient
  sections on one affine open (the statement of `a3b4a_gysin_closed_immersion_affine_germ_lifts`);
* `a3b4g_good_fibre_coordinates_dense`: the fibre support points in the chart source lie in the
  closure of a locus where lifted coordinates of the smooth reduced special fibre, together with
  the family parameter, form a regular sequence on `𝒪_K` with quotient of exact length the fibre
  multiplicity;
* `a3b4g_ambient_slice_chart_of_fibre_coordinates`: implication from fibre coordinates (an
  algebraic generation statement in the reduced special fibre), the ambient chart, fibre disk and
  invertible normal derivative;
* `a3b4g_generic_component_weights`: off a closed set without generic points, the exact length of a
  slice whose parameters generate the maximal ideal modulo nilpotents, in the right dimension, is
  the multiplicity of `[K]`;
* `a3b4g_generic_endpoint_off_exceptional`: implication from codimension at least `c`, small
  parameters at which every intersection in the normal ball is transverse and avoids any given
  closed set without generic points, with parameters generating the reduced maximal ideal;
* `a3b4g_normal_evaluation_weighted_point`: implication from the outputs above at a point, the
  normal evaluation there is the fibre multiplicity.

Checked consequences: `a3b4g_simultaneous_slice_charts` (the one simultaneous existence statement
replacing steps 2 and 3), `a3b4g_weighted_generic_endpoint` (the weighted endpoint selection
replacing steps 6 and 7), and the chain check `a3b4g_normal_evaluation_of_bridge2`, which derives
the statement of `a3b4a_gysin_normal_evaluation` from the six statements, the steps 4, 5, 6
and the checked closure propagation `a3b4a_gysin_normal_evaluation_of_closure`.

What is not claimed: no statement recovers independence of coordinates from a length equality for
arbitrary supplied parameters, and no statement asserts the slice-length weight at every transverse
point of a neighbourhood; the weights are asked only off an exceptional closed set chosen by the
statement. Residue fields of the complex points used are `ℂ`. The open helper keeps its proof,
and the bridge files are unchanged.

Existing files the chain imports: `NormalConeB4aGysinBridgeDefs` (slice sequence and length),
`NormalConeB4aGysinNormalCycles`, `NormalConeB4aGysinClass`, `NormalConeB4aGysinSupport` (the
objects in the statements), `NormalConeB4aGysinBridge` and `NormalConeB4aGysinEvaluationLocal`
(closure propagation).
-/

noncomputable section
namespace HodgeLean.Adapters
open CategoryTheory Limits AlgebraicGeometry AlgebraicTopology.Singular

/-- Affine germ lifts. Finitely many elements of the local ring `𝒪_{K,w}` of a closed subscheme
`i : K ⟶ Z` lift together to sections of `𝒪_Z` on one affine open neighbourhood `U` of `i w`: the
stalk map of `i` sends the germs of the lifts to the given elements. This is the statement of
`a3b4a_gysin_closed_immersion_affine_germ_lifts` (`NormalConeB4aGysinAmbientGermLifts.lean`),
unchanged. The stalk maps of a closed immersion are surjective, each preimage germ is represented
by a section on some open neighbourhood, finitely many such opens meet in an open neighbourhood,
and affine opens form a base of the topology.
Source: Hartshorne, *Algebraic Geometry*, §II.3, definition of a closed immersion (surjectivity
of `𝒪_Z → i_* 𝒪_K`) and §II.2 (the affine opens of a scheme form a base of its topology). -/
theorem a3b4g_closed_immersion_affine_germ_lifts
    {Z K : Scheme.{0}} (i : K ⟶ Z) [IsClosedImmersion i]
    (w : K) (n : ℕ) (xs : Fin n → K.presheaf.stalk w) :
    ∃ (U : Z.Opens) (_ : IsAffineOpen U) (hw : i w ∈ U)
      (g : Fin n → Γ(Z, U)),
      ∀ j, (i.stalkMap w) (Z.presheaf.germ U (i w) hw (g j)) = xs j :=
  a3b4g_closed_immersion_affine_germ_lifts_aux i w n xs

example
    {Z K : Scheme.{0}} (i : K ⟶ Z) [IsClosedImmersion i]
    (w : K) (n : ℕ) (xs : Fin n → K.presheaf.stalk w) :
    ∃ (U : Z.Opens) (_ : IsAffineOpen U) (hw : i w ∈ U)
      (g : Fin n → Γ(Z, U)),
      ∀ j, (i.stalkMap w) (Z.presheaf.germ U (i w) hw (g j)) = xs j :=
  a3b4g_closed_immersion_affine_germ_lifts i w n xs

/-- Simultaneous good fibre coordinates, algebraic part. In the setting of
`a3b4a_gysin_normal_evaluation`, the support points of the fibre cycle in the chart source lie in
the closure of a set `G` such that each `y ∈ G` carries: an affine open `U` of `Z`, sections
`g₀, …, g_r` on `U` with `g_r = t − s` (on complex points) and all `g_j` vanishing at `y`, and the
complex point `wC` of `K` over `y`, such that the germs of the `g_j` form a regular sequence on
`𝒪_{K,wC}` whose quotient has exact length the multiplicity of the fibre cycle at `y`, and, in
addition, `g₀, …, g_{r−1}` are coordinates of the smooth reduced special fibre at `y`: the quotient
of `𝒪_{K,wC}` by the radical of `(t − s)`, the local ring of `(K_s)_red` at `y`, has dimension `r`,
and the slice ideal together with that radical is the maximal ideal. The locus `G` is a dense open
of the smooth part of each top-dimensional component `C` of `K_s`, away from the other components
and inside the Cohen–Macaulay locus of `K_s`; the `g_j` are lifts of coordinates of `C` together
with the family parameter. Source: Fulton, *Intersection Theory*, second edition, Lemma A.7.1 and
Example 7.1.10; Matsumura, *Commutative Ring Theory*, Theorems 14.11, 17.4 and 24.5 (associativity
formula, regular sequences in Cohen–Macaulay rings, openness of the Cohen–Macaulay locus);
Hartshorne, *Algebraic Geometry*, Theorem I.5.3 (the singular points of a variety form a proper
closed subset). -/
theorem a3b4g_good_fibre_coordinates_dense
    {Z K : Scheme.{0}} {q : Z ⟶ Spec (CommRingCat.of ℂ)} [IsNoetherian Z]
    [LocallyOfFiniteType q] [QuasiCompact q] [IsSeparated q]
    (h : Z ⟶ a3b2_line ℂ) [Smooth h] (hq : h ≫ a3b2_lineToBase ℂ = q)
    (i : K ⟶ Z) (hi : IsClosedImmersion i) (hK : K ⟶ a3b2_line ℂ) (hiK : i ≫ h = hK)
    (hflat : Flat hK) (c : ℕ)
    (hc : ∀ ξ ∈ (a3b3_imageCycle i inferInstance).support, (c : ℕ∞) ≤ Order.coheight ξ)
    (s : ℂ) (r : ℕ)
    (e : OpenPartialHomeomorph
      (ComplexPoint (Over.mk (pullback.fst h (a3b2_point ℂ s) ≫ q)))
      ((Fin r → ℂ) × (Fin c → ℂ)))
    (hS : ∀ y ∈ e.source, y ∈ a3b4_cycleSupport (pullback.fst h (a3b2_point ℂ s) ≫ q)
      (a3b3_imageCycle (a3b4a_fibreMap i h hK hiK s) (a3b4a_fibre_isNoetherian h s)) ↔
        (e y).2 = 0)
    (he : a3b4_IsHolChart (pullback.fst h (a3b2_point ℂ s) ≫ q) e) :
    ∃ G : Set (ComplexPoint (Over.mk (pullback.fst h (a3b2_point ℂ s) ≫ q))),
      G ⊆ e.source ∩ a3b4_cycleSupport (pullback.fst h (a3b2_point ℂ s) ≫ q)
        (a3b3_imageCycle (a3b4a_fibreMap i h hK hiK s) (a3b4a_fibre_isNoetherian h s)) ∧
      e.source ∩ a3b4_cycleSupport (pullback.fst h (a3b2_point ℂ s) ≫ q)
        (a3b3_imageCycle (a3b4a_fibreMap i h hK hiK s) (a3b4a_fibre_isNoetherian h s)) ⊆ closure G ∧
      ∀ y ∈ G, ∃ (U : Z.Opens) (_ : IsAffineOpen U) (g : Fin (r + 1) → Γ(Z, U))
        (wC : ComplexPoint (Over.mk (i ≫ q))) (hw : i.base wC.underlying ∈ U),
        a3b4_anMap (q := i ≫ q) (q' := q) i rfl wC = a3b4_anMap (q' := q) (pullback.fst h
            (a3b2_point ℂ s)) rfl y ∧
        (∀ z ∈ Point.overOpen (X := Over.mk q) U,
          Point.evaluate (X := Over.mk q) U (g (Fin.last r)) (z) =
            a3b4a_lineCoord (a3b4_anMap (q' := a3b2_lineToBase ℂ) h hq z) - s) ∧
        (∀ j, Point.evaluate (X := Over.mk q) U (g j) (a3b4_anMap (q := i ≫ q) (q' := q) i rfl wC)
            = 0) ∧
        RingTheory.Sequence.IsRegular (K.presheaf.stalk wC.underlying)
          (a3b4a_gysin_sliceSequence q i U g 0 wC.underlying hw) ∧
        (∃ m : ℕ, a3b4a_gysin_sliceLength q i U g 0 wC = m ∧
          a3b4_multiplicity (pullback.fst h (a3b2_point ℂ s) ≫ q) (a3b3_imageCycle (a3b4a_fibreMap
              i h hK hiK s) (a3b4a_fibre_isNoetherian h s)) y = m) ∧
        ringKrullDim (K.presheaf.stalk wC.underlying ⧸
          a3b4g_familyRadical q i U g 0 wC.underlying hw) = r ∧
        a3b4g_sliceIdeal q i U g 0 wC.underlying hw ⊔ a3b4g_familyRadical q i U g 0 wC.underlying hw
          = IsLocalRing.maximalIdeal (K.presheaf.stalk wC.underlying) :=
  a3b4g_good_fibre_coordinates_dense_aux h hq i hi hK hiK hflat c hc s r e hS he

example
    {Z K : Scheme.{0}} {q : Z ⟶ Spec (CommRingCat.of ℂ)} [IsNoetherian Z]
    [LocallyOfFiniteType q] [QuasiCompact q] [IsSeparated q]
    (h : Z ⟶ a3b2_line ℂ) [Smooth h] (hq : h ≫ a3b2_lineToBase ℂ = q)
    (i : K ⟶ Z) (hi : IsClosedImmersion i) (hK : K ⟶ a3b2_line ℂ) (hiK : i ≫ h = hK)
    (hflat : Flat hK) (c : ℕ)
    (hc : ∀ ξ ∈ (a3b3_imageCycle i inferInstance).support, (c : ℕ∞) ≤ Order.coheight ξ)
    (s : ℂ) (r : ℕ)
    (e : OpenPartialHomeomorph
      (ComplexPoint (Over.mk (pullback.fst h (a3b2_point ℂ s) ≫ q)))
      ((Fin r → ℂ) × (Fin c → ℂ)))
    (hS : ∀ y ∈ e.source, y ∈ a3b4_cycleSupport (pullback.fst h (a3b2_point ℂ s) ≫ q)
      (a3b3_imageCycle (a3b4a_fibreMap i h hK hiK s) (a3b4a_fibre_isNoetherian h s)) ↔
        (e y).2 = 0)
    (he : a3b4_IsHolChart (pullback.fst h (a3b2_point ℂ s) ≫ q) e) :
    ∃ G : Set (ComplexPoint (Over.mk (pullback.fst h (a3b2_point ℂ s) ≫ q))),
      G ⊆ e.source ∩ a3b4_cycleSupport (pullback.fst h (a3b2_point ℂ s) ≫ q)
        (a3b3_imageCycle (a3b4a_fibreMap i h hK hiK s) (a3b4a_fibre_isNoetherian h s)) ∧
      e.source ∩ a3b4_cycleSupport (pullback.fst h (a3b2_point ℂ s) ≫ q)
        (a3b3_imageCycle (a3b4a_fibreMap i h hK hiK s) (a3b4a_fibre_isNoetherian h s)) ⊆ closure G ∧
      ∀ y ∈ G, ∃ (U : Z.Opens) (_ : IsAffineOpen U) (g : Fin (r + 1) → Γ(Z, U))
        (wC : ComplexPoint (Over.mk (i ≫ q))) (hw : i.base wC.underlying ∈ U),
        a3b4_anMap (q := i ≫ q) (q' := q) i rfl wC = a3b4_anMap (q' := q) (pullback.fst h
            (a3b2_point ℂ s)) rfl y ∧
        (∀ z ∈ Point.overOpen (X := Over.mk q) U,
          Point.evaluate (X := Over.mk q) U (g (Fin.last r)) (z) =
            a3b4a_lineCoord (a3b4_anMap (q' := a3b2_lineToBase ℂ) h hq z) - s) ∧
        (∀ j, Point.evaluate (X := Over.mk q) U (g j) (a3b4_anMap (q := i ≫ q) (q' := q) i rfl wC)
            = 0) ∧
        RingTheory.Sequence.IsRegular (K.presheaf.stalk wC.underlying)
          (a3b4a_gysin_sliceSequence q i U g 0 wC.underlying hw) ∧
        (∃ m : ℕ, a3b4a_gysin_sliceLength q i U g 0 wC = m ∧
          a3b4_multiplicity (pullback.fst h (a3b2_point ℂ s) ≫ q) (a3b3_imageCycle (a3b4a_fibreMap
              i h hK hiK s) (a3b4a_fibre_isNoetherian h s)) y = m) ∧
        ringKrullDim (K.presheaf.stalk wC.underlying ⧸
          a3b4g_familyRadical q i U g 0 wC.underlying hw) = r ∧
        a3b4g_sliceIdeal q i U g 0 wC.underlying hw ⊔ a3b4g_familyRadical q i U g 0 wC.underlying hw
          = IsLocalRing.maximalIdeal (K.presheaf.stalk wC.underlying) :=
  a3b4g_good_fibre_coordinates_dense h hq i hi hK hiK hflat c hc s r e hS he

/-- Simultaneous good fibre coordinates, analytic part. At a support point `y` of the fibre cycle in
the chart source, let `g₀, …, g_r` be sections on an affine open `U` vanishing at the point `wC` of
`K` over `y`, with `g_r = t − s`, such that `g₀, …, g_{r−1}` are coordinates of the reduced special
fibre at `y`: the local ring `𝒪_{K,wC}/√(t − s)` has dimension `r` and its maximal ideal is
generated by the images of the `g_j`. Then the `g_j` are the first coordinates of a holomorphic
chart `Φ` of `Z(ℂ)` centred at the point, defined over `U`, whose special slice `{g = 0}` is a disk
`g₀` in the fibre `Z_s(ℂ)` through `y` along which the normal coordinate of `e` has invertible
derivative at `0`. The reduced special fibre is regular of dimension `r` at `y`, so the
differentials of `g₀, …, g_{r−1}` are independent on its tangent space, which is the tangent space
of the support `|[K_s]|`; `t − s` is a submersion since `h` is smooth and vanishes on `Z_s`. No
length equality is used, and no slice multiplicity is inverted.
Source: Matsumura, *Commutative Ring Theory*, §14 (a local ring whose maximal ideal is generated
by `dim` elements is regular); Grauert–Remmert, *Coherent Analytic Sheaves*, §1.1.5 and §2.2
(holomorphic implicit function theorem); Serre, *Géométrie algébrique et géométrie analytique*,
Ann. Inst. Fourier 6 (1956), §2 (comparison of algebraic and analytic local rings). -/
theorem a3b4g_ambient_slice_chart_of_fibre_coordinates
    {Z K : Scheme.{0}} {q : Z ⟶ Spec (CommRingCat.of ℂ)} [IsNoetherian Z]
    [LocallyOfFiniteType q] [QuasiCompact q] [IsSeparated q]
    (h : Z ⟶ a3b2_line ℂ) [Smooth h] (hq : h ≫ a3b2_lineToBase ℂ = q)
    (i : K ⟶ Z) (hi : IsClosedImmersion i) (hK : K ⟶ a3b2_line ℂ) (hiK : i ≫ h = hK)
    (hflat : Flat hK) (c : ℕ)
    (hc : ∀ ξ ∈ (a3b3_imageCycle i inferInstance).support, (c : ℕ∞) ≤ Order.coheight ξ)
    (s : ℂ) (r : ℕ)
    (e : OpenPartialHomeomorph
      (ComplexPoint (Over.mk (pullback.fst h (a3b2_point ℂ s) ≫ q)))
      ((Fin r → ℂ) × (Fin c → ℂ)))
    (hS : ∀ y ∈ e.source, y ∈ a3b4_cycleSupport (pullback.fst h (a3b2_point ℂ s) ≫ q)
      (a3b3_imageCycle (a3b4a_fibreMap i h hK hiK s) (a3b4a_fibre_isNoetherian h s)) ↔
        (e y).2 = 0)
    (he : a3b4_IsHolChart (pullback.fst h (a3b2_point ℂ s) ≫ q) e)
    (y : ComplexPoint (Over.mk (pullback.fst h (a3b2_point ℂ s) ≫ q))) (hy : y ∈ e.source)
    (hyS : y ∈ a3b4_cycleSupport (pullback.fst h (a3b2_point ℂ s) ≫ q)
      (a3b3_imageCycle (a3b4a_fibreMap i h hK hiK s) (a3b4a_fibre_isNoetherian h s)))
    (U : Z.Opens) (hU : IsAffineOpen U) (g : Fin (r + 1) → Γ(Z, U))
    (wC : ComplexPoint (Over.mk (i ≫ q))) (hw : i.base wC.underlying ∈ U)
    (hwy : a3b4_anMap (q := i ≫ q) (q' := q) i rfl wC = a3b4_anMap (q' := q) (pullback.fst h
        (a3b2_point ℂ s)) rfl y)
    (hgℓ : ∀ z ∈ Point.overOpen (X := Over.mk q) U,
      Point.evaluate (X := Over.mk q) U (g (Fin.last r)) (z) =
        a3b4a_lineCoord (a3b4_anMap (q' := a3b2_lineToBase ℂ) h hq z) - s)
    (hg0 : ∀ j, Point.evaluate (X := Over.mk q) U (g j) (a3b4_anMap (q := i ≫ q) (q' := q) i rfl
        wC) = 0)
    (hdim : ringKrullDim (K.presheaf.stalk wC.underlying ⧸
      a3b4g_familyRadical q i U g 0 wC.underlying hw) = r)
    (hgen : a3b4g_sliceIdeal q i U g 0 wC.underlying hw ⊔
      a3b4g_familyRadical q i U g 0 wC.underlying hw =
        IsLocalRing.maximalIdeal (K.presheaf.stalk wC.underlying)) :
    ∃ Φ : OpenPartialHomeomorph (ComplexPoint (Over.mk q)) ((Fin (r + 1) → ℂ) × (Fin c → ℂ)),
      a3b4_IsHolChart q Φ ∧ a3b4_anMap (q := i ≫ q) (q' := q) i rfl wC ∈ Φ.source ∧ Φ (a3b4_anMap
          (q := i ≫ q) (q' := q) i rfl wC) = 0 ∧
      Φ.source ⊆ Point.overOpen (X := Over.mk q) U ∧
      (∀ z ∈ Φ.source, ∀ j, (Φ z).1 j = Point.evaluate (X := Over.mk q) U (g j) (z)) ∧
      ∃ (g₀ : (Fin c → ℂ) → ComplexPoint (Over.mk (pullback.fst h (a3b2_point ℂ s) ≫ q)))
        (V : Set (Fin c → ℂ)), IsOpen V ∧ 0 ∈ V ∧ ContinuousOn g₀ V ∧ g₀ 0 = y ∧
        (∀ v ∈ V, ((0 : Fin (r + 1) → ℂ), v) ∈ Φ.target ∧ Φ.symm (0, v) = a3b4_anMap (q' := q)
            (pullback.fst h (a3b2_point ℂ s)) rfl (g₀ v)) ∧
        ∃ A : Matrix (Fin c) (Fin c) ℂ, A.det ≠ 0 ∧
          HasFDerivAt (fun v => (e (g₀ v)).2) (A.mulVecLin.toContinuousLinearMap : (Fin c → ℂ)
              →L[ℂ] (Fin c → ℂ)) 0 :=
  a3b4g_ambient_slice_chart_of_fibre_coordinates_aux h hq i hi hK hiK hflat c hc s r e hS he y hy hyS U hU g wC hw hwy hgℓ hg0 hdim hgen

example
    {Z K : Scheme.{0}} {q : Z ⟶ Spec (CommRingCat.of ℂ)} [IsNoetherian Z]
    [LocallyOfFiniteType q] [QuasiCompact q] [IsSeparated q]
    (h : Z ⟶ a3b2_line ℂ) [Smooth h] (hq : h ≫ a3b2_lineToBase ℂ = q)
    (i : K ⟶ Z) (hi : IsClosedImmersion i) (hK : K ⟶ a3b2_line ℂ) (hiK : i ≫ h = hK)
    (hflat : Flat hK) (c : ℕ)
    (hc : ∀ ξ ∈ (a3b3_imageCycle i inferInstance).support, (c : ℕ∞) ≤ Order.coheight ξ)
    (s : ℂ) (r : ℕ)
    (e : OpenPartialHomeomorph
      (ComplexPoint (Over.mk (pullback.fst h (a3b2_point ℂ s) ≫ q)))
      ((Fin r → ℂ) × (Fin c → ℂ)))
    (hS : ∀ y ∈ e.source, y ∈ a3b4_cycleSupport (pullback.fst h (a3b2_point ℂ s) ≫ q)
      (a3b3_imageCycle (a3b4a_fibreMap i h hK hiK s) (a3b4a_fibre_isNoetherian h s)) ↔
        (e y).2 = 0)
    (he : a3b4_IsHolChart (pullback.fst h (a3b2_point ℂ s) ≫ q) e)
    (y : ComplexPoint (Over.mk (pullback.fst h (a3b2_point ℂ s) ≫ q))) (hy : y ∈ e.source)
    (hyS : y ∈ a3b4_cycleSupport (pullback.fst h (a3b2_point ℂ s) ≫ q)
      (a3b3_imageCycle (a3b4a_fibreMap i h hK hiK s) (a3b4a_fibre_isNoetherian h s)))
    (U : Z.Opens) (hU : IsAffineOpen U) (g : Fin (r + 1) → Γ(Z, U))
    (wC : ComplexPoint (Over.mk (i ≫ q))) (hw : i.base wC.underlying ∈ U)
    (hwy : a3b4_anMap (q := i ≫ q) (q' := q) i rfl wC = a3b4_anMap (q' := q) (pullback.fst h
        (a3b2_point ℂ s)) rfl y)
    (hgℓ : ∀ z ∈ Point.overOpen (X := Over.mk q) U,
      Point.evaluate (X := Over.mk q) U (g (Fin.last r)) (z) =
        a3b4a_lineCoord (a3b4_anMap (q' := a3b2_lineToBase ℂ) h hq z) - s)
    (hg0 : ∀ j, Point.evaluate (X := Over.mk q) U (g j) (a3b4_anMap (q := i ≫ q) (q' := q) i rfl
        wC) = 0)
    (hdim : ringKrullDim (K.presheaf.stalk wC.underlying ⧸
      a3b4g_familyRadical q i U g 0 wC.underlying hw) = r)
    (hgen : a3b4g_sliceIdeal q i U g 0 wC.underlying hw ⊔
      a3b4g_familyRadical q i U g 0 wC.underlying hw =
        IsLocalRing.maximalIdeal (K.presheaf.stalk wC.underlying)) :
    ∃ Φ : OpenPartialHomeomorph (ComplexPoint (Over.mk q)) ((Fin (r + 1) → ℂ) × (Fin c → ℂ)),
      a3b4_IsHolChart q Φ ∧ a3b4_anMap (q := i ≫ q) (q' := q) i rfl wC ∈ Φ.source ∧ Φ (a3b4_anMap
          (q := i ≫ q) (q' := q) i rfl wC) = 0 ∧
      Φ.source ⊆ Point.overOpen (X := Over.mk q) U ∧
      (∀ z ∈ Φ.source, ∀ j, (Φ z).1 j = Point.evaluate (X := Over.mk q) U (g j) (z)) ∧
      ∃ (g₀ : (Fin c → ℂ) → ComplexPoint (Over.mk (pullback.fst h (a3b2_point ℂ s) ≫ q)))
        (V : Set (Fin c → ℂ)), IsOpen V ∧ 0 ∈ V ∧ ContinuousOn g₀ V ∧ g₀ 0 = y ∧
        (∀ v ∈ V, ((0 : Fin (r + 1) → ℂ), v) ∈ Φ.target ∧ Φ.symm (0, v) = a3b4_anMap (q' := q)
            (pullback.fst h (a3b2_point ℂ s)) rfl (g₀ v)) ∧
        ∃ A : Matrix (Fin c) (Fin c) ℂ, A.det ≠ 0 ∧
          HasFDerivAt (fun v => (e (g₀ v)).2) (A.mulVecLin.toContinuousLinearMap : (Fin c → ℂ)
              →L[ℂ] (Fin c → ℂ)) 0 :=
  a3b4g_ambient_slice_chart_of_fibre_coordinates h hq i hi hK hiK hflat c hc s r e hS he y hy hyS U hU g wC hw hwy hgℓ hg0 hdim hgen

/-- Generic component weights. For a closed subscheme `i : K ⟶ Z` of a Noetherian scheme of finite
type over `ℂ` there is a closed set `B` of points of `K`, containing no generic point of an
irreducible component, such that at every complex point `w` of `K` outside `B` and for all sections
`g₀, …, g_{n−1}` on an open `U ∋ i w` and constants `a`: if `𝒪_{K,w}` has dimension `n` and the
germs of `g − a` generate the maximal ideal modulo the nilradical, then the exact length of
`𝒪_{K,w}/(g − a)` is the multiplicity of `[K]` at `i w`. The complement of `B` is the union, over
the components `D` of `K`, of dense opens of `D` meeting no other component on which `D_red` is
smooth and `K` is a finite flat nilpotent thickening of `D_red` through a retraction; there the
local ring of `K` is free over the regular local ring of `D_red` of rank the generic length of `D`,
and the length of the parameter quotient is that rank. Nilpotent multiplicities are retained.
Source: Matsumura, *Commutative Ring Theory*, Theorem 24.1 (generic freeness), Theorem 23.1 and its
corollary (flatness over a regular local ring of a Cohen–Macaulay ring of the right dimension),
§28 (formally smooth algebras lift through nilpotent ideals); Fulton, *Intersection Theory*,
second edition, §1.5 and Example 7.1.10 (the cycle of a scheme and lengths at generic points). -/
theorem a3b4g_generic_component_weights
    {Z K : Scheme.{0}} {q : Z ⟶ Spec (CommRingCat.of ℂ)} [IsNoetherian Z]
    [LocallyOfFiniteType q] [QuasiCompact q] [IsSeparated q]
    (i : K ⟶ Z) (hi : IsClosedImmersion i) :
    ∃ B : Set K, IsClosed B ∧ (∀ x ∈ B, closure {x} ∉ irreducibleComponents K) ∧
      ∀ w : ComplexPoint (Over.mk (i ≫ q)), w.underlying ∉ B →
      ∀ (U : Z.Opens) {n : ℕ} (g : Fin n → Γ(Z, U)) (a : Fin n → ℂ)
        (hw : i.base w.underlying ∈ U),
        ringKrullDim (K.presheaf.stalk w.underlying) = n →
        a3b4g_sliceIdeal q i U g a w.underlying hw ⊔ nilradical (K.presheaf.stalk w.underlying) =
          IsLocalRing.maximalIdeal (K.presheaf.stalk w.underlying) →
        ∃ k : ℕ, a3b4a_gysin_sliceLength q i U g a w = k ∧
          a3b4_multiplicity q (a3b3_imageCycle i inferInstance) (a3b4_anMap (q := i ≫ q) (q' := q)
            i rfl w) = k :=
  a3b4g_generic_component_weights_aux (q := q) i hi

example
    {Z K : Scheme.{0}} {q : Z ⟶ Spec (CommRingCat.of ℂ)} [IsNoetherian Z]
    [LocallyOfFiniteType q] [QuasiCompact q] [IsSeparated q]
    (i : K ⟶ Z) (hi : IsClosedImmersion i) :
    ∃ B : Set K, IsClosed B ∧ (∀ x ∈ B, closure {x} ∉ irreducibleComponents K) ∧
      ∀ w : ComplexPoint (Over.mk (i ≫ q)), w.underlying ∉ B →
      ∀ (U : Z.Opens) {n : ℕ} (g : Fin n → Γ(Z, U)) (a : Fin n → ℂ)
        (hw : i.base w.underlying ∈ U),
        ringKrullDim (K.presheaf.stalk w.underlying) = n →
        a3b4g_sliceIdeal q i U g a w.underlying hw ⊔ nilradical (K.presheaf.stalk w.underlying) =
          IsLocalRing.maximalIdeal (K.presheaf.stalk w.underlying) →
        ∃ k : ℕ, a3b4a_gysin_sliceLength q i U g a w = k ∧
          a3b4_multiplicity q (a3b3_imageCycle i inferInstance) (a3b4_anMap (q := i ≫ q) (q' := q)
            i rfl w) = k :=
  a3b4g_generic_component_weights (q := q) i hi

/-- Generic endpoints off an exceptional closed set. Let `[K]` have codimension at least `c`, let `Φ`
be a holomorphic chart of `Z(ℂ)` into `ℂⁿ × ℂ^c` over an open `U` whose first coordinates are
sections `g` on `U`, let `F` be a continuous family of normal disks agreeing with `Φ⁻¹` on the closed
normal ball of radius `ρ` for parameters of norm below `δ > 0`, and let `B` be any closed set of
points of `K` containing no generic point of a component. Then there are parameters `a` of
arbitrarily small norm for which every intersection of the disk `F(a, ·)` with the support of `[K]`
inside the open ball is transverse (the marked point of a holomorphic normal chart, with an
invertible derivative of the normal coordinate along the disk), and every point `w` of `K` over it
lies over `U`, lies outside `B`, has local ring of dimension `n`, and the germs of `g − a` generate
the maximal ideal of `𝒪_{K,w}` modulo nilpotents. The support has dimension at most `n` in the
chart; the parameter images of `B`, of the singular locus of `K_red`, of the components of
dimension below `n` and of their pairwise intersections are null, and Sard's theorem removes the
critical values of `g` on the smooth part, where a regular value makes `g − a` a regular system of
parameters of `K_red`.
Source: Grauert–Remmert, *Coherent Analytic Sheaves*, §5.4 and §9.3 (dimension of analytic sets
and their singular loci); Sard, *The measure of the critical values of differentiable maps*, Bull.
AMS 48 (1942); Serre, *Géométrie algébrique et géométrie analytique*, §2. -/
theorem a3b4g_generic_endpoint_off_exceptional
    {Z K : Scheme.{0}} {q : Z ⟶ Spec (CommRingCat.of ℂ)} [IsNoetherian Z]
    [LocallyOfFiniteType q] [QuasiCompact q] [IsSeparated q]
    (i : K ⟶ Z) (hi : IsClosedImmersion i) (c : ℕ)
    (hc : ∀ ξ ∈ (a3b3_imageCycle i inferInstance).support, (c : ℕ∞) ≤ Order.coheight ξ)
    {n : ℕ} (Φ : OpenPartialHomeomorph (ComplexPoint (Over.mk q)) ((Fin n → ℂ) × (Fin c → ℂ)))
    (hΦ : a3b4_IsHolChart q Φ) (U : Z.Opens) (g : Fin n → Γ(Z, U))
    (hΦU : Φ.source ⊆ Point.overOpen (X := Over.mk q) U)
    (hΦg : ∀ z ∈ Φ.source, ∀ j, (Φ z).1 j = Point.evaluate (X := Over.mk q) U (g j) (z))
    (ρ : ℝ) (F : C((Fin n → ℂ) × (Fin c → ℂ), ComplexPoint (Over.mk q))) (δ : ℝ) (hδ : 0 < δ)
    (hF : ∀ a : Fin n → ℂ, ‖a‖ < δ → ∀ v ∈ Metric.closedBall (0 : Fin c → ℂ) ρ,
      (a, v) ∈ Φ.target ∧ F (a, v) = Φ.symm (a, v))
    (B : Set K) (hB : IsClosed B) (hBgen : ∀ x ∈ B, closure {x} ∉ irreducibleComponents K) :
    ∀ ε : ℝ, 0 < ε → ∃ a : Fin n → ℂ, ‖a‖ < ε ∧
      ∀ v ∈ Metric.ball (0 : Fin c → ℂ) ρ, F (a, v) ∈ a3b4_cycleSupport q (a3b3_imageCycle i
          inferInstance) →
        (∃ C : A3b4aGysinNormalChart q (a3b3_imageCycle i inferInstance) c, F (a, v) = C.point ∧
          ∃ A : Matrix (Fin c) (Fin c) ℂ, A.det ≠ 0 ∧
            HasFDerivAt (fun v' => (C.chart (F (a, v' + v))).2)
              (A.mulVecLin.toContinuousLinearMap : (Fin c → ℂ) →L[ℂ] (Fin c → ℂ)) 0) ∧
        ∀ w : ComplexPoint (Over.mk (i ≫ q)), a3b4_anMap (q := i ≫ q) (q' := q) i rfl w = F (a, v) →
          ∃ hw : i.base w.underlying ∈ U, w.underlying ∉ B ∧
            ringKrullDim (K.presheaf.stalk w.underlying) = n ∧
            a3b4g_sliceIdeal q i U g a w.underlying hw ⊔ nilradical (K.presheaf.stalk w.underlying) =
              IsLocalRing.maximalIdeal (K.presheaf.stalk w.underlying) :=
  a3b4g_generic_endpoint_off_exceptional_aux i hi c hc Φ hΦ U g hΦU hΦg ρ F δ hδ hF B hB hBgen

example
    {Z K : Scheme.{0}} {q : Z ⟶ Spec (CommRingCat.of ℂ)} [IsNoetherian Z]
    [LocallyOfFiniteType q] [QuasiCompact q] [IsSeparated q]
    (i : K ⟶ Z) (hi : IsClosedImmersion i) (c : ℕ)
    (hc : ∀ ξ ∈ (a3b3_imageCycle i inferInstance).support, (c : ℕ∞) ≤ Order.coheight ξ)
    {n : ℕ} (Φ : OpenPartialHomeomorph (ComplexPoint (Over.mk q)) ((Fin n → ℂ) × (Fin c → ℂ)))
    (hΦ : a3b4_IsHolChart q Φ) (U : Z.Opens) (g : Fin n → Γ(Z, U))
    (hΦU : Φ.source ⊆ Point.overOpen (X := Over.mk q) U)
    (hΦg : ∀ z ∈ Φ.source, ∀ j, (Φ z).1 j = Point.evaluate (X := Over.mk q) U (g j) (z))
    (ρ : ℝ) (F : C((Fin n → ℂ) × (Fin c → ℂ), ComplexPoint (Over.mk q))) (δ : ℝ) (hδ : 0 < δ)
    (hF : ∀ a : Fin n → ℂ, ‖a‖ < δ → ∀ v ∈ Metric.closedBall (0 : Fin c → ℂ) ρ,
      (a, v) ∈ Φ.target ∧ F (a, v) = Φ.symm (a, v))
    (B : Set K) (hB : IsClosed B) (hBgen : ∀ x ∈ B, closure {x} ∉ irreducibleComponents K) :
    ∀ ε : ℝ, 0 < ε → ∃ a : Fin n → ℂ, ‖a‖ < ε ∧
      ∀ v ∈ Metric.ball (0 : Fin c → ℂ) ρ, F (a, v) ∈ a3b4_cycleSupport q (a3b3_imageCycle i
          inferInstance) →
        (∃ C : A3b4aGysinNormalChart q (a3b3_imageCycle i inferInstance) c, F (a, v) = C.point ∧
          ∃ A : Matrix (Fin c) (Fin c) ℂ, A.det ≠ 0 ∧
            HasFDerivAt (fun v' => (C.chart (F (a, v' + v))).2)
              (A.mulVecLin.toContinuousLinearMap : (Fin c → ℂ) →L[ℂ] (Fin c → ℂ)) 0) ∧
        ∀ w : ComplexPoint (Over.mk (i ≫ q)), a3b4_anMap (q := i ≫ q) (q' := q) i rfl w = F (a, v) →
          ∃ hw : i.base w.underlying ∈ U, w.underlying ∉ B ∧
            ringKrullDim (K.presheaf.stalk w.underlying) = n ∧
            a3b4g_sliceIdeal q i U g a w.underlying hw ⊔ nilradical (K.presheaf.stalk w.underlying) =
              IsLocalRing.maximalIdeal (K.presheaf.stalk w.underlying) :=
  a3b4g_generic_endpoint_off_exceptional i hi c hc Φ hΦ U g hΦU hΦg ρ F δ hδ hF B hB hBgen

/-- The evaluation at a point from a weighted endpoint selection. Given the outputs at a point `y`
of the fibre support of the simultaneous slice charts (the chart `Φ`, the disk `g₀` and the
derivative), of the steps 4 and 5 (conserved slice length `m`, isolation in the radius `ρ`,
the identification with chart intersections), of the step 6 (the continuous family `F`) and
of a weighted endpoint selection (parameters of arbitrarily small norm at which every intersection
in the ball is transverse and the exact slice length at each point of `K` over it equals the
multiplicity of `[K]` there), the restriction of the selected fundamental class of `[K]` to the
fibre, evaluated on the fibre normal generator at `y`, is the multiplicity of the fibre cycle at
`y`. This is the step 8 with its endpoint inputs amended: the weights are asked only at the
selected parameters, not at every transverse point of a neighbourhood.
Source: Fulton, *Intersection Theory*, second edition, §19.2 and Example 19.2.1; Borel–Haefliger,
*La classe d'homologie fondamentale d'un espace analytique*, Bull. Soc. Math. France 89 (1961). -/
theorem a3b4g_normal_evaluation_weighted_point
    {Z K : Scheme.{0}} {q : Z ⟶ Spec (CommRingCat.of ℂ)} [IsNoetherian Z]
    [LocallyOfFiniteType q] [QuasiCompact q] [IsSeparated q]
    (h : Z ⟶ a3b2_line ℂ) [Smooth h] (hq : h ≫ a3b2_lineToBase ℂ = q)
    (i : K ⟶ Z) (hi : IsClosedImmersion i) (hK : K ⟶ a3b2_line ℂ) (hiK : i ≫ h = hK)
    (hflat : Flat hK) (c : ℕ)
    (hc : ∀ ξ ∈ (a3b3_imageCycle i inferInstance).support, (c : ℕ∞) ≤ Order.coheight ξ)
    (s : ℂ) (r : ℕ)
    (e : OpenPartialHomeomorph
      (ComplexPoint (Over.mk (pullback.fst h (a3b2_point ℂ s) ≫ q)))
      ((Fin r → ℂ) × (Fin c → ℂ)))
    (hS : ∀ y ∈ e.source, y ∈ a3b4_cycleSupport (pullback.fst h (a3b2_point ℂ s) ≫ q)
      (a3b3_imageCycle (a3b4a_fibreMap i h hK hiK s) (a3b4a_fibre_isNoetherian h s)) ↔
        (e y).2 = 0)
    (he : a3b4_IsHolChart (pullback.fst h (a3b2_point ℂ s) ≫ q) e)
    (y : ComplexPoint (Over.mk (pullback.fst h (a3b2_point ℂ s) ≫ q))) (hy : y ∈ e.source)
    (hyS : y ∈ a3b4_cycleSupport (pullback.fst h (a3b2_point ℂ s) ≫ q)
      (a3b3_imageCycle (a3b4a_fibreMap i h hK hiK s) (a3b4a_fibre_isNoetherian h s)))
    (m : ℕ) (hmult : a3b4_multiplicity (pullback.fst h (a3b2_point ℂ s) ≫ q) (a3b3_imageCycle
        (a3b4a_fibreMap i h hK hiK s) (a3b4a_fibre_isNoetherian h s)) y = m)
    (U : Z.Opens) (g : Fin (r + 1) → Γ(Z, U)) (wC : ComplexPoint (Over.mk (i ≫ q)))
    (Φ : OpenPartialHomeomorph (ComplexPoint (Over.mk q)) ((Fin (r + 1) → ℂ) × (Fin c → ℂ)))
    (g₀ : (Fin c → ℂ) → ComplexPoint (Over.mk (pullback.fst h (a3b2_point ℂ s) ≫ q)))
    (V : Set (Fin c → ℂ)) (hV : IsOpen V) (h0V : 0 ∈ V) (hg₀ : ContinuousOn g₀ V)
    (hg₀0 : g₀ 0 = y)
    (hΦV : ∀ v ∈ V, ((0 : Fin (r + 1) → ℂ), v) ∈ Φ.target ∧ Φ.symm (0, v) = a3b4_anMap (q' := q)
        (pullback.fst h (a3b2_point ℂ s)) rfl (g₀ v))
    (A : Matrix (Fin c) (Fin c) ℂ) (hA : A.det ≠ 0)
    (hderiv : HasFDerivAt (fun v => (e (g₀ v)).2) (A.mulVecLin.toContinuousLinearMap : (Fin c → ℂ)
        →L[ℂ] (Fin c → ℂ)) 0)
    (N₀ : Set (ComplexPoint (Over.mk (i ≫ q)))) (hN₀ : IsOpen N₀) (hwN₀ : wC ∈ N₀)
    (hcons : ∀ N : Set (ComplexPoint (Over.mk (i ≫ q))), IsOpen N → wC ∈ N → N ⊆ N₀ →
      ∃ δ : ℝ, 0 < δ ∧ ∀ a : Fin (r + 1) → ℂ, ‖a‖ < δ →
        ∃ T : Finset (ComplexPoint (Over.mk (i ≫ q))),
          (∀ w, w ∈ T ↔ w ∈ N ∧ ∀ j, Point.evaluate (X := Over.mk q) U (g j) (a3b4_anMap (q := i ≫
              q) (q' := q) i rfl w) = a j) ∧
          ∑ w ∈ T, a3b4a_gysin_sliceLength q i U g a w = m)
    (ρ : ℝ) (hρ : 0 < ρ)
    (hiso : ∀ v ∈ Metric.closedBall (0 : Fin c → ℂ) ρ, Φ.symm (0, v) ∈ a3b4_cycleSupport q
        (a3b3_imageCycle i inferInstance) → v = 0)
    (N₁ : Set (ComplexPoint (Over.mk (i ≫ q)))) (hN₁ : IsOpen N₁) (hwN₁ : wC ∈ N₁)
    (hident : ∀ N : Set (ComplexPoint (Over.mk (i ≫ q))), IsOpen N → wC ∈ N → N ⊆ N₁ →
      ∃ δ : ℝ, 0 < δ ∧ ∀ a : Fin (r + 1) → ℂ, ‖a‖ < δ →
        ∃ E : {w : ComplexPoint (Over.mk (i ≫ q)) //
            w ∈ N ∧ ∀ j, Point.evaluate (X := Over.mk q) U (g j) (a3b4_anMap (q := i ≫ q) (q' := q)
                i rfl w) = a j} ≃
          {v : Fin c → ℂ // v ∈ Metric.ball 0 ρ ∧ (a, v) ∈ Φ.target ∧
            Φ.symm (a, v) ∈ a3b4_cycleSupport q (a3b3_imageCycle i inferInstance)},
          ∀ w, Φ.symm (a, (E w).1) = a3b4_anMap (q := i ≫ q) (q' := q) i rfl w.1)
    (F : C((Fin (r + 1) → ℂ) × (Fin c → ℂ), ComplexPoint (Over.mk q))) (δ : ℝ) (hδ : 0 < δ)
    (hF : ∀ a : Fin (r + 1) → ℂ, ‖a‖ < δ → ∀ v ∈ Metric.closedBall (0 : Fin c → ℂ) ρ,
      (a, v) ∈ Φ.target ∧ F (a, v) = Φ.symm (a, v))
    (hsel : ∀ ε : ℝ, 0 < ε → ∃ a : Fin (r + 1) → ℂ, ‖a‖ < ε ∧
      ∀ v ∈ Metric.ball (0 : Fin c → ℂ) ρ, F (a, v) ∈ a3b4_cycleSupport q (a3b3_imageCycle i
          inferInstance) →
        (∃ C : A3b4aGysinNormalChart q (a3b3_imageCycle i inferInstance) c, F (a, v) = C.point ∧
          ∃ A : Matrix (Fin c) (Fin c) ℂ, A.det ≠ 0 ∧
            HasFDerivAt (fun v' => (C.chart (F (a, v' + v))).2)
              (A.mulVecLin.toContinuousLinearMap : (Fin c → ℂ) →L[ℂ] (Fin c → ℂ)) 0) ∧
        ∀ w : ComplexPoint (Over.mk (i ≫ q)), a3b4_anMap (q := i ≫ q) (q' := q) i rfl w = F (a, v) →
          ∃ k : ℕ, a3b4a_gysin_sliceLength q i U g a w = k ∧
            a3b4_multiplicity q (a3b3_imageCycle i inferInstance) (a3b4_anMap (q := i ≫ q) (q' := q)
              i rfl w) = k) :
    letI := a3b4a_gysin_ambient_smooth h hq
    let γs := a3b3_imageCycle (a3b4a_fibreMap i h hK hiK s) (a3b4a_fibre_isNoetherian h s)
    let qs := pullback.fst h (a3b2_point ℂ s) ≫ q
    let S := a3b4_cycleSupport qs γs
    relativeCohomologyEquivDualHomology ℚ _ (2 * c)
      (relativeCohomologyMap ℚ (2 * c)
        (a3b4_neighborhoodPairMap (flattenedSupportNeighborhood (Fin r → ℂ) c e y hy) S)
        (relativeCohomologyMap ℚ (2 * c)
          (a3b4_supportPairMap
            (a3b4_anMap (q' := q) (pullback.fst h (a3b2_point ℂ s)) rfl)
            S (a3b4_cycleSupport q (a3b3_imageCycle i inferInstance))
            (fun y hy => (a3b4a_gysin_fibre_support q i h hK hiK s y).mp hy))
          (a3b4a_gysin_fundamentalClass q i c hc)))
      (flattenedSupportNormalClass (Fin r → ℂ) c e y hy S hS ((hS y hy).mp hyS)) =
        a3b4_multiplicity qs γs y :=
  a3b4g_normal_evaluation_weighted_point_aux h hq i hi hK hiK hflat c hc s r e hS he y hy hyS m hmult U g wC Φ g₀ V hV h0V hg₀ hg₀0 hΦV A hA hderiv N₀ hN₀ hwN₀ hcons ρ hρ hiso N₁ hN₁ hwN₁ hident F δ hδ hF hsel

example
    {Z K : Scheme.{0}} {q : Z ⟶ Spec (CommRingCat.of ℂ)} [IsNoetherian Z]
    [LocallyOfFiniteType q] [QuasiCompact q] [IsSeparated q]
    (h : Z ⟶ a3b2_line ℂ) [Smooth h] (hq : h ≫ a3b2_lineToBase ℂ = q)
    (i : K ⟶ Z) (hi : IsClosedImmersion i) (hK : K ⟶ a3b2_line ℂ) (hiK : i ≫ h = hK)
    (hflat : Flat hK) (c : ℕ)
    (hc : ∀ ξ ∈ (a3b3_imageCycle i inferInstance).support, (c : ℕ∞) ≤ Order.coheight ξ)
    (s : ℂ) (r : ℕ)
    (e : OpenPartialHomeomorph
      (ComplexPoint (Over.mk (pullback.fst h (a3b2_point ℂ s) ≫ q)))
      ((Fin r → ℂ) × (Fin c → ℂ)))
    (hS : ∀ y ∈ e.source, y ∈ a3b4_cycleSupport (pullback.fst h (a3b2_point ℂ s) ≫ q)
      (a3b3_imageCycle (a3b4a_fibreMap i h hK hiK s) (a3b4a_fibre_isNoetherian h s)) ↔
        (e y).2 = 0)
    (he : a3b4_IsHolChart (pullback.fst h (a3b2_point ℂ s) ≫ q) e)
    (y : ComplexPoint (Over.mk (pullback.fst h (a3b2_point ℂ s) ≫ q))) (hy : y ∈ e.source)
    (hyS : y ∈ a3b4_cycleSupport (pullback.fst h (a3b2_point ℂ s) ≫ q)
      (a3b3_imageCycle (a3b4a_fibreMap i h hK hiK s) (a3b4a_fibre_isNoetherian h s)))
    (m : ℕ) (hmult : a3b4_multiplicity (pullback.fst h (a3b2_point ℂ s) ≫ q) (a3b3_imageCycle
        (a3b4a_fibreMap i h hK hiK s) (a3b4a_fibre_isNoetherian h s)) y = m)
    (U : Z.Opens) (g : Fin (r + 1) → Γ(Z, U)) (wC : ComplexPoint (Over.mk (i ≫ q)))
    (Φ : OpenPartialHomeomorph (ComplexPoint (Over.mk q)) ((Fin (r + 1) → ℂ) × (Fin c → ℂ)))
    (g₀ : (Fin c → ℂ) → ComplexPoint (Over.mk (pullback.fst h (a3b2_point ℂ s) ≫ q)))
    (V : Set (Fin c → ℂ)) (hV : IsOpen V) (h0V : 0 ∈ V) (hg₀ : ContinuousOn g₀ V)
    (hg₀0 : g₀ 0 = y)
    (hΦV : ∀ v ∈ V, ((0 : Fin (r + 1) → ℂ), v) ∈ Φ.target ∧ Φ.symm (0, v) = a3b4_anMap (q' := q)
        (pullback.fst h (a3b2_point ℂ s)) rfl (g₀ v))
    (A : Matrix (Fin c) (Fin c) ℂ) (hA : A.det ≠ 0)
    (hderiv : HasFDerivAt (fun v => (e (g₀ v)).2) (A.mulVecLin.toContinuousLinearMap : (Fin c → ℂ)
        →L[ℂ] (Fin c → ℂ)) 0)
    (N₀ : Set (ComplexPoint (Over.mk (i ≫ q)))) (hN₀ : IsOpen N₀) (hwN₀ : wC ∈ N₀)
    (hcons : ∀ N : Set (ComplexPoint (Over.mk (i ≫ q))), IsOpen N → wC ∈ N → N ⊆ N₀ →
      ∃ δ : ℝ, 0 < δ ∧ ∀ a : Fin (r + 1) → ℂ, ‖a‖ < δ →
        ∃ T : Finset (ComplexPoint (Over.mk (i ≫ q))),
          (∀ w, w ∈ T ↔ w ∈ N ∧ ∀ j, Point.evaluate (X := Over.mk q) U (g j) (a3b4_anMap (q := i ≫
              q) (q' := q) i rfl w) = a j) ∧
          ∑ w ∈ T, a3b4a_gysin_sliceLength q i U g a w = m)
    (ρ : ℝ) (hρ : 0 < ρ)
    (hiso : ∀ v ∈ Metric.closedBall (0 : Fin c → ℂ) ρ, Φ.symm (0, v) ∈ a3b4_cycleSupport q
        (a3b3_imageCycle i inferInstance) → v = 0)
    (N₁ : Set (ComplexPoint (Over.mk (i ≫ q)))) (hN₁ : IsOpen N₁) (hwN₁ : wC ∈ N₁)
    (hident : ∀ N : Set (ComplexPoint (Over.mk (i ≫ q))), IsOpen N → wC ∈ N → N ⊆ N₁ →
      ∃ δ : ℝ, 0 < δ ∧ ∀ a : Fin (r + 1) → ℂ, ‖a‖ < δ →
        ∃ E : {w : ComplexPoint (Over.mk (i ≫ q)) //
            w ∈ N ∧ ∀ j, Point.evaluate (X := Over.mk q) U (g j) (a3b4_anMap (q := i ≫ q) (q' := q)
                i rfl w) = a j} ≃
          {v : Fin c → ℂ // v ∈ Metric.ball 0 ρ ∧ (a, v) ∈ Φ.target ∧
            Φ.symm (a, v) ∈ a3b4_cycleSupport q (a3b3_imageCycle i inferInstance)},
          ∀ w, Φ.symm (a, (E w).1) = a3b4_anMap (q := i ≫ q) (q' := q) i rfl w.1)
    (F : C((Fin (r + 1) → ℂ) × (Fin c → ℂ), ComplexPoint (Over.mk q))) (δ : ℝ) (hδ : 0 < δ)
    (hF : ∀ a : Fin (r + 1) → ℂ, ‖a‖ < δ → ∀ v ∈ Metric.closedBall (0 : Fin c → ℂ) ρ,
      (a, v) ∈ Φ.target ∧ F (a, v) = Φ.symm (a, v))
    (hsel : ∀ ε : ℝ, 0 < ε → ∃ a : Fin (r + 1) → ℂ, ‖a‖ < ε ∧
      ∀ v ∈ Metric.ball (0 : Fin c → ℂ) ρ, F (a, v) ∈ a3b4_cycleSupport q (a3b3_imageCycle i
          inferInstance) →
        (∃ C : A3b4aGysinNormalChart q (a3b3_imageCycle i inferInstance) c, F (a, v) = C.point ∧
          ∃ A : Matrix (Fin c) (Fin c) ℂ, A.det ≠ 0 ∧
            HasFDerivAt (fun v' => (C.chart (F (a, v' + v))).2)
              (A.mulVecLin.toContinuousLinearMap : (Fin c → ℂ) →L[ℂ] (Fin c → ℂ)) 0) ∧
        ∀ w : ComplexPoint (Over.mk (i ≫ q)), a3b4_anMap (q := i ≫ q) (q' := q) i rfl w = F (a, v) →
          ∃ k : ℕ, a3b4a_gysin_sliceLength q i U g a w = k ∧
            a3b4_multiplicity q (a3b3_imageCycle i inferInstance) (a3b4_anMap (q := i ≫ q) (q' := q)
              i rfl w) = k) :
    letI := a3b4a_gysin_ambient_smooth h hq
    let γs := a3b3_imageCycle (a3b4a_fibreMap i h hK hiK s) (a3b4a_fibre_isNoetherian h s)
    let qs := pullback.fst h (a3b2_point ℂ s) ≫ q
    let S := a3b4_cycleSupport qs γs
    relativeCohomologyEquivDualHomology ℚ _ (2 * c)
      (relativeCohomologyMap ℚ (2 * c)
        (a3b4_neighborhoodPairMap (flattenedSupportNeighborhood (Fin r → ℂ) c e y hy) S)
        (relativeCohomologyMap ℚ (2 * c)
          (a3b4_supportPairMap
            (a3b4_anMap (q' := q) (pullback.fst h (a3b2_point ℂ s)) rfl)
            S (a3b4_cycleSupport q (a3b3_imageCycle i inferInstance))
            (fun y hy => (a3b4a_gysin_fibre_support q i h hK hiK s y).mp hy))
          (a3b4a_gysin_fundamentalClass q i c hc)))
      (flattenedSupportNormalClass (Fin r → ℂ) c e y hy S hS ((hS y hy).mp hyS)) =
        a3b4_multiplicity qs γs y :=
  a3b4g_normal_evaluation_weighted_point h hq i hi hK hiK hflat c hc s r e hS he y hy hyS m hmult U g wC Φ g₀ V hV h0V hg₀ hg₀0 hΦV A hA hderiv N₀ hN₀ hwN₀ hcons ρ hρ hiso N₁ hN₁ hwN₁ hident F δ hδ hF hsel

/-! ## Checked consequences -/

/-- The simultaneous slice charts replacing the steps 2 and 3: at each point of a locus
whose closure contains the fibre support in the chart source, an affine open, parameters forming a
regular sequence on `𝒪_K` with quotient of exact length the fibre multiplicity, and the compatible
ambient chart, fibre disk and invertible normal derivative. Checked from
`a3b4g_good_fibre_coordinates_dense` and `a3b4g_ambient_slice_chart_of_fibre_coordinates`.
Source: `a3b4g_good_fibre_coordinates_dense`, `a3b4g_ambient_slice_chart_of_fibre_coordinates`. -/
theorem a3b4g_simultaneous_slice_charts
    {Z K : Scheme.{0}} {q : Z ⟶ Spec (CommRingCat.of ℂ)} [IsNoetherian Z]
    [LocallyOfFiniteType q] [QuasiCompact q] [IsSeparated q]
    (h : Z ⟶ a3b2_line ℂ) [Smooth h] (hq : h ≫ a3b2_lineToBase ℂ = q)
    (i : K ⟶ Z) (hi : IsClosedImmersion i) (hK : K ⟶ a3b2_line ℂ) (hiK : i ≫ h = hK)
    (hflat : Flat hK) (c : ℕ)
    (hc : ∀ ξ ∈ (a3b3_imageCycle i inferInstance).support, (c : ℕ∞) ≤ Order.coheight ξ)
    (s : ℂ) (r : ℕ)
    (e : OpenPartialHomeomorph
      (ComplexPoint (Over.mk (pullback.fst h (a3b2_point ℂ s) ≫ q)))
      ((Fin r → ℂ) × (Fin c → ℂ)))
    (hS : ∀ y ∈ e.source, y ∈ a3b4_cycleSupport (pullback.fst h (a3b2_point ℂ s) ≫ q)
      (a3b3_imageCycle (a3b4a_fibreMap i h hK hiK s) (a3b4a_fibre_isNoetherian h s)) ↔
        (e y).2 = 0)
    (he : a3b4_IsHolChart (pullback.fst h (a3b2_point ℂ s) ≫ q) e) :
    ∃ G : Set (ComplexPoint (Over.mk (pullback.fst h (a3b2_point ℂ s) ≫ q))),
      G ⊆ e.source ∩ a3b4_cycleSupport (pullback.fst h (a3b2_point ℂ s) ≫ q)
        (a3b3_imageCycle (a3b4a_fibreMap i h hK hiK s) (a3b4a_fibre_isNoetherian h s)) ∧
      e.source ∩ a3b4_cycleSupport (pullback.fst h (a3b2_point ℂ s) ≫ q)
        (a3b3_imageCycle (a3b4a_fibreMap i h hK hiK s) (a3b4a_fibre_isNoetherian h s)) ⊆ closure G ∧
      ∀ y ∈ G, ∃ (U : Z.Opens) (_ : IsAffineOpen U) (g : Fin (r + 1) → Γ(Z, U))
        (wC : ComplexPoint (Over.mk (i ≫ q))) (hw : i.base wC.underlying ∈ U),
        a3b4_anMap (q := i ≫ q) (q' := q) i rfl wC = a3b4_anMap (q' := q) (pullback.fst h
            (a3b2_point ℂ s)) rfl y ∧
        (∀ z ∈ Point.overOpen (X := Over.mk q) U,
          Point.evaluate (X := Over.mk q) U (g (Fin.last r)) (z) =
            a3b4a_lineCoord (a3b4_anMap (q' := a3b2_lineToBase ℂ) h hq z) - s) ∧
        (∀ j, Point.evaluate (X := Over.mk q) U (g j) (a3b4_anMap (q := i ≫ q) (q' := q) i rfl wC)
            = 0) ∧
        RingTheory.Sequence.IsRegular (K.presheaf.stalk wC.underlying)
          (a3b4a_gysin_sliceSequence q i U g 0 wC.underlying hw) ∧
        (∃ m : ℕ, a3b4a_gysin_sliceLength q i U g 0 wC = m ∧
          a3b4_multiplicity (pullback.fst h (a3b2_point ℂ s) ≫ q) (a3b3_imageCycle (a3b4a_fibreMap
              i h hK hiK s) (a3b4a_fibre_isNoetherian h s)) y = m) ∧
      ∃ Φ : OpenPartialHomeomorph (ComplexPoint (Over.mk q)) ((Fin (r + 1) → ℂ) × (Fin c → ℂ)),
        a3b4_IsHolChart q Φ ∧ a3b4_anMap (q := i ≫ q) (q' := q) i rfl wC ∈ Φ.source ∧ Φ (a3b4_anMap
            (q := i ≫ q) (q' := q) i rfl wC) = 0 ∧
        Φ.source ⊆ Point.overOpen (X := Over.mk q) U ∧
        (∀ z ∈ Φ.source, ∀ j, (Φ z).1 j = Point.evaluate (X := Over.mk q) U (g j) (z)) ∧
        ∃ (g₀ : (Fin c → ℂ) → ComplexPoint (Over.mk (pullback.fst h (a3b2_point ℂ s) ≫ q)))
          (V : Set (Fin c → ℂ)), IsOpen V ∧ 0 ∈ V ∧ ContinuousOn g₀ V ∧ g₀ 0 = y ∧
          (∀ v ∈ V, ((0 : Fin (r + 1) → ℂ), v) ∈ Φ.target ∧ Φ.symm (0, v) = a3b4_anMap (q' := q)
              (pullback.fst h (a3b2_point ℂ s)) rfl (g₀ v)) ∧
          ∃ A : Matrix (Fin c) (Fin c) ℂ, A.det ≠ 0 ∧
            HasFDerivAt (fun v => (e (g₀ v)).2) (A.mulVecLin.toContinuousLinearMap : (Fin c → ℂ)
                →L[ℂ] (Fin c → ℂ)) 0 := by
  obtain ⟨G, hGsub, hGdense, hG⟩ :=
    a3b4g_good_fibre_coordinates_dense h hq i hi hK hiK hflat c hc s r e hS he
  refine ⟨G, hGsub, hGdense, fun y hyG => ?_⟩
  obtain ⟨hy, hyS⟩ := hGsub hyG
  obtain ⟨U, hU, g, wC, hw, hwy, hgℓ, hg0, hreg, hm, hdim, hgen⟩ := hG y hyG
  exact ⟨U, hU, g, wC, hw, hwy, hgℓ, hg0, hreg, hm,
    a3b4g_ambient_slice_chart_of_fibre_coordinates h hq i hi hK hiK hflat c hc s r e hS he y hy hyS U hU g wC hw
      hwy hgℓ hg0 hdim hgen⟩

/-- The weighted endpoint selection replacing the steps 6 and 7: parameters of arbitrarily
small norm at which every intersection of the disk with the support of `[K]` in the normal ball is
transverse and the exact slice length at each point of `K` over it is the multiplicity of `[K]`.
Checked from `a3b4g_generic_component_weights` (the exceptional closed set and the weights off it)
and `a3b4g_generic_endpoint_off_exceptional` applied to that set.
Source: `a3b4g_generic_component_weights`, `a3b4g_generic_endpoint_off_exceptional`. -/
theorem a3b4g_weighted_generic_endpoint
    {Z K : Scheme.{0}} {q : Z ⟶ Spec (CommRingCat.of ℂ)} [IsNoetherian Z]
    [LocallyOfFiniteType q] [QuasiCompact q] [IsSeparated q]
    (i : K ⟶ Z) (hi : IsClosedImmersion i) (c : ℕ)
    (hc : ∀ ξ ∈ (a3b3_imageCycle i inferInstance).support, (c : ℕ∞) ≤ Order.coheight ξ)
    {n : ℕ} (Φ : OpenPartialHomeomorph (ComplexPoint (Over.mk q)) ((Fin n → ℂ) × (Fin c → ℂ)))
    (hΦ : a3b4_IsHolChart q Φ) (U : Z.Opens) (g : Fin n → Γ(Z, U))
    (hΦU : Φ.source ⊆ Point.overOpen (X := Over.mk q) U)
    (hΦg : ∀ z ∈ Φ.source, ∀ j, (Φ z).1 j = Point.evaluate (X := Over.mk q) U (g j) (z))
    (ρ : ℝ) (F : C((Fin n → ℂ) × (Fin c → ℂ), ComplexPoint (Over.mk q))) (δ : ℝ) (hδ : 0 < δ)
    (hF : ∀ a : Fin n → ℂ, ‖a‖ < δ → ∀ v ∈ Metric.closedBall (0 : Fin c → ℂ) ρ,
      (a, v) ∈ Φ.target ∧ F (a, v) = Φ.symm (a, v)) :
    ∀ ε : ℝ, 0 < ε → ∃ a : Fin n → ℂ, ‖a‖ < ε ∧
      ∀ v ∈ Metric.ball (0 : Fin c → ℂ) ρ, F (a, v) ∈ a3b4_cycleSupport q (a3b3_imageCycle i
          inferInstance) →
        (∃ C : A3b4aGysinNormalChart q (a3b3_imageCycle i inferInstance) c, F (a, v) = C.point ∧
          ∃ A : Matrix (Fin c) (Fin c) ℂ, A.det ≠ 0 ∧
            HasFDerivAt (fun v' => (C.chart (F (a, v' + v))).2)
              (A.mulVecLin.toContinuousLinearMap : (Fin c → ℂ) →L[ℂ] (Fin c → ℂ)) 0) ∧
        ∀ w : ComplexPoint (Over.mk (i ≫ q)), a3b4_anMap (q := i ≫ q) (q' := q) i rfl w = F (a, v) →
          ∃ k : ℕ, a3b4a_gysin_sliceLength q i U g a w = k ∧
            a3b4_multiplicity q (a3b3_imageCycle i inferInstance) (a3b4_anMap (q := i ≫ q) (q' := q)
              i rfl w) = k := by
  obtain ⟨B, hB, hBgen, hweight⟩ := a3b4g_generic_component_weights (q := q) i hi
  intro ε hε
  obtain ⟨a, ha, hsel⟩ :=
    a3b4g_generic_endpoint_off_exceptional i hi c hc Φ hΦ U g hΦU hΦg ρ F δ hδ hF B hB hBgen ε hε
  refine ⟨a, ha, fun v hv hvS => ?_⟩
  obtain ⟨htr, hpts⟩ := hsel v hv hvS
  refine ⟨htr, fun w hwF => ?_⟩
  obtain ⟨hwU, hwB, hdim, hgen⟩ := hpts w hwF
  exact hweight w hwB U g a hwU hdim hgen

/-! ## Chain check -/

/-- Chain check: the six statements of this file, the steps 4, 5 and 6 and the checked
closure propagation `a3b4a_gysin_normal_evaluation_of_closure` give the statement of the open helper
`a3b4a_gysin_normal_evaluation`. The simultaneous slice charts supply the locus and, at each of its
points, the chart and disk; steps 4 and 5 supply conservation and the identification; step 6
supplies the continuous family; the weighted endpoint selection supplies the transverse weighted
parameters; the amended step 8 gives the evaluation at the point; closure propagation extends it to
every point of the chart.
Source: `a3b4a_gysin_normal_evaluation_of_closure`; Fulton, *Intersection Theory*, second edition,
Example 19.2.1. -/
theorem a3b4g_normal_evaluation_of_bridge2
    {Z K : Scheme.{0}} {q : Z ⟶ Spec (CommRingCat.of ℂ)} [IsNoetherian Z]
    [LocallyOfFiniteType q] [QuasiCompact q] [IsSeparated q]
    (h : Z ⟶ a3b2_line ℂ) [Smooth h] (hq : h ≫ a3b2_lineToBase ℂ = q)
    (i : K ⟶ Z) (hi : IsClosedImmersion i) (hK : K ⟶ a3b2_line ℂ) (hiK : i ≫ h = hK)
    (hflat : Flat hK) (c : ℕ)
    (hc : ∀ ξ ∈ (a3b3_imageCycle i inferInstance).support, (c : ℕ∞) ≤ Order.coheight ξ)
    (s : ℂ) (r : ℕ)
    (e : OpenPartialHomeomorph
      (ComplexPoint (Over.mk (pullback.fst h (a3b2_point ℂ s) ≫ q)))
      ((Fin r → ℂ) × (Fin c → ℂ)))
    (hS : ∀ y ∈ e.source, y ∈ a3b4_cycleSupport (pullback.fst h (a3b2_point ℂ s) ≫ q)
      (a3b3_imageCycle (a3b4a_fibreMap i h hK hiK s) (a3b4a_fibre_isNoetherian h s)) ↔
        (e y).2 = 0)
    (he : a3b4_IsHolChart (pullback.fst h (a3b2_point ℂ s) ≫ q) e)
    (x : ComplexPoint (Over.mk (pullback.fst h (a3b2_point ℂ s) ≫ q)))
    (hx : x ∈ e.source)
    (hxS : x ∈ a3b4_cycleSupport (pullback.fst h (a3b2_point ℂ s) ≫ q)
      (a3b3_imageCycle (a3b4a_fibreMap i h hK hiK s) (a3b4a_fibre_isNoetherian h s))) :
    letI := a3b4a_gysin_ambient_smooth h hq
    let γs := a3b3_imageCycle (a3b4a_fibreMap i h hK hiK s) (a3b4a_fibre_isNoetherian h s)
    let qs := pullback.fst h (a3b2_point ℂ s) ≫ q
    let S := a3b4_cycleSupport qs γs
    relativeCohomologyEquivDualHomology ℚ _ (2 * c)
      (relativeCohomologyMap ℚ (2 * c)
        (a3b4_neighborhoodPairMap (flattenedSupportNeighborhood (Fin r → ℂ) c e x hx) S)
        (relativeCohomologyMap ℚ (2 * c)
          (a3b4_supportPairMap
            (a3b4_anMap (q' := q) (pullback.fst h (a3b2_point ℂ s)) rfl)
            S (a3b4_cycleSupport q (a3b3_imageCycle i inferInstance))
            (fun y hy => (a3b4a_gysin_fibre_support q i h hK hiK s y).mp hy))
          (a3b4a_gysin_fundamentalClass q i c hc)))
      (flattenedSupportNormalClass (Fin r → ℂ) c e x hx S hS ((hS x hx).mp hxS)) =
        a3b4_multiplicity qs γs x := by
  obtain ⟨G, hGsub, hGdense, hGgood⟩ :=
    a3b4g_simultaneous_slice_charts h hq i hi hK hiK hflat c hc s r e hS he
  have : Smooth (pullback.fst h (a3b2_point ℂ s) ≫ q) := by
    rw [← a3b4a_fibre_snd h hq s]
    infer_instance
  dsimp only
  refine a3b4a_gysin_normal_evaluation_of_closure _ _ e he hS _ G ?_ x hx hxS
    (hGdense ⟨hx, hxS⟩)
  intro y hyG
  obtain ⟨hy, hyS⟩ := hGsub hyG
  refine ⟨hy, hyS, ?_⟩
  obtain ⟨U, hU, g, wC, hw, hwy, hgℓ, hg0, hreg, ⟨m, hm, hmult⟩, Φ, hΦhol, hΦw, hΦ0, hΦU, hΦg, g₀, V,
    hV, h0V, hg₀, hg₀0, hΦV, A, hA, hderiv⟩ := hGgood y hyG
  obtain ⟨N₀, hN₀, hwN₀, -, hcons⟩ :=
    a3b4a_gysin_slice_exact_model i hi U hU g wC hw hg0 hreg m hm
  obtain ⟨ρ, hρ, hρT, hiso, N₁, hN₁, hwN₁, hident⟩ :=
    a3b4a_gysin_model_intersections_equiv i hi c U hU g wC hw m hm Φ hΦU hΦg hΦw hΦ0
  obtain ⟨F, δ, hδ, hF, -⟩ :=
    a3b4a_gysin_slice_regular_endpoint i hi c hc Φ hΦhol ρ hρT
  have hsel := a3b4g_weighted_generic_endpoint i hi c hc Φ hΦhol U g hΦU hΦg ρ F δ hδ hF
  exact a3b4g_normal_evaluation_weighted_point h hq i hi hK hiK hflat c hc s r e hS he
    y hy hyS m hmult U g wC Φ g₀ V hV h0V hg₀ hg₀0 hΦV A hA hderiv N₀ hN₀ hwN₀ hcons
    ρ hρ hiso N₁ hN₁ hwN₁ hident F δ hδ hF hsel

/-! ## Non-degenerate instance checks

The new hypotheses of the statements are algebraic conditions on a local ring: a dimension and a
generation of the maximal ideal modulo nilpotents, or modulo the radical of the family parameter.
The checks below show that they hold in rings of positive dimension (so `n`, `r ≥ 1`, not only the
zero-dimensional case), that they are not automatic (a ramified parameter fails them), and that the
invertible-derivative conclusion is satisfiable for every normal dimension `c`. -/

/-- In the one-dimensional regular local ring `ℂ⟦X⟧` (a smooth curve germ, `n = 1`), the parameter
`X` satisfies the hypotheses of `a3b4g_generic_component_weights`: the ring has dimension `1` and
`X` generates the maximal ideal modulo the nilradical.
Source: Mathlib, `PowerSeries.maximalIdeal_eq_span_X` and
`IsDiscreteValuationRing.ringKrullDim_eq_one`. -/
example : ringKrullDim (PowerSeries ℂ) = 1 ∧
    Ideal.ofList [(PowerSeries.X : PowerSeries ℂ)] ⊔ nilradical (PowerSeries ℂ) =
      IsLocalRing.maximalIdeal (PowerSeries ℂ) := by
  refine ⟨IsDiscreteValuationRing.ringKrullDim_eq_one _, ?_⟩
  rw [nilradical_eq_zero, PowerSeries.maximalIdeal_eq_span_X]
  simp [Ideal.ofList]

/-- The generation hypothesis is not automatic: the ramified parameter `X²` of `ℂ⟦X⟧` (the slice
`x² = a` of a line, of length `2` while the multiplicity is `1`) does not generate the maximal
ideal modulo the nilradical, so `a3b4g_generic_component_weights` makes no claim about it.
Source: Mathlib, `PowerSeries.X_pow_dvd_iff`. -/
example : Ideal.ofList [(PowerSeries.X : PowerSeries ℂ) ^ 2] ⊔ nilradical (PowerSeries ℂ) ≠
      IsLocalRing.maximalIdeal (PowerSeries ℂ) := by
  rw [nilradical_eq_zero, PowerSeries.maximalIdeal_eq_span_X]
  intro h
  have hX : (PowerSeries.X : PowerSeries ℂ) ∈
      Ideal.ofList [(PowerSeries.X : PowerSeries ℂ) ^ 2] ⊔ 0 := by
    rw [h]; exact Ideal.subset_span rfl
  simp only [Ideal.ofList, List.mem_cons, List.not_mem_nil, or_false, Submodule.zero_eq_bot,
    sup_bot_eq] at hX
  rw [show {x | x = (PowerSeries.X : PowerSeries ℂ) ^ 2} = {PowerSeries.X ^ 2} from rfl,
    Ideal.mem_span_singleton, PowerSeries.X_pow_dvd_iff] at hX
  simpa using hX 1 (by norm_num)

/-- In the two-dimensional regular local ring `ℂ⟦X⟧⟦T⟧` (a smooth surface germ over the line with
family parameter `T`, special fibre a smooth curve, `r = 1`), the parameters `X, T` satisfy the
fibre-coordinate hypotheses of `a3b4g_ambient_slice_chart_of_fibre_coordinates`: the quotient by
the radical of `(T)` has dimension `1`, and `(X, T)` together with that radical is the maximal
ideal.
Source: Mathlib, `PowerSeries.span_X_isPrime`, `PowerSeries.eq_X_mul_shift_add_const` and
`PowerSeries.isUnit_iff_constantCoeff`. -/
example :
    ringKrullDim (PowerSeries (PowerSeries ℂ) ⧸
      (Ideal.span {(PowerSeries.X : PowerSeries (PowerSeries ℂ))}).radical) = 1 ∧
    Ideal.ofList [PowerSeries.C (PowerSeries.X : PowerSeries ℂ),
        (PowerSeries.X : PowerSeries (PowerSeries ℂ))] ⊔
      (Ideal.span {(PowerSeries.X : PowerSeries (PowerSeries ℂ))}).radical =
      IsLocalRing.maximalIdeal (PowerSeries (PowerSeries ℂ)) := by
  open PowerSeries in
  have hp : (Ideal.span {(X : PowerSeries (PowerSeries ℂ))}).IsPrime := span_X_isPrime
  rw [hp.radical]
  have hker : Ideal.span {(PowerSeries.X : PowerSeries (PowerSeries ℂ))} =
      RingHom.ker (PowerSeries.constantCoeff (R := PowerSeries ℂ)) := by
    ext φ
    rw [RingHom.mem_ker, Ideal.mem_span_singleton, PowerSeries.X_dvd_iff]
  refine ⟨?_, ?_⟩
  · rw [hker, ringKrullDim_eq_of_ringEquiv (RingHom.quotientKerEquivOfSurjective
      (f := PowerSeries.constantCoeff (R := PowerSeries ℂ))
      (fun a => ⟨PowerSeries.C a, PowerSeries.constantCoeff_C a⟩))]
    exact IsDiscreteValuationRing.ringKrullDim_eq_one _
  · apply le_antisymm
    · refine sup_le ?_ ?_
      · rw [Ideal.ofList, Ideal.span_le]
        rintro x hx
        simp only [List.mem_cons, List.not_mem_nil, or_false, Set.mem_ofPred_eq] at hx
        rcases hx with rfl | rfl
        · rw [SetLike.mem_coe, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
            PowerSeries.isUnit_iff_constantCoeff, PowerSeries.constantCoeff_C,
            PowerSeries.isUnit_iff_constantCoeff, PowerSeries.constantCoeff_X]
          exact not_isUnit_zero
        · rw [SetLike.mem_coe, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
            PowerSeries.isUnit_iff_constantCoeff, PowerSeries.constantCoeff_X]
          exact not_isUnit_zero
      · rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, IsLocalRing.mem_maximalIdeal,
          mem_nonunits_iff, PowerSeries.isUnit_iff_constantCoeff, PowerSeries.constantCoeff_X]
        exact not_isUnit_zero
    · intro f hf
      rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
        PowerSeries.isUnit_iff_constantCoeff] at hf
      have h0 : PowerSeries.constantCoeff f ∈ IsLocalRing.maximalIdeal (PowerSeries ℂ) := hf
      rw [PowerSeries.maximalIdeal_eq_span_X, Ideal.mem_span_singleton] at h0
      obtain ⟨u, hu⟩ := h0
      rw [PowerSeries.eq_X_mul_shift_add_const f, hu, map_mul]
      exact Ideal.add_mem _ (Ideal.mem_sup_right (Ideal.mul_mem_right _ _
        (Ideal.subset_span rfl))) (Ideal.mem_sup_left (Ideal.mul_mem_right _ _
        (Ideal.subset_span (by simp))))

/-- The invertible-derivative conclusion of `a3b4g_ambient_slice_chart_of_fibre_coordinates` and of
the transversality clauses is satisfiable in every normal dimension `c`, including `c ≥ 1`: the
identity disk has derivative the identity matrix, of determinant `1`.
Source: Mathlib, `hasFDerivAt_id` and `Matrix.det_one`. -/
example (c : ℕ) : ∃ A : Matrix (Fin c) (Fin c) ℂ, A.det ≠ 0 ∧
    HasFDerivAt (fun v : Fin c → ℂ => v)
      (A.mulVecLin.toContinuousLinearMap : (Fin c → ℂ) →L[ℂ] (Fin c → ℂ)) 0 := by
  refine ⟨1, by simp, ?_⟩
  have : ((1 : Matrix (Fin c) (Fin c) ℂ).mulVecLin.toContinuousLinearMap :
      (Fin c → ℂ) →L[ℂ] (Fin c → ℂ)) = ContinuousLinearMap.id ℂ _ := by
    ext v : 1
    simp
  rw [this]
  exact hasFDerivAt_id 0


end HodgeLean.Adapters
