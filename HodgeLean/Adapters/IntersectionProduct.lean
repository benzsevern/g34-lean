module

public import HodgeLean.Adapters.IntersectionProductProofs

@[expose] public section

/-!
# Serre's intersection product on cycles

Track A3, route R2: Serre's Tor formula with Chow's moving lemma. The objects are constructed in
`HodgeLean.Adapters.IntersectionProductDefs` from Mathlib's `Tor` in `ModuleCat`,
`Scheme.fromSpecStalk`, `Module.length` and regular sequences, from the prime ideal sheaves
`ccm3_primeIdeal` and the intersection index set of `ccm11_intersectionCycle`, and from A2's
rational equivalence `a2_ratEquivDim`:
* `a3i_serreMult X z u v = Σ_i (-1)^i length Tor_i^{𝒪_{X,z}}(𝒪_{X,z}/𝔭_u, 𝒪_{X,z}/𝔭_v)`;
* `a3i_intersectPrime X u v` carries Serre's multiplicity on each component of
  `closure {u} ∩ closure {v}`, and `a3i_intersect` is its bilinear extension;
* `a3i_ChowTotal X` is the rational Chow group of all dimensions, and `a3i_chowMul` multiplies
  through chosen properly meeting representatives.

Claimed. Local algebra, on any scheme: the ideal `𝔭_u` of `𝒪_{X,z}` is prime exactly when
`u ⤳ z`; Serre's multiplicity is symmetric; its `Tor_0` term is the length
`ccm11_intersectionLength` of the scheme-theoretic intersection. On a smooth complex variety,
for a proper intersection: higher `Tor` vanish at a component where both quotients are
Cohen–Macaulay, so the multiplicity is that length (Serre); a component of length one has
Cohen–Macaulay quotients, so multiplicity one, which with `hc9k_transverse_generic_length_one`
gives multiplicity one for Kleiman's general translates. On cycles: symmetry, additivity, the
codimension of a proper product, agreement with `ccm11_intersectionCycle` in the
Cohen–Macaulay case, `[X]` as a unit, and that a positive-codimension prime never meets itself
properly. On a smooth projective complex variety: the moving lemma, independence of the moved
representative, the product of the total Chow group on classes of properly meeting cycles, its
commutativity, associativity, unit and additivity, and the projection formula for a flat proper
morphism up to rational equivalence. On a smooth projective commutative group variety: the cycle
class of a proper product is the cup product of the classes, for `cupProductOf`.

Not claimed: anything for singular varieties; a Gysin pullback along a non-flat morphism; the
identification of the codimension-`p` part of `a3i_ChowTotal` with A2's `a2_Chow X ℚ (n - p)`;
correspondence actions on Chow groups; cycle-class compatibility for a general smooth projective
variety, where `cupProductOf` is a transported cup product whose agreement with cycle classes is
known only through the Kleiman route on group varieties.
-/

noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open HodgeLean.RealDefs

namespace HodgeLean.Adapters

universe u

/-! ## Local algebra -/

/-- When `u ⤳ z`, the ideal `𝔭_u` of `closure {u}` in `𝒪_{X,z}` is prime: it is a point of
`Spec 𝒪_{X,z}`.
Source: Mathlib, `AlgebraicGeometry.Scheme.range_fromSpecStalk` (Stacks Project, Tag 01J7). -/
theorem a3i_stalkIdeal_isPrime (X : Scheme.{u}) (z u : X) (h : u ⤳ z) :
    (a3i_stalkIdeal X z u).IsPrime :=
  a3i_stalkIdeal_isPrime_aux X z u h

example (X : Scheme.{u}) (z : X) : (a3i_stalkIdeal X z z).IsPrime :=
  a3i_stalkIdeal_isPrime X z z (specializes_refl z)

/-- When `u` does not specialize to `z`, `closure {u}` misses `z` and `𝔭_u` is the unit ideal.
Source: Mathlib, `AlgebraicGeometry.Scheme.range_fromSpecStalk` (Stacks Project, Tag 01J7). -/
theorem a3i_stalkIdeal_eq_top (X : Scheme.{u}) (z u : X) (h : ¬ u ⤳ z) :
    a3i_stalkIdeal X z u = ⊤ :=
  a3i_stalkIdeal_eq_top_aux X z u h

/-- The two cases are exclusive: away from `closure {u}` the ideal is not prime. -/
example (X : Scheme.{u}) (z u : X) (h : ¬ u ⤳ z) : ¬ (a3i_stalkIdeal X z u).IsPrime :=
  fun hp => hp.ne_top (a3i_stalkIdeal_eq_top X z u h)

/-- Serre's multiplicity is symmetric: `Tor_i^A(M, N) ≅ Tor_i^A(N, M)` (balancing of `Tor`).
Source: Serre, *Algèbre locale, multiplicités*, Chapitre V; Weibel, *An Introduction to
Homological Algebra*, Theorem 2.7.2 (balancing `Tor`). -/
theorem a3i_serreMult_symm (X : Scheme.{u}) (z u v : X) :
    a3i_serreMult X z u v = a3i_serreMult X z v u :=
  a3i_serreMult_symm_aux X z u v

example (X : Scheme.{u}) (z u v : X) :
    a3i_serreMult X z u v - a3i_serreMult X z v u = 0 := by
  rw [a3i_serreMult_symm, sub_self]

/-- The `Tor_0` term is the length of the scheme-theoretic intersection:
`Tor_0(𝒪/𝔭_u, 𝒪/𝔭_v) = 𝒪/(𝔭_u + 𝔭_v)`, the stalk of `(I_u ⊔ I_v).subscheme`.
Source: Serre, *Algèbre locale, multiplicités*, Chapitre V; Weibel, *An Introduction to
Homological Algebra*, §2.6 (`Tor_0` is the tensor product); `ccm11_intersectionLength`. -/
theorem a3i_torLength_zero (X : Scheme.{u}) [IsLocallyNoetherian X] (u v : X)
    (y : (ccm3_primeIdeal X u ⊔ ccm3_primeIdeal X v).subscheme) :
    Module.length (X.presheaf.stalk ((ccm3_primeIdeal X u ⊔ ccm3_primeIdeal X v).subschemeι y))
        (a3i_torModule X ((ccm3_primeIdeal X u ⊔ ccm3_primeIdeal X v).subschemeι y) u v 0) =
      ccm11_intersectionLength X (ccm3_primeIdeal X u) (ccm3_primeIdeal X v) y :=
  a3i_torLength_zero_aux X u v y

/-- At a component of the intersection, the `Tor_0` term has positive finite length, through
`ccm11_intersectionLength_finite_pos`. -/
example (X : Scheme.{u}) [IsLocallyNoetherian X] (u v : X)
    (y : (ccm3_primeIdeal X u ⊔ ccm3_primeIdeal X v).subscheme)
    (hy : closure ({y} : Set (ccm3_primeIdeal X u ⊔ ccm3_primeIdeal X v).subscheme) ∈
      irreducibleComponents (ccm3_primeIdeal X u ⊔ ccm3_primeIdeal X v).subscheme) :
    0 < Module.length
        (X.presheaf.stalk ((ccm3_primeIdeal X u ⊔ ccm3_primeIdeal X v).subschemeι y))
        (a3i_torModule X ((ccm3_primeIdeal X u ⊔ ccm3_primeIdeal X v).subschemeι y) u v 0) ∧
      Module.length
        (X.presheaf.stalk ((ccm3_primeIdeal X u ⊔ ccm3_primeIdeal X v).subschemeι y))
        (a3i_torModule X ((ccm3_primeIdeal X u ⊔ ccm3_primeIdeal X v).subschemeι y) u v 0) <
        ⊤ := by
  rw [a3i_torLength_zero]
  exact ccm11_intersectionLength_finite_pos X _ _ y hy

/-- Serre's vanishing: on a smooth complex variety, at a component of a proper intersection
where both quotients `𝒪/𝔭_u` and `𝒪/𝔭_v` are Cohen–Macaulay, the higher `Tor` vanish. The
local ring is regular, and `dim 𝒪/𝔭_u + dim 𝒪/𝔭_v = dim 𝒪` by properness.
Source: Serre, *Algèbre locale, multiplicités*, Chapitre V (the Cohen–Macaulay case of the
Tor formula); Fulton, *Intersection Theory*, second edition,
Propositions 7.1 and 8.2 (the Cohen–Macaulay case) and §20.4. -/
theorem a3i_torLength_succ_eq_zero (X : Over (Spec ↧ℂ)) [IsIntegral X.left]
    [Smooth X.hom] (u v : X.left) (hp : a3i_MeetProperly X.left u v)
    (y : (ccm3_primeIdeal X.left u ⊔ ccm3_primeIdeal X.left v).subscheme)
    (hy : closure ({y} : Set (ccm3_primeIdeal X.left u ⊔ ccm3_primeIdeal X.left v).subscheme) ∈
      irreducibleComponents (ccm3_primeIdeal X.left u ⊔ ccm3_primeIdeal X.left v).subscheme)
    (hu : a3i_IsCMQuotient (a3i_stalkIdeal X.left
      ((ccm3_primeIdeal X.left u ⊔ ccm3_primeIdeal X.left v).subschemeι y) u))
    (hv : a3i_IsCMQuotient (a3i_stalkIdeal X.left
      ((ccm3_primeIdeal X.left u ⊔ ccm3_primeIdeal X.left v).subschemeι y) v)) (i : ℕ) :
    Module.length
        (X.left.presheaf.stalk ((ccm3_primeIdeal X.left u ⊔ ccm3_primeIdeal X.left v).subschemeι y))
        (a3i_torModule X.left ((ccm3_primeIdeal X.left u ⊔ ccm3_primeIdeal X.left v).subschemeι y)
          u v (i + 1)) = 0 :=
  a3i_torLength_succ_eq_zero_aux X u v hp y hy hu hv i

/-- The Cohen–Macaulay premise is never met by the unit ideal, the ideal of a subvariety that
misses the point: the zero ring has Krull dimension `⊥`. -/
example {A : Type*} [CommRing A] [IsLocalRing A] : ¬ a3i_IsCMQuotient (⊤ : Ideal A) := by
  rintro ⟨rs, -, -, h⟩
  rw [ringKrullDim_eq_bot_of_subsingleton] at h
  exact WithBot.coe_ne_bot h

/-- In the Cohen–Macaulay case of a proper intersection on a smooth complex variety, Serre's
multiplicity is the length of the scheme-theoretic intersection: the `Tor_0` term of
`a3i_torLength_zero`, all higher terms vanishing by `a3i_torLength_succ_eq_zero`.
Source: Fulton, *Intersection Theory*, second edition, Propositions 7.1 and 8.2 (the Cohen–Macaulay case) and §20.4;
Serre, *Algèbre locale, multiplicités*, Chapitre V. -/
theorem a3i_serreMult_eq_intersectionLength (X : Over (Spec ↧ℂ)) [IsIntegral X.left]
    [Smooth X.hom] (u v : X.left) (hp : a3i_MeetProperly X.left u v)
    (y : (ccm3_primeIdeal X.left u ⊔ ccm3_primeIdeal X.left v).subscheme)
    (hy : closure ({y} : Set (ccm3_primeIdeal X.left u ⊔ ccm3_primeIdeal X.left v).subscheme) ∈
      irreducibleComponents (ccm3_primeIdeal X.left u ⊔ ccm3_primeIdeal X.left v).subscheme)
    (hu : a3i_IsCMQuotient (a3i_stalkIdeal X.left
      ((ccm3_primeIdeal X.left u ⊔ ccm3_primeIdeal X.left v).subschemeι y) u))
    (hv : a3i_IsCMQuotient (a3i_stalkIdeal X.left
      ((ccm3_primeIdeal X.left u ⊔ ccm3_primeIdeal X.left v).subschemeι y) v)) :
    a3i_serreMult X.left ((ccm3_primeIdeal X.left u ⊔ ccm3_primeIdeal X.left v).subschemeι y)
        u v =
      ((ccm11_intersectionLength X.left (ccm3_primeIdeal X.left u)
        (ccm3_primeIdeal X.left v) y).toNat : ℤ) :=
  a3i_serreMult_eq_intersectionLength_aux X u v hp y hy hu hv

/-- In the Cohen–Macaulay case the multiplicity is positive. -/
example (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom] (u v : X.left)
    (hp : a3i_MeetProperly X.left u v)
    (y : (ccm3_primeIdeal X.left u ⊔ ccm3_primeIdeal X.left v).subscheme)
    (hy : closure ({y} : Set (ccm3_primeIdeal X.left u ⊔ ccm3_primeIdeal X.left v).subscheme) ∈
      irreducibleComponents (ccm3_primeIdeal X.left u ⊔ ccm3_primeIdeal X.left v).subscheme)
    (hu : a3i_IsCMQuotient (a3i_stalkIdeal X.left
      ((ccm3_primeIdeal X.left u ⊔ ccm3_primeIdeal X.left v).subschemeι y) u))
    (hv : a3i_IsCMQuotient (a3i_stalkIdeal X.left
      ((ccm3_primeIdeal X.left u ⊔ ccm3_primeIdeal X.left v).subschemeι y) v)) :
    0 < a3i_serreMult X.left
      ((ccm3_primeIdeal X.left u ⊔ ccm3_primeIdeal X.left v).subschemeι y) u v := by
  have := LocallyOfFiniteType.isLocallyNoetherian X.hom
  rw [a3i_serreMult_eq_intersectionLength X u v hp y hy hu hv]
  obtain ⟨h0, htop⟩ := ccm11_intersectionLength_finite_pos X.left _ _ y hy
  have : (ccm11_intersectionLength X.left (ccm3_primeIdeal X.left u)
      (ccm3_primeIdeal X.left v) y).toNat ≠ 0 := by
    rw [Ne, ENat.toNat_eq_zero, not_or]
    exact ⟨h0.ne', htop.ne⟩
  omega

/-- A component of length one of a proper intersection on a smooth complex variety has
Cohen–Macaulay quotients: `𝔭_u + 𝔭_v` is the maximal ideal of the regular local ring
`𝒪_{X,z}`, and with `dim 𝒪/𝔭_u + dim 𝒪/𝔭_v = dim 𝒪` both quotients are regular.
Source: Fulton, *Intersection Theory*, second edition, Proposition 8.2 (the multiplicity-one case);
Matsumura, *Commutative Ring Theory*, §14 and §17 (regular local rings are Cohen–Macaulay). -/
theorem a3i_isCMQuotient_of_intersectionLength_eq_one (X : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] (u v : X.left) (hp : a3i_MeetProperly X.left u v)
    (y : (ccm3_primeIdeal X.left u ⊔ ccm3_primeIdeal X.left v).subscheme)
    (hy : closure ({y} : Set (ccm3_primeIdeal X.left u ⊔ ccm3_primeIdeal X.left v).subscheme) ∈
      irreducibleComponents (ccm3_primeIdeal X.left u ⊔ ccm3_primeIdeal X.left v).subscheme)
    (h1 : ccm11_intersectionLength X.left (ccm3_primeIdeal X.left u)
      (ccm3_primeIdeal X.left v) y = 1) :
    a3i_IsCMQuotient (a3i_stalkIdeal X.left
        ((ccm3_primeIdeal X.left u ⊔ ccm3_primeIdeal X.left v).subschemeι y) u) ∧
      a3i_IsCMQuotient (a3i_stalkIdeal X.left
        ((ccm3_primeIdeal X.left u ⊔ ccm3_primeIdeal X.left v).subschemeι y) v) :=
  a3i_isCMQuotient_of_intersectionLength_eq_one_aux X u v hp y hy h1

/-- With `a3i_serreMult_eq_intersectionLength`, a length-one component has multiplicity one. -/
example (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom] (u v : X.left)
    (hp : a3i_MeetProperly X.left u v)
    (y : (ccm3_primeIdeal X.left u ⊔ ccm3_primeIdeal X.left v).subscheme)
    (hy : closure ({y} : Set (ccm3_primeIdeal X.left u ⊔ ccm3_primeIdeal X.left v).subscheme) ∈
      irreducibleComponents (ccm3_primeIdeal X.left u ⊔ ccm3_primeIdeal X.left v).subscheme)
    (h1 : ccm11_intersectionLength X.left (ccm3_primeIdeal X.left u)
      (ccm3_primeIdeal X.left v) y = 1) :
    a3i_serreMult X.left
      ((ccm3_primeIdeal X.left u ⊔ ccm3_primeIdeal X.left v).subschemeι y) u v = 1 := by
  obtain ⟨hu, hv⟩ := a3i_isCMQuotient_of_intersectionLength_eq_one X u v hp y hy h1
  rw [a3i_serreMult_eq_intersectionLength X u v hp y hy hu hv, h1]
  rfl

/-- Agreement with the transverse case: at a component of length one of a proper intersection
on a smooth complex variety, Serre's multiplicity is one.
Source: Fulton, *Intersection Theory*, second edition, Proposition 8.2 (the multiplicity-one case);
Serre, *Algèbre locale, multiplicités*, Chapitre V. -/
theorem a3i_serreMult_eq_one (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom]
    (u v : X.left) (hp : a3i_MeetProperly X.left u v)
    (y : (ccm3_primeIdeal X.left u ⊔ ccm3_primeIdeal X.left v).subscheme)
    (hy : closure ({y} : Set (ccm3_primeIdeal X.left u ⊔ ccm3_primeIdeal X.left v).subscheme) ∈
      irreducibleComponents (ccm3_primeIdeal X.left u ⊔ ccm3_primeIdeal X.left v).subscheme)
    (h1 : ccm11_intersectionLength X.left (ccm3_primeIdeal X.left u)
      (ccm3_primeIdeal X.left v) y = 1) :
    a3i_serreMult X.left ((ccm3_primeIdeal X.left u ⊔ ccm3_primeIdeal X.left v).subschemeι y)
      u v = 1 :=
  a3i_serreMult_eq_one_aux X u v hp y hy h1

/-- Kleiman's general translates: at a component of `closure {x} ∩ t⁻¹ closure {y}` off both
singular loci, with `t` in the transverse locus, Serre's multiplicity is one, through
`hc9k_transverse_generic_length_one`; properness is the first condition of the locus. -/
example (X : Over (Spec ↧ℂ)) [GrpObj X] [IsCommMonObj X] [IsIntegral X.left]
    [Smooth X.hom] [IsProjective X.hom] (x y : X.left) (t : ComplexPoint X)
    (ht : t ∈ hc9k_transverseLocus X x y)
    (w : (ccm3_primeIdeal X.left x ⊔
      ccm3_primeIdeal X.left (hc9k_translatePoint X t y)).subscheme)
    (hw : closure ({w} : Set (ccm3_primeIdeal X.left x ⊔
      ccm3_primeIdeal X.left (hc9k_translatePoint X t y)).subscheme) ∈
        irreducibleComponents (ccm3_primeIdeal X.left x ⊔
          ccm3_primeIdeal X.left (hc9k_translatePoint X t y)).subscheme)
    (hx : (ccm3_primeIdeal X.left x ⊔
      ccm3_primeIdeal X.left (hc9k_translatePoint X t y)).subschemeι w ∉
        (cycleComponentSingularAmbientClosedFiltration X x 0 : Set X.left))
    (hy : (ccm3_primeIdeal X.left x ⊔
      ccm3_primeIdeal X.left (hc9k_translatePoint X t y)).subschemeι w ∉
        (cycleComponentSingularAmbientClosedFiltration X (hc9k_translatePoint X t y) 0 :
          Set X.left)) :
    a3i_serreMult X.left ((ccm3_primeIdeal X.left x ⊔
      ccm3_primeIdeal X.left (hc9k_translatePoint X t y)).subschemeι w) x
        (hc9k_translatePoint X t y) = 1 :=
  a3i_serreMult_eq_one X x (hc9k_translatePoint X t y)
    (fun w' hw' => by rw [hc9k_translate_coheight]; exact ht.1 w' hw') w hw
    (hc9k_transverse_generic_length_one X x y t ht w hw hx hy)

/-! ## The intersection cycle -/

/-- The prime intersection cycle is symmetric: the index sets agree by `sup_comm`, and the
multiplicities by `a3i_serreMult_symm`.
Source: Fulton, *Intersection Theory*, second edition, Proposition 8.1.1 (commutativity) and
§20.4; Serre, *Algèbre locale, multiplicités*, Chapitre V. -/
theorem a3i_intersectPrime_symm (X : Scheme.{u}) (u v : X) :
    a3i_intersectPrime X u v = a3i_intersectPrime X v u :=
  a3i_intersectPrime_symm_aux X u v

example (X : Scheme.{u}) (u v : X) :
    a3i_intersectPrime X u v - a3i_intersectPrime X v u = 0 := by
  rw [a3i_intersectPrime_symm, sub_self]

/-- The intersection of cycles is symmetric, on a Noetherian scheme (where cycles have finite
support).
Source: Fulton, *Intersection Theory*, second edition, Proposition 8.1.1 (commutativity);
Serre, *Algèbre locale, multiplicités*, Chapitre V. -/
theorem a3i_intersect_symm (X : Scheme.{u}) [IsNoetherian X] (c d : AlgebraicCycle X ℚ) :
    a3i_intersect X c d = a3i_intersect X d c :=
  a3i_intersect_symm_aux X c d

/-- The intersection of cycles is additive in the first variable, on a Noetherian scheme.
Source: Fulton, *Intersection Theory*, second edition, §8.1 (bilinearity);
Serre, *Algèbre locale, multiplicités*, Chapitre V. -/
theorem a3i_intersect_add_left (X : Scheme.{u}) [IsNoetherian X] (c c' d : AlgebraicCycle X ℚ) :
    a3i_intersect X (c + c') d = a3i_intersect X c d + a3i_intersect X c' d :=
  a3i_intersect_add_left_aux X c c' d

example (X : Scheme.{u}) [IsNoetherian X] (d : AlgebraicCycle X ℚ) :
    a3i_intersect X 0 d = 0 := by
  have h := a3i_intersect_add_left X 0 0 d
  rw [add_zero] at h
  exact (left_eq_add.mp h)

/-- In the Cohen–Macaulay case of a proper intersection on a smooth complex variety, Serre's
prime intersection cycle is `ccm11_intersectionCycle`, the fundamental cycle of the
scheme-theoretic intersection used by A2's `a2_naiveIntersect`.
Source: Fulton, *Intersection Theory*, second edition, Propositions 7.1 and 8.2 (the Cohen–Macaulay case) and §20.4;
`a3i_serreMult_eq_intersectionLength`. -/
theorem a3i_intersectPrime_eq_intersectionCycle (X : Over (Spec ↧ℂ)) [IsIntegral X.left]
    [Smooth X.hom] [QuasiCompact X.hom] (u v : X.left) (hp : a3i_MeetProperly X.left u v)
    (hcm : ∀ y : (ccm3_primeIdeal X.left u ⊔ ccm3_primeIdeal X.left v).subscheme,
      closure ({y} : Set (ccm3_primeIdeal X.left u ⊔ ccm3_primeIdeal X.left v).subscheme) ∈
        irreducibleComponents (ccm3_primeIdeal X.left u ⊔ ccm3_primeIdeal X.left v).subscheme →
      a3i_IsCMQuotient (a3i_stalkIdeal X.left
          ((ccm3_primeIdeal X.left u ⊔ ccm3_primeIdeal X.left v).subschemeι y) u) ∧
        a3i_IsCMQuotient (a3i_stalkIdeal X.left
          ((ccm3_primeIdeal X.left u ⊔ ccm3_primeIdeal X.left v).subschemeι y) v)) :
    a3i_intersectPrime X.left u v =
      ccm11_intersectionCycle X.left (ccm3_primeIdeal X.left u) (ccm3_primeIdeal X.left v) :=
  a3i_intersectPrime_eq_intersectionCycle_aux X u v hp hcm

/-- When every component has length one, the premise holds by
`a3i_isCMQuotient_of_intersectionLength_eq_one`. -/
example (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom] [QuasiCompact X.hom]
    (u v : X.left) (hp : a3i_MeetProperly X.left u v)
    (h1 : ∀ y : (ccm3_primeIdeal X.left u ⊔ ccm3_primeIdeal X.left v).subscheme,
      closure ({y} : Set (ccm3_primeIdeal X.left u ⊔ ccm3_primeIdeal X.left v).subscheme) ∈
        irreducibleComponents (ccm3_primeIdeal X.left u ⊔ ccm3_primeIdeal X.left v).subscheme →
      ccm11_intersectionLength X.left (ccm3_primeIdeal X.left u)
        (ccm3_primeIdeal X.left v) y = 1) :
    a3i_intersectPrime X.left u v =
      ccm11_intersectionCycle X.left (ccm3_primeIdeal X.left u) (ccm3_primeIdeal X.left v) :=
  a3i_intersectPrime_eq_intersectionCycle X u v hp fun y hy =>
    a3i_isCMQuotient_of_intersectionLength_eq_one X u v hp y hy (h1 y hy)

/-- The product of properly meeting cycles of pure codimensions `p` and `q` has pure
codimension `p + q`.
Source: Fulton, *Intersection Theory*, second edition, §7.1 and §8.2 (`V · W` is a cycle of
codimension `codim V + codim W` when the intersection is proper). -/
theorem a3i_intersect_mem_codimCycles (X : Scheme.{u}) [IsNoetherian X] (p q : ℕ)
    (c d : AlgebraicCycle X ℚ) (hc : c ∈ a3i_codimCycles X ℚ p) (hd : d ∈ a3i_codimCycles X ℚ q)
    (hcd : a3i_CyclesMeetProperly X c d) :
    a3i_intersect X c d ∈ a3i_codimCycles X ℚ (p + q) :=
  a3i_intersect_mem_codimCycles_aux X p q c d hc hd hcd

example (X : Scheme.{u}) [IsNoetherian X] (p q : ℕ) (c d : AlgebraicCycle X ℚ)
    (hc : c ∈ a3i_codimCycles X ℚ p) (hd : d ∈ a3i_codimCycles X ℚ q)
    (hcd : a3i_CyclesMeetProperly X c d) (x : X) (hx : a3i_intersect X c d x ≠ 0) :
    Order.coheight x = (p + q : ℕ) :=
  a3i_intersect_mem_codimCycles X p q c d hc hd hcd x hx

/-- A subvariety meets itself properly exactly when it has codimension zero: the
scheme-theoretic self-intersection of `closure {u}` is `closure {u}`, of codimension
`codim u`, not `2 codim u`.
Source: Fulton, *Intersection Theory*, second edition, §7.1 (proper intersection) and §8.2
(self-intersections need the excess or moving construction). -/
theorem a3i_meetProperly_self_iff (X : Over (Spec ↧ℂ)) [LocallyOfFiniteType X.hom]
    [QuasiCompact X.hom] (u : X.left) :
    a3i_MeetProperly X.left u u ↔ Order.coheight u = 0 :=
  a3i_meetProperly_self_iff_aux X u

/-- On the complex point, the point meets itself properly. -/
example (z : ccm16_point.left) : a3i_MeetProperly ccm16_point.left z z := by
  have : Subsingleton ccm16_point.left := inferInstanceAs (Subsingleton (PrimeSpectrum ℂ))
  exact (a3i_meetProperly_self_iff ccm16_point z).2
    (Order.coheight_eq_zero.mpr fun b _ => (Subsingleton.elim b z).le)

/-- The degenerate case is excluded: a prime cycle of positive codimension does not meet itself
properly, so `a3i_intersect` of it with itself is not an intersection product. -/
example (X : Over (Spec ↧ℂ)) [LocallyOfFiniteType X.hom] [QuasiCompact X.hom]
    [DecidableEq X.left] (u : X.left) (hu : Order.coheight u ≠ 0) :
    ¬ a3i_CyclesMeetProperly X.left (Function.locallyFinsuppWithin.single u (1 : ℚ))
      (Function.locallyFinsuppWithin.single u (1 : ℚ)) :=
  fun h => hu ((a3i_meetProperly_self_iff X u).1 (h u u (by simp) (by simp)))

/-- The fundamental cycle is a unit: `[X] · c = c` on an integral Noetherian scheme. At a
component `closure {v}` of `c`, `𝔭_η = 0`, so `Tor_0 = 𝒪_{X,v}/𝔭_v` is the residue field and
the higher `Tor` vanish since `𝒪_{X,v}/0` is free.
Source: Fulton, *Intersection Theory*, second edition, Proposition 8.1.1 and §8.3 (`[X]` is
the unit of `A^* X`); Serre, *Algèbre locale, multiplicités*, Chapitre V. -/
theorem a3i_intersect_fundamental_left (X : Scheme.{u}) [IsIntegral X] [IsNoetherian X]
    (c : AlgebraicCycle X ℚ) :
    a3i_intersect X (a3i_fundamental X) c = c :=
  a3i_intersect_fundamental_left_aux X c

/-- With `a3i_intersect_symm`, it is also a right unit. -/
example (X : Scheme.{u}) [IsIntegral X] [IsNoetherian X] (c : AlgebraicCycle X ℚ) :
    a3i_intersect X c (a3i_fundamental X) = c := by
  rw [a3i_intersect_symm, a3i_intersect_fundamental_left]

/-- On the complex point, `[pt] · [pt] = [pt]`, a nonzero cycle. -/
example : a3i_intersect ccm16_point.left (a3i_fundamental ccm16_point.left)
    (a3i_fundamental ccm16_point.left) = a3i_fundamental ccm16_point.left :=
  a3i_intersect_fundamental_left ccm16_point.left _

/-! ## Moving, independence and the ring structure -/

/-- Chow's moving lemma: on a smooth projective complex variety, every cycle of pure
codimension `p` is rationally equivalent to a cycle of pure codimension `p` meeting a given
cycle properly.
Source: Fulton, *Intersection Theory*, second edition, §11.4 (Chow's moving lemma);
Roberts, "Chow's moving lemma", in *Algebraic Geometry, Oslo 1970*, Wolters-Noordhoff (1972),
pp. 89–96. -/
theorem a3i_moving (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom]
    [IsProjective X.hom] (p : ℕ) (α β : AlgebraicCycle X.left ℚ)
    (hα : α ∈ a3i_codimCycles X.left ℚ p) :
    ∃ α' ∈ a3i_codimCycles X.left ℚ p, α' - α ∈ a3i_ratAll X.left ∧
      a3i_CyclesMeetProperly X.left α' β :=
  a3i_moving_aux X p α β hα

/-- The self-intersection excluded above can be moved: a prime cycle has a rationally
equivalent representative meeting it properly. -/
example (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    [DecidableEq X.left] (u : X.left) (p : ℕ) (hu : Order.coheight u = p) :
    ∃ α' ∈ a3i_codimCycles X.left ℚ p,
      α' - Function.locallyFinsuppWithin.single u (1 : ℚ) ∈ a3i_ratAll X.left ∧
      a3i_CyclesMeetProperly X.left α' (Function.locallyFinsuppWithin.single u (1 : ℚ)) :=
  a3i_moving X p _ _ fun x hx => by
    by_cases h : x = u
    · exact h ▸ hu
    · exact (hx (by simp [Function.locallyFinsuppWithin.single_apply, h])).elim

/-! ## Projection formula and cycle classes -/

end HodgeLean.Adapters
