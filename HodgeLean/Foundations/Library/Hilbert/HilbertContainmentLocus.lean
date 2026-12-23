module

public import HodgeLean.Foundations.Library.Hilbert.HilbertContainmentLocusProofs

/-! # The containment locus of a flat projective family (H-hilb unit U9)

Implication from flatness of an embedded family `Z ⊂ A ×_S H` over a locally Noetherian `H`, with
`A → S` projective, to a closed subscheme of `H` that represents scheme-theoretic containment of
the pulled-back family in a fixed closed `X ⊂ A`, for every test scheme `T → H`, reduced or not.
Containment is factorization of the pulled-back family `Z_T → A` through `X → A`. The dual-number
case is tested in `HilbertContainmentLocusChecks`. The existence statements depend on the open G2 input.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace HodgeLean.Foundations.Library.Hilbert

/-- Affine-local form of `flatFamilyIdealVanishingLocus_exists`: over an affine open `U` of the
locally Noetherian base `H`, there is an ideal `I` of `Γ(H, U)` such that a test map `t : T ⟶ H`
with image in `U` kills `I` exactly when `K` pulls back to the zero ideal on the pulled-back family
`Z_T`. The global statement follows by gluing
(`HilbertContainmentLocusProofs.idealSheafData_of_affineLocal`). Source: Grothendieck, EGA III₂,
Publ. Math. IHÉS 17 (1963), §7.7 (representability of the vanishing of a morphism into a flat sheaf
on a proper family, over a Noetherian affine base) (citation not checked against the text); Nitsure,
Construction of Hilbert and Quot Schemes, arXiv:math/0504590v1, §5 (citation not checked against the
text). -/
theorem flatFamilyIdealVanishingLocus_affine {S A H : Scheme.{0}} (p : A ⟶ S)
    [IsProjective p] (h : H ⟶ S) [IsLocallyNoetherian H]
    (Z : (pullback p h).IdealSheafData) (hflat : Flat (Z.subschemeι ≫ pullback.snd p h))
    (K : Z.subscheme.IdealSheafData) (U : H.affineOpens) :
    ∃ I : Ideal Γ(H, U), ∀ (T : Scheme.{0}) (t : T ⟶ H), t ⁻¹ᵁ U.1 = ⊤ →
      (I ≤ RingHom.ker (t.app U.1).hom ↔
        K.comap (pullback.fst (Z.subschemeι ≫ pullback.snd p h) t) = ⊥) :=
  HilbertContainmentLocusProofs.flatFamilyIdealVanishingLocus_affine_aux p h Z hflat K U

/-- For a flat family `Z` in the projective ambient `A ×_S H` over a locally Noetherian `H` and an
ideal `K` on `Z`, there is a closed subscheme of `H` through which `t : T ⟶ H` factors exactly when
`K` pulls back to the zero ideal on the pulled-back family `Z_T`, for every scheme `T`. This is the
vanishing locus of `K → O_Z`, a map into a sheaf that is flat and finitely presented over `H` on a
proper family; `hilbertContainmentLocus_exists` is its case `K = I_X · O_Z`. Source: Grothendieck,
EGA III₂, Publ. Math. IHÉS 17 (1963), §7.7 (representability of the vanishing of a morphism into a
flat sheaf on a proper family) (citation not checked against the text); Nitsure, Construction of
Hilbert and Quot Schemes, arXiv:math/0504590v1, §5 (citation not checked against the text). -/
theorem flatFamilyIdealVanishingLocus_exists {S A H : Scheme.{0}} (p : A ⟶ S)
    [IsProjective p] (h : H ⟶ S) [IsLocallyNoetherian H]
    (Z : (pullback p h).IdealSheafData) (hflat : Flat (Z.subschemeι ≫ pullback.snd p h))
    (K : Z.subscheme.IdealSheafData) :
    ∃ L : H.IdealSheafData, ∀ (T : Scheme.{0}) (t : T ⟶ H),
      (∃ v : T ⟶ L.subscheme, v ≫ L.subschemeι = t) ↔
        K.comap (pullback.fst (Z.subschemeι ≫ pullback.snd p h) t) = ⊥ :=
  HilbertContainmentLocusProofs.flatFamilyIdealVanishingLocus_exists_aux p h Z hflat K

/-- For a flat family `Z` in the projective ambient `A ×_S H` over a locally Noetherian `H` and a
closed subscheme `X ⊂ A`, there is a closed subscheme of `H` through which `t : T ⟶ H` factors
exactly when the pulled-back family `Z_T → A` factors through `X`, for every scheme `T`. Source:
Nitsure, Construction of Hilbert and Quot Schemes, arXiv:math/0504590 (v1), §5 (the closed subscheme
of the Hilbert scheme cut out by a closed subscheme of the ambient, used in the proof of Theorem
5.1) (citation not checked against the text); Grothendieck, FGA, Sém. Bourbaki 221 (1961), §3
(citation not checked against the text). -/
theorem hilbertContainmentLocus_exists {S A X H : Scheme.{0}} (p : A ⟶ S) [IsProjective p]
    (i : X ⟶ A) [IsClosedImmersion i] (h : H ⟶ S) [IsLocallyNoetherian H]
    (Z : (pullback p h).IdealSheafData) (hflat : Flat (Z.subschemeι ≫ pullback.snd p h)) :
    ∃ L : H.IdealSheafData, ∀ (T : Scheme.{0}) (t : T ⟶ H),
      (∃ v : T ⟶ L.subscheme, v ≫ L.subschemeι = t) ↔
        ∃ c : pullback (Z.subschemeι ≫ pullback.snd p h) t ⟶ X,
          c ≫ i = pullback.fst (Z.subschemeι ≫ pullback.snd p h) t ≫ Z.subschemeι ≫
            pullback.fst p h :=
  HilbertContainmentLocusProofs.hilbertContainmentLocus_exists_aux p i h Z hflat

/-- The containment locus: the closed subscheme of `H` given by `hilbertContainmentLocus_exists`. It is
characterised by `hilbertContainmentLocus_factor_iff`; a closed subscheme is determined by the test maps
that factor through it, so the choice is unique. Source: Nitsure, Construction of Hilbert and Quot
Schemes, arXiv:math/0504590 (v1), §5 (citation not checked against the text). -/
def hilbertContainmentLocus {S A X H : Scheme.{0}} (p : A ⟶ S) [IsProjective p]
    (i : X ⟶ A) [IsClosedImmersion i] (h : H ⟶ S) [IsLocallyNoetherian H]
    (Z : (pullback p h).IdealSheafData) (hflat : Flat (Z.subschemeι ≫ pullback.snd p h)) :
    H.IdealSheafData :=
  Classical.choose (hilbertContainmentLocus_exists p i h Z hflat)

/-- A test map factors through the containment locus exactly when the pulled-back family lies in `X`
scheme-theoretically. Source: Nitsure, Construction of Hilbert and Quot Schemes, arXiv:math/0504590
(v1), §5 (citation not checked against the text). -/
theorem hilbertContainmentLocus_factor_iff {S A X H : Scheme.{0}} (p : A ⟶ S) [IsProjective p]
    (i : X ⟶ A) [IsClosedImmersion i] (h : H ⟶ S) [IsLocallyNoetherian H]
    (Z : (pullback p h).IdealSheafData) (hflat : Flat (Z.subschemeι ≫ pullback.snd p h))
    {T : Scheme.{0}} (t : T ⟶ H) :
    (∃ v : T ⟶ (hilbertContainmentLocus p i h Z hflat).subscheme,
        v ≫ (hilbertContainmentLocus p i h Z hflat).subschemeι = t) ↔
      ∃ c : pullback (Z.subschemeι ≫ pullback.snd p h) t ⟶ X,
        c ≫ i = pullback.fst (Z.subschemeι ≫ pullback.snd p h) t ≫ Z.subschemeι ≫
          pullback.fst p h :=
  Classical.choose_spec (hilbertContainmentLocus_exists p i h Z hflat) T t

/-- The containment locus is unique: any closed subscheme of `H` with the same test-map
characterisation equals `hilbertContainmentLocus`.
Source: Mathlib, `AlgebraicGeometry.Scheme.IdealSheafData.ker_subschemeι` and
`AlgebraicGeometry.Scheme.Hom.le_ker_comp`. -/
theorem hilbertContainmentLocus_unique {S A X H : Scheme.{0}} (p : A ⟶ S) [IsProjective p]
    (i : X ⟶ A) [IsClosedImmersion i] (h : H ⟶ S) [IsLocallyNoetherian H]
    (Z : (pullback p h).IdealSheafData) (hflat : Flat (Z.subschemeι ≫ pullback.snd p h))
    (L : H.IdealSheafData)
    (hL : ∀ (T : Scheme.{0}) (t : T ⟶ H),
      (∃ v : T ⟶ L.subscheme, v ≫ L.subschemeι = t) ↔
        ∃ c : pullback (Z.subschemeι ≫ pullback.snd p h) t ⟶ X,
          c ≫ i = pullback.fst (Z.subschemeι ≫ pullback.snd p h) t ≫ Z.subschemeι ≫
            pullback.fst p h) :
    L = hilbertContainmentLocus p i h Z hflat := by
  have key : ∀ (T : Scheme.{0}) (t : T ⟶ H),
      (∃ v : T ⟶ L.subscheme, v ≫ L.subschemeι = t) ↔
        ∃ v : T ⟶ (hilbertContainmentLocus p i h Z hflat).subscheme,
          v ≫ (hilbertContainmentLocus p i h Z hflat).subschemeι = t :=
    fun T t => (hL T t).trans (hilbertContainmentLocus_factor_iff p i h Z hflat t).symm
  apply le_antisymm
  · obtain ⟨v, hv⟩ := (key _ (hilbertContainmentLocus p i h Z hflat).subschemeι).mpr
      ⟨𝟙 _, Category.id_comp _⟩
    simpa only [hv, Scheme.IdealSheafData.ker_subschemeι] using v.le_ker_comp L.subschemeι
  · obtain ⟨v, hv⟩ := (key _ L.subschemeι).mp ⟨𝟙 _, Category.id_comp _⟩
    simpa only [hv, Scheme.IdealSheafData.ker_subschemeι] using
      v.le_ker_comp (hilbertContainmentLocus p i h Z hflat).subschemeι

/- The inclusion of the locus itself carries a family contained in `X`. -/
example {S A X H : Scheme.{0}} (p : A ⟶ S) [IsProjective p]
    (i : X ⟶ A) [IsClosedImmersion i] (h : H ⟶ S) [IsLocallyNoetherian H]
    (Z : (pullback p h).IdealSheafData) (hflat : Flat (Z.subschemeι ≫ pullback.snd p h)) :
    let L := hilbertContainmentLocus p i h Z hflat
    ∃ c : pullback (Z.subschemeι ≫ pullback.snd p h) L.subschemeι ⟶ X,
      c ≫ i = pullback.fst (Z.subschemeι ≫ pullback.snd p h) L.subschemeι ≫ Z.subschemeι ≫
        pullback.fst p h :=
  (hilbertContainmentLocus_factor_iff p i h Z hflat _).mp ⟨𝟙 _, Category.id_comp _⟩

#print axioms flatFamilyIdealVanishingLocus_affine
#print axioms flatFamilyIdealVanishingLocus_exists
#print axioms hilbertContainmentLocus_exists
#print axioms hilbertContainmentLocus
#print axioms hilbertContainmentLocus_factor_iff
#print axioms hilbertContainmentLocus_unique

end HodgeLean.Foundations.Library.Hilbert
