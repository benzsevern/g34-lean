module

public import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Noetherian
public import HodgeConjecture.Definitions.AlgebraicGeometry.ProjectiveSpace
public import HodgeLean.Foundations.Library.Hilbert.HilbertVanishingTwist
public import HodgeLean.Foundations.Library.Hilbert.HilbertContainmentLocusFactor

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace HodgeLean.Foundations.Library.Hilbert.HilbertContainmentLocusProofs

/-- Proofs for `flatFamilyIdealVanishingLocus_affine`: over an affine open `U` of the
locally Noetherian base `H`, the vanishing of the pullback of `K` along test maps into `U` is cut
out by an ideal of `Γ(H, U)`. The body takes the high-twist datum of sub-statement 3
(`highTwistVanishingDatum_exists_aux`) and applies the reduction of sub-statement 2
(`affineVanishingIdeal_of_highTwistDatum`), which uses the coefficient ideal of sub-statement 1. -/
theorem flatFamilyIdealVanishingLocus_affine_aux {S A H : Scheme.{0}} (p : A ⟶ S)
    [IsProjective p] (h : H ⟶ S) [IsLocallyNoetherian H]
    (Z : (pullback p h).IdealSheafData) (hflat : Flat (Z.subschemeι ≫ pullback.snd p h))
    (K : Z.subscheme.IdealSheafData) (U : H.affineOpens) :
    ∃ I : Ideal Γ(H, U), ∀ (T : Scheme.{0}) (t : T ⟶ H), t ⁻¹ᵁ U.1 = ⊤ →
      (I ≤ RingHom.ker (t.app U.1).hom ↔
        K.comap (pullback.fst (Z.subschemeι ≫ pullback.snd p h) t) = ⊥) := by
  obtain ⟨D⟩ :=
    HilbertVanishingTwistProofs.highTwistVanishingDatum_exists_aux p h Z hflat K U
  exact affineVanishingIdeal_of_highTwistDatum D

/-- Proofs for `flatFamilyIdealVanishingLocus_exists`: for a flat family `Z` in the
projective ambient `A ×_S H` over a locally Noetherian `H` and an ideal `K` on `Z`, there is a
closed subscheme of `H` through which a test map `t : T ⟶ H` factors exactly when `K` pulls back
to the zero ideal on the pulled-back family `Z_T`. The body glues the affine-local ideals of
`flatFamilyIdealVanishingLocus_affine_aux` with `idealSheafData_of_affineLocal`. -/
theorem flatFamilyIdealVanishingLocus_exists_aux {S A H : Scheme.{0}} (p : A ⟶ S)
    [IsProjective p] (h : H ⟶ S) [IsLocallyNoetherian H]
    (Z : (pullback p h).IdealSheafData) (hflat : Flat (Z.subschemeι ≫ pullback.snd p h))
    (K : Z.subscheme.IdealSheafData) :
    ∃ L : H.IdealSheafData, ∀ (T : Scheme.{0}) (t : T ⟶ H),
      (∃ v : T ⟶ L.subscheme, v ≫ L.subschemeι = t) ↔
        K.comap (pullback.fst (Z.subschemeι ≫ pullback.snd p h) t) = ⊥ := by
  refine idealSheafData_of_affineLocal
    (fun T t => K.comap (pullback.fst (Z.subschemeι ≫ pullback.snd p h) t) = ⊥) ?_ ?_
    (flatFamilyIdealVanishingLocus_affine_aux p h Z hflat K)
  · intro T t W hQ
    refine (comap_fst_restrict_iff _ K t W).mpr ?_
    rw [hQ]
    exact Scheme.IdealSheafData.comap_bot _
  · intro T t hcov
    choose W hxW hQW using hcov
    refine eq_bot_of_comap_openImmersions _ (fun x : T => pullback
        (pullback.snd (Z.subschemeι ≫ pullback.snd p h) t) (W x).ι)
      (fun x => pullback.fst (pullback.snd (Z.subschemeι ≫ pullback.snd p h) t) (W x).ι)
      ?_ (fun x => (comap_fst_restrict_iff _ K t (W x)).mp (hQW x))
    intro y
    refine ⟨pullback.snd (Z.subschemeι ≫ pullback.snd p h) t y, ?_⟩
    rw [IsOpenImmersion.range_pullbackFst, Scheme.Opens.opensRange_ι]
    exact hxW _

/-- Proofs for `hilbertContainmentLocus_exists`: a flat family `Z` in the projective
ambient `A ×_S H` over a locally Noetherian `H`, and a closed `X ⊂ A`, have a closed subscheme of
`H` through which a test map factors exactly when the pulled-back family lies in `X`
scheme-theoretically. The body applies `flatFamilyIdealVanishingLocus_exists_aux` to the
pullback of the ideal of `X` to `Z`. -/
theorem hilbertContainmentLocus_exists_aux {S A X H : Scheme.{0}} (p : A ⟶ S) [IsProjective p]
    (i : X ⟶ A) [IsClosedImmersion i] (h : H ⟶ S) [IsLocallyNoetherian H]
    (Z : (pullback p h).IdealSheafData) (hflat : Flat (Z.subschemeι ≫ pullback.snd p h)) :
    ∃ L : H.IdealSheafData, ∀ (T : Scheme.{0}) (t : T ⟶ H),
      (∃ v : T ⟶ L.subscheme, v ≫ L.subschemeι = t) ↔
        ∃ c : pullback (Z.subschemeι ≫ pullback.snd p h) t ⟶ X,
          c ≫ i = pullback.fst (Z.subschemeι ≫ pullback.snd p h) t ≫ Z.subschemeι ≫
            pullback.fst p h := by
  have hex := flatFamilyIdealVanishingLocus_exists_aux p h Z hflat
    (i.ker.comap (Z.subschemeι ≫ pullback.fst p h))
  obtain ⟨L, hL⟩ := hex
  refine ⟨L, fun T t => (hL T t).trans ?_⟩
  rw [factor_iff_comap_ker_eq_bot i,
    Scheme.IdealSheafData.comap_comp i.ker (pullback.fst (Z.subschemeι ≫ pullback.snd p h) t)
      (Z.subschemeι ≫ pullback.fst p h)]

#print axioms flatFamilyIdealVanishingLocus_affine_aux
#print axioms flatFamilyIdealVanishingLocus_exists_aux
#print axioms hilbertContainmentLocus_exists_aux

end HodgeLean.Foundations.Library.Hilbert.HilbertContainmentLocusProofs
