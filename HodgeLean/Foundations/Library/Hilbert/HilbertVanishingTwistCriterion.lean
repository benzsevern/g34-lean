module

public import HodgeLean.Foundations.Library.Hilbert.HilbertVanishingTwistDefs
public import HodgeLean.Foundations.Library.Algebra.BaseChangeCoefficientIdeal

/-! # The vanishing criterion of a high-twist datum (H-hilb U9, sub-statement 2)

`highTwistVanishingDatum_vanish_iff` derives, from the chart, base-change and generation fields of
a high-twist datum (`HighTwistVanishingDatum`), that `K` vanishes along a test map into `U` exactly
when the base change of `J'_m → (R[x]/J)_m` is zero; `affineVanishingIdeal_of_highTwistDatum` turns
this into an ideal of `Γ(H, U)` cutting out that vanishing, the coefficient ideal of
sub-statement 1 (`baseChangeCoefficientIdeal_le_ker_iff`). This module imports no proof, so
checks of these statements stay in a closure with no proof; `HilbertVanishingTwist`
re-exports it.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace HodgeLean.Foundations.Library.Hilbert

/-- A base change `f.baseChange B` is zero exactly when `1 ⊗ f x = 0` for every `x`.
Source: Mathlib, `LinearMap.baseChange_tmul` and `TensorProduct.inductionOn`. -/
theorem HilbertVanishingTwist.baseChange_eq_zero_iff_one_tmul {R B M N : Type*} [CommRing R]
    [CommRing B] [Algebra R B] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (f : M →ₗ[R] N) : f.baseChange B = 0 ↔ ∀ x, (1 : B) ⊗ₜ[R] f x = 0 := by
  constructor
  · intro hf x
    have hx := LinearMap.congr_fun hf ((1 : B) ⊗ₜ[R] x)
    rwa [LinearMap.baseChange_tmul, LinearMap.zero_apply] at hx
  · intro hf
    refine LinearMap.ext fun z => ?_
    induction z using TensorProduct.inductionOn with
    | tmul b x =>
      have hb : b ⊗ₜ[R] f x = b • ((1 : B) ⊗ₜ[R] f x) := by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rw [LinearMap.baseChange_tmul, LinearMap.zero_apply, hb, hf x, smul_zero]
    | add x y hx hy => simp only [map_add, hx, hy, LinearMap.zero_apply, add_zero]

/-- Sub-statement 2 of the U9 split, the vanishing criterion at twist `m`: for a high-twist datum,
`K` pulls back to zero along a test map `t` into `U` exactly when the base change of
`J'_m → (R[x]/J)_m` to `Γ(T, t⁻¹ U)` is zero. It combines generation at twist `m`
(`HighTwistVanishingDatum.generate_iff`) with base change at twist `m`
(`HighTwistVanishingDatum.baseChange_iff`). Source: Grothendieck, EGA III₂, Publ. Math. IHÉS 17
(1963), Thm. 7.7.6 (representability of the vanishing of a morphism into a flat sheaf on a proper
family) (citation not checked against the text); Hartshorne, Algebraic Geometry, GTM 52 (1977), Thm.
II.5.17 (global generation at high twist) (citation not checked against the text). -/
theorem highTwistVanishingDatum_vanish_iff {S A H : Scheme.{0}} {p : A ⟶ S} {h : H ⟶ S}
    {Z : (pullback p h).IdealSheafData} {K : Z.subscheme.IdealSheafData} {U : H.affineOpens}
    (D : HighTwistVanishingDatum p h Z K U) (T : Scheme.{0}) (t : T ⟶ H) (ht : t ⁻¹ᵁ U.1 = ⊤) :
    K.comap (pullback.fst (Z.subschemeι ≫ pullback.snd p h) t) = ⊥ ↔
      letI := (t.app U.1).hom.toAlgebra
      (twistIdealMap Γ(H, U) D.d D.m D.J D.J').baseChange Γ(T, t ⁻¹ᵁ U.1) = 0 := by
  letI := (t.app U.1).hom.toAlgebra
  rw [D.generate_iff T t ht, HilbertVanishingTwist.baseChange_eq_zero_iff_one_tmul]
  constructor
  · intro hK x
    exact (D.baseChange_iff T t ht x.1).mpr fun i => hK i x.1 x.2
  · intro hx i s hs
    exact (D.baseChange_iff T t ht s).mp (hx ⟨s, hs⟩) i

/-- Sub-statement 2 of the U9 split, the ideal: a high-twist datum gives an ideal of `Γ(H, U)` that
a test map `t` into `U` kills exactly when `K` pulls back to the zero ideal on `Z_T`. The ideal is
the coefficient ideal of `J'_m → (R[x]/J)_m` (sub-statement 1,
`baseChangeCoefficientIdeal_le_ker_iff`), and the criterion is `highTwistVanishingDatum_vanish_iff`.
Source: Grothendieck, EGA III₂, Publ. Math. IHÉS 17 (1963), Thm. 7.7.6 and Cor. 7.7.8 (citation not
checked against the text). -/
theorem affineVanishingIdeal_of_highTwistDatum {S A H : Scheme.{0}} {p : A ⟶ S} {h : H ⟶ S}
    {Z : (pullback p h).IdealSheafData} {K : Z.subscheme.IdealSheafData} {U : H.affineOpens}
    (D : HighTwistVanishingDatum p h Z K U) :
    ∃ I : Ideal Γ(H, U), ∀ (T : Scheme.{0}) (t : T ⟶ H), t ⁻¹ᵁ U.1 = ⊤ →
      (I ≤ RingHom.ker (t.app U.1).hom ↔
        K.comap (pullback.fst (Z.subschemeι ≫ pullback.snd p h) t) = ⊥) := by
  have := D.projective
  refine ⟨HodgeLean.Foundations.Library.Algebra.baseChangeCoefficientIdeal
    (twistIdealMap Γ(H, U) D.d D.m D.J D.J'), fun T t ht => ?_⟩
  rw [highTwistVanishingDatum_vanish_iff D T t ht]
  let := (t.app U.1).hom.toAlgebra
  exact HodgeLean.Foundations.Library.Algebra.baseChangeCoefficientIdeal_le_ker_iff _ _

#print axioms highTwistVanishingDatum_vanish_iff
#print axioms affineVanishingIdeal_of_highTwistDatum

end HodgeLean.Foundations.Library.Hilbert
