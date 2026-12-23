module

public import HodgeLean.Foundations.Program.G34Native.Assembly.G34PaperModuliTangent
public import HodgeLean.Foundations.Library.Families.WeilModuliSmallLift
public import HodgeLean.Foundations.Library.Families.ThetaModuliSmoothLifts
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # Consumer applications for the Weil lifting and G34 cotangent comparison -/

public section

open AlgebraicGeometry CategoryTheory HodgeLean.Papers

namespace HodgeLean.Foundations.Program.G34Native.G34PaperHmwc

open G34PaperModuli G34PaperModuliA2W
open HodgeLean.Foundations.Library.Families.WeilModuli
open HodgeLean.Foundations.Library.Families.ThetaModuliSmooth

/-- The Weil-pair lift fills the object-lifting argument of the fine-moduli point lift.
Source: Lan (2021), *Arithmetic compactifications of PEL-type Shimura varieties*, Thm. 2.2.4.13
(checked against source), and `ThetaModuliSmooth.fineModuli_small_lift`. -/
theorem WeilModel.small_lift_typeFit {n : ℕ} {M : OrdinaryModel n}
    (K : WeilModel M) (hn : 3 ≤ n)
    (T' T : Type) [CommRing T'] [IsLocalRing T'] [IsArtinianRing T']
    [CommRing T] [Nontrivial T] [Algebra ℂ T'] [Algebra ℂ T]
    (π : T' →ₐ[ℂ] T) (hπ : Function.Surjective π)
    (hres : Function.Bijective (algebraMap ℂ (IsLocalRing.ResidueField T')))
    (hsmall : RingHom.ker π * IsLocalRing.maximalIdeal T' = ⊥)
    (y : Spec (CommRingCat.of T) ⟶ K.K)
    (hy : y ≫ K.πK = Spec.map (CommRingCat.ofHom (algebraMap ℂ T))) :
    ∃ z : Spec (CommRingCat.of T') ⟶ K.K,
      z ≫ K.πK = Spec.map (CommRingCat.ofHom (algebraMap ℂ T')) ∧
        Spec.map (CommRingCat.ofHom (π : T' →+* T)) ≫ z = y :=
  fineModuli_small_lift
    (P := fun S _ ↦ WeilPair (QuadraticAlgebra ℤ (-3) 0) star 4 8 (g34N + 1) n
      (PolarisedAbelianScheme.ThetaTypeLocally g34Delta) S)
    (fun _ _ _ _ φ u' u ↦ WeilStructure.IsPullback φ u'.2 u.2)
    K.ptK K.fine.pt_surjective K.fine.pt_pullback
    (weilPair_smallLift_of_negative_discriminant (-3) 0 (by decide) (sig := 4) (N := g34N) hn g34Delta)
    T' T π hπ hres hsmall y hy

/-- The graph directions give the cotangent dimension in the regularity criterion at the marked stalk.
Source: G34 v1.5, §2.1 (checked against source), and Mathlib
`IsRegularLocalRing.iff_finrank_cotangentSpace`. -/
theorem WeilModel.paperOrigin_regularLocalRing_iff {n : ℕ} {M : OrdinaryModel n}
    (K : WeilModel M) (D : MarkedFibres n) (hn : 3 ≤ n) :
    let origin : wtr_Domain 4 := ⟨0, wtr_zero_mem 4⟩
    let x₀ : K.K :=
      (weilClassifyingMap K.ptK D.obj D.thetaType D.w origin).left (IsLocalRing.closedPoint ℂ)
    let x : (K.paper D).left := ⟨x₀, mem_connectedComponent⟩
    let R := (K.paper D).left.presheaf.stalk x
    IsRegularLocalRing R ↔ ((4 ^ 2 : ℕ) : WithBot ℕ∞) = ringKrullDim R := by
  intro origin x₀ x R
  let U := paperModuliOpens K.ptK D.obj D.thetaType D.w
  letI : IsOpenImmersion U.ι := inferInstanceAs (IsOpenImmersion U.ι)
  letI : IsFinite K.forget := K.finite
  letI : LocallyOfFinitePresentation M.πM := M.finitePresentation
  letI : LocallyOfFiniteType (U.ι ≫ K.forget ≫ M.πM) := inferInstance
  letI : IsLocallyNoetherian (K.paper D).left :=
    LocallyOfFiniteType.isLocallyNoetherian (U.ι ≫ K.forget ≫ M.πM)
  letI : IsNoetherianRing R := inferInstanceAs (IsNoetherianRing ((K.paper D).left.presheaf.stalk x))
  let k := IsLocalRing.ResidueField R
  obtain ⟨e⟩ := K.paperOrigin_cotangentDual_equiv_matrix D hn
  have hdim : Module.finrank k (IsLocalRing.CotangentSpace R) = (4 : ℕ) ^ 2 := by
    rw [← Subspace.dual_finrank_eq, e.finrank_eq, Module.finrank_matrix, Fintype.card_fin,
      Module.finrank_self, mul_one, pow_two]
  rw [IsRegularLocalRing.iff_finrank_cotangentSpace R, hdim]

#print axioms WeilModel.small_lift_typeFit
#print axioms WeilModel.paperOrigin_regularLocalRing_iff

end HodgeLean.Foundations.Program.G34Native.G34PaperHmwc
