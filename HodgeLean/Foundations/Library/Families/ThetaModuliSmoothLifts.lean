module

public import HodgeLean.Foundations.Library.Families.ThetaModuliSmoothDefs
public import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_PolarisedAbelianScheme_thetaTypeLocally_of_isPullback
public import Mathlib.RingTheory.RootsOfUnity.Complex
public import HodgeLean.Foundations.Library.Families.ComponentOpens
public import HodgeLean.Foundations.Library.Families.SatisfyingUniversalFamilyTransitions
public import HodgeLean.Foundations.Library.Families.ForgetFrameCoverSmoothComp
public import HodgeLean.Ported.FLT.Definitions.Def_AlgebraicGeometry_ThetaAdaptedFrame
public import HodgeLean.Ported.FLT.Definitions.Def_AlgebraicGeometry_PolarisedAbelianSchemeOfType
public import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_PolarisedAbelianScheme_Satisfying_exists_isFineModuli_thetaTypeLocally_quasiProjective
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.RingTheory.Artinian.Ring
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import Mathlib.Topology.JacobsonSpace
public import Mathlib.RingTheory.Smooth.Basic
public import Mathlib.RingTheory.TensorProduct.Basic
public import Mathlib.RingTheory.Derivation.Basic
public import Mathlib.RingTheory.Ideal.Cotangent
public import Mathlib.LinearAlgebra.ExteriorPower.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_Polarisation_H0_eq_bot_and_subsingleton_HSucc_of_inPicZero_of_not_iso_unit

/-! # A2-W, S1: smoothness of the theta-type fine moduli from the targets

PAPER: weil-qsqrt3-v1.5.tex subsec:moduli l.148-150 ("ℳ … is a smooth connected quasi-projective variety").

- `smooth_of_formallySmooth_stalkMap_closedPoints` (S1-L1): LOFP over `ℂ` with formally smooth stalk maps at closed
  points is smooth.
- `fineModuli_small_lift` (S1-G0, generic in the functor `P`) and `satisfying_fineModuli_smooth` (S1-G1).
- `satisfying_hasSmallLifts_thetaType` and `abelianSmallLifts_of_targets` (S1-Z1), `thetaTypeFineModuli_lofp` (S1-F)
  and `thetaTypeFineModuli_smooth_of_targets` (S1-Z2).
- `prod_eq_of_thetaTypeLocally` and `thetaTypeFineModuli_smooth_aux_of_targets` (S1-Z2): the statement of the base's
  open `thetaTypeFineModuli_smooth_aux` from the S1 targets, with the case `∏ δ ≠ N + 1` (then `M` is empty).
- `exists_lineBundle_lift_of_obstructionData` (S1-C3e): with `d_L` onto, some lift carries a lift of the line bundle.
Claimed: implications from the targets of `ThetaModuliSmoothDefs` (passed as hypotheses) to their conclusions. Not
claimed: the targets themselves (statements in `ThetaModuliSmooth.lean`), or smoothness at `∏ δ ≠ N + 1`.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
open scoped TensorProduct

universe u

namespace HodgeLean.Foundations.Library.Families.ThetaModuliSmooth

/-- S1-L1 (= W4-L1, body): a scheme locally of finite presentation over `ℂ` whose stalk maps at closed points are
formally smooth is smooth.
Source: Mathlib `AlgebraicGeometry.Scheme.Hom.smoothLocus_eq_top_iff`, `LocallyOfFiniteType.jacobsonSpace`,
`nonempty_inter_closedPoints`. -/
theorem smooth_of_formallySmooth_stalkMap_closedPoints {X : Scheme.{0}}
    (f : X ⟶ Spec (CommRingCat.of ℂ)) [LocallyOfFinitePresentation f]
    (h : ∀ x : X, IsClosed ({x} : Set X) → (f.stalkMap x).hom.FormallySmooth) :
    Smooth f := by
  have : JacobsonSpace X := LocallyOfFiniteType.jacobsonSpace f
  rw [← Scheme.Hom.smoothLocus_eq_top_iff]
  by_contra hne
  have hZ : ((f.smoothLocus : Set X)ᶜ).Nonempty := by
    rw [Set.nonempty_compl]
    intro htop
    exact hne (TopologicalSpace.Opens.ext (htop.trans TopologicalSpace.Opens.coe_top.symm))
  obtain ⟨x, hxZ, hx⟩ := nonempty_inter_closedPoints hZ
    f.smoothLocus.isOpen.isClosed_compl.isLocallyClosed
  exact hxZ (h x hx)

/-- S1-G0 (body): on any fine moduli `MK` over `ℂ` of a functor `P` (points `ptK`, surjective on points and
compatible with pullback), lifting of objects along small Artinian surjections gives lifting of points. W4-G1 is the
instance `P := WeilPair …`; S1 uses `P := Satisfying …`. `[Nontrivial T]` added to the small-lift binders ([Lan]'s
category `C_Λ`: `T` local Artinian), since at `T = 0` the hypotheses hold vacuously. Source: Sernesi, *Deformations
of Algebraic Schemes* (2006), Prop. 2.2.5(i) (smoothness of a morphism of functors of Artin rings; checked against
source). -/
theorem fineModuli_small_lift {P : ∀ (S : Type) [CommRing S], Type u}
    (IsPb : ∀ (S S' : Type) [CommRing S] [CommRing S'], (S →+* S') → P S → P S' → Prop)
    {MK : Scheme.{0}} {πK : MK ⟶ Spec (CommRingCat.of ℂ)}
    (ptK : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of ℂ)),
      P S → SchemeHomOver s πK)
    (hsurj : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of ℂ))
      (x : SchemeHomOver s πK), ∃ X : P S, ptK S s X = x)
    (hpb : ∀ (S S' : Type) [CommRing S] [CommRing S'] (φ : S →+* S')
      (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of ℂ))
      (s' : Spec (CommRingCat.of S') ⟶ Spec (CommRingCat.of ℂ)),
      Spec.map (CommRingCat.ofHom φ) ≫ s = s' → ∀ (X : P S) (X' : P S'),
      IsPb S S' φ X X' → (ptK S' s' X').1 = Spec.map (CommRingCat.ofHom φ) ≫ (ptK S s X).1)
    (hlift : ∀ (T' T : Type) [CommRing T'] [IsLocalRing T'] [IsArtinianRing T'] [CommRing T]
      [Nontrivial T] [Algebra ℂ T'] [Algebra ℂ T] (π : T' →ₐ[ℂ] T), Function.Surjective π →
      Function.Bijective (algebraMap ℂ (IsLocalRing.ResidueField T')) →
      RingHom.ker π * IsLocalRing.maximalIdeal T' = ⊥ →
      ∀ u : P T, ∃ u' : P T', IsPb T' T (π : T' →+* T) u' u)
    (T' T : Type) [CommRing T'] [IsLocalRing T'] [IsArtinianRing T'] [CommRing T]
    [Nontrivial T] [Algebra ℂ T'] [Algebra ℂ T] (π : T' →ₐ[ℂ] T) (hπ : Function.Surjective π)
    (hres : Function.Bijective (algebraMap ℂ (IsLocalRing.ResidueField T')))
    (hsmall : RingHom.ker π * IsLocalRing.maximalIdeal T' = ⊥)
    (y : Spec (CommRingCat.of T) ⟶ MK)
    (hy : y ≫ πK = Spec.map (CommRingCat.ofHom (algebraMap ℂ T))) :
    ∃ z : Spec (CommRingCat.of T') ⟶ MK,
      z ≫ πK = Spec.map (CommRingCat.ofHom (algebraMap ℂ T')) ∧
        Spec.map (CommRingCat.ofHom (π : T' →+* T)) ≫ z = y := by
  obtain ⟨u, hu⟩ := hsurj T (Spec.map (CommRingCat.ofHom (algebraMap ℂ T))) ⟨y, hy⟩
  obtain ⟨u', hu'⟩ := hlift T' T π hπ hres hsmall u
  have hs : Spec.map (CommRingCat.ofHom (π : T' →+* T)) ≫
      Spec.map (CommRingCat.ofHom (algebraMap ℂ T')) = Spec.map (CommRingCat.ofHom (algebraMap ℂ T)) := by
    rw [← Spec.map_comp]
    congr 1
    ext c
    simp
  have h := hpb T' T (π : T' →+* T) (Spec.map (CommRingCat.ofHom (algebraMap ℂ T')))
    (Spec.map (CommRingCat.ofHom (algebraMap ℂ T))) hs u' u hu'
  refine ⟨(ptK T' (Spec.map (CommRingCat.ofHom (algebraMap ℂ T'))) u').1,
    (ptK T' (Spec.map (CommRingCat.ofHom (algebraMap ℂ T'))) u').2, ?_⟩
  rw [← h, hu]

/-- S1-G1 (body; the Satisfying copy of W4-G1 through S1-G0): a fine moduli of objects satisfying `Q`, locally of
finite presentation over `ℂ`, on which these objects lift along small Artinian surjections, is smooth over `ℂ`. It
passes `[Nontrivial T]` through. Source: Sernesi, *Deformations of Algebraic Schemes* (2006), Prop. 2.2.5(i) and
Thm. C.4 (checked against source); `smooth_of_formallySmooth_stalkMap_closedPoints`, `fineModuli_small_lift`. -/
theorem satisfying_fineModuli_smooth {g d n : ℕ}
    {Q : ∀ (S : Type) [CommRing S], PolarisedAbelianScheme g d n S → Prop}
    {M : Scheme.{0}} {πM : M ⟶ Spec (CommRingCat.of ℂ)}
    {pt : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of ℂ)),
      PolarisedAbelianScheme.Satisfying g d n Q S → SchemeHomOver s πM}
    (hL2 : formallySmooth_stalkMap_of_forall_small_lift_target)
    (hM : PolarisedAbelianScheme.Satisfying.IsFineModuli g d n Q M πM pt) [LocallyOfFinitePresentation πM]
    (hlift : SatisfyingHasSmallLifts g d n Q) :
    Smooth πM :=
  smooth_of_formallySmooth_stalkMap_closedPoints πM fun x hx ↦
    hL2 πM x hx fun T' T _ _ _ _ _ _ _ π hπ hres hsmall y hy _ ↦
      fineModuli_small_lift (P := fun S _ ↦ PolarisedAbelianScheme.Satisfying g d n Q S)
        (fun _ _ _ _ φ X X' ↦ PolarisedAbelianScheme.Satisfying.IsPullback φ X X') pt
        hM.pt_surjective hM.pt_pullback hlift T' T π hπ hres hsmall y hy

/-- S1-D (assembly, body): theta-type objects lift along small Artinian surjections, given the C-chain output.
It passes `[Nontrivial T]` through. Source: Lan, *Arithmetic compactifications of PEL-type Shimura varieties*
(2021), Prop. 2.2.4.4 (checked against source); `SatisfyingUniversalFamily.isLocalPullbackHom_of_isPullback`. -/
theorem satisfying_hasSmallLifts_thetaType {g N n : ℕ} (δ : Fin g → ℕ) [∀ i, NeZero (δ i)]
    (hD1 : thetaTypeLocally_of_small_lift_target)
    (hD2 : polarisedAbelianScheme_lift_of_abelian_lift_target)
    (hGM : AbelianSmallLifts g (N + 1) n) :
    SatisfyingHasSmallLifts g (N + 1) n (PolarisedAbelianScheme.ThetaTypeLocally δ) := by
  intro T' T _ _ _ _ _ _ _ π hπ hres hsmall u
  obtain ⟨Y, fY, gY, hpb, hsm, hpr, polY, hinv, hpol⟩ := hGM T' T π hπ hres hsmall u.val
  obtain ⟨X', hX'⟩ := hD2 T' T π hπ hsmall u.val Y fY gY hpb hsm hpr polY hinv hpol
  obtain ⟨c, hc⟩ := SatisfyingUniversalFamily.isLocalPullbackHom_of_isPullback hX'
  exact ⟨⟨X', hD1 δ T' T π hπ hsmall X' u.val c hc u.prop⟩, hX'⟩

/-- S1-F (body): every theta-type fine moduli over `ℂ` is locally of finite presentation over `ℂ`, from FLT's
existence statement and S1-F's uniqueness target.
Source: FLT port at 6e837e75,
`PolarisedAbelianScheme.Satisfying.exists_isFineModuli_thetaTypeLocally_quasiProjective`; G34 v1.5
(`weil-qsqrt3-v1.5.tex`), §2.2 subsec:moduli l.150 (checked against source). -/
theorem thetaTypeFineModuli_lofp {g N n : ℕ} (hn : 3 ≤ n) (δ : Fin g → ℕ) [∀ i, NeZero (δ i)]
    (hδd : ∏ i, δ i = N + 1) (hF : satisfying_isFineModuli_unique_target)
    {M : Scheme.{0}} {πM : M ⟶ Spec (CommRingCat.of ℂ)}
    {pt : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of ℂ)),
      PolarisedAbelianScheme.Satisfying g (N + 1) n (PolarisedAbelianScheme.ThetaTypeLocally δ) S →
        SchemeHomOver s πM}
    (hM : PolarisedAbelianScheme.Satisfying.IsFineModuli g (N + 1) n
      (PolarisedAbelianScheme.ThetaTypeLocally δ) M πM pt) :
    LocallyOfFinitePresentation πM := by
  obtain ⟨M₀, πM₀, pt₀, hM₀, -, -, hfp, -, -⟩ :=
    PolarisedAbelianScheme.Satisfying.exists_isFineModuli_thetaTypeLocally_quasiProjective g N n δ hδd hn ℂ
      (isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (by omega)))
      (isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero N)))
  obtain ⟨e, he⟩ := hF
    (fun _ _ _ _ φ u u' h hu ↦ PolarisedAbelianScheme.thetaTypeLocally_of_isPullback δ φ u u' h hu) hM hM₀
  rw [← he]
  infer_instance

/-- S1-Z (body): FLT's theta-type fine moduli over `ℂ` is smooth over `ℂ`, from the S1 targets. The proof
`thetaTypeFineModuli_smooth_aux` (`ForgetFrameCoverSmoothProofs.lean:29`) is this at `∏ δ = N + 1`.
Source: G34 v1.5 (`weil-qsqrt3-v1.5.tex`), §2.2 subsec:moduli l.150 (ℳ smooth; checked
against source); Lan, *Arithmetic compactifications of PEL-type Shimura varieties* (2021), Prop. 2.2.4.4 (checked
against source). -/
theorem thetaTypeFineModuli_smooth_of_targets {g N n : ℕ} (hn : 3 ≤ n) (δ : Fin g → ℕ) [∀ i, NeZero (δ i)]
    (hδd : ∏ i, δ i = N + 1)
    (hL2 : formallySmooth_stalkMap_of_forall_small_lift_target)
    (hD1 : thetaTypeLocally_of_small_lift_target)
    (hD2 : polarisedAbelianScheme_lift_of_abelian_lift_target)
    (hGM : AbelianSmallLifts g (N + 1) n)
    (hF : satisfying_isFineModuli_unique_target)
    {M : Scheme.{0}} {πM : M ⟶ Spec (CommRingCat.of ℂ)}
    {pt : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of ℂ)),
      PolarisedAbelianScheme.Satisfying g (N + 1) n (PolarisedAbelianScheme.ThetaTypeLocally δ) S →
        SchemeHomOver s πM}
    (hM : PolarisedAbelianScheme.Satisfying.IsFineModuli g (N + 1) n
      (PolarisedAbelianScheme.ThetaTypeLocally δ) M πM pt) :
    Smooth πM :=
  haveI := thetaTypeFineModuli_lofp hn δ hδd hF hM
  satisfying_fineModuli_smooth hL2 hM (satisfying_hasSmallLifts_thetaType δ hD1 hD2 hGM)

/-- S1-Z2 (body): theta type over a ring with a primitive `(N+1)`-th root of unity forces `∏ δ = N + 1` (the frame
index `e` of the definition is an equivalence of finite types).
Source: FLT port at 6e837e75, definition of `PolarisedAbelianScheme.ThetaTypeLocally` (the frame-index equivalence);
Mathlib `Fintype.card_congr`; G34 v1.5 (`weil-qsqrt3-v1.5.tex`), §2.2 subsec:moduli l.148
(checked against source). -/
theorem prod_eq_of_thetaTypeLocally {g N n : ℕ} (δ : Fin g → ℕ) [∀ i, NeZero (δ i)] {S : Type} [CommRing S]
    (u : PolarisedAbelianScheme g (N + 1) n S) (hu : PolarisedAbelianScheme.ThetaTypeLocally δ S u)
    (ζ : S) (hζ : ζ ^ (N + 1) = 1) (hζu : ∀ j : ℕ, 0 < j → j < N + 1 → IsUnit (1 - ζ ^ j)) :
    ∏ i, δ i = N + 1 := by
  obtain ⟨R', _, _, -, -, X', e, -, -⟩ := hu S ζ hζ hζu
  have h := Fintype.card_congr e
  simp only [Fintype.card_fin, Fintype.card_pi, ZMod.card] at h
  exact h.symm

/-- S1-Z2 (body): the statement `thetaTypeFineModuli_smooth_aux` (`ForgetFrameCoverSmoothProofs.lean:29`, same
binders) from the S1 targets, with the case `∏ δ ≠ N + 1` (then `M` is empty).
Source: G34 v1.5 (`weil-qsqrt3-v1.5.tex`), §2.2 subsec:moduli l.150 (ℳ smooth; checked
against source); `thetaTypeFineModuli_smooth_of_targets`, `prod_eq_of_thetaTypeLocally`. -/
theorem thetaTypeFineModuli_smooth_aux_of_targets {g N n : ℕ} (hn : 3 ≤ n) (δ : Fin g → ℕ) [∀ i, NeZero (δ i)]
    (hL2 : formallySmooth_stalkMap_of_forall_small_lift_target)
    (hD1 : thetaTypeLocally_of_small_lift_target)
    (hD2 : polarisedAbelianScheme_lift_of_abelian_lift_target)
    (hGM : AbelianSmallLifts g (N + 1) n)
    (hF : satisfying_isFineModuli_unique_target)
    {M : Scheme.{0}} {πM : M ⟶ Spec (CommRingCat.of ℂ)}
    {pt : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of ℂ)),
      PolarisedAbelianScheme.Satisfying g (N + 1) n (PolarisedAbelianScheme.ThetaTypeLocally δ) S →
        SchemeHomOver s πM}
    (hM : PolarisedAbelianScheme.Satisfying.IsFineModuli g (N + 1) n
      (PolarisedAbelianScheme.ThetaTypeLocally δ) M πM pt) :
    Smooth πM := by
  by_cases hδd : ∏ i, δ i = N + 1
  · exact thetaTypeFineModuli_smooth_of_targets hn δ hδd hL2 hD1 hD2 hGM hF hM
  · have hempty : IsEmpty M := ⟨fun x ↦ by
      let s : Spec (M.residueField x) ⟶ Spec (CommRingCat.of ℂ) := M.fromSpecResidueField x ≫ πM
      obtain ⟨X, -⟩ := hM.pt_surjective (M.residueField x) s ⟨M.fromSpecResidueField x, rfl⟩
      let φ : ℂ →+* M.residueField x := (Spec.preimage s).hom
      obtain ⟨z, hz⟩ : ∃ z : ℂ, IsPrimitiveRoot z (N + 1) :=
        ⟨_, Complex.isPrimitiveRoot_exp (N + 1) (Nat.succ_ne_zero N)⟩
      refine hδd (prod_eq_of_thetaTypeLocally δ X.val X.prop (φ z) ?_ ?_)
      · exact (map_pow φ z (N + 1)).symm.trans (by rw [hz.pow_eq_one, map_one]; rfl)
      · intro j hj0 hjN
        have h' : IsUnit (φ (1 - z ^ j)) :=
          (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr (hz.pow_ne_one_of_pos_of_lt hj0.ne' hjN).symm)).map φ
        exact (congrArg IsUnit (by rw [map_sub, map_one, map_pow]; rfl : φ (1 - z ^ j) = _)).mp h'⟩
    infer_instance

/-- S1-Z (body): the C-chain output from S1-A1 and S1-A2.
Source: Lan, *Arithmetic compactifications of PEL-type Shimura varieties* (2021), Prop. 2.2.4.4 (checked against
source); `abelianScheme_smallLift_target`, `lineBundle_smallLift_target`. -/
theorem abelianSmallLifts_of_targets {g d n : ℕ} (hA1 : abelianScheme_smallLift_target g d n)
    (hA2 : lineBundle_smallLift_target g d n) : AbelianSmallLifts g d n :=
  fun T' T _ _ _ _ _ _ π hπ hres hsmall X ↦
    hA2 T' T π hπ hres hsmall X (hA1 T' T π hπ hres hsmall X)

/-- S1-C3e (body; the existence half of W4-C3e, [Lan] Cor. 2.2.4.5): with `d_L` onto, some lift carries a lift of the
line bundle.
Source: Lan, *Arithmetic compactifications of PEL-type Shimura varieties* (2021), Cor. 2.2.4.5 (checked against
source) -/
theorem exists_lineBundle_lift_of_obstructionData {g d n : ℕ} {T' : Type} [CommRing T'] {I : Ideal T'}
    {X : PolarisedAbelianScheme g d n (T' ⧸ I)} {𝒰 : X.A.OrderedAffineCover} {D E : OModulePresheaf X.f}
    (O : LineBundleObstructionData I X 𝒰 D E) (hdL : Function.Surjective O.dL) (Z₀ : SmallLift I X.f) :
    ∃ Z : SmallLift I X.f, ∃ polY : Z.Y.Modules, Scheme.Modules.IsInvertible polY ∧
      Nonempty ((Scheme.Modules.pullback Z.gY).obj polY ≅ X.pol) := by
  let := O.torsor
  obtain ⟨m, hm⟩ := hdL (-O.ob (O.cls Z₀))
  obtain ⟨Z, hZ⟩ := O.cls_surjective (m +ᵥ O.cls Z₀)
  exact ⟨Z, (O.ob_eq_zero_iff Z).1 (by rw [hZ, O.ob_vadd, hm, add_neg_cancel])⟩

end HodgeLean.Foundations.Library.Families.ThetaModuliSmooth
