module

public import HodgeLean.Foundations.Library.AlgebraicGeometry.SingularCycles.AffineEvaluation
public import HodgeLean.Foundations.Library.Families.WeilModuliU5
public import HodgeLean.Foundations.Program.SchoenCycleC11Pre
public import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_isClopen_preimage_diagonal_of_formallyUnramified_of_isSeparated

/-! # Rigidity and analytic lifts for a selected affine marking -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NeronModelInfra
open HodgeLean.Foundations.Library.Families.WeilModuli
open HodgeLean.Foundations.Analytic HodgeLean.Foundations.Program

namespace HodgeLean.Foundations.Library.Families.AffineOrderRefinement

/-- The equalizer of two sections of a separated unramified scheme is open and
closed. A common value after pullback to a nonempty test scheme determines the
section on a connected base. For the Hom scheme this is one-fibre rigidity.
Source: FLT at 6e837e75 (2026), Thm. `isClopen_preimage_diagonal_of_formallyUnramified_of_isSeparated`. -/
theorem sections_eq_of_agree_on_nonempty_test {Z S P : Scheme} [ConnectedSpace S]
    [Nonempty P] (p : Z ⟶ S) [IsSeparated p] [LocallyOfFiniteType p] [FormallyUnramified p]
    (s t : S ⟶ Z) (hs : s ≫ p = 𝟙 S) (ht : t ≫ p = 𝟙 S)
    (x : P ⟶ S) (hx : x ≫ s = x ≫ t) : s = t := by
  obtain ⟨hc, h⟩ := isClopen_preimage_diagonal_of_formallyUnramified_of_isSeparated p s t hs ht
  let y : P := Classical.choice inferInstance
  have huniv := hc.eq_univ ⟨x y, (h x).mpr hx (Set.mem_range_self y)⟩
  have hst := (h (𝟙 S)).mp (by rw [huniv]; exact Set.subset_univ _)
  exact (Category.id_comp s).symm.trans (hst.trans (Category.id_comp t))

/-- A finite unramified parameter distinguished by its values on complex points
is a closed subscheme of the parameter recording those values.
Source: Mathlib v4.36.0, `IsClosedImmersion.iff_isFinite_and_mono`;
the complex-point criterion `s2e_c11_finite_unramified_mono_of_point_injective`. -/
theorem isClosedImmersion_of_finite_unramified_point_injective
    (X Y : Over (Spec ↧ℂ)) [LocallyOfFiniteType X.hom] (f : X ⟶ Y)
    [IsFinite f.left] [FormallyUnramified f.left] (hf : Function.Injective (Point.map f)) :
    IsClosedImmersion f.left :=
  (IsClosedImmersion.iff_isFinite_and_mono f.left).mpr
    ⟨inferInstance, s2e_c11_finite_unramified_mono_of_point_injective X Y f hf⟩

/-- On a simply connected open, a point over the centre selects a unique
continuous lift. Its regular evaluations are holomorphic.
Source: SGA 1 (1971), Exposé XII, Thm. 5.1; Mathlib v4.36.0,
`IsCoveringMap.existsUnique_continuousMap_lifts`; `affine_etale_lift_evaluation`. -/
theorem existsUnique_holomorphic_affine_lift {M : Type*} [TopologicalSpace M]
    (S : an_ReducedSpace M) {U : Set M} (hU : IsOpen U)
    [SimplyConnectedSpace U] [LocallyPathConnectedSpace U]
    (X Y : Over (Spec ↧ℂ)) [IsAffine X.left] [IsAffine Y.left]
    [LocallyOfFiniteType X.hom] [LocallyOfFiniteType Y.hom]
    (f : X ⟶ Y) [IsFinite f.left] [Etale f.left]
    (a : C(U, ComplexPoint Y)) (u₀ : U) (x₀ : ComplexPoint X) (hx₀ : Point.map f x₀ = a u₀)
    (ha : ∀ r : Γ(Y.left, ⊤), S.IsHolFun (fun y : U => Point.evaluate ⊤ r (a y))) :
    ∃ b : C(U, ComplexPoint X), b u₀ = x₀ ∧ Point.map f ∘ b = a ∧
      (∀ r : Γ(X.left, ⊤), S.IsHolFun (fun y : U => Point.evaluate ⊤ r (b y))) ∧
      ∀ c : C(U, ComplexPoint X), c u₀ = x₀ → Point.map f ∘ c = a → c = b := by
  have hcover := (s2e_c11_finite_etale_analytic_cover X Y f).1
  obtain ⟨b, hb, hu⟩ := hcover.existsUnique_continuousMap_lifts a u₀ x₀ hx₀
  have he (y : U) : Point.map f (b y) = a y := congrFun hb.2 y
  have hbase (r : Γ(Y.left, ⊤)) :
      S.IsHolFun (fun y : U => Point.evaluate ⊤ r (Point.map f (b y))) := by
    simpa only [he] using ha r
  refine ⟨b, hb.1, hb.2, ?_, fun c hc hca => hu c ⟨hc, hca⟩⟩
  exact AlgebraicGeometry.SingularCycles.affine_etale_lift_evaluation S hU X Y f b b.continuous hbase

/-- The affine representing chart carries a relative action. A fibre action
classified by its evaluation is the pullback of that same action, including its
ordered level via the structured family pullback.
Source: G34 v1.5, §2.1 (universal family with the order action);
FLT at 6e837e75 (2026), Thm. `PolarisedAbelianScheme.QMStructure.exists_finite_represents_of_isUnit_two_of_finiteType`
and the Weil representability fields `surj`, `nat` and `inj`. -/
theorem exists_relative_order_on_affine_representer
    {O R B : Type} [CommRing O] [CommRing R] [CommRing B] (star : O → O)
    {sig g d n : ℕ} (X : PolarisedAbelianScheme g d n R)
    (α : R →+* B) (Y : PolarisedAbelianScheme g d n B)
    (hY : PolarisedAbelianScheme.IsPullback α X Y)
    (pt : ∀ (C : Type) [CommRing C] (a : R →+* C) (Z : PolarisedAbelianScheme g d n C),
      PolarisedAbelianScheme.IsPullback a X Z → WeilStructure O star sig Z →
        SchemeHomOver (Spec.map (CommRingCat.ofHom a)) (Spec.map (CommRingCat.ofHom α)))
    (hpt : WeilStructure.Represents O star sig X (Spec.map (CommRingCat.ofHom α)) pt) :
    ∃ w : WeilStructure O star sig Y,
      (pt B α Y hY w).1 = 𝟙 _ ∧
      ∀ {C : Type} [CommRing C] (a : B →+* C) (Z : PolarisedAbelianScheme g d n C)
        (hZ : PolarisedAbelianScheme.IsPullback (a.comp α) X Z)
        (hbase : PolarisedAbelianScheme.IsPullback a Y Z)
        (v : WeilStructure O star sig Z),
        (pt C (a.comp α) Z hZ v).1 = Spec.map (CommRingCat.ofHom a) →
          WeilStructure.IsPullback a w v := by
  obtain ⟨w, hw⟩ := hpt.surj B α Y hY ⟨𝟙 _, Category.id_comp _⟩
  have hid : (pt B α Y hY w).1 = 𝟙 _ := congrArg Subtype.val hw
  refine ⟨w, hid, ?_⟩
  intro C _ a Z hZ hbase v hv
  obtain ⟨u, hu⟩ := w.exists_isPullback a hbase
  have hupt := hpt.nat B C α (a.comp α) a rfl Y Z hY hZ w u hu
  rw [hid, Category.comp_id] at hupt
  have huv := hpt.inj C (a.comp α) Z hZ u v (Subtype.ext (hupt.trans hv.symm))
  exact huv ▸ hu

#print axioms exists_relative_order_on_affine_representer

/-- A continuous lift to a torsion-label chart whose evaluations factor through
the closed order locus gives the same holomorphic evaluations on the order locus.
Source: SGA 1 (1971), Exposé XII, §1; FLT at 6e837e75 (2026),
Thm. `RelativeGroupLaw.exists_homScheme_represents_hilbertPieces_of_closedImmersionBySections`. -/
theorem holomorphic_evaluation_on_order_locus {M : Type*} [TopologicalSpace M]
    (S : an_ReducedSpace M) {U : Set M} (hU : IsOpen U)
    {R L B : Type} [CommRing R] [CommRing L] [CommRing B]
    [Algebra ℂ R] [Algebra ℂ L] [Algebra ℂ B]
    (p : R →ₐ[ℂ] L) (hp : p.toRingHom.Etale)
    (q : L →ₐ[ℂ] B) (hq : Function.Surjective q)
    (a : U → R →ₐ[ℂ] ℂ) (ha : ∀ r : R, S.IsHolFun (fun x : U => a x r))
    (labels : U → L →ₐ[ℂ] ℂ) (hcont : ∀ l : L, Continuous (fun x : U => labels x l))
    (hlabels : ∀ x : U, (labels x).comp p = a x)
    (b : U → B →ₐ[ℂ] ℂ) (hb : ∀ x : U, (b x).comp q = labels x)
    (r : B) : S.IsHolFun (fun x : U => b x r) := by
  letI : Algebra R L := p.toRingHom.toAlgebra
  letI : IsScalarTower ℂ R L := IsScalarTower.of_algebraMap_eq (fun c => (p.commutes c).symm)
  letI : Algebra.Etale R L := RingHom.etale_algebraMap.mp hp
  obtain ⟨l, rfl⟩ := hq r
  have he (x : U) : b x (q l) = labels x l := DFunLike.congr_fun (hb x) l
  have heval (r' : R) : S.IsHolFun (fun x : U => labels x (algebraMap R L r')) := by
    have he' (x : U) : labels x (algebraMap R L r') = a x r' := DFunLike.congr_fun (hlabels x) r'
    simpa only [he'] using ha r'
  simpa only [he] using
    (AlgebraicGeometry.SingularCycles.etale_holomorphic_evaluation S hU labels hcont heval l)

#print axioms holomorphic_evaluation_on_order_locus

#print axioms sections_eq_of_agree_on_nonempty_test
#print axioms isClosedImmersion_of_finite_unramified_point_injective
#print axioms existsUnique_holomorphic_affine_lift

end HodgeLean.Foundations.Library.Families.AffineOrderRefinement
