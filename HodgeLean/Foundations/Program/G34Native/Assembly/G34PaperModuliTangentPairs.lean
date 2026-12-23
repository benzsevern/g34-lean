module

public import HodgeLean.Foundations.Program.G34Native.Assembly.G34PaperModuliTangentSupportDefs
import HodgeLean.Foundations.Library.Families.WeilModuliU5
import HodgeLean.Foundations.Library.Families.SatisfyingUniversalFamilyTransitions
import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_PolarisedAbelianScheme_thetaTypeLocally_of_isPullback

/-! # Pointed Weil pairs and square-zero classifying maps -/

@[expose] public section

open AlgebraicGeometry CategoryTheory NeronModelInfra

namespace HodgeLean.Foundations.Program.G34Native.G34PaperModuliTangentPairs

open HodgeLean.Foundations.Library.Families.WeilModuli
open HodgeLean.Foundations.Library.Families
open G34PaperModuliTangentSupport

local notation "CSpec" => Spec (CommRingCat.of ℂ)

variable {O : Type} [CommRing O] {conj : O → O} {sig g N n : ℕ}
  {δ : Fin g → ℕ} [∀ i, NeZero (δ i)] {Y : Scheme.{0}} {f : Y ⟶ CSpec}

local notation "Theta" => PolarisedAbelianScheme.ThetaTypeLocally (N := N) (n := n) δ
local notation "Pair" => WeilPair O conj sig g (N + 1) n Theta
set_option maxHeartbeats 400000 in
private theorem exists_pair_pullback {S T : Type} [CommRing S] [CommRing T]
    (φ : S →+* T) (v : Pair S) :
    ∃ w : Pair T, WeilStructure.IsPullback φ v.2 w.2 := by
  obtain ⟨X, hX⟩ := PolarisedAbelianScheme.exists_isPullback φ v.1.1
  obtain ⟨w, hw⟩ := WeilStructure.exists_isPullback φ hX v.2
  exact ⟨⟨⟨X, PolarisedAbelianScheme.thetaTypeLocally_of_isPullback δ φ _ X hX v.1.2⟩, w⟩, hw⟩

variable {V W : Type} [AddCommGroup V] [Module ℂ V] [Module ℂᵐᵒᵖ V] [IsCentralScalar ℂ V]
  [AddCommGroup W] [Module ℂ W] [Module ℂᵐᵒᵖ W] [IsCentralScalar ℂ W]

private theorem basePoint_surjective :
    Function.Surjective (SquareZero.basePoint ℂ V) := by
  change Function.Surjective (PrimeSpectrum.comap (TrivSqZeroExt.fstHom ℂ ℂ V).toRingHom)
  rw [← Set.range_eq_univ, range_comap_of_surjective _ _ (fun a ↦
    ⟨TrivSqZeroExt.inl a, rfl⟩)]
  apply Set.eq_univ_of_forall
  intro p a ha
  have hfst : a.fst = 0 := ha
  apply p.isPrime.mem_of_pow_mem 2
  rw [← a.inl_fst_add_inr_snd_eq, hfst, TrivSqZeroExt.inl_zero, zero_add, pow_two,
    TrivSqZeroExt.inr_mul_inr]
  exact p.asIdeal.zero_mem

set_option maxHeartbeats 400000 in
private theorem pullback_basePoint_of_classification
    (ptK : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ CSpec),
      Pair S → SchemeHomOver s f)
    (hFine : WeilPair.IsFineModuli O conj sig g (N + 1) n Theta Y f ptK)
    (u : Pair ℂ) (v : Pair (TrivSqZeroExt ℂ V))
    (hred : SquareZero.basePoint ℂ V ≫ (ptK _ (SquareZero.toBase ℂ V) v).1 = (ptK ℂ (𝟙 CSpec) u).1) :
    WeilStructure.IsPullback (TrivSqZeroExt.fstHom ℂ ℂ V).toRingHom v.2 u.2 := by
  let π := (TrivSqZeroExt.fstHom ℂ ℂ V).toRingHom
  obtain ⟨v₀, hv₀⟩ := exists_pair_pullback π v
  have hclass₀ := hFine.pt_pullback (TrivSqZeroExt ℂ V) ℂ π
    (SquareZero.toBase ℂ V) (𝟙 CSpec) (SquareZero.basePoint_toBase ℂ V) v v₀ hv₀
  have hclass : ptK ℂ (𝟙 CSpec) u = ptK ℂ (𝟙 CSpec) v₀ :=
    Subtype.ext (hred.symm.trans hclass₀.symm)
  obtain ⟨e, he, heact⟩ := hFine.pt_injective ℂ (𝟙 CSpec) u v₀ hclass
  obtain ⟨c, hc, hact⟩ := hv₀
  refine ⟨e.hom ≫ c, ?_, fun a ↦ ?_⟩
  · exact SatisfyingUniversalFamily.IsLocalPullbackHom.congr_base
      (Category.id_comp (SquareZero.basePoint ℂ V)) (hc.comp he)
  · rw [← Category.assoc, heact a, Category.assoc, hact a, Category.assoc]

set_option maxHeartbeats 400000 in
/-- Scalar extension of the fixed Weil pair gives a pointed constant deformation.
Source: Lan (2021), Cor. 1.4.1.12 and §2.2.4, *Arithmetic compactifications of
PEL-type Shimura varieties*. -/
theorem exists_constantWeilPair_lift
    (ptK : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ CSpec),
      Pair S → SchemeHomOver s f)
    (hFine : WeilPair.IsFineModuli O conj sig g (N + 1) n Theta Y f ptK)
    (u : Pair ℂ) (V : Type) [AddCommGroup V] [Module ℂ V] [Module ℂᵐᵒᵖ V] [IsCentralScalar ℂ V] :
    ∃ v : PointedWeilPairs u V,
      WeilStructure.IsPullback (algebraMap ℂ (TrivSqZeroExt ℂ V)) u.2 v.1.2 ∧
      (ptK _ (SquareZero.toBase ℂ V) v.1).1 =
        SquareZero.toBase ℂ V ≫ (ptK ℂ (𝟙 CSpec) u).1 := by
  obtain ⟨v, hv⟩ := exists_pair_pullback (algebraMap ℂ (TrivSqZeroExt ℂ V)) u
  have hclass : (ptK _ (SquareZero.toBase ℂ V) v).1 =
      SquareZero.toBase ℂ V ≫ (ptK ℂ (𝟙 CSpec) u).1 :=
    hFine.pt_pullback _ _ _ _ _ (Category.comp_id (SquareZero.toBase ℂ V)) u v hv
  have hred : SquareZero.basePoint ℂ V ≫ (ptK _ (SquareZero.toBase ℂ V) v).1 =
      (ptK ℂ (𝟙 CSpec) u).1 := by
    simp only [hclass, SquareZero.basePoint_toBase_assoc]
  exact ⟨⟨v, pullback_basePoint_of_classification ptK hFine u v hred⟩, hv, hclass⟩

set_option maxHeartbeats 400000 in
private theorem exists_lift_classifyingMap
    (ptK : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ CSpec),
      Pair S → SchemeHomOver s f)
    (hFine : WeilPair.IsFineModuli O conj sig g (N + 1) n Theta Y f ptK)
    (u : Pair ℂ) (U : Y.Opens) (pt : CSpec ⟶ U.toScheme)
    (hpt : pt ≫ U.ι = (ptK ℂ (𝟙 CSpec) u).1) (v : PointedWeilPairs u V) :
    ∃ p : TangentPoints (U.ι ≫ f) pt V, p.1 ≫ U.ι = (ptK _ (SquareZero.toBase ℂ V) v.1).1 := by
  let p := ptK _ (SquareZero.toBase ℂ V) v.1
  have hred : SquareZero.basePoint ℂ V ≫ p.1 = pt ≫ U.ι :=
    (hFine.pt_pullback _ _ (TrivSqZeroExt.fstHom ℂ ℂ V).toRingHom
      (SquareZero.toBase ℂ V) (𝟙 CSpec) (SquareZero.basePoint_toBase ℂ V) v.1 u v.2).symm.trans hpt.symm
  have hrange : Set.range p.1.base ⊆ Set.range U.ι.base := by
    rintro _ ⟨y, rfl⟩
    obtain ⟨z, rfl⟩ := basePoint_surjective (V := V) y
    exact ⟨pt z, (congrArg (fun k : CSpec ⟶ Y ↦ k z) hred).symm⟩
  let q := IsOpenImmersion.lift U.ι p.1 hrange
  have hq : q ≫ U.ι = p.1 := IsOpenImmersion.lift_fac _ _ _
  refine ⟨⟨q, ?_, ?_⟩, hq⟩
  · rw [← Category.assoc, hq]
    exact p.2
  · apply (cancel_mono U.ι).mp
    rw [Category.assoc, hq, hred]

set_option maxHeartbeats 400000 in
/-- The fine-moduli point map identifies Weil-pair classes pointed at the fibre with
square-zero maps pointed at its classifying point.
Source: Lan (2021), Cor. 1.4.1.12 and §2.2.4, *Arithmetic compactifications of
PEL-type Shimura varieties*. -/
theorem thetaWeilPair_classifyingComparison
    (ptK : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ CSpec),
      Pair S → SchemeHomOver s f)
    (hFine : WeilPair.IsFineModuli O conj sig g (N + 1) n Theta Y f ptK)
    (u : Pair ℂ) (U : Y.Opens) (pt : CSpec ⟶ U.toScheme)
    (hpt : pt ≫ U.ι = (ptK ℂ (𝟙 CSpec) u).1) :
    PointedWeilPairComparison ptK u U pt := by
  classical
  have classify (V : Type) [AddCommGroup V] [Module ℂ V] [Module ℂᵐᵒᵖ V] [IsCentralScalar ℂ V] :
      ∃ γ : PointedWeilPairClasses u V ≃ TangentPoints (U.ι ≫ f) pt V,
        ∀ v : PointedWeilPairs u V, (γ v.isoClass).1 ≫ U.ι = (ptK _ (SquareZero.toBase ℂ V) v.1).1 := by
    let lift (v : PointedWeilPairs u V) := (exists_lift_classifyingMap ptK hFine u U pt hpt v).choose
    have hlift (v : PointedWeilPairs u V) :
        (lift v).1 ≫ U.ι = (ptK _ (SquareZero.toBase ℂ V) v.1).1 :=
      (exists_lift_classifyingMap ptK hFine u U pt hpt v).choose_spec
    let liftClass : PointedWeilPairClasses u V → TangentPoints (U.ι ≫ f) pt V :=
      Quot.lift lift fun v w h ↦ TangentPoints.ext ((cancel_mono U.ι).mp
        ((hlift v).trans ((congrArg Subtype.val (hFine.pt_iso _ _ v.1 w.1 h)).trans (hlift w).symm)))
    have hinj : Function.Injective liftClass := by
      intro v w
      obtain ⟨v, rfl⟩ := Quot.exists_rep v
      obtain ⟨w, rfl⟩ := Quot.exists_rep w
      intro h
      have hcomp : (lift v).1 ≫ U.ι = (lift w).1 ≫ U.ι :=
        congrArg (fun q : TangentPoints (U.ι ≫ f) pt V ↦ q.1 ≫ U.ι) h
      exact Quot.sound (hFine.pt_injective (TrivSqZeroExt ℂ V) (SquareZero.toBase ℂ V) v.1 w.1
        (Subtype.ext ((hlift v).symm.trans (hcomp.trans (hlift w)))))
    have hsurj : Function.Surjective liftClass := by
      intro p
      obtain ⟨v, hv⟩ := hFine.pt_surjective (TrivSqZeroExt ℂ V) (SquareZero.toBase ℂ V)
        ⟨p.1 ≫ U.ι, (Category.assoc p.1 U.ι f).trans p.2.1⟩
      have hv' : (ptK _ (SquareZero.toBase ℂ V) v).1 = p.1 ≫ U.ι := congrArg Subtype.val hv
      have hred : SquareZero.basePoint ℂ V ≫ (ptK _ (SquareZero.toBase ℂ V) v).1 =
          (ptK ℂ (𝟙 CSpec) u).1 := by
        rw [hv', ← Category.assoc, p.2.2, hpt]
      let v' : PointedWeilPairs u V := ⟨v, pullback_basePoint_of_classification ptK hFine u v hred⟩
      exact ⟨v'.isoClass, TangentPoints.ext ((cancel_mono U.ι).mp ((hlift v').trans hv'))⟩
    exact ⟨Equiv.ofBijective liftClass ⟨hinj, hsurj⟩, hlift⟩
  let γ (V : Type) [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
      [Module ℂᵐᵒᵖ V] [IsCentralScalar ℂ V] := (classify V).choose
  have hγ (V : Type) [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
      [Module ℂᵐᵒᵖ V] [IsCentralScalar ℂ V] (v : PointedWeilPairs u V) :
      (γ V v.isoClass).1 ≫ U.ι = (ptK _ (SquareZero.toBase ℂ V) v.1).1 := (classify V).choose_spec v
  unfold PointedWeilPairComparison
  refine Exists.intro (@γ) (And.intro (@hγ) ?_)
  intro V W _ _ _ _ _ _ _ _ _ _ φ v
  obtain ⟨w, hw⟩ := exists_pair_pullback (TrivSqZeroExt.map φ).toRingHom v.1
  have hmap : (ptK _ (SquareZero.toBase ℂ W) w).1 =
      SquareZero.specMap ℂ φ ≫ (ptK _ (SquareZero.toBase ℂ V) v.1).1 :=
    hFine.pt_pullback _ _ _ _ _ (SquareZero.specMap_toBase ℂ φ) v.1 w hw
  have hv : SquareZero.basePoint ℂ V ≫ (ptK _ (SquareZero.toBase ℂ V) v.1).1 = (ptK ℂ (𝟙 CSpec) u).1 :=
    (hFine.pt_pullback _ _ _ _ _ (SquareZero.basePoint_toBase ℂ V) v.1 u v.2).symm
  have hred : SquareZero.basePoint ℂ W ≫ (ptK _ (SquareZero.toBase ℂ W) w).1 = (ptK ℂ (𝟙 CSpec) u).1 := by
    rw [hmap, SquareZero.basePoint_specMap_assoc, hv]
  let w' : PointedWeilPairs u W := ⟨w, pullback_basePoint_of_classification ptK hFine u w hred⟩
  refine ⟨w', hw, TangentPoints.ext ((cancel_mono U.ι).mp ?_)⟩
  rw [hγ W w', TangentPoints.map_coe, Category.assoc, hγ V v]
  exact hmap

#print axioms exists_pair_pullback
#print axioms pullback_basePoint_of_classification
#print axioms exists_constantWeilPair_lift
#print axioms thetaWeilPair_classifyingComparison

end HodgeLean.Foundations.Program.G34Native.G34PaperModuliTangentPairs
