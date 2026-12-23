module

public import HodgeLean.Foundations.Program.G34Native.Assembly.G34PaperModuliU4aModelsDefs
import Mathlib.AlgebraicGeometry.Morphisms.LocalFlatDescent
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
import Mathlib.FieldTheory.AlgebraicClosure

/-! # Descent from the G34 U4a local models
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set NeronModelInfra GoodReductionJacobian
open HodgeLean.Papers HodgeLean.Foundations.Analytic

namespace HodgeLean.Foundations.Program.G34Native.G34PaperModuliU4aModels

open G34PaperModuliA2W

/-- The marked point map with holomorphic chart tuples supplies holomorphic affine evaluations.
Source: G34 v1.5, §2.1 (`subsec:moduli`), checked against source;
`an_isHom_iff_chart` and `f4_isHolFun_evaluate`. -/
theorem affineCoordinates_of_markedPeriodCharts {n : ℕ} {hn : 3 ≤ n}
    {M : Scheme.{0}} {π : M ⟶ Spec (CommRingCat.of ℂ)}
    {pt : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of ℂ)),
      PolarisedAbelianScheme.Satisfying 8 (g34N + 1) n
        (PolarisedAbelianScheme.ThetaTypeLocally g34Delta) S → SchemeHomOver s π}
    [LocallyOfFiniteType (Over.mk π).hom] [QuasiCompact (Over.mk π).hom] [IsSeparated (Over.mk π).hom]
    (hM : PolarisedAbelianScheme.Satisfying.IsFineModuli 8 (g34N + 1) n
      (PolarisedAbelianScheme.ThetaTypeLocally g34Delta) M π pt)
    (hcharts : g34MarkedPeriodCharts_target n) : g34ClassifyingAffineCoordinates_target n hn := by
  obtain ⟨X, hc, hcoords, hX⟩ := hcharts hM
  let c : wtr_Domain 4 → ComplexPoint (Over.mk π) :=
    fun m ↦ Over.homMk (pt ℂ (𝟙 _) (X m)).1 (pt ℂ (𝟙 _) (X m)).2
  have hhol := (an_isHom_iff_chart (an_manifoldSpace (Fin (4 ^ 2) → ℂ) (wtr_Domain 4))
    (f4_analytification (Over.mk π)) c).2 ⟨hc, hcoords⟩
  exact ⟨M, π, pt, inferInstance, inferInstance, inferInstance, hM, c, hc,
    fun U _ a ↦ hhol.2 _ (Point.isOpen_overOpen U) _ (f4_isHolFun_evaluate (Over.mk π) U a),
    fun m ↦ ⟨X m, rfl, hX m⟩⟩

/-- A positive-dimensional level-zero theta-type fine moduli scheme has no points.
Source: FLT at `6e837e75`, `PolarisedAbelianScheme.P_span` applied to the unit section
over an algebraic closure of a residue field. -/
theorem isEmpty_thetaTypeFineModuli_levelZero {g N : ℕ} (hg : 0 < g) {δ : Fin g → ℕ}
    [∀ i, NeZero (δ i)] {M : Scheme.{0}} {π : M ⟶ Spec (CommRingCat.of ℂ)}
    {pt : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of ℂ)),
      PolarisedAbelianScheme.Satisfying g (N + 1) 0
        (PolarisedAbelianScheme.ThetaTypeLocally δ) S → SchemeHomOver s π}
    (hM : PolarisedAbelianScheme.Satisfying.IsFineModuli g (N + 1) 0
      (PolarisedAbelianScheme.ThetaTypeLocally δ) M π pt) : IsEmpty M :=
  ⟨fun m ↦ by
    let K := AlgebraicClosure (M.residueField m)
    let z := Spec.map (CommRingCat.ofHom (algebraMap (M.residueField m) K)) ≫ M.fromSpecResidueField m
    obtain ⟨X, -⟩ := hM.pt_surjective K (z ≫ π) ⟨z, rfl⟩
    obtain ⟨c, -⟩ := X.val.P_span K (RingHom.id K) (X.val.L.one _) (X.val.L.nsmul_zero _ _)
    exact Fin.elim0 (c ⟨0, by omega⟩)⟩

private theorem finite_preimage_singleton_of_finite_pullback {X Y W : Scheme.{0}} (f : X ⟶ Y)
    (u : W ⟶ Y) [IsFinite (pullback.snd f u)] (w : W) : (f ⁻¹' {u w}).Finite := by
  refine (((pullback.snd f u).finite_preimage_singleton w).image (pullback.fst f u)).subset ?_
  intro x hx
  have hxw : f x = u w := Set.mem_singleton_iff.mp hx
  obtain ⟨z, hz₁, hz₂⟩ := Scheme.Pullback.exists_preimage_pullback (f := f) (g := u) x w hxw
  exact ⟨z, Set.mem_singleton_iff.mpr hz₂, hz₁⟩

private theorem finiteEtale_of_flatCover {X Y W : Scheme.{0}} (f : X ⟶ Y) [IsSeparated f]
    (u : W ⟶ Y) [Surjective u] [Flat u] [QuasiCompact u]
    [IsFinite (pullback.snd f u)] [Etale (pullback.snd f u)] : IsFinite f ∧ Etale f := by
  let Q : MorphismProperty Scheme.{0} := @Surjective ⊓ @Flat ⊓ @QuasiCompact
  have hu : Q u := ⟨⟨inferInstance, inferInstance⟩, inferInstance⟩
  have he : Etale f := MorphismProperty.of_pullback_snd_of_descendsAlong (P := @Etale)
    (Q := @Surjective ⊓ @Flat ⊓ @QuasiCompact) hu inferInstance
  have hclosed : UniversallyClosed f :=
    MorphismProperty.of_pullback_snd_of_descendsAlong (P := @UniversallyClosed)
      (Q := @Surjective ⊓ @Flat ⊓ @QuasiCompact) hu inferInstance
  have hqf : LocallyQuasiFinite f := LocallyQuasiFinite.of_finite_preimage_singleton f fun y ↦ by
    obtain ⟨w, hw⟩ := u.surjective y
    rw [← hw]
    exact finite_preimage_singleton_of_finite_pullback f u w
  have : IsProper f := (isProper_iff f).2 ⟨inferInstance, hclosed, inferInstance⟩
  exact ⟨IsFinite.of_isProper_of_locallyQuasiFinite f, he⟩

/-- A separated morphism trivialized as a finite cover on faithfully flat affine charts is finite étale.
Source: Mathlib `descendsAlong_universallyClosed_surjective_inf_flat_inf_quasicompact`, étale descent in
`Morphisms.LocalFlatDescent`, and `IsFinite.of_isProper_of_locallyQuasiFinite`. -/
theorem finiteEtale_of_affineModels {X Y : Scheme.{0}} (f : X ⟶ Y) [IsSeparated f]
    (h : HasAffineFiniteEtaleModels f) : IsFinite f ∧ Etale f := by
  have : MorphismProperty.RespectsIso @IsFinite.{0} :=
    MorphismProperty.IsStableUnderBaseChange.respectsIso
  have : MorphismProperty.RespectsIso @Etale.{0} :=
    MorphismProperty.IsStableUnderBaseChange.respectsIso
  have : IsZariskiLocalAtTarget @Etale.{0} :=
    @HasRingHomProperty.instIsZariskiLocalAtTarget @Etale.{0} @RingHom.Etale inferInstance
  have hcover (i : Y.affineOpenCover.I₀) :
      IsFinite (pullback.snd f (Y.affineOpenCover.f i)) ∧ Etale (pullback.snd f (Y.affineOpenCover.f i)) := by
    obtain ⟨R, _, _, hff, A, _, _, hsplit, e, he⟩ := h i
    let v := Spec.map (CommRingCat.ofHom (algebraMap (Y.affineOpenCover.X i) R))
    have hff' : Module.FaithfullyFlat (Y.affineOpenCover.X i) R := hff
    have hv : Flat v ∧ Surjective v :=
      (flat_and_surjective_SpecMap_iff (CommRingCat.ofHom (algebraMap (Y.affineOpenCover.X i) R))).2
        (RingHom.faithfullyFlat_algebraMap_iff.mpr hff')
    have : Flat v := hv.1
    have : Surjective v := hv.2
    let a := Spec.map (CommRingCat.ofHom (algebraMap R A))
    have : Module.FinitePresentation R A := inferInstance
    have haFin : Module.Finite R A := inferInstance
    have haEtale : Algebra.Etale R A := inferInstance
    have : IsFinite a := (IsFinite.SpecMap_iff _).2 (RingHom.finite_algebraMap.mpr haFin)
    have : Etale a := (HasRingHomProperty.Spec_iff (P := @Etale.{0}) (Q := @RingHom.Etale)).2
      (RingHom.etale_algebraMap.mpr haEtale)
    have hfin : IsFinite (pullback.snd f (v ≫ Y.affineOpenCover.f i)) := by
      rw [← he]
      infer_instance
    have het : Etale (pullback.snd f (v ≫ Y.affineOpenCover.f i)) := by
      rw [← he]
      infer_instance
    have : IsFinite (pullback.snd (pullback.snd f (Y.affineOpenCover.f i)) v) := by
      rw [← pullbackLeftPullbackSndIso_hom_snd f (Y.affineOpenCover.f i) v]
      exact (MorphismProperty.cancel_left_of_respectsIso @IsFinite.{0} _ _).2 hfin
    have : Etale (pullback.snd (pullback.snd f (Y.affineOpenCover.f i)) v) := by
      rw [← pullbackLeftPullbackSndIso_hom_snd f (Y.affineOpenCover.f i) v]
      exact (MorphismProperty.cancel_left_of_respectsIso @Etale.{0} _ _).2 het
    exact finiteEtale_of_flatCover (pullback.snd f (Y.affineOpenCover.f i)) v
  let cover := Y.affineOpenCover.openCover
  have he : Etale f :=
    IsZariskiLocalAtTarget.of_openCover (P := @Etale.{0}) cover (fun i ↦ (hcover i).2)
  have : IsZariskiLocalAtTarget @UniversallyClosed.{0} := universallyClosed_isZariskiLocalAtTarget
  have hclosed : UniversallyClosed f :=
    IsZariskiLocalAtTarget.of_openCover (P := @UniversallyClosed.{0}) cover fun i ↦ by
      have : IsFinite (pullback.snd f (cover.f i)) := (hcover i).1
      change UniversallyClosed (pullback.snd f (cover.f i))
      infer_instance
  have hqf : LocallyQuasiFinite f := LocallyQuasiFinite.of_finite_preimage_singleton f fun y ↦ by
    obtain ⟨i, w, hw⟩ := cover.exists_eq y
    have : IsFinite (pullback.snd f (cover.f i)) := (hcover i).1
    rw [← hw]
    exact finite_preimage_singleton_of_finite_pullback f (cover.f i) w
  have : IsProper f := (isProper_iff f).2 ⟨inferInstance, hclosed, inferInstance⟩
  exact ⟨IsFinite.of_isProper_of_locallyQuasiFinite f, he⟩

end HodgeLean.Foundations.Program.G34Native.G34PaperModuliU4aModels

end

#print axioms HodgeLean.Foundations.Program.G34Native.G34PaperModuliU4aModels.affineCoordinates_of_markedPeriodCharts
#print axioms HodgeLean.Foundations.Program.G34Native.G34PaperModuliU4aModels.finiteEtale_of_affineModels
#print axioms HodgeLean.Foundations.Program.G34Native.G34PaperModuliU4aModels.isEmpty_thetaTypeFineModuli_levelZero
