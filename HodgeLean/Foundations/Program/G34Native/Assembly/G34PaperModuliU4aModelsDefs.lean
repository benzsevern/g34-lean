module

public import HodgeLean.Foundations.Program.G34Native.Assembly.G34PaperModuliU4aReductionDefs
public import HodgeLean.Foundations.Analytic.Analytification
public import Mathlib.RingTheory.TotallySplit

/-! # Local models for the G34 U4a reductions

The marked period family supplies coordinates of admissible analytic charts. The forget-frame map
supplies finite split models after faithfully flat extensions on affine opens.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NeronModelInfra GoodReductionJacobian
open HodgeLean.Papers HodgeLean.Foundations.Analytic
open scoped AlgebraicGeometry

namespace HodgeLean.Foundations.Program.G34Native.G34PaperModuliU4aModels

open G34PaperModuliA2W

local notation "B" => wtr_Domain 4
local notation "F" => boundary_g34_universalFamily

/-- The marked period family gives level-structured theta-type objects in a given fine presentation.
For their classifying points it suffices to check the finite coordinate tuple in each admissible chart.
Source: G34 v1.5, §2.1 (`subsec:moduli`) and §6, paragraph before `lem:locus`, checked against source. -/
def g34MarkedPeriodCharts_target (n : ℕ) : Prop :=
  ∀ {M : Scheme.{0}} {π : M ⟶ Spec (CommRingCat.of ℂ)}
    {pt : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of ℂ)),
      PolarisedAbelianScheme.Satisfying 8 (g34N + 1) n
        (PolarisedAbelianScheme.ThetaTypeLocally g34Delta) S → SchemeHomOver s π},
    PolarisedAbelianScheme.Satisfying.IsFineModuli 8 (g34N + 1) n
      (PolarisedAbelianScheme.ThetaTypeLocally g34Delta) M π pt →
    ∀ [LocallyOfFiniteType (Over.mk π).hom] [QuasiCompact (Over.mk π).hom] [IsSeparated (Over.mk π).hom],
      ∃ X : B → PolarisedAbelianScheme.Satisfying 8 (g34N + 1) n
          (PolarisedAbelianScheme.ThetaTypeLocally g34Delta) ℂ,
        let c : B → ComplexPoint (Over.mk π) :=
          fun m ↦ Over.homMk (pt ℂ (𝟙 _) (X m)).1 (pt ℂ (𝟙 _) (X m)).2
        let T := f4_analytification (Over.mk π)
        Continuous c ∧
          (∀ j, (an_manifoldSpace (Fin (4 ^ 2) → ℂ) B).atlas.IsHolOn
            ((T.atlas.chart j).toFun ∘ c) (c ⁻¹' (T.atlas.chart j).dom)) ∧
          ∀ m, Nonempty (Over.mk (X m).val.f ≅ ((F).univ m).X)

/-- A trivial finite cover over a faithfully flat extension of each affine chart of the base.
Source: FLT at `6e837e75`,
`PolarisedAbelianScheme.exists_faithfullyFlat_isThetaAdapted_isPullback_of_thetaTypeLocally`. -/
def HasAffineFiniteEtaleModels {X Y : Scheme.{0}} (f : X ⟶ Y) : Prop :=
  ∀ i : Y.affineOpenCover.I₀,
    ∃ (R : Type) (_ : CommRing R) (_ : Algebra (Y.affineOpenCover.X i) R),
      Module.FaithfullyFlat (Y.affineOpenCover.X i) R ∧
      let v := Spec.map (CommRingCat.ofHom (algebraMap (Y.affineOpenCover.X i) R))
      ∃ (A : Type) (_ : CommRing A) (_ : Algebra R A), Algebra.IsFiniteSplit R A ∧
        ∃ e : pullback f (v ≫ Y.affineOpenCover.f i) ≅ Spec (CommRingCat.of A),
          e.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap R A)) =
            pullback.snd f (v ≫ Y.affineOpenCover.f i)

/-- Local finite split models of the forget-frame map for the fine-moduli binders. Source: FLT at
`6e837e75`,
`FramedPolarisedAbelianScheme.exists_finite_group_action_isThetaAdapted_free_transitive_of_sq_eq`
(checked against source, with its level bound). -/
def forgetFrame_affineFiniteEtaleModels_target {g N n : ℕ} (δ : Fin g → ℕ) [∀ i, NeZero (δ i)]
    (e : Fin (N + 1) ≃ ((i : Fin g) → ZMod (δ i))) : Prop :=
  ∀ {H : Scheme.{0}} {πH : H ⟶ Spec (CommRingCat.of ℂ)}
    {ptH : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of ℂ)),
      FramedPolarisedAbelianScheme g N n S → SchemeHomOver s πH},
    FramedPolarisedAbelianScheme.IsFineModuli g N n H πH ptH →
    ∀ {Hθ : Scheme.{0}} (ι : Hθ ⟶ H), IsClosedImmersion ι →
    ∀ [LocallyOfFiniteType (Over.mk (ι ≫ πH)).hom] [QuasiCompact (Over.mk (ι ≫ πH)).hom]
      [IsSeparated (Over.mk (ι ≫ πH)).hom],
    (∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of ℂ))
      (X : FramedPolarisedAbelianScheme g N n S),
      X.IsThetaAdapted δ e ↔ ∃ y : Spec (CommRingCat.of S) ⟶ Hθ, y ≫ ι = (ptH S s X).1) →
    ∀ {M : Scheme.{0}} {πM : M ⟶ Spec (CommRingCat.of ℂ)}
      {pt : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of ℂ)),
        PolarisedAbelianScheme.Satisfying g (N + 1) n (PolarisedAbelianScheme.ThetaTypeLocally δ) S →
          SchemeHomOver s πM},
    PolarisedAbelianScheme.Satisfying.IsFineModuli g (N + 1) n
      (PolarisedAbelianScheme.ThetaTypeLocally δ) M πM pt →
    ∀ [LocallyOfFiniteType (Over.mk πM).hom] [QuasiCompact (Over.mk πM).hom] [IsSeparated (Over.mk πM).hom]
      (κ : Over.mk (ι ≫ πH) ⟶ Over.mk πM),
    (∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of ℂ))
      (X : FramedPolarisedAbelianScheme g N n S)
      (hX : PolarisedAbelianScheme.ThetaTypeLocally δ S X.toPolarisedAbelianScheme)
      (y : Spec (CommRingCat.of S) ⟶ Hθ), y ≫ ι = (ptH S s X).1 →
        y ≫ κ.left = (pt S s ⟨X.toPolarisedAbelianScheme, hX⟩).1) →
    HasAffineFiniteEtaleModels κ.left

end HodgeLean.Foundations.Program.G34Native.G34PaperModuliU4aModels

end
