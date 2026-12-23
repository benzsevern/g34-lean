module

public import HodgeLean.Foundations.Program.G34Native.Assembly.G34PaperModuliU4acDefs
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.Etale

/-! # G34 U4a one-step statements

Implication from holomorphic affine coordinate evaluations and from finite étale comparison to U4a.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace NeronModelInfra GoodReductionJacobian
open scoped AlgebraicGeometry
open HodgeLean.Papers HodgeLean.Foundations.Analytic
open scoped ContDiff Manifold

namespace HodgeLean.Foundations.Program.G34Native.G34PaperModuliA2W

local notation "B" => wtr_Domain 4
local notation "F" => boundary_g34_universalFamily

/-- U4a-1a: regular functions on affine opens of one theta-type fine moduli presentation evaluate
holomorphically along a continuous classifying map of the G34 fibres. Source: G34 v1.5, §2.1
(`subsec:moduli`) and §6 (`lem:locus`), checked against source; Birkenhake–Lange, *Complex Abelian
Varieties*, 2nd ed. (2004), §8.1–8.3, citation not checked against the text. -/
def g34ClassifyingAffineCoordinates_target (n : ℕ) (_hn : 3 ≤ n) : Prop :=
  ∃ (M : Scheme.{0}) (πM : M ⟶ Spec (CommRingCat.of ℂ))
    (pt : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of ℂ)),
      PolarisedAbelianScheme.Satisfying 8 (g34N + 1) n (PolarisedAbelianScheme.ThetaTypeLocally g34Delta) S →
        SchemeHomOver s πM)
    (_ : LocallyOfFiniteType (Over.mk πM).hom) (_ : QuasiCompact (Over.mk πM).hom)
    (_ : IsSeparated (Over.mk πM).hom),
    PolarisedAbelianScheme.Satisfying.IsFineModuli 8 (g34N + 1) n
      (PolarisedAbelianScheme.ThetaTypeLocally g34Delta) M πM pt ∧
    ∃ c : B → ComplexPoint (Over.mk πM),
      Continuous c ∧
      (∀ (U : M.Opens), IsAffineOpen U → ∀ a : Γ(M, U),
        (an_manifoldSpace (Fin (4 ^ 2) → ℂ) B).IsHolFun
          (fun m : c ⁻¹' Point.overOpen U ↦ Point.evaluate U a (c m))) ∧
      ∀ m, ∃ X : PolarisedAbelianScheme.Satisfying 8 (g34N + 1) n
          (PolarisedAbelianScheme.ThetaTypeLocally g34Delta) ℂ,
        (c m).left = (pt ℂ (𝟙 _) X).1 ∧ Nonempty (Over.mk X.val.f ≅ ((F).univ m).X)

/-- U4a-2a: the given forget-frame morphism is finite étale at the levels allowed by its fine-moduli hypotheses.
Source: FLT at `6e837e75`,
`FramedPolarisedAbelianScheme.exists_finite_group_action_isThetaAdapted_free_transitive_of_sq_eq` (checked against
source, with its level bound). -/
def forgetFrame_finiteEtale_target {g N n : ℕ} (δ : Fin g → ℕ) [∀ i, NeZero (δ i)]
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
    IsFinite κ.left ∧ Etale κ.left

end HodgeLean.Foundations.Program.G34Native.G34PaperModuliA2W

end
