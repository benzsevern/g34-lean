module

public import HodgeLean.Foundations.Program.G34Native.Assembly.G34PaperModuliU4acDefs
public import HodgeLean.Foundations.Program.G34Native.Assembly.G34PaperModuliU4cHodgePlanes

/-! # U4c-2 re-marking at a compatible pointed origin
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace
open HodgeLean.Papers HodgeLean.RealDefs HodgeLean.Foundations
open HodgeLean.Adapters HodgeLean.Foundations.Program HodgeLean.Foundations.Analytic

namespace HodgeLean.Foundations.Program.G34Native

local notation "B" => wtr_Domain 4
local notation "F" => boundary_g34_universalFamily
local notation "origin" => (Subtype.mk 0 (wtr_zero_mem 4) : B)

namespace G34PaperModuliA2W

open G34HModFamilyIso

open scoped CategoryTheory.MonObj in
/-- U4c-2 target: re-marking in a normalized transport at a prescribed pointed origin identification.
If its transported lattice action identifies the Hodge planes on the full period domain, the
algebraized fibre identifications are pointed, agree with it at the origin and have locally constant
marked comparison.
Source: G34 v1.5 (`weil-qsqrt3-v1.5.tex`), §6 lem:locus l.354-360
(checked against source); Serre, *Géométrie algébrique et géométrie analytique* (1956), Proposition 13. -/
def reMarking_atTransport_target : Prop :=
  ∀ (M : Over (Spec (CommRingCat.of ℂ))) [LocallyOfFiniteType M.hom] [QuasiCompact M.hom] [IsSeparated M.hom]
    (relativeA : RelativeAbelianScheme M.left) (q : B → ComplexPoint M),
    an_IsHom (an_manifoldSpace (Fin (4 ^ 2) → ℂ) B) (f4_analytification M) q →
    ∀ (X : B → Over (Spec (CommRingCat.of ℂ))) (α : ∀ m, (b1_complexFiber relativeA (q m)).total ≅ X m),
    (∀ m, Nonempty (X m ≅ ((F).univ m).X)) →
    ∀ (objIso0 : X origin ≅ ((F).univ origin).X),
      Point.map (α origin ≪≫ objIso0).hom 1 = 1 →
      ∀ φ₀ : ∀ m : B, ComplexPoint (b1_complexFiber relativeA (q origin)).total ≃ₜ
          ComplexPoint (b1_complexFiber relativeA (q m)).total,
        φ₀ origin = Homeomorph.refl _ →
        (∃ Φ₀ : B × ComplexPoint (b1_complexFiber relativeA (q origin)).total ≃ₜ
            {x : B × ComplexPoint (Over.mk (relativeA.total.hom ≫ M.hom)) //
              Point.map (G34PDBridge.totalProj M relativeA) x.2 = q x.1},
          ∀ m y, (Φ₀ (m, y)).1 = (m, G34PDBridge.fibreIncl M relativeA (q m) (φ₀ m y))) →
        ∀ (hP : ∀ m : B, IsProjective (b1_complexFiber relativeA (q m)).total.hom),
          (∀ m : B, G34PaperModuliU4cLocus.fixedHodgePlane m =
            G34PaperModuliU4cLocus.relativeHodgePlane M relativeA q
              (α origin ≪≫ objIso0) φ₀ m (hP m)) →
          ∃ objIso : ∀ m, X m ≅ ((F).univ m).X,
            objIso origin = objIso0 ∧
            (∀ m : B, Point.map (α m ≪≫ objIso m).hom 1 = 1) ∧
            IsLocallyConstant (markedComparison M relativeA q (fun m ↦ α m ≪≫ objIso m) φ₀)

#print axioms reMarking_atTransport_target

end G34PaperModuliA2W

end HodgeLean.Foundations.Program.G34Native

end
