module

public import HodgeLean.Foundations.Program.WeilSpreadingFrameProofs
public import HodgeLean.Foundations.Program.VariationHodgeDefs
import HodgeLean.Foundations.Program.WeilLocusSpreadingStatements
import Mathlib.Topology.Covering.FundamentalGroupCircle

@[expose] public section

open scoped ContDiff Manifold
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint Set
open HodgeLean.RealDefs HodgeLean.Foundations HodgeLean.Papers HodgeLean.Adapters
open HodgeLean.Foundations.WeilPower HodgeLean.Foundations.Symplectic

namespace HodgeLean.Foundations.Program

/-! # Rational Betti frames for Weil-locus spreading

Implication from the convex period-domain model to simple connectedness, and from a preservation along transport to a
reference point to a path-independent frame with fixed submodule image. The G34 instance uses this frame in
`weilAlgLocusSpreading`. The construction of the Betti comparison and of the cycle parametrization is not proved in
this file. -/

/-- The convex period domain is simply connected.
Source: `wtr_domain_coe`, `wtr_periodSet_convex`, and Hatcher, Algebraic Topology,
§1.1, contractibility implies simple connectedness. -/
theorem wtr_domain_simplyConnectedSpace (n : ℕ) : SimplyConnectedSpace (wtr_Domain n) :=
  wtr_domain_simplyConnectedSpace_aux n

example : SimplyConnectedSpace (wtr_Domain 4) := wtr_domain_simplyConnectedSpace 4

/-- Reference-point transport and the preserved submodules give a frame with fixed image.
Source: Hatcher, Algebraic Topology, §1.1, Proposition 1.6 (unique path class). -/
theorem exists_transportFrame
    {R : Type*} [Semiring R]
    {B : Type*} [TopologicalSpace B] [SimplyConnectedSpace B] (b₀ : B)
    (A V : B → Type*)
    [∀ m, AddCommMonoid (A m)] [∀ m, Module R (A m)]
    [∀ m, AddCommMonoid (V m)] [∀ m, Module R (V m)]
    (ι : ∀ m, A m ≃ₗ[R] V m)
    (τ : ∀ {m m' : B}, Path.Homotopic.Quotient m m' → V m ≃ₗ[R] V m')
    (S : ∀ m, Submodule R (A m))
    (hflat : ∀ m (γ : Path.Homotopic.Quotient m b₀),
      (S m).map ((ι m).trans (τ γ)).toLinearMap =
        (S b₀).map (ι b₀).toLinearMap) :
    ∃ (φ : ∀ m, A m ≃ₗ[R] V b₀) (W : Submodule R (V b₀)),
      (∀ m (γ : Path.Homotopic.Quotient m b₀), φ m = (ι m).trans (τ γ)) ∧
      ∀ m, (S m).map (φ m).toLinearMap = W :=
  exists_transportFrame_aux b₀ A V ι τ S hflat

/-- G34 specialization and application to the spreading consumer. -/
example (F : wtr_UniversalFamily 4 1) (b₀ : wtr_Domain 4) (L : d1_LocalSystem (wtr_Domain 4))
    (ι : ∀ m, HQ (F.univ m).X (2 * f1_weilDegree (F.univ m)) ≃ₗ[ℚ] L.fiber m)
    (hflat : ∀ {m m'} (γ : Path.Homotopic.Quotient m m'),
      (weilClassOf (finiteBetti_abelian (F.univ m).X)
        (spec_bettiDeRhamIso_abelian (F.univ m).X)
        (hodgeDecomposition_of_abelian (F.univ m).X)
        (torusCohomology_cupProductOf (F.univ m).X) (F.univ m).W ((F.member m).polarized.isWeilType)).map
        ((ι m).trans (L.transport γ)).toLinearMap =
      (weilClassOf (finiteBetti_abelian (F.univ m').X)
        (spec_bettiDeRhamIso_abelian (F.univ m').X)
        (hodgeDecomposition_of_abelian (F.univ m').X)
        (torusCohomology_cupProductOf (F.univ m').X) (F.univ m').W
        ((F.member m').polarized.isWeilType)).map (ι m').toLinearMap) :
    ∃ (φ : ∀ m, HQ (F.univ m).X (2 * f1_weilDegree (F.univ m)) ≃ₗ[ℚ] L.fiber b₀)
      (W : Submodule ℚ (L.fiber b₀)),
      (∀ m (γ : Path.Homotopic.Quotient m b₀), φ m = (ι m).trans (L.transport γ)) ∧
      (∀ m (hW : letI := (torusCohomology_cupProductOf (F.univ m).X).finite
          (F.univ m).W.IsWeilType),
        (weilClassOf (finiteBetti_abelian (F.univ m).X)
          (spec_bettiDeRhamIso_abelian (F.univ m).X)
          (hodgeDecomposition_of_abelian (F.univ m).X)
          (torusCohomology_cupProductOf (F.univ m).X) (F.univ m).W (hW)).map
          (φ m).toLinearMap = W) ∧
      (f1_CycleParametrization (Fin (4 ^ 2) → ℂ) (wtr_Domain 4)
        (f1_fibreClasses F.univ φ) →
        ∃ C : Set (Set (wtr_Domain 4)), C.Countable ∧
          (∀ Z ∈ C, IsClosedAnalytic (Fin (4 ^ 2) → ℂ) Z) ∧
          {m | wtr_WeilAlg (F.univ m)} = ⋃₀ C) := by
  letI := wtr_domain_simplyConnectedSpace 4
  let S : ∀ m, Submodule ℚ (HQ (F.univ m).X (2 * f1_weilDegree (F.univ m))) :=
    fun m ↦ weilClassOf (finiteBetti_abelian (F.univ m).X)
      (spec_bettiDeRhamIso_abelian (F.univ m).X)
      (hodgeDecomposition_of_abelian (F.univ m).X)
      (torusCohomology_cupProductOf (F.univ m).X) (F.univ m).W
      ((F.member m).polarized.isWeilType)
  obtain ⟨φ, W, hpath, himage⟩ :=
    exists_transportFrame b₀ _ L.fiber ι (τ := fun γ ↦ L.transport γ) S
      (fun m γ ↦ hflat (m := m) (m' := b₀) γ)
  exact ⟨φ, W, hpath, fun m _ ↦ himage m,
    fun H ↦ weilAlgLocusSpreading F.univ φ W (fun m _ ↦ himage m)
      (fun m ↦ (F.member m).polarized.isWeilType) H⟩

/-- The circle has distinct loop classes of winding numbers zero and one. -/
example : ¬ SimplyConnectedSpace (AddCircle (1 : ℝ)) := by
  intro h
  letI := h
  letI : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  let e := AddCircle.windingNumberIso (0 : AddCircle (1 : ℝ))
  have heq : e.symm (Multiplicative.ofAdd (0 : ℤ)) = e.symm (Multiplicative.ofAdd (1 : ℤ)) :=
    Subsingleton.elim _ _
  exact (zero_ne_one : (0 : ℤ) ≠ 1) (congrArg Multiplicative.toAdd (e.symm.injective heq))

/-- With identity comparison and transport, distinct endpoint lines have distinct images. -/
example :
    let I := Set.Icc (0 : ℝ) 1
    let S : I → Submodule ℚ (ℚ × ℚ) := fun t ↦
      if (t : ℝ) = 0 then (⊤ : Submodule ℚ ℚ).prod ⊥ else (⊥ : Submodule ℚ ℚ).prod ⊤
    let ι : ∀ _ : I, (ℚ × ℚ) ≃ₗ[ℚ] (ℚ × ℚ) := fun _ ↦ LinearEquiv.refl ℚ _
    let τ : ∀ {s t : I}, Path.Homotopic.Quotient s t → (ℚ × ℚ) ≃ₗ[ℚ] (ℚ × ℚ) :=
      fun _ ↦ LinearEquiv.refl ℚ _
    let b₀ : I := ⟨0, by norm_num [I]⟩
    let b₁ : I := ⟨1, by norm_num [I]⟩
    ∀ γ : Path.Homotopic.Quotient b₁ b₀,
      (S b₁).map ((ι b₁).trans (τ γ)).toLinearMap ≠ (S b₀).map (ι b₀).toLinearMap := by
  intro I S ι τ b₀ b₁ γ heq
  change (S b₁).map LinearMap.id = (S b₀).map LinearMap.id at heq
  rw [Submodule.map_id, Submodule.map_id] at heq
  have hmem : ((1, 0) : ℚ × ℚ) ∈ S b₀ := by simp [S, b₀]
  rw [← heq] at hmem
  exact (by simpa [S, b₁] using hmem : False)

end HodgeLean.Foundations.Program
