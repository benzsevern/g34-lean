module

public import HodgeLean.Foundations.Program.CycleSpreadingProofs

public import HodgeLean.Papers.G34AssemblyDefs
public import HodgeLean.Papers.WeilIsogenyInterfaces
public import HodgeLean.Papers.WeilModuliInterfaces

@[expose] public section

/-!
# Relative cycle parameter spaces and spreading

Track F1 of the full-formalization program. The statements give the implication from a relative
cycle parametrization (`f1_CycleParametrization`, an internal interface: countably many proper
holomorphic maps with locally constant class maps) to the countable-analytic-union shape of the
`spread` premise of G32 and G34. The parametrization is not a premise of any paper theorem: later
stages (F2–F8) construct it from the relative Hilbert scheme. The rest of the route is stated here:

* a locally constant class map has closed analytic preimages (`f1_classLocus_isClosedAnalytic`);
* Remmert's proper mapping theorem, for a closed analytic subset of a complex manifold under a
  proper holomorphic map (`f1_remmert`), and its use on the class loci
  (`f1_image_classLocus_isClosedAnalytic`);
* the set algebra: the locus of a class is the union of the images (`f1_classSet_eq_iUnion`), the
  span locus is a countable union of finite intersections (`f1_spanLocus_eq_iUnion`), and
  countable unions and finite intersections of countable analytic unions are again such
  (`f1_iUnion_countable`, `f1_biInter_finset`); the assembly is
  `f1_spread_of_parametrization`;
* the fibre adapter: with a flat trivialization `φ` carrying the Weil classes of every fibre to
  one subspace `W`, the algebraic-Weil locus is the span locus of the transported effective
  classes (`f1_span_fibreClasses`, `f1_weilAlg_iff`, `f1_weilAlgLocus_eq`).

Not claimed: the adapters to the exact `spread` shape of G32 and G34. They wait for the
construction of the parametrization from constructed Hilbert components (F2–F7) and of the flat
trivialization `φ` with `hφW` over the G32/G34 domains (F8); the final adapters are stage F9.
-/

noncomputable section

open scoped ContDiff Manifold
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint Set
open HodgeLean.RealDefs HodgeLean.Foundations HodgeLean.Papers HodgeLean.Adapters
open HodgeLean.Foundations.WeilPower HodgeLean.Foundations.Symplectic

namespace HodgeLean.Foundations.Program

/-- **The flat-class locus is closed analytic.** If the class map `cls` of a universal cycle is
locally constant (a flat section read in a flat trivialization), the locus where the class lies
in any given set `T`, for instance a flat subspace, is clopen, hence closed analytic: near each
of its points it is the whole chart neighbourhood, cut out by no equations.
Source: Voisin, *Hodge Theory and Complex Algebraic Geometry II*, §3.3.2 (flat sections are
locally constant); the definition of `IsClosedAnalytic`. -/
theorem f1_classLocus_isClosedAnalytic {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {P : Type*} [TopologicalSpace P] [ChartedSpace E P] {V : Type*}
    (cls : P → V) (hcls : IsLocallyConstant cls) (T : Set V) :
    IsClosedAnalytic E (cls ⁻¹' T) :=
  f1_classLocus_isClosedAnalytic_aux cls hcls T

example (T : Set ℚ) : IsClosedAnalytic ℂ ((fun _ : ℂ ↦ (0 : ℚ)) ⁻¹' T) :=
  f1_classLocus_isClosedAnalytic _ (IsLocallyConstant.const 0) T

/-- **Remmert's proper mapping theorem.** The image of a closed analytic subset of a complex
manifold under a proper holomorphic map to a finite-dimensional complex manifold is closed
analytic.
Source: Remmert, *Math. Ann.* 133 (1957), 328–370, Satz 23; Grauert–Remmert, *Coherent
Analytic Sheaves*, §10.6.1. -/
theorem f1_remmert {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace E M]
    [IsManifold 𝓘(ℂ, E) ω M] {d : ℕ} {P : Type*} [TopologicalSpace P] [T2Space P]
    [ChartedSpace (Fin d → ℂ) P] [IsManifold 𝓘(ℂ, Fin d → ℂ) ω P] (π : P → M)
    (hπ : IsProperMap π) (hhol : ContMDiff 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, E) ω π) {Z : Set P}
    (hZ : IsClosedAnalytic (Fin d → ℂ) Z) : IsClosedAnalytic E (π '' Z) :=
  f1_remmert_aux π hπ hhol hZ

example : IsClosedAnalytic (Fin 1 → ℂ) ((id : (Fin 1 → ℂ) → Fin 1 → ℂ) '' univ) :=
  f1_remmert id isProperMap_id contMDiff_id isClosedAnalytic_univ

/-- **Images of class loci are closed analytic.** For a relative cycle parametrization, the set of
base points over which some parametrized cycle has class in `T` is closed analytic: the class
locus upstairs is closed analytic (`f1_classLocus_isClosedAnalytic`) and `π i` is proper and
holomorphic (`f1_remmert`).
Source: Voisin, *Hodge Theory and Complex Algebraic Geometry II*, §3.3.2; Remmert, *Math. Ann.*
133 (1957), 328–370. -/
theorem f1_image_classLocus_isClosedAnalytic {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [FiniteDimensional ℂ E] {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ω M] {V : Type*} {Cl : M → Set V}
    (H : f1_CycleParametrization E M Cl) (i : H.ι) (T : Set V) :
    IsClosedAnalytic E (H.π i '' (H.cls i ⁻¹' T)) :=
  f1_image_classLocus_isClosedAnalytic_aux H i T

example {V : Type*} {Cl : (Fin 1 → ℂ) → Set V}
    (H : f1_CycleParametrization (Fin 1 → ℂ) (Fin 1 → ℂ) Cl) (i : H.ι) (v : V) :
    IsClosedAnalytic (Fin 1 → ℂ) (H.π i '' (H.cls i ⁻¹' {v})) :=
  f1_image_classLocus_isClosedAnalytic H i {v}

/-- **The locus of one class is the union of the images.** By the incidence of a relative cycle
parametrization, `v ∈ Cl m` exactly when `m` is the image of a parameter point of class `v`.
Source: Kollár, *Rational Curves on Algebraic Varieties*, Ch. I, Theorem 3.21 (points of the
relative Chow variety over `m` are the effective cycles of the fibre). -/
theorem f1_classSet_eq_iUnion {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {M : Type*} [TopologicalSpace M] [ChartedSpace E M] {V : Type*} {Cl : M → Set V}
    (H : f1_CycleParametrization E M Cl) (v : V) :
    {m | v ∈ Cl m} = ⋃ i, H.π i '' (H.cls i ⁻¹' {v}) :=
  f1_classSet_eq_iUnion_aux H v

example {V : Type*} {Cl : (Fin 1 → ℂ) → Set V}
    (H : f1_CycleParametrization (Fin 1 → ℂ) (Fin 1 → ℂ) Cl) (v : V) :
    {m | v ∈ Cl m} = ⋃ i, H.π i '' (H.cls i ⁻¹' {v}) :=
  f1_classSet_eq_iUnion H v

/-- **The span locus is a union of finite intersections.** For any family of class sets in a
finite-dimensional rational space, `W ≤ span (Cl m)` holds exactly when some finite set `s` with
`W ≤ span s` lies in `Cl m`; the generators of `W` need only finitely many classes.
Source: Bourbaki, *Algèbre*, Ch. II, §1.7 (a finitely generated submodule of a span lies in the
span of a finite subset). -/
theorem f1_spanLocus_eq_iUnion {M : Type*} {V : Type*} [AddCommGroup V] [Module ℚ V]
    [FiniteDimensional ℚ V] (Cl : M → Set V) (W : Submodule ℚ V) :
    {m | W ≤ Submodule.span ℚ (Cl m)} =
      ⋃ (s : Finset V) (_ : W ≤ Submodule.span ℚ (s : Set V)), ⋂ v ∈ s, {m | v ∈ Cl m} :=
  f1_spanLocus_eq_iUnion_aux Cl W

example (Cl : ℂ → Set ℚ) :
    {m | (⊤ : Submodule ℚ ℚ) ≤ Submodule.span ℚ (Cl m)} =
      ⋃ (s : Finset ℚ) (_ : (⊤ : Submodule ℚ ℚ) ≤ Submodule.span ℚ (s : Set ℚ)),
        ⋂ v ∈ s, {m | v ∈ Cl m} :=
  f1_spanLocus_eq_iUnion Cl ⊤

/-- **Countable unions.** A countable union of countable unions of closed analytic subsets is a
countable union of closed analytic subsets.
Source: Bourbaki, *Théorie des ensembles*, Ch. III, §6.3 (a countable union of countable sets is
countable). -/
theorem f1_iUnion_countable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {M : Type*} [TopologicalSpace M] [ChartedSpace E M] {ι : Type*} [Countable ι]
    (S : ι → Set M)
    (hS : ∀ i, ∃ C : Set (Set M), C.Countable ∧ (∀ Z ∈ C, IsClosedAnalytic E Z) ∧
      S i = ⋃₀ C) :
    ∃ C : Set (Set M), C.Countable ∧ (∀ Z ∈ C, IsClosedAnalytic E Z) ∧ ⋃ i, S i = ⋃₀ C :=
  f1_iUnion_countable_aux S hS

example (S : ℕ → Set ℂ) (hS : ∀ i, IsClosedAnalytic ℂ (S i)) :
    ∃ C : Set (Set ℂ), C.Countable ∧ (∀ Z ∈ C, IsClosedAnalytic ℂ Z) ∧ ⋃ i, S i = ⋃₀ C :=
  f1_iUnion_countable S fun i ↦ ⟨{S i}, countable_singleton _,
    fun _ hZ ↦ (mem_singleton_iff.1 hZ) ▸ hS i, (sUnion_singleton _).symm⟩

/-- **Finite intersections.** A finite intersection of countable unions of closed analytic subsets
is a countable union of closed analytic subsets: distribute, and use that a finite intersection of
closed analytic subsets is closed analytic (`IsClosedAnalytic.biInter_finset`); the empty
intersection is `univ`.
Source: Gunning–Rossi, *Analytic Functions of Several Complex Variables*, Ch. II, §E (finite
intersections of analytic sets); Bourbaki, *Théorie des ensembles*, Ch. III, §6.3. -/
theorem f1_biInter_finset {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {M : Type*} [TopologicalSpace M] [ChartedSpace E M] {κ : Type*} (s : Finset κ)
    (S : κ → Set M)
    (hS : ∀ k ∈ s, ∃ C : Set (Set M), C.Countable ∧ (∀ Z ∈ C, IsClosedAnalytic E Z) ∧
      S k = ⋃₀ C) :
    ∃ C : Set (Set M), C.Countable ∧ (∀ Z ∈ C, IsClosedAnalytic E Z) ∧
      ⋂ k ∈ s, S k = ⋃₀ C :=
  f1_biInter_finset_aux s S hS

example (S : ℕ → Set ℂ) :
    ∃ C : Set (Set ℂ), C.Countable ∧ (∀ Z ∈ C, IsClosedAnalytic ℂ Z) ∧
      ⋂ k ∈ (∅ : Finset ℕ), S k = ⋃₀ C :=
  f1_biInter_finset ∅ S fun _ hk ↦ absurd hk (Finset.notMem_empty _)

/-- **Spreading from a relative cycle parametrization.** If the classes of effective cycles on the
fibres over a finite-dimensional complex manifold `M` are parametrized by relative cycle
parameter spaces, then for every subspace `W` the locus `{m | W ≤ span (Cl m)}` is a countable
union of closed analytic subsets. The proof combines `f1_spanLocus_eq_iUnion`,
`f1_classSet_eq_iUnion`, `f1_image_classLocus_isClosedAnalytic`, `f1_iUnion_countable`,
`f1_biInter_finset` and the countability of `V` (`Countable.of_moduleFinite`) and of `Finset V`.
Source: Voisin, *Hodge Theory and Complex Algebraic Geometry II*, §3.3.2; G34 v1.5, Lemma 6.1;
Remmert, *Math. Ann.* 133 (1957), 328–370. -/
theorem f1_spread_of_parametrization {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [FiniteDimensional ℂ E] {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ω M] {V : Type*} [AddCommGroup V] [Module ℚ V]
    [FiniteDimensional ℚ V] {Cl : M → Set V} (H : f1_CycleParametrization E M Cl)
    (W : Submodule ℚ V) :
    ∃ C : Set (Set M), C.Countable ∧ (∀ Z ∈ C, IsClosedAnalytic E Z) ∧
      {m | W ≤ Submodule.span ℚ (Cl m)} = ⋃₀ C :=
  f1_spread_of_parametrization_aux H W

example {Cl : (Fin 1 → ℂ) → Set ℚ}
    (H : f1_CycleParametrization (Fin 1 → ℂ) (Fin 1 → ℂ) Cl) :
    ∃ C : Set (Set (Fin 1 → ℂ)), C.Countable ∧ (∀ Z ∈ C, IsClosedAnalytic (Fin 1 → ℂ) Z) ∧
      {m | (⊤ : Submodule ℚ ℚ) ≤ Submodule.span ℚ (Cl m)} = ⋃₀ C :=
  f1_spread_of_parametrization H ⊤

/-- **Transported effective classes span the transported algebraic classes.** The rational span
of the effective classes of the fibre, moved by `φ m`, is the image under `φ m` of
`algebraicCycleClassSpan` in the Weil degree.
Source: Fulton, *Intersection Theory*, §1.3 (cycles are differences of effective cycles); upstream
`algebraicCycleClassSpan`. -/
theorem f1_span_fibreClasses {M : Type*} (univ : M → g32t_Sixfold) {V : Type*}
    [AddCommGroup V] [Module ℚ V]
    (φ : ∀ m, HQ (univ m).X (2 * f1_weilDegree (univ m)) ≃ₗ[ℚ] V) (m : M) :
    Submodule.span ℚ (f1_fibreClasses univ φ m) =
      (algebraicCycleClassSpan (univ m).X (f1_weilDegree (univ m))).map (φ m).toLinearMap :=
  f1_span_fibreClasses_aux univ φ m

example (P : g32t_Sixfold) :
    Submodule.span ℚ (f1_fibreClasses (fun _ : Unit ↦ P)
      (fun _ ↦ LinearEquiv.refl ℚ (HQ P.X (2 * f1_weilDegree P))) ()) =
      (algebraicCycleClassSpan P.X (f1_weilDegree P)).map
        (LinearEquiv.refl ℚ (HQ P.X (2 * f1_weilDegree P))).toLinearMap :=
  f1_span_fibreClasses _ _ ()

/-- **The fibre adapter.** If `φ m` carries the Weil classes of every fibre onto one subspace `W`
(the Weil classes form a flat sub-local-system, constant in a flat trivialization) and every fibre
is of Weil type, then the Weil classes of `univ m` are algebraic exactly when `W` lies in the span
of the transported effective classes.
Source: Voisin, *Hodge Theory and Complex Algebraic Geometry II*, §3.3.2; van Geemen, LNM 1594
(1994), §5.2 (the Weil classes `W_K = ⋀ⁿ_K H¹` are determined by the `K`-action on `H¹`). -/
theorem f1_weilAlg_iff {M : Type*} (univ : M → g32t_Sixfold) {V : Type*}
    [AddCommGroup V] [Module ℚ V]
    (φ : ∀ m, HQ (univ m).X (2 * f1_weilDegree (univ m)) ≃ₗ[ℚ] V) (W : Submodule ℚ V)
    (hφW : ∀ m (hW : letI := (torusCohomology_cupProductOf (univ m).X).finite
        (univ m).W.IsWeilType),
      (weilClassOf (finiteBetti_abelian (univ m).X) (spec_bettiDeRhamIso_abelian (univ m).X)
        (hodgeDecomposition_of_abelian (univ m).X) (torusCohomology_cupProductOf (univ m).X)
        (univ m).W hW).map (φ m).toLinearMap = W)
    (hWeil : ∀ m, letI := (torusCohomology_cupProductOf (univ m).X).finite
      (univ m).W.IsWeilType)
    (m : M) :
    g32t_WeilAlg (univ m) ↔ W ≤ Submodule.span ℚ (f1_fibreClasses univ φ m) :=
  f1_weilAlg_iff_aux univ φ W hφW hWeil m

/-- On the fibres of the G32 universal family, Weil type comes from membership. -/
example (F : g32m_UniversalFamily) {V : Type*} [AddCommGroup V] [Module ℚ V]
    (φ : ∀ m, HQ (F.univ m).X (2 * f1_weilDegree (F.univ m)) ≃ₗ[ℚ] V) (W : Submodule ℚ V)
    (hφW : ∀ m (hW : letI := (torusCohomology_cupProductOf (F.univ m).X).finite
        (F.univ m).W.IsWeilType),
      (weilClassOf (finiteBetti_abelian (F.univ m).X)
        (spec_bettiDeRhamIso_abelian (F.univ m).X) (hodgeDecomposition_of_abelian (F.univ m).X)
        (torusCohomology_cupProductOf (F.univ m).X) (F.univ m).W hW).map
          (φ m).toLinearMap = W)
    (m : g32m_Domain) :
    g32t_WeilAlg (F.univ m) ↔ W ≤ Submodule.span ℚ (f1_fibreClasses F.univ φ m) :=
  f1_weilAlg_iff F.univ φ W hφW (fun m ↦ (F.member m).isWeilType) m

/-- **The algebraic-Weil locus is a span locus.** The set form of `f1_weilAlg_iff`.
Source: Voisin, *Hodge Theory and Complex Algebraic Geometry II*, §3.3.2. -/
theorem f1_weilAlgLocus_eq {M : Type*} (univ : M → g32t_Sixfold) {V : Type*}
    [AddCommGroup V] [Module ℚ V]
    (φ : ∀ m, HQ (univ m).X (2 * f1_weilDegree (univ m)) ≃ₗ[ℚ] V) (W : Submodule ℚ V)
    (hφW : ∀ m (hW : letI := (torusCohomology_cupProductOf (univ m).X).finite
        (univ m).W.IsWeilType),
      (weilClassOf (finiteBetti_abelian (univ m).X) (spec_bettiDeRhamIso_abelian (univ m).X)
        (hodgeDecomposition_of_abelian (univ m).X) (torusCohomology_cupProductOf (univ m).X)
        (univ m).W hW).map (φ m).toLinearMap = W)
    (hWeil : ∀ m, letI := (torusCohomology_cupProductOf (univ m).X).finite
      (univ m).W.IsWeilType) :
    {m | g32t_WeilAlg (univ m)} = {m | W ≤ Submodule.span ℚ (f1_fibreClasses univ φ m)} :=
  f1_weilAlgLocus_eq_aux univ φ W hφW hWeil

example (F : wtr_UniversalFamily 4 1) {V : Type*} [AddCommGroup V] [Module ℚ V]
    (φ : ∀ m, HQ (F.univ m).X (2 * f1_weilDegree (F.univ m)) ≃ₗ[ℚ] V) (W : Submodule ℚ V)
    (hφW : ∀ m (hW : letI := (torusCohomology_cupProductOf (F.univ m).X).finite
        (F.univ m).W.IsWeilType),
      (weilClassOf (finiteBetti_abelian (F.univ m).X)
        (spec_bettiDeRhamIso_abelian (F.univ m).X) (hodgeDecomposition_of_abelian (F.univ m).X)
        (torusCohomology_cupProductOf (F.univ m).X) (F.univ m).W hW).map
          (φ m).toLinearMap = W) :
    {m | wtr_WeilAlg (F.univ m)} = {m | W ≤ Submodule.span ℚ (f1_fibreClasses F.univ φ m)} :=
  f1_weilAlgLocus_eq F.univ φ W hφW (fun m ↦ (F.member m).polarized.isWeilType)

end HodgeLean.Foundations.Program
