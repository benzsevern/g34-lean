module

public import HodgeLean.Foundations.Library.IntegralHomology.Defs
public import Mathlib.Topology.Instances.AddCircle.Real
import HodgeLean.Foundations.Program.G34Native.CircleWindingPaths
import HodgeLean.Foundations.Program.PrymParabolicSkeletaLemmas
import Mathlib.LinearAlgebra.FreeModule.PID

/-! # Integral first homology of the real torus -/

public noncomputable section

open AlgebraicTopology AlgebraicTopology.Simplicial AlgebraicTopology.Singular
open CategoryTheory Convexity
open HodgeLean.Adapters HodgeLean.Foundations.IntegralHomology
open scoped Simplicial

namespace HodgeLean.Foundations.Program.G34Native.G34PaperHmwcContinuity.G34PaperHmwcB4TorusProofs

private abbrev firstChains (T : Type) [TopologicalSpace T] :=
  (ZChains (TopCat.of T)).sc' 2 1 0

private def edgeClass {T : Type} [TopologicalSpace T] (g : C(unitInterval, T)) :
    (firstChains T).opcycles :=
  (firstChains T).pOpcycles (chainOfSimplex ℤ (b3Rest2_pathSimplex g))

private theorem boundary_triangle {R : Type} [CommRing R] {S : SSet.{0}} (τ : S _⦋2⦌) :
    boundary R 1 (chainOfSimplex R τ) =
      chainOfSimplex R (S.δ 0 τ) - chainOfSimplex R (S.δ 1 τ) +
        chainOfSimplex R (S.δ 2 τ) := by
  rw [boundary_chainOfSimplex, Fin.sum_univ_three]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one, neg_one_sq,
    one_smul, neg_one_smul, sub_eq_add_neg]

private theorem edgeClass_triangle {T : Type} [TopologicalSpace T]
    (f : C(StdSimplex ℝ (Fin 3), T)) :
    let τ := b3Rest2_triSimplex f
    let S := TopCat.toSSet.obj (TopCat.of T)
    edgeClass (simplexPath (S.δ 0 τ)) =
      edgeClass (simplexPath (S.δ 1 τ)) - edgeClass (simplexPath (S.δ 2 τ)) := by
  dsimp only
  let τ := b3Rest2_triSimplex f
  let S := TopCat.toSSet.obj (TopCat.of T)
  let p := (firstChains T).pOpcycles.hom
  have h : p (boundary ℤ 1 (chainOfSimplex ℤ τ)) = 0 := by
    change ((firstChains T).f ≫ (firstChains T).pOpcycles)
      (chainOfSimplex ℤ τ) = 0
    rw [ShortComplex.f_pOpcycles]
    rfl
  rw [boundary_triangle, map_add, map_sub, sub_eq_add_neg] at h
  have edge (i : Fin 3) : edgeClass (simplexPath (S.δ i τ)) =
      p (chainOfSimplex ℤ (S.δ i τ)) := by
    change p (chainOfSimplex ℤ (b3Rest2_pathSimplex (simplexPath (S.δ i τ)))) = _
    rw [b3Rest2_pathSimplex_simplexPath]
  change edgeClass (simplexPath (S.δ 0 τ)) =
    edgeClass (simplexPath (S.δ 1 τ)) - edgeClass (simplexPath (S.δ 2 τ))
  rw [edge 0, edge 1, edge 2]
  apply eq_sub_iff_add_eq.mpr
  calc
    _ = (p (chainOfSimplex ℤ (S.δ 0 τ)) + -p (chainOfSimplex ℤ (S.δ 1 τ)) +
        p (chainOfSimplex ℤ (S.δ 2 τ))) + p (chainOfSimplex ℤ (S.δ 1 τ)) := by abel
    _ = _ := by rw [h, zero_add]

private def radialPath {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (z : E) :
    C(unitInterval, E) :=
  ⟨fun t ↦ (t : ℝ) • z, continuous_subtype_val.smul continuous_const⟩

private theorem edgeClass_cone {T E : Type} [TopologicalSpace T]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (q : C(E, T)) (g : C(unitInterval, E)) :
    edgeClass (q.comp g) =
      edgeClass (q.comp (radialPath (g 1))) - edgeClass (q.comp (radialPath (g 0))) := by
  let w₁ : StdSimplex ℝ (Fin 3) → ℝ := fun w ↦ w.weights 1
  let w₂ : StdSimplex ℝ (Fin 3) → ℝ := fun w ↦ w.weights 2
  let cone : C(StdSimplex ℝ (Fin 3), E) :=
    ⟨fun w ↦ (w₁ w + w₂ w) • g (Set.projIcc 0 1 zero_le_one (w₂ w / (w₁ w + w₂ w))),
      b3Rest2_continuous_cone (StdSimplex.continuous_weights_apply (R := ℝ) (M := Fin 3) 1)
        (StdSimplex.continuous_weights_apply (R := ℝ) (M := Fin 3) 2)
        (fun w ↦ w.weights_nonneg 1) (fun w ↦ w.weights_nonneg 2) g.continuous⟩
  let f := q.comp cone
  let τ := b3Rest2_triSimplex f
  let S := TopCat.toSSet.obj (TopCat.of T)
  have h₀ : simplexPath (S.δ 0 τ) = q.comp g := by
    ext t
    rw [b3Rest2_face f 0 t]
    obtain ⟨⟨_, h₁, h₂⟩, _, _⟩ := b3Rest2_face_weights t
    simp only [f, ContinuousMap.comp_apply, cone, ContinuousMap.coe_mk, w₁, w₂,
      h₁, h₂, sub_add_cancel, div_one, one_smul, Set.projIcc_of_mem _ t.2]
  have h₁ : simplexPath (S.δ 1 τ) = q.comp (radialPath (g 1)) := by
    ext t
    rw [b3Rest2_face f 1 t]
    obtain ⟨_, ⟨_, h₁, h₂⟩, _⟩ := b3Rest2_face_weights t
    simp only [f, ContinuousMap.comp_apply, cone, ContinuousMap.coe_mk, w₁, w₂,
      h₁, h₂, zero_add, radialPath]
    by_cases ht : (t : ℝ) = 0
    · rw [ht, zero_smul, zero_smul]
    · rw [div_self ht, Set.projIcc_right]
      rfl
  have h₂ : simplexPath (S.δ 2 τ) = q.comp (radialPath (g 0)) := by
    ext t
    rw [b3Rest2_face f 2 t]
    obtain ⟨_, _, _, h₁, h₂⟩ := b3Rest2_face_weights t
    simp only [f, ContinuousMap.comp_apply, cone, ContinuousMap.coe_mk, w₁, w₂,
      h₁, h₂, add_zero, zero_div, Set.projIcc_left, radialPath]
    rfl
  have hf := edgeClass_triangle f
  change edgeClass (simplexPath (S.δ 0 τ)) =
    edgeClass (simplexPath (S.δ 1 τ)) - edgeClass (simplexPath (S.δ 2 τ)) at hf
  rwa [h₀, h₁, h₂] at hf

private abbrev Torus (r : ℕ) := UnitAddTorus (Fin r)

private def torusProject (r : ℕ) : C(Fin r → ℝ, Torus r) :=
  ⟨fun z i ↦ unitCircleProjection (z i), continuous_pi fun i ↦
    unitCircleProjection_cover.1.continuous.comp (continuous_apply i)⟩

private def branch {r : ℕ} (z : Torus r) : Fin r → ℝ :=
  fun i ↦ circleBranch 0 (z i)

private def castVector {r : ℕ} (k : Fin r → ℤ) : Fin r → ℝ :=
  fun i ↦ k i

private theorem torusProject_add_int {r : ℕ} (z : Fin r → ℝ) (k : Fin r → ℤ) :
    torusProject r (z + castVector k) = torusProject r z := by
  funext i
  change unitCircleProjection (z i + (k i : ℝ)) = unitCircleProjection (z i)
  have hk : unitCircleProjection (k i : ℝ) = 0 := by
    exact (AddCircle.coe_eq_zero_iff (1 : ℝ)).2 ⟨k i, by simp⟩
  rw [map_add, hk, add_zero]

private def radialClass {r : ℕ} (z : Fin r → ℝ) : (firstChains (Torus r)).opcycles :=
  edgeClass ((torusProject r).comp (radialPath z))

private theorem radialClass_add_int {r : ℕ} (z : Fin r → ℝ) (k : Fin r → ℤ) :
    radialClass (z + castVector k) = radialClass z + radialClass (castVector k) := by
  let g : C(unitInterval, Fin r → ℝ) :=
    ⟨fun t ↦ (t : ℝ) • z + castVector k, by fun_prop⟩
  have hg : (torusProject r).comp g = (torusProject r).comp (radialPath z) :=
    ContinuousMap.ext fun t ↦ torusProject_add_int ((t : ℝ) • z) k
  have h₀ : g 0 = castVector k := by simp [g]
  have h₁ : g 1 = z + castVector k := by simp [g]
  have hc := edgeClass_cone (torusProject r) g
  rw [hg, h₀, h₁] at hc
  exact (eq_sub_iff_add_eq.mp hc).symm

private def latticeClass (r : ℕ) : (Fin r → ℤ) →ₗ[ℤ] (firstChains (Torus r)).opcycles :=
  intLinear
    { toFun := fun k ↦ radialClass (castVector k)
      map_zero' := by
        have h := radialClass_add_int (r := r) 0 0
        have h0 : castVector (0 : Fin r → ℤ) = 0 := by ext i; simp [castVector]
        change radialClass (castVector (0 : Fin r → ℤ)) = 0
        rw [h0]
        rw [h0, add_zero] at h
        exact add_right_cancel (h.symm.trans (zero_add _).symm)
      map_add' := fun k l ↦ by
        have h : castVector (k + l) = castVector k + castVector l := by
          ext i
          exact Int.cast_add (k i) (l i)
        rw [h, radialClass_add_int] }

private def coordinate (r : ℕ) (i : Fin r) : C(Torus r, UnitAddCircle) :=
  ⟨fun z ↦ z i, continuous_apply i⟩

private def winding (r : ℕ) : (firstChains (Torus r)).X₂ →ₗ[ℤ] (Fin r → ℤ) :=
  LinearMap.pi fun i ↦ (circleWindingCocycle (coordinate r i) 0).1

private theorem winding_boundary (r : ℕ) :
    (firstChains (Torus r)).f ≫ ModuleCat.ofHom (winding r) = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro c
  funext i
  exact LinearMap.congr_fun (LinearMap.mem_ker.1 (circleWindingCocycle (coordinate r i) 0).2) c

private def startLift {r : ℕ} (g : C(unitInterval, Torus r)) : C(unitInterval, Fin r → ℝ) :=
  let lift (i : Fin r) := unitCircleProjection_cover.1.liftPath ((coordinate r i).comp g)
    (branch (g 0) i) (circleBranch_projection 0 _).symm
  ⟨fun t i ↦ lift i t, continuous_pi fun i ↦ (lift i).continuous⟩

private theorem startLift_projects {r : ℕ} (g : C(unitInterval, Torus r)) :
    (torusProject r).comp (startLift g) = g := by
  ext t i
  exact congrFun (unitCircleProjection_cover.1.liftPath_lifts _ _ _) t

private theorem startLift_zero {r : ℕ} (g : C(unitInterval, Torus r)) :
    startLift g 0 = branch (g 0) := by
  funext i
  exact unitCircleProjection_cover.1.liftPath_zero _ _ _

private theorem startLift_one {r : ℕ} (g : C(unitInterval, Torus r)) :
    startLift g 1 = branch (g 1) + castVector (winding r (chainOfSimplex ℤ (b3Rest2_pathSimplex g))) := by
  funext i
  let H : C(unitInterval, ℝ) := ⟨fun t ↦ startLift g t i, (continuous_apply i).comp (startLift g).continuous⟩
  have hH (t : unitInterval) : unitCircleProjection (H t) = coordinate r i (g t) :=
    congrFun (DFunLike.congr_fun (startLift_projects g) t) i
  have h := circleWindingCocycle_path (coordinate r i) 0 g H hH
  change (↑(winding r (chainOfSimplex ℤ (b3Rest2_pathSimplex g)) i) : ℝ) =
    startLift g 1 i - startLift g 0 i - branch (g 1) i + branch (g 0) i at h
  rw [startLift_zero] at h
  change startLift g 1 i = branch (g 1) i +
    (↑(winding r (chainOfSimplex ℤ (b3Rest2_pathSimplex g)) i) : ℝ)
  linarith

private theorem boundary_path {R T : Type} [CommRing R] [TopologicalSpace T]
    (g : C(unitInterval, T)) :
    let σ := b3Rest2_pathSimplex g
    let S := TopCat.toSSet.obj (TopCat.of T)
    boundary R 0 (chainOfSimplex R σ) =
      chainOfSimplex R (S.δ 0 σ) - chainOfSimplex R (S.δ 1 σ) := by
  dsimp only
  rw [boundary_chainOfSimplex, Fin.sum_univ_two]
  simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_smul, neg_one_smul,
    sub_eq_add_neg]

private def branchChains (r : ℕ) :
    (firstChains (Torus r)).X₃ →ₗ[ℤ] (firstChains (Torus r)).opcycles :=
  (Finsupp.linearCombination ℤ fun v ↦ radialClass (branch (TopCat.toSSetObj₀Equiv v))).comp
    (chainGroupFinsuppIso ℤ (TopCat.of (Torus r)) 0).toLinearEquiv.toLinearMap

private theorem branchChains_simplex (r : ℕ) (v : (TopCat.toSSet.obj (TopCat.of (Torus r))) _⦋0⦌) :
    branchChains r (chainOfSimplex ℤ v) = radialClass (branch (TopCat.toSSetObj₀Equiv v)) := by
  let T := TopCat.of (Torus r)
  change (Finsupp.linearCombination ℤ fun u ↦ radialClass (branch (TopCat.toSSetObj₀Equiv u)))
    ((chainGroupFinsuppIso ℤ T 0).toLinearEquiv (((TopCat.toSSet.obj T).ιChainComplex
      (R := ModuleCat.of ℤ ℤ) v).hom 1)) = _
  rw [chainGroupFinsuppIso_iota, Finsupp.linearCombination_single]
  exact (firstChains (Torus r)).opcycles.isModule.toMulAction.one_smul _

private theorem pOpcycles_eq (r : ℕ) :
    (firstChains (Torus r)).pOpcycles.hom =
      (branchChains r).comp (firstChains (Torus r)).g.hom +
        (latticeClass r).comp (winding r) := by
  let T := TopCat.of (Torus r)
  let S := TopCat.toSSet.obj T
  let p := (firstChains (Torus r)).pOpcycles.hom
  let f := (branchChains r).comp (firstChains (Torus r)).g.hom +
    (latticeClass r).comp (winding r)
  change p = f
  refine hg8_chain_ext (R := ℤ) (Y := S) (n := 1) p f ?_
  intro σ
  let g := simplexPath σ
  rw [← b3Rest2_pathSimplex_simplexPath σ]
  have hc := edgeClass_cone (torusProject r) (startLift g)
  rw [startLift_projects, startLift_zero, startLift_one] at hc
  change edgeClass g = radialClass (branch (g 1) +
    castVector (winding r (chainOfSimplex ℤ (b3Rest2_pathSimplex g)))) -
    radialClass (branch (g 0)) at hc
  rw [radialClass_add_int] at hc
  change edgeClass g = branchChains r (boundary ℤ 0 (chainOfSimplex ℤ (b3Rest2_pathSimplex g))) +
    radialClass (castVector (winding r (chainOfSimplex ℤ (b3Rest2_pathSimplex g))))
  rw [boundary_path, map_sub, branchChains_simplex, branchChains_simplex,
    hg5_obj0_delta_zero, hg5_obj0_delta_one, b3Rest2_simplexPath_pathSimplex]
  simpa only [add_sub_right_comm] using hc

/-- Coordinate winding embeds integral first homology of the real torus in its integer lattice.
Source: Hatcher, Algebraic Topology (2002), §2.A, the degree-one Hurewicz comparison. -/
theorem firstIntegralHomology_unitAddTorus_free (r : ℕ) :
    Module.Free ℤ (H1 (TopCat.of (UnitAddTorus (Fin r)))) := by
  let C := ZChains (TopCat.of (Torus r))
  let S := firstChains (Torus r)
  let e := ShortComplex.homologyMapIso (C.isoSc' 2 1 0
    (ChainComplex.prev ℕ 1) (ChainComplex.next_nat_succ 0))
  let W := S.descOpcycles (ModuleCat.ofHom (winding r)) (winding_boundary r)
  let w : S.homology →ₗ[ℤ] (Fin r → ℤ) := (S.homologyι ≫ W).hom
  have hi : Function.Injective w := by
    apply (injective_iff_map_eq_zero w).2
    intro x hx
    obtain ⟨c, rfl⟩ := (ModuleCat.epi_iff_surjective S.homologyπ).1 inferInstance x
    have hp : S.homologyι (S.homologyπ c) = S.pOpcycles (S.iCycles c) :=
      ConcreteCategory.congr_hom S.homology_π_ι c
    have hw : winding r (S.iCycles c) = 0 := by
      change W (S.homologyι (S.homologyπ c)) = 0 at hx
      rw [hp, ← ConcreteCategory.comp_apply, S.p_descOpcycles] at hx
      exact hx
    apply (ModuleCat.mono_iff_injective S.homologyι).1 inferInstance
    rw [map_zero, hp]
    change S.pOpcycles.hom (S.iCycles c) = 0
    rw [pOpcycles_eq]
    have hg : S.g (S.iCycles c) = 0 := ConcreteCategory.congr_hom S.iCycles_g c
    change branchChains r (S.g (S.iCycles c)) + latticeClass r (winding r (S.iCycles c)) = 0
    rw [hw, hg, map_zero, map_zero, add_zero]
  letI : Module.Free ℤ (LinearMap.range w) :=
    Module.Free.of_basis ((LinearMap.range w).basisOfPid (Pi.basisFun ℤ (Fin r))).2
  letI : Module.Free ℤ S.homology := Module.Free.of_equiv (LinearEquiv.ofInjective w hi).symm
  exact Module.Free.of_equiv e.toLinearEquiv.symm

end HodgeLean.Foundations.Program.G34Native.G34PaperHmwcContinuity.G34PaperHmwcB4TorusProofs

#print axioms HodgeLean.Foundations.Program.G34Native.G34PaperHmwcContinuity.G34PaperHmwcB4TorusProofs.firstIntegralHomology_unitAddTorus_free
