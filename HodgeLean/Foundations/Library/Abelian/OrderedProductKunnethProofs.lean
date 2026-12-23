module

public import HodgeLean.Foundations.Library.Abelian.OrderedProductKunnethDefs
public import HodgeLean.Adapters.F1575Products
import HodgeLean.Foundations.Program.CycleFoundationsFiniteCohomology
import Mathlib.LinearAlgebra.TensorProduct.Pi
import HodgeLean.Adapters.AbelianHomPullbackDegrees

@[expose] public section

/-! # Proofs for torus classes on an ordered product (`OrderedProductKunneth`) -/

noncomputable section

open CategoryTheory AlgebraicGeometry HodgeLean.RealDefs HodgeLean.Adapters
open scoped TensorProduct

namespace HodgeLean.Foundations.OrderedProductKunneth

set_option maxHeartbeats 400000 in
set_option maxRecDepth 4000 in
/-- The degree-one marking of the ordered product is bijective (degree-one Künneth).
Source: `cfd_oneMap_product_bijective`; Mathlib `TensorProduct.piRight`. -/
theorem orderedProduct_one_bijective {r : ℕ} (A : Fin r → AbelianQuotient.Variety) :
    Function.Bijective (orderedProduct_one A) := by
  let X := fun j => (A j).X
  let f := Program.cfd_oneMap r X (Program.cfd_product r X) (Program.cfd_proj r X)
  let e := TensorProduct.piRight ℚ ℂ ℂ (fun j => HQ (X j) 1)
  have hcomp : orderedProduct_one A ∘ₗ e.toLinearMap = f.baseChange ℂ := by
    apply TensorProduct.AlgebraTensorModule.ext
    intro a v
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, e, TensorProduct.piRight_apply,
      TensorProduct.piRightHom_tmul, orderedProduct_one, f, X, Program.cfd_oneMap,
      LinearMap.sum_apply, LinearMap.proj_apply, LinearMap.baseChange_tmul,
      TensorProduct.tmul_sum]
  let eQ := LinearEquiv.ofBijective f (Program.cfd_oneMap_product_bijective r X)
  have hbase : Function.Bijective (f.baseChange ℂ) :=
    (LinearEquiv.baseChange ℚ ℂ _ _ eQ).bijective
  rw [← hcomp] at hbase
  exact (Function.Bijective.of_comp_iff _ e.bijective).mp hbase

set_option maxHeartbeats 400000 in
set_option maxRecDepth 8000 in
/-- On a homogeneous element, the torus class is the torus map of the pushed exterior class.
Source: `f1575ExteriorCohomology_eq_baseChange`, Mathlib `DirectSum.decompose_of_mem_same`. -/
theorem orderedProduct_classOf_eq_torus {r : ℕ} (A : Fin r → AbelianQuotient.Variety) (n : ℕ)
    (z : ExteriorAlgebra ℂ (∀ j, ℂ ⊗[ℚ] HQ (A j).X 1))
    (hz : z ∈ ⋀[ℂ]^n (∀ j, ℂ ⊗[ℚ] HQ (A j).X 1)) :
    orderedProduct_classOf A n z =
      f1575ExteriorCohomology (torusCohomology_cupProductOf (orderedProductVariety A).X) n
        (exteriorPower.map n (orderedProduct_one A) ⟨z, hz⟩) := by
  have hd : DirectSum.decompose (fun n : ℕ => ⋀[ℂ]^n (∀ j, ℂ ⊗[ℚ] HQ (A j).X 1)) z n =
      ⟨z, hz⟩ := Subtype.ext (DirectSum.decompose_of_mem_same _ hz)
  simp only [orderedProduct_classOf, hd]
  exact (f1575ExteriorCohomology_eq_baseChange _ n _).symm

/-- Naturality of the exterior base-change equivalence in the rational map.
Source: `HodgeBlocks.WeilAction.exteriorPowerBaseChangeEquiv_tmul`,
`HodgeBlocks.complexifyWedge_ιMulti`. -/
theorem exteriorPowerBaseChangeEquiv_map {V W : Type*} [AddCommGroup V] [Module ℚ V]
    [Module.Finite ℚ V] [AddCommGroup W] [Module ℚ W] [Module.Finite ℚ W] (g : V →ₗ[ℚ] W)
    (n : ℕ) (y : ℂ ⊗[ℚ] ⋀[ℚ]^n V) :
    HodgeBlocks.WeilAction.exteriorPowerBaseChangeEquiv n
        ((exteriorPower.map n g).baseChange ℂ y) =
      exteriorPower.map n (g.baseChange ℂ)
        (HodgeBlocks.WeilAction.exteriorPowerBaseChangeEquiv n y) := by
  have hw : (HodgeBlocks.complexifyWedge n).comp (exteriorPower.map n g) =
      ((exteriorPower.map n (g.baseChange ℂ)).restrictScalars ℚ).comp
        (HodgeBlocks.complexifyWedge n) := by
    apply exteriorPower.linearMap_ext
    apply AlternatingMap.ext
    intro v
    simp only [LinearMap.compAlternatingMap_apply, LinearMap.comp_apply,
      LinearMap.restrictScalars_apply, exteriorPower.map_apply_ιMulti,
      HodgeBlocks.complexifyWedge_ιMulti, Function.comp_def, LinearMap.baseChange_tmul]
  induction y using TensorProduct.induction_on with
  | zero => rw [map_zero, LinearEquiv.map_zero, LinearEquiv.map_zero, map_zero]
  | tmul c w =>
    rw [LinearMap.baseChange_tmul, TensorProduct.tmul_eq_smul_one_tmul c,
      TensorProduct.tmul_eq_smul_one_tmul c w, LinearEquiv.map_smul, LinearEquiv.map_smul,
      map_smul, HodgeBlocks.WeilAction.exteriorPowerBaseChangeEquiv_tmul,
      HodgeBlocks.WeilAction.exteriorPowerBaseChangeEquiv_tmul]
    exact congrArg (c • ·) (LinearMap.congr_fun hw w)
  | add y z hy hz => rw [map_add, LinearEquiv.map_add, LinearEquiv.map_add, hy, hz, map_add]

set_option maxHeartbeats 400000 in
set_option maxRecDepth 4000 in
/-- Naturality of the complexified torus map under pullback along a morphism of abelian
varieties.
Source: Hatcher, Algebraic Topology (2002), §3.2 (naturality of the cup product);
`spec_homPullback_cupWedgeMap`, `f1575ExteriorCohomology_eq_baseChange`. -/
theorem f1575ExteriorCohomology_homPullback {X Y : Over (Spec ↧ℂ)} [GrpObj X]
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom] [GrpObj Y] [IsIntegral Y.left]
    [Smooth Y.hom] [IsProjective Y.hom] (f : Y ⟶ X) (k : ℕ) (v : ⋀[ℂ]^k (ℂ ⊗[ℚ] HQ X 1)) :
    (homPullback f k).baseChange ℂ
        (f1575ExteriorCohomology (torusCohomology_cupProductOf X) k v) =
      f1575ExteriorCohomology (torusCohomology_cupProductOf Y) k
        (exteriorPower.map k ((homPullback f 1).baseChange ℂ) v) := by
  letI := (torusCohomology_cupProductOf X).finite
  letI := (torusCohomology_cupProductOf Y).finite
  rw [f1575ExteriorCohomology_eq_baseChange, f1575ExteriorCohomology_eq_baseChange]
  obtain ⟨y, rfl⟩ := (HodgeBlocks.WeilAction.exteriorPowerBaseChangeEquiv
    (V := HQ X 1) k).surjective v
  rw [← exteriorPowerBaseChangeEquiv_map, LinearEquiv.symm_apply_apply,
    LinearEquiv.symm_apply_apply, ← LinearMap.comp_apply, ← LinearMap.baseChange_comp,
    spec_homPullback_cupWedgeMap, LinearMap.baseChange_comp, LinearMap.comp_apply]

set_option maxHeartbeats 400000 in
set_option maxRecDepth 4000 in
/-- The torus map on the wedge of complexified rational vectors is the complexified cup-wedge
class.
Source: `f1575ExteriorCohomology_eq_baseChange`, `HodgeBlocks.complexifyWedge_ιMulti`. -/
theorem f1575ExteriorCohomology_ιMulti_tmul {X : Over (Spec ↧ℂ)} [GrpObj X]
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom] (n : ℕ) (e : Fin n → HQ X 1) :
    f1575ExteriorCohomology (torusCohomology_cupProductOf X) n
        (exteriorPower.ιMulti ℂ n (fun i => (1 : ℂ) ⊗ₜ[ℚ] e i)) =
      (1 : ℂ) ⊗ₜ[ℚ] (cupProductOf X).cupWedgeMap n (exteriorPower.ιMulti ℚ n e) := by
  letI := (torusCohomology_cupProductOf X).finite
  rw [f1575ExteriorCohomology_eq_baseChange, ← HodgeBlocks.complexifyWedge_ιMulti,
    ← HodgeBlocks.WeilAction.exteriorPowerBaseChangeEquiv_tmul, LinearEquiv.symm_apply_apply,
    LinearMap.baseChange_tmul]

/-- The marking restricted to the `j`-th summand is the pullback along the `j`-th projection.
Source: `orderedProduct_one`. -/
theorem orderedProduct_one_comp_single {r : ℕ} (A : Fin r → AbelianQuotient.Variety)
    (j : Fin r) :
    orderedProduct_one A ∘ₗ LinearMap.single ℂ (fun i => ℂ ⊗[ℚ] HQ (A i).X 1) j =
      (homPullback (Program.cfd_proj r (fun i => (A i).X) j) 1).baseChange ℂ := by
  apply LinearMap.ext
  intro v
  simp only [orderedProduct_one, LinearMap.comp_apply, LinearMap.sum_apply,
    LinearMap.proj_apply, LinearMap.single_apply]
  rw [Finset.sum_eq_single j (fun i _ hij => by rw [Pi.single_eq_of_ne hij, map_zero])
    (fun h => absurd (Finset.mem_univ j) h), Pi.single_eq_same]

set_option maxHeartbeats 400000 in
set_option maxRecDepth 8000 in
/-- The unit of the exterior algebra has the unit class in degree zero.
Source: `CupProduct.cupWedgeMap_zero`, `f1575ExteriorCohomology_ιMulti_tmul`. -/
theorem orderedProduct_classOf_one {r : ℕ} (A : Fin r → AbelianQuotient.Variety) :
    orderedProduct_classOf A 0 1 = (1 : ℂ) ⊗ₜ[ℚ] unitClass (orderedProductVariety A).X := by
  have hone : (⟨1, SetLike.one_mem_graded (fun i : ℕ => ⋀[ℂ]^i (∀ j, ℂ ⊗[ℚ] HQ (A j).X 1))⟩ :
      ⋀[ℂ]^0 (∀ j, ℂ ⊗[ℚ] HQ (A j).X 1)) = exteriorPower.ιMulti ℂ 0 Fin.elim0 :=
    Subtype.ext (ExteriorAlgebra.ιMulti_zero_apply _).symm
  rw [orderedProduct_classOf_eq_torus A 0 1
    (SetLike.one_mem_graded (fun i : ℕ => ⋀[ℂ]^i (∀ j, ℂ ⊗[ℚ] HQ (A j).X 1))), hone,
    exteriorPower.map_apply_ιMulti]
  have hv : (orderedProduct_one A ∘ Fin.elim0 : Fin 0 → _) =
      fun i => (1 : ℂ) ⊗ₜ[ℚ] (Fin.elim0 i : HQ (orderedProductVariety A).X 1) :=
    Subsingleton.elim _ _
  rw [hv]
  exact (f1575ExteriorCohomology_ιMulti_tmul 0 Fin.elim0).trans
    (congrArg _ (CupProduct.cupWedgeMap_zero _))

set_option maxRecDepth 8000 in
theorem orderedProduct_classOf_cupC_aux {r : ℕ} (A : Fin r → AbelianQuotient.Variety)
    {a b c : ℕ} (h : a + b = c) (z w : ExteriorAlgebra ℂ (∀ j, ℂ ⊗[ℚ] HQ (A j).X 1))
    (hz : z ∈ ⋀[ℂ]^a (∀ j, ℂ ⊗[ℚ] HQ (A j).X 1))
    (hw : w ∈ ⋀[ℂ]^b (∀ j, ℂ ⊗[ℚ] HQ (A j).X 1)) :
    (cupProductOf (orderedProductVariety A).X).cupC h (orderedProduct_classOf A a z)
        (orderedProduct_classOf A b w) =
      orderedProduct_classOf A c (z * w) := by
  subst h
  rw [orderedProduct_classOf_eq_torus A a z hz, orderedProduct_classOf_eq_torus A b w hw,
    orderedProduct_classOf_eq_torus A (a + b) (z * w) (SetLike.mul_mem_graded hz hw)]
  refine (f1575ExteriorCohomology_wedge
    (torusCohomology_cupProductOf (orderedProductVariety A).X) a b _ _).symm.trans ?_
  congr 1
  apply Subtype.ext
  change (exteriorPower.map a (orderedProduct_one A) ⟨z, hz⟩).1 *
      (exteriorPower.map b (orderedProduct_one A) ⟨w, hw⟩).1 =
    (exteriorPower.map (a + b) (orderedProduct_one A) ⟨z * w, SetLike.mul_mem_graded hz hw⟩).1
  rw [exteriorPower.coe_map, exteriorPower.coe_map, exteriorPower.coe_map]
  exact (map_mul _ _ _).symm

set_option maxRecDepth 8000 in
theorem orderedProduct_classOf_ne_zero_aux {r : ℕ} (A : Fin r → AbelianQuotient.Variety)
    {c : ℕ} (z : ExteriorAlgebra ℂ (∀ j, ℂ ⊗[ℚ] HQ (A j).X 1))
    (hz : z ∈ ⋀[ℂ]^c (∀ j, ℂ ⊗[ℚ] HQ (A j).X 1)) (hz0 : z ≠ 0) :
    orderedProduct_classOf A c z ≠ 0 := by
  rw [orderedProduct_classOf_eq_torus A c z hz]
  intro h0
  apply hz0
  have h1 := (f1575ExteriorCohomology
    (torusCohomology_cupProductOf (orderedProductVariety A).X) c).injective
      (h0.trans (LinearEquiv.map_zero _).symm)
  have h2 := exteriorPower.map_injective_field (n := c)
    (orderedProduct_one_bijective A).injective (h1.trans (map_zero _).symm)
  exact congrArg Subtype.val h2

end HodgeLean.Foundations.OrderedProductKunneth
