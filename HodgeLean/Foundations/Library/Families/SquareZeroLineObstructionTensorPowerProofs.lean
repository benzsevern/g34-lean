module

public import HodgeLean.Foundations.Library.Families.WeilModuliSmallLiftLineObstruction
public import HodgeLean.Ported.NYLL.SchemeTheory.Modules.Tensor.TensorPowerFrames
import HodgeLean.Ported.NYLL.SchemeTheory.Modules.Tensor.TensorSectionNaturality
import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing

open AlgebraicGeometry CategoryTheory TopologicalSpace

universe u

namespace HodgeLean.Foundations.Library.Families.SquareZeroLineObstructionTensorPower

open WeilModuliSmallLiftLineObstruction

open Scheme.Modules Scheme.Modules.GlueOfCocycle

/-- Power every transition function on the same cover. -/
@[expose] public noncomputable def pointwisePow {X : Scheme.{u}} {I : Type u} {U : I → X.Opens}
    (c : UnitCocycle U) (k : ℕ) : UnitCocycle U where
  u i j := c.u i j ^ k
  refl i := by rw [c.refl, one_pow]
  cocycle i j l := by
    simp only [map_pow, ← mul_pow, c.cocycle]

private theorem tensorPow_frameTransitions {X : Scheme.{u}} {M : X.Modules} {I : Type u}
    {U : I → X.Opens} {a : ∀ i, Γ(M, U i)} {c : UnitCocycle U}
    (h : FrameTransitions a c) (k : ℕ) :
    FrameTransitions (fun i => tensorPowSection (a i) k) (pointwisePow c k) := by
  intro i j
  have hij := h i j
  change (M.tensorPow k).presheaf.map (homOfLE inf_le_right).op (tensorPowSection (a j) k) =
    c.u i j ^ k •
      (M.tensorPow k).presheaf.map (homOfLE inf_le_left).op (tensorPowSection (a i) k)
  rw [map_tensorPowSection, map_tensorPowSection, hij, tensorPowSection_smul_monoidalV2]

private theorem section_mul_self_eq_zero {X X₀ : Scheme.{u}} (r : X₀ ⟶ X)
    [IsClosedImmersion r] (hr : r.ker ^ 2 = ⊥) (U : X.Opens)
    (z : Γ(X, U)) (hz : (r.app U).hom z = 0) : z * z = 0 := by
  obtain ⟨S, hS, hU⟩ := Opens.isBasis_iff_cover.mp X.isBasis_affineOpens U
  let V : S → X.Opens := Subtype.val
  have hcover : U = iSup V := hU.trans (sSup_eq_iSup' S)
  let hVU (i : S) : V i ≤ U := hcover.ge.trans' (le_iSup V i)
  apply TopCat.Sheaf.eq_of_locally_eq' X.sheaf V U (fun i => homOfLE (hVU i)) hcover.le
  intro i
  change rO (hVU i) (z * z) = rO (hVU i) 0
  rw [map_mul, map_zero]
  let W : X.affineOpens := ⟨V i, hS i.2⟩
  have hsq := congrArg (fun J : X.IdealSheafData => J.ideal W) hr
  change (r.ker.ideal W) ^ 2 = (⊥ : Ideal Γ(X, V i)) at hsq
  rw [r.ker_apply, pow_two] at hsq
  have hmem : rO (hVU i) z ∈ RingHom.ker (r.app (V i)).hom := by
    change (r.app (V i)).hom (rO (hVU i) z) = 0
    rw [show (r.app (V i)).hom (rO (hVU i) z) =
        rO (show r ⁻¹ᵁ V i ≤ r ⁻¹ᵁ U from fun _ hx => hVU i hx) ((r.app U).hom z) from
      ConcreteCategory.congr_hom (r.naturality (homOfLE (hVU i)).op) z, hz, map_zero]
  have hzsq := Ideal.mul_mem_mul hmem hmem
  rw [hsq] at hzsq
  exact Ideal.mem_bot.mp hzsq

private theorem pow_sub_one_of_square_zero {R : Type*} [CommRing R] (c : R)
    (hc : (c - 1) * (c - 1) = 0) (k : ℕ) : c ^ k - 1 = k • (c - 1) := by
  let z := c - 1
  have hz : z * z = 0 := hc
  have hpow (n : ℕ) : (1 + z) ^ n = 1 + (n : R) * z := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, ih, Nat.cast_succ]
      calc
        (1 + (n : R) * z) * (1 + z) = 1 + ((n : R) + 1) * z + (n : R) * (z * z) := by ring
        _ = 1 + ((n : R) + 1) * z := by rw [hz, mul_zero, add_zero]
  change c ^ k - 1 = k • z
  have heq : 1 + z = c := by
    change 1 + (c - 1) = c
    rw [add_comm, sub_add_cancel]
  calc
    c ^ k - 1 = (1 + z) ^ k - 1 := by rw [heq]
    _ = k • z := by rw [hpow, add_comm (1 : R), add_sub_cancel_right, nsmul_eq_mul]

public theorem squareZero_lineIso_obstruction_tensorPow_aux
    {X X₀ : Scheme.{u}} (r : X₀ ⟶ X) [IsClosedImmersion r] (hr : r.ker ^ 2 = ⊥)
    {M N : X.Modules} {I : Type u} {U : I → X.Opens}
    {a : ∀ i, Γ(M, U i)} {b : ∀ i, Γ(N, U i)}
    (ha : ∀ i, IsFrameOn (a i) (U i)) (hb : ∀ i, IsFrameOn (b i) (U i))
    {cM cN c : UnitCocycle U}
    (hM : FrameTransitions a cM) (hN : FrameTransitions b cN)
    (hc : ∀ i j, c.u i j * cN.u i j = cM.u i j)
    (hred : ∀ i j, (r.app (U i ⊓ U j)).hom (c.u i j) = 1) (k : ℕ) :
    ∃ cM' cN' c' : UnitCocycle U,
      FrameTransitions (fun i => tensorPowSection (a i) k) cM' ∧
      FrameTransitions (fun i => tensorPowSection (b i) k) cN' ∧
      (∀ i j, c'.u i j * cN'.u i j = cM'.u i j) ∧
      (∀ i j, (r.app (U i ⊓ U j)).hom (c'.u i j) = 1) ∧
      ∀ i j, c'.u i j - 1 = k • (c.u i j - 1) := by
  refine ⟨pointwisePow cM k, pointwisePow cN k, pointwisePow c k,
    tensorPow_frameTransitions hM k, tensorPow_frameTransitions hN k, ?_, ?_, ?_⟩
  · intro i j
    change c.u i j ^ k * cN.u i j ^ k = cM.u i j ^ k
    rw [← mul_pow, hc]
  · intro i j
    change (r.app (U i ⊓ U j)).hom (c.u i j ^ k) = 1
    rw [map_pow, hred, one_pow]
  · intro i j
    change c.u i j ^ k - 1 = k • (c.u i j - 1)
    have hz : (r.app (U i ⊓ U j)).hom (c.u i j - 1) = 0 := by
      rw [map_sub, hred, map_one, sub_self]
    exact pow_sub_one_of_square_zero _ (section_mul_self_eq_zero r hr _ _ hz) k

end HodgeLean.Foundations.Library.Families.SquareZeroLineObstructionTensorPower
