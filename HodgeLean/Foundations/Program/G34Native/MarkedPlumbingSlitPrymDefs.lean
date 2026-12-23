module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.MarkedPlumbingDiagonalDataDefs
public import HodgeLean.Foundations.Program.G34Native.MarkedRootPlumbing
public import HodgeLean.Foundations.Program.RelativeTorusVHSDefs

@[expose] public section

noncomputable section

open HodgeLean.RealDefs

namespace HodgeLean.Foundations.Program.G34Native.MarkedPlumbingSlitPrym

local notation "Slit" e => marked_smoothing_domain (markedRootPlumbingChart e)
local notation "Prym⟦" e ", " he "⟧" => markedPlumbingTransportedPrymFamily e he
local notation "Cover⟦" e ", " he ", " t "⟧" => GeometricPrymFamily.cover (Prym⟦e, he⟧) t
local notation "Factor⟦" e ", " he ", " t "⟧" => GeometricPrymFamily.factor (Prym⟦e, he⟧) t

/-- Send the boundary slit into the actual powered plumbing chart.
Source: `marked_root_plumbing_radius_mem`. -/
def chartPoint (e : Fin 17 → ℕ) (b : boundary_punctured 17)
    (hb : ∀ j, 0 < (b.val j).re) : Slit e :=
  ⟨fun j ↦ (markedRootPlumbingRadius : ℂ) * b.val j, marked_root_plumbing_radius_mem e b hb⟩

example (e : Fin 17 → ℕ) (b : boundary_punctured 17) (hb : ∀ j, 0 < (b.val j).re) :
    (chartPoint e b hb).val = fun j ↦ (markedRootPlumbingRadius : ℂ) * b.val j :=
  rfl

/-- The ambient intersection form of the transported compact covering curve.
Source: `CurveFactorData.intersection` and `markedPlumbingTransportedPrymFamily`. -/
def ambientForm (e : Fin 17 → ℕ) (he : ∀ j, 0 < e j) (t : Slit e) :
    LinearMap.BilinForm ℤ (b3_periodLattice ℂ (Cover⟦e, he, t⟧).C) :=
  (Factor⟦e, he, t⟧).intersection

example (e : Fin 17 → ℕ) (he : ∀ j, 0 < e j) (t : Slit e) :
    b3_IsIntersectionForm ℂ (ambientForm e he t) :=
  (Factor⟦e, he, t⟧).intersection_spec

/-- Integral homology of the primitive factor inside the same curve's periods.
Source: `CurveFactorData.lattice`. -/
abbrev Homology (e : Fin 17 → ℕ) (he : ∀ j, 0 < e j) (t : Slit e) :=
  (Factor⟦e, he, t⟧).lattice (Cover⟦e, he, t⟧)

example (e : Fin 17 → ℕ) (he : ∀ j, 0 < e j) (t : Slit e) :
    Module.finrank ℤ (Homology e he t) = 16 :=
  (Prym⟦e, he⟧).rank t

/-- Restrict the ambient intersection form to the saturated periods.
Source: `projectorQ` and `CurveFactorData.lattice`. -/
def form (e : Fin 17 → ℕ) (he : ∀ j, 0 < e j) (t : Slit e) :
    LinearMap.BilinForm ℤ (Homology e he t) :=
  projectorQ (b4_groupEnd ℂ (C := (Cover⟦e, he, t⟧).C) (Factor⟦e, he, t⟧).coefficient)
    (Factor⟦e, he, t⟧).denominator (ambientForm e he t)

example (e : Fin 17 → ℕ) (he : ∀ j, 0 < e j) (t : Slit e) (x y : Homology e he t) :
    form e he t x y = ambientForm e he t x.val y.val :=
  rfl

/-- The fibrewise period filtration pulled back along the saturated inclusion.
Source: `CurveFactorData.filtration` and `projectorF`. -/
def filtration (e : Fin 17 → ℕ) (he : ∀ j, 0 < e j) (t : Slit e) :=
  (Factor⟦e, he, t⟧).filtration (Cover⟦e, he, t⟧)

example (e : Fin 17 → ℕ) (he : ∀ j, 0 < e j) (t : Slit e) :
    filtration e he t = (Factor⟦e, he, t⟧).filtration (Cover⟦e, he, t⟧) :=
  rfl

/-- Cast the integral characters of the saturated periods into rational cohomology.
Source: `torus_integralCharacters_flat` and its integral character construction. -/
def integralLattice (e : Fin 17 → ℕ) (he : ∀ j, 0 < e j) (t : Slit e) :
    Submodule ℤ (b2b_dual (Homology e he t)) :=
  LinearMap.range
    ({ toFun := fun x ↦ (Algebra.linearMap ℤ ℚ).comp x
       map_add' := fun x y ↦ LinearMap.ext fun l ↦
         (Algebra.linearMap ℤ ℚ).map_add (x l) (y l)
       map_smul' := fun n x ↦ LinearMap.ext fun l ↦
         (Algebra.linearMap ℤ ℚ).map_smul n (x l) } :
      (Homology e he t →ₗ[ℤ] ℤ) →ₗ[ℤ] b2b_dual (Homology e he t))

example (e : Fin 17 → ℕ) (he : ∀ j, 0 < e j) (t : Slit e)
    (x : Homology e he t →ₗ[ℤ] ℤ) :
    (Algebra.linearMap ℤ ℚ).comp x ∈ integralLattice e he t :=
  ⟨x, rfl⟩

/-- Betti comparison in the period coordinates of the actual saturated factor.
Source: `CurveFactorData.h1` and the identification of additive and integral-linear maps. -/
def compare (e : Fin 17 → ℕ) (he : ∀ j, 0 < e j) (t : Slit e) :
    b2b_dual (Homology e he t) ≃ₗ[ℚ] HQ ((Prym⟦e, he⟧).toPrymFamily.fiber t).X 1 :=
  ({ toFun := LinearMap.toAddMonoidHom
     invFun := AddMonoidHom.toIntLinearMap
     left_inv := fun x ↦ LinearMap.ext fun _ ↦ rfl
     right_inv := fun x ↦ AddMonoidHom.ext fun _ ↦ rfl
     map_add' := fun _ _ ↦ rfl
     map_smul' := fun _ _ ↦ rfl } :
    b2b_dual (Homology e he t) ≃ₗ[ℚ] (Homology e he t →+ ℚ)).trans
    ((Factor⟦e, he, t⟧).h1 (Cover⟦e, he, t⟧)).symm

example (e : Fin 17 → ℕ) (he : ∀ j, 0 < e j) (t : Slit e)
    (x : b2b_dual (Homology e he t)) :
    (Factor⟦e, he, t⟧).h1 (Cover⟦e, he, t⟧) (compare e he t x) = x.toAddMonoidHom :=
  LinearEquiv.apply_symm_apply _ _

/-- Transport a full-base rational character to the slit Betti fibre.
Source: `compare` and precomposition with the inverse integral marking. -/
def cmp (e : Fin 17 → ℕ) (he : ∀ j, 0 < e j)
    (L : b2_LatticeLocalSystem (boundary_punctured 17))
    (mark : ∀ b hb, L.fiber b ≃+ Homology e he (chartPoint e b hb))
    (b : boundary_punctured 17) (hb : ∀ j, 0 < (b.val j).re) :
    b2b_dual (L.fiber b) ≃ₗ[ℚ] HQ ((Prym⟦e, he⟧).toPrymFamily.fiber (chartPoint e b hb)).X 1 :=
  ({ toFun := fun x ↦ x.comp (mark b hb).symm.toIntLinearEquiv.toLinearMap
     invFun := fun x ↦ x.comp (mark b hb).toIntLinearEquiv.toLinearMap
     left_inv := fun x ↦ LinearMap.ext fun l ↦ congrArg x ((mark b hb).symm_apply_apply l)
     right_inv := fun x ↦ LinearMap.ext fun l ↦ congrArg x ((mark b hb).apply_symm_apply l)
     map_add' := fun _ _ ↦ rfl
     map_smul' := fun _ _ ↦ rfl } :
    b2b_dual (L.fiber b) ≃ₗ[ℚ] b2b_dual (Homology e he (chartPoint e b hb))).trans
    (compare e he (chartPoint e b hb))

set_option maxHeartbeats 400000 in
example (e : Fin 17 → ℕ) (he : ∀ j, 0 < e j)
    (L : b2_LatticeLocalSystem (boundary_punctured 17))
    (mark : ∀ b hb, L.fiber b ≃+ Homology e he (chartPoint e b hb))
    (b : boundary_punctured 17) (hb : ∀ j, 0 < (b.val j).re)
    (x : b2b_dual (L.fiber b)) (l : L.fiber b) :
    ((compare e he (chartPoint e b hb)).symm (cmp e he L mark b hb x)) (mark b hb l) = x l := by
  let c := compare e he (chartPoint e b hb)
  let y := x.comp (mark b hb).symm.toIntLinearEquiv.toLinearMap
  change (c.symm (c y)) (mark b hb l) = _
  exact (congrArg (fun z : b2b_dual (Homology e he (chartPoint e b hb)) ↦ z (mark b hb l))
    (c.symm_apply_apply y)).trans (congrArg x ((mark b hb).symm_apply_apply l))

end HodgeLean.Foundations.Program.G34Native.MarkedPlumbingSlitPrym
