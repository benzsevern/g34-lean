module

public import HodgeLean.Foundations.Program.PeriodBoundary.BoundaryCoverMarking

@[expose] public section

/-! # Flat field operators in the retained cover marking -/
noncomputable section
open scoped TensorProduct
namespace HodgeLean.Foundations.Program

variable {B C : Type*} [TopologicalSpace B] [TopologicalSpace C]
    [SimplyConnectedSpace C]

/-- A flat rational endomorphism commutes with the retained rational marking.
Apply this to each scalar of a flat field action.
Source: Griffiths, *Periods of integrals III*, Publ. Math. IHÉS 38 (1970), §1;
Schmid, Invent. Math. 22 (1973), §4.
-/
theorem boundary_marking_flatEnd (L : d1_LocalSystem B) (q : C(C, B))
    (J : ∀ b, Module.End ℚ (L.fiber b))
    (hJ : ∀ {b d} (γ : Path.Homotopic.Quotient b d) (x : L.fiber b),
      L.transport γ (J b x) = J d (L.transport γ x))
    (c₀ c : C) (x : L.fiber (q c)) :
    boundary_coverMarking L q c₀ c (J (q c) x) =
      J (q c₀) (boundary_coverMarking L q c₀ c x) :=
  hJ _ x

/-- The same flat-field comparison after complexification, retaining both eigenspaces.
Source: Griffiths, *Periods of integrals III*, Publ. Math. IHÉS 38 (1970), §1.
-/
theorem boundary_marking_flatEnd_complex (L : d1_LocalSystem B) (q : C(C, B))
    (J : ∀ b, Module.End ℚ (L.fiber b))
    (hJ : ∀ {b d} (γ : Path.Homotopic.Quotient b d) (x : L.fiber b),
      L.transport γ (J b x) = J d (L.transport γ x))
    (c₀ c : C) (x : L.cFiber (q c)) :
    LinearEquiv.baseChange ℚ ℂ _ _ (boundary_coverMarking L q c₀ c)
        ((J (q c)).baseChange ℂ x) =
      (J (q c₀)).baseChange ℂ
        (LinearEquiv.baseChange ℚ ℂ _ _ (boundary_coverMarking L q c₀ c) x) := by
  induction x using TensorProduct.inductionOn with
  | tmul a x =>
    simp only [LinearMap.baseChange_tmul, LinearEquiv.baseChange_tmul,
      boundary_marking_flatEnd L q J hJ]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- Stability of an actual Hodge step under a flat operator is retained in the fixed marking.
Source: Griffiths, *Periods of integrals III*, Publ. Math. IHÉS 38 (1970), §1.
-/
theorem boundary_marking_stable_subspace (L : d1_LocalSystem B) (q : C(C, B))
    (J : ∀ b, Module.End ℚ (L.fiber b))
    (hJ : ∀ {b d} (γ : Path.Homotopic.Quotient b d) (x : L.fiber b),
      L.transport γ (J b x) = J d (L.transport γ x))
    (c₀ c : C) (F : Submodule ℂ (L.cFiber (q c)))
    (hF : ∀ x ∈ F, (J (q c)).baseChange ℂ x ∈ F) :
    ∀ x ∈ F.map (LinearEquiv.baseChange ℚ ℂ _ _
      (boundary_coverMarking L q c₀ c)).toLinearMap,
      (J (q c₀)).baseChange ℂ x ∈ F.map
        (LinearEquiv.baseChange ℚ ℂ _ _ (boundary_coverMarking L q c₀ c)).toLinearMap := by
  intro x hx
  obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.mp hx
  exact Submodule.mem_map.mpr ⟨(J (q c)).baseChange ℂ y, hF y hy,
    boundary_marking_flatEnd_complex L q J hJ c₀ c y⟩

end HodgeLean.Foundations.Program
