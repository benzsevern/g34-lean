module

public import HodgeLean.Foundations.Motives.CorrespondenceExteriorPort.NormalConeB5ExteriorNormal
public import Mathlib.Topology.Algebra.Module.Equiv.Prod

@[expose] public section

/-! # Exterior product normalization helpers
-/


noncomputable section
namespace HodgeLean.Adapters

def a3b5_appendCoordinatesEquiv (r s : ℕ) :
    ((Fin r → ℂ) × (Fin s → ℂ)) ≃L[ℂ] (Fin (r + s) → ℂ) :=
  LinearEquiv.toContinuousLinearEquiv
    { toEquiv := Fin.appendEquiv r s
      map_add' := by
        intro x y
        ext i
        refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp
      map_smul' := by
        intro t x
        ext i
        refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp }

def a3b5_productChart {M N : Type} [TopologicalSpace M] [TopologicalSpace N]
    {r s c d : ℕ}
    (e : OpenPartialHomeomorph M ((Fin r → ℂ) × (Fin c → ℂ)))
    (f : OpenPartialHomeomorph N ((Fin s → ℂ) × (Fin d → ℂ))) :
    OpenPartialHomeomorph (M × N) ((Fin (r + s) → ℂ) × (Fin (c + d) → ℂ)) :=
  (e.prod f).trans
    ((ContinuousLinearEquiv.prodProdProdComm ℂ (Fin r → ℂ) (Fin c → ℂ)
      (Fin s → ℂ) (Fin d → ℂ)).trans
        ((a3b5_appendCoordinatesEquiv r s).prodCongr
          (a3b5_appendCoordinatesEquiv c d))).toHomeomorph.toOpenPartialHomeomorph

theorem a3b5_productChart_flatten {M N : Type} [TopologicalSpace M] [TopologicalSpace N]
    {r s c d : ℕ}
    (e : OpenPartialHomeomorph M ((Fin r → ℂ) × (Fin c → ℂ)))
    (f : OpenPartialHomeomorph N ((Fin s → ℂ) × (Fin d → ℂ)))
    (S : Set M) (T : Set N)
    (hS : ∀ y ∈ e.source, y ∈ S ↔ (e y).2 = 0)
    (hT : ∀ y ∈ f.source, y ∈ T ↔ (f y).2 = 0) :
    ∀ z ∈ (a3b5_productChart e f).source,
      z ∈ S ×ˢ T ↔ (a3b5_productChart e f z).2 = 0 := by
  intro z hz
  have hz₁ : z.1 ∈ e.source := hz.1.1
  have hz₂ : z.2 ∈ f.source := hz.1.2
  change z.1 ∈ S ∧ z.2 ∈ T ↔ Fin.append (e z.1).2 (f z.2).2 = 0
  rw [hS z.1 hz₁, hT z.2 hz₂]
  constructor
  · rintro ⟨h, h'⟩
    rw [h, h']
    ext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp
  · intro h
    constructor
    · ext j
      simpa using congrFun h (Fin.castAdd d j)
    · ext j
      simpa using congrFun h (Fin.natAdd c j)

#print axioms a3b5_productChart_flatten
#print axioms a3b5_productChart
#print axioms a3b5_appendCoordinatesEquiv
end HodgeLean.Adapters
