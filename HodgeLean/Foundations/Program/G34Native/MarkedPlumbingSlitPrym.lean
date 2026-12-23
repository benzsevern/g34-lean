module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.MarkedPlumbingSlitPrymProofs

/-! Implications from the full-base marking and its filtration, form and lattice
compatibilities to the Betti comparison on the positive slit. Full-base continuation and
holomorphicity in flat charts lie upstream. -/

@[expose] public section

noncomputable section

open HodgeLean.RealDefs HodgeLean.Adapters

namespace HodgeLean.Foundations.Program.G34Native.MarkedPlumbingSlitPrym

local notation "Prym⟦" e ", " he "⟧" => GeometricPrymFamily.toPrymFamily (markedPlumbingTransportedPrymFamily e he)
local notation "V⟦" L ", " F ", " Q ", " h "⟧" => b2b_vhs (Fin 17 → ℂ) L F Q h

/-- Compare the fibrewise Hodge one piece in the marked period coordinates.
Source: `sixfold_markedHodgeOne`. -/
theorem compare_filtration
    (e : Fin 17 → ℕ) (he : ∀ j, 0 < e j)
    (L : b2_LatticeLocalSystem (boundary_punctured 17))
    (F : ∀ b, Submodule ℂ (L.cFiber b))
    (Q : ∀ b, LinearMap.BilinForm ℤ (L.fiber b))
    (h : b2_IsPolarizedTorusFamily (Fin 17 → ℂ) L F Q)
    (mark : ∀ b hb, L.fiber b ≃+ Homology e he (chartPoint e b hb))
    (hFpull : ∀ b hb, F b =
      (filtration e he (chartPoint e b hb)).comap
        (b2_cplxMap (mark b hb).toAddMonoidHom)) :
    ∀ b hb, ((V⟦L, F, Q, h⟧).F 1 b).map
      ((cmp e he L mark b hb).toLinearMap.baseChange ℂ) =
        b60c_F ((Prym⟦e, he⟧).fiber (chartPoint e b hb)) :=
  compare_filtration_aux e he L F Q h mark hFpull

example
    (e : Fin 17 → ℕ) (he : ∀ j, 0 < e j)
    (L : b2_LatticeLocalSystem (boundary_punctured 17))
    (F : ∀ b, Submodule ℂ (L.cFiber b))
    (Q : ∀ b, LinearMap.BilinForm ℤ (L.fiber b))
    (h : b2_IsPolarizedTorusFamily (Fin 17 → ℂ) L F Q)
    (mark : ∀ b hb, L.fiber b ≃+ Homology e he (chartPoint e b hb))
    (hFpull : ∀ b hb, F b =
      (filtration e he (chartPoint e b hb)).comap
        (b2_cplxMap (mark b hb).toAddMonoidHom)) :
    ∀ b hb, ((V⟦L, F, Q, h⟧).F 1 b).map
      ((cmp e he L mark b hb).toLinearMap.baseChange ℂ) =
        b60c_F ((Prym⟦e, he⟧).fiber (chartPoint e b hb)) :=
  compare_filtration e he L F Q h mark hFpull

/-- Compare the dual form in the marked period coordinates.
Source: `sixfold_markedDualForm`. -/
theorem compare_polarization
    (e : Fin 17 → ℕ) (he : ∀ j, 0 < e j)
    (L : b2_LatticeLocalSystem (boundary_punctured 17))
    (F : ∀ b, Submodule ℂ (L.cFiber b))
    (Q : ∀ b, LinearMap.BilinForm ℤ (L.fiber b))
    (h : b2_IsPolarizedTorusFamily (Fin 17 → ℂ) L F Q)
    (mark : ∀ b hb, L.fiber b ≃+ Homology e he (chartPoint e b hb))
    (hQpull : ∀ b hb, Q b =
      (form e he (chartPoint e b hb)).compl₁₂
        (mark b hb).toIntLinearEquiv.toLinearMap
        (mark b hb).toIntLinearEquiv.toLinearMap) :
    ∀ b hb x y, (V⟦L, F, Q, h⟧).Q b x y =
      polarizationForm
        (torusCohomology_cupProductOf ((Prym⟦e, he⟧).fiber (chartPoint e b hb)).X)
        ((Prym⟦e, he⟧).nondegenerate (chartPoint e b hb))
        (cmp e he L mark b hb x) (cmp e he L mark b hb y) :=
  compare_polarization_aux e he L F Q h mark hQpull

example
    (e : Fin 17 → ℕ) (he : ∀ j, 0 < e j)
    (L : b2_LatticeLocalSystem (boundary_punctured 17))
    (F : ∀ b, Submodule ℂ (L.cFiber b))
    (Q : ∀ b, LinearMap.BilinForm ℤ (L.fiber b))
    (h : b2_IsPolarizedTorusFamily (Fin 17 → ℂ) L F Q)
    (mark : ∀ b hb, L.fiber b ≃+ Homology e he (chartPoint e b hb))
    (hQpull : ∀ b hb, Q b =
      (form e he (chartPoint e b hb)).compl₁₂
        (mark b hb).toIntLinearEquiv.toLinearMap
        (mark b hb).toIntLinearEquiv.toLinearMap) :
    ∀ b hb x y, (V⟦L, F, Q, h⟧).Q b x y =
      polarizationForm
        (torusCohomology_cupProductOf ((Prym⟦e, he⟧).fiber (chartPoint e b hb)).X)
        ((Prym⟦e, he⟧).nondegenerate (chartPoint e b hb))
        (cmp e he L mark b hb x) (cmp e he L mark b hb y) :=
  compare_polarization e he L F Q h mark hQpull

/-- Characterize integral cohomology by the periods of the transported Prym.
Source: `saturatedFactorH1_apply and torus_integralCharacters_flat`. -/
theorem compare_integrality
    (e : Fin 17 → ℕ) (he : ∀ j, 0 < e j)
    (L : b2_LatticeLocalSystem (boundary_punctured 17))
    (F : ∀ b, Submodule ℂ (L.cFiber b))
    (Q : ∀ b, LinearMap.BilinForm ℤ (L.fiber b))
    (h : b2_IsPolarizedTorusFamily (Fin 17 → ℂ) L F Q)
    (mark : ∀ b hb, L.fiber b ≃+ Homology e he (chartPoint e b hb))
    (Λ : ∀ b, Submodule ℤ ((V⟦L, F, Q, h⟧).L.fiber b))
    (hΛ : ∀ b (x : b2b_dual (L.fiber b)),
      x ∈ Λ b ↔ ∀ l : L.fiber b, ∃ m : ℤ, x l = (m : ℚ)) :
    ∀ b hb x, x ∈ Λ b ↔
      ∀ l, ∃ m : ℤ, b63g4_periodEval ((Prym⟦e, he⟧).fiber (chartPoint e b hb)).X l
        (cmp e he L mark b hb x) = (m : ℚ) :=
  compare_integrality_aux e he L F Q h mark Λ hΛ

example
    (e : Fin 17 → ℕ) (he : ∀ j, 0 < e j)
    (L : b2_LatticeLocalSystem (boundary_punctured 17))
    (F : ∀ b, Submodule ℂ (L.cFiber b))
    (Q : ∀ b, LinearMap.BilinForm ℤ (L.fiber b))
    (h : b2_IsPolarizedTorusFamily (Fin 17 → ℂ) L F Q)
    (mark : ∀ b hb, L.fiber b ≃+ Homology e he (chartPoint e b hb))
    (Λ : ∀ b, Submodule ℤ ((V⟦L, F, Q, h⟧).L.fiber b))
    (hΛ : ∀ b (x : b2b_dual (L.fiber b)),
      x ∈ Λ b ↔ ∀ l : L.fiber b, ∃ m : ℤ, x l = (m : ℚ)) :
    ∀ b hb x, x ∈ Λ b ↔
      ∀ l, ∃ m : ℤ, b63g4_periodEval ((Prym⟦e, he⟧).fiber (chartPoint e b hb)).X l
        (cmp e he L mark b hb x) = (m : ℚ) :=
  compare_integrality e he L F Q h mark Λ hΛ

end HodgeLean.Foundations.Program.G34Native.MarkedPlumbingSlitPrym
