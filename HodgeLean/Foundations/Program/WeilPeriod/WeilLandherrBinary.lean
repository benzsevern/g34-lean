module

public import HodgeLean.Foundations.Program.WeilPeriod.WeilBinaryRescaling

@[expose] public section

/-! The binary balanced case of Hermitian classification, without a fixed discriminant. -/
noncomputable section
open HodgeLean.Foundations.HermitianForm
namespace HodgeLean.Foundations.HermitianClass

/-- A Hermitian plane written as diag(1,c) has determinant norm class [c].
Source: van Geemen, LNM 1594, §5.4 (determinant modulo norms). -/
theorem weil_binary_determinant (W : Type*) [AddCommGroup W]
    [Module (QuadraticAlgebra ℚ (-3) 0) W]
    [FiniteDimensional (QuadraticAlgebra ℚ (-3) 0) W]
    (h : W →ₗ⋆[QuadraticAlgebra ℚ (-3) 0] W →ₗ[QuadraticAlgebra ℚ (-3) 0]
      QuadraticAlgebra ℚ (-3) 0) (hh : h.IsSymm) (hn : h.Nondegenerate)
    (c : ℚ) (hc : c ≠ 0)
    (e : W ≃ₗ[QuadraticAlgebra ℚ (-3) 0]
      (QuadraticAlgebra ℚ (-3) 0 × QuadraticAlgebra ℚ (-3) 0))
    (he : ∀ y z, h y z = star (e y).1 * (e z).1 +
      star (e y).2 * algebraMap ℚ _ c * (e z).2) :
    detClass h hh hn = ((Units.mk0 c hc : ℚˣ) :
      ℚˣ ⧸ normSubgroup (QuadraticAlgebra ℚ (-3) 0)) := by
  let K := QuadraticAlgebra ℚ (-3) 0
  let d : Fin 2 → ℚ := ![1, c]
  let D := diagForm (a := (-3 : ℚ)) (b := 0) d
  have hd : ∀ i, d i ≠ 0 := by
    intro i
    fin_cases i <;> simp [d, hc]
  let ep := (LinearEquiv.finTwoArrow K K).symm
  let eD := e.trans ep
  have heD : ∀ y z, D (eD y) (eD z) = h y z := by
    intro y z
    rw [he y z]
    simp [D, d, eD, ep, diagForm_apply, LinearEquiv.finTwoArrow]
  have hchange := detClass_eq_of_equiv W (Fin 2 → K) h D hh hn
    (diagForm_isSymm d) (diagForm_nondegenerate hd) eD heD
  calc
    detClass h hh hn = detClass D (diagForm_isSymm d) (diagForm_nondegenerate hd) := hchange
    _ = _ := by
      rw [detClass_diagForm hd]
      congr 1
      apply Units.ext
      simp [d]

/-- Regular Hermitian planes of signature (1,1) with equal determinant norm class are isometric.
Source: Landherr, Abh. Math. Sem. Hamburg 11 (1936), 245–248, binary balanced case;
Scharlau, Quadratic and Hermitian Forms, Chapter 10, Theorem 6.9. -/
theorem weil_landherr_binary (W W' : Type*) [AddCommGroup W] [AddCommGroup W']
    [Module (QuadraticAlgebra ℚ (-3) 0) W] [Module ℚ W]
    [IsScalarTower ℚ (QuadraticAlgebra ℚ (-3) 0) W]
    [FiniteDimensional ℚ W] [FiniteDimensional (QuadraticAlgebra ℚ (-3) 0) W]
    [Module (QuadraticAlgebra ℚ (-3) 0) W'] [Module ℚ W']
    [IsScalarTower ℚ (QuadraticAlgebra ℚ (-3) 0) W']
    [FiniteDimensional ℚ W'] [FiniteDimensional (QuadraticAlgebra ℚ (-3) 0) W']
    (h : W →ₗ⋆[QuadraticAlgebra ℚ (-3) 0] W →ₗ[QuadraticAlgebra ℚ (-3) 0]
      QuadraticAlgebra ℚ (-3) 0) (hh : h.IsSymm) (hn : h.Nondegenerate)
    (h' : W' →ₗ⋆[QuadraticAlgebra ℚ (-3) 0] W' →ₗ[QuadraticAlgebra ℚ (-3) 0]
      QuadraticAlgebra ℚ (-3) 0) (hh' : h'.IsSymm) (hn' : h'.Nondegenerate)
    (hr : Module.finrank (QuadraticAlgebra ℚ (-3) 0) W = 2)
    (hr' : Module.finrank (QuadraticAlgebra ℚ (-3) 0) W' = 2)
    (hs : hermSignature h = (1, 1)) (hs' : hermSignature h' = (1, 1))
    (hd : detClass h hh hn = detClass h' hh' hn') :
    ∃ e : W ≃ₗ[QuadraticAlgebra ℚ (-3) 0] W', ∀ x y, h' (e x) (e y) = h x y := by
  obtain ⟨hp, hm⟩ := hermSignature_trace_signs W h hh hn
    (hs ▸ by norm_num) (hs ▸ by norm_num)
  obtain ⟨hp', hm'⟩ := hermSignature_trace_signs W' h' hh' hn'
    (hs' ▸ by norm_num) (hs' ▸ by norm_num)
  obtain ⟨c, hc, e, he⟩ := hermClass_binary_coordinates W h hh hn hr hp hm
  obtain ⟨c', hc', e', he'⟩ := hermClass_binary_coordinates W' h' hh' hn' hr' hp' hm'
  have hcclass : ((Units.mk0 c hc : ℚˣ) :
      ℚˣ ⧸ normSubgroup (QuadraticAlgebra ℚ (-3) 0)) =
      ((Units.mk0 c' hc' : ℚˣ) : ℚˣ ⧸ normSubgroup (QuadraticAlgebra ℚ (-3) 0)) := by
    rw [← weil_binary_determinant W h hh hn c hc e he,
      ← weil_binary_determinant W' h' hh' hn' c' hc' e' he']
    exact hd
  obtain ⟨ec, hec⟩ := weil_rescale_binary W c c' hc hc' e h he hcclass
  refine ⟨ec.trans e'.symm, fun x y => ?_⟩
  rw [hec x y, he']
  simp

#print axioms weil_binary_determinant
#print axioms weil_landherr_binary
end HodgeLean.Foundations.HermitianClass
