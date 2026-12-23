module

public import HodgeLean.Foundations.Program.LimitMixedHodgeDefs
public import Mathlib.Analysis.Complex.CoveringMap

@[expose] public section

/-!
# The Tate local system on the punctured disc

Track E1, stage E1-TATE. The winding number of a homotopy class of paths in
`Δ* = e1_punctured` is read off from its lift along the covering `exp : ℂ → ℂ ∖ {0}`
(`Complex.isCoveringMap_exp`): lifting from the principal logarithm of the source, the endpoint
is the principal logarithm of the target plus `2πi n`, and `n` is the winding number. It is
additive under composition (`LimitMixedHodgeTate.winding_trans`), so
`γ ↦ [[1, n(γ)], [0, 1]]` is a functor on the fundamental groupoid of `Δ*`: the rational local
system of the Tate curve (`LimitMixedHodgeTate.localSystem`).
-/

noncomputable section

open CategoryTheory Complex
open scoped UpperHalfPlane

namespace HodgeLean.Foundations.Program

namespace LimitMixedHodgeTate

theorem mem_punctured (b : e1_punctured) : 0 < ‖(b : ℂ)‖ ∧ ‖(b : ℂ)‖ < 1 := b.2

theorem coe_ne_zero (b : e1_punctured) : (b : ℂ) ≠ 0 :=
  norm_pos_iff.mp (mem_punctured b).1

/-- The inclusion `Δ* → ℂ ∖ {0}`.
Source: Hatcher, *Algebraic Topology*, §1.3 (restriction of a covering). -/
def incl : C(e1_punctured, {z : ℂ // z ≠ 0}) :=
  ⟨fun b ↦ ⟨b, coe_ne_zero b⟩, continuous_subtype_val.subtype_mk _⟩

example (b : e1_punctured) : (incl b : ℂ) = b := rfl

/-- The exponential, as a map to `ℂ ∖ {0}`.
Source: Mathlib `Complex.isCoveringMap_exp`. -/
abbrev expP : ℂ → {z : ℂ // z ≠ 0} := fun z ↦ ⟨_, z.exp_ne_zero⟩

example : (expP 0 : ℂ) = 1 := Complex.exp_zero

theorem cov : IsCoveringMap expP := Complex.isCoveringMap_exp

theorem two_pi_I_ne_zero' : (2 * Real.pi * I : ℂ) ≠ 0 := two_pi_I_ne_zero

theorem int_eq_of_mul {a b : ℤ} (h : (a : ℂ) * (2 * Real.pi * I : ℂ) = b * (2 * Real.pi * I : ℂ)) :
    a = b := by
  exact_mod_cast mul_right_cancel₀ two_pi_I_ne_zero' h

theorem log_mem (b : e1_punctured) : Complex.log b ∈ expP ⁻¹' {incl b} :=
  Subtype.ext (Complex.exp_log (coe_ne_zero b))

variable {b b' b'' : e1_punctured}

/-- The endpoint of the lift of a path class along `exp`, starting at the principal logarithm
of the source.
Source: Hatcher, *Algebraic Topology*, §1.3 (path lifting); Mathlib `IsCoveringMap.monodromy`. -/
def liftEnd (γ : Path.Homotopic.Quotient b b') : ℂ :=
  cov.monodromy (γ.map incl) ⟨Complex.log b, log_mem b⟩

example (b : e1_punctured) : ℂ := liftEnd (Path.Homotopic.Quotient.mk (Path.refl b))

theorem exp_liftEnd (γ : Path.Homotopic.Quotient b b') : exp (liftEnd γ) = b' :=
  congrArg Subtype.val (cov.monodromy (γ.map incl) ⟨Complex.log b, log_mem b⟩).2

theorem exists_winding (γ : Path.Homotopic.Quotient b b') :
    ∃ n : ℤ, liftEnd γ = Complex.log b' + n * (2 * Real.pi * I : ℂ) :=
  exp_eq_exp_iff_exists_int.mp (by rw [exp_liftEnd, exp_log (coe_ne_zero b')])

/-- The winding number of a path class in `Δ*`: the lift from `log b` ends at
`log b' + 2πi n`.
Source: Hatcher, *Algebraic Topology*, §1.1 (`π₁(S¹) = ℤ`) and §1.3. -/
def winding (γ : Path.Homotopic.Quotient b b') : ℤ :=
  (exists_winding γ).choose

example (γ : Path.Homotopic.Quotient b b') : ℤ := winding γ

theorem liftEnd_eq (γ : Path.Homotopic.Quotient b b') :
    liftEnd γ = Complex.log b' + winding γ * (2 * Real.pi * I : ℂ) :=
  (exists_winding γ).choose_spec

theorem winding_unique (γ : Path.Homotopic.Quotient b b') {n : ℤ}
    (h : liftEnd γ = Complex.log b' + n * (2 * Real.pi * I : ℂ)) : winding γ = n :=
  int_eq_of_mul (add_left_cancel ((liftEnd_eq γ).symm.trans h))

/-- Monodromy of `exp` along a path class commutes with the deck translations `+ 2πi m`. -/
theorem monodromy_val (γ : Path.Homotopic.Quotient b b') (e : expP ⁻¹' {incl b}) (m : ℤ)
    (he : (e : ℂ) = Complex.log b + m * (2 * Real.pi * I : ℂ)) :
    (cov.monodromy (γ.map incl) e : ℂ) =
      Complex.log b' + (winding γ + m) * (2 * Real.pi * I : ℂ) := by
  induction γ using Path.Homotopic.Quotient.ind with | mk P => ?_
  set Q := P.map incl.continuous
  have hQ0 : Q 0 = expP e := by simpa using e.2.symm
  set Γ := cov.liftPath Q e hQ0
  let Γ' : C(unitInterval, ℂ) := ⟨fun t ↦ Γ t - m * (2 * Real.pi * I : ℂ), by fun_prop⟩
  have hpΓ' : expP ∘ Γ' = Q := by
    funext t
    apply Subtype.ext
    show exp (Γ t - m * (2 * Real.pi * I : ℂ)) = (Q t : ℂ)
    rw [exp_sub, exp_int_mul_two_pi_mul_I, div_one]
    exact congrArg Subtype.val (congrFun (cov.liftPath_lifts Q e hQ0) t)
  have hΓ'0 : Γ' 0 = Complex.log b := by
    show Γ 0 - _ = _
    rw [cov.liftPath_zero, he]; ring
  have h1 : (cov.monodromy (.mk Q) ⟨Complex.log b, log_mem b⟩ : ℂ) = Γ' 1 := by
    rw [cov.monodromy_eq_apply_one (e := ⟨Complex.log b, log_mem b⟩) hpΓ' hΓ'0]
  have h2 : (cov.monodromy (.mk Q) e : ℂ) = Γ 1 := cov.coe_monodromy_mk Q e
  have h3 : liftEnd (.mk P) = Γ' 1 := h1
  rw [show (Path.Homotopic.Quotient.mk P).map incl = .mk Q from rfl, h2]
  have h4 := liftEnd_eq (.mk P)
  rw [h3] at h4
  have h5 : Γ' 1 = Γ 1 - m * (2 * Real.pi * I : ℂ) := rfl
  rw [h5] at h4
  linear_combination h4

/-- The winding number from any continuous logarithm along a path. -/
theorem lift_one (P : Path b b') (Γ : C(unitInterval, ℂ)) (hΓ : ∀ t, exp (Γ t) = P t) (m : ℤ)
    (h0 : Γ 0 = Complex.log b + m * (2 * Real.pi * I : ℂ)) :
    Γ 1 = Complex.log b' + (winding (.mk P) + m) * (2 * Real.pi * I : ℂ) := by
  have hmem : Γ 0 ∈ expP ⁻¹' {incl b} := by
    apply Subtype.ext
    show exp (Γ 0) = b
    rw [hΓ 0, P.source]
  have hpΓ : expP ∘ Γ = P.map incl.continuous := by
    funext t
    exact Subtype.ext (hΓ t)
  have h := cov.monodromy_eq_apply_one (e := ⟨Γ 0, hmem⟩) hpΓ rfl
  rw [← h]
  exact monodromy_val (.mk P) ⟨Γ 0, hmem⟩ m h0

theorem winding_refl (b : e1_punctured) :
    winding (Path.Homotopic.Quotient.mk (Path.refl b)) = 0 := by
  have h := lift_one (Path.refl b) (ContinuousMap.const unitInterval (Complex.log b))
    (fun _ ↦ exp_log (coe_ne_zero b)) 0 (by simp)
  have : ((winding (.mk (Path.refl b)) + (0 : ℤ) : ℤ) : ℂ) * (2 * Real.pi * I : ℂ) =
      ((0 : ℤ) : ℂ) * (2 * Real.pi * I : ℂ) := by
    have h' : Complex.log b = Complex.log b +
        ((winding (.mk (Path.refl b)) + 0 : ℤ) : ℂ) * (2 * Real.pi * I : ℂ) := by
      push_cast; simpa using h
    simpa using h'.symm
  simpa using int_eq_of_mul this

theorem map_trans {x y z : e1_punctured} (γ : Path.Homotopic.Quotient x y)
    (δ : Path.Homotopic.Quotient y z) :
    (γ.trans δ).map incl = (γ.map incl).trans (δ.map incl) := by
  induction γ using Path.Homotopic.Quotient.ind with | mk P => ?_
  induction δ using Path.Homotopic.Quotient.ind with | mk R => ?_
  exact congrArg Path.Homotopic.Quotient.mk (Path.map_trans P R incl.continuous)

theorem winding_trans (γ : Path.Homotopic.Quotient b b') (δ : Path.Homotopic.Quotient b' b'') :
    winding (γ.trans δ) = winding γ + winding δ := by
  apply winding_unique
  have h := monodromy_val δ (cov.monodromy (γ.map incl) ⟨Complex.log b, log_mem b⟩)
    (winding γ) (liftEnd_eq γ)
  show (cov.monodromy ((γ.trans δ).map incl) _ : ℂ) = _
  rw [map_trans, cov.monodromy_trans_apply, h]
  push_cast; ring

/-- The unipotent shear `[[1, n], [0, 1]]`.
Source: Silverman, *Advanced Topics in the Arithmetic of Elliptic Curves*, ch. V (monodromy of
the Tate curve). -/
def shear (n : ℤ) : Module.End ℚ (Fin 2 → ℚ) :=
  Matrix.toLin' !![1, (n : ℚ); 0, 1]

example : shear 0 = 1 := by
  ext x i; fin_cases i <;> simp [shear, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

theorem shear_apply (n : ℤ) (x : Fin 2 → ℚ) : shear n x = ![x 0 + n * x 1, x 1] := by
  ext i; fin_cases i <;> simp [shear, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

theorem shear_apply_zero (n : ℤ) (x : Fin 2 → ℚ) : shear n x 0 = x 0 + n * x 1 := by
  simp [shear_apply]

theorem shear_apply_one (n : ℤ) (x : Fin 2 → ℚ) : shear n x 1 = x 1 := by
  simp [shear_apply]

theorem shear_zero : shear 0 = 1 := by
  ext x i; fin_cases i <;> simp [shear_apply]

theorem shear_add (m n : ℤ) : shear (m + n) = shear n * shear m := by
  ext x i; fin_cases i
  · simp [shear_apply]; ring
  · simp [shear_apply]

theorem shear_one : shear 1 = e1_tateT := by
  ext x i; fin_cases i <;> simp [shear, e1_tateT]

/-- The shear as a linear automorphism.
Source: Silverman, *Advanced Topics in the Arithmetic of Elliptic Curves*, ch. V. -/
def shearEquiv (n : ℤ) : (Fin 2 → ℚ) ≃ₗ[ℚ] (Fin 2 → ℚ) :=
  LinearEquiv.ofLinearMap (shear n) (shear (-n))
    (by rw [← Module.End.mul_eq_comp, ← shear_add, neg_add_cancel, shear_zero]; rfl)
    (by rw [← Module.End.mul_eq_comp, ← shear_add, add_neg_cancel, shear_zero]; rfl)

example (n : ℤ) (x : Fin 2 → ℚ) : shearEquiv n x = shear n x := rfl

/-- The Tate local system: `ℚ²` at every point, a path class acting by the shear by its winding
number.
Source: Deligne, *Équations différentielles à points singuliers réguliers*, LNM 163, I.1 (local
systems as representations of `π₁`); Silverman, *Advanced Topics*, ch. V. -/
abbrev functor : FundamentalGroupoid e1_punctured ⥤ ModuleCat.{0} ℚ where
  obj _ := ModuleCat.of ℚ (Fin 2 → ℚ)
  map {x y} γ := ModuleCat.ofHom (shear (winding (b := x.as) (b' := y.as) γ))
  map_id x := by
    rw [FundamentalGroupoid.id_eq_path_refl]
    ext1
    show shear (winding (Path.Homotopic.Quotient.mk (Path.refl x.as))) = LinearMap.id
    rw [winding_refl, shear_zero]; rfl
  map_comp {x y z} γ δ := by
    rw [FundamentalGroupoid.comp_eq]
    ext1
    show shear (winding (Path.Homotopic.Quotient.trans γ δ)) = shear _ ∘ₗ shear _
    rw [winding_trans, shear_add]; rfl

example (x : FundamentalGroupoid e1_punctured) : functor.obj x = ModuleCat.of ℚ (Fin 2 → ℚ) := rfl

/-- The Tate local system over `Δ*`.
Source: Deligne, LNM 163, I.1; Silverman, *Advanced Topics*, ch. V. -/
abbrev localSystem : d1_LocalSystem e1_punctured where
  functor := functor
  finite _ := inferInstanceAs (Module.Finite ℚ (Fin 2 → ℚ))

example (b : e1_punctured) : localSystem.fiber b = (Fin 2 → ℚ) := rfl

theorem transport_apply (γ : Path.Homotopic.Quotient b b') (x : localSystem.fiber b) :
    localSystem.transport γ x = shear (winding γ) x := rfl

end LimitMixedHodgeTate

end HodgeLean.Foundations.Program
