module

public import HodgeLean.Foundations.Library.LocalSystem.DualRestriction

@[expose] public section

/-!
# Checks for restriction of dual local systems (unit L3)

A contract check that applies `dualRestriction_quotientIso` the way unit G1
(`prymCohomology_iso`) will: quotient `b2b_dualLocalSystem L` by the kernels of restriction (with
`dualRestriction_ker_transport` as the stability proof), and package the induced maps as a
fibrewise linear equivalence with the evaluation formula and the transport law. A joint witness
at the inclusion `ℤ → ℤ × ℤ` of constant systems, a concrete evaluation at that inclusion that
uses only the definition, and a falsifier showing injectivity of `e` cannot be dropped.
-/

noncomputable section

namespace HodgeLean.Foundations.Library.LocalSystemDualRestriction

open HodgeLean.Foundations.Program

/-- Contract for unit G1: from the transport law and fibrewise injectivity of `e`, the quotient of
`b2b_dualLocalSystem L` by the kernels of restriction carries fibrewise linear equivalences to
`b2b_dualLocalSystem H` sending the class of `φ` to `φ ∘ e_b` and commuting with transport. Source:
Voisin, *Hodge Theory and Complex Algebraic Geometry I* (2002), ch. 9 (citation not checked against
the text); Mathlib `LinearEquiv.ofBijective`. -/
theorem dualRestriction_quotientIso_contract {B : Type*} [TopologicalSpace B]
    (L H : b2_LatticeLocalSystem B) (e : ∀ b, H.fiber b →+ L.fiber b)
    (he : ∀ {b b' : B} (γ : Path.Homotopic.Quotient b b') (x : H.fiber b),
      e b' (H.transport γ x) = L.transport γ (e b x))
    (hinj : ∀ b, Function.Injective (e b)) :
    ∃ Ψ : ∀ b, ((b2b_dualLocalSystem L).quotient
        (fun b => LinearMap.ker (dualRestriction L H e b))
        (fun γ φ => dualRestriction_ker_transport L H e he γ φ)).fiber b ≃ₗ[ℚ]
          b2b_dual (H.fiber b),
      (∀ b (φ : b2b_dual (L.fiber b)) (x : H.fiber b),
        (Ψ b ((b2b_dualLocalSystem L).quotientMk
          (fun b => LinearMap.ker (dualRestriction L H e b))
          (fun γ φ => dualRestriction_ker_transport L H e he γ φ) b φ)) x = φ (e b x)) ∧
      ∀ {b b' : B} (γ : Path.Homotopic.Quotient b b') y,
        (b2b_dualLocalSystem H).transport γ (Ψ b y) =
          Ψ b' (((b2b_dualLocalSystem L).quotient
            (fun b => LinearMap.ker (dualRestriction L H e b))
            (fun γ φ => dualRestriction_ker_transport L H e he γ φ)).transport γ y) := by
  have hiso := dualRestriction_quotientIso L H e he hinj
    (fun γ φ => dualRestriction_ker_transport L H e he γ φ)
  refine ⟨fun b => LinearEquiv.ofBijective _ (hiso.1 b), ?_, ?_⟩
  · intro b φ x
    exact dualRestriction_apply L H e b φ x
  · intro b b' γ y
    exact hiso.2 γ y

/-- The first-factor inclusion `ℤ → ℤ × ℤ`, typed as a map of fibres of constant lattice
systems. Source: Mathlib `AddMonoidHom.inl`. -/
def constInl (B : Type*) [TopologicalSpace B] (b : B) :
    (b2_constLocalSystem B ℤ).fiber b →+ (b2_constLocalSystem B (ℤ × ℤ)).fiber b :=
  AddMonoidHom.inl ℤ ℤ

/-- Joint witness: at the inclusion `ℤ → ℤ × ℤ` of constant systems the transport law and
injectivity hold together, and the contract gives the flat quotient equivalence.
Source: Mathlib `AddMonoidHom.inl`, `Prod.mk_left_injective`. -/
theorem constInl_joint (B : Type*) [TopologicalSpace B] :
    ∃ Ψ : ∀ b, ((b2b_dualLocalSystem (b2_constLocalSystem B (ℤ × ℤ))).quotient
        (fun b => LinearMap.ker (dualRestriction _ _ (constInl B) b))
        (fun γ φ => dualRestriction_ker_transport _ _ (constInl B) (fun _ _ => rfl) γ φ)).fiber b
          ≃ₗ[ℚ] b2b_dual ((b2_constLocalSystem B ℤ).fiber b),
      (∀ b (φ : b2b_dual ((b2_constLocalSystem B (ℤ × ℤ)).fiber b))
          (x : (b2_constLocalSystem B ℤ).fiber b),
        (Ψ b ((b2b_dualLocalSystem (b2_constLocalSystem B (ℤ × ℤ))).quotientMk
          (fun b => LinearMap.ker (dualRestriction _ _ (constInl B) b))
          (fun γ φ => dualRestriction_ker_transport _ _ (constInl B) (fun _ _ => rfl) γ φ) b φ)) x =
          φ (constInl B b x)) ∧
      ∀ {b b' : B} (γ : Path.Homotopic.Quotient b b') y,
        (b2b_dualLocalSystem (b2_constLocalSystem B ℤ)).transport γ (Ψ b y) =
          Ψ b' (((b2b_dualLocalSystem (b2_constLocalSystem B (ℤ × ℤ))).quotient
            (fun b => LinearMap.ker (dualRestriction _ _ (constInl B) b))
            (fun γ φ => dualRestriction_ker_transport _ _ (constInl B) (fun _ _ => rfl) γ φ)
            ).transport γ y) :=
  dualRestriction_quotientIso_contract _ _ (constInl B) (fun _ _ => rfl)
    (fun _ => Prod.mk_left_injective 0)

/-- The second-coordinate functional `ℤ × ℤ → ℚ`, typed as a dual fibre.
Source: Mathlib `AddMonoidHom.snd`, `Int.castAddHom`. -/
def constSnd (B : Type*) [TopologicalSpace B] (b : B) :
    b2b_dual ((b2_constLocalSystem B (ℤ × ℤ)).fiber b) :=
  ((Int.castAddHom ℚ).comp (AddMonoidHom.snd ℤ ℤ)).toIntLinearMap

/-- Concrete evaluation from the definition alone: restricting the second-coordinate functional
to the first factor gives `0`, while the functional itself is nonzero. So the kernel family of the
unit is nonzero here and the quotient is a proper quotient.
Source: Mathlib `AddMonoidHom.inl`, `AddMonoidHom.snd`. -/
theorem constSnd_restriction_eq_zero (B : Type*) [TopologicalSpace B] (b : B) :
    dualRestriction _ _ (constInl B) b (constSnd B b) = 0 ∧ constSnd B b ≠ 0 := by
  refine ⟨?_, ?_⟩
  · refine LinearMap.ext fun x => ?_
    show ((0 : ℤ) : ℚ) = 0
    exact Int.cast_zero
  · intro h
    have h1 := LinearMap.congr_fun h ((0 : ℤ), (1 : ℤ))
    change ((1 : ℤ) : ℚ) = 0 at h1
    exact one_ne_zero (Int.cast_one.symm.trans h1)

example (B : Type*) [TopologicalSpace B] (b : B) :
    dualRestriction _ _ (constInl B) b (constSnd B b) = 0 :=
  (constSnd_restriction_eq_zero B b).1

/-- Falsifier: injectivity of `e` cannot be dropped. Along the zero map `ℤ → ℤ` restriction is
the zero map, which is not onto `Hom(ℤ, ℚ)` (the cast `ℤ → ℚ` is not hit).
Source: Mathlib `Int.castAddHom`. -/
theorem zeroMap_restriction_not_surjective (B : Type*) [TopologicalSpace B] (b : B) :
    ¬ Function.Surjective (dualRestriction (b2_constLocalSystem B ℤ) (b2_constLocalSystem B ℤ)
      (fun _ => 0) b) := by
  intro h
  obtain ⟨φ, hφ⟩ := h ((Int.castAddHom ℚ).toIntLinearMap :
    b2b_dual ((b2_constLocalSystem B ℤ).fiber b))
  have h1 := LinearMap.congr_fun hφ (1 : ℤ)
  change φ (0 : (b2_constLocalSystem B ℤ).fiber b) = ((1 : ℤ) : ℚ) at h1
  rw [map_zero, Int.cast_one] at h1
  exact zero_ne_one h1

end HodgeLean.Foundations.Library.LocalSystemDualRestriction
