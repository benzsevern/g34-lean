module

public import HodgeLean.Foundations.Library.LocalSystem.DualRestriction

@[expose] public section

/-!
# Restriction of dual local systems after a flat fibrewise equivalence

Definitions for the general statement of unit G1 of the Leray chain S. Unit L3
(`dualRestriction_quotientIso`) quotients `b2b_dualLocalSystem L` itself. G1 needs the quotient of
another local system `M` that is identified with `b2b_dualLocalSystem L` by a flat fibrewise linear
equivalence `μ_b : M_b ≃ Hom_ℤ(L_b, ℚ)` (for G1: the cohomology continuation of unit L2 with its
dual-homology mark). The composite `ρ_b ∘ μ_b : M_b → Hom_ℤ(H_b, ℚ)` is defined here, together with
the quotient of `M` by its kernels, the projection onto that quotient, and the induced map from the
quotient. No choice enters.
-/

noncomputable section

namespace HodgeLean.Foundations.Program

variable {B : Type*} [TopologicalSpace B]

/-- Restriction after a fibrewise equivalence: `x ↦ (μ_b x) ∘ e_b`, from the fibre of `M` to the
rational dual of `H_b`. Source: Bourbaki, *Algèbre*, ch. II (1970 ed.), §2, no. 5 (transpose of a
linear map, citation not checked against the text); `dualRestriction` (unit L3). -/
def dualRestrictionComp (L H : b2_LatticeLocalSystem B) (e : ∀ b, H.fiber b →+ L.fiber b)
    (M : d1_LocalSystem B) (μ : ∀ b, M.fiber b ≃ₗ[ℚ] b2b_dual (L.fiber b)) (b : B) :
    M.fiber b →ₗ[ℚ] b2b_dual (H.fiber b) :=
  (dualRestriction L H e b).comp (μ b).toLinearMap

example (B : Type*) [TopologicalSpace B] (b : B) :
    (b2b_dualLocalSystem (b2_constLocalSystem B ℤ)).fiber b →ₗ[ℚ]
      b2b_dual ((b2_constLocalSystem B ℤ).fiber b) :=
  dualRestrictionComp (b2_constLocalSystem B ℤ) (b2_constLocalSystem B ℤ)
    (fun _ => AddMonoidHom.id _) (b2b_dualLocalSystem (b2_constLocalSystem B ℤ))
    (fun _ => LinearEquiv.refl ℚ _) b

/-- The kernels of `ρ_b ∘ μ_b` are stable under transport of `M`, when `e` satisfies the transport
law and `μ` is flat.
Source: `d1_LocalSystem.flatMap_ker_transport` (unit L3a) and `dualRestriction_transport` (unit L3);
Deligne, LNM 163 (1970), ch. I, §1 (citation not checked against the text). -/
theorem dualRestrictionComp_ker_transport (L H : b2_LatticeLocalSystem B)
    (e : ∀ b, H.fiber b →+ L.fiber b)
    (he : ∀ {b b' : B} (γ : Path.Homotopic.Quotient b b') (x : H.fiber b),
      e b' (H.transport γ x) = L.transport γ (e b x))
    (M : d1_LocalSystem B) (μ : ∀ b, M.fiber b ≃ₗ[ℚ] b2b_dual (L.fiber b))
    (hμ : ∀ {b b' : B} (γ : Path.Homotopic.Quotient b b') (x : M.fiber b),
      μ b' (M.transport γ x) = (b2b_dualLocalSystem L).transport γ (μ b x))
    {b b' : B} (γ : Path.Homotopic.Quotient b b') (x : M.fiber b) :
    x ∈ LinearMap.ker (dualRestrictionComp L H e M μ b) →
      M.transport γ x ∈ LinearMap.ker (dualRestrictionComp L H e M μ b') :=
  d1_LocalSystem.flatMap_ker_transport M (b2b_dualLocalSystem H) (dualRestrictionComp L H e M μ)
    (fun γ x => (dualRestriction_transport L H e he γ (μ _ x)).trans
      (congrArg (dualRestriction L H e _) (hμ γ x).symm)) γ x

example (B : Type*) [TopologicalSpace B] {b b' : B} (γ : Path.Homotopic.Quotient b b')
    (x : (b2b_dualLocalSystem (b2_constLocalSystem B ℤ)).fiber b)
    (hx : x ∈ LinearMap.ker (dualRestrictionComp (b2_constLocalSystem B ℤ)
      (b2_constLocalSystem B ℤ) (fun _ => AddMonoidHom.id _)
      (b2b_dualLocalSystem (b2_constLocalSystem B ℤ)) (fun _ => LinearEquiv.refl ℚ _) b)) :
    (b2b_dualLocalSystem (b2_constLocalSystem B ℤ)).transport γ x ∈
      LinearMap.ker (dualRestrictionComp (b2_constLocalSystem B ℤ) (b2_constLocalSystem B ℤ)
        (fun _ => AddMonoidHom.id _) (b2b_dualLocalSystem (b2_constLocalSystem B ℤ))
        (fun _ => LinearEquiv.refl ℚ _) b') :=
  dualRestrictionComp_ker_transport _ _ _ (fun _ _ => rfl) _ _ (fun _ _ => rfl) γ x hx

/-- The quotient of `M` by the kernels of `ρ_b ∘ μ_b`, a local system by unit L3a. Source:
`d1_LocalSystem.quotient` (unit L3a); Deligne, LNM 163 (1970), ch. I, §1 (citation not checked
against the text). -/
def dualRestrictionQuotient (L H : b2_LatticeLocalSystem B) (e : ∀ b, H.fiber b →+ L.fiber b)
    (he : ∀ {b b' : B} (γ : Path.Homotopic.Quotient b b') (x : H.fiber b),
      e b' (H.transport γ x) = L.transport γ (e b x))
    (M : d1_LocalSystem B) (μ : ∀ b, M.fiber b ≃ₗ[ℚ] b2b_dual (L.fiber b))
    (hμ : ∀ {b b' : B} (γ : Path.Homotopic.Quotient b b') (x : M.fiber b),
      μ b' (M.transport γ x) = (b2b_dualLocalSystem L).transport γ (μ b x)) :
    d1_LocalSystem B :=
  M.quotient (fun b => LinearMap.ker (dualRestrictionComp L H e M μ b))
    (fun γ x => dualRestrictionComp_ker_transport L H e he M μ hμ γ x)

example (B : Type*) [TopologicalSpace B] : d1_LocalSystem B :=
  dualRestrictionQuotient (b2_constLocalSystem B ℤ) (b2_constLocalSystem B ℤ)
    (fun _ => AddMonoidHom.id _) (fun _ _ => rfl) (b2b_dualLocalSystem (b2_constLocalSystem B ℤ))
    (fun _ => LinearEquiv.refl ℚ _) (fun _ _ => rfl)

/-- The projection `M_b → M_b ⧸ ker(ρ_b ∘ μ_b)` onto the quotient local system.
Source: `d1_LocalSystem.quotientMk` (unit L3a). -/
def dualRestrictionQuotientMk (L H : b2_LatticeLocalSystem B) (e : ∀ b, H.fiber b →+ L.fiber b)
    (he : ∀ {b b' : B} (γ : Path.Homotopic.Quotient b b') (x : H.fiber b),
      e b' (H.transport γ x) = L.transport γ (e b x))
    (M : d1_LocalSystem B) (μ : ∀ b, M.fiber b ≃ₗ[ℚ] b2b_dual (L.fiber b))
    (hμ : ∀ {b b' : B} (γ : Path.Homotopic.Quotient b b') (x : M.fiber b),
      μ b' (M.transport γ x) = (b2b_dualLocalSystem L).transport γ (μ b x)) (b : B) :
    M.fiber b →ₗ[ℚ] (dualRestrictionQuotient L H e he M μ hμ).fiber b :=
  M.quotientMk (fun b => LinearMap.ker (dualRestrictionComp L H e M μ b))
    (fun γ x => dualRestrictionComp_ker_transport L H e he M μ hμ γ x) b

example (B : Type*) [TopologicalSpace B] (b : B) :
    (b2b_dualLocalSystem (b2_constLocalSystem B ℤ)).fiber b →ₗ[ℚ]
      (dualRestrictionQuotient (b2_constLocalSystem B ℤ) (b2_constLocalSystem B ℤ)
        (fun _ => AddMonoidHom.id _) (fun _ _ => rfl)
        (b2b_dualLocalSystem (b2_constLocalSystem B ℤ))
        (fun _ => LinearEquiv.refl ℚ _) (fun _ _ => rfl)).fiber b :=
  dualRestrictionQuotientMk _ _ _ (fun _ _ => rfl) _ _ (fun _ _ => rfl) b

/-- The map induced by `ρ_b ∘ μ_b` from the quotient fibre to `Hom_ℤ(H_b, ℚ)`.
Source: `d1_LocalSystem.quotientLift` (unit L3a); Mathlib `Submodule.liftQ`. -/
def dualRestrictionQuotientMap (L H : b2_LatticeLocalSystem B) (e : ∀ b, H.fiber b →+ L.fiber b)
    (he : ∀ {b b' : B} (γ : Path.Homotopic.Quotient b b') (x : H.fiber b),
      e b' (H.transport γ x) = L.transport γ (e b x))
    (M : d1_LocalSystem B) (μ : ∀ b, M.fiber b ≃ₗ[ℚ] b2b_dual (L.fiber b))
    (hμ : ∀ {b b' : B} (γ : Path.Homotopic.Quotient b b') (x : M.fiber b),
      μ b' (M.transport γ x) = (b2b_dualLocalSystem L).transport γ (μ b x)) (b : B) :
    (dualRestrictionQuotient L H e he M μ hμ).fiber b →ₗ[ℚ] b2b_dual (H.fiber b) :=
  M.quotientLift (fun b => LinearMap.ker (dualRestrictionComp L H e M μ b))
    (fun γ x => dualRestrictionComp_ker_transport L H e he M μ hμ γ x)
    (b2b_dualLocalSystem H) (dualRestrictionComp L H e M μ) (fun _ => le_rfl) b

example (B : Type*) [TopologicalSpace B] (b : B) :
    (dualRestrictionQuotient (b2_constLocalSystem B ℤ) (b2_constLocalSystem B ℤ)
        (fun _ => AddMonoidHom.id _) (fun _ _ => rfl)
        (b2b_dualLocalSystem (b2_constLocalSystem B ℤ))
        (fun _ => LinearEquiv.refl ℚ _) (fun _ _ => rfl)).fiber b →ₗ[ℚ]
      b2b_dual ((b2_constLocalSystem B ℤ).fiber b) :=
  dualRestrictionQuotientMap _ _ _ (fun _ _ => rfl) _ _ (fun _ _ => rfl) b

end HodgeLean.Foundations.Program
