module

public import HodgeLean.Foundations.Library.LocalSystem.DualRestrictionCompProofs

@[expose] public section

/-!
# Restriction of dual local systems after a flat fibrewise equivalence (general part of unit G1)

For lattice local systems `L`, `H`, fibrewise injective additive maps `e_b : H_b →+ L_b` with the
transport law of `saturationMark_transport`, and a local system `M` with a flat fibrewise linear
equivalence `μ_b : M_b ≃ Hom_ℤ(L_b, ℚ)`, the quotient of `M` by the kernels of `ρ_b ∘ μ_b`
(`dualRestrictionQuotient`) maps to `b2b_dualLocalSystem H` by a map that is bijective on every
fibre and commutes with transport (`dualRestriction_quotientIso_comp`), and sends the class of `x`
to `(μ_b x) ∘ e_b` (`dualRestrictionQuotientMap_mk`). Unit L3 (`dualRestriction_quotientIso`) is the
case `M = b2b_dualLocalSystem L`, `μ = id`; it stays as it is.

Scope: implication from the transport law and fibrewise injectivity of `e` and flatness of `μ`;
general linear algebra of local systems, no G34 term. The isomorphism is stated fibrewise (bijective
plus transport law), as in units L3a and L3. The consumer is unit G1 (`prymCohomology_iso`), with
`M` the cohomology continuation of unit L2 and `μ` its dual-homology mark.
-/

noncomputable section

namespace HodgeLean.Foundations.Program

variable {B : Type*} [TopologicalSpace B]

/-- The induced map sends the class of `x` to the functional `y ↦ μ_b x (e_b y)`.
Source: Mathlib `Submodule.liftQ_apply`; Bourbaki, *Algèbre*, ch. II (1970 ed.), §2, no. 5
(transpose of a linear map, citation not checked against the text). -/
theorem dualRestrictionQuotientMap_mk (L H : b2_LatticeLocalSystem B)
    (e : ∀ b, H.fiber b →+ L.fiber b)
    (he : ∀ {b b' : B} (γ : Path.Homotopic.Quotient b b') (x : H.fiber b),
      e b' (H.transport γ x) = L.transport γ (e b x))
    (M : d1_LocalSystem B) (μ : ∀ b, M.fiber b ≃ₗ[ℚ] b2b_dual (L.fiber b))
    (hμ : ∀ {b b' : B} (γ : Path.Homotopic.Quotient b b') (x : M.fiber b),
      μ b' (M.transport γ x) = (b2b_dualLocalSystem L).transport γ (μ b x))
    (b : B) (x : M.fiber b) (y : H.fiber b) :
    dualRestrictionQuotientMap L H e he M μ hμ b (dualRestrictionQuotientMk L H e he M μ hμ b x) y =
      μ b x (e b y) :=
  dualRestrictionQuotientMap_mk_aux L H e he M μ hμ b x y

example (B : Type*) [TopologicalSpace B] (b : B)
    (x : b2b_dual ((b2_constLocalSystem B ℤ).fiber b))
    (y : (b2_constLocalSystem B ℤ).fiber b) :
    dualRestrictionQuotientMap (b2_constLocalSystem B ℤ) (b2_constLocalSystem B ℤ)
        (fun _ => AddMonoidHom.id _) (fun _ _ => rfl)
        (b2b_dualLocalSystem (b2_constLocalSystem B ℤ)) (fun _ => LinearEquiv.refl ℚ _)
        (fun _ _ => rfl) b
        (dualRestrictionQuotientMk (b2_constLocalSystem B ℤ) (b2_constLocalSystem B ℤ)
          (fun _ => AddMonoidHom.id _) (fun _ _ => rfl)
          (b2b_dualLocalSystem (b2_constLocalSystem B ℤ)) (fun _ => LinearEquiv.refl ℚ _)
          (fun _ _ => rfl) b x) y = x y :=
  dualRestrictionQuotientMap_mk (b2_constLocalSystem B ℤ) (b2_constLocalSystem B ℤ)
    (fun _ => AddMonoidHom.id _) (fun _ _ => rfl) (b2b_dualLocalSystem (b2_constLocalSystem B ℤ))
    (fun _ => LinearEquiv.refl ℚ _) (fun _ _ => rfl) b x y

/-- **The quotient isomorphism after a flat equivalence.** The map induced by `ρ_b ∘ μ_b` from
`M_b ⧸ ker(ρ_b ∘ μ_b)` to `Hom_ℤ(H_b, ℚ)` is bijective on every fibre and commutes with transport: a
flat isomorphism `dualRestrictionQuotient L H e he M μ hμ ≅ b2b_dualLocalSystem H`, stated
fibrewise. Source: Bourbaki, *Algèbre*, ch. II (1970 ed.), §2, no. 5 (citation not checked against
the text); Voisin, *Hodge Theory and Complex Algebraic Geometry I* (2002), ch. 9 (local-system form,
citation not checked against the text); `dualRestriction_surjective` (unit L3),
`d1_LocalSystem.quotientLift_bijective` (unit L3a). -/
theorem dualRestriction_quotientIso_comp (L H : b2_LatticeLocalSystem B)
    (e : ∀ b, H.fiber b →+ L.fiber b)
    (he : ∀ {b b' : B} (γ : Path.Homotopic.Quotient b b') (x : H.fiber b),
      e b' (H.transport γ x) = L.transport γ (e b x))
    (hinj : ∀ b, Function.Injective (e b))
    (M : d1_LocalSystem B) (μ : ∀ b, M.fiber b ≃ₗ[ℚ] b2b_dual (L.fiber b))
    (hμ : ∀ {b b' : B} (γ : Path.Homotopic.Quotient b b') (x : M.fiber b),
      μ b' (M.transport γ x) = (b2b_dualLocalSystem L).transport γ (μ b x)) :
    (∀ b, Function.Bijective (dualRestrictionQuotientMap L H e he M μ hμ b)) ∧
    ∀ {b b' : B} (γ : Path.Homotopic.Quotient b b')
      (y : (dualRestrictionQuotient L H e he M μ hμ).fiber b),
      (b2b_dualLocalSystem H).transport γ (dualRestrictionQuotientMap L H e he M μ hμ b y) =
        dualRestrictionQuotientMap L H e he M μ hμ b'
          ((dualRestrictionQuotient L H e he M μ hμ).transport γ y) :=
  dualRestriction_quotientIso_comp_aux L H e he hinj M μ hμ

example (B : Type*) [TopologicalSpace B] (b : B) :
    Function.Bijective
      (dualRestrictionQuotientMap (b2_constLocalSystem B ℤ) (b2_constLocalSystem B ℤ)
        (fun _ => AddMonoidHom.id _) (fun _ _ => rfl)
        (b2b_dualLocalSystem (b2_constLocalSystem B ℤ)) (fun _ => LinearEquiv.refl ℚ _)
        (fun _ _ => rfl) b) :=
  (dualRestriction_quotientIso_comp _ _ _ (fun _ _ => rfl) (fun _ _ _ h => h) _ _
    (fun _ _ => rfl)).1 b

#print axioms dualRestrictionQuotientMap_mk
#print axioms dualRestriction_quotientIso_comp

end HodgeLean.Foundations.Program
