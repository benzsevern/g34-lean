module

public import HodgeLean.Foundations.Library.LocalSystem.DualRestrictionProofs

@[expose] public section

/-!
# Restriction of dual local systems to a sublattice (unit L3 of the Leray chain S)

For lattice local systems `L`, `H` and fibrewise injective additive maps `e_b : H_b →+ L_b`
carrying the transport of `H` to the transport of `L` (the law of `saturationMark_transport`),
restriction `ρ_b φ = φ ∘ e_b` (`dualRestriction`) is a flat map
`b2b_dualLocalSystem L → b2b_dualLocalSystem H`, onto on every fibre (`ℚ` is divisible, so
`ℚ`-valued maps extend along an injective map of abelian groups), its kernels form a family stable
under transport, and the induced map from the quotient local system by that family is flat and
bijective on every fibre (`dualRestriction_quotientIso`).

Scope: implication from the transport law and fibrewise injectivity of `e` to the statements above;
general linear algebra of local systems, no G34 term. The consumer is unit G1
(`prymCohomology_iso`), with `e = saturationMark`.
-/

noncomputable section

namespace HodgeLean.Foundations.Program

variable {B : Type*} [TopologicalSpace B]

/-- Restriction evaluates as `ρ_b φ x = φ (e_b x)`. Source: Bourbaki, *Algèbre*, ch. II (1970 ed.),
§2, no. 5 (transpose of a linear map, citation not checked against the text). -/
theorem dualRestriction_apply (L H : b2_LatticeLocalSystem B)
    (e : ∀ b, H.fiber b →+ L.fiber b) (b : B) (φ : b2b_dual (L.fiber b))
    (x : H.fiber b) :
    dualRestriction L H e b φ x = φ (e b x) :=
  dualRestriction_apply_aux L H e b φ x

example (B : Type*) [TopologicalSpace B] (b : B)
    (φ : b2b_dual ((b2_constLocalSystem B ℤ).fiber b))
    (x : (b2_constLocalSystem B ℤ).fiber b) :
    dualRestriction (b2_constLocalSystem B ℤ) (b2_constLocalSystem B ℤ)
      (fun _ => AddMonoidHom.id _) b φ x = φ x :=
  dualRestriction_apply _ _ _ b φ x

/-- Restriction along a family `e` carrying transport of `H` to transport of `L` is flat: it commutes with the
contragredient transports of the two dual local systems. Source: Deligne, LNM 163 (1970), ch. I, §1 (dual local systems,
citation not checked against the text); Voisin, *Hodge Theory and Complex Algebraic Geometry I* (2002), ch. 9 (citation
not checked against the text). -/
theorem dualRestriction_transport (L H : b2_LatticeLocalSystem B)
    (e : ∀ b, H.fiber b →+ L.fiber b)
    (he : ∀ {b b' : B} (γ : Path.Homotopic.Quotient b b') (x : H.fiber b),
      e b' (H.transport γ x) = L.transport γ (e b x))
    {b b' : B} (γ : Path.Homotopic.Quotient b b') (φ : (b2b_dualLocalSystem L).fiber b) :
    (b2b_dualLocalSystem H).transport γ (dualRestriction L H e b φ) =
      dualRestriction L H e b' ((b2b_dualLocalSystem L).transport γ φ) :=
  dualRestriction_transport_aux L H e he γ φ

example (B : Type*) [TopologicalSpace B] {b b' : B} (γ : Path.Homotopic.Quotient b b')
    (φ : (b2b_dualLocalSystem (b2_constLocalSystem B ℤ)).fiber b) :
    (b2b_dualLocalSystem (b2_constLocalSystem B ℤ)).transport γ
        (dualRestriction (b2_constLocalSystem B ℤ) (b2_constLocalSystem B ℤ)
          (fun _ => AddMonoidHom.id _) b φ) =
      dualRestriction (b2_constLocalSystem B ℤ) (b2_constLocalSystem B ℤ)
        (fun _ => AddMonoidHom.id _) b'
        ((b2b_dualLocalSystem (b2_constLocalSystem B ℤ)).transport γ φ) :=
  dualRestriction_transport _ _ _ (fun _ _ => rfl) γ φ

/-- Restriction along an injective `e_b` is onto: every `ℤ`-linear `ψ : H_b → ℚ` extends along `e_b` to `L_b`, because
`ℚ` is a divisible, hence injective, abelian group. Source: Lang, *Algebra*, rev. 3rd ed. (2002), ch. XX, §4 (injective
modules: a divisible abelian group is injective, citation not checked against the text); Mathlib
`Module.Baer.of_divisible`. -/
theorem dualRestriction_surjective (L H : b2_LatticeLocalSystem B)
    (e : ∀ b, H.fiber b →+ L.fiber b) (b : B) (hinj : Function.Injective (e b)) :
    Function.Surjective (dualRestriction L H e b) :=
  dualRestriction_surjective_aux L H e b hinj

example (B : Type*) [TopologicalSpace B] (b : B) :
    Function.Surjective (dualRestriction (b2_constLocalSystem B ℤ) (b2_constLocalSystem B ℤ)
      (fun _ => AddMonoidHom.id _) b) :=
  dualRestriction_surjective _ _ _ b fun _ _ h => h

/-- The kernels of restriction form a family stable under transport of `b2b_dualLocalSystem L`, an
admissible family for `d1_LocalSystem.quotient`. Source: Deligne, LNM 163 (1970), ch. I, §1
(citation not checked against the text); `d1_LocalSystem.flatMap_ker_transport`. -/
theorem dualRestriction_ker_transport (L H : b2_LatticeLocalSystem B)
    (e : ∀ b, H.fiber b →+ L.fiber b)
    (he : ∀ {b b' : B} (γ : Path.Homotopic.Quotient b b') (x : H.fiber b),
      e b' (H.transport γ x) = L.transport γ (e b x))
    {b b' : B} (γ : Path.Homotopic.Quotient b b') (φ : (b2b_dualLocalSystem L).fiber b) :
    φ ∈ LinearMap.ker (dualRestriction L H e b) →
      (b2b_dualLocalSystem L).transport γ φ ∈ LinearMap.ker (dualRestriction L H e b') :=
  dualRestriction_ker_transport_aux L H e he γ φ

example (B : Type*) [TopologicalSpace B] {b b' : B} (γ : Path.Homotopic.Quotient b b')
    (φ : (b2b_dualLocalSystem (b2_constLocalSystem B ℤ)).fiber b)
    (hφ : φ ∈ LinearMap.ker (dualRestriction (b2_constLocalSystem B ℤ)
      (b2_constLocalSystem B ℤ) (fun _ => AddMonoidHom.id _) b)) :
    (b2b_dualLocalSystem (b2_constLocalSystem B ℤ)).transport γ φ ∈
      LinearMap.ker (dualRestriction (b2_constLocalSystem B ℤ) (b2_constLocalSystem B ℤ)
        (fun _ => AddMonoidHom.id _) b') :=
  dualRestriction_ker_transport _ _ _ (fun _ _ => rfl) γ φ hφ

/-- **The quotient isomorphism.** With `N b = ker ρ_b`, the map induced by restriction from the quotient local system
`b2b_dualLocalSystem L ⧸ N` to `b2b_dualLocalSystem H` is bijective on every fibre and commutes with transport: a flat
isomorphism of local systems, stated fibrewise. Source: Bourbaki, *Algèbre*, ch. II (1970 ed.), §2, no. 5 (citation not
checked against the text); Voisin, *Hodge Theory and Complex Algebraic Geometry I* (2002), ch. 9 (local-system form,
citation not checked against the text). -/
theorem dualRestriction_quotientIso (L H : b2_LatticeLocalSystem B)
    (e : ∀ b, H.fiber b →+ L.fiber b)
    (he : ∀ {b b' : B} (γ : Path.Homotopic.Quotient b b') (x : H.fiber b),
      e b' (H.transport γ x) = L.transport γ (e b x))
    (hinj : ∀ b, Function.Injective (e b))
    (hN : ∀ {b b' : B} (γ : Path.Homotopic.Quotient b b') (φ : (b2b_dualLocalSystem L).fiber b),
      φ ∈ LinearMap.ker (dualRestriction L H e b) →
        (b2b_dualLocalSystem L).transport γ φ ∈ LinearMap.ker (dualRestriction L H e b')) :
    (∀ b, Function.Bijective
      ((b2b_dualLocalSystem L).quotientLift (fun b => LinearMap.ker (dualRestriction L H e b)) hN
        (b2b_dualLocalSystem H) (dualRestriction L H e) (fun _ => le_rfl) b)) ∧
    ∀ {b b' : B} (γ : Path.Homotopic.Quotient b b')
      (y : ((b2b_dualLocalSystem L).quotient
        (fun b => LinearMap.ker (dualRestriction L H e b)) hN).fiber b),
      (b2b_dualLocalSystem H).transport γ
          ((b2b_dualLocalSystem L).quotientLift (fun b => LinearMap.ker (dualRestriction L H e b))
            hN (b2b_dualLocalSystem H) (dualRestriction L H e) (fun _ => le_rfl) b y) =
        (b2b_dualLocalSystem L).quotientLift (fun b => LinearMap.ker (dualRestriction L H e b))
          hN (b2b_dualLocalSystem H) (dualRestriction L H e) (fun _ => le_rfl) b'
          (((b2b_dualLocalSystem L).quotient
            (fun b => LinearMap.ker (dualRestriction L H e b)) hN).transport γ y) :=
  dualRestriction_quotientIso_aux L H e he hinj hN

example (B : Type*) [TopologicalSpace B] (b : B)
    (hN : ∀ {b b' : B} (γ : Path.Homotopic.Quotient b b')
      (φ : (b2b_dualLocalSystem (b2_constLocalSystem B ℤ)).fiber b),
      φ ∈ LinearMap.ker (dualRestriction (b2_constLocalSystem B ℤ) (b2_constLocalSystem B ℤ)
        (fun _ => AddMonoidHom.id _) b) →
        (b2b_dualLocalSystem (b2_constLocalSystem B ℤ)).transport γ φ ∈
          LinearMap.ker (dualRestriction (b2_constLocalSystem B ℤ) (b2_constLocalSystem B ℤ)
            (fun _ => AddMonoidHom.id _) b')) :
    Function.Bijective
      ((b2b_dualLocalSystem (b2_constLocalSystem B ℤ)).quotientLift
        (fun b => LinearMap.ker (dualRestriction (b2_constLocalSystem B ℤ)
          (b2_constLocalSystem B ℤ) (fun _ => AddMonoidHom.id _) b)) hN
        (b2b_dualLocalSystem (b2_constLocalSystem B ℤ))
        (dualRestriction (b2_constLocalSystem B ℤ) (b2_constLocalSystem B ℤ)
          (fun _ => AddMonoidHom.id _)) (fun _ => le_rfl) b) :=
  (dualRestriction_quotientIso _ _ _ (fun _ _ => rfl) (fun _ _ _ h => h) hN).1 b

#print axioms dualRestriction_apply
#print axioms dualRestriction_transport
#print axioms dualRestriction_surjective
#print axioms dualRestriction_ker_transport
#print axioms dualRestriction_quotientIso

end HodgeLean.Foundations.Program
