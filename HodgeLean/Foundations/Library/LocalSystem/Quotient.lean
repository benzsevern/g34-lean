module

public import HodgeLean.Foundations.Library.LocalSystem.QuotientProofs

@[expose] public section

/-!
# Quotient local systems (unit L3a of the Leray chain S)

Statements about `d1_LocalSystem.quotient`, the quotient of a rational local system by a family
of fibre subspaces stable under transport: transport of a class is the class of the transport
(`quotient_transport_mk`), the projection is onto with kernel `N b`, the kernel family of a flat
map is stable under transport, and a flat map vanishing on `N` descends to a flat map from the
quotient, bijective on a fibre where its kernel is `N b` and it is onto.

Scope: general linear algebra of local systems; no G34 term. The consumer is unit L3
(`dualRestriction_quotientIso`).
-/

noncomputable section

namespace HodgeLean.Foundations.Program

namespace d1_LocalSystem

variable {B : Type*} [TopologicalSpace B]

/-- Transport in the quotient local system sends the class of `x` to the class of the transport
of `x`.
Source: Deligne, LNM 163 (1970), ch. I, §1, *Équations différentielles à points singuliers
réguliers* (citation not checked against the text); Mathlib `Submodule.mapQ_apply`. -/
theorem quotient_transport_mk (L : d1_LocalSystem B) (N : ∀ b, Submodule ℚ (L.fiber b))
    (hN : ∀ {b b' : B} (γ : Path.Homotopic.Quotient b b') (x : L.fiber b),
      x ∈ N b → L.transport γ x ∈ N b')
    {b b' : B} (γ : Path.Homotopic.Quotient b b') (x : L.fiber b) :
    (L.quotient N hN).transport γ (L.quotientMk N hN b x) =
      L.quotientMk N hN b' (L.transport γ x) :=
  quotient_transport_mk_aux L N hN γ x

example (B : Type*) [TopologicalSpace B] {b b' : B} (γ : Path.Homotopic.Quotient b b')
    (x : (d1_constLocalSystem B ℚ).fiber b) :
    ((d1_constLocalSystem B ℚ).quotient (fun _ => ⊥) (fun _ _ h => h)).transport γ
        ((d1_constLocalSystem B ℚ).quotientMk (fun _ => ⊥) (fun _ _ h => h) b x) =
      (d1_constLocalSystem B ℚ).quotientMk (fun _ => ⊥) (fun _ _ h => h) b'
        ((d1_constLocalSystem B ℚ).transport γ x) :=
  quotient_transport_mk _ _ _ γ x

/-- The projection onto a quotient fibre is onto.
Source: Deligne, LNM 163 (1970), ch. I, §1, *Équations différentielles à points singuliers
réguliers* (citation not checked against the text); Mathlib `Submodule.mkQ_surjective`. -/
theorem quotientMk_surjective (L : d1_LocalSystem B) (N : ∀ b, Submodule ℚ (L.fiber b))
    (hN : ∀ {b b' : B} (γ : Path.Homotopic.Quotient b b') (x : L.fiber b),
      x ∈ N b → L.transport γ x ∈ N b') (b : B) :
    Function.Surjective (L.quotientMk N hN b) :=
  quotientMk_surjective_aux L N hN b

example (B : Type*) [TopologicalSpace B] (b : B) :
    Function.Surjective
      ((d1_constLocalSystem B ℚ).quotientMk (fun _ => ⊤) (fun _ _ _ => Submodule.mem_top) b) :=
  quotientMk_surjective _ _ _ b

/-- The kernel of the projection onto a quotient fibre is `N b`.
Source: Deligne, LNM 163 (1970), ch. I, §1, *Équations différentielles à points singuliers
réguliers* (citation not checked against the text); Mathlib `Submodule.ker_mkQ`. -/
theorem quotientMk_ker (L : d1_LocalSystem B) (N : ∀ b, Submodule ℚ (L.fiber b))
    (hN : ∀ {b b' : B} (γ : Path.Homotopic.Quotient b b') (x : L.fiber b),
      x ∈ N b → L.transport γ x ∈ N b') (b : B) :
    LinearMap.ker (L.quotientMk N hN b) = N b :=
  quotientMk_ker_aux L N hN b

example (B : Type*) [TopologicalSpace B] (b : B) :
    LinearMap.ker
      ((d1_constLocalSystem B ℚ).quotientMk (fun _ => ⊤) (fun _ _ _ => Submodule.mem_top) b) = ⊤ :=
  quotientMk_ker _ _ _ b

/-- The kernels of a flat family of linear maps form a family stable under transport, so they are an admissible
`N` for `quotient`. Source: Deligne, LNM 163 (1970), ch. I, §1, *Équations différentielles à points singuliers
réguliers* (citation not checked against the text); Voisin, *Hodge Theory and Complex Algebraic Geometry I*
(2002), ch. 9 (citation not checked against the text). -/
theorem flatMap_ker_transport (L M : d1_LocalSystem B)
    (f : ∀ b, L.fiber b →ₗ[ℚ] M.fiber b)
    (hflat : ∀ {b b' : B} (γ : Path.Homotopic.Quotient b b') (x : L.fiber b),
      M.transport γ (f b x) = f b' (L.transport γ x))
    {b b' : B} (γ : Path.Homotopic.Quotient b b') (x : L.fiber b) :
    x ∈ LinearMap.ker (f b) → L.transport γ x ∈ LinearMap.ker (f b') :=
  flatMap_ker_transport_aux L M f hflat γ x

example (B : Type*) [TopologicalSpace B] {b b' : B} (γ : Path.Homotopic.Quotient b b')
    (x : (d1_constLocalSystem B ℚ).fiber b) (hx : x ∈ LinearMap.ker (0 : ℚ →ₗ[ℚ] ℚ)) :
    (d1_constLocalSystem B ℚ).transport γ x ∈ LinearMap.ker (0 : ℚ →ₗ[ℚ] ℚ) :=
  flatMap_ker_transport (d1_constLocalSystem B ℚ) (d1_constLocalSystem B ℚ) (fun _ => 0)
    (fun _ _ => rfl) γ x hx

/-- The descended map sends the class of `x` to `f b x`.
Source: Deligne, LNM 163 (1970), ch. I, §1, *Équations différentielles à points singuliers
réguliers* (citation not checked against the text); Mathlib `Submodule.liftQ_apply`. -/
theorem quotientLift_mk (L : d1_LocalSystem B) (N : ∀ b, Submodule ℚ (L.fiber b))
    (hN : ∀ {b b' : B} (γ : Path.Homotopic.Quotient b b') (x : L.fiber b),
      x ∈ N b → L.transport γ x ∈ N b')
    (M : d1_LocalSystem B) (f : ∀ b, L.fiber b →ₗ[ℚ] M.fiber b)
    (hf : ∀ b, N b ≤ LinearMap.ker (f b)) (b : B) (x : L.fiber b) :
    L.quotientLift N hN M f hf b (L.quotientMk N hN b x) = f b x :=
  quotientLift_mk_aux L N hN M f hf b x

example (B : Type*) [TopologicalSpace B] (b : B) (x : (d1_constLocalSystem B ℚ).fiber b) :
    (d1_constLocalSystem B ℚ).quotientLift (fun _ => ⊥) (fun _ _ h => h)
        (d1_constLocalSystem B ℚ) (fun _ => LinearMap.id) (fun _ => bot_le) b
        ((d1_constLocalSystem B ℚ).quotientMk (fun _ => ⊥) (fun _ _ h => h) b x) = x :=
  quotientLift_mk _ _ _ _ _ _ b x

/-- A flat family of maps vanishing on `N` descends to a flat family on the quotient local
system.
Source: Deligne, LNM 163 (1970), ch. I, §1, *Équations différentielles à points singuliers
réguliers* (citation not checked against the text); Mathlib `Submodule.liftQ`. -/
theorem quotientLift_transport (L : d1_LocalSystem B) (N : ∀ b, Submodule ℚ (L.fiber b))
    (hN : ∀ {b b' : B} (γ : Path.Homotopic.Quotient b b') (x : L.fiber b),
      x ∈ N b → L.transport γ x ∈ N b')
    (M : d1_LocalSystem B) (f : ∀ b, L.fiber b →ₗ[ℚ] M.fiber b)
    (hf : ∀ b, N b ≤ LinearMap.ker (f b))
    (hflat : ∀ {b b' : B} (γ : Path.Homotopic.Quotient b b') (x : L.fiber b),
      M.transport γ (f b x) = f b' (L.transport γ x))
    {b b' : B} (γ : Path.Homotopic.Quotient b b') (y : (L.quotient N hN).fiber b) :
    M.transport γ (L.quotientLift N hN M f hf b y) =
      L.quotientLift N hN M f hf b' ((L.quotient N hN).transport γ y) :=
  quotientLift_transport_aux L N hN M f hf hflat γ y

example (B : Type*) [TopologicalSpace B] {b b' : B} (γ : Path.Homotopic.Quotient b b')
    (y : ((d1_constLocalSystem B ℚ).quotient (fun _ => ⊥) (fun _ _ h => h)).fiber b) :
    (d1_constLocalSystem B ℚ).transport γ
        ((d1_constLocalSystem B ℚ).quotientLift (fun _ => ⊥) (fun _ _ h => h)
          (d1_constLocalSystem B ℚ) (fun _ => LinearMap.id) (fun _ => bot_le) b y) =
      (d1_constLocalSystem B ℚ).quotientLift (fun _ => ⊥) (fun _ _ h => h)
        (d1_constLocalSystem B ℚ) (fun _ => LinearMap.id) (fun _ => bot_le) b'
        (((d1_constLocalSystem B ℚ).quotient (fun _ => ⊥) (fun _ _ h => h)).transport γ y) :=
  quotientLift_transport _ _ _ _ _ _ (fun _ _ => rfl) γ y

/-- On a fibre where `f b` is onto with kernel exactly `N b`, the descended map is bijective.
Source: Deligne, LNM 163 (1970), ch. I, §1, *Équations différentielles à points singuliers
réguliers* (citation not checked against the text); Mathlib `Submodule.ker_liftQ_eq_bot` and
`Submodule.range_liftQ`. -/
theorem quotientLift_bijective (L : d1_LocalSystem B) (N : ∀ b, Submodule ℚ (L.fiber b))
    (hN : ∀ {b b' : B} (γ : Path.Homotopic.Quotient b b') (x : L.fiber b),
      x ∈ N b → L.transport γ x ∈ N b')
    (M : d1_LocalSystem B) (f : ∀ b, L.fiber b →ₗ[ℚ] M.fiber b)
    (hf : ∀ b, N b ≤ LinearMap.ker (f b)) (b : B)
    (hker : LinearMap.ker (f b) = N b) (hsurj : Function.Surjective (f b)) :
    Function.Bijective (L.quotientLift N hN M f hf b) :=
  quotientLift_bijective_aux L N hN M f hf b hker hsurj

example (B : Type*) [TopologicalSpace B] (b : B) :
    Function.Bijective
      ((d1_constLocalSystem B ℚ).quotientLift (fun _ => ⊥) (fun _ _ h => h)
        (d1_constLocalSystem B ℚ) (fun _ => LinearMap.id) (fun _ => bot_le) b) :=
  quotientLift_bijective _ _ _ _ _ _ b LinearMap.ker_id Function.surjective_id

#print axioms quotient_transport_mk
#print axioms quotientMk_surjective
#print axioms quotientMk_ker
#print axioms flatMap_ker_transport
#print axioms quotientLift_mk
#print axioms quotientLift_transport
#print axioms quotientLift_bijective

end d1_LocalSystem

end HodgeLean.Foundations.Program
