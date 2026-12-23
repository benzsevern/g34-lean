module

public import HodgeLean.Foundations.Library.LocalSystem.QuotientDefs

@[expose] public section

noncomputable section

namespace HodgeLean.Foundations.Program

namespace d1_LocalSystem

variable {B : Type*} [TopologicalSpace B]

theorem quotient_transport_mk_aux (L : d1_LocalSystem B) (N : ∀ b, Submodule ℚ (L.fiber b))
    (hN : ∀ {b b' : B} (γ : Path.Homotopic.Quotient b b') (x : L.fiber b),
      x ∈ N b → L.transport γ x ∈ N b')
    {b b' : B} (γ : Path.Homotopic.Quotient b b') (x : L.fiber b) :
    (L.quotient N hN).transport γ (L.quotientMk N hN b x) =
      L.quotientMk N hN b' (L.transport γ x) := by
  rfl

theorem quotientMk_surjective_aux (L : d1_LocalSystem B) (N : ∀ b, Submodule ℚ (L.fiber b))
    (hN : ∀ {b b' : B} (γ : Path.Homotopic.Quotient b b') (x : L.fiber b),
      x ∈ N b → L.transport γ x ∈ N b') (b : B) :
    Function.Surjective (L.quotientMk N hN b) :=
  Submodule.mkQ_surjective (N b)

theorem quotientMk_ker_aux (L : d1_LocalSystem B) (N : ∀ b, Submodule ℚ (L.fiber b))
    (hN : ∀ {b b' : B} (γ : Path.Homotopic.Quotient b b') (x : L.fiber b),
      x ∈ N b → L.transport γ x ∈ N b') (b : B) :
    LinearMap.ker (L.quotientMk N hN b) = N b :=
  Submodule.ker_mkQ (N b)

theorem flatMap_ker_transport_aux (L M : d1_LocalSystem B)
    (f : ∀ b, L.fiber b →ₗ[ℚ] M.fiber b)
    (hflat : ∀ {b b' : B} (γ : Path.Homotopic.Quotient b b') (x : L.fiber b),
      M.transport γ (f b x) = f b' (L.transport γ x))
    {b b' : B} (γ : Path.Homotopic.Quotient b b') (x : L.fiber b) :
    x ∈ LinearMap.ker (f b) → L.transport γ x ∈ LinearMap.ker (f b') := by
  intro hx
  rw [LinearMap.mem_ker] at hx ⊢
  rw [← hflat γ x, hx, map_zero]

theorem quotientLift_mk_aux (L : d1_LocalSystem B) (N : ∀ b, Submodule ℚ (L.fiber b))
    (hN : ∀ {b b' : B} (γ : Path.Homotopic.Quotient b b') (x : L.fiber b),
      x ∈ N b → L.transport γ x ∈ N b')
    (M : d1_LocalSystem B) (f : ∀ b, L.fiber b →ₗ[ℚ] M.fiber b)
    (hf : ∀ b, N b ≤ LinearMap.ker (f b)) (b : B) (x : L.fiber b) :
    L.quotientLift N hN M f hf b (L.quotientMk N hN b x) = f b x := by
  rfl

theorem quotientLift_transport_aux (L : d1_LocalSystem B) (N : ∀ b, Submodule ℚ (L.fiber b))
    (hN : ∀ {b b' : B} (γ : Path.Homotopic.Quotient b b') (x : L.fiber b),
      x ∈ N b → L.transport γ x ∈ N b')
    (M : d1_LocalSystem B) (f : ∀ b, L.fiber b →ₗ[ℚ] M.fiber b)
    (hf : ∀ b, N b ≤ LinearMap.ker (f b))
    (hflat : ∀ {b b' : B} (γ : Path.Homotopic.Quotient b b') (x : L.fiber b),
      M.transport γ (f b x) = f b' (L.transport γ x))
    {b b' : B} (γ : Path.Homotopic.Quotient b b') (y : (L.quotient N hN).fiber b) :
    M.transport γ (L.quotientLift N hN M f hf b y) =
      L.quotientLift N hN M f hf b' ((L.quotient N hN).transport γ y) := by
  obtain ⟨x, rfl⟩ := quotientMk_surjective_aux L N hN b y
  rw [quotient_transport_mk_aux L N hN γ x, quotientLift_mk_aux L N hN M f hf b x,
    quotientLift_mk_aux L N hN M f hf b' (L.transport γ x)]
  exact hflat γ x

theorem quotientLift_bijective_aux (L : d1_LocalSystem B) (N : ∀ b, Submodule ℚ (L.fiber b))
    (hN : ∀ {b b' : B} (γ : Path.Homotopic.Quotient b b') (x : L.fiber b),
      x ∈ N b → L.transport γ x ∈ N b')
    (M : d1_LocalSystem B) (f : ∀ b, L.fiber b →ₗ[ℚ] M.fiber b)
    (hf : ∀ b, N b ≤ LinearMap.ker (f b)) (b : B)
    (hker : LinearMap.ker (f b) = N b) (hsurj : Function.Surjective (f b)) :
    Function.Bijective (L.quotientLift N hN M f hf b) := by
  refine ⟨LinearMap.ker_eq_bot.mp (Submodule.ker_liftQ_eq_bot (N b) (f b) (hf b) hker.le), ?_⟩
  intro z
  obtain ⟨x, hx⟩ := hsurj z
  exact ⟨L.quotientMk N hN b x, (quotientLift_mk_aux L N hN M f hf b x).trans hx⟩

#print axioms quotient_transport_mk_aux
#print axioms quotientMk_surjective_aux
#print axioms quotientMk_ker_aux
#print axioms flatMap_ker_transport_aux
#print axioms quotientLift_mk_aux
#print axioms quotientLift_transport_aux
#print axioms quotientLift_bijective_aux

end d1_LocalSystem

end HodgeLean.Foundations.Program
