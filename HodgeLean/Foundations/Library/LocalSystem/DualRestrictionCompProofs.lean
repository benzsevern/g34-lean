module

public import HodgeLean.Foundations.Library.LocalSystem.DualRestrictionCompDefs

@[expose] public section

noncomputable section

namespace HodgeLean.Foundations.Program

variable {B : Type*} [TopologicalSpace B]

theorem dualRestrictionQuotientMap_mk_aux (L H : b2_LatticeLocalSystem B)
    (e : ∀ b, H.fiber b →+ L.fiber b)
    (he : ∀ {b b' : B} (γ : Path.Homotopic.Quotient b b') (x : H.fiber b),
      e b' (H.transport γ x) = L.transport γ (e b x))
    (M : d1_LocalSystem B) (μ : ∀ b, M.fiber b ≃ₗ[ℚ] b2b_dual (L.fiber b))
    (hμ : ∀ {b b' : B} (γ : Path.Homotopic.Quotient b b') (x : M.fiber b),
      μ b' (M.transport γ x) = (b2b_dualLocalSystem L).transport γ (μ b x))
    (b : B) (x : M.fiber b) (y : H.fiber b) :
    dualRestrictionQuotientMap L H e he M μ hμ b (dualRestrictionQuotientMk L H e he M μ hμ b x) y =
      μ b x (e b y) := by
  rfl

theorem dualRestriction_quotientIso_comp_aux (L H : b2_LatticeLocalSystem B)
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
          ((dualRestrictionQuotient L H e he M μ hμ).transport γ y) := by
  have hN : ∀ {b b' : B} (γ : Path.Homotopic.Quotient b b') (x : M.fiber b),
      x ∈ LinearMap.ker (dualRestrictionComp L H e M μ b) →
        M.transport γ x ∈ LinearMap.ker (dualRestrictionComp L H e M μ b') :=
    fun γ x hx => dualRestrictionComp_ker_transport L H e he M μ hμ γ x hx
  have hflat : ∀ {b b' : B} (γ : Path.Homotopic.Quotient b b') (x : M.fiber b),
      (b2b_dualLocalSystem H).transport γ (dualRestrictionComp L H e M μ b x) =
        dualRestrictionComp L H e M μ b' (M.transport γ x) :=
    fun γ x => (dualRestriction_transport L H e he γ (μ _ x)).trans
      (congrArg (dualRestriction L H e _) (hμ γ x).symm)
  have hsurj : ∀ b, Function.Surjective (dualRestrictionComp L H e M μ b) := by
    intro b y
    obtain ⟨φ, hφ⟩ := dualRestriction_surjective L H e b (hinj b) y
    exact ⟨(μ b).symm φ,
      (congrArg (dualRestriction L H e b) ((μ b).apply_symm_apply φ)).trans hφ⟩
  exact ⟨fun b => d1_LocalSystem.quotientLift_bijective M
      (fun b => LinearMap.ker (dualRestrictionComp L H e M μ b)) hN (b2b_dualLocalSystem H)
      (dualRestrictionComp L H e M μ) (fun _ => le_rfl) b rfl (hsurj b),
    fun γ y => d1_LocalSystem.quotientLift_transport M
      (fun b => LinearMap.ker (dualRestrictionComp L H e M μ b)) hN (b2b_dualLocalSystem H)
      (dualRestrictionComp L H e M μ) (fun _ => le_rfl) hflat γ y⟩

#print axioms dualRestrictionQuotientMap_mk_aux
#print axioms dualRestriction_quotientIso_comp_aux

end HodgeLean.Foundations.Program
