module

public import HodgeLean.Foundations.Library.LocalSystem.DualRestrictionDefs
public import HodgeLean.Foundations.Library.LocalSystem.Quotient
public import Mathlib.Algebra.Category.Grp.Injective

@[expose] public section

noncomputable section

open CategoryTheory

namespace HodgeLean.Foundations.Program

variable {B : Type*} [TopologicalSpace B]

namespace DualRestrictionProofs

/-- Transport along `γ` followed by the groupoid inverse of `γ` is the identity on a fibre of a
lattice local system.
Source: `CategoryTheory.Groupoid.comp_inv` and `CategoryTheory.Functor.map_id`. -/
theorem latticeTransport_inv_cancel (L : b2_LatticeLocalSystem B) {b b' : B}
    (γ : Path.Homotopic.Quotient b b') (y : L.fiber b) :
    (L.functor.map (CategoryTheory.Groupoid.inv
      (show FundamentalGroupoid.mk b ⟶ FundamentalGroupoid.mk b' from γ))).hom
        (L.transport γ y) = y := by
  change (L.functor.map (show FundamentalGroupoid.mk b ⟶ FundamentalGroupoid.mk b' from γ) ≫
    L.functor.map (CategoryTheory.Groupoid.inv
      (show FundamentalGroupoid.mk b ⟶ FundamentalGroupoid.mk b' from γ))).hom y = y
  rw [← L.functor.map_comp, CategoryTheory.Groupoid.comp_inv, L.functor.map_id]
  rfl

end DualRestrictionProofs

theorem dualRestriction_apply_aux (L H : b2_LatticeLocalSystem B)
    (e : ∀ b, H.fiber b →+ L.fiber b) (b : B) (φ : b2b_dual (L.fiber b))
    (x : H.fiber b) :
    dualRestriction L H e b φ x = φ (e b x) := by
  rfl

theorem dualRestriction_transport_aux (L H : b2_LatticeLocalSystem B)
    (e : ∀ b, H.fiber b →+ L.fiber b)
    (he : ∀ {b b' : B} (γ : Path.Homotopic.Quotient b b') (x : H.fiber b),
      e b' (H.transport γ x) = L.transport γ (e b x))
    {b b' : B} (γ : Path.Homotopic.Quotient b b') (φ : (b2b_dualLocalSystem L).fiber b) :
    (b2b_dualLocalSystem H).transport γ (dualRestriction L H e b φ) =
      dualRestriction L H e b' ((b2b_dualLocalSystem L).transport γ φ) := by
  obtain ⟨ψ, rfl⟩ : ∃ ψ : b2b_dual (L.fiber b), ψ = φ := ⟨φ, rfl⟩
  refine LinearMap.ext (R := ℤ) (M := H.fiber b') (M₃ := ℚ) fun x => ?_
  obtain ⟨y, rfl⟩ := (H.transport γ).surjective x
  change ψ (e b ((H.functor.map (Groupoid.inv
      (show FundamentalGroupoid.mk b ⟶ FundamentalGroupoid.mk b' from γ))).hom
        (H.transport γ y))) =
    ψ ((L.functor.map (Groupoid.inv
      (show FundamentalGroupoid.mk b ⟶ FundamentalGroupoid.mk b' from γ))).hom
        (e b' (H.transport γ y)))
  rw [DualRestrictionProofs.latticeTransport_inv_cancel H γ y, he γ y,
    DualRestrictionProofs.latticeTransport_inv_cancel L γ (e b y)]

theorem dualRestriction_surjective_aux (L H : b2_LatticeLocalSystem B)
    (e : ∀ b, H.fiber b →+ L.fiber b) (b : B) (hinj : Function.Injective (e b)) :
    Function.Surjective (dualRestriction L H e b) := by
  intro ψ
  obtain ⟨g, hg⟩ := (Module.Baer.of_divisible ℚ).extension_property (e b).toIntLinearMap hinj ψ
  exact ⟨g, hg⟩

theorem dualRestriction_ker_transport_aux (L H : b2_LatticeLocalSystem B)
    (e : ∀ b, H.fiber b →+ L.fiber b)
    (he : ∀ {b b' : B} (γ : Path.Homotopic.Quotient b b') (x : H.fiber b),
      e b' (H.transport γ x) = L.transport γ (e b x))
    {b b' : B} (γ : Path.Homotopic.Quotient b b') (φ : (b2b_dualLocalSystem L).fiber b) :
    φ ∈ LinearMap.ker (dualRestriction L H e b) →
      (b2b_dualLocalSystem L).transport γ φ ∈ LinearMap.ker (dualRestriction L H e b') := by
  exact d1_LocalSystem.flatMap_ker_transport (b2b_dualLocalSystem L) (b2b_dualLocalSystem H)
    (dualRestriction L H e) (fun γ φ => dualRestriction_transport_aux L H e he γ φ) γ φ

theorem dualRestriction_quotientIso_aux (L H : b2_LatticeLocalSystem B)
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
            (fun b => LinearMap.ker (dualRestriction L H e b)) hN).transport γ y) := by
  exact ⟨fun b => d1_LocalSystem.quotientLift_bijective _ _ hN _ _ _ b rfl
      (dualRestriction_surjective_aux L H e b (hinj b)),
    fun γ y => d1_LocalSystem.quotientLift_transport _ _ hN _ _ _
      (fun γ φ => dualRestriction_transport_aux L H e he γ φ) γ y⟩

#print axioms dualRestriction_apply_aux
#print axioms dualRestriction_transport_aux
#print axioms dualRestriction_surjective_aux
#print axioms dualRestriction_ker_transport_aux
#print axioms dualRestriction_quotientIso_aux

end HodgeLean.Foundations.Program
