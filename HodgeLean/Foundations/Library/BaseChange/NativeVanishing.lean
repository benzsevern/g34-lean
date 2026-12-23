module

public import HodgeLean.Ported.NYLL.SchemeTheory.Cohomology.Sheaves.ModuleSheafPresheaf

@[expose] public section

noncomputable section
open CategoryTheory AlgebraicGeometry
namespace HodgeLean.Foundations.Library.BaseChange

/-- Positive Čech vanishing is unchanged by forgetting structural coefficients.
Source: Hartshorne, Algebraic Geometry, III.4 (the alternating Čech complex);
Stacks Project, Tag 01FG (Čech cohomology of sheaves).
Consumer: OpenConsumer.lean, native residue-field positive vanishing for U2 frames.
-/
theorem native_positive_vanishing_transfer
    {K C : CommRingCat} {Z : Scheme}
    (r : Z ⟶ Spec K) (s : Spec K ⟶ Spec C)
    (N : Z.Modules) (A : Z.OrderedAffineCover) (i : ℕ)
    (h : Subsingleton ((Scheme.Modules.toOModulePresheaf
      (R := C) (r ≫ s) N).HSucc A i)) :
    Subsingleton ((Scheme.Modules.toOModulePresheaf
      (R := K) r N).HSucc A i) := by
  have hd (j : ℕ)
      (v : (Scheme.Modules.toOModulePresheaf (R := K) r N).cochain A j) :
      (Scheme.Modules.toOModulePresheaf (R := C) (r ≫ s) N).d A j
        (show (Scheme.Modules.toOModulePresheaf (R := C) (r ≫ s) N).cochain A j
          from fun a => v a) =
      (Scheme.Modules.toOModulePresheaf (R := K) r N).d A j v := by
    funext a
    rw [OModulePresheaf.d_apply, OModulePresheaf.d_apply]
    apply Finset.sum_congr rfl
    intro k hk
    rfl
  rw [Submodule.Quotient.subsingleton_iff, Submodule.eq_top_iff'] at h ⊢
  intro z
  let zC : (Scheme.Modules.toOModulePresheaf (R := C) (r ≫ s) N).cochain A (i + 1) :=
    fun a => z.val a
  have hz : (Scheme.Modules.toOModulePresheaf (R := C) (r ≫ s) N).d A (i + 1) zC = 0 := by
    exact (hd (i + 1) z.val).trans z.property
  obtain ⟨v, hv⟩ := h ⟨zC, hz⟩
  let vK : (Scheme.Modules.toOModulePresheaf (R := K) r N).cochain A i := fun a => v a
  exact ⟨vK, (hd i vK).symm.trans hv⟩

#print axioms native_positive_vanishing_transfer
end HodgeLean.Foundations.Library.BaseChange
