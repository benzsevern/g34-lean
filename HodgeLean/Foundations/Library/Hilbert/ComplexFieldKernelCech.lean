module

public import HodgeLean.Foundations.Library.Hilbert.ComplexFieldKernelCechProofs
public import HodgeLean.Foundations.Library.Hilbert.HyperplaneDescent
public import HodgeLean.Foundations.Library.BaseChange.NativeCoverVanishing

/-! # Complex projective kernel Čech comparison

Implication from the saturated chart presentation to a comparison on the
standard cover. The application uses native regularity to obtain the kernel
vanishing component needed by the complex leg of Unit 6.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits ProjSpaceCech
open AlgebraicGeometry.Scheme.Modules

namespace HodgeLean.Foundations.Library.Hilbert

/-- Compare the native ideal complex to the twisted restriction kernel.
Source: Nitsure, Construction of Hilbert and Quot Schemes, §5, Use of
m-Regularity (checked against source), with the standard chart presentation. -/
theorem complexProj_kernel_standard_cech {n : ℕ} {I : SaturatedIdeal n}
    {J : (degreeProjectiveSpace n).left.IdealSheafData}
    (hIJ : ComplexProjPresents I J) (d i : ℕ) :
    let q := (Scheme.Modules.pullbackPushforwardAdjunction J.subschemeι).unit.app
      (projectiveDegreeTwist n d)
    Nonempty (GradedModule.H ((idealCechModule n I.ideal).shift (d : ℤ)) (i + 1) ≃ₗ[ℂ]
      (toOModulePresheaf (R := ℂ) (degreeProjectiveSpace n).hom (kernel q)).HSucc
        (AlgebraicGeometry.ProjSpace.stdCover ℂ n) i) :=
  ComplexFieldKernelCechProofs.complexProj_kernel_standard_cech_aux hIJ d i

-- The kernel clause of the complex degree bound used by Unit 6.
example {n : ℕ} {I : SaturatedIdeal n}
    {J : (degreeProjectiveSpace n).left.IdealSheafData}
    (hIJ : ComplexProjPresents I J) (m d : ℕ) (hd : m ≤ d)
    (hreg : ∀ j : ℕ, 0 < j → Subsingleton
      (GradedModule.H ((idealCechModule n I.ideal).shift ((m : ℤ) - j)) j))
    (C : (degreeProjectiveSpace n).left.OrderedAffineCover) (i : ℕ) :
    let q := (Scheme.Modules.pullbackPushforwardAdjunction J.subschemeι).unit.app
      (projectiveDegreeTwist n d)
    (kernel q).IsQuasicoherent →
      Subsingleton ((toOModulePresheaf (R := ℂ) (degreeProjectiveSpace n).hom (kernel q)).HSucc
        C i) := by
  dsimp only
  intro hqc
  let D := idealCechModule n I.ideal
  have h := native_regularity_iterate D m hreg (d - m + (i + 1)) (i + 1) (Nat.succ_pos i)
  have ht : ((m + (d - m + (i + 1)) : ℕ) : ℤ) - ((i + 1 : ℕ) : ℤ) = (d : ℤ) := by
    rw [← Nat.add_assoc, Nat.add_sub_of_le hd, Nat.cast_add, add_sub_cancel_right]
  rw [ht] at h
  obtain ⟨e⟩ := complexProj_kernel_standard_cech hIJ d i
  exact BaseChange.native_cover_positive_vanishing_transfer ℂ inferInstance _
    (degreeProjectiveSpace n).hom (inferInstanceAs (IsSeparated (ProjSpace.π ℂ n)))
    _ hqc _ C i ⟨fun a b => e.symm.injective (h.elim _ _)⟩

-- The presentation premise is inhabited for the whole projective line.
example : ∃ I : SaturatedIdeal 1,
    ComplexProjPresents I (⊥ : (degreeProjectiveSpace 1).left.IdealSheafData) :=
  complexProj_exists_saturatedIdeal ⊥

#print axioms complexProj_kernel_standard_cech

end HodgeLean.Foundations.Library.Hilbert
