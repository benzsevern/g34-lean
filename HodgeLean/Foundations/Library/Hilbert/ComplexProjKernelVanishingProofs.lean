module

public import HodgeLean.Foundations.Library.Hilbert.ComplexFieldKernelCech
import HodgeLean.Foundations.Library.BaseChange.ResidueFibreSections
import HodgeLean.Foundations.Library.Hilbert.HilbertFibreIdentificationProofs
import HodgeLean.Ported.NYLL.SchemeTheory.Modules.Quasicoherent.QuasicoherentKernelGlobal
import HodgeLean.Ported.NYLL.SchemeTheory.ProjectiveSpace.TwistingSheafFiniteType

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory ProjSpaceCech
open AlgebraicGeometry.Scheme.Modules

namespace HodgeLean.Foundations.Library.Hilbert.ComplexProjKernelVanishingProofs

set_option maxHeartbeats 400000 in
theorem complexProj_kernel_vanishes_of_native_regularity_aux {n : ℕ}
    {J : (degreeProjectiveSpace n).left.IdealSheafData} {I : SaturatedIdeal n}
    (hIJ : ComplexProjPresents I J) (m : ℕ)
    (hreg : ∀ i : ℕ, 0 < i → Subsingleton
      (GradedModule.H ((idealCechModule n I.ideal).shift ((m : ℤ) - i)) i))
    (d : ℕ) (hd : m ≤ d) (C : (degreeProjectiveSpace n).left.OrderedAffineCover) (i : ℕ) :
    let q := (pullbackPushforwardAdjunction J.subschemeι).unit.app (projectiveDegreeTwist n d)
    Subsingleton ((toOModulePresheaf (R := ℂ) (degreeProjectiveSpace n).hom (kernel q)).HSucc
      C i) := by
  dsimp only
  let X := (degreeProjectiveSpace n).left
  let M := projectiveDegreeTwist n d
  let ι := J.subschemeι
  let N := (pushforward ι).obj ((Scheme.Modules.pullback ι).obj M)
  let q : M ⟶ N := (pullbackPushforwardAdjunction ι).unit.app M
  let O : X.Modules := 𝟙_ X.Modules
  letI : O.IsQuasicoherent :=
    (SheafOfModules.isQuasicoherent X.ringCatSheaf).prop_of_iso
      (coproductUniqueIso (fun _ : Fin 1 => SheafOfModules.unit X.ringCatSheaf))
      (inferInstanceAs ((SheafOfModules.free (R := X.ringCatSheaf) (Fin 1)).IsQuasicoherent))
  letI : M.IsQuasicoherent :=
    (SheafOfModules.isQuasicoherent X.ringCatSheaf).prop_of_iso
      ((sheafOfModulesEquivalence X).functor.mapIso (λ_ M))
      (ProjSpace.isQuasicoherent_tensor_twistingSheaf ℂ n O d)
  letI : ((Scheme.Modules.pullback ι).obj M).IsQuasicoherent :=
    HilbertFibreIdentificationProofs.pullback_isQuasicoherent ι M
  letI : N.IsQuasicoherent := pushforward_isQuasicoherent_of_qcqs ι _
  have hqc : (kernel q).IsQuasicoherent := isQuasicoherent_kernel q
  have hv := native_regularity_iterate (idealCechModule n I.ideal) m hreg
    (d - m + (i + 1)) (i + 1) (Nat.succ_pos i)
  have hdegree : ((m + (d - m + (i + 1)) : ℕ) : ℤ) - ((i + 1 : ℕ) : ℤ) = (d : ℤ) := by
    rw [← Nat.add_assoc, Nat.add_sub_of_le hd, Nat.cast_add, add_sub_cancel_right]
  rw [hdegree] at hv
  obtain ⟨e⟩ := complexProj_kernel_standard_cech hIJ d i
  exact BaseChange.native_cover_positive_vanishing_transfer ℂ inferInstance _
    (degreeProjectiveSpace n).hom (inferInstanceAs (IsSeparated (ProjSpace.π ℂ n)))
    _ hqc _ C i ⟨fun a b => e.symm.injective (hv.elim _ _)⟩

#print axioms complexProj_kernel_vanishes_of_native_regularity_aux

end HodgeLean.Foundations.Library.Hilbert.ComplexProjKernelVanishingProofs
