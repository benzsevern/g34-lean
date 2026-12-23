module

public import HodgeLean.Foundations.Program.G34Native.Assembly.G34PaperHmwcB1B4Defs
import HodgeLean.Foundations.Library.BundleResolution.ModuleGlobalSectionHelpers
import HodgeLean.Foundations.Library.Families.ComplexRosatiSlice
import HodgeLean.Foundations.Library.Families.RelativeSymmetricLineDifference

/-! # Tensor-difference graph sign target -/

public noncomputable section

open AlgebraicGeometry AlgebraicGeometry.ComplexPoint AlgebraicTopology.Singular CategoryTheory
open GoodReductionJacobian TopologicalSpace
open HodgeLean.Adapters HodgeLean.Papers HodgeLean.RealDefs HodgeLean.Foundations
open HodgeLean.Foundations.Program HodgeLean.Foundations.Analytic
open HodgeLean.Foundations.Curves.Picard.LineBundles
open HodgeLean.Foundations.Library.Families.RelativeSymmetricLineTorsion
open HodgeLean.Foundations.Library.Families.RelativeSymmetricLineDifference
open scoped CategoryTheory.MonObj

namespace HodgeLean.Foundations.Program.G34Native.G34PaperHmwcContinuity.B1B4

open BoundaryPeriodTorus

local notation "F" => boundary_g34_universalFamily
local notation "Λ" => weil_period_Lattice (Fin 4 ⊕ Fin 4)
local notation "P" => Spec ↧ℂ

private theorem nonempty_complex_line_frame (K : Line P) : Nonempty (K.module ≅ unit P) := by
  obtain ⟨V, hV, ⟨e⟩⟩ := K.trivial (default : P)
  have htop : V = ⊤ := by
    refine eq_top_iff.2 fun t _ ↦ ?_
    have ht : t = (default : P) := Subsingleton.elim _ _
    exact ht ▸ hV
  exact Library.Families.ComplexRosatiUnits.nonempty_iso_of_pullback_ι_iso_of_eq_top V htop
    (((Scheme.Modules.restrictFunctorIsoPullback V.ι).app K.module).symm ≪≫
      e ≪≫ (pullbackUnit V.ι).symm)

private theorem complexFrameScalar_eq_one {K : (Spec ↧ℂ).Modules} (e : K ≅ unit P) (a : K ≅ K) :
    complexFrameScalar e a = 1 ↔ a = Iso.refl K := by
  constructor
  · intro h
    let k := Scheme.ΓSpecIso ↧ℂ
    let ev := BundleResolution.i1_module_unitHomEquivTop (unit P)
    have hv := congrArg (fun u : ℂˣ ↦ (u : ℂ)) h
    change k.hom (ev (e.symm ≪≫ a ≪≫ e).hom) = (1 : ℂ) at hv
    have he : k.hom (ev (e.symm ≪≫ a ≪≫ e).hom) = k.hom (ev (𝟙 (unit P))) := by
      rw [hv]
      exact (map_one k.hom.hom).symm
    have hcancel (r : Γ(P, ⊤)) : k.inv (k.hom r) = r :=
      DFunLike.congr_fun (congrArg CommRingCat.Hom.hom k.hom_inv_id) r
    have he' : e.symm ≪≫ a ≪≫ e = Iso.refl (unit P) := by
      apply Iso.ext
      apply ev.injective
      change ev (e.symm ≪≫ a ≪≫ e).hom = ev (𝟙 (unit P))
      exact (hcancel _).symm.trans ((congrArg (fun r : ℂ ↦ k.inv r) he).trans (hcancel _))
    have hc := congrArg (fun f : unit P ≅ unit P ↦ e ≪≫ f ≪≫ e.symm) he'
    have hc' : (a ≪≫ e) ≪≫ e.symm = Iso.refl K := by
      simpa only [← Iso.trans_assoc, Iso.self_symm_id, Iso.refl_trans, Iso.trans_refl] using hc
    rwa [Iso.trans_assoc, Iso.self_symm_id, Iso.trans_refl] at hc'
  · rintro rfl
    simp only [complexFrameScalar, Iso.refl_trans, Iso.symm_self_id, frameScalar_refl, map_one]

private theorem complexFrameScalar_trans {K : (Spec ↧ℂ).Modules} (e : K ≅ unit P) (a b : K ≅ K) :
    complexFrameScalar e (a ≪≫ b) = complexFrameScalar e a * complexFrameScalar e b := by
  have hc : e.symm ≪≫ (a ≪≫ b) ≪≫ e = (e.symm ≪≫ a ≪≫ e) ≪≫ (e.symm ≪≫ b ≪≫ e) := by
    calc
      _ = (e.symm ≪≫ a) ≪≫ (e ≪≫ e.symm) ≪≫ b ≪≫ e := by
        simp only [Iso.self_symm_id, Iso.refl_trans, Iso.trans_assoc]
      _ = _ := by simp only [Iso.trans_assoc]
  simp only [complexFrameScalar, hc, frameScalar_trans, map_mul]

private theorem complexFrameScalar_eq_sign {K : (Spec ↧ℂ).Modules} (e : K ≅ unit P) (a : K ≅ K)
    (hSquare : a ≪≫ a = Iso.refl K) (s : ℂ) (hs : s = 1 ∨ s = -1)
    (hSign : a = Iso.refl K ↔ s = 1) : (complexFrameScalar e a : ℂ) = s := by
  rcases hs with hs | hs
  · rw [(complexFrameScalar_eq_one e a).2 (hSign.2 hs), hs, Units.val_one]
  · have hUnit : complexFrameScalar e a * complexFrameScalar e a = 1 := by
      rw [← complexFrameScalar_trans, hSquare, (complexFrameScalar_eq_one e _).2 rfl]
    have hComplex : (complexFrameScalar e a : ℂ) * (complexFrameScalar e a : ℂ) = 1 * 1 := by
      simpa only [Units.val_mul, Units.val_one, mul_one] using
        congrArg (fun u : ℂˣ ↦ (u : ℂ)) hUnit
    rcases mul_self_eq_mul_self_iff.mp hComplex with hOne | hNeg
    · have hScalar : complexFrameScalar e a = 1 := Units.ext hOne
      have hNegOne : (-1 : ℂ) ≠ 1 := by norm_num
      exact (hNegOne (hs.symm.trans (hSign.1 ((complexFrameScalar_eq_one e a).1 hScalar)))).elim
    · exact hNeg.trans hs.symm

theorem graph_tensorDifference_signValues_aux (m : wtr_Domain 4) :
    let X := ((F).univ m).X
    let i := ι[X].left
    let z := η[X].left
    ∀ (L M : Line X.left) (NL : NormalizedInversion L i z)
      (NM : NormalizedInversion M i z) (s : Λ → ℂ),
      GraphSignValues m L NL s → GraphSignValues m M NM s →
      (∀ l : Λ, let x := (graphPeriodPoint m ((2 : ℝ)⁻¹) l).left
        ∀ hx : x ≫ i = x,
          let a := fixedLineAction L i x hx NL.iso
          let b := fixedLineAction M i x hx NM.iso
          a ≪≫ a = Iso.refl _ ∧ b ≪≫ b = Iso.refl _) →
      ∃ ND : NormalizedInversion (L.tensor M.dual) i z,
        ND.iso = tensorDifferenceLift L M i NL.iso NM.iso ∧
        GraphSignValues m (L.tensor M.dual) ND (fun _ : Λ ↦ (1 : ℂ)) := by
  intro X i z L M NL NM s hsL hsM hSquares
  let D := L.tensor M.dual
  let φ := tensorDifferenceLift L M i NL.iso NM.iso
  have difference_fixed (x : P ⟶ X.left) (hx : x ≫ i = x)
      (eL : (L.pullback x).module ≅ unit P) (eM : (M.pullback x).module ≅ unit P)
      (h : complexFrameScalar eL (fixedLineAction L i x hx NL.iso) =
        complexFrameScalar eM (fixedLineAction M i x hx NM.iso)) :
      fixedLineAction D i x hx φ = Iso.refl _ := by
    obtain ⟨eD⟩ := nonempty_complex_line_frame (D.pullback x)
    apply (complexFrameScalar_eq_one eD _).1
    rw [show complexFrameScalar eD (fixedLineAction D i x hx φ) =
      complexFrameScalar eL (fixedLineAction L i x hx NL.iso) *
        (complexFrameScalar eM (fixedLineAction M i x hx NM.iso))⁻¹ from
      fixedLineAction_tensorDifference_scalar L M i NL.iso NM.iso x hx eL eM eD,
      h, mul_inv_cancel]
  have hZero : fixedLineAction D i z NL.zero_fixed φ = Iso.refl _ := by
    obtain ⟨eL⟩ := nonempty_complex_line_frame (L.pullback z)
    obtain ⟨eM⟩ := nonempty_complex_line_frame (M.pullback z)
    exact difference_fixed z NL.zero_fixed eL eM
      (((complexFrameScalar_eq_one eL _).2 NL.normalized).trans
        ((complexFrameScalar_eq_one eM _).2 NM.normalized).symm)
  let ND : NormalizedInversion D i z := ⟨φ, NL.zero_fixed, hZero⟩
  refine ⟨ND, rfl, ?_⟩
  intro l
  obtain ⟨hx, hValues, hL⟩ := hsL l
  obtain ⟨_, _, hM⟩ := hsM l
  obtain ⟨hSquareL, hSquareM⟩ := hSquares l hx
  let x := (graphPeriodPoint m ((2 : ℝ)⁻¹) l).left
  obtain ⟨eL⟩ := nonempty_complex_line_frame (L.pullback x)
  obtain ⟨eM⟩ := nonempty_complex_line_frame (M.pullback x)
  have hScalarL := complexFrameScalar_eq_sign eL _ hSquareL (s l) hValues hL
  have hScalarM := complexFrameScalar_eq_sign eM _ hSquareM (s l) hValues hM
  have hFixed := difference_fixed x hx eL eM (Units.ext (hScalarL.trans hScalarM.symm))
  exact ⟨hx, Or.inl rfl, ⟨fun _ ↦ rfl, fun _ ↦ hFixed⟩⟩

#print axioms graph_tensorDifference_signValues_aux

end HodgeLean.Foundations.Program.G34Native.G34PaperHmwcContinuity.B1B4
