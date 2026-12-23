module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.RelativePrymProjectorMarkProofs
import HodgeLean.Foundations.Program.G34Native.MarkedRelativePrymData

/-! Implication from an ambient period marking and projector conjugacy to a
unique marking on the saturated projector factor with prescribed ambient values.
The ambient marking and projector conjugacy are supplied inputs. -/

noncomputable section
open HodgeLean.Papers HodgeLean.RealDefs HodgeLean.Adapters
open scoped CategoryTheory.MonObj TensorProduct

namespace HodgeLean.Foundations.Program.G34Native

/-- Equivalences over the same ambient marking agree on the saturated factor.
Source: `b65y_saturation_equiv`, `projectorLattice_eq_saturation`, and submodule extensionality. -/
public theorem saturatedProjectorMarkOfAmbient_eq
    {M : Type*} [AddCommGroup M] {N : Type} [AddCommGroup N] [Module.IsTorsionFree ℤ N]
    (a : Module.End ℤ M) (p : N →+ N) (d : ℕ) (hd : d ≠ 0)
    (hp : ∀ y, p (p y) = d • p y)
    (ambient : M ≃ₗ[ℤ] N) (ha : ∀ x, ambient (a x) = p (ambient x))
    (e : b63l_saturation (LinearMap.range a) ≃ₗ[ℤ] projectorLattice p d)
    (he : ∀ x, (e x : N) = ambient (x : M)) :
    saturatedProjectorMarkOfAmbient a p d hd hp ambient ha = e :=
  saturatedProjectorMarkOfAmbient_eq_aux a p d hd hp ambient ha e he

example
    {M : Type*} [AddCommGroup M] {N : Type} [AddCommGroup N] [Module.IsTorsionFree ℤ N]
    (a : Module.End ℤ M) (p : N →+ N) (d : ℕ) (hd : d ≠ 0)
    (hp : ∀ y, p (p y) = d • p y)
    (ambient : M ≃ₗ[ℤ] N) (ha : ∀ x, ambient (a x) = p (ambient x))
    (e : b63l_saturation (LinearMap.range a) ≃ₗ[ℤ] projectorLattice p d)
    (he : ∀ x, (e x : N) = ambient (x : M)) :
    saturatedProjectorMarkOfAmbient a p d hd hp ambient ha = e :=
  saturatedProjectorMarkOfAmbient_eq a p d hd hp ambient ha e he

/-- The restricted marking has the same ambient value as the original marking.
Source: `b65y_saturation_equiv` and `LinearEquiv.ofEq`. -/
public theorem saturatedProjectorMarkOfAmbient_apply_coe
    {M : Type*} [AddCommGroup M] {N : Type} [AddCommGroup N]
    [Module.IsTorsionFree ℤ N]
    (a : Module.End ℤ M) (p : N →+ N) (d : ℕ) (hd : d ≠ 0)
    (hp : ∀ y, p (p y) = d • p y)
    (ambient : M ≃ₗ[ℤ] N) (ha : ∀ x, ambient (a x) = p (ambient x))
    (x : b63l_saturation (LinearMap.range a)) :
    (saturatedProjectorMarkOfAmbient a p d hd hp ambient ha x : N) =
      ambient (x : M) :=
  saturatedProjectorMarkOfAmbient_apply_coe_aux a p d hd hp ambient ha x

private def twiceInt : Module.End ℤ ℤ := LinearMap.id + LinearMap.id

private theorem twiceInt_apply (x : ℤ) : twiceInt x = x + x := rfl

example :
    (1 : ℤ) ∉ LinearMap.range twiceInt ∧
      ∃ x : b63l_saturation (LinearMap.range twiceInt),
        (x : ℤ) = 1 ∧
        ∃ (hsq : ∀ y, twiceInt.toAddMonoidHom (twiceInt.toAddMonoidHom y) =
              2 • twiceInt.toAddMonoidHom y)
          (hcomm : ∀ y, LinearEquiv.neg ℤ (twiceInt y) =
              twiceInt.toAddMonoidHom (LinearEquiv.neg ℤ y)),
          (saturatedProjectorMarkOfAmbient twiceInt twiceInt.toAddMonoidHom 2
            (by decide) hsq (LinearEquiv.neg ℤ) hcomm x : ℤ) = -1 := by
  have hsat : (1 : ℤ) ∈ b63l_saturation (LinearMap.range twiceInt) := by
    exact ⟨2, by decide, 1, rfl⟩
  have hsq (y : ℤ) :
      twiceInt.toAddMonoidHom (twiceInt.toAddMonoidHom y) =
        2 • twiceInt.toAddMonoidHom y :=
    (twiceInt_apply _).trans (two_nsmul _).symm
  have hcomm (y : ℤ) : LinearEquiv.neg ℤ (twiceInt y) =
      twiceInt.toAddMonoidHom (LinearEquiv.neg ℤ y) :=
    (map_neg twiceInt y).symm
  refine ⟨?_, ⟨1, hsat⟩, rfl, hsq, hcomm, ?_⟩
  · rintro ⟨y, hy⟩
    rw [twiceInt_apply] at hy
    omega
  · exact saturatedProjectorMarkOfAmbient_apply_coe twiceInt twiceInt.toAddMonoidHom 2
      (by decide) hsq (LinearEquiv.neg ℤ) hcomm ⟨1, hsat⟩

local notation "Family" => markedPrintedGeometricPrymFamily.toPrymFamily
local notation "Cover" => markedPrintedGeometricPrymFamily.cover
local notation "Factor" => markedPrintedGeometricPrymFamily.factor

set_option maxHeartbeats 400000 in
example
    {W : TopologicalSpace.Opens (Fin 17 → ℂ)}
    (s : marked_smoothing_domain W → PrintedCoverIndex)
    (r : ℝ)
    (hmem : ∀ b : boundary_punctured 17, (∀ k, 0 < (b.val k).re) →
      (fun k ↦ (r : ℂ) * b.val k) ∈ (marked_smoothing_domain W : Set (Fin 17 → ℂ)))
    (H : b2_LatticeLocalSystem (boundary_punctured 17))
    (F : ∀ b, Submodule ℂ (H.cFiber b))
    (Q : ∀ b, LinearMap.BilinForm ℤ (H.fiber b))
    (h : b2_IsPolarizedTorusFamily (Fin 17 → ℂ) H F Q)
    (e : ∀ b hb, H.fiber b ≃+
      (Factor (s ⟨_, hmem b hb⟩)).lattice (Cover (s ⟨_, hmem b hb⟩)))
    (L : b2_LatticeLocalSystem (boundary_punctured 17))
    (a : ∀ b, Module.End ℤ (L.fiber b))
    (sat : ∀ b, H.fiber b ≃+ b63l_saturation (LinearMap.range (a b)))
    (ambient : ∀ b hb, L.fiber b ≃ₗ[ℤ] b3_periodLattice ℂ
      (Cover (s ⟨_, hmem b hb⟩)).C)
    (ha : ∀ b hb x, ambient b hb (a b x) =
      b4_groupEnd ℂ (Factor (s ⟨_, hmem b hb⟩)).coefficient (ambient b hb x))
    (hinclude : ∀ b hb x, (e b hb x : b3_periodLattice ℂ
      (Cover (s ⟨_, hmem b hb⟩)).C) = ambient b hb (sat b x : L.fiber b))
    (hFpull : ∀ b hb,
      let k := s ⟨_, hmem b hb⟩
      F b = ((Factor k).filtration (Cover k)).comap (b2_cplxMap (e b hb).toAddMonoidHom))
    (hQpull : ∀ b hb,
      let k := s ⟨_, hmem b hb⟩
      Q b = (projectorQ (b4_groupEnd ℂ (C := (Cover k).C) (Factor k).coefficient)
        (Factor k).denominator (Factor k).intersection).compl₁₂
          (e b hb).toIntLinearEquiv.toLinearMap (e b hb).toIntLinearEquiv.toLinearMap)
    (compare : ∀ b hb, b2b_dual (H.fiber b) ≃ₗ[ℚ]
      HQ ((Family).fiber (s ⟨_, hmem b hb⟩)).X 1)
    (hperiod : ∀ b hb x l,
      let k := s ⟨_, hmem b hb⟩
      (Factor k).h1 (Cover k) (compare b hb x) (e b hb l) = x l) :
    let V := b2b_vhs (Fin 17 → ℂ) H F Q h
    (∀ b hb, (V.F 1 b).map ((compare b hb).toLinearMap.baseChange ℂ) =
      b60c_F ((Family).fiber (s ⟨_, hmem b hb⟩))) ∧
    (∀ b hb x y,
      let k := s ⟨_, hmem b hb⟩
      V.Q b x y =
        polarizationForm (torusCohomology_cupProductOf ((Family).fiber k).X)
          ((Family).nondegenerate k) (compare b hb x) (compare b hb y)) := by
  let mark : ∀ b hb, H.fiber b ≃+
      (Factor (s ⟨_, hmem b hb⟩)).lattice (Cover (s ⟨_, hmem b hb⟩)) :=
    fun b hb ↦
      let k := s ⟨_, hmem b hb⟩
      let P := Factor k
      (sat b).trans (saturatedProjectorMarkOfAmbient (a b)
        (b4_groupEnd ℂ (C := (Cover k).C) P.coefficient)
        P.denominator P.denominator_ne_zero P.projector_sq (ambient b hb) (ha b hb)).toAddEquiv
  have hmark : mark = e := by
    funext b hb
    let target := (sat b).symm.trans (e b hb)
    have he := saturatedProjectorMarkOfAmbient_eq (a b)
      (b4_groupEnd ℂ (C := (Cover (s ⟨_, hmem b hb⟩)).C)
        (Factor (s ⟨_, hmem b hb⟩)).coefficient)
      _ (Factor (s ⟨_, hmem b hb⟩)).denominator_ne_zero
      (Factor (s ⟨_, hmem b hb⟩)).projector_sq (ambient b hb) (ha b hb)
      target.toIntLinearEquiv (fun x ↦ by
        change (e b hb ((sat b).symm x) : _) = ambient b hb (x : L.fiber b)
        rw [hinclude, AddEquiv.apply_symm_apply])
    calc
      mark b hb = (sat b).trans target := congrArg
        (fun f ↦ (sat b).trans f.toAddEquiv) he
      _ = e b hb := AddEquiv.ext fun x ↦
        congrArg (e b hb) ((sat b).symm_apply_apply x)
  subst e
  exact selectedFactor_vhs_comparisons s r hmem H F Q h mark hFpull hQpull compare hperiod

end HodgeLean.Foundations.Program.G34Native
