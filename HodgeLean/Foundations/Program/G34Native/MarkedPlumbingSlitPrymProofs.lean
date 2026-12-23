module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.MarkedPlumbingSlitPrymDefs
public import HodgeLean.Foundations.Program.RelativeTorusVHS
import HodgeLean.Foundations.Program.G34Native.RelativePrymVHSComparison

@[expose] public section

noncomputable section

open HodgeLean.RealDefs HodgeLean.Adapters

namespace HodgeLean.Foundations.Program.G34Native.MarkedPlumbingSlitPrym

local notation "Prym⟦" e ", " he "⟧" => GeometricPrymFamily.toPrymFamily (markedPlumbingTransportedPrymFamily e he)
local notation "V⟦" L ", " F ", " Q ", " h "⟧" => b2b_vhs (Fin 17 → ℂ) L F Q h

local notation "Geo⟦" e ", " he "⟧" => markedPlumbingTransportedPrymFamily e he

set_option maxHeartbeats 400000 in
private def factorPeriodMark {G : Type} [Group G] [Fintype G] {r : ℕ}
    (C : GaloisCurveCover G r) (B : CurveFactorData C) :
    B.lattice C ≃+ b2_abelianLattice (B.fiber C).X :=
  letI : Module.Finite ℤ (b3_periodLattice ℂ C.C) := b3_periodLattice_finite (Module.finrank_self ℂ)
  letI : Module.Free ℤ (b3_periodLattice ℂ C.C) := b3_periodLattice_free
  saturatedFactorMark (b4_groupEnd ℂ B.coefficient) B.denominator B.projector_sq
    B.denominator_ne_zero (b3_periodF ℂ C.C) (b3_isWeightOne (Module.finrank_self ℂ))
    (b4_groupEnd_periodF C.holomorphic_action B.coefficient) B.intersection
    (b3_intersectionForm_isRiemannForm (Module.finrank_self ℂ) B.intersection B.intersection_spec)
    (B.operator C) (B.operator_sq C) (B.operator_preserves C)

set_option maxHeartbeats 400000 in
private theorem factorPeriodEval {G : Type} [Group G] [Fintype G] {r : ℕ}
    (C : GaloisCurveCover G r) (B : CurveFactorData C)
    (x : HQ (B.fiber C).X 1) (l : B.lattice C) :
    b63g4_periodEval (B.fiber C).X (factorPeriodMark C B l) x = B.h1 C x l :=
  rfl

set_option maxHeartbeats 400000 in
private theorem slitCharacterEval (e : Fin 17 → ℕ) (he : ∀ j, 0 < e j)
    (L : b2_LatticeLocalSystem (boundary_punctured 17))
    (mark : ∀ b hb, L.fiber b ≃+ Homology e he (chartPoint e b hb))
    (b : boundary_punctured 17) (hb : ∀ j, 0 < (b.val j).re)
    (x : b2b_dual (L.fiber b)) (l : L.fiber b) :
    ((Geo⟦e, he⟧).factor (chartPoint e b hb)).h1
      ((Geo⟦e, he⟧).cover (chartPoint e b hb)) (cmp e he L mark b hb x) (mark b hb l) =
        x l := by
  let C := (Geo⟦e, he⟧).cover (chartPoint e b hb)
  let B := (Geo⟦e, he⟧).factor (chartPoint e b hb)
  let χ := x.comp (mark b hb).symm.toIntLinearEquiv.toLinearMap
  let k := mark b hb l
  have hc₁ : cmp e he L mark b hb x = compare e he (chartPoint e b hb) χ := by
    unfold cmp
    rfl
  have hc₂ : compare e he (chartPoint e b hb) χ = (B.h1 C).symm χ.toAddMonoidHom := by
    unfold compare
    rfl
  have hc := hc₁.trans hc₂
  exact (congrArg (fun y ↦ B.h1 C y k) hc).trans
      ((congrArg (fun y : B.lattice C →+ ℚ ↦ y k)
        ((B.h1 C).apply_symm_apply χ.toAddMonoidHom)).trans
        (congrArg x ((mark b hb).symm_apply_apply l)))

set_option maxHeartbeats 400000 in
private theorem slitPeriodEval (e : Fin 17 → ℕ) (he : ∀ j, 0 < e j)
    (L : b2_LatticeLocalSystem (boundary_punctured 17))
    (mark : ∀ b hb, L.fiber b ≃+ Homology e he (chartPoint e b hb))
    (b : boundary_punctured 17) (hb : ∀ j, 0 < (b.val j).re)
    (x : b2b_dual (L.fiber b)) (l : L.fiber b) :
    b63g4_periodEval ((Prym⟦e, he⟧).fiber (chartPoint e b hb)).X
      (factorPeriodMark ((Geo⟦e, he⟧).cover (chartPoint e b hb))
        ((Geo⟦e, he⟧).factor (chartPoint e b hb)) (mark b hb l)) (cmp e he L mark b hb x) = x l := by
  exact (factorPeriodEval _ _ _ _).trans (slitCharacterEval e he L mark b hb x l)

set_option maxHeartbeats 400000 in
theorem compare_filtration_aux
    (e : Fin 17 → ℕ) (he : ∀ j, 0 < e j)
    (L : b2_LatticeLocalSystem (boundary_punctured 17))
    (F : ∀ b, Submodule ℂ (L.cFiber b))
    (Q : ∀ b, LinearMap.BilinForm ℤ (L.fiber b))
    (h : b2_IsPolarizedTorusFamily (Fin 17 → ℂ) L F Q)
    (mark : ∀ b hb, L.fiber b ≃+ Homology e he (chartPoint e b hb))
    (hFpull : ∀ b hb, F b =
      (filtration e he (chartPoint e b hb)).comap
        (b2_cplxMap (mark b hb).toAddMonoidHom)) :
    ∀ b hb, ((V⟦L, F, Q, h⟧).F 1 b).map
      ((cmp e he L mark b hb).toLinearMap.baseChange ℂ) =
        b60c_F ((Prym⟦e, he⟧).fiber (chartPoint e b hb)) := by
  intro b hb
  let C := (Geo⟦e, he⟧).cover (chartPoint e b hb)
  let B := (Geo⟦e, he⟧).factor (chartPoint e b hb)
  letI : Module.Finite ℤ (b3_periodLattice ℂ C.C) := b3_periodLattice_finite (Module.finrank_self ℂ)
  letI : Module.Free ℤ (b3_periodLattice ℂ C.C) := b3_periodLattice_free
  letI : Module.Finite ℤ (B.lattice C) :=
    Module.Finite.of_injective (B.lattice C).subtype Subtype.val_injective
  letI : Module.Free ℤ (B.lattice C) :=
    Module.Free.of_basis (Submodule.basisOfPid (Module.Free.chooseBasis ℤ (b3_periodLattice ℂ C.C))
      (B.lattice C)).2
  let p := b4_groupEnd ℂ (C := C.C) B.coefficient
  let R := projectorQ p B.denominator B.intersection
  let hF := projectorWeightOne p B.denominator B.projector_sq B.denominator_ne_zero
    (b3_periodF ℂ C.C) (b3_isWeightOne (Module.finrank_self ℂ))
    (b4_groupEnd_periodF C.holomorphic_action B.coefficient)
  let hQ := projectorRiemann p B.denominator (b3_periodF ℂ C.C) B.intersection
    (b3_intersectionForm_isRiemannForm (Module.finrank_self ℂ) B.intersection B.intersection_spec)
  change (b2b_filtration (L.fiber b) (F b) 1).map
    ((cmp e he L mark b hb).toLinearMap.baseChange ℂ) = _
  rw [b2bpol_filtration_one, hFpull b hb]
  exact sixfold_markedHodgeOne (B.filtration C) hF R hQ (B.operator C)
    (B.operator_sq C) (B.operator_preserves C) (mark b hb) (cmp e he L mark b hb)
    (slitPeriodEval e he L mark b hb)

set_option maxHeartbeats 400000 in
theorem compare_polarization_aux
    (e : Fin 17 → ℕ) (he : ∀ j, 0 < e j)
    (L : b2_LatticeLocalSystem (boundary_punctured 17))
    (F : ∀ b, Submodule ℂ (L.cFiber b))
    (Q : ∀ b, LinearMap.BilinForm ℤ (L.fiber b))
    (h : b2_IsPolarizedTorusFamily (Fin 17 → ℂ) L F Q)
    (mark : ∀ b hb, L.fiber b ≃+ Homology e he (chartPoint e b hb))
    (hQpull : ∀ b hb, Q b =
      (form e he (chartPoint e b hb)).compl₁₂
        (mark b hb).toIntLinearEquiv.toLinearMap
        (mark b hb).toIntLinearEquiv.toLinearMap) :
    ∀ b hb x y, (V⟦L, F, Q, h⟧).Q b x y =
      polarizationForm
        (torusCohomology_cupProductOf ((Prym⟦e, he⟧).fiber (chartPoint e b hb)).X)
        ((Prym⟦e, he⟧).nondegenerate (chartPoint e b hb))
        (cmp e he L mark b hb x) (cmp e he L mark b hb y) := by
  intro b hb x y
  let C := (Geo⟦e, he⟧).cover (chartPoint e b hb)
  let B := (Geo⟦e, he⟧).factor (chartPoint e b hb)
  letI : Module.Finite ℤ (b3_periodLattice ℂ C.C) := b3_periodLattice_finite (Module.finrank_self ℂ)
  letI : Module.Free ℤ (b3_periodLattice ℂ C.C) := b3_periodLattice_free
  letI : Module.Finite ℤ (B.lattice C) :=
    Module.Finite.of_injective (B.lattice C).subtype Subtype.val_injective
  letI : Module.Free ℤ (B.lattice C) :=
    Module.Free.of_basis (Submodule.basisOfPid (Module.Free.chooseBasis ℤ (b3_periodLattice ℂ C.C))
      (B.lattice C)).2
  let p := b4_groupEnd ℂ (C := C.C) B.coefficient
  let R := projectorQ p B.denominator B.intersection
  let hF := projectorWeightOne p B.denominator B.projector_sq B.denominator_ne_zero
    (b3_periodF ℂ C.C) (b3_isWeightOne (Module.finrank_self ℂ))
    (b4_groupEnd_periodF C.holomorphic_action B.coefficient)
  let hQ := projectorRiemann p B.denominator (b3_periodF ℂ C.C) B.intersection
    (b3_intersectionForm_isRiemannForm (Module.finrank_self ℂ) B.intersection B.intersection_spec)
  change b2b_dualForm (L.fiber b) (Q b) x y = _
  rw [hQpull b hb]
  exact sixfold_markedDualForm (B.filtration C) hF R hQ (B.operator C)
    (B.operator_sq C) (B.operator_preserves C) (mark b hb) (cmp e he L mark b hb)
    (slitPeriodEval e he L mark b hb) x y

private theorem integerValued_iff_of_surjective {A D : Type*} (period : A → D)
    (hs : Function.Surjective period) (source : A → ℚ) (target : D → ℚ)
    (heval : ∀ z, target (period z) = source z) :
    (∀ z, ∃ m : ℤ, source z = (m : ℚ)) ↔
      (∀ l, ∃ m : ℤ, target l = (m : ℚ)) := by
  constructor
  · intro h l
    obtain ⟨z, rfl⟩ := hs l
    obtain ⟨m, hm⟩ := h z
    exact ⟨m, (heval z).trans hm⟩
  · intro h z
    obtain ⟨m, hm⟩ := h (period z)
    exact ⟨m, (heval z).symm.trans hm⟩

set_option maxHeartbeats 400000 in
theorem compare_integrality_aux
    (e : Fin 17 → ℕ) (he : ∀ j, 0 < e j)
    (L : b2_LatticeLocalSystem (boundary_punctured 17))
    (F : ∀ b, Submodule ℂ (L.cFiber b))
    (Q : ∀ b, LinearMap.BilinForm ℤ (L.fiber b))
    (h : b2_IsPolarizedTorusFamily (Fin 17 → ℂ) L F Q)
    (mark : ∀ b hb, L.fiber b ≃+ Homology e he (chartPoint e b hb))
    (Λ : ∀ b, Submodule ℤ ((V⟦L, F, Q, h⟧).L.fiber b))
    (hΛ : ∀ b (x : b2b_dual (L.fiber b)),
      x ∈ Λ b ↔ ∀ l : L.fiber b, ∃ m : ℤ, x l = (m : ℚ)) :
    ∀ b hb x, x ∈ Λ b ↔
      ∀ l, ∃ m : ℤ, b63g4_periodEval ((Prym⟦e, he⟧).fiber (chartPoint e b hb)).X l
        (cmp e he L mark b hb x) = (m : ℚ) := by
  intro b hb x
  change b2b_dual (L.fiber b) at x
  let C := (Geo⟦e, he⟧).cover (chartPoint e b hb)
  let B := (Geo⟦e, he⟧).factor (chartPoint e b hb)
  let period := (mark b hb).trans (factorPeriodMark C B)
  let eval : b2_abelianLattice (B.fiber C).X → ℚ :=
    fun l ↦ b63g4_periodEval (B.fiber C).X l (cmp e he L mark b hb x)
  exact (hΛ b x).trans
    (integerValued_iff_of_surjective (A := L.fiber b)
      (D := b2_abelianLattice (B.fiber C).X) (fun z ↦ period z) period.surjective
      (fun z ↦ x z) eval
      (slitPeriodEval e he L mark b hb x))

end HodgeLean.Foundations.Program.G34Native.MarkedPlumbingSlitPrym
