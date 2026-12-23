module

public import HodgeLean.Ported.NYLL.SchemeTheory.Cohomology.Cech.ProjSpaceCechGradedModule
public import HodgeLean.Ported.NYLL.SchemeTheory.Cohomology.Cech.ProjSpaceCechGradedModuleDSq
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.Basic.Complex.Basic

@[expose] public section

/-! # Classes and exact sequences for native graded Čech complexes -/
noncomputable section
open ProjSpaceCech
namespace HodgeLean.Foundations.Library.Hilbert

/-- The canonical map from native cocycles to their cohomology classes.
Source: Hartshorne III.4, Čech cohomology. -/
def cechClass {n : ℕ} (D : GradedModule ℂ n) :
    (i : ℕ) → LinearMap.ker (GradedModule.d D i) →ₗ[ℂ] GradedModule.H D i
  | 0 => LinearMap.id
  | _ + 1 => Submodule.mkQ _

theorem cechClass_surjective {n : ℕ} (D : GradedModule ℂ n) (i : ℕ) :
    Function.Surjective (cechClass D i) := by
  cases i with
  | zero => exact Function.surjective_id
  | succ i => exact Submodule.mkQ_surjective _

theorem cechClass_natural {n : ℕ} {A B : GradedModule ℂ n}
    (f : GradedModule.Hom A B) (i : ℕ) (z : LinearMap.ker (GradedModule.d A i)) :
    GradedModule.Hom.HMap f i (cechClass A i z) =
      cechClass B i (GradedModule.Hom.cochainMapKer f i z) := by
  cases i <;> rfl

/-- A cochain whose differential is zero represents a boundary class in the next degree.
Source: Hartshorne III.4, definition of Čech coboundaries. -/
theorem cechClass_boundary {n : ℕ} (D : GradedModule ℂ n) (i : ℕ)
    (w : GradedModule.cochain D i)
    (h : GradedModule.d D (i + 1) (GradedModule.d D i w) = 0) :
    cechClass D (i + 1) ⟨GradedModule.d D i w, h⟩ = 0 :=
  (Submodule.Quotient.mk_eq_zero _).mpr ⟨w, rfl⟩

section Sequence
variable {n : ℕ} {A B C : GradedModule ℂ n}
variable (f : GradedModule.Hom A B) (g : GradedModule.Hom B C)
variable (hf : ∀ i, Function.Injective (GradedModule.Hom.cochainMap f i))
variable (hg : ∀ i, Function.Surjective (GradedModule.Hom.cochainMap g i))
variable (hex : ∀ i, LinearMap.range (GradedModule.Hom.cochainMap f i) =
    LinearMap.ker (GradedModule.Hom.cochainMap g i))

local notation "F" => GradedModule.Hom.cochainMap f
local notation "G" => GradedModule.Hom.cochainMap g

include hex in
theorem cech_comp_zero (i : ℕ) (w : GradedModule.cochain A i) : G i (F i w) = 0 :=
  LinearMap.mem_ker.mp (hex i ▸ LinearMap.mem_range_self _ w)

/-- Linear lifting of cocycles across a degreewise short exact sequence.
Source: Hartshorne III.4, construction of the connecting homomorphism. -/
def cechConnectingCycle (i : ℕ) :
    LinearMap.ker (GradedModule.d C i) →ₗ[ℂ]
      LinearMap.ker (GradedModule.d A (i + 1)) := by
  let s := Classical.choose ((G i).exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr (hg i)))
  have hs : ∀ x, G i (s x) = x := LinearMap.congr_fun
    (Classical.choose_spec ((G i).exists_rightInverse_of_surjective
      (LinearMap.range_eq_top.mpr (hg i))))
  let u : LinearMap.ker (GradedModule.d C i) →ₗ[ℂ]
      LinearMap.range (F (i + 1)) :=
    (GradedModule.d B i ∘ₗ s ∘ₗ (LinearMap.ker (GradedModule.d C i)).subtype).codRestrict _ (by
      intro z
      rw [hex]
      change G (i + 1) (GradedModule.d B i (s z.1)) = 0
      rw [← LinearMap.comp_apply, ← GradedModule.Hom.cochainMap_comm,
        LinearMap.comp_apply, hs]
      exact z.2)
  let e := LinearEquiv.ofInjective (F (i + 1)) (hf (i + 1))
  let k := e.symm.toLinearMap ∘ₗ u
  exact k.codRestrict _ (by
    intro z
    apply (hf (i + 2))
    rw [map_zero]
    change F (i + 1 + 1) (GradedModule.d A (i + 1) (k z)) = 0
    rw [← LinearMap.comp_apply, ← GradedModule.Hom.cochainMap_comm, LinearMap.comp_apply]
    have he : F (i + 1) (k z) = GradedModule.d B i (s z.1) :=
      congrArg Subtype.val (e.apply_symm_apply (u z))
    rw [he]
    exact LinearMap.congr_fun (GradedModule.d_sq B i) (s z.1))

/-- The connecting class on cocycles.
Source: Hartshorne III.4, construction of the connecting homomorphism. -/
def cechConnectingOnCycles (i : ℕ) :
    LinearMap.ker (GradedModule.d C i) →ₗ[ℂ] GradedModule.H A (i + 1) :=
  cechClass A (i + 1) ∘ₗ cechConnectingCycle f g hf hg hex i

include hf hg hex in
theorem cechConnectingCycle_lift (i : ℕ)
    (z : LinearMap.ker (GradedModule.d C i)) :
    ∃ w, G i w = z.1 ∧ F (i + 1) (cechConnectingCycle f g hf hg hex i z).1 =
      GradedModule.d B i w := by
  refine ⟨Classical.choose ((G i).exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr (hg i))) z.1, ?_, ?_⟩
  · exact LinearMap.congr_fun
      (Classical.choose_spec ((G i).exists_rightInverse_of_surjective
        (LinearMap.range_eq_top.mpr (hg i)))) z.1
  · exact congrArg Subtype.val
      ((LinearEquiv.ofInjective (F (i + 1)) (hf (i + 1))).apply_symm_apply _)

include hf hg hex in
theorem cechConnectingOnCycles_eq (i : ℕ)
    (z : LinearMap.ker (GradedModule.d C i))
    (w : GradedModule.cochain B i) (hw : G i w = z.1)
    (a : LinearMap.ker (GradedModule.d A (i + 1)))
    (ha : F (i + 1) a.1 = GradedModule.d B i w) :
    cechConnectingOnCycles f g hf hg hex i z = cechClass A (i + 1) a := by
  obtain ⟨w₀, hw₀, ha₀⟩ := cechConnectingCycle_lift f g hf hg hex i z
  have hd : w₀ - w ∈ LinearMap.range (F i) := by
    rw [hex, LinearMap.mem_ker, map_sub, hw₀, hw, sub_self]
  obtain ⟨b, hb⟩ := hd
  apply (Submodule.Quotient.eq _).mpr
  refine ⟨b, hf (i + 1) ?_⟩
  change F (i + 1) (GradedModule.d A i b) =
    F (i + 1) ((cechConnectingCycle f g hf hg hex i z).1 - a.1)
  rw [map_sub, ha₀, ha, ← map_sub, ← hb]
  exact (LinearMap.congr_fun (GradedModule.Hom.cochainMap_comm f i) b).symm

include hf hg hex in
theorem cechConnecting_boundary (i : ℕ)
    (z : LinearMap.ker (GradedModule.d C (i + 1)))
    (hz : z.1 ∈ LinearMap.range (GradedModule.d C i)) :
    cechConnectingOnCycles f g hf hg hex (i + 1) z = 0 := by
  obtain ⟨w, hw⟩ := hz
  obtain ⟨w', hw'⟩ := hg i w
  have hgw : G (i + 1) (GradedModule.d B i w') = z.1 := by
    rw [← LinearMap.comp_apply, ← GradedModule.Hom.cochainMap_comm,
      LinearMap.comp_apply, hw', hw]
  rw [cechConnectingOnCycles_eq f g hf hg hex (i + 1) z _ hgw 0 (by
    rw [Submodule.coe_zero, map_zero]; exact (LinearMap.congr_fun (GradedModule.d_sq B i) w').symm)]
  exact map_zero _

/-- The connecting homomorphism on native cohomology.
Source: Hartshorne III.4, the long exact cohomology sequence. -/
def cechConnecting : (i : ℕ) → GradedModule.H C i →ₗ[ℂ] GradedModule.H A (i + 1)
  | 0 => cechConnectingOnCycles f g hf hg hex 0
  | i + 1 => Submodule.liftQ _ (cechConnectingOnCycles f g hf hg hex (i + 1))
      (fun z hz => cechConnecting_boundary f g hf hg hex i z hz)

theorem cechConnecting_class (i : ℕ) (z : LinearMap.ker (GradedModule.d C i)) :
    cechConnecting f g hf hg hex i (cechClass C i z) =
      cechConnectingOnCycles f g hf hg hex i z := by
  cases i <;> rfl
include hf hex in
theorem cech_lift_closed (i : ℕ) (z : LinearMap.ker (GradedModule.d B i))
    (hz : G i z.1 = 0) :
    ∃ a : LinearMap.ker (GradedModule.d A i),
      GradedModule.Hom.cochainMapKer f i a = z := by
  obtain ⟨a, ha⟩ := (hex i).symm ▸ (LinearMap.mem_ker.mpr hz)
  have hac : GradedModule.d A i a = 0 := by
    apply hf (i + 1)
    rw [map_zero, ← LinearMap.comp_apply, ← GradedModule.Hom.cochainMap_comm,
      LinearMap.comp_apply, ha]
    exact z.2
  exact ⟨⟨a, hac⟩, Subtype.ext ha⟩

include hf hg hex in
theorem cech_exact_middle (i : ℕ) :
    LinearMap.range (GradedModule.Hom.HMap f i) =
      LinearMap.ker (GradedModule.Hom.HMap g i) := by
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    obtain ⟨a, rfl⟩ := cechClass_surjective A i x
    rw [LinearMap.mem_ker, cechClass_natural, cechClass_natural]
    have hzero : GradedModule.Hom.cochainMapKer g i
        (GradedModule.Hom.cochainMapKer f i a) = 0 :=
      Subtype.ext (cech_comp_zero f g hex i a.1)
    rw [hzero, map_zero]
  · intro x hx
    obtain ⟨z, rfl⟩ := cechClass_surjective B i x
    rw [LinearMap.mem_ker, cechClass_natural] at hx
    cases i with
    | zero =>
      obtain ⟨a, ha⟩ := cech_lift_closed f g hf hex 0 z (congrArg Subtype.val hx)
      exact ⟨cechClass A 0 a, by rw [cechClass_natural, ha]⟩
    | succ i =>
      obtain ⟨w, hw⟩ := (Submodule.Quotient.mk_eq_zero _).mp hx
      obtain ⟨w', hw'⟩ := hg i w
      change GradedModule.d C i w = G (i + 1) z.1 at hw
      let z' : LinearMap.ker (GradedModule.d B (i + 1)) :=
        ⟨z.1 - GradedModule.d B i w', by
          apply LinearMap.mem_ker.mpr
          rw [map_sub, z.2, show GradedModule.d B (i + 1) (GradedModule.d B i w') = 0 from
            LinearMap.congr_fun (GradedModule.d_sq B i) w', sub_zero]⟩
      have hz' : G (i + 1) z'.1 = 0 := by
        change G (i + 1) (z.1 - GradedModule.d B i w') = 0
        rw [map_sub, ← LinearMap.comp_apply, ← GradedModule.Hom.cochainMap_comm,
          LinearMap.comp_apply, hw', hw, sub_self]
      obtain ⟨a, ha⟩ := cech_lift_closed f g hf hex (i + 1) z' hz'
      refine ⟨cechClass A (i + 1) a, ?_⟩
      rw [cechClass_natural, ha]
      apply (Submodule.Quotient.eq _).mpr
      refine ⟨-w', ?_⟩
      change GradedModule.d B i (-w') = (z.1 - GradedModule.d B i w') - z.1
      rw [map_neg]; abel

include hf hg hex in
theorem cech_exact_connecting_right (i : ℕ) :
    LinearMap.range (GradedModule.Hom.HMap g i) =
      LinearMap.ker (cechConnecting f g hf hg hex i) := by
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    obtain ⟨w, rfl⟩ := cechClass_surjective B i x
    rw [cechClass_natural, LinearMap.mem_ker, cechConnecting_class]
    rw [cechConnectingOnCycles_eq f g hf hg hex i _ w.1 rfl 0 (by
      rw [Submodule.coe_zero, map_zero]; exact w.2.symm)]
    exact map_zero _
  · intro x hx
    obtain ⟨z, rfl⟩ := cechClass_surjective C i x
    rw [LinearMap.mem_ker, cechConnecting_class] at hx
    obtain ⟨w, hw, ha⟩ := cechConnectingCycle_lift f g hf hg hex i z
    obtain ⟨b, hb⟩ := (Submodule.Quotient.mk_eq_zero _).mp hx
    change GradedModule.d A i b = (cechConnectingCycle f g hf hg hex i z).1 at hb
    let w' : LinearMap.ker (GradedModule.d B i) := ⟨w - F i b, by
      apply LinearMap.mem_ker.mpr
      rw [map_sub, ← LinearMap.comp_apply, GradedModule.Hom.cochainMap_comm,
        LinearMap.comp_apply,
        hb, ha, sub_self]⟩
    refine ⟨cechClass B i w', ?_⟩
    rw [cechClass_natural]
    congr 1
    apply Subtype.ext
    change G i (w - F i b) = z.1
    rw [map_sub, hw, cech_comp_zero f g hex, sub_zero]

include hf hg hex in
theorem cech_exact_connecting_left (i : ℕ) :
    LinearMap.range (cechConnecting f g hf hg hex i) =
      LinearMap.ker (GradedModule.Hom.HMap f (i + 1)) := by
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    obtain ⟨z, rfl⟩ := cechClass_surjective C i x
    rw [cechConnecting_class]
    obtain ⟨w, hw, ha⟩ := cechConnectingCycle_lift f g hf hg hex i z
    change GradedModule.Hom.HMap f (i + 1)
      (cechClass A (i + 1) (cechConnectingCycle f g hf hg hex i z)) = 0
    rw [cechClass_natural]
    apply (Submodule.Quotient.mk_eq_zero _).mpr
    exact ⟨w, ha.symm⟩
  · intro x hx
    obtain ⟨a, rfl⟩ := cechClass_surjective A (i + 1) x
    rw [LinearMap.mem_ker, cechClass_natural] at hx
    obtain ⟨w, hw⟩ := (Submodule.Quotient.mk_eq_zero _).mp hx
    change GradedModule.d B i w = F (i + 1) a.1 at hw
    let z : LinearMap.ker (GradedModule.d C i) := ⟨G i w, by
      apply LinearMap.mem_ker.mpr
      rw [← LinearMap.comp_apply, GradedModule.Hom.cochainMap_comm,
        LinearMap.comp_apply,
        hw, cech_comp_zero f g hex]⟩
    refine ⟨cechClass C i z, ?_⟩
    rw [cechConnecting_class]
    exact cechConnectingOnCycles_eq f g hf hg hex i z w rfl a hw.symm

#print axioms cechConnecting
#print axioms cech_exact_middle
#print axioms cech_exact_connecting_right
#print axioms cech_exact_connecting_left
end Sequence
end HodgeLean.Foundations.Library.Hilbert
