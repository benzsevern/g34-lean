module

public import HodgeLean.Foundations.Program.VariationHodgeDefs
public import Mathlib.Topology.Connected.LocallyPathConnected
public import Other.AlgebraicGeometry.Cycle.ClassOnCycles

@[expose] public section

open AlgebraicGeometry CategoryTheory
open scoped BigOperators

namespace HodgeLean.Foundations.Library.Hilbert

universe u

namespace RelativeCycleIncidenceProofs

/-- Fibre-class incidence from effective representatives.
Source: G34 v1.5, Section 6, Lemma 6.1 (checked against source). -/
theorem relativeCycleIncidence_of_effectiveClassCoverage
    {M : Type*} {V : M → Type*} [∀ m, AddCommGroup (V m)] {W : Type*}
    (X : M → Scheme.{u}) (d : M → ℕ) [∀ m, CompactSpace (X m)]
    (component : ∀ m (x : X m), Order.coheight x = d m → V m)
    (frame : ∀ m, V m → W)
    {ι : Type*} {P : ι → Type*} (π : ∀ i, P i → M)
    (cycle : ∀ i (p : P i), codimensionCycleSubgroup (X (π i p)) (d (π i p)))
    (heffective : ∀ i (p : P i) (x : X (π i p)), 0 ≤ cycle i p x)
    (hcover : ∀ m (c : codimensionCycleSubgroup (X m) (d m)), (∀ x, 0 ≤ c x) →
      ∃ i, ∃ p : P i, ∃ h : π i p = m,
        cycleClassOnCyclesOfComponents (component m) (h ▸ cycle i p) =
          cycleClassOnCyclesOfComponents (component m) c)
    (m : M) (w : W) :
    w ∈ frame m '' (AddSubmonoid.closure
      {a | ∃ (x : X m) (hx : Order.coheight x = d m), a = component m x hx} : Set (V m)) ↔
      ∃ i, ∃ p : P i, π i p = m ∧
        frame (π i p) (cycleClassOnCyclesOfComponents (component (π i p)) (cycle i p)) = w := by
  classical
  let generators : Set (V m) :=
    {a | ∃ (x : X m) (hx : Order.coheight x = d m), a = component m x hx}
  let classMap := cycleClassOnCyclesOfComponents (component m)
  have realize (a : V m) (ha : a ∈ AddSubmonoid.closure generators) :
      ∃ c : codimensionCycleSubgroup (X m) (d m), (∀ x, 0 ≤ c x) ∧ classMap c = a := by
    induction ha using AddSubmonoid.closure_induction with
    | mem a ha =>
      obtain ⟨x, hx, rfl⟩ := ha
      refine ⟨codimensionCycleSubgroup.single x hx 1, ?_, ?_⟩
      · intro y
        rw [codimensionCycleSubgroup.single_apply]
        split
        · exact zero_le_one
        · exact le_rfl
      · simp only [classMap, cycleClassOnCyclesOfComponents_single, one_zsmul]
    | zero =>
      exact ⟨0, fun _ ↦ le_rfl, map_zero classMap⟩
    | add a b _ _ iha ihb =>
      obtain ⟨c, hc, hca⟩ := iha
      obtain ⟨c', hc', hcb⟩ := ihb
      exact ⟨c + c', fun x ↦ add_nonneg (hc x) (hc' x),
        (map_add classMap c c').trans (congrArg₂ (· + ·) hca hcb)⟩
  constructor
  · rintro ⟨a, ha, hwa⟩
    obtain ⟨c, hc, hca⟩ := realize a ha
    obtain ⟨i, p, h, hcycle⟩ := hcover m c hc
    refine ⟨i, p, h, ?_⟩
    cases h
    exact (congrArg (frame _) hcycle).trans
      ((congrArg (frame _) hca).trans hwa)
  · clear realize
    rintro ⟨i, p, rfl, hclass⟩
    refine ⟨classMap (cycle i p), ?_, hclass⟩
    let coefficients := compactCycleToFinsupp (cycle i p).val
    change Finsupp.linearCombination ℤ
      (fun x ↦ if hx : Order.coheight x = d (π i p) then component (π i p) x hx else 0)
        coefficients ∈ AddSubmonoid.closure generators
    rw [Finsupp.linearCombination_apply]
    refine sum_mem fun x hx ↦ ?_
    have hcodim : Order.coheight x = d (π i p) :=
      (cycle i p).property x (Finsupp.mem_support_iff.mp hx)
    have hgenerator : component (π i p) x hcodim ∈ AddSubmonoid.closure generators :=
      AddSubmonoid.subset_closure ⟨x, hcodim, rfl⟩
    have hnonneg : 0 ≤ coefficients x := heffective i p x
    change coefficients x •
      (if hx : Order.coheight x = d (π i p) then component (π i p) x hx else 0)
        ∈ AddSubmonoid.closure generators
    rw [dif_pos hcodim]
    have hsmul : coefficients x • component (π i p) x hcodim =
        (coefficients x).toNat • component (π i p) x hcodim :=
      (congrArg (fun n : ℤ ↦ n • component (π i p) x hcodim)
        (Int.toNat_of_nonneg hnonneg)).symm.trans (natCast_zsmul _ _)
    rw [hsmul]
    exact nsmul_mem hgenerator _

end RelativeCycleIncidenceProofs

theorem relativeCycleIncidence_of_effectiveCoverage_aux
    {M : Type*} {V : M → Type*} [∀ m, AddCommGroup (V m)] {W : Type*}
    (X : M → Scheme.{u}) (d : M → ℕ) [∀ m, CompactSpace (X m)]
    (component : ∀ m (x : X m), Order.coheight x = d m → V m)
    (frame : ∀ m, V m → W)
    {ι : Type*} {P : ι → Type*} (π : ∀ i, P i → M)
    (cycle : ∀ i (p : P i), codimensionCycleSubgroup (X (π i p)) (d (π i p)))
    (heffective : ∀ i (p : P i) (x : X (π i p)), 0 ≤ cycle i p x)
    (hcover : ∀ m (c : codimensionCycleSubgroup (X m) (d m)), (∀ x, 0 ≤ c x) →
      ∃ i, ∃ p : P i, ∃ h : π i p = m, (h ▸ cycle i p) = c)
    (m : M) (w : W) :
    w ∈ frame m '' (AddSubmonoid.closure
      {a | ∃ (x : X m) (hx : Order.coheight x = d m), a = component m x hx} : Set (V m)) ↔
      ∃ i, ∃ p : P i, π i p = m ∧
        frame (π i p) (cycleClassOnCyclesOfComponents (component (π i p)) (cycle i p)) = w := by
  refine RelativeCycleIncidenceProofs.relativeCycleIncidence_of_effectiveClassCoverage
    X d component frame π cycle heffective ?_ m w
  intro b c hc
  obtain ⟨i, p, e, he⟩ := hcover b c hc
  exact ⟨i, p, e, congrArg (cycleClassOnCyclesOfComponents (component b)) he⟩

theorem relativeCycleClass_locallyConstant_of_transport_aux
    {M : Type*} [TopologicalSpace M] {P : Type*} [TopologicalSpace P]
    [LocallyPathConnectedSpace P] (L : HodgeLean.Foundations.Program.d1_LocalSystem M)
    {V : Type*} [AddCommGroup V] [Module ℚ V]
    (π : P → M) (hπ : Continuous π) (frame : ∀ m, L.fiber m ≃ₗ[ℚ] V)
    (hframe : ∀ {m m'} (γ : Path.Homotopic.Quotient m m'),
      (L.transport γ).trans (frame m') = frame m)
    (cls : ∀ p, L.fiber (π p))
    (htransport : ∀ {p q} (γ : Path p q),
      L.transport (Path.Homotopic.Quotient.mk (γ.map hπ)) (cls p) = cls q) :
    IsLocallyConstant (fun p ↦ frame (π p) (cls p)) := by
  refine (IsLocallyConstant.iff_exists_open _).2 fun p ↦
    ⟨pathComponent p, IsOpen.pathComponent p, mem_pathComponent_self p, ?_⟩
  intro q hq
  obtain ⟨γ⟩ := mem_pathComponent_iff.mp hq
  let path := Path.Homotopic.Quotient.mk (γ.map hπ)
  have h := DFunLike.congr_fun (hframe path) (cls p)
  change frame (π q) (L.transport path (cls p)) = frame (π p) (cls p) at h
  exact (congrArg (frame (π q)) (htransport γ).symm).trans h

#print axioms relativeCycleIncidence_of_effectiveCoverage_aux
#print axioms relativeCycleClass_locallyConstant_of_transport_aux

end HodgeLean.Foundations.Library.Hilbert
