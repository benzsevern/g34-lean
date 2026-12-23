module

public import HodgeLean.Foundations.Library.Families.RelativeTorusGluedProductDefs
public import Mathlib.Topology.Homotopy.Contractible
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Covering.AddCircle
import Mathlib.Topology.FiberBundle.Basic
import Mathlib.Topology.Maps.Proper.Basic

public section

open Set Topology TopologicalSpace unitInterval

noncomputable section

namespace HodgeLean.Foundations.Library.Families

open RelativeTorusGluedProduct (KernelChart)
open Module

/-- A continuous map over the base from a product with a compact fibre is closed in a
Hausdorff total space. -/
private theorem isClosedMap_of_product_fibre
    {B X T : Type*} [TopologicalSpace B] [TopologicalSpace X] [CompactSpace X]
    [TopologicalSpace T] [T2Space T] {p : T → B} {f : B × X → T}
    (hp : Continuous p) (hf : Continuous f) (hover : ∀ z, p (f z) = z.1) : IsClosedMap f := by
  intro s hs
  let g : T × X → B × X := fun q ↦ (p q.1, q.2)
  have hg : Continuous g := (hp.comp continuous_fst).prodMk continuous_snd
  let A : Set (T × X) := {q | f (g q) = q.1} ∩ g ⁻¹' s
  have hA : IsClosed A := (isClosed_eq (hf.comp hg) continuous_fst).inter (hs.preimage hg)
  have himage : Prod.fst '' A = f '' s := by
    ext y
    constructor
    · rintro ⟨⟨_, x⟩, ⟨heq, hx⟩, rfl⟩
      exact ⟨g (_, x), hx, heq⟩
    · rintro ⟨⟨b, x⟩, hz, rfl⟩
      have h : g (f (b, x), x) = (b, x) := Prod.ext (hover (b, x)) rfl
      refine ⟨(f (b, x), x), ⟨?_, ?_⟩, rfl⟩
      · exact congrArg f h
      · show g (f (b, x), x) ∈ s
        rw [h]
        exact hz
  rw [← himage]
  exact isClosedMap_fst_of_compactSpace A hA

private theorem span_range_eq_of_matching_basis {V ι : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] {K : Submodule ℤ V}
    (k : Basis ι ℤ K) (r : Basis ι ℝ V) (h : ∀ i, r i = (k i : V)) :
    Submodule.span ℤ (range r) = K := by
  have hr : range r = K.subtype '' range k := by
    rw [← range_comp]
    exact congrArg range (funext h)
  rw [hr, ← Submodule.map_span, k.span_eq, Submodule.map_subtype_top]

/-- The quotient coordinates in an integral frame whose real extension is given. -/
private theorem exists_fibre_coordinates {V G ι : Type*} [Fintype ι]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [AddCommGroup G] [TopologicalSpace G]
    [T2Space G] {K : Submodule ℤ V} {e : V →+ G} (hs : Function.Surjective e)
    (hk : ∀ v, e v = 0 ↔ v ∈ K) (he : Continuous e)
    (k : Basis ι ℤ K) (r : Basis ι ℝ V) (h : ∀ i, r i = (k i : V)) :
    ∃ c : ContinuousAddEquiv G (UnitAddTorus ι),
      ∀ v i, c (e v) i = (r.equivFun v i : UnitAddCircle) := by
  haveI : FiniteDimensional ℝ V := r.finiteDimensional_of_finite
  have hspan := span_range_eq_of_matching_basis k r h
  haveI : DiscreteTopology K := hspan ▸ inferInstanceAs
    (DiscreteTopology (Submodule.span ℤ (range r)))
  haveI : IsZLattice ℝ K := ⟨hspan ▸ ZSpan.span_top r⟩
  have hker : K.toAddSubgroup = e.ker := by
    ext v
    exact (hk v).symm
  let a := QuotientAddGroup.liftEquiv K.toAddSubgroup hs hker
  have ha : Continuous a :=
    QuotientAddGroup.isOpenQuotientMap_mk.continuous_comp_iff.mp he
  haveI := LatticeTorus.quotient_compact K
  let a' : ContinuousAddEquiv (V ⧸ K.toAddSubgroup) G :=
    { a with
      continuous_toFun := ha
      continuous_invFun := ha.continuous_symm_of_equiv_compact_to_t2 }
  refine ⟨a'.symm.trans (LatticeTorus.quotientEquivOfBasis K k), ?_⟩
  intro v i
  have hav : a' (QuotientAddGroup.mk v) = e v := rfl
  have hr : k.ofZLatticeBasis ℝ K = r := by
    ext j
    exact (k.ofZLatticeBasis_apply ℝ K j).trans (h j).symm
  rw [← hav]
  change LatticeTorus.quotientEquivOfBasis K k (a'.symm (a' (QuotientAddGroup.mk v))) i = _
  rw [a'.symm_apply_apply, LatticeTorus.quotientEquivOfBasis_mk, hr, Basis.equivFun_apply]

private theorem homeomorph_of_product_fibres
    {B X T : Type*} [TopologicalSpace B] [TopologicalSpace X] [CompactSpace X]
    [TopologicalSpace T] [T2Space T] {p : T → B} {f : B × X → T}
    (hp : Continuous p) (hf : Continuous f) (hover : ∀ z, p (f z) = z.1)
    (hinj : ∀ b, Function.Injective (fun x ↦ f (b, x)))
    (hsurj : ∀ y, ∃ x, f (p y, x) = y) : ∃ F : B × X ≃ₜ T, ∀ z, F z = f z := by
  have hb : Function.Bijective f := by
    constructor
    · rintro ⟨b, x⟩ ⟨b', x'⟩ heq
      have hbb : b = b' := (hover (b, x)).symm.trans ((congrArg p heq).trans (hover (b', x')))
      subst b'
      exact Prod.ext rfl (hinj b heq)
    · intro y
      obtain ⟨x, hx⟩ := hsurj y
      exact ⟨(p y, x), hx⟩
  exact ⟨(Equiv.ofBijective f hb).toHomeomorphOfContinuousClosed hf
    (isClosedMap_of_product_fibre hp hf hover), fun _ ↦ rfl⟩

private def periodClass {ι : Type*} (x : ι → ℝ) : UnitAddTorus ι :=
  fun i ↦ (x i : UnitAddCircle)

private theorem periodClass_openQuotient {ι : Type*} :
    IsOpenQuotientMap (periodClass (ι := ι)) :=
  IsOpenQuotientMap.piMap fun _ ↦ QuotientAddGroup.isOpenQuotientMap_mk

private theorem continuous_fibre_exponential
    {B T ι : Type*} [TopologicalSpace B] [TopologicalSpace T] [Fintype ι]
    {V G : B → Type*} [∀ b, NormedAddCommGroup (V b)] [∀ b, NormedSpace ℝ (V b)]
    [∀ b, AddCommGroup (G b)] [∀ b, TopologicalSpace (G b)] {p : T → B}
    {incl : ∀ b, G b ≃ₜ p ⁻¹' {b}} {e : ∀ b, V b →+ G b}
    {K : ∀ b, Submodule ℤ (V b)} {U : Opens B}
    (D : KernelChart (ι := ι) incl e K U) (b : U) : Continuous (e b) := by
  have hpair : Continuous (fun v : V b ↦ (b, (D.real b).equivFun v)) :=
    continuous_const.prodMk (continuous_equivFun_basis (D.real b))
  have h : Continuous (fun v : V b ↦ (incl b (e b v) : T)) := by
    simpa only [Function.comp_def, LinearEquiv.symm_apply_apply] using D.continuous_exp.comp hpair
  exact ((IsEmbedding.subtypeVal.comp (incl b).isEmbedding).isInducing.continuous_iff).mpr h

private theorem exists_chart_product
    {B T ι : Type*} [TopologicalSpace B] [TopologicalSpace T] [T2Space T] [Fintype ι]
    {V G : B → Type*} [∀ b, NormedAddCommGroup (V b)] [∀ b, NormedSpace ℝ (V b)]
    [∀ b, AddCommGroup (G b)] [∀ b, TopologicalSpace (G b)] {p : T → B}
    (hp : Continuous p) {incl : ∀ b, G b ≃ₜ p ⁻¹' {b}} {e : ∀ b, V b →+ G b}
    {K : ∀ b, Submodule ℤ (V b)} (hs : ∀ b, Function.Surjective (e b))
    (hk : ∀ b v, e b v = 0 ↔ v ∈ K b) {U : Opens B}
    (D : KernelChart (ι := ι) incl e K U) :
    ∃ (c : ∀ b : U, ContinuousAddEquiv (G b) (UnitAddTorus ι))
      (F : U × UnitAddTorus ι ≃ₜ p ⁻¹' (U : Set B)),
      (∀ (b : U) v i, c b (e b v) i = ((D.real b).equivFun v i : UnitAddCircle)) ∧
      ∀ (b : U) x, (F (b, x) : T) = incl b ((c b).symm x) := by
  have hfibre (b : U) := by
    letI : T2Space (G b) := (incl b).isEmbedding.t2Space
    exact exists_fibre_coordinates (hs b) (hk b) (continuous_fibre_exponential D b)
      (D.integral b) (D.real b) (D.agree b)
  choose c hc using hfibre
  let proj : (p ⁻¹' (U : Set B)) → U := fun y ↦ ⟨p y, y.2⟩
  have hproj : Continuous proj := (hp.comp continuous_subtype_val).subtype_mk _
  let f : U × UnitAddTorus ι → p ⁻¹' (U : Set B) := fun z ↦
    ⟨incl z.1 ((c z.1).symm z.2), by
      have h := (incl z.1 ((c z.1).symm z.2)).2
      change p (incl z.1 ((c z.1).symm z.2)) ∈ (U : Set B)
      rw [mem_singleton_iff.mp h]
      exact z.1.2⟩
  have hover (z) : proj (f z) = z.1 :=
    Subtype.ext (mem_singleton_iff.mp (incl z.1 ((c z.1).symm z.2)).2)
  have hcont : Continuous f := by
    apply (IsOpenQuotientMap.id.prodMap periodClass_openQuotient).continuous_comp_iff.mp
    have heq (z : U × (ι → ℝ)) :
        (c z.1).symm (periodClass z.2) = e z.1 ((D.real z.1).equivFun.symm z.2) := by
      apply (c z.1).injective
      rw [(c z.1).apply_symm_apply]
      funext i
      rw [hc, LinearEquiv.apply_symm_apply]
      rfl
    have hreal : Continuous (fun z : U × (ι → ℝ) ↦
        (incl z.1 (e z.1 ((D.real z.1).equivFun.symm z.2)) : T)) := D.continuous_exp
    apply IsInducing.subtypeVal.continuous_iff.mpr
    change Continuous (fun z : U × (ι → ℝ) ↦ (incl z.1 ((c z.1).symm (periodClass z.2)) : T))
    simpa only [heq] using hreal
  obtain ⟨F, hF⟩ := homeomorph_of_product_fibres hproj hcont hover
    (by
      intro b x y h
      have hv : (f (b, x) : T) = f (b, y) := congrArg (fun v : p ⁻¹' (U : Set B) ↦ (v : T)) h
      exact (c b).symm.injective ((incl b).injective (Subtype.ext hv)))
    (by
      intro y
      let z : p ⁻¹' {(proj y : B)} := ⟨y, rfl⟩
      refine ⟨c (proj y) ((incl (proj y)).symm z), Subtype.ext ?_⟩
      change (incl (proj y) ((c (proj y)).symm (c (proj y) ((incl (proj y)).symm z))) : T) = y
      rw [(c (proj y)).symm_apply_apply, (incl (proj y)).apply_symm_apply])
  exact ⟨c, F, hc, fun b x ↦ congrArg Subtype.val (hF (b, x))⟩

private theorem real_coordinates_of_integral {V ι : Type*} [Fintype ι]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {K : Submodule ℤ V}
    (k : Basis ι ℤ K) (r : Basis ι ℝ V) (h : ∀ i, r i = (k i : V)) (v : K) (i : ι) :
    r.equivFun (v : V) i = (k.equivFun v i : ℝ) := by
  classical
  let f : K →ₗ[ℤ] ℝ := (LinearMap.proj i ∘ₗ r.equivFun.toLinearMap).restrictScalars ℤ ∘ₗ K.subtype
  let g : K →ₗ[ℤ] ℝ := Algebra.linearMap ℤ ℝ ∘ₗ LinearMap.proj i ∘ₗ k.equivFun.toLinearMap
  have hfg : f = g := k.ext fun j ↦ by
    change r.equivFun (k j : V) i = (k.equivFun (k j) i : ℝ)
    rw [← h j, Basis.equivFun_self, Basis.equivFun_self]
    split <;> simp
  exact LinearMap.congr_fun hfg v

/-- The endpoint of a continuously varying circle path with an integral linear lift
varies locally constantly. -/
private theorem locallyConstant_of_circle_paths {A : Type*} [TopologicalSpace A]
    {n : A → ℤ} (h : Continuous (fun z : I × A ↦ ((z.1 : ℝ) * (n z.2 : ℝ) : UnitAddCircle))) :
    IsLocallyConstant n := by
  let P : C(I × A, UnitAddCircle) := ⟨_, h⟩
  let z : C(A, ℝ) := ContinuousMap.const A 0
  let L : I × A → ℝ := fun y ↦ (y.1 : ℝ) * (n y.2 : ℝ)
  have h₀ (a : A) : P (0, a) = (z a : UnitAddCircle) := by
    change ((0 : ℝ) * (n a : ℝ) : UnitAddCircle) = (0 : ℝ)
    rw [zero_mul]
  have hL : L = (AddCircle.isCoveringMap_coe (1 : ℝ)).liftHomotopy P z h₀ :=
    ((AddCircle.isCoveringMap_coe (1 : ℝ)).eq_liftHomotopy_iff h₀ L).mpr
      ⟨fun a ↦ by
        change Continuous fun t : I ↦ (t : ℝ) * (n a : ℝ)
        exact continuous_subtype_val.mul continuous_const,
        rfl, fun a ↦ zero_mul _⟩
  have hc : Continuous L := by
    rw [hL]
    exact ContinuousMap.continuous _
  apply (IsLocallyConstant.iff_continuous n).mpr
  apply Int.isClosedEmbedding_coe_real.isEmbedding.isInducing.continuous_iff.mpr
  have h1 : ((1 : I) : ℝ) = 1 := rfl
  simpa only [L, Function.comp_def, h1, one_mul, id_eq] using
    hc.comp ((continuous_const : Continuous (fun _ : A ↦ (1 : I))).prodMk continuous_id)

private def overlapLeft {B : Type*} [TopologicalSpace B] {U W : Opens B}
    (b : ↥((U : Set B) ∩ (W : Set B))) : U := ⟨b, b.2.1⟩

private def overlapRight {B : Type*} [TopologicalSpace B] {U W : Opens B}
    (b : ↥((U : Set B) ∩ (W : Set B))) : W := ⟨b, b.2.2⟩

private theorem continuous_torus_transition
    {B T ι : Type*} [TopologicalSpace B] [TopologicalSpace T] {G : B → Type*}
    [∀ b, AddCommGroup (G b)] [∀ b, TopologicalSpace (G b)] {p : T → B}
    {incl : ∀ b, G b ≃ₜ p ⁻¹' {b}} {U W : Opens B}
    {cU : ∀ b : U, ContinuousAddEquiv (G b) (UnitAddTorus ι)}
    {cW : ∀ b : W, ContinuousAddEquiv (G b) (UnitAddTorus ι)}
    {FU : U × UnitAddTorus ι ≃ₜ p ⁻¹' (U : Set B)}
    {FW : W × UnitAddTorus ι ≃ₜ p ⁻¹' (W : Set B)}
    (hU : ∀ (b : U) x, (FU (b, x) : T) = incl b ((cU b).symm x))
    (hW : ∀ (b : W) x, (FW (b, x) : T) = incl b ((cW b).symm x)) :
    Continuous (fun z : ↥((U : Set B) ∩ (W : Set B)) × UnitAddTorus ι ↦
      cW (overlapRight z.1) ((cU (overlapLeft z.1)).symm z.2)) := by
  let Z := ↥((U : Set B) ∩ (W : Set B)) × UnitAddTorus ι
  let f : Z → T := fun z ↦ FU (overlapLeft z.1, z.2)
  have hf : Continuous f := continuous_subtype_val.comp (FU.continuous.comp
    (((continuous_subtype_val.comp continuous_fst).subtype_mk _).prodMk continuous_snd))
  have hpr (z : Z) : p (f z) = z.1 := by
    change p (FU (overlapLeft z.1, z.2) : T) = z.1
    rw [hU]
    exact (incl (overlapLeft z.1) ((cU (overlapLeft z.1)).symm z.2)).2
  let fW : Z → p ⁻¹' (W : Set B) := fun z ↦ ⟨f z, by
    change p (f z) ∈ (W : Set B)
    rw [hpr z]
    exact z.1.2.2⟩
  have hfW : Continuous fW := hf.subtype_mk _
  have heq (z : Z) : FW.symm (fW z) =
      (overlapRight z.1, cW (overlapRight z.1) ((cU (overlapLeft z.1)).symm z.2)) := by
    apply FW.injective
    rw [FW.apply_symm_apply]
    apply Subtype.ext
    change (FU (overlapLeft z.1, z.2) : T) = _
    rw [hU, hW]
    exact congrArg (fun x : G (z.1 : B) ↦ (incl z.1 x : T))
      ((cW (overlapRight z.1)).symm_apply_apply ((cU (overlapLeft z.1)).symm z.2)).symm
  simpa only [Function.comp_def, heq] using
    continuous_snd.comp (FW.symm.continuous.comp hfW)

private theorem locallyConstant_integral_transition
    {B T ι : Type*} [TopologicalSpace B] [TopologicalSpace T] [Fintype ι]
    {V G : B → Type*} [∀ b, NormedAddCommGroup (V b)] [∀ b, NormedSpace ℝ (V b)]
    [∀ b, AddCommGroup (G b)] [∀ b, TopologicalSpace (G b)] {p : T → B}
    {incl : ∀ b, G b ≃ₜ p ⁻¹' {b}} {e : ∀ b, V b →+ G b}
    {K : ∀ b, Submodule ℤ (V b)} {U W : Opens B}
    (DU : KernelChart (ι := ι) incl e K U) (DW : KernelChart (ι := ι) incl e K W)
    {cU : ∀ b : U, ContinuousAddEquiv (G b) (UnitAddTorus ι)}
    {cW : ∀ b : W, ContinuousAddEquiv (G b) (UnitAddTorus ι)}
    (hcU : ∀ (b : U) v i, cU b (e b v) i = ((DU.real b).equivFun v i : UnitAddCircle))
    (hcW : ∀ (b : W) v i, cW b (e b v) i = ((DW.real b).equivFun v i : UnitAddCircle))
    (hτ : Continuous (fun z : ↥((U : Set B) ∩ (W : Set B)) × UnitAddTorus ι ↦
      cW (overlapRight z.1) ((cU (overlapLeft z.1)).symm z.2))) (i j : ι) :
    IsLocallyConstant (fun b : ↥((U : Set B) ∩ (W : Set B)) ↦
      (DW.integral (overlapRight b)).equivFun (DU.integral (overlapLeft b) i) j) := by
  classical
  let δ : ι → ℝ := fun k ↦ if i = k then 1 else 0
  let A := ↥((U : Set B) ∩ (W : Set B))
  have hpath : Continuous (fun a : I ↦ periodClass ((a : ℝ) • δ)) :=
    periodClass_openQuotient.continuous.comp (continuous_subtype_val.smul continuous_const)
  have hcomp := (continuous_apply j).comp (hτ.comp (continuous_snd.prodMk
    (hpath.comp (continuous_fst : Continuous (Prod.fst : I × A → I)))))
  apply locallyConstant_of_circle_paths
  convert hcomp using 1
  funext z
  let a := overlapLeft z.2
  let b := overlapRight z.2
  have hv : (cU a).symm (periodClass ((z.1 : ℝ) • δ)) =
      e a ((z.1 : ℝ) • DU.real a i) := by
    apply (cU a).injective
    rw [(cU a).apply_symm_apply]
    funext k
    rw [hcU, LinearEquiv.map_smul, Pi.smul_apply, Basis.equivFun_self]
    rfl
  change _ = cW b ((cU a).symm (periodClass ((z.1 : ℝ) • δ))) j
  rw [hv]
  refine Eq.trans ?_ (hcW b ((z.1 : ℝ) • DU.real a i) j).symm
  let w : K (b : B) := DU.integral a i
  let t : ℝ := z.1
  have hval : DU.real a i = (w : V (b : B)) := DU.agree a i
  have hscale : (DW.real b).equivFun (t • (w : V (b : B))) j =
      t • (DW.real b).equivFun (w : V (b : B)) j :=
    congrFun ((DW.real b).equivFun.map_smul t (w : V (b : B))) j
  change ((t * ((DW.integral b).equivFun w j : ℝ) : ℝ) : UnitAddCircle) = _
  apply congrArg ((↑) : ℝ → UnitAddCircle)
  calc
    _ = t • (DW.real b).equivFun (w : V (b : B)) j :=
      congrArg (t * ·) (real_coordinates_of_integral (DW.integral b) (DW.real b) (DW.agree b) w j).symm
    _ = (DW.real b).equivFun (t • (w : V (b : B))) j := hscale.symm
    _ = _ := congrArg (fun v : V (b : B) ↦ (DW.real b).equivFun (t • v) j) hval.symm

private theorem exists_continued_integral_frame
    {B ι : Type*} [TopologicalSpace B] [ContractibleSpace B] [Fintype ι]
    {K : B → Type*} [∀ b, AddCommGroup (K b)] [∀ b, Module ℤ (K b)]
    (U : B → Opens B) (hU : ∀ b, b ∈ U b) (D : ∀ a (b : U a), Basis ι ℤ (K b))
    (hl : ∀ a a' i j, IsLocallyConstant (fun b : ↥((U a : Set B) ∩ (U a' : Set B)) ↦
      (D a' (overlapRight b)).equivFun (D a (overlapLeft b) i) j))
    (b₀ : B) (β₀ : Basis ι ℤ (K b₀)) :
    ∃ β : ∀ b, Basis ι ℤ (K b), β b₀ = β₀ ∧
      ∀ a i, IsLocallyConstant (fun b : U a ↦ (D a b).equivFun (β b i)) := by
  classical
  let P := ι → ℤ
  let F := P ≃ₗ[ℤ] P
  letI : TopologicalSpace F := ⊥
  letI : DiscreteTopology F := ⟨rfl⟩
  letI : Nonempty F := ⟨LinearEquiv.refl ℤ P⟩
  let std : Basis ι ℤ P := Pi.basisFun ℤ ι
  have hstandard (i j : ι) : std i j = if i = j then 1 else 0 := by
    have h := std.equivFun_self i j
    rw [show std.equivFun = LinearEquiv.refl ℤ P from Pi.basisFun_equivFun ℤ ι] at h
    exact h
  have hstd (a : B) (b : U a) (i : ι) : (D a b).equivFun.symm (std i) = D a b i := by
    apply (D a b).equivFun.injective
    rw [LinearEquiv.apply_symm_apply]
    funext j
    rw [Basis.equivFun_self, hstandard]
  let τ (a a' : B) (b : ↥((U a : Set B) ∩ (U a' : Set B))) : F :=
    (D a (overlapLeft b)).equivFun.symm.trans (D a' (overlapRight b)).equivFun
  have hτ (a a') : IsLocallyConstant (τ a a') := by
    let enc (f : F) : ι → ι → ℤ := fun i j ↦ f (std i) j
    have hinj : Function.Injective enc := by
      intro f g hfg
      exact std.ext' (fun i ↦ congrFun hfg i)
    have hc : Continuous (enc ∘ τ a a') := by
      apply continuous_pi
      intro i
      apply continuous_pi
      intro j
      apply (hl a a' i j).continuous.congr
      intro b
      exact congrArg (fun x : K (b : B) ↦ (D a' (overlapRight b)).equivFun x j)
        (hstd a (overlapLeft b) i).symm
    have he := ((IsLocallyConstant.iff_continuous _).mpr hc).comp (Function.invFun enc)
    have hinv : Function.invFun enc ∘ (enc ∘ τ a a') = τ a a' :=
      funext fun b ↦ Function.leftInverse_invFun hinj (τ a a' b)
    exact hinv ▸ he
  let changeFrame (a a' x : B) (f : F) : F :=
    if h : x ∈ (U a : Set B) ∩ (U a' : Set B) then f.trans (τ a a' ⟨x, h⟩) else f
  have hchange (a a' x : B) (f : F) (h : x ∈ (U a : Set B) ∩ (U a' : Set B)) :
      changeFrame a a' x f = f.trans (τ a a' ⟨x, h⟩) := dif_pos h
  let Z : FiberBundleCore B B F :=
    { baseSet := fun a ↦ U a
      isOpen_baseSet := fun a ↦ (U a).isOpen
      indexAt := id
      mem_baseSet_at := hU
      coordChange := changeFrame
      coordChange_self := by
        intro a x hx f
        rw [hchange a a x f ⟨hx, hx⟩]
        apply LinearEquiv.ext
        intro q
        exact (D a ⟨x, hx⟩).equivFun.apply_symm_apply (f q)
      continuousOn_coordChange := by
        intro a a'
        rw [continuousOn_iff_continuous_domRestrict]
        have htr : Continuous (fun z : ↥((U a : Set B) ∩ (U a' : Set B)) × F ↦
            z.2.trans (τ a a' z.1)) := by
          apply continuous_prod_of_discrete_right.mpr
          intro f
          exact ((hτ a a').comp (f.trans ·)).continuous
        let g : ↥(((U a : Set B) ∩ (U a' : Set B)) ×ˢ (univ : Set F)) →
            ↥((U a : Set B) ∩ (U a' : Set B)) × F := fun z ↦ (⟨z.1.1, z.2.1⟩, z.1.2)
        have hg : Continuous g := ((continuous_fst.comp continuous_subtype_val).subtype_mk _).prodMk
          (continuous_snd.comp continuous_subtype_val)
        change Continuous (fun z : ↥(((U a : Set B) ∩ (U a' : Set B)) ×ˢ (univ : Set F)) ↦
          changeFrame a a' z.1.1 z.1.2)
        convert htr.comp hg using 1
        funext z
        exact dif_pos z.2.1
      coordChange_comp := by
        intro a a' a'' x hx f
        have h₁ : x ∈ (U a : Set B) ∩ (U a' : Set B) := hx.1
        have h₂ : x ∈ (U a' : Set B) ∩ (U a'' : Set B) := ⟨hx.1.2, hx.2⟩
        have h₃ : x ∈ (U a : Set B) ∩ (U a'' : Set B) := ⟨hx.1.1, hx.2⟩
        rw [hchange a a' x f h₁, hchange a' a'' x _ h₂, hchange a a'' x f h₃]
        apply LinearEquiv.ext
        intro q
        let d₁ := (D a ⟨x, h₁.1⟩).equivFun
        let d₂ := (D a' ⟨x, h₂.1⟩).equivFun
        let d₃ := (D a'' ⟨x, h₂.2⟩).equivFun
        change d₃ (d₂.symm (d₂ (d₁.symm (f q)))) = d₃ (d₁.symm (f q))
        exact congrArg (fun w ↦ d₃ w) (d₂.symm_apply_apply (d₁.symm (f q))) }
  have cov : IsCoveringMap Z.proj := FiberBundle.isCoveringMap (F := F) (E := Z.Fiber)
  obtain ⟨x, ⟨H⟩⟩ := id_nullhomotopic B
  let q : C(B, Z.TotalSpace) := ContinuousMap.const B ⟨x, LinearEquiv.refl ℤ P⟩
  have hzero (b : B) : H.symm.toContinuousMap (0, b) = Z.proj (q b) := H.symm.apply_zero b
  let L := cov.liftHomotopy H.symm.toContinuousMap q hzero
  let s : B → Z.TotalSpace := fun b ↦ L (1, b)
  have hs : Continuous s := L.continuous.comp (continuous_const.prodMk continuous_id)
  have hps (b : B) : Z.proj (s b) = b :=
    (congrFun (cov.liftHomotopy_lifts H.symm.toContinuousMap q hzero) (1, b)).trans (H.symm.apply_one b)
  have hs' (b : B) : ∃ f : F, s b = ⟨b, f⟩ := by
    cases h : s b with
    | mk y f =>
      have heq : y = b := by simpa only [h] using hps b
      subst y
      exact ⟨f, rfl⟩
  choose E hE using hs'
  let A (b : B) : P ≃ₗ[ℤ] K b := (E b).trans (D b ⟨b, hU b⟩).equivFun.symm
  let n : F := β₀.equivFun.symm.trans (A b₀).symm
  let β (b : B) : Basis ι ℤ (K b) := std.map (n.trans (A b))
  have hnorm : β b₀ = β₀ := by
    have he : n.trans (A b₀) = β₀.equivFun.symm := by
      ext f
      exact (A b₀).apply_symm_apply _
    change std.map (n.trans (A b₀)) = β₀
    rw [he]
    apply DFunLike.coe_injective (F := Basis ι ℤ (K b₀))
    funext i
    apply β₀.equivFun.injective
    rw [Basis.map_apply, LinearEquiv.apply_symm_apply]
    funext j
    rw [Basis.equivFun_self, hstandard]
  refine ⟨β, hnorm, ?_⟩
  intro a i
  have hlocal : Continuous (fun b : U a ↦ (Z.localTriv a (s b)).2) := by
    apply continuous_snd.comp
    apply (Z.localTriv a).continuousOn.comp_continuous (hs.comp continuous_subtype_val)
    intro b
    rw [Bundle.Trivialization.mem_source]
    change Z.proj (s b) ∈ (U a : Set B)
    rw [hps b]
    exact b.2
  have hloc := ((IsLocallyConstant.iff_continuous _).mpr hlocal).comp
    (fun f : F ↦ f (n (std i)))
  convert hloc using 1
  funext b
  change (D a b).equivFun (β b i) = (Z.localTriv a (s b)).2 (n (std i))
  rw [hE (b : B), FiberBundleCore.localTriv_apply]
  have h : (b : B) ∈ (U b : Set B) ∩ (U a : Set B) := ⟨hU b, b.2⟩
  change (D a b).equivFun (β b i) = changeFrame b a b (E b) (n (std i))
  rw [hchange b a b (E b) h]
  exact congrArg (fun x : K (b : B) ↦ (D a b).equivFun x) (std.map_apply (n.trans (A b)) i)

private theorem exists_matching_real_frame {V ι : Type*} [Fintype ι]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {K : Submodule ℤ V}
    (k β : Basis ι ℤ K) (r : Basis ι ℝ V) (h : ∀ i, r i = (k i : V)) :
    ∃ r' : Basis ι ℝ V, ∀ i, r' i = (β i : V) := by
  letI : FiniteDimensional ℝ V := r.finiteDimensional_of_finite
  have hspan := span_range_eq_of_matching_basis k r h
  letI : DiscreteTopology K := hspan ▸ inferInstanceAs (DiscreteTopology (Submodule.span ℤ (range r)))
  letI : IsZLattice ℝ K := ⟨hspan ▸ ZSpan.span_top r⟩
  exact ⟨β.ofZLatticeBasis ℝ K, β.ofZLatticeBasis_apply ℝ K⟩

private theorem continuous_exp_of_continued_frame
    {B T ι : Type*} [TopologicalSpace B] [TopologicalSpace T] [Fintype ι]
    {V G : B → Type*} [∀ b, NormedAddCommGroup (V b)] [∀ b, NormedSpace ℝ (V b)]
    [∀ b, AddCommGroup (G b)] [∀ b, TopologicalSpace (G b)] {p : T → B}
    {incl : ∀ b, G b ≃ₜ p ⁻¹' {b}} {e : ∀ b, V b →+ G b}
    {K : ∀ b, Submodule ℤ (V b)} {U : B → Opens B} (hU : ∀ b, b ∈ U b)
    (D : ∀ a, KernelChart (ι := ι) incl e K (U a))
    {β : ∀ b, Basis ι ℤ (K b)} {r : ∀ b, Basis ι ℝ (V b)}
    (hr : ∀ b i, r b i = (β b i : V b))
    (hβ : ∀ a i, IsLocallyConstant (fun b : U a ↦ ((D a).integral b).equivFun (β b i))) :
    Continuous (fun z : B × (ι → ℝ) ↦ (incl z.1 (e z.1 ((r z.1).equivFun.symm z.2)) : T)) := by
  let f : B × (ι → ℝ) → T := fun z ↦ incl z.1 (e z.1 ((r z.1).equivFun.symm z.2))
  have hc (a : B) : ContinuousOn f (Prod.fst ⁻¹' (U a : Set B)) := by
    let S := ↥(Prod.fst ⁻¹' (U a : Set B) : Set (B × (ι → ℝ)))
    let b : S → U a := fun z ↦ ⟨z.1.1, z.2⟩
    have hb : Continuous b := (continuous_fst.comp continuous_subtype_val).subtype_mk _
    let v (i : ι) (z : S) : ι → ℝ := fun j ↦ (((D a).integral (b z)).equivFun (β (b z) i) j : ℝ)
    have hv (i : ι) : Continuous (v i) := by
      apply continuous_pi
      intro j
      exact (continuous_of_discreteTopology : Continuous ((↑) : ℤ → ℝ)).comp
        ((continuous_apply j).comp ((hβ a i).continuous.comp hb))
    let g : S → ι → ℝ := fun z ↦ ∑ i, z.1.2 i • v i z
    have hg : Continuous g := continuous_finsetSum _ (fun i _ ↦
      ((continuous_apply i).comp (continuous_snd.comp continuous_subtype_val)).smul (hv i))
    have hcoord (z : S) : (r (b z)).equivFun.symm z.1.2 = ((D a).real (b z)).equivFun.symm (g z) := by
      apply ((D a).real (b z)).equivFun.injective
      rw [LinearEquiv.apply_symm_apply, Basis.equivFun_symm_apply, map_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [LinearEquiv.map_smul, hr]
      congr 1
      funext j
      exact real_coordinates_of_integral ((D a).integral (b z)) ((D a).real (b z))
        ((D a).agree (b z)) (β (b z) i) j
    rw [continuousOn_iff_continuous_domRestrict]
    convert (D a).continuous_exp.comp (hb.prodMk hg) using 1
    funext z
    exact congrArg (fun w ↦ (incl (b z) (e (b z) w) : T)) (hcoord z)
  exact continuous_iff_continuousAt.mpr fun z ↦ (hc z.1 z (hU z.1)).continuousAt
    (((U z.1).isOpen.preimage continuous_fst).mem_nhds (hU z.1))

theorem relTorus_exists_gluedProduct_aux
    {B T ι : Type*} [TopologicalSpace B] [ContractibleSpace B] [TopologicalSpace T]
    [T2Space T] [Fintype ι] {V G : B → Type*}
    [∀ b, NormedAddCommGroup (V b)] [∀ b, NormedSpace ℝ (V b)]
    [∀ b, AddCommGroup (G b)] [∀ b, TopologicalSpace (G b)]
    {pr : T → B} (hpr : Continuous pr) (incl : ∀ b, G b ≃ₜ pr ⁻¹' {b})
    (exp : ∀ b, V b →+ G b) (K : ∀ b, Submodule ℤ (V b))
    (hsurj : ∀ b, Function.Surjective (exp b))
    (hker : ∀ b v, exp b v = 0 ↔ v ∈ K b)
    (U : B → Opens B) (hU : ∀ b, b ∈ U b)
    (D : ∀ a, KernelChart (ι := ι) incl exp K (U a))
    (b₀ : B) (β₀ : Module.Basis ι ℤ (K b₀)) :
    ∃ (β : ∀ b, Module.Basis ι ℤ (K b))
      (φ : ∀ b, ContinuousAddEquiv (G b₀) (G b)) (Φ : B × G b₀ ≃ₜ T),
      β b₀ = β₀ ∧
      (∀ a i, IsLocallyConstant (fun b : U a ↦ ((D a).integral b).equivFun (β b i))) ∧
      (∀ y, φ b₀ y = y) ∧
      (∀ b y, Φ (b, y) = (incl b (φ b y) : T)) ∧
      ∀ b (w : K b₀) (t : ℝ),
        φ b (exp b₀ (t • (w : V b₀))) =
          exp b (t • (((β b).repr.symm (β₀.repr w) : K b) : V b)) := by
  classical
  have hchart (a : B) := exists_chart_product hpr hsurj hker (D a)
  choose c F hc hF using hchart
  have ht (a a' : B) (i j : ι) := locallyConstant_integral_transition (D a) (D a')
    (hc a) (hc a') (continuous_torus_transition (hF a) (hF a')) i j
  obtain ⟨β, hβ₀, hβ⟩ := exists_continued_integral_frame (ι := ι) (K := fun b : B ↦ ↥(K b))
    U hU (fun a b ↦ (D a).integral b) ht b₀ β₀
  have hreal (b : B) := exists_matching_real_frame ((D b).integral ⟨b, hU b⟩) (β b)
    ((D b).real ⟨b, hU b⟩) ((D b).agree ⟨b, hU b⟩)
  choose r hr using hreal
  have hglobal_coord (b : B) := by
    letI : T2Space (G b) := (incl b).isEmbedding.t2Space
    exact exists_fibre_coordinates (hsurj b) (hker b) (continuous_fibre_exponential (D b) ⟨b, hU b⟩)
      (β b) (r b) (hr b)
  choose C hC using hglobal_coord
  let f : B × UnitAddTorus ι → T := fun z ↦ incl z.1 ((C z.1).symm z.2)
  have hf : Continuous f := by
    apply (IsOpenQuotientMap.id.prodMap periodClass_openQuotient).continuous_comp_iff.mp
    have heq (z : B × (ι → ℝ)) : (C z.1).symm (periodClass z.2) =
        exp z.1 ((r z.1).equivFun.symm z.2) := by
      apply (C z.1).injective
      rw [(C z.1).apply_symm_apply]
      funext i
      rw [hC, LinearEquiv.apply_symm_apply]
      rfl
    change Continuous (fun z : B × (ι → ℝ) ↦ (incl z.1 ((C z.1).symm (periodClass z.2)) : T))
    simpa only [heq] using continuous_exp_of_continued_frame hU D hr hβ
  obtain ⟨F', hF'⟩ := homeomorph_of_product_fibres hpr hf
    (fun z ↦ mem_singleton_iff.mp (incl z.1 ((C z.1).symm z.2)).2)
    (fun b _ _ h ↦ (C b).symm.injective ((incl b).injective (Subtype.ext h)))
    (by
      intro y
      let y' : pr ⁻¹' {pr y} := ⟨y, rfl⟩
      refine ⟨C (pr y) ((incl (pr y)).symm y'), ?_⟩
      change (incl (pr y) ((C (pr y)).symm (C (pr y) ((incl (pr y)).symm y'))) : T) = y
      rw [(C (pr y)).symm_apply_apply, (incl (pr y)).apply_symm_apply])
  let φ (b : B) := (C b₀).trans (C b).symm
  let Φ := ((Homeomorph.refl B).prodCongr (C b₀).toHomeomorph).trans F'
  have hcircle (b : B) (w : K b) (t : ℝ) (i : ι) :
      C b (exp b (t • (w : V b))) i = ((t * ((β b).equivFun w i : ℝ) : ℝ) : UnitAddCircle) := by
    refine (hC b (t • (w : V b)) i).trans ?_
    apply congrArg ((↑) : ℝ → UnitAddCircle)
    exact (congrFun ((r b).equivFun.map_smul t (w : V b)) i).trans
      (congrArg (t * ·) (real_coordinates_of_integral (β b) (r b) (hr b) w i))
  refine ⟨β, φ, Φ, hβ₀, hβ, fun y ↦ (C b₀).symm_apply_apply y, ?_, ?_⟩
  · intro b y
    exact hF' (b, C b₀ y)
  · intro b w t
    apply (C b).injective
    change (C b) ((C b).symm ((C b₀) (exp b₀ (t • (w : V b₀))))) = _
    rw [(C b).apply_symm_apply]
    funext i
    let w' := (β b).repr.symm (β₀.repr w)
    have hcoord : (β b₀).equivFun w i = (β b).equivFun w' i := by
      rw [hβ₀]
      simp only [w', Basis.equivFun_apply, LinearEquiv.apply_symm_apply]
    exact (hcircle b₀ w t i).trans
      ((congrArg (fun k : ℤ ↦ ((t * (k : ℝ) : ℝ) : UnitAddCircle)) hcoord).trans (hcircle b w' t i).symm)

end HodgeLean.Foundations.Library.Families
