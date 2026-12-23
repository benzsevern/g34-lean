module

public import HodgeLean.Foundations.Program.TorusCohomologyDescentProofs
import HodgeLean.Foundations.Program.RelativeTorusFamily
import HodgeLean.Foundations.Program.RelativeTorusVHS

/-! # Relative first cohomology of marked torus families

Implications from compatible product-chart markings, from a flat integral
endomorphism, and from actual fibre period identifications. The flat integral
submodules of the rational dual encode integral first cohomology with its transport.
-/

@[expose] public section

noncomputable section
open AlgebraicGeometry CategoryTheory HodgeLean.RealDefs
open scoped CategoryTheory.MonObj

namespace HodgeLean.Foundations.Program

/-- Glue the homology markings of a product-chart cover.
Source: Hatcher, Algebraic Topology, §1.3 (covering-space path and homotopy lifting);
Voisin, Hodge Theory and Complex Algebraic Geometry I, ch. 9. -/
theorem latticeLocalSystem_of_productCharts
    {B I : Type*} [TopologicalSpace B] (U : I → TopologicalSpace.Opens B)
    (hcover : ∀ b : B, ∃ i, b ∈ U i)
    (A : B → Type) [∀ b, AddCommGroup (A b)]
    (W : I → Type) [∀ i, AddCommGroup (W i)]
    [∀ i, Module.Free ℤ (W i)] [∀ i, Module.Finite ℤ (W i)]
    (chart : ∀ i (b : U i), A b ≃+ W i)
    (hoverlap : ∀ i j, IsLocallyConstant
      (fun b : {b : B // b ∈ U i ∧ b ∈ U j} ↦
        (chart i ⟨b, b.2.1⟩).symm.trans (chart j ⟨b, b.2.2⟩))) :
    ∃ (L : b2_LatticeLocalSystem B) (e : ∀ b, A b ≃+ L.fiber b),
      ∀ i {b c : U i} (path : Path.Homotopic.Quotient b c) (x : A b),
        L.transport (path.map ⟨Subtype.val, continuous_subtype_val⟩) (e b x) =
          e c ((chart i c).symm (chart i b x)) :=
  latticeLocalSystem_of_productCharts_aux U hcover A W chart hoverlap

local notation "TestCircle" => Metric.sphere (0 : ℂ) 1

-- The two arc legs describe the chosen circle loop. At the first crossing
-- the markings agree. On returning to the base point the marking flips.
example
    (U : Bool → TopologicalSpace.Opens TestCircle)
    (hcover : ∀ b : TestCircle, ∃ i, b ∈ U i)
    (chart : ∀ i (_ : U i), ℤ ≃+ ℤ)
    (hoverlap : ∀ i j, IsLocallyConstant
      (fun b : {b : TestCircle // b ∈ U i ∧ b ∈ U j} ↦
        (chart i ⟨b, b.2.1⟩).symm.trans (chart j ⟨b, b.2.2⟩)))
    {b c : TestCircle} (bi : b ∈ U false) (ci : c ∈ U false)
    (bj : b ∈ U true) (cj : c ∈ U true)
    (path : Path.Homotopic.Quotient (⟨b, bi⟩ : U false) ⟨c, ci⟩)
    (returnPath : Path.Homotopic.Quotient (⟨c, cj⟩ : U true) ⟨b, bj⟩)
    (hcross : chart true ⟨c, cj⟩ ((chart false ⟨c, ci⟩).symm 1) = 1)
    (hreturn : chart false ⟨b, bi⟩ ((chart true ⟨b, bj⟩).symm 1) = -1) :
    let loop := (path.map ⟨Subtype.val, continuous_subtype_val⟩).trans
      (returnPath.map ⟨Subtype.val, continuous_subtype_val⟩)
    ∃ (L : b2_LatticeLocalSystem TestCircle) (mark : ℤ ≃+ L.fiber b),
      L.transport loop (mark 1) = mark (-1) := by
  dsimp only
  obtain ⟨L, e, hchart⟩ :=
    latticeLocalSystem_of_productCharts U hcover (fun _ ↦ ℤ) (fun _ ↦ ℤ) chart hoverlap
  refine ⟨L, (chart false ⟨b, bi⟩).symm.trans (e b), ?_⟩
  change L.transport _ (e b ((chart false ⟨b, bi⟩).symm 1)) =
    e b ((chart false ⟨b, bi⟩).symm (-1))
  rw [L.b2f_transport_trans, hchart false path, AddEquiv.apply_symm_apply,
    hchart true returnPath, hcross, ← hreturn, AddEquiv.symm_apply_apply]

/-- Restrict the transport of a lattice local system to the saturation of a flat image.
Source: Bourbaki, Algebra, Ch. VII, §1 (saturation); Birkenhake–Lange,
Complex Abelian Varieties, 2nd ed., §5.3 (the lattice of an abelian subvariety). -/
theorem latticeLocalSystem_saturatedImage
    {B : Type*} [TopologicalSpace B] (L : b2_LatticeLocalSystem B)
    (a : ∀ b, Module.End ℤ (L.fiber b))
    (hflat : ∀ {b c} (path : Path.Homotopic.Quotient b c) (x : L.fiber b),
      L.transport path (a b x) = a c (L.transport path x)) :
    ∃ (K : b2_LatticeLocalSystem B)
      (e : ∀ b, K.fiber b ≃+ b63l_saturation (LinearMap.range (a b))),
      ∀ {b c} (path : Path.Homotopic.Quotient b c) (x : K.fiber b),
        (e c (K.transport path x) : L.fiber c) = L.transport path (e b x : L.fiber b) :=
  latticeLocalSystem_saturatedImage_aux L a hflat

example :
    let twice : Module.End ℤ ℤ := (2 : ℕ) • LinearMap.id
    ∃ (K : b2_LatticeLocalSystem ℝ)
      (e : K.fiber 0 ≃+ b63l_saturation (LinearMap.range twice)),
      (1 : ℤ) ∈ Set.range (fun x ↦ (e x : ℤ)) ∧ (1 : ℤ) ∉ LinearMap.range twice := by
  let L := b2_constLocalSystem ℝ ℤ
  let twice : Module.End ℤ ℤ := (2 : ℕ) • LinearMap.id
  let a : ∀ b, Module.End ℤ (L.fiber b) := fun _ ↦ twice
  have hflat : ∀ {b c} (path : Path.Homotopic.Quotient b c) (x : L.fiber b),
      L.transport path (a b x) = a c (L.transport path x) := by
    intros
    rfl
  obtain ⟨K, e, _⟩ := latticeLocalSystem_saturatedImage L a hflat
  let e₀ : K.fiber 0 ≃+ b63l_saturation (LinearMap.range twice) := e 0
  have hone : (1 : ℤ) ∈ b63l_saturation (LinearMap.range twice) := by
    refine ⟨2, by decide, 1, ?_⟩
    decide
  refine ⟨K, e₀, ⟨e₀.symm ⟨1, hone⟩, ?_⟩, ?_⟩
  · change (e₀ (e₀.symm ⟨1, hone⟩) : ℤ) = 1
    rw [AddEquiv.apply_symm_apply]
  · rintro ⟨z, hz⟩
    change (2 : ℕ) • z = 1 at hz
    rw [two_nsmul] at hz
    omega

-- Restrict sign monodromy to the saturation of multiplication by two.
example (L : b2_LatticeLocalSystem TestCircle) {b : TestCircle}
    (loop : Path.Homotopic.Quotient b b) (mark : L.fiber b ≃+ ℤ)
    (hsign : ∀ x, mark (L.transport loop x) = -mark x) :
    let a : ∀ c, Module.End ℤ (L.fiber c) := fun _ ↦ (2 : ℕ) • LinearMap.id
    ∃ (K : b2_LatticeLocalSystem TestCircle)
      (e : ∀ c, K.fiber c ≃+ b63l_saturation (LinearMap.range (a c)))
      (one negOne : K.fiber b),
      mark (e b one : L.fiber b) = 1 ∧ mark (e b negOne : L.fiber b) = -1 ∧
        K.transport loop one = negOne := by
  let a : ∀ c, Module.End ℤ (L.fiber c) := fun _ ↦ (2 : ℕ) • LinearMap.id
  have hflat {c d : TestCircle} (path : Path.Homotopic.Quotient c d) (x : L.fiber c) :
      L.transport path (a c x) = a d (L.transport path x) := by
    change L.transport path ((2 : ℕ) • x) = (2 : ℕ) • L.transport path x
    exact map_nsmul (L.transport path) 2 x
  obtain ⟨K, e, htransport⟩ := latticeLocalSystem_saturatedImage L a hflat
  have hmem (x : L.fiber b) : x ∈ b63l_saturation (LinearMap.range (a b)) := by
    refine ⟨2, by decide, x, ?_⟩
    change (2 : ℕ) • x = (2 : ℤ) • x
    exact (natCast_zsmul x 2).symm
  let one := (e b).symm ⟨mark.symm 1, hmem (mark.symm 1)⟩
  let negOne := (e b).symm ⟨mark.symm (-1), hmem (mark.symm (-1))⟩
  have hone : mark (e b one : L.fiber b) = 1 := by
    simp [one]
  have hnegOne : mark (e b negOne : L.fiber b) = -1 := by
    simp [negOne]
  refine ⟨K, e, one, negOne, hone, hnegOne, ?_⟩
  apply (e b).injective
  apply Subtype.ext
  apply mark.injective
  rw [htransport loop one, hsign, hone, hnegOne]

/-- Identify the rational dual with fibre cohomology and retain the flat lattice of integral periods.
Source: Birkenhake–Lange, Complex Abelian Varieties, 2nd ed., §§1.1, 1.3;
`abelianPeriodEquiv` and `b2b_dualTransport_apply`. -/
theorem torus_integralCharacters_flat
    {B : Type*} [TopologicalSpace B] (L : b2_LatticeLocalSystem B)
    {C : Type*} (point : C → B) (X : C → Over (Spec ↧ℂ)) [∀ b, GrpObj (X b)]
    [∀ b, IsIntegral (X b).left] [∀ b, Smooth (X b).hom]
    [∀ b, IsProjective (X b).hom]
    (periods : ∀ b, L.fiber (point b) ≃+ b2_abelianLattice (X b)) :
    let V := b2b_dualLocalSystem L
    ∃ (compare : ∀ b, V.fiber (point b) ≃ₗ[ℚ] HQ (X b) 1)
      (Λ : ∀ b, Submodule ℤ (V.fiber b)),
      (∀ b (x : b2b_dual (L.fiber (point b))) l,
        b63g4_periodEval (X b) (periods b l) (compare b x) = x l) ∧
      (∀ b, (Λ b).FG) ∧
      (∀ b, Submodule.span ℚ (Λ b : Set (V.fiber b)) = ⊤) ∧
      (∀ b c (path : Path.Homotopic.Quotient b c) x, x ∈ Λ b → V.transport path x ∈ Λ c) ∧
      (∀ b (x : b2b_dual (L.fiber b)),
        x ∈ Λ b ↔ ∀ l : L.fiber b, ∃ m : ℤ, x l = (m : ℚ)) ∧
      (∀ b x, x ∈ Λ (point b) ↔ ∀ l, ∃ m : ℤ, b63g4_periodEval (X b) l (compare b x) = (m : ℚ)) :=
  torus_integralCharacters_flat_aux L point X periods

-- The shear is specified on homology in the two endpoint markings.
example {B : Type*} [TopologicalSpace B] (L : b2_LatticeLocalSystem B)
    {b c : B} (path : Path.Homotopic.Quotient b c)
    (sourceMark : L.fiber b ≃+ ℤ × ℤ) (targetMark : L.fiber c ≃+ ℤ × ℤ)
    (hshear : ∀ x : L.fiber b, targetMark (L.transport path x) =
      ((sourceMark x).1 + (sourceMark x).2, (sourceMark x).2)) :
    let first : b2b_dual (L.fiber b) :=
      (Algebra.linearMap ℤ ℚ).comp
        ((LinearMap.fst ℤ ℤ ℤ).comp sourceMark.toIntLinearEquiv.toLinearMap)
    let transported : b2b_dual (L.fiber c) :=
      (b2b_dualLocalSystem L).transport path first
    ∃ Λ : ∀ p, Submodule ℤ ((b2b_dualLocalSystem L).fiber p),
      first ∈ Λ b ∧ transported ∈ Λ c ∧
        transported (targetMark.symm (0, 1)) = -1 := by
  intro first transported
  let X : Empty → Over (Spec ↧ℂ) := fun p ↦ nomatch p
  letI : ∀ p, GrpObj (X p) := fun p ↦ nomatch p
  letI : ∀ p, IsIntegral (X p).left := fun p ↦ nomatch p
  letI : ∀ p, Smooth (X p).hom := fun p ↦ nomatch p
  letI : ∀ p, IsProjective (X p).hom := fun p ↦ nomatch p
  obtain ⟨_, Λ, _, _, _, hflat, hint, _⟩ :=
    torus_integralCharacters_flat L (C := Empty) (fun p ↦ nomatch p) X (fun p ↦ nomatch p)
  have hfirst : first ∈ Λ b :=
    (hint b first).mpr (fun l ↦ ⟨(sourceMark l).1, rfl⟩)
  refine ⟨Λ, hfirst, hflat b c path first hfirst, ?_⟩
  let x := (L.transport path).symm (targetMark.symm (0, 1))
  have h := hshear x
  have himage : targetMark (L.transport path x) = (0, 1) := by
    dsimp only [x]
    rw [AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]
  rw [himage] at h
  have hfst := congrArg Prod.fst h
  have hsnd := congrArg Prod.snd h
  change 0 = (sourceMark x).1 + (sourceMark x).2 at hfst
  change 1 = (sourceMark x).2 at hsnd
  have hx : (sourceMark x).1 = -1 := by omega
  dsimp only [transported]
  rw [b2b_dualTransport_apply]
  change ((sourceMark x).1 : ℚ) = -1
  norm_num [hx]

-- A half-integral character on the primitive period 1 is outside the lattice.
example :
    let L := b2_constLocalSystem ℝ ℤ
    let half : b2b_dual (L.fiber 0) := (1 / 2 : ℚ) • Algebra.linearMap ℤ ℚ
    ∃ Λ : Submodule ℤ ((b2b_dualLocalSystem L).fiber 0), half ∉ Λ ∧
      (∀ x : b2b_dual (L.fiber 0), x ∈ Λ ↔
        ∀ l : L.fiber 0, ∃ m : ℤ, x l = (m : ℚ)) := by
  intro L half
  let X : Empty → Over (Spec ↧ℂ) := fun b ↦ nomatch b
  letI : ∀ b, GrpObj (X b) := fun b ↦ nomatch b
  letI : ∀ b, IsIntegral (X b).left := fun b ↦ nomatch b
  letI : ∀ b, Smooth (X b).hom := fun b ↦ nomatch b
  letI : ∀ b, IsProjective (X b).hom := fun b ↦ nomatch b
  obtain ⟨_, Λ, _, _, _, _, hint, _⟩ :=
    torus_integralCharacters_flat L (C := Empty) (fun b ↦ nomatch b) X (fun b ↦ nomatch b)
  refine ⟨Λ 0, ?_, hint 0⟩
  intro h
  obtain ⟨m, hm⟩ := (hint 0 half).mp h (1 : ℤ)
  have hval : half (1 : ℤ) = (1 / 2 : ℚ) := by
    change (1 / 2 : ℚ) * ((1 : ℤ) : ℚ) = 1 / 2
    norm_num
  rw [hval] at hm
  have htwice : (2 : ℚ) * (m : ℚ) = 1 := by linarith
  have hintTwice : (2 : ℤ) * m = 1 := by exact_mod_cast htwice
  omega

-- A single period comparison evaluates an integral character on a primitive period.
example {B : Type*} [TopologicalSpace B] (L : b2_LatticeLocalSystem B)
    (b : B) (X : Over (Spec ↧ℂ)) [GrpObj X] [IsIntegral X.left]
    [Smooth X.hom] [IsProjective X.hom]
    (periods : L.fiber b ≃+ b2_abelianLattice X)
    (character : L.fiber b →ₗ[ℤ] ℤ) (l : L.fiber b) (hone : character l = 1) :
    ∃ (compare : (b2b_dualLocalSystem L).fiber b ≃ₗ[ℚ] HQ X 1)
      (Λ : Submodule ℤ ((b2b_dualLocalSystem L).fiber b)),
      let x := (Algebra.linearMap ℤ ℚ).comp character
      b63g4_periodEval X (periods l) (compare x) = 1 ∧
        x ∈ Λ ∧
        (x ∈ Λ ↔ ∀ t, ∃ m : ℤ, b63g4_periodEval X t (compare x) = (m : ℚ)) := by
  obtain ⟨compare, Λ, heval, _, _, _, hint, hperiod⟩ :=
    torus_integralCharacters_flat L (fun _ : Unit ↦ b) (fun _ ↦ X) (fun _ ↦ periods)
  let x := (Algebra.linearMap ℤ ℚ).comp character
  refine ⟨compare (), Λ b, ?_, ?_, hperiod () x⟩
  · rw [heval () x l]
    change (character l : ℚ) = 1
    rw [hone, Int.cast_one]
  · exact (hint b x).mpr (fun t ↦ ⟨character t, rfl⟩)

end HodgeLean.Foundations.Program
