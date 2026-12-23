module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.BranchConfigurationChartDefs
public import HodgeLean.Foundations.Program.G34Native.MarkedRootPlumbing
public import HodgeLean.Foundations.Program.G34Native.MarkedPrintedGeometricPrymFamily
public import HodgeLean.Foundations.Program.G34Native.RetainedCoverComparison
public import HodgeLean.Foundations.Program.G34Native.CurveFactorQuadraticCharacters

@[expose] public section

noncomputable section

open HodgeLean.RealDefs Set Topology

namespace HodgeLean.Foundations.Program.G34Native.MarkedReferencePrymMotion

attribute [local instance] b4cov_sphChartedSpace b4cov_sph_isManifold

local notation "Geo" => markedPrintedGeometricPrymFamily

/-- The powered slit from the printed parameter to the chosen reference parameter.
Source: the whole-slit path `markedPlumbingSlitPath` in the normalized chart of Appendix A. -/
def path (e : Fin 17 → ℕ) (t : marked_smoothing_domain (markedRootPlumbingChart e)) :
    Path (markedPlumbingBaseReference e) t :=
  markedPlumbingSlitPath e (markedPlumbingBaseReference e).property t

example (e : Fin 17 → ℕ) (t : marked_smoothing_domain (markedRootPlumbingChart e)) :
    path e t 0 = markedPlumbingBaseReference e ∧ path e t 1 = t :=
  ⟨(path e t).source, (path e t).target⟩

local notation "Slit" e => marked_smoothing_domain (markedRootPlumbingChart e)

/-- One ambient homeomorphism over the whole powered slit, normalized at the printed end.
Source: `markedPlumbingBaseAmbient`, used by `markedPlumbingBaseChart`. -/
def ambient (e : Fin 17 → ℕ) :
    {E : (↥(Slit e) × OnePoint ℂ) ≃ₜ (↥(Slit e) × OnePoint ℂ) //
      (∀ t z, (E (t, z)).1 = t) ∧
      (∀ z, E (markedPlumbingBaseReference e, z) = (markedPlumbingBaseReference e, z)) ∧
      ∀ t j, E (t, markedPlumbingBaseBranches e (markedPlumbingBaseReference e) j) =
        (t, markedPlumbingBaseBranches e t j)} :=
  markedPlumbingBaseAmbient e

example (e : Fin 17 → ℕ) (t : Slit e) (j : Fin 20) :
    (ambient e).val (t, markedPlumbingBaseBranches e (markedPlumbingBaseReference e) j) =
      (t, markedPlumbingBaseBranches e t j) :=
  (ambient e).property.2.2 t j

/-- The sphere homeomorphism at one parameter of the common ambient chart.
Source: the fibre-preservation field of `ambient`. -/
def move (e : Fin 17 → ℕ) (t : Slit e) : OnePoint ℂ ≃ₜ OnePoint ℂ := by
  let E := (ambient e).val
  have hf := (ambient e).property.1
  exact
    { toFun := fun z ↦ (E (t, z)).2
      invFun := fun z ↦ (E.symm (t, z)).2
      left_inv := fun z ↦ by
        change (E.symm (t, (E (t, z)).2)).2 = z
        rw [show (t, (E (t, z)).2) = E (t, z) from Prod.ext (hf t z).symm rfl,
          E.symm_apply_apply]
      right_inv := fun z ↦ by
        have h := hf (E.symm (t, z)).1 (E.symm (t, z)).2
        change (E (E.symm (t, z))).1 = _ at h
        rw [E.apply_symm_apply] at h
        change (E (t, (E.symm (t, z)).2)).2 = z
        rw [show (t, (E.symm (t, z)).2) = E.symm (t, z) from Prod.ext h rfl,
          E.apply_symm_apply]
      continuous_toFun := continuous_snd.comp (E.continuous.comp
        (continuous_const.prodMk continuous_id))
      continuous_invFun := continuous_snd.comp (E.symm.continuous.comp
        (continuous_const.prodMk continuous_id)) }

example (e : Fin 17 → ℕ) (t : Slit e) (j : Fin 20) :
    move e t (markedPlumbingBaseBranches e (markedPlumbingBaseReference e) j) =
      markedPlumbingBaseBranches e t j :=
  congrArg Prod.snd ((ambient e).property.2.2 t j)

set_option maxHeartbeats 400000 in
/-- The base chart is the restriction of the normalized whole-slit sphere motion.
Source: the common ambient construction in `markedPlumbingBaseChart` and `ambient`. -/
theorem baseChart_move_val (e : Fin 17 → ℕ) (t : Slit e)
    (z : ↥(Set.range (markedPlumbingBaseBranches e (markedPlumbingBaseReference e)))ᶜ) :
    ((markedPlumbingBaseChart e).move t z).val = move e t z.val := rfl

/-- The compact model of branch motion uses the same printed compact surface over the slit.
Source: transport of its sphere map by the jointly continuous `ambient`. -/
def sphere (e : Fin 17 → ℕ) :
    C(↥(Slit e) × ((Geo).cover printedCoverBase).C, OnePoint ℂ) :=
  ⟨fun p ↦ ((ambient e).val (p.1, ((Geo).cover printedCoverBase).map p.2)).2,
    continuous_snd.comp ((ambient e).val.continuous.comp
      (continuous_fst.prodMk (((Geo).cover printedCoverBase).holomorphic_map.continuous.comp
        continuous_snd)))⟩

example (e : Fin 17 → ℕ) (x : ((Geo).cover printedCoverBase).C) :
    sphere e (markedPlumbingBaseReference e, x) = ((Geo).cover printedCoverBase).map x :=
  congrArg Prod.snd ((ambient e).property.2.1 (((Geo).cover printedCoverBase).map x))

/-- Equivariant period marking commutes with a finite integral deck sum.
Source: `retainedCoverPeriodMark_action` and the definition of `b4_groupEnd`. -/
theorem periodGroupEnd {G : Type} [Group G] [Fintype G] {r : ℕ}
    {C D : GaloisCurveCover G r} (E : C.C ≃ₜ D.C)
    (hE : ∀ (g : G) x, E (g • x) = g • E x) (a : G → ℤ)
    (x : b3_periodLattice ℂ C.C) :
    retainedCoverPeriodMark E (b4_groupEnd ℂ a x) =
      b4_groupEnd ℂ a (retainedCoverPeriodMark E x) := by
  classical
  have h (g : G) (y : b3_periodLattice ℂ C.C) :
      retainedCoverPeriodMark E (b4_latticeAct ℂ g y) =
        b4_latticeAct ℂ g (retainedCoverPeriodMark E y) :=
    retainedCoverPeriodMark_action E hE g y
  simp only [b4_groupEnd, AddMonoidHom.finsetSum_apply, AddMonoidHom.zsmul_apply,
    map_sum, map_zsmul, h]

namespace MarkedReferencePrymMotionDefs

/-- An intertwining additive equivalence restricts to the saturated projector lattices.
Source: `mem_projectorLattice`. -/
def restrictProjectorMark {L M : Type} [AddCommGroup L] [AddCommGroup M]
    [Module.IsTorsionFree ℤ L] [Module.IsTorsionFree ℤ M]
    (P : L ≃+ M) (A : L →+ L) (B : M →+ M) (N K : ℕ)
    (hN : N = K) (hP : ∀ x, P (A x) = B (P x)) :
    projectorLattice A N ≃+ projectorLattice B K := by
  have hm (x : L) : x ∈ projectorLattice A N ↔ P x ∈ projectorLattice B K := by
    rw [mem_projectorLattice, mem_projectorLattice, ← hN, ← hP x,
      ← map_nsmul P, P.injective.eq_iff]
  exact
    { toFun := fun x ↦ ⟨P x.val, (hm x.val).mp x.property⟩
      invFun := fun y ↦ ⟨P.symm y.val, (hm (P.symm y.val)).mpr
        (by rw [P.apply_symm_apply]; exact y.property)⟩
      left_inv := fun x ↦ Subtype.ext (P.symm_apply_apply x.val)
      right_inv := fun y ↦ Subtype.ext (P.apply_symm_apply y.val)
      map_add' := fun x y ↦ Subtype.ext (P.map_add x.val y.val) }

example {L M : Type} [AddCommGroup L] [AddCommGroup M]
    [Module.IsTorsionFree ℤ L] [Module.IsTorsionFree ℤ M]
    (P : L ≃+ M) (A : L →+ L) (B : M →+ M) (N K : ℕ)
    (hN : N = K) (hP : ∀ x, P (A x) = B (P x)) (x : projectorLattice A N) :
    (restrictProjectorMark P A B N K hN hP x).val = P x.val := rfl

end MarkedReferencePrymMotionDefs

set_option maxHeartbeats 400000 in
/-- Restrict the period marking to the fixed saturated Prym projector.
Source: `retainedCoverPeriodMark_action` and `mem_projectorLattice`. -/
def factorMark {a b : PrintedCoverIndex}
    (E : ((Geo).cover a).C ≃ₜ ((Geo).cover b).C)
    (hE : ∀ (g : PrintedReflectionGroup) x, E (g • x) = g • E x) :
    ((Geo).factor a).lattice ((Geo).cover a) ≃+ ((Geo).factor b).lattice ((Geo).cover b) := by
  let P := retainedCoverPeriodMark E
  let A := (Geo).factor a
  let B := (Geo).factor b
  have hcoeff : A.coefficient = B.coefficient :=
    ((Geo).coefficient_fixed a).trans ((Geo).coefficient_fixed b).symm
  have hden : A.denominator = B.denominator :=
    ((Geo).denominator_fixed a).trans ((Geo).denominator_fixed b).symm
  refine MarkedReferencePrymMotionDefs.restrictProjectorMark P (b4_groupEnd ℂ A.coefficient)
    (b4_groupEnd ℂ B.coefficient) A.denominator B.denominator hden ?_
  intro x
  calc
    P (b4_groupEnd ℂ A.coefficient x) =
        b4_groupEnd ℂ A.coefficient (P x) :=
      periodGroupEnd (C := (Geo).cover a) (D := (Geo).cover b) E hE A.coefficient x
    _ = b4_groupEnd ℂ B.coefficient (P x) :=
      congrArg (fun c ↦ b4_groupEnd ℂ c (P x)) hcoeff

example {a b : PrintedCoverIndex}
    (E : ((Geo).cover a).C ≃ₜ ((Geo).cover b).C)
    (hE : ∀ (g : PrintedReflectionGroup) x, E (g • x) = g • E x)
    (x : ((Geo).factor a).lattice ((Geo).cover a)) :
    (factorMark E hE x).val = retainedCoverPeriodMark E x.val := rfl

set_option maxHeartbeats 400000 in
/-- Pull characters back along the printed-to-actual period marking.
Source: `CurveFactorData.h1` and `markedCharacters`. -/
def transport {a b : PrintedCoverIndex}
    (E : ((Geo).cover a).C ≃ₜ ((Geo).cover b).C)
    (hE : ∀ (g : PrintedReflectionGroup) x, E (g • x) = g • E x) :
    HQ ((Geo).toPrymFamily.fiber b).X 1 ≃ₗ[ℚ] HQ ((Geo).toPrymFamily.fiber a).X 1 :=
  ((((Geo).factor b).h1 ((Geo).cover b)).trans (markedCharacters (factorMark E hE))).trans
    (((Geo).factor a).h1 ((Geo).cover a)).symm

set_option maxHeartbeats 400000 in
/-- Evaluate the transported class on a printed-side period.
Source: `markedCharacters` and the inverse target Betti marking. -/
theorem transport_apply {a b : PrintedCoverIndex}
    (E : ((Geo).cover a).C ≃ₜ ((Geo).cover b).C)
    (hE : ∀ (g : PrintedReflectionGroup) x, E (g • x) = g • E x)
    (x : HQ ((Geo).toPrymFamily.fiber b).X 1)
    (l : ((Geo).factor a).lattice ((Geo).cover a)) :
    ((Geo).factor a).h1 ((Geo).cover a) (transport E hE x) l =
      ((Geo).factor b).h1 ((Geo).cover b) x (factorMark E hE l) := by
  let p := ((Geo).factor a).h1 ((Geo).cover a)
  let q := ((Geo).factor b).h1 ((Geo).cover b)
  let m := factorMark E hE
  change p (p.symm (markedCharacters m (q x))) l = q x (m l)
  exact congrArg (fun c : ((Geo).factor a).lattice ((Geo).cover a) →+ ℚ ↦ c l)
    (p.apply_symm_apply (markedCharacters m (q x)))

set_option maxHeartbeats 400000 in
/-- The compact lift preserves the fixed labelled quadratic numerator.
Source: `retainedCoverPeriodMark_action` and `CurveFactorData.h1_quadratic`. -/
theorem transport_quadratic {a b : PrintedCoverIndex}
    (E : ((Geo).cover a).C ≃ₜ ((Geo).cover b).C)
    (hE : ∀ (g : PrintedReflectionGroup) x, E (g • x) = g • E x)
    (x : HQ ((Geo).toPrymFamily.fiber b).X 1) :
    transport E hE (((Geo).toPrymFamily.fiber b).W.J x) =
      ((Geo).toPrymFamily.fiber a).W.J (transport E hE x) := by
  let m := factorMark E hE
  have hquad : ((Geo).factor a).quadratic_coefficient = ((Geo).factor b).quadratic_coefficient :=
    ((Geo).quadratic_fixed a).trans ((Geo).quadratic_fixed b).symm
  have hop (l : ((Geo).factor a).lattice ((Geo).cover a)) :
      m (((Geo).factor a).operator ((Geo).cover a) l) = ((Geo).factor b).operator ((Geo).cover b) (m l) := by
    apply Subtype.ext
    change retainedCoverPeriodMark E (b4_groupEnd ℂ ((Geo).factor a).quadratic_coefficient l.val) =
      b4_groupEnd ℂ ((Geo).factor b).quadratic_coefficient (retainedCoverPeriodMark E l.val)
    calc
      _ = b4_groupEnd ℂ ((Geo).factor a).quadratic_coefficient
          (retainedCoverPeriodMark E l.val) :=
        periodGroupEnd (C := (Geo).cover a) (D := (Geo).cover b) E hE _ l.val
      _ = _ := congrArg
        (fun c ↦ b4_groupEnd ℂ c (retainedCoverPeriodMark E l.val)) hquad
  apply (((Geo).factor a).h1 ((Geo).cover a)).injective
  apply AddMonoidHom.ext
  intro l
  change ((Geo).factor a).h1 ((Geo).cover a) (transport E hE ((((Geo).factor b).fiber ((Geo).cover b)).W.J x)) l =
    ((Geo).factor a).h1 ((Geo).cover a) ((((Geo).factor a).fiber ((Geo).cover a)).W.J
      (transport E hE x)) l
  let A := (Geo).factor a
  let B := (Geo).factor b
  let C := (Geo).cover a
  let D := (Geo).cover b
  calc
    _ = B.h1 D ((B.fiber D).W.J x) (m l) :=
      transport_apply E hE ((B.fiber D).W.J x) l
    _ = B.h1 D x (B.operator D (m l)) := B.h1_quadratic D x (m l)
    _ = B.h1 D x (m (A.operator C l)) := congrArg (B.h1 D x) (hop l).symm
    _ = A.h1 C (transport E hE x) (A.operator C l) :=
      (transport_apply E hE x (A.operator C l)).symm
    _ = _ := (A.h1_quadratic C (transport E hE x) l).symm

example {a b : PrintedCoverIndex}
    (E : ((Geo).cover a).C ≃ₜ ((Geo).cover b).C)
    (hE : ∀ (g : PrintedReflectionGroup) x, E (g • x) = g • E x)
    (x : HQ ((Geo).toPrymFamily.fiber b).X 1) :
    transport E hE (((Geo).toPrymFamily.fiber b).W.J x) =
      ((Geo).toPrymFamily.fiber a).W.J (transport E hE x) :=
  transport_quadratic E hE x

end HodgeLean.Foundations.Program.G34Native.MarkedReferencePrymMotion
