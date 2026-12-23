module

public import HodgeLean.Ported.FLT.Definitions.Def_AlgebraicGeometry_ThetaAdaptedFrame
public import HodgeLean.Ported.FLT.Definitions.Def_AlgebraicGeometry_ThetaGroupLaw
import HodgeLean.Foundations.Library.Families.WeilModuliSmallLiftThetaOrbitBasis
import HodgeLean.Foundations.Library.Families.WeilModuliSmallLiftThetaOrbitOps

/-! # Infinitesimal theta-operator and section lifting inputs -/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Scheme.Modules Polarisation

namespace HodgeLean.Foundations.Library.Families.WeilModuliSmallLiftThetaFrame


/-- Operators on the lifted line bundle, with their reduction on the given Schrödinger
frame and the scalar commutation relation for the lifted action.
Source: Mumford, "On the equations defining abelian varieties I", Invent. Math. 1 (1966), §1,
Theorem 2 and pp. 297–298 (checked against source), and FLT at 6e837e75,
`Polarisation.ThetaPt.exists_monoidHom_pt_comp_eq_act_eq_of_isPullback` (checked against source). -/
public structure ThetaOrbitOperators {g N n : ℕ} {δ : Fin g → ℕ} [∀ i, NeZero (δ i)]
    {B B₀ : Type} [CommRing B] [CommRing B₀] (ψ : B →+* B₀)
    (X : PolarisedAbelianScheme g (N + 1) n B) (Y₀ : FramedPolarisedAbelianScheme g N n B₀)
    (F₀ : SchrodingerFrame Y₀.f Y₀.L Y₀.pol (𝟙 _) δ) where
  reduce : Limits.pullback Y₀.f (𝟙 _) ⟶ Limits.pullback X.f (𝟙 _)
  square : IsPullback reduce (Limits.pullback.snd Y₀.f (𝟙 _)) (Limits.pullback.snd X.f (𝟙 _))
    (Spec.map (CommRingCat.ofHom ψ))
  line :
    (Scheme.Modules.pullback reduce).obj ((Scheme.Modules.pullback (Limits.pullback.fst X.f (𝟙 _))).obj X.pol) ≅
      (Scheme.Modules.pullback (Limits.pullback.fst Y₀.f (𝟙 _))).obj Y₀.pol
  reduceTheta : ThetaPt X.f X.L X.pol (𝟙 _) →* ThetaPt Y₀.f Y₀.L Y₀.pol (𝟙 _)
  reduce_act (θ : ThetaPt X.f X.L X.pol (𝟙 _))
      (v : Γ((Scheme.Modules.pullback (Limits.pullback.fst X.f (𝟙 _))).obj X.pol, ⊤)) :
    (reduceTheta θ).act (line.hom.app ⊤ (pullbackLocalSection reduce v)) =
      line.hom.app ⊤ (pullbackLocalSection reduce (θ.act v))
  shift : Multiplicative ((i : Fin g) → ZMod (δ i)) →* ThetaPt X.f X.L X.pol (𝟙 _)
  diagonal : AddChar ((i : Fin g) → ZMod (δ i)) B → ThetaPt X.f X.L X.pol (𝟙 _)
  shift_reduction (h : (i : Fin g) → ZMod (δ i)) :
    reduceTheta (shift (Multiplicative.ofAdd h)) = F₀.lift h
  diagonal_reduction (χ : AddChar ((i : Fin g) → ZMod (δ i)) B) :
    reduceTheta (diagonal χ) = F₀.dualLift (ψ.toMonoidHom.compAddChar χ)
  diagonal_commute (χ χ' : AddChar ((i : Fin g) → ZMod (δ i)) B) :
    Commute (diagonal χ) (diagonal χ')
  diagonal_pow (χ : AddChar ((i : Fin g) → ZMod (δ i)) B) : diagonal χ ^ (N + 1) = 1
  commute_act (χ : AddChar ((i : Fin g) → ZMod (δ i)) B) (h : (i : Fin g) → ZMod (δ i))
      (v : Γ((Scheme.Modules.pullback (Limits.pullback.fst X.f (𝟙 _))).obj X.pol, ⊤)) :
    (diagonal χ).act ((shift (Multiplicative.ofAdd h)).act v) =
      baseScalar X.f (𝟙 _) (χ h) • (shift (Multiplicative.ofAdd h)).act ((diagonal χ).act v)

public theorem exists_thetaOrbitOperators_of_sq_eq_bot_aux {g N n : ℕ} {δ : Fin g → ℕ} [∀ i, NeZero (δ i)]
    (e : Fin (N + 1) ≃ ((i : Fin g) → ZMod (δ i)))
    {B B₀ : Type} [CommRing B] [IsNoetherianRing B] [CommRing B₀]
    (ψ : B →+* B₀) (hψ : Function.Surjective ψ) (hsq : RingHom.ker ψ ^ 2 = ⊥)
    (hunit : IsUnit ((N + 1 : ℕ) : B))
    (X : PolarisedAbelianScheme g (N + 1) n B) (Y₀ : FramedPolarisedAbelianScheme g N n B₀)
    (hpb : PolarisedAbelianScheme.IsPullback ψ X Y₀.toPolarisedAbelianScheme)
    (F₀ : SchrodingerFrame Y₀.f Y₀.L Y₀.pol (𝟙 _) δ) :
    Nonempty (ThetaOrbitOperators ψ X Y₀ F₀) := by
  obtain ⟨r, hn⟩ := WeilModuliSmallLiftThetaOrbitOps.existsUnique_thetaPt_lift_of_pow_eq_one
    ψ hψ hsq hunit X Y₀.toPolarisedAbelianScheme hpb
  obtain ⟨s, D, hs, hD, hcomm, hpow, hrel⟩ :=
    WeilModuliSmallLiftThetaOrbitOps.thetaOrbitOperators_of_normalized_lifts
      e ψ X Y₀.toPolarisedAbelianScheme F₀ r hn
  exact ⟨⟨r.reduce, r.square, r.line, r.theta, r.act, s, D, hs, hD, hcomm, hpow, hrel⟩⟩

set_option maxHeartbeats 400000 in
public theorem exists_basisVector_of_reduced_thetaOrbit_aux {g N n : ℕ} {δ : Fin g → ℕ} [∀ i, NeZero (δ i)]
    (e : Fin (N + 1) ≃ ((i : Fin g) → ZMod (δ i)))
    {B B₀ : Type} [CommRing B] [IsNoetherianRing B] [CommRing B₀]
    (ψ : B →+* B₀) (hψ : Function.Surjective ψ) (hsq : RingHom.ker ψ ^ 2 = ⊥)
    (hunit : IsUnit ((N + 1 : ℕ) : B))
    (X : PolarisedAbelianScheme g (N + 1) n B) (Y₀ : FramedPolarisedAbelianScheme g N n B₀)
    (hpb : PolarisedAbelianScheme.IsPullback ψ X Y₀.toPolarisedAbelianScheme)
    (F₀ : SchrodingerFrame Y₀.f Y₀.L Y₀.pol (𝟙 _) δ)
    (op : ThetaOrbitOperators ψ X Y₀ F₀) :
    ∃ s : Γ((Scheme.Modules.pullback (Limits.pullback.fst X.f (𝟙 _))).obj X.pol, ⊤),
      op.line.hom.app ⊤ (pullbackLocalSection op.reduce s) = F₀.σ 0 ∧
      (∀ χ, (op.diagonal χ).act s = s) ∧
      Function.Bijective (fun c : ((i : Fin g) → ZMod (δ i)) → B ↦
        ∑ h, baseScalar X.f (𝟙 _) (c h) • (op.shift (Multiplicative.ofAdd h)).act s) := by
  classical
  let K := (i : Fin g) → ZMod (δ i)
  let t := 𝟙 (Spec (CommRingCat.of B))
  let t₀ := 𝟙 (Spec (CommRingCat.of B₀))
  let M := (Scheme.Modules.pullback (Limits.pullback.fst X.f t)).obj X.pol
  let M₀ := (Scheme.Modules.pullback (Limits.pullback.fst Y₀.f t₀)).obj Y₀.pol
  letI := WeilModuliSmallLiftThetaOrbitBasis.sectionModule (Limits.pullback.snd X.f t) M
  letI := WeilModuliSmallLiftThetaOrbitBasis.sectionModule (Limits.pullback.snd Y₀.f t₀) M₀
  obtain ⟨hfin, hproj, ρ, hρ, hsurj, hker⟩ :=
    WeilModuliSmallLiftThetaOrbitBasis.exists_sectionReduction X ψ hψ op.reduce op.square M₀ op.line
  letI : Module.Finite B Γ(M, ⊤) := hfin
  letI : Module.Projective B Γ(M, ⊤) := hproj
  let act := WeilModuliSmallLiftThetaOrbitBasis.thetaAction X.f X.L X.pol t
  let T (χ : AddChar K B) := act (op.diagonal χ)
  have hp (χ : AddChar K B) : T χ ^ (N + 1) = 1 := by
    change (act (op.diagonal χ)) ^ (N + 1) = 1
    rw [← map_pow, op.diagonal_pow, map_one]
  have hcomm (χ η : AddChar K B) : Commute (T χ) (T η) :=
    (op.diagonal_commute χ η).map act
  have hunit' : IsUnit ((↑(N + 1) : B)) := hunit
  obtain ⟨s, hs, hfix⟩ := WeilModuliSmallLiftThetaOrbitBasis.exists_common_fixed_lift
    ρ hsurj T hunit' hp hcomm (F₀.σ 0) (by
      intro χ v hv
      change ρ ((op.diagonal χ).act v) = F₀.σ 0
      have hred := op.reduce_act (op.diagonal χ) v
      rw [← hρ, ← hρ, op.diagonal_reduction, hv, F₀.dualLift_act,
        AddChar.map_zero_eq_one] at hred
      exact hred.symm.trans (by
        change (1 : B₀) • F₀.σ 0 = F₀.σ 0
        rw [one_smul]))
  refine ⟨s, (hρ s).symm.trans hs, hfix, ?_⟩
  let v (h : K) : Γ(M, ⊤) := (op.shift (Multiplicative.ofAdd h)).act s
  have hv (h : K) : ρ (v h) = F₀.σ h := by
    have hred := op.reduce_act (op.shift (Multiplicative.ofAdd h)) s
    rw [← hρ, ← hρ, op.shift_reduction, hs, F₀.lift_act, add_zero] at hred
    exact hred.symm
  let f : (K → B) →ₗ[B] Γ(M, ⊤) := Fintype.linearCombination B v
  have hmap (c : K → B) : ρ (f c) = ∑ h, baseScalar Y₀.f t₀ (ψ (c h)) • F₀.σ h := by
    change ρ (f c) = ∑ h, ψ (c h) • F₀.σ h
    simp only [f, Fintype.linearCombination_apply, map_sum, map_smulₛₗ, hv]
  change Function.Bijective f
  refine WeilModuliSmallLiftThetaOrbitBasis.bijective_of_squareZero f (RingHom.ker ψ) hsq ?_ ?_
  · apply eq_top_iff.mpr
    intro w _
    obtain ⟨c₀, hc₀⟩ := F₀.basis.surjective (ρ w)
    choose c hc using fun h ↦ hψ (c₀ h)
    have hw : ρ (f c) = ρ w := by simpa only [hmap, hc] using hc₀
    have hdiff : w - f c ∈ LinearMap.ker ρ := by
      rw [LinearMap.mem_ker, map_sub, hw, sub_self]
    rw [hker] at hdiff
    have hwSum : f c + (w - f c) = w :=
      (add_comm (f c) (w - f c)).trans (sub_add_cancel w (f c))
    exact Submodule.mem_sup.mpr ⟨f c, ⟨c, rfl⟩, w - f c, hdiff, hwSum⟩
  · intro c hc
    have hzero := hmap c
    rw [LinearMap.mem_ker.mp hc, map_zero] at hzero
    have h₀ := hmap 0
    simp only [map_zero, Pi.zero_apply] at h₀
    have hc₀ : (fun h ↦ ψ (c h)) = 0 := F₀.basis.injective (hzero.symm.trans h₀)
    have hc' (h : K) : c h ∈ RingHom.ker ψ := RingHom.mem_ker.mpr (congrFun hc₀ h)
    rw [← LinearMap.sum_single_apply (fun _ : K ↦ B) c]
    apply Submodule.sum_mem
    intro h _
    have he : (Pi.single h (c h) : K → B) = c h • Pi.single h 1 := by
      rw [← Pi.single_smul, smul_eq_mul, mul_one]
    rw [he]
    exact Submodule.smul_mem_smul (hc' h) Submodule.mem_top

end HodgeLean.Foundations.Library.Families.WeilModuliSmallLiftThetaFrame
