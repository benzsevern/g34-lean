module

public import HodgeLean.Foundations.Library.Families.AbelianDeformLineProofs
import HodgeLean.Foundations.Library.Families.WeilModuliSmallLiftLineObstruction
import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_Scheme_Modules_IsFrameOn_isUnit_of_isFrameOn_smul
public import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_Scheme_Modules_IsFrameOn_pullbackLocalSection
import HodgeLean.Ported.NYLL.SchemeTheory.Modules.Descent.GlueOfCocycleTwistIso
import HodgeLean.Ported.NYLL.SchemeTheory.Modules.Tensor.TensorFrames

/-! Proof of the pullback and tensor formula for the line obstruction class. -/

public section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open scoped MonoidalCategory

namespace HodgeLean.Foundations.Library.Families.AbelianDeformLine

universe u

open Scheme.Modules.GlueOfCocycle (rO)
open Stacks.CategoryTheory.CechComplex (inter inter_eq_iInf)

private theorem ratio_eq_of_frame_change {R : Type*} [CommRing R] (p A A' B Q Q' : R)
    (hA : A * A' = 1) (hQ : Q * Q' = 1) (hf : p * A = B * Q) : p * Q' = A' * B := by
  linear_combination (-(p * Q')) * hA + (A' * Q') * hf + (A' * B) * hQ

private theorem val_inv_of_sq_eq_zero {R : Type*} [CommRing R] (Q : Rˣ)
    (h : ((Q : R) - 1) * ((Q : R) - 1) = 0) : ((Q⁻¹ : Rˣ) : R) = 1 - ((Q : R) - 1) := by
  have h1 : (Q : R) * ((Q⁻¹ : Rˣ) : R) = 1 := Q.mul_inv
  linear_combination ((Q⁻¹ : Rˣ) : R) * h + (2 - (Q : R)) * h1

private theorem defect_of_quotient {R : Type*} [CommRing R] (P Q S : Rˣ)
    (hQQ : ((Q : R) - 1) * ((Q : R) - 1) = 0) (hSS : ((S : R) - 1) * ((S : R) - 1) = 0)
    (hPQ : ((P : R) - 1) * ((Q : R) - 1) = 0) (hPS : ((P : R) - 1) * ((S : R) - 1) = 0)
    (hQS : ((Q : R) - 1) * ((S : R) - 1) = 0) :
    ((P * Q⁻¹ * S⁻¹ : Rˣ) : R) - 1 = ((P : R) - 1) - ((Q : R) - 1) - ((S : R) - 1) := by
  rw [Units.val_mul, Units.val_mul, val_inv_of_sq_eq_zero Q hQQ, val_inv_of_sq_eq_zero S hSS]
  linear_combination ((S : R) - 2) * hPQ - hPS + hQS

private theorem unitDefect_div_mul {R : Type*} [CommRing R] (a b c x y z v w r : Rˣ)
    (hxx : unitDefect x y z * unitDefect x y z = 0)
    (hvv : unitDefect v w r * unitDefect v w r = 0)
    (hax : unitDefect a b c * unitDefect x y z = 0)
    (hav : unitDefect a b c * unitDefect v w r = 0)
    (hxv : unitDefect x y z * unitDefect v w r = 0) :
    unitDefect (a * (x * v)⁻¹) (b * (y * w)⁻¹) (c * (z * r)⁻¹) =
      unitDefect a b c - unitDefect x y z - unitDefect v w r := by
  have hg : a * (x * v)⁻¹ * (b * (y * w)⁻¹) * (c * (z * r)⁻¹)⁻¹ =
      a * b * c⁻¹ * (x * y * z⁻¹)⁻¹ * (v * w * r⁻¹)⁻¹ := by
    apply Additive.ofMul.injective
    simp only [ofMul_mul, ofMul_inv]
    abel
  unfold unitDefect
  rw [hg]
  exact defect_of_quotient _ _ _ hxx hvv hax hav hxv

private theorem unitDefect_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (a b c : Rˣ) :
    φ (unitDefect a b c) = unitDefect (Units.map φ.toMonoidHom a) (Units.map φ.toMonoidHom b)
      (Units.map φ.toMonoidHom c) := by
  unfold unitDefect
  rw [map_sub, map_one, ← map_inv (Units.map φ.toMonoidHom), ← map_mul, ← map_mul]
  rfl

private theorem units_appLE_restrict {X Y : Scheme.{u}} (f : X ⟶ Y) {A A₀ : Y.Opens}
    {B B₀ : X.Opens} (hA : A₀ ≤ A) (hB : B₀ ≤ B) (h : B ≤ f ⁻¹ᵁ A) (h₀ : B₀ ≤ f ⁻¹ᵁ A₀)
    (v : Γ(Y, A)ˣ) :
    Units.map (f.appLE A₀ B₀ h₀).hom.toMonoidHom (Units.map (rO hA).toMonoidHom v) =
      Units.map (rO hB).toMonoidHom (Units.map (f.appLE A B h).hom.toMonoidHom v) := by
  apply Units.ext
  change (Y.presheaf.map (homOfLE hA).op ≫ f.appLE A₀ B₀ h₀).hom ↑v =
    (f.appLE A B h ≫ X.presheaf.map (homOfLE hB).op).hom ↑v
  rw [Scheme.Hom.map_appLE, Scheme.Hom.appLE_map]

/-- Tensor sections whose factors change by `α` and `β` on a common open change by `α * β`.
Promoted from a private helper, statement unchanged.
Source: G34 v1.5 §2.1 (moduli setting). -/
theorem tensorSections_transition {X : Scheme.{u}} {L M : X.Modules} {A B T : X.Opens}
    (s : Γ(L, B)) (t : Γ(M, B)) (s' : Γ(L, A)) (t' : Γ(M, A)) (hA : T ≤ A) (hB : T ≤ B)
    (α β : Γ(X, T))
    (hs : L.presheaf.map (homOfLE hB).op s = α • L.presheaf.map (homOfLE hA).op s')
    (ht : M.presheaf.map (homOfLE hB).op t = β • M.presheaf.map (homOfLE hA).op t') :
    (L ⊗ M).presheaf.map (homOfLE hB).op (Scheme.Modules.tensorSections s t) =
      (α * β) • (L ⊗ M).presheaf.map (homOfLE hA).op (Scheme.Modules.tensorSections s' t') := by
  rw [Scheme.Modules.map_tensorSections, Scheme.Modules.map_tensorSections, hs, ht,
    Scheme.Modules.tensorSections_smul_left, Scheme.Modules.tensorSections_smul_right, mul_smul]

/-- The pulled-back glued frames change by the pulled-back transition function on a
common open inside both charts.
Promoted from a private helper, statement unchanged.
Source: G34 v1.5 §2.1 (moduli setting). -/
theorem pullback_glueFrame_transition {X X' : Scheme.{u}} {ι : Type u}
    {W : ι → X.Opens} (f₀ : X' ⟶ X) (g : Scheme.Modules.UnitCocycle W) (j k : ι)
    {A B T : X'.Opens} (hA : A ≤ f₀ ⁻¹ᵁ W j) (hB : B ≤ f₀ ⁻¹ᵁ W k) (hTA : T ≤ A) (hTB : T ≤ B)
    (hT : T ≤ f₀ ⁻¹ᵁ (W j ⊓ W k)) :
    ((Scheme.Modules.pullback f₀).obj (Scheme.Modules.glueOfCocycle g)).presheaf.map
        (homOfLE hTB).op
        (((Scheme.Modules.pullback f₀).obj (Scheme.Modules.glueOfCocycle g)).presheaf.map
          (homOfLE hB).op
          (Scheme.Modules.pullbackLocalSection f₀ (Scheme.Modules.glueFrame g k))) =
      (f₀.appLE (W j ⊓ W k) T hT).hom (g.u j k) •
        ((Scheme.Modules.pullback f₀).obj (Scheme.Modules.glueOfCocycle g)).presheaf.map
          (homOfLE hTA).op
          (((Scheme.Modules.pullback f₀).obj (Scheme.Modules.glueOfCocycle g)).presheaf.map
            (homOfLE hA).op
            (Scheme.Modules.pullbackLocalSection f₀ (Scheme.Modules.glueFrame g j))) := by
  have resres {M : X'.Modules} {O₁ O₂ O₃ : X'.Opens} (h₁ : O₂ ≤ O₁) (h₂ : O₃ ≤ O₂)
      (x : Γ(M, O₁)) :
      M.presheaf.map (homOfLE h₂).op (M.presheaf.map (homOfLE h₁).op x) =
        M.presheaf.map (homOfLE (h₂.trans h₁)).op x := by
    rw [← CategoryTheory.comp_apply, ← M.presheaf.map_comp]
    rfl
  have frame_res (l : ι) {O S : X'.Opens} {Z : X.Opens} (hO : O ≤ f₀ ⁻¹ᵁ W l) (hSO : S ≤ O)
      (hZ : Z ≤ W l) (hSZ : S ≤ f₀ ⁻¹ᵁ Z) :
      ((Scheme.Modules.pullback f₀).obj (Scheme.Modules.glueOfCocycle g)).presheaf.map
          (homOfLE hSO).op
          (((Scheme.Modules.pullback f₀).obj (Scheme.Modules.glueOfCocycle g)).presheaf.map
            (homOfLE hO).op
            (Scheme.Modules.pullbackLocalSection f₀ (Scheme.Modules.glueFrame g l))) =
        ((Scheme.Modules.pullback f₀).obj (Scheme.Modules.glueOfCocycle g)).presheaf.map
          (homOfLE hSZ).op
          (Scheme.Modules.pullbackLocalSection f₀
            ((Scheme.Modules.glueOfCocycle g).presheaf.map (homOfLE hZ).op
              (Scheme.Modules.glueFrame g l))) := by
    rw [resres, ← Scheme.Modules.map_homOfLE_pullbackLocalSection, resres]
  rw [frame_res k hB hTB (inf_le_right : W j ⊓ W k ≤ W k) hT,
    frame_res j hA hTA (inf_le_left : W j ⊓ W k ≤ W j) hT,
    Scheme.Modules.map_glueFrame_eq_smul g j k, Scheme.Modules.pullbackLocalSection_smul,
    Scheme.Modules.map_smul]
  rfl

private theorem exists_frame_change_of_transitions {X : Scheme.{u}} {ι : Type u}
    {V : ι → X.Opens} (p : Scheme.Modules.UnitCocycle V) {N : X.Modules}
    (φ : Scheme.Modules.glueOfCocycle p ≅ N)
    (m : ∀ a, Γ(N, V a)) (hm : ∀ a, Scheme.Modules.IsFrameOn (m a) (V a))
    (q : ∀ a b, Γ(X, V a ⊓ V b))
    (hq : ∀ a b, N.presheaf.map (homOfLE (inf_le_right : V a ⊓ V b ≤ V b)).op (m b) =
      q a b • N.presheaf.map (homOfLE (inf_le_left : V a ⊓ V b ≤ V a)).op (m a)) :
    ∃ lam : ∀ a, Γ(X, V a)ˣ, ∀ a b,
      p.u a b * rO inf_le_left (lam a : Γ(X, V a)) =
        rO inf_le_right (lam b : Γ(X, V b)) * q a b := by
  classical
  have hex (a : ι) :
      ∃ r : Γ(X, V a), r • m a = φ.hom.app (V a) (Scheme.Modules.glueFrame p a) := by
    obtain ⟨r, hr⟩ := ((hm a).bijective le_rfl le_rfl).surjective
      (φ.hom.app (V a) (Scheme.Modules.glueFrame p a))
    refine ⟨r, ?_⟩
    simpa only [Scheme.Modules.GlueT2.map_refl] using hr
  choose r hr using hex
  have hunit (a : ι) : IsUnit (r a) := by
    refine Scheme.Modules.IsFrameOn.isUnit_of_isFrameOn_smul (m a) (hm a) le_rfl le_rfl (r a) ?_
    rw [Scheme.Modules.GlueT2.map_refl, hr a]
    exact (Scheme.Modules.isFrameOn_glueFrame p a).map_iso φ
  refine ⟨fun a => (hunit a).unit, fun a b => ?_⟩
  simp only [IsUnit.unit_spec]
  apply ((hm a).bijective (inf_le_left : V a ⊓ V b ≤ V a) inf_le_left).injective
  have nat (j : ι) (hj : V a ⊓ V b ≤ V j) :
      φ.hom.app (V a ⊓ V b) ((Scheme.Modules.glueOfCocycle p).presheaf.map (homOfLE hj).op
        (Scheme.Modules.glueFrame p j)) =
      N.presheaf.map (homOfLE hj).op (φ.hom.app (V j) (Scheme.Modules.glueFrame p j)) :=
    NatTrans.naturality_apply φ.hom.mapPresheaf (homOfLE hj).op (Scheme.Modules.glueFrame p j)
  have key := congrArg (fun x => φ.hom.app (V a ⊓ V b) x)
    (Scheme.Modules.map_glueFrame_eq_smul p a b)
  simp only [Scheme.Modules.Hom.app_smul] at key
  rw [nat, nat, ← hr, ← hr, Scheme.Modules.map_smul, Scheme.Modules.map_smul, hq,
    ← mul_smul, ← mul_smul] at key
  exact key.symm

private theorem exists_frame_change {X X' : Scheme.{u}} {ι ι' : Type u}
    {W : ι → X.Opens} {V : ι' → X'.Opens} (f₀ : X' ⟶ X) (c : ι' → ι)
    (hVW : ∀ a, V a ≤ f₀ ⁻¹ᵁ W (c a))
    (hVW2 : ∀ a b, V a ⊓ V b ≤ f₀ ⁻¹ᵁ (W (c a) ⊓ W (c b)))
    (g : Scheme.Modules.UnitCocycle W) (h p : Scheme.Modules.UnitCocycle V)
    (φ : Scheme.Modules.glueOfCocycle p ≅
      (Scheme.Modules.pullback f₀).obj (Scheme.Modules.glueOfCocycle g) ⊗
        Scheme.Modules.glueOfCocycle h) :
    ∃ lam : ∀ a, Γ(X', V a)ˣ, ∀ a b,
      p.u a b * rO inf_le_left (lam a : Γ(X', V a)) =
        rO inf_le_right (lam b : Γ(X', V b)) *
          ((f₀.appLE (W (c a) ⊓ W (c b)) (V a ⊓ V b) (hVW2 a b)).hom (g.u (c a) (c b)) *
            h.u a b) :=
  exists_frame_change_of_transitions p φ
    (fun a => Scheme.Modules.tensorSections
      (((Scheme.Modules.pullback f₀).obj (Scheme.Modules.glueOfCocycle g)).presheaf.map
        (homOfLE (hVW a)).op
        (Scheme.Modules.pullbackLocalSection f₀ (Scheme.Modules.glueFrame g (c a))))
      (Scheme.Modules.glueFrame h a))
    (fun a => ((((Scheme.Modules.isFrameOn_glueFrame g (c a)).pullbackLocalSection f₀).map
      (homOfLE (hVW a))).mono (hVW a)).tensorSections (Scheme.Modules.isFrameOn_glueFrame h a))
    (fun a b => (f₀.appLE (W (c a) ⊓ W (c b)) (V a ⊓ V b) (hVW2 a b)).hom (g.u (c a) (c b)) *
      h.u a b)
    (fun a b => tensorSections_transition _ _ _ _ inf_le_left inf_le_right _ _
      (pullback_glueFrame_transition f₀ g (c a) (c b) (hVW a) (hVW b) inf_le_left inf_le_right
        (hVW2 a b))
      (Scheme.Modules.map_glueFrame_eq_smul h a b))

theorem line_lift_obstruction_pullback_tensor_aux
    {X Y X' Y' : Scheme.{u}} (i : X ⟶ Y) (i' : X' ⟶ Y') [IsClosedImmersion i']
    (hI' : i'.ker * i'.ker = ⊥) (f : Y' ⟶ Y) (f₀ : X' ⟶ X) (comm : i' ≫ f = f₀ ≫ i)
    (K : Y.OrderedAffineCover) (K' : Y'.OrderedAffineCover)
    (_hAff' : ∀ a b, IsAffineOpen (K'.U a ⊓ K'.U b)) (F : IdealCechPullback i i' f K K')
    (g : Scheme.Modules.UnitCocycle (fun a => i ⁻¹ᵁ K.U a))
    (h p : Scheme.Modules.UnitCocycle (fun a => i' ⁻¹ᵁ K'.U a))
    (hTensor : Nonempty (Scheme.Modules.glueOfCocycle p ≅
      (Scheme.Modules.pullback f₀).obj (Scheme.Modules.glueOfCocycle g) ⊗
        Scheme.Modules.glueOfCocycle h))
    (e : LiftedTransitions i K g) (d : LiftedTransitions i' K' h) (t : LiftedTransitions i' K' p)
    (ze : (idealCech i K).cycles 2) (zd zt : (idealCech i' K').cycles 2)
    (he : e.RepresentsDefect ze) (hd : d.RepresentsDefect zd) (ht : t.RepresentsDefect zt) :
    ((idealCech i' K').homologyπ 2).hom zt =
      F.onH 2 (((idealCech i K).homologyπ 2).hom ze) +
        ((idealCech i' K').homologyπ 2).hom zd := by
  classical
  obtain ⟨φ⟩ := hTensor
  -- Step 1: chart containments.
  have hVW (a : K'.ι) : i' ⁻¹ᵁ K'.U a ≤ f₀ ⁻¹ᵁ (i ⁻¹ᵁ K.U (F.chart a)) := by
    rw [← Scheme.Hom.comp_preimage, ← comm, Scheme.Hom.comp_preimage]
    exact fun _ hx => F.mapsTo a hx
  have hVW2 (a b : K'.ι) : i' ⁻¹ᵁ K'.U a ⊓ i' ⁻¹ᵁ K'.U b ≤
      f₀ ⁻¹ᵁ (i ⁻¹ᵁ K.U (F.chart a) ⊓ i ⁻¹ᵁ K.U (F.chart b)) := by
    rw [Scheme.Hom.preimage_inf]
    exact inf_le_inf (hVW a) (hVW b)
  have hle (a b : K'.ι) : K'.U a ⊓ K'.U b ≤ f ⁻¹ᵁ (K.U (F.chart a) ⊓ K.U (F.chart b)) := by
    rw [Scheme.Hom.preimage_inf]
    exact inf_le_inf (F.mapsTo a) (F.mapsTo b)
  -- Step 2: frame-change units.
  obtain ⟨lam, hlam⟩ := exists_frame_change (W := fun a => i ⁻¹ᵁ K.U a)
    (V := fun a => i' ⁻¹ᵁ K'.U a) f₀ F.chart hVW hVW2 g h p φ
  -- Step 3: lift them to the thickening.
  have lift (a : K'.ι) : ∃ w : Γ(Y', K'.U a)ˣ, (i'.app (K'.U a)).hom ↑w = ↑(lam a) := by
    obtain ⟨w, hw⟩ := WeilModuliSmallLiftLineObstruction.affine_units_surjective i'
      ((pow_two _).trans hI') (K'.U a) (K'.isAffineOpen a) (lam a)
    exact ⟨w, congrArg Units.val hw⟩
  choose Λ hΛ using lift
  let cb : Scheme.Modules.UnitCocycle K'.U :=
    (Scheme.Modules.UnitCocycle.trivial K'.U).twist (fun a => (Λ a)⁻¹)
  -- Step 4: pulled-back lifted units.
  obtain ⟨E, hEdef⟩ : ∃ E : ∀ a b, Γ(Y', K'.U a ⊓ K'.U b)ˣ, ∀ a b,
      E a b = Units.map (f.appLE _ _ (hle a b)).hom.toMonoidHom (e.unit (F.chart a) (F.chart b)) :=
    ⟨_, fun _ _ => rfl⟩
  have appLE_comm : ∀ (ψ ψ' : X' ⟶ Y) (hψ : ψ = ψ') (A : Y.Opens) (B : X'.Opens)
      (h₁ : B ≤ ψ ⁻¹ᵁ A), ψ.appLE A B h₁ = ψ'.appLE A B (hψ ▸ h₁) := by
    rintro ψ _ rfl A B h₁
    rfl
  have hE (a b : K'.ι) : (i'.app (K'.U a ⊓ K'.U b)).hom ↑(E a b) =
      (f₀.appLE (i ⁻¹ᵁ K.U (F.chart a) ⊓ i ⁻¹ᵁ K.U (F.chart b))
        (i' ⁻¹ᵁ K'.U a ⊓ i' ⁻¹ᵁ K'.U b) (hVW2 a b)).hom (g.u (F.chart a) (F.chart b)) := by
    rw [hEdef]
    change (f.appLE _ _ (hle a b) ≫ i'.app (K'.U a ⊓ K'.U b)).hom
      ↑(e.unit (F.chart a) (F.chart b)) = _
    rw [Scheme.Hom.app_eq_appLE, Scheme.Hom.appLE_comp_appLE, appLE_comm _ _ comm,
      Scheme.Hom.comp_appLE]
    exact congrArg (fun x => (f₀.appLE (i ⁻¹ᵁ (K.U (F.chart a) ⊓ K.U (F.chart b)))
      (i' ⁻¹ᵁ (K'.U a ⊓ K'.U b)) (hVW2 a b)).hom x) (e.reduce (F.chart a) (F.chart b))
  -- Step 5: the ratio lifts reduce to the coboundary of the frame change.
  have redres {A B : Y'.Opens} (hBA : B ≤ A) (x : Γ(Y', A)) :
      (i'.app B).hom (rO hBA x) =
        rO (show i' ⁻¹ᵁ B ≤ i' ⁻¹ᵁ A from fun _ hx => hBA hx) ((i'.app A).hom x) :=
    ConcreteCategory.congr_hom (i'.naturality (homOfLE hBA).op) x
  have hred (a b : K'.ι) : (i'.app (K'.U a ⊓ K'.U b)).hom
      ↑(t.unit a b * (E a b * d.unit a b)⁻¹) = (cb.comap i').u a b := by
    have hA := (redres (inf_le_left : K'.U a ⊓ K'.U b ≤ K'.U a) ↑(Λ a)).trans
      (congrArg (rO _) (hΛ a))
    have hB := (redres (inf_le_right : K'.U a ⊓ K'.U b ≤ K'.U b) ↑(Λ b)).trans
      (congrArg (rO _) (hΛ b))
    have hQ : (i'.app (K'.U a ⊓ K'.U b)).hom ↑(E a b * d.unit a b) =
        (f₀.appLE (i ⁻¹ᵁ K.U (F.chart a) ⊓ i ⁻¹ᵁ K.U (F.chart b))
          (i' ⁻¹ᵁ K'.U a ⊓ i' ⁻¹ᵁ K'.U b) (hVW2 a b)).hom (g.u (F.chart a) (F.chart b)) *
          h.u a b := by
      rw [Units.val_mul, map_mul, hE, d.reduce]
      rfl
    have hAA' : (i'.app (K'.U a ⊓ K'.U b)).hom (rO (inf_le_left : K'.U a ⊓ K'.U b ≤ K'.U a)
        ↑(Λ a)) * (i'.app (K'.U a ⊓ K'.U b)).hom (rO (inf_le_left : K'.U a ⊓ K'.U b ≤ K'.U a)
        ↑(Λ a)⁻¹) = 1 := by
      rw [← map_mul, ← map_mul, Units.mul_inv, map_one, map_one]
    have hQQ' : (i'.app (K'.U a ⊓ K'.U b)).hom ↑(E a b * d.unit a b) *
        (i'.app (K'.U a ⊓ K'.U b)).hom ↑(E a b * d.unit a b)⁻¹ = 1 := by
      rw [← map_mul, Units.mul_inv, map_one]
    have hf : (i'.app (K'.U a ⊓ K'.U b)).hom ↑(t.unit a b) *
        (i'.app (K'.U a ⊓ K'.U b)).hom (rO (inf_le_left : K'.U a ⊓ K'.U b ≤ K'.U a) ↑(Λ a)) =
        (i'.app (K'.U a ⊓ K'.U b)).hom (rO (inf_le_right : K'.U a ⊓ K'.U b ≤ K'.U b) ↑(Λ b)) *
          (i'.app (K'.U a ⊓ K'.U b)).hom ↑(E a b * d.unit a b) := by
      rw [t.reduce, hA, hB, hQ]
      exact hlam a b
    have hratio := ratio_eq_of_frame_change _ _ _ _ _ _ hAA' hQQ' hf
    show _ = (i'.app (K'.U a ⊓ K'.U b)).hom
      (rO inf_le_left (↑((Λ a)⁻¹) : Γ(Y', K'.U a)) * 1 *
        rO inf_le_right (↑((Λ b)⁻¹)⁻¹ : Γ(Y', K'.U b)))
    rw [inv_inv, mul_one, Units.val_mul, map_mul, map_mul]
    exact hratio
  let T : LiftedTransitions i' K' (cb.comap i') :=
    ⟨fun a b => t.unit a b * (E a b * d.unit a b)⁻¹, hred⟩
  -- Step 6: the ratio lifts represent `zt - F ze - zd`.
  have pr (s : Fin 3 → K'.ι) (j k : Fin 3) : inter K'.U s ≤ K'.U (s j) ⊓ K'.U (s k) := by
    rw [inter_eq_iInf]
    exact le_inf (iInf_le _ j) (iInf_le _ k)
  have hDF (s : Fin 3 → K'.ι) :
      ((Stacks.CategoryTheory.CechComplex.π K'.U (idealPresheaf i') 2 s).hom
        (((idealCech i' K').iCycles 2).hom
          ((HomologicalComplex.cyclesMap F.cochain 2).hom ze))).val =
        unitDefect (Units.map (rO (pr s 0 1)).toMonoidHom (E (s 0) (s 1)))
          (Units.map (rO (pr s 1 2)).toMonoidHom (E (s 1) (s 2)))
          (Units.map (rO (pr s 0 2)).toMonoidHom (E (s 0) (s 2))) := by
    have hi : ((idealCech i' K').iCycles 2).hom
        ((HomologicalComplex.cyclesMap F.cochain 2).hom ze) =
        (F.cochain.f 2).hom (((idealCech i K).iCycles 2).hom ze) :=
      ConcreteCategory.congr_hom (HomologicalComplex.cyclesMap_i F.cochain 2) ze
    have he' := he (F.chart ∘ s)
    dsimp only at he'
    rw [hi, F.component_apply 2 s, he', unitDefect_map, hEdef, hEdef, hEdef]
    congr 1 <;> exact units_appLE_restrict f _ _ _ _ _
  have hT : T.RepresentsDefect
      (zt - (HomologicalComplex.cyclesMap F.cochain 2).hom ze - zd) := by
    intro s
    dsimp only [T]
    have hts := ht s
    have hds := hd s
    dsimp only at hts hds
    have hsub : ((Stacks.CategoryTheory.CechComplex.π K'.U (idealPresheaf i') 2 s).hom
        (((idealCech i' K').iCycles 2).hom
          (zt - (HomologicalComplex.cyclesMap F.cochain 2).hom ze - zd))).val =
        ((Stacks.CategoryTheory.CechComplex.π K'.U (idealPresheaf i') 2 s).hom
          (((idealCech i' K').iCycles 2).hom zt)).val -
        ((Stacks.CategoryTheory.CechComplex.π K'.U (idealPresheaf i') 2 s).hom
          (((idealCech i' K').iCycles 2).hom
            ((HomologicalComplex.cyclesMap F.cochain 2).hom ze))).val -
        ((Stacks.CategoryTheory.CechComplex.π K'.U (idealPresheaf i') 2 s).hom
          (((idealCech i' K').iCycles 2).hom zd)).val := by
      rw [map_sub, map_sub, map_sub, map_sub]
      rfl
    have mem (z : (idealCech i' K').cycles 2) :=
      ((Stacks.CategoryTheory.CechComplex.π K'.U (idealPresheaf i') 2 s).hom
        (((idealCech i' K').iCycles 2).hom z)).property
    have hxx := AbelianDeformLineProofs.kerSections_mul_eq_zero i' hI' _
      (mem ((HomologicalComplex.cyclesMap F.cochain 2).hom ze))
      (mem ((HomologicalComplex.cyclesMap F.cochain 2).hom ze))
    have hvv := AbelianDeformLineProofs.kerSections_mul_eq_zero i' hI' _ (mem zd) (mem zd)
    have hax := AbelianDeformLineProofs.kerSections_mul_eq_zero i' hI' _ (mem zt)
      (mem ((HomologicalComplex.cyclesMap F.cochain 2).hom ze))
    have hav := AbelianDeformLineProofs.kerSections_mul_eq_zero i' hI' _ (mem zt) (mem zd)
    have hxv := AbelianDeformLineProofs.kerSections_mul_eq_zero i' hI' _
      (mem ((HomologicalComplex.cyclesMap F.cochain 2).hom ze)) (mem zd)
    rw [hDF s] at hxx hax hxv
    rw [hts] at hax hav
    rw [hds] at hvv hav hxv
    simp only [map_mul, map_inv]
    rw [hsub, hts, hds, hDF s]
    exact (unitDefect_div_mul _ _ _ _ _ _ _ _ _ hxx hvv hax hav hxv).symm
  -- Step 7: compare classes.
  have h0 := AbelianDeformLineProofs.homologyπ_eq_zero_of_comap_eq hI' T hT cb rfl
  have hF : F.onH 2 (((idealCech i K).homologyπ 2).hom ze) =
      ((idealCech i' K').homologyπ 2).hom ((HomologicalComplex.cyclesMap F.cochain 2).hom ze) :=
    ConcreteCategory.congr_hom (HomologicalComplex.homologyπ_naturality F.cochain 2) ze
  rw [map_sub, map_sub, sub_sub, sub_eq_zero] at h0
  rw [hF]
  exact h0

#print axioms tensorSections_transition
#print axioms pullback_glueFrame_transition
#print axioms line_lift_obstruction_pullback_tensor_aux

end HodgeLean.Foundations.Library.Families.AbelianDeformLine
