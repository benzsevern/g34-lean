module

public import HodgeLean.Foundations.Program.G34Native.SupplierChartData
public import HodgeLean.Foundations.Program.SupplierChartDefs
public import HodgeLean.Foundations.Program.SchoenTowerI1aCategoricalOrbits
public import HodgeLean.Foundations.Program.SupplierTower.SchoenSumZeroAction
public import HodgeLean.Foundations.Program.SupplierTower.SchoenSumZeroActionFinite
public import HodgeLean.Foundations.Program.SupplierTower.SchoenTowerN1aProofs
public import HodgeLean.Foundations.Program.SupplierTower.SchoenTowerN1bProofs

/-! # Supplier-chart retype of `s2v_l1b_sum_zero_point_orbits` and `s2v_n2a_functionField_iso`
Group-generic copies, over `S : SupplierChartData G`, of `s2v_l1b_sum_zero_point_orbits`
(`HodgeLean.Foundations.Program.SchoenTowerL1bKummerSumZeroOrbits`) and `s2v_n2a_functionField_iso`
(`HodgeLean.Foundations.Program.SchoenTowerN2a`, body `s2v_n2a_functionField_iso_aux` in
`SchoenTowerN2aProofs`, with its helper `n2a_germ_transport`), which are stated over `g32p_Supplier`.
The proofs are the originals with the supplier retyped; the originals are
unchanged and are not imported.
-/

@[expose] public section

noncomputable section
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 400000
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open HodgeLean.Adapters
open scoped BigOperators Manifold ContDiff OnePoint
namespace HodgeLean.Foundations.Program.SupplierTower

open HodgeLean.Foundations.Program

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- The retained sum-zero categorical quotient has its specified complex point orbits.
Source: Schoen (1988), §1, p. 5, the quotient of the power of the curve by the sum-zero action. -/
theorem s2v_l1b_sum_zero_point_orbits
    {G : Type} [Group G] [Finite G] (S : SupplierChartData G) (Y W : Over (Spec ↧ℂ))
    (a : (S.H ⧸ S.χ.ker) → (Y ⟶ Y))
    (e : (S.H ⧸ S.χ.ker) ≃* Multiplicative (ZMod S.m))
    (ha1 : a 1 = 𝟙 Y) (hamul : ∀ u v, a (u * v) = a v ≫ a u)
    (n : ℕ) [IsProjective (g3_power Y n).hom]
    (q : g3_power Y n ⟶ W)
    (hinv : ∀ (v : Fin n → ZMod S.m) (τ : Equiv.Perm (Fin n)),
      ∑ j, v j = 0 → supplierChart_s2_action S Y a e n v τ ≫ q = q)
    (hcat : ∀ (T : Over (Spec ↧ℂ)) (f : g3_power Y n ⟶ T),
      (∀ (v : Fin n → ZMod S.m) (τ : Equiv.Perm (Fin n)),
        ∑ j, v j = 0 → supplierChart_s2_action S Y a e n v τ ≫ f = f) →
      ∃! u : W ⟶ T, q ≫ u = f) :
    ∀ x y : ComplexPoint (g3_power Y n),
      Point.map q x = Point.map q y ↔
        ∃ (v : Fin n → ZMod S.m) (τ : Equiv.Perm (Fin n)),
          (∑ j, v j = 0) ∧ Point.map (supplierChart_s2_action S Y a e n v τ) x = y := by
  let G := s2_sumZeroActionGroup S Y a e ha1 hamul n
  letI : Finite G := s2_sumZeroActionGroup_finite S Y a e ha1 hamul n
  let A : G → (g3_power Y n ⟶ g3_power Y n) := fun g => g.val.asIso.hom
  have hAinv : ∀ g, A g ≫ q = q := by
    intro g
    obtain ⟨v, τ, hv, hg⟩ := g.property
    change g.val.asIso.hom ≫ q = q
    rw [hg]
    exact hinv v τ hv
  have hAcat : ∀ (T : Over (Spec ↧ℂ)) (f : g3_power Y n ⟶ T),
      (∀ g, A g ≫ f = f) → ∃! u : W ⟶ T, q ≫ u = f := by
    intro T f hf
    apply hcat T f
    intro v τ hv
    exact hf ⟨Aut.of (s2_coordinateActionIso S Y a e ha1 hamul n v τ), v, τ, hv, rfl⟩
  intro x y
  constructor
  · intro hxy
    obtain ⟨g, hgxy⟩ := (s2v_i1ahi_projective_categorical_orbits
      (g3_power Y n) W G A rfl (fun _ _ => rfl) q hAinv hAcat x y).mp hxy
    obtain ⟨v, τ, hv, hg⟩ := g.property
    refine ⟨v, τ, hv, ?_⟩
    change Point.map g.val.asIso.hom x = y at hgxy
    rwa [hg] at hgxy
  · rintro ⟨v, τ, hv, hxy⟩
    rw [← hxy]
    change x ≫ q = (x ≫ supplierChart_s2_action S Y a e n v τ) ≫ q
    rw [Category.assoc, hinv v τ hv]

/-- Germs along an equality of points, transported by `eqToHom` on stalks.
Source: Mathlib, TopCat.Presheaf.germ and eqToHom (copy of the N2a helper). -/
theorem n2a_germ_transport {X : Scheme} (U : X.Opens) (x y : X)
    (h : x = y) (hy : y ∈ U) :
    X.presheaf.germ U y hy ≫ eqToHom (congrArg X.presheaf.stalk h.symm) =
      X.presheaf.germ U x (h.symm ▸ hy) := by
  cases h
  exact Category.comp_id _

set_option backward.isDefEq.respectTransparency false in
/-- The retained blowup induces the generic stalk isomorphism with its actual coefficient square.
Source: Hartshorne, Algebraic Geometry, II.3; Mathlib, genericPoint_eq_of_isOpenImmersion and Scheme.Hom.stalkMap. -/
theorem s2v_n2a_functionField_iso
    {G : Type} [Group G] [Finite G] (S : SupplierChartData G) (Y Z W₀ B₀ : Over (Spec ↧ℂ))
    [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    [IsIntegral Z.left] [Smooth Z.hom] [IsProjective Z.hom]
    [IsIntegral W₀.left] [IsProjective W₀.hom]
    [IsIntegral B₀.left] [Smooth B₀.hom] [IsProjective B₀.hom]
    (hdimY : TopologicalSpace.dim Y.left = 1)
    (hdimZ : TopologicalSpace.dim Z.left = 1)
    (a : (S.H ⧸ S.χ.ker) → (Y ⟶ Y))
    (e : (S.H ⧸ S.χ.ker) ≃* Multiplicative (ZMod S.m))
    (ha1 : a 1 = 𝟙 Y) (hamul : ∀ u v, a (u * v) = a v ≫ a u)
    (hinj : Function.Injective a)
    (p₀ : Y ⟶ Z) [IsFinite p₀.left]
    (hp₀ : ∀ u, a u ≫ p₀ = p₀)
    (hpsurj : Function.Surjective (Point.map p₀))
    (hporbit : ∀ x y : ComplexPoint Y, Point.map p₀ x = Point.map p₀ y ↔
      ∃ u, Point.map (a u) x = y)
    (C : Type) [TopologicalSpace C] [MulAction G C]
    [ChartedSpace ℂ (rsq_Quot S.χ.ker C)]
    [IsManifold 𝓘(ℂ, ℂ) ω (rsq_Quot S.χ.ker C)]
    (eY : rsq_Quot S.χ.ker C ≃ₜ ComplexPoint Y)
    (hpointAction : ∀ u y, Point.map (a u) (eY y) = eY (u • y))
    (r : ℕ) (σ : Fin (2 * r) ≃ Fin (supplier_chart_exponents S).length)
    (y : Fin (supplier_chart_exponents S).length → rsq_Quot S.χ.ker C)
    (rot : Fin (supplier_chart_exponents S).length → S.H ⧸ S.χ.ker)
    (hrot : ∀ t, b4_IsRotGen ℂ (y t) (rot t) ∧
      e (rot t) = Multiplicative.ofAdd ((supplier_chart_exponents S)[t] : ZMod S.m))
    (hy : Function.Injective (fun t => Point.map p₀ (eY (y t))))
    (hbranch : ∀ z : rsq_Quot S.χ.ker C,
      MulAction.stabilizer (S.H ⧸ S.χ.ker) z ≠ ⊥ ↔
        ∃ t, Point.map p₀ (eY z) = Point.map p₀ (eY (y t)))
    (hexp : ∀ t : Fin (supplier_chart_exponents S).length, 0 < (supplier_chart_exponents S)[t] ∧ (supplier_chart_exponents S)[t] < S.m)
    (hpair : ∀ i : Fin r,
      (supplier_chart_exponents S)[σ ⟨2 * i.val, by omega⟩] +
      (supplier_chart_exponents S)[σ ⟨2 * i.val + 1, by omega⟩] = S.m)
    (h : ℕ) (hh : 0 < h + 1)
    (q₀ : g3_power Y (h + 1) ⟶ W₀) [IsFinite q₀.left]
    (hqsurj : Function.Surjective (Point.map q₀))
    (hqinv : ∀ (v : Fin (h + 1) → ZMod S.m) (τ : Equiv.Perm (Fin (h + 1))),
      ∑ t, v t = 0 → supplierChart_s2_action S Y a e (h + 1) v τ ≫ q₀ = q₀)
    (hq : ∀ (T : Over (Spec ↧ℂ)) (f : g3_power Y (h + 1) ⟶ T),
      (∀ (v : Fin (h + 1) → ZMod S.m) (τ : Equiv.Perm (Fin (h + 1))),
        ∑ t, v t = 0 → supplierChart_s2_action S Y a e (h + 1) v τ ≫ f = f) →
      ∃! u : W₀ ⟶ T, q₀ ≫ u = f)
    (γ : g3_power Z (h + 1) ⟶ B₀) [IsFinite γ.left]
    (hγsurj : Function.Surjective (Point.map γ))
    (hγinv : ∀ τ, s2_permute Z (h + 1) τ ≫ γ = γ)
    (hγ : ∀ (T : Over (Spec ↧ℂ)) (f : g3_power Z (h + 1) ⟶ T),
      (∀ τ, s2_permute Z (h + 1) τ ≫ f = f) →
      ∃! u : B₀ ⟶ T, γ ≫ u = f)
    (β₀ : W₀ ⟶ B₀) [IsFinite β₀.left]
    (hβ₀ : q₀ ≫ β₀ = s2_powerMap p₀ (h + 1) ≫ γ)
    (d₀ : W₀ ⟶ W₀) (hd₀ : d₀ ≫ β₀ = β₀)
    (hgenerator : q₀ ≫ d₀ =
      supplierChart_s2_action S Y a e (h + 1) (supplierChart_s2_delta S (h + 1) hh 1) 1 ≫ q₀)
    (B : Fin (r + 1) → Over (Spec ↧ℂ))
    [∀ i, IsIntegral (B i).left] [∀ i, Smooth (B i).hom]
    [∀ i, IsProjective (B i).hom]
    (e₀ : B 0 ≅ B₀) (b : ∀ i : Fin r, B i.succ ⟶ B i.castSucc)
    (D : ∀ i, Fin (2 * r) → (B i).left.IdealSheafData)
    (hD₀ : ∀ t, D 0 t =
      (s2c_branchIdeal Z B₀ h γ (Point.map p₀ (eY (y (σ t))))).comap e₀.hom.left)
    (htransform : ∀ (i : Fin r) t, D i.succ t = s2c_strictTransform (b i).left
      (D i.castSucc t) (D i.castSucc ⟨2 * i.val, by omega⟩ ⊔
        D i.castSucc ⟨2 * i.val + 1, by omega⟩))
    (hcartier : ∀ (i : Fin r) (x : (B i.succ).left),
      let I := D i.castSucc ⟨2 * i.val, by omega⟩ ⊔
        D i.castSucc ⟨2 * i.val + 1, by omega⟩
      ∃ U : (B i.succ).left.affineOpens, x ∈ U.1 ∧
        Nonempty (((I.comap (b i).left).ideal U) ≃ₗ[Γ((B i.succ).left, U)]
          Γ((B i.succ).left, U)))
    (hblowup : ∀ (i : Fin r) (T : Over (Spec ↧ℂ)) (f : T ⟶ B i.castSucc),
      let I := D i.castSucc ⟨2 * i.val, by omega⟩ ⊔
        D i.castSucc ⟨2 * i.val + 1, by omega⟩
      (∀ x : T.left, ∃ U : T.left.affineOpens, x ∈ U.1 ∧
        Nonempty (((I.comap f.left).ideal U) ≃ₗ[Γ(T.left, U)] Γ(T.left, U))) →
      ∃! u : T ⟶ B i.succ, u ≫ b i = f)
    (η : ∀ i, Spec W₀.left.functionField ⟶ (B i).left)
    [∀ i, QuasiCompact (η i)] [∀ i, QuasiSeparated (η i)]
    (hη₀ : η 0 ≫ e₀.hom.left = W₀.left.fromSpecStalk (genericPoint W₀.left) ≫ β₀.left)
    (hη : ∀ i : Fin r, η i.succ ≫ (b i).left = η i.castSucc)
    (eW : s2b_normalizationOver (B 0) (η 0) ≅ W₀)
    (heW : eW.hom ≫ β₀ = s2b_normalizationMap (B 0) (η 0) ≫ e₀.hom)
    (hgeneric : (η 0).toNormalization ≫ eW.hom.left =
      W₀.left.fromSpecStalk (genericPoint W₀.left))
    (w : ∀ i : Fin r, s2b_normalizationOver (B i.succ) (η i.succ) ⟶
      s2b_normalizationOver (B i.castSucc) (η i.castSucc))
    (hw : ∀ i : Fin r, (η i.succ).toNormalization ≫ (w i).left =
      (η i.castSucc).toNormalization)
    (d : ∀ i, s2b_normalizationOver (B i) (η i) ⟶ s2b_normalizationOver (B i) (η i))
    (hd : ∀ i, d i ≫ s2b_normalizationMap (B i) (η i) = s2b_normalizationMap (B i) (η i))
    (hdinit : d 0 ≫ eW.hom = eW.hom ≫ d₀)
    (hdw : ∀ i : Fin r, d i.succ ≫ w i = w i ≫ d i.castSucc)
    (horder : ∀ i, (End.of (d i)) ^ S.m = 1)
    (i : Fin r) :
    ∃ hg : (b i).left (genericPoint (B i.succ).left) = genericPoint (B i.castSucc).left,
      ∃ φ : (B i.castSucc).left.functionField ≅ (B i.succ).left.functionField,
        φ.hom = eqToHom (congrArg (B i.castSucc).left.presheaf.stalk hg.symm) ≫
          (b i).left.stalkMap (genericPoint (B i.succ).left) ∧
        ∀ (U : (B i.castSucc).left.Opens)
          (hx : genericPoint (B i.castSucc).left ∈ U),
          (B i.castSucc).left.presheaf.germ U _ hx ≫ φ.hom =
            (b i).left.app U ≫
              (B i.succ).left.presheaf.germ ((b i).left ⁻¹ᵁ U) _
                (by change (b i).left (genericPoint (B i.succ).left) ∈ U; rw [hg]; exact hx) := by
  obtain ⟨eOff, hOff, hInv⟩ :=
    s2v_n1a_blowup_complement_iso S Y Z W₀ B₀ hdimY hdimZ a e ha1 hamul hinj p₀ hp₀ hpsurj hporbit C eY hpointAction r σ y rot hrot hy hbranch hexp hpair h hh q₀ hqsurj hqinv hq γ hγsurj hγinv hγ β₀ hβ₀ d₀ hd₀ hgenerator B e₀ b D hD₀ htransform hcartier hblowup η hη₀ hη eW heW hgeneric w hw d hd hdinit hdw horder i
  obtain ⟨hU, _, hV, _⟩ :=
    s2v_n1b_centre_complements S Y Z W₀ B₀ hdimY hdimZ a e ha1 hamul hinj p₀ hp₀ hpsurj hporbit C eY hpointAction r σ y rot hrot hy hbranch hexp hpair h hh q₀ hqsurj hqinv hq γ hγsurj hγinv hγ β₀ hβ₀ d₀ hd₀ hgenerator B e₀ b D hD₀ htransform hcartier hblowup η hη₀ hη eW heW hgeneric w hw d hd hdinit hdw horder i
  let I := D i.castSucc ⟨2 * i.val, by omega⟩ ⊔
    D i.castSucc ⟨2 * i.val + 1, by omega⟩
  let U : (B i.castSucc).left.Opens := ⟨(I.support : Set _)ᶜ, I.support.isClosed.isOpen_compl⟩
  let V := (b i).left ⁻¹ᵁ U
  letI : Nonempty U := ⟨⟨_, hU⟩⟩
  letI : Nonempty V := ⟨⟨_, hV⟩⟩
  have hp : V.ι (eOff.inv (genericPoint U.toScheme)) =
      genericPoint (B i.succ).left := by
    rw [genericPoint_eq_of_isOpenImmersion eOff.inv]
    exact genericPoint_eq_of_isOpenImmersion V.ι
  have hg : (b i).left (genericPoint (B i.succ).left) =
      genericPoint (B i.castSucc).left := by
    rw [← hp]
    change (eOff.inv ≫ V.ι ≫ (b i).left) (genericPoint U.toScheme) = _
    rw [hInv]
    exact genericPoint_eq_of_isOpenImmersion U.ι
  have hi : IsIso ((b i).left.stalkMap (genericPoint (B i.succ).left)) := by
    have heq : IsIso ((eOff.inv ≫ V.ι ≫ (b i).left).stalkMap
        (genericPoint U.toScheme)) := by
      rw [hInv]
      infer_instance
    rw [Scheme.Hom.stalkMap_comp, Scheme.Hom.stalkMap_comp,
      Category.assoc] at heq
    letI := heq
    haveI := IsIso.of_isIso_comp_right
      ((b i).left.stalkMap (V.ι (eOff.inv (genericPoint U.toScheme))))
      (V.ι.stalkMap (eOff.inv (genericPoint U.toScheme)) ≫
        eOff.inv.stalkMap (genericPoint U.toScheme))
    exact (congrArg (fun x => IsIso ((b i).left.stalkMap x)) hp).mp this
  let f := eqToHom (congrArg (B i.castSucc).left.presheaf.stalk hg.symm) ≫
    (b i).left.stalkMap (genericPoint (B i.succ).left)
  letI := hi
  refine ⟨hg, asIso f, rfl, ?_⟩
  intro A hx
  change _ ≫ (eqToHom (congrArg (B i.castSucc).left.presheaf.stalk hg.symm) ≫
    (b i).left.stalkMap (genericPoint (B i.succ).left)) = _
  rw [← Category.assoc, n2a_germ_transport _ _ _ hg]
  exact (b i).left.germ_stalkMap A _ _

end HodgeLean.Foundations.Program.SupplierTower
