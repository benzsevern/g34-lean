module

public import HodgeLean.Foundations.Program.SchoenTowerL1bCorrectionSupport
public import HodgeLean.Foundations.Program.SchoenTowerL1bKvalSpread
public import HodgeLean.Foundations.Program.SchoenTowerL1bNonzeroBranches
public import HodgeLean.Foundations.Program.SchoenTowerL1bEarlierDominance
public import HodgeLean.Foundations.Program.SchoenTowerL1bKummerInitial
public import HodgeLean.Foundations.Program.SchoenTowerL1bKvalRepresentation
public import HodgeLean.Foundations.Program.SchoenTowerL1bTowerGenerators
public import HodgeLean.Foundations.Program.SchoenTowerL1bEarlierMaps
public import HodgeLean.Foundations.Program.SchoenTowerL1bBranchEquations
public import HodgeLean.Foundations.Program.SchoenTowerL1bKvalFactorial
public import HodgeLean.Foundations.Program.SchoenTowerL1bKvalRotationResidue
public import HodgeLean.Foundations.Program.SchoenTowerL1bKvalMaps
public import HodgeLean.Foundations.Program.SchoenTowerInertiaSuppliers
public import HodgeLean.Foundations.Program.SchoenTowerGeometryDefs
public import HodgeLean.Foundations.Program.SchoenTowerL1bKummerRoots
public import HodgeLean.Foundations.Program.SchoenTowerL1bKummerCancellation
public import HodgeLean.Foundations.Program.SchoenTowerL1bKummerRescaling
public import HodgeLean.Foundations.Program.SchoenTowerL1bKummerBranchRestriction
public import HodgeLean.Foundations.Program.G32SupplierDefs
public import HodgeLean.Foundations.Program.G32AssemblyInterfaces

@[expose] public section

noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option linter.unusedVariables false
set_option maxHeartbeats 100000
set_option synthInstance.maxHeartbeats 10000
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open HodgeLean.Adapters
open scoped BigOperators Manifold ContDiff OnePoint
namespace HodgeLean.Foundations.Program

/-- Rotation residues for the actual original branch equations in the factorial local ring.
Source: Schoen (1988), Lemmas 2.2 and 2.5, printed pp. 13 and 15. -/
theorem s2v_l1b_kval_branch_orders_aux
    (S : g32p_Supplier) (Y Z W₀ B₀ : Over (Spec ↧ℂ))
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
    (C : Type) [TopologicalSpace C] [MulAction g32p_G C]
    [ChartedSpace ℂ (rsq_Quot S.χ.ker C)]
    [IsManifold 𝓘(ℂ, ℂ) ω (rsq_Quot S.χ.ker C)]
    (eY : rsq_Quot S.χ.ker C ≃ₜ ComplexPoint Y)
    (hpointAction : ∀ u y, Point.map (a u) (eY y) = eY (u • y))
    (r : ℕ) (σ : Fin (2 * r) ≃ Fin (g32p_exponents S).length)
    (y : Fin (g32p_exponents S).length → rsq_Quot S.χ.ker C)
    (rot : Fin (g32p_exponents S).length → S.H ⧸ S.χ.ker)
    (hrot : ∀ t, b4_IsRotGen ℂ (y t) (rot t) ∧
      e (rot t) = Multiplicative.ofAdd ((g32p_exponents S).get (t) : ZMod S.m))
    (hy : Function.Injective (fun t => Point.map p₀ (eY (y t))))
    (hbranch : ∀ z : rsq_Quot S.χ.ker C,
      MulAction.stabilizer (S.H ⧸ S.χ.ker) z ≠ ⊥ ↔
        ∃ t, Point.map p₀ (eY z) = Point.map p₀ (eY (y t)))
    (hexp : ∀ t : Fin (g32p_exponents S).length, 0 < (g32p_exponents S).get (t) ∧ (g32p_exponents S).get (t) < S.m)
    (hpair : ∀ i : Fin r,
      (g32p_exponents S).get (σ ⟨2 * i.val, by omega⟩) +
      (g32p_exponents S).get (σ ⟨2 * i.val + 1, by omega⟩) = S.m)
    (h : ℕ) (hh : 0 < h + 1)
    (q₀ : g3_power Y (h + 1) ⟶ W₀) [IsFinite q₀.left]
    (hqsurj : Function.Surjective (Point.map q₀))
    (hqinv : ∀ (v : Fin (h + 1) → ZMod S.m) (τ : Equiv.Perm (Fin (h + 1))),
      ∑ t, v t = 0 → s2_action S Y a e (h + 1) v τ ≫ q₀ = q₀)
    (hq : ∀ (T : Over (Spec ↧ℂ)) (f : g3_power Y (h + 1) ⟶ T),
      (∀ (v : Fin (h + 1) → ZMod S.m) (τ : Equiv.Perm (Fin (h + 1))),
        ∑ t, v t = 0 → s2_action S Y a e (h + 1) v τ ≫ f = f) →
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
      s2_action S Y a e (h + 1) (s2_delta S (h + 1) hh 1) 1 ≫ q₀)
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
    (i : Fin r)
    (x : ComplexPoint (B i.castSucc))
    (hx₁ : x.left (IsLocalRing.closedPoint ℂ) ∈
      (D i.castSucc ⟨2 * i.val, by omega⟩).support)
    (hx₂ : x.left (IsLocalRing.closedPoint ℂ) ∈
      (D i.castSucc ⟨2 * i.val + 1, by omega⟩).support)
    (havoid : ∀ t : Fin (2 * r), t.val ≠ 2 * i.val → t.val ≠ 2 * i.val + 1 →
      x.left (IsLocalRing.closedPoint ℂ) ∉ (D i.castSucc t).support)
    (κ : (B i.castSucc).left.functionField ⟶ W₀.left.functionField)
    (hκ : Spec.map κ ≫ (B i.castSucc).left.fromSpecStalk
        (genericPoint (B i.castSucc).left) = η i.castSucc)
    (hfield : letI := κ.hom.toAlgebra
       Module.Finite (B i.castSucc).left.functionField W₀.left.functionField ∧
       IsGalois (B i.castSucc).left.functionField W₀.left.functionField ∧
       IsCyclic (W₀.left.functionField ≃ₐ[(B i.castSucc).left.functionField]
         W₀.left.functionField) ∧
       Module.finrank (B i.castSucc).left.functionField W₀.left.functionField = S.m)
    (R : Type) [CommRing R]
    (eR : R ≃+* (B i.castSucc).left.presheaf.stalk (x.left (IsLocalRing.closedPoint ℂ))) :

    ∃ (V : (B i.castSucc).left.affineOpens)
      (hxV : x.left (IsLocalRing.closedPoint ℂ) ∈ V.1)
      (cV : ∀ j : Fin (i.val + 1), B i.castSucc ⟶ B ⟨j.val, by omega⟩)
      (gV : Fin (2 * r) → Γ((B i.castSucc).left, V)),
      cV (Fin.last i.val) = 𝟙 (B i.castSucc) ∧
      (∀ j : Fin i.val, cV j.succ ≫ b ⟨j.val, by omega⟩ = cV j.castSucc) ∧
      (∀ j, ((s2c_branchIdeal Z B₀ h γ (Point.map p₀ (eY (y (σ j))))).comap
        (cV 0 ≫ e₀.hom).left).ideal V = Ideal.span {gV j}) ∧
      ∃ (ρ : R →+* W₀.left.functionField) (f : Fin (2 * r) → R)
        (n : Fin (2 * r) → ℕ),
      ρ = (s2v_l1b_kval_stalkMap (K := W₀.left.functionField) (B i.castSucc).left
        (x.left (IsLocalRing.closedPoint ℂ)) κ).comp eR.toRingHom ∧
      (∀ j, f j = eR.symm (((B i.castSucc).left.presheaf.germ V.1
        (x.left (IsLocalRing.closedPoint ℂ)) hxV).hom (gV j))) ∧
      (∀ j, n j = (g32p_exponents S).get (σ j)) ∧
      IsDomain R ∧ UniqueFactorizationMonoid R ∧
      ∃ (t : W₀.left.functionField) (a₁ b₁ : R),
        a₁ ≠ 0 ∧ b₁ ≠ 0 ∧ (∀ j, f j ≠ 0) ∧ t ≠ 0 ∧
        Subfield.closure (Set.range ρ ∪ {t}) = ⊤ ∧
        t ^ S.m = ρ a₁ / ρ b₁ ∧
        ∀ p : R, _root_.Prime (M := R) p →
          Int.ModEq (S.m : ℤ) ((emultiplicity (α := R) p a₁).toNat : ℤ)
            (((emultiplicity (α := R) p b₁).toNat : ℤ) +
              ∑ j : Fin (2 * r), (n j : ℤ) * ((emultiplicity (α := R) p (f j)).toNat : ℤ)) := by
  obtain ⟨U, hnU, z, hxU, hEtU, hz₀, hz₁⟩ :=
    s2v_l1b_tower_branch_generators S Y Z W₀ B₀ hdimY hdimZ a e ha1 hamul hinj p₀ hp₀ hpsurj hporbit C eY hpointAction r σ y rot hrot hy hbranch hexp hpair h hh q₀ hqsurj hqinv hq γ hγsurj hγinv hγ β₀ hβ₀ d₀ hd₀ hgenerator B e₀ b D hD₀ htransform hcartier hblowup η hη₀ hη eW heW hgeneric w hw d hd hdinit hdw horder i x hx₁ hx₂ havoid
  obtain ⟨cV, hcV, hbV⟩ := s2v_l1b_selected_earlier_maps B b i
  haveI : IsDominant (η 0) := s2v_l1b_initial_generic_dominant
    p₀ hpsurj (h + 1) q₀ γ hγsurj β₀ hβ₀ e₀ (η 0) hη₀
  haveI : IsDominant (cV 0).left := s2v_l1b_selected_earlier_maps_dominant
    B b i cV hcV hbV _ η hη
  haveI : IsDominant (cV 0 ≫ e₀.hom).left :=
    inferInstanceAs (IsDominant ((cV 0).left ≫ e₀.hom.left))
  obtain ⟨V, hxV, hVU, gV, hgVne⟩ :=
    s2v_l1b_original_branches_nonzero_simultaneous_equations Z B₀ (B i.castSucc)
      hdimZ h γ hγsurj hγinv hγ (fun j => Point.map p₀ (eY (y (σ j))))
      (cV 0 ≫ e₀.hom) x U.1 hxU
  have hgV := fun j => (hgVne j).1
  have hfne := fun j => s2v_l1b_kval_represented_germ_ne_zero
    (B i.castSucc).left (x.left (IsLocalRing.closedPoint ℂ)) V.1 hxV R eR
    (gV j) (hgVne j).2
  obtain ⟨hdom, hufd⟩ := s2v_l1b_kval_represented_stalk_factorial
    (B i.castSucc) (x.left (IsLocalRing.closedPoint ℂ)) R eR
  letI := hdom
  letI := hufd
  obtain ⟨t, a₁, b₁, ha₁, hb₁, ht, hgen, hpow, hv⟩ :=
    s2v_l1b_kval_rotation_residue S Y Z W₀ B₀ hdimY hdimZ a e ha1 hamul hinj p₀ hp₀ hpsurj hporbit C eY hpointAction r σ y rot hrot hy hbranch hexp hpair h hh q₀ hqsurj hqinv hq γ hγsurj hγinv hγ β₀ hβ₀ d₀ hd₀ hgenerator B e₀ b D hD₀ htransform hcartier hblowup η hη₀ hη eW heW hgeneric w hw d hd hdinit hdw horder i x hx₁ hx₂ havoid κ hκ hfield R eR
      V hxV cV gV hcV hbV hgV hfne
  refine ⟨V, hxV, cV, gV, hcV, hbV, hgV, _, _,
    (fun j => (g32p_exponents S).get (σ j)), rfl, (fun _ => rfl),
    (fun _ => rfl), hdom, hufd, t, a₁, b₁, ha₁, hb₁, hfne, ht, hgen, hpow, hv⟩


/-- Prime-order residues give rational corrections and retain every base-fixed symmetry scalar.
Source: unique factorization; Schoen (1988), Lemma 2.5, printed p. 15. -/
theorem s2v_l1b_kval_correction_factors_aux
    {R K : Type*} [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R] [Field K]
    (ρ : R →+* K) (hρ : Function.Injective ρ)
    {J : Type*} [Fintype J] (g : J → R) (n : J → ℕ)
    (a b : R) (m : ℕ) (hm : 0 < m)
    (ha : a ≠ 0) (hb : b ≠ 0) (hg : ∀ j, g j ≠ 0)
    (t : K) (hne : t ≠ 0)
    (hgen : Subfield.closure (Set.range ρ ∪ {t}) = ⊤)
    (ht : t ^ m = ρ a / ρ b)
    (hv : ∀ p : R, _root_.Prime (M := R) p →
      Int.ModEq (m : ℤ) ((emultiplicity (α := R) p a).toNat : ℤ)
        (((emultiplicity (α := R) p b).toNat : ℤ) +
          ∑ j, (n j : ℤ) * ((emultiplicity (α := R) p (g j)).toNat : ℤ))) :
    ∃ (c d : R) (ε : Rˣ), c ≠ 0 ∧ d ≠ 0 ∧
      (∀ p : R, _root_.Prime (M := R) p →
        emultiplicity (α := R) p a + (m : ℕ∞) * emultiplicity (α := R) p d =
          emultiplicity (α := R) p b + (m : ℕ∞) * emultiplicity (α := R) p c +
            ∑ j, (n j : ℕ∞) * emultiplicity (α := R) p (g j)) ∧
      t * ρ d / ρ c ≠ 0 ∧
      Subfield.closure (Set.range ρ ∪ {t * ρ d / ρ c}) = ⊤ ∧
      (t * ρ d / ρ c) ^ m = ρ (ε : R) * ∏ j, ρ (g j) ^ n j ∧
      ∀ (φ : K →+* K) (ξ : K), (∀ f, φ (ρ f) = ρ f) → φ t = ξ * t →
        φ (t * ρ d / ρ c) = ξ * (t * ρ d / ρ c) := by
  obtain ⟨c, d, hc, hd, horders⟩ :=
    s2v_l1b_construct_corrections g n a b m ha hb hg hv
  have hmap (x : R) (hx : x ≠ 0) : ρ x ≠ 0 := by
    intro h
    exact hx (hρ (h.trans (map_zero ρ).symm))
  obtain ⟨ε, hnonzero, hfield, heq⟩ :=
    s2v_l1b_branch_equation_after_rescaling ρ g n a b c d m ha hb hc hd hg
      (hmap b hb) (hmap c hc) (hmap d hd) horders t hne hgen ht
  refine ⟨c, d, ε, hc, hd, horders, hnonzero, hfield, heq, ?_⟩
  intro φ ξ hfix heigen
  exact s2v_l1b_rational_rescale_eigenvalue ρ φ hfix t ξ heigen c d

/-- A weighted equation in the actual stalk extends to affine neighborhoods with arbitrary generators.
Source: locality of regular sections and units; Schoen (1988), Lemma 2.5, printed p. 15. -/
theorem s2v_l1b_kval_spread_aux
    (S : g32p_Supplier) (Y Z W₀ B₀ : Over (Spec ↧ℂ))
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
    (C : Type) [TopologicalSpace C] [MulAction g32p_G C]
    [ChartedSpace ℂ (rsq_Quot S.χ.ker C)]
    [IsManifold 𝓘(ℂ, ℂ) ω (rsq_Quot S.χ.ker C)]
    (eY : rsq_Quot S.χ.ker C ≃ₜ ComplexPoint Y)
    (hpointAction : ∀ u y, Point.map (a u) (eY y) = eY (u • y))
    (r : ℕ) (σ : Fin (2 * r) ≃ Fin (g32p_exponents S).length)
    (y : Fin (g32p_exponents S).length → rsq_Quot S.χ.ker C)
    (rot : Fin (g32p_exponents S).length → S.H ⧸ S.χ.ker)
    (hrot : ∀ t, b4_IsRotGen ℂ (y t) (rot t) ∧
      e (rot t) = Multiplicative.ofAdd ((g32p_exponents S).get (t) : ZMod S.m))
    (hy : Function.Injective (fun t => Point.map p₀ (eY (y t))))
    (hbranch : ∀ z : rsq_Quot S.χ.ker C,
      MulAction.stabilizer (S.H ⧸ S.χ.ker) z ≠ ⊥ ↔
        ∃ t, Point.map p₀ (eY z) = Point.map p₀ (eY (y t)))
    (hexp : ∀ t : Fin (g32p_exponents S).length, 0 < (g32p_exponents S).get (t) ∧ (g32p_exponents S).get (t) < S.m)
    (hpair : ∀ i : Fin r,
      (g32p_exponents S).get (σ ⟨2 * i.val, by omega⟩) +
      (g32p_exponents S).get (σ ⟨2 * i.val + 1, by omega⟩) = S.m)
    (h : ℕ) (hh : 0 < h + 1)
    (q₀ : g3_power Y (h + 1) ⟶ W₀) [IsFinite q₀.left]
    (hqsurj : Function.Surjective (Point.map q₀))
    (hqinv : ∀ (v : Fin (h + 1) → ZMod S.m) (τ : Equiv.Perm (Fin (h + 1))),
      ∑ t, v t = 0 → s2_action S Y a e (h + 1) v τ ≫ q₀ = q₀)
    (hq : ∀ (T : Over (Spec ↧ℂ)) (f : g3_power Y (h + 1) ⟶ T),
      (∀ (v : Fin (h + 1) → ZMod S.m) (τ : Equiv.Perm (Fin (h + 1))),
        ∑ t, v t = 0 → s2_action S Y a e (h + 1) v τ ≫ f = f) →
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
      s2_action S Y a e (h + 1) (s2_delta S (h + 1) hh 1) 1 ≫ q₀)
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
    (i : Fin r)
    (x : ComplexPoint (B i.castSucc))
    (hx₁ : x.left (IsLocalRing.closedPoint ℂ) ∈
      (D i.castSucc ⟨2 * i.val, by omega⟩).support)
    (hx₂ : x.left (IsLocalRing.closedPoint ℂ) ∈
      (D i.castSucc ⟨2 * i.val + 1, by omega⟩).support)
    (havoid : ∀ t : Fin (2 * r), t.val ≠ 2 * i.val → t.val ≠ 2 * i.val + 1 →
      x.left (IsLocalRing.closedPoint ℂ) ∉ (D i.castSucc t).support)
    (κ : (B i.castSucc).left.functionField ⟶ W₀.left.functionField)
    (hκ : Spec.map κ ≫ (B i.castSucc).left.fromSpecStalk
        (genericPoint (B i.castSucc).left) = η i.castSucc)
    (hfield : letI := κ.hom.toAlgebra
       Module.Finite (B i.castSucc).left.functionField W₀.left.functionField ∧
       IsGalois (B i.castSucc).left.functionField W₀.left.functionField ∧
       IsCyclic (W₀.left.functionField ≃ₐ[(B i.castSucc).left.functionField]
         W₀.left.functionField) ∧
       Module.finrank (B i.castSucc).left.functionField W₀.left.functionField = S.m)
    (V : (B i.castSucc).left.affineOpens)
    (hxV : x.left (IsLocalRing.closedPoint ℂ) ∈ V.1)
    (cV : ∀ j : Fin (i.val + 1), B i.castSucc ⟶ B ⟨j.val, by omega⟩)
    (gV : Fin (2 * r) → Γ((B i.castSucc).left, V))
    (hcV : cV (Fin.last i.val) = 𝟙 (B i.castSucc))
    (hbV : ∀ j : Fin i.val, cV j.succ ≫ b ⟨j.val, by omega⟩ = cV j.castSucc)
    (hgV : ∀ j, ((s2c_branchIdeal Z B₀ h γ (Point.map p₀ (eY (y (σ j))))).comap
        (cV 0 ≫ e₀.hom).left).ideal V = Ideal.span {gV j})
    (R : Type) [CommRing R]
    (eR : R ≃+* (B i.castSucc).left.presheaf.stalk (x.left (IsLocalRing.closedPoint ℂ)))
    (ρ : R →+* W₀.left.functionField) (f : Fin (2 * r) → R)
    (n : Fin (2 * r) → ℕ)
    (hρ : ρ = (s2v_l1b_kval_stalkMap (K := W₀.left.functionField) (B i.castSucc).left
      (x.left (IsLocalRing.closedPoint ℂ)) κ).comp eR.toRingHom)
    (hf : ∀ j, f j = eR.symm (((B i.castSucc).left.presheaf.germ V.1
      (x.left (IsLocalRing.closedPoint ℂ)) hxV).hom (gV j)))
    (hn : ∀ j, n j = (g32p_exponents S).get (σ j))
    (t : W₀.left.functionField) (ε : Rˣ) (hne : t ≠ 0)
    (hgen : Subfield.closure (Set.range ρ ∪ {t}) = ⊤)
    (ht : t ^ S.m = ρ (ε : R) * ∏ j, ρ (f j) ^ n j) :
    ∃ U₀ : (B i.castSucc).left.Opens,
      x.left (IsLocalRing.closedPoint ℂ) ∈ U₀ ∧
      ∀ (U : (B i.castSucc).left.affineOpens)
        (hU : U.1 ≤ U₀) (hxU : x.left (IsLocalRing.closedPoint ℂ) ∈ U.1)
        (hηU : ⊤ ≤ (η i.castSucc) ⁻¹ᵁ U.1)
        (c : ∀ j : Fin (i.val + 1), B i.castSucc ⟶ B ⟨j.val, by omega⟩)
        (hc : c (Fin.last i.val) = 𝟙 (B i.castSucc))
        (hb : ∀ j : Fin i.val, c j.succ ≫ b ⟨j.val, by omega⟩ = c j.castSucc)
        (g : Fin (2 * r) → Γ((B i.castSucc).left, U)),
        (∀ j, ((s2c_branchIdeal Z B₀ h γ (Point.map p₀ (eY (y (σ j))))).comap
          (c 0 ≫ e₀.hom).left).ideal U = Ideal.span {g j}) →
        let ρ := ((η i.castSucc).appLE U.1 ⊤ hηU ≫
          (Scheme.ΓSpecIso W₀.left.functionField).hom).hom
        ∃ (t₀ : W₀.left.functionField) (ε₀ : Γ((B i.castSucc).left, U)ˣ),
          t₀ ≠ 0 ∧ Subfield.closure (Set.range ρ ∪ {t₀}) = ⊤ ∧
          t₀ ^ S.m = ρ (ε₀ : Γ((B i.castSucc).left, U)) *
            ∏ j, ρ (g j) ^ (g32p_exponents S).get (σ j) := by
  let X := (B i.castSucc).left
  let x₀ : X := x.left (IsLocalRing.closedPoint ℂ)
  let ρx := s2v_l1b_kval_stalkMap (K := W₀.left.functionField) X x₀ κ
  have hrange : Set.range ρ = Set.range ρx := by
    rw [hρ]
    ext z
    constructor
    · rintro ⟨v, rfl⟩
      exact ⟨eR v, rfl⟩
    · rintro ⟨v, rfl⟩
      refine ⟨eR.symm v, ?_⟩
      change ρx (eR (eR.symm v)) = ρx v
      rw [eR.apply_symm_apply]
  let εx : (X.presheaf.stalk x₀)ˣ := Units.map eR.toRingHom ε
  have hgenx : Subfield.closure (Set.range ρx ∪ {t}) = ⊤ := by
    rwa [hrange] at hgen
  have htx : t ^ S.m = ρx (εx : X.presheaf.stalk x₀) *
      ∏ j, ρx (X.presheaf.germ V.1 x₀ hxV (gV j)) ^ (g32p_exponents S).get (σ j) := by
    change t ^ S.m =
      (s2v_l1b_kval_stalkMap (K := W₀.left.functionField) (B i.castSucc).left
        (x.left (IsLocalRing.closedPoint ℂ)) κ) (eR (ε : R)) *
      ∏ j, (s2v_l1b_kval_stalkMap (K := W₀.left.functionField) (B i.castSucc).left
        (x.left (IsLocalRing.closedPoint ℂ)) κ)
          (((B i.castSucc).left.presheaf.germ V.1
            (x.left (IsLocalRing.closedPoint ℂ)) hxV).hom (gV j)) ^
          (g32p_exponents S).get (σ j)
    simpa only [hρ, RingHom.comp_apply, hf, hn, RingEquiv.toRingHom_eq_coe,
      RingEquiv.coe_toRingHom, eR.apply_symm_apply] using ht
  obtain ⟨U₀, hxU₀, hlocal⟩ := s2v_l1b_stalk_weighted_equation_spread (K := W₀.left.functionField)
    X x₀ (η i.castSucc) κ hκ V hxV
    (fun j => (s2c_branchIdeal Z B₀ h γ (Point.map p₀ (eY (y (σ j))))).comap
      (cV 0 ≫ e₀.hom).left) gV hgV
    (fun j => (g32p_exponents S).get (σ j)) t S.m εx hgenx htx
  refine ⟨U₀, hxU₀, ?_⟩
  intro U hU hxU hηU c hc hb g hg
  have hcc : ∀ j, c j = cV j := by
    apply Fin.reverseInduction
    · exact hc.trans hcV.symm
    · intro j ih
      rw [← hb j, ← hbV j, ih]
  have hg' : ∀ j, ((s2c_branchIdeal Z B₀ h γ
      (Point.map p₀ (eY (y (σ j))))).comap (cV 0 ≫ e₀.hom).left).ideal U =
      Ideal.span {g j} := by
    simpa only [hcc 0] using hg
  obtain ⟨ε₀, hgen₀, ht₀⟩ := hlocal U hU hxU hηU g hg'
  exact ⟨t, ε₀, hne, hgen₀, ht₀⟩

end HodgeLean.Foundations.Program
