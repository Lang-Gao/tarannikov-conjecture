import Tarannikov.Upper

noncomputable section

open scoped Classical
open Module

namespace Tarannikov

variable {X V W : Type}
    [AddCommGroup X] [Module F X] [AddCommGroup V] [Module F V]
    [AddCommGroup W] [Module F W]

/-- Projection to the second coordinate of the nonzero coefficients. -/
def supportProjection (a : X × V → ℤ) : Set V :=
  {y | ∃ x : X, a (x, y) ≠ 0}

/-- Dimension of the linear span obtained by adding a first coordinate equal to one. -/
def homogenizedRank (C : Set V) : ℕ :=
  rnk {z : F × V | z.1 = 1 ∧ z.2 ∈ C}

private def affineEmbedding (L : V →ₗ[F] W) (hL : Function.Injective L) (q : W) :
    V ↪ W :=
  ⟨fun x => L x + q, fun _ _ h => hL (add_right_cancel h)⟩

private theorem walsh_extend_affine [Fintype V] [Fintype W]
    (L : V →ₗ[F] W) (hL : Function.Injective L) (q : W) (a : V → ℤ) (u : Form W) :
    walsh (Function.extend (affineEmbedding L hL q) a 0) u =
      char u q * walsh a (u.comp L) := by
  let e := affineEmbedding L hL q
  let B := Finset.univ.map e
  let f (y : W) := Function.extend e a 0 y * char u y
  change (∑ y : W, f y) = _
  unfold walsh
  rw [Finset.mul_sum]
  calc
    (∑ y : W, f y) = ∑ y ∈ B, f y := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) ?_
      intro y _ hy
      have hnot : ¬ ∃ x, e x = y := by simpa [B, Finset.mem_map] using hy
      simp [f, Function.extend_apply' a (0 : W → ℤ) y hnot]
    _ = ∑ x : V, f (e x) := Finset.sum_map _ _ _
    _ = _ := by
      refine Finset.sum_congr rfl ?_
      intro x _
      unfold f
      rw [e.injective.extend_apply]
      change a x * char u (L x + q) = char u q * (a x * char u (L x))
      rw [char_add]
      ring

private theorem walsh_repeat [Fintype X] [Fintype W] (b : W → ℤ) (u : Form (X × W)) :
    walsh (fun z => b z.2) u =
      (∑ x : X, char u (x, 0)) * walsh b (u.comp (LinearMap.inr F X W)) := by
  unfold walsh
  rw [Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl ?_
  intro x _
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro w _
  have he : (x, w) = ((x, 0) : X × W) + (0, w) := by simp [Prod.mk_add_mk]
  change b w * char u (x, w) = char u (x, 0) * (b w * char u (0, w))
  conv_lhs => rw [he, char_add]
  ring

private theorem remainder_finrank_prod [Finite V] [Finite W]
    (A : Submodule F V) (B : Submodule F W) :
    finrank F ↥(A.prod B) = finrank F A + finrank F B := by
  let e : (A × B) ≃ₗ[F] ↥(A.prod B) :=
    { toFun := fun x => ⟨(x.1.val, x.2.val), x.1.property, x.2.property⟩
      invFun := fun x => (⟨x.val.1, x.property.1⟩, ⟨x.val.2, x.property.2⟩)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  rw [← e.finrank_eq, Module.finrank_prod]

private abbrev RemainderSpace (X V W : Type) := X × ((F × V) × (F × W))

private theorem remainder_span [Finite X] [Finite V] [Finite W]
    (a : X × V → ℤ) (b : W → ℤ) (hb₀ : b 0 ≠ 0)
    (c : RemainderSpace X V W → ℤ)
    (ha : ∀ x : X, ∀ y : V, c (x, ((1, y), 0)) = a (x, y))
    (hb : ∀ x : X, ∀ w : W, c (x, (0, (1, w))) = b w) :
    finrank F X + homogenizedRank (supportProjection a) + (1 + rnk (supp b))
      ≤ rnk (supp c) := by
  let S := Submodule.span F (supp c)
  let A := Submodule.span F {z : F × V | z.1 = 1 ∧ z.2 ∈ supportProjection a}
  let B := Submodule.span F (supp b)
  have hB (x : X) (w : W) (hw : b w ≠ 0) : (x, (0, (1, w))) ∈ S := by
    apply Submodule.subset_span
    exact ⟨by intro hz; exact zero_ne_one (congrArg (fun z : RemainderSpace X V W =>
        z.2.2.1) hz).symm, by simpa [hb] using hw⟩
  have hx0 (x : X) : (x, (0, 0)) ∈ S := by
    have h := S.add_mem (hB x 0 hb₀) (hB 0 0 hb₀)
    simpa only [Prod.mk_add_mk, add_zero, zero_add, self_zero] using h
  let LA : F × V →ₗ[F] RemainderSpace X V W :=
    (LinearMap.inr F X _).comp (LinearMap.inl F (F × V) (F × W))
  have hA : A ≤ S.comap LA := by
    apply Submodule.span_le.mpr
    rintro ⟨d,y⟩ ⟨hd,x,hx⟩
    change d = 1 at hd
    subst d
    have h : (x, ((1, y), 0)) ∈ S := by
      apply Submodule.subset_span
      exact ⟨by intro hz; exact zero_ne_one (congrArg (fun z : RemainderSpace X V W =>
          z.2.1.1) hz).symm, by simpa [ha] using hx⟩
    change (0, ((1, y), 0)) ∈ S
    simpa only [Prod.mk_add_mk, add_zero, zero_add, self_zero] using S.add_mem h (hx0 x)
  let LB : W →ₗ[F] RemainderSpace X V W :=
    ((LinearMap.inr F X _).comp (LinearMap.inr F (F × V) (F × W))).comp
      (LinearMap.inr F F W)
  have hB0 : B ≤ S.comap LB := by
    apply Submodule.span_le.mpr
    intro w hw
    change (0, (0, (0, w))) ∈ S
    simpa only [Prod.mk_add_mk, add_zero, zero_add, self_zero] using
      S.add_mem (hB 0 w hw.2) (hB 0 0 hb₀)
  have hB1 (d : F) : (0, (0, (d, 0))) ∈ S := by
    simpa [Prod.smul_mk] using S.smul_mem d (hB 0 0 hb₀)
  let P := (⊤ : Submodule F X).prod (A.prod ((⊤ : Submodule F F).prod B))
  have hP : P ≤ S := by
    rintro ⟨x, z, d, w⟩ ⟨-, hz, -, hw⟩
    have hA' : (0, (z, 0)) ∈ S := hA hz
    have hB0' : (0, (0, (0, w))) ∈ S := hB0 hw
    simpa only [Prod.mk_add_mk, add_zero, zero_add] using
      S.add_mem (hx0 x) (S.add_mem hA' (S.add_mem (hB1 d) hB0'))
  have hf := Submodule.finrank_mono hP
  change finrank F ↥((⊤ : Submodule F X).prod (A.prod ((⊤ : Submodule F F).prod B))) ≤ _ at hf
  rw [remainder_finrank_prod, remainder_finrank_prod, remainder_finrank_prod,
    finrank_top, finrank_top, finrank_self] at hf
  change finrank F X + (homogenizedRank (supportProjection a) + (1 + rnk (supp b))) ≤ _ at hf
  rw [Nat.add_assoc]
  exact hf

set_option maxHeartbeats 650000 in
/-- A remainder with a prescribed zero affine cell, using a centered attainer in the second branch. -/
theorem single_cell_remainder_of_attainer [Fintype X] [Fintype V] [Fintype W]
    (h : ℕ) (hk : finrank F X ≤ h) (a : X × V → ℤ)
    (ha_zero : ∀ u : Form (X × V), (∀ x : X, u (x, 0) = 0) → walsh a u = 0)
    (ha_flat : ∀ u : Form (X × V), (∃ x : X, u (x, 0) ≠ 0) → |walsh a u| = 2 ^ h)
    (b : W → ℤ) (hb_flat : Flat b (2 ^ (h - finrank F X)))
    (hb₀ : b 0 ≠ 0) (hb_rank : rnk (supp b) + 2 = 2 ^ (h - finrank F X + 1)) :
    homogenizedRank (supportProjection a) + finrank F X + 2 ^ (h - finrank F X + 1)
      ≤ 2 ^ (h + 1) := by
  let E := RemainderSpace X V W
  let L : X × V →ₗ[F] E :=
    (LinearMap.fst F X V).prod
      (((LinearMap.inr F F V).comp (LinearMap.snd F X V)).prod
        (0 : X × V →ₗ[F] F × W))
  let R : X × W →ₗ[F] E :=
    (LinearMap.fst F X W).prod
      ((0 : X × W →ₗ[F] F × V).prod
        ((LinearMap.inr F F W).comp (LinearMap.snd F X W)))
  have hinjL : Function.Injective L := by
    intro x y hxy
    exact Prod.ext (congrArg (fun z : E => z.1) hxy) (congrArg (fun z : E => z.2.1.2) hxy)
  have hinjR : Function.Injective R := by
    intro x y hxy
    exact Prod.ext (congrArg (fun z : E => z.1) hxy) (congrArg (fun z : E => z.2.2.2) hxy)
  let qL : E := (0, ((1, 0), 0))
  let qR : E := (0, (0, (1, 0)))
  let eL := affineEmbedding L hinjL qL
  let eR := affineEmbedding R hinjR qR
  have heL (x : X) (y : V) : eL (x, y) = (x, ((1, y), 0)) := by
    change ((x, ((0, y), 0)) : E) + (0, ((1, 0), 0)) = _
    simp [Prod.mk_add_mk]
  have heR (x : X) (w : W) : eR (x, w) = (x, (0, (1, w))) := by
    change ((x, (0, (0, w))) : E) + (0, (0, (1, 0))) = _
    simp [Prod.mk_add_mk]
  let b' (z : X × W) := b z.2
  let aL := Function.extend eL a 0
  let aR := Function.extend eR b' 0
  let c (z : E) := aL z + aR z
  have hcW (u : Form E) : walsh c u =
      char u qL * walsh a (u.comp L) +
        char u qR * ((∑ x : X, char (u.comp R) (x, 0)) *
          walsh b ((u.comp R).comp (LinearMap.inr F X W))) := by
    have h := walsh_extend_affine L hinjL qL a u
    have h' := walsh_extend_affine R hinjR qR b' u
    change walsh aL u = _ at h
    change walsh aR u = _ at h'
    rw [show walsh c u = walsh aL u + walsh aR u from by
      simp [walsh, c, add_mul, Finset.sum_add_distrib], h, h', walsh_repeat]
  have hrL (u : Form E) (x : X) : (u.comp L) (x, 0) = u (x, (0, 0)) := rfl
  have hrR (u : Form E) (x : X) : (u.comp R) (x, 0) = u (x, (0, 0)) := rfl
  have hcard : (Fintype.card X : ℤ) = 2 ^ finrank F X := by
    have hcard' : Fintype.card X = 2 ^ finrank F X := by
      rw [Module.card_eq_pow_finrank (K := F), ZMod.card 2]
    exact_mod_cast hcard'
  have hcflat : Flat c (2 ^ h) := by
    intro u
    rw [hcW]
    by_cases hz : ∀ x : X, u (x, (0, 0)) = 0
    · have hsum : (∑ x : X, char (u.comp R) (x, 0)) = Fintype.card X := by
        have hchar (x : X) : char (u.comp R) (x, 0) = 1 :=
          char_of_zero ((hrR u x).trans (hz x))
        simp [hchar]
      rw [ha_zero (u.comp L) (fun x => by rw [hrL, hz]), mul_zero, zero_add,
        hsum, abs_mul, char_abs, one_mul, abs_mul, abs_of_nonneg (by positivity),
        hb_flat, hcard, ← pow_add]
      congr 1
      omega
    · obtain ⟨x,hx⟩ := not_forall.mp hz
      let v := (u.comp R).comp (LinearMap.inl F X W)
      have hsum : (∑ x : X, char (u.comp R) (x, 0)) = 0 := by
        change (∑ x : X, char v x) = 0
        apply shifted_sum_zero (char v) x
        intro y
        rw [char_add, char_of_ne (show v x ≠ 0 from hx), mul_neg_one]
      rw [hsum, zero_mul, mul_zero, add_zero, abs_mul, char_abs, one_mul,
        ha_flat (u.comp L) ⟨x, hx⟩]
  have hc₀ : c 0 = 0 := by
    have hL₀ : ¬ ∃ z, eL z = 0 := by
      rintro ⟨⟨x,y⟩, hz⟩
      rw [heL] at hz
      exact one_ne_zero (congrArg (fun z : E => z.2.1.1) hz)
    have hR₀ : ¬ ∃ z, eR z = 0 := by
      rintro ⟨⟨x,w⟩, hz⟩
      rw [heR] at hz
      exact one_ne_zero (congrArg (fun z : E => z.2.2.1) hz)
    change Function.extend eL a 0 0 + Function.extend eR b' 0 0 = 0
    rw [Function.extend_apply' a (0 : E → ℤ) 0 hL₀, Function.extend_apply' b' (0 : E → ℤ) 0 hR₀]
    rfl
  have hcL (x : X) (y : V) : c (x, ((1, y), 0)) = a (x, y) := by
    have hmiss : ¬ ∃ z, eR z = (x, ((1, y), 0)) := by
      rintro ⟨⟨x',w⟩, hz⟩
      rw [heR] at hz
      exact zero_ne_one (congrArg (fun z : E => z.2.1.1) hz)
    change Function.extend eL a 0 (x, ((1,y),0)) +
      Function.extend eR b' 0 (x, ((1,y),0)) = _
    rw [Function.extend_apply' b' (0 : E → ℤ) _ hmiss, Pi.zero_apply, add_zero,
      ← heL, eL.injective.extend_apply]
  have hcR (x : X) (w : W) : c (x, (0, (1, w))) = b w := by
    have hmiss : ¬ ∃ z, eL z = (x, (0, (1, w))) := by
      rintro ⟨⟨x',y⟩, hz⟩
      rw [heL] at hz
      exact zero_ne_one (congrArg (fun z : E => z.2.2.1) hz)
    change Function.extend eL a 0 (x, (0, (1,w))) +
      Function.extend eR b' 0 (x, (0, (1,w))) = _
    rw [Function.extend_apply' a (0 : E → ℤ) _ hmiss, Pi.zero_apply, zero_add,
      ← heR, eR.injective.extend_apply]
  have hlower := remainder_span a b hb₀ c hcL hcR
  have hupper := integer_bound c hcflat
  rw [hc₀, abs_zero, add_zero] at hupper
  have hupper' : (rnk (supp c) : ℤ) + 1 ≤ (2 : ℤ) ^ (h + 1) := by omega
  have hupperNat : rnk (supp c) + 1 ≤ 2 ^ (h + 1) := by exact_mod_cast hupper'
  omega

#print axioms single_cell_remainder_of_attainer

end Tarannikov
