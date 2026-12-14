import Tarannikov.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

noncomputable section

open scoped Classical
open Module

namespace Tarannikov.Centre

variable {V : Type} [AddCommGroup V] [Module F V]

private def folded (a : V → ℤ) (p : V) (θ : Form V) (x : V) : ℤ :=
  if θ x = 0 then a x + sgn (a p) * a (x + p) else 0

private theorem shift_off_kernel {θ : Form V} {p : V} (hp : θ p ≠ 0) (x : V) :
    θ (x + p) = 0 ↔ θ x ≠ 0 := by
  rcases bit (θ x) with hx | hx <;> rw [map_add, hx, bit_one hp] <;> decide

private theorem folded_flat [Fintype V] {a : V → ℤ} {m : ℤ} (ha : Flat a m)
    {p : V} {θ : Form V} (hp : θ p ≠ 0) : Flat (folded a p θ) m := by
  intro u
  obtain ⟨v, hvp, hv₀⟩ : ∃ v : Form V, char v p = sgn (a p) ∧
      ∀ x, θ x = 0 → char v x = char u x := by
    by_cases hu : char u p = sgn (a p)
    · exact ⟨u, hu, fun _ _ => rfl⟩
    · refine ⟨u + θ, ?_, ?_⟩
      · rw [char_dual_add, char_of_ne hp, mul_neg_one]
        by_cases h0 : u p = 0 <;> by_cases hs : 0 < a p <;>
          simp [char, sgn, h0, hs] at hu ⊢
      · intro x hx
        rw [char_dual_add, char_of_zero hx, mul_one]
  let f (x : V) := a x * char v x
  let g (x : V) := if θ x = 0 then 0 else f x
  have hsum :
      (∑ x : V, if θ x = 0 then f (x + p) else 0) = ∑ x, g x := by
    calc
      _ = ∑ x, g (x + p) := by
        refine Finset.sum_congr rfl ?_
        intro x _
        by_cases hx : θ x = 0
        · have hs : θ (x + p) ≠ 0 := fun hz => (shift_off_kernel hp x).mp hz hx
          simp only [g, if_pos hx, if_neg hs]
        · simp only [g, if_neg hx, if_pos ((shift_off_kernel hp x).mpr hx)]
      _ = ∑ x, g x := Equiv.sum_comp (Equiv.addRight p) g
  have heq : walsh (folded a p θ) u = walsh a v := by
    unfold walsh
    calc
      _ = ∑ x : V, ((if θ x = 0 then f x else 0) +
          (if θ x = 0 then f (x + p) else 0)) := by
        refine Finset.sum_congr rfl ?_
        intro x _
        by_cases hx : θ x = 0
        · simp only [folded, if_pos hx, f, char_add, hvp, hv₀ x hx]
          ring
        · simp [folded, hx]
      _ = ∑ x : V, ((if θ x = 0 then f x else 0) + g x) := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hsum]
      _ = _ := by
        refine Finset.sum_congr rfl ?_
        intro x _
        by_cases hx : θ x = 0 <;> simp [g, hx, f]
  rw [heq]
  exact ha v

private theorem folded_zero (a : V → ℤ) (p : V) (θ : Form V) :
    folded a p θ 0 = a 0 + |a p| := by
  simp [folded, sgn_mul]

/-- At least two independent cancellation witnesses on the occupied span,
expressed without assuming that the ambient vector space is minimal. -/
def Deep (a : V → ℤ) : Prop :=
  ∀ p ∈ supp a, ∀ y : V, ∃ u, kill a p u ∧ u y = 0 ∧ ∃ q ∈ supp a, u q ≠ 0

theorem Deep.terminal {a : V → ℤ} (hd : Deep a) : Terminal a := by
  intro p hp
  obtain ⟨u,hu,_,h⟩ := hd p hp 0
  exact ⟨u, hu, h⟩

private theorem folded_step [Finite V] {a : V → ℤ} {p : V} {θ : Form V}
    (hp : p ∈ supp a) (hθ : θ p ≠ 0) (y : V)
    (hp_no_separation : ∀ u : Form V, kill a p u → u y = 0 → ∀ x ∈ supp a, u x = 0) :
    rnk (supp (folded a p θ)) < rnk (supp a) ∧
    rnk (supp a) ≤ rnk (supp (folded a p θ)) + 2 := by
  classical
  let W := Submodule.span F (supp a)
  let Y := Submodule.span F (supp (folded a p θ))
  let P := Submodule.span F ({p} : Set V)
  have hpP : p ∈ P := Submodule.mem_span_singleton_self p
  have hpW : p ∈ W := Submodule.subset_span hp
  have hW (x) (hx : a x ≠ 0) : x ∈ W := by
    by_cases h : x = 0
    · simpa only [h] using W.zero_mem
    · exact Submodule.subset_span ⟨h, hx⟩
  have hker : Y ≤ LinearMap.ker θ := by
    apply Submodule.span_le.mpr
    intro x hx
    change θ x = 0
    by_contra h
    exact hx.2 (by simp [folded, h])
  have hYW : Y ≤ W := by
    apply Submodule.span_le.mpr
    intro x hx
    by_cases hax : a x = 0
    · have hs : a (x + p) ≠ 0 := by
        intro hz
        exact hx.2 (by simp [folded, hax, hz])
      have hxW := W.add_mem (hW (x + p) hs) hpW
      rwa [self_cancel] at hxW
    · exact hW x hax
  have hkill (v : Form V) (hv : ∀ x ∈ Y ⊔ P, v x = 0) : kill a p v := by
    have hvp := hv p (Submodule.mem_sup_right hpP)
    refine ⟨hvp, ?_⟩
    intro x hx
    have hcancel (y : V) (hθy : θ y = 0) (hvy : v y ≠ 0) :
        a y + sgn (a p) * a (y + p) = 0 := by
      have hy : y ≠ 0 := by
        intro hy
        exact hvy (by simp [hy])
      have hb : folded a p θ y = 0 := by
        by_contra hne
        exact hvy (hv y (Submodule.mem_sup_left (Submodule.subset_span ⟨hy, hne⟩)))
      simpa [folded, hθy] using hb
    by_cases hθx : θ x = 0
    · have hc := hcancel x hθx hx
      by_cases hs : 0 < a p <;> simp [sgn, hs] at hc ⊢ <;> omega
    · have hθshift := (shift_off_kernel hθ x).mpr hθx
      have hvshift : v (x + p) ≠ 0 := by simpa [map_add, hvp] using hx
      have hc := hcancel (x + p) hθshift hvshift
      rw [self_cancel] at hc
      by_cases hs : 0 < a p <;> simp [sgn, hs] at hc ⊢ <;> omega
  have hdisj : Disjoint Y P := by
    refine Submodule.disjoint_def.mpr ?_
    intro x hxy hxp
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hxp
    have hc := LinearMap.mem_ker.mp (hker hxy)
    rw [map_smul] at hc
    rcases smul_eq_zero.mp hc with hz | hz
    · rw [hz, zero_smul]
    · exact (hθ hz).elim
  have heq := Submodule.finrank_sup_add_finrank_inf_eq Y P
  rw [hdisj.eq_bot, finrank_bot, add_zero, finrank_span_singleton (K := F) hp.1] at heq
  have hsmall : Y ⊔ P ≤ W := sup_le hYW ((Submodule.span_singleton_le_iff_mem p W).mpr hpW)
  let Z := Submodule.span F ({y} : Set V)
  have hspan : W ≤ (Y ⊔ P) ⊔ Z := by
    apply Submodule.span_le.mpr
    intro x hx
    by_contra hx'
    obtain ⟨v, hvx, hvm⟩ := ((Y ⊔ P) ⊔ Z).exists_dual_map_eq_bot_of_nmem hx' (by infer_instance)
    have hv (z) (hz : z ∈ (Y ⊔ P) ⊔ Z) : v z = 0 := by
      have h := Submodule.mem_map_of_mem hz (f := v)
      rwa [hvm, Submodule.mem_bot] at h
    have hvy : v y = 0 := hv y (Submodule.mem_sup_right (Submodule.mem_span_singleton_self y))
    exact hvx (hp_no_separation v (hkill v (fun z hz => hv z (Submodule.mem_sup_left hz))) hvy x hx)
  have hz : finrank F Z ≤ 1 := by
    by_cases hy : y = 0
    · have hz : Z = ⊥ := le_bot_iff.mp ((Submodule.span_singleton_le_iff_mem y _).mpr
        (by rw [Submodule.mem_bot]; exact hy))
      rw [hz, finrank_bot]
      decide
    · exact le_of_eq (finrank_span_singleton (K := F) hy)
  have h1 := Submodule.finrank_mono hsmall
  have h2 := Submodule.finrank_mono hspan
  have h3 := Submodule.finrank_sup_add_finrank_inf_eq (Y ⊔ P) Z
  change finrank F Y < finrank F W ∧ finrank F W ≤ finrank F Y + 2
  omega

private theorem two_step_nonneg [Fintype V] {m L j : ℤ} (hj : 2 ≤ j)
    (deep_bound : ∀ b : V → ℤ, Flat b m → Deep b →
      (rnk (supp b) : ℤ) < j * (m - b 0) + L) (r : ℕ) :
    ∀ a : V → ℤ, rnk (supp a) = r → Flat a m → 0 ≤ a 0 →
      (rnk (supp a) : ℤ) < j * (m - a 0) + L := by
  induction r using Nat.strong_induction_on with
  | h r ih =>
    intro a hra ha ha₀
    by_cases ht : Deep a
    · exact deep_bound a ha ht
    · unfold Deep at ht
      push_neg at ht
      obtain ⟨p, hp, y, hpy⟩ := ht
      obtain ⟨θ, hθ⟩ := detect hp.1
      let b := folded a p θ
      obtain ⟨hlt,hcost⟩ := folded_step hp hθ y hpy
      have hb₀ : b 0 = a 0 + |a p| := folded_zero a p θ
      have hp_abs : 1 ≤ |a p| := abs_pos.mpr hp.2
      have hr_lt : rnk (supp b) < r := hra ▸ hlt
      have hb := ih (rnk (supp b)) hr_lt b rfl (folded_flat ha hθ) (by omega)
      change rnk (supp a) ≤ rnk (supp b) + 2 at hcost
      rw [hb₀] at hb
      have hc : 2 ≤ j * |a p| := by nlinarith
      linarith

theorem two_step_bound [Fintype V] {m L j : ℤ} (hj : 2 ≤ j)
    (deep_bound : ∀ b : V → ℤ, Flat b m → Deep b →
      (rnk (supp b) : ℤ) < j * (m - b 0) + L)
    (a : V → ℤ) (ha : Flat a m) :
    (rnk (supp a) : ℤ) < j * (m - |a 0|) + L := by
  by_cases ha₀ : 0 ≤ a 0
  · rw [abs_of_nonneg ha₀]
    exact two_step_nonneg hj deep_bound _ a rfl ha ha₀
  · let b (x : V) := -a x
    have hs : supp b = supp a := by ext x; simp [supp, b]
    have hb : Flat b m := by
      intro u
      have hw : walsh b u = -walsh a u := by simp [walsh, b, Finset.sum_neg_distrib]
      rw [hw, abs_neg]
      exact ha u
    have hb₀ : 0 ≤ b 0 := by dsimp [b]; omega
    have h := two_step_nonneg hj deep_bound _ b rfl hb hb₀
    rw [hs] at h
    simpa [b, abs_of_neg (lt_of_not_ge ha₀)] using h

end Tarannikov.Centre
