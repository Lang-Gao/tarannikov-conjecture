import Tarannikov.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

noncomputable section

open scoped Classical
open Module

namespace Tarannikov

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

private theorem folded_rank [Finite V] {a : V → ℤ} {p : V} {θ : Form V}
    (hp : p ∈ supp a) (hθ : θ p ≠ 0)
    (hp_no_separation : ∀ u : Form V, kill a p u → ∀ x ∈ supp a, u x = 0) :
    rnk (supp (folded a p θ)) + 1 = rnk (supp a) := by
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
  have hspan : Y ⊔ P = W := by
    refine le_antisymm (sup_le hYW ((Submodule.span_singleton_le_iff_mem p W).mpr hpW)) ?_
    apply Submodule.span_le.mpr
    intro x hx
    by_contra hx'
    obtain ⟨v, hvx, hvm⟩ := (Y ⊔ P).exists_dual_map_eq_bot_of_nmem hx' (by infer_instance)
    have hv (y) (hy : y ∈ Y ⊔ P) : v y = 0 := by
      have h := Submodule.mem_map_of_mem hy (f := v)
      rwa [hvm, Submodule.mem_bot] at h
    exact hvx (hp_no_separation v (hkill v hv) x hx)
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
  rw [hspan, hdisj.eq_bot, finrank_bot, add_zero,
    finrank_span_singleton (K := F) hp.1] at heq
  exact heq.symm

private theorem by_folding_nonneg [Fintype V] {m : ℤ}
    (terminal_bound : ∀ b : V → ℤ, Flat b m → Terminal b →
      (rnk (supp b) : ℤ) + b 0 < 2 * m) (r : ℕ) :
    ∀ a : V → ℤ, rnk (supp a) = r → Flat a m → 0 ≤ a 0 →
      (rnk (supp a) : ℤ) + a 0 < 2 * m := by
  induction r using Nat.strong_induction_on with
  | h r ih =>
    intro a hra ha ha₀
    by_cases ht : Terminal a
    · exact terminal_bound a ha ht
    · unfold Terminal at ht
      push_neg at ht
      obtain ⟨p, hp, hp_no_separation⟩ := ht
      obtain ⟨θ, hθ⟩ := detect hp.1
      let b := folded a p θ
      have hr : rnk (supp b) + 1 = rnk (supp a) :=
        folded_rank hp hθ hp_no_separation
      have hb₀ : b 0 = a 0 + |a p| := folded_zero a p θ
      have hp_abs : 1 ≤ |a p| := by
        have hpos : 0 < |a p| := abs_pos.mpr hp.2
        omega
      have hr_lt : rnk (supp b) < r := by omega
      have hb := ih (rnk (supp b)) hr_lt b rfl (folded_flat ha hθ) (by omega)
      omega

theorem by_folding [Fintype V] (m : ℤ) (_hm : 0 < m)
    (terminal_bound : ∀ b : V → ℤ, Flat b m → Terminal b →
      (rnk (supp b) : ℤ) + b 0 < 2 * m)
    (a : V → ℤ) (ha : Flat a m) : (rnk (supp a) : ℤ) + |a 0| < 2 * m := by
  by_cases ha₀ : 0 ≤ a 0
  · rw [abs_of_nonneg ha₀]
    exact by_folding_nonneg terminal_bound _ a rfl ha ha₀
  · let b (x : V) := -a x
    have hs : supp b = supp a := by ext x; simp [supp, b]
    have hb : Flat b m := by
      intro u
      have hw : walsh b u = -walsh a u := by simp [walsh, b, Finset.sum_neg_distrib]
      rw [hw, abs_neg]
      exact ha u
    have hb₀ : 0 ≤ b 0 := by dsimp [b]; omega
    have h := by_folding_nonneg terminal_bound _ b rfl hb hb₀
    rw [hs] at h
    simpa [b, abs_of_neg (lt_of_not_ge ha₀)] using h

#print axioms by_folding

end Tarannikov
