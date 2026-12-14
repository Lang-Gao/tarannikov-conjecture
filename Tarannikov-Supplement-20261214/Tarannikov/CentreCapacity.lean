import Tarannikov.Basic

noncomputable section
open scoped Classical
open Module
namespace Tarannikov.Centre

/-- Exact rank profile with deficit b = 2^h - |a(0)|. -/
def capacity (h b : ℕ) : ℕ := ∑ k ∈ Finset.range (h+1), min b (2^k)

@[simp] theorem capacity_zero (h : ℕ) : capacity h 0 = 0 := by simp [capacity]

theorem first_bit (b : ℕ) : capacity 0 b = min b 1 := by simp [capacity]

theorem cap_step (h b : ℕ) : capacity (h+1) b = capacity h b + min b (2^(h+1)) :=
  Finset.sum_range_succ _ _

theorem full_cap {h b : ℕ} (hb : 2^h ≤ b) : capacity h b + 1 = 2^(h+1) := by
  induction h with
  | zero => rw [first_bit]; norm_num at hb ⊢; omega
  | succ h ih =>
    have h1 : 2^h ≤ b := le_trans (Nat.pow_le_pow_right (by decide) (Nat.le_succ _)) hb
    rw [cap_step, min_eq_right hb, pow_succ _ (h+1)]
    have := ih h1
    omega

theorem cap_line {h b : ℕ} (hb : b ≤ 2^h) :
    ∃ k j : ℕ, h+1 = k+j ∧ 1 ≤ j ∧ capacity h b + 1 = j*b + 2^k := by
  induction h with
  | zero =>
    refine ⟨0,1,rfl,le_rfl,?_⟩
    rw [first_bit]
    norm_num at hb ⊢
    omega
  | succ h ih =>
    rw [cap_step, min_eq_left hb]
    by_cases hl : b ≤ 2^h
    · obtain ⟨k,j,h1,h2,h3⟩ := ih hl
      refine ⟨k,j+1,by omega,by omega,?_⟩
      rw [Nat.succ_mul]
      omega
    · refine ⟨h+1,1,rfl,le_rfl,?_⟩
      have := full_cap (h := h) (b := b) (by omega)
      rw [one_mul]
      omega

theorem cap_join (h b c : ℕ) (hpos : 0 < b+c) (hbc : b ≤ c) (hcb : c ≤ b+1) :
    capacity (h+1) (b+c) = 1 + (capacity h b + capacity h c) := by
  have he (k : ℕ) : min (b+c) (2^(k+1)) = min b (2^k) + min c (2^k) := by
    rw [pow_succ]
    omega
  unfold capacity
  rw [Finset.sum_range_succ']
  simp only [he, Finset.sum_add_distrib, pow_zero, min_eq_right (show 1 ≤ b+c from hpos)]
  omega

end Tarannikov.Centre
