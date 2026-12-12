import Tarannikov.Moment
import Tarannikov.Packing

noncomputable section
open scoped Classical
open Module
namespace Tarannikov
variable {V : Type} [AddCommGroup V] [Module F V]

theorem moment_arithmetic {n t e c m : ℤ}
    (hn : 2 ≤ n) (ht : 0 < t) (hm : 0 < m) (htri : n * (n+1) * t ≤ 2*e)
    (hvar : t*e + c^2 = m^2) : t ≤ m ∧ (n+1)*t ≤ 2*m-c := by
  have hx : 2*(3*t) ≤ n * (n+1) * t := by
    have he : 2 * 3 ≤ n * (n+1) := by nlinarith
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right he ht.le
  have hy : 3*t ≤ e := by omega
  have hte : 3*t*t ≤ t*e := by rw [mul_comm t e]; exact mul_le_mul_of_nonneg_right hy ht.le
  have he : 0 < t*e := mul_pos ht (by omega)
  have hw : c < m := by nlinarith
  constructor
  · nlinarith [sq_nonneg c]
  · have hh : 2 * (n+1)^2 ≤ 3 * (n*(n+1)) := by nlinarith
    have he₁ := mul_le_mul_of_nonneg_right hh (sq_nonneg t)
    have he₂ := mul_le_mul_of_nonneg_right htri ht.le
    have he₃ : ((n+1)*t)^2 ≤ (2*m-c)^2 := by
      nlinarith [sq_nonneg (m-2*c)]
    exact le_of_sq_le_sq he₃ (by omega)

namespace Piece
variable {a : V → ℤ} [Fintype V]

def Tri (P : Piece a) : Prop :=
  2 ≤ P.n ∧ P.n * (P.n + 1) * Fintype.card ↥P.T ≤ 2 * P.C.card

theorem lower (P : Piece a) (ht : P.Tri) :
    (P.n : ℤ) * (P.n+1) * Fintype.card ↥P.T ≤ 2 * P.energy := by
  calc
    _ ≤ 2 * (P.C.card : ℤ) := by exact_mod_cast ht.2
    _ ≤ _ := by linarith [P.energy_ge_card]

theorem size_T (P : Piece a) : Fintype.card ↥P.T = 2 ^ finrank F P.T := by
  rw [Module.card_eq_pow_finrank (K := F), ZMod.card 2]

variable [Fintype (Form V)] {h : ℕ}

theorem pointwise (P : Piece a) (ht : P.Tri) (ha : Flat a (2^h))
    {u : Form V} (hu : u ∈ cell P.T P.u) :
    (Fintype.card ↥P.T : ℤ) ≤ 2^h ∧
    (P.n+1 : ℤ) * Fintype.card ↥P.T ≤ 2 * 2^h - P.rest u := by
  exact moment_arithmetic (by exact_mod_cast ht.1) (by positivity) (by positivity)
    (P.lower ht) (P.variance hu ha)

theorem codim (P : Piece a) (ht : P.Tri) (ha : Flat a (2^h)) :
    finrank F P.T ≤ h := by
  have e := (P.pointwise ht ha (u := P.u) (fun _ _ => rfl)).1
  rw [P.size_T] at e
  have e' : (2:ℕ)^finrank F P.T ≤ 2^h := by exact_mod_cast e
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp e'

omit [Fintype V] in
theorem sum_part (P : Piece a) : ∑ u : Form V, P.part u = 0 := by
  unfold part
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro x hx
  rw [← Finset.mul_sum, sum_char, if_neg (P.inside x hx).1, mul_zero]

def pay (P : Piece a) (h : ℕ) (u : Form V) : ℤ :=
  (if u ∈ cell P.T P.u then ((P.n : ℤ)+1) * Fintype.card ↥P.T - 2^h else 0) - P.part u

omit [Fintype (Form V)] in
theorem off_pay (P : Piece a) {u : Form V} (hu : u ∉ cell P.T P.u) : P.pay h u = 0 := by
  simp [pay, hu, P.part_off u hu]

theorem on_pay (P : Piece a) (ht : P.Tri) (ha : Flat a (2^h))
    {u : Form V} (hu : u ∈ cell P.T P.u) : P.pay h u ≤ 2^h - walsh a u := by
  have he := (P.pointwise ht ha hu).2
  unfold rest at he
  rw [pay, if_pos hu]
  linarith

theorem sum_pay (P : Piece a) (hd : finrank F P.T ≤ h) :
    ∑ u : Form V, P.pay h u =
    (Fintype.card (Form V) : ℤ) * (P.n + 1 - 2^(h-finrank F P.T) : ℤ) := by
  unfold pay
  rw [Finset.sum_sub_distrib, P.sum_part, sub_zero]
  let b : ℤ := ((P.n : ℤ)+1) * Fintype.card ↥P.T - 2^h
  have card_eq : (Nat.card (cell P.T P.u)) * Fintype.card ↥P.T = Fintype.card (Form V) := by
    rw [cell_card,P.size_T, ← pow_add, Nat.sub_add_cancel P.T.finrank_le,
       Module.card_eq_pow_finrank (K := F) (V := Form V), ZMod.card 2,
       Subspace.dual_finrank_eq]
  calc
    _ = ∑ _ : cell P.T P.u, b := by
      apply Finset.sum_congr_set
      · intro u hu
        exact if_pos hu
      · intro u hu
        exact if_neg hu
    _ = (Nat.card (cell P.T P.u) : ℤ) * b := by simp [Nat.card_eq_fintype_card]
    _ = _ := by
      have e : (2:ℤ)^h = (Fintype.card ↥P.T : ℤ) * 2^(h-finrank F P.T) := by
        rw [P.size_T]
        push_cast
        rw [← pow_add,Nat.add_sub_of_le hd]
      unfold b
      rw [e, ← card_eq, Nat.cast_mul]
      ring

end Piece
end Tarannikov
