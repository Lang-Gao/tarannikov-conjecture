import Tarannikov.Basic

noncomputable section
open scoped Classical

namespace Tarannikov

variable {V : Type} [AddCommGroup V] [Module F V] [Fintype V]

def FromBoolean [Fintype (Form V)] (a : V → ℤ) (m : ℤ) : Prop :=
  ∃ f : Form V → ℤ, (∀ u, |f u| = 1) ∧
    ∀ x, m * (∑ u : Form V, f u * char u x) = Fintype.card (Form V) * a x

private theorem sum_primal_char (u : Form V) :
    ∑ x : V, char u x = if u = 0 then (Fintype.card V : ℤ) else 0 := by
  by_cases hu : u = 0
  · simp [hu, char]
  rw [if_neg hu]
  have hex : ∃ x : V, u x ≠ 0 := by
    by_contra! hn
    exact hu (LinearMap.ext hn)
  obtain ⟨x, hx⟩ := hex
  apply shifted_sum_zero (char u) x
  intro y
  rw [char_add, char_of_ne hx, mul_neg_one]

private theorem primal_orthogonal (u v : Form V) :
    ∑ x : V, char u x * char v x = if u = v then (Fintype.card V : ℤ) else 0 := by
  simp only [← char_dual_add, sum_primal_char, add_eq_zero_iff_eq_neg, ZModModule.neg_eq_self]

omit [Fintype V] in
private theorem dual_orthogonal [Fintype (Form V)] (x y : V) :
    ∑ u : Form V, char u x * char u y =
      if x = y then (Fintype.card (Form V) : ℤ) else 0 := by
  simp only [← char_add, sum_char, add_eq_zero_iff_eq_neg, ZModModule.neg_eq_self]

/-- On either side of the character table, orthogonality collapses the double sum. -/
private theorem sum_comp_kernel {X Y : Type} [Fintype X] [Fintype Y]
    (k : X → Y → ℤ) (s : ℤ)
    (h : ∀ x z : X, (∑ y, k x y * k z y) = if x = z then s else 0)
    (f : X → ℤ) (x : X) :
    (∑ y, (∑ z, f z * k z y) * k x y) = s * f x := by
  calc
    _ = ∑ y, ∑ z, f z * (k z y * k x y) := by simp only [Finset.sum_mul, mul_assoc]
    _ = ∑ z, ∑ y, f z * (k z y * k x y) := Finset.sum_comm
    _ = ∑ z, f z * (∑ y, k z y * k x y) := by simp only [Finset.mul_sum]
    _ = _ := by simp [h, mul_ite, mul_comm]

private def dualWalsh [Fintype (Form V)] (f : Form V → ℤ) (x : V) : ℤ :=
  ∑ u : Form V, f u * char u x

private theorem inverse_transform [Fintype (Form V)] (a : V → ℤ) (x : V) :
    dualWalsh (walsh a) x = Fintype.card (Form V) * a x :=
  sum_comp_kernel (fun y u => char u y) _ dual_orthogonal a x

private theorem forward_transform [Fintype (Form V)] (f : Form V → ℤ) (u : Form V) :
    walsh (dualWalsh f) u = Fintype.card V * f u :=
  sum_comp_kernel char _ primal_orthogonal f u

theorem boolean_iff [Fintype (Form V)] {h : ℕ} (a : V → ℤ) :
    FromBoolean a (2 ^ h) ↔ Flat a (2 ^ h) := by
  constructor
  · rintro ⟨f, hf, hfa⟩ u
    have hscaled : dualWalsh (fun v => (2 : ℤ) ^ h * f v) = dualWalsh (walsh a) := by
      funext x
      rw [inverse_transform]
      unfold dualWalsh
      simpa only [mul_assoc, ← Finset.mul_sum] using hfa x
    have he := congrArg (fun b => walsh b u) hscaled
    change walsh (dualWalsh _) u = walsh (dualWalsh _) u at he
    rw [forward_transform, forward_transform] at he
    have hc : (Fintype.card V : ℤ) ≠ 0 := by exact_mod_cast (Fintype.card_ne_zero (α := V))
    have hwu : walsh a u = (2 : ℤ) ^ h * f u := (mul_left_cancel₀ hc he).symm
    rw [hwu, abs_mul, hf u, abs_of_nonneg (by positivity : 0 ≤ (2 : ℤ) ^ h), mul_one]
  · intro ha
    refine ⟨fun u => sgn (walsh a u), ?_, ?_⟩
    · intro u
      change |sgn (walsh a u)| = 1
      unfold sgn
      split <;> norm_num
    · intro x
      have hs (u : Form V) : (2 : ℤ) ^ h * sgn (walsh a u) = walsh a u := by
        calc
          _ = (sgn (walsh a u) * walsh a u) * sgn (walsh a u) := by rw [sgn_mul, ha u]
          _ = walsh a u * (sgn (walsh a u) * sgn (walsh a u)) := by ring
          _ = walsh a u := by rw [sgn_sq, mul_one]
      rw [Finset.mul_sum]
      simp only [← mul_assoc, hs]
      exact inverse_transform a x

private theorem parseval [Fintype (Form V)] (a : V → ℤ) :
    (∑ u : Form V, (walsh a u) ^ 2) = Fintype.card (Form V) * (∑ x : V, (a x) ^ 2) := by
  calc
    _ = ∑ u : Form V, ∑ x : V, a x * (walsh a u * char u x) := by
      refine Finset.sum_congr rfl (fun u _ => ?_)
      calc
        (walsh a u) ^ 2 = walsh a u * (∑ x : V, a x * char u x) := by rw [pow_two, ← walsh]
        _ = _ := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl (fun _ _ => by ring)
    _ = ∑ x : V, ∑ u : Form V, a x * (walsh a u * char u x) := Finset.sum_comm
    _ = ∑ x : V, a x * dualWalsh (walsh a) x := by simp only [dualWalsh, Finset.mul_sum]
    _ = _ := by
      simp only [inverse_transform, Finset.mul_sum]
      exact Finset.sum_congr rfl (fun _ _ => by ring)

theorem support_card {h : ℕ} (a : V → ℤ) (ha : Flat a (2 ^ h))
    (hu : ∀ x, a x = 0 ∨ |a x| = 1) :
    (Finset.univ.filter (fun x => a x ≠ 0)).card = 4 ^ h := by
  letI : Finite (Form V) := finite_form
  letI : Fintype (Form V) := Fintype.ofFinite _
  have hWalshSq (u : Form V) : (walsh a u) ^ 2 = ((2 : ℤ) ^ h) ^ 2 := by
    rw [← sq_abs (walsh a u), ha u]
  have hCoeffSq (x : V) : (a x) ^ 2 = if a x ≠ 0 then (1 : ℤ) else 0 := by
    rcases hu x with hx | hx
    · simp [hx]
    · have hn : a x ≠ 0 := by intro h0; simp [h0] at hx
      rw [if_pos hn, ← sq_abs, hx]
      norm_num
  have hEnergy : (∑ x : V, (a x) ^ 2) = ((Finset.univ.filter (fun x => a x ≠ 0)).card : ℤ) := by
    simp only [hCoeffSq, ← Finset.sum_filter]
    simp
  have he := parseval a
  rw [hEnergy] at he
  simp only [hWalshSq, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at he
  have hc : (Fintype.card (Form V) : ℤ) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero (α := Form V))
  have he' := mul_left_cancel₀ hc he
  have hpow : ((2 : ℤ) ^ h) ^ 2 = (4 : ℤ) ^ h := by
    rw [← pow_mul, Nat.mul_comm, pow_mul]
    norm_num
  exact_mod_cast (he'.symm.trans hpow)

#print axioms boolean_iff
#print axioms support_card

end Tarannikov
