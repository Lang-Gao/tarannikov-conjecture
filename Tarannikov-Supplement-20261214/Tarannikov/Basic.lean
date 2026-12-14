import Tarannikov.Piece

noncomputable section
open scoped Classical
open Module
namespace Tarannikov
variable {V : Type} [AddCommGroup V] [Module F V]

theorem bit (x : F) : x = 0 ∨ x = 1 := by
  revert x
  decide

theorem bit_one {x : F} (hx : x ≠ 0) : x = 1 := (bit x).resolve_left hx

theorem self_zero (x : V) : x + x = 0 := by
  simpa only [add_smul, one_smul, zero_smul] using
    congrArg (fun a : F => a • x) (CharTwo.add_self_eq_zero (1 : F))

theorem self_cancel (x y : V) : x + y + y = x := by rw [add_assoc, self_zero, add_zero]

theorem detect {x : V} (hx : x ≠ 0) : ∃ u : Form V, u x ≠ 0 := by
  obtain ⟨u, hu, -⟩ := (⊥ : Submodule F V).exists_dual_map_eq_bot_of_nmem
    (show x ∉ (⊥ : Submodule F V) by simpa using hx) (by infer_instance)
  exact ⟨u, hu⟩

@[simp] theorem char_zero (u : Form V) : char u 0 = 1 := by simp [char]

theorem char_of_zero {u : Form V} {x : V} (hx : u x = 0) : char u x = 1 := by
  simp [char, hx]

theorem char_of_ne {u : Form V} {x : V} (hx : u x ≠ 0) : char u x = -1 := by
  simp [char, hx]

theorem char_self (u : Form V) (x : V) : char u x * char u x = 1 := by
  unfold char
  split <;> norm_num

theorem char_abs (u : Form V) (x : V) : |char u x| = 1 := by
  unfold char
  split <;> norm_num

private theorem char_bit (x y : F) :
    (if x + y = 0 then (1 : ℤ) else -1) =
    (if x = 0 then (1 : ℤ) else -1) * (if y = 0 then (1 : ℤ) else -1) := by
  rcases bit x with rfl | rfl <;> rcases bit y with rfl | rfl <;> decide

theorem char_add (u : Form V) (x y : V) : char u (x+y) = char u x * char u y := by
  simp only [char, map_add]
  exact char_bit _ _

theorem char_dual_add (u v : Form V) (x : V) : char (u+v) x = char u x * char v x := by
  simp only [char, LinearMap.add_apply]
  exact char_bit _ _

theorem sgn_mul (z : ℤ) : sgn z * z = |z| := by
  unfold sgn
  split
  · rename_i h
    rw [one_mul, abs_of_pos h]
  · rename_i h
    rw [neg_one_mul, abs_of_nonpos (by omega)]

theorem sgn_sq (z : ℤ) : sgn z * sgn z = 1 := by
  unfold sgn
  split <;> norm_num

theorem shifted_sum_zero {ι : Type} [AddCommGroup ι] [Fintype ι] (f : ι → ℤ)
    (w : ι) (hw : ∀ x, f (x+w) = -f x) : ∑ x, f x = 0 := by
  have e := Equiv.sum_comp (Equiv.addRight w) f
  simp only [Equiv.coe_addRight, hw, Finset.sum_neg_distrib] at e
  omega

variable [Fintype (Form V)]

theorem sum_char (x : V) :
    ∑ u : Form V, char u x = if x = 0 then (Fintype.card (Form V) : ℤ) else 0 := by
  by_cases hx : x = 0
  · simp [hx]
  rw [if_neg hx]
  obtain ⟨v,hv⟩ := detect hx
  apply shifted_sum_zero (fun u => char u x) v
  intro u
  rw [char_dual_add, char_of_ne hv, mul_neg_one]

theorem sum_walsh [Fintype V] (a : V → ℤ) :
    ∑ u : Form V, walsh a u = Fintype.card (Form V) * a 0 := by
  unfold walsh
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, sum_char]
  simp [mul_ite, mul_comm]

omit [Fintype (Form V)] in
theorem finite_form [Finite V] : Finite (Form V) :=
  Finite.of_injective (fun u : Form V => (u : V → F))
    (fun _ _ h => LinearMap.ext (congrFun h))

end Tarannikov
