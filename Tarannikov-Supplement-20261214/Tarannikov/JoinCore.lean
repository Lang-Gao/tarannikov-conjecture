import Tarannikov.Basic
import Mathlib.Algebra.Module.PUnit
import Mathlib.LinearAlgebra.Dimension.Constructions

noncomputable section
open scoped Classical BigOperators
namespace Tarannikov
namespace Join

variable {V : Type} [AddCommGroup V] [Module F V]

abbrev Space (V : Type) := F × F × V × V

private def firstAxis : Space V := (1, 0, 0, 0)

private def secondAxis : Space V := (0, 1, 0, 0)

private def left : V →ₗ[F] Space V where
  toFun x := (0, 0, x, 0)
  map_add' x y := by simp
  map_smul' c x := by simp

private def right : V →ₗ[F] Space V where
  toFun y := (0, 0, 0, y)
  map_add' x y := by simp
  map_smul' c x := by simp

private def parity (j : F) : ℤ := if j = 0 then 1 else -1

/-- Two copies of the array occupy the two branches of the first bit.
The second bit changes the sign in the second branch. -/
def array (a : V → ℤ) (p : Space V) : ℤ :=
  if p.1 = 0 then
    if p.2.2.2 = 0 then a p.2.2.1 else 0
  else
    if p.2.2.1 = 0 then parity p.2.1 * a p.2.2.2 else 0

omit [Module F V] in
theorem array_zero (a : V → ℤ) : array a 0 = a 0 := by simp [array]

omit [Module F V] in
theorem array_unit {a : V → ℤ} (ha : ∀ x, a x = 0 ∨ |a x| = 1) :
    ∀ p, array a p = 0 ∨ |array a p| = 1 := by
  rintro ⟨i, j, x, y⟩
  rcases bit i with rfl | rfl
  · by_cases hy : y = 0
    · simpa [array, hy] using ha x
    · simp [array, hy]
  · by_cases hx : x = 0
    · rcases bit j with rfl | rfl <;> simpa [array, parity, hx] using ha y
    · simp [array, hx]

theorem array_span {a : V → ℤ} (ha : a 0 = 1) (hspan : Submodule.span F (supp a) = ⊤) :
    Submodule.span F (supp (array a)) = ⊤ := by
  let L := Submodule.span F (supp (array a))
  have hfirst : (firstAxis : Space V) ∈ L := by
    apply Submodule.subset_span
    change (firstAxis : Space V) ≠ 0 ∧ array a firstAxis ≠ 0
    exact ⟨fun h => one_ne_zero (congrArg Prod.fst h), by simp [firstAxis, array, parity, ha]⟩
  have hsecond : (secondAxis : Space V) ∈ L := by
    apply Submodule.subset_span
    change (secondAxis : Space V) ≠ 0 ∧ array a secondAxis ≠ 0
    exact ⟨fun h => one_ne_zero (congrArg (fun p : Space V => p.2.1) h),
      by simp [secondAxis, array, ha]⟩
  have hleft : Submodule.span F (supp a) ≤ L.comap left := by
    apply Submodule.span_le.mpr
    intro x hx
    change ((0, 0, x, 0) : Space V) ∈ L
    apply Submodule.subset_span
    exact ⟨fun h => hx.1 (congrArg (fun p : Space V => p.2.2.1) h), by simpa [array] using hx.2⟩
  have hright : Submodule.span F (supp a) ≤ L.comap right := by
    apply Submodule.span_le.mpr
    intro y hy
    have hmem : ((1, 0, 0, y) : Space V) ∈ L := by
      apply Submodule.subset_span
      exact ⟨fun h => one_ne_zero (congrArg Prod.fst h), by simpa [array, parity] using hy.2⟩
    have hadd := L.add_mem hmem hfirst
    change ((0, 0, 0, y) : Space V) ∈ L
    simpa [firstAxis, CharTwo.add_self_eq_zero] using hadd
  rw [hspan] at hleft hright
  apply top_unique
  rintro ⟨i, j, x, y⟩ _
  have hsum := L.add_mem
    (L.add_mem (L.add_mem (L.smul_mem i hfirst) (L.smul_mem j hsecond))
      (hleft (Submodule.mem_top : x ∈ (⊤ : Submodule F V))))
    (hright (Submodule.mem_top : y ∈ (⊤ : Submodule F V)))
  change i • firstAxis + j • secondAxis + left x + right y ∈ L at hsum
  simpa [firstAxis, secondAxis, left, right] using hsum

variable [Fintype V]

private theorem sum_bits (f : F → ℤ) : ∑ i, f i = f 0 + f 1 := by
  exact Fin.sum_univ_two f

private theorem left_corner (a : V → ℤ) (u : Form (Space V)) (j : F) :
    ∑ x : V, ∑ y : V, array a (0, j, x, y) * char u (0, j, x, y) =
      char u (0, j, 0, 0) * walsh a (u.comp left) := by
  calc
    _ = ∑ x : V, a x * char u (0, j, x, 0) := by
      apply Finset.sum_congr rfl
      intro x _
      simp [array, ite_mul]
    _ = _ := by
      unfold walsh
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      have he : ((0, j, x, 0) : Space V) = (0, j, 0, 0) + left x := by simp [left]
      rw [he, char_add]
      change a x * (char u (0, j, 0, 0) * char u (left x)) =
        char u (0, j, 0, 0) * (a x * char u (left x))
      ring

private theorem right_corner (a : V → ℤ) (u : Form (Space V)) (j : F) :
    ∑ x : V, ∑ y : V, array a (1, j, x, y) * char u (1, j, x, y) =
      (parity j * char u (1, j, 0, 0)) * walsh a (u.comp right) := by
  rw [Finset.sum_comm]
  calc
    _ = ∑ y : V, (parity j * a y) * char u (1, j, 0, y) := by
      apply Finset.sum_congr rfl
      intro y _
      simp [array, ite_mul]
    _ = _ := by
      unfold walsh
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro y _
      have he : ((1, j, 0, y) : Space V) = (1, j, 0, 0) + right y := by simp [right]
      rw [he, char_add]
      change parity j * a y * (char u (1, j, 0, 0) * char u (right y)) =
        parity j * char u (1, j, 0, 0) * (a y * char u (right y))
      ring

theorem walsh_array (a : V → ℤ) (u : Form (Space V)) :
    walsh (array a) u =
      (1 + char u secondAxis) * walsh a (u.comp left) +
        char u firstAxis * (1 - char u secondAxis) * walsh a (u.comp right) := by
  conv_lhs => rw [walsh]
  simp only [Fintype.sum_prod_type, sum_bits, left_corner, right_corner]
  have hzero : ((0, 0, 0, 0) : Space V) = 0 := rfl
  have hone : ((1, 1, 0, 0) : Space V) = firstAxis + secondAxis := by
    simp [firstAxis, secondAxis]
  rw [hzero, char_zero, hone, char_add]
  change
    1 * walsh a (u.comp left) + char u secondAxis * walsh a (u.comp left) +
      ((parity 0 * char u firstAxis) * walsh a (u.comp right) +
        (parity 1 * (char u firstAxis * char u secondAxis)) * walsh a (u.comp right)) = _
  norm_num [parity]
  ring

theorem array_flat {a : V → ℤ} {m : ℤ} (ha : Flat a m) : Flat (array a) (2 * m) := by
  intro u
  rw [walsh_array]
  by_cases h : u secondAxis = 0
  · rw [char_of_zero h]
    have he : (1 + 1) * walsh a (u.comp left) +
        char u firstAxis * (1 - 1) * walsh a (u.comp right) = 2 * walsh a (u.comp left) := by ring
    rw [he, abs_mul, show |(2 : ℤ)| = 2 by decide, ha]
  · rw [char_of_ne h]
    have he : (1 + -1) * walsh a (u.comp left) +
        char u firstAxis * (1 - -1) * walsh a (u.comp right) =
        char u firstAxis * (2 * walsh a (u.comp right)) := by ring
    rw [he, abs_mul, char_abs, one_mul, abs_mul, show |(2 : ℤ)| = 2 by decide, ha]

theorem finrank_space : Module.finrank F (Space V) = 2 + 2 * Module.finrank F V := by
  simp only [Space, Module.finrank_prod, Module.finrank_self]
  omega

end Join
end Tarannikov

