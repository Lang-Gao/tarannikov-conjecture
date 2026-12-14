import Tarannikov.Basic
import Mathlib.Algebra.Module.PUnit
import Mathlib.LinearAlgebra.Dimension.Constructions

noncomputable section
open scoped Classical
open Module
namespace Tarannikov.Centre.Join

variable {V W : Type} [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]

abbrev Space (V W : Type) := F × V × W

def axis : Space V W := (1,0,0)

def left : V →ₗ[F] Space V W where
  toFun x := (0,x,0)
  map_add' _ _ := by simp
  map_smul' _ _ := by simp

def right : W →ₗ[F] Space V W where
  toFun x := (0,0,x)
  map_add' _ _ := by simp
  map_smul' _ _ := by simp

def flip (i : F) : ℤ := if i = 0 then 1 else -1

/-- A single new splitting bit. At the two common vertices the coefficients add
or subtract, so the centre is the sum of the child centres. -/
def array (a : V → ℤ) (b : W → ℤ) (z : Space V W) : ℤ :=
  (if z.2.2 = 0 then a z.2.1 else 0) + (if z.2.1 = 0 then flip z.1 * b z.2.2 else 0)

omit [Module F V] [Module F W] in
theorem at_zero (a : V → ℤ) (b : W → ℤ) : array a b 0 = a 0 + b 0 := by simp [array, flip]

omit [Module F V] [Module F W] in
theorem peak {a : V → ℤ} {b : W → ℤ} (ha : 0 ≤ a 0) (hb : 0 ≤ b 0)
    (hu : ∀ x, |a x| ≤ max 1 (a 0)) (hv : ∀ y, |b y| ≤ max 1 (b 0)) :
    ∀ z, |array a b z| ≤ max 1 (array a b 0) := by
  rintro ⟨i,x,y⟩
  rw [at_zero]
  have hi : |flip i| = 1 := by rcases bit i with rfl|rfl <;> decide
  by_cases hx : x = 0
  · subst x
    by_cases hy : y = 0
    · subst y
      simpa only [array, if_pos rfl, flip, mul_one, one_mul] using
        (calc
          |a 0 + flip i * b 0| ≤ |a 0| + |flip i * b 0| := abs_add_le _ _
          _ = a 0 + b 0 := by rw [abs_mul, hi, one_mul, abs_of_nonneg ha, abs_of_nonneg hb]
          _ ≤ max 1 (a 0 + b 0) := le_max_right _ _)
    · simp only [array, if_neg hy, if_true, if_pos rfl, zero_add, abs_mul, hi, one_mul]
      have := hv y
      omega
  · by_cases hy : y = 0
    · simp only [array, if_pos hy, if_neg hx, add_zero]
      have := hu x
      omega
    · simp [array, hx, hy]

theorem spans {a : V → ℤ} {b : W → ℤ} (ha : Submodule.span F (supp a) = ⊤)
    (hb : Submodule.span F (supp b) = ⊤) (hs : ∃ y, y ∈ supp b) :
    Submodule.span F (supp (array a b)) = ⊤ := by
  let L := Submodule.span F (supp (array a b))
  have hl : Submodule.span F (supp a) ≤ L.comap left := by
    apply Submodule.span_le.mpr
    intro x hx
    change ((0,x,0) : Space V W) ∈ L
    exact Submodule.subset_span ⟨fun he => hx.1 (congrArg (fun z : Space V W => z.2.1) he),
      by simpa [array, hx.1] using hx.2⟩
  have hr : Submodule.span F (supp b) ≤ L.comap right := by
    apply Submodule.span_le.mpr
    intro y hy
    change ((0,0,y) : Space V W) ∈ L
    exact Submodule.subset_span ⟨fun he => hy.1 (congrArg (fun z : Space V W => z.2.2) he),
      by simpa [array, flip, hy.1] using hy.2⟩
  have hu : (axis : Space V W) ∈ L := by
    obtain ⟨y,hy⟩ := hs
    have h1 : ((1,0,y) : Space V W) ∈ L := by
      exact Submodule.subset_span ⟨fun he => one_ne_zero (congrArg Prod.fst he),
        by simpa [array, flip, hy.1] using hy.2⟩
    have h2 : ((0,0,y) : Space V W) ∈ L := hr (Submodule.subset_span hy)
    simpa [axis, self_zero] using L.add_mem h1 h2
  rw [ha] at hl
  rw [hb] at hr
  apply top_unique
  rintro ⟨i,x,y⟩ _
  have hh := L.add_mem (L.add_mem (L.smul_mem i hu)
    (hl (Submodule.mem_top : x ∈ (⊤ : Submodule F V))))
    (hr (Submodule.mem_top : y ∈ (⊤ : Submodule F W)))
  change i • axis + left x + right y ∈ L at hh
  simpa [axis, left, right] using hh

variable [Fintype V] [Fintype W]

private theorem layer (a : V → ℤ) (b : W → ℤ) (u : Form (Space V W)) (i : F) :
    ∑ x : V, ∑ y : W, array a b (i,x,y) * char u (i,x,y) =
      char u (i,0,0) * walsh a (u.comp left) +
      (flip i * char u (i,0,0)) * walsh b (u.comp right) := by
  simp only [array, add_mul, Finset.sum_add_distrib]
  congr 1
  · calc
      _ = ∑ x, a x * char u (i,x,0) := by
        apply Finset.sum_congr rfl
        intro x _
        simp [ite_mul]
      _ = _ := by
        unfold walsh
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro x _
        have he : ((i,x,0) : Space V W) = (i,0,0) + left x := by simp [left]
        rw [he, char_add]
        change a x * (char u (i,0,0) * char u (left x)) =
          char u (i,0,0) * (a x * char u (left x))
        ring
  · rw [Finset.sum_comm]
    calc
      _ = ∑ y, (flip i * b y) * char u (i,0,y) := by
        apply Finset.sum_congr rfl
        intro y _
        simp [ite_mul]
      _ = _ := by
        unfold walsh
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro y _
        have he : ((i,0,y) : Space V W) = (i,0,0) + right y := by simp [right]
        rw [he, char_add]
        change flip i * b y * (char u (i,0,0) * char u (right y)) =
          flip i * char u (i,0,0) * (b y * char u (right y))
        ring

theorem transforms (a : V → ℤ) (b : W → ℤ) (u : Form (Space V W)) :
    walsh (array a b) u = (1 + char u axis)*walsh a (u.comp left) +
      (1 - char u axis)*walsh b (u.comp right) := by
  conv_lhs => rw [walsh]
  simp only [Fintype.sum_prod_type, layer]
  have hsum (f : F → ℤ) : ∑ i, f i = f 0 + f 1 := Fin.sum_univ_two f
  rw [hsum, show ((0,0,0) : Space V W) = 0 from rfl, char_zero]
  norm_num [axis, flip]
  ring

theorem flat {m : ℤ} {a : V → ℤ} {b : W → ℤ} (ha : Flat a m) (hb : Flat b m) :
    Flat (array a b) (2*m) := by
  intro u
  rw [transforms]
  by_cases hu : u axis = 0
  · rw [char_of_zero hu, sub_self, zero_mul, add_zero, abs_mul, ha]
    norm_num
  · rw [char_of_ne hu]
    have he : (1 : ℤ) - -1 = 2 := by decide
    rw [add_neg_cancel, zero_mul, zero_add, he, abs_mul, hb]
    norm_num

end Tarannikov.Centre.Join
