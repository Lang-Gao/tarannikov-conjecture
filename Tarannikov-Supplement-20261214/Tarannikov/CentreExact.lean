import Tarannikov.CentreGrid

noncomputable section
open scoped Classical
open Module
namespace Tarannikov.Centre

/-- The sum defining capacity also has a lower-envelope representation. -/
theorem cap_minimum (h b : ℕ) (hb : b ≤ 2^h) :
    IsLeast {n : ℕ | ∃ j, 1 ≤ j ∧ j ≤ h+1 ∧ n = j*b + 2^(h+1-j) - 1} (capacity h b) := by
  constructor
  · obtain ⟨k,j,hj,hp,he⟩ := cap_line hb
    exact ⟨j,hp,by omega,by rw [show h+1-j = k by omega]; omega⟩
  · rintro n ⟨j,hp,hj,rfl⟩
    obtain ⟨V,group,linear,finite,a,ha,hc,hr⟩ := (sharp_centre h b hb).1
    letI : AddCommGroup V := group
    letI : Module F V := linear
    letI : Fintype V := finite
    have he := slope (show h+1 = h+1-j+j by omega) hp a ha
    rw [hr,hc,sub_sub_cancel] at he
    have ht : capacity h b < j*b + 2^(h+1-j) := by exact_mod_cast he
    omega

variable {V : Type} [AddCommGroup V] [Module F V] [Fintype V] [Fintype (Form V)]

/-- At positive smaller mass, every rank maximiser needs the stated precision. -/
theorem exact_grid {h b : ℕ} (f : Form V → ℤ) (hf : ∀ u, f u = 0 ∨ f u = 1)
    (hw : (2:ℤ)^(h+1) * (∑ u, f u) = (Fintype.card (Form V) : ℤ) * b)
    (hp : 0 < b) (hb : b ≤ 2^h)
    (hr : rnk {x | total f x ≠ 0} = capacity h b) : ¬onGrid h f := by
  intro hg
  obtain ⟨v,hv⟩ := hg 0
  simp only [total,char_zero,mul_one] at hv
  have hv' : (b:ℤ) = 2*v := by
    apply mul_left_cancel₀ (by positivity : (Fintype.card (Form V) : ℤ) ≠ 0)
    rw [← hw,pow_succ]
    linear_combination 2 * hv
  let c := b/2
  have hc : b = c + c := by unfold c; omega
  have hv'' : v = (c:ℤ) := by omega
  rw [hv''] at hv
  cases h with
  | zero => norm_num at hb; omega
  | succ h =>
    rw [pow_succ] at hb
    have bound := grid_bound f hf hg hv (show c ≤ 2^h by omega)
    rw [hr,hc,cap_join h c c (by omega) le_rfl (by omega)] at bound
    omega

omit [Fintype V] in
theorem complement_total (f : Form V → ℤ) (x : V) :
    total (fun u => 1 - f u) x =
      (if x = 0 then (Fintype.card (Form V) : ℤ) else 0) - total f x := by
  simp only [total,sub_mul,one_mul,Finset.sum_sub_distrib,sum_char]

omit [Fintype V] in
theorem complement_grid {D : ℕ} (f : Form V → ℤ) (hg : onGrid D f) :
    onGrid D (fun u => 1 - f u) := by
  intro x
  rw [complement_total, mul_sub]
  apply dvd_sub _ (hg x)
  split
  · exact dvd_mul_left _ _
  · simp

omit [Fintype V] in
theorem complement_rank (f : Form V → ℤ) :
    rnk {x | total (fun u => 1 - f u) x ≠ 0} = rnk {x | total f x ≠ 0} := by
  apply congrArg (fun s : Submodule F V => finrank F s)
  apply le_antisymm <;> apply Submodule.span_le.mpr <;> intro x hx <;>
    by_cases h : x = 0
  · rw [h]; exact Submodule.zero_mem _
  · apply Submodule.subset_span
    simpa only [Set.mem_setOf_eq,complement_total,if_neg h,zero_sub,neg_ne_zero] using hx
  · rw [h]; exact Submodule.zero_mem _
  · apply Submodule.subset_span
    simpa only [Set.mem_setOf_eq,complement_total,if_neg h,zero_sub,neg_ne_zero] using hx

/-- An indicator or its complement has density b / 2^D. The grid is exact. -/
def exactRanks (D b : ℕ) : Set ℕ :=
  {r | ∃ (W : Type) (_ : AddCommGroup W) (_ : Module F W) (_ : Fintype W)
      (_ : Fintype (Form W)) (f : Form W → ℤ),
    (∀ u, f u = 0 ∨ f u = 1) ∧ onGrid D f ∧ ¬onGrid (D-1) f ∧
    ((2:ℤ)^D * (∑ u, f u) = (Fintype.card (Form W) : ℤ) * b ∨
     (2:ℤ)^D * (∑ u, (1-f u)) = (Fintype.card (Form W) : ℤ) * b) ∧
    rnk {x | total f x ≠ 0} = r}

theorem sharp_exact (h b : ℕ) (hp : 0 < b) (hb : b ≤ 2^h) :
    IsGreatest (exactRanks (h+1) b) (capacity h b) := by
  constructor
  · obtain ⟨W,group,linear,finite,dual,f,hf,hg,hw,hr⟩ := (sharp_indicator h b hb).1
    exact ⟨W,group,linear,finite,dual,f,hf,hg,exact_grid f hf hw hp hb hr,Or.inl hw,hr⟩
  · rintro _ ⟨W,group,linear,finite,dual,f,hf,hg,_,hw,rfl⟩
    rcases hw with hw|hw
    · exact grid_bound f hf hg hw hb
    · rw [← complement_rank f]
      exact grid_bound _ (fun u => by rcases hf u with h|h <;> simp [h])
        (complement_grid f hg) hw hb

#print axioms cap_minimum
#print axioms exact_grid
#print axioms complement_rank
#print axioms sharp_exact

end Tarannikov.Centre
