import Tarannikov.Basic

noncomputable section
open scoped Classical
open Module
namespace Tarannikov
variable {V : Type} [AddCommGroup V] [Module F V]

namespace Piece

variable {a : V → ℤ}

def part (P : Piece a) (u : Form V) : ℤ := ∑ x ∈ P.C, a x * char u x

def energy (P : Piece a) : ℤ := ∑ x ∈ P.C, (a x)^2

theorem energy_ge_card (P : Piece a) : (P.C.card : ℤ) ≤ P.energy := by
  unfold energy
  calc
    _ = ∑ _ ∈ P.C, (1 : ℤ) := by simp
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro x hx
      have hn := (P.inside x hx).2
      have hp : (0 : ℤ) < (a x)^2 := sq_pos_of_ne_zero hn
      omega

theorem energy_pos (P : Piece a) : 0 < P.energy := by
  obtain ⟨x, hx, -⟩ := P.edge
  have hp : 0 < P.C.card := Finset.card_pos.mpr ⟨x,hx⟩
  exact lt_of_lt_of_le (by exact_mod_cast hp) P.energy_ge_card

theorem part_translate (P : Piece a) (v : Form V) (t : V) (ht : t ∈ P.T) :
    P.part v = char P.u t * char v t * P.part v := by
  unfold part
  rw [Finset.mul_sum]
  apply Finset.sum_bij (fun x _ => x+t)
  · exact fun x hx => (P.acts x hx t ht).1
  · intro x _ y _ he
    exact add_right_cancel he
  · intro x hx
    exact ⟨x+t,(P.acts x hx t ht).1,self_cancel _ _⟩
  · intro x hx
    rw [(P.acts x hx t ht).2, char_add]
    have hs := char_self P.u t
    have hv := char_self v t
    calc
      _ = (char P.u t * char P.u t) * (char v t * char v t) * (a x * char v x) := by rw [hs, hv]; ring
      _ = _ := by ring

theorem part_off (P : Piece a) (v : Form V) (hv : v ∉ cell P.T P.u) : P.part v = 0 := by
  change ¬∀ t ∈ P.T, v t = P.u t at hv
  push_neg at hv
  obtain ⟨t,ht,hn⟩ := hv
  have hs : char P.u t * char v t = -1 := by
    unfold char
    rcases bit (P.u t) with h | h <;> rcases bit (v t) with g | g <;>
      norm_num [h, g] at hn ⊢
  have e := P.part_translate v t ht
  rw [hs,neg_one_mul] at e
  omega

theorem part_invariant (P Q : Piece a) (dis : Disjoint P.C Q.C)
    (u v : Form V) (hv : v ∈ Q.M) : P.part (u+v) = P.part u := by
  unfold part
  refine Finset.sum_congr rfl ?_
  intro x hx
  have e := Q.outside x (P.inside x hx) (Finset.disjoint_left.mp dis hx) v hv
  rw [char_dual_add, char_of_zero e, mul_one]

variable [Fintype V]

theorem rest_shift (P : Piece a) (u v : Form V) (hv : v ∈ P.M) :
    walsh a (u+v) - walsh a u = P.part (u+v) - P.part u := by
  symm
  unfold walsh part
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_subset (Finset.subset_univ _)
  intro x _ hx
  by_cases hz : x = 0
  · simp [hz]
  by_cases h : a x = 0
  · simp [h]
  rw [char_dual_add, char_of_zero (P.outside x ⟨hz,h⟩ hx v hv), mul_one, sub_self]

omit [Fintype V] in
theorem act_sign (P : Piece a) {u : Form V} (hu : u ∈ cell P.T P.u)
    {x : V} (hx : x ∈ P.C) (t : V) (ht : t ∈ P.T) :
    a (x+t) * char u (x+t) = a x * char u x := by
  have he : char u t = char P.u t := by simp only [char,hu t ht]
  rw [(P.acts x hx t ht).2, char_add, he]
  calc
    _ = char P.u t * char P.u t * (a x * char u x) := by ring
    _ = _ := by rw [char_self,one_mul]

theorem fiber_sum (P : Piece a) {u : Form V} (hu : u ∈ cell P.T P.u)
    {x : V} (hx : x ∈ P.C) :
    (∑ y ∈ P.C, if ∀ v ∈ P.M, v y = v x then a y * char u y else 0) =
      Fintype.card ↥P.T * (a x * char u x) := by
  rw [← Finset.sum_filter]
  symm
  calc
    _ = ∑ _ : P.T, a x * char u x := by simp
    _ = _ := by
      apply Finset.sum_bij (fun t _ => x+t.val)
      · intro t _
        apply Finset.mem_filter.mpr
        refine ⟨(P.acts x hx t t.property).1, ?_⟩
        intro v hv
        rw [map_add,P.perp t t.property v hv,add_zero]
      · intro t _ t' _ he
        exact Subtype.ext (add_left_cancel he)
      · intro y hy
        obtain ⟨hy,he⟩ := Finset.mem_filter.mp hy
        exact ⟨⟨y+x, P.same y hy x hx he⟩, Finset.mem_univ _, by
          change x+(y+x) = y
          rw [add_comm x (y+x), self_cancel]⟩
      · intro t _
        exact (P.act_sign hu hx t t.property).symm

variable [Fintype (Form V)]

omit [Fintype V] in
theorem gram (P : Piece a) (x y : V) :
    ∑ v : P.M, char v.val y * char v.val x =
      if ∀ v ∈ P.M, v y = v x then (Fintype.card ↥P.M : ℤ) else 0 := by
  by_cases h : ∀ v ∈ P.M, v y = v x
  · rw [if_pos h]
    have ones : ∀ v : P.M, char v.val y * char v.val x = 1 := by
      intro v
      have e : char v.val y = char v.val x := by simp only [char, h v v.property]
      rw [e,char_self]
    simp [ones]
  rw [if_neg h]
  push_neg at h
  obtain ⟨w,hw,hne⟩ := h
  have hs : char w y * char w x = -1 := by
    unfold char
    rcases bit (w y) with h | h <;> rcases bit (w x) with g | g <;>
      norm_num [h,g] at hne ⊢
  apply shifted_sum_zero (fun v : P.M => char v.val y * char v.val x) ⟨w,hw⟩
  intro v
  change char (v.val + w) y * char (v.val + w) x = _
  rw [char_dual_add, char_dual_add]
  calc
    _ = (char w y * char w x) * (char v.val y * char v.val x) := by ring
    _ = _ := by rw [hs,neg_one_mul]

omit [Fintype V] [Fintype (Form V)] in
theorem part_shift_formula (P : Piece a) (u : Form V) (v : P.M) :
    P.part (u + v.val) = ∑ y ∈ P.C, (a y * char u y) * char v.val y := by
  simp only [part, char_dual_add, mul_assoc]

omit [Fintype V] in
theorem part_mean (P : Piece a) (u : Form V) :
    ∑ v : P.M, P.part (u + v.val) = 0 := by
  simp only [part_shift_formula]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro x hx
  obtain ⟨w,hw,hwn⟩ := P.visible x hx
  rw [← Finset.mul_sum]
  suffices (∑ v : P.M, char v.val x) = 0 by rw [this,mul_zero]
  apply shifted_sum_zero (fun v : P.M => char v.val x) ⟨w,hw⟩
  intro v
  change char (v.val + w) x = _
  rw [char_dual_add, char_of_ne hwn, mul_neg_one]

theorem part_coefficient (P : Piece a) {u : Form V} (hu : u ∈ cell P.T P.u)
    {x : V} (hx : x ∈ P.C) :
    ∑ v : P.M, P.part (u+v.val) * char v.val x =
      (Fintype.card ↥P.M : ℤ) * (Fintype.card ↥P.T * (a x * char u x)) := by
  simp only [part_shift_formula, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]
  rw [← P.fiber_sum hu hx, Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro y _
  rw [← Finset.mul_sum, ← Finset.mul_sum, P.gram]
  split <;> ring

theorem part_second (P : Piece a) {u : Form V} (hu : u ∈ cell P.T P.u) :
    ∑ v : P.M, (P.part (u+v.val))^2 =
      (Fintype.card ↥P.M : ℤ) * (Fintype.card ↥P.T * P.energy) := by
  calc
    _ = ∑ v : P.M, ∑ x ∈ P.C, (a x * char u x) * (P.part (u+v.val) * char v.val x) := by
      refine Finset.sum_congr rfl ?_
      intro v _
      rw [sq]
      conv_lhs => lhs; rw [part_shift_formula]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl ?_
      intro x _
      ring
    _ = _ := by
      rw [Finset.sum_comm, energy, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro x hx
      rw [← Finset.mul_sum, P.part_coefficient hu hx]
      calc
        _ = (char u x * char u x) *
          ((Fintype.card ↥P.M : ℤ) * (Fintype.card ↥P.T * (a x)^2)) := by ring
        _ = _ := by rw [char_self, one_mul]


def rest (P : Piece a) (u : Form V) : ℤ := walsh a u - P.part u

theorem variance (P : Piece a) {u : Form V} (hu : u ∈ cell P.T P.u)
    {m : ℤ} (ha : Flat a m) :
    (Fintype.card ↥P.T : ℤ) * P.energy + (P.rest u)^2 = m^2 := by
  have he (v : P.M) :
      (P.part (u+v.val))^2 + 2 * P.rest u * P.part (u+v.val) + (P.rest u)^2 = m^2 := by
    have hv : P.part (u+v.val) + P.rest u = walsh a (u+v.val) := by
      unfold rest
      linarith [P.rest_shift u v v.property]
    calc
      _ = (P.part (u+v.val) + P.rest u)^2 := by ring
      _ = m^2 := by rw [hv, ← sq_abs, ha]
  have eqsum := Finset.sum_congr (s₁ := Finset.univ) rfl (fun v _ => he v)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, P.part_second hu,
    ← Finset.mul_sum, P.part_mean, mul_zero, add_zero] at eqsum
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at eqsum
  rw [← mul_add] at eqsum
  exact mul_left_cancel₀ (show (Fintype.card ↥P.M : ℤ) ≠ 0 by positivity) eqsum

theorem changes (P : Piece a) {u : Form V} (hu : u ∈ cell P.T P.u) :
    ∃ v ∈ P.M, walsh a (u+v) ≠ walsh a u := by
  by_contra! hn
  have eq (v : P.M) : P.part (u+v.val) = P.part u := by
    have h := P.rest_shift u v v.property
    rw [hn v v.property, sub_self] at h
    exact sub_eq_zero.mp h.symm
  have z := P.part_mean u
  simp only [eq, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at z
  have hz := (mul_eq_zero.mp z).resolve_left (by positivity)
  have e := P.part_second hu
  simp only [eq, hz, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, Finset.sum_const_zero] at e
  have hp := P.energy_pos
  exact (show 0 < (Fintype.card ↥P.M : ℤ) * (Fintype.card ↥P.T * P.energy) by positivity).ne e

theorem cells_disjoint (P Q : Piece a) (dis : Disjoint P.C Q.C)
    {m : ℤ} (ha : Flat a m) : Disjoint (cell P.T P.u) (cell Q.T Q.u) := by
  refine Set.disjoint_left.mpr ?_
  intro u hp hq
  obtain ⟨v,hv,hn⟩ := P.changes hp
  obtain ⟨w,hw,hk⟩ := Q.changes hq
  have e := P.rest_shift (u+w) v hv
  rw [add_right_comm u w v, P.part_invariant Q dis (u+v) w hw,
    P.part_invariant Q dis u w hw, ← P.rest_shift u v hv] at e
  have hs := ha u
  have ht := ha (u+v)
  have hr := ha (u+w)
  have hg := ha (u+v+w)
  have ht' := (abs_eq_abs.mp (ht.trans hs.symm)).resolve_left hn
  have hr' := (abs_eq_abs.mp (hr.trans hs.symm)).resolve_left hk
  have hg' := abs_eq_abs.mp (hg.trans hs.symm)
  rcases hg' with hg' | hg' <;> omega

end Piece
end Tarannikov
