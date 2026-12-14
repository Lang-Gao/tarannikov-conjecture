import Tarannikov.Piece
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

noncomputable section
open scoped Classical
open Module

namespace Tarannikov
namespace Triangle

variable {V : Type} [AddCommGroup V] [Module F V]

def Connected (C B : Finset V) : Prop :=
  ∀ K : Set V, (∃ p ∈ B, p ∈ K) → (∃ q ∈ B, q ∉ K) →
    ∃ p ∈ B, p ∈ K ∧ ∃ q ∈ B, q ∉ K ∧ moves C ⊥ p q ∧ moves C ⊥ q p

private theorem connected_singleton (C : Finset V) (p : V) : Connected C {p} := by
  intro K hp hq
  rcases hp with ⟨x, hx, hxK⟩
  rcases hq with ⟨y, hy, hyK⟩
  simp only [Finset.mem_singleton] at hx hy
  exact (hyK (hy.trans hx.symm ▸ hxK)).elim

private theorem connected_insert {C B : Finset V} {p q : V} (hB : Connected C B)
    (hp : p ∈ B) (hpq : moves C ⊥ p q) (hqp : moves C ⊥ q p) :
    Connected C (insert q B) := by
  intro K h₁ h₂
  by_cases hqin : q ∈ K
  · have ⟨y, hy, hyK⟩ := h₂
    have hyB : y ∈ B := (Finset.mem_insert.mp hy).resolve_left (fun e => hyK (e ▸ hqin))
    by_cases hpin : p ∈ K
    · obtain ⟨x, hx, hxK, z, hz, hzK, hxz, hzx⟩ := hB K ⟨p, hp, hpin⟩ ⟨y, hyB, hyK⟩
      exact ⟨x, Finset.mem_insert_of_mem hx, hxK, z, Finset.mem_insert_of_mem hz, hzK, hxz, hzx⟩
    · exact ⟨q, Finset.mem_insert_self _ _, hqin, p, Finset.mem_insert_of_mem hp, hpin, hqp, hpq⟩
  · have ⟨x, hx, hxK⟩ := h₁
    have hxB : x ∈ B := (Finset.mem_insert.mp hx).resolve_left (fun e => hqin (e ▸ hxK))
    by_cases hpin : p ∈ K
    · exact ⟨p, Finset.mem_insert_of_mem hp, hpin, q, Finset.mem_insert_self _ _, hqin, hpq, hqp⟩
    · obtain ⟨z, hz, hzK, y, hy, hyK, hzy, hyz⟩ := hB K ⟨x, hxB, hxK⟩ ⟨p, hp, hpin⟩
      exact ⟨z, Finset.mem_insert_of_mem hz, hzK, y, Finset.mem_insert_of_mem hy, hyK, hzy, hyz⟩

theorem rank_insert [FiniteDimensional F V] {B : Finset V} {q : V}
    (hq : q ∉ Submodule.span F (B : Set V)) :
    rnk ((insert q B : Finset V) : Set V) = rnk (B : Set V) + 1 := by
  let H := Submodule.span F (B : Set V)
  have hd : Disjoint H (Submodule.span F {q}) := Submodule.disjoint_span_singleton_of_not_mem hq
  have h0 : q ≠ 0 := fun h => hq (h ▸ H.zero_mem)
  have hm := Submodule.finrank_sup_add_finrank_inf_eq H (Submodule.span F {q})
  rw [hd.eq_bot, finrank_bot, add_zero, finrank_span_singleton h0] at hm
  unfold rnk
  rw [Finset.coe_insert, Submodule.span_insert, sup_comm]
  exact hm

/-- Differences from q in its new layer span the old subspace. -/
private theorem layer_count {B C : Finset V} {p q : V} (hB : Connected C B)
    (hp : p ∈ B) (hq : q ∈ C) (hpq : moves C ⊥ p q) :
    rnk (B : Set V) + 1 ≤ (C.filter fun y => y + q ∈ Submodule.span F (B : Set V)).card := by
  let H := Submodule.span F (B : Set V)
  let L := C.filter fun y => y + q ∈ H
  change finrank F H + 1 ≤ L.card
  let D := (L.erase q).image fun y => y + q
  let W := Submodule.span F (D : Set V)
  have hqL : q ∈ L := Finset.mem_filter.mpr ⟨hq, by rw [ZModModule.add_self]; exact H.zero_mem⟩
  have diff_mem (y : V) (hy : y ∈ L) : y + q ∈ W := by
    by_cases h : y = q
    · rw [h, ZModModule.add_self]
      exact W.zero_mem
    · exact Submodule.subset_span (Finset.mem_image_of_mem _ (Finset.mem_erase.mpr ⟨h, hy⟩))
  -- A shear hitting any point of this layer puts its axis in the difference span.
  have axis_mem {b y : V} {u : Form V} (hb : b ∈ B) (hy : y ∈ L)
      (huC : ∀ z ∈ C, u z ≠ 0 → z + b ∈ C) (huy : u y ≠ 0) : b ∈ W := by
    obtain ⟨hyC, hyH⟩ := Finset.mem_filter.mp hy
    have hybH : y + b + q ∈ H := by
      rw [add_right_comm]
      exact H.add_mem hyH (Submodule.subset_span hb)
    have hybL : y + b ∈ L := Finset.mem_filter.mpr ⟨huC y hyC huy, hybH⟩
    have hm := W.add_mem (diff_mem _ hybL) (diff_mem _ hy)
    have he : (y + b + q) + (y + q) = b := by
      calc
        _ = b + ((y + y) + (q + q)) := by abel
        _ = b := by simp [ZModModule.add_self]
    rwa [he] at hm
  have hpW : p ∈ W := by
    obtain ⟨u, _, huq, _, huC⟩ := hpq
    exact axis_mem hp hqL huC huq
  -- An axis hitting another axis in W must hit some point of the layer.
  have axis_mem_of_hit {b c : V} (hb : b ∈ B) (hc : c ∈ W)
      (hbc : moves C ⊥ b c) : b ∈ W := by
    obtain ⟨u, _, huc, _, huC⟩ := hbc
    by_contra hn
    have hz (y : V) (hy : y ∈ L) : u y = 0 := by
      by_contra huy
      exact hn (axis_mem hb hy huC huy)
    have hk : W ≤ LinearMap.ker u := Submodule.span_le.mpr (by
      intro z hzD
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp (show z ∈ D from hzD)
      change u (y + q) = 0
      simp [hz y (Finset.mem_of_mem_erase hy), hz q hqL])
    exact huc (hk hc)
  have hBW : (B : Set V) ⊆ W := by
    intro b hb
    by_contra hn
    obtain ⟨c, _, hc, d, hd, hdW, _, hdc⟩ := hB (W : Set V) ⟨p, hp, hpW⟩ ⟨b, hb, hn⟩
    exact hdW (axis_mem_of_hit hd hc hdc)
  have hWH : W ≤ H := Submodule.span_le.mpr (by
    intro z hz
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp (show z ∈ D from hz)
    exact (Finset.mem_filter.mp (Finset.mem_of_mem_erase hy)).2)
  have he : H = W := le_antisymm (Submodule.span_le.mpr hBW) hWH
  have hdim : finrank F H ≤ (L.erase q).card := by
    rw [he]
    exact (finrank_span_finset_le_card D).trans Finset.card_image_le
  exact (Nat.add_le_add_right hdim 1).trans_eq (Finset.card_erase_add_one hqL)

private theorem layer_disjoint {B C : Finset V} {q : V}
    (hq : q ∉ Submodule.span F (B : Set V)) :
    Disjoint (C.filter fun y => y ∈ Submodule.span F (B : Set V))
      (C.filter fun y => y + q ∈ Submodule.span F (B : Set V)) := by
  let H := Submodule.span F (B : Set V)
  refine Finset.disjoint_left.mpr (fun y hy hyq => hq ?_)
  have hyH : y ∈ H := (Finset.mem_filter.mp hy).2
  have hyqH : y + q ∈ H := (Finset.mem_filter.mp hyq).2
  have he : y + (y + q) = q := by rw [← add_assoc, ZModModule.add_self, zero_add]
  rw [← he]
  exact H.add_mem hyH hyqH

/-- A connected basis can be enlarged one vector at a time. Its successive
layers contain at least one, two, and so on, points of C. -/
theorem count [FiniteDimensional F V] (C : Finset V) {x : V}
    (hx : x ∈ C) (hx0 : x ≠ 0)
    (extend : ∀ B : Finset V, B ⊆ C → B.Nonempty → rnk (B : Set V) < rnk (C : Set V) →
      ∃ q ∈ C, q ∉ Submodule.span F (B : Set V) ∧
        ∃ p ∈ B, moves C ⊥ p q ∧ moves C ⊥ q p) :
    rnk (C : Set V) * (rnk (C : Set V) + 1) ≤ 2 * C.card := by
  have hprefix (k : ℕ) (hk : k < rnk (C : Set V)) :
      ∃ B : Finset V, B ⊆ C ∧ B.Nonempty ∧ Connected C B ∧ rnk (B : Set V) = k + 1 ∧
        (k + 1) * (k + 1 + 1) ≤ 2 * (C.filter fun y => y ∈ Submodule.span F (B : Set V)).card := by
    induction k with
    | zero =>
      refine ⟨{x}, Finset.singleton_subset_iff.mpr hx, ⟨x, Finset.mem_singleton_self _⟩,
        connected_singleton C x, ?_, ?_⟩
      · change finrank F (Submodule.span F (({x} : Finset V) : Set V)) = 1
        rw [Finset.coe_singleton]
        exact finrank_span_singleton hx0
      · have h₁ : 0 < (C.filter fun y => y ∈ Submodule.span F ({x} : Set V)).card :=
          Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨hx, Submodule.subset_span rfl⟩⟩
        simpa using Nat.mul_le_mul_left 2 (Nat.succ_le_of_lt h₁)
    | succ k ih =>
      obtain ⟨B, hsub, hBne, hBcon, hBr, hBc⟩ := ih (by omega)
      obtain ⟨q, hq, hqH, p, hp, hpq, hqp⟩ := extend B hsub hBne (by omega)
      refine ⟨insert q B, Finset.insert_subset_iff.mpr ⟨hq, hsub⟩,
        ⟨q, Finset.mem_insert_self _ _⟩, connected_insert hBcon hp hpq hqp, ?_, ?_⟩
      · rw [rank_insert hqH, hBr]
      · let H := Submodule.span F (B : Set V)
        let H' := Submodule.span F ((insert q B : Finset V) : Set V)
        let L := C.filter fun y => y + q ∈ H
        let I := C.filter fun y => y ∈ H
        let I' := C.filter fun y => y ∈ H'
        have hd : Disjoint I L := layer_disjoint hqH
        have hHH' : H ≤ H' := Submodule.span_mono (by
          intro z hz
          exact Finset.mem_insert_of_mem hz)
        have hqH' : q ∈ H' := Submodule.subset_span (Finset.mem_insert_self _ _)
        have hu : I ∪ L ⊆ I' := by
          intro y hy
          rcases Finset.mem_union.mp hy with hI | hL
          · obtain ⟨hyC, hyH⟩ := Finset.mem_filter.mp hI
            exact Finset.mem_filter.mpr ⟨hyC, hHH' hyH⟩
          · obtain ⟨hyC, hyqH⟩ := Finset.mem_filter.mp hL
            have hm := H'.add_mem (hHH' hyqH) hqH'
            rw [add_assoc, ZModModule.add_self, add_zero] at hm
            exact Finset.mem_filter.mpr ⟨hyC, hm⟩
        have hl := layer_count hBcon hp hq hpq
        rw [hBr] at hl
        change k + 1 + 1 ≤ L.card at hl
        change (k + 1) * (k + 1 + 1) ≤ 2 * I.card at hBc
        change (k + 1 + 1) * (k + 1 + 1 + 1) ≤ 2 * I'.card
        calc
          (k + 1 + 1) * (k + 1 + 1 + 1) = (k + 1) * (k + 1 + 1) + 2 * (k + 1 + 1) := by ring
          _ ≤ 2 * I.card + 2 * L.card := Nat.add_le_add hBc (Nat.mul_le_mul_left 2 hl)
          _ = 2 * (I ∪ L).card := by rw [Finset.card_union_of_disjoint hd, Nat.mul_add]
          _ ≤ 2 * I'.card := Nat.mul_le_mul_left 2 (Finset.card_le_card hu)
  cases hr : rnk (C : Set V) with
  | zero => simp
  | succ k =>
    obtain ⟨B, _, _, _, _, hB⟩ := hprefix k (by omega)
    exact hB.trans (Nat.mul_le_mul_left _ (Finset.card_le_card (Finset.filter_subset _ _)))

end Triangle
end Tarannikov
