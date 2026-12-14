import Tarannikov.Packing

/- The deletion argument of Tarannikov.Packing, allowing unequal codimensions
and retaining the cardinality of the family. -/
noncomputable section
open scoped Classical
open Module
namespace Tarannikov.Centre
variable {V ι : Type} [AddCommGroup V] [Module F V]

private theorem cell_conflict {A B : Submodule F V} {u v : Form V}
    (hd : Disjoint (cell A u) (cell B v)) :
    ∃ x ∈ A ⊓ B, u x ≠ v x := by
  by_contra! he
  have h : u - v ∈ (A ⊓ B).dualAnnihilator := by
    rw [Submodule.mem_dualAnnihilator]
    intro x hx
    exact sub_eq_zero.mpr (he x hx)
  rw [Subspace.dualAnnihilator_inf_eq, Submodule.mem_sup] at h
  obtain ⟨a, ha, b, hb, hab⟩ := h
  have hv : u - a = v + b := by
    calc
      u - a = v + (u - v) - a := by abel
      _ = v + (a + b) - a := by rw [hab]
      _ = v + b := by abel
  have hu : u - a ∈ cell A u := by
    intro x hx
    change u x - a x = u x
    simp [(Submodule.mem_dualAnnihilator a).mp ha x hx]
  have hw : u - a ∈ cell B v := by
    rw [hv]
    intro x hx
    change v x + b x = v x
    simp [(Submodule.mem_dualAnnihilator b).mp hb x hx]
  exact Set.disjoint_left.mp hd hu hw

private theorem bound_cell_count [Finite V] (s : Finset ι) (T : ι → Submodule F V)
    (u : ι → Form V) (d : ℕ) (hd : ∀ i ∈ s, finrank F (T i) ≤ d)
    (disj : ∀ i ∈ s, ∀ j ∈ s, i ≠ j →
      Disjoint (cell (T i) (u i)) (cell (T j) (u j))) :
    s.card ≤ 2 ^ d := by
  let n := finrank F V
  by_cases hs : s.Nonempty
  · haveI : Finite (Form V) := Module.finite_of_finite F
    letI : Fintype (Form V) := Fintype.ofFinite _
    let C : ι → Finset (Form V) := fun i => Finset.univ.filter (· ∈ cell (T i) (u i))
    have hC (i) : (C i).card = 2 ^ (n - finrank F (T i)) := by
      let e : (C i : Type) ≃ (cell (T i) (u i)) :=
        Equiv.subtypeEquivRight fun v => by simp [C]
      rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card, Nat.card_congr e, cell_card]
    have hdC : s.toSet.PairwiseDisjoint C := by
      intro i hi j hj hij
      refine Finset.disjoint_left.mpr ?_
      intro v hvi hvj
      exact Set.disjoint_left.mp (disj i hi j hj hij)
        (Finset.mem_filter.mp hvi).2 (Finset.mem_filter.mp hvj).2
    have ht := Finset.card_le_univ (s.biUnion C)
    rw [Finset.card_biUnion hdC, Module.card_eq_pow_finrank (K := F), ZMod.card,
      Subspace.dual_finrank_eq] at ht
    have hm : s.card * 2 ^ (n - d) ≤ 2 ^ n := by
      refine le_trans ?_ ht
      calc
        s.card * 2 ^ (n - d) = ∑ _i ∈ s, 2 ^ (n - d) := by simp
        _ ≤ ∑ i ∈ s, (C i).card :=
          Finset.sum_le_sum fun i hi => by
            rw [hC]
            exact Nat.pow_le_pow_right (by decide) (Nat.sub_le_sub_left (hd i hi) n)
    have hdn : n ≤ d + (n - d) := by omega
    have hp : 2 ^ n ≤ 2 ^ d * 2 ^ (n - d) := by
      rw [← pow_add]
      exact Nat.pow_le_pow_right (by decide) hdn
    exact Nat.le_of_mul_le_mul_right (le_trans hm hp) (pow_pos (by decide) _)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hs]
    simp

private def rankPotential (h t : ℕ) : ℕ := ∑ k ∈ Finset.range h, min t (2 ^ k)

private theorem rankPotential_mono (h : ℕ) : Monotone (rankPotential h) := by
  intro t u htu
  exact Finset.sum_le_sum fun _ _ => min_le_min_right _ htu

private theorem rankPotential_step {h e t : ℕ} (eh : e ≤ h)
    (hcard : t + 1 ≤ 2 ^ e) :
    rankPotential h t + (h - e) ≤ rankPotential h (t + 1) := by
  induction h with
  | zero =>
    simpa using rankPotential_mono 0 (Nat.le_succ t)
  | succ h ih =>
    by_cases he : e ≤ h
    · have hp := ih he
      have ht : t + 1 ≤ 2 ^ h :=
        le_trans hcard (Nat.pow_le_pow_right (by decide) he)
      simp only [rankPotential, Finset.sum_range_succ, min_eq_left ht,
        min_eq_left (Nat.le_trans (Nat.le_succ _) ht)] at hp ⊢
      omega
    · have heq : e = h + 1 := by omega
      simpa [heq] using rankPotential_mono (h + 1) (Nat.le_succ t)

private theorem rankPotential_lt_pow (h t : ℕ) : rankPotential h t < 2 ^ h := by
  induction h with
  | zero => simp [rankPotential]
  | succ h ih =>
    have hm : min t (2 ^ h) ≤ 2 ^ h := min_le_right _ _
    simp only [rankPotential, Finset.sum_range_succ, pow_succ] at ih ⊢
    omega

private theorem variable_packing_aux [Finite V] (h t : ℕ) (s : Finset ι)
    (T : ι → Submodule F V) (u : ι → Form V) (hcard : s.card = t)
    (hd : ∀ i ∈ s, finrank F (T i) ≤ h)
    (disj : ∀ i ∈ s, ∀ j ∈ s, i ≠ j →
      Disjoint (cell (T i) (u i)) (cell (T j) (u j))) :
    finrank F ↥(s.sup T) ≤ rankPotential h t := by
  induction t generalizing s with
  | zero =>
    rw [Finset.card_eq_zero.mp hcard]
    simp [rankPotential]
  | succ t ih =>
    have hs : s.Nonempty := Finset.card_pos.mp (by omega)
    let R : ι → Submodule F V := fun i => T i ⊓ (s.erase i).sup T
    have hdisj : ∀ i ∈ s, ∀ j ∈ s, i ≠ j →
        Disjoint (cell (R i) (u i)) (cell (R j) (u j)) := by
      intro i hi j hj hij
      obtain ⟨x, hx, hne⟩ := cell_conflict (disj i hi j hj hij)
      refine Set.disjoint_left.mpr ?_
      intro w hwi hwj
      have hxi : x ∈ R i := ⟨hx.1,
        (Finset.le_sup (f := T) (Finset.mem_erase.mpr ⟨hij.symm, hj⟩)) hx.2⟩
      have hxj : x ∈ R j := ⟨hx.2,
        (Finset.le_sup (f := T) (Finset.mem_erase.mpr ⟨hij, hi⟩)) hx.1⟩
      exact hne ((hwi x hxi).symm.trans (hwj x hxj))
    obtain ⟨i, hi, himax⟩ := Finset.exists_mem_eq_sup s hs (fun i => finrank F (R i))
    have hc : t + 1 ≤ 2 ^ finrank F (R i) := by
      rw [← hcard]
      exact bound_cell_count s R u _ (fun j hj => himax ▸ Finset.le_sup (f := fun k => finrank F (R k)) hj) hdisj
    have hiR : finrank F (R i) ≤ h := by
      exact (Submodule.finrank_mono inf_le_left).trans (hd i hi)
    have hErase : (s.erase i).card = t := by
      rw [Finset.card_erase_of_mem hi, hcard]
      simp
    have hPrevious := ih (s.erase i) hErase
      (fun j hj => hd j (Finset.mem_of_mem_erase hj))
      (fun j hj k hk hjk => disj j (Finset.mem_of_mem_erase hj) k (Finset.mem_of_mem_erase hk) hjk)
    have hadd := Submodule.finrank_sup_add_finrank_inf_eq (T i) ((s.erase i).sup T)
    have hsEq : T i ⊔ (s.erase i).sup T = s.sup T := by
      rw [← Finset.sup_insert, Finset.insert_erase hi]
    rw [hsEq, ← show R i = T i ⊓ (s.erase i).sup T from rfl] at hadd
    have hstep := rankPotential_step hiR hc
    have hlen := hd i hi
    omega


private theorem rankPotential_slope (k j t : ℕ) :
    rankPotential (k + j) t < j*t + 2^k := by
  induction j with
  | zero => simpa using rankPotential_lt_pow k t
  | succ j ih =>
    have hb : min t (2^(k+j)) ≤ t := min_le_left _ _
    simp only [rankPotential, ← Nat.add_assoc, Finset.sum_range_succ, Nat.succ_mul] at ih ⊢
    omega

theorem variable_packing [Finite V] (s : Finset ι) (T : ι → Submodule F V)
    (u : ι → Form V) (k j : ℕ) (hd : ∀ i ∈ s, finrank F (T i) ≤ k+j)
    (disj : ∀ i ∈ s, ∀ i' ∈ s, i ≠ i' →
      Disjoint (cell (T i) (u i)) (cell (T i') (u i'))) :
    finrank F ↥(s.sup T) < j*s.card + 2^k :=
  lt_of_le_of_lt (variable_packing_aux (k+j) s.card s T u rfl hd disj)
    (rankPotential_slope k j s.card)

end Tarannikov.Centre
