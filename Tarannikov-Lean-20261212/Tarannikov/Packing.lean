import Tarannikov.Defs
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Prod

noncomputable section

open scoped Classical
open Module

namespace Tarannikov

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

theorem cell_card [Finite V] (T : Submodule F V) (u : Form V) :
    Nat.card (cell T u) = 2 ^ (finrank F V - finrank F T) := by
  let e : (cell T u) ≃ T.dualAnnihilator :=
    { toFun := fun v => ⟨v.val - u, (Submodule.mem_dualAnnihilator (v.val - u)).mpr
        (fun x hx => sub_eq_zero.mpr (v.property x hx))⟩
      invFun := fun w => ⟨w.val + u, fun x hx => by
        change w.val x + u x = u x
        simp [(Submodule.mem_dualAnnihilator w.val).mp w.property x hx]⟩
      left_inv := fun v => Subtype.ext (sub_add_cancel v.val u)
      right_inv := fun w => Subtype.ext (add_sub_cancel_right w.val u) }
  rw [Nat.card_congr e, Module.natCard_eq_pow_finrank (K := F), Nat.card_eq_fintype_card,
    ZMod.card 2]
  congr 1
  have eqn := Subspace.finrank_add_finrank_dualAnnihilator_eq T
  omega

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

private theorem uniform_packing_aux [Finite V] (h t : ℕ) (s : Finset ι)
    (T : ι → Submodule F V) (u : ι → Form V) (hcard : s.card = t)
    (hd : ∀ i ∈ s, finrank F (T i) = h)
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
      rw [← hd i hi]
      exact Submodule.finrank_mono inf_le_left
    have hErase : (s.erase i).card = t := by
      rw [Finset.card_erase_of_mem hi, hcard]
      simp
    have hPrevious := ih (s.erase i) hErase
      (fun j hj => hd j (Finset.mem_of_mem_erase hj))
      (fun j hj k hk hjk => disj j (Finset.mem_of_mem_erase hj) k (Finset.mem_of_mem_erase hk) hjk)
    have hadd := Submodule.finrank_sup_add_finrank_inf_eq (T i) ((s.erase i).sup T)
    have hsEq : T i ⊔ (s.erase i).sup T = s.sup T := by
      rw [← Finset.sup_insert, Finset.insert_erase hi]
    rw [hsEq, hd i hi, ← show R i = T i ⊓ (s.erase i).sup T from rfl] at hadd
    have hstep := rankPotential_step hiR hc
    omega

private theorem uniform_packing [Finite V] (s : Finset ι) (T : ι → Submodule F V)
    (u : ι → Form V) (h : ℕ) (hd : ∀ i ∈ s, finrank F (T i) = h)
    (disj : ∀ i ∈ s, ∀ j ∈ s, i ≠ j →
      Disjoint (cell (T i) (u i)) (cell (T j) (u j))) :
    finrank F ↥(s.sup T) < 2 ^ h :=
  lt_of_le_of_lt (uniform_packing_aux h s.card s T u rfl hd disj) (rankPotential_lt_pow h s.card)


private theorem packing_finrank_prod [Finite V] (A : Submodule F V) (B : Submodule F F) :
    finrank F ↥(A.prod B) = finrank F A + finrank F B := by
  let e : (A × B) ≃ₗ[F] ↥(A.prod B) :=
    { toFun := fun x => ⟨(x.1.val, x.2.val), x.1.property, x.2.property⟩
      invFun := fun x => (⟨x.val.1, x.property.1⟩, ⟨x.val.2, x.property.2⟩)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  rw [← e.finrank_eq, Module.finrank_prod]

private def deficit (h : ℕ) (s : Finset ι) (T : ι → Submodule F V) : ℕ :=
  ∑ i ∈ s, (2 ^ (h - finrank F (T i)) - 1)

set_option maxHeartbeats 700000 in
private theorem split_cell [Finite V] (s : Finset ι) (T : ι → Submodule F V)
    (u : ι → Form V) (h : ℕ) (hd : ∀ j ∈ s, finrank F (T j) ≤ h)
    (disj : ∀ j ∈ s, ∀ k ∈ s, j ≠ k →
      Disjoint (cell (T j) (u j)) (cell (T k) (u k)))
    {i : ι} (hi : i ∈ s) (hilt : finrank F (T i) < h) :
    ∃ (s' : Finset (Option ι)) (T' : Option ι → Submodule F (V × F))
      (u' : Option ι → Form (V × F)),
      (∀ j ∈ s', finrank F (T' j) ≤ h) ∧
      (∀ j ∈ s', ∀ k ∈ s', j ≠ k →
        Disjoint (cell (T' j) (u' j)) (cell (T' k) (u' k))) ∧
      finrank F ↥(s'.sup T') = finrank F ↥(s.sup T) + 1 ∧
      deficit h s' T' + 1 = deficit h s T := by
  let idx : Option ι → ι := fun j => j.getD i
  let T' : Option ι → Submodule F (V × F) := fun j =>
    (T (idx j)).prod (if idx j = i then ⊤ else ⊥)
  let u' : Option ι → Form (V × F) := fun j =>
    (u (idx j)).comp (LinearMap.fst F V F) +
      (if j = none then (1 : F) else 0) • LinearMap.snd F V F
  let e : ι ↪ Option ι := Function.Embedding.some
  let s' : Finset (Option ι) := insert none (insert (some i) ((s.erase i).map e))
  have hmapped : ∀ j ∈ (s.erase i).map e, j ≠ none ∧ j ≠ some i := by
    intro j hj
    obtain ⟨k, hk, rfl⟩ := Finset.mem_map.mp hj
    simpa [e] using (Finset.mem_erase.mp hk).1
  have hnnone : none ∉ insert (some i) ((s.erase i).map e) := by
    simp only [Finset.mem_insert, reduceCtorEq, false_or]
    exact fun hn => (hmapped none hn).1 rfl
  have hnsome : some i ∉ (s.erase i).map e := fun hi' => (hmapped (some i) hi').2 rfl
  have hidx (j) (hj : j ∈ s') : idx j ∈ s := by
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact hi
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact hi
    obtain ⟨k, hk, rfl⟩ := Finset.mem_map.mp hj
    exact Finset.mem_of_mem_erase hk
  have hrank (j) : finrank F (T' j) =
      finrank F (T (idx j)) + (if idx j = i then 1 else 0) := by
    by_cases hji : idx j = i
    · have heq : T' j = (T (idx j)).prod (⊤ : Submodule F F) := by
        change (T (idx j)).prod (if idx j = i then ⊤ else ⊥) = _
        rw [if_pos hji]
      rw [heq, packing_finrank_prod, finrank_top, finrank_self, if_pos hji]
    · have heq : T' j = (T (idx j)).prod (⊥ : Submodule F F) := by
        change (T (idx j)).prod (if idx j = i then ⊤ else ⊥) = _
        rw [if_neg hji]
      rw [heq, packing_finrank_prod, finrank_bot, if_neg hji]
  have hnone : T' none = (T i).prod (⊤ : Submodule F F) := by
    change (T i).prod (if i = i then ⊤ else ⊥) = _
    rw [if_pos rfl]
  have hsome : T' (some i) = (T i).prod (⊤ : Submodule F F) := by
    change (T i).prod (if i = i then ⊤ else ⊥) = _
    rw [if_pos rfl]
  have hproj {j} {w : Form (V × F)} (hw : w ∈ cell (T' j) (u' j)) :
      w.comp (LinearMap.inl F V F) ∈ cell (T (idx j)) (u (idx j)) := by
    intro x hx
    have hmem : (x, (0 : F)) ∈ T' j := ⟨hx, Submodule.zero_mem _⟩
    by_cases hj : j = none <;> simpa [u', hj] using hw (x, 0) hmem
  have hcontra {w : Form (V × F)} (h0 : w ∈ cell (T' (some i)) (u' (some i)))
      (h1 : w ∈ cell (T' none) (u' none)) : False := by
    have hmem : ((0 : V), (1 : F)) ∈ (T i).prod (⊤ : Submodule F F) :=
      ⟨Submodule.zero_mem _, Submodule.mem_top⟩
    have h0' := h0 (0, 1) (by rw [hsome]; exact hmem)
    have h1' := h1 (0, 1) (by rw [hnone]; exact hmem)
    simp [u', idx] at h0' h1'
    exact zero_ne_one (h0'.symm.trans h1')
  refine ⟨s', T', u', ?_, ?_, ?_, ?_⟩
  · intro j hj
    rw [hrank]
    split
    · rename_i hj'
      rw [hj']
      omega
    · simpa using hd (idx j) (hidx j hj)
  · intro j hj k hk hjk
    refine Set.disjoint_left.mpr ?_
    intro w hwj hwk
    by_cases hne : idx j ≠ idx k
    · exact Set.disjoint_left.mp
        (disj _ (hidx j hj) _ (hidx k hk) hne) (hproj hwj) (hproj hwk)
    · have heq := not_ne_iff.mp hne
      cases j with
      | none =>
        cases k with
        | none => exact hjk rfl
        | some k =>
          have hki : k = i := heq.symm
          subst k
          exact hcontra hwk hwj
      | some j =>
        cases k with
        | none =>
          have hji : j = i := heq
          subst j
          exact hcontra hwj hwk
        | some k => exact hjk (congrArg some heq)
  · have hmap (P : Submodule F V) :
        P.prod (⊥ : Submodule F F) = P.map (LinearMap.inl F V F) := by
      rw [LinearMap.prod_eq_sup_map, Submodule.map_bot, sup_bot_eq]
    have hsup : (s.erase i).sup (fun j => (T j).prod (⊥ : Submodule F F)) =
        ((s.erase i).sup T).prod (⊥ : Submodule F F) := by
      simp only [hmap, Finset.sup_eq_iSup, Submodule.map_iSup]
    have hprod (P Q : Submodule F V) :
        P.prod (⊤ : Submodule F F) ⊔ Q.prod ⊥ = (P ⊔ Q).prod ⊤ := by
      simp only [LinearMap.prod_eq_sup_map, Submodule.map_bot, sup_bot_eq, Submodule.map_sup]
      ac_rfl
    have hsEq : T i ⊔ (s.erase i).sup T = s.sup T := by
      rw [← Finset.sup_insert, Finset.insert_erase hi]
    have hChange : ((s.erase i).map e).sup T' =
        (s.erase i).sup (fun j => (T j).prod (⊥ : Submodule F F)) := by
      rw [Finset.sup_map]
      refine Finset.sup_congr rfl ?_
      intro j hj
      change (T j).prod (if j = i then ⊤ else ⊥) = _
      rw [if_neg (Finset.mem_erase.mp hj).1]
    have hS : s'.sup T' = (s.sup T).prod (⊤ : Submodule F F) := by
      change (insert none (insert (some i) ((s.erase i).map e))).sup T' = _
      rw [Finset.sup_insert, Finset.sup_insert, hChange, hnone, hsome, ← sup_assoc, sup_idem,
        hsup, hprod, hsEq]
    rw [hS, packing_finrank_prod, finrank_top, finrank_self]
  · let q (j : ι) := 2 ^ (h - finrank F (T j)) - 1
    let q' (j : Option ι) := 2 ^ (h - finrank F (T' j)) - 1
    have hq : ∀ j ∈ s.erase i, q' (e j) = q j := by
      intro j hj
      simp [q', q, hrank, e, idx, (Finset.mem_erase.mp hj).1]
    have hSum : deficit h s' T' = q' none + q' (some i) + ∑ j ∈ s.erase i, q j := by
      change (∑ j ∈ s', q' j) = _
      rw [show s' = insert none (insert (some i) ((s.erase i).map e)) from rfl,
        Finset.sum_insert hnnone, Finset.sum_insert hnsome, Finset.sum_map,
        Finset.sum_congr rfl hq, Nat.add_assoc]
    have hErase : (∑ j ∈ s.erase i, q j) + q i = deficit h s T :=
      Finset.sum_erase_add s q hi
    have hexp : h - finrank F (T i) = h - (finrank F (T i) + 1) + 1 := by omega
    have hpow : 2 ^ (h - finrank F (T i)) = 2 ^ (h - (finrank F (T i) + 1)) * 2 := by
      rw [← pow_succ, ← hexp]
    have hpos : 0 < 2 ^ (h - (finrank F (T i) + 1)) := pow_pos (by decide) _
    have hnone : q' none = 2 ^ (h - (finrank F (T i) + 1)) - 1 := by simp [q', hrank, idx]
    have hsome : q' (some i) = 2 ^ (h - (finrank F (T i) + 1)) - 1 := by simp [q', hrank, idx]
    rw [hSum, hnone, hsome, ← hErase]
    dsimp only [q]
    omega

private theorem packing_aux (h D : ℕ) :
    ∀ {V ι : Type} [AddCommGroup V] [Module F V] [Finite V]
      (s : Finset ι) (T : ι → Submodule F V) (u : ι → Form V),
      (∀ i ∈ s, finrank F (T i) ≤ h) →
      (∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (cell (T i) (u i)) (cell (T j) (u j))) →
      deficit h s T = D → finrank F ↥(s.sup T) + D < 2 ^ h := by
  induction D using Nat.strong_induction_on with
  | h D ih =>
    intro V ι _ _ _ s T u hd disj hD
    by_cases hall : ∀ i ∈ s, finrank F (T i) = h
    · have hz : deficit h s T = 0 := Finset.sum_eq_zero fun i hi => by simp [hall i hi]
      rw [← hD, hz, add_zero]
      exact uniform_packing s T u h hall disj
    · push_neg at hall
      obtain ⟨i, hi, hne⟩ := hall
      obtain ⟨s', T', u', hd', disj', hsumrank, hsum⟩ :=
        split_cell s T u h hd disj hi (lt_of_le_of_ne (hd i hi) hne)
      have hsmaller : deficit h s' T' < D := by omega
      have hbound := ih (deficit h s' T') hsmaller s' T' u' hd' disj' rfl
      omega

theorem packing {V ι : Type} [AddCommGroup V] [Module F V] [Finite V]
    (s : Finset ι) (T : ι → Submodule F V) (u : ι → Form V) (h : ℕ)
    (hd : ∀ i ∈ s, finrank F (T i) ≤ h)
    (disj : ∀ i ∈ s, ∀ j ∈ s, i ≠ j →
      Disjoint (cell (T i) (u i)) (cell (T j) (u j))) :
    finrank F ↥(⨆ i ∈ s, T i) + (∑ i ∈ s, (2 ^ (h - finrank F (T i)) - 1)) < 2 ^ h := by
  rw [← Finset.sup_eq_iSup]
  exact packing_aux h (deficit h s T) s T u hd disj rfl

#print axioms packing

end Tarannikov
