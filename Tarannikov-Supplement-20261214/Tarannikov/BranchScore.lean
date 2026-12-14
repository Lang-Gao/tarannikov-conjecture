import Tarannikov.BranchPairs

noncomputable section
open scoped Classical
namespace Tarannikov.Branch
open Portrait

variable {h k : ℕ} {P K : Type} [AddCommGroup P] [Module F P] [Fintype P]
  [Fintype K] [Zero K] (B : Fan k P K) (f : Fin (2^k) → Packet h)

theorem score_cross (law : LocalLaw B) (hk : 0 < k)
    {i j} (ne : i ≠ j) (r : (f i).I) (s : (f j).I) (y z : K) :
    score (join B f) ⟨i,r,y⟩ ⟨j,s,z⟩ = 4 := by
  have hh : 2^1 ≤ (2:ℕ)^(h+k) := Nat.pow_le_pow_right (by decide) (by omega)
  have hn : (⟨i,r,y⟩ : Site f K) ≠ ⟨j,s,z⟩ := fun e => ne (congrArg Sigma.fst e)
  rw [score,if_neg hn,count_cross B f law ne,min_eq_right (by omega)]

theorem score_child (law : LocalLaw B)
    (i) (r s : (f i).I) (y z : K) :
    score (join B f) ⟨i,r,y⟩ ⟨i,s,z⟩ = 2^k * score (f i) r s := by
  have hh : 2*2^(h+k) = (2:ℕ)^k * (2*2^h) := by rw [pow_add]; ring
  by_cases he : r = s
  · subst s
    rw [score,score,if_pos rfl,min_eq_left (count_self B f law i r y z),ite_self,hh]
  · have hn : (⟨i,r,y⟩ : Site f K) ≠ ⟨i,s,z⟩ := by simp [he]
    rw [score,if_neg hn,count_same B f law i r s he,score,if_neg he,hh,
      Nat.mul_min_mul_left]

def Floor (A : Packet h) : Prop :=
  ∀ r s : A.I, min 4 (2*2^h) ≤ score A r s

theorem floor_leaf : Floor leaf := by
  intro r s
  have he : r = s := Subsingleton.elim (α := Unit) r s
  rw [score,if_pos he]
  decide

theorem floor_join (law : LocalLaw B) (hk : 0 < k) (hf : ∀ j, Floor (f j)) :
    Floor (join B f) := by
  rintro ⟨i,r,y⟩ ⟨j,s,z⟩
  by_cases e : i = j
  · subst j
    rw [score_child B f law]
    have h1 : 2^1 ≤ (2:ℕ)^k := Nat.pow_le_pow_right (by decide) hk
    have h2 : 2 ≤ score (f i) r s := by
      have := hf i r s
      have : 0 < (2:ℕ)^h := by positivity
      omega
    exact le_trans (min_le_left _ _) (Nat.mul_le_mul h1 h2)
  · rw [score_cross B f law hk e]
    exact min_le_left _ _

theorem root_test (law : LocalLaw B) (hk : 0 < k) (hd : 2 ≤ h+k)
    (hf : ∀ j, Floor (f j)) (a b : Site f K) :
    4 < score (join B f) a b ↔ a.1 = b.1 := by
  obtain ⟨i,r,y⟩ := a
  obtain ⟨j,s,z⟩ := b
  change _ ↔ i = j
  by_cases e : i = j
  · subst j
    rw [score_child B f law]
    refine iff_of_true ?_ rfl
    rw [Nat.mul_comm]
    apply lt_of_lt_of_le _ (Nat.mul_le_mul_right (2^k) (hf i r s))
    rw [← Nat.mul_min_mul_right, mul_assoc, ← pow_add]
    have h1 : 2^1 ≤ (2:ℕ)^k := Nat.pow_le_pow_right (by decide) hk
    have h2 : 2^2 ≤ (2:ℕ)^(h+k) := Nat.pow_le_pow_right (by decide) hd
    omega
  · rw [score_cross B f law hk e]
    simp [e]

#print axioms score_child
#print axioms root_test
end Tarannikov.Branch
