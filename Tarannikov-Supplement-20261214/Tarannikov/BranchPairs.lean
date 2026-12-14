import Tarannikov.PointPairs
import Tarannikov.LocalPairs

noncomputable section
open scoped Classical
namespace Tarannikov.Branch

variable {h k : ℕ} {P K : Type} [AddCommGroup P] [Module F P] [Fintype P]
  [Fintype K] [Zero K] (B : Fan k P K) (f : Fin (2^k) → Packet h)

theorem factor_pair (i j) (r : (f i).I) (s : (f j).I) (y z : K)
    (a b) (u : (f a).I) (v : (f b).I) (t l : K) :
    EqualPair (join B f).D ⟨i,r,y⟩ ⟨j,s,z⟩ ⟨a,u,t⟩ ⟨b,v,l⟩ ↔
      CE f i j r s a b u v ∧ ∀ x, B.L x i y + B.L x j z = B.L x a t + B.L x b l := by
  have eq (x : P) (w : ChildSpace f) :
      extend B f (x,w) ⟨i,r,y⟩ + extend B f (x,w) ⟨j,s,z⟩ =
      (w i).val r + (w j).val s + (B.L x i y + B.L x j z) := add_add_add_comm _ _ _ _
  have eq' (x : P) (w : ChildSpace f) :
      extend B f (x,w) ⟨a,u,t⟩ + extend B f (x,w) ⟨b,v,l⟩ =
      (w a).val u + (w b).val v + (B.L x a t + B.L x b l) := add_add_add_comm _ _ _ _
  constructor
  · intro e
    have hu (x : P) (w : ChildSpace f) := (eq x w).symm.trans
      ((e _ ⟨(x,w),rfl⟩).trans (eq' x w))
    constructor
    · intro w
      simpa using hu 0 w
    · intro x
      simpa using hu x 0
  · rintro ⟨e,g⟩ _ ⟨⟨x,w⟩,rfl⟩
    rw [eq,eq',e w,g x]

def fibre (i j) (r : (f i).I) (s : (f j).I) (y z : K) (a b : Fin (2^k)) : ℕ :=
  ∑ u : (f a).I, ∑ v : (f b).I,
    if CE f i j r s a b u v then collisions B i j y z a b else 0

theorem count_fibres (i j) (r : (f i).I) (s : (f j).I) (y z : K) :
    mult (join B f).D ⟨i,r,y⟩ ⟨j,s,z⟩ = ∑ a, ∑ b, fibre B f i j r s y z a b := by
  change (∑ x : Site f K, ∑ w : Site f K,
    if EqualPair (join B f).D ⟨i,r,y⟩ ⟨j,s,z⟩ x w then (1:ℕ) else 0) = _
  simp only [Fintype.sum_sigma,Fintype.sum_prod_type,fibre]
  refine Finset.sum_congr rfl fun a _ => ?_
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  by_cases hce : CE f i j r s a b u v
  · rw [if_pos hce]
    unfold collisions
    refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun l _ => ?_
    simp only [factor_pair,hce,true_and]
  · simp [factor_pair,hce]

theorem count_cross (law : LocalLaw B) {i j} (ne : i ≠ j) (r : (f i).I) (s : (f j).I)
    (y z : K) : mult (join B f).D ⟨i,r,y⟩ ⟨j,s,z⟩ = 4 := by
  have e (a b) : fibre B f i j r s y z a b =
      (if a = i ∧ b = j then 2 else 0) + (if a = j ∧ b = i then 2 else 0) := by
    by_cases h1 : a = i ∧ b = j
    · obtain ⟨rfl,rfl⟩ := h1
      simp [fibre,ce_cross_iff f _ _ _ _ ne,law.1 _ _ y z ne,ne,ite_and]
    by_cases h2 : a = j ∧ b = i
    · obtain ⟨rfl,rfl⟩ := h2
      have he (u : (f a).I) (v : (f b).I) : CE f b a r s a b u v ↔ r = v ∧ s = u := by
        rw [← ce_cross_iff f _ _ _ _ ne]
        unfold CE
        constructor <;> intro ha w <;> rw [ha w,add_comm]
      simp [fibre,he,law.2.1 _ _ y z ne,ne,ite_and]
    have he (u v) : ¬ CE f i j r s a b u v :=
      fun hh => (ce_cross f ne hh).elim h1 h2
    simp [fibre,he,h1,h2]
  rw [count_fibres]
  simp [e,Finset.sum_add_distrib,ite_and]

theorem count_diag (i) (r s : (f i).I) (y z : K) :
    mult (join B f).D ⟨i,r,y⟩ ⟨i,s,z⟩ = ∑ a, fibre B f i i r s y z a a := by
  rw [count_fibres]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_eq_single_of_mem a (Finset.mem_univ _) ?_
  intro b _ ne
  have hh (u v) : ¬ CE f i i r s a b u v := fun he => ne (ce_same f he).symm
  simp [fibre,hh]

theorem count_same (law : LocalLaw B) (i) (r s : (f i).I) (ne : r ≠ s) (y z : K) :
    mult (join B f).D ⟨i,r,y⟩ ⟨i,s,z⟩ = 2^k * mult (f i).D r s := by
  rw [count_diag, Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · simp only [fibre,ce_one_iff,law.2.2.1,mult,Finset.mul_sum,mul_ite,mul_one,mul_zero]
  · intro a _ hn
    have hh (u v) : ¬ CE f i i r s a a u v := fun he => hn (ce_inside f ne he)
    simp [fibre,hh]

theorem count_self (law : LocalLaw B) (i) (r : (f i).I) (y z : K) :
    2*2^(h+k) ≤ mult (join B f).D ⟨i,r,y⟩ ⟨i,r,z⟩ := by
  have e (a) : fibre B f i i r r y z a a = 4^h * collisions B i i y z a a := by
    simp [fibre,ce_self_iff,sites]
  rw [count_diag]
  simp only [e,← Finset.mul_sum]
  have hh : 2^h ≤ (4:ℕ)^h := Nat.pow_le_pow_left (by decide) _
  rw [pow_add,← mul_assoc, mul_comm 2 (2^h),mul_assoc]
  exact Nat.mul_le_mul hh (law.2.2.2 i y z)

end Tarannikov.Branch
