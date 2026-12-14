import Tarannikov.BranchSelectors

namespace Tarannikov.Branch

variable {k : ℕ} {P K : Type} [AddCommGroup P] [Module F P] [Fintype P]
  [Fintype K] [Zero K] (B : Fan k P K)

def collisions (i j : Fin (2^k)) (y z : K) (a b : Fin (2^k)) : ℕ :=
  ∑ u : K, ∑ v : K,
    if ∀ x, B.L x i y + B.L x j z = B.L x a u + B.L x b v then 1 else 0

def LocalLaw : Prop :=
  (∀ i j y z, i ≠ j → collisions B i j y z i j = 2) ∧
  (∀ i j y z, i ≠ j → collisions B i j y z j i = 2) ∧
  (∀ i y z, collisions B i i y z i i = 2^k) ∧
  (∀ i y z, 2*2^k ≤ ∑ a, collisions B i i y z a a)

set_option maxRecDepth 6000
set_option maxHeartbeats 1500000
theorem binary_pairs : LocalLaw binary := by
  unfold LocalLaw
  decide

theorem quartet_pairs : LocalLaw quartet := by
  unfold LocalLaw
  decide

#print axioms binary_pairs
#print axioms quartet_pairs
end Tarannikov.Branch
