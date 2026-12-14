import Tarannikov.Defs

noncomputable section
open scoped Classical
open Module
namespace Tarannikov
variable {V : Type} [AddCommGroup V] [Module F V]

def moves (C : Finset V) (T : Submodule F V) (p q : V) : Prop :=
  ∃ u : Form V, u p = 0 ∧ u q ≠ 0 ∧ (∀ t ∈ T, u t = 0) ∧
    ∀ x ∈ C, u x ≠ 0 → x + p ∈ C

structure Piece (a : V → ℤ) where
  C : Finset V
  T : Submodule F V
  M : Submodule F (Form V)
  u : Form V
  inside : ∀ x ∈ C, x ∈ supp a
  edge : ∃ x ∈ C, ∃ y ∈ C, moves C T x y ∧ moves C T y x
  cross : ∀ B : Set V, (∃ x ∈ C, x ∈ B) → (∃ y ∈ C, y ∉ B) →
    ∃ p ∈ C, p ∈ B ∧ ∃ q ∈ C, q ∉ B ∧ moves C T p q ∧ moves C T q p
  outside : ∀ x ∈ supp a, x ∉ C → ∀ v ∈ M, v x = 0
  visible : ∀ x ∈ C, ∃ v ∈ M, v x ≠ 0
  perp : ∀ t ∈ T, ∀ v ∈ M, v t = 0
  same : ∀ x ∈ C, ∀ y ∈ C, (∀ v ∈ M, v x = v y) → x + y ∈ T
  acts : ∀ x ∈ C, ∀ t ∈ T, x + t ∈ C ∧ a (x + t) = char u t * a x

def Piece.n {a : V → ℤ} (P : Piece a) := rnk (P.C : Set V) - finrank F P.T

def Terminal (a : V → ℤ) := ∀ p ∈ supp a, ∃ u, kill a p u ∧ ∃ q ∈ supp a, u q ≠ 0

def Covers {a : V → ℤ} (s : Finset (Piece a)) : Prop :=
  (∀ x ∈ supp a, ∃ P ∈ s, x ∈ P.C ∨ x ∈ P.T) ∧
    ∀ P ∈ s, ∀ Q ∈ s, P ≠ Q → Disjoint P.C Q.C

end Tarannikov
