import Tarannikov.Piece

noncomputable section
open scoped Classical
open Module
namespace Tarannikov
variable {V : Type} [AddCommGroup V] [Module F V]

def Good {a : V → ℤ} (P : Piece a) : Prop :=
  ∀ B : Set V, (∃ x ∈ P.C, x ∈ B) → (∃ y ∈ P.C, y ∉ B) →
    ∃ p ∈ P.C, p ∈ B ∧ ∃ q ∈ P.C, q ∉ B ∧
      ∃ u : Form V, (∀ t ∈ P.T, u t = 0) ∧ u p ≠ 0 ∧
        ∀ x ∈ P.C, u x ≠ 0 → moves P.C P.T x q ∧ moves P.C P.T q x

end Tarannikov
