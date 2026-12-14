import Tarannikov.RemainderCore
import Tarannikov.Join

noncomputable section

open Module

namespace Tarannikov

/-- The rank budget for the support projection of a remainder with one zero cell. -/
theorem single_cell_remainder {X V : Type} [AddCommGroup X] [Module F X]
    [AddCommGroup V] [Module F V] [Fintype X] [Fintype V]
    (h : ℕ) (hk : finrank F X ≤ h) (a : X × V → ℤ)
    (ha_zero : ∀ u : Form (X × V), (∀ x : X, u (x, 0) = 0) → walsh a u = 0)
    (ha_flat : ∀ u : Form (X × V), (∃ x : X, u (x, 0) ≠ 0) → |walsh a u| = 2 ^ h) :
    homogenizedRank (supportProjection a) + finrank F X + 2 ^ (h - finrank F X + 1)
      ≤ 2 ^ (h + 1) := by
  obtain ⟨W, group, linear, finite, b, hb, _, hb₀, hrank⟩ := attain (h - finrank F X)
  letI : AddCommGroup W := group
  letI : Module F W := linear
  letI : Fintype W := finite
  exact single_cell_remainder_of_attainer h hk a ha_zero ha_flat b hb
    (by rw [hb₀]; decide) hrank

#print axioms single_cell_remainder

end Tarannikov
