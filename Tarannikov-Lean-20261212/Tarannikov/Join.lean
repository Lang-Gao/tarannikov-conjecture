import Tarannikov.JoinCore

noncomputable section
open scoped Classical
namespace Tarannikov

private theorem attain_spanning (h : ℕ) :
    ∃ (V : Type) (group : AddCommGroup V), letI := group
      ∃ (linear : Module F V), letI := linear
        ∃ (finite : Fintype V), letI := finite
          ∃ a : V → ℤ, Flat a (2 ^ h) ∧ (∀ x, a x = 0 ∨ |a x| = 1) ∧
            a 0 = 1 ∧ Submodule.span F (supp a) = ⊤ ∧
            Module.finrank F V + 2 = 2 ^ (h + 1) := by
  induction h with
  | zero =>
    refine ⟨PUnit, inferInstance, inferInstance, inferInstance, fun _ => 1, ?_, ?_, rfl, ?_, ?_⟩
    · intro u
      simp [walsh, char_abs]
    · intro x
      norm_num
    · apply top_unique
      intro x _
      rw [Subsingleton.elim x 0]
      exact Submodule.zero_mem _
    · rw [Module.finrank_zero_of_subsingleton]
      decide
  | succ h ih =>
    rcases ih with ⟨V, group, linear, finite, a, ha, hu, hc, hs, hd⟩
    letI : AddCommGroup V := group
    letI : Module F V := linear
    letI : Fintype V := finite
    refine ⟨Join.Space V, inferInstance, inferInstance, inferInstance, Join.array a,
      ?_, Join.array_unit hu, (Join.array_zero a).trans hc, Join.array_span hc hs, ?_⟩
    · simpa [pow_succ, mul_comm] using Join.array_flat ha
    · rw [Join.finrank_space, show h.succ + 1 = h + 1 + 1 by omega, pow_succ, ← hd]
      omega

theorem attain (h : ℕ) :
    ∃ (V : Type) (group : AddCommGroup V), letI := group
      ∃ (linear : Module F V), letI := linear
        ∃ (finite : Fintype V), letI := finite
          ∃ a : V → ℤ, Flat a (2 ^ h) ∧ (∀ x, a x = 0 ∨ |a x| = 1) ∧
            a 0 = 1 ∧ rnk (supp a) + 2 = 2 ^ (h + 1) := by
  rcases attain_spanning h with ⟨V, group, linear, finite, a, ha, hu, hc, hs, hd⟩
  letI : AddCommGroup V := group
  letI : Module F V := linear
  letI : Fintype V := finite
  refine ⟨V, group, linear, finite, a, ha, hu, hc, ?_⟩
  unfold rnk
  rwa [hs, finrank_top]

#print axioms attain

end Tarannikov

