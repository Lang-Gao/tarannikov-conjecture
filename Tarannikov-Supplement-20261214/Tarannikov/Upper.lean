import Tarannikov.Budget
import Tarannikov.Graph
import Tarannikov.Triangle
import Tarannikov.Fold
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic

noncomputable section
open scoped Classical
open Module
namespace Tarannikov
variable {V : Type} [AddCommGroup V] [Module F V]

variable [Fintype V]

theorem terminal_bound {h : ℕ} (a : V → ℤ) (ha : Flat a (2^h)) (ht : Terminal a) :
    (rnk (supp a) : ℤ) + a 0 < 2 * 2^h := by
  obtain ⟨s, hs, hg⟩ := decomposition_good a ht
  exact cover_bound ha s hs (fun P hp => triangular P (hg P hp))

/-- Integer spectra, including arbitrary central mass. -/
theorem integer_bound {h : ℕ} (a : V → ℤ) (ha : Flat a (2^h)) :
    (rnk (supp a) : ℤ) + |a 0| ≤ 2^(h+1) - 1 := by
  have hb := by_folding (2^h) (by positivity) (terminal_bound (V := V) (h := h)) a ha
  rw [pow_succ]
  linarith

def affineRank (a : V → ℤ) := finrank F (vectorSpan F (Function.support a))

omit [Fintype V] in
theorem affineRank_shift (a : V → ℤ) {p : V} (hp : a p ≠ 0) :
    affineRank a = rnk (supp (fun x => a (x+p))) := by
  have sub : ∀ x y : V, x -ᵥ y = x + y := by
    intro x y
    change x - y = x + y
    rw [sub_eq_add_neg, show -y = y from neg_eq_of_add_eq_zero_left (self_zero y)]
  unfold affineRank rnk
  rw [vectorSpan_eq_span_vsub_set_right_ne F (show p ∈ Function.support a from hp)]
  have he : ((· -ᵥ p) '' (Function.support a \ {p})) = supp (fun x => a (x+p)) := by
    ext x
    constructor
    · rintro ⟨y,⟨hy,hn⟩,rfl⟩
      simp only [sub]
      refine ⟨?_, by change a (y+p+p) ≠ 0; rw [self_cancel]; exact hy⟩
      intro e
      apply hn
      change y = p
      calc
        y = y+p+p := (self_cancel _ _).symm
        _ = p := by rw [e,zero_add]
    · rintro ⟨hx,ha⟩
      refine ⟨x+p,⟨ha,?_⟩,by simp only [sub, self_cancel]⟩
      intro h
      change x+p=p at h
      apply hx
      simpa only [self_cancel,self_zero] using congrArg (fun z => z+p) h
  rw [he]

theorem walsh_shift (a : V → ℤ) (p : V) (u : Form V) :
    walsh (fun x => a (x+p)) u = walsh a u * char u p := by
  unfold walsh
  rw [Finset.sum_mul]
  apply Fintype.sum_equiv (Equiv.addRight p)
  intro x
  change a (x+p) * char u x = a (x+p) * char u (x+p) * char u p
  rw [char_add, mul_assoc, mul_assoc, char_self, mul_one]

theorem nonempty_flat {h : ℕ} {a : V → ℤ} (ha : Flat a (2^h)) : ∃ p, a p ≠ 0 := by
  by_contra! hn
  have he := ha 0
  simp [walsh,hn] at he
  exact (show 0 < (2:ℤ)^h by positivity).ne he

/-- The affine support bound. Integrality already suffices. -/
theorem affine_bound {h : ℕ} (a : V → ℤ) (ha : Flat a (2^h)) :
    affineRank a ≤ 2^(h+1) - 2 := by
  obtain ⟨p,hp⟩ := nonempty_flat ha
  have sh : Flat (fun x => a (x+p)) (2^h) := by
    intro u
    rw [walsh_shift, abs_mul, char_abs, mul_one, ha]
  have he := integer_bound _ sh
  rw [zero_add, ← affineRank_shift a hp] at he
  have hz := abs_pos.mpr hp
  have hr : (affineRank a : ℤ) + 2 ≤ 2^(h+1) := by omega
  have hn : affineRank a + 2 ≤ 2^(h+1) := by exact_mod_cast hr
  omega

#print axioms integer_bound
#print axioms affine_bound
end Tarannikov
