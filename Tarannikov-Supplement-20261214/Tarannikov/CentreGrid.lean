import Tarannikov.CentreSharp
import Tarannikov.Boolean

noncomputable section
open scoped Classical
open Module
namespace Tarannikov.Centre
variable {V : Type} [AddCommGroup V] [Module F V] [Fintype V] [Fintype (Form V)]

/-- Unnormalized Fourier transform of an indicator. -/
def total (f : Form V → ℤ) (x : V) : ℤ := ∑ u, f u * char u x

/-- The usual normalized Fourier coefficients are integer multiples of 2^(-D). -/
def onGrid (D : ℕ) (f : Form V → ℤ) : Prop :=
  ∀ x, (Fintype.card (Form V) : ℤ) ∣ 2^D * total f x

def binaryRanks (D b : ℕ) : Set ℕ :=
  {r | ∃ (V : Type) (_ : AddCommGroup V) (_ : Module F V) (_ : Fintype V)
      (_ : Fintype (Form V)) (f : Form V → ℤ),
    (∀ u, f u = 0 ∨ f u = 1) ∧ onGrid D f ∧
    (2:ℤ)^D * (∑ u, f u) = (Fintype.card (Form V) : ℤ) * b ∧
    rnk {x | total f x ≠ 0} = r}

omit [Fintype V] in
private theorem sign_formula (h : ℕ) (f : Form V → ℤ) (x : V) :
    (2:ℤ)^h * (∑ u : Form V, (1-2*f u)*char u x) =
      (Fintype.card (Form V) : ℤ) * (if x = 0 then 2^h else 0)
        - 2^(h+1) * total f x := by
  simp only [sub_mul, one_mul, mul_assoc, Finset.sum_sub_distrib,
    ← Finset.mul_sum, sum_char, total, pow_succ]
  split <;> ring

omit [Fintype V] in
private theorem rank_grid {h : ℕ} {f : Form V → ℤ} {a : V → ℤ}
    (he : ∀ x, (2:ℤ)^h * (∑ u : Form V, (1-2*f u)*char u x) =
      Fintype.card (Form V) * a x) :
    rnk {x | total f x ≠ 0} = rnk (supp a) := by
  have hzero (x : V) (hx : x ≠ 0) : total f x = 0 ↔ a x = 0 := by
    have hr := he x
    rw [sign_formula, if_neg hx, mul_zero, zero_sub] at hr
    have hn : (Fintype.card (Form V) : ℤ) ≠ 0 := by positivity
    have ht : (2:ℤ)^(h+1) ≠ 0 := by positivity
    constructor
    · intro hz
      rw [hz, mul_zero, neg_zero] at hr
      exact (mul_eq_zero.mp hr.symm).resolve_left hn
    · intro hz
      rw [hz, mul_zero, neg_eq_zero] at hr
      exact (mul_eq_zero.mp hr).resolve_left ht
  apply congrArg (fun s : Submodule F V => finrank F s)
  apply le_antisymm
  · apply Submodule.span_le.mpr
    intro x hx
    by_cases h : x = 0
    · rw [h]; exact Submodule.zero_mem _
    · exact Submodule.subset_span ⟨h,fun hz => hx ((hzero _ h).mpr hz)⟩
  · apply Submodule.span_le.mpr
    intro x hx
    exact Submodule.subset_span (show total f x ≠ 0 from mt (hzero _ hx.1).mp hx.2)

theorem grid_bound {h b : ℕ} (f : Form V → ℤ) (hf : ∀ u, f u = 0 ∨ f u = 1)
    (hg : onGrid (h+1) f)
    (hw : (2:ℤ)^(h+1) * (∑ u, f u) = (Fintype.card (Form V) : ℤ) * b)
    (hb : b ≤ 2^h) : rnk {x | total f x ≠ 0} ≤ capacity h b := by
  choose t ht using hg
  let a (x : V) : ℤ := (if x = 0 then 2^h else 0) - t x
  have he (x : V) : (2:ℤ)^h * (∑ u : Form V, (1-2*f u)*char u x) =
      Fintype.card (Form V) * a x := by
    rw [sign_formula, ht x, ← mul_sub]
  have ha : Flat a (2^h) := by
    apply (boolean_iff a).mp
    refine ⟨fun u => 1-2*f u,fun u => ?_,he⟩
    rcases hf u with h|h <;> simp [h]
  have hc : |a 0| = (2:ℤ)^h - b := by
    have hsum := ht 0
    simp only [total, char_zero, mul_one, hw] at hsum
    have hc' : (b:ℤ) = t 0 := mul_left_cancel₀ (by positivity : (Fintype.card (Form V):ℤ) ≠ 0) hsum
    have hb' : (b:ℤ) ≤ 2^h := by exact_mod_cast hb
    simp [a, ← hc', abs_of_nonneg (sub_nonneg.mpr hb')]
  rw [rank_grid he]
  exact bound a ha hc

theorem sharp_indicator (h b : ℕ) (hb : b ≤ 2^h) :
    IsGreatest (binaryRanks (h+1) b) (capacity h b) := by
  constructor
  · obtain ⟨V,group,linear,finite,a,ha,hc,_,hs,hr,_⟩ := attain h b hb
    letI : AddCommGroup V := group
    letI : Module F V := linear
    letI : Fintype V := finite
    letI : Finite (Form V) := finite_form
    letI : Fintype (Form V) := Fintype.ofFinite _
    obtain ⟨g,hg,he⟩ := (boolean_iff a).mpr ha
    let f (u : Form V) : ℤ := if g u = 1 then 0 else 1
    have hgf : (fun u => 1 - 2*f u) = g := by
      funext u
      rcases (abs_eq (by decide : 0 ≤ (1:ℤ))).mp (hg u) with h|h <;> simp [f,h]
    have he' (x : V) : (2:ℤ)^h * (∑ u : Form V, (1-2*f u)*char u x) =
        Fintype.card (Form V) * a x := by
      simp only [← hgf] at he
      exact he x
    have ht (x : V) :
        (2:ℤ)^(h+1)*total f x = Fintype.card (Form V)*((if x = 0 then 2^h else 0)-a x) := by
      have hy := he' x
      rw [sign_formula] at hy
      rw [mul_sub]
      linarith
    refine ⟨V,group,linear,finite,inferInstance,f,?_,?_,?_,?_⟩
    · intro u
      unfold f
      split <;> simp
    · intro x
      exact ⟨_,ht x⟩
    · simpa only [total, char_zero, mul_one, hc, if_true, sub_sub_cancel] using ht 0
    · rw [rank_grid he']
      unfold rnk
      rw [hs, finrank_top, hr]
  · rintro _ ⟨V,group,linear,finite,dual,f,hf,hg,hm,rfl⟩
    exact grid_bound f hf hg hm hb

#print axioms grid_bound
#print axioms sharp_indicator

end Tarannikov.Centre
