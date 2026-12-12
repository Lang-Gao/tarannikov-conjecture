import Tarannikov.Upper
import Tarannikov.Join
import Tarannikov.Boolean
import Mathlib.Analysis.SpecificLimits.Basic

noncomputable section
open scoped Classical Topology
open Module Filter
namespace Tarannikov

/-- All possible affine dimensions of signed unit spectra of amplitude 2^h. -/
def attainableRanks (h : ℕ) : Set ℕ :=
  {r | ∃ (V : Type) (_ : AddCommGroup V) (_ : Module F V) (_ : Fintype V) (a : V → ℤ),
    Flat a (2^h) ∧ (∀ x, a x = 0 ∨ |a x| = 1) ∧ affineRank a = r}

def M (h : ℕ) : ℕ := sSup (attainableRanks h)

theorem sharp (h : ℕ) : IsGreatest (attainableRanks h) (2^(h+1)-2) := by
  constructor
  · obtain ⟨V,g,w,f,a,ha,hu,hc,hr⟩ := attain h
    refine ⟨V,g,w,f,a,ha,hu,?_⟩
    rw [affineRank_shift a (p := 0) (by rw [hc]; decide)]
    simp only [add_zero]
    change rnk (supp a) = 2^(h+1)-2
    omega
  · rintro r ⟨V,g,w,f,a,ha,_,rfl⟩
    exact affine_bound a ha

theorem all_orders (h : ℕ) : M h = 2^(h+1) - 2 := by
  exact (sharp h).csSup_eq

theorem order_five : M 5 = 62 := by
  rw [all_orders]
  norm_num

theorem asymptotic : Tendsto (fun h : ℕ => (M h : ℝ) / 2^h) atTop (𝓝 2) := by
  have h0 : Tendsto (fun h : ℕ => (2:ℝ) - 2 * (2⁻¹ : ℝ)^h) atTop (𝓝 2) := by
    have hw := tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0:ℝ) ≤ 2⁻¹) (by norm_num : (2⁻¹:ℝ) < 1)
    simpa using (tendsto_const_nhds (x := (2:ℝ)) (f := atTop)).sub (hw.const_mul 2)
  refine h0.congr' (Filter.Eventually.of_forall ?_)
  intro h
  have hh : 2 ≤ (2:ℕ)^(h+1) := by
    rw [pow_succ]
    have hpos : (2:ℕ)^h > 0 := by positivity
    omega
  dsimp only
  rw [all_orders, Nat.cast_sub hh, Nat.cast_pow, pow_succ, inv_pow]
  push_cast
  field_simp
  ring

/-- The same set using normalized Fourier coefficients of sign functions. -/
def booleanRanks (h : ℕ) : Set ℕ :=
  {r | ∃ (V : Type) (_ : AddCommGroup V) (_ : Module F V) (_ : Fintype V)
    (_ : Fintype (Form V)) (a : V → ℤ),
    FromBoolean a (2^h) ∧ (∀ x, a x = 0 ∨ |a x| = 1) ∧ affineRank a = r}

theorem booleanRanks_eq (h : ℕ) : booleanRanks h = attainableRanks h := by
  ext r
  constructor
  · rintro ⟨V,g,w,f,t,a,ha,hu,hr⟩
    exact ⟨V,g,w,f,a,(boolean_iff a).mp ha,hu,hr⟩
  · rintro ⟨V,g,w,f,a,ha,hu,hr⟩
    letI : Finite (Form V) := finite_form
    letI : Fintype (Form V) := Fintype.ofFinite _
    exact ⟨V,g,w,f,inferInstance,a,(boolean_iff a).mpr ha,hu,hr⟩

theorem boolean_sharp (h : ℕ) : IsGreatest (booleanRanks h) (2^(h+1)-2) := by
  rw [booleanRanks_eq]
  exact sharp h

#print axioms boolean_sharp
#print axioms order_five
#print axioms sharp
#print axioms all_orders
#print axioms asymptotic
end Tarannikov
