import Tarannikov.CentreJoin
import Tarannikov.CentreCapacity

noncomputable section
open scoped Classical
open Module
namespace Tarannikov.Centre

def Attains (h b : ℕ) : Prop :=
  ∃ (V : Type) (group : AddCommGroup V), letI := group
    ∃ (linear : Module F V), letI := linear
      ∃ (finite : Fintype V), letI := finite
        ∃ a : V → ℤ, Flat a (2^h) ∧ a 0 = (2:ℤ)^h - b ∧
          (∀ x, |a x| ≤ max 1 (a 0)) ∧ Submodule.span F (supp a) = ⊤ ∧
          finrank F V = capacity h b ∧ (0 < b → ∃ x, x ∈ supp a)

theorem attain_zero (h : ℕ) : Attains h 0 := by
  refine ⟨PUnit, inferInstance, inferInstance, inferInstance, fun _ => 2^h, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro u
    simp [walsh, abs_mul, char_abs]
  · simp
  · intro x
    rw [abs_of_nonneg (by positivity)]
    exact le_max_right _ _
  · apply top_unique
    intro x _
    rw [Subsingleton.elim x 0]
    exact Submodule.zero_mem _
  · rw [finrank_zero_of_subsingleton, capacity_zero]
  · intro h'
    omega

theorem attain_first : Attains 0 1 := by
  let a (x : F) : ℤ := if x = 1 then 1 else 0
  have h1 : 1 ∈ supp a := ⟨one_ne_zero, by simp [a]⟩
  refine ⟨F, inferInstance, inferInstance, inferInstance, a, ?_, ?_, ?_, ?_, ?_,
    fun _ => ⟨1,h1⟩⟩
  · intro u
    show |∑ x : F, a x * char u x| = _
    simp [Fin.sum_univ_two, a, char_abs]
  · norm_num [a]
  · intro x
    rcases bit x with rfl|rfl <;> norm_num [a]
  · apply top_unique
    intro x _
    rcases bit x with rfl | rfl
    · exact Submodule.zero_mem _
    · exact Submodule.subset_span h1
  · rw [finrank_self, first_bit]
    decide

theorem attain_step {h b c : ℕ} (hb : b ≤ c) (hc : c ≤ b+1)
    (hn : 0 < c) (hm : c ≤ 2^h) (hl : Attains h b) (hr : Attains h c) :
    Attains (h+1) (b+c) := by
  obtain ⟨V, group, linear, finite, a, ha, ha0, hpa, hsa, hra, _⟩ := hl
  obtain ⟨W, group', linear', finite', f, hf, hf0, hpf, hsf, hrf, hne⟩ := hr
  letI : AddCommGroup V := group
  letI : Module F V := linear
  letI : Fintype V := finite
  letI : AddCommGroup W := group'
  letI : Module F W := linear'
  letI : Fintype W := finite'
  have hm' : (c : ℤ) ≤ 2^h := by exact_mod_cast hm
  have hb' : (b : ℤ) ≤ c := by exact_mod_cast hb
  refine ⟨Join.Space V W,inferInstance,inferInstance,inferInstance,Join.array a f,
    ?_,?_,Join.peak (by omega) (by omega) hpa hpf,Join.spans hsa hsf (hne hn),?_,?_⟩
  · simpa [pow_succ, mul_comm] using Join.flat ha hf
  · rw [Join.at_zero, ha0, hf0, pow_succ, Nat.cast_add]
    ring
  · rw [cap_join h b c (by omega) hb hc]
    simp only [Join.Space, finrank_prod, finrank_self, hra, hrf]
  · intro _
    obtain ⟨y,hy⟩ := hne hn
    exact ⟨(0,0,y),fun he => hy.1 (congrArg (fun z : Join.Space V W => z.2.2) he),
      by simpa [Join.array, Join.flip, hy.1] using hy.2⟩

theorem attain (h b : ℕ) (hb : b ≤ 2^h) : Attains h b := by
  induction h generalizing b with
  | zero =>
    norm_num at hb
    rcases show b = 0 ∨ b = 1 by omega with rfl|rfl
    · exact attain_zero _
    · exact attain_first
  | succ h ih =>
    by_cases hz : b = 0
    · subst b; exact attain_zero _
    rw [pow_succ] at hb
    let u := b / 2
    let v := b - u
    have hb' : b = u+v := by dsimp [u,v]; omega
    have h₁ : u ≤ v := by dsimp [u,v]; omega
    have h₂ : v ≤ u+1 := by dsimp [u,v]; omega
    rw [hb']
    exact attain_step h₁ h₂ (by omega) (by omega) (ih _ (by omega)) (ih _ (by omega))

#print axioms attain

end Tarannikov.Centre
