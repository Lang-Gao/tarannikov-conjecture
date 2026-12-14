import Tarannikov.CentreAttain
import Tarannikov.CentreBudget

noncomputable section
open scoped Classical
open Module
namespace Tarannikov.Centre

variable {V : Type} [AddCommGroup V] [Module F V] [Fintype V]

theorem bound {h b : ℕ} (a : V → ℤ) (ha : Flat a (2^h))
    (hc : |a 0| = (2:ℤ)^h - b) : rnk (supp a) ≤ capacity h b := by
  have hb : b ≤ 2^h := by
    have hb' : (b:ℤ) ≤ 2^h := by linarith [abs_nonneg (a 0)]
    exact_mod_cast hb'
  obtain ⟨k,j,hj,hpos,he⟩ := cap_line hb
  have hin := slope hj hpos a ha
  rw [hc, sub_sub_cancel] at hin
  have hNat : rnk (supp a) < j*b + 2^k := by exact_mod_cast hin
  omega

/-- The centre magnitude is 2^h - b. The rank here is linear. -/
def centreRanks (h b : ℕ) : Set ℕ :=
  {r | ∃ (V : Type) (_ : AddCommGroup V) (_ : Module F V) (_ : Fintype V) (a : V → ℤ),
    Flat a (2^h) ∧ |a 0| = (2:ℤ)^h - b ∧ rnk (supp a) = r}

/-- The peak magnitude is 2^h - b. The rank here is affine. -/
def peakRanks (h b : ℕ) : Set ℕ :=
  {r | ∃ (V : Type) (_ : AddCommGroup V) (_ : Module F V) (_ : Fintype V) (a : V → ℤ),
    Flat a (2^h) ∧ IsGreatest (Set.range (fun x => |a x|)) ((2:ℤ)^h - b) ∧ affineRank a = r}

theorem sharp_centre (h b : ℕ) (hb : b ≤ 2^h) :
    IsGreatest (centreRanks h b) (capacity h b) := by
  constructor
  · obtain ⟨V,group,linear,finite,a,ha,hc,_,hs,hr,_⟩ := attain h b hb
    have hb' : (b:ℤ) ≤ 2^h := by exact_mod_cast hb
    refine ⟨V,group,linear,finite,a,ha,?_,?_⟩
    · rw [hc, abs_of_nonneg (sub_nonneg.mpr hb')]
    · unfold rnk
      rw [hs, finrank_top, hr]
  · rintro r ⟨V,group,linear,finite,a,ha,hc,rfl⟩
    exact bound a ha hc

theorem sharp_peak (h b : ℕ) (hb : b < 2^h) :
    IsGreatest (peakRanks h b) (capacity h b) := by
  have hb' : (b:ℤ) < 2^h := by exact_mod_cast hb
  constructor
  · obtain ⟨V,group,linear,finite,a,ha,hc,hp,hs,hr,_⟩ := attain h b hb.le
    have hn : 0 < a 0 := by omega
    refine ⟨V,group,linear,finite,a,ha,⟨⟨0,?_⟩,?_⟩,?_⟩
    · exact (abs_of_pos hn).trans hc
    · rintro _ ⟨x,rfl⟩
      change |a x| ≤ (2:ℤ)^h - b
      have hm := hp x
      rw [max_eq_right (by omega : 1 ≤ a 0), hc] at hm
      exact hm
    · rw [affineRank_shift a hn.ne']
      simp only [add_zero]
      unfold rnk
      rw [hs, finrank_top, hr]
  · rintro r ⟨V,group,linear,finite,a,ha,⟨⟨p,hp⟩,_⟩,rfl⟩
    change |a p| = (2:ℤ)^h - b at hp
    have hn : a p ≠ 0 := by
      intro hz
      rw [hz, abs_zero] at hp
      omega
    have hs : Flat (fun x => a (x+p)) (2^h) := by
      intro u
      rw [walsh_shift, abs_mul, char_abs, mul_one, ha]
    rw [affineRank_shift a hn]
    exact bound _ hs (by simpa only [zero_add] using hp)

#print axioms bound
#print axioms sharp_centre
#print axioms sharp_peak

end Tarannikov.Centre
