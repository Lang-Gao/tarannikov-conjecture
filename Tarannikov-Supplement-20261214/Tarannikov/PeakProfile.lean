import Tarannikov.CentreSharp
import Tarannikov.Boolean

noncomputable section
open scoped Classical
namespace Tarannikov.Centre

/-- Parameterization by the actual peak rather than its deficit.
`FromBoolean` says that a / 2^h is the normalized spectrum of a sign function. -/
def booleanPeaks (h p : ℕ) : Set ℕ :=
  {r | ∃ (V : Type) (_ : AddCommGroup V) (_ : Module F V) (_ : Fintype V)
    (_ : Fintype (Form V)) (a : V → ℤ), FromBoolean a (2^h) ∧
    IsGreatest (Set.range (fun x => |a x|)) (p : ℤ) ∧ affineRank a = r}

theorem booleanPeaks_eq {h p : ℕ} (hp : p ≤ 2^h) :
    booleanPeaks h p = peakRanks h (2^h - p) := by
  have he : (2:ℤ)^h - ((2^h-p:ℕ):ℤ) = p := by
    rw [Nat.cast_sub hp,Nat.cast_pow,Nat.cast_ofNat,sub_sub_cancel]
  unfold peakRanks
  simp only [he]
  ext r
  constructor
  · rintro ⟨V,g,l,f,t,a,hf,hm,hr⟩
    exact ⟨V,g,l,f,a,(boolean_iff a).mp hf,hm,hr⟩
  · rintro ⟨V,g,l,f,a,hf,hm,hr⟩
    letI : Finite (Form V) := finite_form
    letI : Fintype (Form V) := Fintype.ofFinite _
    exact ⟨V,g,l,f,inferInstance,a,(boolean_iff a).mpr hf,hm,hr⟩

theorem sharp_boolean_peak (h p : ℕ) (hpos : 1 ≤ p) (hp : p ≤ 2^h) :
    IsGreatest (booleanPeaks h p)
      (∑ j ∈ Finset.range (h+1), min (2^h-p) (2^j)) := by
  rw [booleanPeaks_eq hp]
  exact sharp_peak _ _ (by omega)

theorem peak_table :
    ∀ z ∈ ([(1,62),(2,61),(4,59),(8,55),(16,47),(24,31),(30,11),(31,6),(32,0)] : List (ℕ × ℕ)),
      IsGreatest (booleanPeaks 5 z.1) z.2 := by
  have check : ∀ z ∈ ([(1,62),(2,61),(4,59),(8,55),(16,47),(24,31),(30,11),(31,6),(32,0)] :
      List (ℕ × ℕ)), 1 ≤ z.1 ∧ z.1 ≤ 2^5 ∧ capacity 5 (2^5-z.1) = z.2 := by decide
  intro z hz
  obtain ⟨h1,h2,h3⟩ := check z hz
  rw [← h3]
  exact sharp_boolean_peak _ _ h1 h2

#print axioms booleanPeaks_eq
#print axioms sharp_boolean_peak
#print axioms peak_table

end Tarannikov.Centre
