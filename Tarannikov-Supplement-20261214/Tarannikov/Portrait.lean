import Tarannikov.CentreSharp
import Tarannikov.RemainderGeometry
import Tarannikov.Boolean

/-! Affine readings on a labelled support. -/
noncomputable section
open scoped Classical
open Module
namespace Tarannikov.Portrait

variable {I : Type} {V : Type} [AddCommGroup V] [Module F V]

def pm (b : F) : ℤ := if b = 0 then 1 else -1
@[simp] theorem pm_zero : pm 0 = 1 := by decide
@[simp] theorem pm_one : pm 1 = -1 := by decide
@[simp] theorem pm_abs (x : F) : |pm x| = 1 := by rcases bit x with rfl | rfl <;> decide
theorem pm_add (x y : F) : pm (x+y) = pm x * pm y := by
  rcases bit x with rfl | rfl <;> rcases bit y with rfl | rfl <;> decide

def readMap (p : I → V) : Form (F × V) →ₗ[F] (I → F) where
  toFun u i := u (1,p i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def readings (p : I → V) := LinearMap.range (readMap p)

theorem mem_readings (p : I → V) (w : I → F) :
    w ∈ readings p ↔ ∃ (c : F) (v : Form V), ∀ i, w i = c + v (p i) := by
  constructor
  · rintro ⟨u,rfl⟩
    refine ⟨u (1,0),u.comp (LinearMap.inr F F V),fun i => ?_⟩
    change u (1,p i) = u (1,0) + u (0,p i)
    rw [← map_add]
    simp
  · rintro ⟨c,v,h⟩
    refine ⟨c • LinearMap.fst F F V + v.comp (LinearMap.snd F F V),?_⟩
    funext i
    change c * 1 + v (p i) = w i
    rw [mul_one,h]

theorem readings_one (p : I → V) : (fun _ => (1 : F)) ∈ readings p :=
  (mem_readings _ _).mpr ⟨1,0,fun _ => by simp⟩

def Separates (D : Submodule F (I → F)) : Prop :=
  ∀ i j : I, (∀ w ∈ D, w i = w j) → i = j

theorem readings_separate {p : I → V} (hp : Function.Injective p) :
    Separates (readings p) := by
  intro i j he
  apply hp
  by_contra h
  obtain ⟨u,hu⟩ := detect (sub_ne_zero.mpr h)
  have hh := he (fun k => u (p k)) ((mem_readings _ _).mpr ⟨0,u,fun k => (zero_add _).symm⟩)
  change u (p i) = u (p j) at hh
  exact hu (by rw [map_sub,hh,sub_self])

theorem rank_readings [Finite V] (p : I → V) [Nonempty I] :
    finrank F (readings p) = finrank F (vectorSpan F (Set.range p)) + 1 := by
  rw [← homogenizedRank_eq_affine_dimension (Set.range p) (Set.range_nonempty p)]
  let S := {z : F × V | z.1 = 1 ∧ z.2 ∈ Set.range p}
  have hk : LinearMap.ker (readMap p) = (Submodule.span F S).dualAnnihilator := by
    apply SetLike.coe_injective
    rw [Submodule.coe_dualAnnihilator_span]
    ext u
    change readMap p u = 0 ↔ S ⊆ LinearMap.ker u
    constructor
    · rintro e ⟨b,x⟩ ⟨hb,i,hi⟩
      change b = 1 at hb
      change p i = x at hi
      subst b
      subst x
      exact congrFun e i
    · intro he
      funext i
      exact he (show (1,p i) ∈ S from ⟨rfl,i,rfl⟩)
  have he := LinearMap.finrank_range_add_finrank_ker (readMap p)
  rw [hk, Subspace.dual_finrank_eq] at he
  have hd := Subspace.finrank_add_finrank_dualAnnihilator_eq (Submodule.span F S)
  exact Nat.add_right_cancel (he.trans hd.symm)

def Describes (p : I → V) (s : I → ℤ) (a : V → ℤ) : Prop :=
  Function.Injective p ∧ Set.range p = Function.support a ∧ ∀ i, a (p i) = s i

def Bias [Fintype I] (s : I → ℤ) (w : I → F) : ℤ := ∑ i, s i * pm (w i)

def Extremal [Fintype V] (h : ℕ) (a : V → ℤ) : Prop :=
  Flat a (2^h) ∧ affineRank a + 2 = 2^(h+1)

variable [Fintype V]

theorem extremal_unit {h : ℕ} {a : V → ℤ} (ha : Extremal h a) (x : V) (hx : a x ≠ 0) :
    |a x| = 1 := by
  have hf : Flat (fun y => a (y+x)) (2^h) := by
    intro u
    rw [walsh_shift,abs_mul,char_abs,mul_one,ha.1]
  have hr := integer_bound _ hf
  rw [zero_add,← affineRank_shift a hx] at hr
  have he : (affineRank a : ℤ) + 2 = 2^(h+1) := by exact_mod_cast ha.2
  have := abs_pos.mpr hx
  omega

variable [Fintype I]

theorem bias_eq {s : I → ℤ} {a : V → ℤ} {p : I → V}
    (hp : Describes p s a) (c : F) (u : Form V) :
    Bias s (fun i => c + u (p i)) = pm c * walsh a u := by
  unfold Bias walsh
  rw [Finset.mul_sum]
  refine Fintype.sum_of_injective p hp.1 _ _ ?_ ?_
  · intro x hx
    rw [hp.2.1] at hx
    have h : a x = 0 := not_ne_iff.mp hx
    simp [h]
  · intro i
    rw [hp.2.2,pm_add]
    change s i * (pm c * pm (u (p i))) = pm c * (s i * pm (u (p i)))
    ring

theorem flat_iff {s : I → ℤ} {a : V → ℤ} {p : I → V} {m : ℤ}
    (hp : Describes p s a) :
    Flat a m ↔ ∀ w ∈ readings p, |Bias s w| = m := by
  constructor
  · intro hf w hw
    obtain ⟨c,u,he⟩ := (mem_readings _ _).mp hw
    rw [funext he,bias_eq hp,abs_mul,pm_abs,one_mul,hf]
  · intro he u
    have h := he (fun i => 0 + u (p i))
      ((mem_readings _ _).mpr ⟨0,u,fun i => rfl⟩)
    rwa [bias_eq hp,pm_zero,one_mul] at h

/-- A signed binary code specified without Walsh transforms or ambient spectra. -/
structure Model (h : ℕ) (D : Submodule F (I → F)) (s : I → ℤ) : Prop where
  units : ∀ i, |s i| = 1
  ones : (fun _ => (1:F)) ∈ D
  separates : Separates D
  dimension : finrank F D + 1 = 2^(h+1)
  weights : ∀ w ∈ D, |Bias s w| = 2^h

theorem extremal_iff [Nonempty I] {h : ℕ} {s : I → ℤ} {a : V → ℤ} {p : I → V}
    (hp : Describes p s a) :
    Extremal h a ↔ Model h (readings p) s := by
  have hd : finrank F (readings p) = affineRank a + 1 := by
    rw [rank_readings,hp.2.1]; rfl
  constructor
  · intro he
    refine ⟨?_,readings_one p, readings_separate hp.1,by rw [hd]; exact he.2,
      (flat_iff hp).mp he.1⟩
    intro i
    rw [← hp.2.2]
    exact extremal_unit he _ (show p i ∈ Function.support a by rw [← hp.2.1]; exact ⟨i,rfl⟩)
  · intro hm
    exact ⟨(flat_iff hp).mpr hm.weights,by have := hm.dimension; omega⟩

#print axioms extremal_unit
#print axioms extremal_iff
end Tarannikov.Portrait
