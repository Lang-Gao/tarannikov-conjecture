import Tarannikov.Piece

noncomputable section
open scoped Classical
namespace Tarannikov
namespace Graph

variable {V : Type} [AddCommGroup V] [Module F V]
variable {a : V → ℤ}

theorem f_cases (b : F) : b = 0 ∨ b = 1 := by
  fin_cases b
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem f_eq_one {b : F} (hb : b ≠ 0) : b = 1 :=
  (f_cases b).resolve_left hb

theorem add_self_zero (x : V) : x + x = 0 := by
  have h : (1 : F) + 1 = 0 := by decide
  calc
    x + x = ((1 : F) + 1) • x := by rw [add_smul, one_smul]
    _ = 0 := by rw [h, zero_smul]

theorem char_cases (u : Form V) (x : V) : char u x = 1 ∨ char u x = -1 := by
  by_cases h : u x = 0 <;> simp [char, h]

theorem char_ne_zero (u : Form V) (x : V) : char u x ≠ 0 := by
  rcases char_cases u x with h | h <;> omega

theorem char_square (u : Form V) (x : V) : char u x * char u x = 1 := by
  rcases char_cases u x with h | h <;> rw [h] <;> decide

private theorem sign_add_of_field (b c : F) :
    (if b + c = 0 then (1 : ℤ) else -1) =
      (if b = 0 then 1 else -1) * (if c = 0 then 1 else -1) := by
  rcases f_cases b with h | h <;> rcases f_cases c with k | k <;> rw [h, k] <;> decide

theorem char_add (u : Form V) (x y : V) :
    char u (x + y) = char u x * char u y := by
  unfold char
  rw [map_add]
  exact sign_add_of_field (u x) (u y)

theorem char_add_form (u v : Form V) (x : V) :
    char (u + v) x = char u x * char v x :=
  sign_add_of_field (u x) (v x)

theorem sgn_cases (z : ℤ) : sgn z = 1 ∨ sgn z = -1 := by
  by_cases h : 0 < z <;> simp [sgn, h]

theorem sgn_square (z : ℤ) : sgn z * sgn z = 1 := by
  rcases sgn_cases z with h | h <;> rw [h] <;> decide

theorem sgn_signed {k z : ℤ} (hk : k = 1 ∨ k = -1) (hz : z ≠ 0) :
    sgn (k * z) = k * sgn z := by
  rcases hk with rfl | rfl
  · simp
  · by_cases hp : 0 < z
    · simp [sgn, hp, le_of_lt hp]
    · have hn : z < 0 := by omega
      simp [sgn, hp, hn]

theorem neg_sgn_cases (z : ℤ) : -sgn z = 1 ∨ -sgn z = -1 := by
  rcases sgn_cases z with h | h <;> omega

def shearMap (p : V) (u : Form V) : V →ₗ[F] V :=
  LinearMap.id + u.smulRight p

theorem shearMap_apply (p : V) (u : Form V) (x : V) :
    shearMap p u x = x + u x • p := rfl

theorem shearMap_involutive {p : V} {u : Form V} (hu : u p = 0) :
    Function.Involutive (shearMap p u) := by
  intro x
  simp only [shearMap_apply, map_add, map_smul, hu, smul_zero, zero_smul, add_zero, add_assoc,
    add_self_zero]

def shear (p : V) (u : Form V) (hu : u p = 0) : V ≃ₗ[F] V :=
  LinearEquiv.ofInvolutive (shearMap p u) (shearMap_involutive hu)

theorem shear_apply (p : V) (u : Form V) (hu : u p = 0) (x : V) :
    shear p u hu x = x + u x • p := rfl

theorem shear_symm_apply (p : V) (u : Form V) (hu : u p = 0) (x : V) :
    (shear p u hu).symm x = x + u x • p := rfl

theorem shear_fixed {p : V} {u : Form V} {hu : u p = 0} {x : V} (hx : u x = 0) :
    shear p u hu x = x := by simp [shear_apply, hx]

theorem shear_moved {p : V} {u : Form V} {hu : u p = 0} {x : V} (hx : u x ≠ 0) :
    shear p u hu x = x + p := by simp [shear_apply, f_eq_one hx]

def Symmetry (a : V → ℤ) (e : V ≃ₗ[F] V) : Prop :=
  ∃ u : Form V, ∀ x, a (e x) = char u x * a x

theorem Symmetry.trans {e f : V ≃ₗ[F] V} (he : Symmetry a e) (hf : Symmetry a f) :
    Symmetry a (e.trans f) := by
  rcases he with ⟨u, hu⟩
  rcases hf with ⟨v, hv⟩
  refine ⟨u + v.comp e.toLinearMap, fun x => ?_⟩
  change a (f (e x)) = _
  rw [hv, hu, char_add_form]
  change char v (e x) * (char u x * a x) = (char u x * char v (e x)) * a x
  ring

theorem Symmetry.symm {e : V ≃ₗ[F] V} (he : Symmetry a e) : Symmetry a e.symm := by
  rcases he with ⟨u, hu⟩
  refine ⟨u.comp e.symm.toLinearMap, fun x => ?_⟩
  change a (e.symm x) = char u (e.symm x) * a x
  have h := hu (e.symm x)
  rw [e.apply_symm_apply] at h
  rw [h, ← mul_assoc, char_square, one_mul]

theorem Symmetry.mapsSupp {e : V ≃ₗ[F] V} (he : Symmetry a e) {x : V}
    (hx : x ∈ supp a) : e x ∈ supp a := by
  rcases he with ⟨u, hu⟩
  refine ⟨fun h => hx.1 (e.injective (h.trans e.map_zero.symm)), ?_⟩
  rw [hu]
  exact mul_ne_zero (char_ne_zero u x) hx.2

theorem shear_symmetry {p : V} {u : Form V} (hu : kill a p u) :
    Symmetry a (shear p u hu.1) := by
  rcases neg_sgn_cases (a p) with hs | hs
  · refine ⟨0, fun x => ?_⟩
    simp only [char, LinearMap.zero_apply, if_pos, one_mul]
    by_cases hx : u x = 0
    · rw [shear_fixed hx]
    · rw [shear_moved hx, hu.2 x hx, hs, one_mul]
  · refine ⟨u, fun x => ?_⟩
    by_cases hx : u x = 0
    · rw [shear_fixed hx]
      simp [char, hx]
    · rw [shear_moved hx, hu.2 x hx, hs]
      simp [char, hx]

theorem Symmetry.mapsKill {e : V ≃ₗ[F] V} (he : Symmetry a e) {p : V} {u : Form V}
    (hp : p ∈ supp a) (hu : kill a p u) :
    kill a (e p) (u.comp e.symm.toLinearMap) := by
  rcases he with ⟨α, hα⟩
  constructor
  · change u (e.symm (e p)) = 0
    simp [hu.1]
  · intro x hx
    let y := e.symm x
    have hy : u y ≠ 0 := hx
    have hxy : e y = x := by simp [y]
    rw [← hxy, ← map_add e, hα, hu.2 y hy, char_add, hα p, hα y,
      sgn_signed (char_cases α p) hp.2]
    ring

def Arrow (a : V → ℤ) (p q : V) : Prop :=
  p ∈ supp a ∧ q ∈ supp a ∧ ∃ u, kill a p u ∧ u q ≠ 0

def Mutual (a : V → ℤ) (p q : V) : Prop :=
  Arrow a p q ∧ Arrow a q p

theorem Arrow.irrefl (p : V) : ¬ Arrow a p p :=
  fun ⟨_, _, _, hu, hp⟩ => hp hu.1

theorem Mutual.symm {p q : V} (h : Mutual a p q) : Mutual a q p :=
  ⟨h.2, h.1⟩

theorem Symmetry.arrow {e : V ≃ₗ[F] V} (he : Symmetry a e) {p q : V}
    (h : Arrow a p q) : Arrow a (e p) (e q) := by
  rcases h with ⟨hp, hq, u, hu, hqu⟩
  refine ⟨he.mapsSupp hp, he.mapsSupp hq, u.comp e.symm.toLinearMap, he.mapsKill hp hu, ?_⟩
  change u (e.symm (e q)) ≠ 0
  rwa [e.symm_apply_apply]

theorem Symmetry.arrow_iff {e : V ≃ₗ[F] V} (he : Symmetry a e) {p q : V} :
    Arrow a (e p) (e q) ↔ Arrow a p q := by
  refine ⟨fun h => ?_, he.arrow⟩
  simpa only [e.symm_apply_apply] using he.symm.arrow h

theorem Symmetry.mutual {e : V ≃ₗ[F] V} (he : Symmetry a e) {p q : V}
    (h : Mutual a p q) : Mutual a (e p) (e q) :=
  ⟨he.arrow h.1, he.arrow h.2⟩

theorem Mutual.swap {p q : V} (h : Mutual a p q) :
    ∃ e : V ≃ₗ[F] V, Symmetry a e ∧ e p = q := by
  rcases h with ⟨⟨_, _, u, hu, huq⟩, ⟨_, _, v, hv, hvp⟩⟩
  refine ⟨(shear q v hv.1).trans (shear p u hu.1),
    (shear_symmetry hv).trans (shear_symmetry hu), ?_⟩
  have hupq : u (p + q) ≠ 0 := by simpa [map_add, hu.1] using huq
  change shear p u hu.1 (shear q v hv.1 p) = q
  rw [shear_moved hvp, shear_moved hupq]
  calc
    p + q + p = q + (p + p) := by abel
    _ = q := by rw [add_self_zero, add_zero]

theorem kill_vanishes_of_no_arrow {p q : V} (hp : p ∈ supp a) (hq : q ∈ supp a)
    (h : ¬ Arrow a p q) {u : Form V} (hu : kill a p u) : u q = 0 := by
  by_contra hn
  exact h ⟨hp, hq, u, hu, hn⟩

theorem kill_shear_axis {p q : V} {u v : Form V} (hu : kill a p u)
    (huq : u q ≠ 0) (hq : q ∈ supp a) (hv : kill a q v) (hvp : v p = 0) :
    kill a (q + p) v := by
  have h := (shear_symmetry hu).mapsKill hq hv
  have hvcomp : v.comp (shear p u hu.1).symm.toLinearMap = v := by
    ext x
    change v ((shear p u hu.1).symm x) = v x
    rw [shear_symm_apply, map_add, map_smul, hvp, smul_zero, add_zero]
  rw [shear_moved huq, hvcomp] at h
  exact h

theorem kill_mono_of_oneway {p q : V} (hpq : Arrow a p q) (hqp : ¬ Arrow a q p)
    {v : Form V} (hv : kill a q v) : kill a p v := by
  rcases hpq with ⟨hp, hq, u, hu, huq⟩
  have hvp := kill_vanishes_of_no_arrow hq hp hqp hv
  have hvqp := kill_shear_axis hu huq hq hv hvp
  have hsgn : sgn (a (q + p)) = -sgn (a p) * sgn (a q) := by
    rw [hu.2 q huq, sgn_signed (neg_sgn_cases (a p)) hq.2]
  refine ⟨hvp, fun x hx => ?_⟩
  have hvxq : v (x + q) ≠ 0 := by simpa [map_add, hv.1] using hx
  calc
    a (x + p) = a ((x + q) + (q + p)) := by
      rw [add_assoc x, ← add_assoc q, add_self_zero, zero_add]
    _ = -sgn (a (q + p)) * a (x + q) := hvqp.2 _ hvxq
    _ = -sgn (a p) * a x := by
      rw [hsgn, hv.2 x hx]
      calc
        _ = (sgn (a q) * sgn (a q)) * (-sgn (a p) * a x) := by ring
        _ = _ := by rw [sgn_square, one_mul]

end Graph
end Tarannikov

