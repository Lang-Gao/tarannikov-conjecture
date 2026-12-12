import Tarannikov.GraphReach

noncomputable section
open scoped Classical
namespace Tarannikov
namespace Graph

variable {V : Type} [AddCommGroup V] [Module F V]
variable {a : V → ℤ}

def componentForms (a : V → ℤ) (C : Finset V) : Submodule F (Form V) :=
  Submodule.span F {u | ∃ p ∈ C, kill a p u}

theorem kill_mem_forms {C : Finset V} {p : V} (hp : p ∈ C) {u : Form V}
    (hu : kill a p u) : u ∈ componentForms a C :=
  Submodule.subset_span ⟨p, hp, hu⟩

def Annihilates (M : Submodule F (Form V)) (t : V) : Prop :=
  ∀ u ∈ M, u t = 0

def UniformShift (a : V → ℤ) (C : Finset V) (t : V) (k : ℤ) : Prop :=
  ∀ x ∈ C, x + t ∈ C ∧ a (x + t) = k * a x

omit [Module F V] in
theorem uniformShift_zero (a : V → ℤ) (C : Finset V) : UniformShift a C 0 1 :=
  fun x hx => by simp [hx]

omit [Module F V] in
theorem UniformShift.add {C : Finset V} {t s : V} {k l : ℤ}
    (ht : UniformShift a C t k) (hs : UniformShift a C s l) :
    UniformShift a C (t + s) (k * l) := by
  intro x hx
  have h := ht (x + s) (hs x hx).1
  have he : x + (t + s) = x + s + t := by abel
  rw [he]
  exact ⟨h.1, by rw [h.2, (hs x hx).2, mul_assoc]⟩

def IsTranslation (a : V → ℤ) (C : Finset V) (t : V) : Prop :=
  Annihilates (componentForms a C) t ∧
    ∃ k : ℤ, (k = 1 ∨ k = -1) ∧ UniformShift a C t k

theorem translation_zero (a : V → ℤ) (C : Finset V) : IsTranslation a C 0 :=
  ⟨fun u _ => u.map_zero, 1, Or.inl rfl, uniformShift_zero a C⟩

theorem IsTranslation.add {C : Finset V} {t s : V}
    (ht : IsTranslation a C t) (hs : IsTranslation a C s) :
    IsTranslation a C (t + s) := by
  rcases ht with ⟨ha, k, hk, hkt⟩
  rcases hs with ⟨hb, l, hl, hls⟩
  refine ⟨fun u hu => by rw [map_add, ha u hu, hb u hu, add_zero], k * l, ?_, hkt.add hls⟩
  rcases hk with rfl | rfl <;> rcases hl with rfl | rfl <;> norm_num

def translationSpace (a : V → ℤ) (C : Finset V) : Submodule F V where
  carrier := IsTranslation a C
  zero_mem' := translation_zero a C
  add_mem' := IsTranslation.add
  smul_mem' b {t} ht := by
    change IsTranslation a C (b • t)
    rcases f_cases b with rfl | rfl
    · simpa only [zero_smul] using translation_zero a C
    · simpa only [one_smul] using ht

theorem translation_perp {C : Finset V} {t : V} (ht : t ∈ translationSpace a C) :
    Annihilates (componentForms a C) t :=
  (show IsTranslation a C t from ht).1

theorem annihilator_add_of_equal {M : Submodule F (Form V)} {x y : V}
    (h : ∀ u ∈ M, u x = u y) : Annihilates M (x + y) := by
  intro u hu
  rw [map_add, h u hu, add_self_zero]

theorem label_add_eq {M : Submodule F (Form V)} {x t : V} (ht : Annihilates M t) :
    ∀ u ∈ M, u x = u (x + t) := by
  intro u hu
  rw [map_add, ht u hu, add_zero]

variable [Fintype V]

theorem forms_annihilate_outside {r x : V} (hr : r ∈ supp a) (hs : Sink a r)
    (hx : x ∈ supp a) (hn : x ∉ component a r) :
    Annihilates (componentForms a (component a r)) x := by
  have hle : componentForms a (component a r) ≤ LinearMap.ker (Module.Dual.eval F V x) := by
    apply Submodule.span_le.mpr
    rintro u ⟨p, hp, hu⟩
    change u x = 0
    have hrp := mem_component.mp hp
    exact kill_vanishes_of_no_arrow (reach_support hr hrp) hx
      (fun h => hn (mem_component.mpr (hs hrp h))) hu
  exact fun u hu => hle hu

theorem forms_visible (ha : Terminal a) {r x : V} (hr : r ∈ supp a) (hs : Sink a r)
    (hx : x ∈ component a r) : ∃ u ∈ componentForms a (component a r), u x ≠ 0 := by
  have hrx := mem_component.mp hx
  rcases sink_mutual_neighbor ha (reach_support hr hrx) (sink_of_reach hs hrx) with ⟨y, hxy⟩
  have hy := mem_component.mpr (hrx.tail hxy)
  rcases hxy.2 with ⟨_, _, u, hu, hux⟩
  exact ⟨u, kill_mem_forms hy hu, hux⟩

theorem moves_of_arrow {r p q : V} (hp : p ∈ component a r)
    (hpq : Arrow a p q) : moves (component a r) (translationSpace a (component a r)) p q := by
  rcases hpq with ⟨_, _, u, hu, huq⟩
  refine ⟨u, hu.1, huq, fun t ht => translation_perp ht u (kill_mem_forms hp hu), ?_⟩
  exact fun x hx hux => comp_add_of_kill hp hx hu hux

-- Two shears along axes with the same label give translation by their sum
-- on every mutual neighbour of the first axis.
theorem same_label_shift_step {r x x' y : V}
    (hx : x ∈ component a r) (hx' : x' ∈ component a r)
    (hlabel : ∀ u ∈ componentForms a (component a r), u x = u x')
    (hxy : Mutual a x y) :
    y + (x + x') ∈ component a r ∧
      a (y + (x + x')) = (-sgn (a x')) * (-sgn (a x)) * a y := by
  have hy := mem_component.mpr ((mem_component.mp hx).tail hxy)
  rcases hxy with ⟨⟨_, _, u, hu, huy⟩, ⟨hyS, hxS, v, hv, hvx⟩⟩
  have hvx' : v x' ≠ 0 := by
    rwa [← hlabel v (kill_mem_forms hy hv)]
  have hyx' : Arrow a y x' :=
    ⟨hyS, reach_support hxS (reach_of_mem_component hx hx'), v, hv, hvx'⟩
  have h := reach_mutual_of_arrow (reach_of_mem_component hy hx') hyx'
  rcases h.2 with ⟨_, _, w, hw, hwy⟩
  have hwx : w x = 0 := (hlabel w (kill_mem_forms hx' hw)).trans hw.1
  have hwyx : w (y + x) ≠ 0 := by rwa [map_add, hwx, add_zero]
  rw [← add_assoc]
  exact ⟨comp_add_of_kill hx' (comp_add_of_kill hx hy hu huy) hw hwyx,
    by rw [hw.2 _ hwyx, hu.2 _ huy, mul_assoc]⟩

-- A signed translation at one vertex propagates to the entire component.
theorem uniform_of_one {r x t : V} {k : ℤ} (hx : x ∈ component a r)
    (ht : Annihilates (componentForms a (component a r)) t) (hk : k = 1 ∨ k = -1)
    (hxt : x + t ∈ component a r) (he : a (x + t) = k * a x) :
    UniformShift a (component a r) t k := by
  have hprop : ∀ y, Reach a x y →
      y + t ∈ component a r ∧ a (y + t) = k * a y := by
    intro y hxy
    induction hxy with
    | refl => exact ⟨hxt, he⟩
    | @tail z y hxz hzy ih =>
      have hz : z ∈ component a r := mem_component.mpr ((mem_component.mp hx).trans hxz)
      have h := same_label_shift_step hz ih.1 (label_add_eq ht) hzy
      have ht' : z + (z + t) = t := by rw [← add_assoc, add_self_zero, zero_add]
      have hsgn : sgn (a (z + t)) = k * sgn (a z) := by
        rw [ih.2, sgn_signed hk hzy.1.1.2]
      rw [ht', hsgn] at h
      have hk' : -(k * sgn (a z)) * (-sgn (a z)) = k := by
        calc
          _ = k * (sgn (a z) * sgn (a z)) := by ring
          _ = k := by rw [sgn_square, mul_one]
      rwa [hk'] at h
  exact fun y hy => hprop y (reach_of_mem_component hx hy)

theorem same_label_translation {r x y : V}
    (hx : x ∈ component a r) (hy : y ∈ component a r)
    (hlabel : ∀ u ∈ componentForms a (component a r), u x = u y) :
    x + y ∈ translationSpace a (component a r) := by
  rcases reach_swap (reach_of_mem_component hx hy) with ⟨e, ⟨u, hu⟩, hex⟩
  have h := hu x
  rw [hex] at h
  have ht := annihilator_add_of_equal hlabel
  have he : x + (x + y) = y := by rw [← add_assoc, add_self_zero, zero_add]
  exact ⟨ht, char u x, char_cases u x, uniform_of_one hx ht (char_cases u x)
    (he.symm ▸ hy) (he.symm ▸ h)⟩

-- A terminal vertex reached from an outside axis supplies its translation
-- witness. The reverse half of a mutual edge detects the translated vertex.
theorem outside_axis_translation (ha : Terminal a) {r p : V}
    (hs : Sink a r) (hp : p ∉ component a r) (hpr : Arrow a p r) :
    p ∈ translationSpace a (component a r) := by
  rcases hpr with ⟨hpS, hrS, u, hu, hur⟩
  have ht := forms_annihilate_outside hrS hs hpS hp
  rcases sink_mutual_neighbor ha hrS hs with ⟨q, hrq, hqr⟩
  have hq : q ∈ component a r := mem_component.mpr (Relation.ReflTransGen.single ⟨hrq, hqr⟩)
  rcases hqr with ⟨hqS, _, v, hv, hvr⟩
  have hvrp : v (r + p) ≠ 0 := by rwa [map_add, ht v (kill_mem_forms hq hv), add_zero]
  have hrpS := (shear_symmetry hu).mapsSupp hrS
  rw [shear_moved hur] at hrpS
  have hrp : r + p ∈ component a r :=
    mem_component.mpr (hs (mem_component.mp hq) ⟨hqS, hrpS, v, hv, hvrp⟩)
  exact ⟨ht, -sgn (a p), neg_sgn_cases (a p),
    uniform_of_one (mem_own_component r) ht (neg_sgn_cases (a p)) hrp (hu.2 r hur)⟩

end Graph
end Tarannikov

