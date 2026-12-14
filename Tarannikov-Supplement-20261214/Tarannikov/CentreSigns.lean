import Tarannikov.CentreTwins

noncomputable section
open scoped Classical
open Module
namespace Tarannikov.Centre
open Graph

variable {V : Type} [AddCommGroup V] [Module F V] {a : V → ℤ}

def pol (i : F) : ℤ := if i = 0 then 1 else -1

theorem pol_add (i j : F) : pol (i+j) = pol i * pol j := by
  rcases bit i with rfl | rfl <;> rcases bit j with rfl | rfl <;> decide

theorem pol_val (i : F) : pol i = 1 ∨ pol i = -1 := by
  unfold pol
  split <;> simp

theorem pol_ne_zero (i : F) : pol i ≠ 0 := by
  rcases pol_val i with h|h <;> omega

theorem neg_sgn_bit (x : ℤ) : ∃ i, pol i = -sgn x := by
  rcases neg_sgn_cases x with h|h
  · exact ⟨0,h.symm⟩
  · exact ⟨1,by rw [h]; decide⟩

def Tagged (a : V → ℤ) (C : Finset V) (x : V) (i : F) : Prop :=
  (x ∈ C ∧ pol i = -sgn (a x)) ∨
  (x ∈ translationSpace a C ∧ UniformShift a C x (pol i))

theorem tagged_zero (a : V → ℤ) (C : Finset V) : Tagged a C 0 0 :=
  Or.inr ⟨Submodule.zero_mem _, uniformShift_zero a C⟩

theorem tag_translate {C : Finset V} {x t : V} {i j : F}
    (hx : x ∈ C) (hn : a x ≠ 0) (hi : pol i = -sgn (a x))
    (h : UniformShift a C t (pol j)) : Tagged a C (x+t) (i+j) := by
  refine Or.inl ⟨(h x hx).1, ?_⟩
  rw [pol_add, hi, (h x hx).2, sgn_signed (pol_val _) hn]
  ring

variable [Fintype V]

theorem tag_pair (hd : Deep a) {r p q : V}
    (hr : r ∈ supp a) (hs : Sink a r) {i j : F}
    (hp : p ∈ component a r) (hi : pol i = -sgn (a p))
    (hq : q ∈ component a r) (hj : pol j = -sgn (a q)) :
    Tagged a (component a r) (p+q) (i+j) := by
  by_cases hadj : Arrow a p q
  · obtain ⟨_, hqs, u, hu, huq⟩ := hadj
    rw [add_comm p q]
    refine Or.inl ⟨comp_add_of_kill hp hq hu huq, ?_⟩
    rw [pol_add, hi, hj, hu.2 _ huq, sgn_signed (neg_sgn_cases _) hqs.2]
    ring
  · have ht := nonedge_shift hd hs hr hp hq hadj
    refine Or.inr ⟨ht, ?_⟩
    obtain ⟨_, s, hsgn, h⟩ := (show IsTranslation a (component a r) (p+q) from ht)
    have he := (h p hp).2
    rw [← add_assoc, self_zero, zero_add] at he
    have hv : pol (i+j) = s := by
      have hn := (reach_support hr (mem_component.mp hp)).2
      rw [pol_add, hi, hj, he, sgn_signed hsgn hn]
      calc
        _ = s * (sgn (a p) * sgn (a p)) := by ring
        _ = s := by rw [sgn_sq, mul_one]
    rwa [hv]

theorem tagged_add (hd : Deep a) {r : V} (hr : r ∈ supp a) (hs : Sink a r)
    {p q : V} {i j : F} (hp : Tagged a (component a r) p i)
    (hq : Tagged a (component a r) q j) :
    Tagged a (component a r) (p+q) (i+j) := by
  rcases hp with ⟨hp,hi⟩ | ⟨hp,hi⟩ <;> rcases hq with ⟨hq,hj⟩ | ⟨hq,hj⟩
  · exact tag_pair hd hr hs hp hi hq hj
  · exact tag_translate hp (reach_support hr (mem_component.mp hp)).2 hi hj
  · rw [add_comm p q, add_comm i j]
    exact tag_translate hq (reach_support hr (mem_component.mp hq)).2 hj hi
  · refine Or.inr ⟨Submodule.add_mem _ hp hq, ?_⟩
    rw [pol_add]
    exact hi.add hj

def taggedGraph (hd : Deep a) {r : V} (hr : r ∈ supp a) (hs : Sink a r) :
    Submodule F (V × F) where
  carrier := {z | Tagged a (component a r) z.1 z.2}
  zero_mem' := tagged_zero _ _
  add_mem' := fun h h' => tagged_add hd hr hs h h'
  smul_mem' b {z} hz := by
    rcases bit b with rfl | rfl
    · rw [zero_smul]
      exact tagged_zero _ _
    · rwa [one_smul]

def normals (C : Finset V) : Submodule F V := Submodule.span F (C : Set V)

theorem mem_tagged_normal (hd : Deep a) {r : V} (hr : r ∈ supp a) (hs : Sink a r)
    {x : V} (hx : x ∈ normals (component a r)) :
    x ∈ component a r ∨ x ∈ translationSpace a (component a r) := by
  let B := taggedGraph hd hr hs
  have hle : normals (component a r) ≤ B.map (LinearMap.fst F V F) := by
    apply Submodule.span_le.mpr
    intro p hp
    obtain ⟨i,hi⟩ := neg_sgn_bit (a p)
    exact ⟨(p,i), Or.inl ⟨hp,hi⟩, rfl⟩
  obtain ⟨⟨p,i⟩,ht,he⟩ := hle hx
  change p = x at he
  subst p
  exact Or.imp And.left And.left (show Tagged a (component a r) x i from ht)

theorem signed_normal (hd : Deep a) {r : V} (hr : r ∈ supp a) (hs : Sink a r) :
    ∃ u : Form V, ∀ x ∈ component a r, char u x = -sgn (a x) := by
  let B := taggedGraph hd hr hs
  have hn : ((0,1) : V × F) ∉ B := by
    intro h
    rcases (show Tagged a (component a r) 0 1 from h) with ⟨h0,_⟩ | ⟨_,ht⟩
    · exact (reach_support hr (mem_component.mp h0)).1 rfl
    · have he := (ht r (mem_own_component r)).2
      rw [add_zero, show pol 1 = -1 by decide] at he
      exact hr.2 (by omega)
  obtain ⟨w,hw,hbot⟩ := B.exists_dual_map_eq_bot_of_nmem hn (by infer_instance)
  let u := w.comp (LinearMap.inl F V F)
  refine ⟨u, fun x hx => ?_⟩
  obtain ⟨i,hi⟩ := neg_sgn_bit (a x)
  have hm : (x,i) ∈ B := Or.inl ⟨hx,hi⟩
  have he := Submodule.mem_map_of_mem hm (f := w)
  rw [hbot, Submodule.mem_bot] at he
  have hu : u x = i := by
    change w (x,0) = i
    rcases bit i with rfl | rfl
    · exact he
    · have hs' : ((x,0) : V × F) + (0,1) = (x,1) := by simp
      have h : w (x,0) + 1 = 0 := by rw [← bit_one hw, ← map_add, hs']; exact he
      rcases bit (w (x,0)) with hz|hz
      · rw [hz, zero_add] at h
        exact (one_ne_zero h).elim
      · exact hz
  exact (congrArg pol hu).trans hi

end Tarannikov.Centre
