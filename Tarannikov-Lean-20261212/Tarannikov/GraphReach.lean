import Tarannikov.GraphBase

noncomputable section
open scoped Classical
namespace Tarannikov
namespace Graph

variable {V : Type} [AddCommGroup V] [Module F V]
variable {a : V → ℤ}

abbrev Reach (a : V → ℤ) := Relation.ReflTransGen (Mutual a)

theorem reach_symm {p q : V} (h : Reach a p q) : Reach a q p :=
  Relation.ReflTransGen.symmetric (fun _ _ => Mutual.symm) h

theorem reach_support {p q : V} (hp : p ∈ supp a) (h : Reach a p q) : q ∈ supp a := by
  induction h with
  | refl => exact hp
  | tail _ h _ => exact h.1.2.1

theorem Symmetry.mapsReach {e : V ≃ₗ[F] V} (he : Symmetry a e) {p q : V}
    (h : Reach a p q) : Reach a (e p) (e q) :=
  h.lift e (fun _ _ => he.mutual)

theorem reach_swap {p q : V} (h : Reach a p q) :
    ∃ e : V ≃ₗ[F] V, Symmetry a e ∧ e p = q := by
  induction h with
  | refl =>
    refine ⟨LinearEquiv.refl F V, ⟨0, fun x => ?_⟩, rfl⟩
    simp [char]
  | tail _ h ih =>
    rcases ih with ⟨e, he, hep⟩
    rcases Mutual.swap h with ⟨f, hf, hfp⟩
    exact ⟨e.trans f, he.trans hf, by change f (e p) = _; rw [hep, hfp]⟩

theorem reach_cross {x y : V} (h : Reach a x y) {B : Set V} (hx : x ∈ B) (hy : y ∉ B) :
    ∃ p q, Reach a x p ∧ Reach a x q ∧ p ∈ B ∧ q ∉ B ∧ Mutual a p q := by
  induction h with
  | refl => exact (hy hx).elim
  | @tail p q h hpq ih =>
    by_cases hp : p ∈ B
    · exact ⟨p, q, h, h.tail hpq, hp, hy, hpq⟩
    · exact ih hp

def Sink (a : V → ℤ) (p : V) : Prop :=
  ∀ ⦃q r⦄, Reach a p q → Arrow a q r → Reach a p r

theorem sink_of_reach {p q : V} (hp : Sink a p) (h : Reach a p q) : Sink a q :=
  fun {_ _} hr hrs => (reach_symm h).trans (hp (h.trans hr) hrs)

theorem sink_has_oneway_of_not {p : V} (hp : ¬ Sink a p) :
    ∃ q, Arrow a p q ∧ ¬ Arrow a q p := by
  unfold Sink at hp
  push_neg at hp
  rcases hp with ⟨r, q, hpr, hrq, hn⟩
  rcases reach_swap (reach_symm hpr) with ⟨e, he, her⟩
  refine ⟨e q, ?_, ?_⟩
  · simpa only [her] using he.arrow hrq
  · intro h
    rw [← her] at h
    have hqr := he.arrow_iff.mp h
    exact hn (hpr.tail ⟨hrq, hqr⟩)

theorem shear_preserves_reach {p x : V} {u : Form V} (hu : kill a p u)
    (h : Reach a p x) (hx : u x ≠ 0) : Reach a p (x + p) := by
  have he := (shear_symmetry hu).mapsReach h
  simpa only [shear_fixed hu.1, shear_moved hx] using he

variable [Fintype V]

def outgoing (a : V → ℤ) (p : V) : Finset V :=
  Finset.univ.filter (Arrow a p)

@[simp] theorem mem_outgoing {p q : V} : q ∈ outgoing a p ↔ Arrow a p q := by
  simp [outgoing]

theorem outgoing_map {p : V} {e : V ≃ₗ[F] V} (he : Symmetry a e) :
    (outgoing a p).map e.toEquiv.toEmbedding = outgoing a (e p) := by
  ext q
  simp only [Finset.mem_map, mem_outgoing]
  constructor
  · rintro ⟨r, hr, rfl⟩
    exact he.arrow hr
  · intro h
    refine ⟨e.symm q, ?_, e.apply_symm_apply q⟩
    apply he.arrow_iff.mp
    simpa only [e.apply_symm_apply] using h

theorem reach_outgoing_card {p q : V} (h : Reach a p q) :
    (outgoing a p).card = (outgoing a q).card := by
  rcases reach_swap h with ⟨e, he, hep⟩
  rw [← hep, ← outgoing_map he, Finset.card_map]

theorem outgoing_card_lt_of_oneway {p q : V} (hpq : Arrow a p q) (hqp : ¬ Arrow a q p) :
    (outgoing a q).card < (outgoing a p).card := by
  have hs : outgoing a q ⊆ outgoing a p := by
    intro r hr
    rcases mem_outgoing.mp hr with ⟨_, hr, u, hu, hur⟩
    exact mem_outgoing.mpr ⟨hpq.1, hr, u, kill_mono_of_oneway hpq hqp hu, hur⟩
  exact Finset.card_lt_card ((Finset.ssubset_iff_of_subset hs).mpr
    ⟨q, mem_outgoing.mpr hpq, fun h => Arrow.irrefl q (mem_outgoing.mp h)⟩)

theorem reach_mutual_of_arrow {p q : V} (h : Reach a p q) (hpq : Arrow a p q) :
    Mutual a p q := by
  refine ⟨hpq, ?_⟩
  by_contra hqp
  exact (outgoing_card_lt_of_oneway hpq hqp).ne (reach_outgoing_card h).symm

theorem exists_sink_target {p : V} (hp : p ∈ supp a) :
    ∃ q, q ∈ supp a ∧ Sink a q ∧ (q = p ∨ Arrow a p q) := by
  generalize hn : (outgoing a p).card = n
  induction n using Nat.strong_induction_on generalizing p with
  | h n ih =>
    by_cases hs : Sink a p
    · exact ⟨p, hp, hs, Or.inl rfl⟩
    · rcases sink_has_oneway_of_not hs with ⟨q, hpq, hqp⟩
      have hlt := outgoing_card_lt_of_oneway hpq hqp
      rw [hn] at hlt
      rcases ih _ hlt hpq.2.1 rfl with ⟨r, hr, hsr, h⟩
      refine ⟨r, hr, hsr, Or.inr ?_⟩
      rcases h with rfl | ⟨_, _, u, hu, hur⟩
      · exact hpq
      · exact ⟨hp, hr, u, kill_mono_of_oneway hpq hqp hu, hur⟩

theorem sink_mutual_neighbor (ha : Terminal a) {p : V} (hp : p ∈ supp a) (hs : Sink a p) :
    ∃ q, Mutual a p q := by
  rcases ha p hp with ⟨u, hu, q, hq, huq⟩
  have hpq : Arrow a p q := ⟨hp, hq, u, hu, huq⟩
  exact ⟨q, reach_mutual_of_arrow (hs Relation.ReflTransGen.refl hpq) hpq⟩

def component (a : V → ℤ) (p : V) : Finset V :=
  Finset.univ.filter (Reach a p)

@[simp] theorem mem_component {p x : V} : x ∈ component a p ↔ Reach a p x := by
  simp [component]

theorem mem_own_component (p : V) : p ∈ component a p :=
  mem_component.mpr Relation.ReflTransGen.refl

theorem reach_of_mem_component {p x y : V} (hx : x ∈ component a p) (hy : y ∈ component a p) :
    Reach a x y :=
  (reach_symm (mem_component.mp hx)).trans (mem_component.mp hy)

theorem component_eq_of_reach {p q : V} (h : Reach a p q) : component a p = component a q := by
  ext x
  simp only [mem_component]
  exact ⟨fun hp => (reach_symm h).trans hp, h.trans⟩

theorem component_disjoint_of_ne {p q : V} (h : component a p ≠ component a q) :
    Disjoint (component a p) (component a q) := by
  refine Finset.disjoint_left.mpr (fun {x} hx hy => ?_)
  have hp := mem_component.mp hx
  have hq := mem_component.mp hy
  exact h (component_eq_of_reach (hp.trans (reach_symm hq)))

theorem comp_add_of_kill {p x y : V} {u : Form V} (hx : x ∈ component a p)
    (hy : y ∈ component a p) (hu : kill a x u) (huy : u y ≠ 0) :
    y + x ∈ component a p :=
  mem_component.mpr ((mem_component.mp hx).trans
    (shear_preserves_reach hu (reach_of_mem_component hx hy) huy))

end Graph
end Tarannikov

