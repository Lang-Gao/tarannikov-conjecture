import Tarannikov.BranchScore

noncomputable section
open scoped Classical
namespace Tarannikov.Branch

variable {h k g l : ℕ} {P K : Type} [AddCommGroup P] [Module F P] [Fintype P]
  [Fintype K] [Zero K]
  {Q M : Type} [AddCommGroup Q] [Module F Q] [Fintype Q] [Fintype M] [Zero M]

/-- Copies of one point may be identified after projecting off a root. -/
def Related (A : Packet h) (C : Packet g) : Prop :=
  ∃ R : A.I → C.I → Prop, (∀ x, ∃ y, R x y) ∧ (∀ y, ∃ x, R x y) ∧
    ∀ x y a b, R x y → R a b → score A x a = score C y b

theorem Related.symm {A : Packet h} {C : Packet g} (hr : Related A C) : Related C A := by
  obtain ⟨R,hx,hy,hs⟩ := hr
  exact ⟨fun y x => R x y,hy,hx,fun y x b a u v => (hs x y a b u v).symm⟩

theorem transport {X Y U W : Type} {p : X → U} {q : Y → W} {R : X → Y → Prop}
    (hp : Function.Surjective p) (hq : Function.Surjective q)
    (hx : ∀ x, ∃ y, R x y) (hy : ∀ y, ∃ x, R x y)
    (he : ∀ x y a b, R x y → R a b → (p x = p a ↔ q y = q b)) :
    ∃ e : U ≃ W, ∀ x y, R x y → e (p x) = q y := by
  choose r hr using hp
  choose s hs using hx
  let d := fun i => q (s (r i))
  have hd (x y) (u : R x y) : d (p x) = q y :=
    (he _ _ x y (hs (r (p x))) u).mp (hr _)
  have hi : Function.Injective d := by
    intro i j hij
    simpa only [hr] using (he _ _ _ _ (hs (r i)) (hs (r j))).mpr hij
  have ho : Function.Surjective d := by
    intro j
    obtain ⟨y,rfl⟩ := hq j
    obtain ⟨x,u⟩ := hy y
    exact ⟨p x,hd x y u⟩
  exact ⟨Equiv.ofBijective d ⟨hi,ho⟩,hd⟩

theorem first_surjective (f : Fin (2^k) → Packet h) (K : Type) [Zero K] :
    Function.Surjective (fun x : Site f K => x.1) :=
  fun j => ⟨⟨j,Classical.choice (f j).inhabited,0⟩,rfl⟩

theorem match_root {B : Fan k P K} {C : Fan l Q M}
    {f : Fin (2^k) → Packet h} {d : Fin (2^l) → Packet g}
    (hb : LocalLaw B) (hc : LocalLaw C) (hk : 0 < k) (hl : 0 < l)
    (ha : 2 ≤ h+k) (hz : 2 ≤ g+l) (hf : ∀ i, Floor (f i)) (hd : ∀ j, Floor (d j))
    {R : Site f K → Site d M → Prop} (hx : ∀ x, ∃ y, R x y) (hy : ∀ y, ∃ x, R x y)
    (hs : ∀ x y a b, R x y → R a b → score (join B f) x a = score (join C d) y b) :
    ∃ e : Fin (2^k) ≃ Fin (2^l), ∀ x y, R x y → e x.1 = y.1 := by
  refine transport (first_surjective f K) (first_surjective d M) hx hy ?_
  intro x y a b u v
  exact (root_test B f hb hk ha hf x a).symm.trans (by
    rw [hs x y a b u v]; exact root_test C d hc hl hz hd y b)

theorem arity {B : Fan k P K} {C : Fan l Q M}
    {f : Fin (2^k) → Packet h} {d : Fin (2^l) → Packet g}
    (hb : LocalLaw B) (hc : LocalLaw C) (hk : 0 < k) (hl : 0 < l)
    (ha : 2 ≤ h+k) (hz : 2 ≤ g+l) (hf : ∀ i, Floor (f i)) (hd : ∀ j, Floor (d j))
    (hr : Related (join B f) (join C d)) : (2:ℕ)^k = 2^l := by
  obtain ⟨R,hx,hy,hs⟩ := hr
  obtain ⟨e,_⟩ := match_root hb hc hk hl ha hz hf hd hx hy hs
  simpa using Fintype.card_congr e

theorem descend {B : Fan k P K}
    {f d : Fin (2^k) → Packet h} (hb : LocalLaw B) (hk : 0 < k)
    (ha : 2 ≤ h+k) (hf : ∀ i, Floor (f i)) (hd : ∀ j, Floor (d j))
    (hr : Related (join B f) (join B d)) :
    ∃ e : Equiv.Perm (Fin (2^k)), ∀ i, Related (f i) (d (e i)) := by
  obtain ⟨R,hx,hy,hs⟩ := hr
  obtain ⟨e,he⟩ := match_root hb hb hk hk ha ha hf hd hx hy hs
  refine ⟨e,fun i => ⟨fun r s => ∃ y z, R ⟨i,r,y⟩ ⟨e i,s,z⟩,?_,?_,?_⟩⟩
  · intro r
    obtain ⟨⟨j,s,z⟩,hu⟩ := hx ⟨i,r,0⟩
    have hj : e i = j := he _ _ hu
    subst j
    exact ⟨s,0,z,hu⟩
  · intro s
    obtain ⟨⟨j,r,y⟩,hv⟩ := hy ⟨e i,s,0⟩
    have hj : j = i := e.injective (he _ _ hv)
    subst j
    exact ⟨r,y,0,hv⟩
  · rintro r s a b ⟨u,v,hu⟩ ⟨w,z,hv⟩
    have hh := hs _ _ _ _ hu hv
    rw [score_child B f hb,score_child B d hb] at hh
    exact Nat.eq_of_mul_eq_mul_left (by positivity) hh

#print axioms arity
#print axioms descend
end Tarannikov.Branch
