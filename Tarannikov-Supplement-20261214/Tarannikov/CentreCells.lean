import Tarannikov.CentreSigns
import Tarannikov.CentrePacking

noncomputable section
open scoped Classical
open Module
namespace Tarannikov.Centre
open Graph
variable {V : Type} [AddCommGroup V] [Module F V] {a : V → ℤ}

structure Pulse (a : V → ℤ) (C : Finset V) where
  u : Form V
  w : Form V
  signs : ∀ x ∈ C, char u x = -sgn (a x)
  inside : ∀ x ∈ C, x ∈ supp a
  outside : ∀ x ∈ supp a, x ∉ C → w x = 0
  hits : ∃ p ∈ C, w p ≠ 0
  pure : ∀ x ∈ normals C, w x ≠ 0 → x ∈ C

variable [Fintype V]

theorem pulse_exists (hd : Deep a) {C : Finset V} (hC : C ∈ sinkComponents a) :
    Nonempty (Pulse a C) := by
  obtain ⟨r, hr, hs, rfl⟩ := mem_sinkComponents.mp hC
  obtain ⟨u,hu⟩ := signed_normal hd hr hs
  obtain ⟨w,hw,hwr⟩ := forms_visible hd.terminal hr hs (mem_own_component r)
  exact ⟨⟨u,w,hu,fun _ hx => reach_support hr (mem_component.mp hx),
    fun _ hx hn => forms_annihilate_outside hr hs hx hn w hw,
    ⟨r,mem_own_component _,hwr⟩,
    fun _ hx hwx => (mem_tagged_normal hd hr hs hx).resolve_right
      (fun ht => hwx (translation_perp ht w hw))⟩⟩

private theorem sum_on_space (N : Submodule F V) (w : Form V)
    (hne : ∃ p ∈ N, w p ≠ 0) :
    (∑ x : V, if x ∈ N then 1 - char w x else 0) = (2 : ℤ)^finrank F N := by
  obtain ⟨p,hp,hwp⟩ := hne
  have hz : (∑ x : V, if x ∈ N then char w x else 0) = 0 := by
    apply shifted_sum_zero (fun x => if x ∈ N then char w x else 0) p
    intro x
    have hmem : x+p ∈ N ↔ x ∈ N := by
      refine ⟨fun h => ?_, fun h => N.add_mem h hp⟩
      simpa only [self_cancel] using N.add_mem h hp
    by_cases hx : x ∈ N <;> simp [hmem, hx, Tarannikov.char_add, char_of_ne hwp]
  have hc : (∑ x : V, if x ∈ N then (1 : ℤ) else 0) = (2 : ℤ)^finrank F N := by
    let e : ↥(Finset.univ.filter (fun x : V => x ∈ N)) ≃ ↥N :=
      Equiv.subtypeEquivRight fun x => by simp
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one,
      ← Fintype.card_coe, ← Nat.card_eq_fintype_card, Nat.card_congr e,
      Module.natCard_eq_pow_finrank (K := F), Nat.card_eq_fintype_card, ZMod.card]
    norm_num
  rw [← hc, ← sub_zero (∑ x : V, if x ∈ N then (1 : ℤ) else 0), ← hz,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hx : x ∈ N <;> simp [hx]

variable {C D : Finset V}

theorem Pulse.jump (P : Pulse a C) {ξ : Form V} (hξ : ξ ∈ cell (normals C) P.u) :
    (2 : ℤ)^finrank F (normals C) ≤ walsh a (ξ + P.w) - walsh a ξ := by
  obtain ⟨p,hp,hwp⟩ := P.hits
  rw [← sum_on_space (normals C) P.w ⟨p,Submodule.subset_span hp,hwp⟩, walsh, walsh,
    ← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro x _
  rw [char_dual_add]
  by_cases hw : P.w x = 0
  · simp [char_of_zero hw]
  rw [char_of_ne hw]
  by_cases hx : x ∈ normals C
  · have h := P.pure x hx hw
    have hsign : char ξ x = -sgn (a x) := by
      have he : char ξ x = char P.u x := by unfold char; rw [hξ x hx]
      exact he.trans (P.signs x h)
    have hpos : 1 ≤ |a x| := abs_pos.mpr (P.inside x h).2
    rw [if_pos hx, hsign]
    nlinarith [sgn_mul (a x)]
  · have hz : a x = 0 := by
      by_contra hn
      have h0 : x ≠ 0 := fun h => hw (by rw [h,map_zero])
      exact hw (P.outside x ⟨h0,hn⟩ (fun h => hx (Submodule.subset_span h)))
    simp [hz,hx]

theorem Pulse.extremes (P : Pulse a C) {m : ℤ} (ha : Flat a m)
    {ξ : Form V} (hξ : ξ ∈ cell (normals C) P.u) :
    walsh a ξ = -m ∧ walsh a (ξ + P.w) = m := by
  have h := P.jump hξ
  have hp : 0 < (2 : ℤ)^finrank F (normals C) := by positivity
  have h1 := ha ξ
  have h2 := ha (ξ + P.w)
  have hm := le_trans (abs_nonneg _) h1.le
  rcases (abs_eq hm).mp h1 with h1|h1 <;>
    rcases (abs_eq hm).mp h2 with h2|h2 <;> omega

theorem Pulse.codim (P : Pulse a C) {h : ℕ} (ha : Flat a (2^h)) :
    finrank F (normals C) ≤ h+1 := by
  have hu : P.u ∈ cell (normals C) P.u := fun _ _ => rfl
  have he := P.extremes ha hu
  have hb := P.jump hu
  rw [he.1, he.2] at hb
  have hpow : (2 : ℤ)^finrank F (normals C) ≤ (2 : ℤ)^(h+1) := by rw [pow_succ]; linarith
  exact (pow_le_pow_iff_right₀ (by norm_num : (1 : ℤ) < 2)).mp hpow

theorem Pulse.disjoint (P : Pulse a C) (Q : Pulse a D) (hCD : Disjoint C D)
    {h : ℕ} (ha : Flat a (2^h)) :
    Disjoint (cell (normals C) P.u) (cell (normals D) Q.u) := by
  refine Set.disjoint_left.mpr ?_
  intro ξ hp hq
  have he : walsh a (ξ + P.w + Q.w) + walsh a ξ =
      walsh a (ξ + P.w) + walsh a (ξ + Q.w) := by
    unfold walsh
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro x _
    simp only [char_dual_add]
    by_cases hx : a x = 0
    · simp [hx]
    by_cases hp0 : P.w x = 0
    · rw [char_of_zero hp0]; ring
    have hxs : x ∈ supp a := ⟨fun h => hp0 (by rw [h,map_zero]), hx⟩
    have hxc : x ∈ C := by_contra fun hn => hp0 (P.outside _ hxs hn)
    have hq0 := Q.outside x hxs (fun hd => Finset.disjoint_left.mp hCD hxc hd)
    rw [char_of_zero hq0]
    ring
  have h₁ := P.extremes ha hp
  have h₂ := Q.extremes ha hq
  have h₃ := ha (ξ + P.w + Q.w)
  have h₄ : 0 < (2:ℤ)^h := by positivity
  have h₅ := (le_abs_self _).trans h₃.le
  omega

end Tarannikov.Centre
