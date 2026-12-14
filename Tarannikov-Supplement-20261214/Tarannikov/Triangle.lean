import Tarannikov.Good
import Tarannikov.TriangleLayers

noncomputable section
open scoped Classical
open Module

namespace Tarannikov
namespace Triangle

variable {V : Type} [AddCommGroup V] [Module F V] {a : V → ℤ}

private def labels (P : Piece a) : Finset (V ⧸ P.T) :=
  P.C.image P.T.mkQ

private theorem mkQ_zero_iff (T : Submodule F V) (x : V) : T.mkQ x = 0 ↔ x ∈ T := by
  rw [← LinearMap.mem_ker, Submodule.ker_mkQ]

private theorem quotient_move {P : Piece a} {p q : V} (h : moves P.C P.T p q) :
    moves (labels P) ⊥ (P.T.mkQ p) (P.T.mkQ q) := by
  obtain ⟨u, hup, huq, huT, huC⟩ := h
  let v := P.T.liftQ u (fun t ht => huT t ht)
  refine ⟨v, hup, huq, ?_, ?_⟩
  · intro t ht
    have h : t = 0 := by simpa using ht
    simp [h]
  · intro y hy huy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp (show y ∈ P.C.image P.T.mkQ from hy)
    rw [← map_add]
    exact Finset.mem_image_of_mem _ (huC x hx huy)

private theorem labels_nonzero (P : Piece a) : (0 : V ⧸ P.T) ∉ labels P := by
  intro h
  obtain ⟨x, hx, hxT⟩ := Finset.mem_image.mp h
  obtain ⟨v, hv, hvx⟩ := P.visible x hx
  exact hvx (P.perp x ((mkQ_zero_iff P.T x).mp hxT) v hv)

private theorem translations_in_span (P : Piece a) : P.T ≤ Submodule.span F (P.C : Set V) := by
  obtain ⟨x, hx, _⟩ := P.edge
  intro t ht
  have hxt := (P.acts x hx t ht).1
  have h := (Submodule.span F (P.C : Set V)).add_mem
    (Submodule.subset_span hx) (Submodule.subset_span hxt)
  rwa [← add_assoc, ZModModule.add_self, zero_add] at h

private theorem labels_rank [FiniteDimensional F V] (P : Piece a) :
    rnk (labels P : Set (V ⧸ P.T)) = P.n := by
  let H := Submodule.span F (P.C : Set V)
  let f := P.T.mkQ.comp H.subtype
  have hR : LinearMap.range f = Submodule.span F (labels P : Set (V ⧸ P.T)) := by
    change LinearMap.range (P.T.mkQ.comp H.subtype) = _
    rw [LinearMap.range_comp, Submodule.range_subtype, Submodule.map_span]
    simp only [labels, Finset.coe_image]
  have hK : LinearMap.ker f = P.T.comap H.subtype := by
    change LinearMap.ker (P.T.mkQ.comp H.subtype) = _
    rw [LinearMap.ker_comp, Submodule.ker_mkQ]
  have h := f.finrank_range_add_finrank_ker
  rw [hR, hK, (Submodule.comapSubtypeEquivOfLe (translations_in_span P)).finrank_eq] at h
  change finrank F (Submodule.span F (labels P : Set (V ⧸ P.T))) = finrank F H - finrank F P.T
  omega

private theorem fiber_card [Fintype V] (P : Piece a) {y : V ⧸ P.T}
    (hy : y ∈ labels P) :
    (P.C.filter fun x => P.T.mkQ x = y).card = Fintype.card ↥P.T := by
  obtain ⟨x, hxC, hxQ⟩ := Finset.mem_image.mp hy
  have hxT (t : P.T) : P.T.mkQ (t : V) = 0 := (mkQ_zero_iff P.T _).mpr t.2
  rw [← Finset.card_univ]
  symm
  refine Finset.card_bij (fun (t : P.T) (_ : t ∈ Finset.univ) => x + t) ?_ ?_ ?_
  · intro t _
    exact Finset.mem_filter.mpr ⟨(P.acts x hxC t t.2).1, by rw [map_add, hxQ, hxT, add_zero]⟩
  · intro s _ t _ h
    exact Subtype.ext (add_left_cancel h)
  · intro z hz
    obtain ⟨_, hzQ⟩ := Finset.mem_filter.mp hz
    have hzt : z + x ∈ P.T := (mkQ_zero_iff P.T _).mp (by
      rw [map_add, hzQ, hxQ, ZModModule.add_self])
    refine ⟨⟨z + x, hzt⟩, Finset.mem_univ _, ?_⟩
    change x + (z + x) = z
    rw [add_comm z x, ← add_assoc, ZModModule.add_self, zero_add]

private theorem labels_card [Fintype V] (P : Piece a) :
    P.C.card = (labels P).card * Fintype.card ↥P.T := by
  calc
    P.C.card = ∑ y ∈ labels P, (P.C.filter fun x => P.T.mkQ x = y).card :=
      Finset.card_eq_sum_card_image P.T.mkQ P.C
    _ = ∑ _y ∈ labels P, Fintype.card ↥P.T := Finset.sum_congr rfl (fun _ hy => fiber_card P hy)
    _ = _ := by simp

private theorem labels_extend [FiniteDimensional F V] (P : Piece a) (hP : Good P)
    (B : Finset (V ⧸ P.T)) (hBC : B ⊆ labels P) (hB : B.Nonempty)
    (hr : rnk (B : Set (V ⧸ P.T)) < rnk (labels P : Set (V ⧸ P.T))) :
    ∃ q ∈ labels P, q ∉ Submodule.span F (B : Set (V ⧸ P.T)) ∧
      ∃ p ∈ B, moves (labels P) ⊥ p q ∧ moves (labels P) ⊥ q p := by
  let H := Submodule.span F (B : Set (V ⧸ P.T))
  have hout : ∃ q ∈ labels P, q ∉ H := by
    by_contra! hn
    exact (not_le_of_gt hr) (Submodule.finrank_mono (Submodule.span_le.mpr hn))
  obtain ⟨b, hb⟩ := hB
  obtain ⟨x, hx, hxQ⟩ := Finset.mem_image.mp (hBC hb)
  obtain ⟨q₀, hq₀C, hq₀H⟩ := hout
  obtain ⟨y, hy, hyQ⟩ := Finset.mem_image.mp hq₀C
  let K : Set V := P.T.mkQ ⁻¹' (H : Set (V ⧸ P.T))
  have hxK : x ∈ K := by
    change P.T.mkQ x ∈ H
    exact hxQ.symm ▸ Submodule.subset_span hb
  have hyK : y ∉ K := by
    change P.T.mkQ y ∉ H
    exact hyQ.symm ▸ hq₀H
  obtain ⟨p, _, hpK, q, hq, hqK, u, huT, hup, hm⟩ :=
    hP K ⟨x, hx, hxK⟩ ⟨y, hy, hyK⟩
  let v := P.T.liftQ u (fun t ht => huT t ht)
  have hhit : ∃ z ∈ B, v z ≠ 0 := by
    by_contra! hn
    have hk : H ≤ LinearMap.ker v := Submodule.span_le.mpr hn
    exact hup (hk (show P.T.mkQ p ∈ H from hpK))
  obtain ⟨z, hz, hvz⟩ := hhit
  obtain ⟨w, hw, hwQ⟩ := Finset.mem_image.mp (hBC hz)
  have huw : u w ≠ 0 := by
    change v (P.T.mkQ w) ≠ 0
    rwa [hwQ]
  obtain ⟨hwq, hqw⟩ := hm w hw huw
  refine ⟨P.T.mkQ q, Finset.mem_image_of_mem _ hq, hqK, z, hz, ?_, ?_⟩
  · simpa only [hwQ] using quotient_move hwq
  · simpa only [hwQ] using quotient_move hqw

private theorem labels_rank_two [FiniteDimensional F V] (P : Piece a) :
    2 ≤ rnk (labels P : Set (V ⧸ P.T)) := by
  obtain ⟨p, hp, q, hq, hpq, _⟩ := P.edge
  let p' := P.T.mkQ p
  let q' := P.T.mkQ q
  have hp' : p' ∈ labels P := Finset.mem_image_of_mem _ hp
  have hq' : q' ∈ labels P := Finset.mem_image_of_mem _ hq
  have hp'₀ : p' ≠ 0 := fun h => labels_nonzero P (h ▸ hp')
  obtain ⟨v, hvp, hvq, _, _⟩ := quotient_move hpq
  have hspan : Submodule.span F ({p'} : Set (V ⧸ P.T)) ≤ LinearMap.ker v :=
    Submodule.span_le.mpr (by
      intro z hz
      have he : z = p' := hz
      exact he.symm ▸ hvp)
  have hnot : q' ∉ Submodule.span F (({p'} : Finset (V ⧸ P.T)) : Set (V ⧸ P.T)) := by
    rw [Finset.coe_singleton]
    exact fun h => hvq (hspan h)
  have hd := rank_insert hnot
  have h₁ : rnk (({p'} : Finset (V ⧸ P.T)) : Set (V ⧸ P.T)) = 1 := by
    unfold rnk
    rw [Finset.coe_singleton, finrank_span_singleton hp'₀]
  rw [h₁] at hd
  have hs : (insert q' ({p'} : Finset (V ⧸ P.T))) ⊆ labels P :=
    Finset.insert_subset_iff.mpr ⟨hq', Finset.singleton_subset_iff.mpr hp'⟩
  change 1 + 1 ≤ _
  rw [← hd]
  exact Set.finrank_mono (fun _ h => hs h)

theorem triangular_aux [Fintype V] (P : Piece a) (hP : Good P) :
    2 ≤ P.n ∧ P.n * (P.n + 1) * Fintype.card ↥P.T ≤ 2 * P.C.card := by
  obtain ⟨x, hx, _⟩ := P.edge
  have hmem : P.T.mkQ x ∈ labels P := Finset.mem_image_of_mem _ hx
  have hx₀ : P.T.mkQ x ≠ 0 := fun h => labels_nonzero P (h ▸ hmem)
  have hc := count (labels P) hmem hx₀ (labels_extend P hP)
  rw [labels_rank P] at hc
  refine ⟨(labels_rank P) ▸ labels_rank_two P, ?_⟩
  rw [labels_card P, ← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ hc

end Triangle

/-- A terminal piece needs at least the triangular number of quotient labels. -/
theorem triangular {V : Type} [AddCommGroup V] [Module F V] [Fintype V] {a : V → ℤ}
    (P : Piece a) (hP : Good P) :
    2 ≤ P.n ∧ P.n * (P.n + 1) * Fintype.card ↥P.T ≤ 2 * P.C.card :=
  Triangle.triangular_aux P hP

#print axioms triangular

end Tarannikov
