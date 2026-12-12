import Tarannikov.RemainderCore

noncomputable section

open Module

namespace Tarannikov

variable {V : Type} [AddCommGroup V] [Module F V]

@[simp] theorem homogenizedRank_empty : homogenizedRank (∅ : Set V) = 0 := by
  have h : {z : F × V | z.1 = 1 ∧ z.2 ∈ (∅ : Set V)} = ∅ := by
    ext z
    simp
  rw [homogenizedRank, rnk, h, Submodule.span_empty, finrank_bot]

/-- For a nonempty set the added coordinate increases affine dimension by one. -/
theorem homogenizedRank_eq_affine_dimension [Finite V] (C : Set V) (hC : C.Nonempty) :
    homogenizedRank C = finrank F (vectorSpan F C) + 1 := by
  obtain ⟨p, hp⟩ := hC
  let q : F × V := (1, p)
  let T := vectorSpan F C
  let e := LinearMap.inr F F V
  let U := T.map e
  let Q := Submodule.span F ({q} : Set (F × V))
  let S := Submodule.span F {z : F × V | z.1 = 1 ∧ z.2 ∈ C}
  have hqS : q ∈ S := Submodule.subset_span ⟨rfl, hp⟩
  have hqQ : q ∈ Q := Submodule.mem_span_singleton_self q
  have hq : q ≠ 0 := fun h => one_ne_zero (congrArg Prod.fst h)
  have hT : T = Submodule.span F ((· -ᵥ p) '' C) :=
    vectorSpan_eq_span_vsub_set_right F hp
  have hUS : U ≤ S := by
    apply Submodule.map_le_iff_le_comap.mpr
    rw [hT]
    apply Submodule.span_le.mpr
    rintro _ ⟨y, hy, rfl⟩
    have hyS : (1, y) ∈ S := Submodule.subset_span ⟨rfl, hy⟩
    change ((0, y - p) : F × V) ∈ S
    simpa only [q, Prod.mk_sub_mk, sub_self] using S.sub_mem hyS hqS
  have hS : U ⊔ Q = S := by
    refine le_antisymm (sup_le hUS ((Submodule.span_singleton_le_iff_mem q S).mpr hqS)) ?_
    apply Submodule.span_le.mpr
    rintro ⟨d,y⟩ ⟨hd,hy⟩
    change d = 1 at hd
    subst d
    have hyT : y -ᵥ p ∈ T := by
      rw [hT]
      exact Submodule.subset_span ⟨y, hy, rfl⟩
    have hyU : (0, y - p) ∈ U := Submodule.mem_map_of_mem (f := e) hyT
    simpa only [q, Prod.mk_add_mk, zero_add, sub_add_cancel] using
      Submodule.add_mem_sup hyU hqQ
  have hd : Disjoint U Q := by
    refine Submodule.disjoint_def.mpr ?_
    intro z hU hQ
    have hz : z.1 = 0 := by
      obtain ⟨x, _, rfl⟩ := Submodule.mem_map.mp hU
      rfl
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hQ
    change c * 1 = 0 at hz
    simp only [mul_one] at hz
    simp [hz]
  have hU : finrank F U = finrank F T := by
    have hRange : LinearMap.range (e.comp T.subtype) = U := by
      rw [LinearMap.range_comp, Submodule.range_subtype]
    rw [← hRange]
    have he : Function.Injective e := LinearMap.inr_injective
    exact LinearMap.finrank_range_of_inj (he.comp T.injective_subtype)
  have hdim := Submodule.finrank_sup_add_finrank_inf_eq U Q
  rw [hS, hd.eq_bot, finrank_bot, add_zero, hU,
    finrank_span_singleton (K := F) hq] at hdim
  exact hdim

#print axioms homogenizedRank_eq_affine_dimension

end Tarannikov
