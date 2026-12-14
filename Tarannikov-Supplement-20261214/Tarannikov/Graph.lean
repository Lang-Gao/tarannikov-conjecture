import Tarannikov.GraphFibres
import Tarannikov.Good
import Mathlib.LinearAlgebra.Basis.VectorSpace

noncomputable section
open scoped Classical
namespace Tarannikov
namespace Graph

variable {V : Type} [AddCommGroup V] [Module F V]
variable {a : V → ℤ} {C : Finset V}

private def ratio (t : translationSpace a C) : ℤ :=
  (show IsTranslation a C t from t.property).2.choose

private theorem ratio_spec (t : translationSpace a C) :
    (ratio t = 1 ∨ ratio t = -1) ∧ UniformShift a C t (ratio t) :=
  (show IsTranslation a C t from t.property).2.choose_spec

private theorem ratio_unique {x : V} (hx : x ∈ C) (hax : a x ≠ 0)
    (t : translationSpace a C) {k : ℤ} (ht : UniformShift a C t k) :
    ratio t = k :=
  mul_right_cancel₀ hax (((ratio_spec t).2 x hx).2.symm.trans (ht x hx).2)

private def signBit (k : ℤ) : F := if k = 1 then 0 else 1

private theorem signBit_mul {k l : ℤ} (hk : k = 1 ∨ k = -1) (hl : l = 1 ∨ l = -1) :
    signBit (k * l) = signBit k + signBit l := by
  rcases hk with rfl | rfl <;> rcases hl with rfl | rfl <;> norm_num [signBit]
  decide

private def shiftCharacter {x : V} (hx : x ∈ C) (hax : a x ≠ 0) :
    Form (translationSpace a C) where
  toFun t := signBit (ratio t)
  map_add' t s := by
    have h : UniformShift a C ((t + s : translationSpace a C) : V) (ratio t * ratio s) :=
      (ratio_spec t).2.add (ratio_spec s).2
    rw [ratio_unique hx hax (t + s) h, signBit_mul (ratio_spec t).1 (ratio_spec s).1]
  map_smul' b t := by
    change signBit (ratio (b • t)) = b • signBit (ratio t)
    rcases f_cases b with rfl | rfl
    · rw [zero_smul, zero_smul]
      have h : UniformShift a C ((0 : translationSpace a C) : V) 1 := uniformShift_zero a C
      simp [ratio_unique hx hax 0 h, signBit]
    · simp

private theorem char_shiftCharacter {x : V} (hx : x ∈ C) (hax : a x ≠ 0)
    (t : translationSpace a C) : char (shiftCharacter hx hax) t = ratio t := by
  change (if signBit (ratio t) = 0 then 1 else -1) = ratio t
  rcases (ratio_spec t).1 with h | h <;> simp [h, signBit]

theorem exists_translation_form {x : V} (hx : x ∈ C) (hax : a x ≠ 0) :
    ∃ u : Form V, ∀ x ∈ C, ∀ t ∈ translationSpace a C,
      x + t ∈ C ∧ a (x + t) = char u t * a x := by
  rcases (shiftCharacter hx hax).exists_extend with ⟨u, hu⟩
  refine ⟨u, fun y hy t ht => ?_⟩
  let s : translationSpace a C := ⟨t, ht⟩
  have hus : u t = shiftCharacter hx hax s :=
    congrArg (fun f : Form (translationSpace a C) => f s) hu
  have hc : char u t = ratio s := by
    unfold char
    rw [hus]
    exact char_shiftCharacter hx hax s
  rw [hc]
  exact (ratio_spec s).2 y hy

variable [Fintype V]

theorem component_cross {r : V} {B : Set V}
    (hB : ∃ x ∈ component a r, x ∈ B) (hBc : ∃ y ∈ component a r, y ∉ B) :
    ∃ p ∈ component a r, p ∈ B ∧ ∃ q ∈ component a r, q ∉ B ∧ Mutual a p q := by
  rcases hB with ⟨x, hx, hxB⟩
  rcases hBc with ⟨y, hy, hyB⟩
  rcases reach_cross (reach_of_mem_component hx hy) hxB hyB with ⟨p,q,hxp,hxq,hpB,hqB,hpq⟩
  exact ⟨p, mem_component.mpr ((mem_component.mp hx).trans hxp), hpB,
    q, mem_component.mpr ((mem_component.mp hx).trans hxq), hqB, hpq⟩

def makePiece (ha : Terminal a) (r : V) (hr : r ∈ supp a) (hs : Sink a r) : Piece a where
  C := component a r
  T := translationSpace a (component a r)
  M := componentForms a (component a r)
  u := (exists_translation_form (mem_own_component r) hr.2).choose
  inside := fun x hx => reach_support hr (mem_component.mp hx)
  edge := by
    rcases sink_mutual_neighbor ha hr hs with ⟨q, h⟩
    have hrC := mem_own_component (a := a) r
    have hqC := mem_component.mpr (Relation.ReflTransGen.single h)
    exact ⟨r, hrC, q, hqC, moves_of_arrow hrC h.1, moves_of_arrow hqC h.2⟩
  cross := by
    intro B hB hBc
    rcases component_cross hB hBc with ⟨p, hp, hpB, q, hq, hqB, hpq⟩
    exact ⟨p, hp, hpB, q, hq, hqB, moves_of_arrow hp hpq.1, moves_of_arrow hq hpq.2⟩
  outside := fun _ hx hn => forms_annihilate_outside hr hs hx hn
  visible := fun _ => forms_visible ha hr hs
  perp := fun _ => translation_perp
  same := fun _ hx _ hy => same_label_translation hx hy
  acts := (exists_translation_form (mem_own_component r) hr.2).choose_spec

theorem makePiece_good (ha : Terminal a) (r : V) (hr : r ∈ supp a) (hs : Sink a r) :
    Good (makePiece ha r hr hs) := by
  intro B hB hBc
  rcases component_cross hB hBc with ⟨p, hp, hpB, q, hq, hqB, hpq⟩
  rcases hpq.2 with ⟨hqS, _, u, hu, hup⟩
  refine ⟨p, hp, hpB, q, hq, hqB, u, fun t ht => ?_, hup, fun x hx hux => ?_⟩
  · exact translation_perp ht u (kill_mem_forms hq hu)
  · have hqx : Arrow a q x := ⟨hqS, reach_support hr (mem_component.mp hx), u, hu, hux⟩
    have h := reach_mutual_of_arrow (reach_of_mem_component hq hx) hqx
    exact ⟨moves_of_arrow hx h.2, moves_of_arrow hq h.1⟩

def sinkComponents (a : V → ℤ) : Finset (Finset V) :=
  (Finset.univ.filter (fun r => r ∈ supp a ∧ Sink a r)).image (component a)

theorem mem_sinkComponents {C : Finset V} :
    C ∈ sinkComponents a ↔ ∃ r, r ∈ supp a ∧ Sink a r ∧ component a r = C := by
  simp only [sinkComponents, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
    and_assoc]

def pieceOfComponent (ha : Terminal a) (i : ↥(sinkComponents a)) : Piece a :=
  let h := mem_sinkComponents.mp i.property
  makePiece ha h.choose h.choose_spec.1 h.choose_spec.2.1

theorem pieceOfComponent_C (ha : Terminal a) (i : ↥(sinkComponents a)) :
    (pieceOfComponent ha i).C = i.val :=
  (mem_sinkComponents.mp i.property).choose_spec.2.2

theorem pieceOfComponent_T (ha : Terminal a) (i : ↥(sinkComponents a)) :
    (pieceOfComponent ha i).T = translationSpace a i.val := by
  change translationSpace a (pieceOfComponent ha i).C = translationSpace a i.val
  rw [pieceOfComponent_C]

theorem pieceOfComponent_good (ha : Terminal a) (i : ↥(sinkComponents a)) :
    Good (pieceOfComponent ha i) :=
  let h := mem_sinkComponents.mp i.property
  makePiece_good ha h.choose h.choose_spec.1 h.choose_spec.2.1

end Graph

open Graph in
theorem decomposition_good {V : Type} [AddCommGroup V] [Module F V] [Fintype V]
    (a : V → ℤ) (ha : Terminal a) :
    ∃ s : Finset (Piece a), Covers s ∧ ∀ P ∈ s, Good P := by
  let s := (sinkComponents a).attach.image (pieceOfComponent ha)
  refine ⟨s, ⟨?_, ?_⟩, ?_⟩
  · intro x hx
    rcases exists_sink_target hx with ⟨r, hr, hs, h⟩
    let i : ↥(sinkComponents a) := ⟨component a r, mem_sinkComponents.mpr ⟨r, hr, hs, rfl⟩⟩
    have hi : pieceOfComponent ha i ∈ s :=
      Finset.mem_image.mpr ⟨i, Finset.mem_attach _ _, rfl⟩
    refine ⟨pieceOfComponent ha i, hi, ?_⟩
    rw [pieceOfComponent_C, pieceOfComponent_T]
    change x ∈ component a r ∨ x ∈ translationSpace a (component a r)
    rcases h with rfl | hxr
    · exact Or.inl (mem_own_component _)
    · by_cases hxC : x ∈ component a r
      · exact Or.inl hxC
      · exact Or.inr (outside_axis_translation ha hs hxC hxr)
  · intro P hP Q hQ hPQ
    rcases Finset.mem_image.mp hP with ⟨i, _, rfl⟩
    rcases Finset.mem_image.mp hQ with ⟨j, _, rfl⟩
    have hij : i.val ≠ j.val := fun h => hPQ (congrArg (pieceOfComponent ha) (Subtype.ext h))
    rw [pieceOfComponent_C, pieceOfComponent_C]
    rcases mem_sinkComponents.mp i.property with ⟨r, _, _, hr⟩
    rcases mem_sinkComponents.mp j.property with ⟨q, _, _, hq⟩
    rw [← hr, ← hq] at hij ⊢
    exact component_disjoint_of_ne hij
  · intro P hP
    rcases Finset.mem_image.mp hP with ⟨i, _, rfl⟩
    exact pieceOfComponent_good ha i

theorem decomposition {V : Type} [AddCommGroup V] [Module F V] [Fintype V]
    (a : V → ℤ) (ha : Terminal a) : ∃ s : Finset (Piece a), Covers s := by
  rcases decomposition_good a ha with ⟨s, hs, _⟩
  exact ⟨s, hs⟩

#print axioms decomposition_good
#print axioms decomposition

end Tarannikov

