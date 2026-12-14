import Tarannikov.BranchCore
import Tarannikov.PortraitEquiv

noncomputable section
open scoped Classical
open Module
namespace Tarannikov.Branch
open Portrait

variable {h : ℕ}

theorem sites (A : Packet h) : Fintype.card A.I = 4^h := by
  letI : Finite (Form A.D) := finite_form
  letI : Fintype (Form A.D) := Fintype.ofFinite _
  obtain ⟨hp,_,he⟩ := realize A.model
  have hc := support_card _ he.1 (fun x => (eq_or_ne _ _).imp_right (extremal_unit he x))
  rw [← hc, ← Finset.card_univ]
  rw [← Finset.card_image_of_injective _ hp.1]
  apply congrArg Finset.card
  ext x
  simpa [Set.ext_iff] using Set.ext_iff.mp hp.2.1 x

def EqualPair {I : Type} (D : Submodule F (I → F)) (a b u v : I) : Prop :=
  ∀ w ∈ D, w a + w b = w u + w v

def mult {I : Type} [Fintype I] (D : Submodule F (I → F)) (a b : I) : ℕ :=
  ∑ u, ∑ v, if EqualPair D a b u v then 1 else 0

def score (A : Packet h) (i j : A.I) : ℕ :=
  if i = j then 2*2^h else min (2*2^h) (mult A.D i j)

theorem score_le (A : Packet h) (i j : A.I) : score A i j ≤ 2*2^h := by
  unfold score
  split
  · exact le_rfl
  · exact min_le_left _ _

theorem pair_iff {I V : Type} [AddCommGroup V] [Module F V] (p : I → V) (a b u v : I) :
    EqualPair (readings p) a b u v ↔ p a + p b = p u + p v := by
  constructor
  · intro e
    by_contra hn
    obtain ⟨w,hw⟩ := detect (sub_ne_zero.mpr hn)
    have he : w (p a) + w (p b) = w (p u) + w (p v) :=
      e (fun i => w (p i)) ((mem_readings _ _).mpr ⟨0,w,fun _ => (zero_add _).symm⟩)
    exact hw (by rw [map_sub,map_add,map_add,he,sub_self])
  · intro he z hz
    obtain ⟨c,w,hw⟩ := (mem_readings _ _).mp hz
    have hh := congrArg w he
    rw [map_add,map_add] at hh
    rw [hw,hw,hw,hw,add_add_add_comm,hh,add_add_add_comm]

theorem column_pair_iff (A : Packet h) (a b u v : A.I) :
    EqualPair A.D a b u v ↔ column A.D a + column A.D b = column A.D u + column A.D v := by
  have he := pair_iff (column A.D) a b u v
  rwa [read_columns A.model.ones] at he

variable {k : ℕ} (f : Fin (2^k) → Packet h)
abbrev ChildSpace := ∀ j, (f j).D

def CE (i j : Fin (2^k)) (r : (f i).I) (s : (f j).I)
    (a b : Fin (2^k)) (u : (f a).I) (v : (f b).I) : Prop :=
  ∀ w : ChildSpace f, (w i).val r + (w j).val s = (w a).val u + (w b).val v

theorem ce_bits {i j a b} {r : (f i).I} {s : (f j).I} {u : (f a).I} {v : (f b).I}
    (he : CE f i j r s a b u v) (t : Fin (2^k)) :
    (if i = t then (1:F) else 0) + (if j = t then 1 else 0) =
      (if a = t then 1 else 0) + (if b = t then 1 else 0) := by
  let w : ChildSpace f := fun l => if l = t then allOnes (f l) else 0
  have e (l) (x : (f l).I) : (w l).val x = if l = t then 1 else 0 := by
    by_cases hl : l = t <;> simp [w,hl,allOnes]
  simpa only [e] using he w

theorem ce_cross {i j a b} {r : (f i).I} {s : (f j).I} {u : (f a).I} {v : (f b).I}
    (ne : i ≠ j) (he : CE f i j r s a b u v) :
    a = i ∧ b = j ∨ a = j ∧ b = i := by
  have hi := ce_bits f he i
  have hj := ce_bits f he j
  simp only [if_pos rfl,if_neg ne,if_neg ne.symm,add_zero,zero_add] at hi hj
  have ha : a = i ∨ b = i := by
    by_contra! h
    simp [h.1,h.2] at hi
  have hb : a = j ∨ b = j := by
    by_contra! h
    simp [h.1,h.2] at hj
  rcases ha with h | h <;> rcases hb with g | g
  · exact (ne (h.symm.trans g)).elim
  · exact Or.inl ⟨h,g⟩
  · exact Or.inr ⟨g,h⟩
  · exact (ne (h.symm.trans g)).elim

theorem ce_cross_iff {i j} (r u : (f i).I) (s v : (f j).I) (ne : i ≠ j) :
    CE f i j r s i j u v ↔ r = u ∧ s = v := by
  constructor
  · intro e
    constructor
    · apply (f i).model.separates
      intro w hw
      simpa [Pi.single_eq_of_ne ne.symm] using e (Pi.single i (⟨w,hw⟩ : (f i).D))
    · apply (f j).model.separates
      intro w hw
      simpa [Pi.single_eq_of_ne ne] using e (Pi.single j (⟨w,hw⟩ : (f j).D))
  · rintro ⟨rfl,rfl⟩ _
    rfl

theorem ce_same {i a b} {r s : (f i).I} {u : (f a).I} {v : (f b).I}
    (he : CE f i i r s a b u v) : a = b := by
  by_contra hn
  have hh := ce_bits f he a
  rw [self_zero,if_pos rfl,if_neg (Ne.symm hn),add_zero] at hh
  exact zero_ne_one hh

theorem ce_inside {i a} {r s : (f i).I} {u v : (f a).I} (ne : r ≠ s)
    (he : CE f i i r s a a u v) : a = i := by
  by_contra hn
  apply ne
  apply (f i).model.separates
  intro w hw
  have e := he (Pi.single i (⟨w,hw⟩ : (f i).D))
  simp only [Pi.single_eq_same,Pi.single_eq_of_ne hn,self_zero] at e
  exact add_right_cancel (e.trans (self_zero (w s)).symm)

theorem ce_self_iff {i a} (r : (f i).I) (u v : (f a).I) :
    CE f i i r r a a u v ↔ u = v := by
  constructor
  · intro e
    apply (f a).model.separates
    intro w hw
    have hh := e (Pi.single a (⟨w,hw⟩ : (f a).D))
    simp only [Pi.single_eq_same,self_zero] at hh
    exact add_right_cancel (hh.symm.trans (self_zero (w v)).symm)
  · rintro rfl w
    rw [self_zero,self_zero]

theorem ce_one_iff {i} (r s u v : (f i).I) :
    CE f i i r s i i u v ↔ EqualPair (f i).D r s u v := by
  constructor
  · intro e w hw
    simpa using e (Pi.single i (⟨w,hw⟩ : (f i).D))
  · intro e w
    exact e _ (w i).property

end Tarannikov.Branch
