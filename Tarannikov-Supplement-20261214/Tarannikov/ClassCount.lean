import Tarannikov.Unlabelled

noncomputable section
open scoped Classical
namespace Tarannikov.Branch
open Portrait

variable {h : ℕ}

/-- Arbitrary extremal integer arrays are captured by packets, and every
packet has an extremal representative by Portrait.realize. -/
theorem encode_extreme {V : Type} [AddCommGroup V] [Module F V] [Fintype V]
    {a : V → ℤ} (ha : Extremal h a) :
    ∃ (A : Packet h) (p : A.I → V),
     Describes p A.s a ∧ AffineEquivalent p A.s (column A.D) A.s := by
  obtain ⟨p,s,hd,hm⟩ := extract ha
  let A : Packet h := ⟨Fin (4^h),inferInstance,inferInstance,readings p,s,hm⟩
  letI : Finite (Form A.D) := finite_form
  refine ⟨A,p,hd,(unlabelled_iff _ _ _ _ hm.units).mpr ⟨Equiv.refl _,?_⟩⟩
  change orbit p s = (fun v : A.I → ℤ => v) '' orbit (column A.D) s
  rw [Set.image_id']
  unfold orbit
  rw [read_columns hm.ones]

def words (A : Packet h) := orbit (column A.D) A.s

theorem iso_words (A C : Packet h) : Iso A C ↔
    ∃ e : A.I ≃ C.I, ∀ w : C.I → ℤ, w ∈ words C ↔ w ∘ e ∈ words A := by
  letI : Finite (Form A.D) := finite_form
  letI : Finite (Form C.D) := finite_form
  rw [Iso,unlabelled_iff _ _ _ _ A.model.units]
  apply exists_congr
  intro e
  change words A = (fun w => w ∘ e) '' words C ↔ _
  constructor
  · intro he w
    rw [he]
    constructor
    · exact fun hw => ⟨w,hw,rfl⟩
    · rintro ⟨v,hv,h⟩
      have : v = w := funext fun i => by simpa using congrFun h (e.symm i)
      exact this ▸ hv
  · intro he
    ext w
    constructor
    · intro hw
      exact ⟨w ∘ e.symm,(he _).mpr (by simpa [Function.comp_def] using hw),
        by ext; simp⟩
    · rintro ⟨v,hv,rfl⟩
      exact (he _).mp hv

def isoSetoid (h : ℕ) : Setoid (Packet h) where
  r := Iso
  iseqv := by
    constructor
    · intro A
      exact (iso_words _ _).mpr ⟨Equiv.refl _, fun _ => Iff.rfl⟩
    · intro A C u
      obtain ⟨e,he⟩ := (iso_words _ _).mp u
      refine (iso_words _ _).mpr ⟨e.symm,fun w => ?_⟩
      simpa [Function.comp_def] using (he (w ∘ e.symm)).symm
    · intro A B C u v
      obtain ⟨e,he⟩ := (iso_words _ _).mp u
      obtain ⟨d,hd⟩ := (iso_words _ _).mp v
      exact (iso_words _ _).mpr ⟨e.trans d,fun w => (hd w).trans (he _)⟩

abbrev Classes (h : ℕ) := Quotient (isoSetoid h)
def treeClass (h : ℕ) (s : Shape h) : Classes h := Quotient.mk _ (compile h s)

theorem treeClass_injective (h : ℕ) : Function.Injective (treeClass h) :=
  fun _ _ he => (generated_iff _ _).mp (Quotient.exact he)

theorem class_count_iff (h : ℕ) :
    Function.Bijective (treeClass h) ↔ Exhaustive h := by
  constructor
  · intro he A
    obtain ⟨t,ht⟩ := he.2 (Quotient.mk (isoSetoid h) A)
    exact ⟨t,Quotient.exact ht.symm⟩
  · intro he
    refine ⟨treeClass_injective _,?_⟩
    intro c
    refine Quotient.inductionOn c ?_
    intro A
    obtain ⟨t,ht⟩ := he A
    exact ⟨t,(Quotient.sound ht).symm⟩

theorem count_if_exhaustive (he : Exhaustive h) : Nat.card (Classes h) = count h :=
  (Nat.card_congr (Equiv.ofBijective (treeClass h) ((class_count_iff h).mpr he)).symm).trans
    (number h)

theorem at_least_155 : Nonempty (Fin 155 ↪ Classes 5) := by
  letI : Fintype (Shape 5) := Fintype.ofFinite _
  have hs : Fintype.card (Shape 5) = 155 := by
    rw [← Nat.card_eq_fintype_card,number]
    decide
  let e := (Fintype.equivFinOfCardEq hs).symm
  exact ⟨⟨treeClass 5 ∘ e,(treeClass_injective _).comp e.injective⟩⟩

#print axioms encode_extreme
#print axioms treeClass_injective
#print axioms class_count_iff
#print axioms count_if_exhaustive
#print axioms at_least_155

end Tarannikov.Branch
