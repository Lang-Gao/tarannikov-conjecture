import Tarannikov.RecoverRoot
import Tarannikov.TreeRealize

noncomputable section
open scoped Classical
namespace Tarannikov.Branch
open Portrait

theorem sym_eq {A : Type} {k : ℕ} {s t : Sym A k}
    (e : Equiv.Perm (Fin k)) (he : ∀ i, children s i = children t (e i)) : s = t := by
  apply Subtype.ext
  rw [← children_spec,← children_spec,show children s = children t ∘ e from funext he]
  exact Multiset.coe_eq_coe.mpr (e.ofFn_comp_perm _)

theorem compiled_floor (h : ℕ) (t : Shape h) : Floor (compile h t) := by
  induction h using Nat.strong_induction_on with
  | h h ih =>
    match h with
    | 0 => rw [compile]; exact floor_leaf
    | 1 =>
      rw [compile]
      exact floor_join binary _ binary_pairs (by decide) (fun _ => floor_leaf)
    | n+2 =>
      rw [compile.eq_3]
      cases (Shape.eq_3 n).mp t with
      | inl u =>
        exact floor_join binary _ binary_pairs (by decide)
          (fun _ => ih (n+1) (by omega) _)
      | inr u =>
        exact floor_join quartet _ quartet_pairs (by decide)
          (fun _ => ih n (by omega) _)

theorem recover (h : ℕ) (s t : Shape h) :
    Related (compile h s) (compile h t) → s = t := by
  induction h using Nat.strong_induction_on with
  | h h ih =>
    match h with
    | 0 =>
      intro _
      exact (Nat.card_eq_one_iff_unique.mp (number 0)).1.elim _ _
    | 1 =>
      intro _
      exact (Nat.card_eq_one_iff_unique.mp (number 1)).1.elim _ _
    | n+2 =>
      rw [compile.eq_3,compile.eq_3]
      apply (fun e => (cast_inj (Shape.eq_3 n)).mp ∘ e)
      change _ → (Shape.eq_3 n).mp s = (Shape.eq_3 n).mp t
      cases (Shape.eq_3 n).mp s with
      | inl u =>
        cases (Shape.eq_3 n).mp t with
        | inl v =>
          intro hr
          obtain ⟨e,he⟩ := descend binary_pairs (by decide) (by omega)
            (fun _ => compiled_floor _ _) (fun _ => compiled_floor _ _) hr
          exact congrArg Sum.inl (sym_eq e (fun i => ih (n+1) (by omega) _ _ (he i)))
        | inr v =>
          intro hr
          have hh := arity binary_pairs quartet_pairs (by decide) (by decide)
            (by omega) (by omega) (fun _ => compiled_floor _ _) (fun _ => compiled_floor _ _) hr
          exact ((by decide : (2:ℕ)^1 ≠ 2^2) hh).elim
      | inr u =>
        cases (Shape.eq_3 n).mp t with
        | inl v =>
          intro hr
          have hh := arity quartet_pairs binary_pairs (by decide) (by decide)
            (by omega) (by omega) (fun _ => compiled_floor _ _) (fun _ => compiled_floor _ _) hr
          exact ((by decide : (2:ℕ)^2 ≠ 2^1) hh).elim
        | inr v =>
          intro hr
          obtain ⟨e,he⟩ := descend quartet_pairs (by decide) (by omega)
            (fun _ => compiled_floor _ _) (fun _ => compiled_floor _ _) hr
          exact congrArg Sum.inr (sym_eq e (fun i => ih n (by omega) _ _ (he i)))

variable {h : ℕ}

def SameSums (A C : Packet h) : Prop :=
  ∃ e : A.I ≃ C.I, ∀ i j a b,
    column A.D i + column A.D j = column A.D a + column A.D b ↔
    column C.D (e i) + column C.D (e j) = column C.D (e a) + column C.D (e b)

theorem same_sums_related {A C : Packet h} (hr : SameSums A C) : Related A C := by
  obtain ⟨e,he⟩ := hr
  refine ⟨fun x y => e x = y,fun x => ⟨e x,rfl⟩,e.surjective,?_⟩
  rintro x _ y _ rfl rfl
  have hm : mult A.D x y = mult C.D (e x) (e y) := by
    unfold mult
    refine Fintype.sum_equiv e _ _ fun a => Fintype.sum_equiv e _ _ fun b => ?_
    simp only [column_pair_iff,he]
  simp only [score,hm,Equiv.apply_eq_iff_eq]

/-- Recovery needs only the parallelograms on the support, not the signs. -/
theorem tree_unique (s t : Shape h) :
    SameSums (compile h s) (compile h t) ↔ s = t := by
  constructor
  · exact fun e => recover _ s t (same_sums_related e)
  · rintro rfl
    exact ⟨Equiv.refl _, fun _ _ _ _ => Iff.rfl⟩

#print axioms recover
#print axioms tree_unique
end Tarannikov.Branch
