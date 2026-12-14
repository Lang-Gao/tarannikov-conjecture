import Mathlib.Data.Sym.Card
import Tarannikov.Basic

noncomputable section
open scoped Classical
namespace Tarannikov.Branch

/-- Unordered trees of fixed weighted height. A binary edge has weight one
and a four-way edge has weight two. Equal subtrees are allowed. -/
noncomputable def Shape : ℕ → Type
  | 0 => Unit
  | 1 => Sym Unit 2
  | n + 2 => Sym (Shape (n+1)) 2 ⊕ Sym (Shape n) 4

instance shapeFinite (h : ℕ) : Finite (Shape h) := by
  induction h using Nat.strong_induction_on with
  | h h ih =>
    match h with
    | 0 => rw [Shape]; infer_instance
    | 1 => rw [Shape]; infer_instance
    | n + 2 =>
      letI := ih n (by omega)
      letI := ih (n+1) (by omega)
      letI : Fintype (Shape n) := Fintype.ofFinite _
      letI : Fintype (Shape (n+1)) := Fintype.ofFinite _
      rw [Shape]
      exact Finite.of_fintype _

noncomputable def count : ℕ → ℕ
  | 0 => 1
  | 1 => 1
  | n + 2 => (count (n+1)+1).choose 2 + (count n+3).choose 4

theorem number (h : ℕ) : Nat.card (Shape h) = count h := by
  induction h using Nat.strong_induction_on with
  | h h ih =>
    match h with
    | 0 => rw [Shape,count,Nat.card_eq_fintype_card]; rfl
    | 1 =>
      rw [Shape,count,Nat.card_eq_fintype_card,Sym.card_sym_eq_choose]
      decide
    | n+2 =>
      letI : Fintype (Shape (n+1)) := Fintype.ofFinite _
      letI : Fintype (Shape n) := Fintype.ofFinite _
      have ha := ih (n+1) (by omega)
      have hb := ih n (by omega)
      rw [Nat.card_eq_fintype_card] at ha hb
      rw [Shape,count,Nat.card_eq_fintype_card,Fintype.card_sum,
        Sym.card_sym_eq_choose,Sym.card_sym_eq_choose,ha,hb]
      simp

theorem first_six : (List.range 6).map (fun h => Nat.card (Shape h)) = [1,1,2,4,15,155] := by
  simp_rw [number]
  decide

#print axioms number
#print axioms first_six

end Tarannikov.Branch
