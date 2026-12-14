import Tarannikov.LocalBound

noncomputable section
open scoped Classical
open Module
namespace Tarannikov
variable {V : Type} [AddCommGroup V] [Module F V]

variable [Fintype V] {a : V → ℤ}

omit [Fintype V] in
theorem Piece.T_le (P : Piece a) : P.T ≤ Submodule.span F (P.C : Set V) := by
  obtain ⟨x,hx,-⟩ := P.edge
  intro t ht
  have hx' : x ∈ Submodule.span F (P.C : Set V) := Submodule.subset_span hx
  have ht' : x+t ∈ Submodule.span F (P.C : Set V) := Submodule.subset_span (P.acts x hx t ht).1
  have he := Submodule.add_mem _ ht' hx'
  rwa [add_comm x t,self_cancel] at he

private theorem rank_union (W : Submodule F V) (s : Finset (Piece a))
    (hs : ∀ P ∈ s, P.T ≤ W) :
    finrank F ↥(W ⊔ s.sup (fun P => Submodule.span F (P.C : Set V))) ≤
      finrank F W + ∑ P ∈ s, P.n := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.sup_empty, sup_bot_eq, Finset.sum_empty, add_zero]
  | @insert P s hp ih =>
    have hP : P.T ≤ W := hs P (Finset.mem_insert_self _ _)
    have he := ih (fun Q hq => hs Q (Finset.mem_insert_of_mem hq))
    let U := W ⊔ s.sup (fun Q => Submodule.span F (Q.C : Set V))
    let D := Submodule.span F (P.C : Set V)
    have hi : P.T ≤ U ⊓ D := le_inf (hP.trans le_sup_left) P.T_le
    have hr := Submodule.finrank_sup_add_finrank_inf_eq U D
    have hl := Submodule.finrank_mono hi
    rw [Finset.sup_insert, sup_comm (Submodule.span F (P.C : Set V)), ← sup_assoc,
      Finset.sum_insert hp]
    change finrank F ↥(U ⊔ D) ≤ finrank F W + (finrank F D - finrank F P.T + _)
    change finrank F U ≤ _ at he
    omega

theorem rank_cover (s : Finset (Piece a)) (hs : Covers s) :
    rnk (supp a) ≤ finrank F ↥(s.sup Piece.T) + ∑ P ∈ s, P.n := by
  refine le_trans (Submodule.finrank_mono ?_) (rank_union (s.sup Piece.T) s
    (fun _ hp => Finset.le_sup hp))
  apply Submodule.span_le.mpr
  intro x hx
  obtain ⟨P,hp,hx'⟩ := hs.1 x hx
  rcases hx' with hx' | hx'
  · exact (le_sup_right (a := s.sup Piece.T) (b := _))
      ((Finset.le_sup (f := fun Q : Piece a => Submodule.span F (Q.C : Set V)) hp)
        (Submodule.subset_span hx'))
  · have hxw : x ∈ s.sup Piece.T := (Finset.le_sup (f := Piece.T) hp) hx'
    exact Submodule.mem_sup_left hxw

theorem sum_payment {h : ℕ} (ha : Flat a (2^h)) (s : Finset (Piece a))
    (hs : Covers s) (ht : ∀ P ∈ s, P.Tri) :
    ∑ P ∈ s, ((P.n : ℤ) + 1 - 2^(h-finrank F P.T)) ≤ 2^h - a 0 := by
  letI : Finite (Form V) := finite_form
  letI : Fintype (Form V) := Fintype.ofFinite _
  have bound (u : Form V) : ∑ P ∈ s, P.pay h u ≤ 2^h - walsh a u := by
    by_cases hx : ∃ P ∈ s, u ∈ cell P.T P.u
    · obtain ⟨P,hp,hu⟩ := hx
      rw [Finset.sum_eq_single_of_mem P hp]
      · exact P.on_pay (ht P hp) ha hu
      · intro Q hq hne
        exact Q.off_pay (Set.disjoint_left.mp
          (P.cells_disjoint Q (hs.2 P hp Q hq hne.symm) ha) hu)
    · push_neg at hx
      rw [Finset.sum_eq_zero fun P hp => P.off_pay (hx P hp)]
      exact sub_nonneg.mpr ((le_abs_self _).trans_eq (ha u))
  have he := Finset.sum_le_sum (s := Finset.univ) (fun u _ => bound u)
  rw [Finset.sum_comm, Finset.sum_sub_distrib, sum_walsh, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, ← mul_sub] at he
  apply le_of_mul_le_mul_left _ (show 0 < (Fintype.card (Form V) : ℤ) by positivity)
  rw [Finset.mul_sum]
  refine le_trans (le_of_eq ?_) he
  refine Finset.sum_congr rfl ?_
  intro P hp
  exact (P.sum_pay (P.codim (ht P hp) ha)).symm

theorem cover_bound {h : ℕ} (ha : Flat a (2^h)) (s : Finset (Piece a))
    (hs : Covers s) (ht : ∀ P ∈ s, P.Tri) :
    (rnk (supp a) : ℤ) + a 0 < 2 * 2^h := by
  letI : Finite (Form V) := finite_form
  letI : Fintype (Form V) := Fintype.ofFinite _
  have pack := packing s Piece.T Piece.u h (fun P hp => P.codim (ht P hp) ha)
    (fun P hp Q hq hn => P.cells_disjoint Q (hs.2 P hp Q hq hn) ha)
  rw [← Finset.sup_eq_iSup] at pack
  let D : Piece a → ℕ := fun P => 2 ^ (h - finrank F P.T) - 1
  have hr : (rnk (supp a) : ℤ) ≤
      finrank F ↥(s.sup Piece.T) + ∑ P ∈ s, (P.n : ℤ) := by exact_mod_cast rank_cover s hs
  have hk : (finrank F ↥(s.sup Piece.T) : ℤ) + ∑ P ∈ s, (D P : ℤ) < 2^h := by
    exact_mod_cast pack
  have ht' := sum_payment ha s hs ht
  have he : (∑ P ∈ s, ((P.n : ℤ) + 1 - 2^(h-finrank F P.T))) =
      (∑ P ∈ s, (P.n : ℤ)) - ∑ P ∈ s, (D P : ℤ) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl ?_
    intro P _
    unfold D
    rw [Nat.cast_sub (by exact Nat.succ_le_of_lt (by positivity)), Nat.cast_pow]
    norm_num
    ring
  rw [he] at ht'
  linarith

end Tarannikov
