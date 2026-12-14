import Tarannikov.CentreCells
import Tarannikov.Upper

noncomputable section
open scoped Classical
open Module
namespace Tarannikov.Centre
open Graph
variable {V : Type} [AddCommGroup V] [Module F V] [Fintype V] {a : V → ℤ}

theorem span_sinks (ht : Terminal a) :
    Submodule.span F (supp a) ≤
      (Finset.univ : Finset ↥(sinkComponents a)).sup (fun i => normals i.val) := by
  apply Submodule.span_le.mpr
  intro x hx
  obtain ⟨r,hr,hs,h⟩ := exists_sink_target hx
  let i : ↥(sinkComponents a) :=
    ⟨component a r, mem_sinkComponents.mpr ⟨r,hr,hs,rfl⟩⟩
  apply Finset.le_sup (f := fun i : ↥(sinkComponents a) => normals i.val) (Finset.mem_univ i)
  change x ∈ normals (component a r)
  rcases h with rfl|hxr
  · exact Submodule.subset_span (mem_own_component _)
  by_cases hy : x ∈ component a r
  · exact Submodule.subset_span hy
  obtain ⟨_, _, _, hshift⟩ :=
    (show IsTranslation a (component a r) x from outside_axis_translation ht hs hy hxr)
  have h1 : r+x ∈ normals (component a r) :=
    Submodule.subset_span (hshift _ (mem_own_component r)).1
  have h2 : r ∈ normals (component a r) := Submodule.subset_span (mem_own_component _)
  have h3 := Submodule.add_mem _ h1 h2
  rwa [add_comm r x, self_cancel] at h3

def weight (N : Submodule F V) (u ξ : Form V) : ℤ :=
  if ξ ∈ cell N u then (2 : ℤ)^finrank F N else 0

theorem sum_weight [Fintype (Form V)] (N : Submodule F V) (u : Form V) :
    (∑ ξ : Form V, weight N u ξ) = (Fintype.card (Form V) : ℤ) := by
  let e : ↥(Finset.univ.filter (fun ξ => ξ ∈ cell N u)) ≃ ↥(cell N u) :=
    Equiv.subtypeEquivRight fun ξ => by simp
  have hr := Submodule.finrank_le N
  unfold weight
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, ← Fintype.card_coe,
    ← Nat.card_eq_fintype_card, Nat.card_congr e, cell_card,
    Module.card_eq_pow_finrank (K := F), ZMod.card, Subspace.dual_finrank_eq]
  push_cast
  rw [← pow_add, Nat.sub_add_cancel hr]

theorem sink_disjoint {C D : ↥(sinkComponents a)} (hne : C ≠ D) : Disjoint C.val D.val := by
  have h : C.val ≠ D.val := fun he => hne (Subtype.ext he)
  obtain ⟨r, _, _, hr⟩ := mem_sinkComponents.mp C.property
  obtain ⟨s, _, _, hs⟩ := mem_sinkComponents.mp D.property
  rw [← hr, ← hs] at h ⊢
  exact component_disjoint_of_ne h

theorem deep_bound {h k j : ℕ} (hj : h+1 = k+j)
    (a : V → ℤ) (ha : Flat a (2^h)) (hd : Deep a) :
    (rnk (supp a) : ℤ) < (j : ℤ) * (2^h - a 0) + 2^k := by
  letI : Finite (Form V) := finite_form
  letI : Fintype (Form V) := Fintype.ofFinite _
  let I := ↥(sinkComponents a)
  let s := (Finset.univ : Finset I)
  let N : I → Submodule F V := fun i => normals i.val
  let P : ∀ i : I, Pulse a i.val := fun i => Classical.choice (pulse_exists hd i.property)
  let u : I → Form V := fun i => (P i).u
  have dn : ∀ i ∈ s, finrank F (N i) ≤ k+j := by
    intro i _
    rw [← hj]
    exact (P i).codim ha
  have dis : ∀ i ∈ s, ∀ l ∈ s, i ≠ l →
      Disjoint (cell (N i) (u i)) (cell (N l) (u l)) :=
    fun i _ l _ hne => (P i).disjoint (P l) (sink_disjoint hne) ha
  have upper : rnk (supp a) < j*s.card + 2^k :=
    lt_of_le_of_lt (Submodule.finrank_mono (span_sinks hd.terminal))
      (variable_packing s N u k j dn dis)
  have point (ξ : Form V) :
      ∑ i ∈ s, weight (N i) (u i) ξ ≤ 2^h - walsh a ξ := by
    by_cases hit : ∃ i ∈ s, ξ ∈ cell (N i) (u i)
    · obtain ⟨i,hi,hξ⟩ := hit
      rw [Finset.sum_eq_single_of_mem i hi]
      · have hw := ((P i).extremes ha hξ).1
        have hn : (2 : ℤ)^finrank F (N i) ≤ 2^(h+1) :=
          pow_le_pow_right₀ (by decide) ((P i).codim ha)
        rw [pow_succ] at hn
        rw [weight, if_pos hξ, hw]
        linarith
      · intro l hl hne
        exact if_neg (Set.disjoint_left.mp (dis i hi l hl hne.symm) hξ)
    · push_neg at hit
      have hz : ∀ i ∈ s, weight (N i) (u i) ξ = 0 :=
        fun i hi => if_neg (hit i hi)
      rw [Finset.sum_eq_zero hz]
      exact sub_nonneg.mpr ((le_abs_self _).trans (ha ξ).le)
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun ξ _ => point ξ)
  rw [Finset.sum_comm, Finset.sum_sub_distrib, sum_walsh] at hsum
  simp only [sum_weight, Finset.sum_const, nsmul_eq_mul, Finset.card_univ] at hsum
  have hc : (s.card : ℤ) ≤ 2^h - a 0 := by
    apply le_of_mul_le_mul_left _ (show (0:ℤ) < Fintype.card (Form V) by positivity)
    rwa [mul_comm _ (s.card:ℤ), mul_sub]
  have hm : (rnk (supp a) : ℤ) < (j:ℤ)*s.card + 2^k := by exact_mod_cast upper
  exact lt_of_lt_of_le hm (add_le_add (mul_le_mul_of_nonneg_left hc (Int.natCast_nonneg j)) le_rfl)

theorem slope {h k j : ℕ} (hj : h+1 = k+j) (hpos : 1 ≤ j)
    (a : V → ℤ) (ha : Flat a (2^h)) :
    (rnk (supp a) : ℤ) < (j : ℤ) * (2^h - |a 0|) + 2^k := by
  by_cases h1 : j = 1
  · have he : k = h := by omega
    have hb := integer_bound a ha
    rw [pow_succ] at hb
    rw [h1,he]
    norm_num
    linarith
  · exact two_step_bound (by omega : (2:ℤ) ≤ j) (deep_bound hj) a ha

#print axioms slope

end Tarannikov.Centre
