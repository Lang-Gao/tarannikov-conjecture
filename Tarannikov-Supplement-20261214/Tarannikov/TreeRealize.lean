import Tarannikov.ShapeCount
import Tarannikov.BranchSelectors

noncomputable section
open scoped Classical
open Module
namespace Tarannikov.Branch
open Portrait

/-- Enumerate a multiset with multiplicity. No ordering is part of the tree. -/
theorem ordered {A : Type} {k : ℕ} (t : Sym A k) :
    ∃ f : Fin k → A, (List.ofFn f : Multiset A) = t.val := by
  rcases t with ⟨m,hm⟩
  subst k
  let l := m.toList
  have hl : l.length = m.card := by simp [l]
  change ∃ f : Fin m.card → A, (List.ofFn f : Multiset A) = m
  rw [← hl]
  exact ⟨l.get,by rw [List.ofFn_get]; simp [l]⟩

def children {A : Type} {k : ℕ} (t : Sym A k) : Fin k → A :=
  Classical.choose (ordered t)

theorem children_spec {A : Type} {k : ℕ} (t : Sym A k) :
    (List.ofFn (children t) : Multiset A) = t.val := Classical.choose_spec (ordered t)

/-- Recursively insert the binary or the skew four-line selector at each root. -/
noncomputable def compile : (h : ℕ) → Shape h → Packet h
  | 0, _ => leaf
  | 1, _ => join binary (fun _ => leaf)
  | n+2, t => by
    rw [Shape] at t
    exact match t with
    | .inl u => join (h := n+1) (k := 1) binary (fun j => compile (n+1) (children u j))
    | .inr u => join quartet (fun j => compile n (children u j))

/-- Every unordered tree compiles to an actual integer spectrum with the optimal
affine rank. This is the construction direction of the tree classification. -/
theorem tree_realizes (h : ℕ) (t : Shape h) :
    let A := compile h t
    ∃ (_ : Fintype (Form A.D)) (a : Form A.D → ℤ),
      Describes (column A.D) A.s a ∧ readings (column A.D) = A.D ∧
      Flat a (2^h) ∧ (∀ x, a x = 0 ∨ |a x| = 1) ∧
      affineRank a = 2^(h+1)-2 ∧ (Finset.univ.filter (fun x => a x ≠ 0)).card = 4^h := by
  let A := compile h t
  letI : Finite (Form A.D) := finite_form
  letI : Fintype (Form A.D) := Fintype.ofFinite _
  obtain ⟨hd,hr,he⟩ := realize A.model
  let a := place (column A.D) A.s
  have hu (x) : a x = 0 ∨ |a x| = 1 :=
    (eq_or_ne _ _).imp_right (extremal_unit he x)
  refine ⟨inferInstance,a,hd,hr,he.1,hu,?_,support_card a he.1 hu⟩
  have hh : affineRank a + 2 = 2^(h+1) := he.2
  omega

#print axioms children_spec
#print axioms compile
#print axioms tree_realizes
end Tarannikov.Branch
