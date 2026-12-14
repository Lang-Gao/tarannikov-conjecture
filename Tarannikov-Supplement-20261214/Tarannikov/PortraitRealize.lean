import Tarannikov.Portrait

noncomputable section
open scoped Classical
open Module
namespace Tarannikov.Portrait

variable {I : Type} {V : Type} [AddCommGroup V] [Module F V]

/-- One point per coordinate, in the dual of the direction space. -/
def column (D : Submodule F (I → F)) (i : I) : Form D :=
  (LinearMap.proj i : (I → F) →ₗ[F] F).comp D.subtype

theorem column_injective {D : Submodule F (I → F)} (sep : Separates D) :
    Function.Injective (column D) := by
  intro i j h
  exact sep i j (fun w hw => DFunLike.congr_fun h (⟨w,hw⟩ : D))

theorem read_columns [Fintype I] {D : Submodule F (I → F)}
    (h1 : (fun _ => (1:F)) ∈ D) : readings (column D) = D := by
  ext w
  rw [mem_readings]
  constructor
  · rintro ⟨c,u,he⟩
    let z := (evalEquiv F D).symm u
    have hw : w = c • (fun _ => (1:F)) + z.val := by
      funext i
      have hi : z.val i = u (column D i) := by
        change column D i ((evalEquiv F D).symm u) = _
        rw [Module.apply_evalEquiv_symm_apply]
      rw [he,Pi.add_apply,Pi.smul_apply,smul_eq_mul,mul_one,hi]
    rw [hw]
    exact D.add_mem (D.smul_mem _ h1) z.property
  · intro hw
    refine ⟨0,evalEquiv F D ⟨w,hw⟩,fun i => ?_⟩
    rw [zero_add]
    rfl

def place (p : I → V) (s : I → ℤ) (x : V) : ℤ :=
  if h : ∃ i, p i = x then s h.choose else 0

omit [AddCommGroup V] [Module F V] in
theorem placed {p : I → V} {s : I → ℤ} (hp : Function.Injective p)
    (hs : ∀ i, |s i| = 1) : Describes p s (place p s) := by
  have hi (i : I) : place p s (p i) = s i := by
    have e : ∃ j, p j = p i := ⟨i,rfl⟩
    simp only [place,dif_pos e,hp e.choose_spec]
  refine ⟨hp,?_,hi⟩
  ext x
  constructor
  · rintro ⟨i,rfl⟩
    change place p s (p i) ≠ 0
    rw [hi]
    intro hz
    have := hs i
    simp [hz] at this
  · intro hx
    by_contra hn
    exact hx (dif_neg hn)

variable [Fintype I]

theorem realize [Nonempty I] {D : Submodule F (I → F)} {s : I → ℤ} {h : ℕ}
    (hm : Model h D s) [Fintype (Form D)] :
    Describes (column D) s (place (column D) s) ∧
    readings (column D) = D ∧ Extremal h (place (column D) s) := by
  have hp := placed (column_injective hm.separates) hm.units
  have hr := read_columns hm.ones
  exact ⟨hp,hr,(extremal_iff hp).mpr (hr.symm ▸ hm : Model h (readings (column D)) s)⟩

theorem extract [Fintype V] {h : ℕ} {a : V → ℤ} (he : Extremal h a) :
    ∃ (p : Fin (4^h) → V) (s : Fin (4^h) → ℤ),
       Describes p s a ∧ Model h (readings p) s := by
  let S := Finset.univ.filter (fun x => a x ≠ 0)
  have hc : S.card = 4^h := support_card a he.1 (fun x =>
    (eq_or_ne (a x) 0).imp_right (extremal_unit he x))
  let e := (Fintype.equivFinOfCardEq (show Fintype.card S = 4^h by simpa using hc)).symm
  let p : Fin (4^h) → V := fun i => e i
  let s := fun i => a (p i)
  have hd : Describes p s a := by
    refine ⟨Subtype.val_injective.comp e.injective,?_,fun i => rfl⟩
    ext x
    constructor
    · rintro ⟨i,rfl⟩
      exact (Finset.mem_filter.mp (e i).property).2
    · intro hx
      let t : S := ⟨x,Finset.mem_filter.mpr ⟨Finset.mem_univ x,hx⟩⟩
      exact ⟨e.symm t,congrArg Subtype.val (e.apply_symm_apply t)⟩
  exact ⟨p,s,hd,(extremal_iff hd).mp he⟩

/-- Any new linear word compatible with all old twists was already present. -/
theorem rigidity [Nonempty I] {D E : Submodule F (I → F)} {s : I → ℤ} {h : ℕ}
    (hm : Model h D s) (hle : D ≤ E)
    (hw : ∀ w ∈ E, |Bias s w| = 2^h) : E = D := by
  have sep : Separates E := fun i j he => hm.separates i j (fun w hy => he w (hle hy))
  letI : Finite (Form E) := finite_form
  letI : Fintype (Form E) := Fintype.ofFinite _
  have hp := placed (column_injective sep) hm.units
  have hr := read_columns (hle hm.ones)
  have hf := (flat_iff (m := (2:ℤ)^h) hp).mpr (by rw [hr]; exact hw)
  have hu := affine_bound _ hf
  have hd := rank_readings (column E)
  rw [hr,hp.2.1] at hd
  change finrank F E = affineRank (place (column E) s) + 1 at hd
  have := hm.dimension
  have h0 : 2 ≤ (2 : ℕ)^(h+1) := by
    rw [pow_succ]; have hpos : 0 < (2:ℕ)^h := by positivity
    omega
  exact (Submodule.eq_of_le_of_finrank_le hle (by omega)).symm

#print axioms realize
#print axioms extract
#print axioms rigidity
end Tarannikov.Portrait
