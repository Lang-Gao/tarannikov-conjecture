import Tarannikov.Unlabelled

/-! A finite, quadratic test: label unordered pairs, balance edge signs
in every colour, and solve only four-site linear equations over F_2. -/
noncomputable section
open scoped Classical
open Module
namespace Tarannikov.Portrait

variable {I J : Type}

def constraints (k : I → I → J) : Submodule F (I → F) where
  carrier := {w | ∀ i j a b, k i j = k a b → w i + w j = w a + w b}
  zero_mem' := by intro _ _ _ _ _; rfl
  add_mem' := by
    intro w z hw hz i j a b he
    simp only [Pi.add_apply,add_add_add_comm (w i) (z i) (w j) (z j)]
    rw [hw i j a b he, hz i j a b he,add_add_add_comm]
  smul_mem' := by
    intro t w hw i j a b he
    exact ((smul_add t (w i) (w j)).symm.trans
      (congrArg (fun x => t • x) (hw i j a b he))).trans (smul_add t (w a) (w b))

def colour (D : Submodule F (I → F)) (i j : I) := column D i + column D j

theorem le_constraints (D : Submodule F (I → F)) : D ≤ constraints (colour D) :=
  fun w hw _ _ _ _ he => DFunLike.congr_fun he (⟨w,hw⟩ : D)

variable [Fintype I]

def signedMass (s : I → ℤ) (k : I → I → J) (c : J) : ℤ :=
  ∑ i, ∑ j, if k i j = c then s i * s j else 0

theorem bias_square (s : I → ℤ) (w : I → F) :
    (Bias s w)^2 = ∑ i, ∑ j, s i * s j * pm (w i + w j) := by
  rw [pow_two,Bias,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [pm_add]
  ring

theorem colour_weight [Fintype J] {h : ℕ} (s : I → ℤ) (k : I → I → J) (z : J)
    (hd : ∀ i, k i i = z)
    (hb : ∀ c, signedMass s k c = if c = z then (4:ℤ)^h else 0)
    (w : I → F) (hw : w ∈ constraints k) : |Bias s w| = 2^h := by
  let u : J → F := fun c => if t : ∃ a : I × I, k a.1 a.2 = c then
    w t.choose.1 + w t.choose.2 else 0
  have hu (i j) : u (k i j) = w i + w j := by
    have he : ∃ a : I × I, k a.1 a.2 = k i j := ⟨(i,j),rfl⟩
    exact (dif_pos he).trans (hw _ _ _ _ he.choose_spec)
  have hz : u z = 0 := by
    by_cases ht : Nonempty I
    · obtain ⟨i⟩ := ht
      rw [← hd i, hu,self_zero]
    · have he : ¬ ∃ a : I × I, k a.1 a.2 = z :=
        fun ⟨a,_⟩ => ht ⟨a.1⟩
      exact dif_neg he
  have hs : (Bias s w)^2 = (4:ℤ)^h := by
    rw [bias_square]
    calc
      _ = ∑ c, signedMass s k c * pm (u c) := by
        unfold signedMass
        simp only [Finset.sum_mul]
        conv_rhs => rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        conv_rhs => rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp [ite_mul,hu]
      _ = _ := by simp [hb,ite_mul,hz]
  have h2 : (4:ℤ)^h = ((2:ℤ)^h)^2 := by
    rw [← pow_mul,Nat.mul_comm,pow_mul]; norm_num
  rw [h2,← sq_abs] at hs
  nlinarith [abs_nonneg (Bias s w),show (0:ℤ) < 2^h by positivity]

omit [Fintype I] in
private theorem sum_bit {D : Submodule F (I → F)} [Fintype D] (c : Form D) :
    (∑ w : D, pm (c w)) = if c = 0 then (Fintype.card D:ℤ) else 0 := by
  by_cases e : c = 0
  · simp [e]
  have : ∃ x, c x ≠ 0 := by
    by_contra! hn
    exact e (LinearMap.ext hn)
  obtain ⟨x,hx⟩ := this
  rw [if_neg e]
  apply shifted_sum_zero _ x
  intro w
  rw [map_add,pm_add,bit_one hx,pm_one,mul_neg_one]

theorem colour_balance {h : ℕ} {D : Submodule F (I → F)} {s : I → ℤ}
    (hm : Model h D s) (c : Form D) :
    signedMass s (colour D) c = if c = 0 then (4:ℤ)^h else 0 := by
  letI : Fintype D := Fintype.ofFinite _
  have he (w : D) : (Bias s w.val)^2 = (4:ℤ)^h := by
    rw [← sq_abs,hm.weights w.val w.property,← pow_mul,Nat.mul_comm,pow_mul]
    norm_num
  have hk (i j) : (∑ w : D, s i * s j * pm (w.val i + w.val j) * pm (c w)) =
      (if colour D i j = c then s i * s j else 0) * Fintype.card D := by
    have hu : colour D i j + c = 0 ↔ colour D i j = c :=
      ⟨fun e => add_right_cancel (e.trans (self_zero c).symm),fun e => by rw [e,self_zero]⟩
    calc
      _ = s i * s j * ∑ w : D, pm ((colour D i j + c) w) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro w _
        change _ = s i * s j * pm ((w.val i + w.val j) + c w)
        rw [pm_add (w.val i + w.val j),mul_assoc (s i * s j)]
      _ = _ := by rw [sum_bit,hu]; split <;> simp
  have hs : signedMass s (colour D) c * Fintype.card D =
      ∑ w : D, (Bias s w.val)^2 * pm (c w) := by
    unfold signedMass
    simp only [bias_square,Finset.sum_mul]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    conv_rhs => rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => (hk i j).symm
  apply mul_right_cancel₀ (by positivity : (Fintype.card D:ℤ) ≠ 0)
  rw [hs]
  simp only [he,← Finset.mul_sum,sum_bit]
  split <;> simp

theorem four_point_rigidity [Nonempty I] {h : ℕ} {D : Submodule F (I → F)} {s : I → ℤ}
    (hm : Model h D s) : constraints (colour D) = D := by
  letI : Finite (Form D) := finite_form
  letI : Fintype (Form D) := Fintype.ofFinite _
  apply rigidity hm (le_constraints D)
  exact colour_weight s (colour D) 0 (fun i => self_zero _) (colour_balance hm)

theorem pair_classification [Nonempty I] {h : ℕ} {D : Submodule F (I → F)} {s : I → ℤ} :
    Model h D s ↔ (∀ i, |s i| = 1) ∧ Separates D ∧ finrank F D + 1 = 2^(h+1) ∧
      ∃ (J : Type) (_ : Fintype J) (k : I → I → J) (z : J),
        (∀ i j, k i j = k j i) ∧ (∀ i, k i i = z) ∧
        (∀ c, signedMass s k c = if c = z then (4:ℤ)^h else 0) ∧ constraints k = D := by
  constructor
  · intro hm
    letI : Finite (Form D) := finite_form
    exact ⟨hm.units,hm.separates,hm.dimension,Form D,Fintype.ofFinite _,colour D,0,
      fun _ _ => add_comm _ _,fun _ => self_zero _,colour_balance hm,four_point_rigidity hm⟩
  · rintro ⟨hu,hs,hn,J,fi,k,z,_,hd,hc,rfl⟩
    exact ⟨hu,fun _ _ _ _ _ => rfl,hs,hn,colour_weight s k z hd hc⟩

/-- A bit on an extremal support preserving every parallelogram is affine. -/
theorem affine_from_four [Nonempty I] {V : Type} [AddCommGroup V] [Module F V] [Fintype V]
    {p : I → V} {s : I → ℤ} {h : ℕ} {a : V → ℤ} (hd : Describes p s a) (ha : Extremal h a)
    (w : I → F) (hw : ∀ i j u v, p i + p j = p u + p v → w i + w j = w u + w v) :
    ∃ (b : F) (l : Form V), ∀ i, w i = b + l (p i) := by
  have hm := (extremal_iff hd).mp ha
  apply (mem_readings _ _).mp
  have hf : w ∈ constraints (colour (readings p)) := by
    intro i j u v he
    apply hw
    apply (Branch.pair_iff p i j u v).mp
    exact fun y hy => DFunLike.congr_fun he (⟨y,hy⟩ : readings p)
  rwa [four_point_rigidity hm] at hf

#print axioms affine_from_four
#print axioms colour_balance
#print axioms four_point_rigidity
#print axioms pair_classification
end Tarannikov.Portrait
