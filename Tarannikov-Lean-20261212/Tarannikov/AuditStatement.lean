import Tarannikov.AllOrders
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.LinearAlgebra.AffineSpace.AffineEquiv

open scoped BigOperators Pointwise Classical
open Module

noncomputable section

namespace Tarannikov.StatementAudit

abbrev Cube (n : ℕ) := Fin n → ZMod 2

private def dotForm {n : ℕ} (y : Cube n) : Form (Cube n) where
  toFun x := ∑ i, x i * y i
  map_add' x z := by
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' c x := by
    simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]

private theorem dotForm_single {n : ℕ} (y : Cube n) (i : Fin n) :
    dotForm y (Pi.single i 1) = y i := by
  classical
  change (∑ j, (Pi.single i 1 : Cube n) j * y j) = y i
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    simp [Pi.single_eq_of_ne hji]
  · simp

private def coordinates (n : ℕ) : Cube n ≃ Form (Cube n) where
  toFun := dotForm
  invFun u i := u (Pi.single i 1)
  left_inv y := funext (dotForm_single y)
  right_inv u := by
    apply (Pi.basisFun (ZMod 2) (Fin n)).ext
    intro i
    rw [Pi.basisFun_apply]
    exact dotForm_single _ i

def parity {n : ℕ} (x y : Cube n) : ℤ :=
  (-1 : ℤ) ^ (∑ i, x i * y i).val

private theorem parity_char {n : ℕ} (x y : Cube n) :
    parity x y = char (coordinates n y) x := by
  have hb : (∑ i, x i * y i) = 0 ∨ (∑ i, x i * y i) = 1 := bit _
  change (-1 : ℤ) ^ (∑ i, x i * y i).val = if (∑ i, x i * y i) = 0 then 1 else -1
  rcases hb with hb | hb <;> simp [hb, ZMod.val_one]

def signedSum {n : ℕ} (a : Cube n → ℤ) (y : Cube n) : ℤ :=
  ∑ x, a x * parity x y

def signedFlat {n : ℕ} (h : ℕ) (a : Cube n → ℤ) : Prop :=
  ∀ y, signedSum a y = (2 : ℤ)^h ∨ signedSum a y = -((2 : ℤ)^h)

private theorem signedFlat_iff {n h : ℕ} (a : Cube n → ℤ) :
    signedFlat h a ↔ Flat a (2^h) := by
  have he (y : Cube n) : signedSum a y = walsh a (coordinates n y) := by
    simp only [signedSum, walsh, parity_char]
  have hp : (0 : ℤ) ≤ 2^h := by positivity
  constructor
  · intro ha u
    obtain ⟨y, rfl⟩ := (coordinates n).surjective u
    rw [← he]
    rcases ha y with hpos | hneg
    · simp [hpos, abs_of_nonneg hp]
    · simp [hneg, abs_of_nonneg hp]
  · intro ha y
    have hh : |signedSum a y| = (2 : ℤ)^h := by rw [he, ha]
    exact (abs_eq hp).mp hh

/-- Coordinate form of Theorem 1 with the unnormalised parity sum. -/
theorem integerBound {n h : ℕ} (a : Cube n → ℤ) (ha : signedFlat h a) :
    (finrank (ZMod 2) (Submodule.span (ZMod 2) {x : Cube n | x ≠ 0 ∧ a x ≠ 0}) : ℤ)
      + |a 0| ≤ (2 : ℤ) * 2^h - 1 := by
  have ht := integer_bound a ((signedFlat_iff a).mp ha)
  rw [pow_succ, mul_comm _ (2 : ℤ)] at ht
  exact ht

def fourier {n : ℕ} (f : Cube n → ℤ) (x : Cube n) : ℚ :=
  (∑ y, (f y : ℚ) * (parity x y : ℚ)) / (2 : ℚ)^n

def differenceRank {n : ℕ} (s : Set (Cube n)) : ℕ :=
  finrank (ZMod 2) (Submodule.span (ZMod 2)
    {z : Cube n | ∃ x ∈ s, ∃ y ∈ s, z = x - y})

private theorem differenceRank_eq {n : ℕ} (a : Cube n → ℤ) :
    differenceRank {x | a x ≠ 0} = affineRank a := by
  have he : {z : Cube n | ∃ x ∈ {x | a x ≠ 0}, ∃ y ∈ {x | a x ≠ 0}, z = x - y} =
      Function.support a -ᵥ Function.support a := by
    ext z
    constructor
    · rintro ⟨x, hx, y, hy, rfl⟩
      exact ⟨x, hx, y, hy, rfl⟩
    · rintro ⟨x, hx, y, hy, rfl⟩
      exact ⟨x, hx, y, hy, rfl⟩
  simpa [differenceRank, affineRank, vectorSpan] using congrArg
    (fun s => finrank (ZMod 2) (Submodule.span (ZMod 2) s)) he

local instance {n : ℕ} : Fintype (Form (Cube n)) := Fintype.ofEquiv (Cube n) (coordinates n)

private theorem cube_card (n : ℕ) : Fintype.card (Cube n) = 2^n := by
  simp [Cube, Fintype.card_fun]

private theorem form_card (n : ℕ) : Fintype.card (Form (Cube n)) = 2^n :=
  (Fintype.card_congr (coordinates n)).symm.trans (cube_card n)

private theorem coordinate_boolean {n h : ℕ} {f a : Cube n → ℤ}
    (hf : ∀ y, f y = -1 ∨ f y = 1)
    (he : ∀ x, fourier f x = (a x : ℚ) / (2 : ℚ)^h) :
    FromBoolean a (2^h) := by
  refine ⟨fun u => f ((coordinates n).symm u), ?_, ?_⟩
  · intro u
    rcases hf ((coordinates n).symm u) with hu | hu <;> norm_num [hu]
  · intro x
    have hs : (∑ u : Form (Cube n), f ((coordinates n).symm u) * char u x) =
        (∑ y : Cube n, f y * parity x y) := by
      symm
      apply Fintype.sum_equiv (coordinates n)
      intro y
      simp only [Equiv.symm_apply_apply, parity_char]
    rw [form_card, hs]
    have hfourier := he x
    unfold fourier at hfourier
    have hh := (div_eq_div_iff (by positivity : (2 : ℚ)^n ≠ 0)
      (by positivity : (2 : ℚ)^h ≠ 0)).mp hfourier
    exact_mod_cast ((mul_comm ((2 : ℚ)^h) _).trans (hh.trans (mul_comm _ _)))

private theorem coordinate_normalized {n h : ℕ} {a : Cube n → ℤ}
    (ha : FromBoolean a (2^h)) :
    ∃ f : Cube n → ℤ, (∀ y, f y = -1 ∨ f y = 1) ∧
      ∀ x, fourier f x = (a x : ℚ)/(2 : ℚ)^h := by
  rcases ha with ⟨g, hg, he⟩
  refine ⟨fun y => g (coordinates n y), ?_, ?_⟩
  · intro y
    exact ((abs_eq (by norm_num : (0 : ℤ) ≤ 1)).mp (hg _)).symm
  · intro x
    have hs : (∑ y : Cube n, g (coordinates n y) * parity x y) =
        (∑ u : Form (Cube n), g u * char u x) := by
      apply Fintype.sum_equiv (coordinates n)
      intro y
      rw [parity_char]
    have hx := he x
    rw [← hs, form_card] at hx
    unfold fourier
    apply (div_eq_div_iff (by positivity : (2 : ℚ)^n ≠ 0)
      (by positivity : (2 : ℚ)^h ≠ 0)).mpr
    have hq : (2 : ℚ)^h * (∑ y : Cube n, (g (coordinates n y) : ℚ) * (parity x y : ℚ)) =
        (2 : ℚ)^n * (a x : ℚ) := by exact_mod_cast hx
    exact (mul_comm _ _).trans (hq.trans (mul_comm _ _))

private theorem parity_comm {n : ℕ} (x y : Cube n) : parity x y = parity y x := by
  unfold parity
  simp_rw [mul_comm (x _) (y _)]

private theorem parity_orthogonal {n : ℕ} (y z : Cube n) :
    (∑ x : Cube n, (parity x y : ℚ) * (parity x z : ℚ)) =
      if y = z then (2 : ℚ)^n else 0 := by
  have he : (∑ x : Cube n, parity x y * parity x z) =
      ∑ u : Form (Cube n), char u y * char u z := by
    apply Fintype.sum_equiv (coordinates n)
    intro x
    rw [parity_comm x y, parity_comm x z, parity_char, parity_char]
  rw [← Finset.sum_congr rfl (fun _ _ => Int.cast_mul _ _), ← Int.cast_sum, he]
  rw [show (∑ u : Form (Cube n), char u y * char u z) =
        ∑ u : Form (Cube n), char u (y + z) by simp only [char_add]]
  rw [sum_char, form_card]
  simp only [add_eq_zero_iff_eq_neg, ZModModule.neg_eq_self]
  split <;> push_cast <;> rfl

private theorem fourier_parseval {n : ℕ} (f : Cube n → ℤ)
    (hf : ∀ y, f y = -1 ∨ f y = 1) : (∑ x, (fourier f x)^2) = 1 := by
  let U (x y : Cube n) : ℚ := (f y : ℚ) * (parity x y : ℚ)
  have hx (x : Cube n) : (∑ y, U x y)^2 =
      ∑ y, ∑ z, ((f y : ℚ) * (f z : ℚ)) * ((parity x y : ℚ) * (parity x z : ℚ)) := by
    rw [pow_two, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun y _ => ?_)
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun z _ => by dsimp [U]; ring)
  have hf2 (y : Cube n) : (f y : ℚ) * (f y : ℚ) = 1 := by
    rcases hf y with h | h <;> norm_num [h]
  have hu : (∑ x : Cube n, (∑ y, U x y)^2) = ((2 : ℚ)^n)^2 := by
    simp_rw [hx]
    rw [Finset.sum_comm]
    calc
      _ = ∑ y : Cube n, ∑ z : Cube n,
          ((f y : ℚ) * (f z : ℚ)) * (∑ x : Cube n, (parity x y : ℚ) * (parity x z : ℚ)) := by
        refine Finset.sum_congr rfl (fun y _ => ?_)
        rw [Finset.sum_comm]
        simp_rw [Finset.mul_sum]
      _ = _ := by
        simp_rw [parity_orthogonal, mul_ite, mul_zero]
        simp [hf2, cube_card, pow_two]
  simp_rw [fourier, ← show ∀ x, (∑ y, U x y) = ∑ y, (f y : ℚ) * (parity x y : ℚ) from fun _ => rfl,
    div_pow]
  rw [← Finset.sum_div, hu, div_self (by positivity)]

/-- Equal nonzero magnitude and support size `4^h` force normalized amplitude `2^-h`. -/
theorem amplitude_of_support_card {n h : ℕ} {f : Cube n → ℤ} {q : ℚ}
    (hf : ∀ y, f y = -1 ∨ f y = 1) (hq : 0 < q)
    (he : ∀ x, fourier f x = 0 ∨ |fourier f x| = q)
    (hc : (Finset.univ.filter fun x => fourier f x ≠ 0).card = 4^h) :
    q = 1/(2 : ℚ)^h := by
  have hs (x : Cube n) : (fourier f x)^2 = if fourier f x ≠ 0 then q^2 else 0 := by
    rcases he x with hx | hx
    · simp [hx]
    · have hn : fourier f x ≠ 0 := by
        intro hz
        rw [hz, abs_zero] at hx
        exact hq.ne' hx.symm
      rw [if_pos hn, ← sq_abs, hx]
  have hp := fourier_parseval f hf
  simp_rw [hs, ← Finset.sum_filter] at hp
  rw [Finset.sum_const, nsmul_eq_mul, hc] at hp
  push_cast at hp
  have hq2 : ((2 : ℚ)^h * q)^2 = 1 := by
    rw [mul_pow, ← pow_mul, Nat.mul_comm, pow_mul]
    norm_num at hp ⊢
    exact hp
  have hpos : 0 < (2 : ℚ)^h * q := by positivity
  have hh : (2 : ℚ)^h * q = 1 :=
    (sq_eq_one_iff.mp hq2).resolve_right (by intro hneg; rw [hneg] at hpos; norm_num at hpos)
  exact (eq_div_iff (by positivity)).mpr ((mul_comm _ _).trans hh)

/-- Conventional normalized Fourier support, allowing every ambient dimension. -/
def signRanks (h : ℕ) : Set ℕ :=
  {r | ∃ (n : ℕ) (f : Cube n → ℤ), (∀ y, f y = -1 ∨ f y = 1) ∧
    (∀ x, fourier f x = 0 ∨ fourier f x = 1/(2 : ℚ)^h ∨ fourier f x = -1/(2 : ℚ)^h) ∧
    differenceRank {x | fourier f x ≠ 0} = r}

private theorem sign_has_array {n h : ℕ} {f : Cube n → ℤ}
    (hf : ∀ x, fourier f x = 0 ∨ fourier f x = 1/(2 : ℚ)^h ∨ fourier f x = -1/(2 : ℚ)^h) :
    ∃ a : Cube n → ℤ, (∀ x, a x = 0 ∨ |a x| = 1) ∧
      (∀ x, fourier f x = (a x : ℚ)/(2 : ℚ)^h) := by
  have hx (x : Cube n) : ∃ k : ℤ, (k = 0 ∨ |k| = 1) ∧
      fourier f x = (k : ℚ)/(2 : ℚ)^h := by
    rcases hf x with hzero | hpos | hneg
    · exact ⟨0, Or.inl rfl, by simp [hzero]⟩
    · exact ⟨1, Or.inr (by norm_num), by simpa using hpos⟩
    · exact ⟨-1, Or.inr (by norm_num), by simpa using hneg⟩
  choose a ha he using hx
  exact ⟨a, ha, he⟩

private theorem fourier_support {n h : ℕ} {f a : Cube n → ℤ}
    (he : ∀ x, fourier f x = (a x : ℚ)/(2 : ℚ)^h) :
    {x | fourier f x ≠ 0} = {x | a x ≠ 0} := by
  ext x
  simp [he, div_eq_zero_iff, show (2 : ℚ)^h ≠ 0 by positivity]

theorem signRank_card {h n : ℕ} {f : Cube n → ℤ} (hf : ∀ y, f y = -1 ∨ f y = 1)
    (hflat : ∀ x, fourier f x = 0 ∨ fourier f x = 1/(2 : ℚ)^h ∨ fourier f x = -1/(2 : ℚ)^h) :
    (Finset.univ.filter (fun x => fourier f x ≠ 0)).card = 4^h := by
  obtain ⟨a, ha, he⟩ := sign_has_array hflat
  have hA := (boolean_iff a).mp (coordinate_boolean hf he)
  have hn (x : Cube n) : (fourier f x ≠ 0) = (a x ≠ 0) := by
    simp [he, div_eq_zero_iff, show (2 : ℚ)^h ≠ 0 by positivity]
  simp only [hn]
  exact support_card a hA ha

private theorem flat_copy {V W : Type} [AddCommGroup V] [Module F V] [Fintype V]
    [AddCommGroup W] [Module F W] [Fintype W] (e : V ≃ₗ[F] W) {a : V → ℤ} {m : ℤ}
    (ha : Flat a m) : Flat (fun y => a (e.symm y)) m := by
  intro u
  have he : walsh a (u.comp e.toLinearMap) = walsh (fun y => a (e.symm y)) u := by
    unfold walsh
    apply Fintype.sum_equiv e.toEquiv
    intro x
    change a x * char (u.comp e.toLinearMap) x = a (e.symm (e x)) * char u (e x)
    rw [e.symm_apply_apply]
    rfl
  rw [← he]
  exact ha _

private theorem rank_copy {V W : Type} [AddCommGroup V] [Module F V]
    [AddCommGroup W] [Module F W] (e : V ≃ₗ[F] W) (a : V → ℤ) :
    affineRank (fun y => a (e.symm y)) = affineRank a := by
  have he : Function.support (fun y => a (e.symm y)) = e '' Function.support a := by
    ext y
    constructor
    · intro hy
      exact ⟨e.symm y, hy, e.apply_symm_apply y⟩
    · rintro ⟨x, hx, rfl⟩
      simpa using hx
  unfold affineRank
  rw [he]
  have hmap := (e.toAffineEquiv.toAffineMap).vectorSpan_image_eq_submodule_map
    (s := Function.support a)
  change Submodule.map e.toLinearMap (vectorSpan F (Function.support a)) =
    vectorSpan F (e '' Function.support a) at hmap
  rw [← hmap]
  exact LinearEquiv.finrank_map_eq e _

private theorem signRank_of_attainable {h r : ℕ} (hr : r ∈ attainableRanks h) :
    r ∈ signRanks h := by
  obtain ⟨V,g,w,t,a,ha,hu,hr⟩ := hr
  letI : AddCommGroup V := g
  letI : Module F V := w
  letI : Fintype V := t
  let n := finrank F V
  let e : V ≃ₗ[F] Cube n := (Module.finBasis F V).equivFun
  let b : Cube n → ℤ := fun y => a (e.symm y)
  have hb : Flat b (2^h) := flat_copy e ha
  obtain ⟨f, hf, he⟩ := coordinate_normalized ((boolean_iff b).mpr hb)
  refine ⟨n, f, hf, ?_, ?_⟩
  · intro x
    rw [he]
    rcases hu (e.symm x) with hz | hs
    · left
      simp [b, hz]
    · right
      rcases (abs_eq (by norm_num : (0 : ℤ) ≤ 1)).mp hs with hp | hn
      · left
        simp [b, hp]
      · right
        simp [b, hn]
  · rw [fourier_support he, differenceRank_eq, rank_copy e]
    exact hr

theorem signRanks_eq_attainableRanks (h : ℕ) : signRanks h = attainableRanks h := by
  ext r
  constructor
  · rintro ⟨n,f,hf,hflat,hr⟩
    obtain ⟨a,ha,he⟩ := sign_has_array hflat
    have hA := (boolean_iff a).mp (coordinate_boolean hf he)
    rw [fourier_support he, differenceRank_eq] at hr
    exact ⟨Cube n, inferInstance, inferInstance, inferInstance, a, hA, ha, hr⟩
  · exact signRank_of_attainable

theorem normalized_boolean_sharp (h : ℕ) : IsGreatest (signRanks h) (2^(h+1)-2) := by
  rw [signRanks_eq_attainableRanks]
  exact sharp h

/-- Formulation by support size with no specified nonzero magnitude. -/
def sizedRanks (h : ℕ) : Set ℕ :=
  {r | ∃ (n : ℕ) (f : Cube n → ℤ) (q : ℚ), (∀ y, f y = -1 ∨ f y = 1) ∧ 0 < q ∧
    (∀ x, fourier f x = 0 ∨ |fourier f x| = q) ∧
    (Finset.univ.filter fun x => fourier f x ≠ 0).card = 4^h ∧
    differenceRank {x | fourier f x ≠ 0} = r}

theorem sizedRanks_eq_signRanks (h : ℕ) : sizedRanks h = signRanks h := by
  ext r
  constructor
  · rintro ⟨n, f, q, hf, hq, he, hc, hr⟩
    refine ⟨n, f, hf, fun x => ?_, hr⟩
    rcases he x with hz | hfl
    · exact Or.inl hz
    · right
      rw [neg_div, ← amplitude_of_support_card hf hq he hc]
      exact (abs_eq hq.le).mp hfl
  · rintro ⟨n, f, hf, he, hr⟩
    refine ⟨n, f, 1/(2 : ℚ)^h, hf, by positivity, fun x => ?_, signRank_card hf he, hr⟩
    rcases he x with hz | hp | hn
    · exact Or.inl hz
    · exact Or.inr (by rw [hp, abs_of_nonneg (by positivity)])
    · exact Or.inr (by rw [hn, neg_div, abs_neg, abs_of_nonneg (by positivity)])

theorem support_size_boolean_sharp (h : ℕ) : IsGreatest (sizedRanks h) (2^(h+1)-2) := by
  rw [sizedRanks_eq_signRanks]
  exact normalized_boolean_sharp h

#print axioms Tarannikov.integer_bound
#print axioms Tarannikov.all_orders
#print axioms Tarannikov.order_five
#print axioms Tarannikov.asymptotic
#print axioms integerBound
#print axioms signRank_card
#print axioms amplitude_of_support_card
#print axioms signRanks_eq_attainableRanks
#print axioms normalized_boolean_sharp
#print axioms support_size_boolean_sharp

end Tarannikov.StatementAudit
