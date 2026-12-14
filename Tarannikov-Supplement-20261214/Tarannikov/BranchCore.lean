import Tarannikov.PortraitRealize

noncomputable section
open scoped Classical
open Module
namespace Tarannikov.Branch
open Portrait

/-- A signed coordinate set together with its linear space of changes. -/
structure Packet (h : ℕ) where
  I : Type
  finite : Fintype I
  inhabited : Nonempty I
  D : Submodule F (I → F)
  s : I → ℤ
  model : Model h D s

attribute [instance] Packet.finite Packet.inhabited

def leaf : Packet 0 where
  I := Unit
  finite := inferInstance
  inhabited := inferInstance
  D := ⊤
  s := fun _ => 1
  model := by
    refine ⟨fun _ => rfl,Submodule.mem_top,fun i j _ => Subsingleton.elim i j,?_,?_⟩
    · simp [Module.finrank_pi]
    · intro w _
      simp [Bias]

/-- A local selector. Its independent variables have dimension one less
than the number of children. A branch is chosen exactly at zero local slope. -/
structure Fan (k : ℕ) (P K : Type) [AddCommGroup P] [Module F P] [Fintype P]
    [Fintype K] [Zero K] where
  L : P →ₗ[F] (Fin (2^k) → K → F)
  shift : Fin (2^k) → K → F
  dim : finrank F P + 1 = 2^k
  base : ∀ x j, L x j 0 = 0
  faithful : ∀ x, (∀ j y, L x j y = 0) → x = 0
  distinguish : ∀ j y z, (∀ x, L x j y = L x j z) → y = z
  sum : ∀ x, ∃ a : Fin (2^k), ∀ j,
     (∑ y, pm (shift j y + L x j y)) = if j = a then (2:ℤ)^k else 0

variable {h k : ℕ} {P K : Type} [AddCommGroup P] [Module F P] [Fintype P]
  [Fintype K] [Zero K]
variable (B : Fan k P K) (f : Fin (2^k) → Packet h)

abbrev Site {k : ℕ} (f : Fin (2^k) → Packet h) (K : Type) :=
  (j : Fin (2^k)) × (f j).I × K

abbrev Params {k : ℕ} (f : Fin (2^k) → Packet h) (P : Type) :=
  P × ((j : Fin (2^k)) → (f j).D)

def extend : Params f P →ₗ[F] (Site f K → F) where
  toFun z i := (z.2 i.1).val i.2.1 + B.L z.1 i.1 i.2.2
  map_add' x y := by
    funext i
    simp only [Prod.fst_add,Prod.snd_add,Pi.add_apply,Submodule.coe_add,map_add]
    abel
  map_smul' c x := by
    funext i
    simp only [Prod.smul_fst,Prod.smul_snd,Pi.smul_apply,Submodule.coe_smul_of_tower,
      map_smul,RingHom.id_apply,smul_add]

theorem extend_inj : Function.Injective (extend B f) := by
  apply LinearMap.ker_eq_bot.mp
  rw [LinearMap.ker_eq_bot']
  rintro ⟨x,z⟩ he
  have he' (j) (i : (f j).I) (y : K) : (z j).val i + B.L x j y = 0 :=
    congrFun he ⟨j,i,y⟩
  have hz (j) (i : (f j).I) : (z j).val i = 0 := by
    simpa only [B.base,add_zero] using he' j i 0
  have hx : x = 0 := by
    refine B.faithful _ (fun j y => ?_)
    let i : (f j).I := Classical.choice (f j).inhabited
    simpa only [hz,zero_add] using he' j i y
  exact Prod.ext hx (funext fun j => Subtype.ext <| funext <| hz j)

theorem extend_dimension : finrank F (LinearMap.range (extend B f)) + 1 = 2^(h+k+1) := by
  rw [LinearMap.finrank_range_of_inj (extend_inj B f)]
  unfold Params
  rw [Module.finrank_prod,Module.finrank_pi_fintype]
  have hc (j) : finrank F (f j).D = 2^(h+1)-1 := by have := (f j).model.dimension; omega
  simp only [hc,Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul]
  have eh : 0 < (2:ℕ)^(h+1) := by positivity
  rw [show h+k+1 = k+(h+1) by omega,pow_add _ k, Nat.mul_sub, mul_one]
  have := B.dim
  have : 2^k ≤ (2:ℕ)^k * 2^(h+1) := Nat.le_mul_of_pos_right _ eh
  omega

def allOnes (A : Packet h) : A.D := ⟨fun _ => 1,A.model.ones⟩

theorem extend_one : (fun _ => (1:F)) ∈ LinearMap.range (extend B f) := by
  refine ⟨(0,fun j => allOnes (f j)),?_⟩
  funext i
  change 1 + B.L 0 _ _ = _
  simp

theorem extend_sep : Separates (LinearMap.range (extend B f)) := by
  rintro ⟨j,i,y⟩ ⟨l,a,z⟩ he
  have hu (x : P) (w : ∀ t, (f t).D) :
      (w j).val i + B.L x j y = (w l).val a + B.L x l z :=
    he _ ⟨(x,w),rfl⟩
  have hv (w : ∀ t, (f t).D) : (w j).val i = (w l).val a := by
    simpa using hu 0 w
  have hj : j = l := by
    by_contra hn
    have := hv (Pi.single j (allOnes (f j)))
    simp [Pi.single_eq_of_ne (Ne.symm hn),allOnes] at this
  subst l
  have hi : i = a := by
    apply (f j).model.separates
    intro v hv'
    simpa using hv (Pi.single j (⟨v,hv'⟩ : (f j).D))
  subst a
  rw [B.distinguish j y z (fun x => add_left_cancel (hu x 0))]

def signs (i : Site f K) : ℤ := (f i.1).s i.2.1 * pm (B.shift i.1 i.2.2)

theorem extend_weight (w : Site f K → F) (hw : w ∈ LinearMap.range (extend B f)) :
    |Bias (signs B f) w| = 2^(h+k) := by
  obtain ⟨⟨x,z⟩,rfl⟩ := hw
  obtain ⟨a,ha⟩ := B.sum x
  have eq (j) (i : (f j).I) :
      (∑ y : K, signs B f ⟨j,i,y⟩ * pm (extend B f (x,z) ⟨j,i,y⟩)) =
        (f j).s i * pm ((z j).val i) * (if j = a then (2:ℤ)^k else 0) := by
    rw [← ha, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro y _
    change (f j).s i * pm (B.shift j y) * pm ((z j).val i + B.L x j y) = _
    rw [pm_add, pm_add]
    ring
  have et : Bias (signs B f) (extend B f (x,z)) = Bias (f a).s (z a).val * 2^k := by
    unfold Bias
    rw [Fintype.sum_sigma]
    simp only [Fintype.sum_prod_type,eq,← Finset.sum_mul]
    simp [mul_ite]
  rw [et,abs_mul,(f a).model.weights _ (z a).property,abs_of_pos (by positivity : (0:ℤ)<2^k),
    pow_add]

def join : Packet (h+k) where
  I := Site f K
  finite := inferInstance
  inhabited := by
    let j : Fin (2^k) := ⟨0,by positivity⟩
    exact ⟨⟨j,Classical.choice (f j).inhabited,0⟩⟩
  D := LinearMap.range (extend B f)
  s := signs B f
  model := ⟨fun i => by simp [signs,abs_mul,(f i.1).model.units],
    extend_one B f,extend_sep B f,extend_dimension B f,extend_weight B f⟩

#print axioms extend_weight
#print axioms extend_dimension
#print axioms extend_sep

end Tarannikov.Branch
