import Tarannikov.PortraitRealize

/-! Exact isomorphism test after the nonzero sites are put in correspondence. -/
noncomputable section
open scoped Classical
open Module
namespace Tarannikov.Portrait

variable {I : Type} {V W : Type} [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]

def mapsTo (p : I → V) (q : I → W) : Prop :=
  ∃ (L : V →ₗ[F] W) (b : W), ∀ i, q i = b + L (p i)

theorem mapsTo_iff [Finite W] (p : I → V) (q : I → W) :
    mapsTo p q ↔ readings q ≤ readings p := by
  constructor
  · rintro ⟨L,b,e⟩ w hw
    obtain ⟨c,u,h⟩ := (mem_readings q w).mp hw
    refine (mem_readings _ _).mpr ⟨c + u b,u.comp L,fun i => ?_⟩
    rw [h,e,map_add,add_assoc]
    rfl
  · intro h
    let b := Module.finBasis F W
    let E := b.equivFun
    have hi (j : Fin (finrank F W)) : (fun i => E (q i) j) ∈ readings p := by
      apply h
      refine ⟨(LinearMap.proj j).comp (E.toLinearMap.comp (LinearMap.snd F F W)),?_⟩
      rfl
    choose u hu using hi
    let L : (F × V) →ₗ[F] W := E.symm.toLinearMap.comp (LinearMap.pi u)
    have he (i : I) : L (1,p i) = q i := by
      apply E.injective
      change E (E.symm _) = _
      rw [E.apply_symm_apply]
      funext j
      exact congrFun (hu j) i
    refine ⟨L.comp (LinearMap.inr F F V), L (1,0),fun i => ?_⟩
    change q i = L (1,0) + L (0,p i)
    rw [← map_add]
    simpa using (he i).symm

def twist (s : I → ℤ) (w : I → F) : I → ℤ := fun i => s i * pm (w i)

theorem twist_add (s : I → ℤ) (w z : I → F) : twist (twist s w) z = twist s (w+z) := by
  funext i
  simp [twist,pm_add,mul_assoc]

theorem twist_inj {s : I → ℤ} (hs : ∀ i, |s i| = 1) : Function.Injective (twist s) := by
  intro a b e
  funext i
  have hn : s i ≠ 0 := fun hz => by have := hs i; simp [hz] at this
  have hp : pm (a i) = pm (b i) := mul_left_cancel₀ hn (congrFun e i)
  rcases bit (a i) with ha | ha <;> rcases bit (b i) with hb | hb <;>
    simp [ha,hb] at hp ⊢

def orbit (p : I → V) (s : I → ℤ) := twist s '' (readings p : Set (I → F))

theorem twist_orbit {p : I → V} {w : I → F} (hw : w ∈ readings p) (s : I → ℤ) :
    orbit p (twist s w) = orbit p s := by
  ext a
  constructor
  · rintro ⟨z,hz,rfl⟩
    exact ⟨w+z,(readings p).add_mem hw hz,(twist_add s w z).symm⟩
  · rintro ⟨z,hz,rfl⟩
    refine ⟨z-w,(readings p).sub_mem hz hw,?_⟩
    rw [twist_add,add_sub_cancel]

/-- After compression the two affine maps are inverse on the affine hulls:
each composite fixes every point of the generating set. -/
def equivalent (p : I → V) (s : I → ℤ) (q : I → W) (t : I → ℤ) : Prop :=
  mapsTo p q ∧ mapsTo q p ∧
    ∃ (b : F) (u : Form V), ∀ i, t i = s i * pm (b + u (p i))

theorem orbit_iff [Finite V] [Finite W] {s : I → ℤ} (hs : ∀ i, |s i| = 1)
    (p : I → V) (q : I → W) (t : I → ℤ) :
    orbit p s = orbit q t ↔ equivalent p s q t := by
  constructor
  · intro he
    have ht : t ∈ orbit p s := by
      rw [he]
      exact ⟨0,(readings q).zero_mem,by funext i; simp [twist]⟩
    obtain ⟨w,hw,rfl⟩ := ht
    have hh : orbit p (twist s w) = orbit q (twist s w) := (twist_orbit hw s).trans he
    have hu (i : I) : |twist s w i| = 1 := by simp [twist,abs_mul,hs]
    have hd : readings p = readings q := by
      apply SetLike.coe_injective
      exact Set.image_injective.mpr (twist_inj hu) hh
    obtain ⟨c,u,h⟩ := (mem_readings p w).mp hw
    refine ⟨(mapsTo_iff _ _).mpr hd.ge,(mapsTo_iff _ _).mpr hd.le,c,u,fun i => ?_⟩
    simp only [twist,h]
  · rintro ⟨hp,hq,c,u,ht⟩
    have hd : readings p = readings q :=
      le_antisymm ((mapsTo_iff _ _).mp hq) ((mapsTo_iff _ _).mp hp)
    let w := fun i => c + u (p i)
    have hw : w ∈ readings p := (mem_readings p _).mpr ⟨c,u,fun _ => rfl⟩
    have ht' : t = twist s w := funext ht
    rw [ht',← twist_orbit hw s]
    unfold orbit
    rw [hd]

#print axioms mapsTo_iff
#print axioms orbit_iff
end Tarannikov.Portrait
