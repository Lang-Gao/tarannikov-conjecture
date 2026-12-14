import Tarannikov.RecoverTree

noncomputable section
open scoped Classical
open Module
namespace Tarannikov.Portrait

variable {I J V W : Type} [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]

/-- The points are unlabelled. Both affine maps are required, and one
affine sign (constant times a character) may be applied on the support. -/
def AffineEquivalent (p : I → V) (s : I → ℤ) (q : J → W) (t : J → ℤ) : Prop :=
  ∃ e : I ≃ J, equivalent p s (q ∘ e) (t ∘ e)

theorem orbit_reindex (q : J → W) (t : J → ℤ) (e : I ≃ J) :
    orbit (q ∘ e) (t ∘ e) = (fun v => v ∘ e) '' orbit q t := by
  ext a
  constructor
  · rintro ⟨w,hw,rfl⟩
    obtain ⟨c,u,hu⟩ := (mem_readings _ _).mp hw
    let z := fun j => c + u (q j)
    exact ⟨twist t z,⟨z,(mem_readings _ _).mpr ⟨c,u,fun _ => rfl⟩,rfl⟩,
      by rw [funext hu]; rfl⟩
  · rintro ⟨_,⟨z,hz,rfl⟩,rfl⟩
    obtain ⟨c,u,hu⟩ := (mem_readings _ _).mp hz
    exact ⟨z ∘ e,(mem_readings _ _).mpr ⟨c,u,fun i => hu (e i)⟩,rfl⟩

theorem unlabelled_iff [Finite V] [Finite W] (p : I → V) (s : I → ℤ)
    (q : J → W) (t : J → ℤ) (hs : ∀ i, |s i| = 1) :
    AffineEquivalent p s q t ↔
      ∃ e : I ≃ J, orbit p s = (fun v => v ∘ e) '' orbit q t := by
  apply exists_congr
  intro e
  rw [← orbit_reindex, orbit_iff hs]

theorem preserves_sums [Finite V] [Finite W] {p : I → V} {s : I → ℤ}
    {q : J → W} {t : J → ℤ} (he : AffineEquivalent p s q t) :
    ∃ e : I ≃ J, ∀ i j a b, p i + p j = p a + p b ↔
      q (e i) + q (e j) = q (e a) + q (e b) := by
  obtain ⟨e,hp,hq,_⟩ := he
  have h : readings p = readings (q ∘ e) :=
    le_antisymm ((mapsTo_iff _ _).mp hq) ((mapsTo_iff _ _).mp hp)
  refine ⟨e,fun i j a b => ?_⟩
  rw [← Branch.pair_iff,h,Branch.pair_iff]
  rfl

variable [Fintype I]

def neg (s : I → ℤ) (w : I → F) := (Finset.univ.filter (fun i => twist s w i = -1)).card

theorem imbalance (s : I → ℤ) (hu : ∀ i, |s i| = 1) (w : I → F) :
    Bias s w = (Fintype.card I : ℤ) - 2 * neg s w := by
  have he (i) : s i * pm (w i) = 1 - (if twist s w i = -1 then 2 else 0) := by
    have h : |s i * pm (w i)| = 1 := by rw [abs_mul,hu,pm_abs,mul_one]
    unfold twist
    rcases (abs_eq (by decide : (0:ℤ) ≤ 1)).mp h with e|e <;> simp [e]
  simp only [Bias,he,Finset.sum_sub_distrib,← Finset.sum_filter,Finset.sum_const,
    Finset.card_univ,nsmul_eq_mul,neg]
  ring

/-- All-order generation rule on the fixed coordinate set of size 4^h. -/
theorem two_weights {h : ℕ} (D : Submodule F (I → F)) (s : I → ℤ)
    (hc : Fintype.card I = 4^h) :
    Model h D s ↔ (∀ i, |s i| = 1) ∧ (fun _ => (1:F)) ∈ D ∧ Separates D ∧
      finrank F D + 1 = 2^(h+1) ∧ ∀ w ∈ D,
      2*(neg s w : ℤ) = 4^h - 2^h ∨ 2*(neg s w : ℤ) = 4^h + 2^h := by
  have hh (hu : ∀ i, |s i| = 1) (w) : |Bias s w| = 2^h ↔
      2*(neg s w : ℤ) = 4^h - 2^h ∨ 2*(neg s w : ℤ) = 4^h + 2^h := by
    rw [imbalance s hu,hc,Nat.cast_pow,Nat.cast_ofNat,abs_eq (by positivity : (0:ℤ) ≤ 2^h)]
    omega
  constructor
  · intro hm
    exact ⟨hm.units,hm.ones,hm.separates,hm.dimension,fun w hw =>
      (hh hm.units w).mp (hm.weights w hw)⟩
  · rintro ⟨hu,ho,hs,hd,hw⟩
    exact ⟨hu,ho,hs,hd,fun w h => (hh hu w).mpr (hw w h)⟩

#print axioms unlabelled_iff
#print axioms two_weights
end Tarannikov.Portrait

namespace Tarannikov.Branch
open Portrait

def Iso {h : ℕ} (A C : Packet h) : Prop :=
  AffineEquivalent (column A.D) A.s (column C.D) C.s

theorem generated_iff {h : ℕ} (s t : Shape h) :
    Iso (compile h s) (compile h t) ↔ s = t := by
  constructor
  · intro he
    letI : Finite (Form (compile h s).D) := finite_form
    letI : Finite (Form (compile h t).D) := finite_form
    exact (tree_unique s t).mp (preserves_sums he)
  · rintro rfl
    exact ⟨Equiv.refl _,⟨LinearMap.id,0,fun _ => (zero_add _).symm⟩,
      ⟨LinearMap.id,0,fun _ => (zero_add _).symm⟩,0,0,fun _ => by simp⟩

/-- This identifies a precise remaining mathematical implication rather
than presupposing a tree representation of arbitrary extremal inputs. -/
def Exhaustive (h : ℕ) : Prop := ∀ A : Packet h, ∃ t : Shape h, Iso A (compile h t)

#print axioms generated_iff
end Tarannikov.Branch
