import Tarannikov.Graph
import Tarannikov.CentreFold

noncomputable section
open scoped Classical
open Module
namespace Tarannikov.Centre
open Graph

variable {V : Type} [AddCommGroup V] [Module F V] {a : V → ℤ}

theorem kill_add {p : V} {u v : Form V}
    (hu : kill a p u) (hv : kill a p v) : kill a p (u + v) := by
  refine ⟨by simp [hu.1, hv.1], fun x hx => ?_⟩
  by_cases hz : u x = 0
  · exact hv.2 x (by simpa [hz] using hx)
  · exact hu.2 x hz

/-- Transport any witness vanishing at the other endpoint along a mutual edge. -/
theorem along {p q : V} (h : Mutual a p q) {v : Form V}
    (hv : kill a p v) (h0 : v q = 0) : kill a q v := by
  obtain ⟨⟨hp, _, u, hu, huq⟩, ⟨_, _, w, hw, hwp⟩⟩ := h
  have h1 := kill_shear_axis hw hwp hp hv h0
  have h2 := (shear_symmetry hw).mapsSupp hp
  rw [shear_moved hwp] at h2
  have h3 : u (p + q) ≠ 0 := by rwa [map_add, hu.1, zero_add]
  have h4 := kill_shear_axis hu h3 h2 h1 hv.1
  rwa [add_comm p q, self_cancel] at h4

theorem via_corner {p q r : V} (hp : Mutual a p r) (hq : Mutual a q r)
    (hn : ¬ Arrow a p q) {v : Form V} (hv : kill a p v) (h0 : v r = 0) :
    kill a q v :=
  along hq.symm (along hp hv h0) (kill_vanishes_of_no_arrow hp.1.1 hq.1.1 hn hv)

variable [Fintype V]

theorem corner_twins (hd : Deep a) {p q r : V} (hs : Sink a p)
    (hp : Mutual a p r) (hq : Mutual a q r)
    (hn : ¬ Arrow a p q) {v : Form V} (hv : kill a p v) :
    kill a q v := by
  obtain ⟨w, hw, hwp, t, ht, hwt⟩ := hd r hp.2.1 p
  have hwp' := along hp.symm hw hwp
  have hwq' := via_corner hp hq hn hwp' hw.1
  have hpt : Arrow a p t := ⟨hp.1.1, ht, w, hwp', hwt⟩
  have hqt : Arrow a q t := ⟨hq.1.1, ht, w, hwq', hwt⟩
  have hpt' := reach_mutual_of_arrow (hs Relation.ReflTransGen.refl hpt) hpt
  have hqt' := reach_mutual_of_arrow ((Relation.ReflTransGen.single hq).trans
    ((Relation.ReflTransGen.single hp.symm).trans (Relation.ReflTransGen.single hpt'))) hqt
  by_cases hv0 : v t = 0
  · exact via_corner hpt' hqt' hn hv hv0
  · have hsum : (v + w) t = 0 := by
      rw [LinearMap.add_apply, f_eq_one hv0, f_eq_one hwt, add_self_zero]
    have h := kill_add (via_corner hpt' hqt' hn (kill_add hv hwp') hsum) hwq'
    rwa [self_cancel] at h

/-- In a sink with deep cancellation, nonadjacent vertices have the same witnesses. -/
theorem twins (hd : Deep a) {p q : V} (hs : Sink a p) (hr : Reach a p q)
    (hn : ¬ Arrow a p q) : ∀ v, kill a p v ↔ kill a q v := by
  induction hr with
  | refl => exact fun _ => Iff.rfl
  | @tail r q hpr hrq ih =>
    by_cases hp : Arrow a p r
    · have hpr' := reach_mutual_of_arrow hpr hp
      have hpq := hpr.tail hrq
      have hn' : ¬ Arrow a q p :=
        fun h => hn (reach_mutual_of_arrow (reach_symm hpq) h).2
      exact fun v => ⟨corner_twins hd hs hpr' hrq.symm hn,
        corner_twins hd (sink_of_reach hs hpq) hrq.symm hpr' hn'⟩
    · obtain ⟨hr, hq, u, hu, huq⟩ := hrq.1
      exact (hn ⟨reach_support hr (reach_symm hpr), hq, u, (ih hp u).mpr hu, huq⟩).elim

theorem twins_hit (hd : Deep a) {p q z : V} (hs : Sink a p) (hr : Reach a p q)
    (hn : ¬ Arrow a p q) (hz : Reach a p z) (hp : p ∈ supp a)
    {u : Form V} (hu : kill a z u) (huq : u q = 0) : u p = 0 := by
  by_contra hup
  have hq := reach_support hp hr
  have hzs := reach_support hp hz
  have hzp : Arrow a z p := ⟨hzs, hp, u, hu, hup⟩
  obtain ⟨_, _, v, hv, hvz⟩ := (reach_mutual_of_arrow (reach_symm hz) hzp).2
  have hqz : Arrow a q z := ⟨hq, hzs, v, (twins hd hs hr hn v).mp hv, hvz⟩
  have hqz' := reach_mutual_of_arrow ((reach_symm hr).trans hz) hqz
  have hqu := along hqz'.symm hu huq
  exact hup ((twins hd hs hr hn u).mpr hqu).1

theorem nonedge_shift (hd : Deep a) {r p q : V} (hs : Sink a r) (hr : r ∈ supp a)
    (hp : p ∈ component a r) (hq : q ∈ component a r) (hn : ¬ Arrow a p q) :
    p + q ∈ translationSpace a (component a r) := by
  apply same_label_translation hp hq
  have hpq := reach_of_mem_component hp hq
  have hn' : ¬ Arrow a q p :=
    fun h => hn (reach_mutual_of_arrow (reach_symm hpq) h).2
  have hle : componentForms a (component a r) ≤ LinearMap.ker (Module.Dual.eval F V (p+q)) := by
    apply Submodule.span_le.mpr
    rintro u ⟨z,hz,hu⟩
    change u (p+q) = 0
    have h1 := twins_hit hd (sink_of_reach hs (mem_component.mp hp)) hpq hn
      (reach_of_mem_component hp hz) (reach_support hr (mem_component.mp hp)) hu
    have h2 := twins_hit hd (sink_of_reach hs (mem_component.mp hq)) (reach_symm hpq) hn'
      (reach_of_mem_component hq hz) (reach_support hr (mem_component.mp hq)) hu
    by_cases hp0 : u p = 0
    · rw [map_add, hp0, h2 hp0, zero_add]
    · rw [map_add, f_eq_one hp0, f_eq_one (mt h1 hp0), add_self_zero]
  intro v hv
  have h : v (p+q) = 0 := hle hv
  rw [map_add] at h
  simpa only [self_cancel, zero_add] using congrArg (fun x => x + v q) h

end Tarannikov.Centre
