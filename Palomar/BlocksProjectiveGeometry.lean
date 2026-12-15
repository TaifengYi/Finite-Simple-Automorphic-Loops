module

public import Palomar.BlocksProjectiveInner

/-!
# Elementary geometry of projective polarities

Unless every point is absolute, there exist two mutually orthogonal
nonabsolute points. The proof uses only incidence and a line through an
absolute point. In particular it works without a classification of forms.
-/

@[expose] public section

open Module Projectivization

namespace Palomar.Shear

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]

local notation "P" => Point F V
local notation "H" => Plane F V

theorem incident_pt {u : V} (hu : u ≠ 0) (b : H) :
    Incident (Projectivization.mk F u hu) b ↔ b.rep u = 0 := by
  simpa only [mk_rep] using incident_mk hu b.rep_ne_zero

theorem incident_plane (a : P) {f : Dual F V} (hf : f ≠ 0) :
    Incident a (Projectivization.mk F f hf) ↔ f a.rep = 0 := by
  simpa only [mk_rep] using incident_mk a.rep_ne_zero hf

theorem separate_points {a b : P} (hab : a ≠ b) :
    ∃ i : H, Incident a i ∧ ¬ Incident b i := by
  have h : b.rep ∉ Submodule.span F {a.rep} := by
    intro he
    have h' := (mk_eq_mk_iff' F _ _ b.rep_ne_zero a.rep_ne_zero).mpr
      (Submodule.mem_span_singleton.mp he)
    rw [mk_rep, mk_rep] at h'
    exact hab h'.symm
  obtain ⟨f, hb, hf⟩ := Submodule.exists_dual_map_eq_bot_of_notMem h inferInstance
  have hn : f ≠ 0 := fun e => hb (by rw [e]; rfl)
  have ha : f a.rep ∈ (⊥ : Submodule F F) := by
    rw [← hf]
    exact ⟨a.rep, Submodule.subset_span (Set.mem_singleton _), rfl⟩
  exact ⟨Projectivization.mk F f hn, (incident_plane a hn).mpr ha,
    (incident_plane b hn).not.mpr hb⟩

theorem separate_planes {a b : H} (hab : a ≠ b) :
    ∃ i : P, Incident i a ∧ ¬ Incident i b := by
  have h : ¬ ∃ c : F, c • a.rep = b.rep := by
    intro he
    have h' := (mk_eq_mk_iff' F _ _ b.rep_ne_zero a.rep_ne_zero).mpr he
    rw [mk_rep, mk_rep] at h'
    exact hab h'.symm
  obtain ⟨u, hu, hu'⟩ := independent_vector a.rep_ne_zero h
  have hn : u ≠ 0 := fun e => one_ne_zero (hu.symm.trans (by rw [e, map_zero]))
  exact ⟨Projectivization.mk F u hn, (incident_pt hn a).mpr hu',
    (incident_pt hn b).not.mpr (hu ▸ one_ne_zero)⟩

/-- For three distinct points on a line, any plane through one
of them contains either both the others or neither of them. -/
def Third (a b x : P) : Prop := ∀ i : H,
  (Incident a i → (Incident x i ↔ Incident b i)) ∧
  (Incident b i → (Incident x i ↔ Incident a i))

private theorem third_parameter {a b : P} (hab : a ≠ b) (c : F) (hc : c ≠ 0) :
    ∃ x : P, Third a b x ∧ ∀ i : H, Incident x i ↔ i.rep a.rep + c * i.rep b.rep = 0 := by
  have hn : a.rep + c • b.rep ≠ 0 := by
    intro he
    have h' := (mk_eq_mk_iff' F _ _ a.rep_ne_zero b.rep_ne_zero).mpr
      ⟨-c, by rw [neg_smul, ← eq_neg_of_add_eq_zero_left he]⟩
    rw [mk_rep, mk_rep] at h'
    exact hab h'
  let x := Projectivization.mk F _ hn
  have he (i : H) : Incident x i ↔ i.rep a.rep + c * i.rep b.rep = 0 := by
    rw [show x = Projectivization.mk F _ hn from rfl, incident_pt, map_add,
      map_smul, smul_eq_mul]
  refine ⟨x, fun i => ?_, he⟩
  rw [he]
  unfold Incident
  exact ⟨fun ha => by simp [ha,hc], fun hb => by simp [hb]⟩

theorem third_point {a b : P} (hab : a ≠ b) : ∃ x, Third a b x := by
  obtain ⟨x,hx,_⟩ := third_parameter hab 1 one_ne_zero
  exact ⟨x,hx⟩

theorem third_on_plane {a b : P} {i : H} (hab : a ≠ b)
    (ha : ¬ Incident a i) (hb : ¬ Incident b i) : ∃ x, Third a b x ∧ Incident x i := by
  let c := -(i.rep a.rep) / i.rep b.rep
  have hc : c ≠ 0 := div_ne_zero (neg_ne_zero.mpr ha) hb
  obtain ⟨x,hx,hi⟩ := third_parameter hab c hc
  exact ⟨x,hx,(hi i).mpr (by unfold c; rw [div_mul_cancel₀ _ hb, add_neg_cancel])⟩

theorem orthogonal_pair [Module.Finite F V] (hn : 3 ≤ finrank F V)
    (e : P ≃ H) (hs : ∀ a b : P, Incident a (e b) ↔ Incident b (e a))
    (hne : ¬ ∀ a : P, Incident a (e a)) :
    ∃ a b : P, ¬ Incident a (e a) ∧ ¬ Incident b (e b) ∧ Incident a (e b) := by
  obtain ⟨a, ha⟩ := not_forall.mp hne
  obtain ⟨u, hu, h, _⟩ := common_kernel hn (e a).rep (e a).rep
  let b := Projectivization.mk F u hu
  have hb : Incident b (e a) := (incident_pt hu (e a)).mpr h
  have hab : a ≠ b := fun h' => ha (h'.symm ▸ hb)
  obtain ⟨c, hc, hc'⟩ := separate_planes (e.injective.ne hab)
  have hac : a ≠ c := fun h' => ha (h'.symm ▸ hc)
  have hthird (t x : P) (ht : Incident t (e a)) (htt : Incident t (e t))
      (hx : Third a t x) : ¬ Incident x (e x) := by
    intro hxx
    have htx : Incident t (e x) := (hs _ _).mpr (((hx _).2 htt).mpr ((hs _ _).mp ht))
    have hax := ((hx _).2 htx).mp hxx
    exact ha (((hx _).2 ht).mp ((hs _ _).mp hax))
  by_cases hbb : Incident b (e b)
  · by_cases hcc : Incident c (e c)
    · obtain ⟨x, hx⟩ := third_point hab
      have hax : ¬ Incident a (e x) := fun h' => ha (((hx _).2 hb).mp ((hs _ _).mp h'))
      have hcx : ¬ Incident c (e x) := fun h' => hc'
        ((hs _ _).mp (((hx _).1 ((hs _ _).mp hc)).mp ((hs _ _).mp h')))
      obtain ⟨y, hy, hy'⟩ := third_on_plane hac hax hcx
      exact ⟨y,x,hthird c y hc hcc hy,hthird b x hb hbb hx,hy'⟩
    · exact ⟨c,a,hcc,ha,hc⟩
  · exact ⟨b,a,hbb,ha,hb⟩

end Palomar.Shear
