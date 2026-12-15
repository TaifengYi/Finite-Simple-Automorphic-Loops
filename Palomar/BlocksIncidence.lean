module

public import Mathlib.Logic.Equiv.Basic

/-!
# Recognition of points and hyperplanes from flags

Allow several objects for each incident point-hyperplane pair. Knowing
only which pairs of objects share a coordinate recovers the two
coordinate systems up to simultaneous interchange.
-/

@[expose] public section

namespace Palomar.Incidence

variable {X A B C D : Type*} {p : X → A} {q : X → B} {r : X → C} {s : X → D}

structure Geometry (p : X → A) (q : X → B) : Prop where
  row : ∀ x, ∃ y, p y = p x ∧ q y ≠ q x
  col : ∀ x, ∃ y, q y = q x ∧ p y ≠ p x
  link : ∀ x y, ∃ u v, p u = p x ∧ p v = p y ∧ q u = q v

def Preserves (p : X → A) (q : X → B) (r : X → C) (s : X → D) : Prop :=
  ∀ x y, (p x = p y ∨ q x = q y) ↔ (r x = r y ∨ s x = s y)

private theorem one_row (h : Preserves p q r s) {x y : X}
    (hp : p y = p x) (hq : q y ≠ q x) (hr : r y = r x) (hs : s y ≠ s x) (z : X) :
    p z = p x ↔ r z = r x := by
  constructor
  · intro he
    by_contra hne
    have hx := ((h z x).mp (.inl he)).resolve_left hne
    have hy := ((h z y).mp (.inl (he.trans hp.symm))).resolve_left (fun e => hne (e.trans hr))
    exact hs (hy.symm.trans hx)
  · intro he
    by_contra hne
    have hx := ((h z x).mpr (.inl he)).resolve_left hne
    have hy := ((h z y).mpr (.inl (he.trans hr.symm))).resolve_left (fun e => hne (e.trans hp))
    exact hq (hy.symm.trans hx)

private theorem no_collapse (G : Geometry p q) (h : Preserves p q r s) {x y : X}
    (hp : p y = p x) (hq : q y ≠ q x) (hr : r y = r x) : s y ≠ s x := by
  intro hs
  obtain ⟨z, hz, hz'⟩ := G.col x
  have he := (h z x).mp (.inr hz)
  rw [← hr, ← hs] at he
  exact hq (((h z y).mpr he).resolve_left (fun e => hz' (e.trans hp)) |>.symm.trans hz)

private theorem oriented (G : Geometry p q) (h : Preserves p q r s) {x : X}
    (hx : ∀ z, p z = p x ↔ r z = r x) :
    (∀ a b, p a = p b ↔ r a = r b) ∧ (∀ a b, q a = q b ↔ s a = s b) := by
  have rows (a b : X) : p a = p b ↔ r a = r b := by
    by_cases hb : p b = p x
    · rw [hb, (hx b).mp hb]
      exact hx a
    obtain ⟨u, v, hu, hv, huv⟩ := G.link x b
    have hruv : r u ≠ r v := fun e => hb (hv.symm.trans ((hx v).mpr (e.symm.trans ((hx u).mp hu))))
    have hsuv := ((h u v).mp (.inr huv)).resolve_left hruv
    obtain ⟨w, hw, hw'⟩ := G.row v
    have hsw : s w ≠ s v := by
      intro he
      have h' := (h w u).mpr (.inr (he.trans hsuv.symm))
      rcases h' with e | e
      · exact hb (hv.symm.trans (hw.symm.trans (e.trans hu)))
      · exact hw' (e.trans huv)
    have hrw := ((h w v).mp (.inl hw)).resolve_right hsw
    have hall := one_row h hw hw' hrw hsw
    rw [← hv, (hall b).mp hv.symm]
    exact hall a
  have cols (a b : X) : q a = q b → s a = s b := by
    intro he
    by_cases hp : p a = p b
    · obtain ⟨z, hz, hz'⟩ := G.col a
      have hsza := ((h z a).mp (.inr hz)).resolve_left ((rows z a).not.mp hz')
      have hszb := ((h z b).mp (.inr (hz.trans he))).resolve_left ((rows z b).not.mp
        (fun e => hz' (e.trans hp.symm)))
      exact hsza.symm.trans hszb
    exact ((h a b).mp (.inr he)).resolve_left ((rows a b).not.mp hp)
  refine ⟨rows, fun a b => ⟨cols a b, ?_⟩⟩
  intro hs
  by_contra hq
  have hp := ((h a b).mpr (.inr hs)).resolve_right hq
  exact no_collapse G h hp hq ((rows a b).mp hp) hs

theorem recover [Nonempty X] (G : Geometry p q) (h : Preserves p q r s) :
    ((∀ a b, p a = p b ↔ r a = r b) ∧ (∀ a b, q a = q b ↔ s a = s b)) ∨
    ((∀ a b, p a = p b ↔ s a = s b) ∧ (∀ a b, q a = q b ↔ r a = r b)) := by
  obtain ⟨x⟩ := (inferInstance : Nonempty X)
  obtain ⟨y, hp, hq⟩ := G.row x
  rcases (h y x).mp (.inl hp) with hr | hs
  · exact .inl (oriented G h (one_row h hp hq hr (no_collapse G h hp hq hr)))
  · have h' : Preserves p q s r := fun a b => (h a b).trans or_comm
    exact .inr (oriented G h' (one_row h' hp hq hs (no_collapse G h' hp hq hs)))

theorem equiv_of_fibers (hp : Function.Surjective p) (hr : Function.Surjective r)
    (h : ∀ a b, p a = p b ↔ r a = r b) :
    ∃ e : A ≃ C, ∀ x, e (p x) = r x := by
  let f (a : A) := (hp a).choose
  have hf (a : A) : p (f a) = a := (hp a).choose_spec
  let g (a : A) := r (f a)
  have he (x : X) : g (p x) = r x := (h _ _).mp (hf _)
  have hi : Function.Injective g := fun a b hab =>
    (hf a).symm.trans (((h _ _).mpr hab).trans (hf b))
  have hs : Function.Surjective g := by
    intro y
    obtain ⟨x, rfl⟩ := hr y
    exact ⟨p x, he x⟩
  exact ⟨Equiv.ofBijective g ⟨hi,hs⟩, he⟩

end Palomar.Incidence
