module

public import Palomar.BlocksFlags
public import Palomar.BlocksOrbit

/-!
# Action of all automorphisms on points and hyperplanes

An automorphism either preserves the two types throughout, or exchanges
them throughout. This consequence of the transvection calculation does
not assume a description of the automorphism group.
-/

@[expose] public section

open Module MulAction Projectivization

namespace Palomar.Shear

abbrev Vertex (F V : Type*) [Field F] [AddCommGroup V] [Module F V] :=
  Point F V ⊕ Plane F V

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V] [Finite F]
  [Module.Finite F V] [Nontrivial V]

local notation "X" => Root F V
local notation "PS" => PSL F V
local notation "P" => Point F V
local notation "H" => Plane F V
local notation "W" => Vertex F V

namespace Root

instance action : MulAction (MulAut PS) X where
  smul a x := ⟨a x.val, x.property.1.aut a,
    fun he => x.property.2 (a.injective (he.trans (map_one _).symm))⟩
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

theorem smul_val (a : MulAut PS) (x : X) : (a • x).val = a x.val := rfl

theorem preserves (a : MulAut PS) :
    Incidence.Preserves (point (F := F) (V := V)) plane
      (fun x => (a • x).point) (fun x => (a • x).plane) := by
  intro x y
  rw [← adjacent, ← adjacent]
  simp only [smul_val, ← map_mul]
  constructor
  · rintro ⟨hc, ht⟩
    exact ⟨hc.map a, ht.aut a⟩
  · rintro ⟨hc, ht⟩
    exact ⟨Commute.of_map a.injective hc, by simpa using ht.aut a.symm⟩

theorem coordinate_maps (hn : 3 ≤ finrank F V) (a : MulAut PS) :
    (∃ (e : P ≃ P) (f : H ≃ H), ∀ x : X,
      (a • x).point = e x.point ∧ (a • x).plane = f x.plane) ∨
    (∃ (e : P ≃ H) (f : H ≃ P), ∀ x : X,
      (a • x).plane = e x.point ∧ (a • x).point = f x.plane) := by
  have hp := point_surj hn
  have hq := plane_surj hn
  have : Nonempty X := by
    obtain ⟨u, hu⟩ := exists_ne (0 : V)
    exact ⟨(hp (Projectivization.mk F u hu)).choose⟩
  have hp' := hp.comp (MulAction.surjective a (β := X))
  have hq' := hq.comp (MulAction.surjective a (β := X))
  rcases Incidence.recover (geometry hn) (preserves a) with ⟨h, h'⟩ | ⟨h,h'⟩
  · obtain ⟨e, he⟩ := Incidence.equiv_of_fibers hp hp' h
    obtain ⟨f, hf⟩ := Incidence.equiv_of_fibers hq hq' h'
    exact Or.inl ⟨e,f,fun x => ⟨(he x).symm, (hf x).symm⟩⟩
  · obtain ⟨e, he⟩ := Incidence.equiv_of_fibers hp hq' h
    obtain ⟨f, hf⟩ := Incidence.equiv_of_fibers hq hp' h'
    exact Or.inr ⟨e,f,fun x => ⟨(he x).symm, (hf x).symm⟩⟩

omit [Finite F] [Module.Finite F V] [Nontrivial V] in
def through (x : X) : W → Prop
  | .inl i => x.point = i
  | .inr i => x.plane = i

theorem through_ext (hn : 3 ≤ finrank F V) {i j : W}
    (h : ∀ x : X, x.through i ↔ x.through j) : i = j := by
  cases i with
  | inl i =>
    obtain ⟨x, rfl⟩ := point_surj hn i
    cases j with
    | inl j => exact congrArg Sum.inl ((h x).mp rfl)
    | inr j =>
      obtain ⟨y, hp, hq⟩ := (geometry hn).row x
      exact False.elim (hq (Eq.trans ((h y).mp hp) (Eq.symm ((h x).mp rfl))))
  | inr i =>
    obtain ⟨x, rfl⟩ := plane_surj hn i
    cases j with
    | inl j =>
      obtain ⟨y, hq, hp⟩ := (geometry hn).col x
      exact False.elim (hp (Eq.trans ((h y).mp hq) (Eq.symm ((h x).mp rfl))))
    | inr j => exact congrArg Sum.inr ((h x).mp rfl)

theorem image_exists (hn : 3 ≤ finrank F V) (a : MulAut PS) (i : W) :
    ∃ j : W, ∀ x : X, x.through i ↔ (a • x).through j := by
  rcases coordinate_maps hn a with ⟨e,f,he⟩ | ⟨e,f,he⟩
  · cases i with
    | inl i => exact ⟨.inl (e i), fun x => by simp only [through, (he x).1, e.injective.eq_iff]⟩
    | inr i => exact ⟨.inr (f i), fun x => by simp only [through, (he x).2, f.injective.eq_iff]⟩
  · cases i with
    | inl i => exact ⟨.inr (e i), fun x => by simp only [through, (he x).1, e.injective.eq_iff]⟩
    | inr i => exact ⟨.inl (f i), fun x => by simp only [through, (he x).2, f.injective.eq_iff]⟩

end Root

variable [h3 : Fact (3 ≤ finrank F V)]

noncomputable scoped instance vertexAction : MulAction (MulAut (PSL F V)) (Vertex F V) where
  smul a i := (Root.image_exists h3.out a i).choose
  one_smul i := Root.through_ext h3.out (fun x =>
    ((Root.image_exists h3.out 1 i).choose_spec x).symm)
  mul_smul a b i := by
    apply Root.through_ext h3.out
    intro y
    obtain ⟨x,rfl⟩ := (MulAction.surjective (a*b) (β := X)) y
    exact ((Root.image_exists h3.out (a*b) i).choose_spec x).symm.trans
      (((Root.image_exists h3.out b i).choose_spec x).trans
        ((Root.image_exists h3.out a _).choose_spec (b • x)))

noncomputable scoped instance innerVertexAction : MulAction (PSL F V) (Vertex F V) :=
  MulAction.compHom _ MulAut.conj

theorem compatible : Loop.OrbitData.Compatible PS W := fun _ _ => rfl

theorem through_smul (a : MulAut PS) (x : X) (i : W) :
    (a • x).through (a • i) ↔ x.through i :=
  ((Root.image_exists h3.out a i).choose_spec x).symm

theorem image_eq {a : MulAut PS} {i j : W}
    (h : ∀ x : X, x.through i ↔ (a • x).through j) : a • i = j := by
  apply Root.through_ext h3.out
  intro y
  obtain ⟨x,rfl⟩ := (MulAction.surjective a (β := X)) y
  exact (through_smul a x i).trans (h x)

theorem vertex_types (a : MulAut PS) :
    (∃ (e : P ≃ P) (f : H ≃ H),
      (∀ i : P, a • (Sum.inl i : W) = Sum.inl (e i)) ∧
      (∀ i : H, a • (Sum.inr i : W) = Sum.inr (f i))) ∨
    (∃ (e : P ≃ H) (f : H ≃ P),
      (∀ i : P, a • (Sum.inl i : W) = Sum.inr (e i)) ∧
      (∀ i : H, a • (Sum.inr i : W) = Sum.inl (f i))) := by
  rcases Root.coordinate_maps h3.out a with ⟨e,f,he⟩ | ⟨e,f,he⟩
  · left
    refine ⟨e,f,fun i => image_eq fun x => ?_, fun i => image_eq fun x => ?_⟩
    · simp only [Root.through, (he x).1, e.injective.eq_iff]
    · simp only [Root.through, (he x).2, f.injective.eq_iff]
  · right
    refine ⟨e,f,fun i => image_eq fun x => ?_, fun i => image_eq fun x => ?_⟩
    · simp only [Root.through, (he x).1, e.injective.eq_iff]
    · simp only [Root.through, (he x).2, f.injective.eq_iff]

def Meet (i j : W) : Prop := ∃ x : X, x.through i ∧ x.through j

theorem meet_smul (a : MulAut PS) (i j : W) : Meet (a • i) (a • j) ↔ Meet i j := by
  constructor
  · rintro ⟨y, hi, hj⟩
    obtain ⟨x, rfl⟩ := (MulAction.surjective a (β := X)) y
    exact ⟨x, (through_smul a x i).mp hi, (through_smul a x j).mp hj⟩
  · rintro ⟨x, hi, hj⟩
    exact ⟨a • x, (through_smul a x i).mpr hi, (through_smul a x j).mpr hj⟩

omit h3 in
theorem meet_point_plane (i : P) (j : H) :
    Meet (Sum.inl i : W) (Sum.inr j) ↔ Incident i j := by
  constructor
  · rintro ⟨x, hi, hj⟩
    change x.point = i at hi
    change x.plane = j at hj
    rw [← hi, ← hj]
    exact x.incident
  · intro h
    obtain ⟨x,hp,hq⟩ := Root.realizes h
    exact ⟨x,hp,hq⟩

end Palomar.Shear
