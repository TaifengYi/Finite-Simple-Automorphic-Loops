module

public import Palomar.BlocksProjectiveGeometry

/-!
# An opposite pair interchanged by an involution

For every nonidentity involution of the abstract projective special
linear group in dimension at least three, either every point goes to an
incident hyperplane, or it interchanges two opposite transvection flags.
This supplies a canonical rank-two linear block without choosing a
semilinear representative.
-/

@[expose] public section

open Module MulAction

namespace Palomar.Shear

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]

local notation "X" => Root F V
local notation "PS" => PSL F V
local notation "P" => Point F V
local notation "H" => Plane F V
local notation "W" => Vertex F V

def Opposite (x y : X) : Prop :=
  ¬ Incident x.point y.plane ∧ ¬ Incident y.point x.plane

theorem Opposite.symm {x y : X} (h : Opposite x y) : Opposite y x := ⟨h.2,h.1⟩

theorem Opposite.ne {x y : X} (h : Opposite x y) : x ≠ y :=
  fun e => h.1 (e ▸ y.incident)

variable [Finite F] [Module.Finite F V] [Nontrivial V] [h3 : Fact (3 ≤ finrank F V)]

def AlternatingPolarity (j : MulAut PS) : Prop :=
  ∀ i : P, ∃ b : H, j • (Sum.inl i : W) = Sum.inr b ∧ Incident i b

omit h3 in
theorem meet_plane_point (i : H) (j : P) :
    Meet (Sum.inr i : W) (Sum.inl j) ↔ Incident j i := by
  rw [← meet_point_plane]
  exact exists_congr (fun _ => and_comm)

variable {j : MulAut (PSL F V)}

theorem polarity (hj2 : j*j = 1) {e : P ≃ H}
    (he : ∀ i : P, j • (Sum.inl i : W) = Sum.inr (e i)) :
    (∀ i : P, j • (Sum.inr (e i) : W) = Sum.inl i) ∧
    (∀ i l : P, Incident i (e l) ↔ Incident l (e i)) := by
  have hi (i : P) : j • (Sum.inr (e i) : W) = Sum.inl i := by
    rw [← he i, ← mul_smul, hj2, one_smul]
  refine ⟨hi, fun i l => ?_⟩
  rw [← meet_point_plane, ← meet_smul j, he, hi, meet_plane_point]

private theorem collineation_opposite (hj : j ≠ 1) (hj2 : j*j = 1)
    {e : P ≃ P} {f : H ≃ H} (he : ∀ i : P, j • (Sum.inl i : W) = Sum.inl (e i))
    (hf : ∀ i : H, j • (Sum.inr i : W) = Sum.inr (f i)) :
    ∃ x : X, Opposite x (j • x) := by
  obtain ⟨a, ha⟩ := moves_point hj
  have hne : a ≠ e a := fun h => ha (by rw [he, h.symm])
  obtain ⟨b,hb,hb'⟩ := separate_points hne
  obtain ⟨x,hp,hq⟩ := Root.realizes hb
  have hp' := (through_smul j x (Sum.inl a)).mpr hp
  have hq' := (through_smul j x (Sum.inr b)).mpr hq
  rw [he] at hp'
  rw [hf] at hq'
  change (j • x).point = e a at hp'
  change (j • x).plane = f b at hq'
  have hfb : j • (Sum.inr (f b) : W) = Sum.inr b := by
    rw [← hf b, ← mul_smul, hj2, one_smul]
  refine ⟨x, ?_⟩
  unfold Opposite
  rw [hp, hp', hq, hq', ← meet_point_plane, ← meet_smul j, he, hfb, meet_point_plane]
  exact ⟨hb',hb'⟩

private theorem polarity_opposite (hj2 : j*j = 1)
    {e : P ≃ H} (he : ∀ i : P, j • (Sum.inl i : W) = Sum.inr (e i))
    (hne : ¬ AlternatingPolarity j) : ∃ x : X, Opposite x (j • x) := by
  obtain ⟨hi, hs⟩ := polarity hj2 he
  obtain ⟨a,b,ha,hb,hab⟩ := orthogonal_pair h3.out e hs (fun h => hne (fun i =>
    ⟨e i, he i, h i⟩))
  obtain ⟨x,hp,hq⟩ := Root.realizes hab
  have hq' := (through_smul j x (Sum.inl a)).mpr hp
  have hp' := (through_smul j x (Sum.inr (e b))).mpr hq
  rw [he] at hq'
  rw [hi] at hp'
  change (j • x).point = b at hp'
  change (j • x).plane = e a at hq'
  refine ⟨x, ?_⟩
  unfold Opposite
  rw [hp, hp', hq, hq']
  exact ⟨ha,hb⟩

theorem opposite_or_alternating (hj : j ≠ 1) (hj2 : j*j = 1) :
    AlternatingPolarity j ∨ ∃ x : X, Opposite x (j • x) := by
  by_cases h : AlternatingPolarity j
  · exact Or.inl h
  right
  rcases vertex_types j with ⟨e,f,he,hf⟩ | ⟨e,_,he,_⟩
  · exact collineation_opposite hj hj2 he hf
  · exact polarity_opposite hj2 he h

end Palomar.Shear
