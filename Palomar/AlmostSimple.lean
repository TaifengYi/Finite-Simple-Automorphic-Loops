module

public import Palomar.Diagonal
public import Palomar.Socle
public import Palomar.LocalAction

/-!
# Reduction to an almost simple group on an involution class

This proof does not need O'Nan–Scott. A nonidentity inversion identifies the
points with labels, and the direct power argument leaves one simple factor.
Noncommutativity is used only to ensure that the involution is outer.
-/

@[expose] public section

namespace Palomar.Loop

open Equiv Subgroup

universe u

variable {Q : Type u} (L : Loop Q) (ha : L.Automorphic)

theorem simple_normal [Finite Q] (hs : L.Simple) (hna : ¬ L.Associative)
    (hj : L.inversion ha ≠ 1) :
    ∃ T : Subgroup (Perm Q), IsSimpleGroup T ∧ ¬ IsMulCommutative T ∧
      T ≤ L.mlt ∧ (∀ x, ∃ g ∈ T, g L.e = x) ∧
      L.mlt ≤ normalizer T ∧ L.inversion ha ∈ normalizer T := by
  obtain ⟨K, _, _, _, I, _, σ, hn, hi, hm, ht, hg, hjg⟩ := L.exists_socle_power ha hs hna
  obtain ⟨hs', hn'⟩ :=
    (L.power_simple_or_associative ha hs hj hn σ hi hm ht hg hjg).resolve_right hna
  refine ⟨σ.range, hs', hn', ?_, ?_, hg, hjg⟩
  · rintro _ ⟨a, rfl⟩
    exact hm a
  · intro x
    obtain ⟨a, he⟩ := ht x
    exact ⟨σ a, ⟨a, rfl⟩, he⟩

variable {T : Subgroup (Perm Q)}

theorem mem_localGroup_bot {g : Perm Q} (hg : g ∈ L.mlt) :
    g ∈ L.localGroup ⊥ := by
  refine ⟨hg, Subgroup.mem_centralizer_iff.mpr ?_⟩
  intro s hs
  rw [Subgroup.mem_bot.mp hs, _root_.one_mul, _root_.mul_one]

theorem normalizer_inner (t : T) :
    T.normalizerMonoidHom ⟨t, T.le_normalizer t.2⟩ = MulAut.conj t := by
  ext x
  rfl

/-- Specialization of the local action to the trivial fixing group. -/
noncomputable def globalAction (hT : T ≤ L.mlt) (hN : L.mlt ≤ normalizer T)
    (hJ : L.inversion ha ∈ normalizer T) : LocalAction L ha ⊥ T where
  sub := bot_le
  fixes := by intro s hs; rw [Subgroup.mem_bot.mp hs, Perm.one_apply]
  U := normalizer T
  incl := fun _ h => hN h.1
  inv_mem := hJ
  φ := T.normalizerMonoidHom
  inner t := ⟨⟨t, L.mem_localGroup_bot (hT t.property)⟩, normalizer_inner t⟩

set_option maxHeartbeats 800000 in
theorem orbit_of_simple_normal [Finite Q] [IsSimpleGroup T] (hs : L.Simple)
    (hna : ¬ L.Associative) (hj : L.inversion ha ≠ 1) (hT : T ≤ L.mlt)
    (ht : ∀ x, ∃ g ∈ T, g L.e = x) (hN : L.mlt ≤ normalizer T)
    (hJ : L.inversion ha ∈ normalizer T) :
    let A := L.globalAction ha hT hN hJ
    A.j ≠ 1 ∧ L.OrbitData A.j A.d (fun _ => True) ∧
      (¬ L.Commutative → A.j ∉ (MulAut.conj : T →* MulAut T).range) := by
  let A := L.globalAction ha hT hN hJ
  have hi : Function.Injective A.φ := L.injective_normalizer_action ha hs hna hT
    ((T.nontrivial_iff_ne_bot).mp (inferInstance : Nontrivial T)) hN
  have hi' {a b : Perm Q} (ha' : a ∈ A.U) (hb' : b ∈ A.U) (he : A.act a = A.act b) :
      a = b := by
    rw [A.act_eq ha', A.act_eq hb'] at he
    exact congrArg Subtype.val (hi he)
  have all (x : Q) : x ∈ fixed (⊥ : Subgroup (Perm Q)) := by
    intro s hs
    rw [Subgroup.mem_bot.mp hs, Perm.one_apply]
  have hinner (k : T) : A.act k = MulAut.conj k :=
    (A.act_eq (A.incl (L.mem_localGroup_bot (hT k.2)))).trans (normalizer_inner k)
  have he (g : Perm Q) (hg : g ∈ L.mlt) (x : Q) :
      A.d (g x) = A.act g * A.d x * (A.act g)⁻¹ :=
    A.equivariant (L.mem_localGroup_bot hg) (all x)
  have he' (k : T) (x : Q) : A.d (k.val x) = MulAut.conj k * A.d x * (MulAut.conj k)⁻¹ := by
    rw [he _ (hT k.2), hinner]
  refine ⟨?_, ⟨ha, ?_, ?_, A.base, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro hj'
    apply hj
    apply hi' A.inv_mem A.U.one_mem
    rw [A.act_eq A.U.one_mem]
    exact hj'.trans (map_one A.φ).symm
  · intro x y hxy
    exact L.label_injective ha hs hj (hi' (A.label_mem (all x)) (A.label_mem (all y)) hxy)
  · change Set.range A.d = innerClass A.j
    ext b
    constructor
    · rintro ⟨x, rfl⟩
      obtain ⟨g, hg, rfl⟩ := ht x
      exact ⟨⟨g, hg⟩, by rw [he' ⟨g, hg⟩ L.e, A.base]⟩
    · rintro ⟨k, rfl⟩
      exact ⟨k.val L.e, by rw [he' k, A.base]⟩
  · intro x y hxy
    rw [← L.inv_eq_of_mul_eq hxy]
    exact A.inverse (all x)
  · exact fun x => ⟨A.act (L.left x), trivial, fun y => he _ (L.left_mem x) y⟩
  · exact fun x => ⟨A.act (L.right x), trivial, fun y => he _ (L.right_mem x) y⟩
  · exact fun k => ⟨k.val, affineMap_of_mem ha (hT k.2), he' k⟩
  · rintro hnc ⟨k, hk⟩
    have hk' := hi' (A.incl (L.mem_localGroup_bot (hT k.2))) A.inv_mem
      ((hinner k).trans hk)
    exact L.inversion_not_mem ha hnc (hk' ▸ hT k.2)

theorem almost_simple [Finite Q] (hs : L.Simple) (hna : ¬ L.Associative)
    (hj : L.inversion ha ≠ 1) :
    ∃ (T : Subgroup (Perm Q)) (j : MulAut T) (d : Q → MulAut T),
      IsSimpleGroup T ∧ ¬ IsMulCommutative T ∧ j ≠ 1 ∧
        L.OrbitData j d (fun _ => True) ∧
        (¬ L.Commutative → j ∉ (MulAut.conj : T →* MulAut T).range) := by
  obtain ⟨T, hTs, hn, hT, ht, hN, hJ⟩ := L.simple_normal ha hs hna hj
  obtain ⟨hj', hd, hout⟩ := L.orbit_of_simple_normal ha hs hna hj hT ht hN hJ
  exact ⟨T, _, _, hTs, hn, hj', hd, hout⟩

include ha in
/-- The almost simple reduction for noncommutative counterexamples, §2.4. -/
theorem outer_class [Finite Q] (hs : L.Simple) (hna : ¬ L.Associative)
    (hnc : ¬ L.Commutative) :
    ∃ (T : Subgroup (Perm Q)) (j : MulAut T) (d : Q → MulAut T),
      IsSimpleGroup T ∧ ¬ IsMulCommutative T ∧ j ≠ 1 ∧
        L.OrbitData j d (fun _ => True) ∧ j ∉ (MulAut.conj : T →* MulAut T).range := by
  obtain ⟨T, j, d, hsT, hn, hj, hd, hout⟩ :=
    L.almost_simple ha hs hna (L.inversion_ne_one ha hnc)
  exact ⟨T, j, d, hsT, hn, hj, hd, hout hnc⟩

end Palomar.Loop
