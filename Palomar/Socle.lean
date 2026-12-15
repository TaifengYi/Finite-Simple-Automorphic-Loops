module

public import Palomar.Affine
public import Palomar.SoclePower

/-!
# The socle of the multiplication group of a counterexample

Primitivity makes every nontrivial normal subgroup transitive. Two commuting
transitive subgroups are regular, which is impossible by the affine and
biaffine results. Consequently there is a unique minimal normal subgroup.
It is nonabelian, transitive, and a direct power of a nonabelian simple group.
-/

@[expose] public section

namespace Palomar

open Subgroup Equiv Function

universe u

/-- A permutation normalizing a group normalizes the image of each of its
characteristic subgroups. -/
theorem normalizer_le_of_characteristic {G : Type u} [Group G] {H : Subgroup G}
    {N : Subgroup H} (hN : N.Characteristic) :
    normalizer H ≤ normalizer (N.map H.subtype : Set G) := by
  have stable {g : G} (hg : g ∈ normalizer H) (n : G) (hn : n ∈ N.map H.subtype) :
      g * n * g⁻¹ ∈ N.map H.subtype := by
    obtain ⟨a, ha, rfl⟩ := hn
    let f := H.normalizerMonoidHom ⟨g, hg⟩
    exact ⟨f a, (characteristic_iff_le_comap.mp hN f) ha, rfl⟩
  intro g hg n
  refine ⟨stable hg n, fun h => ?_⟩
  change n ∈ N.map H.subtype
  simpa only [inv_inv, ← mul_assoc, inv_mul_cancel_left, inv_mul_cancel, _root_.one_mul,
    inv_mul_cancel_right] using stable ((normalizer (H : Set G)).inv_mem (x := g) hg) _ h

namespace Loop

variable {Q : Type u} (L : Loop Q)

theorem nontrivial_mlt (hna : ¬L.Associative) : Nontrivial L.mlt := by
  by_contra h
  have : Subsingleton L.mlt := not_nontrivial_iff_subsingleton.mp h
  apply hna
  intro x y z
  have he : (⟨L.left (L.mul x y), L.left_mem _⟩ : L.mlt) =
      ⟨L.left x * L.left y, L.mlt.mul_mem (L.left_mem _) (L.left_mem _)⟩ :=
    Subsingleton.elim _ _
  exact congrArg (fun g : L.mlt => g.val z) he

/-- Even an external subgroup normalized by the multiplication group is
transitive as soon as it moves a point. -/
theorem transitive_of_normalized (hs : L.Simple) {N : Subgroup (Perm Q)}
    (hne : N ≠ ⊥) (hn : L.mlt ≤ normalizer N) (x y : Q) : ∃ n ∈ N, n x = y := by
  let r := fun a b => ∃ n ∈ N, n a = b
  have he : Equivalence r := by
    refine ⟨fun _ => ⟨1, N.one_mem, rfl⟩, ?_, ?_⟩
    · rintro a _ ⟨n, hn, rfl⟩
      exact ⟨n⁻¹, N.inv_mem hn, n.symm_apply_apply a⟩
    · rintro a _ _ ⟨n, hn, rfl⟩ ⟨m, hm, rfl⟩
      exact ⟨m * n, N.mul_mem hm hn, rfl⟩
  have hi : L.Invariant r := by
    rintro g hg a _ ⟨n, hmem, rfl⟩
    exact ⟨g * n * g⁻¹, ((hn hg) n).mp hmem, by simp⟩
  rcases hs r he hi with h | h
  · exfalso
    apply hne
    refine bot_unique fun n hn => Subgroup.mem_bot.mpr (Equiv.ext fun a => ?_)
    exact (h (x := a) (y := n a) ⟨n, hn, rfl⟩).symm
  · exact h x y

theorem normalizes_map {N : Subgroup L.mlt} (hn : N.Normal) :
    L.mlt ≤ normalizer (N.map L.mlt.subtype : Set (Perm Q)) := by
  apply (normal_subgroupOf_iff_le_normalizer (Subgroup.map_subtype_le N)).mp
  change ((N.map L.mlt.subtype).comap L.mlt.subtype).Normal
  rwa [comap_map_eq_self_of_injective L.mlt.subtype_injective]

/-- Each nontrivial normal subgroup has the whole point set as its orbit. -/
theorem transitive_of_normal (hs : L.Simple) {N : Subgroup L.mlt}
    (hn : N.Normal) (hne : N ≠ ⊥) (x y : Q) :
    ∃ n ∈ N.map L.mlt.subtype, n x = y :=
  L.transitive_of_normalized hs
    (fun h => hne ((map_eq_bot_iff_of_injective _ L.mlt.subtype_injective).mp h))
    (L.normalizes_map hn) x y

/-- A transitive group that commutes with a transitive group is regular. -/
theorem regular_of_commuting {A B : Subgroup (Perm Q)}
    (ht : ∀ q, ∃ a ∈ A, a L.e = q) (hu : ∀ q, ∃ b ∈ B, b L.e = q)
    (hc : ∀ a ∈ A, ∀ b ∈ B, Commute a b) :
    Bijective fun a : A => a.val L.e := by
  constructor
  · intro m n h
    apply Subtype.ext
    ext x
    obtain ⟨b, hb, rfl⟩ := hu x
    have comm (a : A) : a.val (b L.e) = b (a.val L.e) :=
      Equiv.congr_fun (hc a.val a.property b hb).eq L.e
    rw [comm, comm]
    exact congrArg b h
  · intro x
    obtain ⟨a, ha, h⟩ := ht x
    exact ⟨⟨a, ha⟩, h⟩

variable [Finite Q]

/-- Two nontrivial normal subgroups cannot commute in a counterexample.
This also forbids abelian nontrivial normal subgroups. -/
theorem associative_of_commuting_normal (ha : L.Automorphic) (hs : L.Simple)
    {N M : Subgroup L.mlt} (hn : N.Normal) (hne : N ≠ ⊥)
    (hm : M.Normal) (hme : M ≠ ⊥)
    (hc : ∀ a b, a ∈ N → b ∈ M → Commute a b) : L.Associative := by
  have hnorm := L.normalizes_map hn
  refine L.associative_of_regular_normal ha hs _ (Subgroup.map_subtype_le N)
    (fun g hg n h => ((hnorm hg) n).mp h)
    (L.regular_of_commuting (L.transitive_of_normal hs hn hne L.e)
      (L.transitive_of_normal hs hm hme L.e) ?_)
  rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
  exact (hc a b ha hb).map L.mlt.subtype

/-- A hypothetical counterexample has a unique minimal normal subgroup. -/
theorem exists_unique_minimal (ha : L.Automorphic) (hs : L.Simple) (hna : ¬L.Associative) :
    ∃! N : Subgroup L.mlt, MinimalNormal N := by
  have := L.nontrivial_mlt hna
  obtain ⟨N, hN⟩ := MinimalNormal.exists_minimal (G := L.mlt)
  refine ⟨N, hN, fun M hM => ?_⟩
  by_contra e
  exact hna (L.associative_of_commuting_normal ha hs hM.normal hM.ne_bot
    hN.normal hN.ne_bot (hM.commute hN e))

/-- Every nontrivial normal subgroup of the candidate is nonabelian. -/
theorem normal_nonabelian (ha : L.Automorphic) (hs : L.Simple) (hna : ¬L.Associative)
    {N : Subgroup L.mlt} (hn : N.Normal) (hne : N ≠ ⊥) : ¬ IsMulCommutative N := by
  intro hc
  exact hna (L.associative_of_commuting_normal ha hs hn hne hn hne
    (fun a b ha hb => congrArg Subtype.val (mul_comm' (⟨a, ha⟩ : N) ⟨b, hb⟩)))

/-- The minimal normal subgroup is contained in every nontrivial normal subgroup. -/
theorem minimal_le_normal (ha : L.Automorphic) (hs : L.Simple) (hna : ¬L.Associative)
    {N M : Subgroup L.mlt} (hN : MinimalNormal N) (hm : M.Normal) (hme : M ≠ ⊥) :
    N ≤ M := by
  have := hN.normal
  rcases hN.minimal (N ⊓ M) inferInstance inf_le_left with h | h
  · exact (hna (L.associative_of_commuting_normal ha hs hN.normal hN.ne_bot hm hme
      (commute_of_normal_of_disjoint _ _ hN.normal hm (disjoint_iff.mpr h)))).elim
  · exact inf_eq_left.mp h

/-- The centralizer in the *full* permutation group of a nontrivial normal
subgroup of the multiplication group is trivial. -/
theorem centralizer_eq_bot_of_normalized (ha : L.Automorphic) (hs : L.Simple)
    (hna : ¬L.Associative) {N : Subgroup (Perm Q)} (hN : N ≤ L.mlt)
    (hne : N ≠ ⊥) (hn : L.mlt ≤ normalizer N) :
    centralizer (N : Set (Perm Q)) = ⊥ := by
  by_contra h
  have hc := (normal_subgroupOf_iff_le_normalizer (centralizer_le_normalizer (N : Set (Perm Q)))).mp
    (normal_subgroupOf_centralizer_normalizer (N : Set (Perm Q)))
  exact hna (L.associative_of_regular_normal ha hs N hN
    (fun g hg n hmem => ((hn hg) n).mp hmem)
    (L.regular_of_commuting (L.transitive_of_normalized hs hne hn L.e)
      (L.transitive_of_normalized hs h (hn.trans hc) L.e)
      (fun a ha b hb => hb a ha)))

/-- Conjugation on this normal subgroup embeds its full permutation
normalizer in the automorphism group. -/
theorem injective_normalizer_action (ha : L.Automorphic) (hs : L.Simple)
    (hna : ¬L.Associative) {N : Subgroup (Perm Q)} (hN : N ≤ L.mlt)
    (hne : N ≠ ⊥) (hn : L.mlt ≤ normalizer N) :
    Injective N.normalizerMonoidHom := by
  rw [← MonoidHom.ker_eq_bot_iff, Subgroup.normalizerMonoidHom_ker,
    L.centralizer_eq_bot_of_normalized ha hs hna hN hne hn]
  exact Subgroup.bot_subgroupOf _

/-- The primitive-group reduction to a transitive direct power of simple groups.
Here `σ` is the actual action on loop points, and inversion normalizes its image. -/
theorem exists_socle_power (ha : L.Automorphic) (hs : L.Simple) (hna : ¬L.Associative) :
    ∃ (T : Type u) (_ : Group T) (_ : Finite T) (_ : IsSimpleGroup T)
      (ι : Type u) (_ : Finite ι) (σ : (ι → T) →* Perm Q),
      ¬ IsMulCommutative T ∧ Injective σ ∧ (∀ u, σ u ∈ L.mlt) ∧
      (∀ q, ∃ u, σ u L.e = q) ∧ L.mlt ≤ normalizer σ.range ∧
      L.inversion ha ∈ normalizer σ.range := by
  obtain ⟨N, hN, hu⟩ := L.exists_unique_minimal ha hs hna
  obtain ⟨T, gT, finT, simT, ι, finι, hT, ⟨e⟩⟩ := hN.direct_power
    (L.normal_nonabelian ha hs hna hN.normal hN.ne_bot)
  let σ := L.mlt.subtype.comp (N.subtype.comp e.toMonoidHom)
  have hrange : σ.range = N.map L.mlt.subtype := by
    have hs : e.toMonoidHom.range = ⊤ := MonoidHom.range_eq_top.mpr e.surjective
    unfold σ
    rw [MonoidHom.range_comp, MonoidHom.range_comp, hs,
      Subgroup.map_top, range_subtype]
  refine ⟨T, gT, finT, simT, ι, finι, σ, hT, ?_, ?_, ?_, ?_, ?_⟩
  · exact L.mlt.subtype_injective.comp (N.subtype_injective.comp e.injective)
  · exact fun u => (e u).val.property
  · intro q
    obtain ⟨n, hn, h⟩ := L.transitive_of_normal hs hN.normal hN.ne_bot L.e q
    rw [← hrange] at hn
    obtain ⟨v, rfl⟩ := hn
    exact ⟨v, h⟩
  · rw [hrange]
    exact L.normalizes_map hN.normal
  · rw [hrange]
    exact normalizer_le_of_characteristic (hN.characteristic hu) (L.inversion_normalizes ha)

end Loop
end Palomar
