module

public import Mathlib.Data.SetLike.Fintype
public import Mathlib.GroupTheory.GroupAction.ConjAct
public import Mathlib.GroupTheory.NoncommPiCoprod
public import Mathlib.GroupTheory.Subgroup.Centralizer
public import Mathlib.GroupTheory.Subgroup.Simple

/-!
# Direct powers in a finite minimal normal subgroup

An elementary replacement for the part of the primitive group classification
needed here. A nonabelian minimal normal group is characteristically simple and
centreless. Inside it the distinct automorphic images of a minimal normal
subgroup commute pairwise and generate. This gives the direct product.
-/

@[expose] public section

namespace Palomar

open Subgroup Function

universe u

variable {G : Type u} [Group G]

/-- A minimal nontrivial normal subgroup of the ambient group. -/
structure MinimalNormal (N : Subgroup G) : Prop where
  normal : N.Normal
  ne_bot : N ≠ ⊥
  minimal : ∀ K : Subgroup G, K.Normal → K ≤ N → K = ⊥ ∨ K = N

namespace MinimalNormal

theorem exists_minimal [Finite G] [Nontrivial G] : ∃ N : Subgroup G, MinimalNormal N := by
  let S := {N : Subgroup G | N.Normal ∧ N ≠ ⊥}
  have hS : S.Nonempty := ⟨⊤, inferInstance, top_ne_bot⟩
  obtain ⟨N, hN⟩ := S.toFinite.exists_minimal hS
  refine ⟨N, hN.1.1, hN.1.2, fun K hK hk => ?_⟩
  exact or_iff_not_imp_left.mpr fun hn => hN.eq_of_le ⟨hK, hn⟩ hk

variable {N M : Subgroup G}

theorem disjoint (hN : MinimalNormal N) (hM : MinimalNormal M) (hne : N ≠ M) :
    Disjoint N M := by
  have := hN.normal
  have := hM.normal
  have hn : (N ⊓ M).Normal := inferInstance
  rw [disjoint_iff]
  by_contra h
  exact hne (((hN.minimal _ hn inf_le_left).resolve_left h).symm.trans
    ((hM.minimal _ hn inf_le_right).resolve_left h))

theorem commute (hN : MinimalNormal N) (hM : MinimalNormal M) (hne : N ≠ M)
    (x y : G) (hx : x ∈ N) (hy : y ∈ M) : Commute x y :=
  commute_of_normal_of_disjoint N M hN.normal hM.normal (hN.disjoint hM hne) x y hx hy

theorem map (hN : MinimalNormal N) (f : G ≃* G) : MinimalNormal (N.map f.toMonoidHom) := by
  refine ⟨hN.normal.map _ f.surjective, ?_, fun K hK hle => ?_⟩
  · exact fun he => hN.ne_bot ((map_eq_bot_iff_of_injective _ f.injective).mp he)
  have hsub := Subgroup.comap_mono (f := f.toMonoidHom) hle
  rw [comap_map_eq_self_of_injective f.injective] at hsub
  rcases hN.minimal _ (hK.comap _) hsub with h | h
  · left
    rw [← map_comap_eq_self_of_surjective (f := f.toMonoidHom) f.surjective K, h, Subgroup.map_bot]
  · right
    rw [← map_comap_eq_self_of_surjective (f := f.toMonoidHom) f.surjective K, h]

/-- A unique minimal normal subgroup is characteristic. -/
theorem characteristic (hN : MinimalNormal N)
    (hu : ∀ K : Subgroup G, MinimalNormal K → K = N) : N.Characteristic :=
  characteristic_iff_map_eq.mpr fun f => hu _ (hN.map f)

/-- A characteristic subgroup of a minimal normal group is trivial or everything. -/
theorem characteristic_simple (hN : MinimalNormal N)
    (K : Subgroup N) (hK : K.Characteristic) : K = ⊥ ∨ K = ⊤ := by
  have := hN.normal
  rcases hN.minimal (K.map N.subtype) inferInstance (map_subtype_le K) with h | h
  · exact Or.inl ((map_eq_bot_iff_of_injective _ N.subtype_injective).mp h)
  · right
    apply Subgroup.map_injective N.subtype_injective
    rw [h, Subgroup.map_top, range_subtype]

theorem center_bot (hN : MinimalNormal N) (hn : ¬ IsMulCommutative N) :
    center N = ⊥ :=
  (hN.characteristic_simple _ centerCharacteristic).resolve_right
    fun he => hn (center_eq_top_iff.mp he)

end MinimalNormal

namespace Socle

variable {ι : Type*} (A : ι → Subgroup G)
    (hc : Pairwise fun i j => ∀ x y, x ∈ A i → y ∈ A j → Commute x y)
    (ht : iSup A = ⊤)

include hc ht

/-- A factor centralizing itself centralizes the whole group. -/
theorem central_intersection (i : ι) :
    A i ⊓ centralizer (A i : Set G) ≤ center G := by
  intro x hx
  have h : ⊤ ≤ centralizer ({x} : Set G) := by
    rw [← ht]
    refine iSup_le fun j y hy => mem_centralizer_singleton_iff.mpr ?_
    by_cases e : j = i
    · subst j
      exact hx.2 y hy
    · exact hc e y x hy hx.1
  exact mem_center_iff.mpr fun y => (mem_centralizer_singleton_iff.mp (h (mem_top y))).eq

/-- In the centreless case the commuting factors are independent. -/
theorem independent (hz : center G = ⊥) : iSupIndep A := by
  intro i
  rw [disjoint_iff_inf_le]
  have h := central_intersection A hc ht i
  rw [hz] at h
  refine le_trans (inf_le_inf_left _ ?_) h
  exact iSup_le fun j => iSup_le fun hji => fun x hx y hy => (hc hji x y hx hy).symm.eq

/-- Normal subgroups of one factor are normalized by every factor. -/
theorem simple_factor (i : ι) (hi : MinimalNormal (A i)) : IsSimpleGroup (A i) := by
  refine Subgroup.isSimpleGroup_iff.mpr ⟨hi.ne_bot, ?_⟩
  intro K hK hn
  apply hi.minimal _ _ hK
  rw [← normalizer_eq_top_iff, eq_top_iff, ← ht]
  refine iSup_le fun j => ?_
  by_cases e : j = i
  · subst j
    exact (normal_subgroupOf_iff_le_normalizer hK).mp hn
  · apply le_trans _ (centralizer_le_normalizer _)
    exact fun x hx y hy => (hc e x y hx (hK hy)).symm.eq

theorem nonabelian_factor (hz : center G = ⊥) (i : ι) (hi : MinimalNormal (A i)) :
    ¬ IsMulCommutative (A i) := by
  intro ha
  have hle : A i ≤ centralizer (A i : Set G) := by
    intro x hx y hy
    exact congrArg Subtype.val (mul_comm' (⟨y, hy⟩ : A i) ⟨x, hx⟩)
  have h := central_intersection A hc ht i
  rw [hz, inf_eq_left.mpr hle] at h
  exact hi.ne_bot (bot_unique h)

theorem direct_product [Finite ι] (hz : center G = ⊥) :
    Nonempty (((i : ι) → A i) ≃* G) := by
  let := Fintype.ofFinite ι
  refine ⟨MulEquiv.ofBijective (noncommPiCoprod hc) ⟨?_, ?_⟩⟩
  · exact injective_noncommPiCoprod_of_iSupIndep (independent A hc ht hz)
  · rw [← MonoidHom.range_eq_top, noncommPiCoprod_range, ht]

end Socle

/-- A nonabelian minimal normal subgroup of a finite group is a direct power of
a finite nonabelian simple group. The index set is an automorphism orbit. -/
theorem MinimalNormal.direct_power [Finite G] {N : Subgroup G} (hN : MinimalNormal N)
    (hn : ¬ IsMulCommutative N) :
    ∃ (T : Type u) (_ : Group T) (_ : Finite T) (_ : IsSimpleGroup T)
      (ι : Type u) (_ : Finite ι), ¬ IsMulCommutative T ∧ Nonempty ((ι → T) ≃* N) := by
  have : Nontrivial N := (nontrivial_iff_ne_bot _).mpr hN.ne_bot
  obtain ⟨M, hM⟩ := MinimalNormal.exists_minimal (G := N)
  let B : (N ≃* N) → Subgroup N := fun f => M.map f.toMonoidHom
  let ι := ↥(Set.range B)
  let A : ι → Subgroup N := Subtype.val
  let i₀ : ι := ⟨B (MulEquiv.refl _), ⟨_, rfl⟩⟩
  have hi₀ : A i₀ = M := Subgroup.map_id M
  have hmin (i : ι) : MinimalNormal (A i) := by
    obtain ⟨f, hf⟩ := i.property
    change MinimalNormal i.val
    rw [← hf]
    exact hM.map f
  have hc : Pairwise fun i j => ∀ x y, x ∈ A i → y ∈ A j → Commute x y :=
    fun i j hne => (hmin i).commute (hmin j) (fun h => hne (Subtype.ext h))
  have hchar : (iSup A).Characteristic := by
    refine characteristic_iff_map_le.mpr fun f => ?_
    rw [Subgroup.map_iSup]
    apply iSup_le
    intro i
    obtain ⟨e, he⟩ := i.property
    change (Subtype.val i).map _ ≤ iSup A
    rw [← he]
    change (M.map e.toMonoidHom).map f.toMonoidHom ≤ iSup A
    rw [Subgroup.map_map]
    exact le_iSup A (⟨B (e.trans f), ⟨_, rfl⟩⟩ : ι)
  have ht : iSup A = ⊤ :=
    (hN.characteristic_simple _ hchar).resolve_left fun h =>
      (hmin i₀).ne_bot (bot_unique (h ▸ le_iSup A i₀))
  have hz := hN.center_bot hn
  have : IsSimpleGroup (A i₀) := Socle.simple_factor A hc ht i₀ (hmin i₀)
  refine ⟨A i₀, inferInstance, inferInstance, this, ι, inferInstance,
    Socle.nonabelian_factor A hc ht hz i₀ (hmin i₀), ?_⟩
  obtain ⟨e⟩ := Socle.direct_product A hc ht hz
  have eqv (i : ι) : Nonempty (A i₀ ≃* A i) := by
    obtain ⟨f, hf⟩ := i.property
    exact ⟨(MulEquiv.subgroupCongr hi₀).trans
      ((f.subgroupMap M).trans (MulEquiv.subgroupCongr hf))⟩
  exact ⟨(MulEquiv.piCongrRight (fun i => Classical.choice (eqv i))).trans e⟩

end Palomar
