module

public import Palomar.SimpleAction
public import Palomar.Inversion

/-!
# The orbit in the descent theorem is already simple

For a congruence with two distinct equivalent points, the corresponding
left translations agree modulo that congruence. Their quotient is a nontrivial
element of the kernel. Any nontrivial normal subgroup contains the transitive
copy of the inner group, so there is only one congruence class.
-/

@[expose] public section

namespace Palomar.Loop

open Equiv

variable {Q K : Type*} [Group K] {L : Loop Q} {j : MulAut K} {d : Q → MulAut K}
  {P : MulAut K → Prop}

/-- A subgroup of the multiplication group that acts trivially on a partition. -/
noncomputable def partitionKernel (L : Loop Q) (r : Q → Q → Prop)
    (hr : Equivalence r) : Subgroup (Perm Q) where
  carrier := {p | p ∈ L.mlt ∧ ∀ x, r (p x) x}
  one_mem' := ⟨L.mlt.one_mem, hr.refl⟩
  mul_mem' := by
    rintro p q ⟨hp, hpr⟩ ⟨hq, hqr⟩
    exact ⟨L.mlt.mul_mem hp hq, fun x => hr.trans (hpr _) (hqr x)⟩
  inv_mem' := by
    rintro p ⟨hp, hpr⟩
    refine ⟨L.mlt.inv_mem hp, fun x => ?_⟩
    simpa only [Perm.inv_def, Equiv.apply_symm_apply] using hr.symm (hpr (p⁻¹ x))

theorem partitionKernel_normal (L : Loop Q) (r : Q → Q → Prop) (hr : Equivalence r)
    (hi : L.Invariant r) (g : Perm Q) (hg : g ∈ L.mlt) :
    ∀ p ∈ L.partitionKernel r hr, g * p * g⁻¹ ∈ L.partitionKernel r hr := by
  rintro p ⟨hp, hpr⟩
  refine ⟨L.mlt.mul_mem (L.mlt.mul_mem hg hp) (L.mlt.inv_mem hg), fun x => ?_⟩
  simpa only [Perm.mul_apply, Perm.inv_def, Equiv.apply_symm_apply] using hi g hg (hpr (g⁻¹ x))

/-- It is enough that every nontrivial normal subgroup is transitive. -/
theorem simple_of_quasiprimitive (L : Loop Q)
    (h : ∀ N : Subgroup (Perm Q), N ≤ L.mlt →
      (∀ g ∈ L.mlt, ∀ p ∈ N, g * p * g⁻¹ ∈ N) →
      (∃ p ∈ N, p ≠ 1) → ∀ x, ∃ p ∈ N, p L.e = x) : L.Simple := by
  intro r hr hi
  by_cases hd : ∀ ⦃x y⦄, r x y → x = y
  · exact .inl hd
  right
  push Not at hd
  obtain ⟨x, y, hxy, hne⟩ := hd
  let N := L.partitionKernel r hr
  have nmem : L.left x * (L.left y)⁻¹ ∈ N :=
    ⟨L.mlt.mul_mem (L.left_mem x) (L.mlt.inv_mem (L.left_mem y)),
      fun z => hr.symm (L.displacement_left r hi (hr.symm hxy) z)⟩
  have nt : L.left x * (L.left y)⁻¹ ≠ 1 := by
    intro h'
    apply hne
    simpa using Equiv.congr_fun (mul_inv_eq_one.mp h') L.e
  have all (z) : r z L.e := by
    obtain ⟨p, hp, rfl⟩ := h N (fun _ h' => h'.1) (L.partitionKernel_normal r hr hi)
      ⟨_, nmem, nt⟩ z
    exact hp.2 L.e
  exact fun u v => hr.trans (all u) (hr.symm (all v))

/-- The copy of a simple group acting on a loop, with the induced inversion action.
Minimality in the last field refers to normal subgroups of the multiplication group. -/
structure SocleAction (L : Loop Q) (ha : L.Automorphic) (j : MulAut K)
    (ι : K →* Perm Q) : Prop where
  faithful : Function.Injective ι
  mem : ∀ k, ι k ∈ L.mlt
  transitive : ∀ x, ∃ k, ι k L.e = x
  normal : L.mlt ≤ Subgroup.normalizer ι.range
  inversion : ∀ k, L.inversion ha * ι k * (L.inversion ha)⁻¹ = ι (j k)
  minimal : ∀ N : Subgroup (Perm Q), N ≤ L.mlt →
    (∀ g ∈ L.mlt, ∀ p ∈ N, g * p * g⁻¹ ∈ N) → (∃ p ∈ N, p ≠ 1) → ∀ k, ι k ∈ N

namespace OrbitData

variable (h : L.OrbitData j d P)
include h

theorem has_lift {g : Perm Q} (hg : g ∈ L.mlt) : ∃ a, Induces d a g := by
  refine L.mlt_induction (P := fun g => ∃ a, Induces d a g) ?_ ?_ ?_ ?_ ?_ hg
  · intro x
    obtain ⟨a, _, h'⟩ := h.left x
    exact ⟨a, h'⟩
  · intro x
    obtain ⟨a, _, h'⟩ := h.right x
    exact ⟨a, h'⟩
  · exact ⟨_, Induces.one d⟩
  · rintro g p ⟨a, ha⟩ ⟨b, hb⟩
    exact ⟨_, ha.mul hb⟩
  · rintro g ⟨a, ha⟩
    exact ⟨_, ha.inv⟩

theorem induces_inversion : Induces d j (L.inversion h.automorphic) :=
  fun x => h.inverse _ _ (L.mul_inv x)

theorem label_transitive (x : Q) : ∃ k : K, MulAut.conj k * j * (MulAut.conj k)⁻¹ = d x := by
  have hx : d x ∈ Set.range d := ⟨x, rfl⟩
  rw [h.range_eq] at hx
  exact hx

theorem action_transitive (x : Q) :
    ∃ k : K, ∃ g : Perm Q, Induces d (MulAut.conj k) g ∧ g L.e = x := by
  obtain ⟨k, hk⟩ := h.label_transitive x
  obtain ⟨g, _, hg⟩ := h.inner k
  exact ⟨k, g, hg, h.injective (by rw [hg, h.base, hk])⟩

/-- The action on the identity orbit, before proving that it is faithful. -/
noncomputable def innerAction : K →* Perm Q where
  toFun k := (h.inner k).choose
  map_one' := by
    have hi : Induces d (MulAut.conj (1 : K)) (h.inner 1).choose := (h.inner 1).choose_spec.2
    apply hi.unique h.injective
    rw [map_one]
    exact Induces.one _
  map_mul' a b := by
    have hi (k) : Induces d (MulAut.conj k) (h.inner k).choose := (h.inner k).choose_spec.2
    apply (hi (a * b)).unique h.injective
    rw [map_mul]
    exact (hi a).mul (hi b)

theorem innerAction_induces (k : K) : Induces d (MulAut.conj k) (h.innerAction k) :=
  (h.inner k).choose_spec.2

theorem innerAction_transitive (x : Q) : ∃ k : K, h.innerAction k L.e = x := by
  obtain ⟨k, hk⟩ := h.label_transitive x
  exact ⟨k, h.injective (by rw [h.innerAction_induces k L.e, h.base, hk])⟩

theorem conjugate_action {a : MulAut K} {g : Perm Q} (ha : Induces d a g) (k : K) :
    g * h.innerAction k * g⁻¹ = h.innerAction (a k) := by
  have hi := ha.conj (h.innerAction_induces k)
  rw [conjugate_inner] at hi
  exact hi.unique h.injective (h.innerAction_induces _)

theorem innerAction_normal : L.mlt ≤ Subgroup.normalizer h.innerAction.range := by
  intro g hg
  obtain ⟨a, ha⟩ := h.has_lift hg
  rw [Subgroup.mem_normalizer_iff]
  intro p
  constructor
  · rintro ⟨k, rfl⟩
    exact ⟨_, (h.conjugate_action ha k).symm⟩
  · rintro ⟨k, hk⟩
    refine ⟨a⁻¹ k, ?_⟩
    rw [← h.conjugate_action ha.inv, hk]
    simp [mul_assoc]

variable [IsSimpleGroup K]

theorem nontrivial (hn : ¬ IsMulCommutative K) (hj : j ≠ 1) : Nontrivial Q := by
  obtain ⟨k, hk⟩ := inner_orbit_nontrivial hn hj
  refine ⟨h.innerAction k L.e, L.e, fun hx => hk ?_⟩
  have he := h.innerAction_induces k L.e
  rw [hx, h.base] at he
  exact he.symm

theorem faithful (hn : ¬ IsMulCommutative K) (hj : j ≠ 1) :
    Function.Injective h.innerAction := by
  rw [← MonoidHom.ker_eq_bot_iff]
  rcases Subgroup.Normal.eq_bot_or_eq_top h.innerAction.ker with hh | hh
  · exact hh
  · exfalso
    obtain ⟨k, hk⟩ := inner_orbit_nontrivial hn hj
    have hone : h.innerAction k = 1 :=
      MonoidHom.mem_ker.mp ((Subgroup.eq_top_iff' _).mp hh k)
    have he := h.innerAction_induces k L.e
    rw [hone, Perm.one_apply, h.base] at he
    exact hk he.symm

theorem contains_action (hn : ¬ IsMulCommutative K) (N : Subgroup (Perm Q))
    (hmem : N ≤ L.mlt) (hne : ∃ p ∈ N, p ≠ 1)
    (hnorm : ∀ k, ∀ p ∈ N, h.innerAction k * p * (h.innerAction k)⁻¹ ∈ N) :
    ∀ k, h.innerAction k ∈ N := by
  have hne' : ∃ a ∈ lifts d N, a ≠ 1 := by
    obtain ⟨p, hp, hp'⟩ := hne
    obtain ⟨a, ha⟩ := h.has_lift (hmem hp)
    exact ⟨a, ⟨p, hp, ha⟩, ha.ne_one h.injective hp'⟩
  intro k
  obtain ⟨g, hg, hga⟩ := contains_inner hn _ hne'
    (fun k => lifts_closed N (h.innerAction_induces k) (hnorm k)) k
  rwa [(h.innerAction_induces k).unique h.injective hga]

theorem innerAction_mem (hn : ¬ IsMulCommutative K) (hj : j ≠ 1) :
    ∀ k, h.innerAction k ∈ L.mlt := by
  apply h.contains_action hn L.mlt le_rfl
  · obtain ⟨x, y, hxy⟩ := (h.nontrivial hn hj).exists_pair_ne
    obtain ⟨g, hg, he⟩ := L.transitive x y
    exact ⟨g, hg, fun hg' => hxy (by simpa [hg'] using he)⟩
  · intro k p hp
    exact AffineMap.conj_mem (h.inner k).choose_spec.1 hp

theorem socleAction (hn : ¬ IsMulCommutative K) (hj : j ≠ 1) :
    L.SocleAction h.automorphic j h.innerAction where
  faithful := h.faithful hn hj
  mem := h.innerAction_mem hn hj
  transitive := h.innerAction_transitive
  normal := h.innerAction_normal
  inversion := h.conjugate_action h.induces_inversion
  minimal := fun N hmem hnorm hne =>
    h.contains_action hn N hmem hne (fun k => hnorm _ (h.innerAction_mem hn hj k))

end OrbitData

theorem translation_closure_normal (ha : L.Automorphic) (t : Q → Perm Q)
    (he : ∀ x, t x L.e = x) (hm : ∀ x, t x ∈ L.mlt)
    (hc : ∀ a, L.IsAut a → ∀ x, a * t x * a⁻¹ = t (a x)) :
    ∀ g ∈ L.mlt, ∀ p ∈ Subgroup.closure (Set.range t),
      g * p * g⁻¹ ∈ Subgroup.closure (Set.range t) := by
  let N := Subgroup.closure (Set.range t)
  intro g hg p hp
  let u := t (g L.e)
  let a := u⁻¹ * g
  have ha' : L.IsAut a := ha _ (L.mlt.mul_mem (L.mlt.inv_mem (hm _)) hg)
    (by rw [Perm.mul_apply, Perm.inv_eq_iff_eq, he])
  have hle : N ≤ N.comap (MulAut.conj a) := by
    apply (Subgroup.closure_le _).mpr
    rintro _ ⟨x, rfl⟩
    change a * t x * a⁻¹ ∈ N
    rw [hc a ha']
    exact Subgroup.subset_closure ⟨_, rfl⟩
  have hu : u ∈ N := Subgroup.subset_closure ⟨_, rfl⟩
  have hga : g = u * a := (mul_inv_cancel_left _ _).symm
  rw [hga, mul_inv_rev, mul_assoc, mul_assoc, ← mul_assoc a, ← mul_assoc (a * p)]
  exact N.mul_mem hu (N.mul_mem (hle hp) (N.inv_mem hu))

namespace SocleAction

variable {ι : K →* Perm Q} {ha : L.Automorphic} (h : L.SocleAction ha j ι)

include h

theorem simple : L.Simple := by
  apply L.simple_of_quasiprimitive
  intro N hN hn hne x
  obtain ⟨k, hk⟩ := h.transitive x
  exact ⟨ι k, h.minimal N hN hn hne k, hk⟩

theorem in_translation_closure (t : Q → Perm Q)
    (he : ∀ x, t x L.e = x) (hm : ∀ x, t x ∈ L.mlt)
    (hc : ∀ a, L.IsAut a → ∀ x, a * t x * a⁻¹ = t (a x)) (k : K) :
    ι k ∈ Subgroup.closure (Set.range t) := by
  by_cases hx : ∀ x, x = L.e
  · rw [show ι k = 1 from Perm.ext fun x => (hx _).trans (hx x).symm]
    exact Subgroup.one_mem _
  push Not at hx
  obtain ⟨x, hx⟩ := hx
  refine h.minimal _ ((Subgroup.closure_le _).mpr ?_)
    (translation_closure_normal ha t he hm hc)
    ⟨t x, Subgroup.subset_closure ⟨x, rfl⟩, fun ht => hx ?_⟩ k
  · rintro _ ⟨y, rfl⟩
    exact hm _
  · rw [← he x, ht, Perm.one_apply]

theorem in_left_closure (k : K) : ι k ∈ Subgroup.closure (Set.range L.left) :=
  h.in_translation_closure L.left L.mul_one L.left_mem (fun _ ha' => ha'.conj_left) k

theorem in_right_closure (k : K) : ι k ∈ Subgroup.closure (Set.range L.right) :=
  h.in_translation_closure L.right L.one_mul L.right_mem (fun _ ha' => ha'.conj_right) k

/-- Associativity would make the two translation groups commute. The same
nonabelian subgroup is contained in both groups. -/
theorem nonassociative (hn : ¬ IsMulCommutative K) : ¬ L.Associative := by
  intro hassoc
  have hle : Subgroup.closure (Set.range L.left) ≤
      Subgroup.centralizer (Subgroup.closure (Set.range L.right) : Set (Perm Q)) := by
    rw [Subgroup.centralizer_closure, Subgroup.closure_le]
    rintro _ ⟨x, rfl⟩
    apply Subgroup.mem_centralizer_iff.mpr
    rintro _ ⟨y, rfl⟩
    exact Perm.ext fun z => hassoc x z y
  apply hn
  rw [isMulCommutative_iff]
  intro x y
  apply h.faithful
  rw [map_mul, map_mul]
  exact Subgroup.mem_centralizer_iff.mp (hle (h.in_left_closure y)) _ (h.in_right_closure x)

end SocleAction

/-- The group-theoretic second half of Theorem 5. No maximal quotient or
finite loop theory is needed at this stage. -/
theorem OrbitData.simple_nonassociative [IsSimpleGroup K] (h : L.OrbitData j d P)
    (hn : ¬ IsMulCommutative K) (hj : j ≠ 1) :
    L.Simple ∧ ¬ L.Associative := by
  have hs := h.socleAction hn hj
  exact ⟨hs.simple, hs.nonassociative hn⟩

end Palomar.Loop
