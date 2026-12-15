module

public import Palomar.BlocksDesign
public import Palomar.OrbitSimple

/-!
# Equivariant blocks from a conjugacy class

When the centralizer of the inversion label stabilizes a subset of a
doubly transitive auxiliary action, transporting that subset to each
label gives the incidence structure needed for the overlap calculation.
-/

@[expose] public section

namespace Palomar.Loop.OrbitData

open Equiv MulAction
open scoped Pointwise

variable {Q K A : Type*} [Group K] {L : Loop Q} {j : MulAut K} {d : Q → MulAut K}
  {P : MulAut K → Prop}

/-- In the faithful simple action, the automorphism on the local group
itself has square one, since it is induced by inversion. -/
theorem induced_square [IsSimpleGroup K] (h : L.OrbitData j d P)
    (hn : ¬ IsMulCommutative K) (hj : j ≠ 1) : j * j = 1 := by
  ext k
  apply h.faithful hn hj
  have hc := h.conjugate_action (h.induces_inversion.mul h.induces_inversion) k
  rw [L.inversion_mul_self, inv_one, _root_.one_mul, _root_.mul_one] at hc
  exact hc.symm

/-- The loop conjugation model descends to every permutation
representation of the automorphism group. -/
theorem conjugates (h : L.OrbitData j d P) (ρ : MulAut K →* Perm A) :
    L.Conjugates (fun x => ρ (d x)) := by
  intro g hg
  obtain ⟨a, ha⟩ := h.has_lift hg
  exact ⟨ρ a, fun x => by simp only [ha x, map_mul, map_inv]⟩

theorem full_class (h : L.OrbitData j d P) (ρ : MulAut K →* Perm A) (k : K) :
    ∃ x, ρ (d x) = ρ (MulAut.conj k) * ρ j * (ρ (MulAut.conj k))⁻¹ := by
  have hx : MulAut.conj k * j * (MulAut.conj k)⁻¹ ∈ Set.range d := by
    rw [h.range_eq]
    exact ⟨k, rfl⟩
  obtain ⟨x, hx⟩ := hx
  exact ⟨x, by rw [hx, map_mul, map_mul, map_inv]⟩

/-- The inner-conjugacy label is realized for every group element. -/
theorem class_point (h : L.OrbitData j d P) (k : K) :
    ∃ x, d x = MulAut.conj k * j * (MulAut.conj k)⁻¹ := by
  change _ ∈ Set.range d
  rw [h.range_eq]
  exact ⟨k, rfl⟩

/-- Transport the entire orbit model along a group isomorphism, including
the restriction on which automorphisms can lift translations. -/
theorem changeGroup {K' : Type*} [Group K'] (h : L.OrbitData j d P) (e : K ≃* K') :
    L.OrbitData (MulAut.congr e j) (fun x => MulAut.congr e (d x))
      (fun a => P ((MulAut.congr e).symm a)) := by
  have he (k : K) : MulAut.congr e (MulAut.conj k) = MulAut.conj (e k) := by
    ext x
    simp [MulAut.congr_apply]
  refine ⟨h.automorphic, (MulAut.congr e).injective.comp h.injective, ?_,
    congrArg _ h.base, ?_, ?_, ?_, ?_⟩
  · ext a
    constructor
    · rintro ⟨x, rfl⟩
      obtain ⟨k, hk⟩ := h.label_transitive x
      exact ⟨e k, by simp only [← hk, map_mul, map_inv, he]⟩
    · rintro ⟨k, rfl⟩
      obtain ⟨y, rfl⟩ := e.surjective k
      obtain ⟨x, hx⟩ := h.class_point y
      exact ⟨x, by simp only [hx, map_mul, map_inv, he]⟩
  · intro x y hxy
    simp only [h.inverse x y hxy, map_mul, map_inv]
  · intro x
    obtain ⟨a, ha, hax⟩ := h.left x
    exact ⟨MulAut.congr e a, by rwa [MulEquiv.symm_apply_apply], fun y => by simp only [hax, map_mul, map_inv]⟩
  · intro x
    obtain ⟨a, ha, hax⟩ := h.right x
    exact ⟨MulAut.congr e a, by rwa [MulEquiv.symm_apply_apply], fun y => by simp only [hax, map_mul, map_inv]⟩
  · intro k
    obtain ⟨y, rfl⟩ := e.surjective k
    obtain ⟨g, hg, hgx⟩ := h.inner y
    exact ⟨g, hg, fun x => by simp only [hgx, map_mul, map_inv, he]⟩

variable [MulAction K A] [MulAction (MulAut K) A]

/-- The two actions are compatible when inner automorphisms act by the
corresponding elements of the underlying group. -/
def Compatible (K A : Type*) [Group K] [MulAction K A] [MulAction (MulAut K) A] : Prop :=
  ∀ (k : K) (a : A), MulAut.conj k • a = k • a

theorem Compatible.set (hc : Compatible K A) (k : K) (s : Set A) :
    MulAut.conj k • s = k • s := by
  change (fun x => MulAut.conj k • x) '' s = (fun x => k • x) '' s
  simp_rw [hc k]

theorem Compatible.transport (hc : Compatible K A) (a : MulAut K) (k : K) (s : Set A) :
    a • (k • s) = (a k) • (a • s) := by
  rw [← hc.set, ← hc.set, ← conjugate_inner, mul_smul, mul_smul, inv_smul_smul]

theorem Compatible.transport_point (hc : Compatible K A) (a : MulAut K) (k : K) (i : A) :
    a • (k • i) = (a k) • (a • i) := by
  rw [← hc k, ← hc (a k), ← conjugate_inner, mul_smul, mul_smul, inv_smul_smul]

private theorem same_conjugate {G : Type*} [Group G] {a b x : G}
    (h : a * x * a⁻¹ = b * x * b⁻¹) : Commute (b⁻¹ * a) x := by
  change b⁻¹ * a * x = x * (b⁻¹ * a)
  rw [mul_assoc, mul_inv_eq_iff_eq_mul.mp h]
  simp [mul_assoc]

omit [MulAction (MulAut K) A] in
/-- The subset need only be fixed by the inner centralizer to obtain
well-defined translated blocks on the class. -/
theorem transported (h : L.OrbitData j d P) (s : Set A)
    (hs : ∀ k : K, Commute (MulAut.conj k) j → k • s = s) :
    ∃ B : Q → Set A, ∀ x k, MulAut.conj k * j * (MulAut.conj k)⁻¹ = d x → B x = k • s := by
  choose k hk using h.label_transitive
  refine ⟨fun x => k x • s, fun x t ht => ?_⟩
  have he := same_conjugate ((hk x).trans ht.symm)
  have hm := hs (t⁻¹ * k x) (by rw [map_mul, map_inv]; exact he)
  simpa [mul_smul] using congrArg (fun S : Set A => t • S) hm

/-- With full centralizer invariance every lifted permutation transports
all the blocks, and the divisibility theorem applies. -/
theorem auxiliary_divisibility [Fintype K] [Fintype A] [IsMultiplyPretransitive K A 2]
    (h : L.OrbitData j d P) (hc : Compatible K A) (s : Set A)
    (hs : ∀ a : MulAut K, Commute a j → a • s = s)
    (hm : 0 < s.ncard) (hm' : s.ncard < Fintype.card A) :
    Fintype.card A - 1 ∣ s.ncard * (s.ncard - 1) := by
  obtain ⟨B, hB⟩ := h.transported s (fun k hk => (hc.set k s).symm.trans (hs _ hk))
  have hfull (k : K) : ∃ x, B x = k • s := by
    obtain ⟨x, hx⟩ := h.class_point k
    exact ⟨x, hB x k hx.symm⟩
  apply L.block_divisibility B _ s hm hm' hfull
  intro g hg
  obtain ⟨a, ha⟩ := h.has_lift hg
  refine ⟨toPerm a, fun x => ?_⟩
  obtain ⟨k, hk⟩ := h.label_transitive x
  obtain ⟨l, hl⟩ := h.label_transitive (g x)
  have he : a * MulAut.conj k * j * (a * MulAut.conj k)⁻¹ =
      MulAut.conj l * j * (MulAut.conj l)⁻¹ := by
    rw [hl, ha x, ← hk, mul_inv_rev]
    simp [mul_assoc]
  have hm := hs _ (same_conjugate he)
  rw [hB _ _ hl, hB _ _ hk, ← hc.set, ← hc.set]
  change MulAut.conj l • s = a • (MulAut.conj k • s)
  simpa [mul_smul] using (congrArg (fun S : Set A => MulAut.conj l • S) hm).symm

/-- The centralizer always preserves the fixed points of the inversion label. -/
theorem fixed_divisibility [Fintype K] [Fintype A] [IsMultiplyPretransitive K A 2]
    (h : L.OrbitData j d P) (hc : Compatible K A)
    (hm : 0 < (fixedBy A j).ncard) (hm' : (fixedBy A j).ncard < Fintype.card A) :
    Fintype.card A - 1 ∣ (fixedBy A j).ncard * ((fixedBy A j).ncard - 1) := by
  refine h.auxiliary_divisibility hc _ ?_ hm hm'
  intro a ha
  ext i
  obtain ⟨x, rfl⟩ := (toPerm a : Perm A).surjective i
  change a • x ∈ a • fixedBy A j ↔ a • x ∈ fixedBy A j
  rw [Set.smul_mem_smul_set_iff]
  change j • x = x ↔ j • (a • x) = a • x
  rw [← mul_smul, ← ha.eq, mul_smul]
  exact (MulAction.injective a).eq_iff.symm


/-- When only the unordered pair of complementary subsets is fixed by
the full centralizer, every lift either takes all blocks to their images
or takes all of them to their complementary images. The ambiguity cannot
depend on the loop point. -/
theorem transported_partition (h : L.OrbitData j d P) (hc : Compatible K A)
    (s : Set A) (hs : ∀ k : K, Commute (MulAut.conj k) j → k • s = s)
    (hp : ∀ a : MulAut K, Commute a j → a • s = s ∨ a • s = sᶜ) :
    ∃ B : Q → Set A, (∀ x, (B x).ncard = s.ncard) ∧
      (∀ k : K, ∃ x, B x = k • s) ∧
      (∀ g ∈ L.mlt, ∃ p : Perm A, (∀ x, B (g x) = p • B x) ∨
        (∀ x, B (g x) = (p • B x)ᶜ)) := by
  obtain ⟨B, hB⟩ := h.transported s hs
  refine ⟨B, ?_, ?_, ?_⟩
  · intro x
    obtain ⟨k, hk⟩ := h.label_transitive x
    rw [hB _ _ hk, Set.ncard_smul_set]
  · intro k
    obtain ⟨x, hx⟩ := h.class_point k
    exact ⟨x, hB x k hx.symm⟩
  · intro g hg
    obtain ⟨a, ha⟩ := h.has_lift hg
    refine ⟨toPerm a, ?_⟩
    obtain ⟨l, hl⟩ := h.label_transitive (g L.e)
    rw [ha, h.base] at hl
    have horient : a • s = l • s ∨ a • s = (l • s)ᶜ := by
      rw [← hc.set]
      rcases hp _ (same_conjugate hl.symm) with he | he
      · left
        simpa [mul_smul] using congrArg (fun S : Set A => MulAut.conj l • S) he
      · right
        simpa [mul_smul, Set.smul_set_compl] using
          congrArg (fun S : Set A => MulAut.conj l • S) he
    have ht (x : Q) (k : K) (hk : MulAut.conj k * j * (MulAut.conj k)⁻¹ = d x) :
        B (g x) = a k • (l • s) := by
      rw [← mul_smul]
      apply hB
      rw [map_mul, mul_inv_rev]
      calc
        _ = MulAut.conj (a k) * (MulAut.conj l * j * (MulAut.conj l)⁻¹) *
              (MulAut.conj (a k))⁻¹ := by simp [mul_assoc]
        _ = _ := by
          rw [hl, ha x, ← hk, ← conjugate_inner, mul_inv_rev, mul_inv_rev, _root_.inv_inv]
          simp [mul_assoc]
    rcases horient with he | he
    · left
      intro x
      obtain ⟨k, hk⟩ := h.label_transitive x
      change B (g x) = a • B x
      rw [ht x k hk, hB x k hk, hc.transport, he]
    · right
      intro x
      obtain ⟨k, hk⟩ := h.label_transitive x
      change B (g x) = (a • B x)ᶜ
      rw [ht x k hk, hB x k hk, hc.transport, he, Set.smul_set_compl, compl_compl]

end Palomar.Loop.OrbitData
