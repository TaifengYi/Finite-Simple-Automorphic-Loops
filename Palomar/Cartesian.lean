module

public import Palomar.Basic
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# Cartesian products of loop actions

Sections 2.1 and 5 (Lemma 6). The argument works with arbitrary coordinate
alphabets of size at least three. In fact it only needs preservation of
Hamming distance at most one, without a description of the isometry group.

The key local argument uses a third letter on a line to rule out an exchange
of two directions. This replaces the expected-displacement calculation.
-/

@[expose] public section

namespace Palomar

open Equiv

variable {Q I : Type*} {A : I → Type*}

namespace Cartesian

variable (e : Q ≃ ∀ i, A i)

/-- Points differ in at most one coordinate. -/
def Near (x y : Q) : Prop :=
  ∀ i j, e x i ≠ e y i → e x j ≠ e y j → i = j

/-- A permutation preserves the coordinate partitions up to permutation. -/
def Permutes (g : Perm Q) : Prop :=
  ∃ σ : Perm I, ∀ i x y, e (g x) i = e (g y) i ↔ e x (σ i) = e y (σ i)

/-- Each individual coordinate partition is preserved. -/
def Coordinatewise (g : Perm Q) : Prop :=
  ∀ i x y, e (g x) i = e (g y) i ↔ e x i = e y i

variable {e} {x y : Q} {g f : Perm Q}

theorem Near.symm (h : Near e x y) : Near e y x :=
  fun i j hi hj => h i j (Ne.symm hi) (Ne.symm hj)

theorem Near.eq_of_ne (h : Near e x y) {i j : I}
    (hi : e x i ≠ e y i) (hij : i ≠ j) : e x j = e y j := by
  by_contra hj
  exact hij (h i j hi hj)

theorem near_of_line (j : I) (h : ∀ k, k ≠ j → e x k = e y k) : Near e x y := by
  intro i k hi hk
  have hij : i = j := by by_contra hne; exact hi (h i hne)
  have hkj : k = j := by by_contra hne; exact hk (h k hne)
  exact hij.trans hkj.symm

theorem Permutes.near (hg : Permutes e g) (h : Near e x y) : Near e (g x) (g y) := by
  obtain ⟨σ, hσ⟩ := hg
  intro i j hi hj
  exact σ.injective (h (σ i) (σ j) (mt (hσ i x y).mpr hi) (mt (hσ j x y).mpr hj))

theorem permutes_one (e : Q ≃ ∀ i, A i) : Permutes e 1 :=
  ⟨1, fun _ _ _ => Iff.rfl⟩

theorem Permutes.mul (hg : Permutes e g) (hf : Permutes e f) : Permutes e (g * f) := by
  obtain ⟨σ, hσ⟩ := hg
  obtain ⟨τ, hτ⟩ := hf
  exact ⟨τ * σ, fun i x y => (hσ i (f x) (f y)).trans (hτ (σ i) x y)⟩

theorem Permutes.inv (hg : Permutes e g) : Permutes e g⁻¹ := by
  obtain ⟨σ, hσ⟩ := hg
  refine ⟨σ⁻¹, fun i x y => ?_⟩
  let r : I → Prop := fun k => e (g⁻¹ x) k = e (g⁻¹ y) k
  have h := (hσ (σ⁻¹ i) (g⁻¹ x) (g⁻¹ y)).symm
  rw [show g (g⁻¹ x) = x from g.apply_symm_apply x, show g (g⁻¹ y) = y from g.apply_symm_apply y] at h
  change r (σ (σ⁻¹ i)) ↔ _ at h
  rw [show σ (σ⁻¹ i) = i from σ.apply_symm_apply i] at h
  exact h

theorem coordinatewise_one (e : Q ≃ ∀ i, A i) : Coordinatewise e 1 :=
  fun _ _ _ => Iff.rfl

theorem Coordinatewise.mul (hg : Coordinatewise e g) (hf : Coordinatewise e f) :
    Coordinatewise e (g * f) :=
  fun i x y => (hg i (f x) (f y)).trans (hf i x y)

theorem Coordinatewise.inv (hg : Coordinatewise e g) : Coordinatewise e g⁻¹ := by
  intro i x y
  simpa using (hg i (g⁻¹ x) (g⁻¹ y)).symm

/-- A letter distinct from two given letters, which may themselves coincide. -/
theorem third {B : Type*} (hsize : 2 < Nat.card B) (a b : B) :
    ∃ c : B, c ≠ a ∧ c ≠ b := by
  let : Finite B := Nat.finite_of_card_ne_zero (by omega)
  let := Fintype.ofFinite B
  rw [Nat.card_eq_fintype_card] at hsize
  obtain ⟨x, y, z, hxy, hxz, hyz⟩ := Fintype.two_lt_card_iff.mp hsize
  by_cases ha : x = a
  · by_cases hb : y = b
    · exact ⟨z, ha ▸ hxz.symm, hb ▸ hyz.symm⟩
    · exact ⟨y, ha ▸ hxy.symm, hb⟩
  by_cases hb : x = b
  · by_cases hc : y = a
    · exact ⟨z, hc ▸ hyz.symm, hb ▸ hxz.symm⟩
    · exact ⟨y, hc, hb ▸ hxy.symm⟩
  exact ⟨x, ha, hb⟩

/-- Traverse a product by changing one differing coordinate at a time. -/
theorem induction_on_lines [Finite I] (e : Q ≃ ∀ i, A i) (x y : Q)
    {P : Q → Prop} (hx : P x)
    (step : ∀ a b j, e x j ≠ e y j →
      (∀ k, k ≠ j → e a k = e b k) → P a → P b) : P y := by
  classical
  let := Fintype.ofFinite I
  let s := Finset.univ.filter (fun i => e x i ≠ e y i)
  let z : Finset I → Q := fun t => e.symm (fun i => if i ∈ t then e y i else e x i)
  have hz : z s = y := by
    apply e.injective
    funext i
    by_cases hi : e x i = e y i <;> simp [z, s, hi]
  suffices P (z s) by rwa [hz] at this
  refine Finset.induction_on' s ?_ ?_
  · simpa [z] using hx
  · intro j t hj _ _ ih
    apply step (z t) _ j (Finset.mem_filter.mp hj).2 _ ih
    intro k hk
    simp [z, hk]

/-- Change only the letter in coordinate `j`. If `f` moves `x` in another
coordinate `i`, the image still has the same new letter in coordinate `i`.
Indeed the only alternative is to map the new point back to `x`, which
would break adjacency with a third point on the same line. -/
private theorem move_on_line (hsize : ∀ i, Nontrivial (A i) → 2 < Nat.card (A i))
    (hmap : ∀ ⦃a b⦄, Near e a b → Near e (f a) (f b)) (hmove : ∀ a, Near e a (f a))
    {i j : I} (hij : i ≠ j) (hi : e x i ≠ e (f x) i)
    (hline : ∀ k, k ≠ j → e x k = e y k) : e (f x) i = e (f y) i := by
  classical
  have back : ∀ z, (∀ k, k ≠ j → e x k = e z k) →
      e (f x) i ≠ e (f z) i → f z = x := by
    intro z hz hbad
    have heq : ∀ k, i ≠ k → e x k = e (f z) k :=
      fun k hk => ((hmove x).eq_of_ne hi hk).trans
        ((hmap (near_of_line j hz)).eq_of_ne hbad hk)
    have hj : e z j ≠ e (f z) j := by
      intro h
      have hxz : x = z := by
        apply e.injective
        funext k
        by_cases hk : k = j
        · subst k; exact (heq _ hij).trans h.symm
        exact hz k hk
      exact hbad (congrArg (fun a => e (f a) i) hxz)
    apply e.injective
    funext k
    by_cases hk : i = k
    · subst k; exact (((hz _ hij).trans ((hmove z).eq_of_ne hj hij.symm))).symm
    exact (heq k hk).symm
  by_contra hbad
  have hy := back y hline hbad
  have hj : e x j ≠ e y j := by
    intro heq
    have hxy : x = y := by
      apply e.injective
      funext k
      by_cases hk : k = j
      · subst k; exact heq
      exact hline k hk
    exact hbad (congrArg (fun w => e (f w) i) hxy)
  obtain ⟨c, hcx, hcy⟩ := third (hsize j ⟨_, _, hj⟩) (e x j) (e y j)
  let z := e.symm (Function.update (e x) j c)
  have hzj : e z j = c := by simp [z]
  have hz : ∀ k, k ≠ j → e x k = e z k := by
    intro k hk
    simp [z, Function.update_of_ne hk]
  have hfi : e (f x) i = e (f z) i := by
    by_contra h
    have hzy := f.injective ((back z hz h).trans hy.symm)
    exact hcy (hzj.symm.trans (congrArg (fun a => e a j) hzy))
  have hnear : Near e x (f z) := by
    rw [← hy]
    exact hmap (near_of_line j (fun k hk => (hline k hk).symm.trans (hz k hk)))
  have hxi : e x i ≠ e (f z) i := hfi ▸ hi
  have hzi : e z i ≠ e (f z) i := (hz i hij) ▸ hxi
  exact hcx (hzj.symm.trans (((hmove z).eq_of_ne hzi hij).trans
    (hnear.eq_of_ne hxi hij).symm))

/-- A one-step displacement preserves equality of any one coordinate. -/
theorem preserve_of_near [Finite I] (hsize : ∀ i, Nontrivial (A i) → 2 < Nat.card (A i))
    (hmap : ∀ ⦃a b⦄, Near e a b → Near e (f a) (f b)) (hmove : ∀ a, Near e a (f a))
    {i : I} (hxy : e x i = e y i) : e (f x) i = e (f y) i := by
  have shifted : ∀ a b, e a i = e b i → e a i ≠ e (f a) i → e (f a) i = e (f b) i := by
    intro a b hab ha
    let P : Q → Prop := fun z => e z i ≠ e (f z) i ∧ e (f a) i = e (f z) i
    suffices P b from this.2
    refine induction_on_lines e a b (P := P) ⟨ha, rfl⟩ ?_
    intro u v j hj huv hu
    have hij : i ≠ j := by rintro rfl; exact hj hab
    have hf := move_on_line hsize hmap hmove hij hu.1 huv
    refine ⟨?_, hu.2.trans hf⟩
    rw [← huv _ hij, ← hf]
    exact hu.1
  by_cases hx : e x i = e (f x) i
  · by_cases hy : e y i = e (f y) i
    · exact hx.symm.trans (hxy.trans hy)
    exact (shifted y x hxy.symm hy).symm
  exact shifted x y hxy hx

/-- In a group preserving adjacency, a permutation moving every point at
distance at most one preserves all coordinate partitions. -/
theorem coordinatewise_of_near [Finite I] (hsize : ∀ i, Nontrivial (A i) → 2 < Nat.card (A i))
    (hmap : ∀ ⦃a b⦄, Near e a b → Near e (f a) (f b))
    (hinv : ∀ ⦃a b⦄, Near e a b → Near e (f⁻¹ a) (f⁻¹ b))
    (hmove : ∀ a, Near e a (f a)) : Coordinatewise e f := by
  have hmove' : ∀ a, Near e a (f⁻¹ a) := by
    intro a
    simpa using (hmove (f⁻¹ a)).symm
  intro i a b
  refine ⟨?_, preserve_of_near hsize hmap hmove⟩
  intro h
  simpa using preserve_of_near hsize hinv hmove' h

end Cartesian

namespace Loop

open Cartesian

variable (L : Loop Q) (e : Q ≃ ∀ i, A i)

theorem permutes_mlt (hl : ∀ x, Permutes e (L.left x)) (hr : ∀ x, Permutes e (L.right x)) :
    ∀ g ∈ L.mlt, Permutes e g :=
  fun _ hg => L.mlt_induction (P := Permutes e) hl hr (permutes_one e)
    (fun _ _ => Permutes.mul) (fun _ => Permutes.inv) hg

theorem invariant_near_of_cartesian (h : ∀ g ∈ L.mlt, Permutes e g) :
    L.Invariant (Near e) :=
  fun g hg _ _ => (h g hg).near

variable [Finite I]

/-- Along a path, consecutive translations differ by permutations moving
every point a distance of at most one. Start at the identity translation. -/
private theorem translations_coordinatewise (hsize : ∀ i, Nontrivial (A i) → 2 < Nat.card (A i))
    (h : L.Invariant (Near e)) (t : Q → Perm Q) (hmem : ∀ a, t a ∈ L.mlt)
    (ht : t L.e = 1)
    (hd : ∀ ⦃a b⦄, Near e a b → ∀ z, Near e z ((t b * (t a)⁻¹) z))
    (x : Q) : Coordinatewise e (t x) := by
  refine induction_on_lines e L.e x (P := fun y => Coordinatewise e (t y)) ?_ ?_
  · rw [ht]; exact coordinatewise_one e
  intro a b j _ hline ha
  have hδ := L.mlt.mul_mem (hmem b) (L.mlt.inv_mem (hmem a))
  have hstep := coordinatewise_of_near hsize (h _ hδ) (h _ (L.mlt.inv_mem hδ))
    (hd (near_of_line j hline))
  simpa using hstep.mul ha

/-- The coordinatewise action used both for simplicity and for projection
onto an active factor in the several-component descent. -/
theorem coordinatewise_of_invariant_near (hsize : ∀ i, Nontrivial (A i) → 2 < Nat.card (A i))
    (h : L.Invariant (Near e)) : ∀ g ∈ L.mlt, Coordinatewise e g := by
  intro g hg
  exact L.mlt_induction (P := Coordinatewise e)
    (L.translations_coordinatewise e hsize h L.left L.left_mem L.left_e
      (fun _ _ => L.displacement_left _ h))
    (L.translations_coordinatewise e hsize h L.right L.right_mem L.right_e
      (fun _ _ => L.displacement_right _ h))
    (coordinatewise_one e) (fun _ _ => Coordinatewise.mul) (fun _ => Coordinatewise.inv) hg

theorem coordInvariant (hsize : ∀ i, 2 < Nat.card (A i))
    (h : ∀ g ∈ L.mlt, Permutes e g) (i : I) :
    L.Invariant (fun x y => e x i = e y i) :=
  fun g hg x y => (L.coordinatewise_of_invariant_near e (fun i _ => hsize i)
    (L.invariant_near_of_cartesian e h) g hg i x y).mpr

/-- Hamming adjacency is already enough to rule out a simple loop. -/
theorem not_simple_of_invariant_near [Nontrivial I] (hsize : ∀ i, 2 < Nat.card (A i))
    (h : L.Invariant (Near e)) : ¬L.Simple := by
  classical
  intro hs
  obtain ⟨i, j, hij⟩ := exists_pair_ne I
  have hi : L.Invariant (fun x y => e x i = e y i) :=
    fun g hg x y => (L.coordinatewise_of_invariant_near e (fun i _ => hsize i) h g hg i x y).mpr
  rcases hs (fun x y => e x i = e y i) ⟨fun _ => rfl, Eq.symm, Eq.trans⟩ hi with heq | hall
  · obtain ⟨a, ha, _⟩ := third (hsize j) (e L.e j) (e L.e j)
    let y := e.symm (Function.update (e L.e) j a)
    have hy : y = L.e := heq (by simp [y, Function.update_of_ne hij])
    apply ha
    calc
      a = e y j := by simp [y]
      _ = e L.e j := by rw [hy]
  · obtain ⟨a, ha, _⟩ := third (hsize i) (e L.e i) (e L.e i)
    apply ha
    simpa using hall (e.symm (Function.update (e L.e) i a)) L.e

/-- Section 2.1. Cartesian actions, including product actions with
nonidentical alphabets, are incompatible with simplicity. -/
theorem not_simple_of_cartesian [Nontrivial I] (hsize : ∀ i, 2 < Nat.card (A i))
    (h : ∀ g ∈ L.mlt, Permutes e g) : ¬L.Simple :=
  L.not_simple_of_invariant_near e hsize (L.invariant_near_of_cartesian e h)

section Projection

omit [Finite I]

/-- The tuple with one prescribed letter and otherwise identity letters. -/
noncomputable def coordLift (i : I) (a : A i) : Q := by
  classical
  exact e.symm (Function.update (e L.e) i a)

@[simp] theorem coordLift_apply (i : I) (a : A i) :
    e (L.coordLift e i a) i = a := by
  classical
  simp [coordLift]

@[simp] theorem coordLift_e (i : I) : L.coordLift e i (e L.e i) = L.e := by
  classical
  simp [coordLift]

theorem coordLift_other {i j : I} (hji : j ≠ i) (a : A i) :
    e (L.coordLift e i a) j = e L.e j := by
  classical
  simp [coordLift, Function.update_of_ne hji]

include L in
theorem coord_surjective (i : I) : Function.Surjective (fun x => e x i) :=
  fun a => ⟨L.coordLift e i a, L.coordLift_apply e i a⟩

include L in
/-- If an active output is a bijective function of both its own input and
input `j`, independence of the letters forces the two positions to agree. -/
theorem coord_eq_of_same_partition {i j : I} [Nontrivial (A i)]
    (h : ∀ x y, e x i = e y i ↔ e x j = e y j) : i = j := by
  by_contra hij
  obtain ⟨a, ha⟩ := exists_ne (e L.e i)
  exact ha ((L.coordLift_apply e i a).symm.trans ((h _ _).mpr
    (L.coordLift_other e (Ne.symm hij) a)))

/-- The permutation induced by a coordinatewise permutation. -/
noncomputable def coordPerm (i : I) (g : Perm Q) (hg : Coordinatewise e g) :
    Perm (A i) where
  toFun a := e (g (L.coordLift e i a)) i
  invFun a := e (g⁻¹ (L.coordLift e i a)) i
  left_inv a := by
    have h := (hg.inv i _ _).mpr (L.coordLift_apply e i (e (g (L.coordLift e i a)) i))
    simpa using h
  right_inv a := by
    have h := (hg i _ _).mpr (L.coordLift_apply e i (e (g⁻¹ (L.coordLift e i a)) i))
    simpa using h

theorem coordPerm_apply (i : I) (g : Perm Q) (hg : Coordinatewise e g) (x : Q) :
    L.coordPerm e i g hg (e x i) = e (g x) i :=
  (hg i _ _).mpr (L.coordLift_apply e i _)

variable (hc : ∀ g ∈ L.mlt, Coordinatewise e g)

/-- The factor loop on one alphabet. Its operation uses a fixed choice of lifts. -/
noncomputable def coordinateLoop (i : I) : Loop (A i) where
  e := e L.e i
  mul a b := e (L.mul (L.coordLift e i a) (L.coordLift e i b)) i
  one_mul a := by simp
  mul_one a := by simp
  left_bijective a :=
    (L.coordPerm e i (L.left (L.coordLift e i a)) (hc _ (L.left_mem _))).bijective
  right_bijective a :=
    (L.coordPerm e i (L.right (L.coordLift e i a)) (hc _ (L.right_mem _))).bijective

@[simp] theorem coordinateLoop_e (i : I) :
    (L.coordinateLoop e hc i).e = e L.e i := rfl

/-- Projection is a surjective loop morphism. The same chart therefore exhibits
the original multiplication as the direct product of the coordinate laws. -/
theorem coord_mul (i : I) (x y : Q) :
    e (L.mul x y) i = (L.coordinateLoop e hc i).mul (e x i) (e y i) := by
  symm
  exact ((hc _ (L.left_mem (L.coordLift e i (e x i))) i _ _).mpr
    (L.coordLift_apply e i (e y i))).trans
    ((hc _ (L.right_mem y) i _ _).mpr (L.coordLift_apply e i (e x i)))

/-- Embedding a factor by keeping all other coordinates at the identity is
also a loop morphism. -/
theorem coordLift_mul (i : I) (a b : A i) :
    L.coordLift e i ((L.coordinateLoop e hc i).mul a b) =
      L.mul (L.coordLift e i a) (L.coordLift e i b) := by
  apply e.injective
  funext j
  rw [L.coord_mul e hc]
  by_cases h : j = i
  · subst j; simp
  rw [L.coordLift_other e h, L.coordLift_other e h, L.coordLift_other e h]
  exact ((L.coordinateLoop e hc j).one_mul _).symm

end Projection

end Loop
end Palomar
