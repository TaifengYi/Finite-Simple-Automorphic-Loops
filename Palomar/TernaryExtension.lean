module

public import Palomar.Ternary

/-!
# Extending the operation from a spanning subset

An endomorphism depending on two arguments from a spanning subset is given
in two ways. Holding the first and second arguments fixed exhibits additivity
in the third. Holding the first and third fixed exhibits additivity in the
second. Symmetry of the outer arguments supplies the remaining extension.
-/

@[expose] public section

namespace Palomar.Ternary

variable {V : Type*} [AddCommGroup V] {M : Set V}
theorem end_add (f g : AddMonoid.End V) (x : V) : (f + g) x = f x + g x := rfl

theorem span_induct (two : ∀ x : V, x + x = 0) (span : AddSubgroup.closure M = ⊤)
    {P : V → Prop} (mem : ∀ x ∈ M, P x) (zero : P 0)
    (add : ∀ x y, P x → P y → P (x + y)) (z : V) : P z := by
  have hz : z ∈ AddSubgroup.closure M := by rw [span]; exact AddSubgroup.mem_top _
  exact AddSubgroup.closure_induction (p := fun x _ => P x) mem zero
    (fun x y _ _ => add x y) (fun x _ h => by rwa [neg_eq_of_add_eq_zero_left (two x)]) hz

theorem span_ext {W : Type*} [AddCommGroup W] (span : AddSubgroup.closure M = ⊤)
    (f g : V → W) (hf : ∀ x y, f (x + y) = f x + f y)
    (hg : ∀ x y, g (x + y) = g x + g y) (he : ∀ x ∈ M, f x = g x)
    (x : V) : f x = g x := by
  let F := AddMonoidHom.mk' f hf
  let G := AddMonoidHom.mk' g hg
  have hx : x ∈ AddSubgroup.closure M := by rw [span]; exact AddSubgroup.mem_top _
  exact AddSubgroup.closure_induction (p := fun z _ => F z = G z) he
    (by simp) (fun a b _ _ ha hb => by rw [map_add, map_add, ha, hb])
    (fun a _ ha => by rw [map_neg, map_neg, ha]) hx

theorem end_ext (span : AddSubgroup.closure M = ⊤)
    {f g : AddMonoid.End V} (he : ∀ x ∈ M, f x = g x) : f = g :=
  AddMonoid.End.ext _ (span_ext span f g (map_add _) (map_add _) he)

structure Trilinear (D : V → V → AddMonoid.End V) : Prop where
  add_left : ∀ x y z, D (x + y) z = D x z + D y z
  add_right : ∀ x y z, D x (y + z) = D x y + D x z

theorem exists_trilinear (two : ∀ x : V, x + x = 0) (span : AddSubgroup.closure M = ⊤)
    (F G : V → V → AddMonoid.End V)
    (h : ∀ a ∈ M, ∀ b ∈ M, ∀ x ∈ M, F a b x = G a x b)
    (hg : ∀ a x, G a x = G x a) :
    ∃ D : V → V → AddMonoid.End V, Trilinear D ∧
      (∀ a ∈ M, ∀ b ∈ M, D a b = F a b) ∧
      (∀ a ∈ M, ∀ x ∈ M, ∀ b, D a b x = G a x b) := by
  have hk (a b : V) : ∃ f : AddMonoid.End V, a ∈ M → ∀ x ∈ M, f x = G a x b := by
    induction b using span_induct two span with
    | mem b hb => exact ⟨F a b, fun ha => h a ha b hb⟩
    | zero => exact ⟨0, fun ha x hx => (map_zero (G a x)).symm⟩
    | add b c hb hc =>
      obtain ⟨f, hf⟩ := hb
      obtain ⟨g, hg'⟩ := hc
      exact ⟨f + g, fun ha x hx => by
        rw [end_add, hf ha x hx, hg' ha x hx, map_add]⟩
  choose K hK using hk
  have hd (a b : V) : ∃ f : AddMonoid.End V, ∀ x ∈ M, f x = K x b a := by
    induction a using span_induct two span with
    | mem a ha =>
      exact ⟨K a b, fun x hx => by rw [hK a b ha x hx, hK x b hx a ha, hg a x]⟩
    | zero => exact ⟨0, fun x hx => (map_zero (K x b)).symm⟩
    | add a c ha hc =>
      obtain ⟨f, hf⟩ := ha
      obtain ⟨g, hg'⟩ := hc
      exact ⟨f + g, fun x hx => by
        rw [end_add, hf x hx, hg' x hx, map_add]⟩
  choose D hD using hd
  have hDG (a) (ha : a ∈ M) (x) (hx : x ∈ M) (b) : D a b x = G a x b := by
    rw [hD a b x hx, hK x b hx a ha, hg x a]
  have hl (x y z : V) : D (x + y) z = D x z + D y z := by
    exact end_ext span fun a ha => by
      rw [end_add, hD _ _ a ha, hD _ _ a ha, hD _ _ a ha, map_add]
  refine ⟨D, ⟨hl, ?_⟩, ?_, hDG⟩
  · intro x y z
    apply span_ext span (fun a => D a (y + z)) (fun a => D a y + D a z)
      (fun a b => hl a b _) (fun a b => ?_) _ x
    · intro a ha
      exact end_ext span fun b hb => by
        rw [end_add, hDG a ha b hb, hDG a ha b hb, hDG a ha b hb, map_add]
    · rw [hl, hl]
      abel
  · intro a ha b hb
    exact end_ext span fun x hx => (hDG a ha x hx b).trans (h a ha b hb x hx).symm

variable {D : V → V → AddMonoid.End V}

theorem Trilinear.ext (hD : Trilinear D) (span : AddSubgroup.closure M = ⊤)
    {f : V → V → V → V}
    (hl : ∀ x y z w, f (x + y) z w = f x z w + f y z w)
    (hm : ∀ x y z w, f x (y + z) w = f x y w + f x z w)
    (hr : ∀ x y z w, f x y (z + w) = f x y z + f x y w)
    (h : ∀ a ∈ M, ∀ b ∈ M, ∀ c ∈ M, D a b c = f a b c)
    (a b c : V) : D a b c = f a b c := by
  refine span_ext span (fun x => D x b c) (fun x => f x b c)
    (fun x y => by rw [hD.add_left, end_add])
    (fun x y => hl x y b c) (fun x hx => ?_) a
  refine span_ext span (fun y => D x y c) (fun y => f x y c)
    (fun y z => by rw [hD.add_right, end_add])
    (fun y z => hm x y z c) (fun y hy => ?_) b
  exact span_ext span _ _ (map_add _) (hr x y) (h x hx y hy) c

theorem Trilinear.map (hD : Trilinear D) (span : AddSubgroup.closure M = ⊤)
    {g : V → V} (hg : ∀ a b, g (a + b) = g a + g b)
    (h : ∀ a ∈ M, ∀ b ∈ M, ∀ c, D (g a) (g b) (g c) = g (D a b c))
    (a b c : V) : D (g a) (g b) (g c) = g (D a b c) := by
  refine span_ext span (fun x => D (g x) (g b) (g c)) (fun x => g (D x b c))
    (fun x y => by rw [hg, hD.add_left, end_add])
    (fun x y => by rw [hD.add_left, end_add, hg]) (fun x hx => ?_) a
  exact span_ext span (fun y => D (g x) (g y) (g c)) (fun y => g (D x y c))
    (fun y z => by rw [hg, hD.add_right, end_add])
    (fun y z => by rw [hD.add_right, end_add, hg])
    (fun y hy => h x hx y hy c) b

/-- Extend the vanishing of products of operators from the spanning set.
The common argument is kept in the spanning set. -/
theorem Trilinear.zero_comp (hD : Trilinear D) (span : AddSubgroup.closure M = ⊤)
    {a : V} (h : ∀ b ∈ M, ∀ c ∈ M, ∀ x ∈ M, D a b (D c a x) = 0) :
    ∀ b c, D a b * D c a = 0 := by
  intro b c
  refine span_ext span (fun v => D a v * D c a) (fun _ => 0)
    (fun x y => by rw [hD.add_right, add_mul]) (fun x y => (add_zero _).symm)
    (fun x hx => ?_) b
  refine span_ext span (fun v => D a x * D v a) (fun _ => 0)
    (fun y z => by rw [hD.add_left, mul_add]) (fun y z => (add_zero _).symm)
    (fun y hy => ?_) c
  exact end_ext span (h _ hx _ hy)

/-- A sufficient set of identities on the spanning set. Here `Θ` sends a
loop point to the additive automorphism given by squaring its translation. -/
theorem Trilinear.laws (hD : Trilinear D)
    (two : ∀ x : V, x + x = 0) (span : AddSubgroup.closure M = ⊤)
    (Θ : V → AddMonoid.End V) (kt : ∀ x, Θ x = 1 ↔ x ∈ M)
    (hv : ∀ a ∈ M, ∀ x ∈ M, ∀ b, D a b x = Θ (a + x) b + b)
    (hd : ∀ a ∈ M, D a a = 0)
    (hz : ∀ a ∈ M, ∀ b ∈ M, ∀ c ∈ M, ∀ x ∈ M, D a b (D c a x) = 0)
    (he : ∀ a ∈ M, ∀ b ∈ M, Θ (a + b) = (1 + D a b) * (1 + D b a))
    (h0 : Θ 0 = 1)
    (hmap : ∀ a ∈ M, ∀ b ∈ M, ∀ x y z,
      D (x + D a b x) (y + D a b y) (z + D a b z) = D x y z + D a b (D x y z))
    (hmem : ∀ a ∈ M, ∀ b ∈ M, ∀ x ∈ M, x + D a b x ∈ M) : Laws M D := by
  have hc (a) (ha : a ∈ M) := hD.zero_comp span (hz a ha)
  have e (a) (ha : a ∈ M) (b) (hb : b ∈ M) :
      Θ (a + b) = 1 + (D a b + D b a) := by
    rw [he a ha b hb, add_mul, one_mul, mul_add, mul_one, hc a ha, add_zero,
      add_assoc, add_comm (D b a)]
  have flip (a b c : V) : D a b c = D c b a := by
    refine hD.ext span (f := fun x y z => D z y x)
      (fun x y z w => map_add _ _ _) ?_ ?_ ?_ a b c
    · intro x y z w
      rw [hD.add_right, end_add]
    · intro x y z w
      rw [hD.add_left, end_add]
    · intro x hx y hy z hzz
      rw [hv x hx z hzz, hv z hzz x hx, add_comm x z]
  refine ⟨two, span, hD.add_left, hD.add_right, flip, ?_, hd, hc, ?_, hmap, hmem, ?_⟩
  · intro a b
    induction a using span_induct two span with
    | mem x hx =>
      rw [hv x hx x hx, two, h0]
      exact two b
    | zero => exact map_zero _
    | add x y hx hy =>
      rw [hD.add_left, end_add, map_add, map_add, hx, hy, zero_add, add_zero, flip x b y, two]
  · intro a b c
    symm
    refine hD.ext span (f := fun x y z => D x z y + D z x y) ?_ ?_ ?_ ?_ a c b
    · intro x y z w
      rw [hD.add_left, hD.add_right, end_add, end_add]
      abel
    · intro x y z w
      rw [map_add, map_add]
      abel
    · intro x y z w
      rw [hD.add_right, hD.add_left, end_add, end_add]
      abel
    · intro x hx y hy z hzz
      rw [hv x hx z hzz, e x hx z hzz, end_add, end_add]
      change y + _ + y = _
      rw [add_comm y, add_assoc, two, add_zero]
  · intro a ha b hb hab
    rw [← kt, e a ha b hb, hab, add_zero]

end Palomar.Ternary
