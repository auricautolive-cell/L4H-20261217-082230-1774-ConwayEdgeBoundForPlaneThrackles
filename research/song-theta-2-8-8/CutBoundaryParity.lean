import ThrackleFormula.Spec

namespace Thrackle

private theorem independent_of_long_side (p : Pattern G) (r e z : Nat) (hne : r ≠ e)
    (side : place p r e z = .left ∨ place p r e z = .right) : G.indep r e = true := by
  have disjoint : G.touches r e = false := by
    cases h : G.touches r e
    · rfl
    · have impossible : place p r e z ≠ .left ∧ place p r e z ≠ .right := by
        simp only [place, h, ite_true]
        split <;> decide
      exact (side.elim impossible.1 impossible.2).elim
  unfold Inst.touches at disjoint
  simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne] at disjoint
  obtain ⟨⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩ := disjoint
  simp [Inst.indep, Inst.isAt, hne, h₁, h₂, h₃, h₄]

theorem cut_precedes_trans (p : Pattern G) (r a b c x y z : Nat)
    (ha : r ≠ a) (hb : r ≠ b) (hc : r ≠ c)
    (hab : precedes p r a x b y = true) (hbc : precedes p r b y c z = true) :
    precedes p r a x c z = true := by
  cases pa : place p r a x <;> cases pb : place p r b y <;> cases pc : place p r c z <;>
    simp [precedes, pa, pb, pc, Place.item] at hab hbc ⊢
  · exact p.lt_trans r a b c
      (independent_of_long_side p r a x ha (Or.inl pa))
      (independent_of_long_side p r b y hb (Or.inl pb))
      (independent_of_long_side p r c z hc (Or.inl pc)) hab hbc
  · omega
  · exact p.lt_trans r c b a
      (independent_of_long_side p r c z hc (Or.inr pc))
      (independent_of_long_side p r b y hb (Or.inr pb))
      (independent_of_long_side p r a x ha (Or.inr pa)) hbc hab
  · omega

theorem cut_precedes_reverse_on_side (p : Pattern G) (r a f x w : Nat)
    (ha : r ≠ a) (hf : r ≠ f) (distinct : a ≠ f)
    (side : place p r f w = .left ∨ place p r f w = .right) :
    precedes p r f w a x = !precedes p r a x f w := by
  rcases side with pf | pf
  all_goals
    cases pa : place p r a x <;> simp [precedes, pa, pf, Place.item]
  · exact (p.not_lt r a f
      (independent_of_long_side p r a x ha (Or.inl pa))
      (independent_of_long_side p r f w hf (Or.inl pf)) distinct).symm
  · exact (p.not_lt r f a
      (independent_of_long_side p r f w hf (Or.inr pf))
      (independent_of_long_side p r a x ha (Or.inr pa)) distinct.symm).symm

def boundaryBit (b : Bool) : Int := if b then 1 else 0

theorem cut_inside_mod_two (p : Pattern G) (r : Nat) (a b f : Nat × Nat)
    (ha : r ≠ a.1) (hb : r ≠ b.1) (hf : r ≠ f.1)
    (distinct : b.1 ≠ f.1) (side : place p r f.1 f.2 = .left ∨ place p r f.1 f.2 = .right) :
    boundaryBit (inside p r a b f) % 2 =
      (boundaryBit (precedes p r a.1 a.2 f.1 f.2) + boundaryBit (precedes p r b.1 b.2 f.1 f.2) +
        boundaryBit (!precedes p r a.1 a.2 b.1 b.2)) % 2 := by
  have reverse := cut_precedes_reverse_on_side p r b.1 f.1 b.2 f.2 hb hf distinct side
  cases ab : precedes p r a.1 a.2 b.1 b.2 <;>
    cases af : precedes p r a.1 a.2 f.1 f.2 <;>
    cases bf : precedes p r b.1 b.2 f.1 f.2 <;>
    simp [inside, boundaryBit, ab, af, bf, reverse]
  · have fb : precedes p r f.1 f.2 b.1 b.2 = true := by simp [reverse, bf]
    have h := cut_precedes_trans p r a.1 f.1 b.1 a.2 f.2 b.2 ha hf hb af fb
    simp [ab] at h
  · have h := cut_precedes_trans p r a.1 b.1 f.1 a.2 b.2 f.2 ha hb hf ab bf
    simp [af] at h

private theorem cut_edge_ends_on_opposite_sides (p : Pattern G) (r f : Nat)
    (disjoint : G.touches r f = false) (nonloop : G.tail f ≠ G.head f) :
    (place p r f (G.tail f) = .left ∧ place p r f (G.head f) = .right) ∨
      (place p r f (G.tail f) = .right ∧ place p r f (G.head f) = .left) := by
  by_cases sign : p.sgn f r = 1 <;> simp [place, disjoint, nonloop.symm, sign]

def cut_boundary_weight (p : Pattern G) (r a x f : Nat) : Int :=
  boundaryBit (precedes p r a x f (G.tail f)) + boundaryBit (precedes p r a x f (G.head f))

theorem cut_boundary_weight_eq (p : Pattern G) (r a x f : Nat)
    (disjoint : G.touches r f = false) (nonloop : G.tail f ≠ G.head f) :
    cut_boundary_weight p r a x f =
      match place p r a x with
      | .left => boundaryBit (p.lt r a f) + 1
      | .cornerY => 1
      | .right => boundaryBit (p.lt r f a)
      | .cornerX => 0 := by
  rcases cut_edge_ends_on_opposite_sides p r f disjoint nonloop with ⟨t, h⟩ | ⟨t, h⟩ <;>
  cases s : place p r a x <;> simp [cut_boundary_weight, precedes, t, h, s, Place.item, boundaryBit]
  omega

theorem cut_boundary_weight_internal (p : Pattern G) (r a f : Nat)
    (ha : r ≠ a) (hf : r ≠ f) (distinct : a ≠ f)
    (da : G.touches r a = false) (df : G.touches r f = false)
    (na : G.tail a ≠ G.head a) (nf : G.tail f ≠ G.head f) :
    cut_boundary_weight p r a (G.tail a) f + cut_boundary_weight p r a (G.head a) f = 2 := by
  rcases cut_edge_ends_on_opposite_sides p r a da na with ⟨t, h⟩ | ⟨t, h⟩
  all_goals
    have ai : G.indep r a = true :=
      independent_of_long_side p r a (G.tail a) ha (by first | exact Or.inl t | exact Or.inr t)
    have fi : G.indep r f = true := by
      rcases cut_edge_ends_on_opposite_sides p r f df nf with ⟨ft, _⟩ | ⟨ft, _⟩
      · exact independent_of_long_side p r f (G.tail f) hf (Or.inl ft)
      · exact independent_of_long_side p r f (G.tail f) hf (Or.inr ft)
    have rev := p.not_lt r a f ai fi distinct
    rw [cut_boundary_weight_eq p r a (G.tail a) f df nf,
      cut_boundary_weight_eq p r a (G.head a) f df nf, t, h, ← rev]
    cases p.lt r a f <;> decide

theorem cut_inside_ends_mod_two (p : Pattern G) (r : Nat) (a b : Nat × Nat) (f : Nat)
    (ha : r ≠ a.1) (hb : r ≠ b.1) (hf : r ≠ f)
    (distinct : b.1 ≠ f) (disjoint : G.touches r f = false)
    (nonloop : G.tail f ≠ G.head f) :
    (boundaryBit (inside p r a b (f, G.tail f)) +
      boundaryBit (inside p r a b (f, G.head f))) % 2 =
    (cut_boundary_weight p r a.1 a.2 f + cut_boundary_weight p r b.1 b.2 f) % 2 := by
  have reduce (w : Nat) (side : place p r f w = .left ∨ place p r f w = .right) :=
    cut_inside_mod_two p r a b (f, w) ha hb hf distinct side
  rcases cut_edge_ends_on_opposite_sides p r f disjoint nonloop with ⟨t, h⟩ | ⟨t, h⟩
  · have tailEq := reduce (G.tail f) (Or.inl t)
    have headEq := reduce (G.head f) (Or.inr h)
    unfold cut_boundary_weight
    dsimp at tailEq headEq
    omega
  · have tailEq := reduce (G.tail f) (Or.inr t)
    have headEq := reduce (G.head f) (Or.inl h)
    unfold cut_boundary_weight
    dsimp at tailEq headEq
    omega

end Thrackle

#print axioms Thrackle.cut_inside_ends_mod_two
#print axioms Thrackle.cut_boundary_weight_internal
