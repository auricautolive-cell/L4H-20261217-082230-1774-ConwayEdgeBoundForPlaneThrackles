import CutBoundaryParity
import Mathlib.Data.Int.ModEq

namespace Thrackle

private theorem decide_lt_reverse {a b : Nat} (distinct : a ≠ b) :
    decide (a < b) = !decide (b < a) := by
  rcases lt_or_gt_of_ne distinct with lt | gt
  · have other : ¬ b < a := by omega
    simp [lt, other]
  · have other : ¬ a < b := by omega
    simp [gt, other]

theorem cut_precedes_reverse (p : Pattern G) (r a f x w : Nat)
    (ha : r ≠ a) (hf : r ≠ f) (distinct : a ≠ f)
    (atX : place p r a x = .cornerX → place p r f w = .cornerX →
      (G.ccwFrom (G.tail r) r).idxOf a ≠ (G.ccwFrom (G.tail r) r).idxOf f)
    (atY : place p r a x = .cornerY → place p r f w = .cornerY →
      (G.ccwFrom (G.head r) r).idxOf a ≠ (G.ccwFrom (G.head r) r).idxOf f) :
    precedes p r f w a x = !precedes p r a x f w := by
  cases pf : place p r f w with
  | left => exact cut_precedes_reverse_on_side p r a f x w ha hf distinct (Or.inl pf)
  | right => exact cut_precedes_reverse_on_side p r a f x w ha hf distinct (Or.inr pf)
  | cornerY =>
    cases pa : place p r a x <;> simp [precedes, pa, pf, Place.item]
    exact decide_lt_reverse (atY pa pf)
  | cornerX =>
    cases pa : place p r a x <;> simp [precedes, pa, pf, Place.item]
    exact decide_lt_reverse (atX pa pf)

private theorem cut_inside_mod_two_of_reverse (p : Pattern G) (r : Nat) (a b f : Nat × Nat)
    (ha : r ≠ a.1) (hb : r ≠ b.1) (hf : r ≠ f.1)
    (reverse : precedes p r f.1 f.2 b.1 b.2 = !precedes p r b.1 b.2 f.1 f.2) :
    boundaryBit (inside p r a b f) ≡
      boundaryBit (precedes p r a.1 a.2 f.1 f.2) +
        boundaryBit (precedes p r b.1 b.2 f.1 f.2) +
        boundaryBit (!precedes p r a.1 a.2 b.1 b.2) [ZMOD 2] := by
  cases ab : precedes p r a.1 a.2 b.1 b.2 <;>
    cases af : precedes p r a.1 a.2 f.1 f.2 <;>
    cases bf : precedes p r b.1 b.2 f.1 f.2 <;>
    simp [inside, boundaryBit, ab, af, bf, reverse, Int.ModEq]
  · have fb : precedes p r f.1 f.2 b.1 b.2 = true := by simp [reverse, bf]
    have h := cut_precedes_trans p r a.1 f.1 b.1 a.2 f.2 b.2 ha hf hb af fb
    simp [ab] at h
  · have h := cut_precedes_trans p r a.1 b.1 f.1 a.2 b.2 f.2 ha hb hf ab bf
    simp [af] at h

def cutCrossing (p : Pattern G) (r : Nat) (a b : Nat × Nat) : Int :=
  boundaryBit (G.indep a.1 b.1 && meetsLeg p r a.1 a.2 b.1 && meetsLeg p r b.1 b.2 a.1)

def cutComparison (p : Pattern G) (r : Nat) (a b : Nat × Nat) : Int :=
  boundaryBit (precedes p r a.1 a.2 b.1 b.2)

private theorem k2term_mod_two (p : Pattern G) (r : Nat) (a b : Nat × Nat)
    (ε δ : Int) (he : ε = 1 ∨ ε = -1) (hd : δ = 1 ∨ δ = -1) :
    k2term p r a.2 b.2 a.1 ε b.1 δ ≡ cutCrossing p r a b [ZMOD 2] := by
  by_cases independent : G.indep a.1 b.1 = true
  · rcases p.sgn_val a.1 b.1 independent with sign | sign <;>
    rcases he with rfl | rfl <;> rcases hd with rfl | rfl <;>
    cases ha : meetsLeg p r a.1 a.2 b.1 <;> cases hb : meetsLeg p r b.1 b.2 a.1 <;>
      simp [k2term, cutCrossing, independent, ha, hb, sign, boundaryBit, Int.ModEq]
  · have no : G.indep a.1 b.1 = false := Bool.eq_false_iff.mpr independent
    simp [k2term, cutCrossing, no, boundaryBit]

private theorem inSign (G : Inst) (e v : Nat) :
    epsIn G e v = 1 ∨ epsIn G e v = -1 := by
  unfold epsIn
  split <;> simp

private theorem outSign (G : Inst) (e v : Nat) :
    epsOut G e v = 1 ∨ epsOut G e v = -1 := by
  unfold epsOut
  split <;> simp

/-- A single cut equation compares unsigned crossings with boundary order modulo two. -/
theorem k2_comparisons_mod_two (p : Pattern G) (r z w a b f g : Nat)
    (holds : K2 p r)
    (va : a < G.m) (vb : b < G.m) (vf : f < G.m) (vg : g < G.m)
    (zw : z ≠ w) (zt : z ≠ G.tail r) (zh : z ≠ G.head r)
    (wt : w ≠ G.tail r) (wh : w ≠ G.head r)
    (ab : a ≠ b) (fg : f ≠ g)
    (za : G.isAt a z = true) (zb : G.isAt b z = true)
    (wf : G.isAt f w = true) (wg : G.isAt g w = true)
    (ra : r ≠ a) (rb : r ≠ b) (rf : r ≠ f) (rg : r ≠ g)
    (revF : precedes p r f w b z = !precedes p r b z f w)
    (revG : precedes p r g w b z = !precedes p r b z g w) :
    cutCrossing p r (a, z) (f, w) + cutCrossing p r (a, z) (g, w) +
      cutCrossing p r (b, z) (f, w) + cutCrossing p r (b, z) (g, w) ≡
    cutComparison p r (a, z) (f, w) + cutComparison p r (a, z) (g, w) +
      cutComparison p r (b, z) (f, w) + cutComparison p r (b, z) (g, w) [ZMOD 2] := by
  have h := holds z w a b f g va vb vf vg zw zt zh wt wh ab fg za zb wf wg
  have h₁ := k2term_mod_two p r (a, z) (f, w) _ _ (inSign G a z) (inSign G f w)
  have h₂ := k2term_mod_two p r (a, z) (g, w) _ _ (inSign G a z) (outSign G g w)
  have h₃ := k2term_mod_two p r (b, z) (f, w) _ _ (outSign G b z) (inSign G f w)
  have h₄ := k2term_mod_two p r (b, z) (g, w) _ _ (outSign G b z) (outSign G g w)
  have lhs := ((h₁.add h₂).add h₃).add h₄
  dsimp at lhs
  rw [h] at lhs
  have insideF := cut_inside_mod_two_of_reverse p r (a, z) (b, z) (f, w) ra rb rf revF
  have insideG := cut_inside_mod_two_of_reverse p r (a, z) (b, z) (g, w) ra rb rg revG
  dsimp at insideF insideG
  unfold Int.ModEq at lhs insideF insideG ⊢
  unfold cutComparison
  dsimp
  change ((boundaryBit (inside p r (a, z) (b, z) (f, w)) -
    boundaryBit (inside p r (a, z) (b, z) (g, w))) % 2 = _) at lhs
  omega

end Thrackle

#print axioms Thrackle.cut_precedes_reverse
#print axioms Thrackle.k2_comparisons_mod_two
