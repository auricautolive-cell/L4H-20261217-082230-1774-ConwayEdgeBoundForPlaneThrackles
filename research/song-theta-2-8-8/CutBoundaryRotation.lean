import ThrackleFormula.Spec

namespace Thrackle

def Place.reverseCut : Place → Place
  | .left => .right
  | .cornerY => .cornerX
  | .right => .left
  | .cornerX => .cornerY

/-- The comparison along one side or within one corner of the cut. -/
def samePlaceOrder {G : Inst} (P : Pattern G) (r e f : Nat) : Place → Bool
  | .left => P.lt r e f
  | .right => P.lt r f e
  | .cornerY => decide ((G.ccwFrom (G.head r) r).idxOf f < (G.ccwFrom (G.head r) r).idxOf e)
  | .cornerX => decide ((G.ccwFrom (G.tail r) r).idxOf f < (G.ccwFrom (G.tail r) r).idxOf e)

private def beforeInList (a b : Place) (same : Bool) : Bool :=
  if a.item < b.item then true else if b.item < a.item then false else same

private def cyclicBetween (ab ax xb : Bool) : Bool :=
  if ab then ax && xb else ax || xb

private theorem rotateBoundary (a b x : Place) (ab ax xb : Bool) :
    cyclicBetween
      (beforeInList a.reverseCut b.reverseCut ab)
      (beforeInList a.reverseCut x.reverseCut ax)
      (beforeInList x.reverseCut b.reverseCut xb) =
    cyclicBetween (beforeInList a b ab) (beforeInList a x ax) (beforeInList x b xb) := by
  cases a <;> cases b <;> cases x <;> cases ab <;> cases ax <;> cases xb <;> decide

private theorem before_shift (a b : Place) (s t : Bool)
    (same : a = b → s = t) : beforeInList a b s = beforeInList a b t := by
  cases a <;> cases b <;> simp_all [beforeInList, Place.item]

private theorem precedes_eq {G : Inst} (P : Pattern G) (r : Nat) (a b : Nat × Nat) :
    precedes P r a.1 a.2 b.1 b.2 =
      beforeInList (place P r a.1 a.2) (place P r b.1 b.2)
        (samePlaceOrder P r a.1 b.1 (place P r a.1 a.2)) := by
  rfl

/-- The cyclic interval is unchanged when the boundary list is rotated by
reversing the cut edge. Comparisons inside a side or corner are transported
at the same time. -/
theorem inside_transport {G H : Inst} (P : Pattern G) (Q : Pattern H)
    (r r' : Nat) (orientation : Bool) (a b x a' b' x' : Nat × Nat)
    (ha : place Q r' a'.1 a'.2 =
      if orientation then (place P r a.1 a.2).reverseCut else place P r a.1 a.2)
    (hb : place Q r' b'.1 b'.2 =
      if orientation then (place P r b.1 b.2).reverseCut else place P r b.1 b.2)
    (hx : place Q r' x'.1 x'.2 =
      if orientation then (place P r x.1 x.2).reverseCut else place P r x.1 x.2)
    (hab : place P r a.1 a.2 = place P r b.1 b.2 →
      samePlaceOrder Q r' a'.1 b'.1 (place Q r' a'.1 a'.2) =
        samePlaceOrder P r a.1 b.1 (place P r a.1 a.2))
    (hax : place P r a.1 a.2 = place P r x.1 x.2 →
      samePlaceOrder Q r' a'.1 x'.1 (place Q r' a'.1 a'.2) =
        samePlaceOrder P r a.1 x.1 (place P r a.1 a.2))
    (hxb : place P r x.1 x.2 = place P r b.1 b.2 →
      samePlaceOrder Q r' x'.1 b'.1 (place Q r' x'.1 x'.2) =
        samePlaceOrder P r x.1 b.1 (place P r x.1 x.2)) :
    inside Q r' a' b' x' = inside P r a b x := by
  change cyclicBetween _ _ _ = cyclicBetween _ _ _
  simp only [precedes_eq, ha, hb, hx]
  cases orientation
  · simp only [Bool.false_eq_true, ite_false] at *
    rw [ha] at hab hax
    rw [hx] at hxb
    rw [before_shift _ _ _ _ hab, before_shift _ _ _ _ hax, before_shift _ _ _ _ hxb]
  · simp only [ite_true] at *
    rw [ha] at hab hax
    rw [hx] at hxb
    have injective : Function.Injective Place.reverseCut := by
      intro u v h
      cases u <;> cases v <;> cases h <;> rfl
    rw [before_shift _ _ _ _ (fun h => hab (injective h)),
      before_shift _ _ _ _ (fun h => hax (injective h)),
      before_shift _ _ _ _ (fun h => hxb (injective h))]
    apply rotateBoundary

#print axioms inside_transport

def Place.reflectCut : Place → Place
  | .left => .right
  | .cornerY => .cornerY
  | .right => .left
  | .cornerX => .cornerX

private theorem reflectBoundary (a b x : Place) (ba xa bx : Bool) :
    cyclicBetween
      (beforeInList a.reflectCut b.reflectCut ba)
      (beforeInList a.reflectCut x.reflectCut xa)
      (beforeInList x.reflectCut b.reflectCut bx) =
    cyclicBetween (beforeInList b a ba) (beforeInList b x bx) (beforeInList x a xa) := by
  cases a <;> cases b <;> cases x <;> cases ba <;> cases xa <;> cases bx <;> decide

/-- Reflection reverses the endpoints of a cyclic interval. -/
theorem inside_reflect {G H : Inst} (P : Pattern G) (Q : Pattern H)
    (r r' : Nat) (a b x a' b' x' : Nat × Nat)
    (ha : place Q r' a'.1 a'.2 = (place P r a.1 a.2).reflectCut)
    (hb : place Q r' b'.1 b'.2 = (place P r b.1 b.2).reflectCut)
    (hx : place Q r' x'.1 x'.2 = (place P r x.1 x.2).reflectCut)
    (hab : place P r a.1 a.2 = place P r b.1 b.2 →
      samePlaceOrder Q r' a'.1 b'.1 (place Q r' a'.1 a'.2) =
        samePlaceOrder P r b.1 a.1 (place P r b.1 b.2))
    (hax : place P r a.1 a.2 = place P r x.1 x.2 →
      samePlaceOrder Q r' a'.1 x'.1 (place Q r' a'.1 a'.2) =
        samePlaceOrder P r x.1 a.1 (place P r x.1 x.2))
    (hxb : place P r x.1 x.2 = place P r b.1 b.2 →
      samePlaceOrder Q r' x'.1 b'.1 (place Q r' x'.1 x'.2) =
        samePlaceOrder P r b.1 x.1 (place P r b.1 b.2)) :
    inside Q r' a' b' x' = inside P r b a x := by
  change cyclicBetween _ _ _ = cyclicBetween _ _ _
  simp only [precedes_eq, ha, hb, hx]
  rw [ha] at hab hax
  rw [hx] at hxb
  have injective : Function.Injective Place.reflectCut := by
    intro u v h
    cases u <;> cases v <;> cases h <;> rfl
  rw [before_shift _ _ _ _ (fun h => hab (injective h)),
    before_shift _ _ _ _ (fun h => hax (injective h)),
    before_shift _ _ _ _ (fun h => hxb (injective h))]
  apply reflectBoundary

#print axioms inside_reflect

end Thrackle
