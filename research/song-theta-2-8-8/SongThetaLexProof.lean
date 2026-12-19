import SongThetaFormula

namespace Thrackle
namespace SongTheta

private theorem cons_le (a b : Bool) (l r : List Bool) :
    a :: l ≤ b :: r ↔ a < b ∨ (a = b ∧ l ≤ r) := by
  rw [le_iff_lt_or_eq]
  constructor
  · rintro (lt | eq)
    · change List.Lex (· < ·) (a :: l) (b :: r) at lt
      cases lt with
      | rel h => exact Or.inl h
      | cons h => exact Or.inr ⟨rfl, le_of_lt h⟩
    · exact Or.inr ⟨(List.cons.inj eq).1, le_of_eq (List.cons.inj eq).2⟩
  · rintro (lt | ⟨rfl, tail⟩)
    · exact Or.inl (List.Lex.rel lt)
    · rcases lt_or_eq_of_le tail with h | h
      · exact Or.inl (List.Lex.cons h)
      · exact Or.inr (congrArg (a :: ·) h)

private def prefixValue (σ : Var → Bool) (previous : Option Node) : Bool :=
  (previous.getD tt).eval σ

private theorem mkPrefix (σ : Var → Bool) (previous : Option Node) (equal : Node) :
    Ret (extendPrefix previous equal)
      (fun out => out.eval σ = (prefixValue σ previous && equal.eval σ)) := by
  cases previous with
  | none => exact Ret.pure (by simp [prefixValue, tt])
  | some prior =>
    exact (mkAnd_ret σ [prior, equal]).mono (fun _ proof => by simpa [prefixValue] using proof)

private theorem lessTerm (σ : Var → Bool) (previous : Option Node) (a b : Node) :
    (previous.toList ++ [a, b]).all (Node.eval σ) =
      (prefixValue σ previous && a.eval σ && b.eval σ) := by
  cases previous <;> simp [prefixValue, tt, Bool.and_assoc]

theorem lexSteps_ret (σ : Var → Bool) (xs : List (Node × Node)) (previous : Option Node) :
    Ret (lexSteps xs previous) (fun terms =>
      terms.any (Node.eval σ) = true ↔
        prefixValue σ previous = true ∧
          (xs.map fun pair => pair.1.eval σ) ≤ (xs.map fun pair => pair.2.eval σ)) := by
  induction xs generalizing previous with
  | nil =>
    unfold lexSteps
    apply Ret.pure
    simp [prefixValue]
  | cons pair rest ih =>
    rcases pair with ⟨a, b⟩
    unfold lexSteps
    refine Ret.bind (mkNot_ret σ a) (fun na ha => ?_)
    refine Ret.bind (mkAnd_ret σ (previous.toList ++ [na, b])) (fun less hless => ?_)
    refine Ret.bind (mkXor_ret σ a b) (fun different hd => ?_)
    refine Ret.bind (mkNot_ret σ different) (fun same heq => ?_)
    refine Ret.bind (mkPrefix σ previous same) (fun equalSoFar hp => ?_)
    refine Ret.bind (ih (some equalSoFar)) (fun terms hterms => ?_)
    apply Ret.pure
    rw [List.any_cons, Bool.or_eq_true, hterms, hless, lessTerm, ha]
    change _ ↔ (prefixValue σ previous = true ∧
      a.eval σ :: rest.map (fun pair => pair.1.eval σ) ≤ b.eval σ :: rest.map (fun pair => pair.2.eval σ))
    have prefEq : prefixValue σ (some equalSoFar) = _ := hp
    rw [prefEq, heq, hd, cons_le]
    cases prefixValue σ previous <;> cases a.eval σ <;> cases b.eval σ <;> simp

private theorem zip_values (σ : Var → Bool) (l r : List Node)
    (hlen : l.length = r.length) :
    ((l.zip r).map fun x => x.1.eval σ) = l.map (Node.eval σ) ∧
    ((l.zip r).map fun x => x.2.eval σ) = r.map (Node.eval σ) := by
  induction l generalizing r with
  | nil =>
    cases r with
    | nil => simp
    | cons a r => simp at hlen
  | cons a l ih =>
    cases r with
    | nil => simp at hlen
    | cons b r =>
      have same : l.length = r.length := by simpa using hlen
      obtain ⟨hl, hr⟩ := ih r same
      simp [hl, hr]

theorem lexConstraint_ret (σ : Var → Bool) (l r : List Node) (hlen : l.length = r.length) :
    Ret (lexConstraint l r) (fun n => n.eval σ = true ↔ l.map (Node.eval σ) ≤ r.map (Node.eval σ)) := by
  unfold lexConstraint
  refine Ret.bind (lexSteps_ret σ (l.zip r) none) (fun terms hterm => ?_)
  refine (mkOr_ret σ terms).mono (fun n hn => ?_)
  obtain ⟨hl, hr⟩ := zip_values σ l r hlen
  rw [hn, hterm, hl, hr]
  simp [prefixValue, tt]

#print axioms lexConstraint_ret

end SongTheta
end Thrackle
