import Mathlib

def wishpool_target_prop : Prop :=
  ∀ (alphabet : Type) (_finiteAlphabet : Finite alphabet),
    let atDegree : Set (List alphabet) → Set (List alphabet) → Nat → List alphabet → Prop :=
      fun A B k w =>
        ∃ (pieces : List (List alphabet × List alphabet)) (tail : List alphabet),
          pieces.length = k ∧
          (pieces.map Prod.snd).flatten ∈ A ∧
          ((pieces.map Prod.fst).flatten ++ tail) ∈ B ∧
          (pieces.map (fun piece => piece.1 ++ piece.2)).flatten ++ tail = w
    let spectrum : Set (List alphabet) → Set (List alphabet) → Nat → Prop :=
      fun A B r =>
        0 < r ∧ ∃ w : List alphabet,
          atDegree A B r w ∧
          ∀ k : Nat, 0 < k → k < r → ¬ atDegree A B k w
    let noGap : Set (List alphabet) → Set (List alphabet) → Prop :=
      fun A B =>
        ∀ r : Nat, spectrum A B r →
          ∀ q : Nat, 0 < q → q ≤ r → spectrum A B q
    (∀ A B : Set (List alphabet), A.Finite → B.Finite → noGap A B) →
      ∀ A B : Set (List alphabet), noGap A B
