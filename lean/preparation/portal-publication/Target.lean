import Mathlib

def wishpool_target_prop : Prop :=
  ∀ (Σ : Type) (_finiteAlphabet : Finite Σ),
    let atDegree : Set (List Σ) → Set (List Σ) → Nat → List Σ → Prop :=
      fun A B k w =>
        ∃ (pieces : List (List Σ × List Σ)) (tail : List Σ),
          pieces.length = k ∧
          (pieces.map Prod.snd).flatten ∈ A ∧
          ((pieces.map Prod.fst).flatten ++ tail) ∈ B ∧
          (pieces.map (fun piece => piece.1 ++ piece.2)).flatten ++ tail = w
    let spectrum : Set (List Σ) → Set (List Σ) → Nat → Prop :=
      fun A B r =>
        0 < r ∧ ∃ w : List Σ,
          atDegree A B r w ∧
          ∀ k : Nat, 0 < k → k < r → ¬ atDegree A B k w
    let noGap : Set (List Σ) → Set (List Σ) → Prop :=
      fun A B =>
        ∀ r : Nat, spectrum A B r →
          ∀ q : Nat, 0 < q → q ≤ r → spectrum A B q
    (∀ A B : Set (List Σ), A.Finite → B.Finite → noGap A B) →
      ∀ A B : Set (List Σ), noGap A B
