import Target

/-!
A positive answer to Hughes's Finite-to-Arbitrary No-Gap Problem.

Over an alphabet with two distinct letters `a` and `b`, the finite languages
`A = {ε, aaa}` and `B` = all words with exactly two `b`s and zero, three or six `a`s,
except `ababa`, have the spectrum `{1, 3}` (the witness of the accepted Lean4Human
topic 0C37). So the hypothesis fails and the implication holds.
Over an alphabet with at most one letter, every word of a shuffle already has degree one,
so every spectrum is empty or `{1}` and has no gap.
-/

/-- Insertion of a word of `A` into a word of `B` with exactly `k` factors. -/
def HughesNoGap.Ins {α : Type} (A B : Set (List α)) (k : Nat) (w : List α) : Prop :=
  ∃ (pieces : List (List α × List α)) (tail : List α),
    pieces.length = k ∧
    (pieces.map Prod.snd).flatten ∈ A ∧
    ((pieces.map Prod.fst).flatten ++ tail) ∈ B ∧
    (pieces.map (fun piece => piece.1 ++ piece.2)).flatten ++ tail = w

/-- A positive degree that is the minimum insertion degree of some word. -/
def HughesNoGap.Spec {α : Type} (A B : Set (List α)) (r : Nat) : Prop :=
  0 < r ∧ ∃ w : List α,
    HughesNoGap.Ins A B r w ∧ ∀ k : Nat, 0 < k → k < r → ¬ HughesNoGap.Ins A B k w

/-- The spectrum is an initial interval of the positive integers. -/
def HughesNoGap.Free {α : Type} (A B : Set (List α)) : Prop :=
  ∀ r : Nat, HughesNoGap.Spec A B r → ∀ q : Nat, 0 < q → q ≤ r → HughesNoGap.Spec A B q

/-! Alphabets with at most one letter. -/

/-- Insertion adds the lengths of the two source words. -/
theorem HughesNoGap.length_insert {α : Type} :
    ∀ (pieces : List (List α × List α)) (tail : List α),
      ((pieces.map (fun p => p.1 ++ p.2)).flatten ++ tail).length =
        ((pieces.map Prod.snd).flatten).length +
          ((pieces.map Prod.fst).flatten ++ tail).length
  | [], tail => by simp
  | p :: pieces, tail => by
      have ih := HughesNoGap.length_insert pieces tail
      simp only [List.map_cons, List.flatten_cons, List.length_append] at ih ⊢
      omega

/-- With at most one letter, every inserted word is also inserted with one factor. -/
theorem HughesNoGap.ins_one_of_ins {α : Type} (hα : ∀ a b : α, a = b)
    {A B : Set (List α)} {k : Nat} {w : List α} (h : HughesNoGap.Ins A B k w) :
    HughesNoGap.Ins A B 1 w := by
  obtain ⟨pieces, tail, -, hA, hB, hw⟩ := h
  refine ⟨[((pieces.map Prod.fst).flatten ++ tail, (pieces.map Prod.snd).flatten)], [], rfl,
    by simpa using hA, by simpa using hB, ?_⟩
  apply List.ext_getElem
  · have hl := HughesNoGap.length_insert pieces tail
    rw [hw] at hl
    rw [hl]
    simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil,
      List.append_nil, List.length_append]
    omega
  · intro i _ _
    exact hα _ _

/-! The finite gap witness over `Fin 2`, with `a = 1` and `b = 0` (from topic 0C37). -/

/-- The source language `{ε, aaa}`. -/
def HughesNoGap.srcLang : Set (List (Fin 2)) :=
  {w | w = [] ∨ w = [1, 1, 1]}

/-- The base language: two `b`s, and zero, three or six `a`s, except `ababa`. -/
def HughesNoGap.baseLang : Set (List (Fin 2)) :=
  {v | v.count 0 = 2 ∧ (v.count 1 = 0 ∨ v.count 1 = 3 ∨ v.count 1 = 6) ∧
    v ≠ ([1, 0, 1, 0, 1] : List (Fin 2))}

theorem HughesNoGap.fin2 (x : Fin 2) : x = 0 ∨ x = 1 := by
  fin_cases x <;> simp

/-- Both witness languages are finite. -/
theorem HughesNoGap.langs_finite : HughesNoGap.srcLang.Finite ∧ HughesNoGap.baseLang.Finite := by
  have hlen : ∀ l : List (Fin 2), l.length = l.count 0 + l.count 1 := by
    intro l
    induction l with
    | nil => simp
    | cons x l ih =>
        rcases HughesNoGap.fin2 x with rfl | rfl <;> simp [ih] <;> omega
  constructor
  · apply ((Set.finite_singleton ([1, 1, 1] : List (Fin 2))).insert []).subset
    intro w hw
    rcases hw with h | h <;> simp [h]
  · apply (List.finite_length_le (Fin 2) 8).subset
    intro v hv
    obtain ⟨h0, h1, _⟩ := hv
    have hl := hlen v
    simp only [Set.mem_ofPred_eq]
    omega

/-- Counting letters through an insertion. -/
theorem HughesNoGap.count_insert (c : Fin 2) :
    ∀ (pieces : List (List (Fin 2) × List (Fin 2))) (tail : List (Fin 2)),
      ((pieces.map (fun p => p.1 ++ p.2)).flatten ++ tail).count c =
        ((pieces.map Prod.snd).flatten).count c +
          ((pieces.map Prod.fst).flatten ++ tail).count c
  | [], tail => by simp
  | p :: pieces, tail => by
      have ih := HughesNoGap.count_insert c pieces tail
      simp only [List.map_cons, List.flatten_cons, List.count_append, List.append_assoc] at ih ⊢
      omega

/-- With an empty source word the inserted word is the base word. -/
theorem HughesNoGap.flatten_of_empty_source {β : Type}
    (pieces : List (List β × List β))
    (h : (pieces.map Prod.snd).flatten = []) :
    (pieces.map (fun p => p.1 ++ p.2)).flatten = (pieces.map Prod.fst).flatten := by
  have hMaps : pieces.map (fun p => p.1 ++ p.2) = pieces.map Prod.fst := by
    apply List.map_congr_left
    intro p hp
    have hSnd := List.flatten_eq_nil_iff.mp h p.2 (List.mem_map_of_mem hp)
    simp [hSnd]
  rw [hMaps]

/-- A word over `{a, b}` without `aaa` has at most twice as many `a`s as `b`s, plus two. -/
theorem HughesNoGap.ones_bound :
    ∀ l : List (Fin 2), ¬ [1, 1, 1] <:+: l → l.count 1 ≤ 2 * l.count 0 + 2
  | [], _ => by simp
  | [x], _ => by rcases HughesNoGap.fin2 x with rfl | rfl <;> simp
  | [x, y], _ => by
      rcases HughesNoGap.fin2 x with rfl | rfl <;> rcases HughesNoGap.fin2 y with rfl | rfl <;>
        simp
  | x :: y :: z :: l, h => by
      rcases HughesNoGap.fin2 x with rfl | rfl
      · have ih := HughesNoGap.ones_bound (y :: z :: l) (fun hi => h (List.infix_cons hi))
        simp only [List.count_cons] at ih ⊢
        simp at ih ⊢
        omega
      · rcases HughesNoGap.fin2 y with rfl | rfl
        · have ih := HughesNoGap.ones_bound (z :: l)
            (fun hi => h (List.infix_cons (List.infix_cons hi)))
          simp only [List.count_cons] at ih ⊢
          simp at ih ⊢
          omega
        · rcases HughesNoGap.fin2 z with rfl | rfl
          · have ih := HughesNoGap.ones_bound l
              (fun hi => h (List.infix_cons (List.infix_cons (List.infix_cons hi))))
            simp only [List.count_cons] at ih ⊢
            simp at ih ⊢
            omega
          · exact absurd ⟨[], l, rfl⟩ h

/-- A source piece inside `ababa` and `aaa` has length at most one. -/
theorem HughesNoGap.piece_length_le_one (piece : List (Fin 2))
    (hSource : piece <:+: [1, 1, 1]) (hWord : piece <:+: ([1, 0, 1, 0, 1] : List (Fin 2))) :
    piece.length ≤ 1 := by
  rcases piece with _ | ⟨c, _ | ⟨d, rest⟩⟩
  · simp
  · simp
  have hc : c = 1 := by simpa using hSource.mem (by simp : c ∈ c :: d :: rest)
  have hd : d = 1 := by simpa using hSource.mem (by simp : d ∈ c :: d :: rest)
  subst hc
  subst hd
  have hAdj : ([1, 1] : List (Fin 2)) <:+: ([1, 0, 1, 0, 1] : List (Fin 2)) :=
    (List.prefix_append [1, 1] rest).isInfix.trans hWord
  exact absurd hAdj (by decide)

/-- The word `ababa` needs at least three insertion factors. -/
theorem HughesNoGap.alt_needs_three {k : Nat}
    (h : HughesNoGap.Ins HughesNoGap.srcLang HughesNoGap.baseLang k
      ([1, 0, 1, 0, 1] : List (Fin 2))) :
    3 ≤ k := by
  obtain ⟨pieces, tail, hlen, hA, hB, hw⟩ := h
  rcases hA with hEmpty | hTriple
  · rw [HughesNoGap.flatten_of_empty_source pieces hEmpty] at hw
    rw [hw] at hB
    exact absurd rfl hB.2.2
  · have hle : ∀ p ∈ pieces, p.2.length ≤ 1 := by
      intro p hp
      apply HughesNoGap.piece_length_le_one
      · rw [← hTriple]
        exact List.infix_of_mem_flatten (List.mem_map_of_mem hp)
      · rw [← hw]
        have h1 : p.1 ++ p.2 <:+: (pieces.map (fun p => p.1 ++ p.2)).flatten :=
          List.infix_of_mem_flatten (List.mem_map_of_mem (f := fun p => p.1 ++ p.2) hp)
        have h2 : p.2 <:+: p.1 ++ p.2 := (List.suffix_append p.1 p.2).isInfix
        exact h2.trans (h1.trans (List.prefix_append _ tail).isInfix)
    have hsum : ((pieces.map Prod.snd).flatten).length ≤ pieces.length := by
      clear hTriple hw hB hlen
      induction pieces with
      | nil => simp
      | cons p ps ih =>
          have hp := hle p (List.mem_cons_self ..)
          have hr := ih (fun q hq => hle q (List.mem_cons_of_mem _ hq))
          simp only [List.map_cons, List.flatten_cons, List.length_append, List.length_cons]
          omega
    rw [hTriple] at hsum
    simp at hsum
    omega

/-- Every word inserted with two factors is also inserted with one. -/
theorem HughesNoGap.two_to_one {w : List (Fin 2)}
    (h2 : HughesNoGap.Ins HughesNoGap.srcLang HughesNoGap.baseLang 2 w) :
    HughesNoGap.Ins HughesNoGap.srcLang HughesNoGap.baseLang 1 w := by
  have h2' := h2
  obtain ⟨pieces, tail, hlen, hA, hB, hw⟩ := h2
  have oneOfMem : ∀ {v : List (Fin 2)}, v ∈ HughesNoGap.baseLang →
      HughesNoGap.Ins HughesNoGap.srcLang HughesNoGap.baseLang 1 v := by
    intro v hv
    refine ⟨[([], [])], v, rfl, Or.inl rfl, by simpa using hv, by simp⟩
  rcases hA with hEmpty | hTriple
  · rw [HughesNoGap.flatten_of_empty_source pieces hEmpty] at hw
    rw [hw] at hB
    exact oneOfMem hB
  · obtain ⟨hb0, hb1, _⟩ := hB
    have c0 := HughesNoGap.count_insert 0 pieces tail
    have c1 := HughesNoGap.count_insert 1 pieces tail
    rw [hw, hTriple] at c0 c1
    simp only [List.count_append] at c0 c1 hb0 hb1
    have t0 : ([1, 1, 1] : List (Fin 2)).count 0 = 0 := by decide
    have t1 : ([1, 1, 1] : List (Fin 2)).count 1 = 3 := by decide
    rw [t0] at c0
    rw [t1] at c1
    rcases hb1 with h | h | h
    · by_cases hAlt : w = ([1, 0, 1, 0, 1] : List (Fin 2))
      · subst hAlt
        have := HughesNoGap.alt_needs_three h2'
        omega
      · exact oneOfMem ⟨by omega, by omega, hAlt⟩
    · by_cases hAlt : w = ([1, 0, 1, 0, 1] : List (Fin 2))
      · subst hAlt
        have := HughesNoGap.alt_needs_three h2'
        omega
      · exact oneOfMem ⟨by omega, by omega, hAlt⟩
    · have hInf : [1, 1, 1] <:+: w := by
        by_contra hn
        have := HughesNoGap.ones_bound w hn
        omega
      obtain ⟨p, s, hps⟩ := hInf
      rw [← hps]
      have d0 : (p ++ s).count 0 = 2 := by
        rw [← hps] at c0
        simp [List.count_append] at c0 ⊢
        omega
      have d1 : (p ++ s).count 1 = 6 := by
        rw [← hps] at c1
        simp [List.count_append] at c1 ⊢
        omega
      refine ⟨[(p, [1, 1, 1])], s, rfl, Or.inr rfl, ?_, by simp⟩
      refine ⟨by simpa using d0, Or.inr (Or.inr (by simpa using d1)), ?_⟩
      intro hAlt
      simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil,
        List.append_nil] at hAlt
      rw [hAlt] at d1
      exact absurd d1 (by decide)

/-! Transport of the witness along a letter embedding. -/

/-- Membership in an inserted word comes from the source word or the base word. -/
theorem HughesNoGap.mem_insert {α : Type} {x : α} :
    ∀ (pieces : List (List α × List α)) (tail : List α),
      x ∈ (pieces.map (fun p => p.1 ++ p.2)).flatten ++ tail →
        x ∈ (pieces.map Prod.snd).flatten ∨ x ∈ (pieces.map Prod.fst).flatten ++ tail
  | [], tail => by simp
  | p :: pieces, tail => by
      have ih := HughesNoGap.mem_insert (x := x) pieces tail
      simp only [List.map_cons, List.flatten_cons, List.mem_append] at ih ⊢
      tauto

/-- Insertion commutes with renaming letters. -/
theorem HughesNoGap.ins_map {α β : Type} (f : β → α) {A B : Set (List β)} {k : Nat}
    {w : List β} (h : HughesNoGap.Ins A B k w) :
    HughesNoGap.Ins (List.map f '' A) (List.map f '' B) k (w.map f) := by
  obtain ⟨pieces, tail, hlen, hA, hB, hw⟩ := h
  subst hw
  refine ⟨pieces.map (fun p => (p.1.map f, p.2.map f)), tail.map f, by simp [hlen],
    ⟨_, hA, ?_⟩, ⟨_, hB, ?_⟩, ?_⟩
  · simp [List.map_flatten, Function.comp_def]
  · simp [List.map_flatten, Function.comp_def]
  · simp [List.map_flatten, Function.comp_def]

/-- An insertion into renamed languages is a renamed insertion. -/
theorem HughesNoGap.ins_unmap {α β : Type} (f : β → α) (g : α → β) (hgf : ∀ i, g (f i) = i)
    {A B : Set (List β)} {k : Nat} {w : List α}
    (h : HughesNoGap.Ins (List.map f '' A) (List.map f '' B) k w) :
    HughesNoGap.Ins A B k (w.map g) ∧ (w.map g).map f = w := by
  obtain ⟨pieces, tail, hlen, ⟨u, hu, hu'⟩, ⟨v, hv, hv'⟩, hw⟩ := h
  subst hw
  have hgl : ∀ l : List β, (l.map f).map g = l := by
    intro l
    induction l with
    | nil => rfl
    | cons x l ih => simp only [List.map_cons, hgf, ih]
  constructor
  · refine ⟨pieces.map (fun p => (p.1.map g, p.2.map g)), tail.map g, by simp [hlen], ?_, ?_, ?_⟩
    · have e : ((pieces.map (fun p => (p.1.map g, p.2.map g))).map Prod.snd).flatten =
          ((pieces.map Prod.snd).flatten).map g := by
        simp [List.map_flatten, Function.comp_def]
      rw [e, ← hu', hgl]
      exact hu
    · have e : ((pieces.map (fun p => (p.1.map g, p.2.map g))).map Prod.fst).flatten ++
          tail.map g = ((pieces.map Prod.fst).flatten ++ tail).map g := by
        simp [List.map_flatten, Function.comp_def]
      rw [e, ← hv', hgl]
      exact hv
    · simp [List.map_flatten, Function.comp_def]
  · have hfix : ∀ x ∈ (pieces.map (fun p => p.1 ++ p.2)).flatten ++ tail, f (g x) = x := by
      intro x hx
      rcases HughesNoGap.mem_insert pieces tail hx with hx' | hx'
      · rw [← hu'] at hx'
        obtain ⟨i, -, rfl⟩ := List.mem_map.mp hx'
        rw [hgf]
      · rw [← hv'] at hx'
        obtain ⟨i, -, rfl⟩ := List.mem_map.mp hx'
        rw [hgf]
    rw [List.map_map]
    exact (List.map_congr_left (fun x hx => hfix x hx)).trans (List.map_id _)

/-- If `g` retracts a letter map `f`, the renamed witness languages have a gap. -/
theorem HughesNoGap.lift_not_free {α : Type} (f : Fin 2 → α) (g : α → Fin 2)
    (hgf : ∀ i, g (f i) = i) :
    ¬ HughesNoGap.Free (List.map f '' HughesNoGap.srcLang)
        (List.map f '' HughesNoGap.baseLang) := by
  intro hfree
  have alt3 : HughesNoGap.Ins HughesNoGap.srcLang HughesNoGap.baseLang 3
      ([1, 0, 1, 0, 1] : List (Fin 2)) :=
    ⟨[([], [1]), ([0], [1]), ([0], [1])], [], rfl, Or.inr rfl,
      ⟨by decide, Or.inl (by decide), by decide⟩, rfl⟩
  have h3 : HughesNoGap.Spec (List.map f '' HughesNoGap.srcLang)
      (List.map f '' HughesNoGap.baseLang) 3 := by
    refine ⟨by omega, _, HughesNoGap.ins_map f alt3, ?_⟩
    intro j hj hj3 hins
    have hback := (HughesNoGap.ins_unmap f g hgf hins).1
    have hround : (([1, 0, 1, 0, 1] : List (Fin 2)).map f).map g = [1, 0, 1, 0, 1] := by
      simp only [List.map_cons, List.map_nil, hgf]
    rw [hround] at hback
    have := HughesNoGap.alt_needs_three hback
    omega
  obtain ⟨-, w, hw2, hmin⟩ := hfree 3 h3 2 (by omega) (by omega)
  obtain ⟨hw', hfix⟩ := HughesNoGap.ins_unmap f g hgf hw2
  apply hmin 1 (by omega) (by omega)
  have h1 := HughesNoGap.ins_map f (HughesNoGap.two_to_one hw')
  rwa [hfix] at h1

/-- The answer to Problem Two: the implication holds over every alphabet. -/
theorem HughesNoGap.main (α : Type) :
    (∀ A B : Set (List α), A.Finite → B.Finite → HughesNoGap.Free A B) →
      ∀ A B : Set (List α), HughesNoGap.Free A B := by
  classical
  intro hfin
  by_cases h : ∃ a b : α, a ≠ b
  · obtain ⟨a, b, hab⟩ := h
    obtain ⟨f, g, hgf⟩ : ∃ (f : Fin 2 → α) (g : α → Fin 2), ∀ i, g (f i) = i := by
      refine ⟨fun i => if i = 1 then a else b, fun x => if x = a then 1 else 0, ?_⟩
      intro i
      rcases HughesNoGap.fin2 i with rfl | rfl
      · simp [Ne.symm hab]
      · simp
    exact absurd (hfin _ _ (HughesNoGap.langs_finite.1.image (List.map f))
      (HughesNoGap.langs_finite.2.image (List.map f))) (HughesNoGap.lift_not_free f g hgf)
  · have hα : ∀ a b : α, a = b := fun a b => by
      by_contra hne
      exact h ⟨a, b, hne⟩
    intro A B r hr q hq hqr
    have hr1 : r = 1 := by
      obtain ⟨hpos, w, hw, hmin⟩ := hr
      by_contra hne
      exact hmin 1 (by omega) (by omega) (HughesNoGap.ins_one_of_ins hα hw)
    obtain rfl : q = r := by omega
    exact hr

theorem wishpool_solution : wishpool_target_prop :=
  fun α _ => HughesNoGap.main α
