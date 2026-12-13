/-!
# Stage5_Forcing.lean: Cantor's Diagonal Barrier & Cohen's Binary Forcing Poset
Historical Lineage: Georg Cantor (1891), Paul J. Cohen (1963–1964), Scott & Solovay (1967)

1. Machine-checks Cantor's Diagonal Theorem (`cantor_no_surjection`): no countable
   discrete map `Nat → (Nat → Bool)` can surject onto the binary continuum `2^ℵ₀`.
2. Formalizes the Cohen forcing tree `Fn(ω, 2)` via finite binary conditions `List Bool`,
   proving partial-order laws, atomless incompatible branching (`cohen_poset_splits`),
   and filter exclusion across incompatible generic branches.
Zero `sorry`, zero external axioms.
-/

namespace ContinuumHypothesis.Stage5

/-- Surjectivity of a map `f : α → β`. -/
def Surjective {α β : Type} (f : α → β) : Prop :=
  ∀ b : β, ∃ a : α, f a = b

/-- Cantor's diagonal sequence constructed by flipping the n-th bit of the n-th function. -/
def cantorDiagonal (f : Nat → (Nat → Bool)) : Nat → Bool :=
  fun n => !(f n n)

/-- Helper: no boolean equals its own negation. -/
theorem bool_ne_not (b : Bool) : b ≠ !b := by
  cases b <;> decide

/-- [Theorem 5.1a]: Cantor's diagonal sequence differs from every enumerated sequence `f n`. -/
theorem cantor_diagonal_evades (f : Nat → (Nat → Bool)) (n : Nat) :
    f n ≠ cantorDiagonal f := by
  intro h_eq
  have h_at_n : f n n = cantorDiagonal f n := congrFun h_eq n
  exact bool_ne_not (f n n) h_at_n

/--
**[Theorem 5.1b] (Cantor's Diagonal Barrier, 1891)**:
No countable discrete indexing `Nat` (`ℵ₀`) can surject onto the binary continuum `Nat → Bool` (`2^ℵ₀`).
-/
theorem cantor_no_surjection : ¬ ∃ (f : Nat → (Nat → Bool)), Surjective f := by
  intro ⟨f, h_surj⟩
  obtain ⟨n, hn⟩ := h_surj (cantorDiagonal f)
  exact cantor_diagonal_evades f n hn

-- ============================================================================
-- Cohen Binary Forcing Poset P = Fn(ω, 2) (Finite Binary Conditions)
-- ============================================================================

/-- A finite binary forcing condition `p ∈ Fn(ω, 2)`. -/
abbrev CohenCond := List Bool

/--
`Extends q p` means `q` is a stronger forcing condition than `p` (`q ≤_P p` in Cohen's
notation, i.e., `p` is a prefix of `q`: `∃ t, p ++ t = q`).
-/
def Extends (q p : CohenCond) : Prop :=
  ∃ t : CohenCond, p ++ t = q

theorem extends_refl (p : CohenCond) : Extends p p :=
  ⟨[], List.append_nil p⟩

theorem extends_trans {r q p : CohenCond} (hrq : Extends r q) (hqp : Extends q p) :
    Extends r p := by
  obtain ⟨t1, ht1⟩ := hqp
  obtain ⟨t2, ht2⟩ := hrq
  refine ⟨t1 ++ t2, ?_⟩
  rw [← List.append_assoc, ht1, ht2]

theorem append_eq_self_nil : ∀ (p t : CohenCond), p ++ t = p → t = []
  | [], _, h => h
  | _ :: ps, t, h =>
    have h_tail : ps ++ t = ps := List.cons.inj h |>.2
    append_eq_self_nil ps t h_tail

theorem extends_antisymm {p q : CohenCond} (hpq : Extends p q) (hqp : Extends q p) :
    p = q := by
  obtain ⟨t1, ht1⟩ := hpq
  obtain ⟨t2, ht2⟩ := hqp
  have h_loop : q ++ (t1 ++ t2) = q := by
    rw [← List.append_assoc, ht1, ht2]
  have h_nil : t1 ++ t2 = [] := append_eq_self_nil q (t1 ++ t2) h_loop
  cases t1 with
  | nil =>
    rw [List.append_nil] at ht1
    exact ht1.symm
  | cons b bs =>
    nomatch h_nil

/-- Two conditions `p, q` are compatible (`p ∥ q`) if they admit a common strengthening `r`. -/
def Compat (p q : CohenCond) : Prop :=
  ∃ r : CohenCond, Extends r p ∧ Extends r q

/-- Two conditions are incompatible (`p ⊥ q`) if no single condition extends both. -/
def Incompat (p q : CohenCond) : Prop :=
  ¬ Compat p q

/-- Stage 5 Operator (`F_Cohen`): Left & right binary forcing extensions of condition `p`. -/
def branchLeft (p : CohenCond) : CohenCond := p ++ [false]
def branchRight (p : CohenCond) : CohenCond := p ++ [true]

theorem branchLeft_extends (p : CohenCond) : Extends (branchLeft p) p :=
  ⟨[false], rfl⟩

theorem branchRight_extends (p : CohenCond) : Extends (branchRight p) p :=
  ⟨[true], rfl⟩

/-- Left cancellation for list append: `p ++ u = p ++ v → u = v`. -/
theorem list_append_left_cancel : ∀ (p u v : CohenCond), p ++ u = p ++ v → u = v
  | [], _, _, h => h
  | _ :: ps, u, v, h => list_append_left_cancel ps u v (List.cons.inj h).2

/--
**[Theorem 5.2] (Atomless Splitting of the Cohen Forcing Poset)**:
Every finite condition `p` splits into two extensions `branchLeft p` and `branchRight p`
that are strictly incompatible (`branchLeft p ⊥ branchRight p`).
-/
theorem cohen_poset_splits (p : CohenCond) :
    Extends (branchLeft p) p ∧ Extends (branchRight p) p ∧ Incompat (branchLeft p) (branchRight p) := by
  refine ⟨branchLeft_extends p, branchRight_extends p, ?_⟩
  intro ⟨r, ⟨tL, htL⟩, ⟨tR, htR⟩⟩
  have h_eq : (p ++ [false]) ++ tL = (p ++ [true]) ++ tR := htL.trans htR.symm
  rw [List.append_assoc, List.append_assoc] at h_eq
  have h_cancel : false :: tL = true :: tR := list_append_left_cancel p (false :: tL) (true :: tR) h_eq
  have h_bit : false = true := (List.cons.inj h_cancel).1
  exact Bool.noConfusion h_bit

/-- A Forcing Filter `G` on `CohenCond`: non-empty, upward-closed (toward weaker prefixes), and pairwise compatible. -/
structure ForcingFilter where
  mem : CohenCond → Prop
  nonempty : ∃ p, mem p
  upward_closed : ∀ {q p}, mem q → Extends q p → mem p
  pairwise_compat : ∀ {p q}, mem p → mem q → Compat p q

/--
**[Theorem 5.3] (Filter Symmetry-Breaking / Branch Exclusion)**:
No consistent forcing filter `G` can simultaneously contain both `branchLeft p` and `branchRight p`.
-/
theorem filter_excludes_incompatible_split (G : ForcingFilter) (p : CohenCond) :
    ¬ (G.mem (branchLeft p) ∧ G.mem (branchRight p)) := by
  intro ⟨hL, hR⟩
  have h_compat : Compat (branchLeft p) (branchRight p) := G.pairwise_compat hL hR
  exact (cohen_poset_splits p).2.2 h_compat

end ContinuumHypothesis.Stage5
