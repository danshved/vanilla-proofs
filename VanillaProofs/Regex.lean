inductive Regex : Type where
| empty     : Regex                  -- Empty language
| singleton : Char → Regex           -- A single word with a single character
| union     : Regex → Regex → Regex  -- Set-theoretic union
| append    : Regex → Regex → Regex  -- Concatenation
| kleene    : Regex → Regex          -- Kleene star

namespace Regex

-- infixl:65 " ∪ " => Union.union
instance unionInst : Union Regex where
  union := Regex.union

-- infixl:65 " ++ " => HAppend.hAppend
instance hAppendInst : HAppend Regex Regex Regex where
  hAppend := Regex.append

postfix:75 "*" => Regex.kleene

/-
A value `t : Match s r` is a witness to the fact that the string `s` matches the
regular expression `r`. It is essentially a parse tree. If `s` doesn't match `r`
then the type `Match s r` is uninhabited. Othewise it contains one or more ways
in which `s` matches `r`.
-/
inductive Match : String → Regex → Type where
| singleton  : Match (String.singleton c) (Regex.singleton c)
| unionLeft  : Match s r → Match s (r ∪ r')
| unionRight : Match s r → Match s (r' ∪ r)
| append     : Match s r → Match s' r' → Match (s ++ s') (r ++ r')
| kleeneNil  : Match "" (r*)
| kleeneCons : Match s r → Match s' (r*) → Match (s ++ s') (r*)

inductive Matches (s : String) (r : Regex) : Prop where
| intro : Match s r → Matches s r

infixl:50 " =~ " => Matches

/-
Trivial facts about `=~`. These are here for two reasons:

1. Help deal with the fact that `Matches` wraps `Match`. We don't want to constantly
pack and unpack this in our proofs, so we deal with it in lemmas like
`matches_union_right`.

2. Sanity-check our definition of the relation `=~`. Theorems like `matches_kleene_iff`,
characterize it using more math-like language, as opposed to the computer-sciency
definition above with `inductive` types.
-/

theorem not_matches_empty (s : String) : ¬ (s =~ .empty) :=
  fun h ↦ nomatch h

theorem matches_singleton (c : Char) :
    (String.singleton c) =~ (Regex.singleton c) :=
  .intro .singleton

theorem eq_of_matches_singleton {c : Char} {s : String}
    (h : s =~ Regex.singleton c) : s = String.singleton c :=
  match h with
  | .intro h => match h with
      | .singleton => rfl

theorem matches_union_left {s : String} {r r' : Regex} (h : s =~ r) :
    s =~ r ∪ r' :=
  match h with
  | .intro h => .intro <| .unionLeft h

theorem matches_union_right {s : String} {r r' : Regex} (h : s =~ r) :
    s =~ r' ∪ r :=
  match h with
  | .intro h => .intro <| .unionRight h

theorem matches_or_matches_of_matches_union {s : String} {r r' : Regex}
    (h : s =~ r ∪ r') : s =~ r ∨ s =~ r' :=
  match h with
  | .intro (.unionLeft m) => .inl <| .intro m
  | .intro (.unionRight m) => .inr <| .intro m

theorem matches_append {s s' : String} {r r' : Regex}
    (h : s =~ r) (h' : s' =~ r') : s ++ s' =~ r ++ r' :=
  match h, h' with
  | .intro h, .intro h' => .intro <| .append h h'

theorem exists_matches_of_matches_append {s : String} {r₁ r₂ : Regex}
    (h : s =~ r₁ ++ r₂) : ∃ s₁ s₂, s = s₁ ++ s₂ ∧ s₁ =~ r₁ ∧ s₂ =~ r₂ :=
  match h with
  | .intro h => match h with
      | .append (s := s₁) (s' := s₂) m₁ m₂ => ⟨s₁, s₂, rfl, .intro m₁, .intro m₂⟩

theorem matches_kleene_nil (r : Regex) : "" =~ r* :=
  .intro .kleeneNil

theorem matches_kleene_cons {r : Regex} {s s' : String}
  (h : s =~ r) (h' : s' =~ r*) : s ++ s' =~ r* :=
  match h, h' with
  | .intro h, .intro h' => .intro <| .kleeneCons h h'

def _root_.List.forall {α : Type} (p : α → Prop) : List α → Prop
| .nil => True
| .cons a as => p a ∧ List.forall p as

theorem String.join_cons (s : String) (ss : List String) :
    String.join (s :: ss) = s ++ String.join ss := by
  rw [String.join, String.join, List.foldl_cons, String.empty_append]
  induction ss generalizing s with
  | nil =>
      rw [List.foldl_nil, List.foldl_nil, String.append_empty]
  | cons s' ss ih =>
      rw [List.foldl_cons, List.foldl_cons, String.empty_append, ih (s ++ s'), ih s',
          String.append_assoc]

theorem matches_kleene {r : Regex} {ss : List String}
    (h : ss.forall (· =~ r)) : String.join ss =~ r* := by
  induction ss with
  | nil => exact matches_kleene_nil r
  | cons s ss ih =>
      exact String.join_cons s ss ▸ matches_kleene_cons h.1 (ih h.2)

theorem exists_matches_of_matches_kleene' {r : Regex} {s : String}
    (m : Regex.Match s (r*)) :
    ∃ ss, s = String.join ss ∧ ss.forall (· =~ r) :=
  match m with
  | .kleeneNil => Exists.intro [] ⟨rfl, True.intro⟩
  | .kleeneCons (s := s) (s' := s') m m' => by
      obtain ⟨ss', rfl, h⟩ := exists_matches_of_matches_kleene' m'
      exact ⟨(s :: ss'), (String.join_cons s ss').symm, ⟨Regex.Matches.intro m, h⟩⟩

theorem exists_matches_of_matches_kleene {r : Regex} {s : String} (h : s =~ r*) :
    ∃ ss, s = String.join ss ∧ ss.forall (· =~ r) :=
  match h with | .intro h => exists_matches_of_matches_kleene' h



/-
This completes our sanity check for the definition of `=~`. For any `r : Regex`
we can consider the corresponding language `{ s : String | s =~ r }`. The theorems
below show that `Regex` constructors have the expected meaning for these
languages.
-/

theorem matches_empty_iff {s : String} : s =~ empty ↔ False where
  mp := not_matches_empty s
  mpr := False.elim

theorem matches_singleton_iff {s : String} {c : Char} :
    s =~ Regex.singleton c ↔ s = String.singleton c where
  mp := eq_of_matches_singleton
  mpr h := h ▸ matches_singleton c

theorem matches_union_iff {s : String} {r₁ r₂ : Regex} :
    s =~ r₁ ∪ r₂ ↔ s =~ r₁ ∨ s =~ r₂ where
  mp := matches_or_matches_of_matches_union
  mpr h := Or.elim h matches_union_left matches_union_right

theorem matches_append_iff {s : String} {r₁ r₂ : Regex} :
    s =~ r₁ ++ r₂ ↔ ∃ s₁ s₂, s = s₁ ++ s₂ ∧ s₁ =~ r₁ ∧ s₂ =~ r₂ where
  mp := exists_matches_of_matches_append
  mpr := fun ⟨_, _, h, h₁, h₂⟩ ↦ h ▸ matches_append h₁ h₂

theorem matches_kleene_iff {s : String} {r : Regex} :
    s =~ r* ↔ ∃ ss, s = String.join ss ∧ ss.forall (· =~ r) where
  mp := exists_matches_of_matches_kleene
  mpr := fun ⟨_, h, h'⟩ ↦ h ▸ matches_kleene h'



/-
An algorithm for deciding `=~`.

First we present `bMatches`. It doesn't have optimal performance, but is easy
to follow and demonstrates the concepts involved more clearly.

Later we present `fastBMatches`, which has O(m * n) time complexity and
O(m + n) memory usage, where `m` is the size of the `Regex` and `n` is the
length of the string.

We prove that both algorithms behave the same way (see `fastBMatches_eq`). We
also prove soundness and completeness, i.e. that they return `true` if and
only if the string matches the regular expression (`fastBMatches_eq_true_iff`).

(*) The O(m + n) memory bound is theoretical, assuming perfect memory management
from Lean. More work is probably needed to achieve this in practice, and
especially to have `fastBMatches` not do any memory allocation at all after
the initialization stage.
-/

inductive MultiState : Regex → Type where
| empty     : MultiState .empty
| singleton : (hasStart hasMatch : Bool) → MultiState (.singleton c)
| union     : MultiState r₁ → MultiState r₂ → MultiState (r₁ ∪ r₂)
| append    : MultiState r₁ → MultiState r₂ → MultiState (r₁ ++ r₂)
| kleene    : (hasMatch : Bool) → MultiState r → MultiState (r*)
deriving Repr

namespace MultiState

def void : (r : Regex) → MultiState r
| .empty => empty
| .singleton _ => singleton false false
| .union r₁ r₂ => union (void r₁) (void r₂)
| .append r₁ r₂ => append (void r₁) (void r₂)
| .kleene r => kleene false (void r)

def join : MultiState r → MultiState r → MultiState r
| empty, empty => empty
| singleton s m, singleton s' m' => singleton (s || s') (m || m')
| union s₁ s₂, union s₁' s₂' => union (s₁.join s₁') (s₂.join s₂')
| append s₁ s₂, append s₁' s₂' => append (s₁.join s₁') (s₂.join s₂')
| kleene b s, kleene b' s' => kleene (b || b') (s.join s')

scoped infixl:65 " || " => join

def guard (b : Bool) (s : MultiState r) := if b then s else void r

scoped infixr:75 " ?? " => guard

def ok : MultiState r → Bool
| .empty => false
| .singleton _ b => b
| .union s₁ s₂ => s₁.ok || s₂.ok
| .append _ s₂ => s₂.ok
| .kleene b _ => b

def init : (r : Regex) → MultiState r
| .empty => .empty
| .singleton _ => .singleton (hasStart := true) (hasMatch := false)
| .union r₁ r₂ => .union (init r₁) (init r₂)
| .append r₁ r₂ =>
    let s := init r₁
    .append s (s.ok ?? init r₂)
| .kleene r => .kleene true (void r)

def step (s : MultiState r) (c : Char) : MultiState r :=
  match s with
  | empty =>
      empty
  | singleton (c := c') (hasStart := s) .. =>
      singleton (hasStart := false) (hasMatch := s && (c == c'))
  | union s₁ s₂ =>
      union (s₁.step c) (s₂.step c)
  | append s₁ s₂ =>
      let s₁ := s₁.step c
      append s₁ (s₂.step c || s₁.ok ?? init _)
  | kleene b s =>
      let s := (s || b ?? init _).step c
      kleene s.ok s

def run (s : MultiState r) (cs : String) : MultiState r :=
  List.foldl step s cs.toList

/-
Checks whether a string matches a regular expression. The letter 'b' stands
for `Bool` to emphasize the difference between this function and the
predicate `Matches`, which takes values in `Prop`. We prove that these are
"the same thing" in `bMatches_eq_true_iff`.
-/
def bMatches (cs : String) (r : Regex) : Bool :=
  ((init r).run cs).ok

end MultiState
end Regex



/- Various string helpers used in the proofs. -/

namespace String

def pushl (c : Char) (cs : String) : String := .mk (c :: cs.data)

theorem pushl_inj {c c' : Char} {cs cs' : String} (h : pushl c cs = pushl c' cs') :
    c = c' ∧ cs = cs' := by
  have h := List.cons.inj <| congrArg String.data h
  exact ⟨h.1, congrArg String.mk h.2⟩

theorem pushl_append (a : Char) (as bs : String) :
    pushl a (as ++ bs) = pushl a as ++ bs := rfl

theorem push_append (as : String) (b : Char) (bs : String) :
    (as.push b) ++ bs = as ++ pushl b bs := by
  exact String.append_assoc as (.singleton b) bs

theorem append_push (as bs : String) (b : Char) : (as ++ bs).push b = as ++ bs.push b := by
  exact congrArg String.mk <| List.append_assoc as.data bs.data [b]

theorem empty_push (c : Char) : "".push c = pushl c "" := rfl

theorem singleton_eq_pushl_empty (c : Char) : singleton c = pushl c "" := rfl

theorem pushl_push_assoc (a b : Char) (as : String) :
    (pushl a as).push b = pushl a (as.push b) := by
  simp only [push, pushl, List.cons_append]

/--
Induction on strings "removing characters on the left", similar to the usual
induction on lists. This is convenient to prove things about `run`
since it takes a `String`.
 -/
theorem ind_left {motive : String → Prop} :
    (empty : motive "") →
    (pushl : ∀ c cs, (ih : motive cs) → motive (.pushl c cs)) →
    ∀ cs, motive cs :=
  fun e p cs ↦ @List.rec Char (fun l ↦ motive (.mk l)) e (fun h t ih ↦ p h (.mk t) ih) cs.data

/--
Convenient variation on 'ind_left'. The induction hypothesis states that the
predicate holds for *all* proper suffixes of the current string, not just the
one obtained by removing the first character.
-/
theorem ind_left' {motive : String → Prop} :
    (empty : motive "") →
    (pushl : ∀ c cs, (ih : ∀ {cs₁ cs₂}, cs = cs₁ ++ cs₂ → motive cs₂) → motive (.pushl c cs)) →
    ∀ cs, motive cs := by
  intro e p cs
  have prop : ∀ {cs₁ cs₂}, cs = cs₁ ++ cs₂ → motive cs₂ := by
    induction cs using String.ind_left with
    | empty =>
        intro cs₁ cs₂ h
        cases cs₁ using String.ind_left with
        | empty => exact (String.empty_append _ ▸ h) ▸ e
        | pushl c cs₁ => nomatch congrArg (String.data) h
    | pushl c cs ih =>
        intro cs₁ cs₂ h
        cases cs₁ using String.ind_left with
        | empty => exact (String.empty_append _ ▸ h) ▸ p c cs ih
        | pushl c' cs₁ => exact ih (String.pushl_inj <| String.pushl_append c' cs₁ cs₂ ▸ h).2
  exact prop (String.empty_append cs).symm

/--
Induction on strings "removing characters on the right".
-/
theorem ind_right {motive : String → Prop} :
    (empty : motive "") →
    (push : ∀ cs c, (ih : motive cs) → motive (cs.push c)) →
    ∀ cs, motive cs := by
  intro e p cs
  cases cs with | mk data =>
  rw [← List.reverse_reverse data]
  induction data.reverse with
  | nil => exact e
  | cons c cs ih =>
      rw [List.reverse_cons]
      exact p (.mk cs.reverse) c ih

end String



namespace Regex.MultiState

theorem join_void (s : MultiState r) : (s || void r) = s := by
  induction s <;> simp only [*, join, void, Bool.or_false]

theorem void_join (s : MultiState r) : (void r || s) = s := by
  induction s <;> simp only [*, join, void, Bool.false_or]

theorem join_comm (a b : MultiState r) : (a || b) = (b || a) := by
  induction a <;> cases b <;> simp only [*, join, Bool.or_comm]

theorem join_assoc (a b c : MultiState r) : ((a || b) || c) = (a || (b || c)) := by
  induction a <;> cases b <;> cases c <;> simp only [*, join, Bool.or_assoc]

theorem join_right_comm (a b c : MultiState r) : ((a || b) || c) = ((a || c) || b) := by
  rw [join_assoc, join_assoc, join_comm b c]

theorem join_self (s : MultiState r) : (s || s) = s := by
  induction s <;> simp only [*, join, Bool.or_self]

theorem true_guard (s : MultiState r) : (true ?? s) = s := by
  rw [guard, if_pos rfl]

theorem false_guard (s : MultiState r) : (false ?? s) = void r := by
  rw [guard, if_neg Bool.false_ne_true]

theorem or_guard (a b : Bool) (s : MultiState r) : (a || b) ?? s = (a ?? s) || (b ?? s) := by
  cases a <;> cases b <;>
  simp only [false_guard, true_guard, void_join, join_void, join_self, Bool.or_false, Bool.or_true]

theorem guard_void (r : Regex) (b : Bool) : (b ?? void r) = void r := by
  cases b <;> simp only [false_guard, true_guard]

theorem void_ok (r : Regex) : (void r).ok = false := by
  induction r <;> simp only [*, void, ok, Bool.or_self]

theorem join_ok (s₁ s₂ : MultiState r) : (s₁ || s₂).ok = (s₁.ok || s₂.ok) := by
  induction s₁ <;> cases s₂ <;>
  simp only [*, join, ok, Bool.or_self, ← Bool.or_assoc, Bool.or_right_comm]

theorem guard_ok (b : Bool) (s : MultiState r) : (b ?? s).ok = (b && s.ok) := by
  cases b <;> simp only [false_guard, true_guard, Bool.false_and, Bool.true_and, void_ok]

theorem void_step (c : Char) (r : Regex) : (void r).step c = void r := by
  induction r <;> simp only [*, step, void_ok, Bool.false_and, void, false_guard, void_join]

theorem join_step (c : Char) (s₁ s₂ : MultiState r) :
    (s₁ || s₂).step c = s₁.step c || s₂.step c := by
  induction r <;> cases s₁ <;> cases s₂ <;>
  simp only [*, join, step, Bool.and_or_distrib_right, Bool.or_false, ← join_assoc,
      join_right_comm, join_ok, or_guard, ← Bool.or_assoc, Bool.or_right_comm]

theorem guard_step (b : Bool) (s : MultiState r) (c : Char) :
    (b ?? s).step c =  b ?? (s.step c) := by
  cases b <;> simp only [false_guard, true_guard, void_step]

theorem run_empty (s : MultiState r) : s.run "" = s := rfl

theorem run_pushl (s : MultiState r) (c : Char) (cs : String) :
    s.run (.pushl c cs) = (s.step c).run cs := by
  rw [run, run, String.pushl, String.toList, String.toList, List.foldl]

theorem run_push (s : MultiState r) (cs : String) (c : Char) :
    s.run (cs.push c) = (s.run cs).step c := by
  induction cs using String.ind_left generalizing s <;>
  simp only [*, String.empty_push, run_empty, run_pushl, String.pushl_push_assoc]

theorem run_append (s : MultiState r) (cs₁ cs₂ : String) :
    s.run (cs₁ ++ cs₂) = (s.run cs₁).run cs₂ := by
  induction cs₂ using String.ind_right <;>
  simp only [*, String.append_empty, run_empty, ← String.append_push, run_push]

theorem void_run (r : Regex) (cs : String) : (void r).run cs = void r := by
  induction cs using String.ind_right <;> simp only [*, run_empty, run_push, void_step]

theorem join_run (s₁ s₂ : MultiState r) (cs : String) :
    (s₁ || s₂).run cs = s₁.run cs || s₂.run cs := by
  induction cs using String.ind_right <;> simp only [*, run_empty, run_push, join_step]

theorem guard_run (b : Bool) (s : MultiState r) (cs : String) :
    (b ?? s).run cs = b ?? (s.run cs) := by
  cases b <;> simp only [false_guard, true_guard, void_run]



theorem bMatches_singleton (c : Char) : bMatches (.singleton c) (.singleton c) = true := by
  rw [bMatches, init, String.singleton_eq_pushl_empty, run_pushl, run_empty, step, ok,
      Bool.true_and, beq_self_eq_true]

theorem eq_of_bMatches_singleton {c : Char} {cs : String} (h : bMatches cs (.singleton c) = true) :
    cs = .singleton c := by
  cases cs using String.ind_left with
  | empty =>
      rw [bMatches, run_empty, init, ok] at h
      nomatch h
  | pushl c' cs => cases cs using String.ind_left with
      | empty =>
          rw [bMatches, run_pushl, run_empty, init, step, Bool.true_and, ok, beq_iff_eq] at h
          rw [h, String.singleton_eq_pushl_empty]
      | pushl c'' cs =>
          rw [bMatches, run_pushl, run_pushl, init, step, step, Bool.false_and,
              show (singleton false false = void _) from rfl, void_run, void_ok] at h
          nomatch h



theorem init_union_run (l r : Regex) (cs : String) :
    (init (l ∪ r)).run cs = ((init l).run cs).union ((init r).run cs) := by
  induction cs using String.ind_right with
  | empty => rfl
  | push cs c ih => rw [run_push, run_push, run_push, ih, step]

theorem bMatches_union_eq (l r : Regex) (cs : String) :
    bMatches cs (l ∪ r) = (bMatches cs l || bMatches cs r) := by
  rw [bMatches, bMatches, bMatches, init_union_run, ok]



def appendBase (l r : Regex) (cs : String) : MultiState (l ++ r) :=
  ((init l).run cs).append (void r)

def appendPiece (l r : Regex) (cs cs' : String) : MultiState (l ++ r) :=
  ((void l).append (bMatches cs l ?? (init r))).run cs'

def appendPartial (l r : Regex) (cs cs' : String) : MultiState (l ++ r):=
  let s := (init l).run cs
  (s.append (s.ok ?? init r)).run cs'

theorem init_append_run (l r : Regex) : (init (l ++ r)).run cs = appendPartial l r "" cs := by
  simp only [init, appendPartial, run_empty]

theorem appendPartial_empty (l r : Regex) (cs : String) :
    appendPartial l r cs "" = appendBase l r cs || appendPiece l r cs "" := by
  simp only [appendPartial, appendBase, appendPiece, run_empty, join, join_void, bMatches, void_join]

theorem appendPartial_pushl (l r : Regex) (cs : String) (c : Char) (cs' : String) :
    appendPartial l r cs (.pushl c cs') =
    appendPartial l r (cs.push c) cs' || appendPiece l r cs (.pushl c cs') := by
  simp only [appendPartial, appendPiece, run_pushl, step, join_comm, run_push, appendPiece, bMatches,
      void_step, void_ok, false_guard, join_void, ← join_run, join]

theorem appendBase_ok (l r : Regex) (cs : String) : (appendBase l r cs).ok = false := by
  rw [appendBase, ok, void_ok]

theorem appendPiece_eq (l r : Regex) (cs cs' : String) :
    appendPiece l r cs cs' = (void l).append (bMatches cs l ?? (init r).run cs') := by
  rw [appendPiece]
  induction cs' using String.ind_right <;>
  simp only [*, run_empty, run_push, step, void_step, void_ok, false_guard, join_void, guard_step]

theorem appendPiece_ok (l r : Regex) (cs cs' : String) :
    (appendPiece l r cs cs').ok = (bMatches cs l && bMatches cs' r) := by
  rw [appendPiece_eq, ok, guard_ok, bMatches, bMatches]

theorem appendPartial_ok_of_bMatches {l r : Regex} {cs₁ cs₂ cs₃ : String}
    (hl : bMatches (cs₁ ++ cs₂) l = true) (hr : bMatches cs₃ r = true) :
    (appendPartial l r cs₁ (cs₂ ++ cs₃)).ok = true := by
  induction cs₂ using String.ind_left generalizing cs₁ with
  | empty =>
      rw [String.append_empty] at hl
      cases cs₃ using String.ind_left <;>
      simp only [appendPartial_empty, appendPartial_pushl, join_ok, appendPiece_ok,
          String.empty_append, Bool.and_true, Bool.or_true, hl, hr]
  | pushl c cs₂ ih =>
      rw [← String.push_append] at hl
      rw [← String.pushl_append, appendPartial_pushl, join_ok, ih hl, Bool.true_or]

theorem exists_bMatches_of_appendPartial_ok {l r : Regex} {as bs : String}
    (h : (appendPartial l r as bs).ok) :
    ∃ bs₁ bs₂, bs = bs₁ ++ bs₂ ∧ bMatches (as ++ bs₁) l = true ∧ bMatches bs₂ r = true := by
  induction bs using String.ind_left generalizing as with
  | empty =>
      rw [appendPartial_empty, join_ok, appendBase_ok, Bool.false_or, appendPiece_ok,
          Bool.and_eq_true_iff, ← String.append_empty as] at h
      exact ⟨"", "", rfl, h⟩
  | pushl b bs ih =>
      rw [appendPartial_pushl, join_ok, Bool.or_eq_true_iff] at h
      cases h with
      | inl h =>
          obtain ⟨bs₁, bs₂, rfl, h, h'⟩ := ih h
          exact ⟨.pushl b bs₁, bs₂, rfl, String.push_append _ _ _ ▸ h, h'⟩
      | inr h =>
          rw [appendPiece_ok, Bool.and_eq_true_iff] at h
          exact ⟨"", .pushl b bs, rfl, String.append_empty _ ▸ h.1, h.2⟩

theorem bMatches_append {l r : Regex} {cs cs' : String}
    (h : bMatches cs l = true) (h' : bMatches cs' r = true) :
    bMatches (cs ++ cs') (l ++ r) = true := by
  rw [← String.empty_append cs] at h
  rw [bMatches, init_append_run, appendPartial_ok_of_bMatches h h']

theorem exists_bMatches_of_bMatches_append {cs : String} {l r : Regex}
    (h : bMatches cs (l ++ r) = true) :
    ∃ cs₁ cs₂, cs = cs₁ ++ cs₂ ∧ bMatches cs₁ l = true ∧ bMatches cs₂ r = true := by
  rw [bMatches, init_append_run] at h
  exact exists_bMatches_of_appendPartial_ok h



def kleeneBase (r : Regex) (c : Char) (cs : String) : MultiState (r*) :=
  kleene false <| (init r).run (.pushl c cs)

def kleenePiece (r : Regex) (c : Char) (cs cs' : String) : MultiState (r*) :=
  bMatches (.pushl c cs) r ?? (init _).run cs'

def kleenePartial (r : Regex) (c : Char) (cs cs' : String) : MultiState (r*) :=
  let s := (init r).run (.pushl c cs)
  (kleene s.ok s).run cs'

theorem init_kleene_run (r : Regex) (c : Char) (cs : String) :
    (init (r*)).run (.pushl c cs) = kleenePartial r c "" cs := by
  simp only [init, run_pushl, step, true_guard, void_join, kleenePartial, run_empty]

theorem kleenePartial_empty (r : Regex) (c : Char) (cs : String) :
    kleenePartial r c cs "" = kleeneBase r c cs || kleenePiece r c cs "" := by
  simp only [kleenePartial, kleeneBase, kleenePiece, run_pushl, run_empty, init, bMatches]
  cases (((init r).step c).run cs).ok <;>
  simp only [false_guard, true_guard, join_void, join, Bool.false_or]

theorem guard_kleene (g b : Bool) (s : MultiState r) :
    g ?? kleene b s = kleene (g && b) (g ?? s) := by
  cases g <;> simp only [false_guard, true_guard, Bool.false_and, Bool.true_and, void]

theorem kleenePartial_pushl (r : Regex) (c : Char) (cs : String) (c' : Char) (cs' : String) :
    kleenePartial r c cs (.pushl c' cs') =
    kleenePartial r c (cs.push c') cs' || kleenePiece r c cs (.pushl c' cs') := by
  simp only [kleenePartial, run_pushl, step, join_step, guard_step, join_ok, guard_ok, run_push,
    kleenePiece, bMatches, init, true_guard, void_join, ← guard_run, guard_kleene, ← join_run, join]

theorem kleeneBase_ok (r : Regex) (c : Char) (cs : String) :
    (kleeneBase r c cs).ok = false := rfl

theorem kleenePiece_ok (r : Regex) (c : Char) (cs cs' : String) :
    (kleenePiece r c cs cs').ok = (bMatches (.pushl c cs) r && bMatches cs' (r*)) := by
  rw [kleenePiece, guard_ok, bMatches, bMatches]

theorem kleenePartial_ok_of_bMatches {r : Regex} {c : Char} {cs₁ cs₂ cs₃ : String}
    (h : bMatches (.pushl c cs₁ ++ cs₂) r) (h' : bMatches cs₃ (r*)) :
    (kleenePartial r c cs₁ (cs₂ ++ cs₃)).ok = true := by
  induction cs₂ using String.ind_left generalizing cs₁ with
  | empty =>
      rw [String.append_empty] at h
      cases cs₃ using String.ind_left with
      | empty =>
          rw [String.append_empty, kleenePartial_empty, join_ok, kleenePiece_ok, h, h',
              Bool.true_and, Bool.or_true]
      | pushl c' cs₃ =>
          rw [String.empty_append, kleenePartial_pushl, join_ok, kleenePiece_ok, h, h',
              Bool.true_and, Bool.or_true]
  | pushl c' cs₂ ih =>
      rw [← String.push_append, String.pushl_push_assoc] at h
      rw [← String.pushl_append, kleenePartial_pushl, join_ok, ih h, Bool.true_or]

theorem exists_bMatches_of_kleenePartial_ok {r : Regex} {c : Char} {as bs : String}
    (h : (kleenePartial r c as bs).ok = true) :
    ∃ bs₁ bs₂, bs = bs₁ ++ bs₂ ∧
      bMatches (.pushl c as ++ bs₁) r = true ∧ bMatches bs₂ (r*) = true := by
  induction bs using String.ind_left generalizing as with
  | empty =>
      rw [kleenePartial_empty, join_ok, kleeneBase_ok, Bool.false_or,
          kleenePiece_ok, Bool.and_eq_true_iff] at h
      exact ⟨"", "", String.append_empty "", String.append_empty _ ▸ h.1, h.2⟩
  | pushl b bs ih =>
      rw [kleenePartial_pushl, join_ok, Bool.or_eq_true_iff] at h
      cases h with
      | inl h =>
          obtain ⟨bs₁, bs₂, rfl, h, h'⟩ := ih h
          rw [← String.pushl_push_assoc, String.push_append] at h
          exact ⟨.pushl b bs₁, bs₂, rfl, h, h'⟩
      | inr h =>
          rw [kleenePiece_ok, Bool.and_eq_true_iff] at h
          exact ⟨"", .pushl b bs, String.empty_append _, String.append_empty _ ▸ h.1, h.2⟩

theorem bMatches_kleene {r : Regex} {cs cs' : String} (h : bMatches cs r = true)
    (h' : bMatches cs' (r*) = true) : bMatches (cs ++ cs') (r*) = true:= by
  cases cs using String.ind_left with
  | empty => exact h'
  | pushl c cs =>
      rw [← String.empty_append cs, String.pushl_append] at h
      rw [bMatches, ← String.pushl_append, init_kleene_run, kleenePartial_ok_of_bMatches h h']

-- TODO: make the order `cs₁ ++ cs₂ = cs` here and everywhere.
theorem exists_bMatches_of_bMatches_kleene {r : Regex} {c : Char} {cs : String}
    (h : bMatches (.pushl c cs) (r*)) :
    ∃ cs₁ cs₂, cs = cs₁ ++ cs₂ ∧ bMatches (.pushl c cs₁) r = true ∧ bMatches cs₂ (r*) = true := by
  rw [bMatches, init_kleene_run] at h
  exact exists_bMatches_of_kleenePartial_ok h



theorem bMatches_eq_true_of_matches {cs : String} {r : Regex} (h : cs =~ r) :
    bMatches cs r = true := by
  cases h with | intro m =>
  induction m with
  | singleton             => exact bMatches_singleton _
  | unionLeft m ih        => rw [bMatches_union_eq, ih, Bool.true_or]
  | unionRight m ih       => rw [bMatches_union_eq, ih, Bool.or_true]
  | append _ _ ihl ihr    => exact bMatches_append ihl ihr
  | kleeneNil             => rfl
  | kleeneCons _ _ ih ih' => exact bMatches_kleene ih ih'

theorem matches_of_bMatches_eq_true {cs : String} {r : Regex} (h : bMatches cs r = true) :
    cs =~ r := by
  induction r generalizing cs with
  | empty =>
      rw [bMatches, (by rfl : init .empty = void .empty), void_run, void_ok] at h
      nomatch h
  | singleton c =>
      rw [eq_of_bMatches_singleton h]
      exact matches_singleton c
  | union l r ihl ihr =>
      rw [show l.union r = l ∪ r from rfl, bMatches_union_eq l r cs, Bool.or_eq_true_iff] at h
      exact Or.elim h (matches_union_left ∘ ihl) (matches_union_right ∘ ihr)
  | append l r ihl ihr =>
      obtain ⟨cs₁, cs₂, rfl, hl, hr⟩ := exists_bMatches_of_bMatches_append h
      exact matches_append (ihl hl) (ihr hr)
  | kleene r ih =>
      induction cs using String.ind_left' with
      | empty => exact matches_kleene_nil r
      | pushl c cs ih' =>
          obtain ⟨cs₁, cs₂, rfl, h, h'⟩ := exists_bMatches_of_bMatches_kleene h
          rw [String.pushl_append]
          exact matches_kleene_cons (ih h) (ih' rfl h')

theorem bMatches_eq_true_iff (cs : String) (r : Regex) :
    bMatches cs r = true ↔ cs =~ r where
  mp := matches_of_bMatches_eq_true
  mpr := bMatches_eq_true_of_matches



/-
Computes the pair `((b || init r), (b || init r).ok)` in linear time.
-/
def fastInit' (b : Bool) : (r : Regex) → MultiState r × Bool
| .empty =>
    (empty, false)
| .singleton _ =>
    (singleton (hasStart := true && b) (hasMatch := false), false)
| .union r₁ r₂ =>
    let (s₁, ok₁) := fastInit' b r₁
    let (s₂, ok₂) := fastInit' b r₂
    (union s₁ s₂, ok₁ || ok₂)
| .append r₁ r₂ =>
    let (s₁, ok₁) := fastInit' b r₁
    let (s₂, ok₂) := fastInit' ok₁ r₂
    (append s₁ s₂, ok₂)
| .kleene r =>
    let (s, _) := fastInit' false r
    (kleene b s, b)

theorem fastInit'_eq (b : Bool) (r : Regex) :
    fastInit' b r = ((b ?? init r), (b ?? init r).ok) := by
  induction r generalizing b <;> cases b <;>
  simp only [*, fastInit', false_guard, true_guard, void, ok, init, guard_ok, void_ok,
      Bool.true_and]

/- Fast version of `init`. -/
def fastInit (r : Regex) := (fastInit' true r).fst

theorem fastInit_eq : fastInit = init := by
  ext
  rw [fastInit, fastInit'_eq, true_guard]

/-
A `MultiState r` plus some extra data that can be computed from the multistate itself.
This "data bundle" is handy for efficiently computing `MultiState.step`.
-/
structure ExtendedState (r : Regex) where
  state   : MultiState r
  ok      : Bool  -- Value of `state.ok`.
  init_ok : Bool  -- Value of `(init r).ok`

/-
This is only used in proofs, not in computation.
-/
def extend (s : MultiState r) : ExtendedState r :=
  ⟨s, s.ok, (init r).ok⟩

/-
Computes `extend <| (s || pre ?? init r).step c || post ?? init r` in linear time
(in the size of `r`).
-/
def fastStep' (s : MultiState r) (pre : Bool) (c : Char) (post : Bool) : ExtendedState r :=
  match s with
  | empty =>
      ⟨empty, false, false⟩
  | singleton (c := c') (hasStart := hasStart) .. =>
      let ok := (hasStart || pre) && (c == c')
      ⟨singleton (hasStart := post) (hasMatch := ok), ok, false⟩
  | union s₁ s₂ =>
      let ⟨s₁, ok₁, init_ok₁⟩ := s₁.fastStep' pre c post
      let ⟨s₂, ok₂, init_ok₂⟩ := s₂.fastStep' pre c post
      ⟨union s₁ s₂, ok₁ || ok₂, init_ok₁ || init_ok₂⟩
  | append s₁ s₂ =>
      let ⟨s₁, ok₁, init_ok₁⟩ := s₁.fastStep' pre c post
      let ⟨s₂, ok₂, init_ok₂⟩ := s₂.fastStep' (init_ok₁ && pre) c (ok₁ || init_ok₁ && post)
      ⟨append s₁ s₂, ok₂, init_ok₁ && init_ok₂⟩
  | kleene hasMatch s =>
      let ⟨s, ok, _⟩ := s.fastStep' (hasMatch || pre) c false
      ⟨kleene (ok || post) s, ok || post, true⟩

theorem fastStep'_eq (s : MultiState r) (pre : Bool) (c : Char) (post : Bool) :
    s.fastStep' pre c post = ((s || pre ?? init r).step c || post ?? init r).extend := by
  induction s generalizing pre c post <;> cases pre <;> cases post <;>
  simp only [*, fastStep', extend, init, step, ok, join, false_guard, true_guard, or_guard,
      join_void, guard_ok, join_ok, join_assoc, join_self, Bool.or_false, Bool.or_true,
      Bool.and_false, Bool.and_true]

/- Fast version of `step`. -/
def fastStep (s : MultiState r) (c : Char) : MultiState r :=
  (s.fastStep' false c false).state

theorem fastStep_eq : @fastStep = @step := by
  ext
  rw [fastStep, fastStep'_eq, false_guard, join_void, join_void, extend]

/- Fast version of `run`. -/
def fastRun (s : MultiState r) (cs : String) : MultiState r :=
  List.foldl fastStep s cs.toList

theorem fastRun_eq : @fastRun = @run := by
  ext
  rw [fastRun, run, fastStep_eq]

/-
Fast version of `bMatches`. Returns `true` if and only if the string matches the
regular expression. Takes O(m * n) time, where `m = sizeOf r` and `n = cs.length`.
-/
def fastBMatches (cs : String) (r : Regex) : Bool :=
  ((fastInit r).fastRun cs).ok

theorem fastBMatches_eq : fastBMatches = bMatches := by
  ext
  rw [fastBMatches, bMatches, fastInit_eq, fastRun_eq]

theorem fastBMatches_eq_true_iff (cs : String) (r : Regex) :
    fastBMatches cs r = true ↔ cs =~ r := by
  rw [fastBMatches_eq, bMatches_eq_true_iff]

instance _root_.Regex.decidableInst (cs : String) (r : Regex) : Decidable (cs =~ r) :=
  if h : fastBMatches cs r = true then .isTrue <| by rwa [fastBMatches_eq_true_iff] at h
  else .isFalse <| by rwa [fastBMatches_eq_true_iff] at h

end Regex.MultiState



/-
Now we can conveniently evaluate matches with `=~` in O(m * n) time using the
`Decidable` instance, which uses `fastBMatches` under the hood. We can also prove
and disprove matches automatically with the `decide` tactic.
-/

def ab : Regex := (.singleton 'a' ++ .singleton 'b')
def ba : Regex := (.singleton 'b' ++ .singleton 'a')

-- #eval "abbaab" =~ (ab ∪ ba)*  -- true
-- #eval "abbbab" =~ (ab ∪ ba)*  -- false

example :   "abbaab" =~ (ab ∪ ba)* := by decide
example : ¬ "abbbab" =~ (ab ∪ ba)* := by decide



-- TODO: learn how to get `simp?` to suggest lemmas like `join_step`.
