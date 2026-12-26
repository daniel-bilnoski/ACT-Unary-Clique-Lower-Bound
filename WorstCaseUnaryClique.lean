import CslibFrontier.Computability.Circuit.Monotone.MatchingExponential.Definitions
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Group.Finset.Indicator
import CslibFrontier.Computability.Circuit.Monotone.MatchingExponential.Graph.Bipartite
import CslibFrontier.Computability.Circuit.Monotone.MatchingExponential.LowerBound
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A worst-case lower bound for unary clique in general resolution

The main declarations are `ACT.worst_case_unary_clique` and `ACT.power_range`.
See `ACT.Derives`, `ACT.Refutes` and `ACT.unaryClique` for the proof system and CNF.
One graph works for both settings of the functionality flag.
`ACT.graph_reduction` isolates the conversion of refutations to monotone circuits.
The imported quantitative result is `Cslib.CryptoNotes.MonotoneMatching.exists_hard_graph`.

Checked with Lean 4.38.0-rc2 and cslib-community/cslib-frontier
at f2d8ff830bedb44659aa33ccdc7fd2be63b6feff. See the final commands for the audit.
-/

/-! ## 1. Resolution and the input interpolation condition -/
section

/-! Resolution with free inputs and unrestricted reuse of derived lines.
A literal is a variable and a Boolean recording its polarity (true means positive).
The set of available lines grows by one resolvent at each inference. -/
namespace ACT
abbrev Cl (V : Type) := Set (V × Bool)
variable {V E : Type}

def resolvent (p : V) (C D : Cl V) : Cl V :=
  (C \ {(p, true)}) ∪ (D \ {(p, false)})

inductive Derives (F : Set (Cl V)) : ℕ → Set (Cl V) → Prop where
  | start : Derives F 0 F
  | step {s : ℕ} {K : Set (Cl V)} {C D : Cl V} {p : V} :
      Derives F s K → C ∈ K → D ∈ K → (p, true) ∈ C → (p, false) ∈ D →
      Derives F (s+1) (insert (resolvent p C D) K)

def Refutes (F : Set (Cl V)) (s : ℕ) : Prop :=
  ∃ K, Derives F s K ∧ (∅ : Cl V) ∈ K

def Falsifies (owner : V → Bool) (x : V → Bool) (side : Bool) (C : Cl V) : Prop :=
  ∀ v b, (v,b) ∈ C → owner v = side → x v ≠ b

def InputOK (owner : V → Bool) (Pos Neg : Set E → Prop)
    (x y : Set E → V → Bool) (C : Cl V) : Prop :=
  (∀ X, Pos X → ¬ Falsifies owner (x X) true C) ∨
  (∀ X, Neg X → ¬ Falsifies owner (y X) false C) ∨
  ∃ e : E, (∀ X, Pos X → Falsifies owner (x X) true C → e ∈ X) ∧
           (∀ X, Neg X → Falsifies owner (y X) false C → e ∉ X)

end ACT

end

/-! ## 2. Unary clique clauses and local witnesses -/
section

/-! Slots range over all N vertices. Equal vertices in distinct slots
are forbidden since a simple graph has no loops. Functionality is optional. -/

namespace ACT
variable {N k : ℕ} {E : Type}

abbrev SlotVar (N k : ℕ) := Fin k × Fin N

def demand (i : Fin k) : Cl (SlotVar N k) :=
  { z | z.1.1 = i ∧ z.2 = true }

def forbid (i : Fin k) (u : Fin N) (j : Fin k) (v : Fin N) : Cl (SlotVar N k) :=
  {((i,u),false), ((j,v),false)}

def unaryClique (G : SimpleGraph (Fin N)) (k : ℕ) (functional : Bool := true) :
    Set (Cl (SlotVar N k)) :=
  { C | (∃ i, C = demand i) ∨
    (∃ i j u v, i ≠ j ∧ ¬ G.Adj u v ∧ C = forbid i u j v) ∨
    (functional = true ∧ ∃ i u v, u ≠ v ∧ C = forbid i u i v) }

/-- Each party's input prescribes a vertex in each of its slots.
This is a property used to prove hardness, not part of the CNF. -/
structure Witnesses (G : SimpleGraph (Fin N)) (k : ℕ) (Pos Neg : Set E → Prop) where
  own : Fin k → Bool
  pick : Set E → Fin k → Fin N
  left : ∀ X, Pos X → ∀ i j, i ≠ j → own i = true → own j = true →
    G.Adj (pick X i) (pick X j)
  right : ∀ X, Neg X → ∀ i j, i ≠ j → own i = false → own j = false →
    G.Adj (pick X i) (pick X j)
  cross : ∀ i j, own i = true → own j = false → ∀ X Y, Pos X → Neg Y →
    ¬ G.Adj (pick X i) (pick Y j) →
    ∃ e : E, (∀ Z, Pos Z → pick Z i = pick X i → e ∈ Z) ∧
             (∀ Z, Neg Z → pick Z j = pick Y j → e ∉ Z)

namespace Witnesses
variable {G : SimpleGraph (Fin N)} {Pos Neg : Set E → Prop} (w : Witnesses G k Pos Neg)

def side (z : SlotVar N k) := w.own z.1
def assign (X : Set E) (z : SlotVar N k) := decide (w.pick X z.1 = z.2)
end Witnesses
end ACT

end

/-! ## 3. Completeness of finite resolution -/
section

/-!
Completeness of pure resolution over a finite variable set.
Build the two branches consecutively, keeping lines from the first branch
available throughout the second. No weakening is needed.
-/
set_option autoImplicit false
namespace ACT
variable {V : Type}

/-- All literals are assigned and false outside the set U of unassigned variables. -/
private def denial (U : Finset V) (x : V → Bool) (C : Cl V) : Prop :=
  ∀ v b, (v,b) ∈ C → v ∉ U ∧ x v ≠ b

/-- When forgetting a branch value, only its false pivot literal can need removal. -/
private theorem forget_pivot [DecidableEq V] {U : Finset V} {x : V → Bool}
    {p : V} {a : Bool} {C : Cl V}
    (h : denial U (fun v => if v = p then !a else x v) C)
    (v : V) (b : Bool) (hv : (v,b) ∈ C) (hne : (v,b) ≠ (p,a)) :
    v ∉ insert p U ∧ x v ≠ b := by
  obtain ⟨hu, hf⟩ := h v b hv
  have hp : v ≠ p := by
    intro eq
    subst v
    have he : (!a) ≠ b := by simpa using hf
    have heq : b = a := by simpa using Bool.eq_not_of_ne he.symm
    exact hne (by rw [heq])
  exact ⟨by simp [hp, hu], by simpa [hp] using hf⟩

/-- A derivation may be continued until it contains a denial of the partial
assignment. At most one inference is made per internal decision-tree node. -/
private theorem extend_denial (F : Set (Cl V))
    (unsat : ∀ x : V → Bool, ∃ C ∈ F, ∀ v b, (v,b) ∈ C → x v ≠ b)
    (U : Finset V) :
    ∀ (x : V → Bool) (s : ℕ) (K : Set (Cl V)), Derives F s K → F ⊆ K →
    ∃ t L, Derives F t L ∧ K ⊆ L ∧ t + 1 ≤ s + 2^U.card ∧ ∃ C ∈ L, denial U x C := by
  classical
  induction U using Finset.induction_on with
  | empty =>
    intro x s K hK sub
    obtain ⟨C, hc, hf⟩ := unsat x
    exact ⟨s, K, hK, Set.Subset.rfl, by simp, C, sub hc, fun v b hv =>
      ⟨by simp, hf v b hv⟩⟩
  | @insert p U hp ih =>
    intro x s K hK sub
    obtain ⟨r, M, hM, km, br, C, hc, hC⟩ :=
      ih (fun v => if v = p then !true else x v) s K hK sub
    obtain ⟨t, L, hL, ml, bt, D, hd, hD⟩ :=
      ih (fun v => if v = p then !false else x v) r M hM (sub.trans km)
    have kl : K ⊆ L := km.trans ml
    have bound : (t+1) + 1 ≤ s + 2^(insert p U).card := by
      rw [Finset.card_insert_of_notMem hp, pow_succ]
      omega
    by_cases pos : (p, true) ∈ C
    · by_cases neg : (p, false) ∈ D
      · refine ⟨t+1, _, Derives.step hL (ml hc) hd pos neg, kl.trans (Set.subset_insert _ _),
          bound, resolvent p C D, Set.mem_insert _ _, ?_⟩
        intro v b hv
        rcases hv with ⟨hv, hn⟩ | ⟨hv, hn⟩
        · exact forget_pivot hC v b hv (fun eq => hn (Set.mem_singleton_iff.mpr eq))
        · exact forget_pivot hD v b hv (fun eq => hn (Set.mem_singleton_iff.mpr eq))
      · refine ⟨t, L, hL, kl, by omega, D, hd, ?_⟩
        intro v b hv
        exact forget_pivot hD v b hv (fun eq => neg (eq ▸ hv))
    · refine ⟨t, L, hL, kl, by omega, C, ml hc, ?_⟩
      intro v b hv
      exact forget_pivot hC v b hv (fun eq => pos (eq ▸ hv))

/-- Every unsatisfiable input over a finite variable set has a pure resolution refutation. -/
theorem complete {V : Type} [Fintype V] (F : Set (Cl V))
    (unsat : ∀ x : V → Bool, ∃ C ∈ F, ∀ v b, (v,b) ∈ C → x v ≠ b) :
    ∃ s, Refutes F s := by
  obtain ⟨s, K, hK, _, _, C, hc, hC⟩ :=
    extend_denial F unsat Finset.univ (fun _ => false) 0 F Derives.start Set.Subset.rfl
  have he : C = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    rintro ⟨v, b⟩ hv
    exact (hC v b hv).1 (Finset.mem_univ _)
  exact ⟨s, K, hK, he ▸ hc⟩

end ACT

end

/-! ## 4. Unsatisfiability on clique-free graphs -/
section

/-! Semantic check for the unrestricted slot encoding, with or without functionality. -/
namespace ACT

/-- If the graph is k-clique-free, every assignment falsifies an input clause.
Only the demands and the cross-slot conflicts are needed. -/
theorem unary_unsat {N k : ℕ} (G : SimpleGraph (Fin N)) (free : G.CliqueFree k)
    (functional : Bool) :
    ∀ x : SlotVar N k → Bool, ∃ C ∈ unaryClique G k functional,
      ∀ v b, (v,b) ∈ C → x v ≠ b := by
  intro x
  by_contra sat
  have pick : ∀ i : Fin k, ∃ u, x (i,u) = true := by
    intro i
    by_contra empty
    apply sat
    refine ⟨demand i, Or.inl ⟨i,rfl⟩, ?_⟩
    rintro ⟨j,u⟩ b h e
    change j = i ∧ b = true at h
    obtain ⟨rfl,rfl⟩ := h
    exact empty ⟨u,e⟩
  choose f hf using pick
  have adj (i j : Fin k) (hne : i ≠ j) : G.Adj (f i) (f j) := by
    by_contra bad
    apply sat
    refine ⟨forbid i (f i) j (f j), Or.inr (Or.inl ⟨i,j,f i,f j,hne,bad,rfl⟩), ?_⟩
    intro v b hv
    simp only [forbid, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at hv
    rcases hv with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp [hf]
  have inj : Function.Injective f := by
    intro i j he
    by_contra hne
    exact (adj i j hne).ne he
  apply free (Finset.univ.image f)
  constructor
  · intro u hu v hv hne
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hv
    exact adj i j (fun eq => hne (congrArg f eq))
  · rw [Finset.card_image_of_injective _ inj, Finset.card_univ, Fintype.card_fin]

end ACT

end

/-! ## 5. One monotone gate per inference -/
section

/-!
Monotone interpolation with one gate per resolution inference.

Reserve the whole array of gates up front. A prefix certifies every clause
derived so far for any evaluation satisfying just the equations of that
prefix. This lets future gates reuse a line without unfolding its derivation.
-/

namespace ACT

open Cslib.CryptoNotes.MonotoneMatching

namespace Interpolation

variable {E : Type} {n : ℕ}

private def evalGate (X : Set E) (f : Fin n → Prop) : Gate E (Fin n) → Prop
  | .input i => i ∈ X
  | .and s => ∀ j ∈ s, f j
  | .or s => ∃ j ∈ s, f j

private def Eval (G : Fin n → Gate E (Fin n)) (l : ℕ) (X : Set E) (f : Fin n → Prop) :=
  ∀ i : Fin n, i.val < l → (f i ↔ evalGate X f (G i))

private theorem evalFires (D : MonotoneCircuit E) (l : ℕ) (X : Set E) :
    Eval D.gate l X (D.Fires X) := by
  intro i _
  cases h : D.gate i with
  | input j =>
    constructor
    · intro hi
      cases hi with
      | input hg hj => cases h.symm.trans hg; exact hj
      | and hg _ | or hg _ _ => cases h.symm.trans hg
    · exact .input h
  | and s =>
    constructor
    · intro hi
      cases hi with
      | and hg hs => cases h.symm.trans hg; exact hs
      | input hg _ | or hg _ _ => cases h.symm.trans hg
    · exact .and h
  | or s =>
    constructor
    · intro hi
      cases hi with
      | or hg hj hk => cases h.symm.trans hg; exact ⟨_, hj, hk⟩
      | input hg _ | and hg _ => cases h.symm.trans hg
    · rintro ⟨j, hj, hk⟩
      exact .or h hj hk

variable {α : Type} {good : α → Set E → Prop → Prop} {S : Set α} {l : ℕ}

private def Built (n l : ℕ) (good : α → Set E → Prop → Prop) (S : Set α) :=
  ∃ G : Fin n → Gate E (Fin n),
    (∀ i, ∀ j ∈ (G i).children, j < i) ∧
    ∀ C ∈ S, ∃ i : Fin n, i.val < l ∧ ∀ X f, Eval G l X f → good C X (f i)

private theorem start [Fintype E] (hn : Fintype.card E + 2 ≤ n)
    (base : ∀ C ∈ S, (∀ X, good C X False) ∨ (∀ X, good C X True) ∨
      ∃ e : E, ∀ X, good C X (e ∈ X)) :
    Built n (Fintype.card E + 2) good S := by
  classical
  let G : Fin n → Gate E (Fin n) := fun i =>
    if h : i.val < Fintype.card E then .input ((Fintype.equivFin E).symm ⟨i.val, h⟩)
    else if i.val = Fintype.card E then .or ∅ else .and ∅
  refine ⟨G, ?_, ?_⟩
  · intro i j hj
    unfold G at hj
    split at hj
    · contradiction
    · split at hj <;> contradiction
  intro C hC
  rcases base C hC with h | h | ⟨e, h⟩
  · let i : Fin n := ⟨Fintype.card E, by omega⟩
    have hi : i.val < Fintype.card E + 2 := by simp [i]
    refine ⟨i, hi, ?_⟩
    intro X f hf
    have he := hf i hi
    simp [G, i, evalGate] at he
    rw [show f i = False from eq_false he]
    exact h X
  · let i : Fin n := ⟨Fintype.card E + 1, by omega⟩
    have hi : i.val < Fintype.card E + 2 := by simp [i]
    refine ⟨i, hi, ?_⟩
    intro X f hf
    have he := hf i hi
    simp [G, i, evalGate] at he
    rw [show f i = True from eq_true he]
    exact h X
  · let j := Fintype.equivFin E e
    let i : Fin n := ⟨j.val, by omega⟩
    have hi : i.val < Fintype.card E + 2 := by dsimp [i]; omega
    refine ⟨i, hi, ?_⟩
    intro X f hf
    rw [propext (hf i hi)]
    simpa [G, i, j.isLt, j, evalGate] using h X

private def combine (b : Bool) (p q : Prop) : Prop :=
  if b then p ∨ q else p ∧ q

/-- Add a single binary gate to the current prefix. -/
private theorem extend {C D R : α} (hn : l < n) (old : Built n l good S)
    (hC : C ∈ S) (hD : D ∈ S) (b : Bool)
    (merge : ∀ X p q, good C X p → good D X q → good R X (combine b p q)) :
    Built n (l + 1) good (insert R S) := by
  obtain ⟨G, ac, cert⟩ := old
  obtain ⟨i, hi, ci⟩ := cert C hC
  obtain ⟨j, hj, cj⟩ := cert D hD
  let k : Fin n := ⟨l, hn⟩
  let gate : Gate E (Fin n) := if b then .or {i, j} else .and {i, j}
  let G' := fun z => if z = k then gate else G z
  have keep : ∀ X f, Eval G' (l + 1) X f → Eval G l X f := by
    intro X f ev z hz
    have hzk : z ≠ k := Fin.ne_of_val_ne (Nat.ne_of_lt hz)
    simpa [G', hzk] using ev z (by omega)
  refine ⟨G', ?_, ?_⟩
  · intro z t ht
    by_cases hz : z = k
    · subst z
      have ht' : t = i ∨ t = j := by
        cases b <;> simpa [G', gate, Gate.children] using ht
      rcases ht' with rfl | rfl
      · exact hi
      · exact hj
    · exact ac z t (by simpa [G', hz] using ht)
  intro A hA
  rcases Set.mem_insert_iff.mp hA with rfl | h
  · refine ⟨k, Nat.lt_succ_self l, ?_⟩
    intro X f ev
    have eq : f k ↔ combine b (f i) (f j) := by
      cases b <;> simpa [G', gate, evalGate, combine] using ev k (Nat.lt_succ_self l)
    rw [propext eq]
    exact merge X _ _ (ci X f (keep X f ev)) (cj X f (keep X f ev))
  · obtain ⟨z, hz, cz⟩ := cert A h
    exact ⟨z, by omega, fun X f ev => cz X f (keep X f ev)⟩

variable {V : Type} {owner : V → Bool} {Pos Neg : Set E → Prop}
  {x y : Set E → V → Bool} {C D : Cl V} {p : V} {z : V → Bool} {b : Bool}

private def Good (owner : V → Bool) (Pos Neg : Set E → Prop)
    (x y : Set E → V → Bool) (C : Cl V) (X : Set E) (g : Prop) :=
  (Pos X → Falsifies owner (x X) true C → g) ∧
  (Neg X → Falsifies owner (y X) false C → ¬ g)

private theorem falsifiesLeft (h : Falsifies owner z b (resolvent p C D))
    (pivot : owner p = b → z p ≠ true) : Falsifies owner z b C := by
  intro v d hv ho
  by_cases e : (v, d) = (p, true)
  · cases e
    exact pivot ho
  · exact h v d (Or.inl ⟨hv, e⟩) ho

private theorem falsifiesRight (h : Falsifies owner z b (resolvent p C D))
    (pivot : owner p = b → z p ≠ false) : Falsifies owner z b D := by
  intro v d hv ho
  by_cases e : (v, d) = (p, false)
  · cases e
    exact pivot ho
  · exact h v d (Or.inr ⟨hv, e⟩) ho

/-- The owner of the pivot determines which premise can be falsified.
The opposite side falsifies both premises. -/
private theorem merge {X : Set E} {u v : Prop}
    (hc : Good owner Pos Neg x y C X u) (hd : Good owner Pos Neg x y D X v) :
    Good owner Pos Neg x y (resolvent p C D) X (combine (owner p) u v) := by
  cases hp : owner p with
  | true =>
    constructor
    · intro hX h
      cases hx : x X p with
      | false => exact Or.inl (hc.1 hX (falsifiesLeft h (by simp [hx])))
      | true => exact Or.inr (hd.1 hX (falsifiesRight h (by simp [hx])))
    · intro hX h
      rintro (hu | hv)
      · exact hc.2 hX (falsifiesLeft h (by simp [hp])) hu
      · exact hd.2 hX (falsifiesRight h (by simp [hp])) hv
  | false =>
    constructor
    · intro hX h
      exact ⟨hc.1 hX (falsifiesLeft h (by simp [hp])),
        hd.1 hX (falsifiesRight h (by simp [hp]))⟩
    · intro hX h huv
      cases hy : y X p with
      | false => exact hc.2 hX (falsifiesLeft h (by simp [hy])) huv.1
      | true => exact hd.2 hX (falsifiesRight h (by simp [hy])) huv.2

end Interpolation

open Interpolation

/-- Unrestricted resolution gives a monotone circuit with one gate per
inference, one per input coordinate and the two constants. -/
theorem interpolation {V E : Type} [Fintype E] {F : Set (Cl V)} {s : ℕ}
    (owner : V → Bool) (Pos Neg : Set E → Prop) (x y : Set E → V → Bool)
    (ok : ∀ C ∈ F, InputOK owner Pos Neg x y C) (hr : Refutes F s) :
    ∃ c : MonotoneCircuit E, c.size ≤ s + Fintype.card E + 2 ∧
      (∀ X, Pos X → c.Accepts X) ∧ (∀ X, Neg X → ¬ c.Accepts X) := by
  obtain ⟨S, hS, target⟩ := hr
  let n := s + Fintype.card E + 2
  have build : ∀ {r K}, Derives F r K → r ≤ s →
      Built n (Fintype.card E + 2 + r) (Good owner Pos Neg x y) K := by
    intro r K deriv
    induction deriv with
    | start =>
      intro _
      apply start (by dsimp [n]; omega)
      intro C hC
      rcases ok C hC with h | h | ⟨e, hpos, hneg⟩
      · exact Or.inl fun X => ⟨fun hX => h X hX, fun _ _ hF => hF⟩
      · exact Or.inr (Or.inl fun X => ⟨fun _ _ => trivial, fun hX hf _ => h X hX hf⟩)
      · exact Or.inr (Or.inr ⟨e, fun X => ⟨hpos X, hneg X⟩⟩)
    | @step r K C D p _ hC hD _ _ ih =>
      intro hr
      exact extend (by dsimp [n]; omega) (ih (by omega)) hC hD (owner p)
        (fun _ _ _ hc hd => merge hc hd)
  obtain ⟨G, ac, cert⟩ := build hS le_rfl
  obtain ⟨i, _, ci⟩ := cert ∅ target
  let c : MonotoneCircuit E := ⟨n, G, ac, i⟩
  refine ⟨c, le_rfl, ?_, ?_⟩
  · intro X hX
    exact (ci X (c.Fires X) (evalFires c _ X)).1 hX (by simp [Falsifies])
  · intro X hX
    exact (ci X (c.Fires X) (evalFires c _ X)).2 hX (by simp [Falsifies])

end ACT

end

/-! ## 6. Interpolating the unrestricted slot clauses -/
section

/-! Each input of the full unary clique formula admits a constant gate
or a single coordinate gate. The proof handles both settings of the
functionality flag and all slot variables, including off-part choices. -/

namespace ACT.Witnesses

variable {N k : ℕ} {E : Type} {G : SimpleGraph (Fin N)} {Pos Neg : Set E → Prop}
    (w : Witnesses G k Pos Neg)

private theorem demandOK (i : Fin k) :
    InputOK w.side Pos Neg w.assign w.assign (demand i) := by
  have sat (X : Set E) : ¬ Falsifies w.side (w.assign X) (w.own i) (demand i) := by
    intro hf
    apply hf (i, w.pick X i) true ⟨rfl, rfl⟩ rfl
    simp [assign]
  cases hi : w.own i with
  | true => exact Or.inl fun X _ => by simpa [hi] using sat X
  | false => exact Or.inr (Or.inl fun X _ => by simpa [hi] using sat X)

variable {X : Set E} {b : Bool} {i j : Fin k} {u v : Fin N}

private theorem pickLeft (hf : Falsifies w.side (w.assign X) b (forbid i u j v))
    (hi : w.own i = b) : w.pick X i = u := by
  have h := hf (i, u) false (by simp [forbid]) hi
  simpa [assign] using h

private theorem pickRight (hf : Falsifies w.side (w.assign X) b (forbid i u j v))
    (hj : w.own j = b) : w.pick X j = v := by
  have h := hf (j, v) false (by simp [forbid]) hj
  simpa [assign] using h

private theorem functionalityOK (i : Fin k) (huv : u ≠ v) :
    InputOK w.side Pos Neg w.assign w.assign (forbid i u i v) := by
  have sat (X : Set E) : ¬ Falsifies w.side (w.assign X) (w.own i) (forbid i u i v) := by
    intro hf
    exact huv ((w.pickLeft hf rfl).symm.trans (w.pickRight hf rfl))
  cases hi : w.own i with
  | true => exact Or.inl fun X _ => by simpa [hi] using sat X
  | false => exact Or.inr (Or.inl fun X _ => by simpa [hi] using sat X)

/-- If both endpoints can be picked on their respective sides, a single
edge coordinate separates all such choices. Otherwise a constant suffices. -/
private theorem mixedOK (hi : w.own i = true) (hj : w.own j = false)
    (hne : ¬ G.Adj u v) :
    InputOK w.side Pos Neg w.assign w.assign (forbid i u j v) := by
  by_cases hx : ∃ X, Pos X ∧ w.pick X i = u
  · by_cases hy : ∃ Y, Neg Y ∧ w.pick Y j = v
    · obtain ⟨X, hX, rfl⟩ := hx
      obtain ⟨Y, hY, rfl⟩ := hy
      obtain ⟨e, left, right⟩ := w.cross i j hi hj X Y hX hY hne
      exact Or.inr (Or.inr ⟨e,
        fun Z hZ hf => left Z hZ (w.pickLeft hf hi),
        fun Z hZ hf => right Z hZ (w.pickRight hf hj)⟩)
    · exact Or.inr (Or.inl fun Y hY hf => hy ⟨Y, hY, w.pickRight hf hj⟩)
  · exact Or.inl fun X hX hf => hx ⟨X, hX, w.pickLeft hf hi⟩

private theorem nonedgeOK (hij : i ≠ j) (hne : ¬ G.Adj u v) :
    InputOK w.side Pos Neg w.assign w.assign (forbid i u j v) := by
  cases hi : w.own i <;> cases hj : w.own j
  · refine Or.inr (Or.inl ?_)
    intro X hX hf
    have adj := w.right X hX i j hij hi hj
    rw [w.pickLeft hf hi, w.pickRight hf hj] at adj
    exact hne adj
  · rw [show forbid i u j v = forbid j v i u by exact Set.pair_comm _ _]
    exact w.mixedOK hj hi (fun hadj => hne hadj.symm)
  · exact w.mixedOK hi hj hne
  · refine Or.inl ?_
    intro X hX hf
    have adj := w.left X hX i j hij hi hj
    rw [w.pickLeft hf hi, w.pickRight hf hj] at adj
    exact hne adj

theorem inputs (functional : Bool) :
    ∀ C ∈ unaryClique G k functional, InputOK w.side Pos Neg w.assign w.assign C := by
  intro C hC
  rcases hC with ⟨i, rfl⟩ | ⟨i, j, u, v, hij, hne, rfl⟩ | ⟨_, i, u, v, huv, rfl⟩
  · exact w.demandOK i
  · exact w.nonedgeOK hij hne
  · exact w.functionalityOK i huv

end ACT.Witnesses

end

/-! ## 7. Two families of local constraints -/
section

/-! A binary constraint instance with two kinds of blocks. Its input clauses
will be interpolated directly, including off-block slot variables. -/
namespace ACT

structure Board (E : Type) (Pos Neg : Set E → Prop) (h d : ℕ) where
  goodA : Fin h → Fin d → Prop
  goodB : Fin h → Fin d → Prop
  aa : Fin h → Fin d → Fin h → Fin d → Prop
  bb : Fin h → Fin d → Fin h → Fin d → Prop
  ab : Fin h → Fin d → Fin h → Fin d → Prop
  chooseA : Set E → Fin h → Fin d
  chooseB : Set E → Fin h → Fin d
  validA : ∀ X, Pos X → ∀ i, goodA i (chooseA X i)
  validB : ∀ X, Neg X → ∀ i, goodB i (chooseB X i)
  pairA : ∀ X, Pos X → ∀ i j, i ≠ j → aa i (chooseA X i) j (chooseA X j)
  pairB : ∀ X, Neg X → ∀ i j, i ≠ j → bb i (chooseB X i) j (chooseB X j)
  cut : ∀ i a j b, goodA i a → goodB j b → ¬ ab i a j b →
    ∃ e : E, (∀ X, Pos X → chooseA X i = a → e ∈ X) ∧
             (∀ X, Neg X → chooseB X j = b → e ∉ X)
  impossible : ∀ f g : Fin h → Fin d,
    (∀ i, goodA i (f i)) → (∀ i, goodB i (g i)) →
    (∀ i j, i ≠ j → aa i (f i) j (f j)) →
    (∀ i j, i ≠ j → bb i (g i) j (g j)) →
    (∀ i j, ab i (f i) j (g j)) → False
end ACT

end

/-! ## 8. The compatibility graph on exactly N vertices -/
section

/-! Compatibility graph with p additional singleton parts. Unused vertices
and invalid codes are isolated. -/

namespace ACT.Board
variable {E : Type} {Pos Neg : Set E → Prop} {h d p N k : ℕ}

abbrev Part (h p : ℕ) := Fin h ⊕ Fin h ⊕ Fin p
abbrev Label (h d p : ℕ) := (Fin h × Fin d) ⊕ (Fin h × Fin d) ⊕ Fin p

def part : Label h d p → Part h p
  | .inl (i,_) => .inl i
  | .inr (.inl (i,_)) => .inr (.inl i)
  | .inr (.inr i) => .inr (.inr i)

def party : Part h p → Bool
  | .inl _ => true
  | .inr (.inl _) => false
  | .inr (.inr _) => true

variable (B : Board E Pos Neg h d)
def allowed : Label h d p → Prop
  | .inl (i,a) => B.goodA i a
  | .inr (.inl (i,a)) => B.goodB i a
  | .inr (.inr _) => True

def compatible : Label h d p → Label h d p → Prop
  | .inl (i,a), .inl (j,b) => B.aa i a j b
  | .inr (.inl (i,a)), .inr (.inl (j,b)) => B.bb i a j b
  | .inl (i,a), .inr (.inl (j,b)) => B.ab i a j b
  | _, _ => True

def link (a b : Label h d p) : Prop :=
  part a ≠ part b ∧ B.allowed a ∧ B.allowed b ∧ B.compatible a b ∧ B.compatible b a

variable (ι : Label h d p ↪ Fin N)

def graph : SimpleGraph (Fin N) where
  Adj u v := ∃ a b, ι a = u ∧ ι b = v ∧ B.link a b
  symm := by
    constructor
    rintro u v ⟨a,b,ha,hb,ne,va,vb,c,f⟩
    exact ⟨b,a,hb,ha,ne.symm,vb,va,f,c⟩
  loopless := by
    constructor
    rintro u ⟨a,b,ha,hb,ne,_⟩
    exact ne (congrArg part (ι.injective (ha.trans hb.symm)))

theorem adj_iff (a b : Label h d p) :
    (B.graph ι).Adj (ι a) (ι b) ↔ B.link a b := by
  refine ⟨?_, fun l => ⟨a,b,rfl,rfl,l⟩⟩
  rintro ⟨x,y,hx,hy,l⟩
  rwa [← ι.injective hx, ← ι.injective hy]
end ACT.Board

end

/-! ## 9. Excluding k-cliques -/
section

/-! A k-clique would use exactly one label per part. -/

namespace ACT.Board
variable {E : Type} {Pos Neg : Set E → Prop} {h d p N k : ℕ}
variable (B : Board E Pos Neg h d) (ι : Label h d p ↪ Fin N)

theorem no_section (s : Part h p → Label h d p)
    (hs : ∀ i, part (s i) = i)
    (valid : ∀ i, B.allowed (s i))
    (compat : ∀ i j, i ≠ j → B.compatible (s i) (s j)) : False := by
  have left (i : Fin h) : ∃ a, s (.inl i) = .inl (i,a) := by
    have e := hs (.inl i)
    cases z : s (.inl i) with
    | inl v =>
      obtain ⟨j,a⟩ := v
      simp [z, part] at e
      exact ⟨a, by rw [e]⟩
    | inr v => cases v <;> simp [z, part] at e
  have right (i : Fin h) : ∃ a, s (.inr (.inl i)) = .inr (.inl (i,a)) := by
    have e := hs (.inr (.inl i))
    cases z : s (.inr (.inl i)) with
    | inl v => simp [z, part] at e
    | inr v =>
      cases v with
      | inl u =>
        obtain ⟨j,a⟩ := u
        simp [z, part] at e
        exact ⟨a, by rw [e]⟩
      | inr u => simp [z, part] at e
  choose f hf using left
  choose g hg using right
  apply B.impossible f g
  · intro i
    simpa [hf, allowed] using valid (.inl i)
  · intro i
    simpa [hg, allowed] using valid (.inr (.inl i))
  · intro i j ne
    simpa [hf, compatible] using compat (.inl i) (.inl j) (by simpa using ne)
  · intro i j ne
    simpa [hg, compatible] using compat (.inr (.inl i)) (.inr (.inl j)) (by simpa using ne)
  · intro i j
    simpa [hf, hg, compatible] using compat (.inl i) (.inr (.inl j)) (by simp)

/-- We conclude the usual Mathlib predicate, without any restrictions on
which vertices in a hypothetical clique are allowed. -/
theorem graph_free (hk : 2 ≤ k) (card : Fintype.card (Part h p) = k) :
    (B.graph ι).CliqueFree k := by
  intro t ht
  have covers (x : ↥t) : ∃ a, ι a = x.val ∧ B.allowed a := by
    obtain ⟨y,hy,ne⟩ := Finset.exists_mem_ne (s := t) (by rw [ht.card_eq]; omega) x.val
    obtain ⟨a,_,e,_,_,va,_⟩ := ht.isClique x.property hy ne.symm
    exact ⟨a,e,va⟩
  choose lab img va using covers
  have linked (x y : ↥t) (n : x ≠ y) : B.link (lab x) (lab y) := by
    apply (B.adj_iff ι _ _).mp
    rw [img, img]
    exact ht.isClique x.property y.property (fun he => n (Subtype.ext he))
  let r : ↥t → Part h p := fun x => part (lab x)
  have inj : Function.Injective r := by
    intro x y e
    by_contra ne
    exact (linked x y ne).1 e
  let e : ↥t ≃ Part h p := Equiv.ofBijective r
    ((Fintype.bijective_iff_injective_and_card r).mpr
      ⟨inj, by rw [Fintype.card_coe, ht.card_eq, card]⟩)
  exact B.no_section (fun i => lab (e.symm i)) (fun i => e.apply_symm_apply i)
    (fun i => va _) (fun i j ne =>
      (linked _ _ (fun hz => ne (e.symm.injective hz))).2.2.2.1)
end ACT.Board

end

/-! ## 10. Transferring witnesses to the graph -/
section

/-! Move the two families of local certificates on a board to choices
of vertices in the compatibility graph. The extra singleton parts belong
to the first party and never give a mixed nonedge. -/

namespace ACT.Board

variable {E : Type} {Pos Neg : Set E → Prop} {h d p N k : ℕ}
variable (B : Board E Pos Neg h d)

private def fromInput (X : Set E) : Part h p → Label h d p
  | .inl i => .inl (i, B.chooseA X i)
  | .inr (.inl j) => .inr (.inl (j, B.chooseB X j))
  | .inr (.inr r) => .inr (.inr r)

private theorem chosenPart (X : Set E) (i : Part h p) :
    part (B.fromInput X i) = i := by
  rcases i with i | i | i <;> rfl

private theorem linkLeft (X : Set E) (hX : Pos X) (i j : Part h p)
    (ne : i ≠ j) (hi : party i = true) (hj : party j = true) :
    B.link (B.fromInput X i) (B.fromInput X j) := by
  refine ⟨by simpa only [chosenPart] using ne, ?_⟩
  rcases i with i | i | i <;> rcases j with j | j | j <;> simp [party] at hi hj
  · have nij : i ≠ j := fun eq => ne (congrArg Sum.inl eq)
    exact ⟨B.validA X hX i, B.validA X hX j, B.pairA X hX i j nij,
      B.pairA X hX j i nij.symm⟩
  · exact ⟨B.validA X hX i, trivial, trivial, trivial⟩
  · exact ⟨trivial, B.validA X hX j, trivial, trivial⟩
  · exact ⟨trivial, trivial, trivial, trivial⟩

private theorem linkRight (X : Set E) (hX : Neg X) (i j : Part h p)
    (ne : i ≠ j) (hi : party i = false) (hj : party j = false) :
    B.link (B.fromInput X i) (B.fromInput X j) := by
  refine ⟨by simpa only [chosenPart] using ne, ?_⟩
  rcases i with i | i | i <;> rcases j with j | j | j <;> simp [party] at hi hj
  have nij : i ≠ j := fun eq => ne (congrArg (fun a => Sum.inr (Sum.inl a)) eq)
  exact ⟨B.validB X hX i, B.validB X hX j, B.pairB X hX i j nij,
    B.pairB X hX j i nij.symm⟩

variable (ι : Label h d p ↪ Fin N)

private theorem mixed (i j : Part h p) (hi : party i = true) (hj : party j = false)
    (X Y : Set E) (hX : Pos X) (hY : Neg Y)
    (bad : ¬ B.link (B.fromInput X i) (B.fromInput Y j)) :
    ∃ e : E, (∀ Z, Pos Z → ι (B.fromInput Z i) = ι (B.fromInput X i) → e ∈ Z) ∧
             (∀ Z, Neg Z → ι (B.fromInput Z j) = ι (B.fromInput Y j) → e ∉ Z) := by
  have diff : part (B.fromInput X i) ≠ part (B.fromInput Y j) := by
    rw [chosenPart, chosenPart]
    rintro rfl
    cases hi.symm.trans hj
  rcases i with i | i | i <;> rcases j with j | j | j <;> simp [party] at hi hj
  · have va := B.validA X hX i
    have vb := B.validB Y hY j
    have clash : ¬ B.ab i (B.chooseA X i) j (B.chooseB Y j) :=
      fun h => bad ⟨diff, va, vb, h, trivial⟩
    obtain ⟨e, left, right⟩ := B.cut _ _ _ _ va vb clash
    refine ⟨e, ?_, ?_⟩
    · intro Z hZ eq
      exact left Z hZ (by simpa [fromInput] using ι.injective eq)
    · intro Z hZ eq
      exact right Z hZ (by simpa [fromInput] using ι.injective eq)
  · exact False.elim (bad ⟨diff, trivial, B.validB Y hY j, trivial, trivial⟩)

/-- Any embedding of the labels and enumeration of the parts works. -/
def witnesses (slots : Fin k ≃ Part h p) : Witnesses (B.graph ι) k Pos Neg where
  own i := party (slots i)
  pick X i := ι (B.fromInput X (slots i))
  left X hX i j ne hi hj :=
    (B.adj_iff ι _ _).mpr (B.linkLeft X hX (slots i) (slots j) (slots.injective.ne ne) hi hj)
  right X hX i j ne hi hj :=
    (B.adj_iff ι _ _).mpr (B.linkRight X hX (slots i) (slots j) (slots.injective.ne ne) hi hj)
  cross i j hi hj X Y hX hY bad :=
    B.mixed ι (slots i) (slots j) hi hj X Y hX hY
      (fun h => bad ((B.adj_iff ι _ _).mpr h))

end ACT.Board

end

/-! ## 11. The grouped parity construction -/
section

/-! A parity board for grouped perfect matchings versus unit surplus.
The right flags cached at neighbors are checked for equality but are never counted.
The two counter bits record the state immediately before and after each group. -/
set_option autoImplicit false
namespace ACT
namespace Parity

variable {h b : ℕ}

abbrev Bit := ZMod 2
abbrev ALabel (b : ℕ) := Fin b → Fin 3
abbrev BLabel (b : ℕ) :=
  (Fin b → Bit) × (Fin b → Bit) × (Fin b → Fin 3 → Bit) × Bit × Bit

theorem card_A (b : ℕ) : Fintype.card (ALabel b) ≤ 2^(8*b) := by
  rw [pow_mul]
  simp only [ALabel, Fintype.card_fun, Fintype.card_fin]
  exact Nat.pow_le_pow_left (by decide) b

theorem card_B (hb : 0 < b) : Fintype.card (BLabel b) ≤ 2^(8*b) := by
  simp only [BLabel, Bit, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ZMod.card]
  rw [← pow_mul, show 2 * 2 = 2^(2:ℕ) from rfl, ← pow_add, ← pow_add, ← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

private def mark {n : ℕ} (L : Finset (Fin n)) (u : Fin n) : Bit :=
  if u ∈ L then 1 else 0

private theorem count_mark {n : ℕ} (L : Finset (Fin n)) :
    ∑ u, mark L u = (L.card : Bit) := by
  simp [mark]

private def scan (d : Fin h → Bit) (n : ℕ) : Bit :=
  ∑ t ∈ Finset.range n, if ht : t < h then d ⟨t,ht⟩ else 0

private theorem scan_step (d : Fin h → Bit) (i : Fin h) :
    scan d (i.val+1) = scan d i.val + d i := by
  simp [scan, Finset.sum_range_succ, i.isLt]

private theorem scan_end (d : Fin h → Bit) : scan d h = ∑ i, d i :=
  (Finset.sum_fin_eq_sum_range d).symm

private theorem telescope (hh : 0 < h) (s t d : Fin h → Bit)
    (first : ∀ i : Fin h, i.val = 0 → s i = 0)
    (last : ∀ i : Fin h, i.val+1 = h → t i = 1)
    (diff : ∀ i, t i = s i + d i)
    (nextbit : ∀ i j : Fin h, i.val+1 = j.val → t i = s j) :
    ∑ i, d i = 1 := by
  let c : ℕ → Bit := fun m => if hm : m < h then s ⟨m,hm⟩ else 1
  have hc : c 0 = 0 := by
    dsimp [c]
    simp only [dite_eq_left hh]
    exact first ⟨0,hh⟩ rfl
  have hd (i : Fin h) : d i = c (i.val+1) - c i.val := by
    have ht : c (i.val+1) = t i := by
      dsimp [c]
      split
      · exact (nextbit i _ rfl).symm
      · exact (last i (by omega)).symm
    rw [ht, diff, show c i.val = s i by simp [c, i.isLt], add_sub_cancel_left]
  calc
    ∑ i, d i = ∑ i : Fin h, (c (i.val+1) - c i.val) := by simp_rw [hd]
    _ = ∑ i ∈ Finset.range h, (c (i+1) - c i) :=
      Fin.sum_univ_eq_sum_range (fun i => c (i+1) - c i) _
    _ = 1 := by
      rw [Finset.sum_range_sub, hc, sub_zero]
      simp [c]

abbrev Vertex (h b : ℕ) := Fin (h*b)
abbrev Idx (h b : ℕ) := Fin h × Fin b
abbrev Nbr (h b : ℕ) := Vertex h b → Fin 3 → Vertex h b
abbrev Edge (h b : ℕ) := Vertex h b × Vertex h b

private def src (i : Fin h) (u : Fin b) : Vertex h b := finProdFinEquiv (i,u)

private def target (nbr : Nbr h b) (i : Fin h) (a : ALabel b) (u : Fin b) :
    Idx h b := finProdFinEquiv.symm (nbr (src i u) (a u))

private def goodA (nbr : Nbr h b) (i : Fin h) (a : ALabel b) : Prop :=
  Function.Injective (target nbr i a)

private def aa (nbr : Nbr h b) (i : Fin h) (a : ALabel b) (j : Fin h) (a' : ALabel b) :
    Prop := ∀ u v, target nbr i a u ≠ target nbr j a' v

private def left (w : BLabel b) := w.1
private def right (w : BLabel b) := w.2.1
private def cache (w : BLabel b) := w.2.2.1
private def start (w : BLabel b) := w.2.2.2.1
private def finish (w : BLabel b) := w.2.2.2.2
private def delta (w : BLabel b) := (∑ u, right w u) - ∑ u, left w u

private def flags (nbr : Nbr h b) (i : Fin h) (w : BLabel b) (j : Fin h) (w' : BLabel b) :
    Prop := ∀ u z v, nbr (src i u) z = src j v → cache w u z = right w' v

private def goodB (nbr : Nbr h b) (i : Fin h) (w : BLabel b) : Prop :=
  (i.val = 0 → start w = 0) ∧ (i.val+1 = h → finish w = 1) ∧
  finish w = start w + delta w ∧ flags nbr i w i w

private def bb (nbr : Nbr h b) (i : Fin h) (w : BLabel b) (j : Fin h) (w' : BLabel b) :
    Prop := (i.val+1 = j.val → finish w = start w') ∧ flags nbr i w j w'

private def ab (i : Fin h) (a : ALabel b) (j : Fin h) (w : BLabel b) : Prop :=
  i = j → ∀ u, left w u = cache w u (a u)

private theorem inconsistent (hh : 0 < h) (nbr : Nbr h b)
    (f : Fin h → ALabel b) (g : Fin h → BLabel b)
    (ha : ∀ i, goodA nbr i (f i)) (hg : ∀ i, goodB nbr i (g i))
    (haa : ∀ i j, i ≠ j → aa nbr i (f i) j (f j))
    (hbb : ∀ i j, i ≠ j → bb nbr i (g i) j (g j))
    (hab : ∀ i j, ab i (f i) j (g j)) : False := by
  let F : Idx h b → Idx h b := fun p => target nbr p.1 (f p.1) p.2
  have inj : Function.Injective F := by
    rintro ⟨i,u⟩ ⟨j,v⟩ he
    by_cases hij : i = j
    · subst j
      have huv : u = v := ha i he
      rw [huv]
    · exact False.elim (haa i j hij u v he)
  let p := Equiv.ofBijective F ⟨inj, Finite.injective_iff_surjective.mp inj⟩
  have coherent : ∀ i j, flags nbr i (g i) j (g j) := by
    intro i j
    by_cases hij : i = j
    · subst j
      exact (hg i).2.2.2
    · exact (hbb i j hij).2
  have hsum : (∑ x : Idx h b, left (g x.1) x.2) = ∑ x : Idx h b, right (g x.1) x.2 := by
    apply Fintype.sum_equiv p
    rintro ⟨i,u⟩
    refine (hab i i rfl u).trans (coherent i _ u _ _ ?_)
    change nbr (src i u) (f i u) = finProdFinEquiv (target nbr i (f i) u)
    exact (finProdFinEquiv.apply_symm_apply _).symm
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at hsum
  have odd : ∑ i, delta (g i) = 1 :=
    telescope hh (fun i => start (g i)) (fun i => finish (g i)) (fun i => delta (g i))
      (fun i => (hg i).1) (fun i => (hg i).2.1) (fun i => (hg i).2.2.1)
      (fun i j hij => (hbb i j (by intro he; subst j; omega)).1 hij)
  simp only [delta, Finset.sum_sub_distrib, hsum, sub_self] at odd
  exact zero_ne_one odd

/-- A selected chunk fixes the indicated edges on every positive input. -/
private def validA (nbr : Nbr h b) (X : Set (Edge h b)) (f : Fin h → ALabel b) : Prop :=
  (∀ i, goodA nbr i (f i)) ∧ (∀ i j, i ≠ j → aa nbr i (f i) j (f j)) ∧
  ∀ i u, (src i u, nbr (src i u) (f i u)) ∈ X

private theorem positive (nbr : Nbr h b) (X : Set (Edge h b))
    (π : Equiv.Perm (Vertex h b))
    (hp : ∀ u, (u, π u) ∈ X ∧ ∃ j, nbr u j = π u) :
    ∃ f, validA nbr X f := by
  choose color hc using fun u => (hp u).2
  let f : Fin h → ALabel b := fun i u => color (src i u)
  have same (i j : Fin h) (u v : Fin b)
      (eq : target nbr i (f i) u = target nbr j (f j) v) : (i,u) = (j,v) := by
    simp only [target, f, hc] at eq
    exact finProdFinEquiv.injective (π.injective (finProdFinEquiv.symm.injective eq))
  refine ⟨f, ?_, ?_, ?_⟩
  · intro i u v eq
    exact congrArg Prod.snd (same i i u v eq)
  · intro i j hij u v eq
    exact hij (congrArg Prod.fst (same i j u v eq))
  · intro i u
    change (src i u, nbr (src i u) (color (src i u))) ∈ X
    rw [hc]
    exact (hp _).1

/-- Every present edge has equal endpoint flags on a negative input. -/
private def validB (nbr : Nbr h b) (X : Set (Edge h b)) (g : Fin h → BLabel b) : Prop :=
  (∀ i, goodB nbr i (g i)) ∧ (∀ i j, i ≠ j → bb nbr i (g i) j (g j)) ∧
  ∀ i u z, (src i u, nbr (src i u) z) ∈ X → left (g i) u = cache (g i) u z

private theorem negative (nbr : Nbr h b) (X : Set (Edge h b))
    (L R : Finset (Vertex h b))
    (hn : ∀ e ∈ X, e.1 ∈ L ↔ e.2 ∈ R) (card : R.card = L.card+1) :
    ∃ g, validB nbr X g := by
  let d : Fin h → Bit := fun i =>
    (∑ u, mark R (src i u)) - ∑ u, mark L (src i u)
  let g : Fin h → BLabel b := fun i =>
    (fun u => mark L (src i u), fun v => mark R (src i v),
     fun u z => mark R (nbr (src i u) z), scan d i.val, scan d (i.val+1))
  have wt (S : Finset (Vertex h b)) : (∑ i, ∑ u, mark S (src i u)) = (S.card : Bit) := by
    calc
      _ = ∑ p : Idx h b, mark S (finProdFinEquiv p) :=
        (Fintype.sum_prod_type (fun p : Idx h b => mark S (finProdFinEquiv p))).symm
      _ = ∑ v, mark S v := Equiv.sum_comp finProdFinEquiv (mark S)
      _ = (S.card : Bit) := count_mark S
  have final : scan d h = 1 := by
    rw [scan_end]
    simp only [d, Finset.sum_sub_distrib, wt, card, Nat.cast_add, Nat.cast_one,
      add_sub_cancel_left]
  have consistent (i j : Fin h) : flags nbr i (g i) j (g j) := by
    intro u z v eq
    exact congrArg (mark R) eq
  refine ⟨g, ?_, ?_, ?_⟩
  · intro i
    refine ⟨?_, ?_, scan_step d i, consistent i i⟩
    · intro hi
      change scan d i.val = 0
      rw [hi]
      simp [scan]
    · intro hi
      change scan d (i.val+1) = 1
      rw [hi, final]
  · intro i j _
    exact ⟨fun hij => congrArg (scan d) hij, consistent i j⟩
  · intro i u z hx
    have iff : src i u ∈ L ↔ nbr (src i u) z ∈ R := hn _ hx
    change mark L (src i u) = mark R (nbr (src i u) z)
    simp only [mark, iff]

private theorem certificate_selection {E α : Type} [Inhabited α] (P : Set E → Prop)
    (valid : Set E → α → Prop) (h : ∀ X, P X → ∃ x, valid X x) :
    ∃ f : Set E → α, ∀ X, P X → valid X (f X) := by
  classical
  have aux : ∀ X, ∃ x, P X → valid X x := by
    intro X
    by_cases hg : P X
    · obtain ⟨x,hx⟩ := h X hg
      exact ⟨x,fun _ => hx⟩
    · exact ⟨default,fun hX => False.elim (hg hX)⟩
  exact ⟨fun X => Classical.choose (aux X), fun X => Classical.choose_spec (aux X)⟩

private theorem assemble (hh : 0 < h) (hb : 0 < b)
    (Pos Neg : Set (Edge h b) → Prop) (nbr : Nbr h b)
    (p : ∀ X, Pos X → ∃ f, validA nbr X f)
    (n : ∀ X, Neg X → ∃ g, validB nbr X g) :
    Nonempty (Board (Edge h b) Pos Neg h (2^(8*b))) := by
  classical
  obtain ⟨F, pos⟩ := certificate_selection Pos (validA nbr) p
  obtain ⟨G, neg⟩ := certificate_selection Neg (validB nbr) n
  let D := Fin (2^(8*b))
  obtain ⟨ea⟩ : Nonempty (ALabel b ↪ D) :=
    Function.Embedding.nonempty_of_card_le (by rw [Fintype.card_fin]; exact card_A b)
  obtain ⟨eb⟩ : Nonempty (BLabel b ↪ D) :=
    Function.Embedding.nonempty_of_card_le (by rw [Fintype.card_fin]; exact card_B hb)
  -- Unused codes are simply additional copies of labels.
  let da : D → ALabel b := Function.invFun ea
  let db : D → BLabel b := Function.invFun eb
  have ha (a : ALabel b) : da (ea a) = a := Function.leftInverse_invFun ea.injective a
  have hw (w : BLabel b) : db (eb w) = w := Function.leftInverse_invFun eb.injective w
  refine ⟨{
    goodA := fun i a => goodA nbr i (da a)
    goodB := fun j w => goodB nbr j (db w)
    aa := fun i a j a' => aa nbr i (da a) j (da a')
    bb := fun i w j w' => bb nbr i (db w) j (db w')
    ab := fun i a j w => ab i (da a) j (db w)
    chooseA := fun X i => ea (F X i)
    chooseB := fun X j => eb (G X j)
    validA := ?_
    validB := ?_
    pairA := ?_
    pairB := ?_
    cut := ?_
    impossible := ?_
  }⟩
  · intro X hX i
    rw [ha]
    exact (pos X hX).1 i
  · intro X hX i
    rw [hw]
    exact (neg X hX).1 i
  · intro X hX i j hij
    rw [ha, ha]
    exact (pos X hX).2.1 i j hij
  · intro X hX i j hij
    rw [hw, hw]
    exact (neg X hX).2.1 i j hij
  · intro i a j w _ _ bad
    have hij : i = j := by
      by_contra hne
      exact bad (fun he => False.elim (hne he))
    subst j
    have wrong : ¬∀ u, left (db w) u = cache (db w) u (da a u) :=
      fun ok => bad (fun _ => ok)
    obtain ⟨u, mismatch⟩ := not_forall.mp wrong
    refine ⟨(src i u,nbr (src i u) (da a u)), ?_, ?_⟩
    · intro X hX hx
      rw [← hx, ha]
      exact (pos X hX).2.2 i u
    · intro X hX hx present
      apply mismatch
      rw [← hx, hw]
      exact (neg X hX).2.2 i u (da a u) present
  · intro f g
    exact inconsistent hh nbr (fun i => da (f i)) (fun j => db (g j))

end Parity

/-- A board with h blocks per party and at most 2^(8b) codes per block.
Positive certificates are permutations with three local edge choices.
Negative certificates are a union of components with unit right surplus. -/
theorem parityBoard (h b : ℕ) (hh : 0 < h) (hb : 0 < b)
    (Pos Neg : Set (Fin (h*b) × Fin (h*b)) → Prop)
    (nbr : Fin (h*b) → Fin 3 → Fin (h*b))
    (hp : ∀ X, Pos X → ∃ f : Equiv.Perm (Fin (h*b)),
      ∀ u, (u, f u) ∈ X ∧ ∃ j, nbr u j = f u)
    (hn : ∀ X, Neg X → ∃ L R : Finset (Fin (h*b)),
      (∀ e ∈ X, e.1 ∈ L ↔ e.2 ∈ R) ∧ R.card = L.card + 1) :
    Nonempty (Board (Fin (h*b) × Fin (h*b)) Pos Neg h (2^(8*b))) := by
  apply Parity.assemble hh hb Pos Neg nbr
  · intro X hX
    obtain ⟨π, hπ⟩ := hp X hX
    exact Parity.positive nbr X π hπ
  · intro X hX
    obtain ⟨L,R,f,c⟩ := hn X hX
    exact Parity.negative nbr X L R f c

end ACT

end

/-! ## 12. From a degree-three host to local constraints -/
section

/-! The circuit lower bound uses perfect matchings of a host as positive inputs
and subgraphs with a unit surplus as negative inputs. These supply the two
witnesses needed by the parity board. -/
set_option autoImplicit false
namespace ACT
open Cslib.CryptoNotes.MonotoneMatching

def Positive {t : ℕ} (Γ : BipartiteGraph (Fin t)) (X : BipartiteGraph (Fin t)) : Prop :=
  X ⊆ Γ ∧ IsPerfectMatching X

def Negative {t : ℕ} (Γ : BipartiteGraph (Fin t)) (X : BipartiteGraph (Fin t)) : Prop :=
  X ⊆ Γ ∧ HasSurplus X

/-- Three names per row cover all its neighbors. Unused names may repeat a vertex. -/
private theorem host_neighbors {t : ℕ} (Γ : BipartiteGraph (Fin t)) (hd : DegreeAtMost Γ 3) :
    ∃ nbr : Fin t → Fin 3 → Fin t, ∀ u v, (u, v) ∈ Γ → ∃ z, nbr u z = v := by
  classical
  have row (u : Fin t) : ∃ f : Fin 3 → Fin t, ∀ v, (u, v) ∈ Γ → ∃ z, f z = v := by
    let S : Set (Fin t) := {v | (u, v) ∈ Γ}
    have card : Fintype.card S ≤ Fintype.card (Fin 3) := by
      rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, Fintype.card_fin]
      exact (degreeAtMost_iff.1 hd).1 u
    obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le card
    refine ⟨Function.extend g Subtype.val (fun _ => u), fun v hv => ?_⟩
    let y : S := ⟨v, hv⟩
    exact ⟨g y, g.injective.extend_apply Subtype.val (fun _ => u) y⟩
  choose nbr covers using row
  exact ⟨nbr, covers⟩

private theorem host_witnesses {t : ℕ} (Γ : BipartiteGraph (Fin t)) (hd : DegreeAtMost Γ 3) :
    ∃ nbr : Fin t → Fin 3 → Fin t, ∀ X, Positive Γ X →
      ∃ π : Equiv.Perm (Fin t), ∀ u, (u, π u) ∈ X ∧ ∃ z, nbr u z = π u := by
  obtain ⟨nbr, covers⟩ := host_neighbors Γ hd
  refine ⟨nbr, fun X hX => ?_⟩
  obtain ⟨π, edges⟩ := hasPerfectMatching_iff.mp hX.2.hasPerfectMatching
  exact ⟨π, fun u => ⟨edges u, covers u (π u) (hX.1 (edges u))⟩⟩

/-- Every degree-three host supplies an instance for parity interpolation. -/
theorem hostBoard (h b : ℕ) (hh : 0 < h) (hb : 0 < b)
    (Γ : BipartiteGraph (Fin (h*b))) (hd : DegreeAtMost Γ 3) :
    Nonempty (Board (Fin (h*b) × Fin (h*b)) (Positive Γ) (Negative Γ) h (2^(8*b))) := by
  obtain ⟨nbr, good⟩ := host_witnesses Γ hd
  exact parityBoard h b hh hb (Positive Γ) (Negative Γ) nbr good (fun _ hX => hX.2)

end ACT

end

/-! ## 13. Uniform estimates for N and k -/
section

/-!
Uniform choice of matching size and block dimensions.
The constant in the final exponent depends only on the circuit exponent.
-/
namespace ACT

/-- Half the exponential rate suffices to absorb all the input gates and two constants. -/
private theorem absorb_poly (a : ℝ) (ha : 0 < a) :
    ∃ T : ℕ, ∀ t : ℕ, T ≤ t → ∀ s : ℕ,
      (2 : ℝ) ^ (a * t) ≤ ↑(s + t^2 + 2 : ℕ) → (2 : ℝ) ^ (a / 2 * t) ≤ s := by
  let x := (2 : ℝ) ^ (a / 2)
  have hx : 1 < x := Real.one_lt_rpow (by norm_num) (by positivity)
  have hx0 : 0 < x := lt_trans zero_lt_one hx
  obtain ⟨m, hm⟩ := Filter.eventually_atTop.1
    ((tendsto_pow_const_div_const_pow_of_one_lt 2 hx).eventually_lt_const
      (show (0 : ℝ) < 1 / 3 by norm_num))
  refine ⟨max 1 m, fun t ht s hs => ?_⟩
  have ht1 : (1 : ℝ) ≤ t := by exact_mod_cast (le_trans (le_max_left 1 m) ht)
  have hdiv : (t : ℝ)^2 / x^t < 1/3 := hm t (le_trans (le_max_right 1 m) ht)
  have hbig := (div_lt_iff₀ (pow_pos hx0 t)).1 hdiv
  have hsq : (1 : ℝ) ≤ (t : ℝ)^2 := by nlinarith
  have hpoly : (t : ℝ)^2 + 2 ≤ x^t := by linarith
  have hge : 2 ≤ x^t := by linarith
  have hdbl : 2 * x^t ≤ x^t * x^t := mul_le_mul_of_nonneg_right hge (pow_pos hx0 t).le
  have hexp : (2 : ℝ) ^ (a * (t : ℝ)) = x^t * x^t := by
    rw [show a * (t : ℝ) = a / 2 * t + a / 2 * t by ring,
      Real.rpow_add (by norm_num : (0 : ℝ) < 2),
      Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2)]
  rw [hexp] at hs
  push_cast at hs
  rw [Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2)]
  change x^t ≤ (s : ℝ)
  linarith

/-- The base-256 logarithm fills the available space after reserving the k vertices. -/
private theorem dimensions (T : ℕ) :
    ∃ N₀ : ℕ, ∀ N k : ℕ, N₀ ≤ N → 2 ≤ k → 2*k ≤ N →
      ∃ h b : ℕ, 0 < h ∧ 0 < b ∧ 2*h ≤ k ∧ k + 2*h*2^(8*b) ≤ N ∧
        T ≤ h*b ∧ k ≤ 1024*h ∧ N ≤ 2^(17*b)*k := by
  refine ⟨max 1024 (256^(T+1) * (4*T)), fun N k hN hk hkN => ?_⟩
  let h := max 1 (k / 512)
  have hh : 0 < h := by dsimp [h]; omega
  have hsmall : 2*h ≤ k := by dsimp [h]; omega
  have hlarge : k ≤ 1024*h := by dsimp [h]; omega
  have hroom : 256 * (4*h) ≤ N := by dsimp [h]; omega
  have h4 : 0 < 4*h := by omega
  let q := N / (4*h)
  have hq : 256 ≤ q := (Nat.le_div_iff_mul_le h4).2 hroom
  let b := Nat.log 256 q
  have hb : 0 < b := Nat.log_pos (by decide) hq
  have hfit : 256^b * (4*h) ≤ N :=
    (Nat.le_div_iff_mul_le h4).1 (Nat.pow_log_le_self 256 (show q ≠ 0 by omega))
  have htight : N < 256^(b+1) * (4*h) :=
    (Nat.div_lt_iff_lt_mul h4).1 (Nat.lt_pow_succ_log_self (by decide : 1 < 256) q)
  refine ⟨h, b, hh, hb, hsmall, ?_, ?_, hlarge, ?_⟩
  · have heq : 2*h*2^(8*b) * 2 = 256^b * (4*h) := by
      rw [pow_mul]
      change 2*h*256^b * 2 = 256^b * (4*h)
      ring
    omega
  · by_contra! hl
    have h1 := (Nat.le_mul_of_pos_right h hb).trans hl.le
    have b1 := (Nat.le_mul_of_pos_left b hh).trans hl.le
    have hupper : 256^(b+1) * (4*h) ≤ 256^(T+1) * (4*T) :=
      Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < 256) (by omega))
        (Nat.mul_le_mul_left 4 h1)
    exact (not_lt_of_ge (le_trans (le_max_right _ _) hN)) (htight.trans_le hupper)
  · calc
      N ≤ 256^(b+1) * (4*h) := htight.le
      _ ≤ 256^(b+1) * (2*k) := Nat.mul_le_mul_left _ (by omega)
      _ = 2^(8*(b+1)+1) * k := by
        rw [pow_succ 2 (8*(b+1)), pow_mul]
        change 256^(b+1) * (2*k) = 256^(b+1) * 2 * k
        ring
      _ ≤ 2^(17*b) * k := Nat.mul_le_mul_right k
        (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega))

/-- The uniform matching parameters for every sufficiently large N and 2 ≤ k ≤ N/2. -/
theorem parameters (a : ℝ) (ha : 0 < a) (t₀ : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N k : ℕ, N₀ ≤ N → 2 ≤ k → 2*k ≤ N →
    ∃ h b : ℕ, 0 < h ∧ 0 < b ∧ 2*h ≤ k ∧ k + 2*h*2^(8*b) ≤ N ∧ t₀ ≤ h*b ∧
    ∀ s : ℕ, (2:ℝ)^(a * ↑(h*b : ℕ)) ≤ ↑(s + (h*b)^2 + 2 : ℕ) → ((N:ℝ)/k)^(c * k) ≤ s := by
  obtain ⟨T, hT⟩ := absorb_poly a ha
  obtain ⟨N₀, hd⟩ := dimensions (max T t₀)
  refine ⟨a / 34816, by positivity, N₀, fun N k hN hk hkN => ?_⟩
  obtain ⟨h, b, hh, hb, hsmall, hfit, hmin, hlarge, htight⟩ := hd N k hN hk hkN
  refine ⟨h, b, hh, hb, hsmall, hfit, le_trans (le_max_right _ _) hmin, fun s hs => ?_⟩
  have hkpos : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hbase : (N : ℝ) / k ≤ (2 : ℝ)^(17*b : ℕ) :=
    (div_le_iff₀ hkpos).2 (by exact_mod_cast htight)
  have hkreal : (k : ℝ) ≤ 1024 * h := by exact_mod_cast hlarge
  calc
    ((N : ℝ)/k)^(a/34816 * k) ≤ ((2 : ℝ)^(17*b : ℕ))^(a/34816 * k) :=
      Real.rpow_le_rpow (by positivity) hbase (by positivity)
    _ = (2 : ℝ)^(↑(17*b : ℕ) * (a/34816 * k)) :=
      (Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 2) _ _).symm
    _ ≤ (2 : ℝ)^(a / 2 * ↑(h*b : ℕ)) := by
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
      push_cast
      calc
        17 * (b : ℝ) * (a / 34816 * k) = (a * b / 2048) * k := by ring
        _ ≤ (a * b / 2048) * (1024 * h) := mul_le_mul_of_nonneg_left hkreal (by positivity)
        _ = a / 2 * ((h : ℝ) * b) := by ring
    _ ≤ (s : ℝ) := hT (h*b) (le_trans (le_max_left _ _) hmin) s hs

end ACT

end

/-! ## 14. Composing the reduction and circuit lower bound -/
section

/-! # From the monotone separation theorem to unrestricted unary resolution

The proof builds a simple graph on exactly N vertices. It gives interpolation
gates to the inputs of the ordinary slot encoding directly. Thus it never needs
a syntactic transformation of a resolution derivation to a restricted formula.
-/

namespace ACT
open Cslib.CryptoNotes.MonotoneMatching

/-- Pad the board with singleton parts, embed into N vertices, and interpolate.
This statement does not assume a circuit lower bound. -/
theorem graph_reduction (h b N k : ℕ) (hh : 0 < h) (hb : 0 < b)
    (hk : 2 ≤ k) (enough : 2*h ≤ k) (space : k + 2*h*2^(8*b) ≤ N)
    (Γ : BipartiteGraph (Fin (h*b))) (hd : DegreeAtMost Γ 3) :
    ∃ G : SimpleGraph (Fin N), G.CliqueFree k ∧
      ∀ (functional : Bool) (s : ℕ), Refutes (unaryClique G k functional) s →
        ∃ C : MonotoneCircuit (Fin (h*b) × Fin (h*b)),
          C.size ≤ s + (h*b)^2 + 2 ∧ C.Separates Γ := by
  obtain ⟨B⟩ := hostBoard h b hh hb Γ hd
  let p := k - 2*h
  let d := 2^(8*b)
  have hp : Fintype.card (Board.Part h p) = k := by
    simp only [Board.Part, Fintype.card_sum, Fintype.card_fin]
    dsimp [p]
    omega
  have hl : Fintype.card (Board.Label h d p) ≤ Fintype.card (Fin N) := by
    simp only [Board.Label, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    change k + 2*h*d ≤ N at space
    rw [mul_assoc] at space
    dsimp [p]
    omega
  obtain ⟨ι⟩ := Function.Embedding.nonempty_of_card_le hl
  let slots : Fin k ≃ Board.Part h p := Fintype.equivOfCardEq
    ((Fintype.card_fin k).trans hp.symm)
  let w := B.witnesses ι slots
  refine ⟨B.graph ι, B.graph_free ι hk hp, ?_⟩
  intro functional s proof
  obtain ⟨C, size, pos, neg⟩ := interpolation w.side (Positive Γ) (Negative Γ)
    w.assign w.assign (w.inputs functional) proof
  exact ⟨C, by simpa [Fintype.card_prod, pow_two] using size,
    fun M sub pm => pos M ⟨sub, pm⟩, fun X sub surplus => neg X ⟨sub, surplus⟩⟩

/-- No assumptions are made on the proof, pivot order or reuse. -/
theorem unary_clique_lower_bound :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N k : ℕ, N₀ ≤ N → 2 ≤ k → 2*k ≤ N →
      ∃ G : SimpleGraph (Fin N), G.CliqueFree k ∧
        ∀ (functional : Bool) (s : ℕ), Refutes (unaryClique G k functional) s →
          ((N : ℝ) / (k : ℝ)) ^ (c * (k : ℝ)) ≤ (s : ℝ) := by
  obtain ⟨Γ, degree, a, ha, t₀, hard⟩ := exists_hard_graph
  obtain ⟨c, hc, N₀, dims⟩ := parameters a ha t₀
  refine ⟨c, hc, N₀, fun N k hN hk ratio => ?_⟩
  obtain ⟨h, b, hh, hb, enough, space, large, bound⟩ := dims N k hN hk ratio
  obtain ⟨G, free, convert⟩ :=
    graph_reduction h b N k hh hb hk enough space (Γ (h*b)) (degree (h*b))
  refine ⟨G, free, fun functional s proof => ?_⟩
  obtain ⟨C, size, sep⟩ := convert functional s proof
  exact bound s ((hard (h*b) large C sep).trans (by exact_mod_cast size))

end ACT

end

/-! ## 15. Minimum proof size and the power range -/
section

/-! # Worst-case unary clique in general resolution

The first theorem below supplies a minimum proof length, an actual proof
of that length, and the quantitative lower bound. The second isolates
the usual N^(Ω(k)) parameter range. -/

namespace ACT

theorem worst_case_unary_clique :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N k : ℕ, N₀ ≤ N → 2 ≤ k → 2*k ≤ N →
      ∃ G : SimpleGraph (Fin N), G.CliqueFree k ∧
        ∀ functional : Bool, ∃ S : ℕ,
          Refutes (unaryClique G k functional) S ∧
          (∀ s, Refutes (unaryClique G k functional) s → S ≤ s) ∧
          ((N : ℝ) / (k : ℝ)) ^ (c * (k : ℝ)) ≤ (S : ℝ) := by
  classical
  obtain ⟨c, hc, N₀, hard⟩ := unary_clique_lower_bound
  refine ⟨c, hc, N₀, fun N k hN hk ratio => ?_⟩
  obtain ⟨G,free,lb⟩ := hard N k hN hk ratio
  refine ⟨G, free, fun f => ?_⟩
  have h := complete (unaryClique G k f) (unary_unsat G free f)
  exact ⟨Nat.find h, Nat.find_spec h, fun _ => Nat.find_min' h, lb f _ (Nat.find_spec h)⟩

theorem power_range (ε : ℝ) (hε : 0 < ε) :
    ∃ a : ℝ, 0 < a ∧ ∃ N₀ : ℕ, ∀ N k : ℕ, N₀ ≤ N → 2 ≤ k →
      (k : ℝ) ≤ (N : ℝ) ^ (1 - ε) →
      ∃ G : SimpleGraph (Fin N), G.CliqueFree k ∧
        ∀ (functional : Bool) (s : ℕ), Refutes (unaryClique G k functional) s →
          (N : ℝ) ^ (a * (k : ℝ)) ≤ (s : ℝ) := by
  obtain ⟨c, hc, N₀, hard⟩ := unary_clique_lower_bound
  obtain ⟨M, hM⟩ := exists_nat_gt ((2:ℝ)^(ε⁻¹))
  refine ⟨ε*c, by positivity, max N₀ M, fun N k hN hk upper => ?_⟩
  have h1 : (2:ℝ)^(ε⁻¹) ≤ N := hM.le.trans (by exact_mod_cast (le_max_right N₀ M).trans hN)
  have hn : (0:ℝ) < N := lt_of_lt_of_le (by positivity) h1
  have h2 : (2:ℝ) ≤ (N:ℝ)^ε := by
    have z := Real.rpow_le_rpow (by positivity) h1 hε.le
    rwa [← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2), inv_mul_cancel₀ hε.ne',
      Real.rpow_one] at z
  have prod : (N:ℝ)^ε * (k:ℝ) ≤ N := by
    calc
      _ ≤ (N:ℝ)^ε * (N:ℝ)^(1-ε) := mul_le_mul_of_nonneg_left upper (by positivity)
      _ = _ := by rw [← Real.rpow_add hn, add_sub_cancel, Real.rpow_one]
  have rat : 2*k ≤ N := by
    exact_mod_cast (mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg k)).trans prod
  obtain ⟨G, free, lb⟩ := hard N k ((le_max_left N₀ M).trans hN) hk rat
  refine ⟨G, free, fun f s hs => ?_⟩
  have hk' : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  rw [mul_assoc ε c, Real.rpow_mul hn.le]
  exact (Real.rpow_le_rpow (by positivity) ((le_div_iff₀ hk').mpr prod)
    (by positivity)).trans (lb f s hs)
end ACT

end

/-! ## Verification commands -/
#check ACT.worst_case_unary_clique
#check ACT.power_range
#print axioms ACT.worst_case_unary_clique
#print axioms ACT.power_range
#print axioms ACT.unary_clique_lower_bound
#print axioms ACT.graph_reduction
#print axioms Cslib.CryptoNotes.MonotoneMatching.exists_hard_graph
