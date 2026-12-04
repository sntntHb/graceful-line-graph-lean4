/-
Copyright (c) 2026 Keito Takeyama
Released under the MIT license.

Negative resolution of Open Problem 2 from Kulkarni, Chakraborty, and Bagga,
"Evaluating Large Language Models on Solved and Unsolved Problems in Graph Theory"
(arXiv:2602.05059 / Unsolved Science FORM-21600):
  "If L(G) is graceful, is G graceful?"

Main formalized results (pure Lean 4.36.0 core, zero external imports):
1. `rosa_parity_obstruction`: Rosa's parity theorem for arbitrary finite simple graphs:
   every even-degree graph with |E(G)| ≡ 1 or 2 (mod 4) is not graceful.
2. `eulerian_lineGraph_parity_invariant` & `no_rosa_eulerian_counterexample`:
   for every even-degree simple graph G, its line graph L(G) is also even-degree and
   satisfies |E(L(G))| ≡ |E(G)| (mod 4); hence no Eulerian graph failing Rosa's parity
   condition can ever have a graceful line graph.
3. `form_21600_problem_2_disproof`:
   Explicit minimal connected counterexample G = K2^c + 2K2 (6 vertices, 10 edges,
   2-connected, degree sequence (3,3,3,3,4,4)):
   - G is connected and NOT graceful (`counterexampleG_not_graceful`, via exact
     automorphism + complement symmetry reduction and kernel-verified exhaustive search).
   - Its line graph L(G) (10 vertices, 24 edges) IS graceful
     (`lineGraph_counterexampleG_graceful`, witnessed by [22, 20, 15, 4, 0, 24, 23, 10, 19, 3]).
-/

namespace GracefulLineGraph

/-! ## 0. Self-Contained Pure-Core List Lemmas -/

private theorem nodup_map_on {α β : Type} {f : α → β} {l : List α}
    (hinj : ∀ x ∈ l, ∀ y ∈ l, f x = f y → x = y) (hnd : l.Nodup) :
    (l.map f).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a as ih =>
    rw [List.nodup_cons] at hnd
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih (fun x hx y hy => hinj x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy)) hnd.2⟩
    intro hmem
    rcases List.mem_map.mp hmem with ⟨b, hb, hfab⟩
    have heq := hinj b (List.mem_cons_of_mem a hb) a (List.mem_cons_self ..) hfab
    exact hnd.1 (heq ▸ hb)

private theorem nodup_map_inj {α β : Type} {f : α → β} {l : List α}
    (hinj : ∀ x y, f x = f y → x = y) (hnd : l.Nodup) :
    (l.map f).Nodup :=
  nodup_map_on (fun x _ y _ h => hinj x y h) hnd

private theorem nodup_append_helper {α : Type} {l₁ l₂ : List α}
    (h₁ : l₁.Nodup) (h₂ : l₂.Nodup) (hdisj : ∀ x ∈ l₁, x ∉ l₂) :
    (l₁ ++ l₂).Nodup := by
  induction l₁ with
  | nil => exact h₂
  | cons a as ih =>
    rw [List.nodup_cons] at h₁
    rw [List.cons_append, List.nodup_cons]
    refine ⟨?_, ih h₁.2 (fun x hx => hdisj x (List.mem_cons_of_mem a hx))⟩
    intro hmem
    rcases List.mem_append.mp hmem with ha | ha
    · exact h₁.1 ha
    · exact hdisj a (List.mem_cons_self ..) ha

private theorem nodup_flatMap_helper {α β : Type} {l : List α} {f : α → List β}
    (hnd : l.Nodup)
    (hf : ∀ a ∈ l, (f a).Nodup)
    (hdisj : ∀ a ∈ l, ∀ b ∈ l, a ≠ b → ∀ x ∈ f a, x ∉ f b) :
    (l.flatMap f).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a as ih =>
    rw [List.nodup_cons] at hnd
    rw [List.flatMap_cons]
    apply nodup_append_helper
    · exact hf a (List.mem_cons_self ..)
    · exact ih hnd.2
        (fun b hb => hf b (List.mem_cons_of_mem a hb))
        (fun b hb c hc => hdisj b (List.mem_cons_of_mem a hb) c (List.mem_cons_of_mem a hc))
    · intro x hxa hxas
      rcases List.mem_flatMap.mp hxas with ⟨b, hb, hxb⟩
      have hne : a ≠ b := fun h => hnd.1 (h ▸ hb)
      exact hdisj a (List.mem_cons_self ..) b (List.mem_cons_of_mem a hb) hne x hxa hxb

private theorem erase_length_of_mem {α : Type} [BEq α] [LawfulBEq α]
    {a : α} {l : List α} (h : a ∈ l) : (l.erase a).length + 1 = l.length := by
  induction l with
  | nil => simp at h
  | cons x xs ih =>
    by_cases hax : a = x
    · subst hax
      simp [List.erase_cons_head]
    · have hxs : a ∈ xs := by
        cases h with
        | head => exact absurd rfl hax
        | tail _ hm => exact hm
      have hbeq : (x == a) = false := beq_false_of_ne (Ne.symm hax)
      simp only [List.erase_cons, hbeq, Bool.false_eq_true, ↓reduceIte, List.length_cons]
      have := ih hxs
      omega

private theorem mem_erase_of_ne {α : Type} [BEq α] [LawfulBEq α]
    {a b : α} {l : List α} (hne : a ≠ b) (ha : a ∈ l) :
    a ∈ l.erase b := by
  induction l with
  | nil => simp at ha
  | cons x xs ih =>
    by_cases hbx : b = x
    · subst hbx
      simp only [List.erase_cons_head]
      cases ha with
      | head => exact absurd rfl hne
      | tail _ h => exact h
    · have hbeq : (x == b) = false := beq_false_of_ne (Ne.symm hbx)
      simp only [List.erase_cons, hbeq, Bool.false_eq_true, ↓reduceIte]
      cases ha with
      | head => exact List.mem_cons_self ..
      | tail _ h => exact List.mem_cons_of_mem x (ih h)

private theorem nodup_length_le_of_subset {α : Type} [DecidableEq α] :
    ∀ {l₁ l₂ : List α}, l₁.Nodup → (∀ x ∈ l₁, x ∈ l₂) → l₁.length ≤ l₂.length
  | [], _, _, _ => Nat.zero_le _
  | a :: as, l₂, hnd, hsub => by
    rw [List.nodup_cons] at hnd
    have ha : a ∈ l₂ := hsub a (List.mem_cons_self ..)
    have hsub' : ∀ x ∈ as, x ∈ l₂.erase a := by
      intro x hx
      have hne : x ≠ a := fun h => hnd.1 (h ▸ hx)
      exact mem_erase_of_ne hne (hsub x (List.mem_cons_of_mem a hx))
    have hle := nodup_length_le_of_subset hnd.2 hsub'
    have her := erase_length_of_mem ha
    simp only [List.length_cons]
    omega

private theorem nodup_get_inj {α : Type} :
    ∀ {l : List α} (_ : l.Nodup) (i j : Fin l.length), l.get i = l.get j → i = j
  | [], _, i, _, _ => Fin.elim0 i
  | a :: as, hnd, i, j, hij => by
    rw [List.nodup_cons] at hnd
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ => rfl
    | ⟨0, _⟩, ⟨j' + 1, hj⟩ =>
      exfalso
      simp only [List.get_eq_getElem, List.getElem_cons_zero, List.getElem_cons_succ] at hij
      exact hnd.1 (hij ▸ List.getElem_mem (Nat.lt_of_succ_lt_succ hj))
    | ⟨i' + 1, hi⟩, ⟨0, _⟩ =>
      exfalso
      simp only [List.get_eq_getElem, List.getElem_cons_zero, List.getElem_cons_succ] at hij
      exact hnd.1 (hij.symm ▸ List.getElem_mem (Nat.lt_of_succ_lt_succ hi))
    | ⟨i' + 1, hi⟩, ⟨j' + 1, hj⟩ =>
      simp only [List.get_eq_getElem, List.getElem_cons_succ] at hij
      have hsub := nodup_get_inj hnd.2 ⟨i', Nat.lt_of_succ_lt_succ hi⟩
        ⟨j', Nat.lt_of_succ_lt_succ hj⟩ hij
      exact Fin.ext (congrArg (fun x : Fin as.length => x.val + 1) hsub)

private theorem sum_map_zero {α : Type} (l : List α) : (l.map (fun _ => 0)).sum = 0 := by
  induction l with
  | nil => rfl
  | cons _ _ ih => simp [ih]

/-! ## 1. Finite Simple Graphs, Degrees, Connectivity, Line Graphs, and Gracefulness -/

/-- A finite simple graph on `Fin n`, represented by its deduplicated list of
canonically oriented undirected edges `(u, v)` with `u.val < v.val`. -/
structure SimpleGraph (n : Nat) : Type where
  edges : List (Fin n × Fin n)
  loopless : ∀ e ∈ edges, e.1.val < e.2.val
  nodup : edges.Nodup

/-- Undirected adjacency relation of `G`. -/
def SimpleGraph.Adj {n : Nat} (G : SimpleGraph n) (u v : Fin n) : Prop :=
  (u, v) ∈ G.edges ∨ (v, u) ∈ G.edges

/-- Reachability by a finite walk in `G`. -/
inductive SimpleGraph.Reachable {n : Nat} (G : SimpleGraph n) : Fin n → Fin n → Prop where
  | refl (u : Fin n) : G.Reachable u u
  | step {u v w : Fin n} : G.Adj u v → G.Reachable v w → G.Reachable u w

theorem SimpleGraph.Reachable.trans {n : Nat} {G : SimpleGraph n} {a b c : Fin n}
    (h₁ : G.Reachable a b) (h₂ : G.Reachable b c) : G.Reachable a c := by
  induction h₁ with
  | refl _ => exact h₂
  | step hadj _ ih => exact .step hadj (ih h₂)

theorem SimpleGraph.Reachable.symm {n : Nat} {G : SimpleGraph n} {u v : Fin n}
    (h : G.Reachable u v) : G.Reachable v u := by
  induction h with
  | refl u => exact .refl u
  | step hadj _ ih =>
    have hadj' : G.Adj _ _ := hadj.elim Or.inr Or.inl
    exact ih.trans (.step hadj' (.refl _))

/-- A graph is connected if every pair of vertices is connected by a walk. -/
def SimpleGraph.IsConnected {n : Nat} (G : SimpleGraph n) : Prop :=
  ∀ u v : Fin n, G.Reachable u v

/-- Degree of vertex `v` in `G`. -/
def SimpleGraph.deg {n : Nat} (G : SimpleGraph n) (v : Fin n) : Nat :=
  (G.edges.filter (fun e => decide (e.1 = v ∨ e.2 = v))).length

/-- Two edges share at least one endpoint. -/
def shareEndpoint {n : Nat} (e₁ e₂ : Fin n × Fin n) : Bool :=
  decide (e₁.1 = e₂.1 ∨ e₁.1 = e₂.2 ∨ e₁.2 = e₂.1 ∨ e₁.2 = e₂.2)

private theorem shareEndpoint_symm {n : Nat} (e₁ e₂ : Fin n × Fin n) :
    shareEndpoint e₁ e₂ = shareEndpoint e₂ e₁ := by
  unfold shareEndpoint
  simp only [decide_eq_decide]
  constructor
  · rintro (h | h | h | h)
    · exact Or.inl h.symm
    · exact Or.inr (Or.inr (Or.inl h.symm))
    · exact Or.inr (Or.inl h.symm)
    · exact Or.inr (Or.inr (Or.inr h.symm))
  · rintro (h | h | h | h)
    · exact Or.inl h.symm
    · exact Or.inr (Or.inr (Or.inl h.symm))
    · exact Or.inr (Or.inl h.symm)
    · exact Or.inr (Or.inr (Or.inr h.symm))

/-- All canonical pairs `(i, j)` in `Fin m × Fin m` with `i.val < j.val`. -/
def orderedPairs (m : Nat) : List (Fin m × Fin m) :=
  (List.finRange m).flatMap fun i =>
    ((List.finRange m).filter (fun j => decide (i.val < j.val))).map (fun j => (i, j))

private theorem mem_orderedPairs {m : Nat} (p : Fin m × Fin m) :
    p ∈ orderedPairs m ↔ p.1.val < p.2.val := by
  simp only [orderedPairs, List.mem_flatMap, List.mem_map, List.mem_filter,
    List.mem_finRange, true_and, decide_eq_true_eq]
  constructor
  · rintro ⟨i, j, hij, heq⟩
    cases heq
    exact hij
  · intro h
    exact ⟨p.1, p.2, h, rfl⟩

private theorem nodup_orderedPairs (m : Nat) : (orderedPairs m).Nodup := by
  unfold orderedPairs
  apply nodup_flatMap_helper (List.nodup_finRange m)
  · intro i _
    apply nodup_map_inj (fun a b h => by injection h)
    exact (List.nodup_finRange m).filter _
  · intro i₁ _ i₂ _ hne x hx₁ hx₂
    simp only [List.mem_map] at hx₁ hx₂
    rcases hx₁ with ⟨j₁, _, rfl⟩
    rcases hx₂ with ⟨j₂, _, heq⟩
    injection heq with hi _
    exact hne hi.symm

/-- The line graph `L(G)` of a finite simple graph `G`:
its vertices are `Fin G.edges.length` (the edges of `G`), and two distinct edges
are adjacent iff they share an endpoint. -/
def lineGraph {n : Nat} (G : SimpleGraph n) : SimpleGraph G.edges.length where
  edges := (orderedPairs G.edges.length).filter (fun p =>
    shareEndpoint (G.edges.get p.1) (G.edges.get p.2))
  loopless := by
    intro e he
    rw [List.mem_filter] at he
    exact (mem_orderedPairs e).mp he.1
  nodup := (nodup_orderedPairs G.edges.length).filter _

/-- Absolute difference `|a - b|` on natural numbers. -/
def absDiff (a b : Nat) : Nat :=
  if a ≤ b then b - a else a - b

theorem absDiff_symm (a b : Nat) : absDiff a b = absDiff b a := by
  unfold absDiff
  split <;> split <;> omega

theorem absDiff_mod_two (a b : Nat) : absDiff a b % 2 = (a + b) % 2 := by
  unfold absDiff
  split <;> omega

theorem absDiff_complement {m a b : Nat} (ha : a ≤ m) (hb : b ≤ m) :
    absDiff (m - a) (m - b) = absDiff a b := by
  unfold absDiff
  split <;> split <;> omega

/-- A function `f : Fin n → Nat` is a graceful labeling of `G` if it injects `Fin n`
into `{0, ..., |E(G)|}` and the induced edge labels `|f(u) - f(v)|` cover `{1, ..., |E(G)|}`. -/
def IsGracefulLabeling {n : Nat} (G : SimpleGraph n) (f : Fin n → Nat) : Prop :=
  (∀ v : Fin n, f v ≤ G.edges.length) ∧
  (∀ u v : Fin n, f u = f v → u = v) ∧
  (∀ d : Nat, 1 ≤ d → d ≤ G.edges.length →
    ∃ e ∈ G.edges, absDiff (f e.1) (f e.2) = d)

/-- A finite simple graph `G` is graceful if it admits a graceful labeling. -/
def IsGraceful {n : Nat} (G : SimpleGraph n) : Prop :=
  ∃ f : Fin n → Nat, IsGracefulLabeling G f

/-! ## 2. List Summation and Handshaking Infrastructure -/

private theorem sum_map_add {α : Type} (l : List α) (g h : α → Nat) :
    (l.map (fun x => g x + h x)).sum = (l.map g).sum + (l.map h).sum := by
  induction l with
  | nil => simp
  | cons x xs ih => simp [ih]; omega

private theorem sum_map_mod_two_eq {α : Type} (l : List α) (g h : α → Nat)
    (heq : ∀ x ∈ l, g x % 2 = h x % 2) :
    (l.map g).sum % 2 = (l.map h).sum % 2 := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    have hx := heq x (List.mem_cons_self ..)
    have hxs := ih (fun y hy => heq y (List.mem_cons_of_mem x hy))
    simp only [List.map_cons, List.sum_cons]
    omega

private theorem sum_map_even {α : Type} (l : List α) (g : α → Nat)
    (heven : ∀ x ∈ l, g x % 2 = 0) :
    (l.map g).sum % 2 = 0 := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    have hx := heven x (List.mem_cons_self ..)
    have hxs := ih (fun y hy => heven y (List.mem_cons_of_mem x hy))
    simp only [List.map_cons, List.sum_cons]
    omega

private theorem sum_single_of_nodup {α : Type} [DecidableEq α] (u : α) (g : α → Nat) :
    ∀ (l : List α), u ∈ l → l.Nodup →
      (l.map (fun v => if u = v then g v else 0)).sum = g u
  | [], hmem, _ => by simp at hmem
  | x :: xs, hmem, hnd => by
    rw [List.nodup_cons] at hnd
    simp only [List.map_cons, List.sum_cons]
    by_cases hux : u = x
    · subst hux
      have hzero : ∀ (ys : List α), (∀ v ∈ ys, u ≠ v) →
          (ys.map (fun v => if u = v then g v else 0)).sum = 0 := by
        intro ys hys
        induction ys with
        | nil => simp
        | cons y ys' ihy =>
          simp [hys y (List.mem_cons_self ..), ihy (fun z hz => hys z (List.mem_cons_of_mem y hz))]
      have hxs_zero := hzero xs (fun v hv h => hnd.1 (h ▸ hv))
      simp [hxs_zero]
    · have hmem' : u ∈ xs := by
        cases hmem with
        | head => exact absurd rfl hux
        | tail _ h => exact h
      simp [hux, sum_single_of_nodup u g xs hmem' hnd.2]

private theorem sum_finRange_single {n : Nat} (u : Fin n) (g : Fin n → Nat) :
    ((List.finRange n).map (fun v => if u = v then g v else 0)).sum = g u :=
  sum_single_of_nodup u g (List.finRange n) (List.mem_finRange u) (List.nodup_finRange n)

private theorem edgeDeg_cons {n : Nat} (e : Fin n × Fin n) (es : List (Fin n × Fin n)) (v : Fin n) :
    ((e :: es).filter (fun x => decide (x.1 = v ∨ x.2 = v))).length =
    (if e.1 = v ∨ e.2 = v then 1 else 0) +
      (es.filter (fun x => decide (x.1 = v ∨ x.2 = v))).length := by
  simp only [List.filter_cons]
  by_cases h : e.1 = v ∨ e.2 = v
  · simp [h]; omega
  · simp [h]

/-- Weighted handshaking identity: for any edge list of loopless pairs `(u, v)` (`u ≠ v`),
`∑_{e ∈ es} (g e.1 + g e.2) = ∑_{v : Fin n} deg(es, v) * g v`. -/
theorem weighted_handshaking {n : Nat} (es : List (Fin n × Fin n))
    (hloop : ∀ e ∈ es, e.1 ≠ e.2) (g : Fin n → Nat) :
    (es.map (fun e => g e.1 + g e.2)).sum =
    ((List.finRange n).map (fun v =>
      (es.filter (fun e => decide (e.1 = v ∨ e.2 = v))).length * g v)).sum := by
  induction es with
  | nil =>
    simp [sum_map_zero]
  | cons e es ih =>
    have hne : e.1 ≠ e.2 := hloop e (List.mem_cons_self ..)
    have ih' := ih (fun x hx => hloop x (List.mem_cons_of_mem e hx))
    simp only [List.map_cons, List.sum_cons, ih']
    have hstep :
        ((List.finRange n).map (fun v =>
          ((e :: es).filter (fun x => decide (x.1 = v ∨ x.2 = v))).length * g v)).sum =
        ((List.finRange n).map (fun v =>
          (if e.1 = v ∨ e.2 = v then g v else 0) +
          (es.filter (fun x => decide (x.1 = v ∨ x.2 = v))).length * g v)).sum := by
      congr 1
      apply List.map_congr_left
      intro v _
      rw [edgeDeg_cons, Nat.add_mul]
      by_cases h : e.1 = v ∨ e.2 = v <;> simp [h]
    rw [hstep, sum_map_add]
    have hpair :
        ((List.finRange n).map (fun v => if e.1 = v ∨ e.2 = v then g v else 0)).sum =
        g e.1 + g e.2 := by
      have hsplit :
          ((List.finRange n).map (fun v => if e.1 = v ∨ e.2 = v then g v else 0)).sum =
          ((List.finRange n).map (fun v =>
            (if e.1 = v then g v else 0) + (if e.2 = v then g v else 0))).sum := by
        congr 1
        apply List.map_congr_left
        intro v _
        by_cases h1 : e.1 = v
        · have h2 : e.2 ≠ v := fun h => hne (h1.trans h.symm)
          simp [h1, h2]
        · by_cases h2 : e.2 = v <;> simp [h1, h2]
      rw [hsplit, sum_map_add, sum_finRange_single, sum_finRange_single]
    rw [hpair]

theorem handshaking {n : Nat} (G : SimpleGraph n) :
    2 * G.edges.length = ((List.finRange n).map (fun v => G.deg v)).sum := by
  have hloop : ∀ e ∈ G.edges, e.1 ≠ e.2 := by
    intro e he h
    have hlt := G.loopless e he
    rw [h] at hlt
    exact Nat.lt_irrefl _ hlt
  have h := weighted_handshaking G.edges hloop (fun _ => 1)
  have h1 : (G.edges.map (fun _ => 1 + 1)).sum = 2 * G.edges.length := by
    induction G.edges with
    | nil => simp
    | cons _ _ ih => simp [ih]; omega
  rw [h1] at h
  simpa [SimpleGraph.deg] using h

/-! ## 3. Permutation Sum Lemma and Rosa's Parity Obstruction -/

/-- `sumOneTo m = 1 + 2 + ... + m`. -/
def sumOneTo : Nat → Nat
  | 0 => 0
  | m + 1 => sumOneTo m + (m + 1)

theorem two_mul_sumOneTo (m : Nat) : 2 * sumOneTo m = m * (m + 1) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    unfold sumOneTo
    rw [Nat.mul_add, ih, ← Nat.add_mul, Nat.mul_comm]

theorem sumOneTo_mod_two_of_mod_four (m : Nat) (h : m % 4 = 1 ∨ m % 4 = 2) :
    sumOneTo m % 2 = 1 := by
  have h2 := two_mul_sumOneTo m
  have hmod : (m * (m + 1)) % 4 = 2 := by
    rw [Nat.mul_mod, Nat.add_mod]
    rcases h with h1 | h2'
    · rw [h1]
    · rw [h2']
  omega

private theorem sum_erase_of_mem {a : Nat} {l : List Nat} (h : a ∈ l) :
    (l.erase a).sum + a = l.sum := by
  induction l with
  | nil => simp at h
  | cons x xs ih =>
    by_cases hax : a = x
    · subst hax
      simp [List.erase_cons_head]; omega
    · have hxs : a ∈ xs := by
        cases h with
        | head => exact absurd rfl hax
        | tail _ hm => exact hm
      have hbeq : (x == a) = false := beq_false_of_ne (Ne.symm hax)
      simp only [List.erase_cons, hbeq, Bool.false_eq_true, ↓reduceIte, List.sum_cons]
      have := ih hxs
      omega

/-- Any list of `m` natural numbers containing every integer `1, ..., m` has sum `sumOneTo m`. -/
theorem sum_eq_sumOneTo_of_covers (m : Nat) :
    ∀ l : List Nat, l.length = m →
      (∀ d : Nat, 1 ≤ d → d ≤ m → d ∈ l) →
      l.sum = sumOneTo m := by
  induction m with
  | zero =>
    intro l hl _
    cases l with
    | nil => rfl
    | cons _ _ => simp at hl
  | succ m ih =>
    intro l hl hcov
    have hm1 : m + 1 ∈ l := hcov (m + 1) (by omega) (Nat.le_refl _)
    have hlen : (l.erase (m + 1)).length = m := by
      have := erase_length_of_mem hm1
      omega
    have hcov' : ∀ d : Nat, 1 ≤ d → d ≤ m → d ∈ l.erase (m + 1) := by
      intro d hd1 hdm
      exact mem_erase_of_ne (by omega) (hcov d hd1 (by omega))
    have hsum_er := ih (l.erase (m + 1)) hlen hcov'
    have htot := sum_erase_of_mem hm1
    simp only [sumOneTo]
    omega

/-- **Rosa's Parity Theorem (1967):**
If every vertex of a finite simple graph `G` has even degree and `|E(G)| ≡ 1` or `2 (mod 4)`,
then `G` is not graceful. -/
theorem rosa_parity_obstruction {n : Nat} (G : SimpleGraph n)
    (heven : ∀ v : Fin n, G.deg v % 2 = 0)
    (hmod : G.edges.length % 4 = 1 ∨ G.edges.length % 4 = 2) :
    ¬ IsGraceful G := by
  rintro ⟨f, _, _, hcov⟩
  let diffs := G.edges.map (fun e => absDiff (f e.1) (f e.2))
  have hlen : diffs.length = G.edges.length := List.length_map ..
  have hcov' : ∀ d : Nat, 1 ≤ d → d ≤ G.edges.length → d ∈ diffs := by
    intro d hd1 hdm
    rcases hcov d hd1 hdm with ⟨e, he, hed⟩
    exact List.mem_map.mpr ⟨e, he, hed⟩
  have hsum_diffs : diffs.sum = sumOneTo G.edges.length :=
    sum_eq_sumOneTo_of_covers G.edges.length diffs hlen hcov'
  have hodd : diffs.sum % 2 = 1 := by
    rw [hsum_diffs]
    exact sumOneTo_mod_two_of_mod_four G.edges.length hmod
  have hpar1 : diffs.sum % 2 = (G.edges.map (fun e => f e.1 + f e.2)).sum % 2 :=
    sum_map_mod_two_eq G.edges (fun e => absDiff (f e.1) (f e.2))
      (fun e => f e.1 + f e.2) (fun e _ => absDiff_mod_two (f e.1) (f e.2))
  have hloop : ∀ e ∈ G.edges, e.1 ≠ e.2 := by
    intro e he h
    have hlt := G.loopless e he
    rw [h] at hlt
    exact Nat.lt_irrefl _ hlt
  have hhand := weighted_handshaking G.edges hloop f
  have hev_sum : ((List.finRange n).map (fun v => G.deg v * f v)).sum % 2 = 0 := by
    apply sum_map_even
    intro v _
    rw [Nat.mul_mod, heven v]
    simp
  rw [hpar1, hhand] at hodd
  change ((List.finRange n).map (fun v => G.deg v * f v)).sum % 2 = 1 at hodd
  omega

/-! ## 4. Eulerian Line-Graph Parity Invariance -/

private theorem filter_orderedPairs_deg {m : Nat} (P : Fin m → Fin m → Bool)
    (hsym : ∀ a b, P a b = P b a) (i : Fin m) :
    (((orderedPairs m).filter (fun p => P p.1 p.2)).filter
      (fun p => decide (p.1 = i ∨ p.2 = i))).length =
    ((List.finRange m).filter (fun j => decide (j ≠ i) && P i j)).length := by
  let L₁ := ((orderedPairs m).filter (fun p => P p.1 p.2)).filter
    (fun p => decide (p.1 = i ∨ p.2 = i))
  let L₂ := (List.finRange m).filter (fun j => decide (j ≠ i) && P i j)
  let other : Fin m × Fin m → Fin m := fun p => if p.1 = i then p.2 else p.1
  have hnd₁ : L₁.Nodup := ((nodup_orderedPairs m).filter _).filter _
  have hnd₂ : L₂.Nodup := (List.nodup_finRange m).filter _
  have hmap_nd : (L₁.map other).Nodup := by
    apply nodup_map_on _ hnd₁
    intro p hp q hq heq
    simp only [L₁, List.mem_filter, mem_orderedPairs, decide_eq_true_eq] at hp hq
    rcases hp with ⟨⟨hplt, _⟩, hp1 | hp2⟩ <;> rcases hq with ⟨⟨hqlt, _⟩, hq1 | hq2⟩
    · simp only [other, hp1, hq1, ↓reduceIte] at heq
      exact Prod.ext (hp1.trans hq1.symm) heq
    · have hqne : q.1 ≠ i := fun h => Nat.lt_irrefl _ (h ▸ hq2 ▸ hqlt)
      simp only [other, hp1, hqne, ↓reduceIte] at heq
      have : p.1.val < p.2.val := hplt
      rw [hp1, heq] at this
      rw [hq2] at hqlt
      omega
    · have hpne : p.1 ≠ i := fun h => Nat.lt_irrefl _ (h ▸ hp2 ▸ hplt)
      simp only [other, hpne, hq1, ↓reduceIte] at heq
      have : q.1.val < q.2.val := hqlt
      rw [hq1, ← heq] at this
      rw [hp2] at hplt
      omega
    · have hpne : p.1 ≠ i := fun h => Nat.lt_irrefl _ (h ▸ hp2 ▸ hplt)
      have hqne : q.1 ≠ i := fun h => Nat.lt_irrefl _ (h ▸ hq2 ▸ hqlt)
      simp only [other, hpne, hqne, ↓reduceIte] at heq
      exact Prod.ext heq (hp2.trans hq2.symm)
  have hsub₁ : ∀ j ∈ L₁.map other, j ∈ L₂ := by
    intro j hj
    rcases List.mem_map.mp hj with ⟨p, hp, rfl⟩
    simp only [L₁, List.mem_filter, mem_orderedPairs, decide_eq_true_eq] at hp
    rcases hp with ⟨⟨hplt, hP⟩, hp1 | hp2⟩
    · simp only [other, hp1, ↓reduceIte, L₂, List.mem_filter, List.mem_finRange, true_and,
        Bool.and_eq_true, decide_eq_true_eq]
      refine ⟨fun h => Nat.lt_irrefl _ (hp1 ▸ h ▸ hplt), ?_⟩
      rwa [← hp1]
    · have hpne : p.1 ≠ i := fun h => Nat.lt_irrefl _ (h ▸ hp2 ▸ hplt)
      simp only [other, hpne, ↓reduceIte, L₂, List.mem_filter, List.mem_finRange, true_and,
        Bool.and_eq_true, decide_eq_true_eq]
      refine ⟨hpne, ?_⟩
      rw [hsym, ← hp2]
      exact hP
  have hsub₂ : ∀ j ∈ L₂, j ∈ L₁.map other := by
    intro j hj
    simp only [L₂, List.mem_filter, List.mem_finRange, true_and, Bool.and_eq_true,
      decide_eq_true_eq] at hj
    rcases hj with ⟨hne, hP⟩
    have hcases : i.val < j.val ∨ j.val < i.val := by
      have : i.val ≠ j.val := fun h => hne (Fin.ext h).symm
      omega
    rcases hcases with hlt | hlt
    · apply List.mem_map.mpr
      refine ⟨(i, j), ?_, by simp [other]⟩
      simp only [L₁, List.mem_filter, mem_orderedPairs, decide_eq_true_eq]
      exact ⟨⟨hlt, hP⟩, Or.inl trivial⟩
    · apply List.mem_map.mpr
      refine ⟨(j, i), ?_, by simp [other, hne]⟩
      simp only [L₁, List.mem_filter, mem_orderedPairs, decide_eq_true_eq]
      exact ⟨⟨hlt, by rw [hsym]; exact hP⟩, Or.inr trivial⟩
  have hle₁ := nodup_length_le_of_subset hmap_nd hsub₁
  have hle₂ := nodup_length_le_of_subset hnd₂ hsub₂
  simp only [List.length_map] at hle₁ hle₂
  exact Nat.le_antisymm hle₁ hle₂

private theorem length_filter_finRange_get {α : Type} (l : List α) (p : α → Bool) :
    ((List.finRange l.length).filter (fun i => p (l.get i))).length = (l.filter p).length := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.length_cons]
    rw [List.finRange_succ, List.filter_cons, List.filter_cons]
    have hmap :
        (((List.finRange xs.length).map Fin.succ).filter
          (fun i : Fin (xs.length + 1) => p ((x :: xs).get i))).length =
        ((List.finRange xs.length).filter (fun i => p (xs.get i))).length := by
      rw [List.filter_map, List.length_map]
      rfl
    have h0 : p ((x :: xs).get 0) = p x := rfl
    rw [h0]
    cases hpx : p x
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [hmap, ih]
    · simp only [↓reduceIte, List.length_cons]
      rw [hmap, ih]

private theorem deg_ge_one_of_mem_edges {n : Nat} (G : SimpleGraph n) (i : Fin G.edges.length) :
    1 ≤ G.deg (G.edges.get i).1 ∧ 1 ≤ G.deg (G.edges.get i).2 := by
  constructor
  · have : G.edges.get i ∈ G.edges.filter
        (fun e => decide (e.1 = (G.edges.get i).1 ∨ e.2 = (G.edges.get i).1)) := by
      simp
    exact List.length_pos_of_mem this
  · have : G.edges.get i ∈ G.edges.filter
        (fun e => decide (e.1 = (G.edges.get i).2 ∨ e.2 = (G.edges.get i).2)) := by
      simp
    exact List.length_pos_of_mem this

/-- Degree formula for vertices of the line graph `L(G)`:
for every edge `e_i = (u, v)` of a simple graph `G`,
`deg_{L(G)}(e_i) = (deg_G(u) - 1) + (deg_G(v) - 1)`. -/
theorem lineGraph_deg {n : Nat} (G : SimpleGraph n) (i : Fin G.edges.length) :
    (lineGraph G).deg i =
      (G.deg (G.edges.get i).1 - 1) + (G.deg (G.edges.get i).2 - 1) := by
  unfold SimpleGraph.deg lineGraph
  dsimp only
  have hsym : ∀ a b : Fin G.edges.length,
      shareEndpoint (G.edges.get a) (G.edges.get b) =
      shareEndpoint (G.edges.get b) (G.edges.get a) :=
    fun a b => shareEndpoint_symm (G.edges.get a) (G.edges.get b)
  rw [filter_orderedPairs_deg (fun a b => shareEndpoint (G.edges.get a) (G.edges.get b)) hsym i]
  let ei := G.edges.get i
  let u := ei.1
  let v := ei.2
  have huv : u.val < v.val := G.loopless ei (List.get_mem ..)
  let pu : Fin G.edges.length → Bool := fun j =>
    decide (j ≠ i) && decide ((G.edges.get j).1 = u ∨ (G.edges.get j).2 = u)
  let pv : Fin G.edges.length → Bool := fun j =>
    decide (j ≠ i) && decide ((G.edges.get j).1 = v ∨ (G.edges.get j).2 = v)
  have hdisj : ∀ j : Fin G.edges.length, ¬ (pu j = true ∧ pv j = true) := by
    intro j ⟨hju, hjv⟩
    simp only [pu, pv, Bool.and_eq_true, decide_eq_true_eq] at hju hjv
    have hjlt : (G.edges.get j).1.val < (G.edges.get j).2.val :=
      G.loopless (G.edges.get j) (List.get_mem ..)
    have heq_ej : G.edges.get j = ei := by
      rcases hju.2 with h1 | h1 <;> rcases hjv.2 with h2 | h2
      · rw [h1] at h2; exact absurd (congrArg Fin.val h2) (by omega)
      · exact Prod.ext h1 h2
      · rw [h1, h2] at hjlt; omega
      · rw [h1] at h2; exact absurd (congrArg Fin.val h2) (by omega)
    exact hju.1 (nodup_get_inj G.nodup j i heq_ej)
  have hor : ∀ j : Fin G.edges.length,
      (decide (j ≠ i) && shareEndpoint ei (G.edges.get j)) = (pu j || pv j) := by
    intro j
    rw [shareEndpoint_symm]
    unfold shareEndpoint
    simp only [pu, pv, u, v]
    cases hj : decide (j ≠ i)
    · simp
    · simp only [Bool.true_and]
      have hdor : ∀ (P Q : Prop) [Decidable P] [Decidable Q],
          (decide P || decide Q) = decide (P ∨ Q) := by
        intro P Q _ _
        by_cases hP : P <;> by_cases hQ : Q <;> simp [hP, hQ]
      rw [hdor, decide_eq_decide]
      constructor
      · rintro (h | h | h | h)
        · exact Or.inl (Or.inl h)
        · exact Or.inr (Or.inl h)
        · exact Or.inl (Or.inr h)
        · exact Or.inr (Or.inr h)
      · rintro ((h | h) | (h | h))
        · exact Or.inl h
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inr h))
  have hfilter_or : ∀ (l : List (Fin G.edges.length)),
      (l.filter (fun j => pu j || pv j)).length =
      (l.filter pu).length + (l.filter pv).length := by
    intro l
    induction l with
    | nil => simp
    | cons x xs ih =>
      simp only [List.filter_cons]
      cases hpx : pu x <;> cases hqx : pv x
      · simp [ih]
      · simp [ih]; omega
      · simp [ih]; omega
      · exact absurd ⟨hpx, hqx⟩ (hdisj x)
  have hcount : ∀ (w : Fin n) (hw : ei.1 = w ∨ ei.2 = w),
      ((List.finRange G.edges.length).filter
        (fun j => decide (j ≠ i) && decide ((G.edges.get j).1 = w ∨ (G.edges.get j).2 = w))).length + 1 =
      (G.edges.filter (fun e => decide (e.1 = w ∨ e.2 = w))).length := by
    intro w hw
    rw [← length_filter_finRange_get G.edges (fun e => decide (e.1 = w ∨ e.2 = w))]
    have hsplit : ∀ (l : List (Fin G.edges.length)), l.Nodup → i ∈ l →
        (l.filter (fun j => decide (j ≠ i) && decide ((G.edges.get j).1 = w ∨ (G.edges.get j).2 = w))).length + 1 =
        (l.filter (fun j => decide ((G.edges.get j).1 = w ∨ (G.edges.get j).2 = w))).length := by
      intro l hnd hmem
      induction l with
      | nil => simp at hmem
      | cons x xs ih =>
        rw [List.nodup_cons] at hnd
        by_cases hxi : x = i
        · subst hxi
          have hno : ∀ j ∈ xs, j ≠ x := fun j hj h => hnd.1 (h ▸ hj)
          have hsame : xs.filter (fun j => decide (j ≠ x) && decide ((G.edges.get j).1 = w ∨ (G.edges.get j).2 = w)) =
              xs.filter (fun j => decide ((G.edges.get j).1 = w ∨ (G.edges.get j).2 = w)) := by
            apply List.filter_congr
            intro j hj
            simp [hno j hj]
          simp only [List.filter_cons, ne_eq, not_true_eq_false, decide_false, Bool.false_and,
            hsame]
          have hxw : decide ((G.edges.get x).1 = w ∨ (G.edges.get x).2 = w) = true :=
            decide_eq_true hw
          rw [hxw]
          simp
        · have hmem' : i ∈ xs := by
            cases hmem with
            | head => exact absurd rfl hxi
            | tail _ h => exact h
          have hxi_b : decide (x ≠ i) = true := decide_eq_true hxi
          rw [List.filter_cons, hxi_b, Bool.true_and, List.filter_cons]
          have ih' := ih hnd.2 hmem'
          cases hxw : decide ((G.edges.get x).1 = w ∨ (G.edges.get x).2 = w)
          · simp only [Bool.false_eq_true, ↓reduceIte]
            exact ih'
          · simp only [↓reduceIte, List.length_cons]
            omega
    exact hsplit (List.finRange G.edges.length) (List.nodup_finRange _) (List.mem_finRange i)
  have hcu := hcount u (Or.inl rfl)
  have hcv := hcount v (Or.inr rfl)
  have hcongr :
      (List.finRange G.edges.length).filter (fun j => decide (j ≠ i) && shareEndpoint ei (G.edges.get j)) =
      (List.finRange G.edges.length).filter (fun j => pu j || pv j) := by
    apply List.filter_congr
    intro j _
    exact hor j
  rw [hcongr, hfilter_or]
  change ((List.finRange G.edges.length).filter
      (fun j => decide (j ≠ i) && decide ((G.edges.get j).1 = u ∨ (G.edges.get j).2 = u))).length +
    ((List.finRange G.edges.length).filter
      (fun j => decide (j ≠ i) && decide ((G.edges.get j).1 = v ∨ (G.edges.get j).2 = v))).length =
    ((G.edges.filter (fun e => decide (e.1 = u ∨ e.2 = u))).length - 1) +
    ((G.edges.filter (fun e => decide (e.1 = v ∨ e.2 = v))).length - 1)
  omega

private theorem sum_finRange_get_map {α : Type} (l : List α) (h : α → Nat) :
    ((List.finRange l.length).map (fun i => h (l.get i))).sum = (l.map h).sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.length_cons]
    rw [List.finRange_succ, List.map_cons, List.sum_cons, List.map_cons, List.sum_cons]
    rw [List.map_map]
    congr 1

/-- **Exact Line-Graph Edge Count Formula:**
For every finite simple graph `G`,
`2 * |E(L(G))| = ∑_{v : Fin n} deg_G(v) * (deg_G(v) - 1)`. -/
theorem two_mul_lineGraph_edges {n : Nat} (G : SimpleGraph n) :
    2 * (lineGraph G).edges.length =
      ((List.finRange n).map (fun v => G.deg v * (G.deg v - 1))).sum := by
  rw [handshaking (lineGraph G)]
  have h1 :
      ((List.finRange G.edges.length).map (fun i => (lineGraph G).deg i)).sum =
      ((List.finRange G.edges.length).map (fun i =>
        (G.deg (G.edges.get i).1 - 1) + (G.deg (G.edges.get i).2 - 1))).sum := by
    congr 1
    apply List.map_congr_left
    intro i _
    exact lineGraph_deg G i
  rw [h1, sum_finRange_get_map G.edges (fun e => (G.deg e.1 - 1) + (G.deg e.2 - 1))]
  have hloop : ∀ e ∈ G.edges, e.1 ≠ e.2 := by
    intro e he h
    have hlt := G.loopless e he
    rw [h] at hlt
    exact Nat.lt_irrefl _ hlt
  exact weighted_handshaking G.edges hloop (fun v => G.deg v - 1)

private theorem sum_map_mod_eight_eq {α : Type} (l : List α) (g h : α → Nat)
    (heq : ∀ x ∈ l, g x % 8 = h x % 8) :
    (l.map g).sum % 8 = (l.map h).sum % 8 := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    have hx := heq x (List.mem_cons_self ..)
    have hxs := ih (fun y hy => heq y (List.mem_cons_of_mem x hy))
    simp only [List.map_cons, List.sum_cons]
    omega

private theorem even_mul_pred_mod_eight (d : Nat) (hd : d % 2 = 0) :
    (d * (d - 1)) % 8 = d % 8 := by
  cases d with
  | zero => rfl
  | succ d' =>
    have hcases : (d' + 1) % 8 = 0 ∨ (d' + 1) % 8 = 2 ∨
                  (d' + 1) % 8 = 4 ∨ (d' + 1) % 8 = 6 := by omega
    have hsub : (d' + 1) - 1 = d' := by omega
    rw [hsub, Nat.mul_mod]
    rcases hcases with h0 | h2 | h4 | h6
    · have : d' % 8 = 7 := by omega
      rw [h0, this]
    · have : d' % 8 = 1 := by omega
      rw [h2, this]
    · have : d' % 8 = 3 := by omega
      rw [h4, this]
    · have : d' % 8 = 5 := by omega
      rw [h6, this]

/-- **Eulerian Line-Graph Parity Invariance Theorem:**
For every finite simple graph `G` whose vertices all have even degree:
1. Every vertex of `L(G)` also has even degree;
2. `|E(L(G))| ≡ |E(G)| (mod 4)`. -/
theorem eulerian_lineGraph_parity_invariant {n : Nat} (G : SimpleGraph n)
    (heven : ∀ v : Fin n, G.deg v % 2 = 0) :
    (∀ e : Fin G.edges.length, (lineGraph G).deg e % 2 = 0) ∧
    (lineGraph G).edges.length % 4 = G.edges.length % 4 := by
  constructor
  · intro e
    rw [lineGraph_deg G e]
    have ⟨h1, h2⟩ := deg_ge_one_of_mem_edges G e
    have he1 := heven (G.edges.get e).1
    have he2 := heven (G.edges.get e).2
    omega
  · have hL := two_mul_lineGraph_edges G
    have hG := handshaking G
    have hmod8 :
        ((List.finRange n).map (fun v => G.deg v * (G.deg v - 1))).sum % 8 =
        ((List.finRange n).map (fun v => G.deg v)).sum % 8 := by
      apply sum_map_mod_eight_eq
      intro v _
      exact even_mul_pred_mod_eight (G.deg v) (heven v)
    rw [← hL, ← hG] at hmod8
    omega

/-- **Corollary:** No even-degree graph failing Rosa's parity condition can have a graceful
line graph; both `G` and `L(G)` fail to be graceful. -/
theorem no_rosa_eulerian_counterexample {n : Nat} (G : SimpleGraph n)
    (heven : ∀ v : Fin n, G.deg v % 2 = 0)
    (hmod : G.edges.length % 4 = 1 ∨ G.edges.length % 4 = 2) :
    ¬ IsGraceful G ∧ ¬ IsGraceful (lineGraph G) := by
  have ⟨hLeven, hLmod⟩ := eulerian_lineGraph_parity_invariant G heven
  refine ⟨rosa_parity_obstruction G heven hmod, ?_⟩
  apply rosa_parity_obstruction (lineGraph G) hLeven
  omega

/-! ## 5. Minimal Connected Counterexample `G = K2^c + 2K2` (`n = 6, m = 10`) -/

/-- Edge list of the 6-vertex, 10-edge graph `G = K2^c + 2K2`. -/
def counterexampleEdges : List (Fin 6 × Fin 6) :=
  [ (⟨0, by decide⟩, ⟨2, by decide⟩),
    (⟨0, by decide⟩, ⟨3, by decide⟩),
    (⟨0, by decide⟩, ⟨4, by decide⟩),
    (⟨0, by decide⟩, ⟨5, by decide⟩),
    (⟨1, by decide⟩, ⟨2, by decide⟩),
    (⟨1, by decide⟩, ⟨3, by decide⟩),
    (⟨1, by decide⟩, ⟨4, by decide⟩),
    (⟨1, by decide⟩, ⟨5, by decide⟩),
    (⟨2, by decide⟩, ⟨5, by decide⟩),
    (⟨3, by decide⟩, ⟨4, by decide⟩) ]

/-- The 6-vertex, 10-edge connected simple graph `G = K2^c + 2K2`. -/
def counterexampleG : SimpleGraph 6 where
  edges := counterexampleEdges
  loopless := by decide
  nodup := by decide

theorem counterexampleG_edge_count : counterexampleG.edges.length = 10 := rfl

theorem lineGraph_counterexampleG_edge_count :
    (lineGraph counterexampleG).edges.length = 24 := by decide

private theorem reach_from_zero (v : Fin 6) :
    counterexampleG.Reachable ⟨0, by decide⟩ v := by
  rcases v with ⟨val, hlt⟩
  match val with
  | 0 => exact .refl _
  | 1 =>
    exact .step (v := ⟨2, by decide⟩) (Or.inl (by decide))
      (.step (Or.inr (show (⟨1, by decide⟩, ⟨2, by decide⟩) ∈ counterexampleG.edges by decide))
        (.refl _))
  | 2 => exact .step (Or.inl (show (⟨0, by decide⟩, ⟨2, by decide⟩) ∈ counterexampleG.edges by decide)) (.refl _)
  | 3 => exact .step (Or.inl (show (⟨0, by decide⟩, ⟨3, by decide⟩) ∈ counterexampleG.edges by decide)) (.refl _)
  | 4 => exact .step (Or.inl (show (⟨0, by decide⟩, ⟨4, by decide⟩) ∈ counterexampleG.edges by decide)) (.refl _)
  | 5 => exact .step (Or.inl (show (⟨0, by decide⟩, ⟨5, by decide⟩) ∈ counterexampleG.edges by decide)) (.refl _)
  | _ + 6 => omega

/-- `counterexampleG` is connected. -/
theorem counterexampleG_connected : counterexampleG.IsConnected := by
  intro u v
  exact (reach_from_zero u).symm.trans (reach_from_zero v)

/-! ### 5a. Explicit Graceful Labeling of `L(counterexampleG)` (`10` vertices, `24` edges) -/

/-- Explicit graceful labeling `fL : Fin 10 → {0, ..., 24}` of `L(counterexampleG)`. -/
def witnessLabelingL : Fin 10 → Nat
  | ⟨0, _⟩ => 22
  | ⟨1, _⟩ => 20
  | ⟨2, _⟩ => 15
  | ⟨3, _⟩ => 4
  | ⟨4, _⟩ => 0
  | ⟨5, _⟩ => 24
  | ⟨6, _⟩ => 23
  | ⟨7, _⟩ => 10
  | ⟨8, _⟩ => 19
  | ⟨9, _⟩ => 3

private theorem witnessLabelingL_bound :
    ∀ v : Fin 10, witnessLabelingL v ≤ (lineGraph counterexampleG).edges.length := by
  decide

private theorem witnessLabelingL_inj :
    ∀ u v : Fin 10, witnessLabelingL u = witnessLabelingL v → u = v := by
  decide

private theorem witnessLabelingL_covers :
    ∀ d : Fin 24, ∃ e ∈ (lineGraph counterexampleG).edges,
      absDiff (witnessLabelingL e.1) (witnessLabelingL e.2) = d.val + 1 := by
  decide

/-- The line graph `L(counterexampleG)` (10 vertices, 24 edges) IS graceful. -/
theorem lineGraph_counterexampleG_graceful :
    IsGraceful (lineGraph counterexampleG) := by
  refine ⟨witnessLabelingL, witnessLabelingL_bound, witnessLabelingL_inj, ?_⟩
  intro d hd1 hdm
  rw [lineGraph_counterexampleG_edge_count] at hdm
  have h := witnessLabelingL_covers ⟨d - 1, by omega⟩
  simpa [show d - 1 + 1 = d by omega] using h

/-! ### 5b. Proof that `counterexampleG` Is NOT Graceful (Symmetry Reduction + Kernel Search) -/

/-- Automorphisms of `counterexampleG` preserve `IsGracefulLabeling`. -/
private theorem graceful_comp_aut (σ : Fin 6 → Fin 6)
    (hbij : ∀ u v : Fin 6, σ u = σ v → u = v)
    (hpres_inv : ∀ e ∈ counterexampleG.edges,
      ∃ e' ∈ counterexampleG.edges,
        (σ e'.1 = e.1 ∧ σ e'.2 = e.2) ∨ (σ e'.1 = e.2 ∧ σ e'.2 = e.1))
    {f : Fin 6 → Nat} (hf : IsGracefulLabeling counterexampleG f) :
    IsGracefulLabeling counterexampleG (fun v => f (σ v)) := by
  rcases hf with ⟨hbd, hinj, hcov⟩
  refine ⟨fun v => hbd (σ v), fun u v h => hbij u v (hinj _ _ h), ?_⟩
  intro d hd1 hdm
  rcases hcov d hd1 hdm with ⟨e, he, hed⟩
  rcases hpres_inv e he with ⟨e', he', ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
  · refine ⟨e', he', ?_⟩
    dsimp only
    rw [h1, h2]
    exact hed
  · refine ⟨e', he', ?_⟩
    dsimp only
    rw [h1, h2, absDiff_symm]
    exact hed

/-- Complementing a graceful labeling `x ↦ m - x` preserves gracefulness. -/
private theorem graceful_complement {n : Nat} {G : SimpleGraph n} {f : Fin n → Nat}
    (hf : IsGracefulLabeling G f) :
    IsGracefulLabeling G (fun v => G.edges.length - f v) := by
  rcases hf with ⟨hbd, hinj, hcov⟩
  refine ⟨fun v => by dsimp only; omega, ?_, ?_⟩
  · intro u v h
    dsimp only at h
    have hu := hbd u
    have hv := hbd v
    exact hinj u v (by omega)
  · intro d hd1 hdm
    rcases hcov d hd1 hdm with ⟨e, he, hed⟩
    refine ⟨e, he, ?_⟩
    dsimp only
    rw [absDiff_complement (hbd e.1) (hbd e.2)]
    exact hed

private def swap01 : Fin 6 → Fin 6
  | ⟨0, _⟩ => ⟨1, by decide⟩
  | ⟨1, _⟩ => ⟨0, by decide⟩
  | v => v

private def swap25 : Fin 6 → Fin 6
  | ⟨2, _⟩ => ⟨5, by decide⟩
  | ⟨5, _⟩ => ⟨2, by decide⟩
  | v => v

private def swap34 : Fin 6 → Fin 6
  | ⟨3, _⟩ => ⟨4, by decide⟩
  | ⟨4, _⟩ => ⟨3, by decide⟩
  | v => v

private def swap25_34 : Fin 6 → Fin 6
  | ⟨2, _⟩ => ⟨3, by decide⟩
  | ⟨3, _⟩ => ⟨2, by decide⟩
  | ⟨4, _⟩ => ⟨5, by decide⟩
  | ⟨5, _⟩ => ⟨4, by decide⟩
  | v => v

private theorem graceful_swap01 {f : Fin 6 → Nat} (hf : IsGracefulLabeling counterexampleG f) :
    IsGracefulLabeling counterexampleG (fun v => f (swap01 v)) :=
  graceful_comp_aut swap01 (by decide) (by decide) hf

private theorem graceful_swap25 {f : Fin 6 → Nat} (hf : IsGracefulLabeling counterexampleG f) :
    IsGracefulLabeling counterexampleG (fun v => f (swap25 v)) :=
  graceful_comp_aut swap25 (by decide) (by decide) hf

private theorem graceful_swap34 {f : Fin 6 → Nat} (hf : IsGracefulLabeling counterexampleG f) :
    IsGracefulLabeling counterexampleG (fun v => f (swap34 v)) :=
  graceful_comp_aut swap34 (by decide) (by decide) hf

private theorem graceful_swap25_34 {f : Fin 6 → Nat} (hf : IsGracefulLabeling counterexampleG f) :
    IsGracefulLabeling counterexampleG (fun v => f (swap25_34 v)) :=
  graceful_comp_aut swap25_34 (by decide) (by decide) hf

/-- Canonical symmetry-broken condition for a graceful labeling of `counterexampleG`. -/
def IsCanonical (g : Fin 6 → Nat) : Prop :=
  g ⟨0, by decide⟩ < g ⟨1, by decide⟩ ∧
  g ⟨0, by decide⟩ + g ⟨1, by decide⟩ ≤ 10 ∧
  g ⟨2, by decide⟩ < g ⟨5, by decide⟩ ∧
  g ⟨3, by decide⟩ < g ⟨4, by decide⟩ ∧
  g ⟨2, by decide⟩ < g ⟨3, by decide⟩

/-- Every graceful labeling of `counterexampleG` can be normalized to a canonical one. -/
private theorem exists_canonical_of_graceful {f : Fin 6 → Nat}
    (hf : IsGracefulLabeling counterexampleG f) :
    ∃ g : Fin 6 → Nat, IsGracefulLabeling counterexampleG g ∧ IsCanonical g := by
  have ⟨g₁, hg₁, hsum₁⟩ : ∃ g₁, IsGracefulLabeling counterexampleG g₁ ∧
      g₁ ⟨0, by decide⟩ + g₁ ⟨1, by decide⟩ ≤ 10 := by
    by_cases h : f ⟨0, by decide⟩ + f ⟨1, by decide⟩ ≤ 10
    · exact ⟨f, hf, h⟩
    · refine ⟨fun v => 10 - f v, graceful_complement hf, ?_⟩
      dsimp only
      have h0 : f ⟨0, by decide⟩ ≤ 10 := hf.1 ⟨0, by decide⟩
      have h1 : f ⟨1, by decide⟩ ≤ 10 := hf.1 ⟨1, by decide⟩
      omega
  have ⟨g₂, hg₂, h01, hsum₂⟩ : ∃ g₂, IsGracefulLabeling counterexampleG g₂ ∧
      g₂ ⟨0, by decide⟩ < g₂ ⟨1, by decide⟩ ∧ g₂ ⟨0, by decide⟩ + g₂ ⟨1, by decide⟩ ≤ 10 := by
    have hne : g₁ ⟨0, by decide⟩ ≠ g₁ ⟨1, by decide⟩ := fun h => by
      have := hg₁.2.1 _ _ h; simp at this
    by_cases h : g₁ ⟨0, by decide⟩ < g₁ ⟨1, by decide⟩
    · exact ⟨g₁, hg₁, h, hsum₁⟩
    · refine ⟨fun v => g₁ (swap01 v), graceful_swap01 hg₁, ?_, ?_⟩
      · simp only [swap01]; omega
      · simp only [swap01]; omega
  have ⟨g₃, hg₃, h01₃, hsum₃, h25⟩ : ∃ g₃, IsGracefulLabeling counterexampleG g₃ ∧
      g₃ ⟨0, by decide⟩ < g₃ ⟨1, by decide⟩ ∧ g₃ ⟨0, by decide⟩ + g₃ ⟨1, by decide⟩ ≤ 10 ∧
      g₃ ⟨2, by decide⟩ < g₃ ⟨5, by decide⟩ := by
    have hne : g₂ ⟨2, by decide⟩ ≠ g₂ ⟨5, by decide⟩ := fun h => by
      have := hg₂.2.1 _ _ h; simp at this
    by_cases h : g₂ ⟨2, by decide⟩ < g₂ ⟨5, by decide⟩
    · exact ⟨g₂, hg₂, h01, hsum₂, h⟩
    · refine ⟨fun v => g₂ (swap25 v), graceful_swap25 hg₂, h01, hsum₂, ?_⟩
      simp only [swap25]; omega
  have ⟨g₄, hg₄, h01₄, hsum₄, h25₄, h34⟩ : ∃ g₄, IsGracefulLabeling counterexampleG g₄ ∧
      g₄ ⟨0, by decide⟩ < g₄ ⟨1, by decide⟩ ∧ g₄ ⟨0, by decide⟩ + g₄ ⟨1, by decide⟩ ≤ 10 ∧
      g₄ ⟨2, by decide⟩ < g₄ ⟨5, by decide⟩ ∧ g₄ ⟨3, by decide⟩ < g₄ ⟨4, by decide⟩ := by
    have hne : g₃ ⟨3, by decide⟩ ≠ g₃ ⟨4, by decide⟩ := fun h => by
      have := hg₃.2.1 _ _ h; simp at this
    by_cases h : g₃ ⟨3, by decide⟩ < g₃ ⟨4, by decide⟩
    · exact ⟨g₃, hg₃, h01₃, hsum₃, h25, h⟩
    · refine ⟨fun v => g₃ (swap34 v), graceful_swap34 hg₃, h01₃, hsum₃, h25, ?_⟩
      simp only [swap34]; omega
  have hne23 : g₄ ⟨2, by decide⟩ ≠ g₄ ⟨3, by decide⟩ := fun h => by
    have := hg₄.2.1 _ _ h; simp at this
  by_cases h : g₄ ⟨2, by decide⟩ < g₄ ⟨3, by decide⟩
  · exact ⟨g₄, hg₄, h01₄, hsum₄, h25₄, h34, h⟩
  · refine ⟨fun v => g₄ (swap25_34 v), graceful_swap25_34 hg₄, h01₄, hsum₄, ?_, ?_, ?_⟩
    · simp only [swap25_34]; exact h34
    · simp only [swap25_34]; exact h25₄
    · simp only [swap25_34]; omega

/-- Edge differences of a graceful labeling are pairwise distinct. -/
private theorem graceful_edgeDiffs_nodup {n : Nat} {G : SimpleGraph n} {f : Fin n → Nat}
    (hf : IsGracefulLabeling G f) :
    (G.edges.map (fun e => absDiff (f e.1) (f e.2))).Nodup := by
  let diffs := G.edges.map (fun e => absDiff (f e.1) (f e.2))
  have hlen : diffs.length = G.edges.length := List.length_map ..
  have hcov : ∀ d : Nat, 1 ≤ d → d ≤ G.edges.length → d ∈ diffs := by
    intro d hd1 hdm
    rcases hf.2.2 d hd1 hdm with ⟨e, he, hed⟩
    exact List.mem_map.mpr ⟨e, he, hed⟩
  exact nodup_of_covers G.edges.length diffs hlen hcov
where
  nodup_of_covers : ∀ (m : Nat) (l : List Nat), l.length = m →
      (∀ d : Nat, 1 ≤ d → d ≤ m → d ∈ l) → l.Nodup
    | 0, l, hl, _ => by
      cases l with
      | nil => exact List.nodup_nil
      | cons _ _ => simp at hl
    | m + 1, l, hl, hcov => by
      have hm1 : m + 1 ∈ l := hcov (m + 1) (by omega) (Nat.le_refl _)
      have hlen' : (l.erase (m + 1)).length = m := by
        have := erase_length_of_mem hm1; omega
      have hcov' : ∀ d : Nat, 1 ≤ d → d ≤ m → d ∈ l.erase (m + 1) := by
        intro d hd1 hdm
        exact mem_erase_of_ne (by omega) (hcov d hd1 (by omega))
      have hnd' := nodup_of_covers m (l.erase (m + 1)) hlen' hcov'
      have hnotmem : m + 1 ∉ l.erase (m + 1) := by
        intro hmem_again
        have hsub : ∀ x ∈ (List.range (m + 1)).map (· + 1), x ∈ l.erase (m + 1) := by
          intro x hx
          simp only [List.mem_map, List.mem_range] at hx
          rcases hx with ⟨k, hk, rfl⟩
          by_cases hkm : k = m
          · subst hkm; exact hmem_again
          · exact hcov' (k + 1) (by omega) (by omega)
        have hnd_r : ((List.range (m + 1)).map (· + 1)).Nodup :=
          nodup_map_inj (fun a b h => by omega) (List.nodup_range ..)
        have hle := nodup_length_le_of_subset hnd_r hsub
        simp only [List.length_map, List.length_range] at hle
        omega
      have hperm : List.Perm ((m + 1) :: l.erase (m + 1)) l := (List.perm_cons_erase hm1).symm
      exact hperm.nodup_iff.mp (List.nodup_cons.mpr ⟨hnotmem, hnd'⟩)

/-- Bitmask helper: check whether bit `k` is set in `mask`. -/
private def hasBit (mask k : Nat) : Bool := (mask >>> k) &&& 1 == 1

private def setBit (mask k : Nat) : Nat := mask ||| (1 <<< k)

/-- Pruned finite decision procedure checking whether ANY canonical graceful labeling
of `counterexampleG` exists (1,343 leaf evaluations). -/
def existsCanonicalGraceful : Bool :=
  (List.range 6).any fun v0 =>
    (List.range (11 - v0)).any fun v1 =>
      if v1 ≤ v0 then false else
      (List.range 11).any fun v2 =>
        if v2 == v0 || v2 == v1 then false else
        let d02 := absDiff v0 v2
        let d12 := absDiff v1 v2
        if d02 == d12 then false else
        let m2 := setBit (setBit 0 d02) d12
        (List.range 11).any fun v5 =>
          if v5 ≤ v2 || v5 == v0 || v5 == v1 then false else
          let d05 := absDiff v0 v5
          let d15 := absDiff v1 v5
          let d25 := absDiff v2 v5
          if hasBit m2 d05 || hasBit m2 d15 || hasBit m2 d25 ||
             d05 == d15 || d05 == d25 || d15 == d25 then false else
          let m5 := setBit (setBit (setBit m2 d05) d15) d25
          (List.range 11).any fun v3 =>
            if v3 ≤ v2 || v3 == v0 || v3 == v1 || v3 == v5 then false else
            let d03 := absDiff v0 v3
            let d13 := absDiff v1 v3
            if hasBit m5 d03 || hasBit m5 d13 || d03 == d13 then false else
            let m3 := setBit (setBit m5 d03) d13
            (List.range 11).any fun v4 =>
              if v4 ≤ v3 || v4 == v0 || v4 == v1 || v4 == v2 || v4 == v5 then false else
              let d04 := absDiff v0 v4
              let d14 := absDiff v1 v4
              let d34 := absDiff v3 v4
              !(hasBit m3 d04 || hasBit m3 d14 || hasBit m3 d34 ||
                d04 == d14 || d04 == d34 || d14 == d34)

/-- Kernel evaluation: no canonical graceful labeling of `counterexampleG` exists. -/
theorem existsCanonicalGraceful_eq_false : existsCanonicalGraceful = false := by decide

private theorem hasBit_setBit_of_ne {mask a b : Nat} (hne : a ≠ b) :
    hasBit (setBit mask a) b = hasBit mask b := by
  simp only [hasBit, setBit]
  have h1 : ∀ x k : Nat, ((x >>> k) &&& 1 == 1) = x.testBit k := by
    intro x k
    rw [Nat.testBit, Nat.and_comm 1 (x >>> k), Nat.and_one_is_mod]
    have hlt : (x >>> k) % 2 < 2 := Nat.mod_lt _ (by omega)
    match h : (x >>> k) % 2 with
    | 0 => rfl
    | 1 => rfl
    | _ + 2 => omega
  rw [h1, h1, Nat.testBit_or, Nat.testBit_shiftLeft]
  have hnot : ¬ (a ≤ b ∧ Nat.testBit 1 (b - a) = true) := by
    rintro ⟨hle, htb⟩
    have hgt : 0 < b - a := by omega
    have hfalse : Nat.testBit 1 (b - a) = false := by
      rw [Nat.testBit]
      have hdiv : 1 >>> (b - a) = 0 := by
        rw [Nat.shiftRight_eq_div_pow]
        apply Nat.div_eq_of_lt
        have : 2 ^ 1 ≤ 2 ^ (b - a) := Nat.pow_le_pow_right (by omega) hgt
        omega
      rw [hdiv]
      rfl
    rw [hfalse] at htb
    contradiction
  cases h2 : (decide (a ≤ b) && Nat.testBit 1 (b - a)) with
  | false => simp
  | true =>
    exfalso
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
    exact hnot h2

private theorem hasBit_zero (k : Nat) : hasBit 0 k = false := by
  simp [hasBit]

private theorem hasBit_m2_false {d02 d12 x : Nat}
    (h1 : x ≠ d02) (h2 : x ≠ d12) :
    hasBit (setBit (setBit 0 d02) d12) x = false := by
  rw [hasBit_setBit_of_ne (Ne.symm h2), hasBit_setBit_of_ne (Ne.symm h1), hasBit_zero]

private theorem hasBit_m5_false {d02 d12 d05 d15 d25 x : Nat}
    (h1 : x ≠ d02) (h2 : x ≠ d12) (h3 : x ≠ d05) (h4 : x ≠ d15) (h5 : x ≠ d25) :
    hasBit (setBit (setBit (setBit (setBit (setBit 0 d02) d12) d05) d15) d25) x = false := by
  rw [hasBit_setBit_of_ne (Ne.symm h5),
      hasBit_setBit_of_ne (Ne.symm h4),
      hasBit_setBit_of_ne (Ne.symm h3),
      hasBit_m2_false h1 h2]

private theorem hasBit_m3_false {d02 d12 d05 d15 d25 d03 d13 x : Nat}
    (h1 : x ≠ d02) (h2 : x ≠ d12) (h3 : x ≠ d05) (h4 : x ≠ d15) (h5 : x ≠ d25)
    (h6 : x ≠ d03) (h7 : x ≠ d13) :
    hasBit (setBit (setBit (setBit (setBit (setBit (setBit (setBit 0 d02) d12) d05) d15) d25) d03) d13) x = false := by
  rw [hasBit_setBit_of_ne (Ne.symm h7),
      hasBit_setBit_of_ne (Ne.symm h6),
      hasBit_m5_false h1 h2 h3 h4 h5]

/-- Soundness of `existsCanonicalGraceful`: any canonical graceful labeling makes it return `true`. -/
private theorem existsCanonicalGraceful_sound {g : Fin 6 → Nat}
    (hg : IsGracefulLabeling counterexampleG g) (hcan : IsCanonical g) :
    existsCanonicalGraceful = true := by
  let v0 := g ⟨0, by decide⟩
  let v1 := g ⟨1, by decide⟩
  let v2 := g ⟨2, by decide⟩
  let v3 := g ⟨3, by decide⟩
  let v4 := g ⟨4, by decide⟩
  let v5 := g ⟨5, by decide⟩
  have hb0 : v0 ≤ 10 := hg.1 ⟨0, by decide⟩
  have hb1 : v1 ≤ 10 := hg.1 ⟨1, by decide⟩
  have hb2 : v2 ≤ 10 := hg.1 ⟨2, by decide⟩
  have hb3 : v3 ≤ 10 := hg.1 ⟨3, by decide⟩
  have hb4 : v4 ≤ 10 := hg.1 ⟨4, by decide⟩
  have hb5 : v5 ≤ 10 := hg.1 ⟨5, by decide⟩
  rcases hcan with ⟨h01, hsum01, h25, h34, h23⟩
  have hinj : ∀ i j : Fin 6, i ≠ j → g i ≠ g j := fun i j hne h => hne (hg.2.1 i j h)
  have hnd := graceful_edgeDiffs_nodup hg
  simp only [counterexampleG, counterexampleEdges, List.map_cons, List.map_nil,
    List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
  rcases hnd with ⟨⟨n_02_03, n_02_04, n_02_05, n_02_12, n_02_13, n_02_14, n_02_15, n_02_25, n_02_34⟩,
    ⟨n_03_04, n_03_05, n_03_12, n_03_13, n_03_14, n_03_15, n_03_25, n_03_34⟩,
    ⟨n_04_05, n_04_12, n_04_13, n_04_14, n_04_15, n_04_25, n_04_34⟩,
    ⟨n_05_12, n_05_13, n_05_14, n_05_15, n_05_25, n_05_34⟩,
    ⟨n_12_13, n_12_14, n_12_15, n_12_25, n_12_34⟩,
    ⟨n_13_14, n_13_15, n_13_25, n_13_34⟩,
    ⟨n_14_15, n_14_25, n_14_34⟩,
    ⟨n_15_25, n_15_34⟩,
    n_25_34, _⟩
  unfold existsCanonicalGraceful
  rw [List.any_eq_true]; refine ⟨v0, List.mem_range.mpr (by omega), ?_⟩
  rw [List.any_eq_true]; refine ⟨v1, List.mem_range.mpr (by omega), ?_⟩
  simp only [show ¬(v1 ≤ v0) by omega, ↓reduceIte]
  rw [List.any_eq_true]; refine ⟨v2, List.mem_range.mpr (by omega), ?_⟩
  have h20 : v2 ≠ v0 := hinj ⟨2, by decide⟩ ⟨0, by decide⟩ (by decide)
  have h21 : v2 ≠ v1 := hinj ⟨2, by decide⟩ ⟨1, by decide⟩ (by decide)
  simp only [show (v2 == v0 || v2 == v1) = false by rw [beq_false_of_ne h20, beq_false_of_ne h21]; rfl,
    Bool.false_eq_true, ↓reduceIte]
  simp only [show (absDiff v0 v2 == absDiff v1 v2) = false from beq_false_of_ne n_02_12,
    Bool.false_eq_true, ↓reduceIte]
  rw [List.any_eq_true]; refine ⟨v5, List.mem_range.mpr (by omega), ?_⟩
  have h50 : v5 ≠ v0 := hinj ⟨5, by decide⟩ ⟨0, by decide⟩ (by decide)
  have h51 : v5 ≠ v1 := hinj ⟨5, by decide⟩ ⟨1, by decide⟩ (by decide)
  simp only [show (decide (v5 ≤ v2) || v5 == v0 || v5 == v1) = false by
    rw [decide_eq_false (by omega), beq_false_of_ne h50, beq_false_of_ne h51]; rfl,
    Bool.false_eq_true, ↓reduceIte]
  have hm2_05 : hasBit (setBit (setBit 0 (absDiff v0 v2)) (absDiff v1 v2)) (absDiff v0 v5) = false :=
    hasBit_m2_false (Ne.symm n_02_05) n_05_12
  have hm2_15 : hasBit (setBit (setBit 0 (absDiff v0 v2)) (absDiff v1 v2)) (absDiff v1 v5) = false :=
    hasBit_m2_false (Ne.symm n_02_15) (Ne.symm n_12_15)
  have hm2_25 : hasBit (setBit (setBit 0 (absDiff v0 v2)) (absDiff v1 v2)) (absDiff v2 v5) = false :=
    hasBit_m2_false (Ne.symm n_02_25) (Ne.symm n_12_25)
  have hb_m2 : (hasBit (setBit (setBit 0 (absDiff v0 v2)) (absDiff v1 v2)) (absDiff v0 v5) ||
      hasBit (setBit (setBit 0 (absDiff v0 v2)) (absDiff v1 v2)) (absDiff v1 v5) ||
      hasBit (setBit (setBit 0 (absDiff v0 v2)) (absDiff v1 v2)) (absDiff v2 v5) ||
      (absDiff v0 v5 == absDiff v1 v5) || (absDiff v0 v5 == absDiff v2 v5) ||
      (absDiff v1 v5 == absDiff v2 v5)) = false := by
    rw [hm2_05, hm2_15, hm2_25, beq_false_of_ne n_05_15, beq_false_of_ne n_05_25,
      beq_false_of_ne n_15_25]; rfl
  simp only [hb_m2, Bool.false_eq_true, ↓reduceIte]
  rw [List.any_eq_true]; refine ⟨v3, List.mem_range.mpr (by omega), ?_⟩
  have h30 : v3 ≠ v0 := hinj ⟨3, by decide⟩ ⟨0, by decide⟩ (by decide)
  have h31 : v3 ≠ v1 := hinj ⟨3, by decide⟩ ⟨1, by decide⟩ (by decide)
  have h35 : v3 ≠ v5 := hinj ⟨3, by decide⟩ ⟨5, by decide⟩ (by decide)
  simp only [show (decide (v3 ≤ v2) || v3 == v0 || v3 == v1 || v3 == v5) = false by
    rw [decide_eq_false (by omega), beq_false_of_ne h30, beq_false_of_ne h31,
      beq_false_of_ne h35]; rfl, Bool.false_eq_true, ↓reduceIte]
  have hm5_03 : hasBit (setBit (setBit (setBit (setBit (setBit 0 (absDiff v0 v2)) (absDiff v1 v2))
      (absDiff v0 v5)) (absDiff v1 v5)) (absDiff v2 v5)) (absDiff v0 v3) = false :=
    hasBit_m5_false (Ne.symm n_02_03) n_03_12 n_03_05 n_03_15 n_03_25
  have hm5_13 : hasBit (setBit (setBit (setBit (setBit (setBit 0 (absDiff v0 v2)) (absDiff v1 v2))
      (absDiff v0 v5)) (absDiff v1 v5)) (absDiff v2 v5)) (absDiff v1 v3) = false :=
    hasBit_m5_false (Ne.symm n_02_13) (Ne.symm n_12_13) (Ne.symm n_05_13) n_13_15 n_13_25
  have hb_m5 : (hasBit (setBit (setBit (setBit (setBit (setBit 0 (absDiff v0 v2)) (absDiff v1 v2))
        (absDiff v0 v5)) (absDiff v1 v5)) (absDiff v2 v5)) (absDiff v0 v3) ||
      hasBit (setBit (setBit (setBit (setBit (setBit 0 (absDiff v0 v2)) (absDiff v1 v2))
        (absDiff v0 v5)) (absDiff v1 v5)) (absDiff v2 v5)) (absDiff v1 v3) ||
      (absDiff v0 v3 == absDiff v1 v3)) = false := by
    rw [hm5_03, hm5_13, beq_false_of_ne n_03_13]; rfl
  simp only [hb_m5, Bool.false_eq_true, ↓reduceIte]
  rw [List.any_eq_true]; refine ⟨v4, List.mem_range.mpr (by omega), ?_⟩
  have h40 : v4 ≠ v0 := hinj ⟨4, by decide⟩ ⟨0, by decide⟩ (by decide)
  have h41 : v4 ≠ v1 := hinj ⟨4, by decide⟩ ⟨1, by decide⟩ (by decide)
  have h42 : v4 ≠ v2 := hinj ⟨4, by decide⟩ ⟨2, by decide⟩ (by decide)
  have h45 : v4 ≠ v5 := hinj ⟨4, by decide⟩ ⟨5, by decide⟩ (by decide)
  simp only [show (decide (v4 ≤ v3) || v4 == v0 || v4 == v1 || v4 == v2 || v4 == v5) = false by
    rw [decide_eq_false (by omega), beq_false_of_ne h40, beq_false_of_ne h41,
      beq_false_of_ne h42, beq_false_of_ne h45]; rfl, Bool.false_eq_true, ↓reduceIte]
  have hm3_04 : hasBit (setBit (setBit (setBit (setBit (setBit (setBit (setBit 0 (absDiff v0 v2))
      (absDiff v1 v2)) (absDiff v0 v5)) (absDiff v1 v5)) (absDiff v2 v5))
      (absDiff v0 v3)) (absDiff v1 v3)) (absDiff v0 v4) = false :=
    hasBit_m3_false (Ne.symm n_02_04) n_04_12 n_04_05 n_04_15 n_04_25 (Ne.symm n_03_04) n_04_13
  have hm3_14 : hasBit (setBit (setBit (setBit (setBit (setBit (setBit (setBit 0 (absDiff v0 v2))
      (absDiff v1 v2)) (absDiff v0 v5)) (absDiff v1 v5)) (absDiff v2 v5))
      (absDiff v0 v3)) (absDiff v1 v3)) (absDiff v1 v4) = false :=
    hasBit_m3_false (Ne.symm n_02_14) (Ne.symm n_12_14) (Ne.symm n_05_14) n_14_15 n_14_25
      (Ne.symm n_03_14) (Ne.symm n_13_14)
  have hm3_34 : hasBit (setBit (setBit (setBit (setBit (setBit (setBit (setBit 0 (absDiff v0 v2))
      (absDiff v1 v2)) (absDiff v0 v5)) (absDiff v1 v5)) (absDiff v2 v5))
      (absDiff v0 v3)) (absDiff v1 v3)) (absDiff v3 v4) = false :=
    hasBit_m3_false (Ne.symm n_02_34) (Ne.symm n_12_34) (Ne.symm n_05_34) (Ne.symm n_15_34)
      (Ne.symm n_25_34) (Ne.symm n_03_34) (Ne.symm n_13_34)
  rw [hm3_04, hm3_14, hm3_34, beq_false_of_ne n_04_14, beq_false_of_ne n_04_34,
    beq_false_of_ne n_14_34]; rfl

/-- `counterexampleG` is NOT graceful. -/
theorem counterexampleG_not_graceful : ¬ IsGraceful counterexampleG := by
  rintro ⟨f, hf⟩
  rcases exists_canonical_of_graceful hf with ⟨g, hg, hcan⟩
  have ht := existsCanonicalGraceful_sound hg hcan
  rw [existsCanonicalGraceful_eq_false] at ht
  contradiction

/-! ## 6. Main Refutation Theorem (FORM-21600 / arXiv:2602.05059 Problem 2) -/

/-- **Main Refutation (FORM-21600, Open Problem 2 of Kulkarni, Chakraborty, and Bagga,
arXiv:2602.05059):**
The implication "If `L(G)` is graceful, then `G` is graceful" is **false**, even for
finite, simple, connected (indeed 2-connected) graphs: `G = K2^c + 2K2` (`n = 6`, `m = 10`)
is connected and non-graceful, while its line graph `L(G)` (`10` vertices, `24` edges)
is graceful. -/
theorem form_21600_problem_2_disproof :
    ∃ (n : Nat) (G : SimpleGraph n),
      n = 6 ∧
      G.edges.length = 10 ∧
      (lineGraph G).edges.length = 24 ∧
      G.IsConnected ∧
      IsGraceful (lineGraph G) ∧
      ¬ IsGraceful G :=
  ⟨6, counterexampleG, rfl, counterexampleG_edge_count, lineGraph_counterexampleG_edge_count,
   counterexampleG_connected, lineGraph_counterexampleG_graceful, counterexampleG_not_graceful⟩

end GracefulLineGraph
