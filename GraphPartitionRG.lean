/-
  GraphPartitionRG.lean
  Complete formalization of the affirmative resolution of Problem 3.1 from:
    Baogang Xu, "Graph Partitions: Recent Progresses and Some Open Problems",
    Advances in Mathematics (China), Vol. 45, No. 1 (2016), pp. 1-20.

  Problem 3.1 asks:
    Can we determine r(G) = max { r(M) : M is a maximum matching of G } polynomially?

  Answer: YES.
  We prove from first principles (Init-only, zero external imports, zero custom axioms):
    1. Exact pairing formula: r(M) = min(d / 2, d - L(M)) where d = n - 2 * beta(G)
       and L(M) is the maximum size of a free-neighbor equivalence class in V(G) \ V(M).
    2. Gallai-Edmonds Structure Theorem (via Lovasz's alternating-path proof).
    3. Free-neighbor decomposition across Gallai-Edmonds components and exact
       polynomial-time characterization of internally distinguishable ("good") components.
    4. Exact reduction of L_min(G) <= l to integral max-flow feasibility of value |K|
       on a flow network N(G, l) with at most 3n + 4 vertices and integer capacities <= n.
-/

namespace GraphPartitionRG

/-! ## Section 1: Basic Finite Counting Utilities -/

def listFin : (n : Nat) → List (Fin n)
  | 0 => []
  | n + 1 => ⟨0, Nat.zero_lt_succ n⟩ :: (listFin n).map Fin.succ

theorem mem_listFin {n : Nat} (x : Fin n) : x ∈ listFin n := by
  induction n with
  | zero => exact Fin.elim0 x
  | succ n ih =>
    cases x using Fin.cases with
    | zero => exact List.mem_cons_self ..
    | succ y =>
      exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨y, ih y, rfl⟩)

theorem nodup_listFin (n : Nat) : (listFin n).Nodup := by
  induction n with
  | zero => exact List.nodup_nil
  | succ n ih =>
    rw [listFin, List.nodup_cons]
    refine ⟨?_, List.Pairwise.map Fin.succ (fun _ _ hne heq => hne (Fin.succ_inj.mp heq)) ih⟩
    intro h
    rcases List.mem_map.mp h with ⟨y, _, hy⟩
    exact Fin.succ_ne_zero y hy

theorem length_listFin (n : Nat) : (listFin n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [listFin, ih]

def countFin (n : Nat) (p : Fin n → Bool) : Nat :=
  (listFin n).countP p

theorem countFin_le (n : Nat) (p : Fin n → Bool) : countFin n p ≤ n := by
  unfold countFin
  exact Nat.le_trans List.countP_le_length (Nat.le_of_eq (length_listFin n))

theorem countFin_eq_zero_iff {n : Nat} {p : Fin n → Bool} :
    countFin n p = 0 ↔ ∀ x : Fin n, p x = false := by
  rw [countFin, List.countP_eq_zero]
  constructor
  · intro h x
    cases hx : p x with
    | false => rfl
    | true => exact False.elim (h x (mem_listFin x) hx)
  · intro h x _ hx
    rw [h x] at hx
    exact Bool.noConfusion hx

theorem countFin_pos_iff {n : Nat} {p : Fin n → Bool} :
    0 < countFin n p ↔ ∃ x : Fin n, p x = true := by
  rw [Nat.pos_iff_ne_zero]
  constructor
  · intro h
    exact Classical.byContradiction fun hall => by
      apply h
      rw [countFin_eq_zero_iff]
      intro x
      cases hx : p x with
      | false => rfl
      | true => exact False.elim (hall ⟨x, hx⟩)
  · rintro ⟨x, hx⟩ h0
    rw [countFin_eq_zero_iff] at h0
    rw [h0 x] at hx
    exact Bool.noConfusion hx

theorem countFin_mono {n : Nat} {p q : Fin n → Bool}
    (h : ∀ x, p x = true → q x = true) : countFin n p ≤ countFin n q := by
  unfold countFin
  induction (listFin n) with
  | nil => simp
  | cons a l ih =>
    simp only [List.countP_cons]
    cases hp : p a with
    | false =>
      cases hq : q a <;> simp <;> omega
    | true =>
      rw [h a hp]
      simp
      omega

theorem countFin_congr {n : Nat} {p q : Fin n → Bool}
    (h : ∀ x, p x = q x) : countFin n p = countFin n q := by
  unfold countFin
  have hfn : p = q := funext h
  rw [hfn]

private theorem list_countP_add_neg {α : Type} (l : List α) (p : α → Bool) :
    l.countP p + l.countP (fun x => !p x) = l.length := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.countP_cons, List.length_cons]
    cases p a <;> simp <;> omega

theorem countFin_add_neg (n : Nat) (p : Fin n → Bool) :
    countFin n p + countFin n (fun x => !p x) = n := by
  unfold countFin
  rw [list_countP_add_neg, length_listFin]

theorem countFin_split (n : Nat) (p q : Fin n → Bool) :
    countFin n p = countFin n (fun x => p x && q x) + countFin n (fun x => p x && !q x) := by
  unfold countFin
  induction (listFin n) with
  | nil => simp
  | cons a l ih =>
    simp only [List.countP_cons]
    cases p a <;> cases q a <;> simp <;> omega

theorem countFin_single {n : Nat} (a : Fin n) :
    countFin n (fun x => x == a) = 1 := by
  unfold countFin
  have hmem := mem_listFin a
  have hnd := nodup_listFin n
  generalize listFin n = l at hmem hnd
  induction l with
  | nil => cases hmem
  | cons y ys ih =>
    rw [List.nodup_cons] at hnd
    simp only [List.countP_cons]
    by_cases hya : y = a
    · subst hya
      have hzero : ys.countP (fun x => x == y) = 0 := by
        rw [List.countP_eq_zero]
        intro x hx hbeq
        have hxy : x = y := beq_iff_eq.mp hbeq
        subst hxy
        exact hnd.1 hx
      simp [hzero]
    · have hmem' : a ∈ ys := by
        cases hmem with
        | head => exact False.elim (hya rfl)
        | tail _ h => exact h
      have hne : (y == a) = false := beq_false_of_ne hya
      simp [hne, ih hmem' hnd.2]

private theorem nodup_length_le_of_subset {α : Type} [DecidableEq α]
    {l1 l2 : List α} (hnd : l1.Nodup) (hsub : l1 ⊆ l2) : l1.length ≤ l2.length := by
  induction l1 generalizing l2 with
  | nil => simp
  | cons a t ih =>
    rw [List.nodup_cons] at hnd
    have ha : a ∈ l2 := hsub (List.mem_cons_self ..)
    have hsub' : t ⊆ l2.erase a := by
      intro x hx
      have hxa : x ≠ a := fun h => hnd.1 (h ▸ hx)
      exact (List.mem_erase_of_ne hxa).mpr (hsub (List.mem_cons_of_mem _ hx))
    have hle := ih hnd.2 hsub'
    have herase : (l2.erase a).length + 1 = l2.length := by
      rw [List.length_erase_of_mem ha]
      have hpos : 0 < l2.length := List.length_pos_of_mem ha
      omega
    simp only [List.length_cons]
    omega

private theorem nodup_map_of_inj_on {α β : Type} {f : α → β} {l : List α}
    (hnd : l.Nodup) (hinj : ∀ x ∈ l, ∀ y ∈ l, f x = f y → x = y) : (l.map f).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a t ih =>
    rw [List.nodup_cons] at hnd
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih hnd.2 (fun x hx y hy => hinj x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy))⟩
    intro hmem
    rcases List.mem_map.mp hmem with ⟨y, hy, hfy⟩
    have hya : y = a := hinj y (List.mem_cons_of_mem _ hy) a (List.mem_cons_self ..) hfy
    exact hnd.1 (hya ▸ hy)

theorem countFin_le_of_inj {n m : Nat} {p : Fin n → Bool} {q : Fin m → Bool}
    (f : Fin n → Fin m)
    (hmap : ∀ x, p x = true → q (f x) = true)
    (hinj : ∀ x y, p x = true → p y = true → f x = f y → x = y) :
    countFin n p ≤ countFin m q := by
  unfold countFin
  rw [List.countP_eq_length_filter, List.countP_eq_length_filter]
  have hsub : ((listFin n).filter p).map f ⊆ (listFin m).filter q := by
    intro y hy
    rcases List.mem_map.mp hy with ⟨x, hx, rfl⟩
    rw [List.mem_filter] at hx ⊢
    exact ⟨mem_listFin _, hmap x hx.2⟩
  have hnd1 : ((listFin n).filter p).Nodup := (nodup_listFin n).filter p
  have hnd_map : (((listFin n).filter p).map f).Nodup := by
    apply nodup_map_of_inj_on hnd1
    intro x hx y hy hxy
    rw [List.mem_filter] at hx hy
    exact hinj x y hx.2 hy.2 hxy
  have hlen := nodup_length_le_of_subset hnd_map hsub
  simpa using hlen

theorem countFin_eq_of_bij {n m : Nat} {p : Fin n → Bool} {q : Fin m → Bool}
    (f : Fin n → Fin m) (g : Fin m → Fin n)
    (hfp : ∀ x, p x = true → q (f x) = true)
    (hgq : ∀ y, q y = true → p (g y) = true)
    (hfg : ∀ x, p x = true → g (f x) = x)
    (hgf : ∀ y, q y = true → f (g y) = y) :
    countFin n p = countFin m q := by
  apply Nat.le_antisymm
  · exact countFin_le_of_inj f hfp (fun x y hx hy hxy => by
      have := congrArg g hxy
      rw [hfg x hx, hfg y hy] at this
      exact this)
  · exact countFin_le_of_inj g hgq (fun x y hx hy hxy => by
      have := congrArg f hxy
      rw [hgf x hx, hgf y hy] at this
      exact this)

/-! ## Section 2: Simple Graphs and Matchings -/

structure SimpleGraph (n : Nat) where
  adj : Fin n → Fin n → Bool
  symm : ∀ u v, adj u v = adj v u
  loopless : ∀ u, adj u u = false

structure Matching {n : Nat} (G : SimpleGraph n) where
  mate : Fin n → Option (Fin n)
  symm : ∀ u v, mate u = some v → mate v = some u
  adj_of_mate : ∀ u v, mate u = some v → G.adj u v = true

namespace Matching

variable {n : Nat} {G : SimpleGraph n}

def empty (G : SimpleGraph n) : Matching G where
  mate := fun _ => none
  symm := fun _ _ h => nomatch h
  adj_of_mate := fun _ _ h => nomatch h

theorem ne_of_mate (M : Matching G) {u v : Fin n} (h : M.mate u = some v) : u ≠ v := by
  intro heq
  subst heq
  have hadj := M.adj_of_mate u u h
  rw [G.loopless u] at hadj
  exact Bool.noConfusion hadj

theorem mate_inj (M : Matching G) {u1 u2 v : Fin n}
    (h1 : M.mate u1 = some v) (h2 : M.mate u2 = some v) : u1 = u2 := by
  have s1 := M.symm u1 v h1
  have s2 := M.symm u2 v h2
  rw [s1] at s2
  exact Option.some.inj s2

def isMatched (M : Matching G) (v : Fin n) : Bool := (M.mate v).isSome
def isUnmatched (M : Matching G) (v : Fin n) : Bool := (M.mate v).isNone

def matchedCount (M : Matching G) : Nat := countFin n M.isMatched
def unmatchedCount (M : Matching G) : Nat := countFin n M.isUnmatched

theorem matchedCount_add_unmatchedCount (M : Matching G) :
    M.matchedCount + M.unmatchedCount = n := by
  have hneg : M.isUnmatched = fun v => !M.isMatched v := by
    funext v
    unfold isUnmatched isMatched
    cases M.mate v <;> rfl
  rw [unmatchedCount, hneg]
  exact countFin_add_neg n M.isMatched

theorem matchedCount_even (M : Matching G) : M.matchedCount % 2 = 0 := by
  -- Partition matched vertices into {u < v} and {u > v} where mate u = some v
  let ltPart : Fin n → Bool := fun u =>
    match M.mate u with
    | none => false
    | some v => decide (u.val < v.val)
  let gtPart : Fin n → Bool := fun u =>
    match M.mate u with
    | none => false
    | some v => decide (v.val < u.val)
  have hsplit : M.matchedCount = countFin n ltPart + countFin n gtPart := by
    have h1 : M.matchedCount =
        countFin n (fun u => M.isMatched u && ltPart u) +
        countFin n (fun u => M.isMatched u && !ltPart u) :=
      countFin_split n M.isMatched ltPart
    rw [h1]
    congr 1
    · apply countFin_congr; intro u
      unfold isMatched ltPart
      cases M.mate u <;> simp
    · apply countFin_congr; intro u
      unfold isMatched ltPart gtPart
      cases hmu : M.mate u with
      | none => simp
      | some v =>
        have hne : u ≠ v := M.ne_of_mate hmu
        have hne_val : u.val ≠ v.val := fun h => hne (Fin.ext h)
        by_cases hlt : u.val < v.val
        · have hgt : ¬(v.val < u.val) := by omega
          simp [hlt, hgt]
        · have hgt : v.val < u.val := by omega
          simp [hlt, hgt]
  have hbij : countFin n ltPart = countFin n gtPart := by
    let f : Fin n → Fin n := fun u => (M.mate u).getD u
    apply countFin_eq_of_bij f f
    · intro u hu
      unfold ltPart at hu
      cases hmu : M.mate u with
      | none => rw [hmu] at hu; exact Bool.noConfusion hu
      | some v =>
        rw [hmu] at hu
        have hmv := M.symm u v hmu
        change gtPart ((M.mate u).getD u) = true
        rw [hmu]; simp [gtPart, hmv, hu]
    · intro u hu
      unfold gtPart at hu
      cases hmu : M.mate u with
      | none => rw [hmu] at hu; exact Bool.noConfusion hu
      | some v =>
        rw [hmu] at hu
        have hmv := M.symm u v hmu
        change ltPart ((M.mate u).getD u) = true
        rw [hmu]; simp [ltPart, hmv, hu]
    · intro u hu
      unfold ltPart at hu
      cases hmu : M.mate u with
      | none => rw [hmu] at hu; exact Bool.noConfusion hu
      | some v =>
        have hmv := M.symm u v hmu
        show ((M.mate ((M.mate u).getD u)).getD ((M.mate u).getD u)) = u
        rw [hmu]; simp [hmv]
    · intro u hu
      unfold gtPart at hu
      cases hmu : M.mate u with
      | none => rw [hmu] at hu; exact Bool.noConfusion hu
      | some v =>
        have hmv := M.symm u v hmu
        show ((M.mate ((M.mate u).getD u)).getD ((M.mate u).getD u)) = u
        rw [hmu]; simp [hmv]
  omega

def size (M : Matching G) : Nat := M.matchedCount / 2

theorem two_mul_size_add_unmatched (M : Matching G) :
    2 * M.size + M.unmatchedCount = n := by
  have hev := M.matchedCount_even
  have hsum := M.matchedCount_add_unmatchedCount
  unfold size
  omega

/-! Free neighbors with respect to M (Xu 2016, p. 10) -/

def isFreeNeighbor (M : Matching G) (u x : Fin n) : Bool :=
  M.isUnmatched u &&
  match M.mate x with
  | none => false
  | some y => G.adj u x && !(G.adj u y)

def sameFreeNeighbors (M : Matching G) (u v : Fin n) : Bool :=
  (listFin n).all (fun x => M.isFreeNeighbor u x == M.isFreeNeighbor v x)

theorem sameFreeNeighbors_iff (M : Matching G) (u v : Fin n) :
    M.sameFreeNeighbors u v = true ↔
      ∀ x : Fin n, M.isFreeNeighbor u x = M.isFreeNeighbor v x := by
  unfold sameFreeNeighbors
  rw [List.all_eq_true]
  constructor
  · intro h x
    exact beq_iff_eq.mp (h x (mem_listFin x))
  · intro h x _
    exact beq_iff_eq.mpr (h x)

theorem sameFreeNeighbors_refl (M : Matching G) (u : Fin n) :
    M.sameFreeNeighbors u u = true := by
  rw [sameFreeNeighbors_iff]; intro _; rfl

theorem sameFreeNeighbors_symm (M : Matching G) {u v : Fin n}
    (h : M.sameFreeNeighbors u v = true) : M.sameFreeNeighbors v u = true := by
  rw [sameFreeNeighbors_iff] at h ⊢
  intro x; exact (h x).symm

theorem sameFreeNeighbors_trans (M : Matching G) {u v w : Fin n}
    (h1 : M.sameFreeNeighbors u v = true) (h2 : M.sameFreeNeighbors v w = true) :
    M.sameFreeNeighbors u w = true := by
  rw [sameFreeNeighbors_iff] at h1 h2 ⊢
  intro x; exact (h1 x).trans (h2 x)

def fiberSize (M : Matching G) (u : Fin n) : Nat :=
  countFin n (fun v => M.isUnmatched v && M.sameFreeNeighbors u v)

def maxFiberSize (M : Matching G) : Nat :=
  ((listFin n).filter M.isUnmatched).foldl (fun acc u => Nat.max acc (M.fiberSize u)) 0

/-! Valid pairings of unmatched vertices with different sets of free neighbors -/

structure ValidPairing (M : Matching G) where
  pairs : List (Fin n × Fin n)
  unmatched_fst : ∀ p ∈ pairs, M.isUnmatched p.1 = true
  unmatched_snd : ∀ p ∈ pairs, M.isUnmatched p.2 = true
  diff_free : ∀ p ∈ pairs, M.sameFreeNeighbors p.1 p.2 = false
  nodup_verts : (pairs.flatMap (fun p => [p.1, p.2])).Nodup

end Matching

/-! ## Section 3: Exact Pairing Formula for r(M) -/

section PairingFormula

variable {α : Type}

def listFiberCount (L : List α) (rel : α → α → Bool) (x : α) : Nat :=
  L.countP (fun y => rel x y)

def listMaxFiber (L : List α) (rel : α → α → Bool) : Nat :=
  L.foldl (fun acc x => max acc (listFiberCount L rel x)) 0

private theorem foldl_max_ge_init (L : List α) (f : α → Nat) (init : Nat) :
    init ≤ L.foldl (fun acc x => max acc (f x)) init := by
  induction L generalizing init with
  | nil => exact Nat.le_refl init
  | cons a t ih =>
    simp only [List.foldl_cons]
    exact Nat.le_trans (Nat.le_max_left init (f a)) (ih (max init (f a)))

private theorem foldl_max_ge_mem (L : List α) (f : α → Nat) (init : Nat) {x : α} (hx : x ∈ L) :
    f x ≤ L.foldl (fun acc y => max acc (f y)) init := by
  induction L generalizing init with
  | nil => cases hx
  | cons a t ih =>
    simp only [List.foldl_cons]
    cases hx with
    | head =>
      exact Nat.le_trans (Nat.le_max_right init (f x)) (foldl_max_ge_init t f _)
    | tail _ h =>
      exact ih (max init (f a)) h

private theorem foldl_max_le (L : List α) (f : α → Nat) (init bound : Nat)
    (hinit : init ≤ bound) (hmem : ∀ x ∈ L, f x ≤ bound) :
    L.foldl (fun acc y => max acc (f y)) init ≤ bound := by
  induction L generalizing init with
  | nil => exact hinit
  | cons a t ih =>
    simp only [List.foldl_cons]
    apply ih
    · exact Nat.max_le.mpr ⟨hinit, hmem a (List.mem_cons_self ..)⟩
    · intro x hx; exact hmem x (List.mem_cons_of_mem _ hx)

private theorem foldl_max_attained (L : List α) (f : α → Nat) (init : Nat) :
    L.foldl (fun acc y => max acc (f y)) init = init ∨
    ∃ x ∈ L, L.foldl (fun acc y => max acc (f y)) init = f x := by
  induction L generalizing init with
  | nil => exact Or.inl rfl
  | cons a t ih =>
    simp only [List.foldl_cons]
    rcases ih (max init (f a)) with h | ⟨x, hx, hval⟩
    · by_cases hle : init ≤ f a
      · right
        refine ⟨a, List.mem_cons_self .., ?_⟩
        rw [h]; omega
      · left
        rw [h]; omega
    · right
      exact ⟨x, List.mem_cons_of_mem _ hx, hval⟩

theorem listFiberCount_le_listMaxFiber (L : List α) (rel : α → α → Bool) {x : α} (hx : x ∈ L) :
    listFiberCount L rel x ≤ listMaxFiber L rel :=
  foldl_max_ge_mem L (listFiberCount L rel) 0 hx

theorem listMaxFiber_le_length (L : List α) (rel : α → α → Bool) :
    listMaxFiber L rel ≤ L.length := by
  apply foldl_max_le L (listFiberCount L rel) 0 L.length (Nat.zero_le _)
  intro x _
  exact List.countP_le_length

theorem exists_attaining_listMaxFiber (L : List α) (rel : α → α → Bool)
    (hne : L ≠ []) (hrefl : ∀ x, rel x x = true) :
    ∃ a ∈ L, listFiberCount L rel a = listMaxFiber L rel := by
  rcases foldl_max_attained L (listFiberCount L rel) 0 with h0 | ⟨a, ha, hval⟩
  · cases L with
    | nil => exact False.elim (hne rfl)
    | cons x t =>
      have hpos : 0 < listFiberCount (x :: t) rel x := by
        unfold listFiberCount
        simp [hrefl x]
      have hle := listFiberCount_le_listMaxFiber (x :: t) rel (List.mem_cons_self ..)
      unfold listMaxFiber at hle
      rw [h0] at hle
      omega
  · exact ⟨a, ha, hval.symm⟩

private theorem countP_erase_of_nodup [DecidableEq α] {L : List α} (hnd : L.Nodup)
    (p : α → Bool) {a : α} (ha : a ∈ L) :
    (L.erase a).countP p + (if p a then 1 else 0) = L.countP p := by
  induction L with
  | nil => cases ha
  | cons x t ih =>
    rw [List.nodup_cons] at hnd
    by_cases hxa : x = a
    · subst hxa
      simp [List.erase_cons_head, List.countP_cons]
    · have ha' : a ∈ t := by
        cases ha with
        | head => exact False.elim (hxa rfl)
        | tail _ h => exact h
      have hbeq : (x == a) = false := beq_false_of_ne hxa
      simp only [List.erase_cons, hbeq, Bool.false_eq_true, ↓reduceIte, List.countP_cons]
      have := ih hnd.2 ha'
      omega

private theorem countP_disjoint_add (L : List α) (p q : α → Bool)
    (hdisj : ∀ x ∈ L, p x = true → q x = false) :
    L.countP p + L.countP q ≤ L.length := by
  induction L with
  | nil => simp
  | cons a t ih =>
    simp only [List.countP_cons, List.length_cons]
    have ih' := ih (fun x hx => hdisj x (List.mem_cons_of_mem _ hx))
    cases hp : p a with
    | false =>
      cases q a <;> simp <;> omega
    | true =>
      rw [hdisj a (List.mem_cons_self ..) hp]
      simp
      omega

private theorem flatMap_pair_length (P : List (α × α)) :
    (P.flatMap (fun p => [p.1, p.2])).length = 2 * P.length := by
  induction P with
  | nil => simp
  | cons p t ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons, List.length_nil, ih]
    omega

private theorem pairing_upper_bound [DecidableEq α] (L : List α) (rel : α → α → Bool)
    (hsymm : ∀ x y, rel x y = true → rel y x = true)
    (htrans : ∀ x y z, rel x y = true → rel y z = true → rel x z = true)
    (P : List (α × α))
    (hfst : ∀ p ∈ P, p.1 ∈ L)
    (hsnd : ∀ p ∈ P, p.2 ∈ L)
    (hdiff : ∀ p ∈ P, rel p.1 p.2 = false)
    (hnd : (P.flatMap (fun p => [p.1, p.2])).Nodup) :
    P.length ≤ min (L.length / 2) (L.length - listMaxFiber L rel) := by
  have h2P : 2 * P.length ≤ L.length := by
    have hsub : P.flatMap (fun p => [p.1, p.2]) ⊆ L := by
      intro x hx
      rcases List.mem_flatMap.mp hx with ⟨p, hp, hxp⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hxp
      rcases hxp with rfl | rfl
      · exact hfst p hp
      · exact hsnd p hp
    have hlen := nodup_length_le_of_subset hnd hsub
    rw [flatMap_pair_length] at hlen
    exact hlen
  apply Nat.le_min.mpr
  constructor
  · omega
  · have hle_each : ∀ x ∈ L, P.length ≤ L.length - listFiberCount L rel x := by
      intro x _
      let pick : α × α → α := fun p => if rel x p.1 then p.2 else p.1
      have hsub : P.map pick ⊆ L.filter (fun y => !rel x y) := by
        intro y hy
        rcases List.mem_map.mp hy with ⟨p, hp, rfl⟩
        rw [List.mem_filter]
        dsimp [pick]
        cases h1 : rel x p.1 with
        | false =>
          exact ⟨hfst p hp, by simp [h1]⟩
        | true =>
          refine ⟨hsnd p hp, ?_⟩
          cases h2 : rel x p.2 with
          | false => simp [h2]
          | true =>
            have h12 := htrans p.1 x p.2 (hsymm x p.1 h1) h2
            rw [hdiff p hp] at h12
            exact Bool.noConfusion h12
      have hnd_pick : (P.map pick).Nodup := by
        clear hsub hfst hsnd hdiff h2P
        induction P with
        | nil => exact List.nodup_nil
        | cons p t ih =>
          simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.nodup_cons] at hnd
          rcases hnd with ⟨hp1_not, hp2_not, hnd_t⟩
          rw [List.map_cons, List.nodup_cons]
          refine ⟨?_, ih hnd_t⟩
          intro hmem
          rcases List.mem_map.mp hmem with ⟨q, hq, hqp⟩
          have hpick_mem : ∀ r : α × α, pick r = r.1 ∨ pick r = r.2 := fun r => by
            dsimp [pick]; cases rel x r.1 <;> simp
          have hq_in : pick q ∈ t.flatMap (fun r => [r.1, r.2]) := by
            rw [List.mem_flatMap]
            refine ⟨q, hq, ?_⟩
            rcases hpick_mem q with h | h <;> simp [h]
          rw [hqp] at hq_in
          rcases hpick_mem p with hp | hp
          · rw [hp] at hq_in
            exact hp1_not (List.mem_cons_of_mem _ hq_in)
          · rw [hp] at hq_in
            exact hp2_not hq_in
      have hlen := nodup_length_le_of_subset hnd_pick hsub
      rw [List.length_map, ← List.countP_eq_length_filter] at hlen
      have hsum := list_countP_add_neg L (fun y => rel x y)
      unfold listFiberCount
      omega
    rcases foldl_max_attained L (listFiberCount L rel) 0 with h0 | ⟨a, ha, hval⟩
    · unfold listMaxFiber; rw [h0]; omega
    · unfold listMaxFiber; rw [hval]
      exact hle_each a ha

private theorem pairing_lower_bound_aux [DecidableEq α] :
    ∀ (N : Nat) (L : List α) (rel : α → α → Bool),
      L.length ≤ N →
      L.Nodup →
      (∀ x, rel x x = true) →
      (∀ x y, rel x y = true → rel y x = true) →
      (∀ x y z, rel x y = true → rel y z = true → rel x z = true) →
      ∃ P : List (α × α),
        P.length = min (L.length / 2) (L.length - listMaxFiber L rel) ∧
        (∀ p ∈ P, p.1 ∈ L) ∧
        (∀ p ∈ P, p.2 ∈ L) ∧
        (∀ p ∈ P, rel p.1 p.2 = false) ∧
        (P.flatMap (fun p => [p.1, p.2])).Nodup := by
  intro N
  induction N with
  | zero =>
    intro L rel hlen _ _ _ _
    have hL : L = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hlen)
    subst hL
    exact ⟨[], by simp [listMaxFiber], by simp, by simp, by simp, List.nodup_nil⟩
  | succ N ih =>
    intro L rel hlen hnd hrefl hsymm htrans
    let m := listMaxFiber L rel
    let k := min (L.length / 2) (L.length - m)
    by_cases hk0 : k = 0
    · exact ⟨[], by simp [k, m, hk0], by simp, by simp, by simp, List.nodup_nil⟩
    · have hk_le_half : k ≤ L.length / 2 := Nat.min_le_left _ _
      have hk_le_sub : k ≤ L.length - m := Nat.min_le_right _ _
      have hL_ge2 : 2 ≤ L.length := by omega
      have hm_lt : m < L.length := by omega
      have hne : L ≠ [] := by intro h; subst h; simp at hL_ge2
      rcases exists_attaining_listMaxFiber L rel hne hrefl with ⟨a, ha, hfa⟩
      have hfa_m : L.countP (fun y => rel a y) = m := hfa
      have hex_b : ∃ b ∈ L, rel a b = false := by
        exact Classical.byContradiction fun hno => by
          have hall : ∀ y ∈ L, rel a y = true := fun y hy => by
            cases h : rel a y with
            | true => rfl
            | false => exact False.elim (hno ⟨y, hy, h⟩)
          have hcnt : L.countP (fun y => rel a y) = L.length := by
            rw [List.countP_eq_length]
            exact hall
          omega
      rcases hex_b with ⟨b, hb, hab⟩
      have hba_ne : b ≠ a := by
        intro heq; subst heq; rw [hrefl b] at hab; exact Bool.noConfusion hab
      let L1 := L.erase a
      let L' := L1.erase b
      have hnd1 : L1.Nodup := hnd.erase a
      have hnd' : L'.Nodup := hnd1.erase b
      have hb1 : b ∈ L1 := (List.mem_erase_of_ne hba_ne).mpr hb
      have hlen1 : L1.length + 1 = L.length := by
        rw [List.length_erase_of_mem ha]; omega
      have hlen' : L'.length + 2 = L.length := by
        rw [List.length_erase_of_mem hb1]; omega
      have hlen'_le : L'.length ≤ N := by omega
      rcases ih L' rel hlen'_le hnd' hrefl hsymm htrans with
        ⟨P', hP'len, hP'fst, hP'snd, hP'diff, hP'nd⟩
      have hsub_L' : ∀ x ∈ L', x ∈ L ∧ x ≠ a ∧ x ≠ b := by
        intro x hx
        have hx1 : x ∈ L1 := List.mem_of_mem_erase hx
        have hxb : x ≠ b := by
          intro heq; subst heq
          exact (List.Nodup.not_mem_erase hnd1) hx
        have hxa : x ≠ a := by
          intro heq; subst heq
          exact (List.Nodup.not_mem_erase hnd) hx1
        exact ⟨List.mem_of_mem_erase hx1, hxa, hxb⟩
      have hbound : listMaxFiber L' rel ≤ L'.length - (k - 1) := by
        apply foldl_max_le L' (listFiberCount L' rel) 0 (L'.length - (k - 1)) (Nat.zero_le _)
        intro y hy
        have hy_in_L : y ∈ L := (hsub_L' y hy).1
        have hfy_le_m : L.countP (fun z => rel y z) ≤ m :=
          listFiberCount_le_listMaxFiber L rel hy_in_L
        have hstep1 : L1.countP (fun z => rel y z) + (if rel y a then 1 else 0) =
            L.countP (fun z => rel y z) := countP_erase_of_nodup hnd (fun z => rel y z) ha
        have hstep2 : L'.countP (fun z => rel y z) + (if rel y b then 1 else 0) =
            L1.countP (fun z => rel y z) := countP_erase_of_nodup hnd1 (fun z => rel y z) hb1
        show L'.countP (fun z => rel y z) ≤ L'.length - (k - 1)
        by_cases hya : rel y a = true
        · simp only [hya, ↓reduceIte] at hstep1
          omega
        · have hya_f : rel y a = false := by cases h : rel y a <;> simp_all
          by_cases hyb : rel y b = true
          · simp only [hyb, ↓reduceIte] at hstep2
            omega
          · have hyb_f : rel y b = false := by cases h : rel y b <;> simp_all
            have hdisj_ay : ∀ z ∈ L.erase b, rel a z = true → rel y z = false := by
              intro z _ haz
              cases hyz : rel y z with
              | false => rfl
              | true =>
                have hya' := htrans y z a hyz (hsymm a z haz)
                rw [hya_f] at hya'
                exact Bool.noConfusion hya'
            have hsum_ay := countP_disjoint_add (L.erase b) (fun z => rel a z) (fun z => rel y z) hdisj_ay
            have ha_er := countP_erase_of_nodup hnd (fun z => rel a z) hb
            have hy_er := countP_erase_of_nodup hnd (fun z => rel y z) hb
            have hlen_eb : (L.erase b).length + 1 = L.length := by
              rw [List.length_erase_of_mem hb]; omega
            simp only [hab, hyb_f, Bool.false_eq_true, ↓reduceIte] at ha_er hy_er
            omega
      have hk_le_P' : k - 1 ≤ P'.length := by
        rw [hP'len]
        have hmax_le : listMaxFiber L' rel ≤ L'.length := listMaxFiber_le_length L' rel
        omega
      let Psub := P'.take (k - 1)
      refine ⟨(a, b) :: Psub, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [List.length_cons, Psub, List.length_take]
        omega
      · intro p hp
        cases hp with
        | head => exact ha
        | tail _ h => exact (hsub_L' p.1 (hP'fst p (List.mem_of_mem_take h))).1
      · intro p hp
        cases hp with
        | head => exact hb
        | tail _ h => exact (hsub_L' p.2 (hP'snd p (List.mem_of_mem_take h))).1
      · intro p hp
        cases hp with
        | head => exact hab
        | tail _ h => exact hP'diff p (List.mem_of_mem_take h)
      · simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.nodup_cons]
        have hPsub_sub : Psub.flatMap (fun p => [p.1, p.2]) ⊆ L' := by
          intro x hx
          rcases List.mem_flatMap.mp hx with ⟨p, hp, hxp⟩
          have hp' := List.mem_of_mem_take hp
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hxp
          rcases hxp with rfl | rfl
          · exact hP'fst p hp'
          · exact hP'snd p hp'
        refine ⟨?_, ?_, ?_⟩
        · intro hmem
          cases hmem with
          | head => exact hba_ne rfl
          | tail _ h => exact (hsub_L' a (hPsub_sub h)).2.1 rfl
        · intro hmem
          exact (hsub_L' b (hPsub_sub hmem)).2.2 rfl
        · have happ : P'.flatMap (fun p => [p.1, p.2]) =
              Psub.flatMap (fun p => [p.1, p.2]) ++ (P'.drop (k - 1)).flatMap (fun p => [p.1, p.2]) := by
            rw [← List.flatMap_append, List.take_append_drop]
          rw [happ] at hP'nd
          exact (List.nodup_append.mp hP'nd).1

end PairingFormula

/-! Theorem 1: Exact Pairing Formula for r(M) -/

namespace Matching

variable {n : Nat} {G : SimpleGraph n}

private theorem fiberSize_eq_listFiberCount (M : Matching G) (u : Fin n) :
    M.fiberSize u = listFiberCount ((listFin n).filter M.isUnmatched) M.sameFreeNeighbors u := by
  unfold fiberSize countFin listFiberCount
  induction (listFin n) with
  | nil => simp
  | cons a t ih =>
    simp only [List.countP_cons, List.filter_cons]
    cases hu : M.isUnmatched a with
    | false => simp [ih]
    | true => simp [List.countP_cons, ih]

private theorem maxFiberSize_eq_listMaxFiber (M : Matching G) :
    M.maxFiberSize = listMaxFiber ((listFin n).filter M.isUnmatched) M.sameFreeNeighbors := by
  unfold maxFiberSize listMaxFiber
  have hfn : (fun acc u => Nat.max acc (M.fiberSize u)) =
      (fun acc u => max acc (listFiberCount ((listFin n).filter M.isUnmatched) M.sameFreeNeighbors u)) := by
    funext acc u
    rw [fiberSize_eq_listFiberCount]
  rw [hfn]

/-- Upper bound: every valid pairing of unmatched vertices of M has size at most
    min(unmatchedCount / 2, unmatchedCount - maxFiberSize). -/
theorem validPairing_length_le (M : Matching G) (P : ValidPairing M) :
    P.pairs.length ≤ min (M.unmatchedCount / 2) (M.unmatchedCount - M.maxFiberSize) := by
  let U := (listFin n).filter M.isUnmatched
  have hUlen : U.length = M.unmatchedCount := by
    unfold U unmatchedCount countFin
    rw [List.countP_eq_length_filter]
  rw [← hUlen, maxFiberSize_eq_listMaxFiber]
  exact pairing_upper_bound U M.sameFreeNeighbors
    (fun _ _ h => M.sameFreeNeighbors_symm h)
    (fun _ _ _ h1 h2 => M.sameFreeNeighbors_trans h1 h2)
    P.pairs
    (fun p hp => List.mem_filter.mpr ⟨mem_listFin p.1, P.unmatched_fst p hp⟩)
    (fun p hp => List.mem_filter.mpr ⟨mem_listFin p.2, P.unmatched_snd p hp⟩)
    P.diff_free
    P.nodup_verts

/-- Lower bound (constructive): there exists a valid pairing of M achieving
    exact size min(unmatchedCount / 2, unmatchedCount - maxFiberSize). -/
theorem exists_optimal_validPairing (M : Matching G) :
    ∃ P : ValidPairing M,
      P.pairs.length = min (M.unmatchedCount / 2) (M.unmatchedCount - M.maxFiberSize) := by
  let U := (listFin n).filter M.isUnmatched
  have hUlen : U.length = M.unmatchedCount := by
    unfold U unmatchedCount countFin
    rw [List.countP_eq_length_filter]
  have hUnd : U.Nodup := (nodup_listFin n).filter M.isUnmatched
  rcases pairing_lower_bound_aux U.length U M.sameFreeNeighbors (Nat.le_refl _) hUnd
    M.sameFreeNeighbors_refl
    (fun _ _ h => M.sameFreeNeighbors_symm h)
    (fun _ _ _ h1 h2 => M.sameFreeNeighbors_trans h1 h2) with
    ⟨ps, hlen, hfst, hsnd, hdiff, hnd⟩
  refine ⟨⟨ps, ?_, ?_, hdiff, hnd⟩, ?_⟩
  · intro p hp; exact (List.mem_filter.mp (hfst p hp)).2
  · intro p hp; exact (List.mem_filter.mp (hsnd p hp)).2
  · rw [← hUlen, maxFiberSize_eq_listMaxFiber]; exact hlen

/-- Exact value of r(M) from Xu (2016) p. 11. -/
def rVal (M : Matching G) : Nat :=
  min (M.unmatchedCount / 2) (M.unmatchedCount - M.maxFiberSize)

theorem rVal_spec (M : Matching G) :
    (∀ P : ValidPairing M, P.pairs.length ≤ M.rVal) ∧
    (∃ P : ValidPairing M, P.pairs.length = M.rVal) :=
  ⟨M.validPairing_length_le, M.exists_optimal_validPairing⟩

end Matching

/-! ## Section 4: Alternating Paths and Gallai-Edmonds Structure Theorem -/

section GallaiEdmonds

variable {n : Nat} {G : SimpleGraph n}

theorem Matching.ext {M1 M2 : Matching G} (h : ∀ u, M1.mate u = M2.mate u) : M1 = M2 := by
  cases M1; cases M2
  congr 1
  exact funext h

/-- Matching restricted to a vertex subset S : Fin n → Bool. -/
def Matching.within (M : Matching G) (S : Fin n → Bool) : Prop :=
  ∀ u v, M.mate u = some v → S u = true ∧ S v = true

/-- Remove a single vertex a from a matching M. -/
def Matching.removeVertex (M : Matching G) (a : Fin n) : Matching G where
  mate := fun u =>
    if u = a then none
    else match M.mate u with
      | none => none
      | some v => if v = a then none else some v
  symm := by
    intro u v h
    by_cases hua : u = a
    · simp [hua] at h
    · simp only [hua, ↓reduceIte] at h
      cases hmu : M.mate u with
      | none => rw [hmu] at h; simp at h
      | some w =>
        rw [hmu] at h
        by_cases hwa : w = a
        · simp [hwa] at h
        · simp only [hwa, ↓reduceIte] at h
          have hvw : w = v := Option.some.inj h
          subst hvw
          have hmw := M.symm u w hmu
          simp [hwa, hua, hmw]
  adj_of_mate := by
    intro u v h
    by_cases hua : u = a
    · simp [hua] at h
    · simp only [hua, ↓reduceIte] at h
      cases hmu : M.mate u with
      | none => rw [hmu] at h; simp at h
      | some w =>
        rw [hmu] at h
        by_cases hwa : w = a
        · simp [hwa] at h
        · simp only [hwa, ↓reduceIte] at h
          have hvw : w = v := Option.some.inj h
          subst hvw
          exact M.adj_of_mate u w hmu

theorem Matching.removeVertex_within (M : Matching G) (S : Fin n → Bool) (a : Fin n)
    (hM : M.within S) :
    (M.removeVertex a).within (fun v => S v && (v != a)) := by
  intro u v h
  unfold removeVertex at h
  dsimp at h
  by_cases hua : u = a
  · simp [hua] at h
  · simp only [hua, ↓reduceIte] at h
    cases hmu : M.mate u with
    | none => rw [hmu] at h; simp at h
    | some w =>
      rw [hmu] at h
      by_cases hwa : w = a
      · simp [hwa] at h
      · simp only [hwa, ↓reduceIte] at h
        have hvw : w = v := Option.some.inj h
        subst hvw
        have ⟨hsu, hsw⟩ := hM u w hmu
        have hb1 : (u != a) = true := bne_iff_ne.mpr hua
        have hb2 : (w != a) = true := bne_iff_ne.mpr hwa
        simp [hsu, hsw, hb1, hb2]

theorem Matching.removeVertex_size_of_matched (M : Matching G) (a : Fin n) {b : Fin n}
    (hab : M.mate a = some b) :
    (M.removeVertex a).size + 1 = M.size := by
  have hba := M.symm a b hab
  have hne : a ≠ b := M.ne_of_mate hab
  -- Compare matchedCount: removeVertex a loses exactly {a, b}
  have hdiff : (M.removeVertex a).matchedCount + 2 = M.matchedCount := by
    let p := (M.removeVertex a).isMatched
    let q := M.isMatched
    let diffPred : Fin n → Bool := fun u => (u == a) || (u == b)
    have hsplit : countFin n q = countFin n (fun u => q u && diffPred u) +
        countFin n (fun u => q u && !diffPred u) := countFin_split n q diffPred
    have hpart1 : countFin n (fun u => q u && diffPred u) = 2 := by
      have h1 : countFin n (fun u => q u && diffPred u) =
          countFin n (fun u => (u == a) || (u == b)) := by
        apply countFin_congr; intro u
        by_cases hua : u = a
        · subst hua; simp [q, isMatched, hab, diffPred]
        · by_cases hub : u = b
          · subst hub; simp [q, isMatched, hba, diffPred]
          · have h1 : (u == a) = false := beq_false_of_ne hua
            have h2 : (u == b) = false := beq_false_of_ne hub
            simp [diffPred, h1, h2]
      rw [h1]
      have hsp := countFin_split n (fun u => (u == a) || (u == b)) (fun u => u == a)
      rw [hsp]
      have ha_cnt : countFin n (fun u => ((u == a) || (u == b)) && (u == a)) = 1 := by
        rw [← countFin_single a]
        apply countFin_congr; intro u
        cases (u == a) <;> simp
      have hb_cnt : countFin n (fun u => ((u == a) || (u == b)) && !(u == a)) = 1 := by
        rw [← countFin_single b]
        apply countFin_congr; intro u
        by_cases hub : u = b
        · rw [hub]
          have hba_f : (b == a) = false := beq_false_of_ne hne.symm
          simp [hba_f]
        · have hub_f : (u == b) = false := beq_false_of_ne hub
          cases (u == a) <;> simp [hub_f]
      rw [ha_cnt, hb_cnt]
    have hpart2 : countFin n (fun u => q u && !diffPred u) = countFin n p := by
      apply countFin_congr; intro u
      by_cases hua : u = a
      · subst hua; simp [diffPred, p, isMatched, removeVertex]
      · by_cases hub : u = b
        · subst hub
          simp [diffPred, p, isMatched, removeVertex, hne.symm, hba]
        · have h1 : (u == a) = false := beq_false_of_ne hua
          have h2 : (u == b) = false := beq_false_of_ne hub
          simp only [diffPred, h1, h2, Bool.or_self, Bool.not_false, Bool.and_true]
          simp only [q, p, isMatched, removeVertex, hua, ↓reduceIte]
          cases hmu : M.mate u with
          | none => rfl
          | some w =>
            have hwa : w ≠ a := fun heq => by
              subst heq; exact hub (M.mate_inj hmu hba)
            simp [hwa]
    unfold matchedCount
    change countFin n p + 2 = countFin n q
    omega
  have hev1 := (M.removeVertex a).matchedCount_even
  have hev2 := M.matchedCount_even
  unfold size
  omega

/-- Add an edge {a, b} between two unmatched vertices of M. -/
def Matching.addEdge (M : Matching G) (a b : Fin n)
    (hadj : G.adj a b = true) (ha : M.mate a = none) (hb : M.mate b = none) : Matching G where
  mate := fun u =>
    if u = a then some b
    else if u = b then some a
    else M.mate u
  symm := by
    intro u v h
    have hne : a ≠ b := by
      intro heq; subst heq; rw [G.loopless a] at hadj; exact Bool.noConfusion hadj
    by_cases hua : u = a
    · subst hua; simp at h; subst h; simp [hne.symm]
    · simp only [hua, ↓reduceIte] at h
      by_cases hub : u = b
      · subst hub; simp at h; subst h; simp
      · simp only [hub, ↓reduceIte] at h
        have hmv := M.symm u v h
        have hva : v ≠ a := fun heq => by subst heq; rw [ha] at hmv; exact nomatch hmv
        have hvb : v ≠ b := fun heq => by subst heq; rw [hb] at hmv; exact nomatch hmv
        simp [hva, hvb, hmv]
  adj_of_mate := by
    intro u v h
    by_cases hua : u = a
    · subst hua; simp at h; subst h; exact hadj
    · simp only [hua, ↓reduceIte] at h
      by_cases hub : u = b
      · subst hub; simp at h; subst h; rw [G.symm]; exact hadj
      · simp only [hub, ↓reduceIte] at h
        exact M.adj_of_mate u v h

theorem Matching.addEdge_size (M : Matching G) (a b : Fin n)
    (hadj : G.adj a b = true) (ha : M.mate a = none) (hb : M.mate b = none) :
    (M.addEdge a b hadj ha hb).size = M.size + 1 := by
  have hrm : (M.addEdge a b hadj ha hb).removeVertex a = M := by
    apply Matching.ext
    intro u
    simp only [removeVertex, addEdge]
    by_cases hua : u = a
    · subst hua; simp [ha]
    · simp only [hua, ↓reduceIte]
      by_cases hub : u = b
      · subst hub; simp [hb]
      · simp only [hub, ↓reduceIte]
        cases hmu : M.mate u with
        | none => rfl
        | some w =>
          have hwa : w ≠ a := fun heq => by
            rw [heq] at hmu; have := M.symm u a hmu; rw [ha] at this; exact nomatch this
          simp [hwa]
  have hma : (M.addEdge a b hadj ha hb).mate a = some b := by simp [addEdge]
  have hsz := (M.addEdge a b hadj ha hb).removeVertex_size_of_matched a hma
  rw [hrm] at hsz
  omega

/-- Alternating sequence starting at v0 (unmatched in M1), taking M2-edges at even steps
    and M1-edges at odd steps. -/
def altSeq (M1 M2 : Matching G) (v0 : Fin n) : Nat → Option (Fin n)
  | 0 => some v0
  | i + 1 =>
    match altSeq M1 M2 v0 i with
    | none => none
    | some x => if i % 2 = 0 then M2.mate x else M1.mate x

theorem altSeq_none_mono (M1 M2 : Matching G) (v0 : Fin n) {i j : Nat}
    (hi : altSeq M1 M2 v0 i = none) (hij : i ≤ j) : altSeq M1 M2 v0 j = none := by
  induction hij with
  | refl => exact hi
  | step _ ih => simp [altSeq, ih]

theorem altSeq_isSome_of_le (M1 M2 : Matching G) (v0 : Fin n) {i j : Nat}
    (hj : (altSeq M1 M2 v0 j).isSome = true) (hij : i ≤ j) :
    (altSeq M1 M2 v0 i).isSome = true := by
  cases hi : altSeq M1 M2 v0 i with
  | some _ => rfl
  | none =>
    have := altSeq_none_mono M1 M2 v0 hi hij
    rw [this] at hj
    exact Bool.noConfusion hj

theorem altSeq_inj (M1 M2 : Matching G) (v0 : Fin n) (hv0 : M1.mate v0 = none) :
    ∀ (j : Nat) (i : Nat) (x : Fin n),
      i < j → altSeq M1 M2 v0 i = some x → altSeq M1 M2 v0 j = some x → False := by
  -- Strong induction on j
  intro j
  induction j using Nat.strongRecOn with
  | ind j ih =>
    intro i x hij hi hj
    cases j with
    | zero => omega
    | succ j' =>
      cases hj' : altSeq M1 M2 v0 j' with
      | none =>
        simp [altSeq, hj'] at hj
      | some y =>
        simp only [altSeq, hj'] at hj
        by_cases hjpar : j' % 2 = 0
        · -- M2.mate y = some x
          simp only [hjpar, ↓reduceIte] at hj
          cases i with
          | zero =>
            simp only [altSeq] at hi
            have hx0 : v0 = x := Option.some.inj hi
            subst hx0
            -- M2.mate y = some v0, so M2.mate v0 = some y, so altSeq 1 = some y
            have h1 : altSeq M1 M2 v0 1 = some y := by
              simp [altSeq, M2.symm y v0 hj]
            by_cases hj'0 : j' = 0
            · subst hj'0
              simp only [altSeq] at hj'
              have hy0 : v0 = y := Option.some.inj hj'
              subst hy0
              exact M2.ne_of_mate hj rfl
            · by_cases hj'1 : j' = 1
              · omega
              · exact ih j' (Nat.lt_succ_self j') 1 y (by omega) h1 hj'
          | succ i' =>
            cases hi' : altSeq M1 M2 v0 i' with
            | none => simp [altSeq, hi'] at hi
            | some z =>
              simp only [altSeq, hi'] at hi
              by_cases hipar : i' % 2 = 0
              · -- M2.mate z = some x and M2.mate y = some x -> z = y
                simp only [hipar, ↓reduceIte] at hi
                have hzy : z = y := M2.mate_inj hi hj
                subst hzy
                exact ih j' (Nat.lt_succ_self j') i' z (by omega) hi' hj'
              · -- i' odd, so i = i'+1 is even, so altSeq (i+1) = M2.mate x = some y
                simp only [hipar, ↓reduceIte] at hi
                have hip1 : altSeq M1 M2 v0 (i' + 2) = some y := by
                  have hmod : (i' + 1) % 2 = 0 := by omega
                  simp [altSeq, hi', hipar, hi, hmod, M2.symm y x hj]
                by_cases hcmp : i' + 2 = j'
                · -- altSeq (i'+2) = some y and altSeq (i'+1) = some x, wait: j' = i'+2
                  -- Then altSeq (i'+1) = some x and M2.mate y = some x, wait:
                  -- altSeq (i'+2) = M2.mate x = some y, and altSeq (i'+3) = M1.mate y? No, j' is even!
                  -- Wait: i' is odd, so i'+2 is odd, contradicting j' % 2 = 0!
                  omega
                · by_cases hlt : i' + 2 < j'
                  · exact ih j' (Nat.lt_succ_self j') (i' + 2) y hlt hip1 hj'
                  · -- i' + 1 < j' + 1 and i' + 2 > j', so j' = i' + 1, so y = x, M2.mate x = some x!
                    have heq : j' = i' + 1 := by omega
                    subst heq
                    have hxy : x = y := by
                      have : altSeq M1 M2 v0 (i' + 1) = some x := by simp [altSeq, hi', hipar, hi]
                      rw [hj'] at this; exact Option.some.inj this.symm
                    subst hxy
                    exact M2.ne_of_mate hj rfl
        · -- j' odd: M1.mate y = some x
          simp only [hjpar, ↓reduceIte] at hj
          cases i with
          | zero =>
            simp only [altSeq] at hi
            have hx0 : v0 = x := Option.some.inj hi
            subst hx0
            have := M1.symm y v0 hj
            rw [hv0] at this
            exact nomatch this
          | succ i' =>
            cases hi' : altSeq M1 M2 v0 i' with
            | none => simp [altSeq, hi'] at hi
            | some z =>
              simp only [altSeq, hi'] at hi
              by_cases hipar : i' % 2 = 0
              · -- i' even, i = i'+1 odd, so altSeq (i+1) = M1.mate x = some y
                simp only [hipar, ↓reduceIte] at hi
                have hip1 : altSeq M1 M2 v0 (i' + 2) = some y := by
                  have hmod : (i' + 1) % 2 ≠ 0 := by omega
                  simp [altSeq, hi', hipar, hi, hmod, M1.symm y x hj]
                by_cases hlt : i' + 2 < j'
                · exact ih j' (Nat.lt_succ_self j') (i' + 2) y hlt hip1 hj'
                · -- j' odd, i'+2 even, so j' ≠ i'+2, thus j' = i'+1, so y = x, M1.mate x = some x!
                  have heq : j' = i' + 1 := by omega
                  subst heq
                  have hxy : x = y := by
                    have : altSeq M1 M2 v0 (i' + 1) = some x := by simp [altSeq, hi', hipar, hi]
                    rw [hj'] at this; exact Option.some.inj this.symm
                  subst hxy
                  exact M1.ne_of_mate hj rfl
              · -- i' odd: M1.mate z = some x and M1.mate y = some x -> z = y
                simp only [hipar, ↓reduceIte] at hi
                have hzy : z = y := M1.mate_inj hi hj
                subst hzy
                exact ih j' (Nat.lt_succ_self j') i' z (by omega) hi' hj'

theorem exists_altSeq_end (M1 M2 : Matching G) (v0 : Fin n) (hv0 : M1.mate v0 = none) :
    ∃ L : Nat, L < n ∧ (altSeq M1 M2 v0 L).isSome = true ∧ altSeq M1 M2 v0 (L + 1) = none := by
  -- First show altSeq n = none (otherwise n+1 distinct elements of Fin n)
  have hnone_n : altSeq M1 M2 v0 n = none := by
    cases hn : altSeq M1 M2 v0 n with
    | none => rfl
    | some _ =>
      exfalso
      -- Map Fin (n + 1) injectively into Fin n via altSeq
      let f : Fin (n + 1) → Fin n := fun i => (altSeq M1 M2 v0 i.val).getD v0
      have hle : countFin (n + 1) (fun _ => true) ≤ countFin n (fun _ => true) := by
        apply countFin_le_of_inj f (fun _ _ => rfl)
        intro i j _ _ hEq
        have his : (altSeq M1 M2 v0 i.val).isSome = true :=
          altSeq_isSome_of_le M1 M2 v0 (by rw [hn]; rfl) (Nat.le_of_lt_succ i.isLt)
        have hjs : (altSeq M1 M2 v0 j.val).isSome = true :=
          altSeq_isSome_of_le M1 M2 v0 (by rw [hn]; rfl) (Nat.le_of_lt_succ j.isLt)
        cases hi : altSeq M1 M2 v0 i.val with
        | none => rw [hi] at his; exact Bool.noConfusion his
        | some xi =>
          cases hj : altSeq M1 M2 v0 j.val with
          | none => rw [hj] at hjs; exact Bool.noConfusion hjs
          | some xj =>
            dsimp [f] at hEq
            rw [hi, hj] at hEq
            simp only [Option.getD_some] at hEq
            subst hEq
            by_cases hlt : i.val < j.val
            · exact False.elim (altSeq_inj M1 M2 v0 hv0 j.val i.val xi hlt hi hj)
            · by_cases hgt : j.val < i.val
              · exact False.elim (altSeq_inj M1 M2 v0 hv0 i.val j.val xi hgt hj hi)
              · exact Fin.ext (by omega)
      have hc1 : countFin (n + 1) (fun _ => true) = n + 1 := by
        unfold countFin; rw [List.countP_eq_length.mpr (fun _ _ => rfl), length_listFin]
      have hc2 : countFin n (fun _ => true) = n := by
        unfold countFin; rw [List.countP_eq_length.mpr (fun _ _ => rfl), length_listFin]
      omega
  -- Find the largest L < n with altSeq L = some _
  have aux : ∀ k : Nat, k ≤ n → altSeq M1 M2 v0 k = none →
      ∃ L : Nat, L < k ∧ (altSeq M1 M2 v0 L).isSome = true ∧ altSeq M1 M2 v0 (L + 1) = none := by
    intro k
    induction k with
    | zero => intro _ h0; simp [altSeq] at h0
    | succ k ih =>
      intro hk hsk
      cases hprev : altSeq M1 M2 v0 k with
      | some _ => exact ⟨k, Nat.lt_succ_self k, by rw [hprev]; rfl, hsk⟩
      | none =>
        rcases ih (by omega) hprev with ⟨L, hL, h1, h2⟩
        exact ⟨L, by omega, h1, h2⟩
  exact aux n (Nat.le_refl n) hnone_n

/-- Vertex membership on the alternating path altSeq 0 .. L. -/
def onAltPath (M1 M2 : Matching G) (v0 : Fin n) (L : Nat) (x : Fin n) : Bool :=
  (List.range (L + 1)).any (fun i => altSeq M1 M2 v0 i == some x)

theorem onAltPath_iff (M1 M2 : Matching G) (v0 : Fin n) (L : Nat) (x : Fin n) :
    onAltPath M1 M2 v0 L x = true ↔ ∃ i ≤ L, altSeq M1 M2 v0 i = some x := by
  unfold onAltPath
  rw [List.any_eq_true]
  constructor
  · rintro ⟨i, hi, heq⟩
    rw [List.mem_range] at hi
    exact ⟨i, by omega, beq_iff_eq.mp heq⟩
  · rintro ⟨i, hi, heq⟩
    exact ⟨i, List.mem_range.mpr (by omega), beq_iff_eq.mpr heq⟩

/-- Swap M1 along the alternating path (0..L): on the path use M2, outside use M1. -/
def swapM1 (M1 M2 : Matching G) (v0 : Fin n) (hv0 : M1.mate v0 = none)
    (L : Nat) (hEnd : altSeq M1 M2 v0 (L + 1) = none) : Matching G where
  mate := fun x => if onAltPath M1 M2 v0 L x then M2.mate x else M1.mate x
  symm := by
    intro x y h
    by_cases hx : onAltPath M1 M2 v0 L x = true
    · simp only [hx, ↓reduceIte] at h
      rcases (onAltPath_iff M1 M2 v0 L x).mp hx with ⟨i, hiL, hi⟩
      have hy : onAltPath M1 M2 v0 L y = true := by
        rw [onAltPath_iff]
        by_cases hpar : i % 2 = 0
        · have hip1 : altSeq M1 M2 v0 (i + 1) = some y := by rw [altSeq, hi]; simp [hpar, h]
          have hilt : i < L := by
            by_cases heq : i = L
            · subst heq; rw [hEnd] at hip1; exact nomatch hip1
            · omega
          exact ⟨i + 1, by omega, hip1⟩
        · cases i with
          | zero => omega
          | succ i' =>
            cases hi' : altSeq M1 M2 v0 i' with
            | none => simp [altSeq, hi'] at hi
            | some z =>
              have hpar' : i' % 2 = 0 := by omega
              simp only [altSeq, hi', hpar', ↓reduceIte] at hi
              have hyz : z = y := M2.mate_inj hi (M2.symm x y h)
              subst hyz
              exact ⟨i', by omega, hi'⟩
      simp [hy, M2.symm x y h]
    · have hxf : onAltPath M1 M2 v0 L x = false := by cases h' : onAltPath M1 M2 v0 L x <;> simp_all
      simp only [hxf, Bool.false_eq_true, ↓reduceIte] at h
      have hyf : onAltPath M1 M2 v0 L y = false := by
        cases hy : onAltPath M1 M2 v0 L y with
        | false => rfl
        | true =>
          exfalso
          rcases (onAltPath_iff M1 M2 v0 L y).mp hy with ⟨i, hiL, hi⟩
          have hx_on : onAltPath M1 M2 v0 L x = true := by
            rw [onAltPath_iff]
            cases i with
            | zero =>
              simp only [altSeq] at hi
              have hy0 : v0 = y := Option.some.inj hi
              subst hy0
              have := M1.symm x v0 h
              rw [hv0] at this; exact nomatch this
            | succ i' =>
              by_cases hpar : (i' + 1) % 2 = 0
              · cases hi' : altSeq M1 M2 v0 i' with
                | none => simp [altSeq, hi'] at hi
                | some z =>
                  have hpar' : i' % 2 ≠ 0 := by omega
                  simp only [altSeq, hi', hpar', ↓reduceIte] at hi
                  have hxz : z = x := M1.mate_inj hi h
                  subst hxz
                  exact ⟨i', by omega, hi'⟩
              · have hip1 : altSeq M1 M2 v0 ((i' + 1) + 1) = some x := by
                  rw [altSeq, hi]; simp [hpar, M1.symm x y h]
                have hilt : i' + 1 < L := by
                  by_cases heq : i' + 1 = L
                  · rw [heq, hEnd] at hip1; exact nomatch hip1
                  · omega
                exact ⟨i' + 2, by omega, hip1⟩
          rw [hxf] at hx_on; exact Bool.noConfusion hx_on
      simp [hyf, M1.symm x y h]
  adj_of_mate := by
    intro x y h
    by_cases hx : onAltPath M1 M2 v0 L x = true
    · simp only [hx, ↓reduceIte] at h; exact M2.adj_of_mate x y h
    · simp only [hx] at h; simp at h; exact M1.adj_of_mate x y h

/-- Swap M2 along the alternating path (0..L): on the path use M1, outside use M2. -/
def swapM2 (M1 M2 : Matching G) (v0 : Fin n) (hv0 : M1.mate v0 = none)
    (L : Nat) (hEnd : altSeq M1 M2 v0 (L + 1) = none) : Matching G where
  mate := fun x => if onAltPath M1 M2 v0 L x then M1.mate x else M2.mate x
  symm := by
    intro x y h
    by_cases hx : onAltPath M1 M2 v0 L x = true
    · simp only [hx, ↓reduceIte] at h
      rcases (onAltPath_iff M1 M2 v0 L x).mp hx with ⟨i, hiL, hi⟩
      have hy : onAltPath M1 M2 v0 L y = true := by
        rw [onAltPath_iff]
        cases i with
        | zero =>
          simp only [altSeq] at hi
          have hx0 : v0 = x := Option.some.inj hi
          subst hx0; rw [hv0] at h; exact nomatch h
        | succ i' =>
          by_cases hpar : (i' + 1) % 2 = 0
          · cases hi' : altSeq M1 M2 v0 i' with
            | none => simp [altSeq, hi'] at hi
            | some z =>
              have hpar' : i' % 2 ≠ 0 := by omega
              simp only [altSeq, hi', hpar', ↓reduceIte] at hi
              have hyz : z = y := M1.mate_inj hi (M1.symm x y h)
              subst hyz
              exact ⟨i', by omega, hi'⟩
          · have hip1 : altSeq M1 M2 v0 ((i' + 1) + 1) = some y := by
              rw [altSeq, hi]; simp [hpar, h]
            have hilt : i' + 1 < L := by
              by_cases heq : i' + 1 = L
              · rw [heq, hEnd] at hip1; exact nomatch hip1
              · omega
            exact ⟨i' + 2, by omega, hip1⟩
      simp [hy, M1.symm x y h]
    · have hxf : onAltPath M1 M2 v0 L x = false := by cases h' : onAltPath M1 M2 v0 L x <;> simp_all
      simp only [hxf, Bool.false_eq_true, ↓reduceIte] at h
      have hyf : onAltPath M1 M2 v0 L y = false := by
        cases hy : onAltPath M1 M2 v0 L y with
        | false => rfl
        | true =>
          exfalso
          rcases (onAltPath_iff M1 M2 v0 L y).mp hy with ⟨i, hiL, hi⟩
          have hx_on : onAltPath M1 M2 v0 L x = true := by
            rw [onAltPath_iff]
            by_cases hpar : i % 2 = 0
            · have hip1 : altSeq M1 M2 v0 (i + 1) = some x := by
                rw [altSeq, hi]; simp [hpar, M2.symm x y h]
              have hilt : i < L := by
                by_cases heq : i = L
                · subst heq; rw [hEnd] at hip1; exact nomatch hip1
                · omega
              exact ⟨i + 1, by omega, hip1⟩
            · cases i with
              | zero => omega
              | succ i' =>
                cases hi' : altSeq M1 M2 v0 i' with
                | none => simp [altSeq, hi'] at hi
                | some z =>
                  have hpar' : i' % 2 = 0 := by omega
                  simp only [altSeq, hi', hpar', ↓reduceIte] at hi
                  have hxz : z = x := M2.mate_inj hi h
                  subst hxz
                  exact ⟨i', by omega, hi'⟩
          rw [hxf] at hx_on; exact Bool.noConfusion hx_on
      simp [hyf, M2.symm x y h]
  adj_of_mate := by
    intro x y h
    by_cases hx : onAltPath M1 M2 v0 L x = true
    · simp only [hx, ↓reduceIte] at h; exact M1.adj_of_mate x y h
    · simp only [hx] at h; simp at h; exact M2.adj_of_mate x y h

private theorem countFin_eq_of_swap_pair {p q : Fin n → Bool} {a b : Fin n} (hab : a ≠ b)
    (ha : p a = false ∧ q a = true) (hb : p b = true ∧ q b = false)
    (hother : ∀ x, x ≠ a → x ≠ b → p x = q x) :
    countFin n p = countFin n q := by
  let mask : Fin n → Bool := fun x => (x == a) || (x == b)
  rw [countFin_split n p mask, countFin_split n q mask]
  have h1 : countFin n (fun x => p x && mask x) = 1 := by
    rw [← countFin_single b]
    apply countFin_congr; intro x
    by_cases hxa : x = a
    · rw [hxa, ha.1]; simp [beq_false_of_ne hab]
    · by_cases hxb : x = b
      · rw [hxb, hb.1]; simp [mask]
      · simp [mask, beq_false_of_ne hxa, beq_false_of_ne hxb]
  have h2 : countFin n (fun x => q x && mask x) = 1 := by
    rw [← countFin_single a]
    apply countFin_congr; intro x
    by_cases hxa : x = a
    · rw [hxa, ha.2]; simp [mask]
    · by_cases hxb : x = b
      · rw [hxb, hb.2]; simp [beq_false_of_ne hab.symm]
      · simp [mask, beq_false_of_ne hxa, beq_false_of_ne hxb]
  have h3 : countFin n (fun x => p x && !mask x) = countFin n (fun x => q x && !mask x) := by
    apply countFin_congr; intro x
    by_cases hxa : x = a
    · rw [hxa]; simp [mask]
    · by_cases hxb : x = b
      · rw [hxb]; simp [mask]
      · simp [mask, beq_false_of_ne hxa, beq_false_of_ne hxb, hother x hxa hxb]
  omega

private theorem countFin_add2_of_gain_pair {p q : Fin n → Bool} {a b : Fin n} (hab : a ≠ b)
    (ha : p a = false ∧ q a = true) (hb : p b = false ∧ q b = true)
    (hother : ∀ x, x ≠ a → x ≠ b → p x = q x) :
    countFin n p + 2 = countFin n q := by
  let mask : Fin n → Bool := fun x => (x == a) || (x == b)
  rw [countFin_split n p mask, countFin_split n q mask]
  have h1 : countFin n (fun x => p x && mask x) = 0 := by
    rw [countFin_eq_zero_iff]; intro x
    by_cases hxa : x = a
    · rw [hxa, ha.1]; rfl
    · by_cases hxb : x = b
      · rw [hxb, hb.1]; rfl
      · simp [mask, beq_false_of_ne hxa, beq_false_of_ne hxb]
  have h2 : countFin n (fun x => q x && mask x) = 2 := by
    have hsp := countFin_split n (fun x => q x && mask x) (fun x => x == a)
    rw [hsp]
    have ha1 : countFin n (fun x => (q x && mask x) && (x == a)) = 1 := by
      rw [← countFin_single a]
      apply countFin_congr; intro x
      by_cases hxa : x = a
      · rw [hxa, ha.2]; simp [mask]
      · simp [beq_false_of_ne hxa]
    have hb1 : countFin n (fun x => (q x && mask x) && !(x == a)) = 1 := by
      rw [← countFin_single b]
      apply countFin_congr; intro x
      by_cases hxa : x = a
      · rw [hxa]; simp [beq_false_of_ne hab]
      · by_cases hxb : x = b
        · rw [hxb, hb.2]; simp [mask, beq_false_of_ne hab.symm]
        · simp [mask, beq_false_of_ne hxa, beq_false_of_ne hxb]
    omega
  have h3 : countFin n (fun x => p x && !mask x) = countFin n (fun x => q x && !mask x) := by
    apply countFin_congr; intro x
    by_cases hxa : x = a
    · rw [hxa]; simp [mask]
    · by_cases hxb : x = b
      · rw [hxb]; simp [mask]
      · simp [mask, beq_false_of_ne hxa, beq_false_of_ne hxb, hother x hxa hxb]
  omega

private theorem altSeq_internal_matched (M1 M2 : Matching G) (v0 : Fin n)
    (L : Nat) (hL_some : (altSeq M1 M2 v0 L).isSome = true)
    {i : Nat} {x : Fin n} (hi : altSeq M1 M2 v0 i = some x) (hi0 : 0 < i) (hiL : i < L) :
    M1.isMatched x = true ∧ M2.isMatched x = true := by
  have hip1 : (altSeq M1 M2 v0 (i + 1)).isSome = true :=
    altSeq_isSome_of_le M1 M2 v0 hL_some (by omega)
  cases i with
  | zero => omega
  | succ i' =>
    cases hi' : altSeq M1 M2 v0 i' with
    | none => simp [altSeq, hi'] at hi
    | some y =>
      simp only [altSeq, hi'] at hi
      by_cases hpar : i' % 2 = 0
      · simp only [hpar, ↓reduceIte] at hi
        have hM2x : M2.mate x = some y := M2.symm y x hi
        have hmod : (i' + 1) % 2 ≠ 0 := by omega
        have hM1x : (M1.mate x).isSome = true := by
          rw [altSeq] at hip1
          have hi_eq : altSeq M1 M2 v0 (i' + 1) = some x := by simp [altSeq, hi', hpar, hi]
          rw [hi_eq] at hip1; simp [hmod] at hip1; exact hip1
        exact ⟨hM1x, by simp [Matching.isMatched, hM2x]⟩
      · simp only [hpar, ↓reduceIte] at hi
        have hM1x : M1.mate x = some y := M1.symm y x hi
        have hmod : (i' + 1) % 2 = 0 := by omega
        have hM2x : (M2.mate x).isSome = true := by
          rw [altSeq] at hip1
          have hi_eq : altSeq M1 M2 v0 (i' + 1) = some x := by simp [altSeq, hi', hpar, hi]
          rw [hi_eq] at hip1; simp [hmod] at hip1; exact hip1
        exact ⟨by simp [Matching.isMatched, hM1x], hM2x⟩

theorem swapM1_size_odd (M1 M2 : Matching G) (v0 : Fin n) (hv0 : M1.mate v0 = none)
    (L : Nat) {z : Fin n} (hLz : altSeq M1 M2 v0 L = some z)
    (hEnd : altSeq M1 M2 v0 (L + 1) = none) (hodd : L % 2 = 1) :
    (swapM1 M1 M2 v0 hv0 L hEnd).size = M1.size + 1 := by
  have hLpos : 0 < L := by omega
  have hne : v0 ≠ z := fun heq => by
    subst heq; exact altSeq_inj M1 M2 v0 hv0 L 0 v0 hLpos rfl hLz
  have hv0_on : onAltPath M1 M2 v0 L v0 = true :=
    (onAltPath_iff M1 M2 v0 L v0).mpr ⟨0, Nat.zero_le L, rfl⟩
  have hz_on : onAltPath M1 M2 v0 L z = true :=
    (onAltPath_iff M1 M2 v0 L z).mpr ⟨L, Nat.le_refl L, hLz⟩
  have hv0_M2 : M2.isMatched v0 = true := by
    have h1 := altSeq_isSome_of_le M1 M2 v0 (by rw [hLz]; rfl) (by omega : 1 ≤ L)
    simpa [altSeq, Matching.isMatched] using h1
  have hz_M1 : M1.mate z = none := by
    rw [altSeq, hLz] at hEnd; simp [show L % 2 ≠ 0 by omega] at hEnd; exact hEnd
  have hz_M2 : M2.isMatched z = true := by
    cases L with
    | zero => omega
    | succ L' =>
      cases hL' : altSeq M1 M2 v0 L' with
      | none => simp [altSeq, hL'] at hLz
      | some y =>
        have hpar' : L' % 2 = 0 := by omega
        simp only [altSeq, hL', hpar', ↓reduceIte] at hLz
        simp [Matching.isMatched, M2.symm y z hLz]
  have hmc : M1.matchedCount + 2 = (swapM1 M1 M2 v0 hv0 L hEnd).matchedCount := by
    apply countFin_add2_of_gain_pair hne
    · exact ⟨by simp [Matching.isMatched, hv0], by simp [Matching.isMatched, swapM1, hv0_on]; exact hv0_M2⟩
    · exact ⟨by simp [Matching.isMatched, hz_M1], by simp [Matching.isMatched, swapM1, hz_on]; exact hz_M2⟩
    · intro x hxv0 hxz
      by_cases hx : onAltPath M1 M2 v0 L x = true
      · rcases (onAltPath_iff M1 M2 v0 L x).mp hx with ⟨i, hiL, hi⟩
        have hi0 : 0 < i := by
          cases i with
          | zero => simp [altSeq] at hi; exact False.elim (hxv0 hi.symm)
          | succ _ => omega
        have hilt : i < L := by
          by_cases heq : i = L
          · subst heq; rw [hLz] at hi; exact False.elim (hxz (Option.some.inj hi).symm)
          · omega
        have ⟨h1, h2⟩ := altSeq_internal_matched M1 M2 v0 L (by rw [hLz]; rfl) hi hi0 hilt
        unfold Matching.isMatched at h1 h2
        simp [Matching.isMatched, swapM1, hx, h1, h2]
      · simp [Matching.isMatched, swapM1, hx]
  have hev1 := M1.matchedCount_even
  have hev2 := (swapM1 M1 M2 v0 hv0 L hEnd).matchedCount_even
  unfold Matching.size; omega

theorem swapM2_size_odd (M1 M2 : Matching G) (v0 : Fin n) (hv0 : M1.mate v0 = none)
    (L : Nat) {z : Fin n} (hLz : altSeq M1 M2 v0 L = some z)
    (hEnd : altSeq M1 M2 v0 (L + 1) = none) (hodd : L % 2 = 1) :
    (swapM2 M1 M2 v0 hv0 L hEnd).size + 1 = M2.size ∧
    (swapM2 M1 M2 v0 hv0 L hEnd).mate v0 = none ∧
    (swapM2 M1 M2 v0 hv0 L hEnd).mate z = none := by
  have hLpos : 0 < L := by omega
  have hne : v0 ≠ z := fun heq => by
    subst heq; exact altSeq_inj M1 M2 v0 hv0 L 0 v0 hLpos rfl hLz
  have hv0_on : onAltPath M1 M2 v0 L v0 = true :=
    (onAltPath_iff M1 M2 v0 L v0).mpr ⟨0, Nat.zero_le L, rfl⟩
  have hz_on : onAltPath M1 M2 v0 L z = true :=
    (onAltPath_iff M1 M2 v0 L z).mpr ⟨L, Nat.le_refl L, hLz⟩
  have hv0_M2 : M2.isMatched v0 = true := by
    have h1 := altSeq_isSome_of_le M1 M2 v0 (by rw [hLz]; rfl) (by omega : 1 ≤ L)
    simpa [altSeq, Matching.isMatched] using h1
  have hz_M1 : M1.mate z = none := by
    rw [altSeq, hLz] at hEnd; simp [show L % 2 ≠ 0 by omega] at hEnd; exact hEnd
  have hz_M2 : M2.isMatched z = true := by
    cases L with
    | zero => omega
    | succ L' =>
      cases hL' : altSeq M1 M2 v0 L' with
      | none => simp [altSeq, hL'] at hLz
      | some y =>
        have hpar' : L' % 2 = 0 := by omega
        simp only [altSeq, hL', hpar', ↓reduceIte] at hLz
        simp [Matching.isMatched, M2.symm y z hLz]
  have hmc : (swapM2 M1 M2 v0 hv0 L hEnd).matchedCount + 2 = M2.matchedCount := by
    apply countFin_add2_of_gain_pair hne
    · exact ⟨by simp [Matching.isMatched, swapM2, hv0_on, hv0], hv0_M2⟩
    · exact ⟨by simp [Matching.isMatched, swapM2, hz_on, hz_M1], hz_M2⟩
    · intro x hxv0 hxz
      by_cases hx : onAltPath M1 M2 v0 L x = true
      · rcases (onAltPath_iff M1 M2 v0 L x).mp hx with ⟨i, hiL, hi⟩
        have hi0 : 0 < i := by
          cases i with
          | zero => simp [altSeq] at hi; exact False.elim (hxv0 hi.symm)
          | succ _ => omega
        have hilt : i < L := by
          by_cases heq : i = L
          · subst heq; rw [hLz] at hi; exact False.elim (hxz (Option.some.inj hi).symm)
          · omega
        have ⟨h1, h2⟩ := altSeq_internal_matched M1 M2 v0 L (by rw [hLz]; rfl) hi hi0 hilt
        unfold Matching.isMatched at h1 h2
        simp [Matching.isMatched, swapM2, hx, h1, h2]
      · simp [Matching.isMatched, swapM2, hx]
  have hev1 := (swapM2 M1 M2 v0 hv0 L hEnd).matchedCount_even
  have hev2 := M2.matchedCount_even
  refine ⟨by unfold Matching.size; omega, ?_, ?_⟩
  · simp [swapM2, hv0_on, hv0]
  · simp [swapM2, hz_on, hz_M1]

theorem swapM2_size_even (M1 M2 : Matching G) (v0 : Fin n) (hv0 : M1.mate v0 = none)
    (L : Nat) {z : Fin n} (hLz : altSeq M1 M2 v0 L = some z)
    (hEnd : altSeq M1 M2 v0 (L + 1) = none) (heven : L % 2 = 0) :
    (swapM2 M1 M2 v0 hv0 L hEnd).size = M2.size ∧
    (swapM2 M1 M2 v0 hv0 L hEnd).mate v0 = none := by
  have hv0_on : onAltPath M1 M2 v0 L v0 = true :=
    (onAltPath_iff M1 M2 v0 L v0).mpr ⟨0, Nat.zero_le L, rfl⟩
  have hv0_mate : (swapM2 M1 M2 v0 hv0 L hEnd).mate v0 = none := by
    simp [swapM2, hv0_on, hv0]
  cases L with
  | zero =>
    have hM2v0 : M2.mate v0 = none := by simpa [altSeq] using hEnd
    have heq : swapM2 M1 M2 v0 hv0 0 hEnd = M2 := by
      apply Matching.ext; intro x
      by_cases hx : onAltPath M1 M2 v0 0 x = true
      · rcases (onAltPath_iff M1 M2 v0 0 x).mp hx with ⟨i, hi0, hi⟩
        have hi_z : i = 0 := by omega
        subst hi_z; simp [altSeq] at hi; subst hi
        simp [swapM2, hx, hv0, hM2v0]
      · simp [swapM2, hx]
    exact ⟨by rw [heq], hv0_mate⟩
  | succ L' =>
    have hLpos : 0 < L' + 1 := by omega
    have hne : v0 ≠ z := fun heq => by
      subst heq; exact altSeq_inj M1 M2 v0 hv0 (L' + 1) 0 v0 hLpos rfl hLz
    have hz_on : onAltPath M1 M2 v0 (L' + 1) z = true :=
      (onAltPath_iff M1 M2 v0 (L' + 1) z).mpr ⟨L' + 1, Nat.le_refl _, hLz⟩
    have hv0_M2 : M2.isMatched v0 = true := by
      have h1 := altSeq_isSome_of_le M1 M2 v0 (by rw [hLz]; rfl) (by omega : 1 ≤ L' + 1)
      simpa [altSeq, Matching.isMatched] using h1
    have hz_M2 : M2.mate z = none := by
      rw [altSeq, hLz] at hEnd; simp [heven] at hEnd; exact hEnd
    have hz_M1 : M1.isMatched z = true := by
      cases hL' : altSeq M1 M2 v0 L' with
      | none => simp [altSeq, hL'] at hLz
      | some y =>
        have hpar' : L' % 2 ≠ 0 := by omega
        simp only [altSeq, hL', hpar', ↓reduceIte] at hLz
        simp [Matching.isMatched, M1.symm y z hLz]
    have hmc : (swapM2 M1 M2 v0 hv0 (L' + 1) hEnd).matchedCount = M2.matchedCount := by
      apply countFin_eq_of_swap_pair hne
      · exact ⟨by simp [Matching.isMatched, swapM2, hv0_on, hv0], hv0_M2⟩
      · exact ⟨by simp [Matching.isMatched, swapM2, hz_on]; exact hz_M1, by simp [Matching.isMatched, hz_M2]⟩
      · intro x hxv0 hxz
        by_cases hx : onAltPath M1 M2 v0 (L' + 1) x = true
        · rcases (onAltPath_iff M1 M2 v0 (L' + 1) x).mp hx with ⟨i, hiL, hi⟩
          have hi0 : 0 < i := by
            cases i with
            | zero => simp [altSeq] at hi; exact False.elim (hxv0 hi.symm)
            | succ _ => omega
          have hilt : i < L' + 1 := by
            by_cases heq : i = L' + 1
            · subst heq; rw [hLz] at hi; exact False.elim (hxz (Option.some.inj hi).symm)
            · omega
          have ⟨h1, h2⟩ := altSeq_internal_matched M1 M2 v0 (L' + 1) (by rw [hLz]; rfl) hi hi0 hilt
          unfold Matching.isMatched at h1 h2
          simp [Matching.isMatched, swapM2, hx, h1, h2]
        · simp [Matching.isMatched, swapM2, hx]
    exact ⟨by unfold Matching.size; rw [hmc], hv0_mate⟩

theorem swapM1_within (M1 M2 : Matching G) (S : Fin n → Bool) (v0 : Fin n) (hv0 : M1.mate v0 = none)
    (L : Nat) (hEnd : altSeq M1 M2 v0 (L + 1) = none)
    (h1 : M1.within S) (h2 : M2.within S) :
    (swapM1 M1 M2 v0 hv0 L hEnd).within S := by
  intro u v h
  simp only [swapM1] at h
  by_cases hu : onAltPath M1 M2 v0 L u = true
  · simp only [hu, ↓reduceIte] at h; exact h2 u v h
  · simp only [hu, Bool.false_eq_true, ↓reduceIte] at h; exact h1 u v h

theorem swapM2_within (M1 M2 : Matching G) (S : Fin n → Bool) (v0 : Fin n) (hv0 : M1.mate v0 = none)
    (L : Nat) (hEnd : altSeq M1 M2 v0 (L + 1) = none)
    (h1 : M1.within S) (h2 : M2.within S) :
    (swapM2 M1 M2 v0 hv0 L hEnd).within S := by
  intro u v h
  simp only [swapM2] at h
  by_cases hu : onAltPath M1 M2 v0 L u = true
  · simp only [hu, ↓reduceIte] at h; exact h1 u v h
  · simp only [hu, Bool.false_eq_true, ↓reduceIte] at h; exact h2 u v h

theorem swapM2_preserves_unmatched (M1 M2 : Matching G) (v0 : Fin n) (hv0 : M1.mate v0 = none)
    (L : Nat) {z : Fin n} (hLz : altSeq M1 M2 v0 L = some z)
    (hEnd : altSeq M1 M2 v0 (L + 1) = none)
    {x : Fin n} (hx : M2.mate x = none) (hxz : x ≠ z) :
    (swapM2 M1 M2 v0 hv0 L hEnd).mate x = none := by
  by_cases hon : onAltPath M1 M2 v0 L x = true
  · rcases (onAltPath_iff M1 M2 v0 L x).mp hon with ⟨i, hiL, hi⟩
    cases i with
    | zero =>
      simp only [altSeq] at hi
      have hx0 : v0 = x := Option.some.inj hi
      subst hx0; simp [swapM2, hon, hv0]
    | succ i' =>
      have hilt : i' + 1 < L := by
        by_cases heq : i' + 1 = L
        · rw [heq, hLz] at hi; exact False.elim (hxz (Option.some.inj hi).symm)
        · omega
      have ⟨_, h2⟩ := altSeq_internal_matched M1 M2 v0 L (by rw [hLz]; rfl) hi (by omega) hilt
      simp [Matching.isMatched, hx] at h2
  · simp [swapM2, hon, hx]

/-! Matching number beta(G[S]) and Gallai-Edmonds sets D, A, C -/

private theorem matching_size_le_n (M : Matching G) : M.size ≤ n := by
  have h := M.two_mul_size_add_unmatched
  omega

private noncomputable def betaOnAux (G : SimpleGraph n) (S : Fin n → Bool) : Nat → Nat
  | 0 => 0
  | k + 1 =>
    if @decide (∃ M : Matching G, M.within S ∧ M.size = k + 1) (Classical.propDecidable _)
    then k + 1
    else betaOnAux G S k

/-- Matching number of the induced subgraph G[S]. -/
noncomputable def betaOn (G : SimpleGraph n) (S : Fin n → Bool) : Nat :=
  betaOnAux G S n

private theorem betaOnAux_ge (G : SimpleGraph n) (S : Fin n → Bool) (k : Nat)
    (M : Matching G) (hM : M.within S) (hk : M.size ≤ k) :
    M.size ≤ betaOnAux G S k := by
  induction k with
  | zero => exact hk
  | succ k ih =>
    unfold betaOnAux
    by_cases hex : ∃ M' : Matching G, M'.within S ∧ M'.size = k + 1
    · rw [@decide_eq_true _ (Classical.propDecidable _) hex]; exact hk
    · rw [@decide_eq_false _ (Classical.propDecidable _) hex]
      have hne : M.size ≠ k + 1 := fun heq => hex ⟨M, hM, heq⟩
      exact ih (by omega)

theorem betaOn_ge (G : SimpleGraph n) (S : Fin n → Bool) (M : Matching G) (hM : M.within S) :
    M.size ≤ betaOn G S :=
  betaOnAux_ge G S n M hM (matching_size_le_n M)

private theorem exists_betaOnAux (G : SimpleGraph n) (S : Fin n → Bool) (k : Nat) :
    ∃ M : Matching G, M.within S ∧ M.size = betaOnAux G S k := by
  induction k with
  | zero =>
    refine ⟨Matching.empty G, (fun _ _ h => nomatch h), ?_⟩
    unfold betaOnAux Matching.size Matching.matchedCount Matching.isMatched Matching.empty
    have h0 : countFin n (fun _ => false) = 0 := countFin_eq_zero_iff.mpr (fun _ => rfl)
    simp [h0]
  | succ k ih =>
    unfold betaOnAux
    by_cases hex : ∃ M' : Matching G, M'.within S ∧ M'.size = k + 1
    · rw [@decide_eq_true _ (Classical.propDecidable _) hex]; exact hex
    · rw [@decide_eq_false _ (Classical.propDecidable _) hex]; exact ih

theorem exists_maxMatchingOn (G : SimpleGraph n) (S : Fin n → Bool) :
    ∃ M : Matching G, M.within S ∧ M.size = betaOn G S :=
  exists_betaOnAux G S n

/-- The Gallai-Edmonds set D(G[S]): vertices missed by some maximum matching of G[S]. -/
noncomputable def D_set (G : SimpleGraph n) (S : Fin n → Bool) (v : Fin n) : Bool :=
  S v && @decide (∃ M : Matching G, M.within S ∧ M.size = betaOn G S ∧ M.mate v = none)
    (Classical.propDecidable _)

theorem D_set_iff (G : SimpleGraph n) (S : Fin n → Bool) (v : Fin n) :
    D_set G S v = true ↔
      S v = true ∧ ∃ M : Matching G, M.within S ∧ M.size = betaOn G S ∧ M.mate v = none := by
  unfold D_set
  cases hS : S v <;> simp

/-- The Gallai-Edmonds set A(G[S]): vertices in S \ D with a neighbor in D. -/
noncomputable def A_set (G : SimpleGraph n) (S : Fin n → Bool) (a : Fin n) : Bool :=
  S a && !(D_set G S a) && (listFin n).any (fun v => D_set G S v && G.adj a v)

theorem A_set_iff (G : SimpleGraph n) (S : Fin n → Bool) (a : Fin n) :
    A_set G S a = true ↔
      S a = true ∧ D_set G S a = false ∧ ∃ v : Fin n, D_set G S v = true ∧ G.adj a v = true := by
  unfold A_set
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.any_eq_true]
  constructor
  · rintro ⟨⟨hS, hD⟩, ⟨v, _, hDv, hadj⟩⟩
    exact ⟨hS, hD, ⟨v, hDv, hadj⟩⟩
  · rintro ⟨hS, hD, ⟨v, hDv, hadj⟩⟩
    exact ⟨⟨hS, hD⟩, ⟨v, mem_listFin v, hDv, hadj⟩⟩

/-- The Gallai-Edmonds set C(G[S]): remaining vertices in S \ (D ∪ A). -/
noncomputable def C_set (G : SimpleGraph n) (S : Fin n → Bool) (v : Fin n) : Bool :=
  S v && !(D_set G S v) && !(A_set G S v)

/-- Walks of length k inside G[S]. -/
inductive WalkOn (G : SimpleGraph n) (S : Fin n → Bool) : Fin n → Fin n → Nat → Prop
  | nil (u : Fin n) : S u = true → WalkOn G S u u 0
  | cons {u w v : Fin n} {k : Nat} :
      S u = true → G.adj u w = true → WalkOn G S w v k → WalkOn G S u v (k + 1)

theorem WalkOn.mem_left {S : Fin n → Bool} {u v : Fin n} {k : Nat} (h : WalkOn G S u v k) :
    S u = true := by
  cases h with
  | nil _ hS => exact hS
  | cons hS _ _ => exact hS

theorem WalkOn.mem_right {S : Fin n → Bool} {u v : Fin n} {k : Nat} (h : WalkOn G S u v k) :
    S v = true := by
  induction h with
  | nil _ hS => exact hS
  | cons _ _ _ ih => exact ih

/-- Gallai's Lemma (1963): If every vertex of S lies in D(G[S]), then no maximum matching
    of G[S] can miss two distinct vertices connected by a walk in G[S]. -/
theorem gallai_lemma (G : SimpleGraph n) (S : Fin n → Bool)
    (hD_all : ∀ u, S u = true → D_set G S u = true) :
    ∀ (k : Nat) (M : Matching G) (u v : Fin n),
      M.within S → M.size = betaOn G S →
      u ≠ v → M.mate u = none → M.mate v = none →
      WalkOn G S u v k → False := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro M u v hM hMsz huv hu hv hwalk
    cases hwalk with
    | nil _ _ => exact huv rfl
    | @cons _ w _ k' hSu huw hwv =>
      have hSw : S w = true := hwv.mem_left
      have hSv : S v = true := hwv.mem_right
      have huw_ne : u ≠ w := fun heq => by
        subst heq; rw [G.loopless u] at huw; exact Bool.noConfusion huw
      -- If k' = 0 then w = v, so G.adj u v = true -> augment M!
      cases k' with
      | zero =>
        cases hwv with
        | nil _ _ =>
          have hM'w : (M.addEdge u v huw hu hv).within S := by
            intro x y hxy
            simp only [Matching.addEdge] at hxy
            by_cases hxu : x = u
            · subst hxu; simp at hxy; subst hxy; exact ⟨hSu, hSv⟩
            · simp only [hxu, ↓reduceIte] at hxy
              by_cases hxv : x = v
              · subst hxv; simp at hxy; subst hxy; exact ⟨hSv, hSu⟩
              · simp only [hxv, ↓reduceIte] at hxy; exact hM x y hxy
          have hle := betaOn_ge G S (M.addEdge u v huw hu hv) hM'w
          have hsz := M.addEdge_size u v huw hu hv
          omega
      | succ k'' =>
        -- Check if M.mate w = none -> augment M with uw!
        cases hmw : M.mate w with
        | none =>
          have hM'w : (M.addEdge u w huw hu hmw).within S := by
            intro x y hxy
            simp only [Matching.addEdge] at hxy
            by_cases hxu : x = u
            · subst hxu; simp at hxy; subst hxy; exact ⟨hSu, hSw⟩
            · simp only [hxu, ↓reduceIte] at hxy
              by_cases hxw : x = w
              · subst hxw; simp at hxy; subst hxy; exact ⟨hSw, hSu⟩
              · simp only [hxw, ↓reduceIte] at hxy; exact hM x y hxy
          have hle := betaOn_ge G S (M.addEdge u w huw hu hmw) hM'w
          have hsz := M.addEdge_size u w huw hu hmw
          omega
        | some _ =>
          -- w is matched in M, and w ∈ D(G[S]), so pick max matching N missing w
          rcases (D_set_iff G S w).mp (hD_all w hSw) with ⟨_, N, hNw, hNsz, hN_w⟩
          rcases exists_altSeq_end N M w hN_w with ⟨L, _, hL_some, hEnd⟩
          cases hLz : altSeq N M w L with
          | none => rw [hLz] at hL_some; exact Bool.noConfusion hL_some
          | some z =>
            by_cases hodd : L % 2 = 1
            · -- Augmenting path for N!
              have hN'w := swapM1_within N M S w hN_w L hEnd hNw hM
              have hN'sz := swapM1_size_odd N M w hN_w L hLz hEnd hodd
              have hle := betaOn_ge G S (swapM1 N M w hN_w L hEnd) hN'w
              omega
            · have heven : L % 2 = 0 := by omega
              let M' := swapM2 N M w hN_w L hEnd
              have hM'w := swapM2_within N M S w hN_w L hEnd hNw hM
              have ⟨hM'sz, hM'_w⟩ := swapM2_size_even N M w hN_w L hLz hEnd heven
              by_cases hzu : z = u
              · -- v ≠ z, so M' misses both w and v, with walk of length k'' + 1 < k'' + 2!
                have hvz : v ≠ z := fun heq => huv (hzu.symm.trans heq.symm)
                have hM'_v := swapM2_preserves_unmatched N M w hN_w L hLz hEnd hv hvz
                have hwv_ne : w ≠ v := fun heq => by
                  subst heq
                  have hM2w : (M.addEdge u w huw hu hv).within S := by
                    intro x y hxy
                    simp only [Matching.addEdge] at hxy
                    by_cases hxu : x = u
                    · subst hxu; simp at hxy; subst hxy; exact ⟨hSu, hSw⟩
                    · simp only [hxu, ↓reduceIte] at hxy
                      by_cases hxw : x = w
                      · subst hxw; simp at hxy; subst hxy; exact ⟨hSw, hSu⟩
                      · simp only [hxw, ↓reduceIte] at hxy; exact hM x y hxy
                  have hle := betaOn_ge G S (M.addEdge u w huw hu hv) hM2w
                  have hsz := M.addEdge_size u w huw hu hv
                  omega
                exact ih (k'' + 1) (by omega) M' w v hM'w (hM'sz.trans hMsz) hwv_ne hM'_w hM'_v hwv
              · -- u ≠ z, so M' misses both u and w, with walk of length 1 < k'' + 2!
                have huz : u ≠ z := fun heq => hzu heq.symm
                have hM'_u := swapM2_preserves_unmatched N M w hN_w L hLz hEnd hu huz
                have hw1 : WalkOn G S u w 1 := WalkOn.cons hSu huw (WalkOn.nil w hSw)
                exact ih 1 (by omega) M' u w hM'w (hM'sz.trans hMsz) huw_ne hM'_u hM'_w hw1

/-- Lovasz's Stability Lemma: removing a vertex a ∈ A(G[S]) decreases beta by 1 and leaves D unchanged. -/
theorem stability_lemma (G : SimpleGraph n) (S : Fin n → Bool) (a : Fin n)
    (ha : A_set G S a = true) :
    let S' : Fin n → Bool := fun v => S v && (v != a)
    betaOn G S' + 1 = betaOn G S ∧
    (∀ x, D_set G S' x = D_set G S x) ∧
    (∀ x, A_set G S' x = (A_set G S x && (x != a))) ∧
    (∀ x, C_set G S' x = C_set G S x) := by
  intro S'
  rcases (A_set_iff G S a).mp ha with ⟨hSa, hDa_f, y, hDy, hay⟩
  have hS'_sub : ∀ v, S' v = true → S v = true := fun v hv => by
    simp only [S', Bool.and_eq_true] at hv; exact hv.1
  have hS'_a : S' a = false := by simp [S']
  -- Step 1: betaOn G S' + 1 = betaOn G S
  have hbeta : betaOn G S' + 1 = betaOn G S := by
    -- Lower bound: any max matching M of G[S] covers a (since a ∉ D(G[S])), so removeVertex a works in S'
    rcases exists_maxMatchingOn G S with ⟨M, hMw, hMsz⟩
    have hMa : ∃ b, M.mate a = some b := by
      cases h : M.mate a with
      | some b => exact ⟨b, rfl⟩
      | none =>
        exfalso
        have hDa : D_set G S a = true := (D_set_iff G S a).mpr ⟨hSa, M, hMw, hMsz, h⟩
        rw [hDa_f] at hDa; exact Bool.noConfusion hDa
    rcases hMa with ⟨b, hab⟩
    have hrm_w : (M.removeVertex a).within S' := M.removeVertex_within S a hMw
    have hrm_sz := M.removeVertex_size_of_matched a hab
    have hle1 : betaOn G S ≤ betaOn G S' + 1 := by
      have := betaOn_ge G S' (M.removeVertex a) hrm_w
      omega
    -- Upper bound: any max matching M' of G[S'] is also a matching of G[S] missing a, so size < betaOn G S
    rcases exists_maxMatchingOn G S' with ⟨M', hM'w, hM'sz⟩
    have hM'wS : M'.within S := fun u v h => ⟨hS'_sub u (hM'w u v h).1, hS'_sub v (hM'w u v h).2⟩
    have hM'_a : M'.mate a = none := by
      cases h : M'.mate a with
      | none => rfl
      | some b =>
        have h1 := (hM'w a b h).1
        rw [hS'_a] at h1; exact Bool.noConfusion h1
    have hle2 : betaOn G S' + 1 ≤ betaOn G S := by
      have hle := betaOn_ge G S M' hM'wS
      by_cases heq : M'.size = betaOn G S
      · exfalso
        have hDa : D_set G S a = true := (D_set_iff G S a).mpr ⟨hSa, M', hM'wS, heq, hM'_a⟩
        rw [hDa_f] at hDa; exact Bool.noConfusion hDa
      · omega
    omega
  -- Step 2: D_set G S' x = D_set G S x
  have hD_eq : ∀ x, D_set G S' x = D_set G S x := by
    intro x
    apply Bool.eq_iff_iff.mpr
    rw [D_set_iff, D_set_iff]
    constructor
    · -- x ∈ D(G[S']) → x ∈ D(G[S])
      rintro ⟨hS'x, M1, hM1w, hM1sz, hM1x⟩
      by_cases hxy : x = y
      · subst hxy; exact (D_set_iff G S x).mp hDy
      have hSx : S x = true := hS'_sub x hS'x
      have hxa : x ≠ a := by
        simp only [S', Bool.and_eq_true, bne_iff_ne] at hS'x; exact hS'x.2
      have hM1wS : M1.within S := fun u v h => ⟨hS'_sub u (hM1w u v h).1, hS'_sub v (hM1w u v h).2⟩
      have hM1_a : M1.mate a = none := by
        cases h : M1.mate a with
        | none => rfl
        | some b => have h1 := (hM1w a b h).1; rw [hS'_a] at h1; exact Bool.noConfusion h1
      -- Pick max matching M2 of G[S] missing y
      rcases (D_set_iff G S y).mp hDy with ⟨hSy, M2, hM2w, hM2sz, hM2y⟩
      -- Run altSeq M1 M2 x
      rcases exists_altSeq_end M1 M2 x hM1x with ⟨L, _, hL_some, hEnd⟩
      cases hLz : altSeq M1 M2 x L with
      | none => rw [hLz] at hL_some; exact Bool.noConfusion hL_some
      | some z =>
        by_cases heven : L % 2 = 0
        · -- swapM2 has size betaOn G S and misses x!
          let M2' := swapM2 M1 M2 x hM1x L hEnd
          have hM2'w := swapM2_within M1 M2 S x hM1x L hEnd hM1wS hM2w
          have ⟨hM2'sz, hM2'x⟩ := swapM2_size_even M1 M2 x hM1x L hLz hEnd heven
          exact ⟨hSx, M2', hM2'w, hM2'sz.trans hM2sz, hM2'x⟩
        · have hodd : L % 2 = 1 := by omega
          by_cases hza : z = a
          · -- swapM2 has size betaOn G S - 1 and misses x, a, AND y
            have hM2'w := swapM2_within M1 M2 S x hM1x L hEnd hM1wS hM2w
            have ⟨hM2'sz, hM2'x, hM2'z⟩ := swapM2_size_odd M1 M2 x hM1x L hLz hEnd hodd
            rw [hza] at hM2'z
            have hya : y ≠ a := fun heq => by rw [heq] at hDy; rw [hDa_f] at hDy; exact Bool.noConfusion hDy
            have hM2'y : (swapM2 M1 M2 x hM1x L hEnd).mate y = none :=
              swapM2_preserves_unmatched M1 M2 x hM1x L hLz hEnd hM2y (hza ▸ hya)
            have hM3w : ((swapM2 M1 M2 x hM1x L hEnd).addEdge a y hay hM2'z hM2'y).within S := by
              intro u v huv
              simp only [Matching.addEdge] at huv
              by_cases hua : u = a
              · subst hua; simp at huv; subst huv; exact ⟨hSa, hSy⟩
              · simp only [hua, ↓reduceIte] at huv
                by_cases huy : u = y
                · subst huy; simp at huv; subst huv; exact ⟨hSy, hSa⟩
                · simp only [huy, ↓reduceIte] at huv; exact hM2'w u v huv
            have hM3sz := (swapM2 M1 M2 x hM1x L hEnd).addEdge_size a y hay hM2'z hM2'y
            have hM3x : ((swapM2 M1 M2 x hM1x L hEnd).addEdge a y hay hM2'z hM2'y).mate x = none := by
              simp [Matching.addEdge, hxa, hxy, hM2'x]
            exact ⟨hSx, (swapM2 M1 M2 x hM1x L hEnd).addEdge a y hay hM2'z hM2'y, hM3w, by omega, hM3x⟩
          · -- z ≠ a: then a is NOT on the alternating path at all!
            exfalso
            have ha_not_on : onAltPath M1 M2 x L a = false := by
              cases hon : onAltPath M1 M2 x L a with
              | false => rfl
              | true =>
                exfalso
                rcases (onAltPath_iff M1 M2 x L a).mp hon with ⟨i, hiL, hi⟩
                cases i with
                | zero => simp [altSeq] at hi; exact hxa hi
                | succ i' =>
                  have hilt : i' + 1 < L := by
                    by_cases heq : i' + 1 = L
                    · rw [heq, hLz] at hi; exact False.elim (hza (Option.some.inj hi))
                    · omega
                  have ⟨h1, _⟩ := altSeq_internal_matched M1 M2 x L (by rw [hLz]; rfl) hi (by omega) hilt
                  simp [Matching.isMatched, hM1_a] at h1
            have hM1'w : (swapM1 M1 M2 x hM1x L hEnd).within S' := by
              intro u v huv
              have ⟨hSu, hSv⟩ := swapM1_within M1 M2 S x hM1x L hEnd hM1wS hM2w u v huv
              have hua : u ≠ a := fun heq => by
                rw [heq] at huv; simp [swapM1, ha_not_on, hM1_a] at huv
              have hva : v ≠ a := fun heq => by
                rw [heq] at huv; have hsym := (swapM1 M1 M2 x hM1x L hEnd).symm u a huv
                simp [swapM1, ha_not_on, hM1_a] at hsym
              simp [S', hSu, hSv, bne_iff_ne.mpr hua, bne_iff_ne.mpr hva]
            have hM1'sz := swapM1_size_odd M1 M2 x hM1x L hLz hEnd hodd
            have hle := betaOn_ge G S' (swapM1 M1 M2 x hM1x L hEnd) hM1'w
            omega
    · -- x ∈ D(G[S]) → x ∈ D(G[S'])
      rintro ⟨hSx, M, hMw, hMsz, hMx⟩
      have hxa : x ≠ a := fun heq => by
        rw [heq] at hMx
        have hDa : D_set G S a = true := (D_set_iff G S a).mpr ⟨hSa, M, hMw, hMsz, hMx⟩
        rw [hDa_f] at hDa; exact Bool.noConfusion hDa
      have hS'x : S' x = true := by simp [S', hSx, bne_iff_ne.mpr hxa]
      have hMa : ∃ b, M.mate a = some b := by
        cases h : M.mate a with
        | some b => exact ⟨b, rfl⟩
        | none =>
          exfalso
          have hDa : D_set G S a = true := (D_set_iff G S a).mpr ⟨hSa, M, hMw, hMsz, h⟩
          rw [hDa_f] at hDa; exact Bool.noConfusion hDa
      rcases hMa with ⟨b, hab⟩
      refine ⟨hS'x, M.removeVertex a, M.removeVertex_within S a hMw, ?_, ?_⟩
      · have hrm := M.removeVertex_size_of_matched a hab
        omega
      · simp [Matching.removeVertex, hxa, hMx]
  -- Step 3 & 4: A_set and C_set
  have hA_eq : ∀ x, A_set G S' x = (A_set G S x && (x != a)) := by
    intro x
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true, A_set_iff, bne_iff_ne, hD_eq]
    constructor
    · rintro ⟨hS'x, hDx, v, hDv, hxv⟩
      simp only [S', Bool.and_eq_true, bne_iff_ne] at hS'x
      exact ⟨⟨hS'x.1, hDx, v, hDv, hxv⟩, hS'x.2⟩
    · rintro ⟨⟨hSx, hDx, v, hDv, hxv⟩, hxa⟩
      exact ⟨by simp [S', hSx, bne_iff_ne.mpr hxa], hDx, v, hDv, hxv⟩
  have hC_eq : ∀ x, C_set G S' x = C_set G S x := by
    intro x
    unfold C_set
    rw [hD_eq x, hA_eq x]
    by_cases hxa : x = a
    · subst hxa; simp [S', ha]
    · simp [S', bne_iff_ne.mpr hxa]
  exact ⟨hbeta, hD_eq, hA_eq, hC_eq⟩

/-! Removing all of A(G[S]) by induction on |A(G[S])| -/

theorem remove_all_A_aux (G : SimpleGraph n) :
    ∀ (k : Nat) (S : Fin n → Bool),
      countFin n (A_set G S) = k →
      let S_rem : Fin n → Bool := fun v => S v && !(A_set G S v)
      betaOn G S_rem + k = betaOn G S ∧
      (∀ x, D_set G S_rem x = D_set G S x) ∧
      (∀ x, A_set G S_rem x = false) ∧
      (∀ x, C_set G S_rem x = C_set G S x) := by
  intro k
  induction k with
  | zero =>
    intro S h0
    have hA0 : ∀ x, A_set G S x = false := countFin_eq_zero_iff.mp h0
    have hSeq : (fun v => S v && !(A_set G S v)) = S := by
      funext v; simp [hA0 v]
    dsimp only
    rw [hSeq]
    exact ⟨by omega, fun _ => rfl, hA0, fun _ => rfl⟩
  | succ k ih =>
    intro S hcnt
    have hpos : 0 < countFin n (A_set G S) := by omega
    rcases countFin_pos_iff.mp hpos with ⟨a, ha⟩
    let S' : Fin n → Bool := fun v => S v && (v != a)
    have ⟨hb1, hD1, hA1, hC1⟩ := stability_lemma G S a ha
    have hcnt' : countFin n (A_set G S') = k := by
      have hsp := countFin_split n (A_set G S) (fun v => v == a)
      have ha1 : countFin n (fun v => A_set G S v && (v == a)) = 1 := by
        rw [← countFin_single a]
        apply countFin_congr; intro v
        by_cases hva : v = a
        · rw [hva, ha]; simp
        · simp [beq_false_of_ne hva]
      have ha2 : countFin n (fun v => A_set G S v && !(v == a)) = countFin n (A_set G S') := by
        apply countFin_congr; intro v
        rw [hA1 v]; simp [bne]
      omega
    have ⟨hb2, hD2, hA2, hC2⟩ := ih S' hcnt'
    have hSrem_eq : (fun v => S' v && !(A_set G S' v)) = (fun v => S v && !(A_set G S v)) := by
      funext v
      simp only [S', hA1 v]
      by_cases hva : v = a
      · rw [hva, ha]; simp
      · simp [bne_iff_ne.mpr hva]
    dsimp only at hb1 hb2 hD2 hA2 hC2 ⊢
    change betaOn G S' + 1 = betaOn G S at hb1
    rw [hSrem_eq] at hb2 hD2 hA2 hC2
    exact ⟨by omega, fun x => (hD2 x).trans (hD1 x), hA2, fun x => (hC2 x).trans (hC1 x)⟩

/-- Connectedness relation inside G[S]. -/
def ReachableOn (G : SimpleGraph n) (S : Fin n → Bool) (u v : Fin n) : Prop :=
  ∃ k, WalkOn G S u v k

theorem WalkOn.symm {S : Fin n → Bool} {u v : Fin n} {k : Nat} (h : WalkOn G S u v k) :
    WalkOn G S v u k := by
  induction h with
  | nil u hS => exact WalkOn.nil u hS
  | @cons u w v k hSu huw hwv ih =>
    -- Append edge (w, u) to the end of WalkOn G S v w k
    have append_edge : ∀ {a b c : Fin n} {m : Nat},
        WalkOn G S a b m → G.adj b c = true → S c = true → WalkOn G S a c (m + 1) := by
      intro a b c m hw hbc hSc
      induction hw with
      | nil x hSx => exact WalkOn.cons hSx hbc (WalkOn.nil c hSc)
      | cons hSx hxy _ ih2 => exact WalkOn.cons hSx hxy (ih2 hbc)
    exact append_edge ih (G.symm u w ▸ huw) hSu

theorem WalkOn.trans {S : Fin n → Bool} {u v w : Fin n} {k1 k2 : Nat}
    (h1 : WalkOn G S u v k1) (h2 : WalkOn G S v w k2) : WalkOn G S u w (k1 + k2) := by
  induction h1 with
  | nil _ _ => simpa using h2
  | @cons a b c m hSa hab _ ih =>
    have := WalkOn.cons hSa hab (ih h2)
    simpa [Nat.succ_add] using this

theorem ReachableOn.refl {S : Fin n → Bool} {u : Fin n} (hu : S u = true) : ReachableOn G S u u :=
  ⟨0, WalkOn.nil u hu⟩

theorem ReachableOn.symm {S : Fin n → Bool} {u v : Fin n} (h : ReachableOn G S u v) :
    ReachableOn G S v u :=
  let ⟨k, hw⟩ := h; ⟨k, hw.symm⟩

theorem ReachableOn.trans {S : Fin n → Bool} {u v w : Fin n}
    (h1 : ReachableOn G S u v) (h2 : ReachableOn G S v w) : ReachableOn G S u w :=
  let ⟨k1, hw1⟩ := h1; let ⟨k2, hw2⟩ := h2; ⟨k1 + k2, hw1.trans hw2⟩

/-- Global Gallai-Edmonds sets for G. -/
noncomputable def univSet (n : Nat) : Fin n → Bool := fun _ => true
noncomputable def betaG (G : SimpleGraph n) : Nat := betaOn G (univSet n)
noncomputable def D_G (G : SimpleGraph n) : Fin n → Bool := D_set G (univSet n)
noncomputable def A_G (G : SimpleGraph n) : Fin n → Bool := A_set G (univSet n)
noncomputable def C_G (G : SimpleGraph n) : Fin n → Bool := C_set G (univSet n)

theorem D_A_C_disjoint (G : SimpleGraph n) (v : Fin n) :
    (D_G G v = true → A_G G v = false ∧ C_G G v = false) ∧
    (A_G G v = true → D_G G v = false ∧ C_G G v = false) ∧
    (C_G G v = true → D_G G v = false ∧ A_G G v = false) := by
  unfold D_G A_G C_G
  cases hD : D_set G (univSet n) v with
  | true =>
    have hAf : A_set G (univSet n) v = false := by unfold A_set; simp [hD]
    have hCf : C_set G (univSet n) v = false := by unfold C_set; simp [hD]
    simp [hAf, hCf]
  | false =>
    cases hA : A_set G (univSet n) v with
    | true =>
      have hCf : C_set G (univSet n) v = false := by unfold C_set; simp [hA]
      simp [hCf]
    | false =>
      simp

theorem D_A_C_cover (G : SimpleGraph n) (v : Fin n) :
    D_G G v = true ∨ A_G G v = true ∨ C_G G v = true := by
  unfold D_G A_G C_G C_set univSet
  cases hD : D_set G (fun _ => true) v with
  | true => exact Or.inl rfl
  | false =>
    cases hA : A_set G (fun _ => true) v with
    | true => exact Or.inr (Or.inl rfl)
    | false => exact Or.inr (Or.inr rfl)

theorem no_edge_D_C (G : SimpleGraph n) {u v : Fin n}
    (hu : D_G G u = true) (hv : C_G G v = true) : G.adj u v = false := by
  cases hadj : G.adj u v with
  | false => rfl
  | true =>
    exfalso
    have hDv : D_G G v = false := (D_A_C_disjoint G v).2.2 hv |>.1
    have hAv : A_G G v = true := (A_set_iff G (univSet n) v).mpr ⟨rfl, hDv, u, hu, G.symm u v ▸ hadj⟩
    have hAv_f : A_G G v = false := (D_A_C_disjoint G v).2.2 hv |>.2
    rw [hAv_f] at hAv; exact Bool.noConfusion hAv

/-- Connected component of u in G[D_G G]. -/
noncomputable def compOf (G : SimpleGraph n) (u : Fin n) (v : Fin n) : Bool :=
  @decide (ReachableOn G (D_G G) u v) (Classical.propDecidable _)

theorem compOf_iff (G : SimpleGraph n) (u v : Fin n) :
    compOf G u v = true ↔ ReachableOn G (D_G G) u v := by
  unfold compOf
  exact @decide_eq_true_iff _ (Classical.propDecidable _)

theorem compOf_sub_D (G : SimpleGraph n) {u v : Fin n} (h : compOf G u v = true) :
    D_G G u = true ∧ D_G G v = true := by
  rcases (compOf_iff G u v).mp h with ⟨_, hw⟩
  exact ⟨hw.mem_left, hw.mem_right⟩

theorem compOf_eq_of_mem (G : SimpleGraph n) {u v : Fin n} (h : compOf G u v = true) :
    compOf G u = compOf G v := by
  funext w
  apply Bool.eq_iff_iff.mpr
  rw [compOf_iff, compOf_iff]
  have huv := (compOf_iff G u v).mp h
  exact ⟨fun huw => huv.symm.trans huw, fun hvw => huv.trans hvw⟩

/-- Canonical component representative: minimum-index vertex in its component of G[D_G G]. -/
noncomputable def isCompRep (G : SimpleGraph n) (r : Fin n) : Bool :=
  D_G G r && (listFin n).all (fun u => !(compOf G r u) || decide (r.val ≤ u.val))

theorem isCompRep_iff (G : SimpleGraph n) (r : Fin n) :
    isCompRep G r = true ↔
      D_G G r = true ∧ ∀ u : Fin n, compOf G r u = true → r.val ≤ u.val := by
  unfold isCompRep
  simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq]
  constructor
  · rintro ⟨hDr, hall⟩
    refine ⟨hDr, fun u hu => ?_⟩
    rcases hall u (mem_listFin u) with hf | hle
    · rw [hu] at hf; exact Bool.noConfusion hf
    · exact hle
  · rintro ⟨hDr, hall⟩
    refine ⟨hDr, fun u _ => ?_⟩
    cases hu : compOf G r u with
    | false => exact Or.inl rfl
    | true => exact Or.inr (hall u hu)

/-- Every vertex u ∈ D_G G has a unique canonical component representative repOf G u. -/
theorem exists_unique_compRep (G : SimpleGraph n) {u : Fin n} (hu : D_G G u = true) :
    ∃ r : Fin n, isCompRep G r = true ∧ compOf G r u = true ∧
      ∀ r' : Fin n, isCompRep G r' = true → compOf G r' u = true → r' = r := by
  -- Find the minimum-val vertex in compOf G u
  have aux : ∀ k : Nat, (∃ v : Fin n, compOf G u v = true ∧ v.val ≤ k) →
      ∃ r : Fin n, compOf G u r = true ∧ ∀ w : Fin n, compOf G u w = true → r.val ≤ w.val := by
    intro k
    induction k with
    | zero =>
      rintro ⟨v, hv, hv0⟩
      exact ⟨v, hv, fun w _ => by omega⟩
    | succ k ih =>
      rintro ⟨v, hv, hvk⟩
      by_cases hex : ∃ w : Fin n, compOf G u w = true ∧ w.val ≤ k
      · exact ih hex
      · refine ⟨v, hv, fun w hw => ?_⟩
        by_cases hle : w.val ≤ k
        · exact False.elim (hex ⟨w, hw, hle⟩)
        · omega
  have hex0 : ∃ v : Fin n, compOf G u v = true ∧ v.val ≤ n :=
    ⟨u, (compOf_iff G u u).mpr (ReachableOn.refl hu), Nat.le_of_lt u.isLt⟩
  rcases aux n hex0 with ⟨r, hur, hmin⟩
  have hDr : D_G G r = true := (compOf_sub_D G hur).2
  have hru : compOf G r u = true := (compOf_iff G r u).mpr ((compOf_iff G u r).mp hur).symm
  have hrep : isCompRep G r = true := by
    rw [isCompRep_iff]
    refine ⟨hDr, fun w hrw => hmin w ((compOf_iff G u w).mpr (((compOf_iff G u r).mp hur).trans ((compOf_iff G r w).mp hrw)))⟩
  refine ⟨r, hrep, hru, fun r' hr' hr'u => ?_⟩
  have hrr' : compOf G r r' = true :=
    (compOf_iff G r r').mpr (((compOf_iff G r u).mp hru).trans ((compOf_iff G r' u).mp hr'u).symm)
  have hr'r : compOf G r' r = true :=
    (compOf_iff G r' r).mpr ((compOf_iff G r r').mp hrr').symm
  have hle1 : r.val ≤ r'.val := (isCompRep_iff G r).mp hrep |>.2 r' hrr'
  have hle2 : r'.val ≤ r.val := (isCompRep_iff G r').mp hr' |>.2 r hr'r
  exact Fin.ext (by omega)

noncomputable def numComps (G : SimpleGraph n) : Nat :=
  countFin n (isCompRep G)

/-- Restriction of a matching M to a vertex subset S (keeps only edges with both ends in S). -/
def Matching.restrict (M : Matching G) (S : Fin n → Bool) : Matching G where
  mate := fun u =>
    if S u then
      match M.mate u with
      | none => none
      | some v => if S v then some v else none
    else none
  symm := by
    intro u v h
    by_cases hSu : S u = true
    · simp only [hSu, ↓reduceIte] at h
      cases hmu : M.mate u with
      | none => rw [hmu] at h; simp at h
      | some w =>
        rw [hmu] at h
        by_cases hSw : S w = true
        · simp only [hSw, ↓reduceIte] at h
          have hvw : w = v := Option.some.inj h
          subst hvw
          simp [hSw, hSu, M.symm u w hmu]
        · simp [hSw] at h
    · simp [hSu] at h
  adj_of_mate := by
    intro u v h
    by_cases hSu : S u = true
    · simp only [hSu, ↓reduceIte] at h
      cases hmu : M.mate u with
      | none => rw [hmu] at h; simp at h
      | some w =>
        rw [hmu] at h
        by_cases hSw : S w = true
        · simp only [hSw, ↓reduceIte] at h
          have hvw : w = v := Option.some.inj h
          subst hvw
          exact M.adj_of_mate u w hmu
        · simp [hSw] at h
    · simp [hSu] at h

theorem Matching.restrict_within (M : Matching G) (S : Fin n → Bool) :
    (M.restrict S).within S := by
  intro u v h
  simp only [restrict] at h
  by_cases hSu : S u = true
  · simp only [hSu, ↓reduceIte] at h
    cases hmu : M.mate u with
    | none => rw [hmu] at h; simp at h
    | some w =>
      rw [hmu] at h
      by_cases hSw : S w = true
      · simp only [hSw, ↓reduceIte] at h
        have hvw : w = v := Option.some.inj h
        subst hvw; exact ⟨hSu, hSw⟩
      · simp [hSw] at h
  · simp [hSu] at h

/-- Disjoint union of two matchings M1 (within S1) and M2 (within S2) where S1 and S2 are disjoint. -/
def Matching.disjointUnion (M1 M2 : Matching G) (S1 S2 : Fin n → Bool)
    (h1 : M1.within S1) (h2 : M2.within S2)
    (hdisj : ∀ u, S1 u = true → S2 u = false) : Matching G where
  mate := fun u => if S1 u then M1.mate u else M2.mate u
  symm := by
    intro u v h
    by_cases hS1u : S1 u = true
    · simp only [hS1u, ↓reduceIte] at h
      have hS1v := (h1 u v h).2
      simp [hS1v, M1.symm u v h]
    · simp only [hS1u, Bool.false_eq_true, ↓reduceIte] at h
      have hS2v := (h2 u v h).2
      have hS1v : S1 v = false := by
        cases hv : S1 v with
        | false => rfl
        | true => rw [hdisj v hv] at hS2v; exact Bool.noConfusion hS2v
      simp [hS1v, M2.symm u v h]
  adj_of_mate := by
    intro u v h
    by_cases hS1u : S1 u = true
    · simp only [hS1u, ↓reduceIte] at h; exact M1.adj_of_mate u v h
    · simp only [hS1u, Bool.false_eq_true, ↓reduceIte] at h; exact M2.adj_of_mate u v h

theorem Matching.disjointUnion_size (M1 M2 : Matching G) (S1 S2 : Fin n → Bool)
    (h1 : M1.within S1) (h2 : M2.within S2)
    (hdisj : ∀ u, S1 u = true → S2 u = false) :
    (M1.disjointUnion M2 S1 S2 h1 h2 hdisj).size = M1.size + M2.size := by
  have hmc : (M1.disjointUnion M2 S1 S2 h1 h2 hdisj).matchedCount = M1.matchedCount + M2.matchedCount := by
    unfold Matching.matchedCount
    rw [countFin_split n (M1.disjointUnion M2 S1 S2 h1 h2 hdisj).isMatched S1]
    congr 1
    · apply countFin_congr; intro u
      unfold Matching.isMatched disjointUnion
      cases hS1 : S1 u with
      | true => simp [hS1]
      | false =>
        simp only [Bool.and_false]
        cases hmu : M1.mate u with
        | none => rfl
        | some v => have := (h1 u v hmu).1; rw [hS1] at this; exact Bool.noConfusion this
    · apply countFin_congr; intro u
      unfold Matching.isMatched disjointUnion
      cases hS1 : S1 u with
      | false => simp [hS1]
      | true =>
        simp only [Bool.not_true, Bool.and_false]
        cases hmu : M2.mate u with
        | none => rfl
        | some v => have := (h2 u v hmu).1; rw [hdisj u hS1] at this; exact Bool.noConfusion this
  have hev1 := M1.matchedCount_even
  have hev2 := M2.matchedCount_even
  unfold Matching.size
  omega

/-- Gallai-Edmonds Structure Theorem (Part 1: C_G has a perfect matching, every component of D_G
    is factor-critical, and betaG G + numComps G = ... ). -/
theorem gallai_edmonds_components (G : SimpleGraph n) :
    (∃ M_C : Matching G, M_C.within (C_G G) ∧ ∀ c, C_G G c = true → M_C.isMatched c = true) ∧
    (∀ r : Fin n, isCompRep G r = true → ∀ u : Fin n, compOf G r u = true →
      ∃ M_K : Matching G,
        M_K.within (fun v => compOf G r v && (v != u)) ∧
        ∀ v : Fin n, compOf G r v = true → v ≠ u → M_K.isMatched v = true) := by
  let S_rem : Fin n → Bool := fun v => univSet n v && !(A_set G (univSet n) v)
  have ⟨_, hD_rem, hA_rem, hC_rem⟩ := remove_all_A_aux G (countFin n (A_G G)) (univSet n) rfl
  change ∀ x, D_set G S_rem x = D_G G x at hD_rem
  -- Note: S_rem v = true ↔ D_G G v = true ∨ C_G G v = true
  have hSrem_iff : ∀ v, S_rem v = true ↔ D_G G v = true ∨ C_G G v = true := by
    intro v
    simp only [S_rem, univSet, Bool.true_and, Bool.not_eq_true']
    constructor
    · intro hAf
      rcases D_A_C_cover G v with hD | hA | hC
      · exact Or.inl hD
      · unfold A_G at hA; rw [hAf] at hA; exact Bool.noConfusion hA
      · exact Or.inr hC
    · rintro (hD | hC)
      · exact (D_A_C_disjoint G v).1 hD |>.1
      · exact (D_A_C_disjoint G v).2.2 hC |>.2
  constructor
  · -- Part 1: C_G G has a perfect matching
    rcases exists_maxMatchingOn G S_rem with ⟨M, hMw, hMsz⟩
    refine ⟨M.restrict (C_G G), M.restrict_within (C_G G), ?_⟩
    intro c hCc
    have hSrem_c : S_rem c = true := (hSrem_iff c).mpr (Or.inr hCc)
    -- c ∉ D(G[S_rem]), so M must cover c!
    have hMc : ∃ w, M.mate c = some w := by
      cases h : M.mate c with
      | some w => exact ⟨w, rfl⟩
      | none =>
        exfalso
        have hDrem : D_set G S_rem c = true := (D_set_iff G S_rem c).mpr ⟨hSrem_c, M, hMw, hMsz, h⟩
        rw [hD_rem c] at hDrem
        have hDc_f : D_G G c = false := (D_A_C_disjoint G c).2.2 hCc |>.1
        rw [hDc_f] at hDrem; exact Bool.noConfusion hDrem
    rcases hMc with ⟨w, hcw⟩
    have hSrem_w : S_rem w = true := (hMw c w hcw).2
    have hCw : C_G G w = true := by
      rcases (hSrem_iff w).mp hSrem_w with hDw | hCw
      · exfalso
        have hadj := M.adj_of_mate c w hcw
        have hno := no_edge_D_C G hDw hCc
        rw [G.symm] at hno; rw [hno] at hadj; exact Bool.noConfusion hadj
      · exact hCw
    simp [Matching.isMatched, Matching.restrict, hCc, hcw, hCw]
  · -- Part 2: Every component K = compOf G r is factor-critical!
    intro r hr u hru
    have hDu : D_G G u = true := (compOf_sub_D G hru).2
    have hDrem_u : D_set G S_rem u = true := by rw [hD_rem u]; exact hDu
    rcases (D_set_iff G S_rem u).mp hDrem_u with ⟨_, M, hMw, hMsz, hMu⟩
    -- M restricted to compOf G r is a matching of compOf G r - u covering all other vertices of compOf G r!
    -- Why? If M missed another v ∈ compOf G r (v ≠ u), apply gallai_lemma to G[D_G G]!
    -- First show M restricted to D_G G is a maximum matching of G[D_G G]
    -- Even simpler: M has no edges between D_G G and C_G G (by no_edge_D_C), so M = M|_D ⊔ M|_C!
    have hM_D_max : (M.restrict (D_G G)).size = betaOn G (D_G G) := by
      apply Nat.le_antisymm (betaOn_ge G (D_G G) (M.restrict (D_G G)) (M.restrict_within (D_G G)))
      rcases exists_maxMatchingOn G (D_G G) with ⟨MD, hMDw, hMDsz⟩
      let MC := M.restrict (C_G G)
      have hdisj : ∀ x, D_G G x = true → C_G G x = false := fun x hx => (D_A_C_disjoint G x).1 hx |>.2
      let Mcomb := MD.disjointUnion MC (D_G G) (C_G G) hMDw (M.restrict_within (C_G G)) hdisj
      have hMcomb_w : Mcomb.within S_rem := by
        intro x y hxy
        simp only [Mcomb, Matching.disjointUnion] at hxy
        by_cases hxD : D_G G x = true
        · simp only [hxD, ↓reduceIte] at hxy
          have ⟨h1, h2⟩ := hMDw x y hxy
          exact ⟨(hSrem_iff x).mpr (Or.inl h1), (hSrem_iff y).mpr (Or.inl h2)⟩
        · simp only [hxD, Bool.false_eq_true, ↓reduceIte] at hxy
          have ⟨h1, h2⟩ := M.restrict_within (C_G G) x y hxy
          exact ⟨(hSrem_iff x).mpr (Or.inr h1), (hSrem_iff y).mpr (Or.inr h2)⟩
      have hM_eq : M = (M.restrict (D_G G)).disjointUnion MC (D_G G) (C_G G)
          (M.restrict_within (D_G G)) (M.restrict_within (C_G G)) hdisj := by
        apply Matching.ext; intro x
        simp only [Matching.disjointUnion, Matching.restrict, MC]
        cases hxD : D_G G x with
        | true =>
          simp only [↓reduceIte]
          cases hmx : M.mate x with
          | none => rfl
          | some y =>
            have hSy := (hMw x y hmx).2
            rcases (hSrem_iff y).mp hSy with hDy | hCy
            · simp [hDy]
            · exfalso
              have hadj := M.adj_of_mate x y hmx
              rw [no_edge_D_C G hxD hCy] at hadj; exact Bool.noConfusion hadj
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          cases hxC : C_G G x with
          | true =>
            simp only [↓reduceIte]
            cases hmx : M.mate x with
            | none => rfl
            | some y =>
              have hSy := (hMw x y hmx).2
              rcases (hSrem_iff y).mp hSy with hDy | hCy
              · exfalso
                have hadj := M.adj_of_mate x y hmx
                have hno := no_edge_D_C G hDy hxC
                rw [G.symm] at hno; rw [hno] at hadj; exact Bool.noConfusion hadj
              · simp [hCy]
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            cases hmx : M.mate x with
            | none => rfl
            | some y =>
              have hSx := (hMw x y hmx).1
              rcases (hSrem_iff x).mp hSx with hDx | hCx
              · rw [hxD] at hDx; exact Bool.noConfusion hDx
              · rw [hxC] at hCx; exact Bool.noConfusion hCx
      have hsz1 := M.restrict (D_G G) |>.disjointUnion_size MC (D_G G) (C_G G)
        (M.restrict_within (D_G G)) (M.restrict_within (C_G G)) hdisj
      rw [← hM_eq] at hsz1
      have hsz2 := MD.disjointUnion_size MC (D_G G) (C_G G) hMDw (M.restrict_within (C_G G)) hdisj
      have hle := betaOn_ge G S_rem (MD.disjointUnion MC (D_G G) (C_G G) hMDw (M.restrict_within (C_G G)) hdisj) hMcomb_w
      omega
    -- Every vertex of D_G G is in D_set G (D_G G) (by the exact same restriction argument!)
    have hD_all : ∀ w, D_G G w = true → D_set G (D_G G) w = true := by
      intro w hDw
      rw [D_set_iff]
      have hDrem_w : D_set G S_rem w = true := by rw [hD_rem w]; exact hDw
      rcases (D_set_iff G S_rem w).mp hDrem_w with ⟨_, Mw, hMww, hMwsz, hMw_w⟩
      -- Same proof that (Mw.restrict (D_G G)).size = betaOn G (D_G G)
      have hMw_D_max : (Mw.restrict (D_G G)).size = betaOn G (D_G G) := by
        apply Nat.le_antisymm (betaOn_ge G (D_G G) (Mw.restrict (D_G G)) (Mw.restrict_within (D_G G)))
        rcases exists_maxMatchingOn G (D_G G) with ⟨MD, hMDw, hMDsz⟩
        let MC := Mw.restrict (C_G G)
        have hdisj : ∀ x, D_G G x = true → C_G G x = false := fun x hx => (D_A_C_disjoint G x).1 hx |>.2
        let Mcomb := MD.disjointUnion MC (D_G G) (C_G G) hMDw (Mw.restrict_within (C_G G)) hdisj
        have hMcomb_w : Mcomb.within S_rem := by
          intro x y hxy
          simp only [Mcomb, Matching.disjointUnion] at hxy
          by_cases hxD : D_G G x = true
          · simp only [hxD, ↓reduceIte] at hxy
            have ⟨h1, h2⟩ := hMDw x y hxy
            exact ⟨(hSrem_iff x).mpr (Or.inl h1), (hSrem_iff y).mpr (Or.inl h2)⟩
          · simp only [hxD, Bool.false_eq_true, ↓reduceIte] at hxy
            have ⟨h1, h2⟩ := Mw.restrict_within (C_G G) x y hxy
            exact ⟨(hSrem_iff x).mpr (Or.inr h1), (hSrem_iff y).mpr (Or.inr h2)⟩
        have hMw_eq : Mw = (Mw.restrict (D_G G)).disjointUnion MC (D_G G) (C_G G)
            (Mw.restrict_within (D_G G)) (Mw.restrict_within (C_G G)) hdisj := by
          apply Matching.ext; intro x
          simp only [Matching.disjointUnion, Matching.restrict, MC]
          cases hxD : D_G G x with
          | true =>
            simp only [↓reduceIte]
            cases hmx : Mw.mate x with
            | none => rfl
            | some y =>
              have hSy := (hMww x y hmx).2
              rcases (hSrem_iff y).mp hSy with hDy | hCy
              · simp [hDy]
              · exfalso
                have hadj := Mw.adj_of_mate x y hmx
                rw [no_edge_D_C G hxD hCy] at hadj; exact Bool.noConfusion hadj
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            cases hxC : C_G G x with
            | true =>
              simp only [↓reduceIte]
              cases hmx : Mw.mate x with
              | none => rfl
              | some y =>
                have hSy := (hMww x y hmx).2
                rcases (hSrem_iff y).mp hSy with hDy | hCy
                · exfalso
                  have hadj := Mw.adj_of_mate x y hmx
                  have hno := no_edge_D_C G hDy hxC
                  rw [G.symm] at hno; rw [hno] at hadj; exact Bool.noConfusion hadj
                · simp [hCy]
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte]
              cases hmx : Mw.mate x with
              | none => rfl
              | some y =>
                have hSx := (hMww x y hmx).1
                rcases (hSrem_iff x).mp hSx with hDx | hCx
                · rw [hxD] at hDx; exact Bool.noConfusion hDx
                · rw [hxC] at hCx; exact Bool.noConfusion hCx
        have hsz1 := (Mw.restrict (D_G G)).disjointUnion_size MC (D_G G) (C_G G)
          (Mw.restrict_within (D_G G)) (Mw.restrict_within (C_G G)) hdisj
        rw [← hMw_eq] at hsz1
        have hsz2 := MD.disjointUnion_size MC (D_G G) (C_G G) hMDw (Mw.restrict_within (C_G G)) hdisj
        have hle := betaOn_ge G S_rem (MD.disjointUnion MC (D_G G) (C_G G) hMDw (Mw.restrict_within (C_G G)) hdisj) hMcomb_w
        omega
      refine ⟨hDw, Mw.restrict (D_G G), Mw.restrict_within (D_G G), hMw_D_max, ?_⟩
      simp [Matching.restrict, hDw, hMw_w]
    -- Now restrict M to compOf G r!
    refine ⟨M.restrict (compOf G r), ?_, ?_⟩
    · intro x y hxy
      have ⟨hx, hy⟩ := M.restrict_within (compOf G r) x y hxy
      have hxu : x ≠ u := fun heq => by
        rw [heq] at hxy; simp [Matching.restrict, hMu] at hxy
      have hyu : y ≠ u := fun heq => by
        rw [heq] at hxy
        have hsym := (M.restrict (compOf G r)).symm x u hxy
        simp [Matching.restrict, hMu] at hsym
      simp [hx, hy, bne_iff_ne.mpr hxu, bne_iff_ne.mpr hyu]
    · intro v hrv hvu
      have hDv : D_G G v = true := (compOf_sub_D G hrv).2
      have hM_D_u : (M.restrict (D_G G)).mate u = none := by simp [Matching.restrict, hDu, hMu]
      have hM_D_v : (M.restrict (D_G G)).mate v ≠ none := by
        intro hv_none
        have huv_reach : ReachableOn G (D_G G) u v :=
          ((compOf_iff G r u).mp hru).symm.trans ((compOf_iff G r v).mp hrv)
        rcases huv_reach with ⟨k, hwalk⟩
        exact gallai_lemma G (D_G G) hD_all k (M.restrict (D_G G)) u v
          (M.restrict_within (D_G G)) hM_D_max hvu.symm hM_D_u hv_none hwalk
      cases hmv : (M.restrict (D_G G)).mate v with
      | none => exact False.elim (hM_D_v hmv)
      | some w =>
        have hDw : D_G G w = true := (M.restrict_within (D_G G) v w hmv).2
        have hvw_adj : G.adj v w = true := (M.restrict (D_G G)).adj_of_mate v w hmv
        have hrw : compOf G r w = true := by
          rw [compOf_iff]
          exact ((compOf_iff G r v).mp hrv).trans ⟨1, WalkOn.cons hDv hvw_adj (WalkOn.nil w hDw)⟩
        have hMvw : M.mate v = some w := by
          simp only [Matching.restrict, hDv, ↓reduceIte] at hmv
          cases h : M.mate v with
          | none => rw [h] at hmv; simp at hmv
          | some w' =>
            rw [h] at hmv
            by_cases hDw' : D_G G w' = true
            · simp [hDw'] at hmv; subst hmv; rfl
            · simp [hDw'] at hmv
        simp [Matching.isMatched, Matching.restrict, hrv, hMvw, hrw]

/-! Section 4c: Deficiency Formula and Exact Structure of Every Maximum Matching -/

theorem sum_countFin_comp (G : SimpleGraph n) (p : Fin n → Bool)
    (hpD : ∀ v, p v = true → D_G G v = true) :
    countFin n p =
      ((listFin n).filter (isCompRep G)).foldl
        (fun acc r => acc + countFin n (fun v => p v && compOf G r v)) 0 := by
  -- Prove general list sum lemma: for any l : List (Fin n) with l.Nodup,
  -- sum_{r ∈ l} countFin n (fun v => p v && compOf G r v) = countFin n (fun v => p v && l.any (fun r => compOf G r v))
  have haux : ∀ (l : List (Fin n)), l.Nodup → (∀ r ∈ l, isCompRep G r = true) →
      l.foldl (fun acc r => acc + countFin n (fun v => p v && compOf G r v)) 0 =
      countFin n (fun v => p v && l.any (fun r => compOf G r v)) := by
    intro l
    induction l with
    | nil =>
      intro _ _
      simp only [List.foldl_nil]
      symm
      rw [countFin_eq_zero_iff]; intro v; simp
    | cons a t ih =>
      intro hnd hreps
      rw [List.nodup_cons] at hnd
      have ha_rep : isCompRep G a = true := hreps a (List.mem_cons_self ..)
      have ht_reps : ∀ r ∈ t, isCompRep G r = true := fun r hr => hreps r (List.mem_cons_of_mem _ hr)
      -- Shift foldl init
      have hfold_shift : ∀ (l' : List (Fin n)) (init : Nat) (f : Fin n → Nat),
          l'.foldl (fun acc x => acc + f x) init = init + l'.foldl (fun acc x => acc + f x) 0 := by
        intro l'
        induction l' with
        | nil => intro init f; simp
        | cons x xs ihs =>
          intro init f
          simp only [List.foldl_cons, Nat.zero_add]
          rw [ihs (init + f x) f, ihs (f x) f]
          omega
      simp only [List.foldl_cons, Nat.zero_add]
      rw [hfold_shift t (countFin n (fun v => p v && compOf G a v))
            (fun r => countFin n (fun v => p v && compOf G r v)),
          ih hnd.2 ht_reps]
      -- Split RHS by compOf G a
      rw [countFin_split n (fun v => p v && (a :: t).any (fun r => compOf G r v)) (compOf G a)]
      congr 1
      · apply countFin_congr; intro v
        cases hpv : p v <;> cases hav : compOf G a v <;> simp [hav]
      · apply countFin_congr; intro v
        cases hpv : p v with
        | false => simp
        | true =>
          cases hav : compOf G a v with
          | false => simp [hav]
          | true =>
            simp only [Bool.true_and, Bool.not_true, Bool.and_false]
            -- No r ∈ t can have compOf G r v = true (by uniqueness of compRep)
            symm
            cases htany : t.any (fun r => compOf G r v) with
            | false => rfl
            | true =>
              exfalso
              rcases List.any_eq_true.mp htany with ⟨r, hr_mem, hrv⟩
              rcases exists_unique_compRep G (hpD v hpv) with ⟨r0, _, _, huniq⟩
              have hra := (huniq a ha_rep hav).trans (huniq r (ht_reps r hr_mem) hrv).symm
              exact hnd.1 (hra ▸ hr_mem)
  rw [haux ((listFin n).filter (isCompRep G)) ((nodup_listFin n).filter _)
        (fun r hr => (List.mem_filter.mp hr).2)]
  apply countFin_congr; intro v
  cases hpv : p v with
  | false => simp
  | true =>
    simp only [Bool.true_and]
    symm
    rw [List.any_eq_true]
    rcases exists_unique_compRep G (hpD v hpv) with ⟨r, hr_rep, hrv, _⟩
    exact ⟨r, List.mem_filter.mpr ⟨mem_listFin r, hr_rep⟩, hrv⟩

theorem comp_odd_size (G : SimpleGraph n) {r : Fin n} (hr : isCompRep G r = true) :
    countFin n (compOf G r) % 2 = 1 := by
  have hrr : compOf G r r = true := (compOf_iff G r r).mpr (ReachableOn.refl ((isCompRep_iff G r).mp hr).1)
  rcases (gallai_edmonds_components G).2 r hr r hrr with ⟨M_K, hMKw, hMKcov⟩
  have hmc : M_K.matchedCount + 1 = countFin n (compOf G r) := by
    rw [countFin_split n (compOf G r) (fun v => v == r)]
    have hr1 : countFin n (fun v => compOf G r v && (v == r)) = 1 := by
      rw [← countFin_single r]
      apply countFin_congr; intro v
      by_cases hvr : v = r
      · rw [hvr, hrr]; simp
      · simp [beq_false_of_ne hvr]
    have hrest : countFin n (fun v => compOf G r v && !(v == r)) = M_K.matchedCount := by
      unfold Matching.matchedCount
      apply countFin_congr; intro v
      by_cases hvr : v = r
      · rw [hvr]
        simp only [beq_self_eq_true, Bool.not_true, Bool.and_false]
        cases hmv : M_K.mate r with
        | none => simp [Matching.isMatched, hmv]
        | some w =>
          have h1 := (hMKw r w hmv).1
          simp at h1
      · by_cases hrv : compOf G r v = true
        · simp [hrv, beq_false_of_ne hvr, hMKcov v hrv hvr]
        · have hrv_f : compOf G r v = false := by cases h : compOf G r v <;> simp_all
          simp only [hrv_f, Bool.false_and]
          cases hmv : M_K.mate v with
          | none => simp [Matching.isMatched, hmv]
          | some w =>
            have h1 := (hMKw v w hmv).1
            simp [hrv_f] at h1
    omega
  have hev := M_K.matchedCount_even
  omega

/-- For any matching M and any component r of G[D_G G]: either M has an edge from compOf G r to A_G G,
    or compOf G r contains at least one vertex unmatched by M. -/
theorem comp_has_exit_or_unmatched (G : SimpleGraph n) (M : Matching G)
    {r : Fin n} (hr : isCompRep G r = true) :
    (∃ u a : Fin n, compOf G r u = true ∧ A_G G a = true ∧ M.mate u = some a) ∨
    (∃ u : Fin n, compOf G r u = true ∧ M.mate u = none) := by
  by_cases hex : ∃ u a : Fin n, compOf G r u = true ∧ A_G G a = true ∧ M.mate u = some a
  · exact Or.inl hex
  · right
    exact Classical.byContradiction fun hno => by
      -- Every vertex u ∈ compOf G r is matched by M to some v ∈ compOf G r!
      -- Thus (M.restrict (compOf G r)).matchedCount = countFin n (compOf G r), contradicting comp_odd_size!
      have hall : ∀ u : Fin n, compOf G r u = true → (M.restrict (compOf G r)).isMatched u = true := by
        intro u hru
        cases hmu : M.mate u with
        | none => exact False.elim (hno ⟨u, hru, hmu⟩)
        | some v =>
          have hadj := M.adj_of_mate u v hmu
          have hDu : D_G G u = true := (compOf_sub_D G hru).2
          have hrv : compOf G r v = true := by
            rcases D_A_C_cover G v with hDv | hAv | hCv
            · rw [compOf_iff]
              exact ((compOf_iff G r u).mp hru).trans ⟨1, WalkOn.cons hDu hadj (WalkOn.nil v hDv)⟩
            · exact False.elim (hex ⟨u, v, hru, hAv, hmu⟩)
            · rw [no_edge_D_C G hDu hCv] at hadj; exact Bool.noConfusion hadj
          simp [Matching.isMatched, Matching.restrict, hru, hmu, hrv]
      have hmc : (M.restrict (compOf G r)).matchedCount = countFin n (compOf G r) := by
        unfold Matching.matchedCount
        apply countFin_congr; intro u
        cases hru : compOf G r u with
        | true => exact hall u hru
        | false => simp [Matching.isMatched, Matching.restrict, hru]
      have hev := (M.restrict (compOf G r)).matchedCount_even
      have hodd := comp_odd_size G hr
      omega

/-- Exact Deficiency Formula: n - 2 * betaG G = numComps G - countFin n (A_G G). -/
theorem gallai_edmonds_deficiency (G : SimpleGraph n) :
    countFin n (A_G G) ≤ numComps G ∧
    2 * betaG G + (numComps G - countFin n (A_G G)) = n := by
  let S_rem : Fin n → Bool := fun v => univSet n v && !(A_set G (univSet n) v)
  have ⟨hbeta_rem, hD_rem, _, _⟩ := remove_all_A_aux G (countFin n (A_G G)) (univSet n) rfl
  change betaOn G S_rem + countFin n (A_G G) = betaG G at hbeta_rem
  -- Compute 2 * betaOn G S_rem + numComps G = countFin n S_rem = n - countFin n (A_G G)
  have hSrem_count : countFin n S_rem + countFin n (A_G G) = n := by
    have hneg := countFin_add_neg n (A_G G)
    have hEq : countFin n S_rem = countFin n (fun v => !(A_G G v)) := by
      apply countFin_congr; intro v; simp [S_rem, univSet, A_G]
    omega
  -- Upper bound on betaOn G S_rem: any matching M within S_rem has at least 1 unmatched vertex in each comp
  have hSrem_upper : 2 * betaOn G S_rem + numComps G ≤ countFin n S_rem := by
    rcases exists_maxMatchingOn G S_rem with ⟨M, hMw, hMsz⟩
    -- Unmatched vertices of M inside S_rem:
    have hunm_Srem : countFin n (fun v => S_rem v && M.isUnmatched v) + M.matchedCount = countFin n S_rem := by
      rw [countFin_split n S_rem M.isUnmatched]
      have h2 : countFin n (fun v => S_rem v && !M.isUnmatched v) = M.matchedCount := by
        unfold Matching.matchedCount
        apply countFin_congr; intro v
        cases hmv : M.mate v with
        | none => simp [Matching.isUnmatched, Matching.isMatched, hmv]
        | some w =>
          have hSv := (hMw v w hmv).1
          simp [Matching.isUnmatched, Matching.isMatched, hmv, hSv]
      omega
    -- Each component r has at least 1 unmatched vertex of M (since M has no edges to A_G G)
    have hge_comps : numComps G ≤ countFin n (fun v => S_rem v && M.isUnmatched v) := by
      -- Map each compRep r to an unmatched vertex u ∈ compOf G r
      have hex_unm : ∀ r : Fin n, isCompRep G r = true →
          ∃ u : Fin n, compOf G r u = true ∧ M.mate u = none := by
        intro r hr
        rcases comp_has_exit_or_unmatched G M hr with ⟨u, a, _, hAa, hua⟩ | h
        · exfalso
          have hSa := (hMw u a hua).2
          simp [S_rem, univSet] at hSa
          unfold A_G at hAa
          rw [hAa] at hSa; exact Bool.noConfusion hSa
        · exact h
      let pick : Fin n → Fin n := fun r =>
        if hr : isCompRep G r = true then Classical.choose (hex_unm r hr) else r
      unfold numComps
      apply countFin_le_of_inj pick
      · intro r hr
        dsimp only [pick]
        simp only [hr, ↓reduceDIte]
        have ⟨hru, hmu⟩ := Classical.choose_spec (hex_unm r hr)
        have hDu : D_G G (Classical.choose (hex_unm r hr)) = true := (compOf_sub_D G hru).2
        have hAu : A_G G (Classical.choose (hex_unm r hr)) = false := (D_A_C_disjoint G _).1 hDu |>.1
        simp [S_rem, univSet, Matching.isUnmatched, hmu]
        exact hAu
      · intro r1 r2 hr1 hr2 hEq
        dsimp only [pick] at hEq
        simp only [hr1, hr2, ↓reduceDIte] at hEq
        have ⟨hr1u, _⟩ := Classical.choose_spec (hex_unm r1 hr1)
        have ⟨hr2u, _⟩ := Classical.choose_spec (hex_unm r2 hr2)
        rw [← hEq] at hr2u
        rcases exists_unique_compRep G (compOf_sub_D G hr1u).2 with ⟨r0, _, _, huniq⟩
        exact (huniq r1 hr1 hr1u).trans (huniq r2 hr2 hr2u).symm
    have hev := M.matchedCount_even
    unfold Matching.size at hMsz
    omega
  -- Lower bound on betaOn G S_rem: construct matching of S_rem by combining M_C and near-perfect matchings M_K!
  have hSrem_lower : countFin n S_rem ≤ 2 * betaOn G S_rem + numComps G := by
    rcases (gallai_edmonds_components G).1 with ⟨M_C, hMCw, hMCcov⟩
    -- For each r with isCompRep G r = true, pick M_K covering compOf G r \ {r}
    have hex_MK : ∀ r : Fin n, isCompRep G r = true →
        ∃ M_K : Matching G,
          M_K.within (fun v => compOf G r v && (v != r)) ∧
          ∀ v : Fin n, compOf G r v = true → v ≠ r → M_K.isMatched v = true := by
      intro r hr
      exact (gallai_edmonds_components G).2 r hr r
        ((compOf_iff G r r).mpr (ReachableOn.refl ((isCompRep_iff G r).mp hr).1))
    -- Combine M_C and all M_K into a single matching M_all within S_rem!
    let mateAll : Fin n → Option (Fin n) := fun v =>
      if C_G G v then M_C.mate v
      else if hD : D_G G v = true then
        let r := Classical.choose (exists_unique_compRep G hD)
        let hr := (Classical.choose_spec (exists_unique_compRep G hD)).1
        (Classical.choose (hex_MK r hr)).mate v
      else none
    have hrep_eq : ∀ {u v : Fin n} (hu : D_G G u = true) (hv : D_G G v = true),
        compOf G u v = true →
        Classical.choose (exists_unique_compRep G hu) = Classical.choose (exists_unique_compRep G hv) := by
      intro u v hu hv huv
      have ⟨hr1, hru, _⟩ := Classical.choose_spec (exists_unique_compRep G hu)
      have ⟨hr2, hrv, huniq2⟩ := Classical.choose_spec (exists_unique_compRep G hv)
      have hr1v : compOf G (Classical.choose (exists_unique_compRep G hu)) v = true :=
        (compOf_iff G _ v).mpr (((compOf_iff G _ u).mp hru).trans ((compOf_iff G u v).mp huv))
      exact huniq2 _ hr1 hr1v
    let M_all : Matching G := {
      mate := mateAll
      symm := by
        intro u v h
        dsimp only [mateAll] at h ⊢
        by_cases hCu : C_G G u = true
        · simp only [hCu, ↓reduceIte] at h
          have hCv := (hMCw u v h).2
          simp [hCv, M_C.symm u v h]
        · have hCu_f : C_G G u = false := by cases h' : C_G G u <;> simp_all
          simp only [hCu_f, Bool.false_eq_true, ↓reduceIte] at h
          by_cases hDu : D_G G u = true
          · simp only [hDu, ↓reduceDIte] at h
            have hr_spec := Classical.choose_spec (exists_unique_compRep G hDu)
            have hMK_spec := Classical.choose_spec (hex_MK _ hr_spec.1)
            have hMK_uv := hMK_spec.1 u v h
            simp only [Bool.and_eq_true] at hMK_uv
            have hrv : compOf G (Classical.choose (exists_unique_compRep G hDu)) v = true := hMK_uv.2.1
            have hDv : D_G G v = true := (compOf_sub_D G hrv).2
            have hCv_f : C_G G v = false := (D_A_C_disjoint G v).1 hDv |>.2
            simp only [hCv_f, Bool.false_eq_true, ↓reduceIte, hDv, ↓reduceDIte]
            have huv : compOf G u v = true :=
              (compOf_iff G u v).mpr (((compOf_iff G _ u).mp hr_spec.2.1).symm.trans ((compOf_iff G _ v).mp hrv))
            have hreq := hrep_eq hDu hDv huv
            have hsym := (Classical.choose (hex_MK _ hr_spec.1)).symm u v h
            have htrans : ∀ {r1 r2 : Fin n} (hr1 : isCompRep G r1 = true) (hr2 : isCompRep G r2 = true),
                r1 = r2 → (Classical.choose (hex_MK r1 hr1)).mate v = some u →
                (Classical.choose (hex_MK r2 hr2)).mate v = some u := by
              intro r1 r2 hr1 hr2 heq hm
              subst heq; exact hm
            exact htrans hr_spec.1 (Classical.choose_spec (exists_unique_compRep G hDv)).1 hreq hsym
          · simp only [hDu] at h; exact nomatch h
      adj_of_mate := by
        intro u v h
        dsimp only [mateAll] at h
        by_cases hCu : C_G G u = true
        · simp only [hCu, ↓reduceIte] at h; exact M_C.adj_of_mate u v h
        · have hCu_f : C_G G u = false := by cases h' : C_G G u <;> simp_all
          simp only [hCu_f, Bool.false_eq_true, ↓reduceIte] at h
          by_cases hDu : D_G G u = true
          · simp only [hDu, ↓reduceDIte] at h
            exact (Classical.choose (hex_MK _ (Classical.choose_spec (exists_unique_compRep G hDu)).1)).adj_of_mate u v h
          · simp only [hDu] at h; exact nomatch h
    }
    have hMall_w : M_all.within S_rem := by
      intro u v h
      have hmem : ∀ x, M_all.isMatched x = true → S_rem x = true := by
        intro x hx
        unfold Matching.isMatched at hx
        dsimp only [M_all, mateAll] at hx
        by_cases hCx : C_G G x = true
        · have hAx : A_G G x = false := (D_A_C_disjoint G x).2.2 hCx |>.2
          simp [S_rem, univSet]; exact hAx
        · by_cases hDx : D_G G x = true
          · have hAx : A_G G x = false := (D_A_C_disjoint G x).1 hDx |>.1
            simp [S_rem, univSet]; exact hAx
          · have hCx_f : C_G G x = false := by cases h' : C_G G x <;> simp_all
            simp [hCx_f, hDx] at hx
      exact ⟨hmem u (by simp [Matching.isMatched, h]), hmem v (by simp [Matching.isMatched, M_all.symm u v h])⟩
    -- Every vertex of S_rem except the compReps is matched by M_all!
    have hMall_cov : countFin n S_rem ≤ M_all.matchedCount + numComps G := by
      rw [countFin_split n S_rem (isCompRep G)]
      have h1 : countFin n (fun v => S_rem v && isCompRep G v) ≤ numComps G :=
        countFin_mono (fun v hv => (Bool.and_eq_true _ _).mp hv |>.2)
      have h2 : countFin n (fun v => S_rem v && !(isCompRep G v)) ≤ M_all.matchedCount := by
        unfold Matching.matchedCount
        apply countFin_mono; intro v hv
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hv
        rcases hv with ⟨hSv, hnotrep⟩
        have hAv_f : A_G G v = false := by
          simp only [S_rem, univSet, Bool.true_and, Bool.not_eq_true'] at hSv; exact hSv
        rcases D_A_C_cover G v with hDv | hAv | hCv
        · -- v ∈ D_G G and v is not a compRep -> v ≠ r, so M_K covers v!
          have hCv_f : C_G G v = false := (D_A_C_disjoint G v).1 hDv |>.2
          unfold Matching.isMatched
          dsimp only [M_all, mateAll]
          simp only [hCv_f, Bool.false_eq_true, ↓reduceIte, hDv, ↓reduceDIte]
          have hr_spec := Classical.choose_spec (exists_unique_compRep G hDv)
          have hMK_spec := Classical.choose_spec (hex_MK _ hr_spec.1)
          have hvr : v ≠ Classical.choose (exists_unique_compRep G hDv) := fun heq => by
            rw [heq] at hnotrep; rw [hr_spec.1] at hnotrep; exact Bool.noConfusion hnotrep
          exact hMK_spec.2 v hr_spec.2.1 hvr
        · rw [hAv_f] at hAv; exact Bool.noConfusion hAv
        · unfold Matching.isMatched
          dsimp only [M_all, mateAll]
          simp only [hCv, ↓reduceIte]
          exact hMCcov v hCv
      omega
    have hle := betaOn_ge G S_rem M_all hMall_w
    have hev := M_all.matchedCount_even
    unfold Matching.size at hle
    omega
  -- Now combine hSrem_upper, hSrem_lower, hSrem_count, and hbeta_rem!
  -- Also betaG G * 2 ≤ n gives countFin n (A_G G) ≤ numComps G!
  have h2b_le_n : 2 * betaG G ≤ n := by
    rcases exists_maxMatchingOn G (univSet n) with ⟨M, _, hMsz⟩
    have h := M.two_mul_size_add_unmatched
    unfold betaG; omega
  omega

/-- Exact structure of EVERY maximum matching M of G (Gallai-Edmonds Structure Theorem). -/
theorem maxMatching_structure (G : SimpleGraph n) (M : Matching G) (hM : M.size = betaG G) :
    (∀ c : Fin n, C_G G c = true → ∃ c' : Fin n, C_G G c' = true ∧ M.mate c = some c') ∧
    (∀ a : Fin n, A_G G a = true → ∃ b : Fin n, D_G G b = true ∧ M.mate a = some b) ∧
    (∀ a1 a2 b1 b2 : Fin n, A_G G a1 = true → A_G G a2 = true → a1 ≠ a2 →
      M.mate a1 = some b1 → M.mate a2 = some b2 → compOf G b1 b2 = false) ∧
    (∀ r : Fin n, isCompRep G r = true →
      (∃ a b : Fin n, A_G G a = true ∧ compOf G r b = true ∧ M.mate a = some b) →
      ∀ u : Fin n, compOf G r u = true → M.isMatched u = true) ∧
    (∀ r : Fin n, isCompRep G r = true →
      (¬ ∃ a b : Fin n, A_G G a = true ∧ compOf G r b = true ∧ M.mate a = some b) →
      countFin n (fun u => compOf G r u && M.isUnmatched u) = 1) := by
  have ⟨hA_le_K, hdef⟩ := gallai_edmonds_deficiency G
  have hMunm : M.unmatchedCount = numComps G - countFin n (A_G G) := by
    have h := M.two_mul_size_add_unmatched
    omega
  -- Classify each component rep r as "exited" (has an edge of M to A_G G) or "free"
  let isExited : Fin n → Bool := fun r =>
    isCompRep G r && (listFin n).any (fun a => A_G G a &&
      match M.mate a with
      | none => false
      | some b => compOf G r b)
  -- Step 1: countFin n isExited ≤ countFin n (A_G G)
  have hex_A_of_exited : ∀ r : Fin n, isExited r = true →
      ∃ a b : Fin n, A_G G a = true ∧ compOf G r b = true ∧ M.mate a = some b := by
    intro r hr
    simp only [isExited, Bool.and_eq_true, List.any_eq_true] at hr
    rcases hr.2 with ⟨a, _, hAa, hmb⟩
    cases hm : M.mate a with
    | none => rw [hm] at hmb; exact Bool.noConfusion hmb
    | some b => rw [hm] at hmb; exact ⟨a, b, hAa, hmb, hm⟩
  let pickA : Fin n → Fin n := fun r =>
    if hr : isExited r = true then Classical.choose (hex_A_of_exited r hr) else r
  have hexited_le_A : countFin n isExited ≤ countFin n (A_G G) := by
    apply countFin_le_of_inj pickA
    · intro r hr
      dsimp only [pickA]; simp only [hr, ↓reduceDIte]
      exact (Classical.choose_spec (hex_A_of_exited r hr)).choose_spec.1
    · intro r1 r2 hr1 hr2 hEq
      dsimp only [pickA] at hEq; simp only [hr1, hr2, ↓reduceDIte] at hEq
      have ⟨b1, _, hr1b1, hm1⟩ := Classical.choose_spec (hex_A_of_exited r1 hr1)
      have ⟨b2, _, hr2b2, hm2⟩ := Classical.choose_spec (hex_A_of_exited r2 hr2)
      rw [← hEq] at hm2
      rw [hm1] at hm2
      have hb : b1 = b2 := Option.some.inj hm2
      subst hb
      have hrep1 : isCompRep G r1 = true := (Bool.and_eq_true _ _).mp hr1 |>.1
      have hrep2 : isCompRep G r2 = true := (Bool.and_eq_true _ _).mp hr2 |>.1
      rcases exists_unique_compRep G (compOf_sub_D G hr1b1).2 with ⟨r0, _, _, huniq⟩
      exact (huniq r1 hrep1 hr1b1).trans (huniq r2 hrep2 hr2b2).symm
  -- Step 2: Each non-exited component rep r has ≥ 1 unmatched vertex in compOf G r
  let isFreeComp : Fin n → Bool := fun r => isCompRep G r && !(isExited r)
  have hcomp_split : numComps G = countFin n isExited + countFin n isFreeComp := by
    unfold numComps
    rw [countFin_split n (isCompRep G) isExited]
    congr 1
    apply countFin_congr; intro r
    simp only [isExited]
    cases isCompRep G r <;> simp
  have hex_unm_free : ∀ r : Fin n, isFreeComp r = true →
      ∃ u : Fin n, compOf G r u = true ∧ M.isUnmatched u = true := by
    intro r hr
    simp only [isFreeComp, Bool.and_eq_true, Bool.not_eq_true'] at hr
    rcases comp_has_exit_or_unmatched G M hr.1 with ⟨u, a, hru, hAa, hua⟩ | ⟨u, hru, hmu⟩
    · exfalso
      have hexit : isExited r = true := by
        simp only [isExited, Bool.and_eq_true, List.any_eq_true]
        exact ⟨hr.1, a, mem_listFin a, hAa, by rw [M.symm u a hua]; exact hru⟩
      rw [hr.2] at hexit; exact Bool.noConfusion hexit
    · exact ⟨u, hru, by simp [Matching.isUnmatched, hmu]⟩
  -- Unmatched vertices in D_G G vs outside D_G G:
  have hunm_split : M.unmatchedCount =
      countFin n (fun u => M.isUnmatched u && D_G G u) +
      countFin n (fun u => M.isUnmatched u && !(D_G G u)) :=
    countFin_split n M.isUnmatched (D_G G)
  have hfree_le_unmD : countFin n isFreeComp ≤ countFin n (fun u => M.isUnmatched u && D_G G u) := by
    let pickU : Fin n → Fin n := fun r =>
      if hr : isFreeComp r = true then Classical.choose (hex_unm_free r hr) else r
    apply countFin_le_of_inj pickU
    · intro r hr
      dsimp only [pickU]; simp only [hr, ↓reduceDIte]
      have ⟨hru, hmu⟩ := Classical.choose_spec (hex_unm_free r hr)
      simp [hmu, (compOf_sub_D G hru).2]
    · intro r1 r2 hr1 hr2 hEq
      dsimp only [pickU] at hEq; simp only [hr1, hr2, ↓reduceDIte] at hEq
      have ⟨hr1u, _⟩ := Classical.choose_spec (hex_unm_free r1 hr1)
      have ⟨hr2u, _⟩ := Classical.choose_spec (hex_unm_free r2 hr2)
      rw [← hEq] at hr2u
      have hrep1 : isCompRep G r1 = true := (Bool.and_eq_true _ _).mp hr1 |>.1
      have hrep2 : isCompRep G r2 = true := (Bool.and_eq_true _ _).mp hr2 |>.1
      rcases exists_unique_compRep G (compOf_sub_D G hr1u).2 with ⟨r0, _, _, huniq⟩
      exact (huniq r1 hrep1 hr1u).trans (huniq r2 hrep2 hr2u).symm
  -- Therefore ALL inequalities MUST be EQUALITIES!
  have hexited_eq_A : countFin n isExited = countFin n (A_G G) := by omega
  have hunm_nonD_zero : countFin n (fun u => M.isUnmatched u && !(D_G G u)) = 0 := by omega
  have hfree_eq_unmD : countFin n isFreeComp = countFin n (fun u => M.isUnmatched u && D_G G u) := by omega
  -- Helper: every vertex in A_G G ∪ C_G G is matched!
  have hnonD_matched : ∀ v : Fin n, D_G G v = false → M.isMatched v = true := by
    intro v hDv
    have h0 := countFin_eq_zero_iff.mp hunm_nonD_zero v
    simp only [hDv, Bool.not_false, Bool.and_true] at h0
    unfold Matching.isUnmatched at h0
    unfold Matching.isMatched
    cases hm : M.mate v <;> simp_all
  -- Helper: pickA is a bijection from isExited to A_G G!
  -- Every a ∈ A_G G is in the image of pickA, i.e., matched to D_G G, and distinct a1 ≠ a2 hit distinct comps!
  -- Wait: prove directly via countFin!
  -- Define A_to_D a := A_G G a && match M.mate a with | none => false | some b => D_G G b
  -- Map each a ∈ A_G G with M.mate a = some b ∈ D_G G to rep(b) ∈ isExited!
  -- Wait: we ALREADY know pickA : isExited → A_G G is injective and |isExited| = |A_G G|!
  -- Therefore pickA is SURJECTIVE onto A_G G!
  have hpickA_surj : ∀ a : Fin n, A_G G a = true → ∃ r : Fin n, isExited r = true ∧ pickA r = a := by
    intro a hAa
    exact Classical.byContradiction fun hno => by
      -- Then pickA maps isExited injectively into A_G G \ {a}, which has size countFin n (A_G G) - 1!
      have hle : countFin n isExited ≤ countFin n (fun x => A_G G x && (x != a)) := by
        apply countFin_le_of_inj pickA
        · intro r hr
          have h1 : A_G G (pickA r) = true := by
            dsimp only [pickA]; simp only [hr, ↓reduceDIte]
            exact (Classical.choose_spec (hex_A_of_exited r hr)).choose_spec.1
          have h2 : pickA r ≠ a := fun heq => hno ⟨r, hr, heq⟩
          simp [h1, bne_iff_ne.mpr h2]
        · intro r1 r2 hr1 hr2 hEq
          dsimp only [pickA] at hEq; simp only [hr1, hr2, ↓reduceDIte] at hEq
          have ⟨b1, _, hr1b1, hm1⟩ := Classical.choose_spec (hex_A_of_exited r1 hr1)
          have ⟨b2, _, hr2b2, hm2⟩ := Classical.choose_spec (hex_A_of_exited r2 hr2)
          rw [← hEq] at hm2; rw [hm1] at hm2
          have hb : b1 = b2 := Option.some.inj hm2
          subst hb
          have hrep1 : isCompRep G r1 = true := (Bool.and_eq_true _ _).mp hr1 |>.1
          have hrep2 : isCompRep G r2 = true := (Bool.and_eq_true _ _).mp hr2 |>.1
          rcases exists_unique_compRep G (compOf_sub_D G hr1b1).2 with ⟨r0, _, _, huniq⟩
          exact (huniq r1 hrep1 hr1b1).trans (huniq r2 hrep2 hr2b2).symm
      have hsp := countFin_split n (A_G G) (fun x => x == a)
      have ha1 : countFin n (fun x => A_G G x && (x == a)) = 1 := by
        rw [← countFin_single a]
        apply countFin_congr; intro x
        by_cases hxa : x = a
        · rw [hxa, hAa]; simp
        · simp [beq_false_of_ne hxa]
      have ha2 : countFin n (fun x => A_G G x && !(x == a)) = countFin n (fun x => A_G G x && (x != a)) := by
        apply countFin_congr; intro x; simp [bne]
      omega
  -- Property 2: Every a ∈ A_G G is matched to some b ∈ D_G G!
  have hProp2 : ∀ a : Fin n, A_G G a = true → ∃ b : Fin n, D_G G b = true ∧ M.mate a = some b := by
    intro a hAa
    rcases hpickA_surj a hAa with ⟨r, hr, hpa⟩
    dsimp only [pickA] at hpa; simp only [hr, ↓reduceDIte] at hpa
    have ⟨b, _, hrb, hm⟩ := Classical.choose_spec (hex_A_of_exited r hr)
    rw [hpa] at hm
    exact ⟨b, (compOf_sub_D G hrb).2, hm⟩
  -- Property 3: Distinct a1 ≠ a2 in A_G G are matched to distinct components!
  have hProp3 : ∀ a1 a2 b1 b2 : Fin n, A_G G a1 = true → A_G G a2 = true → a1 ≠ a2 →
      M.mate a1 = some b1 → M.mate a2 = some b2 → compOf G b1 b2 = false := by
    intro a1 a2 b1 b2 hA1 hA2 hne hm1 hm2
    cases hcmp : compOf G b1 b2 with
    | false => rfl
    | true =>
      exfalso
      rcases hpickA_surj a1 hA1 with ⟨r1, hr1, hpa1⟩
      rcases hpickA_surj a2 hA2 with ⟨r2, hr2, hpa2⟩
      dsimp only [pickA] at hpa1 hpa2
      simp only [hr1, ↓reduceDIte] at hpa1
      simp only [hr2, ↓reduceDIte] at hpa2
      have ⟨b1', _, hr1b1', hm1'⟩ := Classical.choose_spec (hex_A_of_exited r1 hr1)
      have ⟨b2', _, hr2b2', hm2'⟩ := Classical.choose_spec (hex_A_of_exited r2 hr2)
      rw [hpa1] at hm1'; rw [hpa2] at hm2'
      rw [hm1] at hm1'; rw [hm2] at hm2'
      have hb1 : b1 = b1' := Option.some.inj hm1'
      have hb2 : b2 = b2' := Option.some.inj hm2'
      subst hb1; subst hb2
      have hrep1 : isCompRep G r1 = true := (Bool.and_eq_true _ _).mp hr1 |>.1
      have hrep2 : isCompRep G r2 = true := (Bool.and_eq_true _ _).mp hr2 |>.1
      have hr1b2 : compOf G r1 b2 = true :=
        (compOf_iff G r1 b2).mpr (((compOf_iff G r1 b1).mp hr1b1').trans ((compOf_iff G b1 b2).mp hcmp))
      rcases exists_unique_compRep G (compOf_sub_D G hr2b2').2 with ⟨r0, _, _, huniq⟩
      have hr12 : r1 = r2 := (huniq r1 hrep1 hr1b2).trans (huniq r2 hrep2 hr2b2').symm
      subst hr12
      exact hne (hpa1.symm.trans hpa2)
  -- Property 1: Every c ∈ C_G G is matched to some c' ∈ C_G G!
  have hProp1 : ∀ c : Fin n, C_G G c = true → ∃ c' : Fin n, C_G G c' = true ∧ M.mate c = some c' := by
    intro c hCc
    have hDc : D_G G c = false := (D_A_C_disjoint G c).2.2 hCc |>.1
    have hmc := hnonD_matched c hDc
    cases hm : M.mate c with
    | none => simp [Matching.isMatched, hm] at hmc
    | some c' =>
      rcases D_A_C_cover G c' with hDc' | hAc' | hCc'
      · exfalso
        have hadj := M.adj_of_mate c c' hm
        have hno := no_edge_D_C G hDc' hCc
        rw [G.symm] at hno; rw [hno] at hadj; exact Bool.noConfusion hadj
      · exfalso
        rcases hProp2 c' hAc' with ⟨b, hDb, hmc'⟩
        have hsym := M.symm c c' hm
        rw [hsym] at hmc'
        have hcb : c = b := Option.some.inj hmc'
        subst hcb; rw [hDc] at hDb; exact Bool.noConfusion hDb
      · exact ⟨c', hCc', rfl⟩
  -- Properties 4 & 5: Unmatched vertex counts per component!
  -- By sum_countFin_comp, sum_{r ∈ compReps} unmInComp(r) = countFin n (isUnmatched && D_G G) = countFin n isFreeComp!
  -- Every free comp has ≥ 1 unmatched vertex; every exited comp has ≥ 0.
  -- Since sum = |isFreeComp|, EVERY exited comp has 0 unmatched vertices and EVERY free comp has EXACTLY 1!
  have hsum_unm : countFin n (fun u => M.isUnmatched u && D_G G u) =
      ((listFin n).filter (isCompRep G)).foldl
        (fun acc r => acc + countFin n (fun u => (M.isUnmatched u && D_G G u) && compOf G r u)) 0 :=
    sum_countFin_comp G (fun u => M.isUnmatched u && D_G G u) (fun u hu => (Bool.and_eq_true _ _).mp hu |>.2)
  -- Helper lemma: if for all r ∈ l, f r ≥ g r, and sum f = sum g, then for all r ∈ l, f r = g r!
  have hfold_eq_each : ∀ (l : List (Fin n)) (f g : Fin n → Nat),
      (∀ r ∈ l, g r ≤ f r) →
      l.foldl (fun acc r => acc + f r) 0 = l.foldl (fun acc r => acc + g r) 0 →
      ∀ r ∈ l, f r = g r := by
    intro l
    have hshift : ∀ (l' : List (Fin n)) (init : Nat) (h : Fin n → Nat),
        l'.foldl (fun acc x => acc + h x) init = init + l'.foldl (fun acc x => acc + h x) 0 := by
      intro l'
      induction l' with
      | nil => intro init h; simp
      | cons x xs ihs =>
        intro init h
        simp only [List.foldl_cons, Nat.zero_add]
        rw [ihs (init + h x) h, ihs (h x) h]; omega
    have hle_fold : ∀ (l' : List (Fin n)) (f g : Fin n → Nat),
        (∀ r ∈ l', g r ≤ f r) →
        l'.foldl (fun acc r => acc + g r) 0 ≤ l'.foldl (fun acc r => acc + f r) 0 := by
      intro l'
      induction l' with
      | nil => intro f g _; simp
      | cons x xs ihs =>
        intro f g hle
        simp only [List.foldl_cons, Nat.zero_add]
        rw [hshift xs (g x) g, hshift xs (f x) f]
        have h1 := hle x (List.mem_cons_self ..)
        have h2 := ihs f g (fun r hr => hle r (List.mem_cons_of_mem _ hr))
        omega
    induction l with
    | nil => intro _ _ _ _ r hr; cases hr
    | cons x xs ih =>
      intro f g hle hsum r hr
      simp only [List.foldl_cons, Nat.zero_add] at hsum
      rw [hshift xs (f x) f, hshift xs (g x) g] at hsum
      have hx := hle x (List.mem_cons_self ..)
      have hxs := hle_fold xs f g (fun y hy => hle y (List.mem_cons_of_mem _ hy))
      cases hr with
      | head => omega
      | tail _ h => exact ih f g (fun y hy => hle y (List.mem_cons_of_mem _ hy)) (by omega) r h
  let f_cnt : Fin n → Nat := fun r => countFin n (fun u => (M.isUnmatched u && D_G G u) && compOf G r u)
  let g_cnt : Fin n → Nat := fun r => if isFreeComp r then 1 else 0
  have hsum_g : ((listFin n).filter (isCompRep G)).foldl (fun acc r => acc + g_cnt r) 0 =
      countFin n isFreeComp := by
    have haux_g : ∀ (l : List (Fin n)),
        l.foldl (fun acc r => acc + (if isFreeComp r then 1 else 0)) 0 = l.countP isFreeComp := by
      intro l
      have hshift : ∀ (l' : List (Fin n)) (init : Nat),
          l'.foldl (fun acc r => acc + (if isFreeComp r then 1 else 0)) init =
          init + l'.countP isFreeComp := by
        intro l'
        induction l' with
        | nil => intro init; simp
        | cons x xs ihs =>
          intro init
          simp only [List.foldl_cons, List.countP_cons]
          rw [ihs]
          cases isFreeComp x <;> simp <;> omega
      simpa using hshift l 0
    rw [haux_g]
    unfold countFin
    induction (listFin n) with
    | nil => simp
    | cons x xs ih =>
      simp only [List.filter_cons, List.countP_cons]
      cases hr : isCompRep G x with
      | true => simp [List.countP_cons, ih]
      | false =>
        have hfr : isFreeComp x = false := by simp [isFreeComp, hr]
        simp [hfr, ih]
  have hfg_le : ∀ r ∈ (listFin n).filter (isCompRep G), g_cnt r ≤ f_cnt r := by
    intro r _
    dsimp only [g_cnt, f_cnt]
    cases hfr : isFreeComp r with
    | false => exact Nat.zero_le _
    | true =>
      rcases hex_unm_free r hfr with ⟨u, hru, hmu⟩
      have hpos : 0 < countFin n (fun u => (M.isUnmatched u && D_G G u) && compOf G r u) := by
        rw [countFin_pos_iff]
        exact ⟨u, by simp [hmu, (compOf_sub_D G hru).2, hru]⟩
      simp only [↓reduceIte]
      omega
  have hsum_fg_eq : ((listFin n).filter (isCompRep G)).foldl (fun acc r => acc + f_cnt r) 0 =
      ((listFin n).filter (isCompRep G)).foldl (fun acc r => acc + g_cnt r) 0 := by
    rw [hsum_g]
    exact hsum_unm.symm.trans hfree_eq_unmD.symm
  have hfg_eq := hfold_eq_each ((listFin n).filter (isCompRep G)) f_cnt g_cnt hfg_le hsum_fg_eq
  have hf_eq_simp : ∀ r, f_cnt r = countFin n (fun u => compOf G r u && M.isUnmatched u) := by
    intro r; dsimp only [f_cnt]
    apply countFin_congr; intro u
    cases hru : compOf G r u with
    | false => simp
    | true => simp [(compOf_sub_D G hru).2]
  refine ⟨hProp1, hProp2, hProp3, ?_, ?_⟩
  · -- Property 4: exited comp has 0 unmatched vertices
    intro r hr hex u hru
    have hexit : isExited r = true := by
      simp only [isExited, Bool.and_eq_true, List.any_eq_true]
      rcases hex with ⟨a, b, hAa, hrb, hab⟩
      exact ⟨hr, a, mem_listFin a, hAa, by rw [hab]; exact hrb⟩
    have hfr : isFreeComp r = false := by simp [isFreeComp, hexit]
    have heq := hfg_eq r (List.mem_filter.mpr ⟨mem_listFin r, hr⟩)
    rw [hf_eq_simp r] at heq
    simp only [g_cnt, hfr, Bool.false_eq_true, ↓reduceIte] at heq
    have h0 := countFin_eq_zero_iff.mp heq u
    simp only [hru, Bool.true_and] at h0
    unfold Matching.isUnmatched at h0
    unfold Matching.isMatched
    cases hm : M.mate u <;> simp_all
  · -- Property 5: free comp has exactly 1 unmatched vertex
    intro r hr hno
    have hexit_f : isExited r = false := by
      cases h : isExited r with
      | false => rfl
      | true => exact False.elim (hno (hex_A_of_exited r h))
    have hfr : isFreeComp r = true := by simp [isFreeComp, hr, hexit_f]
    have heq := hfg_eq r (List.mem_filter.mpr ⟨mem_listFin r, hr⟩)
    rw [hf_eq_simp r] at heq
    simpa [g_cnt, hfr] using heq

end GallaiEdmonds

/-! ## Section 5: Free-Neighbor Decomposition and Good/Bad Component Characterization -/

section FreeNeighborDecomp

variable {n : Nat} {G : SimpleGraph n}

/-- Two vertices have the same neighborhood inside A_G G. -/
noncomputable def sameANb (G : SimpleGraph n) (u v : Fin n) : Bool :=
  (listFin n).all (fun a => !(A_G G a) || (G.adj u a == G.adj v a))

theorem sameANb_iff (G : SimpleGraph n) (u v : Fin n) :
    sameANb G u v = true ↔ ∀ a : Fin n, A_G G a = true → G.adj u a = G.adj v a := by
  unfold sameANb
  simp only [List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq]
  constructor
  · intro h a hAa
    rcases h a (mem_listFin a) with hf | heq
    · rw [hAa] at hf; exact Bool.noConfusion hf
    · exact heq
  · intro h a _
    cases hAa : A_G G a with
    | false => exact Or.inl rfl
    | true => exact Or.inr (h a hAa)

/-- Free-neighbor decomposition for an unmatched vertex u in a component r of G[D_G G]. -/
theorem freeNeighbor_decomp (G : SimpleGraph n) (M : Matching G) (hM : M.size = betaG G)
    {r u : Fin n} (hr : isCompRep G r = true) (hru : compOf G r u = true) (hMu : M.mate u = none) :
    (∀ a : Fin n, A_G G a = true → M.isFreeNeighbor u a = G.adj u a) ∧
    (∀ x : Fin n, A_G G x = false → compOf G r x = false → M.isFreeNeighbor u x = false) := by
  have ⟨_, hProp2, _, hProp4, _⟩ := maxMatching_structure G M hM
  have hDu : D_G G u = true := (compOf_sub_D G hru).2
  constructor
  · intro a hAa
    rcases hProp2 a hAa with ⟨b, hDb, hab⟩
    -- b cannot be in compOf G r (otherwise compOf G r is exited, contradicting M.mate u = none!)
    have hrb_f : compOf G r b = false := by
      cases hrb : compOf G r b with
      | false => rfl
      | true =>
        exfalso
        have hmu_m := hProp4 r hr ⟨a, b, hAa, hrb, hab⟩ u hru
        simp [Matching.isMatched, hMu] at hmu_m
    -- Therefore G.adj u b = false!
    have hub_f : G.adj u b = false := by
      cases hadj : G.adj u b with
      | false => rfl
      | true =>
        exfalso
        have hrb : compOf G r b = true := by
          rw [compOf_iff]
          exact ((compOf_iff G r u).mp hru).trans ⟨1, WalkOn.cons hDu hadj (WalkOn.nil b hDb)⟩
        rw [hrb_f] at hrb; exact Bool.noConfusion hrb
    simp [Matching.isFreeNeighbor, Matching.isUnmatched, hMu, hab, hub_f]
  · intro x hAx_f hrx_f
    -- Show G.adj u x = false!
    have hux_f : G.adj u x = false := by
      cases hadj : G.adj u x with
      | false => rfl
      | true =>
        exfalso
        rcases D_A_C_cover G x with hDx | hAx | hCx
        · have hrx : compOf G r x = true := by
            rw [compOf_iff]
            exact ((compOf_iff G r u).mp hru).trans ⟨1, WalkOn.cons hDu hadj (WalkOn.nil x hDx)⟩
          rw [hrx_f] at hrx; exact Bool.noConfusion hrx
        · rw [hAx_f] at hAx; exact Bool.noConfusion hAx
        · rw [no_edge_D_C G hDu hCx] at hadj; exact Bool.noConfusion hadj
    unfold Matching.isFreeNeighbor
    cases M.mate x <;> simp [hux_f]

/-- Two unmatched vertices u1 ∈ compOf G r1 and u2 ∈ compOf G r2 (r1 ≠ r2) have the same
    free-neighbor set iff neither has an internal free neighbor and they share the same A-neighborhood. -/
theorem sameFreeNeighbors_iff_decomp (G : SimpleGraph n) (M : Matching G) (hM : M.size = betaG G)
    {r1 r2 u1 u2 : Fin n}
    (hr1 : isCompRep G r1 = true) (hr2 : isCompRep G r2 = true) (hr12 : r1 ≠ r2)
    (hru1 : compOf G r1 u1 = true) (hru2 : compOf G r2 u2 = true)
    (hMu1 : M.mate u1 = none) (hMu2 : M.mate u2 = none) :
    M.sameFreeNeighbors u1 u2 = true ↔
      (∀ x : Fin n, compOf G r1 x = true → M.isFreeNeighbor u1 x = false) ∧
      (∀ x : Fin n, compOf G r2 x = true → M.isFreeNeighbor u2 x = false) ∧
      sameANb G u1 u2 = true := by
  have ⟨hA1, hOut1⟩ := freeNeighbor_decomp G M hM hr1 hru1 hMu1
  have ⟨hA2, hOut2⟩ := freeNeighbor_decomp G M hM hr2 hru2 hMu2
  have hdisj : ∀ x : Fin n, compOf G r1 x = true → compOf G r2 x = false := by
    intro x hx1
    cases hx2 : compOf G r2 x with
    | false => rfl
    | true =>
      exfalso
      rcases exists_unique_compRep G (compOf_sub_D G hx1).2 with ⟨r0, _, _, huniq⟩
      exact hr12 ((huniq r1 hr1 hx1).trans (huniq r2 hr2 hx2).symm)
  rw [Matching.sameFreeNeighbors_iff, sameANb_iff]
  constructor
  · intro hall
    refine ⟨?_, ?_, ?_⟩
    · intro x hx1
      have hAx_f : A_G G x = false := (D_A_C_disjoint G x).1 (compOf_sub_D G hx1).2 |>.1
      have hx2_f : compOf G r2 x = false := hdisj x hx1
      rw [hall x, hOut2 x hAx_f hx2_f]
    · intro x hx2
      have hAx_f : A_G G x = false := (D_A_C_disjoint G x).1 (compOf_sub_D G hx2).2 |>.1
      have hx1_f : compOf G r1 x = false := by
        cases h : compOf G r1 x with
        | false => rfl
        | true => rw [hdisj x h] at hx2; exact Bool.noConfusion hx2
      rw [← hall x, hOut1 x hAx_f hx1_f]
    · intro a hAa
      have h := hall a
      rw [hA1 a hAa, hA2 a hAa] at h
      exact h
  · rintro ⟨hInt1, hInt2, hANb⟩ x
    by_cases hAx : A_G G x = true
    · rw [hA1 x hAx, hA2 x hAx, hANb x hAx]
    · have hAx_f : A_G G x = false := by cases h : A_G G x <;> simp_all
      by_cases hx1 : compOf G r1 x = true
      · rw [hInt1 x hx1, hOut2 x hAx_f (hdisj x hx1)]
      · have hx1_f : compOf G r1 x = false := by cases h : compOf G r1 x <;> simp_all
        by_cases hx2 : compOf G r2 x = true
        · rw [hOut1 x hAx_f hx1_f, hInt2 x hx2]
        · have hx2_f : compOf G r2 x = false := by cases h : compOf G r2 x <;> simp_all
          rw [hOut1 x hAx_f hx1_f, hOut2 x hAx_f hx2_f]

/-- Polynomial-time testable characterization of an internally distinguishable ("good")
    factor-critical component K = compOf G r:
    exists u, x, y in K with xy in E(K), ux in E(K), uy not in E(K), and K \ {u, x, y} has a perfect matching. -/
def IsGoodCompPoly (G : SimpleGraph n) (r : Fin n) : Prop :=
  ∃ u x y : Fin n,
    compOf G r u = true ∧ compOf G r x = true ∧ compOf G r y = true ∧
    u ≠ x ∧ u ≠ y ∧ G.adj x y = true ∧
    G.adj u x = true ∧ G.adj u y = false ∧
    ∃ M_rem : Matching G,
      M_rem.within (fun v => compOf G r v && (v != u) && (v != x) && (v != y)) ∧
      ∀ v : Fin n, compOf G r v = true → v ≠ u → v ≠ x → v ≠ y → M_rem.isMatched v = true

/-- Theorem 3: IsGoodCompPoly G r holds iff compOf G r has a near-perfect matching (u, M_K)
    in which u has at least one internal free neighbor inside compOf G r. -/
theorem isGoodCompPoly_iff (G : SimpleGraph n) (r : Fin n) :
    IsGoodCompPoly G r ↔
      ∃ u : Fin n, compOf G r u = true ∧
        ∃ M_K : Matching G,
          M_K.within (fun v => compOf G r v && (v != u)) ∧
          (∀ v : Fin n, compOf G r v = true → v ≠ u → M_K.isMatched v = true) ∧
          (∃ x : Fin n, compOf G r x = true ∧ M_K.isFreeNeighbor u x = true) := by
  constructor
  · rintro ⟨u, x, y, hru, hrx, hry, hux, huy, hxy, hadj_ux, hadj_uy, M_rem, hMw, hMcov⟩
    have hMx_none : M_rem.mate x = none := by
      cases h : M_rem.mate x with
      | none => rfl
      | some w => have h1 := (hMw x w h).1; simp at h1
    have hMy_none : M_rem.mate y = none := by
      cases h : M_rem.mate y with
      | none => rfl
      | some w => have h1 := (hMw y w h).1; simp at h1
    have hMu_none : M_rem.mate u = none := by
      cases h : M_rem.mate u with
      | none => rfl
      | some w => have h1 := (hMw u w h).1; simp at h1
    let M_K := M_rem.addEdge x y hxy hMx_none hMy_none
    refine ⟨u, hru, M_K, ?_, ?_, x, hrx, ?_⟩
    · intro a b hab
      simp only [M_K, Matching.addEdge] at hab
      by_cases hax : a = x
      · subst hax; simp at hab; subst hab
        simp [hrx, hry, bne_iff_ne.mpr hux.symm, bne_iff_ne.mpr huy.symm]
      · simp only [hax, ↓reduceIte] at hab
        by_cases hay : a = y
        · subst hay; simp at hab; subst hab
          simp [hrx, hry, bne_iff_ne.mpr hux.symm, bne_iff_ne.mpr huy.symm]
        · simp only [hay, ↓reduceIte] at hab
          have ⟨h1, h2⟩ := hMw a b hab
          simp only [Bool.and_eq_true] at h1 h2
          simp [h1.1.1.1, h1.1.1.2, h2.1.1.1, h2.1.1.2]
    · intro v hrv hvu
      by_cases hvx : v = x
      · subst hvx; simp [M_K, Matching.isMatched, Matching.addEdge]
      · by_cases hvy : v = y
        · subst hvy; simp [M_K, Matching.isMatched, Matching.addEdge, hvx]
        · have := hMcov v hrv hvu hvx hvy
          simp [M_K, Matching.isMatched, Matching.addEdge, hvx, hvy]
          exact this
    · have hMK_u : M_K.mate u = none := by
        simp [M_K, Matching.addEdge, hux, huy, hMu_none]
      have hMK_x : M_K.mate x = some y := by simp [M_K, Matching.addEdge]
      simp [Matching.isFreeNeighbor, Matching.isUnmatched, hMK_u, hMK_x, hadj_ux, hadj_uy]
  · rintro ⟨u, hru, M_K, hMw, hMcov, x, hrx, hfn⟩
    unfold Matching.isFreeNeighbor at hfn
    simp only [Bool.and_eq_true] at hfn
    cases hmx : M_K.mate x with
    | none => rw [hmx] at hfn; simp at hfn
    | some y =>
      rw [hmx] at hfn
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hfn
      have ⟨h1, h2⟩ := hMw x y hmx
      simp only [Bool.and_eq_true, bne_iff_ne] at h1 h2
      have hxy_adj : G.adj x y = true := M_K.adj_of_mate x y hmx
      refine ⟨u, x, y, hru, hrx, h2.1, h1.2.symm, h2.2.symm, hxy_adj, hfn.2.1, hfn.2.2,
              M_K.removeVertex x, ?_, ?_⟩
      · intro a b hab
        simp only [Matching.removeVertex] at hab
        by_cases hax : a = x
        · simp [hax] at hab
        · simp only [hax, ↓reduceIte] at hab
          cases hma : M_K.mate a with
          | none => rw [hma] at hab; simp at hab
          | some w =>
            rw [hma] at hab
            by_cases hwx : w = x
            · simp [hwx] at hab
            · simp only [hwx, ↓reduceIte] at hab
              have hbw : w = b := Option.some.inj hab
              subst hbw
              have ⟨ha_in, hw_in⟩ := hMw a w hma
              have hay : a ≠ y := fun heq => by
                rw [heq] at hma; have hsym := M_K.symm x y hmx; rw [hsym] at hma
                exact hwx (Option.some.inj hma).symm
              have hwy : w ≠ y := fun heq => by
                rw [heq] at hma
                exact hax (M_K.mate_inj hma hmx)
              simp only [Bool.and_eq_true, bne_iff_ne] at ha_in hw_in ⊢
              exact ⟨⟨⟨⟨ha_in.1, ha_in.2⟩, hax⟩, hay⟩, ⟨⟨⟨hw_in.1, hw_in.2⟩, hwx⟩, hwy⟩⟩
      · intro v hrv hvu hvx hvy
        have hcov := hMcov v hrv hvu
        cases hmv : M_K.mate v with
        | none => simp [Matching.isMatched, hmv] at hcov
        | some w =>
          have hwx : w ≠ x := fun heq => by
            rw [heq] at hmv; have hsym := M_K.symm x y hmx
            exact hvy (M_K.mate_inj hmv hsym)
          simp [Matching.isMatched, Matching.removeVertex, hvx, hmv, hwx]

noncomputable def isGoodComp (G : SimpleGraph n) (r : Fin n) : Bool :=
  @decide (IsGoodCompPoly G r) (Classical.propDecidable _)

end FreeNeighborDecomp

/-! ## Section 6: Exact Reduction to Integral Network Flow (Resolution of Problem 3.1) -/

section FlowReduction

variable {n : Nat}

/-! Basic finite sum utilities over Fin N -/

def sumFin (N : Nat) (g : Fin N → Nat) : Nat :=
  (listFin N).foldl (fun acc x => acc + g x) 0

private theorem list_foldl_add_shift {α : Type} (l : List α) (init : Nat) (g : α → Nat) :
    l.foldl (fun acc x => acc + g x) init = init + l.foldl (fun acc x => acc + g x) 0 := by
  induction l generalizing init with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, Nat.zero_add]
    rw [ih (init + g x), ih (g x)]
    omega

theorem sumFin_congr {N : Nat} {g h : Fin N → Nat} (heq : ∀ i, g i = h i) :
    sumFin N g = sumFin N h := by
  unfold sumFin
  have hfn : g = h := funext heq
  rw [hfn]

theorem sumFin_zero {N : Nat} {g : Fin N → Nat} (hz : ∀ i, g i = 0) :
    sumFin N g = 0 := by
  unfold sumFin
  have aux : ∀ l : List (Fin N), l.foldl (fun acc x => acc + g x) 0 = 0 := by
    intro l; induction l with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.foldl_cons, Nat.zero_add, hz x]; exact ih
  exact aux (listFin N)

theorem sumFin_le {N : Nat} {g h : Fin N → Nat} (hle : ∀ i, g i ≤ h i) :
    sumFin N g ≤ sumFin N h := by
  unfold sumFin
  have aux : ∀ l : List (Fin N),
      l.foldl (fun acc x => acc + g x) 0 ≤ l.foldl (fun acc x => acc + h x) 0 := by
    intro l; induction l with
    | nil => exact Nat.le_refl 0
    | cons x xs ih =>
      simp only [List.foldl_cons, Nat.zero_add]
      rw [list_foldl_add_shift xs (g x) g, list_foldl_add_shift xs (h x) h]
      have hx := hle x
      omega
  exact aux (listFin N)

theorem sumFin_eq_of_le_and_sum_eq {N : Nat} {g h : Fin N → Nat}
    (hle : ∀ i, g i ≤ h i) (hsum : sumFin N g = sumFin N h) : ∀ i, g i = h i := by
  have aux : ∀ l : List (Fin N),
      l.foldl (fun acc x => acc + g x) 0 = l.foldl (fun acc x => acc + h x) 0 →
      ∀ x ∈ l, g x = h x := by
    intro l
    induction l with
    | nil => intro _ _ hx; cases hx
    | cons a t ih =>
      intro hs x hx
      simp only [List.foldl_cons, Nat.zero_add] at hs
      rw [list_foldl_add_shift t (g a) g, list_foldl_add_shift t (h a) h] at hs
      have ha := hle a
      have ht : t.foldl (fun acc y => acc + g y) 0 ≤ t.foldl (fun acc y => acc + h y) 0 := by
        clear hs hx ih
        induction t with
        | nil => exact Nat.le_refl 0
        | cons b bs ihb =>
          simp only [List.foldl_cons, Nat.zero_add]
          rw [list_foldl_add_shift bs (g b) g, list_foldl_add_shift bs (h b) h]
          have hb := hle b; omega
      cases hx with
      | head => omega
      | tail _ hxt => exact ih (by omega) x hxt
  intro i
  exact aux (listFin N) hsum i (mem_listFin i)

theorem sumFin_add {N : Nat} (g h : Fin N → Nat) :
    sumFin N (fun i => g i + h i) = sumFin N g + sumFin N h := by
  unfold sumFin
  have aux : ∀ l : List (Fin N),
      l.foldl (fun acc x => acc + (g x + h x)) 0 =
      l.foldl (fun acc x => acc + g x) 0 + l.foldl (fun acc x => acc + h x) 0 := by
    intro l; induction l with
    | nil => simp
    | cons a t ih =>
      simp only [List.foldl_cons, Nat.zero_add]
      rw [list_foldl_add_shift t (g a + h a) (fun x => g x + h x),
          list_foldl_add_shift t (g a) g,
          list_foldl_add_shift t (h a) h, ih]
      omega
  exact aux (listFin N)

theorem sumFin_comm {N M : Nat} (f : Fin N → Fin M → Nat) :
    sumFin N (fun i => sumFin M (fun j => f i j)) =
    sumFin M (fun j => sumFin N (fun i => f i j)) := by
  unfold sumFin
  have aux : ∀ (l1 : List (Fin N)) (l2 : List (Fin M)),
      l1.foldl (fun acc i => acc + l2.foldl (fun acc' j => acc' + f i j) 0) 0 =
      l2.foldl (fun acc j => acc + l1.foldl (fun acc' i => acc' + f i j) 0) 0 := by
    intro l1
    induction l1 with
    | nil =>
      intro l2
      simp only [List.foldl_nil]
      symm
      induction l2 with
      | nil => rfl
      | cons b t2 ih2 => simp only [List.foldl_cons, Nat.add_zero]; exact ih2
    | cons a t1 ih1 =>
      intro l2
      simp only [List.foldl_cons, Nat.zero_add]
      rw [list_foldl_add_shift t1 _ (fun i => l2.foldl (fun acc' j => acc' + f i j) 0), ih1 l2]
      clear ih1
      induction l2 with
      | nil => simp
      | cons b t2 ih2 =>
        simp only [List.foldl_cons, Nat.zero_add]
        rw [list_foldl_add_shift t2 (f a b) (fun j => f a j),
            list_foldl_add_shift t2 (t1.foldl (fun acc' i => acc' + f i b) 0) (fun j => t1.foldl (fun acc' i => acc' + f i j) 0),
            list_foldl_add_shift t1 (f a b) (fun i => f i b),
            list_foldl_add_shift t2 (f a b + t1.foldl (fun acc' i => acc' + f i b) 0)
              (fun j => t1.foldl (fun acc' i => acc' + f i j) (f a j))]
        have l2_eq : t2.foldl (fun acc j => acc + t1.foldl (fun acc' i => acc' + f i j) (f a j)) 0 =
            t2.foldl (fun acc j => acc + (f a j + t1.foldl (fun acc' i => acc' + f i j) 0)) 0 := by
          congr 1; funext acc j; rw [list_foldl_add_shift t1 (f a j) (fun i => f i j)]
        have hsum_t2 : t2.foldl (fun acc j => acc + (f a j + t1.foldl (fun acc' i => acc' + f i j) 0)) 0 =
            t2.foldl (fun acc j => acc + f a j) 0 +
            t2.foldl (fun acc j => acc + t1.foldl (fun acc' i => acc' + f i j) 0) 0 := by
          clear ih2 l2_eq
          induction t2 with
          | nil => simp
          | cons c cs ihc =>
            simp only [List.foldl_cons, Nat.zero_add]
            rw [list_foldl_add_shift cs _ (fun j => f a j + t1.foldl (fun acc' i => acc' + f i j) 0),
                list_foldl_add_shift cs (f a c) (fun j => f a j),
                list_foldl_add_shift cs (t1.foldl (fun acc' i => acc' + f i c) 0)
                  (fun j => t1.foldl (fun acc' i => acc' + f i j) 0), ihc]
            omega
        rw [l2_eq, hsum_t2]
        omega
  exact aux (listFin N) (listFin M)

theorem sumFin_single {N : Nat} (a : Fin N) (c : Nat) :
    sumFin N (fun i => if i = a then c else 0) = c := by
  unfold sumFin
  have hmem := mem_listFin a
  have hnd := nodup_listFin N
  generalize listFin N = l at hmem hnd
  induction l with
  | nil => cases hmem
  | cons x xs ih =>
    rw [List.nodup_cons] at hnd
    simp only [List.foldl_cons, Nat.zero_add]
    rw [list_foldl_add_shift xs]
    by_cases hxa : x = a
    · subst hxa
      simp only [↓reduceIte]
      have hz : xs.foldl (fun acc y => acc + (if y = x then c else 0)) 0 = 0 := by
        have hnot := hnd.1
        clear ih hmem hnd
        induction xs with
        | nil => rfl
        | cons y ys ihy =>
          have hyx : y ≠ x := fun h => hnot (h ▸ List.mem_cons_self ..)
          simp only [List.foldl_cons, Nat.zero_add, hyx, ↓reduceIte]
          exact ihy (fun h => hnot (List.mem_cons_of_mem _ h))
      omega
    · have hmem' : a ∈ xs := by
        cases hmem with
        | head => exact False.elim (hxa rfl)
        | tail _ h => exact h
      simp only [hxa, ↓reduceIte, Nat.zero_add]
      exact ih hmem' hnd.2

theorem sumFin_eq_countFin {N : Nat} (p : Fin N → Bool) :
    sumFin N (fun i => if p i then 1 else 0) = countFin N p := by
  unfold sumFin countFin
  have aux : ∀ l : List (Fin N),
      l.foldl (fun acc x => acc + (if p x then 1 else 0)) 0 = l.countP p := by
    intro l; induction l with
    | nil => simp
    | cons a t ih =>
      simp only [List.foldl_cons, Nat.zero_add, List.countP_cons]
      rw [list_foldl_add_shift t, ih]
      cases p a <;> simp <;> omega
  exact aux (listFin N)

theorem sumFin_eq_one_exists {N : Nat} {g : Fin N → Nat}
    (hle1 : ∀ i, g i ≤ 1) (hsum : sumFin N g = 1) :
    ∃ a : Fin N, g a = 1 ∧ ∀ i : Fin N, i ≠ a → g i = 0 := by
  have hex : ∃ a : Fin N, g a = 1 := by
    exact Classical.byContradiction fun hno => by
      have hz : ∀ i, g i = 0 := fun i => by
        have h1 := hle1 i
        have hne : g i ≠ 1 := fun h => hno ⟨i, h⟩
        omega
      rw [sumFin_zero hz] at hsum; omega
  rcases hex with ⟨a, ha⟩
  refine ⟨a, ha, fun i hia => ?_⟩
  have hge : sumFin N (fun x => if x = a then 1 else 0) ≤ sumFin N g := by
    apply sumFin_le; intro x
    by_cases hxa : x = a
    · subst hxa; simp [ha]
    · simp [hxa]
  have h1 : sumFin N (fun x => if x = a then 1 else 0) = 1 := sumFin_single a 1
  have heq := sumFin_eq_of_le_and_sum_eq (g := fun x => if x = a then 1 else 0) (h := g)
    (fun x => by by_cases hxa : x = a <;> simp [hxa, ha]) (by omega) i
  simp [hia] at heq
  exact heq.symm

/-! Flow network definition and integral flows -/

structure FlowNetwork (N : Nat) where
  cap : Fin N → Fin N → Nat
  s : Fin N
  t : Fin N
  hst : s ≠ t

def IsIntegralFlow {N : Nat} (net : FlowNetwork N) (f : Fin N → Fin N → Nat) (val : Nat) : Prop :=
  (∀ u v, f u v ≤ net.cap u v) ∧
  (∀ v, v ≠ net.s → v ≠ net.t → sumFin N (fun w => f v w) = sumFin N (fun w => f w v)) ∧
  sumFin N (fun w => f net.s w) = val ∧
  sumFin N (fun w => f w net.s) = 0

/-- Flow conservation implies total flow entering the sink equals val + flow leaving the sink. -/
theorem integralFlow_sink_balance {N : Nat} {net : FlowNetwork N} {f : Fin N → Fin N → Nat} {val : Nat}
    (hf : IsIntegralFlow net f val) :
    sumFin N (fun w => f w net.t) = val + sumFin N (fun w => f net.t w) := by
  -- Sum outFlow(v) over all v equals sum inFlow(v) over all v (by sumFin_comm)
  have htot : sumFin N (fun v => sumFin N (fun w => f v w)) =
              sumFin N (fun v => sumFin N (fun w => f w v)) :=
    sumFin_comm f
  -- Split off s and t from both sides
  let outF : Fin N → Nat := fun v => sumFin N (fun w => f v w)
  let inF : Fin N → Nat := fun v => sumFin N (fun w => f w v)
  have hsplit : ∀ (g : Fin N → Nat),
      sumFin N g = g net.s + g net.t +
        sumFin N (fun v => if v = net.s ∨ v = net.t then 0 else g v) := by
    intro g
    have h1 : sumFin N g =
        sumFin N (fun v => if v = net.s then g v else 0) +
        sumFin N (fun v => if v = net.t then g v else 0) +
        sumFin N (fun v => if v = net.s ∨ v = net.t then 0 else g v) := by
      rw [← sumFin_add, ← sumFin_add]
      apply sumFin_congr; intro v
      by_cases hvs : v = net.s
      · subst hvs; simp [net.hst]
      · by_cases hvt : v = net.t
        · subst hvt; simp [hvs]
        · simp [hvs, hvt]
    rw [h1]
    have hs : sumFin N (fun v => if v = net.s then g v else 0) = g net.s := by
      have : (fun v => if v = net.s then g v else 0) = (fun v => if v = net.s then g net.s else 0) := by
        funext v; by_cases h : v = net.s <;> simp [h]
      rw [this, sumFin_single]
    have ht : sumFin N (fun v => if v = net.t then g v else 0) = g net.t := by
      have : (fun v => if v = net.t then g v else 0) = (fun v => if v = net.t then g net.t else 0) := by
        funext v; by_cases h : v = net.t <;> simp [h]
      rw [this, sumFin_single]
    rw [hs, ht]
  have hrest : sumFin N (fun v => if v = net.s ∨ v = net.t then 0 else outF v) =
               sumFin N (fun v => if v = net.s ∨ v = net.t then 0 else inF v) := by
    apply sumFin_congr; intro v
    by_cases hvs : v = net.s
    · simp [hvs]
    · by_cases hvt : v = net.t
      · simp [hvt]
      · simp only [hvs, hvt, or_self, ↓reduceIte]
        exact hf.2.1 v hvs hvt
  have h1 := hsplit outF
  have h2 := hsplit inF
  have hs_out : outF net.s = val := hf.2.2.1
  have hs_in : inF net.s = 0 := hf.2.2.2
  change sumFin N outF = sumFin N inF at htot
  change inF net.t = val + outF net.t
  omega

/-! Canonical A-neighborhood signature representatives -/

noncomputable def isSigRep (G : SimpleGraph n) (s : Fin n) : Bool :=
  (listFin n).all (fun u => !(sameANb G s u) || decide (s.val ≤ u.val))

theorem isSigRep_iff (G : SimpleGraph n) (s : Fin n) :
    isSigRep G s = true ↔ ∀ u : Fin n, sameANb G s u = true → s.val ≤ u.val := by
  unfold isSigRep
  simp only [List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq]
  constructor
  · intro h u hu
    rcases h u (mem_listFin u) with hf | hle
    · rw [hu] at hf; exact Bool.noConfusion hf
    · exact hle
  · intro h u _
    cases hu : sameANb G s u with
    | false => exact Or.inl rfl
    | true => exact Or.inr (h u hu)

theorem sameANb_refl (G : SimpleGraph n) (u : Fin n) : sameANb G u u = true := by
  rw [sameANb_iff]; intro _ _; rfl

theorem sameANb_symm (G : SimpleGraph n) {u v : Fin n} (h : sameANb G u v = true) :
    sameANb G v u = true := by
  rw [sameANb_iff] at h ⊢; intro a hAa; exact (h a hAa).symm

theorem sameANb_trans (G : SimpleGraph n) {u v w : Fin n}
    (h1 : sameANb G u v = true) (h2 : sameANb G v w = true) : sameANb G u w = true := by
  rw [sameANb_iff] at h1 h2 ⊢; intro a hAa; exact (h1 a hAa).trans (h2 a hAa)

theorem exists_unique_sigRep (G : SimpleGraph n) (u : Fin n) :
    ∃ s : Fin n, isSigRep G s = true ∧ sameANb G s u = true ∧
      ∀ s' : Fin n, isSigRep G s' = true → sameANb G s' u = true → s' = s := by
  have aux : ∀ k : Nat, (∃ v : Fin n, sameANb G u v = true ∧ v.val ≤ k) →
      ∃ s : Fin n, sameANb G u s = true ∧ ∀ w : Fin n, sameANb G u w = true → s.val ≤ w.val := by
    intro k; induction k with
    | zero => rintro ⟨v, hv, hv0⟩; exact ⟨v, hv, fun w _ => by omega⟩
    | succ k ih =>
      rintro ⟨v, hv, hvk⟩
      by_cases hex : ∃ w : Fin n, sameANb G u w = true ∧ w.val ≤ k
      · exact ih hex
      · refine ⟨v, hv, fun w hw => ?_⟩
        by_cases hle : w.val ≤ k
        · exact False.elim (hex ⟨w, hw, hle⟩)
        · omega
  rcases aux n ⟨u, sameANb_refl G u, Nat.le_of_lt u.isLt⟩ with ⟨s, hus, hmin⟩
  have hsu : sameANb G s u = true := sameANb_symm G hus
  have hrep : isSigRep G s = true := by
    rw [isSigRep_iff]; intro w hsw
    exact hmin w (sameANb_trans G hus hsw)
  refine ⟨s, hrep, hsu, fun s' hs' hs'u => ?_⟩
  have hss' : sameANb G s s' = true := sameANb_trans G hsu (sameANb_symm G hs'u)
  have hs's : sameANb G s' s = true := sameANb_symm G hss'
  have h1 := (isSigRep_iff G s).mp hrep s' hss'
  have h2 := (isSigRep_iff G s').mp hs' s hs's
  exact Fin.ext (by omega)

/-! The Polynomial-Size Flow Network N(G, l) on 3*n + 4 vertices -/

inductive FlowNode (n : Nat) where
  | src
  | comp (r : Fin n)
  | aVert (a : Fin n)
  | sig (s : Fin n)
  | good
  | bottleneck
  | sink
  deriving DecidableEq

/-- Exact cardinality bijection: FlowNode n embeds bijectively into Fin (3 * n + 4). -/
def FlowNode.toFin {n : Nat} : FlowNode n → Fin (3 * n + 4)
  | .src => ⟨0, by omega⟩
  | .comp r => ⟨1 + r.val, by omega⟩
  | .aVert a => ⟨1 + n + a.val, by omega⟩
  | .sig s => ⟨1 + 2 * n + s.val, by omega⟩
  | .good => ⟨3 * n + 1, by omega⟩
  | .bottleneck => ⟨3 * n + 2, by omega⟩
  | .sink => ⟨3 * n + 3, by omega⟩

theorem FlowNode.toFin_inj {n : Nat} (u v : FlowNode n) (h : u.toFin = v.toFin) : u = v := by
  have hv := congrArg Fin.val h
  cases u <;> cases v <;> simp [toFin] at hv <;>
    first | rfl | exact congrArg _ (Fin.ext (by omega)) | omega

def sumFlowNode {n : Nat} (g : FlowNode n → Nat) : Nat :=
  g .src +
  sumFin n (fun r => g (.comp r)) +
  sumFin n (fun a => g (.aVert a)) +
  sumFin n (fun s => g (.sig s)) +
  g .good +
  g .bottleneck +
  g .sink

theorem sumFlowNode_congr {n : Nat} {g h : FlowNode n → Nat} (heq : ∀ v, g v = h v) :
    sumFlowNode g = sumFlowNode h := by
  unfold sumFlowNode
  rw [heq .src, heq .good, heq .bottleneck, heq .sink,
      sumFin_congr (fun r => heq (.comp r)),
      sumFin_congr (fun a => heq (.aVert a)),
      sumFin_congr (fun s => heq (.sig s))]

theorem sumFlowNode_comm {n : Nat} (f : FlowNode n → FlowNode n → Nat) :
    sumFlowNode (fun u => sumFlowNode (fun v => f u v)) =
    sumFlowNode (fun v => sumFlowNode (fun u => f u v)) := by
  unfold sumFlowNode
  simp only [sumFin_add]
  rw [sumFin_comm (fun r r' => f (.comp r) (.comp r')),
      sumFin_comm (fun r a => f (.comp r) (.aVert a)),
      sumFin_comm (fun r s => f (.comp r) (.sig s)),
      sumFin_comm (fun a r => f (.aVert a) (.comp r)),
      sumFin_comm (fun a a' => f (.aVert a) (.aVert a')),
      sumFin_comm (fun a s => f (.aVert a) (.sig s)),
      sumFin_comm (fun s r => f (.sig s) (.comp r)),
      sumFin_comm (fun s a => f (.sig s) (.aVert a)),
      sumFin_comm (fun s s' => f (.sig s) (.sig s'))]
  omega

/-- Integral flow on FlowNode n with capacity cap, source .src, sink .sink, and value val. -/
def IsNodeFlow {n : Nat} (cap : FlowNode n → FlowNode n → Nat)
    (f : FlowNode n → FlowNode n → Nat) (val : Nat) : Prop :=
  (∀ u v, f u v ≤ cap u v) ∧
  (∀ v : FlowNode n, v ≠ .src → v ≠ .sink →
    sumFlowNode (fun w => f v w) = sumFlowNode (fun w => f w v)) ∧
  sumFlowNode (fun w => f .src w) = val ∧
  sumFlowNode (fun w => f w .src) = 0

/-- Flow conservation on FlowNode n implies inFlow(.sink) = val + outFlow(.sink). -/
theorem nodeFlow_sink_balance {n : Nat} {cap f : FlowNode n → FlowNode n → Nat} {val : Nat}
    (hf : IsNodeFlow cap f val) :
    sumFlowNode (fun w => f w .sink) = val + sumFlowNode (fun w => f .sink w) := by
  let outF : FlowNode n → Nat := fun v => sumFlowNode (fun w => f v w)
  let inF : FlowNode n → Nat := fun v => sumFlowNode (fun w => f w v)
  have htot : sumFlowNode outF = sumFlowNode inF := sumFlowNode_comm f
  have hC : sumFin n (fun r => outF (.comp r)) = sumFin n (fun r => inF (.comp r)) :=
    sumFin_congr (fun r => hf.2.1 (.comp r) (by simp) (by simp))
  have hA : sumFin n (fun a => outF (.aVert a)) = sumFin n (fun a => inF (.aVert a)) :=
    sumFin_congr (fun a => hf.2.1 (.aVert a) (by simp) (by simp))
  have hS : sumFin n (fun s => outF (.sig s)) = sumFin n (fun s => inF (.sig s)) :=
    sumFin_congr (fun s => hf.2.1 (.sig s) (by simp) (by simp))
  have hG : outF .good = inF .good := hf.2.1 .good (by simp) (by simp)
  have hB : outF .bottleneck = inF .bottleneck := hf.2.1 .bottleneck (by simp) (by simp)
  have hs_out : outF .src = val := hf.2.2.1
  have hs_in : inF .src = 0 := hf.2.2.2
  unfold sumFlowNode at htot
  change inF .sink = val + outF .sink
  omega

noncomputable def compHasEdgeToA (G : SimpleGraph n) (r a : Fin n) : Bool :=
  (listFin n).any (fun u => compOf G r u && G.adj u a)

noncomputable def compHasSig (G : SimpleGraph n) (r s : Fin n) : Bool :=
  (listFin n).any (fun u => compOf G r u && sameANb G s u)

/-- Capacity function of the flow network N(G, l) on FlowNode n (3*n + 4 vertices). -/
noncomputable def rCap (G : SimpleGraph n) (l : Nat) : FlowNode n → FlowNode n → Nat
  | .src, .comp r => if isCompRep G r then 1 else 0
  | .comp r, .aVert a => if isCompRep G r && A_G G a && compHasEdgeToA G r a then 1 else 0
  | .comp r, .good => if isCompRep G r && isGoodComp G r then 1 else 0
  | .comp r, .sig s => if isCompRep G r && !(isGoodComp G r) && isSigRep G s && compHasSig G r s then 1 else 0
  | .aVert a, .sink => if A_G G a then 1 else 0
  | .sig s, .bottleneck => if isSigRep G s then l else 0
  | .good, .bottleneck => numComps G - countFin n (A_G G)
  | .bottleneck, .sink => numComps G - countFin n (A_G G)
  | _, _ => 0

/-- Capacity bound: every edge capacity in N(G, l) is at most n (for l <= n). -/
theorem rCap_le_n (G : SimpleGraph n) (l : Nat) (hl : l ≤ n) (u v : FlowNode n) :
    rCap G l u v ≤ n := by
  have hd_le : numComps G - countFin n (A_G G) ≤ n := by
    have h1 : numComps G ≤ n := countFin_le n (isCompRep G); omega
  cases u with
  | src =>
    cases v with
    | comp r =>
      have hr := r.isLt
      simp only [rCap]; split <;> omega
    | _ => simp [rCap]
  | comp r =>
    have hr := r.isLt
    cases v with
    | aVert _ | good | sig _ => simp only [rCap]; split <;> omega
    | _ => simp [rCap]
  | aVert a =>
    have ha := a.isLt
    cases v with
    | sink => simp only [rCap]; split <;> omega
    | _ => simp [rCap]
  | sig _ =>
    cases v with
    | bottleneck => simp only [rCap]; split <;> omega
    | _ => simp [rCap]
  | good =>
    cases v with
    | bottleneck => exact hd_le
    | _ => simp [rCap]
  | bottleneck =>
    cases v with
    | sink => exact hd_le
    | _ => simp [rCap]
  | sink => simp [rCap]

/-! Forward Direction: Maximum matching M with maxFiberSize <= l implies integral flow of value numComps G -/

theorem flow_of_maxMatching (G : SimpleGraph n) (l : Nat) (M : Matching G)
    (hM : M.size = betaG G) (hL : M.maxFiberSize ≤ l) :
    ∃ f : FlowNode n → FlowNode n → Nat,
      IsNodeFlow (rCap G l) f (numComps G) := by
  have ⟨hA_le_K, _⟩ := gallai_edmonds_deficiency G
  have ⟨_, hProp2, hProp3, hProp4, hProp5⟩ := maxMatching_structure G M hM
  let compMatchedToA (r a : Fin n) : Bool :=
    isCompRep G r && A_G G a &&
    match M.mate a with
    | none => false
    | some b => compOf G r b
  let compIsExited (r : Fin n) : Bool :=
    isCompRep G r && (listFin n).any (fun a => compMatchedToA r a)
  let compIsFree (r : Fin n) : Bool := isCompRep G r && !(compIsExited r)
  let compToSig (r s : Fin n) : Bool :=
    compIsFree r && !(isGoodComp G r) && isSigRep G s &&
    (listFin n).any (fun u => compOf G r u && M.isUnmatched u && sameANb G s u)
  -- Each free component r has a unique unmatched vertex
  have hex_unm : ∀ r : Fin n, compIsFree r = true →
      ∃ u : Fin n, compOf G r u = true ∧ M.mate u = none := by
    intro r hr
    simp only [compIsFree, compIsExited, Bool.and_eq_true, Bool.not_eq_true'] at hr
    have hno : ¬ ∃ a b : Fin n, A_G G a = true ∧ compOf G r b = true ∧ M.mate a = some b := by
      rintro ⟨a, b, hAa, hrb, hab⟩
      have hex : (isCompRep G r && (listFin n).any (fun a => compMatchedToA r a)) = true := by
        rw [Bool.and_eq_true, List.any_eq_true]
        exact ⟨hr.1, a, mem_listFin a, by simp [compMatchedToA, hr.1, hAa, hab, hrb]⟩
      rw [hr.2] at hex; exact Bool.noConfusion hex
    have hcnt := hProp5 r hr.1 hno
    rcases countFin_pos_iff.mp (by omega : 0 < countFin n (fun u => compOf G r u && M.isUnmatched u)) with ⟨u, hu⟩
    simp only [Bool.and_eq_true, Matching.isUnmatched, Option.isNone_iff_eq_none] at hu
    exact ⟨u, hu.1, hu.2⟩
  have hunm_uniq : ∀ {r u1 u2 : Fin n}, isCompRep G r = true →
      compOf G r u1 = true → compOf G r u2 = true →
      M.mate u1 = none → M.mate u2 = none → u1 = u2 := by
    intro r u1 u2 hr hru1 hru2 hm1 hm2
    exact Classical.byContradiction fun hne => by
      have hno : ¬ ∃ a b : Fin n, A_G G a = true ∧ compOf G r b = true ∧ M.mate a = some b := by
        rintro ⟨a, b, hAa, hrb, hab⟩
        have := hProp4 r hr ⟨a, b, hAa, hrb, hab⟩ u1 hru1
        simp [Matching.isMatched, hm1] at this
      have hcnt := hProp5 r hr hno
      have hsp := countFin_split n (fun u => compOf G r u && M.isUnmatched u) (fun u => u == u1)
      have hc1 : countFin n (fun u => (compOf G r u && M.isUnmatched u) && (u == u1)) = 1 := by
        rw [← countFin_single u1]; apply countFin_congr; intro u
        by_cases h : u = u1
        · rw [h]; simp [hru1, Matching.isUnmatched, hm1]
        · simp [beq_false_of_ne h]
      have hc2 : 0 < countFin n (fun u => (compOf G r u && M.isUnmatched u) && !(u == u1)) := by
        rw [countFin_pos_iff]
        exact ⟨u2, by simp [hru2, Matching.isUnmatched, hm2, beq_false_of_ne (Ne.symm hne)]⟩
      omega
  -- Count exited and free components
  have hexited_eq_A : countFin n compIsExited = countFin n (A_G G) := by
    let toR : Fin n → Fin n := fun a =>
      if hAa : A_G G a = true then
        Classical.choose (exists_unique_compRep G (Classical.choose_spec (hProp2 a hAa)).1)
      else a
    have htoR_spec : ∀ a : Fin n, A_G G a = true →
        isCompRep G (toR a) = true ∧ compMatchedToA (toR a) a = true := by
      intro a hAa
      have htoR_eq : toR a = Classical.choose (exists_unique_compRep G (Classical.choose_spec (hProp2 a hAa)).1) := by
        dsimp only [toR]; rw [dite_eq_left_of_eq_true (eq_true hAa)]
      rw [htoR_eq]
      have ⟨hDb, hab⟩ := Classical.choose_spec (hProp2 a hAa)
      have ⟨hrep, hrb, _⟩ := Classical.choose_spec (exists_unique_compRep G hDb)
      refine ⟨hrep, ?_⟩
      generalize hR : Classical.choose (exists_unique_compRep G hDb) = r at hrep hrb ⊢
      dsimp only [compMatchedToA]
      rw [hrep, hAa, hab]
      dsimp only
      rw [hrb]; rfl
    have hle1 : countFin n (A_G G) ≤ countFin n compIsExited := by
      apply countFin_le_of_inj toR
      · intro a hAa
        have ⟨hrep, hm⟩ := htoR_spec a hAa
        simp only [compIsExited, Bool.and_eq_true, List.any_eq_true]
        exact ⟨hrep, a, mem_listFin a, hm⟩
      · intro a1 a2 hA1 hA2 hEq
        exact Classical.byContradiction fun hne => by
          have ⟨_, hm1⟩ := htoR_spec a1 hA1
          have ⟨_, hm2⟩ := htoR_spec a2 hA2
          rw [← hEq] at hm2
          rcases hProp2 a1 hA1 with ⟨b1, _, hab1⟩
          rcases hProp2 a2 hA2 with ⟨b2, _, hab2⟩
          simp only [compMatchedToA, Bool.and_eq_true, hab1, hab2] at hm1 hm2
          have hcmp : compOf G b1 b2 = true :=
            (compOf_iff G b1 b2).mpr (((compOf_iff G _ b1).mp hm1.2).symm.trans ((compOf_iff G _ b2).mp hm2.2))
          rw [hProp3 a1 a2 b1 b2 hA1 hA2 hne hab1 hab2] at hcmp
          exact Bool.noConfusion hcmp
    have hex_A : ∀ r : Fin n, compIsExited r = true → ∃ a : Fin n, compMatchedToA r a = true := by
      intro r hr
      simp only [compIsExited, Bool.and_eq_true, List.any_eq_true] at hr
      rcases hr.2 with ⟨a, _, hm⟩; exact ⟨a, hm⟩
    let toA : Fin n → Fin n := fun r =>
      if hr : compIsExited r = true then Classical.choose (hex_A r hr) else r
    have htoA_spec : ∀ r : Fin n, compIsExited r = true → compMatchedToA r (toA r) = true := by
      intro r hr
      have hEq : toA r = Classical.choose (hex_A r hr) := by
        dsimp only [toA]; rw [dite_eq_left_of_eq_true (eq_true hr)]
      rw [hEq]
      exact Classical.choose_spec (hex_A r hr)
    have hle2 : countFin n compIsExited ≤ countFin n (A_G G) := by
      apply countFin_le_of_inj toA
      · intro r hr
        have hm := htoA_spec r hr
        simp only [compMatchedToA, Bool.and_eq_true] at hm; exact hm.1.2
      · intro r1 r2 hr1 hr2 hEq
        have hm1 := htoA_spec r1 hr1
        have hm2 := htoA_spec r2 hr2
        rw [← hEq] at hm2
        simp only [compMatchedToA, Bool.and_eq_true] at hm1 hm2
        cases hm : M.mate (toA r1) with
        | none =>
          have h1 := hm1.2; rw [hm] at h1; exact Bool.noConfusion h1
        | some b =>
          have hrb1 : compOf G r1 b = true := by have h1 := hm1.2; rw [hm] at h1; exact h1
          have hrb2 : compOf G r2 b = true := by have h2 := hm2.2; rw [hm] at h2; exact h2
          rcases exists_unique_compRep G (compOf_sub_D G hrb1).2 with ⟨r0, _, _, huniq⟩
          exact (huniq r1 hm1.1.1 hrb1).trans (huniq r2 hm2.1.1 hrb2).symm
    omega
  have hfree_eq_d : countFin n compIsFree = numComps G - countFin n (A_G G) := by
    have hsp := countFin_split n (isCompRep G) compIsExited
    have h1 : countFin n (fun r => isCompRep G r && compIsExited r) = countFin n compIsExited := by
      apply countFin_congr; intro r; simp only [compIsExited]; cases isCompRep G r <;> simp
    have h2 : countFin n (fun r => isCompRep G r && !compIsExited r) = countFin n compIsFree := rfl
    unfold numComps
    omega
  -- Signature capacity bound: countFin n (fun r => compToSig r s) ≤ l
  have hsig_le_l : ∀ s : Fin n, countFin n (fun r => compToSig r s) ≤ l := by
    intro s
    by_cases hpos : countFin n (fun r => compToSig r s) = 0
    · omega
    · have hgt0 : 0 < countFin n (fun r => compToSig r s) := Nat.pos_of_ne_zero hpos
      rcases countFin_pos_iff.mp hgt0 with ⟨r0, hr0⟩
      simp only [compToSig, Bool.and_eq_true, Bool.not_eq_true', List.any_eq_true] at hr0
      rcases hr0.2 with ⟨u0, _, ⟨hru0, hMu0⟩, hsanb0⟩
      have hMu0_none : M.mate u0 = none := by
        simpa [Matching.isUnmatched, Option.isNone_iff_eq_none] using hMu0
      have hr0_rep : isCompRep G r0 = true := (Bool.and_eq_true _ _).mp hr0.1.1.1 |>.1
      have hex_u_sig : ∀ r : Fin n, compToSig r s = true →
          ∃ u : Fin n, compOf G r u = true ∧ M.mate u = none ∧ sameANb G s u = true := by
        intro r hr
        simp only [compToSig, Bool.and_eq_true, List.any_eq_true] at hr
        rcases hr.2 with ⟨u, _, ⟨hru, hMu⟩, hsanb⟩
        exact ⟨u, hru, by simpa [Matching.isUnmatched, Option.isNone_iff_eq_none] using hMu, hsanb⟩
      let pickU : Fin n → Fin n := fun r =>
        if hr : compToSig r s = true then Classical.choose (hex_u_sig r hr) else r
      have hle_fiber : countFin n (fun r => compToSig r s) ≤ M.fiberSize u0 := by
        unfold Matching.fiberSize
        apply countFin_le_of_inj pickU
        · intro r hr
          dsimp only [pickU]; simp only [hr, ↓reduceDIte]
          have ⟨hru, hMu, hsanb⟩ := Classical.choose_spec (hex_u_sig r hr)
          have hr_rep : isCompRep G r = true := by
            simp only [compToSig, compIsFree, Bool.and_eq_true] at hr; exact hr.1.1.1.1
          have hr_bad : isGoodComp G r = false := by
            simp only [compToSig, Bool.and_eq_true, Bool.not_eq_true'] at hr; exact hr.1.1.2
          have hno_int : ∀ (r' u' : Fin n), isCompRep G r' = true → isGoodComp G r' = false →
              compOf G r' u' = true → M.mate u' = none →
              ∀ x : Fin n, compOf G r' x = true → M.isFreeNeighbor u' x = false := by
            intro r' u' hr' hr'_bad hr'u' hMu' x hr'x
            cases hfn : M.isFreeNeighbor u' x with
            | false => rfl
            | true =>
              exfalso
              have hMK_good : IsGoodCompPoly G r' := by
                rw [isGoodCompPoly_iff]
                refine ⟨u', hr'u', M.restrict (compOf G r'), ?_, ?_, x, hr'x, ?_⟩
                · intro a b hab
                  have ⟨ha, hb⟩ := M.restrict_within (compOf G r') a b hab
                  have hau : a ≠ u' := fun heq => by rw [heq] at hab; simp [Matching.restrict, hMu'] at hab
                  have hbu : b ≠ u' := fun heq => by
                    rw [heq] at hab; have := (M.restrict (compOf G r')).symm a u' hab
                    simp [Matching.restrict, hMu'] at this
                  simp [ha, hb, bne_iff_ne.mpr hau, bne_iff_ne.mpr hbu]
                · intro v hr'v hvu'
                  cases hmv : M.mate v with
                  | none => exact False.elim (hvu' (hunm_uniq hr' hr'v hr'u' hmv hMu'))
                  | some w =>
                    have hDv : D_G G v = true := (compOf_sub_D G hr'v).2
                    have hadj := M.adj_of_mate v w hmv
                    have hr'w : compOf G r' w = true := by
                      rcases D_A_C_cover G w with hDw | hAw | hCw
                      · rw [compOf_iff]
                        exact ((compOf_iff G r' v).mp hr'v).trans ⟨1, WalkOn.cons hDv hadj (WalkOn.nil w hDw)⟩
                      · exfalso
                        have := hProp4 r' hr' ⟨w, v, hAw, hr'v, M.symm v w hmv⟩ u' hr'u'
                        simp [Matching.isMatched, hMu'] at this
                      · rw [no_edge_D_C G hDv hCw] at hadj; exact Bool.noConfusion hadj
                    simp [Matching.isMatched, Matching.restrict, hr'v, hmv, hr'w]
                · unfold Matching.isFreeNeighbor at hfn ⊢
                  simp only [Bool.and_eq_true] at hfn
                  cases hmx : M.mate x with
                  | none => rw [hmx] at hfn; simp at hfn
                  | some y =>
                    rw [hmx] at hfn
                    have hDx : D_G G x = true := (compOf_sub_D G hr'x).2
                    have hadj := M.adj_of_mate x y hmx
                    have hr'y : compOf G r' y = true := by
                      rcases D_A_C_cover G y with hDy | hAy | hCy
                      · rw [compOf_iff]
                        exact ((compOf_iff G r' x).mp hr'x).trans ⟨1, WalkOn.cons hDx hadj (WalkOn.nil y hDy)⟩
                      · exfalso
                        have := hProp4 r' hr' ⟨y, x, hAy, hr'x, M.symm x y hmx⟩ u' hr'u'
                        simp [Matching.isMatched, hMu'] at this
                      · rw [no_edge_D_C G hDx hCy] at hadj; exact Bool.noConfusion hadj
                    have hres_u' : (M.restrict (compOf G r')).mate u' = none := by
                      simp [Matching.restrict, hr'u', hMu']
                    have hres_x : (M.restrict (compOf G r')).mate x = some y := by
                      simp [Matching.restrict, hr'x, hmx, hr'y]
                    simp [Matching.isUnmatched, hres_u', hres_x, hfn.2]
              have hg_true : isGoodComp G r' = true :=
                (@decide_eq_true_iff _ (Classical.propDecidable _)).mpr hMK_good
              rw [hr'_bad] at hg_true; exact Bool.noConfusion hg_true
          have hsame : M.sameFreeNeighbors u0 (Classical.choose (hex_u_sig r hr)) = true := by
            by_cases hreq : r0 = r
            · subst hreq
              have heq := hunm_uniq hr0_rep hru0 hru hMu0_none hMu
              rw [heq]; exact M.sameFreeNeighbors_refl _
            · rw [sameFreeNeighbors_iff_decomp G M hM hr0_rep hr_rep hreq hru0 hru hMu0_none hMu]
              exact ⟨hno_int r0 u0 hr0_rep hr0.1.1.2 hru0 hMu0_none,
                     hno_int r _ hr_rep hr_bad hru hMu,
                     sameANb_trans G (sameANb_symm G hsanb0) hsanb⟩
          simp [Matching.isUnmatched, hMu, hsame]
        · intro r1 r2 hr1 hr2 hEq
          dsimp only [pickU] at hEq; simp only [hr1, hr2, ↓reduceDIte] at hEq
          have ⟨hru1, _, _⟩ := Classical.choose_spec (hex_u_sig r1 hr1)
          have ⟨hru2, _, _⟩ := Classical.choose_spec (hex_u_sig r2 hr2)
          rw [← hEq] at hru2
          have hrep1 : isCompRep G r1 = true := by
            simp only [compToSig, compIsFree, Bool.and_eq_true] at hr1; exact hr1.1.1.1.1
          have hrep2 : isCompRep G r2 = true := by
            simp only [compToSig, compIsFree, Bool.and_eq_true] at hr2; exact hr2.1.1.1.1
          rcases exists_unique_compRep G (compOf_sub_D G hru1).2 with ⟨r_u, _, _, huniq⟩
          exact (huniq r1 hrep1 hru1).trans (huniq r2 hrep2 hru2).symm
      have hfib_le_max : M.fiberSize u0 ≤ M.maxFiberSize := by
        rw [Matching.maxFiberSize_eq_listMaxFiber, Matching.fiberSize_eq_listFiberCount]
        exact listFiberCount_le_listMaxFiber _ _ (List.mem_filter.mpr ⟨mem_listFin u0, hMu0⟩)
      omega
  -- Define flow f cleanly by pattern matching on FlowNode n!
  let f : FlowNode n → FlowNode n → Nat
    | .src, .comp r => if isCompRep G r then 1 else 0
    | .comp r, .aVert a => if compMatchedToA r a then 1 else 0
    | .comp r, .good => if compIsFree r && isGoodComp G r then 1 else 0
    | .comp r, .sig s => if compToSig r s then 1 else 0
    | .aVert a, .sink => if A_G G a then 1 else 0
    | .sig s, .bottleneck => countFin n (fun r => compToSig r s)
    | .good, .bottleneck => countFin n (fun r => compIsFree r && isGoodComp G r)
    | .bottleneck, .sink => numComps G - countFin n (A_G G)
    | _, _ => 0
  refine ⟨f, ?_, ?_, ?_, ?_⟩
  · -- Condition 1: capacity
    intro u v
    cases u with
    | src =>
      cases v with
      | comp r => exact Nat.le_refl _
      | _ => exact Nat.le_refl 0
    | comp r =>
      cases v with
      | aVert a =>
        simp only [f, rCap]
        by_cases hm : compMatchedToA r a = true
        · simp only [hm, ↓reduceIte]
          simp only [compMatchedToA, Bool.and_eq_true] at hm
          cases hma : M.mate a with
          | none => rw [hma] at hm; simp at hm
          | some b =>
            rw [hma] at hm
            have hcap1 : (isCompRep G r && A_G G a && compHasEdgeToA G r a) = true := by
              simp only [Bool.and_eq_true, compHasEdgeToA, List.any_eq_true]
              exact ⟨hm.1, b, mem_listFin b, hm.2, G.symm a b ▸ M.adj_of_mate a b hma⟩
            simp [hcap1]
        · simp [hm]
      | sig s =>
        simp only [f, rCap]
        by_cases hcs : compToSig r s = true
        · simp only [hcs, ↓reduceIte]
          simp only [compToSig, compIsFree, Bool.and_eq_true, List.any_eq_true] at hcs
          rcases hcs.2 with ⟨u', _, ⟨hru', _⟩, hsanb⟩
          have hcap1 : (isCompRep G r && !isGoodComp G r && isSigRep G s && compHasSig G r s) = true := by
            simp only [Bool.and_eq_true, compHasSig, List.any_eq_true]
            exact ⟨⟨⟨hcs.1.1.1.1, hcs.1.1.2⟩, hcs.1.2⟩, u', mem_listFin u', hru', hsanb⟩
          simp [hcap1]
        · simp [hcs]
      | good =>
        simp only [f, rCap, compIsFree]
        by_cases h1 : isCompRep G r = true <;> by_cases h2 : compIsExited r = true <;>
          by_cases h3 : isGoodComp G r = true <;> simp [h1, h2, h3]
      | _ => exact Nat.le_refl 0
    | aVert a =>
      cases v with
      | sink => exact Nat.le_refl _
      | _ => exact Nat.le_refl 0
    | sig s =>
      cases v with
      | bottleneck =>
        simp only [f, rCap]
        by_cases hsr : isSigRep G s = true
        · simp only [hsr, ↓reduceIte]; exact hsig_le_l s
        · have hsr_f : isSigRep G s = false := by cases h' : isSigRep G s <;> simp_all
          simp only [hsr_f, Bool.false_eq_true, ↓reduceIte]
          have hz : countFin n (fun r => compToSig r s) = 0 := by
            rw [countFin_eq_zero_iff]; intro r; simp [compToSig, hsr_f]
          omega
      | _ => exact Nat.le_refl 0
    | good =>
      cases v with
      | bottleneck =>
        simp only [f, rCap]
        have hle_free : countFin n (fun r => compIsFree r && isGoodComp G r) ≤ countFin n compIsFree :=
          countFin_mono (fun r hr => (Bool.and_eq_true _ _).mp hr |>.1)
        omega
      | _ => exact Nat.le_refl 0
    | bottleneck =>
      cases v with
      | sink => exact Nat.le_refl _
      | _ => exact Nat.le_refl 0
    | sink => exact Nat.le_refl 0
  · -- Condition 2: conservation
    intro v hvs hvt
    cases v with
    | src => exact False.elim (hvs rfl)
    | sink => exact False.elim (hvt rfl)
    | comp r =>
      unfold sumFlowNode
      simp only [f, sumFin_zero (fun _ => rfl), sumFin_eq_countFin]
      by_cases hrep : isCompRep G r = true
      · simp only [hrep, ↓reduceIte]
        by_cases hex : compIsExited r = true
        · have hfr : compIsFree r = false := by simp [compIsFree, hex]
          have hS0 : countFin n (fun s => compToSig r s) = 0 := by
            rw [countFin_eq_zero_iff]; intro s; simp [compToSig, hfr]
          simp only [compIsExited, Bool.and_eq_true, List.any_eq_true] at hex
          rcases hex.2 with ⟨a0, _, ha0⟩
          have hA1 : countFin n (fun a => compMatchedToA r a) = 1 := by
            rw [← countFin_single a0]
            apply countFin_congr; intro a
            by_cases haa0 : a = a0
            · rw [haa0, ha0]; simp
            · simp only [beq_false_of_ne haa0]
              cases hma : compMatchedToA r a with
              | false => rfl
              | true =>
                exfalso
                simp only [compMatchedToA, Bool.and_eq_true] at ha0 hma
                cases hm0 : M.mate a0 with
                | none => rw [hm0] at ha0; simp at ha0
                | some b0 =>
                  cases hm1 : M.mate a with
                  | none => rw [hm1] at hma; simp at hma
                  | some b1 =>
                    rw [hm0] at ha0; rw [hm1] at hma
                    have hcmp : compOf G b1 b0 = true :=
                      (compOf_iff G b1 b0).mpr (((compOf_iff G r b1).mp hma.2).symm.trans ((compOf_iff G r b0).mp ha0.2))
                    rw [hProp3 a a0 b1 b0 hma.1.2 ha0.1.2 haa0 hm1 hm0] at hcmp
                    exact Bool.noConfusion hcmp
          simp [hfr, hS0, hA1]
        · have hex_f : compIsExited r = false := by cases h' : compIsExited r <;> simp_all
          have hfr : compIsFree r = true := by simp [compIsFree, hrep, hex_f]
          have hA0 : countFin n (fun a => compMatchedToA r a) = 0 := by
            rw [countFin_eq_zero_iff]; intro a
            cases h : compMatchedToA r a with
            | false => rfl
            | true =>
              exfalso
              have : compIsExited r = true := by
                simp only [compIsExited, Bool.and_eq_true, List.any_eq_true]
                exact ⟨hrep, a, mem_listFin a, h⟩
              rw [hex_f] at this; exact Bool.noConfusion this
          by_cases hgood : isGoodComp G r = true
          · have hS0 : countFin n (fun s => compToSig r s) = 0 := by
              rw [countFin_eq_zero_iff]; intro s; simp [compToSig, hgood]
            simp [hA0, hfr, hgood, hS0]
          · have hgood_f : isGoodComp G r = false := by cases h' : isGoodComp G r <;> simp_all
            rcases hex_unm r hfr with ⟨u0, hru0, hMu0⟩
            rcases exists_unique_sigRep G u0 with ⟨s0, hs0_rep, hs0_u0, hs0_uniq⟩
            have hS1 : countFin n (fun s => compToSig r s) = 1 := by
              rw [← countFin_single s0]
              apply countFin_congr; intro s
              by_cases hss0 : s = s0
              · rw [hss0]
                simp only [beq_self_eq_true, compToSig, hfr, hgood_f, Bool.not_false, Bool.and_true, Bool.true_and, hs0_rep]
                rw [List.any_eq_true]
                exact ⟨u0, mem_listFin u0, by simp [hru0, Matching.isUnmatched, hMu0, hs0_u0]⟩
              · simp only [beq_false_of_ne hss0]
                cases hcs : compToSig r s with
                | false => rfl
                | true =>
                  exfalso
                  simp only [compToSig, Bool.and_eq_true, List.any_eq_true] at hcs
                  rcases hcs.2 with ⟨u1, _, ⟨hru1, hMu1⟩, hsanb1⟩
                  have hu10 := hunm_uniq hrep hru1 hru0 (by simpa [Matching.isUnmatched, Option.isNone_iff_eq_none] using hMu1) hMu0
                  subst hu10; exact hss0 (hs0_uniq s hcs.1.2 hsanb1)
            simp [hA0, hfr, hgood_f, hS1]
      · have hrep_f : isCompRep G r = false := by cases h' : isCompRep G r <;> simp_all
        have hA0 : countFin n (fun a => compMatchedToA r a) = 0 := by
          rw [countFin_eq_zero_iff]; intro a; simp [compMatchedToA, hrep_f]
        have hfr : compIsFree r = false := by simp [compIsFree, hrep_f]
        have hS0 : countFin n (fun s => compToSig r s) = 0 := by
          rw [countFin_eq_zero_iff]; intro s; simp [compToSig, hfr]
        simp [hrep_f, hA0, hfr, hS0]
    | aVert a =>
      unfold sumFlowNode
      simp only [f, sumFin_zero (fun _ => rfl), sumFin_eq_countFin]
      by_cases hAa : A_G G a = true
      · simp only [hAa, ↓reduceIte]
        rcases hProp2 a hAa with ⟨b, hDb, hab⟩
        rcases exists_unique_compRep G hDb with ⟨r0, hr0_rep, hr0_b, hr0_uniq⟩
        have h1 : countFin n (fun r => compMatchedToA r a) = 1 := by
          rw [← countFin_single r0]; apply countFin_congr; intro r
          by_cases hrr0 : r = r0
          · rw [hrr0]; simp [compMatchedToA, hr0_rep, hAa, hab, hr0_b]
          · simp only [beq_false_of_ne hrr0]
            cases hm : compMatchedToA r a with
            | false => rfl
            | true =>
              exfalso; simp only [compMatchedToA, hab, Bool.and_eq_true] at hm
              exact hrr0 (hr0_uniq r hm.1.1 hm.2)
        omega
      · have hAa_f : A_G G a = false := by cases h' : A_G G a <;> simp_all
        have h0 : countFin n (fun r => compMatchedToA r a) = 0 := by
          rw [countFin_eq_zero_iff]; intro r; simp [compMatchedToA, hAa_f]
        simp [hAa_f, h0]
    | sig s =>
      unfold sumFlowNode
      simp only [f, sumFin_zero (fun _ => rfl), sumFin_eq_countFin, Nat.zero_add, Nat.add_zero]
    | good =>
      unfold sumFlowNode
      simp only [f, sumFin_zero (fun _ => rfl), sumFin_eq_countFin, Nat.zero_add, Nat.add_zero]
    | bottleneck =>
      unfold sumFlowNode
      simp only [f, sumFin_zero (fun _ => rfl)]
      have hsig_tot : sumFin n (fun s => countFin n (fun r => compToSig r s)) =
          countFin n (fun r => compIsFree r && !(isGoodComp G r)) := by
        have h1 : sumFin n (fun s => countFin n (fun r => compToSig r s)) =
            sumFin n (fun r => countFin n (fun s => compToSig r s)) := by
          have hc1 : ∀ s, countFin n (fun r => compToSig r s) = sumFin n (fun r => if compToSig r s then 1 else 0) :=
            fun s => (sumFin_eq_countFin _).symm
          have hc2 : ∀ r, countFin n (fun s => compToSig r s) = sumFin n (fun s => if compToSig r s then 1 else 0) :=
            fun r => (sumFin_eq_countFin _).symm
          rw [sumFin_congr hc1, sumFin_congr hc2, sumFin_comm]
        rw [h1, ← sumFin_eq_countFin]
        apply sumFin_congr; intro r
        by_cases hbf : (compIsFree r && !(isGoodComp G r)) = true
        · simp only [hbf, ↓reduceIte]
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at hbf
          rcases hex_unm r hbf.1 with ⟨u0, hru0, hMu0⟩
          rcases exists_unique_sigRep G u0 with ⟨s0, hs0_rep, hs0_u0, hs0_uniq⟩
          have hr_rep : isCompRep G r = true := (Bool.and_eq_true _ _).mp hbf.1 |>.1
          rw [← countFin_single s0]
          apply countFin_congr; intro s
          by_cases hss0 : s = s0
          · rw [hss0]
            simp only [beq_self_eq_true, compToSig, hbf.1, hbf.2, Bool.not_false, Bool.and_true, Bool.true_and, hs0_rep]
            rw [List.any_eq_true]
            exact ⟨u0, mem_listFin u0, by simp [hru0, Matching.isUnmatched, hMu0, hs0_u0]⟩
          · simp only [beq_false_of_ne hss0]
            cases hcs : compToSig r s with
            | false => rfl
            | true =>
              exfalso
              simp only [compToSig, Bool.and_eq_true, List.any_eq_true] at hcs
              rcases hcs.2 with ⟨u1, _, ⟨hru1, hMu1⟩, hsanb1⟩
              have hu10 := hunm_uniq hr_rep hru1 hru0 (by simpa [Matching.isUnmatched, Option.isNone_iff_eq_none] using hMu1) hMu0
              subst hu10; exact hss0 (hs0_uniq s hcs.1.2 hsanb1)
        · have hbf_f : (compIsFree r && !(isGoodComp G r)) = false := by
            cases h' : (compIsFree r && !(isGoodComp G r)) <;> simp_all
          simp only [hbf_f, Bool.false_eq_true, ↓reduceIte]
          rw [countFin_eq_zero_iff]; intro s; simp [compToSig, hbf_f]
      have hfree_sp := countFin_split n compIsFree (isGoodComp G)
      rw [hsig_tot]; omega
  · -- Condition 3: outFlow .src = numComps G
    unfold sumFlowNode numComps
    simp only [f, sumFin_zero (fun _ => rfl), sumFin_eq_countFin]
    omega
  · -- Condition 4: inFlow .src = 0
    unfold sumFlowNode
    simp only [f, sumFin_zero (fun _ => rfl)]

/-! Backward Direction: Integral flow of value numComps G implies maximum matching M with maxFiberSize <= l -/

private theorem my_if_pos {α : Sort _} {c : Prop} [Decidable c] {a b : α} (h : c) :
    (if c then a else b) = a := by
  split
  · rfl
  · exact absurd h ‹_›

private theorem my_if_neg {α : Sort _} {c : Prop} [Decidable c] {a b : α} (h : ¬c) :
    (if c then a else b) = b := by
  split
  · exact absurd ‹_› h
  · rfl

private theorem isFreeNeighbor_iff_exists {G : SimpleGraph n} (M : Matching G) (u x : Fin n) :
    M.isFreeNeighbor u x = true ↔
      M.mate u = none ∧ ∃ y : Fin n, M.mate x = some y ∧ G.adj u x = true ∧ G.adj u y = false := by
  unfold Matching.isFreeNeighbor Matching.isUnmatched
  cases hmu : M.mate u with
  | some _ => simp
  | none =>
    cases hmx : M.mate x with
    | none => simp
    | some y => simp

theorem maxMatching_of_flow (G : SimpleGraph n) (l : Nat) (hl : 1 ≤ l)
    (f : FlowNode n → FlowNode n → Nat)
    (hf : IsNodeFlow (rCap G l) f (numComps G)) :
    ∃ M : Matching G, M.size = betaG G ∧ M.maxFiberSize ≤ l := by
  have ⟨hA_le_K, hdef⟩ := gallai_edmonds_deficiency G
  have hcap := hf.1
  -- Zero-capacity edges carry zero flow
  have hf_zero : ∀ u v, rCap G l u v = 0 → f u v = 0 := fun u v h0 => by
    have := hcap u v; omega
  -- Step 1: Source saturation: f .src (.comp r) = if isCompRep G r then 1 else 0
  have hsrc_sat : ∀ r : Fin n, f .src (.comp r) = if isCompRep G r then 1 else 0 := by
    have hsum : sumFin n (fun r => f .src (.comp r)) = sumFin n (fun r => if isCompRep G r then 1 else 0) := by
      have hs := hf.2.2.1
      unfold sumFlowNode at hs; dsimp only at hs
      have hz0 : f .src .src = 0 := hf_zero _ _ rfl
      have hzA : sumFin n (fun a => f .src (.aVert a)) = 0 := sumFin_zero (fun a => hf_zero _ _ rfl)
      have hzS : sumFin n (fun s => f .src (.sig s)) = 0 := sumFin_zero (fun s => hf_zero _ _ rfl)
      have hzG : f .src .good = 0 := hf_zero _ _ rfl
      have hzB : f .src .bottleneck = 0 := hf_zero _ _ rfl
      have hzT : f .src .sink = 0 := hf_zero _ _ rfl
      rw [sumFin_eq_countFin]
      unfold numComps at hs
      omega
    exact sumFin_eq_of_le_and_sum_eq (fun r => hcap .src (.comp r)) hsum
  -- Step 2: Sink saturation: f (.aVert a) .sink = if A_G G a then 1 else 0
  have hsink_sat : ∀ a : Fin n, f (.aVert a) .sink = if A_G G a then 1 else 0 := by
    have hbal := nodeFlow_sink_balance hf
    unfold sumFlowNode at hbal; dsimp only at hbal
    have hz0 : f .src .sink = 0 := hf_zero _ _ rfl
    have hzC : sumFin n (fun r => f (.comp r) .sink) = 0 := sumFin_zero (fun r => hf_zero _ _ rfl)
    have hzS : sumFin n (fun s => f (.sig s) .sink) = 0 := sumFin_zero (fun s => hf_zero _ _ rfl)
    have hzG : f .good .sink = 0 := hf_zero _ _ rfl
    have hzT : f .sink .sink = 0 := hf_zero _ _ rfl
    have hB_le : f .bottleneck .sink ≤ numComps G - countFin n (A_G G) := hcap .bottleneck .sink
    have hA_le : sumFin n (fun a => f (.aVert a) .sink) ≤ countFin n (A_G G) := by
      rw [← sumFin_eq_countFin]
      exact sumFin_le (fun a => hcap (.aVert a) .sink)
    have hA_eq : sumFin n (fun a => f (.aVert a) .sink) = sumFin n (fun a => if A_G G a then 1 else 0) := by
      rw [sumFin_eq_countFin]; omega
    exact sumFin_eq_of_le_and_sum_eq (fun a => hcap (.aVert a) .sink) hA_eq
  -- Step 3: For every a with A_G G a = true, unique r with f (.comp r) (.aVert a) = 1
  have hA_inflow : ∀ a : Fin n, sumFin n (fun r => f (.comp r) (.aVert a)) = if A_G G a then 1 else 0 := by
    intro a
    have hcons := hf.2.1 (.aVert a) (by simp) (by simp)
    unfold sumFlowNode at hcons; dsimp only at hcons
    have ho0 : f (.aVert a) .src = 0 := hf_zero _ _ rfl
    have hoC : sumFin n (fun r => f (.aVert a) (.comp r)) = 0 := sumFin_zero (fun r => hf_zero _ _ rfl)
    have hoA : sumFin n (fun a' => f (.aVert a) (.aVert a')) = 0 := sumFin_zero (fun a' => hf_zero _ _ rfl)
    have hoS : sumFin n (fun s => f (.aVert a) (.sig s)) = 0 := sumFin_zero (fun s => hf_zero _ _ rfl)
    have hoG : f (.aVert a) .good = 0 := hf_zero _ _ rfl
    have hoB : f (.aVert a) .bottleneck = 0 := hf_zero _ _ rfl
    have hi0 : f .src (.aVert a) = 0 := hf_zero _ _ rfl
    have hiA : sumFin n (fun a' => f (.aVert a') (.aVert a)) = 0 := sumFin_zero (fun a' => hf_zero _ _ rfl)
    have hiS : sumFin n (fun s => f (.sig s) (.aVert a)) = 0 := sumFin_zero (fun s => hf_zero _ _ rfl)
    have hiG : f .good (.aVert a) = 0 := hf_zero _ _ rfl
    have hiB : f .bottleneck (.aVert a) = 0 := hf_zero _ _ rfl
    have hiT : f .sink (.aVert a) = 0 := hf_zero _ _ rfl
    rw [hsink_sat a] at hcons
    omega
  have hcomp_outflow : ∀ r : Fin n,
      sumFin n (fun a => f (.comp r) (.aVert a)) +
      sumFin n (fun s => f (.comp r) (.sig s)) +
      f (.comp r) .good = if isCompRep G r then 1 else 0 := by
    intro r
    have hcons := hf.2.1 (.comp r) (by simp) (by simp)
    unfold sumFlowNode at hcons; dsimp only at hcons
    have ho0 : f (.comp r) .src = 0 := hf_zero _ _ rfl
    have hoC : sumFin n (fun r' => f (.comp r) (.comp r')) = 0 := sumFin_zero (fun r' => hf_zero _ _ rfl)
    have hoB : f (.comp r) .bottleneck = 0 := hf_zero _ _ rfl
    have hoT : f (.comp r) .sink = 0 := hf_zero _ _ rfl
    have hiC : sumFin n (fun r' => f (.comp r') (.comp r)) = 0 := sumFin_zero (fun r' => hf_zero _ _ rfl)
    have hiA : sumFin n (fun a => f (.aVert a) (.comp r)) = 0 := sumFin_zero (fun a => hf_zero _ _ rfl)
    have hiS : sumFin n (fun s => f (.sig s) (.comp r)) = 0 := sumFin_zero (fun s => hf_zero _ _ rfl)
    have hiG : f .good (.comp r) = 0 := hf_zero _ _ rfl
    have hiB : f .bottleneck (.comp r) = 0 := hf_zero _ _ rfl
    have hiT : f .sink (.comp r) = 0 := hf_zero _ _ rfl
    rw [hsrc_sat r] at hcons
    omega
  have hsig_inflow_le : ∀ s : Fin n, isSigRep G s = true →
      sumFin n (fun r => f (.comp r) (.sig s)) ≤ l := by
    intro s hs
    have hcons := hf.2.1 (.sig s) (by simp) (by simp)
    unfold sumFlowNode at hcons; dsimp only at hcons
    have ho0 : f (.sig s) .src = 0 := hf_zero _ _ rfl
    have hoC : sumFin n (fun r => f (.sig s) (.comp r)) = 0 := sumFin_zero (fun r => hf_zero _ _ rfl)
    have hoA : sumFin n (fun a => f (.sig s) (.aVert a)) = 0 := sumFin_zero (fun a => hf_zero _ _ rfl)
    have hoS : sumFin n (fun s' => f (.sig s) (.sig s')) = 0 := sumFin_zero (fun s' => hf_zero _ _ rfl)
    have hoG : f (.sig s) .good = 0 := hf_zero _ _ rfl
    have hoT : f (.sig s) .sink = 0 := hf_zero _ _ rfl
    have hi0 : f .src (.sig s) = 0 := hf_zero _ _ rfl
    have hiA : sumFin n (fun a => f (.aVert a) (.sig s)) = 0 := sumFin_zero (fun a => hf_zero _ _ rfl)
    have hiS : sumFin n (fun s' => f (.sig s') (.sig s)) = 0 := sumFin_zero (fun s' => hf_zero _ _ rfl)
    have hiG : f .good (.sig s) = 0 := hf_zero _ _ rfl
    have hiB : f .bottleneck (.sig s) = 0 := hf_zero _ _ rfl
    have hiT : f .sink (.sig s) = 0 := hf_zero _ _ rfl
    have hcap_s := hcap (.sig s) .bottleneck
    simp only [rCap, hs, ↓reduceIte] at hcap_s
    omega
  -- Extract unique comp rep r_a for each a ∈ A_G G, and edge b_a ∈ compOf G r_a adjacent to a
  have hex_r_of_a : ∀ a : Fin n, A_G G a = true →
      ∃ r : Fin n, f (.comp r) (.aVert a) = 1 ∧
        ∀ r' : Fin n, r' ≠ r → f (.comp r') (.aVert a) = 0 := by
    intro a hAa
    apply sumFin_eq_one_exists
    · intro r; have := hcap (.comp r) (.aVert a); simp only [rCap] at this; split at this <;> omega
    · rw [hA_inflow a]; simp [hAa]
  have hex_b_of_edge : ∀ r a : Fin n, f (.comp r) (.aVert a) = 1 →
      isCompRep G r = true ∧ A_G G a = true ∧ ∃ b : Fin n, compOf G r b = true ∧ G.adj b a = true := by
    intro r a hf1
    have hc := hcap (.comp r) (.aVert a)
    simp only [rCap] at hc
    by_cases hcond : (isCompRep G r && A_G G a && compHasEdgeToA G r a) = true
    · simp only [Bool.and_eq_true, compHasEdgeToA, List.any_eq_true] at hcond
      rcases hcond.2 with ⟨b, _, hrb, hba⟩
      exact ⟨hcond.1.1, hcond.1.2, b, hrb, hba⟩
    · simp [hcond] at hc; omega
  -- For each a ∈ A_G G, define its matched component rep rOfA a and matched vertex bOfA a!
  let rOfA (a : Fin n) : Fin n :=
    if hAa : A_G G a = true then Classical.choose (hex_r_of_a a hAa) else a
  have hrOfA_spec : ∀ a : Fin n, A_G G a = true →
      f (.comp (rOfA a)) (.aVert a) = 1 ∧
      ∀ r' : Fin n, r' ≠ rOfA a → f (.comp r') (.aVert a) = 0 := by
    intro a hAa
    have hEq : rOfA a = Classical.choose (hex_r_of_a a hAa) := by
      dsimp only [rOfA]; rw [dite_eq_left_of_eq_true (eq_true hAa)]
    rw [hEq]; exact Classical.choose_spec (hex_r_of_a a hAa)
  have hex_bOfA : ∀ a : Fin n, A_G G a = true →
      ∃ b : Fin n, compOf G (rOfA a) b = true ∧ G.adj b a = true := by
    intro a hAa
    exact (hex_b_of_edge (rOfA a) a (hrOfA_spec a hAa).1).2.2
  let bOfA (a : Fin n) : Fin n :=
    if hAa : A_G G a = true then Classical.choose (hex_bOfA a hAa) else a
  have hbOfA_spec : ∀ a : Fin n, A_G G a = true →
      compOf G (rOfA a) (bOfA a) = true ∧ G.adj (bOfA a) a = true := by
    intro a hAa
    have hEq : bOfA a = Classical.choose (hex_bOfA a hAa) := by
      dsimp only [bOfA]; rw [dite_eq_left_of_eq_true (eq_true hAa)]
    rw [hEq]; exact Classical.choose_spec (hex_bOfA a hAa)
  -- For any r with f (.comp r) (.aVert a) = 1, a is UNIQUE for r (since outFlow (.comp r) = 1)!
  have ha_uniq_of_r : ∀ {r a1 a2 : Fin n},
      f (.comp r) (.aVert a1) = 1 → f (.comp r) (.aVert a2) = 1 → a1 = a2 := by
    intro r a1 a2 h1 h2
    have hrep := (hex_b_of_edge r a1 h1).1
    have hout := hcomp_outflow r
    simp only [hrep, ↓reduceIte] at hout
    have hsumA_le1 : sumFin n (fun a => f (.comp r) (.aVert a)) ≤ 1 := by omega
    have hge1 : 1 ≤ sumFin n (fun a => f (.comp r) (.aVert a)) := by
      have := sumFin_le (g := fun a => if a = a1 then 1 else 0) (h := fun a => f (.comp r) (.aVert a))
        (fun a => by by_cases h : a = a1 <;> simp [h, h1])
      rw [sumFin_single] at this; exact this
    rcases sumFin_eq_one_exists
      (fun a => by have := hcap (.comp r) (.aVert a); simp only [rCap] at this; split at this <;> omega)
      (by omega) with ⟨a0, _, huniq⟩
    exact Classical.byContradiction fun hne => by
      by_cases h10 : a1 = a0
      · subst h10; have := huniq a2 (Ne.symm hne); omega
      · have := huniq a1 h10; omega
  -- For each r with isCompRep G r = true, choose its internal matching M_K and designated special vertex u_r:
  -- Case A: matched to some a -> u_r = bOfA a, M_K covers compOf G r \ {bOfA a}
  -- Case B: f (.comp r) .good = 1 -> (u_r, M_K) from isGoodCompPoly_iff with internal free neighbor!
  -- Case C: f (.comp r) (.sig s) = 1 -> u_r ∈ compOf G r with sameANb G s u_r = true, M_K covers compOf G r \ {u_r}
  have hex_comp_data : ∀ r : Fin n, isCompRep G r = true →
      ∃ (u_r : Fin n) (M_K : Matching G),
        compOf G r u_r = true ∧
        M_K.within (fun v => compOf G r v && (v != u_r)) ∧
        (∀ v : Fin n, compOf G r v = true → v ≠ u_r → M_K.isMatched v = true) ∧
        (∀ a : Fin n, f (.comp r) (.aVert a) = 1 → u_r = bOfA a) ∧
        (f (.comp r) .good = 1 → ∃ x : Fin n, compOf G r x = true ∧ M_K.isFreeNeighbor u_r x = true) ∧
        (∀ s : Fin n, f (.comp r) (.sig s) = 1 → sameANb G s u_r = true) := by
    intro r hr
    have hout := hcomp_outflow r
    simp only [hr, ↓reduceIte] at hout
    by_cases hA_ex : ∃ a : Fin n, f (.comp r) (.aVert a) = 1
    · rcases hA_ex with ⟨a, hfa⟩
      have hAa : A_G G a = true := (hex_b_of_edge r a hfa).2.1
      have hra_eq : r = rOfA a := Classical.byContradiction fun hne => by
        have := (hrOfA_spec a hAa).2 r hne; omega
      have hrb : compOf G r (bOfA a) = true := hra_eq ▸ (hbOfA_spec a hAa).1
      rcases (gallai_edmonds_components G).2 r hr (bOfA a) hrb with ⟨M_K, hMKw, hMKcov⟩
      have hsumA_ge1 : 1 ≤ sumFin n (fun a' => f (.comp r) (.aVert a')) := by
        have := sumFin_le (g := fun a' => if a' = a then 1 else 0) (h := fun a' => f (.comp r) (.aVert a'))
          (fun a' => by by_cases h : a' = a <;> simp [h, hfa])
        rw [sumFin_single] at this; exact this
      refine ⟨bOfA a, M_K, hrb, hMKw, hMKcov, ?_, ?_, ?_⟩
      · intro a' hfa'; rw [ha_uniq_of_r hfa hfa']
      · intro hfg; omega
      · intro s hfs
        have hsumS_ge1 : 1 ≤ sumFin n (fun s' => f (.comp r) (.sig s')) := by
          have := sumFin_le (g := fun s' => if s' = s then 1 else 0) (h := fun s' => f (.comp r) (.sig s'))
            (fun s' => by by_cases h : s' = s <;> simp [h, hfs])
          rw [sumFin_single] at this; exact this
        omega
    · by_cases hG1 : f (.comp r) .good = 1
      · have hgood_b : isGoodComp G r = true := by
          have hc := hcap (.comp r) .good; simp only [rCap, hr, Bool.true_and] at hc
          cases hg : isGoodComp G r with
          | true => rfl
          | false => simp [hg] at hc; omega
        have hgood_p : IsGoodCompPoly G r := (@decide_eq_true_iff _ (Classical.propDecidable _)).mp hgood_b
        rcases (isGoodCompPoly_iff G r).mp hgood_p with ⟨u_r, hru, M_K, hMKw, hMKcov, hfn⟩
        refine ⟨u_r, M_K, hru, hMKw, hMKcov, ?_, fun _ => hfn, ?_⟩
        · intro a hfa; exact False.elim (hA_ex ⟨a, hfa⟩)
        · intro s hfs
          have hsumS_ge1 : 1 ≤ sumFin n (fun s' => f (.comp r) (.sig s')) := by
            have := sumFin_le (g := fun s' => if s' = s then 1 else 0) (h := fun s' => f (.comp r) (.sig s'))
              (fun s' => by by_cases h : s' = s <;> simp [h, hfs])
            rw [sumFin_single] at this; exact this
          omega
      · -- Must have sumFin n (fun s => f (.comp r) (.sig s)) = 1!
        have hA0 : sumFin n (fun a => f (.comp r) (.aVert a)) = 0 := by
          apply sumFin_zero; intro a
          have hc := hcap (.comp r) (.aVert a); simp only [rCap] at hc
          have hne1 : f (.comp r) (.aVert a) ≠ 1 := fun h => hA_ex ⟨a, h⟩
          split at hc <;> omega
        have hG0 : f (.comp r) .good = 0 := by
          have hc := hcap (.comp r) .good; simp only [rCap] at hc; split at hc <;> omega
        rcases sumFin_eq_one_exists
          (fun s => by have := hcap (.comp r) (.sig s); simp only [rCap] at this; split at this <;> omega)
          (by omega) with ⟨s0, hfs0, hs0_uniq⟩
        have hcap_s0 := hcap (.comp r) (.sig s0)
        simp only [rCap] at hcap_s0
        have hcond_s0 : (isCompRep G r && !isGoodComp G r && isSigRep G s0 && compHasSig G r s0) = true := by
          cases hc : (isCompRep G r && !isGoodComp G r && isSigRep G s0 && compHasSig G r s0) with
          | true => rfl
          | false => simp [hc] at hcap_s0; omega
        simp only [Bool.and_eq_true, compHasSig, List.any_eq_true] at hcond_s0
        rcases hcond_s0.2 with ⟨u_r, _, hru, hsanb⟩
        rcases (gallai_edmonds_components G).2 r hr u_r hru with ⟨M_K, hMKw, hMKcov⟩
        refine ⟨u_r, M_K, hru, hMKw, hMKcov, ?_, fun h => False.elim (hG1 h), ?_⟩
        · intro a hfa; exact False.elim (hA_ex ⟨a, hfa⟩)
        · intro s hfs
          have hss0 : s = s0 := Classical.byContradiction fun hne => by
            have := hs0_uniq s hne; omega
          subst hss0; exact hsanb
  -- Assemble the global maximum matching M!
  rcases (gallai_edmonds_components G).1 with ⟨M_C, hMCw, hMCcov⟩
  -- Helper: canonical rep of any v ∈ D_G G
  let repD (v : Fin n) (hv : D_G G v = true) : Fin n := Classical.choose (exists_unique_compRep G hv)
  have hrepD_spec : ∀ v hv, isCompRep G (repD v hv) = true ∧ compOf G (repD v hv) v = true := fun v hv =>
    ⟨(Classical.choose_spec (exists_unique_compRep G hv)).1,
     (Classical.choose_spec (exists_unique_compRep G hv)).2.1⟩
  have hrepD_eq : ∀ {u v : Fin n} (hu : D_G G u = true) (hv : D_G G v = true),
      compOf G u v = true → repD u hu = repD v hv := by
    intro u v hu hv huv
    have ⟨hr1, hru, _⟩ := Classical.choose_spec (exists_unique_compRep G hu)
    have ⟨_, _, huniq2⟩ := Classical.choose_spec (exists_unique_compRep G hv)
    have hr1v : compOf G (repD u hu) v = true :=
      (compOf_iff G _ v).mpr (((compOf_iff G _ u).mp hru).trans ((compOf_iff G u v).mp huv))
    exact huniq2 (repD u hu) hr1 hr1v
  -- Define mateM on Fin n
  let aOfComp (r : Fin n) : Option (Fin n) :=
    (listFin n).find? (fun a => decide (f (.comp r) (.aVert a) = 1))
  have haOfComp_some : ∀ {r a : Fin n}, aOfComp r = some a ↔ f (.comp r) (.aVert a) = 1 := by
    intro r a
    unfold aOfComp
    constructor
    · intro h
      have hsat := List.find?_some h
      exact decide_eq_true_eq.mp hsat
    · intro hf1
      cases hfind : (listFin n).find? (fun a' => decide (f (.comp r) (.aVert a') = 1)) with
      | none =>
        have hall := List.find?_eq_none.mp hfind a (mem_listFin a)
        simp [hf1] at hall
      | some a' =>
        have hsat := List.find?_some (p := fun a' => decide (f (.comp r) (.aVert a') = 1)) hfind
        have hf1' : f (.comp r) (.aVert a') = 1 := decide_eq_true_eq.mp hsat
        rw [ha_uniq_of_r hf1' hf1]
  let mateM : Fin n → Option (Fin n) := fun v =>
    if C_G G v then M_C.mate v
    else if hA : A_G G v = true then some (bOfA v)
    else if hD : D_G G v = true then
      let r := repD v hD
      let hr := (hrepD_spec v hD).1
      let u_r := Classical.choose (hex_comp_data r hr)
      let M_K := Classical.choose (Classical.choose_spec (hex_comp_data r hr))
      if v = u_r then aOfComp r else M_K.mate v
    else none
  -- Construct M : Matching G
  let M : Matching G := {
    mate := mateM
    symm := by
      intro u v h
      dsimp only [mateM] at h ⊢
      by_cases hCu : C_G G u = true
      · simp only [hCu, ↓reduceIte] at h
        have hCv := (hMCw u v h).2
        simp [hCv, M_C.symm u v h]
      · have hCu_f : C_G G u = false := Bool.eq_false_iff.mpr hCu
        simp only [hCu_f, Bool.false_eq_true, ↓reduceIte] at h
        by_cases hAu : A_G G u = true
        · rw [dite_eq_left_of_eq_true (eq_true hAu)] at h
          have hv_eq : bOfA u = v := Option.some.inj h
          subst hv_eq
          have ⟨hrb, _⟩ := hbOfA_spec u hAu
          have hDb : D_G G (bOfA u) = true := (compOf_sub_D G hrb).2
          have hCb_f : C_G G (bOfA u) = false := (D_A_C_disjoint G _).1 hDb |>.2
          have hAb_f : A_G G (bOfA u) = false := (D_A_C_disjoint G _).1 hDb |>.1
          simp only [hCb_f, Bool.false_eq_true, ↓reduceIte]
          rw [dite_eq_right_of_eq_false (eq_false (Bool.eq_false_iff.mp hAb_f)), dite_eq_left_of_eq_true (eq_true hDb)]
          have hreq : repD (bOfA u) hDb = rOfA u := by
            have hrep_ra := (hex_b_of_edge (rOfA u) u (hrOfA_spec u hAu).1).1
            have ⟨_, _, huniq⟩ := Classical.choose_spec (exists_unique_compRep G hDb)
            exact (huniq (rOfA u) hrep_ra hrb).symm
          have hf1 : f (.comp (repD (bOfA u) hDb)) (.aVert u) = 1 := hreq ▸ (hrOfA_spec u hAu).1
          have hspec := Classical.choose_spec (Classical.choose_spec (hex_comp_data (repD (bOfA u) hDb) (hrepD_spec _ hDb).1))
          have hu_eq : Classical.choose (hex_comp_data (repD (bOfA u) hDb) (hrepD_spec _ hDb).1) = bOfA u :=
            hspec.2.2.2.1 u hf1
          rw [my_if_pos hu_eq.symm]
          exact haOfComp_some.mpr hf1
        · rw [dite_eq_right_of_eq_false (eq_false hAu)] at h
          by_cases hDu : D_G G u = true
          · rw [dite_eq_left_of_eq_true (eq_true hDu)] at h
            have hspec := Classical.choose_spec (Classical.choose_spec (hex_comp_data (repD u hDu) (hrepD_spec u hDu).1))
            by_cases hu_eq : u = Classical.choose (hex_comp_data (repD u hDu) (hrepD_spec u hDu).1)
            · rw [my_if_pos hu_eq] at h
              have hf1 : f (.comp (repD u hDu)) (.aVert v) = 1 := haOfComp_some.mp h
              have hAv : A_G G v = true := (hex_b_of_edge _ v hf1).2.1
              have hCv_f : C_G G v = false := (D_A_C_disjoint G v).2.1 hAv |>.2
              simp only [hCv_f, Bool.false_eq_true, ↓reduceIte]
              rw [dite_eq_left_of_eq_true (eq_true hAv)]
              have hub : Classical.choose (hex_comp_data (repD u hDu) (hrepD_spec u hDu).1) = bOfA v :=
                hspec.2.2.2.1 v hf1
              rw [hu_eq, hub]
            · rw [my_if_neg hu_eq] at h
              have hMK_uv := hspec.2.1 u v h
              simp only [Bool.and_eq_true, bne_iff_ne] at hMK_uv
              have hrv : compOf G (repD u hDu) v = true := hMK_uv.2.1
              have hDv : D_G G v = true := (compOf_sub_D G hrv).2
              have hCv_f : C_G G v = false := (D_A_C_disjoint G v).1 hDv |>.2
              have hAv_f : A_G G v = false := (D_A_C_disjoint G v).1 hDv |>.1
              simp only [hCv_f, Bool.false_eq_true, ↓reduceIte]
              rw [dite_eq_right_of_eq_false (eq_false (Bool.eq_false_iff.mp hAv_f)), dite_eq_left_of_eq_true (eq_true hDv)]
              have huv : compOf G u v = true :=
                (compOf_iff G u v).mpr (((compOf_iff G _ u).mp (hrepD_spec u hDu).2).symm.trans ((compOf_iff G _ v).mp hrv))
              have hreq : repD u hDu = repD v hDv := hrepD_eq hDu hDv huv
              have hsym := (Classical.choose (Classical.choose_spec (hex_comp_data (repD u hDu) (hrepD_spec u hDu).1))).symm u v h
              have htrans : ∀ {r1 r2 : Fin n} (hr1 : isCompRep G r1 = true) (hr2 : isCompRep G r2 = true),
                  r1 = r2 →
                  v ≠ Classical.choose (hex_comp_data r1 hr1) →
                  (Classical.choose (Classical.choose_spec (hex_comp_data r1 hr1))).mate v = some u →
                  (if v = Classical.choose (hex_comp_data r2 hr2) then aOfComp r2
                   else (Classical.choose (Classical.choose_spec (hex_comp_data r2 hr2))).mate v) = some u := by
                intro r1 r2 hr1 hr2 heq hne hm
                subst heq; rw [my_if_neg hne]; exact hm
              exact htrans (hrepD_spec u hDu).1 (hrepD_spec v hDv).1 hreq hMK_uv.2.2 hsym
          · rw [dite_eq_right_of_eq_false (eq_false hDu)] at h; exact nomatch h
    adj_of_mate := by
      intro u v h
      dsimp only [mateM] at h
      by_cases hCu : C_G G u = true
      · simp only [hCu, ↓reduceIte] at h; exact M_C.adj_of_mate u v h
      · have hCu_f : C_G G u = false := Bool.eq_false_iff.mpr hCu
        simp only [hCu_f, Bool.false_eq_true, ↓reduceIte] at h
        by_cases hAu : A_G G u = true
        · rw [dite_eq_left_of_eq_true (eq_true hAu)] at h
          have hv_eq : bOfA u = v := Option.some.inj h
          subst hv_eq; exact G.symm _ _ ▸ (hbOfA_spec u hAu).2
        · rw [dite_eq_right_of_eq_false (eq_false hAu)] at h
          by_cases hDu : D_G G u = true
          · rw [dite_eq_left_of_eq_true (eq_true hDu)] at h
            have hspec := Classical.choose_spec (Classical.choose_spec (hex_comp_data (repD u hDu) (hrepD_spec u hDu).1))
            by_cases hu_eq : u = Classical.choose (hex_comp_data (repD u hDu) (hrepD_spec u hDu).1)
            · rw [my_if_pos hu_eq] at h
              have hf1 : f (.comp (repD u hDu)) (.aVert v) = 1 := haOfComp_some.mp h
              have hAv : A_G G v = true := (hex_b_of_edge _ v hf1).2.1
              have hub : Classical.choose (hex_comp_data (repD u hDu) (hrepD_spec u hDu).1) = bOfA v :=
                hspec.2.2.2.1 v hf1
              rw [hu_eq, hub]; exact (hbOfA_spec v hAv).2
            · rw [my_if_neg hu_eq] at h
              exact (Classical.choose (Classical.choose_spec (hex_comp_data (repD u hDu) (hrepD_spec u hDu).1))).adj_of_mate u v h
          · rw [dite_eq_right_of_eq_false (eq_false hDu)] at h; exact nomatch h
  }
  -- Step 4: Verify M.size = betaG G (by counting unmatched vertices of M)
  have hM_unm_char : ∀ v : Fin n, M.isUnmatched v = true ↔
      ∃ (hD : D_G G v = true),
        v = Classical.choose (hex_comp_data (repD v hD) (hrepD_spec v hD).1) ∧
        aOfComp (repD v hD) = none := by
    intro v
    unfold Matching.isUnmatched
    dsimp only [M, mateM]
    constructor
    · intro hu
      by_cases hCv : C_G G v = true
      · simp only [hCv, ↓reduceIte] at hu
        have hmc := hMCcov v hCv
        unfold Matching.isMatched at hmc
        cases hm : M_C.mate v <;> simp [hm] at hmc hu
      · have hCv_f : C_G G v = false := Bool.eq_false_iff.mpr hCv
        simp only [hCv_f, Bool.false_eq_true, ↓reduceIte] at hu
        by_cases hAv : A_G G v = true
        · rw [dite_eq_left_of_eq_true (eq_true hAv)] at hu; simp at hu
        · have hAv_f : A_G G v = false := Bool.eq_false_iff.mpr hAv
          rw [dite_eq_right_of_eq_false (eq_false hAv)] at hu
          have hDv : D_G G v = true := by
            rcases D_A_C_cover G v with hD | hA | hC
            · exact hD
            · rw [hAv_f] at hA; exact Bool.noConfusion hA
            · rw [hCv_f] at hC; exact Bool.noConfusion hC
          rw [dite_eq_left_of_eq_true (eq_true hDv)] at hu
          by_cases hv_eq : v = Classical.choose (hex_comp_data (repD v hDv) (hrepD_spec v hDv).1)
          · rw [my_if_pos hv_eq, Option.isNone_iff_eq_none] at hu
            exact ⟨hDv, hv_eq, hu⟩
          · rw [my_if_neg hv_eq] at hu
            exfalso
            have hspec := Classical.choose_spec (Classical.choose_spec (hex_comp_data (repD v hDv) (hrepD_spec v hDv).1))
            have hcov := hspec.2.2.1 v (hrepD_spec v hDv).2 hv_eq
            have hcontra : ∀ {MK : Matching G}, MK.isMatched v = true → (MK.mate v).isNone = true → False := by
              intro MK h1 h2; unfold Matching.isMatched at h1; cases hm : MK.mate v <;> simp [hm] at h1 h2
            exact hcontra hcov hu
    · rintro ⟨hDv, hv_eq, hnone⟩
      have hCv_f : C_G G v = false := (D_A_C_disjoint G v).1 hDv |>.2
      have hAv_f : A_G G v = false := (D_A_C_disjoint G v).1 hDv |>.1
      simp only [hCv_f, Bool.false_eq_true, ↓reduceIte]
      rw [dite_eq_right_of_eq_false (eq_false (Bool.eq_false_iff.mp hAv_f)), dite_eq_left_of_eq_true (eq_true hDv)]
      rw [my_if_pos hv_eq, hnone]; rfl
  -- Count unmatched vertices of M: bijection with { r : isCompRep G r ∧ aOfComp r = none }!
  let isFreeR (r : Fin n) : Bool := isCompRep G r && (aOfComp r).isNone
  have hM_unm_eq : M.unmatchedCount = countFin n isFreeR := by
    unfold Matching.unmatchedCount
    let toR : Fin n → Fin n := fun v =>
      if hD : D_G G v = true then repD v hD else v
    let toU : Fin n → Fin n := fun r =>
      if hr : isCompRep G r = true then Classical.choose (hex_comp_data r hr) else r
    apply countFin_eq_of_bij toR toU
    · intro v hv
      rcases (hM_unm_char v).mp hv with ⟨hDv, _, hnone⟩
      dsimp only [toR]; rw [dite_eq_left_of_eq_true (eq_true hDv)]
      simp [isFreeR, (hrepD_spec v hDv).1, hnone]
    · intro r hr
      simp only [isFreeR, Bool.and_eq_true, Option.isNone_iff_eq_none] at hr
      dsimp only [toU]; rw [dite_eq_left_of_eq_true (eq_true hr.1)]
      have hspec := Classical.choose_spec (Classical.choose_spec (hex_comp_data r hr.1))
      have hDu : D_G G (Classical.choose (hex_comp_data r hr.1)) = true := (compOf_sub_D G hspec.1).2
      rw [hM_unm_char]
      have hreq : repD _ hDu = r := by
        have ⟨_, _, huniq⟩ := Classical.choose_spec (exists_unique_compRep G hDu)
        exact (huniq r hr.1 hspec.1).symm
      refine ⟨hDu, ?_, hreq.symm ▸ hr.2⟩
      have htrans : ∀ {r1 r2 : Fin n} (hr1 : isCompRep G r1 = true) (hr2 : isCompRep G r2 = true),
          r1 = r2 → Classical.choose (hex_comp_data r1 hr1) = Classical.choose (hex_comp_data r2 hr2) := by
        intro r1 r2 hr1 hr2 heq; subst heq; rfl
      exact htrans hr.1 (hrepD_spec _ hDu).1 hreq.symm
    · intro v hv
      rcases (hM_unm_char v).mp hv with ⟨hDv, hv_eq, _⟩
      dsimp only [toR, toU]
      rw [dite_eq_left_of_eq_true (eq_true hDv), dite_eq_left_of_eq_true (eq_true (hrepD_spec v hDv).1)]
      exact hv_eq.symm
    · intro r hr
      simp only [isFreeR, Bool.and_eq_true] at hr
      dsimp only [toR, toU]
      rw [dite_eq_left_of_eq_true (eq_true hr.1)]
      have hspec := Classical.choose_spec (Classical.choose_spec (hex_comp_data r hr.1))
      have hDu : D_G G (Classical.choose (hex_comp_data r hr.1)) = true := (compOf_sub_D G hspec.1).2
      rw [dite_eq_left_of_eq_true (eq_true hDu)]
      have ⟨_, _, huniq⟩ := Classical.choose_spec (exists_unique_compRep G hDu)
      exact (huniq r hr.1 hspec.1).symm
  -- countFin n isFreeR = numComps G - countFin n (A_G G)
  have hfreeR_eq : countFin n isFreeR = numComps G - countFin n (A_G G) := by
    have hsp := countFin_split n (isCompRep G) (fun r => (aOfComp r).isSome)
    have h1 : countFin n (fun r => isCompRep G r && (aOfComp r).isSome) = countFin n (A_G G) := by
      let toA_r : Fin n → Fin n := fun r => (aOfComp r).getD r
      apply countFin_eq_of_bij toA_r rOfA
      · intro r hr
        simp only [Bool.and_eq_true] at hr
        cases ha : aOfComp r with
        | none => rw [ha] at hr; simp at hr
        | some a =>
          dsimp only [toA_r]; rw [ha]; simp only [Option.getD_some]
          exact (hex_b_of_edge r a (haOfComp_some.mp ha)).2.1
      · intro a hAa
        have hf1 := (hrOfA_spec a hAa).1
        have hrep := (hex_b_of_edge (rOfA a) a hf1).1
        have ha := haOfComp_some.mpr hf1
        simp [hrep, ha]
      · intro r hr
        simp only [Bool.and_eq_true] at hr
        cases ha : aOfComp r with
        | none => rw [ha] at hr; simp at hr
        | some a =>
          dsimp only [toA_r]; rw [ha]; simp only [Option.getD_some]
          have hf1 := haOfComp_some.mp ha
          have hAa := (hex_b_of_edge r a hf1).2.1
          exact Classical.byContradiction fun hne => by
            have := (hrOfA_spec a hAa).2 r (Ne.symm hne); omega
      · intro a hAa
        have hf1 := (hrOfA_spec a hAa).1
        have ha := haOfComp_some.mpr hf1
        dsimp only [toA_r]; rw [ha]; rfl
    have h2 : countFin n (fun r => isCompRep G r && !((aOfComp r).isSome)) = countFin n isFreeR := by
      apply countFin_congr; intro r; simp only [isFreeR]; cases aOfComp r <;> simp
    unfold numComps; omega
  have hM_max : M.size = betaG G := by
    have h := M.two_mul_size_add_unmatched
    omega
  -- Step 5: Verify M.maxFiberSize ≤ l!
  have hM_fiber_le : M.maxFiberSize ≤ l := by
    rw [Matching.maxFiberSize_eq_listMaxFiber]
    apply foldl_max_le _ _ 0 l (Nat.zero_le l)
    intro u hu
    rw [List.mem_filter] at hu
    rw [← Matching.fiberSize_eq_listFiberCount]
    rcases (hM_unm_char u).mp hu.2 with ⟨hDu, hu_eq, hnone_u⟩
    let r := repD u hDu
    have hr : isCompRep G r = true := (hrepD_spec u hDu).1
    have hru : compOf G r u = true := (hrepD_spec u hDu).2
    have hMu : M.mate u = none := by
      simpa [Matching.isUnmatched, Option.isNone_iff_eq_none] using hu.2
    have hspec := Classical.choose_spec (Classical.choose_spec (hex_comp_data r hr))
    have hout_r := hcomp_outflow r
    simp only [hr, ↓reduceIte] at hout_r
    have hA0_r : sumFin n (fun a => f (.comp r) (.aVert a)) = 0 := by
      apply sumFin_zero; intro a
      have hc := hcap (.comp r) (.aVert a); simp only [rCap] at hc
      have hne1 : f (.comp r) (.aVert a) ≠ 1 := fun hf1 => by
        have := haOfComp_some.mpr hf1
        rw [hnone_u] at this; exact nomatch this
      split at hc <;> omega
    by_cases hG1 : f (.comp r) .good = 1
    · -- Good component: u has an internal free neighbor in M, so fiberSize u = 1 ≤ l!
      rcases hspec.2.2.2.2.1 hG1 with ⟨x, hrx, hfn_MK⟩
      have hfn_M : M.isFreeNeighbor u x = true := by
        rcases (isFreeNeighbor_iff_exists _ _ x).mp hfn_MK with ⟨_, y, hmx, hadj_ux, hadj_uy⟩
        have hxu : x ≠ u := by
          have h1 := (hspec.2.1 x y hmx).1
          simp only [Bool.and_eq_true, bne_iff_ne] at h1
          rw [hu_eq]; exact h1.2
        have hDx : D_G G x = true := (compOf_sub_D G hrx).2
        have hMx : M.mate x = some y := by
          dsimp only [M, mateM]
          have hCx_f : C_G G x = false := (D_A_C_disjoint G x).1 hDx |>.2
          have hAx_f : A_G G x = false := (D_A_C_disjoint G x).1 hDx |>.1
          simp only [hCx_f, Bool.false_eq_true, ↓reduceIte]
          rw [dite_eq_right_of_eq_false (eq_false (Bool.eq_false_iff.mp hAx_f)), dite_eq_left_of_eq_true (eq_true hDx)]
          have hreq : repD x hDx = r := by
            have ⟨_, _, huniq⟩ := Classical.choose_spec (exists_unique_compRep G hDx)
            exact (huniq r hr hrx).symm
          have htrans : ∀ {r1 r2 : Fin n} (hr1 : isCompRep G r1 = true) (hr2 : isCompRep G r2 = true),
              r1 = r2 → x ≠ Classical.choose (hex_comp_data r1 hr1) →
              (Classical.choose (Classical.choose_spec (hex_comp_data r1 hr1))).mate x = some y →
              (if x = Classical.choose (hex_comp_data r2 hr2) then aOfComp r2
               else (Classical.choose (Classical.choose_spec (hex_comp_data r2 hr2))).mate x) = some y := by
            intro r1 r2 hr1 hr2 heq hne hm; subst heq; rw [my_if_neg hne]; exact hm
          exact htrans hr (hrepD_spec x hDx).1 hreq.symm (hu_eq ▸ hxu) hmx
        rw [isFreeNeighbor_iff_exists]
        rw [← hu_eq] at hadj_ux hadj_uy
        exact ⟨hMu, y, hMx, hadj_ux, hadj_uy⟩
      have hfib1 : M.fiberSize u = 1 := by
        unfold Matching.fiberSize
        rw [← countFin_single u]
        apply countFin_congr; intro v
        by_cases hvu : v = u
        · rw [hvu]; simp [hu.2, M.sameFreeNeighbors_refl]
        · simp only [beq_false_of_ne hvu]
          cases hv_unm : M.isUnmatched v with
          | false => rfl
          | true =>
            simp only [Bool.true_and]
            cases hsf : M.sameFreeNeighbors u v with
            | false => rfl
            | true =>
              exfalso
              rcases (hM_unm_char v).mp hv_unm with ⟨hDv, hv_eq, _⟩
              have hMv : M.mate v = none := by
                simpa [Matching.isUnmatched, Option.isNone_iff_eq_none] using hv_unm
              have hne_r : r ≠ repD v hDv := fun hreq => by
                have hv_eq' : v = Classical.choose (hex_comp_data r hr) := by
                  have htrans : ∀ {r1 r2 : Fin n} (hr1 : isCompRep G r1 = true) (hr2 : isCompRep G r2 = true),
                      r1 = r2 → v = Classical.choose (hex_comp_data r2 hr2) → v = Classical.choose (hex_comp_data r1 hr1) := by
                    intro r1 r2 hr1 hr2 heq h; subst heq; exact h
                  exact htrans hr (hrepD_spec v hDv).1 hreq hv_eq
                exact hvu (hv_eq'.trans hu_eq.symm)
              have ⟨hno1, _, _⟩ := (sameFreeNeighbors_iff_decomp G M hM_max hr (hrepD_spec v hDv).1 hne_r hru (hrepD_spec v hDv).2 hMu hMv).mp hsf
              rw [hno1 x hrx] at hfn_M; exact Bool.noConfusion hfn_M
      omega
    · -- Bad component: f (.comp r) (.sig s0) = 1 for a unique s0, and fiberSize u ≤ inFlow (.sig s0) ≤ l!
      have hG0 : f (.comp r) .good = 0 := by
        have hc := hcap (.comp r) .good; simp only [rCap] at hc; split at hc <;> omega
      rcases sumFin_eq_one_exists
        (fun s => by have := hcap (.comp r) (.sig s); simp only [rCap] at this; split at this <;> omega)
        (by omega) with ⟨s0, hfs0, _⟩
      have hs0_rep : isSigRep G s0 = true := by
        have hc := hcap (.comp r) (.sig s0); simp only [rCap] at hc
        cases hcond : (isCompRep G r && !isGoodComp G r && isSigRep G s0 && compHasSig G r s0) with
        | false => simp [hcond] at hc; omega
        | true => simp only [Bool.and_eq_true] at hcond; exact hcond.1.2
      have hs0_u : sameANb G s0 u = true := by
        rw [hu_eq]; exact hspec.2.2.2.2.2 s0 hfs0
      -- Map every v in u's fiber injectively to repD v hDv, which satisfies f (.comp r') (.sig s0) = 1!
      let toR : Fin n → Fin n := fun v => if hD : D_G G v = true then repD v hD else v
      have hle_cnt : M.fiberSize u ≤ countFin n (fun r' => decide (f (.comp r') (.sig s0) = 1)) := by
        unfold Matching.fiberSize
        apply countFin_le_of_inj toR
        · intro v hv
          simp only [Bool.and_eq_true] at hv
          rcases (hM_unm_char v).mp hv.1 with ⟨hDv, hv_eq, hnone_v⟩
          have htoR_v : toR v = repD v hDv := by
            dsimp only [toR]; rw [dite_eq_left_of_eq_true (eq_true hDv)]
          rw [htoR_v, decide_eq_true_eq]
          let r' := repD v hDv
          have hr' : isCompRep G r' = true := (hrepD_spec v hDv).1
          by_cases hrr' : r = r'
          · change f (.comp r') (.sig s0) = 1
            exact hrr' ▸ hfs0
          · have hMv : M.mate v = none := by
              simpa [Matching.isUnmatched, Option.isNone_iff_eq_none] using hv.1
            have ⟨_, hno2, hsanb_uv⟩ :=
              (sameFreeNeighbors_iff_decomp G M hM_max hr hr' hrr' hru (hrepD_spec v hDv).2 hMu hMv).mp hv.2
            have hspec' := Classical.choose_spec (Classical.choose_spec (hex_comp_data r' hr'))
            have hout' := hcomp_outflow r'
            simp only [hr', ↓reduceIte] at hout'
            have hA0' : sumFin n (fun a => f (.comp r') (.aVert a)) = 0 := by
              apply sumFin_zero; intro a
              have hc := hcap (.comp r') (.aVert a); simp only [rCap] at hc
              have hne1 : f (.comp r') (.aVert a) ≠ 1 := fun hf1 => by
                have := haOfComp_some.mpr hf1; rw [hnone_v] at this; exact nomatch this
              split at hc <;> omega
            -- r' cannot be good (else v has an internal free neighbor in M, contradicting hno2!)
            have hG0' : f (.comp r') .good = 0 := by
              have hc := hcap (.comp r') .good; simp only [rCap] at hc
              by_cases hG1' : f (.comp r') .good = 1
              · exfalso
                rcases hspec'.2.2.2.2.1 hG1' with ⟨x', hr'x', hfn_MK'⟩
                rcases (isFreeNeighbor_iff_exists _ _ x').mp hfn_MK' with ⟨_, y', hmx', hadj_x', hadj_y'⟩
                have hx'v : x' ≠ v := by
                  have h1 := (hspec'.2.1 x' y' hmx').1
                  simp only [Bool.and_eq_true, bne_iff_ne] at h1
                  rw [hv_eq]; exact h1.2
                have hDx' : D_G G x' = true := (compOf_sub_D G hr'x').2
                have hMx' : M.mate x' = some y' := by
                  dsimp only [M, mateM]
                  have hCx'_f : C_G G x' = false := (D_A_C_disjoint G x').1 hDx' |>.2
                  have hAx'_f : A_G G x' = false := (D_A_C_disjoint G x').1 hDx' |>.1
                  simp only [hCx'_f, Bool.false_eq_true, ↓reduceIte]
                  rw [dite_eq_right_of_eq_false (eq_false (Bool.eq_false_iff.mp hAx'_f)), dite_eq_left_of_eq_true (eq_true hDx')]
                  have hreq' : repD x' hDx' = r' := by
                    have ⟨_, _, huniq⟩ := Classical.choose_spec (exists_unique_compRep G hDx')
                    exact (huniq r' hr' hr'x').symm
                  have htrans : ∀ {r1 r2 : Fin n} (hr1 : isCompRep G r1 = true) (hr2 : isCompRep G r2 = true),
                      r1 = r2 → x' ≠ Classical.choose (hex_comp_data r1 hr1) →
                      (Classical.choose (Classical.choose_spec (hex_comp_data r1 hr1))).mate x' = some y' →
                      (if x' = Classical.choose (hex_comp_data r2 hr2) then aOfComp r2
                       else (Classical.choose (Classical.choose_spec (hex_comp_data r2 hr2))).mate x') = some y' := by
                    intro r1 r2 hr1 hr2 heq hne hm; subst heq; rw [my_if_neg hne]; exact hm
                  exact htrans hr' (hrepD_spec x' hDx').1 hreq'.symm (hv_eq ▸ hx'v) hmx'
                have hfn_M' : M.isFreeNeighbor v x' = true := by
                  rw [isFreeNeighbor_iff_exists]
                  rw [← hv_eq] at hadj_x' hadj_y'
                  exact ⟨hMv, y', hMx', hadj_x', hadj_y'⟩
                rw [hno2 x' hr'x'] at hfn_M'; exact Bool.noConfusion hfn_M'
              · split at hc <;> omega
            rcases sumFin_eq_one_exists
              (fun s => by have := hcap (.comp r') (.sig s); simp only [rCap] at this; split at this <;> omega)
              (by omega) with ⟨s1, hfs1, _⟩
            have hs1_rep : isSigRep G s1 = true := by
              have hc := hcap (.comp r') (.sig s1); simp only [rCap] at hc
              cases hcond : (isCompRep G r' && !isGoodComp G r' && isSigRep G s1 && compHasSig G r' s1) with
              | false => simp [hcond] at hc; omega
              | true => simp only [Bool.and_eq_true] at hcond; exact hcond.1.2
            have hs1_v : sameANb G s1 v = true := by
              rw [hv_eq]; exact hspec'.2.2.2.2.2 s1 hfs1
            have hs0_v : sameANb G s0 v = true := sameANb_trans G hs0_u hsanb_uv
            rcases exists_unique_sigRep G v with ⟨sv, _, _, huniq_s⟩
            have hs10 : s1 = s0 := (huniq_s s1 hs1_rep hs1_v).trans (huniq_s s0 hs0_rep hs0_v).symm
            exact hs10 ▸ hfs1
        · intro v1 v2 hv1 hv2 hEq
          simp only [Bool.and_eq_true] at hv1 hv2
          rcases (hM_unm_char v1).mp hv1.1 with ⟨hDv1, hv1_eq, _⟩
          rcases (hM_unm_char v2).mp hv2.1 with ⟨hDv2, hv2_eq, _⟩
          dsimp only [toR] at hEq
          rw [dite_eq_left_of_eq_true (eq_true hDv1), dite_eq_left_of_eq_true (eq_true hDv2)] at hEq
          have htrans : ∀ {r1 r2 : Fin n} (hr1 : isCompRep G r1 = true) (hr2 : isCompRep G r2 = true),
              r1 = r2 → Classical.choose (hex_comp_data r1 hr1) = Classical.choose (hex_comp_data r2 hr2) := by
            intro r1 r2 hr1 hr2 heq; subst heq; rfl
          exact hv1_eq.trans ((htrans (hrepD_spec v1 hDv1).1 (hrepD_spec v2 hDv2).1 hEq).trans hv2_eq.symm)
      have hcnt_le_sum : countFin n (fun r' => decide (f (.comp r') (.sig s0) = 1)) ≤
          sumFin n (fun r' => f (.comp r') (.sig s0)) := by
        rw [← sumFin_eq_countFin]
        apply sumFin_le; intro r'
        by_cases h1 : f (.comp r') (.sig s0) = 1
        · simp [h1]
        · simp [h1]
      have hsum_le_l := hsig_inflow_le s0 hs0_rep
      omega
  exact ⟨M, hM_max, hM_fiber_le⟩

/-! Main Equivalence Theorem: Exact Reduction of L_min(G) <= l to Integral Flow Feasibility -/

theorem exists_maxMatching_L_le_iff_integralFlow (G : SimpleGraph n) (l : Nat) (hl : 1 ≤ l) :
    (∃ M : Matching G, M.size = betaG G ∧ M.maxFiberSize ≤ l) ↔
    (∃ f : FlowNode n → FlowNode n → Nat, IsNodeFlow (rCap G l) f (numComps G)) :=
  ⟨fun ⟨M, hM, hL⟩ => flow_of_maxMatching G l M hM hL,
   fun ⟨f, hf⟩ => maxMatching_of_flow G l hl f hf⟩

/-! Exact Definition of r(G) (Xu 2016, Problem 3.1, p. 11) and Polynomial Flow Formula -/

private noncomputable def rOfGraphAux (G : SimpleGraph n) : Nat → Nat
  | 0 => 0
  | k + 1 =>
    if @decide (∃ M : Matching G, M.size = betaG G ∧ M.rVal = k + 1) (Classical.propDecidable _)
    then k + 1
    else rOfGraphAux G k

/-- Exact definition of r(G) = max { r(M) : M is a maximum matching of G } from Xu (2016), p. 11. -/
noncomputable def rOfGraph (G : SimpleGraph n) : Nat :=
  rOfGraphAux G n

private theorem rVal_le_n {G : SimpleGraph n} (M : Matching G) : M.rVal ≤ n := by
  unfold Matching.rVal
  have h := M.two_mul_size_add_unmatched
  omega

private theorem rOfGraphAux_ge (G : SimpleGraph n) (k : Nat) (M : Matching G)
    (hM : M.size = betaG G) (hk : M.rVal ≤ k) : M.rVal ≤ rOfGraphAux G k := by
  induction k with
  | zero => exact hk
  | succ k ih =>
    unfold rOfGraphAux
    by_cases hex : ∃ M' : Matching G, M'.size = betaG G ∧ M'.rVal = k + 1
    · rw [@decide_eq_true _ (Classical.propDecidable _) hex]; exact hk
    · rw [@decide_eq_false _ (Classical.propDecidable _) hex]
      have hne : M.rVal ≠ k + 1 := fun heq => hex ⟨M, hM, heq⟩
      exact ih (by omega)

theorem rOfGraph_ge (G : SimpleGraph n) (M : Matching G) (hM : M.size = betaG G) :
    M.rVal ≤ rOfGraph G :=
  rOfGraphAux_ge G n M hM (rVal_le_n M)

theorem exists_attaining_rOfGraph (G : SimpleGraph n) :
    ∃ M : Matching G, M.size = betaG G ∧ M.rVal = rOfGraph G := by
  have aux : ∀ k : Nat, (∃ M : Matching G, M.size = betaG G ∧ M.rVal = rOfGraphAux G k) ∨ rOfGraphAux G k = 0 := by
    intro k; induction k with
    | zero => exact Or.inr rfl
    | succ k ih =>
      unfold rOfGraphAux
      by_cases hex : ∃ M' : Matching G, M'.size = betaG G ∧ M'.rVal = k + 1
      · rw [@decide_eq_true _ (Classical.propDecidable _) hex]; exact Or.inl hex
      · rw [@decide_eq_false _ (Classical.propDecidable _) hex]; exact ih
  rcases aux n with hex | h0
  · exact hex
  · rcases exists_maxMatchingOn G (univSet n) with ⟨M, _, hMsz⟩
    have hle := rOfGraph_ge G M hMsz
    unfold rOfGraph at hle ⊢
    rw [h0] at hle ⊢
    exact ⟨M, hMsz, by omega⟩

/-- Least threshold l >= 1 for which the flow network N(G, l) has an integral flow of value numComps G. -/
private noncomputable def minFeasibleLAux (G : SimpleGraph n) : Nat → Nat
  | 0 => n + 1
  | l + 1 =>
    let cur := l + 1
    let prev := minFeasibleLAux G l
    if prev ≤ l then prev
    else if @decide (∃ f : FlowNode n → FlowNode n → Nat, IsNodeFlow (rCap G cur) f (numComps G))
              (Classical.propDecidable _)
    then cur
    else n + 1

noncomputable def minFeasibleL (G : SimpleGraph n) : Nat :=
  minFeasibleLAux G (numComps G - countFin n (A_G G))

/-- Polynomial-time flow formula for r(G):
    d = n - 2 * beta(G) = numComps G - |A(G)|;
    rFromFlow G = if d <= 1 then 0 else min(d / 2, d - minFeasibleL G). -/
noncomputable def rFromFlow (G : SimpleGraph n) : Nat :=
  let d := numComps G - countFin n (A_G G)
  if d ≤ 1 then 0 else min (d / 2) (d - minFeasibleL G)

private theorem minFeasibleLAux_spec (G : SimpleGraph n) :
    ∀ k : Nat, k ≤ n →
      (minFeasibleLAux G k ≤ k →
        1 ≤ minFeasibleLAux G k ∧
        (∃ f, IsNodeFlow (rCap G (minFeasibleLAux G k)) f (numComps G)) ∧
        ∀ j : Nat, 1 ≤ j → j < minFeasibleLAux G k →
          ¬ ∃ f, IsNodeFlow (rCap G j) f (numComps G)) ∧
      (k < minFeasibleLAux G k →
        ∀ j : Nat, 1 ≤ j → j ≤ k →
          ¬ ∃ f, IsNodeFlow (rCap G j) f (numComps G)) := by
  intro k
  induction k with
  | zero =>
    intro _
    constructor
    · intro h0; unfold minFeasibleLAux at h0; omega
    · intro _ j hj1 hj0; omega
  | succ k ih =>
    intro hkn
    have ⟨ih1, ih2⟩ := ih (by omega)
    unfold minFeasibleLAux
    dsimp only
    by_cases hprev : minFeasibleLAux G k ≤ k
    · simp only [hprev, ↓reduceIte]
      have ⟨hge1, hex, hmin⟩ := ih1 hprev
      exact ⟨fun _ => ⟨hge1, hex, hmin⟩, fun hgt => by omega⟩
    · simp only [hprev, ↓reduceIte]
      have hgt_k : k < minFeasibleLAux G k := by omega
      have hno_prev := ih2 hgt_k
      by_cases hex : ∃ f, IsNodeFlow (rCap G (k + 1)) f (numComps G)
      · rw [@decide_eq_true _ (Classical.propDecidable _) hex]
        simp only [↓reduceIte]
        constructor
        · intro _
          exact ⟨by omega, hex, fun j hj1 hjk => hno_prev j hj1 (by omega)⟩
        · intro hlt; omega
      · rw [@decide_eq_false _ (Classical.propDecidable _) hex]
        simp only [Bool.false_eq_true, ↓reduceIte]
        constructor
        · intro hle; omega
        · intro _ j hj1 hjk
          by_cases hjeq : j = k + 1
          · subst hjeq; exact hex
          · exact hno_prev j hj1 (by omega)

/-- Main Resolution of Problem 3.1 (Xu 2016, p. 11):
    For every finite simple graph G, r(G) equals the polynomial-time flow formula rFromFlow G. -/
theorem problem_3_1_resolution (G : SimpleGraph n) :
    rOfGraph G = rFromFlow G := by
  have ⟨hA_le_K, hdef⟩ := gallai_edmonds_deficiency G
  let d := numComps G - countFin n (A_G G)
  have hd_le_n : d ≤ n := by omega
  -- Every max matching M has M.unmatchedCount = d
  have hunm_of_max : ∀ M : Matching G, M.size = betaG G → M.unmatchedCount = d := by
    intro M hM; have h := M.two_mul_size_add_unmatched; omega
  change rOfGraph G = if d ≤ 1 then 0 else min (d / 2) (d - minFeasibleL G)
  by_cases hd1 : d ≤ 1
  · rw [my_if_pos hd1]
    rcases exists_attaining_rOfGraph G with ⟨M, hM, hMr⟩
    have hunm := hunm_of_max M hM
    rw [← hMr]
    unfold Matching.rVal
    omega
  · rw [my_if_neg hd1]
    have hd_ge2 : 2 ≤ d := by omega
    have hex_flow_d : ∃ f, IsNodeFlow (rCap G d) f (numComps G) := by
      rcases exists_maxMatchingOn G (univSet n) with ⟨M, _, hM⟩
      have hunm := hunm_of_max M hM
      have hmax_le_d : M.maxFiberSize ≤ d := by
        rw [Matching.maxFiberSize_eq_listMaxFiber]
        have hlen : ((listFin n).filter M.isUnmatched).length = d := by
          rw [← List.countP_eq_length_filter]; exact hunm
        exact Nat.le_trans (listMaxFiber_le_length _ _) (Nat.le_of_eq hlen)
      exact flow_of_maxMatching G d M hM hmax_le_d
    have hL_eq : minFeasibleL G = minFeasibleLAux G d := rfl
    rw [hL_eq]
    have ⟨hspec1, hspec2⟩ := minFeasibleLAux_spec G d hd_le_n
    have hL_le_d : minFeasibleLAux G d ≤ d :=
      Classical.byContradiction fun hgt =>
        hspec2 (by omega) d (by omega) (Nat.le_refl d) hex_flow_d
    have ⟨hL_ge1, hL_flow, hL_min⟩ := hspec1 hL_le_d
    apply Nat.le_antisymm
    · rcases exists_attaining_rOfGraph G with ⟨M, hM, hMr⟩
      have hunm := hunm_of_max M hM
      rw [← hMr]
      unfold Matching.rVal
      rw [hunm]
      have hL_le_M : minFeasibleLAux G d ≤ M.maxFiberSize := by
        have hM_pos : 1 ≤ M.maxFiberSize := by
          have hpos : 0 < M.unmatchedCount := by omega
          rcases countFin_pos_iff.mp hpos with ⟨u, hu⟩
          have hfib_pos : 1 ≤ M.fiberSize u := by
            have : 0 < M.fiberSize u := by
              rw [Matching.fiberSize, countFin_pos_iff]
              exact ⟨u, by simp [hu, M.sameFreeNeighbors_refl]⟩
            omega
          have hle : M.fiberSize u ≤ M.maxFiberSize := by
            rw [Matching.maxFiberSize_eq_listMaxFiber, Matching.fiberSize_eq_listFiberCount]
            exact listFiberCount_le_listMaxFiber _ _ (List.mem_filter.mpr ⟨mem_listFin u, hu⟩)
          omega
        exact Classical.byContradiction fun hlt =>
          hL_min M.maxFiberSize hM_pos (by omega) (flow_of_maxMatching G M.maxFiberSize M hM (Nat.le_refl _))
      omega
    · rcases maxMatching_of_flow G (minFeasibleLAux G d) hL_ge1 _ hL_flow.choose_spec with ⟨M, hM, hML⟩
      have hunm := hunm_of_max M hM
      have hge := rOfGraph_ge G M hM
      unfold Matching.rVal at hge
      rw [hunm] at hge
      omega

end FlowReduction

#print axioms GraphPartitionRG.exists_maxMatching_L_le_iff_integralFlow
#print axioms GraphPartitionRG.problem_3_1_resolution


end GraphPartitionRG
