/-
Copyright 2026 The Formal Conjectures Authors.
Copyright 2026 Inaccessible-Aleph.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import Mathlib

/-!
# Solution: Erdős Problem 629, Hanson–MacGillivray–Toft recursion

Self-contained Lean 4 proof of `Erdos629.erdos_629.variants.hmt_recursion`:
$$n(k) \le k \cdot n(k - 2) + 2^k \qquad (k \ge 2),$$
due to Hanson, MacGillivray, and Toft [HMT96], *Choosability of bipartite graphs*,
Ars Combin. 44 (1996), 183–192.

## Proof overview

Given a bipartite graph $H$ on $m = n(k - 2)$ vertices that is not $(k - 2)$-choosable (witnessed
by a list assignment $L_H$ shifted upward by $2k$ so that all internal colours lie in
$[2k, \infty)$), we form a complete bipartite graph $G$ on $k \cdot m + 2^k$ vertices:
- $k$ disjoint copies of $H$, all sharing the same shifted internal lists $L_H'$, where every
  vertex in copy $i \in \mathrm{Fin}\ k$ receives the fresh pair $P_i = \{2i, 2i + 1\}$;
- two half-cubes of transversal vertices of total size $2^k$:
  $W_L = \{f : \mathrm{Fin}\ k \to \mathrm{Bool} \mid \mathrm{parity}(f) = 0\}$ on side `0` and
  $W_R = \{f : \mathrm{Fin}\ k \to \mathrm{Bool} \mid \mathrm{parity}(f) = k + 1 \pmod 2\}$
  on side `1`, each assigned the transversal list $\{2i + [f(i)] \mid i \in \mathrm{Fin}\ k\}$.

This single `ZMod 2` parity choice unifies even and odd $k \ge 2$ and works down to the boundary
$k = 2$ (where $n(0) = 1$, witnessed by $K_1$ with empty list).
-/

@[expose] public section

namespace SimpleGraph

/--
A graph $G$ is $k$-choosable if for any assignment of a list of $k$ colours to each vertex of $G$
(perhaps different lists for different vertices) a colouring of each vertex by a colour on its list
can be chosen such that adjacent vertices receive distinct colours.
-/
def IsKChoosable {V : Type*} (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∀ L : V → Finset ℕ, (∀ v, (L v).card = k) → ∃ C : G.Coloring ℕ, ∀ v, C v ∈ L v

/--
The list chromatic number $\chi_L(G)$, defined to be the minimal $k$ such that $G$ is
$k$-choosable. It is `0` if $G$ is not $k$-choosable for any $k$, which can only happen for an
infinite graph.
-/
noncomputable def listChromaticNumber {V : Type*} (G : SimpleGraph V) : ℕ :=
  sInf {k : ℕ | IsKChoosable G k}

end SimpleGraph

open SimpleGraph

namespace Erdos629

/-- $n(k)$: the least number of vertices of a bipartite graph $G$ with $\chi_L(G) > k$.
Bipartite means `Colorable 2`, as in [ERT80], which asks for the least number of nodes of a
$2$-colorable graph that is not $k$-choosable. -/
noncomputable def n (k : ℕ) : ℕ :=
  sInf {m : ℕ | ∃ G : SimpleGraph (Fin m), G.Colorable 2 ∧ k < G.listChromaticNumber}

/-! ### Section 1: Basic list-choosability API for finite graphs -/

/--
List-choosability is monotone in the list size: if $G$ is $j$-choosable and $j \le k$, then $G$ is
$k$-choosable.

- **Intuition**: shrink each $k$-element list $L(v)$ to an arbitrary $j$-element subset
  $L'(v) \subseteq L(v)$ via `Finset.exists_subset_card_eq`, then apply $j$-choosability.
- **Necessity of hypotheses**: without $j \le k$, the reverse fails: $K_2$ is $2$-choosable but
  not $1$-choosable.
-/
lemma isKChoosable_mono {V : Type*} {G : SimpleGraph V} {j k : ℕ} (hjk : j ≤ k)
    (hG : G.IsKChoosable j) : G.IsKChoosable k := by
  intro L hL
  have hsub : ∀ v : V, ∃ s ⊆ L v, s.card = j := fun v ↦
    Finset.exists_subset_card_eq (hL v ▸ hjk)
  choose L' hL'_sub hL'_card using hsub
  obtain ⟨C, hC⟩ := hG L' hL'_card
  exact ⟨C, fun v ↦ hL'_sub v (hC v)⟩

/--
Every simple graph on `Fin m` is $m$-choosable.

- **Intuition**: by induction on `m`, greedily colour the induced subgraph on `Fin m` using
  $m$-element sublists of the $(m + 1)$-element lists, leaving at most $m$ colours used so the
  last vertex `Fin.last m` always has an available colour in its $(m + 1)$-element list.
- **Necessity of hypotheses**: finiteness of the vertex set is essential; an infinite complete
  graph is not $k$-choosable for any finite $k$, and $K_m$ is not $(m - 1)$-choosable.
-/
lemma isKChoosable_fin_self (m : ℕ) (G : SimpleGraph (Fin m)) : G.IsKChoosable m := by
  induction m with
  | zero =>
    intro L _
    exact ⟨Coloring.mk Fin.elim0 (fun {v} ↦ Fin.elim0 v), fun v ↦ Fin.elim0 v⟩
  | succ m ih =>
    intro L hL
    let G' : SimpleGraph (Fin m) := G.comap Fin.castSucc
    have hsub : ∀ v : Fin m, ∃ s ⊆ L v.castSucc, s.card = m := fun v ↦
      Finset.exists_subset_card_eq (by rw [hL v.castSucc]; omega)
    choose L' hL'_sub hL'_card using hsub
    obtain ⟨C', hC'⟩ := ih G' L' hL'_card
    let used : Finset ℕ := Finset.univ.image (fun v : Fin m ↦ C' v)
    have hused_lt : used.card < (L (Fin.last m)).card := by
      calc used.card
          ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_image_le
        _ = m := Finset.card_fin m
        _ < m + 1 := Nat.lt_succ_self m
        _ = (L (Fin.last m)).card := (hL (Fin.last m)).symm
    obtain ⟨cLast, hcLast_mem, hcLast_notMem⟩ :=
      Finset.exists_mem_notMem_of_card_lt_card hused_lt
    refine ⟨Coloring.mk (Fin.lastCases cLast (fun v ↦ C' v)) ?_, ?_⟩
    · intro u v
      refine Fin.lastCases ?_ (fun u' ↦ ?_) u
      · refine Fin.lastCases ?_ (fun v' ↦ ?_) v
        · intro huv
          exact False.elim (G.ne_of_adj huv rfl)
        · intro _ heq
          simp only [Fin.lastCases_last, Fin.lastCases_castSucc] at heq
          exact hcLast_notMem
            (heq ▸ Finset.mem_image_of_mem (fun w ↦ C' w) (Finset.mem_univ v'))
      · refine Fin.lastCases ?_ (fun v' ↦ ?_) v
        · intro _ heq
          simp only [Fin.lastCases_last, Fin.lastCases_castSucc] at heq
          exact hcLast_notMem
            (heq.symm ▸ Finset.mem_image_of_mem (fun w ↦ C' w) (Finset.mem_univ u'))
        · intro huv
          simp only [Fin.lastCases_castSucc]
          exact C'.valid huv
    · intro v
      refine Fin.lastCases ?_ (fun v' ↦ ?_) v
      · change Fin.lastCases cLast (fun w ↦ C' w) (Fin.last m) ∈ L (Fin.last m)
        simpa using hcLast_mem
      · change Fin.lastCases cLast (fun w ↦ C' w) v'.castSucc ∈ L v'.castSucc
        simpa using hL'_sub v' (hC' v')

/--
For a finite graph $G$ on `Fin m`, $\chi_L(G) > k$ holds if and only if $G$ is not $k$-choosable.

- **Intuition**: `isKChoosable_fin_self` ensures $\{j \mid G.\mathrm{IsKChoosable}\ j\}$ is
  nonempty (avoiding the `Nat.sInf ∅ = 0` degeneracy), and `isKChoosable_mono` makes it upward
  closed. Note that when $m = 0$, $G$ is $0$-choosable so both sides are false.
- **Necessity of hypotheses**: without finiteness, an infinite graph with no finite choosability
  has `listChromaticNumber G = sInf ∅ = 0`, so `k < G.listChromaticNumber` is false even though
  `¬ G.IsKChoosable k`.
-/
lemma lt_listChromaticNumber_iff_not_isKChoosable {m : ℕ} (G : SimpleGraph (Fin m)) (k : ℕ) :
    k < G.listChromaticNumber ↔ ¬ G.IsKChoosable k := by
  constructor
  · intro hlt hk
    have hle : G.listChromaticNumber ≤ k := Nat.sInf_le hk
    omega
  · intro hnot
    have hne : {j : ℕ | G.IsKChoosable j}.Nonempty := ⟨m, isKChoosable_fin_self m G⟩
    have hmem : G.IsKChoosable G.listChromaticNumber := Nat.sInf_mem hne
    by_contra hle
    exact hnot (isKChoosable_mono (Nat.le_of_not_lt hle) hmem)

/--
Non-$k$-choosability transfers across vertex equivalences via `SimpleGraph.comap`.

- **Intuition**: pull a witness list assignment $L$ on $W$ back along $e : V \simeq W$; any proper
  $(L \circ e)$-colouring of $G.\mathrm{comap}\ e$ pushes forward along $e^{-1}$ to a proper
  $L$-colouring of $G$.
- **Necessity of hypotheses**: bijectivity (`Equiv`) is needed so that every vertex of $W$ obtains
  a colour; a non-surjective injection $e$ can produce an induced subgraph that is $k$-choosable
  even when $G$ is not (e.g. a single vertex inside $K_2$ for $k = 1$).
-/
lemma not_isKChoosable_comap_equiv {V W : Type*} {G : SimpleGraph W} (e : V ≃ W) {k : ℕ}
    (h : ¬ G.IsKChoosable k) : ¬ (G.comap e).IsKChoosable k := by
  intro hcomap
  apply h
  intro L hL
  obtain ⟨C, hC⟩ := hcomap (fun v ↦ L (e v)) (fun v ↦ hL (e v))
  refine ⟨Coloring.mk (fun w ↦ C (e.symm w)) ?_, ?_⟩
  · intro w₁ w₂ hadj
    apply C.valid
    change G.Adj (e (e.symm w₁)) (e (e.symm w₂))
    simpa using hadj
  · intro w
    change C (e.symm w) ∈ L w
    simpa using hC (e.symm w)

/-! ### Section 2: Hypercube parity in `ZMod 2` -/

/-- The mod-`2` Hamming weight of a Boolean vector `f : Fin k → Bool`. -/
def bitParity {k : ℕ} (f : Fin k → Bool) : ZMod 2 :=
  ∑ i : Fin k, if f i then 1 else 0

/--
Flipping a single coordinate `j` of `f : Fin k → Bool` adds `1` to `bitParity f` in `ZMod 2`.

- **Intuition**: only the `j`-th summand changes, and
  `(if !b then 1 else 0) = (if b then 1 else 0) + 1` in `ZMod 2` for both `b = false` and
  `b = true`.
- **Necessity of hypotheses**: no side conditions are needed beyond `j : Fin k`; this fails in
  `ℤ` because flipping `true` to `false` subtracts `1` rather than adding `1`.
-/
lemma bitParity_update_not {k : ℕ} (f : Fin k → Bool) (j : Fin k) :
    bitParity (Function.update f j (!f j)) = bitParity f + 1 := by
  unfold bitParity
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j),
    ← Finset.add_sum_erase _ (fun i ↦ if f i then (1 : ZMod 2) else 0) (Finset.mem_univ j)]
  have hrest :
      ∑ i ∈ Finset.univ.erase j, (if Function.update f j (!f j) i then (1 : ZMod 2) else 0) =
        ∑ i ∈ Finset.univ.erase j, (if f i then (1 : ZMod 2) else 0) := by
    refine Finset.sum_congr rfl (fun i hi ↦ ?_)
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  rw [hrest, Function.update_self]
  have hflip : ∀ b : Bool, (if !b then (1 : ZMod 2) else 0) = (if b then 1 else 0) + 1 := by
    decide
  rw [hflip (f j)]
  ring

/--
Bitwise complementation shifts `bitParity f` by `(k : ZMod 2)`.

- **Intuition**: each of the `k` summands increases by `1` in `ZMod 2`, so the total sum increases
  by `∑ _ : Fin k, (1 : ZMod 2) = k`.
- **Necessity of hypotheses**: the shift by `(k : ZMod 2)` is the exact reason even $k$ preserves
  parity while odd $k$ reverses it.
-/
lemma bitParity_comp {k : ℕ} (f : Fin k → Bool) :
    bitParity (fun i ↦ !f i) = bitParity f + (k : ZMod 2) := by
  unfold bitParity
  have hflip : ∀ b : Bool, (if !b then (1 : ZMod 2) else 0) = (if b then 1 else 0) + 1 := by
    decide
  simp_rw [hflip]
  rw [Finset.sum_add_distrib]
  simp

/--
Given any vector `f`, coordinate `j`, and target parity `t : ZMod 2`, some choice of bit `b` at
coordinate `j` achieves `bitParity (Function.update f j b) = t`.

- **Intuition**: `b = f j` leaves `bitParity` unchanged and `b = !f j` adds `1` in `ZMod 2`; since
  `ZMod 2` has only two elements `{0, 1}`, one of the two equals `t`.
- **Necessity of hypotheses**: requires the existence of a free coordinate `j : Fin k` (which fails
  when $k = 0$ and `t = 1`).
-/
lemma exists_update_bitParity_eq {k : ℕ} (f : Fin k → Bool) (j : Fin k) (t : ZMod 2) :
    ∃ b : Bool, bitParity (Function.update f j b) = t := by
  by_cases h : bitParity f = t
  · exact ⟨f j, by simpa using h⟩
  · refine ⟨!f j, ?_⟩
    rw [bitParity_update_not]
    have h2 : ∀ a b : ZMod 2, a ≠ b → a + 1 = b := by decide
    exact h2 (bitParity f) t h

/--
For $k \ge 1$, the two parity halves of the $k$-dimensional hypercube have equal cardinality.

- **Intuition**: flipping coordinate `0` (`⟨0, hk⟩`) is an involution sending `{bitParity = t}`
  bijectively onto `{bitParity = t + 1}`.
- **Necessity of hypotheses**: `1 ≤ k` is essential; for $k = 0$, `{bitParity = 0}` has cardinality
  `1` while `{bitParity = 1}` is empty.
-/
lemma card_halfCube_eq {k : ℕ} (hk : 1 ≤ k) (t : ZMod 2) :
    Fintype.card {f : Fin k → Bool // bitParity f = t} =
      Fintype.card {f : Fin k → Bool // bitParity f = t + 1} := by
  let j0 : Fin k := ⟨0, hk⟩
  have hadd2 : ∀ x : ZMod 2, x + 1 + 1 = x := by decide
  refine Fintype.card_congr
    { toFun := fun ⟨f, hf⟩ ↦ ⟨Function.update f j0 (!f j0), by rw [bitParity_update_not, hf]⟩
      invFun := fun ⟨f, hf⟩ ↦
        ⟨Function.update f j0 (!f j0), by rw [bitParity_update_not, hf, hadd2]⟩
      left_inv := fun ⟨f, _⟩ ↦ by
        ext i
        by_cases hi : i = j0
        · subst hi
          simp
        · simp [Function.update_of_ne hi]
      right_inv := fun ⟨f, _⟩ ↦ by
        ext i
        by_cases hi : i = j0
        · subst hi
          simp
        · simp [Function.update_of_ne hi] }

/--
For $k \ge 1$ and any two target parities `t₁, t₂ : ZMod 2` (equal or distinct), the disjoint union
of the corresponding half-cubes has cardinality $2^k$.

- **Intuition**: both halves have the same size by `card_halfCube_eq`, and the halves for `0` and
  `1` partition `Fin k → Bool`, whose cardinality is `2 ^ k`.
- **Necessity of hypotheses**: `1 ≤ k` is essential; for $k = 0$ and `t₁ = t₂ = 0`, the disjoint
  union has cardinality `2 ≠ 2 ^ 0 = 1`.
-/
lemma card_halfCube_sum {k : ℕ} (hk : 1 ≤ k) (t₁ t₂ : ZMod 2) :
    Fintype.card
        ({f : Fin k → Bool // bitParity f = t₁} ⊕ {f : Fin k → Bool // bitParity f = t₂}) =
      2 ^ k := by
  have h01 : Fintype.card {f : Fin k → Bool // bitParity f = 0} =
      Fintype.card {f : Fin k → Bool // bitParity f = 1} := by
    simpa using card_halfCube_eq hk 0
  have hsame : ∀ t : ZMod 2,
      Fintype.card {f : Fin k → Bool // bitParity f = t} =
        Fintype.card {f : Fin k → Bool // bitParity f = 0} := by
    intro t
    fin_cases t
    · rfl
    · exact h01.symm
  have hpart : Fintype.card {f : Fin k → Bool // bitParity f = 0} +
      Fintype.card {f : Fin k → Bool // bitParity f = 1} = 2 ^ k := by
    have h1 : ∀ f : Fin k → Bool, (bitParity f = 1) ↔ ¬ bitParity f = 0 := by
      intro f
      have hne : ∀ x : ZMod 2, x = 1 ↔ x ≠ 0 := by decide
      exact hne (bitParity f)
    have heq : Fintype.card {f : Fin k → Bool // bitParity f = 1} =
        Fintype.card {f : Fin k → Bool // ¬ bitParity f = 0} :=
      Fintype.card_congr (Equiv.subtypeEquivRight h1)
    rw [heq, Fintype.card_subtype_compl, Nat.add_sub_of_le (Fintype.card_subtype_le _)]
    simp
  rw [Fintype.card_sum, hsame t₁, hsame t₂]
  conv_lhs => rhs; rw [h01]
  exact hpart

/-! ### Section 3: The Hanson–MacGillivray–Toft construction -/

/-- Left half-cube of transversal vertices (always even Hamming weight). -/
abbrev HMTLeft (k : ℕ) := {f : Fin k → Bool // bitParity f = 0}

/-- Right half-cube of transversal vertices (odd weight for even $k$, even weight for odd $k$). -/
abbrev HMTRight (k : ℕ) := {f : Fin k → Bool // bitParity f = (k : ZMod 2) + 1}

/-- Vertex type of the HMT construction: $k$ copies of `Fin m` plus $2^k$ transversal vertices. -/
abbrev HMTVertex (k m : ℕ) := (Fin k × Fin m) ⊕ (HMTLeft k ⊕ HMTRight k)

/-- Bipartition side of each vertex in `HMTVertex k m`, inherited from `cH : Fin m → Fin 2`. -/
def hmtSide {k m : ℕ} (cH : Fin m → Fin 2) : HMTVertex k m → Fin 2
  | Sum.inl (_, v) => cH v
  | Sum.inr (Sum.inl _) => 0
  | Sum.inr (Sum.inr _) => 1

/-- Complete bipartite graph on `HMTVertex k m` induced by the bipartition `hmtSide cH`. -/
def hmtGraph (k : ℕ) {m : ℕ} (cH : Fin m → Fin 2) : SimpleGraph (HMTVertex k m) where
  Adj u v := hmtSide cH u ≠ hmtSide cH v
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ h rfl⟩

/-- The two fresh colours `2 * i` (for `false`) and `2 * i + 1` (for `true`) in pair `i`. -/
def hmtColor {k : ℕ} (i : Fin k) (b : Bool) : ℕ :=
  2 * i.val + if b then 1 else 0

/-- The $i$-th fresh colour pair $\{2i, 2i + 1\}$. -/
def hmtPair {k : ℕ} (i : Fin k) : Finset ℕ :=
  {hmtColor i false, hmtColor i true}

/-- The $k$-element transversal list selected by `f : Fin k → Bool` from the $k$ fresh pairs. -/
def hmtTransversal {k : ℕ} (f : Fin k → Bool) : Finset ℕ :=
  Finset.univ.image (fun i : Fin k ↦ hmtColor i (f i))

/--
The $k$-list assignment on `HMTVertex k m`:
- every copy `i` of `v : Fin m` receives the shared shifted list `(LH v).image (· + 2 * k)` united
  with the fresh pair `hmtPair i`;
- every transversal vertex `f` in `HMTLeft k` or `HMTRight k` receives `hmtTransversal f`.
-/
def hmtList {k m : ℕ} (LH : Fin m → Finset ℕ) : HMTVertex k m → Finset ℕ
  | Sum.inl (i, v) => (LH v).image (· + 2 * k) ∪ hmtPair i
  | Sum.inr (Sum.inl f) => hmtTransversal f.1
  | Sum.inr (Sum.inr f) => hmtTransversal f.1

/--
The constructed graph `hmtGraph cH` is bipartite (`Colorable 2`).

- **Intuition**: by definition, edges exist only between vertices with distinct `hmtSide cH` values,
  so `hmtSide cH : HMTVertex k m → Fin 2` is immediately a proper 2-colouring.
- **Necessity of hypotheses**: requires no hypotheses on `cH`, `k`, or `m`.
-/
lemma hmtGraph_colorable_two (k : ℕ) {m : ℕ} (cH : Fin m → Fin 2) :
    (hmtGraph k cH).Colorable 2 :=
  ⟨Coloring.mk (hmtSide cH) (fun h ↦ h)⟩

/--
Every vertex of `hmtGraph cH` receives a list of cardinality exactly `k` under `hmtList LH`,
provided every vertex of $H$ has an $(k - 2)$-element list under `LH`.

- **Intuition**: all shifted colours in `(LH v).image (· + 2 * k)` are `≥ 2 * k`, while both
  elements of `hmtPair i` are `< 2 * k` and distinct, giving `(k - 2) + 2 = k`; for transversal
  vertices, `i ↦ hmtColor i (f i)` is injective on `Fin k`, giving cardinality `k`.
- **Necessity of hypotheses**: `2 ≤ k` is needed so that `(k - 2) + 2 = k`; for $k = 1$,
  `k - 2 = 0` and `(k - 2) + 2 = 2 ≠ 1`.
-/
lemma hmtList_card {k m : ℕ} (hk : 2 ≤ k) {LH : Fin m → Finset ℕ}
    (hcard : ∀ v, (LH v).card = k - 2) (u : HMTVertex k m) :
    (hmtList LH u).card = k := by
  have hinj_trans : ∀ f : Fin k → Bool, Function.Injective (fun i : Fin k ↦ hmtColor i (f i)) := by
    intro f i j hij
    simp only [hmtColor] at hij
    ext
    cases hi : f i <;> cases hj : f j <;> simp [hi, hj] at hij <;> omega
  rcases u with ⟨i, v⟩ | (f | f)
  · simp only [hmtList]
    have hdisj : Disjoint ((LH v).image (· + 2 * k)) (hmtPair i) := by
      rw [Finset.disjoint_left]
      intro c hc1 hc2
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hc1
      simp [hmtPair, hmtColor] at hc2
      omega
    have hpair_card : (hmtPair i).card = 2 := by
      rw [hmtPair, Finset.card_pair]
      simp [hmtColor]
    rw [Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective _ (fun _ _ hab ↦ by omega), hcard v, hpair_card]
    omega
  · simp only [hmtList, hmtTransversal]
    rw [Finset.card_image_of_injective _ (hinj_trans f.1), Finset.card_fin]
  · simp only [hmtList, hmtTransversal]
    rw [Finset.card_image_of_injective _ (hinj_trans f.1), Finset.card_fin]

/--
Dichotomy for a non-list-colourable bipartite graph $H$: for every colour subset `S : Set ℕ`,
either some side-`0` vertex has its entire list disjoint from `S`, or some side-`1` vertex has its
entire list contained in `S`.

- **Intuition**: if every side-`0` vertex had a list colour in `S` and every side-`1` vertex had a
  list colour in `Sᶜ`, choosing one such colour per vertex would properly colour $H$ since every
  edge of $H$ joins side `0` to side `1` and `S` is disjoint from `Sᶜ`.
- **Necessity of hypotheses**:
  - Without `cH : H.Coloring (Fin 2)` (bipartiteness), an edge within side `0` could receive the
    same colour from `S`.
  - Without `hno`, e.g. $H = K_2$ with $L_H(0) = \{0\}, L_H(1) = \{1\}$ and $S = \{0\}$ violates
    both disjuncts.
-/
lemma exists_monochromatic_side_of_not_listColorable {m : ℕ} {H : SimpleGraph (Fin m)}
    (cH : H.Coloring (Fin 2)) {LH : Fin m → Finset ℕ}
    (hno : ¬ ∃ C : H.Coloring ℕ, ∀ v, C v ∈ LH v) (S : Set ℕ) :
    (∃ a : Fin m, cH a = 0 ∧ ∀ c ∈ LH a, c ∉ S) ∨
      (∃ b : Fin m, cH b = 1 ∧ ∀ c ∈ LH b, c ∈ S) := by
  by_contra h
  push Not at h
  obtain ⟨hA, hB⟩ := h
  have hpick : ∀ v : Fin m, ∃ c ∈ LH v, (cH v = 0 → c ∈ S) ∧ (cH v = 1 → c ∉ S) := by
    intro v
    have hv : cH v = 0 ∨ cH v = 1 := by omega
    rcases hv with h0 | h1
    · obtain ⟨c, hcL, hcS⟩ := hA v h0
      exact ⟨c, hcL, fun _ ↦ hcS, fun h1 ↦ by omega⟩
    · obtain ⟨c, hcL, hcS⟩ := hB v h1
      exact ⟨c, hcL, fun h0 ↦ by omega, fun _ ↦ hcS⟩
  choose col hcol_mem hcol0 hcol1 using hpick
  apply hno
  refine ⟨Coloring.mk col ?_, hcol_mem⟩
  intro u v huv heq
  have hne : cH u ≠ cH v := cH.valid huv
  have hu : cH u = 0 ∨ cH u = 1 := by omega
  have hv : cH v = 0 ∨ cH v = 1 := by omega
  rcases hu with hu0 | hu1 <;> rcases hv with hv0 | hv1
  · exact hne (hu0.trans hv0.symm)
  · exact hcol1 v hv1 (heq ▸ hcol0 u hu0)
  · exact hcol1 u hu1 (heq.symm ▸ hcol0 v hv0)
  · exact hne (hu1.trans hv1.symm)

/--
Core hypercube parity contradiction: no colour set `S : Set ℕ` can simultaneously avoid every
transversal in `HMTLeft k` (not contained in `Sᶜ`) and every transversal in `HMTRight k` (not
contained in `S`) while hitting `S` in every pair `hmtPair i` (or hitting `Sᶜ` in every pair).

- **Intuition**:
  - Suppose every pair hits `S`. If some pair `j` has both colours in `S`, fix choices in `S` on
    all other coordinates and choose coordinate `j` via `exists_update_bitParity_eq` to land in
    `HMTRight k`, contradicting `hR`. Otherwise every pair splits 1-1 between `S` and `Sᶜ`, giving
    a vector `f` with `hmtTransversal f ⊆ S` and its complement `fun i ↦ !f i` with
    `hmtTransversal ⊆ Sᶜ`; in `ZMod 2`, `bitParity f = k + 1` or `bitParity (fun i ↦ !f i) = 0`
    must hold, contradicting `hR` or `hL`.
  - The case where every pair hits `Sᶜ` is symmetric (using `HMTLeft k` if some pair lies wholly in
    `Sᶜ`, and the same 1-1 split argument otherwise).
- **Necessity of hypotheses**:
  - Without `hhit`, taking `S = {hmtColor 0 false, hmtColor 0 true}` (for $k = 2$) avoids both
    `HMTLeft 2` and `HMTRight 2` because pair `1` misses `S` while pair `0` misses `Sᶜ`.
  - Choosing `HMTRight k` with parity `(k : ZMod 2) + 1` rather than `1` is essential for odd $k$:
    when $k = 3$ and `S = {hmtColor 0 false, hmtColor 1 false, hmtColor 2 false}`, `f = (F, F, F)`
    has parity `0` and `(T, T, T)` has parity `1`, so `{parity = 0}` vs `{parity = 1}` misses `S`.
-/
lemma hmt_contradiction_of_all_hit {k : ℕ} (S : Set ℕ)
    (hL : ∀ f : HMTLeft k, ∃ c ∈ hmtTransversal f.1, c ∈ S)
    (hR : ∀ f : HMTRight k, ∃ c ∈ hmtTransversal f.1, c ∉ S)
    (hhit : (∀ i : Fin k, ∃ b : Bool, hmtColor i b ∈ S) ∨
      (∀ i : Fin k, ∃ b : Bool, hmtColor i b ∉ S)) : False := by
  have hsplit : ∀ f : Fin k → Bool,
      (∀ i, hmtColor i (f i) ∈ S) → (∀ i, hmtColor i (!f i) ∉ S) → False := by
    intro f hfS hfSc
    have hZ2 : ∀ x y : ZMod 2, x ≠ y + 1 → x + y = 0 := by decide
    by_cases hp : bitParity f = (k : ZMod 2) + 1
    · obtain ⟨c, hc_mem, hc_notS⟩ := hR ⟨f, hp⟩
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hc_mem
      exact hc_notS (hfS i)
    · have hp' : bitParity (fun i ↦ !f i) = 0 := by
        rw [bitParity_comp]
        exact hZ2 (bitParity f) (k : ZMod 2) hp
      obtain ⟨c, hc_mem, hc_S⟩ := hL ⟨fun i ↦ !f i, hp'⟩
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hc_mem
      exact hfSc i hc_S
  rcases hhit with hS | hSc
  · choose f hf using hS
    by_cases hboth : ∃ j : Fin k, hmtColor j (!f j) ∈ S
    · obtain ⟨j, hj⟩ := hboth
      obtain ⟨b, hb⟩ := exists_update_bitParity_eq f j ((k : ZMod 2) + 1)
      obtain ⟨c, hc_mem, hc_notS⟩ := hR ⟨Function.update f j b, hb⟩
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hc_mem
      by_cases hij : i = j
      · subst hij
        simp only [Function.update_self] at hc_notS
        have hfi := hf i
        cases hb' : b <;> cases hfj : f i <;>
          simp only [hb', hfj, Bool.not_false, Bool.not_true] at hc_notS hj hfi
        · exact hc_notS hfi
        · exact hc_notS hj
        · exact hc_notS hj
        · exact hc_notS hfi
      · simp only [Function.update_of_ne hij] at hc_notS
        exact hc_notS (hf i)
    · push Not at hboth
      exact hsplit f hf hboth
  · choose g hg using hSc
    by_cases hboth : ∃ j : Fin k, hmtColor j (!g j) ∉ S
    · obtain ⟨j, hj⟩ := hboth
      obtain ⟨b, hb⟩ := exists_update_bitParity_eq g j 0
      obtain ⟨c, hc_mem, hc_S⟩ := hL ⟨Function.update g j b, hb⟩
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hc_mem
      by_cases hij : i = j
      · subst hij
        simp only [Function.update_self] at hc_S
        have hgi := hg i
        cases hb' : b <;> cases hgj : g i <;>
          simp only [hb', hgj, Bool.not_false, Bool.not_true] at hc_S hj hgi
        · exact hgi hc_S
        · exact hj hc_S
        · exact hj hc_S
        · exact hgi hc_S
      · simp only [Function.update_of_ne hij] at hc_S
        exact hg i hc_S
    · push Not at hboth
      exact hsplit (fun i ↦ !g i) hboth (fun i ↦ by simpa using hg i)

/--
If $H$ on `Fin m` has 2-colouring `cH` and is not $(k - 2)$-choosable, then `hmtGraph cH` is not
$k$-choosable.

- **Intuition**: given a bad $(k - 2)$-list assignment `LH` for $H$, suppose `hmtGraph cH` admits a
  proper `(hmtList LH)`-colouring `C`, and let `S := {c | ∃ u, hmtSide cH u = 0 ∧ C u = c}`. Every
  side-`1` vertex takes a colour outside `S` because `hmtGraph cH` is complete bipartite. Applying
  `exists_monochromatic_side_of_not_listColorable` to the shifted lists `LH'` shows either every
  pair `hmtPair i` hits `S` or every pair hits `Sᶜ`, contradicting `hmt_contradiction_of_all_hit`.
- **Necessity of hypotheses**:
  - Without `2 ≤ k`, `hmtList_card` fails (`(k - 2) + 2 ≠ k`).
  - Without `¬ H.IsKChoosable (k - 2)`, e.g. $H = K_1$ with $k = 3$ ($k - 2 = 1$), `hmtGraph cH`
    has only $3 + 8 = 11 < 14 = n(3)$ vertices and is $3$-choosable.
-/
lemma not_isKChoosable_hmtGraph {k m : ℕ} (hk : 2 ≤ k) {H : SimpleGraph (Fin m)}
    (cH : H.Coloring (Fin 2)) (hH : ¬ H.IsKChoosable (k - 2)) :
    ¬ (hmtGraph k cH).IsKChoosable k := by
  unfold IsKChoosable at hH
  push Not at hH
  obtain ⟨LH, hLH_card, hLH_no⟩ := hH
  intro hchoos
  obtain ⟨C, hC⟩ := hchoos (hmtList LH) (hmtList_card hk hLH_card)
  let S : Set ℕ := {c | ∃ u, hmtSide cH u = 0 ∧ C u = c}
  have hside0 : ∀ u, hmtSide cH u = 0 → C u ∈ S := fun u hu ↦ ⟨u, hu, rfl⟩
  have hside1 : ∀ v, hmtSide cH v = 1 → C v ∉ S := by
    intro v hv ⟨u, hu, heq⟩
    have hadj : (hmtGraph k cH).Adj u v := by
      show hmtSide cH u ≠ hmtSide cH v
      rw [hu, hv]
      decide
    exact C.valid hadj heq
  have hL : ∀ f : HMTLeft k, ∃ c ∈ hmtTransversal f.1, c ∈ S := fun f ↦
    ⟨C (Sum.inr (Sum.inl f)), hC (Sum.inr (Sum.inl f)), hside0 _ rfl⟩
  have hR : ∀ f : HMTRight k, ∃ c ∈ hmtTransversal f.1, c ∉ S := fun f ↦
    ⟨C (Sum.inr (Sum.inr f)), hC (Sum.inr (Sum.inr f)), hside1 _ rfl⟩
  let LH' : Fin m → Finset ℕ := fun v ↦ (LH v).image (· + 2 * k)
  have hLH'_no : ¬ ∃ C' : H.Coloring ℕ, ∀ v, C' v ∈ LH' v := by
    rintro ⟨C', hC'⟩
    let C0 : H.Coloring ℕ := Coloring.mk (fun v ↦ C' v - 2 * k) (by
      intro u v huv heq
      obtain ⟨a, _, ha⟩ := Finset.mem_image.mp (hC' u)
      obtain ⟨b, _, hb⟩ := Finset.mem_image.mp (hC' v)
      exact C'.valid huv (by omega))
    obtain ⟨v, hv⟩ := hLH_no C0
    obtain ⟨a, ha, haeq⟩ := Finset.mem_image.mp (hC' v)
    have hsub : C' v - 2 * k = a := by omega
    exact hv (by change C' v - 2 * k ∈ LH v; exact hsub ▸ ha)
  have hhit : (∀ i : Fin k, ∃ b : Bool, hmtColor i b ∈ S) ∨
      (∀ i : Fin k, ∃ b : Bool, hmtColor i b ∉ S) := by
    rcases exists_monochromatic_side_of_not_listColorable cH hLH'_no S with
      ⟨a, ha0, haS⟩ | ⟨b, hb1, hbS⟩
    · left
      intro i
      have hmem : C (Sum.inl (i, a)) ∈ LH' a ∪ hmtPair i := hC (Sum.inl (i, a))
      have hinS : C (Sum.inl (i, a)) ∈ S := hside0 (Sum.inl (i, a)) ha0
      rcases Finset.mem_union.mp hmem with h1 | h2
      · exact False.elim (haS _ h1 hinS)
      · simp only [hmtPair, Finset.mem_insert, Finset.mem_singleton] at h2
        rcases h2 with h0 | h1
        · exact ⟨false, h0 ▸ hinS⟩
        · exact ⟨true, h1 ▸ hinS⟩
    · right
      intro i
      have hmem : C (Sum.inl (i, b)) ∈ LH' b ∪ hmtPair i := hC (Sum.inl (i, b))
      have hnotS : C (Sum.inl (i, b)) ∉ S := hside1 (Sum.inl (i, b)) hb1
      rcases Finset.mem_union.mp hmem with h1 | h2
      · exact False.elim (hnotS (hbS _ h1))
      · simp only [hmtPair, Finset.mem_insert, Finset.mem_singleton] at h2
        rcases h2 with h0 | h1
        · exact ⟨false, h0 ▸ hnotS⟩
        · exact ⟨true, h1 ▸ hnotS⟩
  exact hmt_contradiction_of_all_hit S hL hR hhit

/--
Recursive construction step on `Fin`: from any non-$(k - 2)$-choosable bipartite graph on `Fin m`
(with $k \ge 2$), construct a non-$k$-choosable bipartite graph on `Fin (k * m + 2 ^ k)`.

- **Intuition**: compute `Fintype.card (HMTVertex k m) = k * m + 2 ^ k` via `card_halfCube_sum`,
  obtain `e : Fin (k * m + 2 ^ k) ≃ HMTVertex k m` via `Fintype.equivFinOfCardEq`, and transport
  `hmtGraph cH` along `e`.
- **Necessity of hypotheses**: `2 ≤ k` is required both for `(k - 2) + 2 = k` and for `1 ≤ k` in
  `card_halfCube_sum`.
-/
lemma exists_bipartite_not_isKChoosable_step {k m : ℕ} (hk : 2 ≤ k)
    (h : ∃ H : SimpleGraph (Fin m), H.Colorable 2 ∧ ¬ H.IsKChoosable (k - 2)) :
    ∃ G : SimpleGraph (Fin (k * m + 2 ^ k)), G.Colorable 2 ∧ ¬ G.IsKChoosable k := by
  obtain ⟨H, ⟨cH⟩, hH⟩ := h
  have hcard : Fintype.card (HMTVertex k m) = k * m + 2 ^ k := by
    rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
      card_halfCube_sum (by omega : 1 ≤ k)]
  let e : Fin (k * m + 2 ^ k) ≃ HMTVertex k m := (Fintype.equivFinOfCardEq hcard).symm
  refine ⟨(hmtGraph k cH).comap e, ?_,
    not_isKChoosable_comap_equiv e (not_isKChoosable_hmtGraph hk cH hH)⟩
  obtain ⟨cG⟩ := hmtGraph_colorable_two k cH
  exact ⟨Coloring.mk (fun v ↦ cG (e v)) (fun hadj ↦ cG.valid hadj)⟩

/-! ### Section 4: Base cases ($r = 0, 1$) and nonemptiness for all $r$ -/

/--
Base case $r = 0$: the single-vertex graph $K_1$ on `Fin 1` is bipartite and not $0$-choosable.

- **Intuition**: assign the empty list `∅` to the unique vertex `0 : Fin 1`; no colouring can pick
  an element of `∅`. Together with `0`-choosability of `Fin 0`, this reflects the boundary
  convention $n(0) = 1$, under which $k = 2$ yields $n(2) \le 2 \cdot 1 + 2^2 = 6$.
- **Necessity of hypotheses**: `Fin 1` is minimal; the empty graph on `Fin 0` is $0$-choosable.
-/
lemma exists_bipartite_not_isKChoosable_zero :
    ∃ G : SimpleGraph (Fin 1), G.Colorable 2 ∧ ¬ G.IsKChoosable 0 := by
  refine ⟨⊥, ⟨Coloring.mk (fun _ ↦ 0) (fun h ↦ False.elim h)⟩, ?_⟩
  intro h0
  obtain ⟨C, hC⟩ := h0 (fun _ ↦ ∅) (fun _ ↦ Finset.card_empty)
  have hmem := hC 0
  simp at hmem

/--
Base case $r = 1$: the single-edge graph $K_2$ on `Fin 2` is bipartite and not $1$-choosable.

- **Intuition**: assign the singleton list `{0}` to both endpoints of the edge `(0, 1)`; any
  list colouring forces both endpoints to receive colour `0`, violating properness.
- **Necessity of hypotheses**: `Fin 2` is minimal; every graph on `Fin 1` has no edges and is
  $1$-choosable.
-/
lemma exists_bipartite_not_isKChoosable_one :
    ∃ G : SimpleGraph (Fin 2), G.Colorable 2 ∧ ¬ G.IsKChoosable 1 := by
  refine ⟨⊤, ⟨Coloring.mk id (fun h ↦ h)⟩, ?_⟩
  intro h1
  obtain ⟨C, hC⟩ := h1 (fun _ ↦ {0}) (fun _ ↦ Finset.card_singleton 0)
  have h0 : C 0 = 0 := Finset.mem_singleton.mp (hC 0)
  have h2 : C 1 = 0 := Finset.mem_singleton.mp (hC 1)
  have hadj : (⊤ : SimpleGraph (Fin 2)).Adj 0 1 := by decide
  exact C.valid hadj (h0.trans h2.symm)

/--
For every $r : \mathbb{N}$, there exists a finite bipartite graph with $\chi_L(G) > r$, so the set
defining `Erdos629.n r` is nonempty.

- **Intuition**: two-step strong induction on `r`, using $K_1$ for $r = 0$, $K_2$ for $r = 1$, and
  the HMT step `exists_bipartite_not_isKChoosable_step` for $r + 2$.
- **Necessity of hypotheses**: establishing nonemptiness is critical before calling `Nat.sInf_mem`
  on `Erdos629.n (k - 2)`, since `Nat.sInf ∅ = 0` would otherwise produce a false witness.
-/
lemma exists_bipartite_not_isKChoosable (r : ℕ) :
    ∃ m : ℕ, ∃ G : SimpleGraph (Fin m), G.Colorable 2 ∧ r < G.listChromaticNumber := by
  have hraw : ∀ r : ℕ, ∃ m : ℕ, ∃ G : SimpleGraph (Fin m),
      G.Colorable 2 ∧ ¬ G.IsKChoosable r := by
    intro r
    induction r using Nat.strongRecOn with
    | ind r ih =>
      match r with
      | 0 => exact ⟨1, exists_bipartite_not_isKChoosable_zero⟩
      | 1 => exact ⟨2, exists_bipartite_not_isKChoosable_one⟩
      | r + 2 =>
        obtain ⟨m, hm⟩ := ih r (by omega)
        exact ⟨(r + 2) * m + 2 ^ (r + 2),
          exists_bipartite_not_isKChoosable_step (by omega) hm⟩
  obtain ⟨m, G, hcol, hnot⟩ := hraw r
  exact ⟨m, G, hcol, (lt_listChromaticNumber_iff_not_isKChoosable G r).mpr hnot⟩

/-! ### Section 5: Main theorem -/

/--
Hanson, MacGillivray, and Toft [HMT96] proved
$$n(k) \leq kn(k-2)+2^k.$$
-/
theorem erdos_629.variants.hmt_recursion (k : ℕ) (hk : 2 ≤ k) :
    n k ≤ k * n (k - 2) + 2 ^ k := by
  have hne :
      {m : ℕ | ∃ G : SimpleGraph (Fin m),
          G.Colorable 2 ∧ k - 2 < G.listChromaticNumber}.Nonempty :=
    exists_bipartite_not_isKChoosable (k - 2)
  obtain ⟨H, hHcol, hHlt⟩ := Nat.sInf_mem hne
  have hHnot : ¬ H.IsKChoosable (k - 2) :=
    (lt_listChromaticNumber_iff_not_isKChoosable H (k - 2)).mp hHlt
  obtain ⟨G, hGcol, hGnot⟩ :=
    exists_bipartite_not_isKChoosable_step hk ⟨H, hHcol, hHnot⟩
  exact Nat.sInf_le ⟨G, hGcol, (lt_listChromaticNumber_iff_not_isKChoosable G k).mpr hGnot⟩

end Erdos629
