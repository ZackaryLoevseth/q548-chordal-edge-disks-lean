module

public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Max
public import Mathlib.Tactic

@[expose] public section


namespace Q548
structure Interval where
  l : ℕ
  r : ℕ
  proper : l ≤ r

def Hit (a d : Interval) : Prop := a.l ≤ d.r ∧ d.l ≤ a.r

/-- The interval greedy exchange from the path case in Section 3.
    If d finishes earliest and a reaches furthest among available
    intervals hitting d, a missed e cannot have any common hitter with d. -/
theorem greedy_separation (d a e b : Interval)
    (hEarly : d.r ≤ e.r) (hHit : Hit a d)
    (hBest : Hit b d → b.r ≤ a.r) (hMiss : ¬Hit a e)
    (hBD : Hit b d) : ¬Hit b e := by
  sorry

variable {D A : Type*} [DecidableEq D] [DecidableEq A]
variable (d : D → Interval) (a : A → Interval)

/-- Finite sets of available intervals and demand intervals admit a
    cover and a pairwise no-common-hitter packing of the same size,
    whenever every demand has at least one available hitter.
    The theorem does not assume the interval projection from chordal bags. -/
theorem interval_cover_packing (ds : Finset D) (avs : Finset A)
    (hEx : ∀ x ∈ ds, ∃ y ∈ avs, Hit (a y) (d x)) :
    ∃ C : Finset A, ∃ P : Finset D,
      C ⊆ avs ∧ P ⊆ ds ∧ C.card=P.card ∧
      (∀ x ∈ ds, ∃ y ∈ C, Hit (a y) (d x)) ∧
      (∀ x ∈ P, ∀ z ∈ P, x≠z →
        ∀ y ∈ avs, ¬(Hit (a y) (d x) ∧ Hit (a y) (d z))) ∧
      (∀ y ∈ C, ∃ x ∈ P, Hit (a y) (d x)) := by
  sorry

end Q548

namespace Q548
variable {D A : Type*} [DecidableEq D] [DecidableEq A]
variable (d : D → Interval) (a : A → Interval)

/-- Weak duality: any finite packing with no common available hitter
    is at most as large as any available cover of that packing. -/
theorem packing_le_cover (P : Finset D) (C avs : Finset A)
    (hC : C ⊆ avs)
    (hcov : ∀ x ∈ P, ∃ y ∈ C, Hit (a y) (d x))
    (hpack : ∀ x ∈ P, ∀ z ∈ P, x≠z →
        ∀ y ∈ avs, ¬(Hit (a y) (d x) ∧ Hit (a y) (d z))) :
    P.card ≤ C.card := by
  sorry

/-- Exact optimum equality: there are a cover and packing of the same
    cardinality, and neither another cover nor another packing can
    improve its respective objective. Quantifies over all competitors. -/
theorem interval_optima_agree (ds : Finset D) (avs : Finset A)
    (hEx : ∀ x ∈ ds, ∃ y ∈ avs, Hit (a y) (d x)) :
    ∃ C : Finset A, ∃ P : Finset D,
      C ⊆ avs ∧ P ⊆ ds ∧ C.card=P.card ∧
      (∀ x ∈ ds, ∃ y ∈ C, Hit (a y) (d x)) ∧
      (∀ x ∈ P, ∀ z ∈ P, x≠z →
        ∀ y ∈ avs, ¬(Hit (a y) (d x) ∧ Hit (a y) (d z))) ∧
      (∀ C' : Finset A, C' ⊆ avs →
        (∀ x∈ds, ∃ y∈C', Hit (a y) (d x)) → C.card≤C'.card) ∧
      (∀ P' : Finset D, P' ⊆ ds →
        (∀ x∈P', ∀ z∈P', x≠z →
          ∀ y∈avs, ¬(Hit (a y) (d x) ∧ Hit (a y) (d z))) → P'.card≤P.card) := by
  sorry

end Q548


namespace Q548
open SimpleGraph
variable {V : Type*} (G : SimpleGraph V)

def Disk (k : ℕ) (u v : V) : Set V :=
  {x | G.dist x u ≤ k ∨ G.dist x v ≤ k}

/-- Metric midpoint on a shortest walk. For any nonnegative integral
    radius, closed balls intersect exactly when centers are within twice
    that radius. Connectedness excludes the zero-distance convention
    for unreachable vertices. -/
theorem midpoint_iff (hG : G.Connected) (k : ℕ) (u v : V) :
    (∃ x : V, G.dist x u ≤ k ∧ G.dist x v ≤ k) ↔ G.dist u v ≤ 2*k := by
  sorry

/-- Actual edge disks intersect iff a pair of endpoints is within
    distance 2k; the statement holds for arbitrary endpoint pairs,
    hence in particular for edges. -/
theorem edge_disk_intersect_iff (hG : G.Connected) (k : ℕ) (u v s t : V) :
    (Disk G k u v ∩ Disk G k s t).Nonempty ↔
    G.dist u s ≤ 2*k ∨ G.dist u t ≤ 2*k ∨
    G.dist v s ≤ 2*k ∨ G.dist v t ≤ 2*k := by
  sorry

/-- A radius-(k+1) closed ball is the closed neighborhood of the radius-k
    ball, for actual connected graph distances. -/
theorem ball_closed_neighborhood (hG : G.Connected) (k : ℕ) (x u : V) :
    G.dist x u ≤ k+1 ↔ ∃ z, (x=z ∨ G.Adj x z) ∧ G.dist z u ≤ k := by
  sorry

/-- Actual disk C_(k+1) is the closed neighborhood of C_k. -/
theorem edge_disk_closed_neighborhood (hG : G.Connected) (k : ℕ) (x u v : V) :
    x ∈ Disk G (k+1) u v ↔ ∃ z, (x=z ∨ G.Adj x z) ∧ z ∈ Disk G k u v := by
  sorry

end Q548

namespace Q548
open SimpleGraph
variable {V B : Type*} (G : SimpleGraph V)
def demand (T : V → Set B) (I : Set V) : Set B := {b | ∃ v ∈ I, b∈T v}

/-- The exact bag-demand hitting equivalence (1) of the manuscript,
    assuming a bag representation realizes adjacency and nonempty
    diagonal traces. The bags need not be a tree for this implication. -/
theorem bag_demand_hit (hG : G.Connected) (T : V → Set B)
    (hRep : ∀ x z, (x=z ∨ G.Adj x z) ↔ (T x ∩ T z).Nonempty)
    (k : ℕ) (x u v : V) :
    x∈Disk G (k+1) u v ↔ (T x ∩ demand T (Disk G k u v)).Nonempty := by
  sorry

/-- Demand disjointness forces the inner vertex sets to be disjoint
    and anticomplete, but says nothing about their larger disks. -/
theorem disjoint_demands_inner_anticomplete (T : V → Set B)
    (hRep : ∀ x z, (x=z ∨ G.Adj x z) ↔ (T x ∩ T z).Nonempty)
    (I J : Set V) (h : Disjoint (demand T I) (demand T J)) :
    ∀ x∈I, ∀ z∈J, x≠z ∧ ¬G.Adj x z := by
  sorry

end Q548
