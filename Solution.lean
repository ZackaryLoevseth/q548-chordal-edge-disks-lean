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
  unfold Hit at *
  intro hBE
  have h := hBest hBD
  omega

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
  classical
  induction ds using Finset.strongInductionOn with
  | _ ds ih =>
    by_cases he : ds.Nonempty
    · obtain ⟨x,hxd,hmin⟩ := Finset.exists_min_image ds (fun x => (d x).r) he
      let F := avs.filter (fun y => Hit (a y) (d x))
      have hF : F.Nonempty := by
        obtain ⟨y,hy,hh⟩ := hEx x hxd
        exact ⟨y,Finset.mem_filter.mpr ⟨hy,hh⟩⟩
      obtain ⟨y,hyF,hmax⟩ := Finset.exists_max_image F (fun y => (a y).r) hF
      have hyA : y∈avs := (Finset.mem_filter.mp hyF).1
      have hyH : Hit (a y) (d x) := (Finset.mem_filter.mp hyF).2
      let R := ds.filter (fun z => ¬Hit (a y) (d z))
      have hR : R ⊆ ds := Finset.filter_subset _ _
      have hxR : x∉R := fun h => (Finset.mem_filter.mp h).2 hyH
      have hRlt : R ⊂ ds := Finset.ssubset_iff_subset_ne.mpr
        ⟨hR,fun e => hxR (e.symm ▸ hxd)⟩
      obtain ⟨C,P,hCA,hPR,hcard,hcov,hpack,hused⟩ :=
        ih R hRlt (fun z hz => hEx z (hR hz))
      have hxP : x∉P := fun h => hxR (hPR h)
      have hyC : y∉C := by
        intro h
        obtain ⟨z,hz,hHit⟩ := hused y h
        exact (Finset.mem_filter.mp (hPR hz)).2 hHit
      have hsep : ∀ z∈R, ∀ b∈avs, ¬(Hit (a b) (d x) ∧ Hit (a b) (d z)) := by
        intro z hz b hb hboth
        exact greedy_separation (d x) (a y) (d z) (a b)
          (hmin z (hR hz)) hyH (fun hh => hmax b (Finset.mem_filter.mpr ⟨hb,hh⟩))
          (Finset.mem_filter.mp hz).2 hboth.1 hboth.2
      refine ⟨insert y C, insert x P,?_,?_,?_,?_,?_,?_⟩
      · intro b hb
        rcases Finset.mem_insert.mp hb with rfl|hb
        · exact hyA
        · exact hCA hb
      · intro z hz
        rcases Finset.mem_insert.mp hz with rfl|hz
        · exact hxd
        · exact hR (hPR hz)
      · rw [Finset.card_insert_of_notMem hyC,Finset.card_insert_of_notMem hxP,hcard]
      · intro z hz
        by_cases ht : Hit (a y) (d z)
        · exact ⟨y,Finset.mem_insert_self _ _,ht⟩
        · obtain ⟨b,hb,hh⟩ := hcov z (Finset.mem_filter.mpr ⟨hz,ht⟩)
          exact ⟨b,Finset.mem_insert_of_mem hb,hh⟩
      · intro u hu v hv hne b hb
        rcases Finset.mem_insert.mp hu with heu|huP
        · subst u
          rcases Finset.mem_insert.mp hv with hev|hvP
          · exact False.elim (hne hev.symm)
          · exact hsep v (hPR hvP) b hb
        · rcases Finset.mem_insert.mp hv with hev|hvP
          · subst v
            intro h
            exact hsep u (hPR huP) b hb ⟨h.2,h.1⟩
          · exact hpack u huP v hvP hne b hb
      · intro b hb
        rcases Finset.mem_insert.mp hb with rfl|hb
        · exact ⟨x,Finset.mem_insert_self _ _,hyH⟩
        · obtain ⟨z,hz,hh⟩ := hused b hb
          exact ⟨z,Finset.mem_insert_of_mem hz,hh⟩
    · have h : ds=∅ := Finset.not_nonempty_iff_eq_empty.mp he
      subst ds
      exact ⟨∅,∅,by simp,by simp,by simp,by simp,by simp,by simp⟩

#print axioms greedy_separation
#print axioms interval_cover_packing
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
  classical
  choose f hfC hfHit using hcov
  let F : P → C := fun x => ⟨f x.1 x.2,hfC x.1 x.2⟩
  apply Finset.card_le_card_of_injective (f:=F)
  intro x z he
  apply Subtype.ext
  by_contra hn
  have hyeq : f x.1 x.2 = f z.1 z.2 := congrArg (fun b : C => b.1) he
  exact hpack x.1 x.2 z.1 z.2 hn (f x.1 x.2) (hC (hfC x.1 x.2))
    ⟨hfHit x.1 x.2,hyeq.symm ▸ hfHit z.1 z.2⟩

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
  obtain ⟨C,P,hC,hP,hcard,hcov,hpack,_⟩ := interval_cover_packing d a ds avs hEx
  refine ⟨C,P,hC,hP,hcard,hcov,hpack,?_,?_⟩
  · intro C' hc' hh'
    rw [hcard]
    exact packing_le_cover d a P C' avs hc' (fun x hx => hh' x (hP hx)) hpack
  · intro P' hp' hh'
    rw [← hcard]
    exact packing_le_cover d a P' C avs hC (fun x hx => hcov x (hp' hx)) hh'

#print axioms packing_le_cover
#print axioms interval_optima_agree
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
  constructor
  · rintro ⟨x,hxu,hxv⟩
    have H := hG.dist_triangle (u:=u) (v:=x) (w:=v)
    rw [G.dist_comm (u:=u) (v:=x)] at H
    omega
  · intro h
    obtain ⟨p,hp⟩ := hG.exists_walk_length_eq_dist u v
    refine ⟨p.getVert k,?_,?_⟩
    · rw [G.dist_comm (u:=p.getVert k) (v:=u)]
      have H := G.dist_le (p.take k)
      rw [SimpleGraph.Walk.take_length] at H
      exact H.trans (Nat.min_le_left _ _)
    · have H := G.dist_le (p.drop k)
      rw [SimpleGraph.Walk.drop_length,hp] at H
      omega

/-- Actual edge disks intersect iff a pair of endpoints is within
    distance 2k; the statement holds for arbitrary endpoint pairs,
    hence in particular for edges. -/
theorem edge_disk_intersect_iff (hG : G.Connected) (k : ℕ) (u v s t : V) :
    (Disk G k u v ∩ Disk G k s t).Nonempty ↔
    G.dist u s ≤ 2*k ∨ G.dist u t ≤ 2*k ∨
    G.dist v s ≤ 2*k ∨ G.dist v t ≤ 2*k := by
  constructor
  · rintro ⟨x,hx⟩
    change (G.dist x u≤k ∨ G.dist x v≤k) ∧
      (G.dist x s≤k ∨ G.dist x t≤k) at hx
    rcases hx with ⟨hu|hv,hs|ht⟩
    · exact Or.inl ((midpoint_iff G hG k u s).mp ⟨x,hu,hs⟩)
    · exact Or.inr (Or.inl ((midpoint_iff G hG k u t).mp ⟨x,hu,ht⟩))
    · exact Or.inr (Or.inr (Or.inl ((midpoint_iff G hG k v s).mp ⟨x,hv,hs⟩)))
    · exact Or.inr (Or.inr (Or.inr ((midpoint_iff G hG k v t).mp ⟨x,hv,ht⟩)))
  · rintro (hus|hut|hvs|hvt)
    · obtain ⟨x,hx,hy⟩ := (midpoint_iff G hG k u s).mpr hus
      exact ⟨x,Or.inl hx,Or.inl hy⟩
    · obtain ⟨x,hx,hy⟩ := (midpoint_iff G hG k u t).mpr hut
      exact ⟨x,Or.inl hx,Or.inr hy⟩
    · obtain ⟨x,hx,hy⟩ := (midpoint_iff G hG k v s).mpr hvs
      exact ⟨x,Or.inr hx,Or.inl hy⟩
    · obtain ⟨x,hx,hy⟩ := (midpoint_iff G hG k v t).mpr hvt
      exact ⟨x,Or.inr hx,Or.inr hy⟩

/-- A radius-(k+1) closed ball is the closed neighborhood of the radius-k
    ball, for actual connected graph distances. -/
theorem ball_closed_neighborhood (hG : G.Connected) (k : ℕ) (x u : V) :
    G.dist x u ≤ k+1 ↔ ∃ z, (x=z ∨ G.Adj x z) ∧ G.dist z u ≤ k := by
  constructor
  · intro h
    by_cases hsmall : G.dist x u ≤ k
    · exact ⟨x,Or.inl rfl,hsmall⟩
    · obtain ⟨p,hp⟩ := hG.exists_walk_length_eq_dist x u
      cases p with
      | nil => simp at hsmall
      | cons ha tail =>
        refine ⟨_,Or.inr ha,?_⟩
        have H := G.dist_le tail
        simp only [SimpleGraph.Walk.length_cons] at hp
        omega
  · rintro ⟨z,hz,hd⟩
    rcases hz with rfl|ha
    · omega
    · have H := hG.dist_triangle (u:=x) (v:=z) (w:=u)
      rw [SimpleGraph.dist_eq_one_iff_adj.mpr ha] at H
      omega

/-- Actual disk C_(k+1) is the closed neighborhood of C_k. -/
theorem edge_disk_closed_neighborhood (hG : G.Connected) (k : ℕ) (x u v : V) :
    x ∈ Disk G (k+1) u v ↔ ∃ z, (x=z ∨ G.Adj x z) ∧ z ∈ Disk G k u v := by
  change (G.dist x u≤k+1 ∨ G.dist x v≤k+1) ↔
    ∃ z, (x=z ∨ G.Adj x z) ∧ (G.dist z u≤k ∨ G.dist z v≤k)
  rw [ball_closed_neighborhood G hG k x u,ball_closed_neighborhood G hG k x v]
  aesop

#print axioms midpoint_iff
#print axioms edge_disk_intersect_iff
#print axioms ball_closed_neighborhood
#print axioms edge_disk_closed_neighborhood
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
  rw [edge_disk_closed_neighborhood G hG k x u v]
  constructor
  · rintro ⟨z,hxz,hz⟩
    obtain ⟨b,hb,hb'⟩ := (hRep x z).mp hxz
    exact ⟨b,hb,⟨z,hz,hb'⟩⟩
  · rintro ⟨b,hbx,z,hz,hbz⟩
    exact ⟨z,(hRep x z).mpr ⟨b,hbx,hbz⟩,hz⟩

/-- Demand disjointness forces the inner vertex sets to be disjoint
    and anticomplete, but says nothing about their larger disks. -/
theorem disjoint_demands_inner_anticomplete (T : V → Set B)
    (hRep : ∀ x z, (x=z ∨ G.Adj x z) ↔ (T x ∩ T z).Nonempty)
    (I J : Set V) (h : Disjoint (demand T I) (demand T J)) :
    ∀ x∈I, ∀ z∈J, x≠z ∧ ¬G.Adj x z := by
  intro x hx z hz
  have hn : ¬(x=z ∨ G.Adj x z) := by
    intro hAdj
    obtain ⟨b,hb,hb'⟩ := (hRep x z).mp hAdj
    exact (Set.disjoint_left.mp h) (show b∈demand T I from ⟨x,hx,hb⟩)
      (show b∈demand T J from ⟨z,hz,hb'⟩)
  exact not_or.mp hn

#print axioms bag_demand_hit
#print axioms disjoint_demands_inner_anticomplete
end Q548
