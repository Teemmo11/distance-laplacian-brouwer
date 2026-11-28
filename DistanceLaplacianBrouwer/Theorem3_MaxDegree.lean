import DistanceLaplacianBrouwer.Theorem2_Diameter

/-!
# Theorem 3: Exact Optimal Threshold `N*(2) = 8` for `Δ(G) = n - 2` and Shrinking Vertex Cover Lemma

We prove:
1. **Shrinking Vertex Cover Lemma (`shrinking_vertex_cover_lemma`, zero extra axioms):**
   For any connected graph `G` with a vertex `v` of degree `n - k`, let `X = (insert v (N(v)))ᶜ`
   (`|X| = k - 1`). For every `3 ≤ s ≤ k + 1`, the set `V_s = {x ∈ X | ⌈s/2⌉ ≤ d_G(v, x)}` is a
   vertex cover of `Y_s(G)` with `|V_s| ≤ k + 1 - ⌈s/2⌉`, and `diam(G) ≤ k + 1`.
2. **Exact Upper Bound for `k = 2` (`theorem3_delta_n_minus_2_upper`):**
   Every connected graph `G` with `Δ(G) = n - 2` and `n ≥ 8` satisfies `ZWC G r` for all
   `1 ≤ r ≤ n` (given `BrouwerInequality` on `Y_2` and `VertexCoverLaplacianBound` on `Y_3`).
3. **Exact Sharpness Witness at `n = 7` (`theorem3_broom34_sharpness`, zero extra axioms):**
   The broom tree `B(3, 4)` on `7` vertices is connected, has `Δ(B(3, 4)) = 5 = 7 - 2`,
   `W(B(3, 4)) = 40`, and violates `ZWC (broom34) 4` with `U_4 ≥ 4030 / 67 > 60` via four
   explicit pairwise orthogonal integer vectors. Hence `N*(2) = 8` is **exact and best possible**.
-/

open scoped BigOperators Matrix

namespace DistanceLaplacianBrouwer

section ShrinkingVertexCover

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] [DecidableEq V] in
/-- Triangle inequality for graph distance between reachable vertices. -/
lemma dist_triangle_of_reachable {G : SimpleGraph V} {u v w : V}
    (h1 : G.Reachable u v) (h2 : G.Reachable v w) :
    G.dist u w ≤ G.dist u v + G.dist v w := by
  obtain ⟨p1, hp1⟩ := h1.exists_walk_length_eq_dist
  obtain ⟨p2, hp2⟩ := h2.exists_walk_length_eq_dist
  have h := SimpleGraph.dist_le (p1.append p2)
  rw [SimpleGraph.Walk.length_append, hp1, hp2] at h
  exact h

omit [Fintype V] [DecidableEq V] in
/-- Distance along a shortest walk hits every intermediate distance `t ≤ p.length`. -/
lemma dist_getVert_of_shortest {G : SimpleGraph V} {u w : V}
    (p : G.Walk u w) (hshort : p.length = G.dist u w) (t : ℕ) (ht : t ≤ p.length) :
    G.dist u (p.getVert t) = t := by
  have hreach_le1 : ∀ k : ℕ, k ≤ p.length → G.Reachable u (p.getVert k) ∧ G.dist u (p.getVert k) ≤ k := by
    intro k
    induction k with
    | zero =>
      intro _
      rw [SimpleGraph.Walk.getVert_zero]
      exact ⟨SimpleGraph.Reachable.refl u, by rw [SimpleGraph.dist_self]⟩
    | succ k ih =>
      intro hk
      obtain ⟨hru, hdu⟩ := ih (by omega)
      have hadj : G.Adj (p.getVert k) (p.getVert (k + 1)) := p.adj_getVert_succ (by omega)
      have hstep : G.Reachable (p.getVert k) (p.getVert (k + 1)) :=
        ⟨SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil⟩
      have htri := dist_triangle_of_reachable hru hstep
      have h2 : G.dist (p.getVert k) (p.getVert (k + 1)) ≤ 1 :=
        SimpleGraph.dist_le (SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil)
      exact ⟨hru.trans hstep, by omega⟩
  have hreach_le2 : ∀ k : ℕ, t + k ≤ p.length →
      G.Reachable (p.getVert t) (p.getVert (t + k)) ∧ G.dist (p.getVert t) (p.getVert (t + k)) ≤ k := by
    intro k
    induction k with
    | zero =>
      intro _
      simp [SimpleGraph.dist_self, SimpleGraph.Reachable.refl]
    | succ k ih =>
      intro hk
      obtain ⟨hru, hdu⟩ := ih (by omega)
      have hadj : G.Adj (p.getVert (t + k)) (p.getVert (t + k + 1)) := p.adj_getVert_succ (by omega)
      have hstep : G.Reachable (p.getVert (t + k)) (p.getVert (t + k + 1)) :=
        ⟨SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil⟩
      have htri := dist_triangle_of_reachable hru hstep
      have h2 : G.dist (p.getVert (t + k)) (p.getVert (t + k + 1)) ≤ 1 :=
        SimpleGraph.dist_le (SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil)
      rw [← Nat.add_assoc]
      exact ⟨hru.trans hstep, by omega⟩
  obtain ⟨hr1, hle1⟩ := hreach_le1 t ht
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le ht
  obtain ⟨hr2, hle2⟩ := hreach_le2 m (by omega)
  have hget : p.getVert (t + m) = w := by rw [← hm, SimpleGraph.Walk.getVert_length]
  rw [hget] at hr2 hle2
  have htri := dist_triangle_of_reachable hr1 hr2
  omega

/-- **Shrinking Vertex Cover Lemma (zero extra axioms):**
Let `G` be connected of order `n`, `v` a vertex of degree `n - k` (`2 ≤ k ≤ n`),
`C = insert v (N(v))`, `X = Cᶜ` (`|X| = k - 1`). Then:
1. For every `u ∈ V`, `G.dist v u ≤ k`, and hence `G.dist a b ≤ k + 1` for all `a, b ∈ V`.
2. For every `3 ≤ s ≤ k + 1`, `V_s = {x ∈ X | (s + 1) / 2 ≤ G.dist v x}` is a vertex cover of
   `distAtLeast G s` with `V_s.card ≤ k + 1 - (s + 1) / 2`. -/
theorem shrinking_vertex_cover_lemma (G : SimpleGraph V) [DecidableRel G.Adj]
    (hconn : G.Connected) (k : ℕ) (hk : 2 ≤ k) (hk_le_n : k ≤ Fintype.card V) (v : V)
    (hdeg : G.degree v = Fintype.card V - k) :
    let C : Finset V := insert v (G.neighborFinset v)
    let X : Finset V := Cᶜ
    X.card = k - 1 ∧
    (∀ u : V, G.dist v u ≤ k) ∧
    (∀ a b : V, G.dist a b ≤ k + 1) ∧
    (∀ s : ℕ, 3 ≤ s → s ≤ k + 1 →
      let q := (s + 1) / 2
      let Vs := X.filter (fun x => q ≤ G.dist v x)
      (∀ a b : V, (distAtLeast G s).Adj a b → a ∈ Vs ∨ b ∈ Vs) ∧
      Vs.card ≤ k + 1 - q) := by
  classical
  intro C X
  have hv_not_mem : v ∉ G.neighborFinset v := by
    simp [SimpleGraph.mem_neighborFinset]
  have hC_card : C.card = Fintype.card V - k + 1 := by
    rw [Finset.card_insert_of_notMem hv_not_mem, SimpleGraph.card_neighborFinset_eq_degree, hdeg]
  have hX_card : X.card = k - 1 := by
    rw [Finset.card_compl, hC_card]
    omega
  have hC_dist : ∀ u ∈ C, G.dist v u ≤ 1 := by
    intro u hu
    simp only [C, Finset.mem_insert, SimpleGraph.mem_neighborFinset] at hu
    rcases hu with rfl | hadj
    · rw [SimpleGraph.dist_self]; omega
    · exact SimpleGraph.dist_le (SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil)
  have hX_dist : ∀ u : V, 2 ≤ G.dist v u → u ∈ X := by
    intro u hu
    rw [Finset.mem_compl]
    intro hC
    have := hC_dist u hC
    omega
  -- Distance from v to any vertex is at most k
  have hdist_v : ∀ u : V, G.dist v u ≤ k := by
    intro u
    by_cases hle : G.dist v u ≤ k
    · exact hle
    · exfalso
      have hgt : k < G.dist v u := by omega
      obtain ⟨p, hp⟩ := (hconn v u).exists_walk_length_eq_dist
      let f : ℕ → V := fun t => p.getVert t
      have hf_maps : ∀ t ∈ Finset.Icc 2 (k + 1), f t ∈ X := by
        intro t ht
        rw [Finset.mem_Icc] at ht
        apply hX_dist
        rw [dist_getVert_of_shortest p hp t (by omega)]
        exact ht.1
      have hf_inj : Set.InjOn f (Finset.Icc 2 (k + 1)) := by
        intro t₁ ht₁ t₂ ht₂ heq
        simp only [Finset.mem_coe, Finset.mem_Icc] at ht₁ ht₂
        have h1 := dist_getVert_of_shortest p hp t₁ (by omega)
        have h2 := dist_getVert_of_shortest p hp t₂ (by omega)
        have hfeq : G.dist v (f t₁) = G.dist v (f t₂) := by rw [heq]
        dsimp [f] at hfeq
        omega
      have hcard_le : (Finset.Icc 2 (k + 1)).card ≤ X.card :=
        Finset.card_le_card_of_injOn f hf_maps hf_inj
      rw [Nat.card_Icc, hX_card] at hcard_le
      omega
  -- Diameter bound: for any a, b, d(a, b) ≤ k + 1
  have hdiam : ∀ a b : V, G.dist a b ≤ k + 1 := by
    intro a b
    by_cases ha : a ∈ C
    · have h1 := hC_dist a ha
      have h2 := hdist_v b
      have htri := dist_triangle_of_reachable (hconn a v) (hconn v b)
      rw [SimpleGraph.dist_comm (u := a) (v := v)] at htri
      omega
    · by_cases hb : b ∈ C
      · have h1 := hC_dist b hb
        have h2 := hdist_v a
        have htri := dist_triangle_of_reachable (hconn a v) (hconn v b)
        rw [SimpleGraph.dist_comm (u := a) (v := v)] at htri
        omega
      · by_cases hle : G.dist a b ≤ k + 1
        · exact hle
        · exfalso
          have hgt : k + 1 < G.dist a b := by omega
          obtain ⟨p, hp⟩ := (hconn a b).exists_walk_length_eq_dist
          let I := Finset.Icc 0 (k + 2)
          have hpinj : Set.InjOn (fun t => p.getVert t) I := by
            intro t₁ ht₁ t₂ ht₂ heq
            simp only [I, Finset.mem_coe, Finset.mem_Icc] at ht₁ ht₂
            dsimp only at heq
            have h1 := dist_getVert_of_shortest p hp t₁ (by omega)
            have h2 := dist_getVert_of_shortest p hp t₂ (by omega)
            have : G.dist a (p.getVert t₁) = G.dist a (p.getVert t₂) := by rw [heq]
            omega
          let IC := I.filter (fun t => p.getVert t ∈ C)
          let IX := I.filter (fun t => p.getVert t ∈ X)
          have hIX_le : IX.card ≤ X.card := by
            apply Finset.card_le_card_of_injOn (fun t => p.getVert t)
            · intro t ht; exact (Finset.mem_filter.mp ht).2
            · intro t₁ ht₁ t₂ ht₂ heq
              exact hpinj (Finset.mem_filter.mp ht₁).1 (Finset.mem_filter.mp ht₂).1 heq
          have hIC_le : IC.card ≤ 3 := by
            by_cases hne : IC.Nonempty
            · obtain ⟨t₀, ht₀, hmin⟩ := Finset.exists_min_image IC id hne
              have hsub : IC ⊆ Finset.Icc t₀ (t₀ + 2) := by
                intro t ht
                rw [Finset.mem_Icc]
                refine ⟨hmin t ht, ?_⟩
                have ht_I := (Finset.mem_filter.mp ht).1
                have ht₀_I := (Finset.mem_filter.mp ht₀).1
                simp only [I, Finset.mem_Icc] at ht_I ht₀_I
                have hdt := dist_getVert_of_shortest p hp t (by omega)
                have hdt₀ := dist_getVert_of_shortest p hp t₀ (by omega)
                have hC_ab : G.dist (p.getVert t₀) (p.getVert t) ≤ 2 := by
                  have h1 := hC_dist _ (Finset.mem_filter.mp ht₀).2
                  have h2 := hC_dist _ (Finset.mem_filter.mp ht).2
                  have htri := dist_triangle_of_reachable (hconn (p.getVert t₀) v) (hconn v (p.getVert t))
                  rw [SimpleGraph.dist_comm (u := p.getVert t₀) (v := v)] at htri
                  omega
                have htri2 := dist_triangle_of_reachable (hconn a (p.getVert t₀)) (hconn (p.getVert t₀) (p.getVert t))
                omega
              calc IC.card ≤ (Finset.Icc t₀ (t₀ + 2)).card := Finset.card_le_card hsub
                _ = 3 := by rw [Nat.card_Icc]; omega
            · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp
          have hI_split : I.card ≤ IC.card + IX.card := by
            have hunion : I ⊆ IC ∪ IX := by
              intro t ht
              rw [Finset.mem_union]
              by_cases hmem : p.getVert t ∈ C
              · exact Or.inl (Finset.mem_filter.mpr ⟨ht, hmem⟩)
              · exact Or.inr (Finset.mem_filter.mpr ⟨ht, Finset.mem_compl.mpr hmem⟩)
            calc I.card ≤ (IC ∪ IX).card := Finset.card_le_card hunion
              _ ≤ IC.card + IX.card := Finset.card_union_le IC IX
          rw [Nat.card_Icc] at hI_split
          omega
  refine ⟨hX_card, hdist_v, hdiam, ?_⟩
  intro s hs3 hsk q Vs
  have hq2 : 2 ≤ q := by omega
  have hqk : q ≤ k + 1 := by omega
  refine ⟨?_, ?_⟩
  · -- V_s is a vertex cover of Y_s
    intro a b hab
    have hdist_ab : s ≤ G.dist a b := hab.2
    by_cases ha : a ∈ C
    · by_cases hb : b ∈ C
      · have h1 := hC_dist a ha
        have h2 := hC_dist b hb
        have htri := dist_triangle_of_reachable (hconn a v) (hconn v b)
        rw [SimpleGraph.dist_comm (u := a) (v := v)] at htri
        omega
      · right
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_compl.mpr hb, ?_⟩
        have h1 := hC_dist a ha
        have htri := dist_triangle_of_reachable (hconn a v) (hconn v b)
        rw [SimpleGraph.dist_comm (u := a) (v := v)] at htri
        omega
    · by_cases hb : b ∈ C
      · left
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_compl.mpr ha, ?_⟩
        have h2 := hC_dist b hb
        have htri := dist_triangle_of_reachable (hconn a v) (hconn v b)
        rw [SimpleGraph.dist_comm (u := a) (v := v)] at htri
        omega
      · have htri := dist_triangle_of_reachable (hconn a v) (hconn v b)
        rw [SimpleGraph.dist_comm (u := a) (v := v)] at htri
        by_cases hqa : q ≤ G.dist v a
        · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_compl.mpr ha, hqa⟩)
        · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_compl.mpr hb, by omega⟩)
  · -- |V_s| ≤ k + 1 - q
    by_cases hne : Vs.Nonempty
    · obtain ⟨x₀, hx₀⟩ := hne
      have hx₀_dist : q ≤ G.dist v x₀ := (Finset.mem_filter.mp hx₀).2
      obtain ⟨p, hp⟩ := (hconn v x₀).exists_walk_length_eq_dist
      -- Map t ∈ [2, q - 1] to p.getVert t ∈ X \ Vs
      have hmaps : ∀ t ∈ Finset.Icc 2 (q - 1), p.getVert t ∈ X \ Vs := by
        intro t ht
        rw [Finset.mem_Icc] at ht
        have hdt := dist_getVert_of_shortest p hp t (by omega)
        rw [Finset.mem_sdiff, Finset.mem_filter]
        refine ⟨hX_dist _ (by omega), ?_⟩
        intro hmem
        omega
      have hinj : Set.InjOn (fun t => p.getVert t) (Finset.Icc 2 (q - 1)) := by
        intro t₁ ht₁ t₂ ht₂ heq
        simp only [Finset.mem_coe, Finset.mem_Icc] at ht₁ ht₂
        dsimp only at heq
        have h1 := dist_getVert_of_shortest p hp t₁ (by omega)
        have h2 := dist_getVert_of_shortest p hp t₂ (by omega)
        have : G.dist v (p.getVert t₁) = G.dist v (p.getVert t₂) := by rw [heq]
        omega
      have hdiff_ge : (Finset.Icc 2 (q - 1)).card ≤ (X \ Vs).card :=
        Finset.card_le_card_of_injOn (fun t => p.getVert t) hmaps hinj
      rw [Nat.card_Icc] at hdiff_ge
      have hsub : Vs ⊆ X := Finset.filter_subset _ X
      have hcard_sdiff : (X \ Vs).card = X.card - Vs.card := Finset.card_sdiff hsub
      have hleX : Vs.card ≤ X.card := Finset.card_le_card hsub
      omega
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
      omega

end ShrinkingVertexCover

section VertexCoverLaplacian

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma eigenvectorBasis_quad (M : Matrix V V ℝ) (hM : M.IsHermitian) (i : V) :
    dotProduct (⇑(hM.eigenvectorBasis i)) (M.mulVec (⇑(hM.eigenvectorBasis i))) =
      hM.eigenvalues i := by
  have h1 := quadratic_eq_sum_eigenvalues M hM (hM.eigenvectorBasis i)
  have h2 : ∀ j : V, inner ℝ (hM.eigenvectorBasis j) (hM.eigenvectorBasis i) =
      if j = i then 1 else 0 := by
    intro j
    by_cases hji : j = i
    · subst hji
      rw [real_inner_self_eq_norm_sq, hM.eigenvectorBasis.orthonormal.1, one_pow, if_pos rfl]
    · rw [hM.eigenvectorBasis.orthonormal.2 hji, if_neg hji]
  simp_rw [h2] at h1
  simpa using h1

/-- **Elementary Star Laplacian Bound (zero extra axioms):**
If every edge of `T` is incident to `v`, then `topEigSum (laplacianMatrix T) r ≤ e(T) + r`.
Proof: split `L(T) = (1/(m+1)) u uᵀ + (I_S - (1/(m+1)) 1_S 1_Sᵀ)` where `S = insert v (N_T(v))`,
`m = |N_T(v)|`, `u_v = m`, `u_w = -1` (`w ∈ N_T(v)`). The first summand is PSD with trace `m`
and the second has all eigenvalues `≤ 1`, so Ky Fan subadditivity gives `≤ m + r`. -/
lemma star_laplacian_topEigSum_le (T : SimpleGraph V) [DecidableRel T.Adj]
    (v : V) (hstar : ∀ a b : V, T.Adj a b → a = v ∨ b = v)
    (r : ℕ) (hr : r ≤ Fintype.card V) :
    topEigSum (laplacianMatrix T) (laplacianMatrix_isHermitian T) r ≤
      (T.edgeFinset.card : ℝ) + (r : ℝ) := by
  set N : Finset V := T.neighborFinset v
  set m : ℕ := N.card
  set S : Finset V := insert v N
  have hvN : v ∉ N := by simp [N, SimpleGraph.mem_neighborFinset]
  have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hm1_ne : ((m : ℝ) + 1) ≠ 0 := ne_of_gt hm1_pos
  have hadj_iff : ∀ a b : V, T.Adj a b ↔ (a = v ∧ b ∈ N) ∨ (b = v ∧ a ∈ N) := by
    intro a b
    constructor
    · intro hab
      rcases hstar a b hab with rfl | rfl
      · left; exact ⟨rfl, (SimpleGraph.mem_neighborFinset T a b).mpr hab⟩
      · right; exact ⟨rfl, (SimpleGraph.mem_neighborFinset T b a).mpr hab.symm⟩
    · rintro (⟨rfl, hb⟩ | ⟨rfl, ha⟩)
      · exact (SimpleGraph.mem_neighborFinset T a b).mp hb
      · exact ((SimpleGraph.mem_neighborFinset T b a).mp ha).symm
  have hdeg_v : T.degree v = m := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have hdeg_N : ∀ w ∈ N, T.degree w = 1 := by
    intro w hw
    have hwv : w ≠ v := fun h => hvN (h ▸ hw)
    have hnb : T.neighborFinset w = {v} := by
      ext z
      rw [SimpleGraph.mem_neighborFinset, Finset.mem_singleton, hadj_iff]
      constructor
      · rintro (⟨h, _⟩ | ⟨rfl, _⟩)
        · exact absurd h hwv
        · rfl
      · rintro rfl; right; exact ⟨rfl, hw⟩
    rw [← SimpleGraph.card_neighborFinset_eq_degree, hnb, Finset.card_singleton]
  have hdeg_out : ∀ z : V, z ∉ S → T.degree z = 0 := by
    intro z hz
    have hzv : z ≠ v := fun h => hz (h ▸ Finset.mem_insert_self v N)
    have hzN : z ∉ N := fun h => hz (Finset.mem_insert_of_mem h)
    have hnb : T.neighborFinset z = ∅ := by
      ext w
      simp only [SimpleGraph.mem_neighborFinset, Finset.notMem_empty, iff_false, hadj_iff]
      rintro (⟨h, _⟩ | ⟨_, h⟩)
      · exact hzv h
      · exact hzN h
    rw [← SimpleGraph.card_neighborFinset_eq_degree, hnb, Finset.card_empty]
  have hedge_card : T.edgeFinset.card = m := by
    have hsum := T.sum_degrees_eq_twice_card_edges
    have h1 : ∑ a : V, T.degree a = ∑ a ∈ S, T.degree a := by
      symm
      apply Finset.sum_subset (Finset.subset_univ S)
      intro a _ ha; exact hdeg_out a ha
    rw [h1, Finset.sum_insert hvN, hdeg_v] at hsum
    have h2 : ∑ w ∈ N, T.degree w = m := by
      calc ∑ w ∈ N, T.degree w = ∑ _w ∈ N, 1 := Finset.sum_congr rfl hdeg_N
        _ = m := by simp [m]
    rw [h2] at hsum
    omega
  let u : V → ℝ := fun a => if a = v then (m : ℝ) else if a ∈ N then -1 else 0
  let M₁ : Matrix V V ℝ := Matrix.of fun a b => (u a * u b) / ((m : ℝ) + 1)
  let M₂ : Matrix V V ℝ := Matrix.of fun a b =>
    (if a ∈ S ∧ a = b then (1 : ℝ) else 0) -
    (if a ∈ S ∧ b ∈ S then 1 / ((m : ℝ) + 1) else 0)
  have hM1_herm : M₁.IsHermitian := by
    ext a b
    simp only [Matrix.conjTranspose_apply, star_trivial, M₁, Matrix.of_apply]
    ring
  have hM2_herm : M₂.IsHermitian := by
    ext a b
    simp only [Matrix.conjTranspose_apply, star_trivial, M₂, Matrix.of_apply]
    have h1 : (b ∈ S ∧ b = a) ↔ (a ∈ S ∧ a = b) := by
      constructor <;> rintro ⟨hS, rfl⟩ <;> exact ⟨hS, rfl⟩
    have h2 : (b ∈ S ∧ a ∈ S) ↔ (a ∈ S ∧ b ∈ S) := and_comm
    simp only [h1, h2]
  have hsplit : laplacianMatrix T = M₁ + M₂ := by
    ext a b
    simp only [laplacianMatrix, Matrix.sub_apply, Matrix.diagonal_apply, SimpleGraph.adjMatrix_apply,
      Matrix.add_apply, M₁, M₂, Matrix.of_apply]
    by_cases hav : a = v
    · subst hav
      have haS : a ∈ S := Finset.mem_insert_self a N
      by_cases hbv : b = a
      · subst hbv
        simp only [↓reduceIte, T.loopless b, haS, and_self, u, hdeg_v, sub_zero]
        field_simp [hm1_ne]; ring
      · by_cases hbN : b ∈ N
        · have hbS : b ∈ S := Finset.mem_insert_of_mem hbN
          have hab : T.Adj a b := (SimpleGraph.mem_neighborFinset T a b).mp hbN
          have hba : a ≠ b := Ne.symm hbv
          simp only [hba, ↓reduceIte, hab, haS, hbS, and_false, and_self, u, hbv, hbN, zero_sub]
          field_simp [hm1_ne]; ring
        · have hbS : b ∉ S := by
            simp only [S, Finset.mem_insert, not_or]; exact ⟨hbv, hbN⟩
          have hab : ¬ T.Adj a b := by rw [hadj_iff]; simp [hbv, hbN, hvN]
          have hba : a ≠ b := Ne.symm hbv
          simp only [hba, ↓reduceIte, hab, haS, hbS, and_false, u, hbv, hbN, sub_zero, mul_zero,
            zero_div, add_zero]
    · by_cases haN : a ∈ N
      · have haS : a ∈ S := Finset.mem_insert_of_mem haN
        by_cases hbv : b = v
        · subst hbv
          have hbS : b ∈ S := Finset.mem_insert_self b N
          have hab : T.Adj a b := ((SimpleGraph.mem_neighborFinset T b a).mp haN).symm
          simp only [hav, ↓reduceIte, hab, haS, hbS, and_false, and_self, u, haN, zero_sub]
          field_simp [hm1_ne]; ring
        · by_cases hbN : b ∈ N
          · have hbS : b ∈ S := Finset.mem_insert_of_mem hbN
            have hab : ¬ T.Adj a b := by rw [hadj_iff]; simp [hav, hbv]
            by_cases hab_eq : a = b
            · subst hab_eq
              simp only [↓reduceIte, hab, haS, and_self, u, hav, haN, hdeg_N a haN, Nat.cast_one,
                sub_zero]
              field_simp [hm1_ne]; ring
            · simp only [hab_eq, ↓reduceIte, hab, haS, hbS, and_false, and_self, u, hav, hbv, haN,
                hbN, sub_zero, zero_sub]
              field_simp [hm1_ne]
          · have hbS : b ∉ S := by
              simp only [S, Finset.mem_insert, not_or]; exact ⟨hbv, hbN⟩
            have hab : ¬ T.Adj a b := by rw [hadj_iff]; simp [hav, hbv]
            have hab_eq : a ≠ b := fun h => hbN (h ▸ haN)
            simp only [hab_eq, ↓reduceIte, hab, haS, hbS, and_false, u, hav, hbv, haN, hbN,
              sub_zero, mul_zero, zero_div, add_zero]
      · have haS : a ∉ S := by
          simp only [S, Finset.mem_insert, not_or]; exact ⟨hav, haN⟩
        have hab : ¬ T.Adj a b := by rw [hadj_iff]; simp [hav, haN]
        have hda : T.degree a = 0 := hdeg_out a haS
        simp only [hab, ↓reduceIte, haS, false_and, u, hav, haN, hda, Nat.cast_zero, ite_self,
          sub_zero, zero_mul, zero_div, add_zero]
  have hM1_top : topEigSum M₁ hM1_herm r ≤ (m : ℝ) := by
    have heig_nn : ∀ i : V, 0 ≤ hM1_herm.eigenvalues i := by
      intro i
      let b : V → ℝ := ⇑(hM1_herm.eigenvectorBasis i)
      have hquad : dotProduct b (M₁.mulVec b) = hM1_herm.eigenvalues i :=
        eigenvectorBasis_quad M₁ hM1_herm i
      rw [← hquad]
      have hform : dotProduct b (M₁.mulVec b) = (dotProduct u b) ^ 2 / ((m : ℝ) + 1) := by
        simp only [dotProduct, Matrix.mulVec, M₁, Matrix.of_apply, sq]
        rw [Finset.sum_mul, Finset.sum_div]
        apply Finset.sum_congr rfl; intro a _
        rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_div]
        apply Finset.sum_congr rfl; intro c _
        ring
      rw [hform]
      exact div_nonneg (sq_nonneg _) (le_of_lt hm1_pos)
    have htr : Matrix.trace M₁ = (m : ℝ) := by
      simp only [Matrix.trace, Matrix.diag, M₁, Matrix.of_apply, ← Finset.sum_div]
      have hsu : ∑ a : V, u a * u a = (m : ℝ) * (m : ℝ) + (m : ℝ) := by
        have h1 : ∑ a : V, u a * u a = ∑ a ∈ S, u a * u a := by
          symm
          apply Finset.sum_subset (Finset.subset_univ S)
          intro a _ ha
          have hav : a ≠ v := fun h => ha (h ▸ Finset.mem_insert_self v N)
          have haN : a ∉ N := fun h => ha (Finset.mem_insert_of_mem h)
          simp [u, hav, haN]
        rw [h1, Finset.sum_insert hvN]
        simp only [u, ↓reduceIte]
        have h2 : ∑ w ∈ N, (if w = v then (m : ℝ) else if w ∈ N then -1 else 0) *
            (if w = v then (m : ℝ) else if w ∈ N then -1 else 0) = (m : ℝ) := by
          calc ∑ w ∈ N, (if w = v then (m : ℝ) else if w ∈ N then -1 else 0) *
                (if w = v then (m : ℝ) else if w ∈ N then -1 else 0)
              = ∑ _w ∈ N, (1 : ℝ) := by
                apply Finset.sum_congr rfl; intro w hw
                have hwv : w ≠ v := fun h => hvN (h ▸ hw)
                simp [hwv, hw]
            _ = (m : ℝ) := by simp [m]
        rw [h2]
      rw [hsu]
      field_simp [hm1_ne]; ring
    unfold topEigSum
    apply topSum_le
    intro A _
    calc ∑ i ∈ A, hM1_herm.eigenvalues i
        ≤ ∑ i : V, hM1_herm.eigenvalues i := Finset.sum_le_univ_sum_of_nonneg heig_nn
      _ = Matrix.trace M₁ := sum_eigenvalues_eq_trace M₁ hM1_herm
      _ = (m : ℝ) := htr
  have hM2_top : topEigSum M₂ hM2_herm r ≤ (r : ℝ) := by
    have heig_le : ∀ i : V, hM2_herm.eigenvalues i ≤ 1 := by
      intro i
      let b : V → ℝ := ⇑(hM2_herm.eigenvectorBasis i)
      have hnorm : dotProduct b b = 1 := by
        rw [← euclideanSpace_norm_sq_eq_dotProduct, hM2_herm.eigenvectorBasis.orthonormal.1, one_pow]
      have hquad : dotProduct b (M₂.mulVec b) = hM2_herm.eigenvalues i :=
        eigenvectorBasis_quad M₂ hM2_herm i
      rw [← hquad]
      have hform : dotProduct b (M₂.mulVec b) =
          (∑ a ∈ S, b a ^ 2) - (∑ a ∈ S, b a) ^ 2 / ((m : ℝ) + 1) := by
        have hrow : ∀ a : V, (M₂.mulVec b) a =
            (if a ∈ S then b a - (∑ c ∈ S, b c) / ((m : ℝ) + 1) else 0) := by
          intro a
          simp only [Matrix.mulVec, dotProduct, M₂, Matrix.of_apply, sub_mul, Finset.sum_sub_distrib]
          by_cases ha : a ∈ S
          · simp only [ha, true_and, ↓reduceIte, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
              Finset.mem_univ]
            congr 1
            rw [Finset.sum_div]
            rw [← Finset.sum_filter (s := Finset.univ) (p := fun c => c ∈ S)]
            have hfilt : Finset.univ.filter (fun c : V => c ∈ S) = S := by ext c; simp
            rw [hfilt]
            apply Finset.sum_congr rfl; intro c _; ring
          · simp [ha]
        simp only [dotProduct, hrow, mul_ite, mul_zero]
        rw [← Finset.sum_filter (s := Finset.univ) (p := fun a => a ∈ S)]
        have hfilt : Finset.univ.filter (fun a : V => a ∈ S) = S := by ext a; simp
        rw [hfilt]
        simp only [mul_sub, Finset.sum_sub_distrib]
        congr 1
        · apply Finset.sum_congr rfl; intro a _; ring
        · rw [← Finset.sum_mul, sq]; ring
      rw [hform]
      have hsq_nn : 0 ≤ (∑ a ∈ S, b a) ^ 2 / ((m : ℝ) + 1) :=
        div_nonneg (sq_nonneg _) (le_of_lt hm1_pos)
      have hsub_le : ∑ a ∈ S, b a ^ 2 ≤ dotProduct b b := by
        unfold dotProduct
        calc ∑ a ∈ S, b a ^ 2 ≤ ∑ a : V, b a ^ 2 :=
              Finset.sum_le_univ_sum_of_nonneg (fun a => sq_nonneg (b a))
          _ = ∑ a : V, b a * b a := by apply Finset.sum_congr rfl; intro a _; ring
      linarith
    unfold topEigSum
    apply topSum_le
    intro A hA
    calc ∑ i ∈ A, hM2_herm.eigenvalues i
        ≤ ∑ _i ∈ A, (1 : ℝ) := Finset.sum_le_sum (fun i _ => heig_le i)
      _ = (A.card : ℝ) := by simp
      _ ≤ (r : ℝ) := by
        rw [hA]
        exact_mod_cast Nat.min_le_left r (Fintype.card V)
  have htop_eq : topEigSum (laplacianMatrix T) (laplacianMatrix_isHermitian T) r =
      topEigSum (M₁ + M₂) (hM1_herm.add hM2_herm) r := by congr 1
  rw [htop_eq, hedge_card]
  have hkf := kyFan_add_le M₁ M₂ hM1_herm hM2_herm r hr
  linarith

/-- **Unconditional Vertex-Cover Laplacian Bound (zero extra axioms):**
For ANY simple graph `H` on `V` and ANY vertex cover `S` of `H`,
`topEigSum (laplacianMatrix H) r ≤ e(H) + |S| · r` for all `r ≤ |V|`.
Proved completely elementarily by decomposing `E(H)` into `|S|` edge-disjoint stars. -/
theorem vertexCover_laplacian_bound (H : SimpleGraph V) [DecidableRel H.Adj]
    (S : Finset V) (r : ℕ) (hr : r ≤ Fintype.card V) :
    VertexCoverLaplacianBound H S r := by
  classical
  have haux : ∀ (S' : Finset V) (H' : SimpleGraph V) [DecidableRel H'.Adj],
      (∀ a b : V, H'.Adj a b → a ∈ S' ∨ b ∈ S') →
      topEigSum (laplacianMatrix H') (laplacianMatrix_isHermitian H') r ≤
        (H'.edgeFinset.card : ℝ) + (S'.card : ℝ) * (r : ℝ) := by
    intro S'
    induction S' using Finset.induction_on with
    | empty =>
      intro H' _ hvc
      have hno : ∀ a b : V, ¬ H'.Adj a b := fun a b hab => by
        rcases hvc a b hab with h | h <;> exact Finset.notMem_empty _ h
      have hzero : laplacianMatrix H' = 0 := by
        ext a b
        have hda : H'.degree a = 0 := by
          rw [← SimpleGraph.card_neighborFinset_eq_degree]
          have : H'.neighborFinset a = ∅ := by
            ext w; simp [SimpleGraph.mem_neighborFinset, hno a w]
          rw [this, Finset.card_empty]
        simp [laplacianMatrix, Matrix.diagonal_apply, hno a b, hda]
      have htop0 : topEigSum (laplacianMatrix H') (laplacianMatrix_isHermitian H') r ≤ 0 := by
        have hheig : ∀ i : V, (laplacianMatrix_isHermitian H').eigenvalues i = 0 := by
          intro i
          have hq := eigenvectorBasis_quad (laplacianMatrix H') (laplacianMatrix_isHermitian H') i
          have hmul : (laplacianMatrix H').mulVec (⇑((laplacianMatrix_isHermitian H').eigenvectorBasis i)) = 0 := by
            simpa [Matrix.zero_mulVec] using congrArg (fun M : Matrix V V ℝ =>
              M.mulVec (⇑((laplacianMatrix_isHermitian H').eigenvectorBasis i))) hzero
          rw [hmul, dotProduct_zero] at hq
          exact hq.symm
        unfold topEigSum
        apply topSum_le
        intro A _
        simp [hheig]
      have hnn : (0 : ℝ) ≤ (H'.edgeFinset.card : ℝ) + ((∅ : Finset V).card : ℝ) * (r : ℝ) := by
        positivity
      linarith
    | @insert v S' hvS ih =>
      intro H' _ hvc
      let T : SimpleGraph V :=
        { Adj := fun a b => H'.Adj a b ∧ (a = v ∨ b = v)
          symm := fun a b ⟨hab, h⟩ => ⟨hab.symm, h.symm⟩
          loopless := fun a ⟨haa, _⟩ => H'.loopless a haa }
      let R : SimpleGraph V :=
        { Adj := fun a b => H'.Adj a b ∧ a ≠ v ∧ b ≠ v
          symm := fun a b ⟨hab, ha, hb⟩ => ⟨hab.symm, hb, ha⟩
          loopless := fun a ⟨haa, _⟩ => H'.loopless a haa }
      have hR_vc : ∀ a b : V, R.Adj a b → a ∈ S' ∨ b ∈ S' := by
        intro a b ⟨hab, hav, hbv⟩
        rcases hvc a b hab with ha | hb
        · left; exact (Finset.mem_insert.mp ha).resolve_left hav
        · right; exact (Finset.mem_insert.mp hb).resolve_left hbv
      have hT_star : ∀ a b : V, T.Adj a b → a = v ∨ b = v := fun _ _ h => h.2
      have hdeg_split : ∀ a : V, H'.degree a = T.degree a + R.degree a := by
        intro a
        rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree,
          ← SimpleGraph.card_neighborFinset_eq_degree]
        have hunion : H'.neighborFinset a = T.neighborFinset a ∪ R.neighborFinset a := by
          ext b
          simp only [Finset.mem_union, SimpleGraph.mem_neighborFinset, T, R]
          tauto
        have hdisj : Disjoint (T.neighborFinset a) (R.neighborFinset a) := by
          rw [Finset.disjoint_left]
          intro b hbT hbR
          simp only [SimpleGraph.mem_neighborFinset, T, R] at hbT hbR
          tauto
        rw [hunion, Finset.card_union_of_disjoint hdisj]
      have hedge_split : H'.edgeFinset.card = T.edgeFinset.card + R.edgeFinset.card := by
        have h1 := H'.sum_degrees_eq_twice_card_edges
        have h2 := T.sum_degrees_eq_twice_card_edges
        have h3 := R.sum_degrees_eq_twice_card_edges
        have hsum : ∑ a : V, H'.degree a = (∑ a : V, T.degree a) + (∑ a : V, R.degree a) := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl (fun a _ => hdeg_split a)
        omega
      have hL_split : laplacianMatrix H' = laplacianMatrix T + laplacianMatrix R := by
        ext a b
        simp only [laplacianMatrix, Matrix.sub_apply, Matrix.diagonal_apply, SimpleGraph.adjMatrix_apply,
          Matrix.add_apply]
        have hdiag : (if a = b then (H'.degree a : ℝ) else 0) =
            (if a = b then (T.degree a : ℝ) else 0) + (if a = b then (R.degree a : ℝ) else 0) := by
          split_ifs
          · exact_mod_cast hdeg_split a
          · ring
        have hadj : (if H'.Adj a b then (1 : ℝ) else 0) =
            (if T.Adj a b then (1 : ℝ) else 0) + (if R.Adj a b then (1 : ℝ) else 0) := by
          by_cases hH : H'.Adj a b
          · by_cases hv : a = v ∨ b = v
            · have hT : T.Adj a b := ⟨hH, hv⟩
              have hR : ¬ R.Adj a b := fun ⟨_, ha, hb⟩ => hv.elim ha hb
              simp [hH, hT, hR]
            · push_neg at hv
              have hT : ¬ T.Adj a b := fun ⟨_, h⟩ => h.elim hv.1 hv.2
              have hR : R.Adj a b := ⟨hH, hv.1, hv.2⟩
              simp [hH, hT, hR]
          · have hT : ¬ T.Adj a b := fun ⟨h, _⟩ => hH h
            have hR : ¬ R.Adj a b := fun ⟨h, _⟩ => hH h
            simp [hH, hT, hR]
        linarith
      have htop_eq : topEigSum (laplacianMatrix H') (laplacianMatrix_isHermitian H') r =
          topEigSum (laplacianMatrix T + laplacianMatrix R)
            ((laplacianMatrix_isHermitian T).add (laplacianMatrix_isHermitian R)) r := by congr 1
      rw [htop_eq]
      have hkf := kyFan_add_le (laplacianMatrix T) (laplacianMatrix R)
        (laplacianMatrix_isHermitian T) (laplacianMatrix_isHermitian R) r hr
      have hT_le := star_laplacian_topEigSum_le T v hT_star r hr
      have hR_le := ih R hR_vc
      rw [Finset.card_insert_of_notMem hvS, hedge_split]
      push_cast
      linarith
  intro hvc
  convert haux S H hvc

end VertexCoverLaplacian

section ExactDeltaNMinus2

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Algebraic inequality for `Δ(G) = n - 2` and `n ≥ 8`:
`Q(n, r) = 3(n - r - 1/2)² - 3/4 + r(r - 5)(r + 2) ≥ 0` for all `1 ≤ r ≤ n - 1`. -/
lemma delta_n_minus_2_algebra (n r : ℕ) (hn : 8 ≤ n) (hr1 : 1 ≤ r) (hrn : r ≤ n - 1) :
    (r : ℝ) * (n : ℝ) - (Nat.choose n 2 : ℝ) + (Nat.choose (r + 1) 2 : ℝ) + (r : ℝ) ≤
      (Nat.choose (r + 2) 3 : ℝ) := by
  have hc2n := choose_two_real n
  have hc2r := choose_two_real (r + 1)
  have hc3r := choose_three_r_add_two r
  push_cast at hc2r
  suffices hQ : 0 ≤ 3 * ((n : ℝ) - (r : ℝ) - 1 / 2) ^ 2 - 3 / 4 +
      (r : ℝ) * ((r : ℝ) - 5) * ((r : ℝ) + 2) by
    linarith
  by_cases hr5 : 5 ≤ r
  · have hrR : (5 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr5
    have hnr : (r : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast (show r + 1 ≤ n by omega)
    have h1 : (3 / 4 : ℝ) ≤ 3 * ((n : ℝ) - (r : ℝ) - 1 / 2) ^ 2 := by nlinarith
    have h2 : 0 ≤ (r : ℝ) * ((r : ℝ) - 5) * ((r : ℝ) + 2) := by nlinarith
    linarith
  · have hnR : (8 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    interval_cases r <;> norm_num <;> nlinarith

/-- **Theorem 3, Part 1 (Optimal Upper Bound `N*(2) = 8` for `Δ(G) = n - 2`):**
Every connected graph `G` with a vertex of degree `n - 2` and order `n ≥ 8` satisfies `ZWC G r`
for all `1 ≤ r ≤ n`. Requires ONLY `BrouwerInequality` on `Y_2` (the vertex-cover bound on `Y_3`
is proved unconditionally above via `vertexCover_laplacian_bound`). -/
theorem theorem3_delta_n_minus_2_upper (G : SimpleGraph V) [DecidableRel G.Adj]
    (hconn : G.Connected) (hn : 8 ≤ Fintype.card V)
    (v : V) (hdeg : G.degree v = Fintype.card V - 2)
    [∀ s, DecidableRel (distAtLeast G s).Adj]
    (hBrouwer2 : ∀ r, 1 ≤ r → r ≤ Fintype.card V - 1 → BrouwerInequality (distAtLeast G 2) r)
    (r : ℕ) (hr1 : 1 ≤ r) (hrn : r ≤ Fintype.card V) :
    ZWC G r := by
  set n := Fintype.card V
  have hsvc := shrinking_vertex_cover_lemma G hconn 2 (le_refl 2) (by omega) v hdeg
  dsimp only at hsvc
  obtain ⟨hX_card, hdist_v, hdiam, hVs⟩ := hsvc
  set X : Finset V := (insert v (G.neighborFinset v))ᶜ
  unfold ZWC U
  by_cases heq : r = n
  · subst heq
    rw [topEigSum_card, distLaplacian_trace]
    -- Every pair has distance ≤ 3, so W(G) ≤ 3 * (n choose 2) ≤ (n+2 choose 3) for n ≥ 8
    have hW_le : wienerIndex G ≤ 3 * (Nat.choose n 2 : ℝ) := by
      unfold wienerIndex transmission
      have h1 : ∀ u : V, ∑ w : V, (G.dist u w : ℝ) ≤ 3 * ((n - 1 : ℕ) : ℝ) := by
        intro u
        have hsum : ∑ w : V, (G.dist u w : ℝ) = ∑ w ∈ Finset.univ.erase u, (G.dist u w : ℝ) := by
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ u), SimpleGraph.dist_self,
              Nat.cast_zero, zero_add]
        rw [hsum]
        calc ∑ w ∈ Finset.univ.erase u, (G.dist u w : ℝ)
            ≤ ∑ _w ∈ Finset.univ.erase u, (3 : ℝ) :=
              Finset.sum_le_sum (fun w _ => by exact_mod_cast hdiam u w)
          _ = 3 * ((n - 1 : ℕ) : ℝ) := by
              rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ,
                  nsmul_eq_mul]; ring
      have h2 : ∑ u : V, ∑ w : V, (G.dist u w : ℝ) ≤ (n : ℝ) * (3 * ((n - 1 : ℕ) : ℝ)) := by
        calc ∑ u : V, ∑ w : V, (G.dist u w : ℝ)
            ≤ ∑ _u : V, 3 * ((n - 1 : ℕ) : ℝ) := Finset.sum_le_sum (fun u _ => h1 u)
          _ = (n : ℝ) * (3 * ((n - 1 : ℕ) : ℝ)) := by simp [n]
      have hc2 := choose_two_real n
      have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
      rw [hcast] at h2
      linarith
    have hc2 := choose_two_real n
    have hc3 := choose_three_r_add_two n
    have hnR : (8 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    nlinarith
  · have hr_lt : r ≤ n - 1 := by omega
    have hdecomp := distLaplacian_decomp G hconn 3 hdiam
    have hW := wienerIndex_decomp G hconn 3 hdiam
    have hIcc : Finset.Icc 2 3 = {2, 3} := by decide
    rw [hIcc, Finset.sum_pair (by decide : (2 : ℕ) ≠ 3)] at hdecomp hW
    have hHerm_top := laplacianMatrix_isHermitian (⊤ : SimpleGraph V)
    have hHerm2 := laplacianMatrix_isHermitian (distAtLeast G 2)
    have hHerm3 := laplacianMatrix_isHermitian (distAtLeast G 3)
    have htop_eq : topEigSum (distLaplacian G) (distLaplacian_isHermitian G) r =
        topEigSum (laplacianMatrix (⊤ : SimpleGraph V) +
          (laplacianMatrix (distAtLeast G 2) + laplacianMatrix (distAtLeast G 3)))
          (hHerm_top.add (hHerm2.add hHerm3)) r := by congr 1
    rw [htop_eq]
    have hkf1 := kyFan_add_le (laplacianMatrix (⊤ : SimpleGraph V))
      (laplacianMatrix (distAtLeast G 2) + laplacianMatrix (distAtLeast G 3))
      hHerm_top (hHerm2.add hHerm3) r hrn
    have hkf2 := kyFan_add_le (laplacianMatrix (distAtLeast G 2))
      (laplacianMatrix (distAtLeast G 3)) hHerm2 hHerm3 r hrn
    have hKn : topEigSum (laplacianMatrix (⊤ : SimpleGraph V)) hHerm_top r ≤ (r : ℝ) * (n : ℝ) :=
      topEigSum_complete_laplacian_le (V := V) r
    have hB2 := hBrouwer2 r hr1 hr_lt
    unfold BrouwerInequality at hB2
    -- X is a vertex cover of Y_3 (from hVs at s = 3)
    have hX_vc : ∀ a b : V, (distAtLeast G 3).Adj a b → a ∈ X ∨ b ∈ X := by
      intro a b hab
      have h3 := (hVs 3 (le_refl 3) (le_refl 3)).1 a b hab
      exact h3.imp (fun h => (Finset.mem_filter.mp h).1) (fun h => (Finset.mem_filter.mp h).1)
    have hB3 := vertexCover_laplacian_bound (distAtLeast G 3) X r hrn hX_vc
    unfold VertexCoverLaplacianBound at hB3
    have hX1 : (X.card : ℝ) = 1 := by rw [hX_card]; norm_num
    rw [hX1, one_mul] at hB3
    have halg := delta_n_minus_2_algebra n r hn hr1 hr_lt
    dsimp only [n] at hKn halg
    linarith only [hkf1, hkf2, hKn, hB2, hB3, hW, halg]

end ExactDeltaNMinus2

section Broom34Sharpness

/-- The broom tree `B(3, 4)` on `Fin 7`: path `0 - 1 - 2` plus four leaves `3, 4, 5, 6`
attached to vertex `0`. Thus `deg(0) = 5 = 7 - 2`, `diam = 3`, `W = 40`. -/
def broom34 : SimpleGraph (Fin 7) where
  Adj u v :=
    (u = 0 ∧ (v = 1 ∨ v = 3 ∨ v = 4 ∨ v = 5 ∨ v = 6)) ∨
    (v = 0 ∧ (u = 1 ∨ u = 3 ∨ u = 4 ∨ u = 5 ∨ u = 6)) ∨
    (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1)
  symm u v h := by tauto
  loopless u h := by fin_cases u <;> simp at h

instance : DecidableRel broom34.Adj := fun u v => by
  unfold broom34; infer_instance

/-- Explicit distance function on `B(3, 4)`. -/
def broom34Dist (u v : Fin 7) : ℕ :=
  if u = v then 0
  else if broom34.Adj u v then 1
  else if (u = 2 ∧ (v = 3 ∨ v = 4 ∨ v = 5 ∨ v = 6)) ∨
          (v = 2 ∧ (u = 3 ∨ u = 4 ∨ u = 5 ∨ u = 6)) then 3
  else 2

lemma broom34_dist_le_explicit (u v : Fin 7) : broom34.dist u v ≤ broom34Dist u v := by
  unfold broom34Dist
  split_ifs with h1 h2 h3
  · subst h1; rw [SimpleGraph.dist_self]
  · exact SimpleGraph.dist_le (SimpleGraph.Walk.cons h2 SimpleGraph.Walk.nil)
  · rcases h3 with ⟨rfl, hv⟩ | ⟨rfl, hu⟩
    · have h0v : broom34.Adj 0 v := by rcases hv with rfl | rfl | rfl | rfl <;> decide
      exact SimpleGraph.dist_le (SimpleGraph.Walk.cons (by decide : broom34.Adj 2 1)
        (SimpleGraph.Walk.cons (by decide : broom34.Adj 1 0)
          (SimpleGraph.Walk.cons h0v SimpleGraph.Walk.nil)))
    · have hu0 : broom34.Adj u 0 := by rcases hu with rfl | rfl | rfl | rfl <;> decide
      exact SimpleGraph.dist_le (SimpleGraph.Walk.cons hu0
        (SimpleGraph.Walk.cons (by decide : broom34.Adj 0 1)
          (SimpleGraph.Walk.cons (by decide : broom34.Adj 1 2) SimpleGraph.Walk.nil)))
  · have hstep2 : ∀ x y : Fin 7, x ≠ y → ¬ broom34.Adj x y →
        ¬ ((x = 2 ∧ (y = 3 ∨ y = 4 ∨ y = 5 ∨ y = 6)) ∨
           (y = 2 ∧ (x = 3 ∨ x = 4 ∨ x = 5 ∨ x = 6))) →
        (broom34.Adj x 0 ∧ broom34.Adj 0 y) ∨ (broom34.Adj x 1 ∧ broom34.Adj 1 y) := by decide
    rcases hstep2 u v h1 h2 h3 with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact SimpleGraph.dist_le (SimpleGraph.Walk.cons ha (SimpleGraph.Walk.cons hb SimpleGraph.Walk.nil))
    · exact SimpleGraph.dist_le (SimpleGraph.Walk.cons ha (SimpleGraph.Walk.cons hb SimpleGraph.Walk.nil))

lemma broom34_connected : broom34.Connected := by
  refine ⟨fun u v => ?_⟩
  fin_cases u <;> fin_cases v
  all_goals first
    | exact ⟨SimpleGraph.Walk.nil⟩
    | exact ⟨SimpleGraph.Walk.cons (by decide) SimpleGraph.Walk.nil⟩
    | exact ⟨SimpleGraph.Walk.cons (by decide : broom34.Adj _ 0) (SimpleGraph.Walk.cons (by decide) SimpleGraph.Walk.nil)⟩
    | exact ⟨SimpleGraph.Walk.cons (by decide : broom34.Adj _ 1) (SimpleGraph.Walk.cons (by decide) SimpleGraph.Walk.nil)⟩
    | exact ⟨SimpleGraph.Walk.cons (by decide : broom34.Adj _ 1) (SimpleGraph.Walk.cons (by decide : broom34.Adj 1 0) (SimpleGraph.Walk.cons (by decide) SimpleGraph.Walk.nil))⟩
    | exact ⟨SimpleGraph.Walk.cons (by decide : broom34.Adj _ 0) (SimpleGraph.Walk.cons (by decide : broom34.Adj 0 1) (SimpleGraph.Walk.cons (by decide) SimpleGraph.Walk.nil))⟩

lemma broom34_dist_step : ∀ a b c : Fin 7, broom34.Adj a b → broom34Dist a c ≤ broom34Dist b c + 1 := by
  decide

/-- Triangle inequality check on `broom34Dist` along edges implies `broom34Dist u v ≤ p.length`. -/
lemma broom34_explicit_le_walk {u v : Fin 7} (p : broom34.Walk u v) :
    broom34Dist u v ≤ p.length := by
  induction p with
  | nil => simp [broom34Dist]
  | @cons a b c hadj p ih =>
    simp only [SimpleGraph.Walk.length_cons]
    have hstep := broom34_dist_step a b c hadj
    omega

lemma broom34_dist_eq (u v : Fin 7) : broom34.dist u v = broom34Dist u v := by
  apply le_antisymm (broom34_dist_le_explicit u v)
  obtain ⟨p, hp⟩ := (broom34_connected u v).exists_walk_length_eq_dist
  rw [← hp]
  exact broom34_explicit_le_walk p

lemma broom34_degree_zero : broom34.degree 0 = 5 := by decide

lemma broom34_max_degree : ∀ u : Fin 7, broom34.degree u ≤ 5 := by decide

lemma broom34_wienerIndex : wienerIndex broom34 = 40 := by
  unfold wienerIndex transmission
  simp_rw [broom34_dist_eq]
  have hsum : (∑ u : Fin 7, ∑ v : Fin 7, broom34Dist u v) = 80 := by decide
  have hcast : (∑ u : Fin 7, ∑ v : Fin 7, (broom34Dist u v : ℝ)) = 80 := by
    exact_mod_cast hsum
  rw [hcast]
  norm_num

/-- Exact integer distance Laplacian matrix of `B(3, 4)`. -/
def broom34DLZ (u v : Fin 7) : ℤ :=
  (if u = v then (∑ w : Fin 7, (broom34Dist u w : ℤ)) else 0) - (broom34Dist u v : ℤ)

private lemma broom34_distLaplacian_eq_int (u v : Fin 7) :
    distLaplacian broom34 u v = ((broom34DLZ u v : ℤ) : ℝ) := by
  simp only [distLaplacian, Matrix.sub_apply, Matrix.diagonal_apply, distMat, transmission,
    broom34_dist_eq, broom34DLZ]
  split_ifs <;> push_cast <;> ring

private def broom34Vec (j : Fin 4) (i : Fin 7) : ℤ :=
  match j.val, i.val with
  | 0, 0 => -1 | 0, 1 => 1 | 0, 2 => 7 | 0, 3 => -2 | 0, 4 => -2 | 0, 5 => -2 | 0, 6 => -2
  | 1, 3 => 1 | 1, 4 => -1
  | 2, 3 => 1 | 2, 4 => 1 | 2, 5 => -2
  | 3, 3 => 1 | 3, 4 => 1 | 3, 5 => 1 | 3, 6 => -3
  | _, _ => 0

/-- **Theorem 3, Part 2 (Exact Sharpness of `N*(2) = 8`, zero extra axioms):**
On `n = 7` vertices, the broom tree `B(3, 4)` has `Δ = 5 = n - 2` and violates `ZWC` at `r = 4`
with `U_4(B(3, 4)) ≥ 4030 / 67 > 60 = W(B(3, 4)) + (6 choose 3)`. -/
theorem theorem3_broom34_sharpness :
    broom34.Connected ∧ broom34.degree 0 = 5 ∧ (∀ u, broom34.degree u ≤ 5) ∧ ¬ ZWC broom34 4 := by
  refine ⟨broom34_connected, broom34_degree_zero, broom34_max_degree, ?_⟩
  have hposZ : ∀ j : Fin 4, (0 : ℤ) < ∑ i : Fin 7, broom34Vec j i * broom34Vec j i := by decide
  have horthZ : ∀ j₁ j₂ : Fin 4, j₁ ≠ j₂ →
      ∑ i : Fin 7, broom34Vec j₁ i * broom34Vec j₂ i = 0 := by decide
  have hgtZ : (60 : ℤ) * (∏ j : Fin 4, ∑ i : Fin 7, broom34Vec j i * broom34Vec j i) <
      ∑ j : Fin 4,
        (∑ i : Fin 7, broom34Vec j i * (∑ k : Fin 7, broom34DLZ i k * broom34Vec j k)) *
        (∏ m ∈ Finset.univ.erase j, ∑ i : Fin 7, broom34Vec m i * broom34Vec m i) := by decide
  let vR : Fin 4 → (Fin 7 → ℝ) := fun j i => ((broom34Vec j i : ℤ) : ℝ)
  let den : Fin 4 → ℝ := fun j => dotProduct (vR j) (vR j)
  let num : Fin 4 → ℝ := fun j => dotProduct (vR j) ((distLaplacian broom34).mulVec (vR j))
  have hden_eq : ∀ j : Fin 4, den j = ((∑ i : Fin 7, broom34Vec j i * broom34Vec j i : ℤ) : ℝ) := by
    intro j; simp [den, vR, dotProduct]
  have hnum_eq : ∀ j : Fin 4, num j =
      ((∑ i : Fin 7, broom34Vec j i * (∑ k : Fin 7, broom34DLZ i k * broom34Vec j k) : ℤ) : ℝ) := by
    intro j; simp [num, vR, dotProduct, Matrix.mulVec, broom34_distLaplacian_eq_int]
  have hden_pos : ∀ j : Fin 4, 0 < den j := fun j => by rw [hden_eq]; exact_mod_cast hposZ j
  have hneR : ∀ j : Fin 4, dotProduct (vR j) (vR j) ≠ 0 := fun j => ne_of_gt (hden_pos j)
  have horthR : ∀ j₁ j₂ : Fin 4, j₁ ≠ j₂ → dotProduct (vR j₁) (vR j₂) = 0 := by
    intro j₁ j₂ h12
    have h1 : dotProduct (vR j₁) (vR j₂) = ((∑ i : Fin 7, broom34Vec j₁ i * broom34Vec j₂ i : ℤ) : ℝ) := by
      simp [vR, dotProduct]
    rw [h1]; exact_mod_cast horthZ j₁ j₂ h12
  let P : ℝ := ∏ j : Fin 4, den j
  have hP_pos : 0 < P := Finset.prod_pos (fun j _ => hden_pos j)
  have hgt_mul : ((40 : ℝ) + (Nat.choose 6 3 : ℝ)) * P < (∑ j : Fin 4, num j / den j) * P := by
    rw [Finset.sum_mul]
    have hterm : ∀ j : Fin 4, (num j / den j) * P = num j * (∏ m ∈ Finset.univ.erase j, den m) := by
      intro j
      have hsplit : P = den j * ∏ m ∈ Finset.univ.erase j, den m :=
        (Finset.mul_prod_erase Finset.univ den (Finset.mem_univ j)).symm
      rw [hsplit]; field_simp [ne_of_gt (hden_pos j)]; ring
    simp_rw [hterm, hnum_eq, hden_eq]
    have h60 : (40 : ℝ) + (Nat.choose 6 3 : ℝ) = ((60 : ℤ) : ℝ) := by
      have hc : Nat.choose 6 3 = 20 := by decide
      rw [hc]; norm_num
    have hP_eq : P = ∏ j : Fin 4, ((∑ i : Fin 7, broom34Vec j i * broom34Vec j i : ℤ) : ℝ) := by
      simp [P, hden_eq]
    rw [h60, hP_eq]
    have hL : ((60 : ℤ) : ℝ) * ∏ j : Fin 4, ((∑ i : Fin 7, broom34Vec j i * broom34Vec j i : ℤ) : ℝ) =
        ((60 : ℤ) * (∏ j : Fin 4, ∑ i : Fin 7, broom34Vec j i * broom34Vec j i) : ℤ) := by push_cast; rfl
    have hR : ∑ j : Fin 4, ((∑ i : Fin 7, broom34Vec j i * (∑ k : Fin 7, broom34DLZ i k * broom34Vec j k) : ℤ) : ℝ) *
        ∏ m ∈ Finset.univ.erase j, ((∑ i : Fin 7, broom34Vec m i * broom34Vec m i : ℤ) : ℝ) =
        ((∑ j : Fin 4, (∑ i : Fin 7, broom34Vec j i * (∑ k : Fin 7, broom34DLZ i k * broom34Vec j k)) *
          (∏ m ∈ Finset.univ.erase j, ∑ i : Fin 7, broom34Vec m i * broom34Vec m i) : ℤ) : ℝ) := by push_cast; rfl
    rw [hL, hR]
    exact_mod_cast hgtZ
  have hval : (40 : ℝ) + (Nat.choose 6 3 : ℝ) < ∑ j : Fin 4, num j / den j :=
    lt_of_mul_lt_mul_right hgt_mul (le_of_lt hP_pos)
  unfold ZWC U
  rw [broom34_wienerIndex]
  have hle := kyFan_variational_orthogonal (distLaplacian broom34) (distLaplacian_isHermitian broom34)
    4 (by decide) vR hneR horthR
  linarith

end Broom34Sharpness

end DistanceLaplacianBrouwer
