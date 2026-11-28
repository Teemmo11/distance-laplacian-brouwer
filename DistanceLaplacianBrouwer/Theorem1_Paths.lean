import DistanceLaplacianBrouwer.Basic

/-!
# Theorem 1: Complete Analytical Refutation on All Paths `P_n` (`n ≥ 4`)

We prove with **zero extra axioms** (beyond standard Lean axioms) that for EVERY integer `n ≥ 4`,
the path graph `P_n` violates the Zhou–Wang–Chai (2025) conjecture:
  `∃ r, 1 ≤ r ∧ r ≤ n ∧ ¬ ZWC (pathGraph n) r`.

- For all `n ≥ 9`: proved via our Schur–Horn lower bound (`schurHorn_le`) at `r = 2 * (n / 3)`
  with pure closed-form integer algebra.
- For `n ∈ {4, 5, 6, 7, 8}`: proved via our Ky Fan variational lower bound
  (`kyFan_variational_orthogonal`) using explicit pairwise orthogonal `{-1, 0, 1}` integer vectors.
-/

open scoped BigOperators Matrix

namespace DistanceLaplacianBrouwer

/-- The path graph `P_n` on `Fin n` where `i` and `j` are adjacent iff `|i - j| = 1`. -/
def pathGraph (n : ℕ) : SimpleGraph (Fin n) where
  Adj i j := i.val + 1 = j.val ∨ j.val + 1 = i.val
  symm _ _ h := h.symm
  loopless i h := by omega

instance (n : ℕ) : DecidableRel (pathGraph n).Adj := fun i j =>
  inferInstanceAs (Decidable (i.val + 1 = j.val ∨ j.val + 1 = i.val))

lemma pathGraph_reachable_of_le (n : ℕ) {i j : Fin n} (hij : i.val ≤ j.val) :
    ∃ p : (pathGraph n).Walk i j, p.length = j.val - i.val := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hij
  induction d generalizing i with
  | zero =>
    have heq : i = j := Fin.ext (by omega)
    subst heq
    exact ⟨SimpleGraph.Walk.nil, by simp⟩
  | succ d ih =>
    have hlt : i.val + 1 < n := by omega
    let i' : Fin n := ⟨i.val + 1, hlt⟩
    have hi' : i'.val = i.val + 1 := rfl
    have hadj : (pathGraph n).Adj i i' := Or.inl rfl
    obtain ⟨p, hp⟩ := ih (i := i') (by omega) (by omega)
    refine ⟨SimpleGraph.Walk.cons hadj p, ?_⟩
    simp only [SimpleGraph.Walk.length_cons, hp]
    omega

lemma pathGraph_walk_length_ge (n : ℕ) {i j : Fin n} (p : (pathGraph n).Walk i j) :
    Int.natAbs ((i.val : ℤ) - j.val) ≤ p.length := by
  induction p with
  | nil => simp
  | @cons u v w hadj p ih =>
    simp only [SimpleGraph.Walk.length_cons]
    rcases hadj with h | h <;> omega

lemma pathGraph_dist (n : ℕ) (i j : Fin n) :
    (pathGraph n).dist i j = Int.natAbs ((i.val : ℤ) - j.val) := by
  apply le_antisymm
  · by_cases hij : i.val ≤ j.val
    · obtain ⟨p, hp⟩ := pathGraph_reachable_of_le n hij
      calc
        (pathGraph n).dist i j ≤ p.length := SimpleGraph.dist_le p
        _ = j.val - i.val := hp
        _ = Int.natAbs ((i.val : ℤ) - j.val) := by omega
    · obtain ⟨p, hp⟩ := pathGraph_reachable_of_le n (by omega : j.val ≤ i.val)
      rw [SimpleGraph.dist_comm]
      calc
        (pathGraph n).dist j i ≤ p.length := SimpleGraph.dist_le p
        _ = i.val - j.val := hp
        _ = Int.natAbs ((i.val : ℤ) - j.val) := by omega
  · have hreach : (pathGraph n).Reachable i j := by
      by_cases hij : i.val ≤ j.val
      · obtain ⟨p, _⟩ := pathGraph_reachable_of_le n hij
        exact ⟨p⟩
      · obtain ⟨p, _⟩ := pathGraph_reachable_of_le n (by omega : j.val ≤ i.val)
        exact ⟨p.reverse⟩
    obtain ⟨p, hp⟩ := hreach.exists_walk_length_eq_dist
    rw [← hp]
    exact pathGraph_walk_length_ge n p

lemma sum_natAbs_range (n m : ℕ) (hm : m < n) :
    ∑ k ∈ Finset.range n, Int.natAbs ((m : ℤ) - k) =
      Nat.choose (m + 1) 2 + Nat.choose (n - m) 2 := by
  have hsplit : n = (m + 1) + (n - (m + 1)) := by omega
  conv_lhs => rw [hsplit, Finset.sum_range_add]
  have hleft : ∑ k ∈ Finset.range (m + 1), Int.natAbs ((m : ℤ) - k) = Nat.choose (m + 1) 2 := by
    have h1 : ∑ k ∈ Finset.range (m + 1), Int.natAbs ((m : ℤ) - k) =
        ∑ k ∈ Finset.range (m + 1), (m + 1 - 1 - k) := by
      apply Finset.sum_congr rfl
      intro k hk
      rw [Finset.mem_range] at hk
      omega
    rw [h1, Finset.sum_range_reflect (fun k => k) (m + 1)]
    exact sum_range_id_eq_choose (m + 1)
  have hright : ∑ k ∈ Finset.range (n - (m + 1)),
      Int.natAbs ((m : ℤ) - ((m + 1 + k : ℕ) : ℤ)) = Nat.choose (n - m) 2 := by
    have h1 : ∑ k ∈ Finset.range (n - (m + 1)),
        Int.natAbs ((m : ℤ) - ((m + 1 + k : ℕ) : ℤ)) =
        ∑ k ∈ Finset.range (n - (m + 1)), (k + 1) := by
      apply Finset.sum_congr rfl
      intro k _
      omega
    rw [h1]
    have h2 : ∑ k ∈ Finset.range (n - m), k =
        ∑ k ∈ Finset.range (n - (m + 1)), (k + 1) := by
      have hpos : n - m = (n - (m + 1)) + 1 := by omega
      rw [hpos, Finset.sum_range_succ']
      simp
    rw [← h2, sum_range_id_eq_choose]
  rw [hleft, hright]

/-- Exact transmission of vertex `i` in `P_n`:
`Tr(i) = (i+1 choose 2) + (n - i choose 2)`. -/
lemma pathGraph_transmission (n : ℕ) (i : Fin n) :
    transmission (pathGraph n) i =
      (Nat.choose (i.val + 1) 2 : ℝ) + (Nat.choose (n - i.val) 2 : ℝ) := by
  unfold transmission
  simp_rw [pathGraph_dist]
  have hnat : ∑ j : Fin n, Int.natAbs ((i.val : ℤ) - j.val) =
      Nat.choose (i.val + 1) 2 + Nat.choose (n - i.val) 2 := by
    rw [Fin.sum_univ_eq_sum_range (fun k => Int.natAbs ((i.val : ℤ) - k)) n]
    exact sum_natAbs_range n i.val i.isLt
  exact_mod_cast hnat

/-- Exact Wiener index of `P_n`: `W(P_n) = (n + 1 choose 3)`. -/
lemma pathGraph_wienerIndex (n : ℕ) :
    wienerIndex (pathGraph n) = (Nat.choose (n + 1) 3 : ℝ) := by
  unfold wienerIndex
  simp_rw [pathGraph_transmission]
  rw [Finset.sum_add_distrib]
  have h1 : ∑ i : Fin n, (Nat.choose (i.val + 1) 2 : ℝ) = (Nat.choose (n + 1) 3 : ℝ) := by
    have hn : ∑ i : Fin n, Nat.choose (i.val + 1) 2 = Nat.choose (n + 1) 3 := by
      rw [Fin.sum_univ_eq_sum_range (fun k => Nat.choose (k + 1) 2) n]
      have h0 : ∑ k ∈ Finset.range (n + 1), Nat.choose k 2 =
          ∑ k ∈ Finset.range n, Nat.choose (k + 1) 2 := by
        rw [Finset.sum_range_succ']
        simp
      rw [← h0, sum_range_choose_two]
    exact_mod_cast hn
  have h2 : ∑ i : Fin n, (Nat.choose (n - i.val) 2 : ℝ) = (Nat.choose (n + 1) 3 : ℝ) := by
    have hn : ∑ i : Fin n, Nat.choose (n - i.val) 2 = Nat.choose (n + 1) 3 := by
      rw [Fin.sum_univ_eq_sum_range (fun k => Nat.choose (n - k) 2) n]
      have hrefl := Finset.sum_range_reflect (fun k => Nat.choose (k + 1) 2) n
      have hcongr : ∑ k ∈ Finset.range n, Nat.choose (n - k) 2 =
          ∑ k ∈ Finset.range n, Nat.choose (n - 1 - k + 1) 2 := by
        apply Finset.sum_congr rfl
        intro k hk
        rw [Finset.mem_range] at hk
        congr 1
        omega
      rw [hcongr, hrefl]
      have h0 : ∑ k ∈ Finset.range (n + 1), Nat.choose k 2 =
          ∑ k ∈ Finset.range n, Nat.choose (k + 1) 2 := by
        rw [Finset.sum_range_succ']
        simp
      rw [← h0, sum_range_choose_two]
    exact_mod_cast hn
  rw [h1, h2]
  ring

/-- Exact closed-form sum of the `2t` outer transmissions of `P_n` (for `2t ≤ n`). -/
lemma pathGraph_outer_transmissions (n t : ℕ) (ht : 2 * t ≤ n) :
    ∃ S : Finset (Fin n), S.card = 2 * t ∧
      ∑ v ∈ S, (distLaplacian (pathGraph n)) v v =
        2 * (Nat.choose (t + 1) 3 : ℝ) + 2 * (Nat.choose (n + 1) 3 : ℝ)
          - 2 * (Nat.choose (n - t + 1) 3 : ℝ) := by
  let S₁ : Finset (Fin n) := Finset.univ.filter (fun v => v.val < t)
  let S₂ : Finset (Fin n) := Finset.univ.filter (fun v => n - t ≤ v.val)
  have hdisj : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    simp only [S₁, S₂, Finset.mem_filter, Finset.mem_univ, true_and] at hv1 hv2
    omega
  have hcard1 : S₁.card = t := by
    have hbij : S₁.card = (Finset.range t).card := by
      apply Finset.card_bij (fun v _ => v.val)
      · intro v hv
        simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and] at hv
        exact Finset.mem_range.mpr hv
      · intro a _ b _ h; exact Fin.ext h
      · intro k hk
        rw [Finset.mem_range] at hk
        exact ⟨⟨k, by omega⟩, by simp [S₁, hk], rfl⟩
    simpa using hbij
  have hcard2 : S₂.card = t := by
    have hbij : S₂.card = (Finset.range t).card := by
      apply Finset.card_bij (fun v _ => n - 1 - v.val)
      · intro v hv
        simp only [S₂, Finset.mem_filter, Finset.mem_univ, true_and] at hv
        rw [Finset.mem_range]; omega
      · intro a ha b hb h
        simp only [S₂, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
        exact Fin.ext (by omega)
      · intro k hk
        rw [Finset.mem_range] at hk
        exact ⟨⟨n - 1 - k, by omega⟩, by simp [S₂]; omega, by dsimp; omega⟩
    simpa using hbij
  refine ⟨S₁ ∪ S₂, by rw [Finset.card_union_of_disjoint hdisj, hcard1, hcard2]; omega, ?_⟩
  have hdiag : ∀ v : Fin n, (distLaplacian (pathGraph n)) v v = transmission (pathGraph n) v := by
    intro v
    simp [distLaplacian, distMat]
  simp_rw [hdiag]
  rw [Finset.sum_union hdisj]
  have hsymm : ∑ v ∈ S₂, transmission (pathGraph n) v =
      ∑ v ∈ S₁, transmission (pathGraph n) v := by
    apply Finset.sum_bij (fun v _ => ⟨n - 1 - v.val, by omega⟩)
    · intro v hv
      simp only [S₁, S₂, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
      omega
    · intro a ha b hb h
      simp only [S₂, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
      have hval := congrArg Fin.val h
      dsimp at hval
      exact Fin.ext (by omega)
    · intro w hw
      simp only [S₁, S₂, Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
      refine ⟨⟨n - 1 - w.val, by omega⟩, ?_, Fin.ext (by dsimp; omega)⟩
      dsimp only
      omega
    · intro v hv
      simp only [S₂, Finset.mem_filter, Finset.mem_univ, true_and] at hv
      rw [pathGraph_transmission, pathGraph_transmission]
      have h1 : n - 1 - v.val + 1 = n - v.val := by omega
      have h2 : n - (n - 1 - v.val) = v.val + 1 := by omega
      dsimp only
      rw [h1, h2, add_comm]
  rw [hsymm]
  have hS1_sum : ∑ v ∈ S₁, transmission (pathGraph n) v =
      (Nat.choose (t + 1) 3 : ℝ) + (Nat.choose (n + 1) 3 : ℝ) - (Nat.choose (n - t + 1) 3 : ℝ) := by
    have hbij_sum : ∑ v ∈ S₁, transmission (pathGraph n) v =
        ∑ k ∈ Finset.range t, ((Nat.choose (k + 1) 2 : ℝ) + (Nat.choose (n - k) 2 : ℝ)) := by
      apply Finset.sum_bij (fun v _ => v.val)
      · intro v hv
        simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and] at hv
        exact Finset.mem_range.mpr hv
      · intro a _ b _ h; exact Fin.ext h
      · intro k hk
        rw [Finset.mem_range] at hk
        exact ⟨⟨k, by omega⟩, by simp [S₁, hk], rfl⟩
      · intro v _; exact pathGraph_transmission n v
    rw [hbij_sum, Finset.sum_add_distrib]
    have hpart1 : ∑ k ∈ Finset.range t, (Nat.choose (k + 1) 2 : ℝ) = (Nat.choose (t + 1) 3 : ℝ) := by
      have hn : ∑ k ∈ Finset.range t, Nat.choose (k + 1) 2 = Nat.choose (t + 1) 3 := by
        have h0 : ∑ k ∈ Finset.range (t + 1), Nat.choose k 2 =
            ∑ k ∈ Finset.range t, Nat.choose (k + 1) 2 := by
          rw [Finset.sum_range_succ']; simp
        rw [← h0, sum_range_choose_two]
      exact_mod_cast hn
    have hpart2 : ∑ k ∈ Finset.range t, (Nat.choose (n - k) 2 : ℝ) =
        (Nat.choose (n + 1) 3 : ℝ) - (Nat.choose (n - t + 1) 3 : ℝ) := by
      have hn : ∑ k ∈ Finset.range t, Nat.choose (n - k) 2 + Nat.choose (n - t + 1) 3 =
          Nat.choose (n + 1) 3 := by
        have hsplit : n + 1 = (n - t + 1) + t := by omega
        rw [← sum_range_choose_two (n + 1), ← sum_range_choose_two (n - t + 1)]
        conv_rhs => rw [hsplit, Finset.sum_range_add]
        rw [add_comm]
        congr 1
        rw [← Finset.sum_range_reflect (fun k => Nat.choose (n - t + 1 + k) 2) t]
        apply Finset.sum_congr rfl
        intro k hk
        rw [Finset.mem_range] at hk
        congr 1
        omega
      have hcast : (∑ k ∈ Finset.range t, (Nat.choose (n - k) 2 : ℝ)) +
          (Nat.choose (n - t + 1) 3 : ℝ) = (Nat.choose (n + 1) 3 : ℝ) := by
        exact_mod_cast hn
      linarith
    rw [hpart1, hpart2]
    ring
  rw [hS1_sum]
  ring

/-- **Part A of Theorem 1:** For EVERY `n ≥ 9`, `P_n` violates (ZWC) at `r = 2 * (n / 3)`
via the Schur–Horn diagonal lower bound alone. -/
theorem pathGraph_violates_ge_nine (n : ℕ) (hn : 9 ≤ n) :
    ¬ ZWC (pathGraph n) (2 * (n / 3)) := by
  set q := n / 3
  have hq : 3 ≤ q := by omega
  have h2q : 2 * q ≤ n := by omega
  obtain ⟨S, hScard, hSsum⟩ := pathGraph_outer_transmissions n q h2q
  have hSH : ∑ v ∈ S, (distLaplacian (pathGraph n)) v v ≤ U (pathGraph n) (2 * q) := by
    unfold U
    rw [← hScard]
    exact schurHorn_le (distLaplacian (pathGraph n)) (distLaplacian_isHermitian (pathGraph n)) S
  unfold ZWC
  rw [pathGraph_wienerIndex]
  intro hZWC
  have h6le : 6 * (Nat.choose (n + 1) 3 : ℝ) + 12 * (Nat.choose (q + 1) 3 : ℝ)
      - 12 * (Nat.choose (n - q + 1) 3 : ℝ) - 6 * (Nat.choose (2 * q + 2) 3 : ℝ) ≤ 0 := by
    linarith
  have hmod : n = 3 * q ∨ n = 3 * q + 1 ∨ n = 3 * q + 2 := by omega
  have hqR : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  rcases hmod with h0 | h1 | h2
  · have hnq : n - q + 1 = 2 * q + 1 := by omega
    rw [hnq, h0] at h6le
    have c1 := choose_three_real (3 * q)
    have c2 := choose_three_real q
    have c3 := choose_three_real (2 * q)
    have c4 := choose_three_real (2 * q + 1)
    push_cast at c1 c2 c3 c4
    have hpos : (0 : ℝ) < (q : ℝ) * (5 * (q : ℝ) ^ 2 - 12 * (q : ℝ) - 5) := by nlinarith
    linarith
  · have hnq : n - q + 1 = 2 * q + 2 := by omega
    rw [hnq, h1] at h6le
    have c1 := choose_three_real (3 * q + 1)
    have c2 := choose_three_real q
    have c3 := choose_three_real (2 * q + 1)
    push_cast at c1 c2 c3
    have hpos : (0 : ℝ) < (q : ℝ) * (5 * (q : ℝ) ^ 2 - 9 * (q : ℝ) - 8) := by nlinarith
    linarith
  · have hnq : n - q + 1 = 2 * q + 3 := by omega
    rw [hnq, h2] at h6le
    have c1 := choose_three_real (3 * q + 2)
    have c2 := choose_three_real q
    have c3 := choose_three_real (2 * q + 2)
    have c4 := choose_three_real (2 * q + 1)
    push_cast at c1 c2 c3 c4
    have hpos : (0 : ℝ) < 5 * (q : ℝ) ^ 3 - 6 * (q : ℝ) ^ 2 - 17 * (q : ℝ) - 6 := by nlinarith
    linarith

/-! ### Part B of Theorem 1: Exact Integer Orthogonal Certificates for `P_4, P_5, P_6, P_7, P_8` -/

/-- Exact integer distance Laplacian matrix of `P_n`. -/
def pathDLZ (n : ℕ) (i j : Fin n) : ℤ :=
  (if i = j then ((Nat.choose (i.val + 1) 2 + Nat.choose (n - i.val) 2 : ℕ) : ℤ) else 0) -
    (Int.natAbs ((i.val : ℤ) - j.val) : ℤ)

private lemma path_distLaplacian_eq_int (n : ℕ) (i j : Fin n) :
    distLaplacian (pathGraph n) i j = ((pathDLZ n i j : ℤ) : ℝ) := by
  simp only [distLaplacian, Matrix.sub_apply, Matrix.diagonal_apply, distMat, pathGraph_dist,
    pathGraph_transmission, pathDLZ]
  split_ifs
  · simp only [Int.cast_sub, Int.cast_add, Int.cast_natCast, Nat.cast_add]
  · simp only [Int.cast_sub, Int.cast_natCast, Int.cast_zero]

private lemma path_rayleigh_gt_int {n r : ℕ} (hr : r ≤ n) (v : Fin r → (Fin n → ℤ))
    (hpos : ∀ j : Fin r, (0 : ℤ) < ∑ i : Fin n, v j i * v j i)
    (horth : ∀ j₁ j₂ : Fin r, j₁ ≠ j₂ → ∑ i : Fin n, v j₁ i * v j₂ i = 0)
    (hgt : ((Nat.choose (n + 1) 3 + Nat.choose (r + 2) 3 : ℕ) : ℤ) *
        (∏ j : Fin r, ∑ i : Fin n, v j i * v j i) <
      ∑ j : Fin r,
        (∑ i : Fin n, v j i * (∑ k : Fin n, pathDLZ n i k * v j k)) *
        (∏ m ∈ Finset.univ.erase j, ∑ i : Fin n, v m i * v m i)) :
    ¬ ZWC (pathGraph n) r := by
  let vR : Fin r → (Fin n → ℝ) := fun j i => ((v j i : ℤ) : ℝ)
  let den : Fin r → ℝ := fun j => dotProduct (vR j) (vR j)
  let num : Fin r → ℝ := fun j => dotProduct (vR j) ((distLaplacian (pathGraph n)).mulVec (vR j))
  have hden_eq : ∀ j : Fin r, den j = ((∑ i : Fin n, v j i * v j i : ℤ) : ℝ) := by
    intro j; simp [den, vR, dotProduct]
  have hnum_eq : ∀ j : Fin r, num j =
      ((∑ i : Fin n, v j i * (∑ k : Fin n, pathDLZ n i k * v j k) : ℤ) : ℝ) := by
    intro j; simp [num, vR, dotProduct, Matrix.mulVec, path_distLaplacian_eq_int]
  have hden_pos : ∀ j : Fin r, 0 < den j := by
    intro j; rw [hden_eq]; exact_mod_cast hpos j
  have hneR : ∀ j : Fin r, dotProduct (vR j) (vR j) ≠ 0 := fun j => ne_of_gt (hden_pos j)
  have horthR : ∀ j₁ j₂ : Fin r, j₁ ≠ j₂ → dotProduct (vR j₁) (vR j₂) = 0 := by
    intro j₁ j₂ h12
    have h1 : dotProduct (vR j₁) (vR j₂) = ((∑ i : Fin n, v j₁ i * v j₂ i : ℤ) : ℝ) := by
      simp [vR, dotProduct]
    rw [h1]; exact_mod_cast horth j₁ j₂ h12
  let P : ℝ := ∏ j : Fin r, den j
  have hP_pos : 0 < P := Finset.prod_pos (fun j _ => hden_pos j)
  have hgt_mul : (wienerIndex (pathGraph n) + (Nat.choose (r + 2) 3 : ℝ)) * P <
      (∑ j : Fin r, num j / den j) * P := by
    rw [Finset.sum_mul]
    have hterm : ∀ j : Fin r, (num j / den j) * P =
        num j * (∏ m ∈ Finset.univ.erase j, den m) := by
      intro j
      have hsplit : P = den j * ∏ m ∈ Finset.univ.erase j, den m :=
        (Finset.mul_prod_erase Finset.univ den (Finset.mem_univ j)).symm
      rw [hsplit]
      field_simp [ne_of_gt (hden_pos j)]
      ring
    simp_rw [hterm, hnum_eq, hden_eq, pathGraph_wienerIndex]
    have hL : ((Nat.choose (n + 1) 3 : ℝ) + (Nat.choose (r + 2) 3 : ℝ)) *
        ∏ j : Fin r, ((∑ i : Fin n, v j i * v j i : ℤ) : ℝ) =
        (((Nat.choose (n + 1) 3 + Nat.choose (r + 2) 3 : ℕ) : ℤ) *
          (∏ j : Fin r, ∑ i : Fin n, v j i * v j i) : ℤ) := by push_cast; rfl
    have hR : ∑ j : Fin r, ((∑ i : Fin n, v j i * (∑ k : Fin n, pathDLZ n i k * v j k) : ℤ) : ℝ) *
        ∏ m ∈ Finset.univ.erase j, ((∑ i : Fin n, v m i * v m i : ℤ) : ℝ) =
        ((∑ j : Fin r, (∑ i : Fin n, v j i * (∑ k : Fin n, pathDLZ n i k * v j k)) *
          (∏ m ∈ Finset.univ.erase j, ∑ i : Fin n, v m i * v m i) : ℤ) : ℝ) := by push_cast; rfl
    change ((Nat.choose (n + 1) 3 : ℝ) + (Nat.choose (r + 2) 3 : ℝ)) * P < _
    have hP_eq : P = ∏ j : Fin r, ((∑ i : Fin n, v j i * v j i : ℤ) : ℝ) := by
      simp [P, hden_eq]
    rw [hP_eq, hL, hR]
    exact_mod_cast hgt
  have hgtR : wienerIndex (pathGraph n) + (Nat.choose (r + 2) 3 : ℝ) <
      ∑ j : Fin r, num j / den j := lt_of_mul_lt_mul_right hgt_mul (le_of_lt hP_pos)
  unfold ZWC U
  have hle := kyFan_variational_orthogonal (distLaplacian (pathGraph n))
    (distLaplacian_isHermitian (pathGraph n)) r (by simpa using hr) vR hneR horthR
  linarith

private def p4Vec (j : Fin 2) (i : Fin 4) : ℤ :=
  match j.val, i.val with
  | 0, 0 => 1 | 0, 3 => -1
  | 1, 0 => -1 | 1, 1 => 1 | 1, 2 => 1 | 1, 3 => -1
  | _, _ => 0

private def p5Vec (j : Fin 3) (i : Fin 5) : ℤ :=
  match j.val, i.val with
  | 0, 0 => 1 | 0, 4 => -1
  | 1, 0 => -1 | 1, 1 => 1 | 1, 2 => 1 | 1, 3 => 1 | 1, 4 => -1
  | 2, 1 => -1 | 2, 3 => 1
  | _, _ => 0

private def p6Vec (j : Fin 4) (i : Fin 6) : ℤ :=
  match j.val, i.val with
  | 0, 0 => 1 | 0, 1 => 1 | 0, 4 => -1 | 0, 5 => -1
  | 1, 0 => -1 | 1, 1 => 1 | 1, 2 => 1 | 1, 3 => 1 | 1, 4 => 1 | 1, 5 => -1
  | 2, 0 => 1 | 2, 1 => -1 | 2, 4 => 1 | 2, 5 => -1
  | 3, 1 => -1 | 3, 2 => 1 | 3, 3 => 1 | 3, 4 => -1
  | _, _ => 0

private def p7Vec (j : Fin 4) (i : Fin 7) : ℤ :=
  match j.val, i.val with
  | 0, 0 => 1 | 0, 1 => 1 | 0, 5 => -1 | 0, 6 => -1
  | 1, 0 => -1 | 1, 6 => -1
  | 2, 0 => 1 | 2, 1 => -1 | 2, 5 => 1 | 2, 6 => -1
  | 3, 1 => -1 | 3, 2 => 1 | 3, 3 => 1 | 3, 4 => 1 | 3, 5 => -1
  | _, _ => 0

private def p8Vec (j : Fin 5) (i : Fin 8) : ℤ :=
  match j.val, i.val with
  | 0, 0 => 1 | 0, 1 => 1 | 0, 6 => -1 | 0, 7 => -1
  | 1, 0 => 1 | 1, 7 => 1
  | 2, 0 => -1 | 2, 1 => 1 | 2, 6 => -1 | 2, 7 => 1
  | 3, 1 => -1 | 3, 2 => 1 | 3, 3 => 1 | 3, 4 => 1 | 3, 5 => 1 | 3, 6 => -1
  | 4, 2 => -1 | 4, 5 => 1
  | _, _ => 0

theorem pathGraph_4_violates : ¬ ZWC (pathGraph 4) 2 :=
  path_rayleigh_gt_int (by decide) p4Vec (by decide) (by decide) (by decide)

theorem pathGraph_5_violates : ¬ ZWC (pathGraph 5) 3 :=
  path_rayleigh_gt_int (by decide) p5Vec (by decide) (by decide) (by decide)

theorem pathGraph_6_violates : ¬ ZWC (pathGraph 6) 4 :=
  path_rayleigh_gt_int (by decide) p6Vec (by decide) (by decide) (by decide)

theorem pathGraph_7_violates : ¬ ZWC (pathGraph 7) 4 :=
  path_rayleigh_gt_int (by decide) p7Vec (by decide) (by decide) (by decide)

theorem pathGraph_8_violates : ¬ ZWC (pathGraph 8) 5 :=
  path_rayleigh_gt_int (by decide) p8Vec (by decide) (by decide) (by decide)

/-- **Theorem 1 (Complete Refutation on All Paths `P_n`, `n ≥ 4`, zero extra axioms):**
For every `n ≥ 4`, there exists `r` with `1 ≤ r ≤ n` such that `P_n` violates the
Zhou–Wang–Chai (2025) distance Laplacian Brouwer conjecture. -/
theorem theorem1_all_paths_violate (n : ℕ) (hn : 4 ≤ n) :
    ∃ r : ℕ, 1 ≤ r ∧ r ≤ n ∧ ¬ ZWC (pathGraph n) r := by
  by_cases h9 : 9 ≤ n
  · exact ⟨2 * (n / 3), by omega, by omega, pathGraph_violates_ge_nine n h9⟩
  · interval_cases n
    · exact ⟨2, by omega, by omega, pathGraph_4_violates⟩
    · exact ⟨3, by omega, by omega, pathGraph_5_violates⟩
    · exact ⟨4, by omega, by omega, pathGraph_6_violates⟩
    · exact ⟨4, by omega, by omega, pathGraph_7_violates⟩
    · exact ⟨5, by omega, by omega, pathGraph_8_violates⟩

end DistanceLaplacianBrouwer
