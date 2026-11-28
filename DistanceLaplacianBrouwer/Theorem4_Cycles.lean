import DistanceLaplacianBrouwer.Basic

/-!
# Theorem 4: All Cycles `C_n` (`n ≥ 3`) Satisfy the Zhou–Wang–Chai Conjecture (Zero Extra Axioms)

We prove **completely from scratch with zero extra axioms** (no trigonometry, no complex DFT):
1. **Half-Circle Cut-Metric Identity (`cycle_cut_metric_identity`):**
   For every cycle `C_n` (`n ≥ 3`), letting `m = n / 2` and `A_k = {k, k+1, ..., k+m-1} (mod n)`,
   every pair `i, j ∈ Fin n` satisfies
     `∑ k : Fin n, (halfArc n k i - halfArc n k j)^2 = 2 * cyclicDist n i j`.
2. **Negative Semidefiniteness of `D(C_n)` on `1⊥` (`cycle_distLaplacian_ge_tr`):**
   Consequently, for every `x ∈ ℝ^n` with `∑ i, x i = 0`,
     `xᵀ D^L(C_n) x = Tr(C_n) ‖x‖² + ∑ k, (∑_{i ∈ A_k} x_i)² ≥ Tr(C_n) ‖x‖²`.
   Using Parseval for the unit all-ones vector `e₀ = (1/√n) • 1`, we obtain
     `U_r(C_n) ≤ (r + 1) * Tr(C_n)` for all `1 ≤ r ≤ n - 1`.
3. **Unified Three-Term AM-GM Finish (`theorem4_all_cycles_satisfy`):**
   Using the rational AM-GM witness `36/25` (`2*(36/25)³ < 6`, `3*(36/25)² = 6.2208`),
   `ZWC (cycleGraph n) r` holds for every `n ≥ 3` and every `1 ≤ r ≤ n`.
-/

open scoped BigOperators Matrix RealInnerProductSpace

namespace DistanceLaplacianBrouwer

/-- The cycle graph `C_n` (`n ≥ 3`) on `Fin n`. -/
def cycleGraph (n : ℕ) : SimpleGraph (Fin n) where
  Adj u v := u ≠ v ∧ ((u.val + 1) % n = v.val ∨ (v.val + 1) % n = u.val)
  symm _ _ h := ⟨h.1.symm, h.2.symm⟩
  loopless _ h := h.1 rfl

instance (n : ℕ) : DecidableRel (cycleGraph n).Adj := fun u v =>
  inferInstanceAs (Decidable (u ≠ v ∧ ((u.val + 1) % n = v.val ∨ (v.val + 1) % n = u.val)))

/-- Cyclic distance between `u, v ∈ Fin n`: `min ((v - u) mod n) ((u - v) mod n)`. -/
def cyclicDist (n : ℕ) (u v : Fin n) : ℕ :=
  min ((v.val + n - u.val) % n) ((u.val + n - v.val) % n)

lemma cyclicDist_comm (n : ℕ) (u v : Fin n) : cyclicDist n u v = cyclicDist n v u := by
  unfold cyclicDist; exact min_comm _ _

lemma cyclicDist_self (n : ℕ) (u : Fin n) : cyclicDist n u u = 0 := by
  unfold cyclicDist
  have h : (u.val + n - u.val) % n = 0 := by rw [Nat.add_sub_cancel_left]; exact Nat.mod_self n
  simp [h]

lemma cycleGraph_step_forward (n : ℕ) (hn : 3 ≤ n) (u : Fin n) (d : ℕ) :
    ∃ p : (cycleGraph n).Walk u ⟨(u.val + d) % n, Nat.mod_lt _ (by omega)⟩, p.length = d := by
  induction d generalizing u with
  | zero =>
    have heq : (⟨(u.val + 0) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = u := by
      apply Fin.ext; simp [Nat.mod_eq_of_lt u.isLt]
    exact ⟨SimpleGraph.Walk.nil.copy rfl heq.symm, by simp⟩
  | succ d ih =>
    let u' : Fin n := ⟨(u.val + 1) % n, Nat.mod_lt _ (by omega)⟩
    have hadj : (cycleGraph n).Adj u u' := by
      refine ⟨?_, Or.inl rfl⟩
      intro heq
      have hval := congrArg Fin.val heq
      dsimp [u'] at hval
      by_cases hlast : u.val + 1 < n
      · rw [Nat.mod_eq_of_lt hlast] at hval; omega
      · have : u.val + 1 = n := by omega
        rw [this, Nat.mod_self] at hval; omega
    obtain ⟨p, hp⟩ := ih u'
    have hmod : ((u.val + 1) % n + d) % n = (u.val + (d + 1)) % n := by
      rw [Nat.mod_add_mod]; congr 1; omega
    have hfin : (⟨((u.val + 1) % n + d) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) =
        ⟨(u.val + (d + 1)) % n, Nat.mod_lt _ (by omega)⟩ := Fin.ext hmod
    exact ⟨SimpleGraph.Walk.cons hadj (p.copy rfl hfin), by simp [hp]⟩

lemma cyclicDist_step_le (n : ℕ) (hn : 3 ≤ n) {a b c : Fin n} (hab : (cycleGraph n).Adj a b) :
    cyclicDist n a c ≤ cyclicDist n b c + 1 := by
  unfold cyclicDist
  have hba : (a.val + 1) % n = b.val ∨ (b.val + 1) % n = a.val := hab.2
  have ha := a.isLt; have hb := b.isLt; have hc := c.isLt
  have hcase : ∀ x y z : ℕ, x < n → y < n → z < n → (x + 1) % n = y →
      min ((z + n - x) % n) ((x + n - z) % n) ≤
        min ((z + n - y) % n) ((y + n - z) % n) + 1 ∧
      min ((z + n - y) % n) ((y + n - z) % n) ≤
        min ((z + n - x) % n) ((x + n - z) % n) + 1 := by
    intro x y z hx hy hz hxy
    have hy_eq : y = x + 1 ∨ (x + 1 = n ∧ y = 0) := by
      by_cases h1 : x + 1 < n
      · left; rw [← hxy, Nat.mod_eq_of_lt h1]
      · right; refine ⟨by omega, ?_⟩; rw [← hxy, show x + 1 = n by omega, Nat.mod_self]
    have hzx : (z + n - x) % n = ((z + n - y) % n + 1) % n := by
      rcases hy_eq with rfl | ⟨hx1, rfl⟩
      · rw [Nat.mod_add_mod]
        have : z + n - (x + 1) + 1 = z + n - x := by omega
        rw [this]
      · rw [Nat.mod_add_mod, Nat.sub_zero]
        have : z + n + 1 = (z + n - x) + n := by omega
        rw [this, Nat.add_mod_right]
    have hxz : (y + n - z) % n = ((x + n - z) % n + 1) % n := by
      rcases hy_eq with rfl | ⟨hx1, rfl⟩
      · rw [Nat.mod_add_mod]
        have : x + n - z + 1 = x + 1 + n - z := by omega
        rw [this]
      · rw [Nat.mod_add_mod]
        have : x + n - z + 1 = (0 + n - z) + n := by omega
        rw [this, Nat.add_mod_right]
    have h1lt := Nat.mod_lt (z + n - y) (by omega : 0 < n)
    have h2lt := Nat.mod_lt (x + n - z) (by omega : 0 < n)
    have hsum1 : (z + n - x) % n + (x + n - z) % n = 0 ∨
        (z + n - x) % n + (x + n - z) % n = n := by
      by_cases h : x = z
      · subst h; left; simp [Nat.add_sub_cancel_left]
      · right
        by_cases hlt : x < z
        · rw [show z + n - x = (z - x) + n by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt (by omega : z - x < n),
              Nat.mod_eq_of_lt (by omega : x + n - z < n)]
          omega
        · rw [show x + n - z = (x - z) + n by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt (by omega : x - z < n),
              Nat.mod_eq_of_lt (by omega : z + n - x < n)]
          omega
    have hsum2 : (z + n - y) % n + (y + n - z) % n = 0 ∨
        (z + n - y) % n + (y + n - z) % n = n := by
      by_cases h : y = z
      · subst h; left; simp [Nat.add_sub_cancel_left]
      · right
        by_cases hlt : y < z
        · rw [show z + n - y = (z - y) + n by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt (by omega : z - y < n),
              Nat.mod_eq_of_lt (by omega : y + n - z < n)]
          omega
        · rw [show y + n - z = (y - z) + n by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt (by omega : y - z < n),
              Nat.mod_eq_of_lt (by omega : z + n - y < n)]
          omega
    by_cases ha1 : (z + n - y) % n + 1 < n <;> by_cases ha2 : (x + n - z) % n + 1 < n
    · rw [Nat.mod_eq_of_lt ha1] at hzx
      rw [Nat.mod_eq_of_lt ha2] at hxz
      omega
    · rw [Nat.mod_eq_of_lt ha1] at hzx
      have heq2 : (x + n - z) % n + 1 = n := by omega
      rw [heq2, Nat.mod_self] at hxz
      omega
    · have heq1 : (z + n - y) % n + 1 = n := by omega
      rw [heq1, Nat.mod_self] at hzx
      rw [Nat.mod_eq_of_lt ha2] at hxz
      omega
    · have heq1 : (z + n - y) % n + 1 = n := by omega
      have heq2 : (x + n - z) % n + 1 = n := by omega
      rw [heq1, Nat.mod_self] at hzx
      rw [heq2, Nat.mod_self] at hxz
      omega
  rcases hba with h | h
  · exact (hcase a.val b.val c.val ha hb hc h).1
  · exact (hcase b.val a.val c.val hb ha hc h).2

private lemma mod_add_sub_fin (n : ℕ) (hn : 0 < n) (u v : Fin n) :
    (⟨(u.val + (v.val + n - u.val) % n) % n, Nat.mod_lt _ hn⟩ : Fin n) = v := by
  apply Fin.ext
  dsimp only
  rw [Nat.add_mod_mod]
  have : u.val + (v.val + n - u.val) = v.val + n := by omega
  rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt v.isLt]

private lemma cyclicDist_le_walk (n : ℕ) (hn : 3 ≤ n) {u v : Fin n} (p : (cycleGraph n).Walk u v) :
    cyclicDist n u v ≤ p.length := by
  induction p with
  | nil => simp [cyclicDist_self]
  | @cons a b c hadj p ih =>
    simp only [SimpleGraph.Walk.length_cons]
    have hstep := cyclicDist_step_le n hn (c := c) hadj
    omega

lemma cycleGraph_dist (n : ℕ) (hn : 3 ≤ n) (u v : Fin n) :
    (cycleGraph n).dist u v = cyclicDist n u v := by
  apply le_antisymm
  · have h1 : (cycleGraph n).dist u v ≤ (v.val + n - u.val) % n := by
      obtain ⟨p, hp⟩ := cycleGraph_step_forward n hn u ((v.val + n - u.val) % n)
      have hfin := mod_add_sub_fin n (by omega) u v
      have hp' := SimpleGraph.dist_le (p.copy rfl hfin)
      simpa [hp] using hp'
    have h2 : (cycleGraph n).dist u v ≤ (u.val + n - v.val) % n := by
      rw [SimpleGraph.dist_comm]
      obtain ⟨p, hp⟩ := cycleGraph_step_forward n hn v ((u.val + n - v.val) % n)
      have hfin := mod_add_sub_fin n (by omega) v u
      have hp' := SimpleGraph.dist_le (p.copy rfl hfin)
      simpa [hp] using hp'
    exact le_min h1 h2
  · have hreach : (cycleGraph n).Reachable u v := by
      obtain ⟨p, _⟩ := cycleGraph_step_forward n hn u ((v.val + n - u.val) % n)
      exact ⟨p.copy rfl (mod_add_sub_fin n (by omega) u v)⟩
    obtain ⟨p, hp⟩ := hreach.exists_walk_length_eq_dist
    rw [← hp]
    exact cyclicDist_le_walk n hn p

/-- Half-circle indicator `χ_k(i) = 1` iff `(i - k) mod n < n / 2`. -/
def halfArc (n : ℕ) (k i : Fin n) : ℝ :=
  if (i.val + n - k.val) % n < n / 2 then 1 else 0

private lemma cyclicDist_eq_min_sub (n : ℕ) (u v : Fin n) :
    cyclicDist n u v = min ((v.val + n - u.val) % n) (n - (v.val + n - u.val) % n) := by
  unfold cyclicDist
  set d := (v.val + n - u.val) % n with hd_def
  have hu := u.isLt; have hv := v.isLt
  have hcomp : (u.val + n - v.val) % n = if d = 0 then 0 else n - d := by
    by_cases huv : u.val = v.val
    · have hd0 : d = 0 := by rw [hd_def, huv, Nat.add_sub_cancel_left, Nat.mod_self]
      simp [huv, hd0, Nat.add_sub_cancel_left]
    · have hd_ne : d ≠ 0 := by
        rw [hd_def]
        by_cases h : u.val < v.val
        · rw [show v.val + n - u.val = (v.val - u.val) + n by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt (by omega : v.val - u.val < n)]; omega
        · rw [Nat.mod_eq_of_lt (by omega : v.val + n - u.val < n)]; omega
      simp only [hd_ne, ↓reduceIte]
      by_cases h : u.val < v.val
      · have hd_eq : d = v.val - u.val := by
          rw [hd_def, show v.val + n - u.val = (v.val - u.val) + n by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt (by omega : v.val - u.val < n)]
        rw [Nat.mod_eq_of_lt (by omega : u.val + n - v.val < n), hd_eq]; omega
      · have hd_eq : d = v.val + n - u.val := by
          rw [hd_def, Nat.mod_eq_of_lt (by omega : v.val + n - u.val < n)]
        rw [show u.val + n - v.val = (u.val - v.val) + n by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega : u.val - v.val < n), hd_eq]; omega
  rw [hcomp]
  by_cases hd0 : d = 0
  · simp [hd0]
  · simp [hd0]

/-- **Half-Circle Cut-Metric Identity (zero extra axioms):**
For every `n ≥ 3` and every `u, v ∈ Fin n`,
  `∑ k : Fin n, (halfArc n k u - halfArc n k v)^2 = 2 * cyclicDist n u v`. -/
theorem cycle_cut_metric_identity (n : ℕ) (hn : 3 ≤ n) (u v : Fin n) :
    ∑ k : Fin n, (halfArc n k u - halfArc n k v) ^ 2 = 2 * (cyclicDist n u v : ℝ) := by
  set m := n / 2 with hm_def
  set d := (v.val + n - u.val) % n with hd_def
  have hd_lt : d < n := Nat.mod_lt _ (by omega)
  have hreidx : ∑ k : Fin n, (halfArc n k u - halfArc n k v) ^ 2 =
      ∑ t : Fin n, ((if t.val < m then (1 : ℝ) else 0) -
        (if (t.val + d) % n < m then (1 : ℝ) else 0)) ^ 2 := by
    apply Finset.sum_bij (fun k _ => ⟨(u.val + n - k.val) % n, Nat.mod_lt _ (by omega)⟩)
    · intro k _; exact Finset.mem_univ _
    · intro k₁ _ k₂ _ heq
      have hval := congrArg Fin.val heq
      dsimp at hval
      apply Fin.ext
      have hk1 := k₁.isLt; have hk2 := k₂.isLt; have hu := u.isLt
      by_cases h1 : k₁.val ≤ u.val <;> by_cases h2 : k₂.val ≤ u.val
      · rw [show u.val + n - k₁.val = (u.val - k₁.val) + n by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega : u.val - k₁.val < n),
            show u.val + n - k₂.val = (u.val - k₂.val) + n by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega : u.val - k₂.val < n)] at hval
        omega
      · rw [show u.val + n - k₁.val = (u.val - k₁.val) + n by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega : u.val - k₁.val < n),
            Nat.mod_eq_of_lt (by omega : u.val + n - k₂.val < n)] at hval
        omega
      · rw [Nat.mod_eq_of_lt (by omega : u.val + n - k₁.val < n),
            show u.val + n - k₂.val = (u.val - k₂.val) + n by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega : u.val - k₂.val < n)] at hval
        omega
      · rw [Nat.mod_eq_of_lt (by omega : u.val + n - k₁.val < n),
            Nat.mod_eq_of_lt (by omega : u.val + n - k₂.val < n)] at hval
        omega
    · intro t _
      refine ⟨⟨(u.val + n - t.val) % n, Nat.mod_lt _ (by omega)⟩, Finset.mem_univ _, ?_⟩
      apply Fin.ext
      dsimp
      have ht := t.isLt; have hu := u.isLt
      by_cases h1 : t.val ≤ u.val
      · rw [show u.val + n - t.val = (u.val - t.val) + n by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega : u.val - t.val < n),
            show u.val + n - (u.val - t.val) = t.val + n by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt ht]
      · rw [Nat.mod_eq_of_lt (by omega : u.val + n - t.val < n),
            show u.val + n - (u.val + n - t.val) = t.val by omega,
            Nat.mod_eq_of_lt ht]
    · intro k _
      unfold halfArc
      dsimp only
      have hv_eq : (v.val + n - k.val) % n = ((u.val + n - k.val) % n + d) % n := by
        rw [hd_def, Nat.mod_add_mod, Nat.add_mod_mod]
        have hu := u.isLt; have hv := v.isLt; have hk := k.isLt
        have : u.val + n - k.val + (v.val + n - u.val) = (v.val + n - k.val) + n := by omega
        rw [this, Nat.add_mod_right]
      rw [hv_eq, hm_def]
  rw [hreidx, cyclicDist_eq_min_sub n u v]
  have hterm : ∀ t : Fin n,
      ((if t.val < m then (1 : ℝ) else 0) - (if (t.val + d) % n < m then (1 : ℝ) else 0)) ^ 2 =
      (if t.val < m ∧ ¬ (t.val + d) % n < m then (1 : ℝ) else 0) +
      (if ¬ t.val < m ∧ (t.val + d) % n < m then (1 : ℝ) else 0) := by
    intro t
    by_cases h1 : t.val < m <;> by_cases h2 : (t.val + d) % n < m <;> simp [h1, h2]
  simp_rw [hterm, Finset.sum_add_distrib]
  have hA_eq_B : (Finset.univ.filter (fun t : Fin n => t.val < m ∧ ¬ (t.val + d) % n < m)).card =
      (Finset.univ.filter (fun t : Fin n => ¬ t.val < m ∧ (t.val + d) % n < m)).card := by
    set S := Finset.univ.filter (fun t : Fin n => t.val < m)
    set T := Finset.univ.filter (fun t : Fin n => (t.val + d) % n < m)
    have hT_card : T.card = S.card := by
      apply Finset.card_bij (fun t _ => ⟨(t.val + d) % n, Nat.mod_lt _ (by omega)⟩)
      · intro t ht; simp only [S, T, Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢; exact ht
      · intro t₁ _ t₂ _ heq
        have hval := congrArg Fin.val heq; dsimp at hval
        apply Fin.ext
        have h1 := t₁.isLt; have h2 := t₂.isLt
        by_cases c1 : t₁.val + d < n <;> by_cases c2 : t₂.val + d < n
        · rw [Nat.mod_eq_of_lt c1, Nat.mod_eq_of_lt c2] at hval; omega
        · rw [Nat.mod_eq_of_lt c1, show t₂.val + d = (t₂.val + d - n) + n by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : t₂.val + d - n < n)] at hval; omega
        · rw [Nat.mod_eq_of_lt c2, show t₁.val + d = (t₁.val + d - n) + n by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : t₁.val + d - n < n)] at hval; omega
        · rw [show t₁.val + d = (t₁.val + d - n) + n by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt (by omega : t₁.val + d - n < n),
              show t₂.val + d = (t₂.val + d - n) + n by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt (by omega : t₂.val + d - n < n)] at hval; omega
      · intro s hs
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hs
        refine ⟨⟨(s.val + n - d) % n, Nat.mod_lt _ (by omega)⟩, ?_, ?_⟩
        · simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]
          rw [Nat.mod_add_mod, show s.val + n - d + d = s.val + n by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt s.isLt]; exact hs
        · apply Fin.ext; dsimp
          rw [Nat.mod_add_mod, show s.val + n - d + d = s.val + n by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt s.isLt]
    have hA_eq : Finset.univ.filter (fun t : Fin n => t.val < m ∧ ¬ (t.val + d) % n < m) = S \ T := by
      ext t; simp [S, T]
    have hB_eq : Finset.univ.filter (fun t : Fin n => ¬ t.val < m ∧ (t.val + d) % n < m) = T \ S := by
      ext t; simp [S, T, and_comm]
    rw [hA_eq, hB_eq]
    have h1 := Finset.card_sdiff_add_card_inter S T
    have h2 := Finset.card_sdiff_add_card_inter T S
    rw [Finset.inter_comm] at h2
    omega
  have hA_card : (Finset.univ.filter (fun t : Fin n => t.val < m ∧ ¬ (t.val + d) % n < m)).card =
      min d (n - d) := by
    have hnat : (Finset.univ.filter (fun t : Fin n => t.val < m ∧ ¬ (t.val + d) % n < m)).card =
        ((Finset.range m).filter (fun t => ¬ (t + d) % n < m)).card := by
      apply Finset.card_bij (fun t _ => t.val)
      · intro t ht
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range] at ht ⊢
        exact ht
      · intro a _ b _ h; exact Fin.ext h
      · intro k hk
        simp only [Finset.mem_filter, Finset.mem_range] at hk
        exact ⟨⟨k, by omega⟩, by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hk, rfl⟩
    rw [hnat]
    have hm1 : 2 * m ≤ n := by omega
    have hm2 : n ≤ 2 * m + 1 := by omega
    by_cases hdm : d ≤ m
    · have hmin : min d (n - d) = d := min_eq_left (by omega)
      rw [hmin]
      have hset : (Finset.range m).filter (fun t => ¬ (t + d) % n < m) = Finset.Ico (m - d) m := by
        ext t
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
        constructor
        · rintro ⟨htm, hge⟩
          have hlt_n : t + d < n := by omega
          rw [Nat.mod_eq_of_lt hlt_n] at hge
          omega
        · rintro ⟨h1, h2⟩
          refine ⟨h2, ?_⟩
          have hlt_n : t + d < n := by omega
          rw [Nat.mod_eq_of_lt hlt_n]
          omega
      rw [hset, Nat.card_Ico]; omega
    · have hmin : min d (n - d) = n - d := min_eq_right (by omega)
      rw [hmin]
      have hset : (Finset.range m).filter (fun t => ¬ (t + d) % n < m) = Finset.range (n - d) := by
        ext t
        simp only [Finset.mem_filter, Finset.mem_range]
        constructor
        · rintro ⟨htm, hge⟩
          by_contra hnot
          have hge_n : n ≤ t + d := by omega
          have hmod : (t + d) % n = t + d - n := by
            conv_lhs => rw [show t + d = (t + d - n) + n by omega]
            rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          rw [hmod] at hge
          omega
        · intro ht
          refine ⟨by omega, ?_⟩
          have hlt_n : t + d < n := by omega
          rw [Nat.mod_eq_of_lt hlt_n]
          omega
      rw [hset, Finset.card_range]
  simp only [Finset.sum_boole]
  rw [← hA_eq_B, hA_card]
  ring

/-- Constant transmission of every vertex in `C_n`: `Tr(C_n) = (n/2) * ((n + 1)/2)`. -/
def cycleTr (n : ℕ) : ℕ := (n / 2) * ((n + 1) / 2)

lemma cycleGraph_transmission (n : ℕ) (hn : 3 ≤ n) (u : Fin n) :
    transmission (cycleGraph n) u = (cycleTr n : ℝ) := by
  unfold transmission
  simp_rw [cycleGraph_dist n hn]
  have hreidx : ∑ v : Fin n, cyclicDist n u v = ∑ d ∈ Finset.range n, min d (n - d) := by
    rw [← Fin.sum_univ_eq_sum_range (fun d => min d (n - d)) n]
    apply Finset.sum_bij (fun v _ => ⟨(v.val + n - u.val) % n, Nat.mod_lt _ (by omega)⟩)
    · intro v _; exact Finset.mem_univ _
    · intro v₁ _ v₂ _ heq
      have hval := congrArg Fin.val heq; dsimp at hval
      apply Fin.ext
      have h1 := v₁.isLt; have h2 := v₂.isLt; have hu := u.isLt
      by_cases c1 : u.val ≤ v₁.val <;> by_cases c2 : u.val ≤ v₂.val
      · rw [show v₁.val + n - u.val = (v₁.val - u.val) + n by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega : v₁.val - u.val < n),
            show v₂.val + n - u.val = (v₂.val - u.val) + n by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega : v₂.val - u.val < n)] at hval; omega
      · rw [show v₁.val + n - u.val = (v₁.val - u.val) + n by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega : v₁.val - u.val < n),
            Nat.mod_eq_of_lt (by omega : v₂.val + n - u.val < n)] at hval; omega
      · rw [Nat.mod_eq_of_lt (by omega : v₁.val + n - u.val < n),
            show v₂.val + n - u.val = (v₂.val - u.val) + n by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega : v₂.val - u.val < n)] at hval; omega
      · rw [Nat.mod_eq_of_lt (by omega : v₁.val + n - u.val < n),
            Nat.mod_eq_of_lt (by omega : v₂.val + n - u.val < n)] at hval; omega
    · intro d _
      refine ⟨⟨(u.val + d.val) % n, Nat.mod_lt _ (by omega)⟩, Finset.mem_univ _, ?_⟩
      apply Fin.ext; dsimp
      have hd := d.isLt; have hu := u.isLt
      by_cases h : u.val + d.val < n
      · rw [Nat.mod_eq_of_lt h, show u.val + d.val + n - u.val = d.val + n by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt hd]
      · rw [show u.val + d.val = (u.val + d.val - n) + n by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega : u.val + d.val - n < n),
            show u.val + d.val - n + n - u.val = d.val by omega, Nat.mod_eq_of_lt hd]
    · intro v _
      exact cyclicDist_eq_min_sub n u v
  have hsum_val : ∑ d ∈ Finset.range n, min d (n - d) = cycleTr n := by
    unfold cycleTr
    set m := n / 2 with hm_def
    have hsplit : n = (m + 1) + (n - (m + 1)) := by omega
    have hL : ∑ d ∈ Finset.range (m + 1), min d (n - d) = Nat.choose (m + 1) 2 := by
      have hcongr : ∑ d ∈ Finset.range (m + 1), min d (n - d) = ∑ d ∈ Finset.range (m + 1), d := by
        apply Finset.sum_congr rfl
        intro d hd; rw [Finset.mem_range] at hd; exact min_eq_left (by omega)
      rw [hcongr, sum_range_id_eq_choose]
    have hR : ∑ k ∈ Finset.range (n - (m + 1)), min (m + 1 + k) (n - (m + 1 + k)) =
        Nat.choose (n - m) 2 := by
      have hcongr : ∑ k ∈ Finset.range (n - (m + 1)), min (m + 1 + k) (n - (m + 1 + k)) =
          ∑ k ∈ Finset.range (n - (m + 1)), (n - (m + 1) - k) := by
        apply Finset.sum_congr rfl
        intro k hk; rw [Finset.mem_range] at hk
        rw [min_eq_right (by omega)]; omega
      rw [hcongr]
      have h1 : ∑ k ∈ Finset.range (n - m), k =
          ∑ k ∈ Finset.range (n - (m + 1)), (n - (m + 1) - k) := by
        rw [show n - m = (n - (m + 1)) + 1 by omega, Finset.sum_range_succ', add_zero]
        have hrefl := Finset.sum_range_reflect (fun k => k + 1) (n - (m + 1))
        rw [← hrefl]
        apply Finset.sum_congr rfl
        intro k hk; rw [Finset.mem_range] at hk; omega
      rw [← h1, sum_range_id_eq_choose]
    have hsum_split : ∑ d ∈ Finset.range n, min d (n - d) =
        ∑ d ∈ Finset.range (m + 1), min d (n - d) +
        ∑ k ∈ Finset.range (n - (m + 1)), min (m + 1 + k) (n - (m + 1 + k)) := by
      have hs := Finset.sum_range_add (fun d => min d (n - d)) (m + 1) (n - (m + 1))
      rwa [← hsplit] at hs
    rw [hsum_split, hL, hR]
    have h2L := choose_two_real (m + 1)
    have h2R := choose_two_real (n - m)
    have hEqR : (Nat.choose (m + 1) 2 : ℝ) + (Nat.choose (n - m) 2 : ℝ) =
        ((n / 2 : ℕ) : ℝ) * (((n + 1) / 2 : ℕ) : ℝ) := by
      rcases Nat.even_or_odd n with ⟨q, rfl⟩ | ⟨q, rfl⟩
      · have h1 : m = q := by omega
        have h2 : q + q - m = q := by omega
        have h3 : (q + q) / 2 = q := by omega
        have h4 : (q + q + 1) / 2 = q := by omega
        rw [h2] at h2R ⊢
        rw [h1] at h2L ⊢
        rw [h3, h4]
        push_cast at h2L h2R ⊢
        linarith
      · have h1 : m = q := by omega
        have h2 : 2 * q + 1 - m = q + 1 := by omega
        have h3 : (2 * q + 1) / 2 = q := by omega
        have h4 : (2 * q + 1 + 1) / 2 = q + 1 := by omega
        rw [h2] at h2R ⊢
        rw [h1] at h2L ⊢
        rw [h3, h4]
        push_cast at h2L h2R ⊢
        linarith
    exact_mod_cast hEqR
  exact_mod_cast (hreidx.trans hsum_val)

lemma cycleGraph_wienerIndex (n : ℕ) (hn : 3 ≤ n) :
    wienerIndex (cycleGraph n) = (1 / 2 : ℝ) * (n : ℝ) * (cycleTr n : ℝ) := by
  unfold wienerIndex
  simp_rw [cycleGraph_transmission n hn]
  simp [mul_assoc]

/-- **Quadratic Form Lower Bound on `1⊥` (zero extra axioms):**
For any `x : Fin n → ℝ` with `∑ u, x u = 0`,
`xᵀ D^L(C_n) x ≥ Tr(C_n) * (x ⬝ᵥ x)`. -/
theorem cycle_distLaplacian_ge_tr (n : ℕ) (hn : 3 ≤ n) (x : Fin n → ℝ)
    (hsum0 : ∑ u : Fin n, x u = 0) :
    (cycleTr n : ℝ) * dotProduct x x ≤ dotProduct x ((distLaplacian (cycleGraph n)).mulVec x) := by
  have hD_le : dotProduct x ((distMat (cycleGraph n)).mulVec x) ≤ 0 := by
    have h2 : 2 * dotProduct x ((distMat (cycleGraph n)).mulVec x) =
        -2 * ∑ k : Fin n, (∑ u : Fin n, halfArc n k u * x u) ^ 2 := by
      have hLHS : 2 * dotProduct x ((distMat (cycleGraph n)).mulVec x) =
          ∑ u : Fin n, ∑ v : Fin n, x u * x v * (2 * (cyclicDist n u v : ℝ)) := by
        simp only [dotProduct, Matrix.mulVec, distMat, cycleGraph_dist n hn, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro u _
        apply Finset.sum_congr rfl; intro v _; ring
      rw [hLHS]
      simp_rw [← cycle_cut_metric_identity n hn]
      have hexp : ∀ u v : Fin n,
          x u * x v * ∑ k : Fin n, (halfArc n k u - halfArc n k v) ^ 2 =
          ∑ k : Fin n, (x u * x v * (halfArc n k u) ^ 2 + x u * x v * (halfArc n k v) ^ 2 -
            2 * (halfArc n k u * x u) * (halfArc n k v * x v)) := by
        intro u v; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro k _; ring
      simp_rw [hexp]
      have hswap : ∑ u : Fin n, ∑ v : Fin n, ∑ k : Fin n,
            (x u * x v * (halfArc n k u) ^ 2 + x u * x v * (halfArc n k v) ^ 2 -
              2 * (halfArc n k u * x u) * (halfArc n k v * x v)) =
          ∑ k : Fin n, ∑ u : Fin n, ∑ v : Fin n,
            (x u * x v * (halfArc n k u) ^ 2 + x u * x v * (halfArc n k v) ^ 2 -
              2 * (halfArc n k u * x u) * (halfArc n k v * x v)) := by
        conv_lhs =>
          arg 2; ext u; rw [Finset.sum_comm]
        rw [Finset.sum_comm]
      rw [hswap, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro k _
      simp_rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
      have h1 : ∑ u : Fin n, ∑ v : Fin n, x u * x v * (halfArc n k u) ^ 2 = 0 := by
        have : ∀ u : Fin n, ∑ v : Fin n, x u * x v * (halfArc n k u) ^ 2 =
            (x u * (halfArc n k u) ^ 2) * ∑ v : Fin n, x v := by
          intro u; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro v _; ring
        simp_rw [this, hsum0, mul_zero, Finset.sum_const_zero]
      have h2' : ∑ u : Fin n, ∑ v : Fin n, x u * x v * (halfArc n k v) ^ 2 = 0 := by
        rw [Finset.sum_comm]
        have : ∀ v : Fin n, ∑ u : Fin n, x u * x v * (halfArc n k v) ^ 2 =
            (x v * (halfArc n k v) ^ 2) * ∑ u : Fin n, x u := by
          intro v; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro u _; ring
        simp_rw [this, hsum0, mul_zero, Finset.sum_const_zero]
      have h3 : ∑ u : Fin n, ∑ v : Fin n, 2 * (halfArc n k u * x u) * (halfArc n k v * x v) =
          2 * (∑ u : Fin n, halfArc n k u * x u) ^ 2 := by
        rw [sq, Finset.sum_mul, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro u _
        rw [Finset.mul_sum, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro v _; ring
      rw [h1, h2', h3]; ring
    have hsq_nonneg : 0 ≤ ∑ k : Fin n, (∑ u : Fin n, halfArc n k u * x u) ^ 2 :=
      Finset.sum_nonneg (fun k _ => sq_nonneg _)
    linarith
  have hDL : dotProduct x ((distLaplacian (cycleGraph n)).mulVec x) =
      (cycleTr n : ℝ) * dotProduct x x - dotProduct x ((distMat (cycleGraph n)).mulVec x) := by
    unfold distLaplacian
    rw [Matrix.sub_mulVec, dotProduct_sub]
    congr 1
    simp only [dotProduct, Matrix.mulVec_diagonal, cycleGraph_transmission n hn, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro u _; ring
  linarith

/-- **Key Spectral Upper Bound for All Cycles `C_n` (`n ≥ 3`, zero extra axioms):**
For every `1 ≤ r ≤ n - 1`, `U (cycleGraph n) r ≤ (r + 1) * Tr(C_n)`. -/
theorem cycle_topEigSum_le (n : ℕ) (hn : 3 ≤ n) (r : ℕ) (hr : r ≤ n - 1) :
    U (cycleGraph n) r ≤ ((r : ℝ) + 1) * (cycleTr n : ℝ) := by
  set A := distLaplacian (cycleGraph n)
  set hA := distLaplacian_isHermitian (cycleGraph n)
  set Tr : ℝ := (cycleTr n : ℝ)
  have hTr_nonneg : 0 ≤ Tr := Nat.cast_nonneg _
  have hA1 : A.mulVec (fun _ : Fin n => (1 : ℝ)) = 0 := by
    change (Matrix.diagonal (transmission (cycleGraph n)) - distMat (cycleGraph n)).mulVec
      (fun _ : Fin n => (1 : ℝ)) = 0
    rw [Matrix.sub_mulVec]
    ext u
    simp only [Pi.sub_apply, Pi.zero_apply]
    rw [Matrix.mulVec_diagonal]
    simp only [mul_one, Matrix.mulVec, dotProduct, distMat, transmission, sub_self]
  have heig_ge : ∀ i : Fin n,
      Tr * (1 - (∑ u : Fin n, (⇑(hA.eigenvectorBasis i)) u) ^ 2 / (n : ℝ)) ≤
        hA.eigenvalues i := by
    intro i
    let b : Fin n → ℝ := ⇑(hA.eigenvectorBasis i)
    have hnorm : dotProduct b b = 1 := by
      rw [← euclideanSpace_norm_sq_eq_dotProduct, hA.eigenvectorBasis.orthonormal.1, one_pow]
    set s : ℝ := ∑ u : Fin n, b u
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hn_ne : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
    let w : Fin n → ℝ := fun u => b u - s / (n : ℝ)
    have hw_sum0 : ∑ u : Fin n, w u = 0 := by
      simp only [w, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      field_simp [hn_ne]
      ring
    have hw_norm : dotProduct w w = 1 - s ^ 2 / (n : ℝ) := by
      have h1 : dotProduct w w = dotProduct b b - 2 * (s / (n : ℝ)) * s + (n : ℝ) * (s / (n : ℝ)) ^ 2 := by
        simp only [w, dotProduct, s]
        have : ∀ u : Fin n, (b u - (∑ v, b v) / (n : ℝ)) * (b u - (∑ v, b v) / (n : ℝ)) =
            b u * b u - 2 * ((∑ v, b v) / (n : ℝ)) * b u + ((∑ v, b v) / (n : ℝ)) ^ 2 := fun u => by ring
        simp_rw [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
          Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [h1, hnorm]
      field_simp [hn_ne]
      ring
    have hAw : A.mulVec w = A.mulVec b := by
      have hw_eq : w = b - (s / (n : ℝ)) • (fun _ : Fin n => (1 : ℝ)) := by
        ext u; simp [w]
      rw [hw_eq, Matrix.mulVec_sub, Matrix.mulVec_smul, hA1, smul_zero, sub_zero]
    have hquad_w : dotProduct w (A.mulVec w) = hA.eigenvalues i := by
      rw [hAw, hA.mulVec_eigenvectorBasis i]
      have hdot_w : dotProduct w (hA.eigenvalues i • b) =
          hA.eigenvalues i * dotProduct b b - (s / (n : ℝ)) * (hA.eigenvalues i * s) := by
        simp only [w, dotProduct, Pi.smul_apply, smul_eq_mul]
        have : ∀ u : Fin n, (b u - s / (n : ℝ)) * (hA.eigenvalues i * b u) =
            hA.eigenvalues i * (b u * b u) - (s / (n : ℝ)) * (hA.eigenvalues i * b u) := fun u => by ring
        simp_rw [this, Finset.sum_sub_distrib, ← Finset.mul_sum]
        rfl
      have hls0 : hA.eigenvalues i * s = 0 := by
        have hT : Aᵀ = A := by
          have := hA.eq
          simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using this
        have hsym : dotProduct (fun _ : Fin n => (1 : ℝ)) (A.mulVec b) =
            dotProduct (A.mulVec (fun _ : Fin n => (1 : ℝ))) b := by
          simp only [dotProduct, Matrix.mulVec, one_mul, mul_one, Finset.sum_mul]
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro u _
          apply Finset.sum_congr rfl; intro v _
          have hent : A v u = A u v := by
            have := congrFun (congrFun hT u) v
            simpa [Matrix.transpose_apply] using this
          rw [hent, mul_comm]
        rw [hA1, zero_dotProduct] at hsym
        rw [hA.mulVec_eigenvectorBasis i] at hsym
        simpa [dotProduct, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, s] using hsym
      rw [hdot_w, hnorm, hls0]; ring
    have hge := cycle_distLaplacian_ge_tr n hn w hw_sum0
    rw [hw_norm, hquad_w] at hge
    exact hge
  have hparseval : ∑ i : Fin n, (∑ u : Fin n, (⇑(hA.eigenvectorBasis i)) u) ^ 2 / (n : ℝ) = 1 := by
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    let e0 : EuclideanSpace ℝ (Fin n) :=
      (WithLp.equiv 2 (Fin n → ℝ)).symm (fun _ => (Real.sqrt (n : ℝ))⁻¹)
    have hnorm0 : ‖e0‖ ^ 2 = 1 := by
      rw [euclideanSpace_norm_sq_eq_dotProduct]
      change ∑ _u : Fin n, (Real.sqrt (n : ℝ))⁻¹ * (Real.sqrt (n : ℝ))⁻¹ = 1
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        ← mul_inv, Real.mul_self_sqrt (le_of_lt hn_pos)]
      exact mul_inv_cancel₀ (ne_of_gt hn_pos)
    have hp := parseval_real hA.eigenvectorBasis e0
    rw [hnorm0] at hp
    have hterm : ∀ i : Fin n,
        (inner ℝ (hA.eigenvectorBasis i) e0) ^ 2 =
          (∑ u : Fin n, (⇑(hA.eigenvectorBasis i)) u) ^ 2 / (n : ℝ) := by
      intro i
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      change (∑ u : Fin n, (Real.sqrt (n : ℝ))⁻¹ * (⇑(hA.eigenvectorBasis i)) u) ^ 2 = _
      rw [← Finset.mul_sum, mul_pow, inv_pow, Real.sq_sqrt (le_of_lt hn_pos)]
      ring
    rw [← hp]
    apply Finset.sum_congr rfl
    intro i _
    exact (hterm i).symm
  have htrace : ∑ i : Fin n, hA.eigenvalues i = (n : ℝ) * Tr := by
    have h1 := sum_eigenvalues_eq_trace A hA
    have h2 := distLaplacian_trace (cycleGraph n)
    rw [cycleGraph_wienerIndex n hn] at h2
    linarith
  unfold U topEigSum
  apply topSum_le
  intro S hS
  have hScard : S.card = r := by
    rw [hS, Fintype.card_fin, min_eq_left (by omega)]
  have hSc_card : Sᶜ.card = n - r := by
    rw [Finset.card_compl, Fintype.card_fin, hScard]
  have halpha_le : ∑ i ∈ Sᶜ, (∑ u : Fin n, (⇑(hA.eigenvectorBasis i)) u) ^ 2 / (n : ℝ) ≤ 1 := by
    rw [← hparseval]
    apply Finset.sum_le_univ_sum_of_nonneg
    intro i; positivity
  have hSc_ge : ((n - r : ℕ) : ℝ) * Tr - Tr ≤ ∑ i ∈ Sᶜ, hA.eigenvalues i := by
    calc ((n - r : ℕ) : ℝ) * Tr - Tr
        = Tr * (((n - r : ℕ) : ℝ) - 1) := by ring
      _ ≤ Tr * (((n - r : ℕ) : ℝ) -
            ∑ i ∈ Sᶜ, (∑ u : Fin n, (⇑(hA.eigenvectorBasis i)) u) ^ 2 / (n : ℝ)) := by
          exact mul_le_mul_of_nonneg_left (by linarith) hTr_nonneg
      _ = ∑ i ∈ Sᶜ, Tr * (1 - (∑ u : Fin n, (⇑(hA.eigenvectorBasis i)) u) ^ 2 / (n : ℝ)) := by
          rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, hSc_card, nsmul_eq_mul,
              mul_one]
      _ ≤ ∑ i ∈ Sᶜ, hA.eigenvalues i := Finset.sum_le_sum (fun i _ => heig_ge i)
  have hsplit : ∑ i ∈ S, hA.eigenvalues i + ∑ i ∈ Sᶜ, hA.eigenvalues i = (n : ℝ) * Tr := by
    rw [Finset.sum_add_sum_compl, htrace]
  have hcast : ((n - r : ℕ) : ℝ) = (n : ℝ) - (r : ℝ) := by rw [Nat.cast_sub (by omega)]
  rw [hcast] at hSc_ge
  linarith

/-- Three-term AM-GM core lemma for Theorem 4 (rational witness `36/25`, zero cube roots!):
If `6 ≤ M²` and `0 ≤ M`, then `(r + 1) * M² ≤ M³ + (r + 2 choose 3)` for every `r : ℕ`. -/
lemma cycle_amgm_bound (M : ℝ) (hM0 : 0 ≤ M) (hM6 : 6 ≤ M ^ 2) (r : ℕ) :
    ((r : ℝ) + 1) * M ^ 2 ≤ M ^ 3 + (Nat.choose (r + 2) 3 : ℝ) := by
  have hc3 := choose_three_r_add_two r
  have hx_pos : (0 : ℝ) < (r : ℝ) + 1 := by positivity
  generalize hx_eq : (r : ℝ) + 1 = x at hx_pos
  have hamgm : 3 * x * ((36 / 25 : ℝ) * M) ^ 2 ≤ x ^ 3 + 2 * ((36 / 25 : ℝ) * M) ^ 3 := by
    have hnonneg : 0 ≤ (x - (36 / 25 : ℝ) * M) ^ 2 * (x + 2 * ((36 / 25 : ℝ) * M)) := by positivity
    linarith only [hnonneg, show x ^ 3 + 2 * ((36 / 25 : ℝ) * M) ^ 3 - 3 * x * ((36 / 25 : ℝ) * M) ^ 2 =
      (x - (36 / 25 : ℝ) * M) ^ 2 * (x + 2 * ((36 / 25 : ℝ) * M)) by ring]
  have hM3 : 2 * ((36 / 25 : ℝ) * M) ^ 3 ≤ 6 * M ^ 3 := by
    have hM3_nonneg : 0 ≤ M ^ 3 := by positivity
    nlinarith only [hM3_nonneg]
  have hxM2 : 6 * x * M ^ 2 + x ≤ 3 * x * ((36 / 25 : ℝ) * M) ^ 2 := by
    nlinarith only [hx_pos, hM6]
  have hx3 : x ^ 3 - x = (r : ℝ) * ((r : ℝ) + 1) * ((r : ℝ) + 2) := by rw [← hx_eq]; ring
  linarith only [hamgm, hM3, hxM2, hx3, hc3]

/-- **Theorem 4 (All Cycles `C_n` Satisfy ZWC, zero extra axioms):**
For every `n ≥ 3` and every `1 ≤ r ≤ n`, `ZWC (cycleGraph n) r` holds. -/
theorem theorem4_all_cycles_satisfy (n : ℕ) (hn : 3 ≤ n) (r : ℕ) (hr1 : 1 ≤ r) (hrn : r ≤ n) :
    ZWC (cycleGraph n) r := by
  by_cases hreq : r = n
  · rw [hreq]
    unfold ZWC U
    have hcard := topEigSum_card (distLaplacian (cycleGraph n)) (distLaplacian_isHermitian (cycleGraph n))
    rw [Fintype.card_fin] at hcard
    rw [hcard, distLaplacian_trace, cycleGraph_wienerIndex n hn]
    have hc3 := choose_three_r_add_two n
    have htr_le : 4 * cycleTr n ≤ n * n + 2 * n := by
      unfold cycleTr
      rcases Nat.even_or_odd n with ⟨q, rfl⟩ | ⟨q, rfl⟩
      · have h1 : (q + q) / 2 = q := by omega
        have h2 : (q + q + 1) / 2 = q := by omega
        rw [h1, h2]; nlinarith
      · have h1 : (2 * q + 1) / 2 = q := by omega
        have h2 : (2 * q + 1 + 1) / 2 = q + 1 := by omega
        rw [h1, h2]; nlinarith
    have htr_leR : 4 * (cycleTr n : ℝ) ≤ (n : ℝ) * (n : ℝ) + 2 * (n : ℝ) := by exact_mod_cast htr_le
    have hnR : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    nlinarith only [hc3, htr_leR, hnR]
  · have hr_lt : r ≤ n - 1 := by omega
    have hU := cycle_topEigSum_le n hn r hr_lt
    unfold ZWC
    rw [cycleGraph_wienerIndex n hn]
    by_cases hn5 : 5 ≤ n
    · set M : ℝ := Real.sqrt (cycleTr n : ℝ)
      have hM0 : 0 ≤ M := Real.sqrt_nonneg _
      have hMsq : M ^ 2 = (cycleTr n : ℝ) := Real.sq_sqrt (Nat.cast_nonneg _)
      have hTr6 : 6 ≤ cycleTr n := by
        unfold cycleTr
        have h1 : 2 ≤ n / 2 := by omega
        have h2 : 3 ≤ (n + 1) / 2 := by omega
        nlinarith
      have hM6 : 6 ≤ M ^ 2 := by rw [hMsq]; exact_mod_cast hTr6
      have hM3_le_W : M ^ 3 ≤ (1 / 2 : ℝ) * (n : ℝ) * (cycleTr n : ℝ) := by
        have hM_le_half : M ≤ (1 / 2 : ℝ) * (n : ℝ) := by
          have hsq_le : (cycleTr n : ℝ) ≤ ((1 / 2 : ℝ) * (n : ℝ)) ^ 2 := by
            have h4 : 4 * cycleTr n ≤ n * n := by
              unfold cycleTr
              rcases Nat.even_or_odd n with ⟨q, rfl⟩ | ⟨q, rfl⟩
              · have h1 : (q + q) / 2 = q := by omega
                have h2 : (q + q + 1) / 2 = q := by omega
                rw [h1, h2]; nlinarith
              · have h1 : (2 * q + 1) / 2 = q := by omega
                have h2 : (2 * q + 1 + 1) / 2 = q + 1 := by omega
                rw [h1, h2]; nlinarith
            have h4R : 4 * (cycleTr n : ℝ) ≤ (n : ℝ) * (n : ℝ) := by exact_mod_cast h4
            nlinarith only [h4R]
          calc M = Real.sqrt (cycleTr n : ℝ) := rfl
            _ ≤ Real.sqrt (((1 / 2 : ℝ) * (n : ℝ)) ^ 2) := Real.sqrt_le_sqrt hsq_le
            _ = (1 / 2 : ℝ) * (n : ℝ) := Real.sqrt_sq (by positivity)
        calc M ^ 3 = M * M ^ 2 := by ring
          _ ≤ ((1 / 2 : ℝ) * (n : ℝ)) * M ^ 2 :=
              mul_le_mul_of_nonneg_right hM_le_half (sq_nonneg M)
          _ = (1 / 2 : ℝ) * (n : ℝ) * (cycleTr n : ℝ) := by rw [hMsq]
      have hamgm := cycle_amgm_bound M hM0 hM6 r
      rw [hMsq] at hamgm
      linarith only [hU, hM3_le_W, hamgm]
    · interval_cases n
      · have htr : cycleTr 3 = 2 := by decide
        rw [htr] at hU ⊢
        interval_cases r
        · have hc : Nat.choose 3 3 = 1 := by decide
          rw [hc] at *; norm_num at hU ⊢; linarith
        · have hc : Nat.choose 4 3 = 4 := by decide
          rw [hc] at *; norm_num at hU ⊢; linarith
      · have htr : cycleTr 4 = 4 := by decide
        rw [htr] at hU ⊢
        interval_cases r
        · have hc : Nat.choose 3 3 = 1 := by decide
          rw [hc] at *; norm_num at hU ⊢; linarith
        · have hc : Nat.choose 4 3 = 4 := by decide
          rw [hc] at *; norm_num at hU ⊢; linarith
        · have hc : Nat.choose 5 3 = 10 := by decide
          rw [hc] at *; norm_num at hU ⊢; linarith

end DistanceLaplacianBrouwer
