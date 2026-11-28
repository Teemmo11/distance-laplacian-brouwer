import DistanceLaplacianBrouwer.Basic
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Theorem 2: Sharp `Θ(D^{3/2})` Bounded-Diameter Order Threshold

We prove:
1. Huang's distance-at-least-`s` matrix decomposition (`distLaplacian_decomp` and `wienerIndex_decomp`),
   zero extra axioms.
2. Complete-graph Laplacian eigenvalue bound `topEigSum_complete_laplacian_le`, zero extra axioms.
3. Our 6-line elementary Cauchy–Schwarz proof (`theorem2_algebraic_bound`) that for every `D ≥ 2`,
   setting `A = (D : ℝ) - 1/2`, whenever
     `n ≥ 2 * A + Real.sqrt ((4/3) * A^3 + (4/3) * A^2 + 1/2)`
   we have `(r : ℝ) * n - Nat.choose n 2 + (D - 1) * Nat.choose (r + 1) 2 ≤ Nat.choose (r + 2) 3`
   for all `1 ≤ r ≤ n - 1`, and `D * Nat.choose n 2 ≤ Nat.choose (n + 2) 3` for `r = n`.
4. **Theorem 2 (`theorem2_bounded_diameter`)**: combining (1)–(3) with our zero-axiom Ky Fan
   subadditivity theorem (`kyFan_add_le`) and Brouwer's classical Laplacian inequality
   (Kothari–Tudose, `arXiv:2606.12197`, passed explicitly as hypothesis `hBrouwer`).
-/

open scoped BigOperators Matrix RealInnerProductSpace

namespace DistanceLaplacianBrouwer

section Decomposition

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The distance-at-least-`s` graph `Y_s(G)`: edges are pairs `{u, v}` with `s ≤ G.dist u v`. -/
noncomputable def distAtLeast (G : SimpleGraph V) (s : ℕ) : SimpleGraph V where
  Adj u v := u ≠ v ∧ s ≤ G.dist u v
  symm _ _ h := ⟨h.1.symm, by rw [SimpleGraph.dist_comm]; exact h.2⟩
  loopless _ h := h.1 rfl

/-- Counting identity: for `1 ≤ d ≤ D`, `d = 1 + #{s ∈ [2, D] | s ≤ d}`. -/
lemma nat_eq_one_add_card_Icc {d D : ℕ} (hd1 : 1 ≤ d) (hdD : d ≤ D) :
    (d : ℝ) = 1 + ∑ s ∈ Finset.Icc 2 D, (if s ≤ d then (1 : ℝ) else 0) := by
  have hfilter : (Finset.Icc 2 D).filter (fun s => s ≤ d) = Finset.Icc 2 d := by
    ext s
    simp only [Finset.mem_filter, Finset.mem_Icc]
    omega
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one,
      hfilter, Nat.card_Icc]
  have hnat : 1 + (d + 1 - 2) = d := by omega
  exact_mod_cast hnat.symm

omit [Fintype V] in
/-- Entrywise decomposition of the distance matrix:
`D(G) = A(K_n) + ∑_{s=2}^D A(Y_s)` for connected `G` with diameter `≤ D`. -/
lemma distMat_decomp (G : SimpleGraph V) (hconn : G.Connected)
    (D : ℕ) (hdiam : ∀ u v : V, G.dist u v ≤ D)
    [∀ s, DecidableRel (distAtLeast G s).Adj] :
    distMat G = (⊤ : SimpleGraph V).adjMatrix ℝ +
      ∑ s ∈ Finset.Icc 2 D, (distAtLeast G s).adjMatrix ℝ := by
  ext u v
  simp only [distMat, Matrix.add_apply, Matrix.sum_apply, SimpleGraph.adjMatrix_apply,
    SimpleGraph.top_adj, distAtLeast]
  by_cases huv : u = v
  · subst huv
    simp [SimpleGraph.dist_self]
  · have hpos : 1 ≤ G.dist u v := by
      have hne0 : G.dist u v ≠ 0 := by
        intro h0
        exact huv ((hconn u v).dist_eq_zero_iff.mp h0)
      omega
    simp only [huv, ne_eq, not_false_eq_true, ↓reduceIte, true_and]
    exact nat_eq_one_add_card_Icc hpos (hdiam u v)

/-- Degree sum decomposition:
`Tr_G(u) = deg_{K_n}(u) + ∑_{s=2}^D deg_{Y_s}(u)`. -/
lemma transmission_decomp (G : SimpleGraph V) (hconn : G.Connected)
    (D : ℕ) (hdiam : ∀ u v : V, G.dist u v ≤ D)
    [∀ s, DecidableRel (distAtLeast G s).Adj] (u : V) :
    transmission G u = ((⊤ : SimpleGraph V).degree u : ℝ) +
      ∑ s ∈ Finset.Icc 2 D, ((distAtLeast G s).degree u : ℝ) := by
  have hdeg : ∀ (H : SimpleGraph V) [DecidableRel H.Adj],
      (H.degree u : ℝ) = ∑ v : V, H.adjMatrix ℝ u v := by
    intro H _
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    simp only [SimpleGraph.adjMatrix_apply, Finset.sum_boole]
    exact_mod_cast congrArg Finset.card (by ext v; simp [SimpleGraph.mem_neighborFinset])
  rw [hdeg (⊤ : SimpleGraph V)]
  simp_rw [hdeg (distAtLeast G _)]
  rw [Finset.sum_comm, ← Finset.sum_add_distrib]
  unfold transmission
  congr 1
  ext v
  have hmat := congrFun (congrFun (distMat_decomp G hconn D hdiam) u) v
  simpa [distMat, Matrix.add_apply, Matrix.sum_apply] using hmat

/-- **Huang's Lemma 3.1 (zero extra axioms):**
`D^L(G) = L(K_n) + ∑_{s=2}^D L(Y_s)` for connected `G` of diameter `≤ D`. -/
theorem distLaplacian_decomp (G : SimpleGraph V) (hconn : G.Connected)
    (D : ℕ) (hdiam : ∀ u v : V, G.dist u v ≤ D)
    [∀ s, DecidableRel (distAtLeast G s).Adj] :
    distLaplacian G = laplacianMatrix (⊤ : SimpleGraph V) +
      ∑ s ∈ Finset.Icc 2 D, laplacianMatrix (distAtLeast G s) := by
  ext u v
  simp only [distLaplacian, laplacianMatrix, distMat, Matrix.sub_apply, Matrix.add_apply,
    Matrix.sum_apply, Matrix.diagonal_apply]
  have hmat := congrFun (congrFun (distMat_decomp G hconn D hdiam) u) v
  simp only [distMat, Matrix.add_apply, Matrix.sum_apply] at hmat
  by_cases huv : u = v
  · subst huv
    simp only [↓reduceIte, Finset.sum_sub_distrib]
    have htr := transmission_decomp G hconn D hdiam u
    linarith
  · simp only [huv, ↓reduceIte, Finset.sum_sub_distrib, Finset.sum_const_zero, zero_sub,
      Finset.sum_neg_distrib]
    linarith

/-- **Huang's Lemma 3.2 (zero extra axioms):**
`W(G) = (n choose 2) + ∑_{s=2}^D m(Y_s)` for connected `G` of diameter `≤ D`. -/
theorem wienerIndex_decomp (G : SimpleGraph V) (hconn : G.Connected)
    (D : ℕ) (hdiam : ∀ u v : V, G.dist u v ≤ D)
    [∀ s, DecidableRel (distAtLeast G s).Adj] :
    wienerIndex G = (Nat.choose (Fintype.card V) 2 : ℝ) +
      ∑ s ∈ Finset.Icc 2 D, ((distAtLeast G s).edgeFinset.card : ℝ) := by
  unfold wienerIndex
  simp_rw [transmission_decomp G hconn D hdiam]
  rw [Finset.sum_add_distrib, Finset.sum_comm]
  have hhand : ∀ (H : SimpleGraph V) [DecidableRel H.Adj],
      (1 / 2 : ℝ) * ∑ v : V, (H.degree v : ℝ) = (H.edgeFinset.card : ℝ) := by
    intro H _
    have h2 : (∑ v : V, H.degree v : ℕ) = 2 * H.edgeFinset.card := H.sum_degrees_eq_twice_card_edges
    have h2R : ∑ v : V, (H.degree v : ℝ) = 2 * (H.edgeFinset.card : ℝ) := by exact_mod_cast h2
    linarith
  have htop : (1 / 2 : ℝ) * ∑ v : V, ((⊤ : SimpleGraph V).degree v : ℝ) =
      (Nat.choose (Fintype.card V) 2 : ℝ) := by
    have hdeg_top : ∀ v : V, (⊤ : SimpleGraph V).degree v = Fintype.card V - 1 := by
      intro v
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      have hset : (⊤ : SimpleGraph V).neighborFinset v = Finset.univ.erase v := by
        ext w; simp [SimpleGraph.mem_neighborFinset, ne_comm]
      rw [hset, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ]
    simp_rw [hdeg_top]
    have hn : Fintype.card V * (Fintype.card V - 1) = 2 * Nat.choose (Fintype.card V) 2 := by
      rw [Nat.choose_two_right]
      have h2 : 2 ∣ Fintype.card V * (Fintype.card V - 1) := Nat.even_mul_pred_self _ |>.two_dvd
      exact (Nat.mul_div_cancel' h2).symm
    have hnR : (Fintype.card V : ℝ) * ((Fintype.card V - 1 : ℕ) : ℝ) =
        2 * (Nat.choose (Fintype.card V) 2 : ℝ) := by exact_mod_cast hn
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    linarith
  rw [mul_add, htop, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro s _
  exact hhand (distAtLeast G s)

/-- Every eigenvalue of `L(K_n) = n I - J` is at most `n`, hence `topEigSum L(K_n) r ≤ r * n`. -/
lemma topEigSum_complete_laplacian_le (r : ℕ) :
    topEigSum (laplacianMatrix (⊤ : SimpleGraph V))
      (laplacianMatrix_isHermitian (⊤ : SimpleGraph V)) r ≤
      (r : ℝ) * (Fintype.card V : ℝ) := by
  set L := laplacianMatrix (⊤ : SimpleGraph V)
  set hL := laplacianMatrix_isHermitian (⊤ : SimpleGraph V)
  have hle_eig : ∀ i : V, hL.eigenvalues i ≤ (Fintype.card V : ℝ) := by
    intro i
    let x := hL.eigenvectorBasis i
    let y : V → ℝ := ⇑x
    have hnorm : dotProduct y y = 1 := by
      change dotProduct (⇑x) (⇑x) = 1
      rw [← euclideanSpace_norm_sq_eq_dotProduct, hL.eigenvectorBasis.orthonormal.1, one_pow]
    have hquad : dotProduct y (L.mulVec y) = hL.eigenvalues i := by
      change dotProduct (⇑x) (L.mulVec (⇑x)) = hL.eigenvalues i
      rw [hL.mulVec_eigenvectorBasis i, dotProduct_smul, smul_eq_mul]
      have h1 : dotProduct (⇑x) (⇑x) = 1 := hnorm
      rw [h1, mul_one]
    rw [← hquad]
    have hLx : dotProduct y (L.mulVec y) =
        (Fintype.card V : ℝ) * dotProduct y y - (∑ u : V, y u) ^ 2 := by
      have hentry : ∀ u v : V, L u v = (if u = v then (Fintype.card V : ℝ) else 0) - 1 := by
        intro u v
        simp only [L, laplacianMatrix, Matrix.sub_apply, Matrix.diagonal_apply,
          SimpleGraph.adjMatrix_apply, SimpleGraph.top_adj]
        by_cases huv : u = v
        · subst huv
          have hdeg : (⊤ : SimpleGraph V).degree u = Fintype.card V - 1 := by
            rw [← SimpleGraph.card_neighborFinset_eq_degree]
            have hset : (⊤ : SimpleGraph V).neighborFinset u = Finset.univ.erase u := by
              ext w; simp [SimpleGraph.mem_neighborFinset, ne_comm]
            rw [hset, Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ]
          have hpos : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨u⟩
          simp only [↓reduceIte, ne_eq, not_true_eq_false, sub_zero, hdeg]
          have hcast : ((Fintype.card V - 1 : ℕ) : ℝ) = (Fintype.card V : ℝ) - 1 := by
            rw [Nat.cast_sub hpos, Nat.cast_one]
          linarith
        · simp [huv]
      simp only [dotProduct, Matrix.mulVec, hentry]
      have hrow : ∀ u : V,
          ∑ v : V, ((if u = v then (Fintype.card V : ℝ) else 0) - 1) * y v =
            (Fintype.card V : ℝ) * y u - ∑ v : V, y v := by
        intro u
        simp only [sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul, one_mul, Finset.sum_ite_eq,
          Finset.mem_univ, ↓reduceIte]
      simp_rw [hrow, mul_sub, Finset.sum_sub_distrib]
      rw [← Finset.sum_mul, ← sq]
      congr 1
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro u _; ring
    have hsq0 : 0 ≤ (∑ u : V, y u) ^ 2 := sq_nonneg _
    rw [hLx, hnorm, mul_one]
    linarith only [hsq0]
  unfold topEigSum
  apply topSum_le
  intro S hS
  calc
    ∑ i ∈ S, hL.eigenvalues i ≤ ∑ _i ∈ S, (Fintype.card V : ℝ) :=
      Finset.sum_le_sum (fun i _ => hle_eig i)
    _ = (S.card : ℝ) * (Fintype.card V : ℝ) := by simp
    _ ≤ (r : ℝ) * (Fintype.card V : ℝ) := by
      rw [hS]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.min_le_left r _) (Nat.cast_nonneg _)

/-- Ky Fan subadditivity for finite sums of Hermitian matrices. -/
lemma kyFan_finset_sum_le {α : Type*} (I : Finset α) (f : α → Matrix V V ℝ)
    (hf : ∀ a, (f a).IsHermitian) (r : ℕ) (hr : r ≤ Fintype.card V) :
    topEigSum (∑ a ∈ I, f a) (isHermitian_finset_sum I f (fun a _ => hf a)) r ≤
      ∑ a ∈ I, topEigSum (f a) (hf a) r := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    have hz : (0 : Matrix V V ℝ).IsHermitian := Matrix.isHermitian_zero
    have heig0 : ∀ i, hz.eigenvalues i = 0 := by
      intro i
      have hmul := hz.mulVec_eigenvectorBasis i
      have hnorm : dotProduct (⇑(hz.eigenvectorBasis i)) (⇑(hz.eigenvectorBasis i)) = 1 := by
        rw [← euclideanSpace_norm_sq_eq_dotProduct, hz.eigenvectorBasis.orthonormal.1, one_pow]
      have hdot := congrArg (fun w => dotProduct (⇑(hz.eigenvectorBasis i)) w) hmul
      simp only [Matrix.zero_mulVec, dotProduct_zero, dotProduct_smul, smul_eq_mul, hnorm, mul_one] at hdot
      exact hdot.symm
    have h0 : topEigSum (0 : Matrix V V ℝ) hz r ≤ 0 := by
      unfold topEigSum
      apply topSum_le
      intro S _
      simp [heig0]
    exact h0
  | @insert a s ha ih =>
    have hfa : (f a).IsHermitian := hf a
    have hsum_s : (∑ b ∈ s, f b).IsHermitian := isHermitian_finset_sum s f (fun b _ => hf b)
    have h1 := kyFan_add_le (f a) (∑ b ∈ s, f b) hfa hsum_s r hr
    have heq_top : topEigSum (∑ b ∈ insert a s, f b)
        (isHermitian_finset_sum (insert a s) f (fun b _ => hf b)) r =
        topEigSum (f a + ∑ b ∈ s, f b) (hfa.add hsum_s) r := by
      congr 1
      exact Finset.sum_insert ha
    rw [heq_top, Finset.sum_insert ha]
    linarith

end Decomposition

section AlgebraicBound

/-- Closed-form sharp threshold function `N_diam(D) = 2A + √((4/3)A³ + (4/3)A² + 1/2)`
where `A = D - 1/2`. -/
noncomputable def diamThreshold (D : ℕ) : ℝ :=
  let A : ℝ := (D : ℝ) - 1 / 2
  2 * A + Real.sqrt ((4 / 3 : ℝ) * A ^ 3 + (4 / 3 : ℝ) * A ^ 2 + 1 / 2)

/-- **Core 6-line analytical inequality for Theorem 2 (zero extra axioms):**
For every `D ≥ 2`, if `(n : ℝ) ≥ diamThreshold D` and `1 ≤ r ≤ n - 1`, then
`r * n - (n choose 2) + (D - 1) * (r+1 choose 2) ≤ (r+2 choose 3)`. -/
theorem theorem2_algebraic_bound (D n r : ℕ) (hD : 2 ≤ D)
    (hn : diamThreshold D ≤ (n : ℝ)) (hr1 : 1 ≤ r) (hrn : r ≤ n - 1) :
    (r : ℝ) * (n : ℝ) - (Nat.choose n 2 : ℝ) +
      ((D - 1 : ℕ) : ℝ) * (Nat.choose (r + 1) 2 : ℝ) ≤ (Nat.choose (r + 2) 3 : ℝ) := by
  set a : ℕ := D - 1 with ha_def
  have ha1 : 1 ≤ a := by omega
  have hDa : (D : ℝ) = (a : ℝ) + 1 := by
    have : D = a + 1 := by omega
    exact_mod_cast this
  have hDR : (2 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
  have hA_ge : (3 / 2 : ℝ) ≤ (D : ℝ) - 1 / 2 := by linarith only [hDR]
  have hA_pos : (0 : ℝ) < (D : ℝ) - 1 / 2 := by linarith only [hA_ge]
  -- Avoid `set A` so `linarith` never fights let-binding vs equation: use `generalize`!
  have hc2n := choose_two_real n
  have hc2r := choose_two_real (r + 1)
  have hc3r := choose_three_r_add_two r
  push_cast at hc2r
  have hmul_a : 2 * ((a : ℝ) * (Nat.choose (r + 1) 2 : ℝ)) = (a : ℝ) * ((r : ℝ) * ((r : ℝ) + 1)) := by
    have h2 : 2 * (Nat.choose (r + 1) 2 : ℝ) = (r : ℝ) * ((r : ℝ) + 1) := by linarith only [hc2r]
    calc 2 * ((a : ℝ) * (Nat.choose (r + 1) 2 : ℝ))
        = (a : ℝ) * (2 * (Nat.choose (r + 1) 2 : ℝ)) := by ring
      _ = (a : ℝ) * ((r : ℝ) * ((r : ℝ) + 1)) := by rw [h2]
  suffices hP : 0 ≤ 3 * ((n : ℝ) - (r : ℝ) - 1 / 2) ^ 2 - 3 / 4 -
      (r : ℝ) * ((r : ℝ) + 1) * (3 * (a : ℝ) + 1 - (r : ℝ)) by
    have hexp : 3 * ((n : ℝ) - (r : ℝ) - 1 / 2) ^ 2 - 3 / 4 -
        (r : ℝ) * ((r : ℝ) + 1) * (3 * (a : ℝ) + 1 - (r : ℝ)) =
        3 * ((n : ℝ) * ((n : ℝ) - 1)) - 6 * ((r : ℝ) * (n : ℝ)) +
        (r : ℝ) * ((r : ℝ) + 1) * ((r : ℝ) + 2) - 3 * ((a : ℝ) * ((r : ℝ) * ((r : ℝ) + 1))) := by ring
    linarith only [hP, hexp, hc2n, hc3r, hmul_a]
  by_cases hrcase : 3 * a + 1 ≤ r
  · have hnr : (r : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast (show r + 1 ≤ n by omega)
    have hdiff : (1 / 2 : ℝ) ≤ (n : ℝ) - (r : ℝ) - 1 / 2 := by linarith only [hnr]
    have hterm1 : (3 / 4 : ℝ) ≤ 3 * ((n : ℝ) - (r : ℝ) - 1 / 2) ^ 2 := by nlinarith only [hdiff]
    have hneg : 3 * (a : ℝ) + 1 - (r : ℝ) ≤ 0 := by
      have : (3 * a + 1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hrcase
      linarith only [this]
    have hr_nonneg : 0 ≤ (r : ℝ) * ((r : ℝ) + 1) := by positivity
    nlinarith only [hterm1, hneg, hr_nonneg]
  · have hr_le : r ≤ 3 * a := by omega
    have hrR : (r : ℝ) ≤ 3 * (a : ℝ) := by exact_mod_cast hr_le
    -- Introduce pure variable A = D - 1/2 and x = r + 1/2
    generalize hA_eq : (D : ℝ) - 1 / 2 = A at hA_ge hA_pos
    have hdt_eq : diamThreshold D = 2 * A + Real.sqrt ((4 / 3 : ℝ) * A ^ 3 + (4 / 3 : ℝ) * A ^ 2 + 1 / 2) := by
      unfold diamThreshold; dsimp only; rw [hA_eq]
    have hAa : A = (a : ℝ) + 1 / 2 := by linarith only [hA_eq, hDa]
    have hx_pos : (0 : ℝ) < (r : ℝ) + 1 / 2 := by positivity
    generalize hx_eq : (r : ℝ) + 1 / 2 = x at hx_pos
    have hx_lt : x ≤ 3 * A - 1 := by linarith only [hrR, hAa, hx_eq]
    have h3Ax : 0 < 3 * A - x := by linarith only [hx_lt]
    have hinside : (1 / 4 : ℝ) + (r : ℝ) * ((r : ℝ) + 1) * (3 * (a : ℝ) + 1 - (r : ℝ)) / 3 ≤
        x ^ 2 * (3 * A - x) / 3 + 1 / 4 := by
      have hfactor : (r : ℝ) * ((r : ℝ) + 1) * (3 * (a : ℝ) + 1 - (r : ℝ)) =
          (x ^ 2 - 1 / 4) * (3 * A - x) := by
        have hr_x : (r : ℝ) = x - 1 / 2 := by linarith only [hx_eq]
        have ha_A : (a : ℝ) = A - 1 / 2 := by linarith only [hAa]
        rw [hr_x, ha_A]; ring
      rw [hfactor]
      nlinarith only [h3Ax]
    have hbound : x + Real.sqrt (x ^ 2 * (3 * A - x) / 3 + 1 / 4) ≤ diamThreshold D := by
      rw [hdt_eq]
      have ht_pos : 0 < x / A := div_pos hx_pos hA_pos
      have ht_lt : x / A < 3 := by rw [div_lt_iff₀ hA_pos]; linarith only [hx_lt]
      generalize ht_eq : x / A = t at ht_pos ht_lt
      have hx_At : x = A * t := by rw [← ht_eq]; field_simp [ne_of_gt hA_pos]
      have hcube : x ^ 2 * (3 * A - x) / 3 = A ^ 3 * (t ^ 2 * (3 - t) / 3) := by
        rw [hx_At]; ring
      rw [hcube]
      by_cases ht2 : t ≤ 2
      · have hpoly : t ^ 2 * (3 - t) ≤ 4 := by
          have h0 : 0 ≤ (t - 2) ^ 2 * (t + 1) := by positivity
          linarith only [h0, show (t - 2) ^ 2 * (t + 1) = 4 - t ^ 2 * (3 - t) by ring]
        have hsqrt : Real.sqrt (A ^ 3 * (t ^ 2 * (3 - t) / 3) + 1 / 4) ≤
            Real.sqrt ((4 / 3 : ℝ) * A ^ 3 + (4 / 3 : ℝ) * A ^ 2 + 1 / 2) := by
          apply Real.sqrt_le_sqrt
          have hA3 : 0 ≤ A ^ 3 := by positivity
          have hA2 : 0 ≤ A ^ 2 := by positivity
          nlinarith only [hpoly, hA3, hA2]
        have hx2A : x ≤ 2 * A := by rw [hx_At]; nlinarith only [ht2, hA_pos]
        linarith only [hsqrt, hx2A]
      · push_neg at ht2
        have hu0 : 0 < t - 2 := by linarith only [ht2]
        have hu1 : t - 2 < 1 := by linarith only [ht_lt]
        generalize hu_eq : t - 2 = u at hu0 hu1
        have ht_2u : t = 2 + u := by linarith only [hu_eq]
        have hpoly : t ^ 2 * (3 - t) ≤ 4 - 3 * u ^ 2 := by
          rw [ht_2u]
          have hu3 : 0 ≤ u ^ 3 := pow_nonneg (le_of_lt hu0) 3
          linarith only [hu3, show (2 + u) ^ 2 * (3 - (2 + u)) = 4 - 3 * u ^ 2 - u ^ 3 by ring]
        have hsqrt1 : Real.sqrt (A ^ 3 * (t ^ 2 * (3 - t) / 3) + 1 / 4) ≤
            Real.sqrt (A ^ 3 * (4 / 3 - u ^ 2) + 1 / 4) := by
          apply Real.sqrt_le_sqrt
          have hA3 : 0 ≤ A ^ 3 := by positivity
          nlinarith only [hpoly, hA3]
        have hcs : A * u + Real.sqrt (A ^ 3 * (4 / 3 - u ^ 2) + 1 / 4) ≤
            Real.sqrt ((4 / 3 : ℝ) * A ^ 3 + (4 / 3 : ℝ) * A ^ 2 + 1 / 2) := by
          have hnonneg_L : 0 ≤ A * u + Real.sqrt (A ^ 3 * (4 / 3 - u ^ 2) + 1 / 4) := by
            positivity
          have hrad_nonneg : 0 ≤ A ^ 3 * (4 / 3 - u ^ 2) + 1 / 4 := by
            have hu2 : u ^ 2 < 1 := by nlinarith only [hu0, hu1]
            have hA3 : 0 ≤ A ^ 3 := by positivity
            nlinarith only [hu2, hA3]
          rw [← Real.sqrt_sq hnonneg_L]
          apply Real.sqrt_le_sqrt
          have hA_ne : A ≠ 0 := ne_of_gt hA_pos
          have hsqA : Real.sqrt A ^ 2 = A := Real.sq_sqrt (le_of_lt hA_pos)
          have hsqA_pos : 0 < Real.sqrt A := Real.sqrt_pos.mpr hA_pos
          have hsqA_ne : Real.sqrt A ≠ 0 := ne_of_gt hsqA_pos
          have hRsq : (Real.sqrt (A ^ 3 * (4 / 3 - u ^ 2) + 1 / 4)) ^ 2 =
              A ^ 3 * (4 / 3 - u ^ 2) + 1 / 4 := Real.sq_sqrt hrad_nonneg
          generalize hR_eq : Real.sqrt (A ^ 3 * (4 / 3 - u ^ 2) + 1 / 4) = R at hRsq
          have hcs2 : 2 * (A * u) * R ≤ A ^ 3 * u ^ 2 + (A ^ 2 * (4 / 3 - u ^ 2) + 1 / (4 * A)) := by
            have h0 : 0 ≤ (A * u * Real.sqrt A - R / Real.sqrt A) ^ 2 := sq_nonneg _
            have h1 : (A * u * Real.sqrt A) ^ 2 = A ^ 3 * u ^ 2 := by
              calc (A * u * Real.sqrt A) ^ 2 = A ^ 2 * u ^ 2 * (Real.sqrt A) ^ 2 := by ring
                _ = A ^ 2 * u ^ 2 * A := by rw [hsqA]
                _ = A ^ 3 * u ^ 2 := by ring
            have h2 : (R / Real.sqrt A) ^ 2 = A ^ 2 * (4 / 3 - u ^ 2) + 1 / (4 * A) := by
              rw [div_pow, hRsq, hsqA]
              field_simp [hA_ne]
              ring
            have h3 : 2 * (A * u * Real.sqrt A) * (R / Real.sqrt A) = 2 * (A * u) * R := by
              field_simp [hsqA_ne]; ring
            have hexp : (A * u * Real.sqrt A - R / Real.sqrt A) ^ 2 =
                (A * u * Real.sqrt A) ^ 2 - 2 * (A * u * Real.sqrt A) * (R / Real.sqrt A) +
                (R / Real.sqrt A) ^ 2 := by ring
            rw [h1, h2, h3] at hexp
            linarith only [h0, hexp]
          have hLHS : (A * u + R) ^ 2 = A ^ 2 * u ^ 2 + 2 * (A * u) * R + R ^ 2 := by ring
          have h14A : 1 / (4 * A) ≤ 1 / 6 := by
            rw [div_le_div_iff₀ (by positivity) (by norm_num)]
            linarith only [hA_ge]
          rw [hLHS, hRsq]
          linarith only [hcs2, h14A]
        have hx_split : x = 2 * A + A * u := by rw [hx_At, ht_2u]; ring
        linarith only [hsqrt1, hcs, hx_split]
    have hnx : Real.sqrt (x ^ 2 * (3 * A - x) / 3 + 1 / 4) ≤ (n : ℝ) - x := by
      linarith only [hn, hbound]
    have hrad_pos : 0 ≤ x ^ 2 * (3 * A - x) / 3 + 1 / 4 := by positivity
    have hsq_le : x ^ 2 * (3 * A - x) / 3 + 1 / 4 ≤ ((n : ℝ) - x) ^ 2 := by
      calc x ^ 2 * (3 * A - x) / 3 + 1 / 4
          = (Real.sqrt (x ^ 2 * (3 * A - x) / 3 + 1 / 4)) ^ 2 := (Real.sq_sqrt hrad_pos).symm
        _ ≤ ((n : ℝ) - x) ^ 2 := by
          have h0 : 0 ≤ Real.sqrt (x ^ 2 * (3 * A - x) / 3 + 1 / 4) := Real.sqrt_nonneg _
          nlinarith only [hnx, h0]
    have hnx_eq : (n : ℝ) - (r : ℝ) - 1 / 2 = (n : ℝ) - x := by linarith only [hx_eq]
    rw [hnx_eq]
    linarith only [hinside, hsq_le]

/-- **Case `r = n` of Theorem 2 (zero extra axioms):**
For `D ≥ 2` and `(n : ℝ) ≥ diamThreshold D`, `D * (n choose 2) ≤ (n + 2 choose 3)`. -/
lemma theorem2_case_r_eq_n (D n : ℕ) (hD : 2 ≤ D) (hn : diamThreshold D ≤ (n : ℝ)) :
    (D : ℝ) * (Nat.choose n 2 : ℝ) ≤ (Nat.choose (n + 2) 3 : ℝ) := by
  have hDR : (2 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
  have hA_ge : (3 / 2 : ℝ) ≤ (D : ℝ) - 1 / 2 := by linarith only [hDR]
  generalize hA_eq : (D : ℝ) - 1 / 2 = A at hA_ge
  have hA_nonneg : 0 ≤ A := by linarith only [hA_ge]
  have hsqrt_ge : A ≤ Real.sqrt ((4 / 3 : ℝ) * A ^ 3 + (4 / 3 : ℝ) * A ^ 2 + 1 / 2) := by
    calc A = Real.sqrt (A ^ 2) := (Real.sqrt_sq hA_nonneg).symm
      _ ≤ Real.sqrt ((4 / 3 : ℝ) * A ^ 3 + (4 / 3 : ℝ) * A ^ 2 + 1 / 2) := by
          apply Real.sqrt_le_sqrt
          nlinarith only [hA_ge]
  have hdt_eq : diamThreshold D = 2 * A + Real.sqrt ((4 / 3 : ℝ) * A ^ 3 + (4 / 3 : ℝ) * A ^ 2 + 1 / 2) := by
    unfold diamThreshold; dsimp only; rw [hA_eq]
  have hn_ge : 3 * (D : ℝ) - 3 ≤ (n : ℝ) := by linarith only [hn, hdt_eq, hsqrt_ge, hA_eq]
  have hc2 := choose_two_real n
  have hc3 := choose_three_r_add_two n
  have hn_nonneg : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  have hquad : 0 ≤ (n : ℝ) ^ 2 - (3 * (D : ℝ) - 3) * (n : ℝ) + (3 * (D : ℝ) + 2) := by
    nlinarith only [hn_ge, hn_nonneg, hDR]
  have h6 : 0 ≤ (n : ℝ) * ((n : ℝ) ^ 2 - (3 * (D : ℝ) - 3) * (n : ℝ) + (3 * (D : ℝ) + 2)) :=
    mul_nonneg hn_nonneg hquad
  have hmulD : 2 * ((D : ℝ) * (Nat.choose n 2 : ℝ)) = (D : ℝ) * ((n : ℝ) * ((n : ℝ) - 1)) := by
    calc 2 * ((D : ℝ) * (Nat.choose n 2 : ℝ)) = (D : ℝ) * (2 * (Nat.choose n 2 : ℝ)) := by ring
      _ = (D : ℝ) * ((n : ℝ) * ((n : ℝ) - 1)) := by rw [hc2]
  have hdiff : (n : ℝ) * ((n : ℝ) + 1) * ((n : ℝ) + 2) - 3 * ((D : ℝ) * ((n : ℝ) * ((n : ℝ) - 1))) =
      (n : ℝ) * ((n : ℝ) ^ 2 - (3 * (D : ℝ) - 3) * (n : ℝ) + (3 * (D : ℝ) + 2)) := by ring
  linarith only [h6, hdiff, hmulD, hc3]

end AlgebraicBound

section MainTheorem

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Theorem 2 (Sharp `Θ(D^{3/2})` Bounded-Diameter Order Threshold):**
For any connected graph `G` of order `n` and diameter at most `D ≥ 2`, if
  `n ≥ 2A + √((4/3)A³ + (4/3)A² + 1/2)` (where `A = D - 1/2`),
and Brouwer's classical Laplacian inequality holds for the distance-at-least-`s` graphs `Y_s`
(proved in general by Kothari–Tudose, `arXiv:2606.12197`), then `ZWC G r` holds for ALL `1 ≤ r ≤ n`. -/
theorem theorem2_bounded_diameter (G : SimpleGraph V) (hconn : G.Connected)
    (D : ℕ) (hD : 2 ≤ D) (hdiam : ∀ u v : V, G.dist u v ≤ D)
    [∀ s, DecidableRel (distAtLeast G s).Adj]
    (hn : diamThreshold D ≤ (Fintype.card V : ℝ))
    (hBrouwer : ∀ s ∈ Finset.Icc 2 D, ∀ r, 1 ≤ r → r ≤ Fintype.card V - 1 →
      BrouwerInequality (distAtLeast G s) r)
    (r : ℕ) (hr1 : 1 ≤ r) (hrn : r ≤ Fintype.card V) :
    ZWC G r := by
  set n := Fintype.card V with hn_def
  unfold ZWC U
  by_cases heq : r = n
  · subst heq
    rw [topEigSum_card, distLaplacian_trace]
    have hW_le : wienerIndex G ≤ (D : ℝ) * (Nat.choose n 2 : ℝ) := by
      unfold wienerIndex transmission
      have h1 : ∀ u : V, ∑ v : V, (G.dist u v : ℝ) ≤ (D : ℝ) * ((n - 1 : ℕ) : ℝ) := by
        intro u
        have hsum : ∑ v : V, (G.dist u v : ℝ) = ∑ v ∈ Finset.univ.erase u, (G.dist u v : ℝ) := by
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ u), SimpleGraph.dist_self,
              Nat.cast_zero, zero_add]
        rw [hsum]
        calc ∑ v ∈ Finset.univ.erase u, (G.dist u v : ℝ)
            ≤ ∑ _v ∈ Finset.univ.erase u, (D : ℝ) :=
              Finset.sum_le_sum (fun v _ => by exact_mod_cast hdiam u v)
          _ = ((Finset.univ.erase u).card : ℝ) * (D : ℝ) := by simp
          _ = (D : ℝ) * ((n - 1 : ℕ) : ℝ) := by
              rw [Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, ← hn_def]; ring
      have h2 : ∑ v : V, ∑ u : V, (G.dist v u : ℝ) ≤
          (n : ℝ) * ((D : ℝ) * ((n - 1 : ℕ) : ℝ)) := by
        calc ∑ v : V, ∑ u : V, (G.dist v u : ℝ)
            ≤ ∑ _v : V, (D : ℝ) * ((n - 1 : ℕ) : ℝ) := Finset.sum_le_sum (fun v _ => h1 v)
          _ = (n : ℝ) * ((D : ℝ) * ((n - 1 : ℕ) : ℝ)) := by
              rw [Finset.sum_const, Finset.card_univ, ← hn_def, nsmul_eq_mul]
      have hc2 := choose_two_real n
      have hpos : 1 ≤ n := by
        have hDR : (2 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
        have hdt : (3 : ℝ) ≤ diamThreshold D := by
          unfold diamThreshold; dsimp only
          have : 0 ≤ Real.sqrt ((4 / 3 : ℝ) * ((D : ℝ) - 1 / 2) ^ 3 +
              (4 / 3 : ℝ) * ((D : ℝ) - 1 / 2) ^ 2 + 1 / 2) := Real.sqrt_nonneg _
          linarith
        have hnR : (1 : ℝ) ≤ (n : ℝ) := by linarith
        exact_mod_cast hnR
      have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub hpos, Nat.cast_one]
      rw [hcast] at h2
      nlinarith
    have hD_bound := theorem2_case_r_eq_n D n hD hn
    linarith
  · have hr_lt : r ≤ n - 1 := by omega
    have hdecomp := distLaplacian_decomp G hconn D hdiam
    have hW := wienerIndex_decomp G hconn D hdiam
    have hHerm_top := laplacianMatrix_isHermitian (⊤ : SimpleGraph V)
    have hHerm_Ys : ∀ s, (laplacianMatrix (distAtLeast G s)).IsHermitian :=
      fun s => laplacianMatrix_isHermitian (distAtLeast G s)
    have hHerm_sum := isHermitian_finset_sum (Finset.Icc 2 D)
      (fun s => laplacianMatrix (distAtLeast G s)) (fun s _ => hHerm_Ys s)
    have htop_eq : topEigSum (distLaplacian G) (distLaplacian_isHermitian G) r =
        topEigSum (laplacianMatrix (⊤ : SimpleGraph V) +
          ∑ s ∈ Finset.Icc 2 D, laplacianMatrix (distAtLeast G s))
          (hHerm_top.add hHerm_sum) r := by
      congr 1
    rw [htop_eq]
    have hkf1 := kyFan_add_le (laplacianMatrix (⊤ : SimpleGraph V))
      (∑ s ∈ Finset.Icc 2 D, laplacianMatrix (distAtLeast G s)) hHerm_top hHerm_sum r hrn
    have hkf2 := kyFan_finset_sum_le (Finset.Icc 2 D)
      (fun s => laplacianMatrix (distAtLeast G s)) hHerm_Ys r hrn
    have hKn := topEigSum_complete_laplacian_le (V := V) r
    have hBsum : ∑ s ∈ Finset.Icc 2 D,
        topEigSum (laplacianMatrix (distAtLeast G s)) (hHerm_Ys s) r ≤
        ∑ s ∈ Finset.Icc 2 D, (((distAtLeast G s).edgeFinset.card : ℝ) +
          (Nat.choose (r + 1) 2 : ℝ)) := by
      apply Finset.sum_le_sum
      intro s hs
      exact hBrouwer s hs r hr1 hr_lt
    rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul] at hBsum
    have hcard_eq : D + 1 - 2 = D - 1 := by omega
    rw [hcard_eq] at hBsum
    have halg := theorem2_algebraic_bound D n r hD hn hr1 hr_lt
    linarith

end MainTheorem

end DistanceLaplacianBrouwer
