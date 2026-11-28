import Mathlib.LinearAlgebra.Matrix.Spectrum
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic

/-!
# Basic Definitions and Spectral Inequalities for the Distance Laplacian Matrix

This file defines:
1. `topSum f r` — the sum of the `min r |ι|` largest values of `f : ι → ℝ`, defined via
   `Finset.sup'` over `Finset.powersetCard`.
2. `topEigSum A hA r` — the sum of the `min r |V|` largest eigenvalues of a real symmetric
   (`IsHermitian`) matrix `A : Matrix V V ℝ`.
3. **Zero-axiom proofs from Mathlib's spectral theorem** of:
   - `weighted_sum_le_topSum`,
   - `kyFan_variational_orthonormal`,
   - `kyFan_variational_orthogonal`,
   - `schurHorn_le`,
   - `kyFan_add_le`,
   - `topEigSum_card`.
4. Graph distance Laplacian definitions (`distMat`, `transmission`, `wienerIndex`, `distLaplacian`,
   `laplacianMatrix`) and the Zhou–Wang–Chai target inequality `ZWC`.
-/

open scoped BigOperators Matrix RealInnerProductSpace

namespace DistanceLaplacianBrouwer

section TopSum

variable {ι : Type*} [Fintype ι]

/-- Sum of the `min r |ι|` largest values of `f : ι → ℝ`. -/
noncomputable def topSum (f : ι → ℝ) (r : ℕ) : ℝ :=
  let k := min r (Fintype.card ι)
  have hne : (Finset.univ.powersetCard k : Finset (Finset ι)).Nonempty :=
    Finset.powersetCard_nonempty.mpr (by simp [k])
  (Finset.univ.powersetCard k).sup' hne (fun S => ∑ i ∈ S, f i)

lemma le_topSum (f : ι → ℝ) (r : ℕ) {S : Finset ι} (hS : S.card = min r (Fintype.card ι)) :
    ∑ i ∈ S, f i ≤ topSum f r := by
  unfold topSum
  apply Finset.le_sup' (f := fun T : Finset ι => ∑ i ∈ T, f i)
  rw [Finset.mem_powersetCard]
  exact ⟨Finset.subset_univ S, hS⟩

lemma topSum_le (f : ι → ℝ) (r : ℕ) {M : ℝ}
    (h : ∀ S : Finset ι, S.card = min r (Fintype.card ι) → ∑ i ∈ S, f i ≤ M) :
    topSum f r ≤ M := by
  unfold topSum
  apply Finset.sup'_le
  intro S hS
  rw [Finset.mem_powersetCard] at hS
  exact h S hS.2

lemma exists_eq_topSum (f : ι → ℝ) (r : ℕ) :
    ∃ S : Finset ι, S.card = min r (Fintype.card ι) ∧ topSum f r = ∑ i ∈ S, f i := by
  unfold topSum
  set k := min r (Fintype.card ι)
  have hne : (Finset.univ.powersetCard k : Finset (Finset ι)).Nonempty :=
    Finset.powersetCard_nonempty.mpr (by simp [k])
  obtain ⟨S, hS_mem, hS_max⟩ := Finset.exists_mem_eq_sup' hne (fun T : Finset ι => ∑ i ∈ T, f i)
  rw [Finset.mem_powersetCard] at hS_mem
  exact ⟨S, hS_mem.2, hS_max⟩

lemma topSum_zero (f : ι → ℝ) : topSum f 0 = 0 := by
  obtain ⟨S, hcard, heq⟩ := exists_eq_topSum f 0
  simp only [Nat.zero_min] at hcard
  rw [heq, Finset.card_eq_zero.mp hcard, Finset.sum_empty]

lemma topSum_card (f : ι → ℝ) : topSum f (Fintype.card ι) = ∑ i : ι, f i := by
  obtain ⟨S, hcard, heq⟩ := exists_eq_topSum f (Fintype.card ι)
  simp only [min_self] at hcard
  have hS : S = Finset.univ := Finset.eq_univ_of_card S hcard
  rw [heq, hS]

/-- Majorization / Abel summation lemma: if `0 ≤ c i ≤ 1` and `∑ i, c i = r` (with `r ≤ |ι|`),
then `∑ i, c i * f i ≤ topSum f r`. -/
lemma weighted_sum_le_topSum [DecidableEq ι] (f c : ι → ℝ) (r : ℕ) (hr : r ≤ Fintype.card ι)
    (hc0 : ∀ i, 0 ≤ c i) (hc1 : ∀ i, c i ≤ 1) (hsum : ∑ i : ι, c i = r) :
    ∑ i : ι, c i * f i ≤ topSum f r := by
  by_cases hr0 : r = 0
  · subst hr0
    rw [topSum_zero]
    have hc_eq : ∀ i, c i = 0 := by
      intro i
      have hle : c i ≤ ∑ j : ι, c j :=
        Finset.single_le_sum (fun j _ => hc0 j) (Finset.mem_univ i)
      rw [hsum, Nat.cast_zero] at hle
      linarith [hc0 i]
    simp [hc_eq]
  · obtain ⟨T, hT_card, hT_eq⟩ := exists_eq_topSum f r
    rw [min_eq_left hr] at hT_card
    have hT_ne : T.Nonempty := Finset.card_pos.mp (by omega)
    have hdom : ∀ i ∈ T, ∀ j ∉ T, f j ≤ f i := by
      intro i hi j hj
      by_contra hlt
      push_neg at hlt
      let T' := insert j (T.erase i)
      have hj_not : j ∉ T.erase i := fun h => hj (Finset.mem_of_mem_erase h)
      have hcard' : T'.card = min r (Fintype.card ι) := by
        rw [min_eq_left hr, Finset.card_insert_of_notMem hj_not, Finset.card_erase_of_mem hi,
            hT_card]
        omega
      have hle := le_topSum f r hcard'
      rw [hT_eq] at hle
      have hsum' : ∑ k ∈ T', f k = (∑ k ∈ T, f k) - f i + f j := by
        rw [Finset.sum_insert hj_not, Finset.sum_erase_eq_sub hi]
        ring
      linarith
    obtain ⟨m, hmT, hm_min⟩ := Finset.exists_min_image T f hT_ne
    set μ := f m
    have h_in : ∀ i ∈ T, (1 - c i) * μ ≤ (1 - c i) * f i := fun i hi =>
      mul_le_mul_of_nonneg_left (hm_min i hi) (by linarith [hc1 i])
    have h_out : ∀ j ∈ Tᶜ, c j * f j ≤ c j * μ := fun j hj => by
      have hj' : j ∉ T := Finset.mem_compl.mp hj
      exact mul_le_mul_of_nonneg_left (hdom m hmT j hj') (hc0 j)
    have hsplit_c : ∑ i ∈ T, c i + ∑ j ∈ Tᶜ, c j = (r : ℝ) := by
      rw [Finset.sum_add_sum_compl, hsum]
    have hsplit_cf : ∑ i : ι, c i * f i = ∑ i ∈ T, c i * f i + ∑ j ∈ Tᶜ, c j * f j := by
      rw [← Finset.sum_add_sum_compl T]
    have h1 : ∑ i ∈ T, (1 - c i) * μ ≤ ∑ i ∈ T, (1 - c i) * f i :=
      Finset.sum_le_sum h_in
    have h2 : ∑ j ∈ Tᶜ, c j * f j ≤ ∑ j ∈ Tᶜ, c j * μ :=
      Finset.sum_le_sum h_out
    have h1_lhs : ∑ i ∈ T, (1 - c i) * μ = ((r : ℝ) - ∑ i ∈ T, c i) * μ := by
      rw [← Finset.sum_mul, Finset.sum_sub_distrib, Finset.sum_const, hT_card, nsmul_eq_mul,
          mul_one]
    have h1_rhs : ∑ i ∈ T, (1 - c i) * f i = ∑ i ∈ T, f i - ∑ i ∈ T, c i * f i := by
      simp_rw [sub_mul, one_mul]
      rw [Finset.sum_sub_distrib]
    have h2_rhs : ∑ j ∈ Tᶜ, c j * μ = (∑ j ∈ Tᶜ, c j) * μ := by
      rw [← Finset.sum_mul]
    have hmu_eq : ((r : ℝ) - ∑ i ∈ T, c i) * μ = (∑ j ∈ Tᶜ, c j) * μ := by
      rw [← hsplit_c]; ring
    rw [hT_eq, hsplit_cf]
    linarith

end TopSum

section Spectral

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Sum of the `min r |V|` largest eigenvalues of a real symmetric (`IsHermitian`) matrix. -/
noncomputable def topEigSum (A : Matrix V V ℝ) (hA : A.IsHermitian) (r : ℕ) : ℝ :=
  topSum hA.eigenvalues r

/-- Sum of all eigenvalues of a real symmetric matrix equals its trace. -/
lemma sum_eigenvalues_eq_trace (A : Matrix V V ℝ) (hA : A.IsHermitian) :
    ∑ i : V, hA.eigenvalues i = A.trace := by
  have hspec := hA.spectral_theorem
  have htr := congrArg Matrix.trace hspec
  rw [Matrix.trace_mul_cycle] at htr
  have hunit : (star (hA.eigenvectorUnitary : Matrix V V ℝ)) * (hA.eigenvectorUnitary : Matrix V V ℝ) = 1 :=
    (Matrix.mem_unitaryGroup_iff').mp hA.eigenvectorUnitary.2
  rw [hunit, Matrix.one_mul] at htr
  simpa [Matrix.trace_diagonal] using htr.symm

omit [DecidableEq V] in
lemma euclideanSpace_norm_sq_eq_dotProduct (x : EuclideanSpace ℝ V) :
    ‖x‖ ^ 2 = dotProduct (⇑x) (⇑x) := by
  rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct]
  simp

omit [DecidableEq V] in
lemma parseval_real (b : OrthonormalBasis V ℝ (EuclideanSpace ℝ V)) (x : EuclideanSpace ℝ V) :
    ∑ i : V, (inner ℝ (b i) x) ^ 2 = ‖x‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq]
  have hx : x = ∑ i : V, inner ℝ (b i) x • b i := (b.sum_repr' x).symm
  calc
    ∑ i : V, (inner ℝ (b i) x) ^ 2
        = ∑ i : V, inner ℝ (b i) x * inner ℝ x (b i) := by
            congr 1; ext i; rw [real_inner_comm x (b i), sq]
    _ = inner ℝ x (∑ i : V, inner ℝ (b i) x • b i) := by
            rw [inner_sum]; congr 1; ext i; rw [inner_smul_right]
    _ = inner ℝ x x := by rw [← hx]

/-- Quadratic form of a real symmetric matrix expressed in its orthonormal eigenbasis. -/
lemma quadratic_eq_sum_eigenvalues (A : Matrix V V ℝ) (hA : A.IsHermitian)
    (x : EuclideanSpace ℝ V) :
    dotProduct (⇑x) (A.mulVec (⇑x)) =
      ∑ i : V, hA.eigenvalues i * (inner ℝ (hA.eigenvectorBasis i) x) ^ 2 := by
  set b := hA.eigenvectorBasis
  have hx : x = ∑ i : V, inner ℝ (b i) x • b i := (b.sum_repr' x).symm
  have hAx : A.mulVec (⇑x) =
      ⇑(∑ i : V, (hA.eigenvalues i * inner ℝ (b i) x) • b i) := by
    have hcoe_sum : ∀ (f : V → EuclideanSpace ℝ V),
        ⇑(∑ i : V, f i) = ∑ i : V, ⇑(f i) :=
      fun f => map_sum (WithLp.linearEquiv 2 ℝ (V → ℝ)) f Finset.univ
    have hmul_sum : ∀ (f : V → (V → ℝ)), A.mulVec (∑ i : V, f i) = ∑ i : V, A.mulVec (f i) :=
      fun f => map_sum (Matrix.mulVecLin A) f Finset.univ
    conv_lhs => rw [hx]
    rw [hcoe_sum, hmul_sum, hcoe_sum]
    apply Finset.sum_congr rfl
    intro i _
    change A.mulVec (inner ℝ (b i) x • ⇑(b i)) = (hA.eigenvalues i * inner ℝ (b i) x) • ⇑(b i)
    rw [Matrix.mulVec_smul, hA.mulVec_eigenvectorBasis i, smul_smul, mul_comm]
  have hdot : dotProduct (⇑x) (A.mulVec (⇑x)) =
      inner ℝ x (∑ i : V, (hA.eigenvalues i * inner ℝ (b i) x) • b i) := by
    rw [hAx, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial, dotProduct_comm]
  rw [hdot, inner_sum]
  congr 1
  ext i
  rw [inner_smul_right, real_inner_comm x (b i)]
  ring

/-- **Ky Fan Variational Lower Bound (proved directly from Mathlib's spectral theorem):**
For any `r ≤ |V|` orthonormal vectors `u : Fin r → EuclideanSpace ℝ V`,
`∑ j, u_jᵀ A u_j ≤ topEigSum A hA r`. -/
theorem kyFan_variational_orthonormal (A : Matrix V V ℝ) (hA : A.IsHermitian)
    (r : ℕ) (hr : r ≤ Fintype.card V)
    (u : Fin r → EuclideanSpace ℝ V) (hu : Orthonormal ℝ u) :
    ∑ j : Fin r, dotProduct (⇑(u j)) (A.mulVec (⇑(u j))) ≤ topEigSum A hA r := by
  set b := hA.eigenvectorBasis
  have h_quad : ∀ j : Fin r,
      dotProduct (⇑(u j)) (A.mulVec (⇑(u j))) =
        ∑ i : V, hA.eigenvalues i * (inner ℝ (b i) (u j)) ^ 2 :=
    fun j => quadratic_eq_sum_eigenvalues A hA (u j)
  simp_rw [h_quad]
  rw [Finset.sum_comm]
  let c : V → ℝ := fun i => ∑ j : Fin r, (inner ℝ (b i) (u j)) ^ 2
  have h_eq : ∑ i : V, ∑ j : Fin r,
      hA.eigenvalues i * (inner ℝ (b i) (u j)) ^ 2 =
      ∑ i : V, c i * hA.eigenvalues i := by
    congr 1
    ext i
    rw [← Finset.mul_sum, mul_comm]
  rw [h_eq]
  apply weighted_sum_le_topSum hA.eigenvalues c r hr
  · intro i
    exact Finset.sum_nonneg (fun j _ => sq_nonneg _)
  · intro i
    have hbessel := hu.sum_inner_products_le (s := Finset.univ) (b i)
    have hnorm : ‖b i‖ = 1 := b.orthonormal.1 i
    have hsq : ∑ j : Fin r, (inner ℝ (b i) (u j)) ^ 2 = ∑ j : Fin r, ‖inner ℝ (u j) (b i)‖ ^ 2 := by
      congr 1
      ext j
      rw [Real.norm_eq_abs, sq_abs, real_inner_comm]
    dsimp only [c]
    rw [hsq]
    simpa [hnorm] using hbessel
  · calc
      ∑ i : V, c i
          = ∑ j : Fin r, ∑ i : V, (inner ℝ (b i) (u j)) ^ 2 := Finset.sum_comm
      _ = ∑ j : Fin r, ‖u j‖ ^ 2 := by
          congr 1; ext j; exact parseval_real b (u j)
      _ = ∑ _j : Fin r, (1 : ℝ) := by
          congr 1
          ext j
          rw [hu.1 j, one_pow]
      _ = (r : ℝ) := by simp

/-- **Ky Fan Variational Lower Bound for arbitrary pairwise orthogonal nonzero vectors:**
`∑ j, (v_jᵀ A v_j) / (v_jᵀ v_j) ≤ topEigSum A hA r`. -/
theorem kyFan_variational_orthogonal (A : Matrix V V ℝ) (hA : A.IsHermitian)
    (r : ℕ) (hr : r ≤ Fintype.card V)
    (v : Fin r → (V → ℝ))
    (hne : ∀ j, dotProduct (v j) (v j) ≠ 0)
    (horth : ∀ j₁ j₂, j₁ ≠ j₂ → dotProduct (v j₁) (v j₂) = 0) :
    ∑ j : Fin r, dotProduct (v j) (A.mulVec (v j)) / dotProduct (v j) (v j) ≤
      topEigSum A hA r := by
  let x : Fin r → EuclideanSpace ℝ V := fun j => (WithLp.equiv 2 (V → ℝ)).symm (v j)
  have hx_coe : ∀ j, ⇑(x j) = v j := fun _ => rfl
  have hnorm_sq : ∀ j, ‖x j‖ ^ 2 = dotProduct (v j) (v j) := fun j =>
    euclideanSpace_norm_sq_eq_dotProduct (x j)
  have hnorm_pos : ∀ j, 0 < ‖x j‖ := by
    intro j
    have hpos : 0 < ‖x j‖ ^ 2 := lt_of_le_of_ne (sq_nonneg _) (by rw [hnorm_sq]; exact (hne j).symm)
    exact lt_of_le_of_ne (norm_nonneg _) (fun h => by rw [← h] at hpos; simp at hpos)
  let u : Fin r → EuclideanSpace ℝ V := fun j => (‖x j‖⁻¹) • x j
  have hu : Orthonormal ℝ u := by
    refine ⟨?_, ?_⟩
    · intro j
      simp [u, norm_smul, abs_of_pos (inv_pos.mpr (hnorm_pos j)),
        inv_mul_cancel₀ (ne_of_gt (hnorm_pos j))]
    · intro j₁ j₂ hne12
      simp only [u, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
      have hinner : inner ℝ (x j₁) (x j₂) = dotProduct (v j₁) (v j₂) := by
        rw [EuclideanSpace.inner_eq_star_dotProduct]
        simp [hx_coe, dotProduct_comm]
      rw [hinner, horth j₁ j₂ hne12, mul_zero, mul_zero]
  have hle := kyFan_variational_orthonormal A hA r hr u hu
  have hterm : ∀ j : Fin r,
      dotProduct (⇑(u j)) (A.mulVec (⇑(u j))) =
        dotProduct (v j) (A.mulVec (v j)) / dotProduct (v j) (v j) := by
    intro j
    have hu_coe : ⇑(u j) = (‖x j‖⁻¹) • v j := rfl
    rw [hu_coe, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]
    rw [← hnorm_sq j, div_eq_inv_mul]
    have hinv : ‖x j‖⁻¹ * ‖x j‖⁻¹ = (‖x j‖ ^ 2)⁻¹ := by rw [sq, mul_inv]
    rw [← mul_assoc, hinv]
  simpa [hterm] using hle

/-- **Schur–Horn Diagonal Lower Bound (zero extra axioms):**
For any subset `S : Finset V`, `∑ v ∈ S, A v v ≤ topEigSum A hA S.card`. -/
theorem schurHorn_le (A : Matrix V V ℝ) (hA : A.IsHermitian)
    (S : Finset V) :
    ∑ v ∈ S, A v v ≤ topEigSum A hA S.card := by
  have hr : S.card ≤ Fintype.card V := Finset.card_le_univ S
  let e := S.equivFin.symm
  let u : Fin S.card → EuclideanSpace ℝ V := fun j => EuclideanSpace.single (e j).1 (1 : ℝ)
  have hu : Orthonormal ℝ u := by
    refine ⟨?_, ?_⟩
    · intro j
      simp [u]
    · intro j₁ j₂ hne
      have hve : (e j₁).1 ≠ (e j₂).1 := fun h => hne (e.injective (Subtype.ext h))
      simp [u, EuclideanSpace.inner_single_left, hve]
  have hle := kyFan_variational_orthonormal A hA S.card hr u hu
  have hterm : ∀ j : Fin S.card, dotProduct (⇑(u j)) (A.mulVec (⇑(u j))) = A (e j).1 (e j).1 := by
    intro j
    have hu_val : ⇑(u j) = Pi.single (e j).1 (1 : ℝ) := by
      ext w
      simp [u, EuclideanSpace.single_apply, Pi.single_apply]
    rw [hu_val, Matrix.mulVec_single_one, single_dotProduct, one_mul, Matrix.col_apply]
  simp_rw [hterm] at hle
  have hsum_eq : ∑ j : Fin S.card, A (e j).1 (e j).1 = ∑ v ∈ S, A v v := by
    rw [← Finset.sum_attach S (fun v => A v v)]
    exact Equiv.sum_comp e (fun v : {x // x ∈ S} => A v.1 v.1)
  linarith

/-- **Ky Fan Subadditivity Inequality (zero extra axioms):**
For any two real symmetric matrices `A, B` and any `r ≤ |V|`,
`topEigSum (A + B) _ r ≤ topEigSum A _ r + topEigSum B _ r`. -/
theorem kyFan_add_le (A B : Matrix V V ℝ) (hA : A.IsHermitian) (hB : B.IsHermitian)
    (r : ℕ) (hr : r ≤ Fintype.card V) :
    topEigSum (A + B) (hA.add hB) r ≤ topEigSum A hA r + topEigSum B hB r := by
  obtain ⟨T, hT_card, hT_eq⟩ := exists_eq_topSum (hA.add hB).eigenvalues r
  rw [min_eq_left hr] at hT_card
  let e := T.equivFin.symm
  let b := (hA.add hB).eigenvectorBasis
  let u : Fin r → EuclideanSpace ℝ V := fun j => b (e (j.cast hT_card.symm)).1
  have hu : Orthonormal ℝ u := by
    refine ⟨?_, ?_⟩
    · intro j
      exact b.orthonormal.1 _
    · intro j₁ j₂ hne
      apply b.orthonormal.2
      intro heq
      apply hne
      have h1 : (e (j₁.cast hT_card.symm)) = (e (j₂.cast hT_card.symm)) := Subtype.ext heq
      have h2 := e.injective h1
      exact Fin.ext (by simpa using congrArg Fin.val h2)
  have hleA := kyFan_variational_orthonormal A hA r hr u hu
  have hleB := kyFan_variational_orthonormal B hB r hr u hu
  have hsumAB : ∑ j : Fin r, dotProduct (⇑(u j)) ((A + B).mulVec (⇑(u j))) =
      topEigSum (A + B) (hA.add hB) r := by
    have hterm : ∀ j : Fin r,
        dotProduct (⇑(u j)) ((A + B).mulVec (⇑(u j))) =
          (hA.add hB).eigenvalues (e (j.cast hT_card.symm)).1 := by
      intro j
      have hev := (hA.add hB).mulVec_eigenvectorBasis (e (j.cast hT_card.symm)).1
      change dotProduct (⇑(b _)) ((A + B).mulVec (⇑(b _))) = _
      rw [hev, dotProduct_smul, smul_eq_mul]
      have hnorm : dotProduct (⇑(b (e (j.cast hT_card.symm)).1))
          (⇑(b (e (j.cast hT_card.symm)).1)) = 1 := by
        rw [← euclideanSpace_norm_sq_eq_dotProduct, b.orthonormal.1, one_pow]
      rw [hnorm, mul_one]
    simp_rw [hterm]
    unfold topEigSum
    rw [hT_eq, ← Finset.sum_attach T (fun i => (hA.add hB).eigenvalues i)]
    let eqv : Fin r ≃ {x // x ∈ T} := (finCongr hT_card.symm).trans e
    exact Equiv.sum_comp eqv (fun x : {x // x ∈ T} => (hA.add hB).eigenvalues x.1)
  have hadd_quad : ∑ j : Fin r, dotProduct (⇑(u j)) ((A + B).mulVec (⇑(u j))) =
      ∑ j : Fin r, dotProduct (⇑(u j)) (A.mulVec (⇑(u j))) +
      ∑ j : Fin r, dotProduct (⇑(u j)) (B.mulVec (⇑(u j))) := by
    rw [← Finset.sum_add_distrib]
    congr 1
    ext j
    rw [Matrix.add_mulVec, dotProduct_add]
  linarith

/-- Sum of all eigenvalues equals the trace. -/
theorem topEigSum_card (A : Matrix V V ℝ) (hA : A.IsHermitian) :
    topEigSum A hA (Fintype.card V) = A.trace := by
  unfold topEigSum
  rw [topSum_card]
  exact sum_eigenvalues_eq_trace A hA

omit [Fintype V] [DecidableEq V] in
lemma isHermitian_finset_sum {α : Type*} (I : Finset α) (f : α → Matrix V V ℝ)
    (hf : ∀ a ∈ I, (f a).IsHermitian) : (∑ a ∈ I, f a).IsHermitian := by
  classical
  induction I using Finset.induction_on with
  | empty => simp [Matrix.isHermitian_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih (fun b hb => hf b (Finset.mem_insert_of_mem hb)))

end Spectral

section BinomialHelpers

lemma sum_range_id_eq_choose (m : ℕ) :
    ∑ k ∈ Finset.range m, k = Nat.choose m 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, Nat.choose_succ_succ, Nat.choose_one_right, add_comm]

lemma sum_range_choose_two (m : ℕ) :
    ∑ k ∈ Finset.range m, Nat.choose k 2 = Nat.choose m 3 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, Nat.choose_succ_succ, add_comm]

lemma choose_two_real (m : ℕ) :
    2 * (Nat.choose m 2 : ℝ) = (m : ℝ) * ((m : ℝ) - 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.choose_succ_succ, Nat.choose_one_right]
    push_cast
    linarith

lemma choose_three_real (m : ℕ) :
    6 * (Nat.choose (m + 1) 3 : ℝ) = (m : ℝ) ^ 3 - (m : ℝ) := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    rw [Nat.choose_succ_succ]
    have h2 := choose_two_real (m + 1)
    push_cast at h2 ⊢
    linarith

lemma choose_three_r_add_two (r : ℕ) :
    6 * (Nat.choose (r + 2) 3 : ℝ) = (r : ℝ) * ((r : ℝ) + 1) * ((r : ℝ) + 2) := by
  have h := choose_three_real (r + 1)
  push_cast at h ⊢
  linarith

end BinomialHelpers

section GraphMatrices

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Distance matrix `D(G)` of a simple graph `G` (entries `(G.dist u v : ℝ)`). -/
noncomputable def distMat (G : SimpleGraph V) : Matrix V V ℝ :=
  fun u v => (G.dist u v : ℝ)

/-- Transmission of vertex `v` in `G`: `Tr_G(v) = ∑ u, d_G(v, u)`. -/
noncomputable def transmission (G : SimpleGraph V) (v : V) : ℝ :=
  ∑ u : V, (G.dist v u : ℝ)

/-- Wiener index `W(G) = (1/2) ∑ v, Tr_G(v)`. -/
noncomputable def wienerIndex (G : SimpleGraph V) : ℝ :=
  (1 / 2 : ℝ) * ∑ v : V, transmission G v

/-- Distance Laplacian matrix `D^L(G) = diag(Tr_G) - D(G)`. -/
noncomputable def distLaplacian (G : SimpleGraph V) : Matrix V V ℝ :=
  Matrix.diagonal (transmission G) - distMat G

lemma distLaplacian_isHermitian (G : SimpleGraph V) : (distLaplacian G).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  ext u v
  simp only [distLaplacian, Matrix.transpose_apply, Matrix.sub_apply, Matrix.diagonal_apply,
    distMat]
  by_cases huv : u = v
  · subst huv; simp
  · have hvu : v ≠ u := Ne.symm huv
    simp [huv, hvu, SimpleGraph.dist_comm]

lemma distLaplacian_trace (G : SimpleGraph V) :
    (distLaplacian G).trace = 2 * wienerIndex G := by
  simp only [Matrix.trace, Matrix.diag, distLaplacian, Matrix.sub_apply, Matrix.diagonal_apply,
    ↓reduceIte, distMat, SimpleGraph.dist_self, Nat.cast_zero, sub_zero, wienerIndex]
  ring

/-- Ordinary combinatorial Laplacian matrix `L(H) = diag(deg_H) - A(H)`. -/
noncomputable def laplacianMatrix (H : SimpleGraph V) [DecidableRel H.Adj] : Matrix V V ℝ :=
  Matrix.diagonal (fun v => (H.degree v : ℝ)) - H.adjMatrix ℝ

lemma laplacianMatrix_isHermitian (H : SimpleGraph V) [DecidableRel H.Adj] :
    (laplacianMatrix H).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  ext u v
  simp only [laplacianMatrix, Matrix.transpose_apply, Matrix.sub_apply, Matrix.diagonal_apply,
    SimpleGraph.adjMatrix_apply]
  by_cases huv : u = v
  · subst huv; simp
  · have hvu : v ≠ u := Ne.symm huv
    simp [huv, hvu, SimpleGraph.adj_comm]

/-- Partial sum of the `r` largest distance Laplacian eigenvalues `U_r(G)`. -/
noncomputable def U (G : SimpleGraph V) (r : ℕ) : ℝ :=
  topEigSum (distLaplacian G) (distLaplacian_isHermitian G) r

/-- The Zhou–Wang–Chai (2025) target inequality for graph `G` at index `r`. -/
def ZWC (G : SimpleGraph V) (r : ℕ) : Prop :=
  U G r ≤ wienerIndex G + (Nat.choose (r + 2) 3 : ℝ)

/-- Statement of Brouwer's classical Laplacian inequality (Kothari–Tudose, `arXiv:2606.12197`, 2026)
for a simple graph `H` at index `r`. Passed explicitly as a hypothesis in Theorems 2–3. -/
def BrouwerInequality (H : SimpleGraph V) [DecidableRel H.Adj] (r : ℕ) : Prop :=
  topEigSum (laplacianMatrix H) (laplacianMatrix_isHermitian H) r ≤
    (H.edgeFinset.card : ℝ) + (Nat.choose (r + 1) 2 : ℝ)

/-- Vertex-cover bound on Laplacian partial sums (Lemma 2.3 of Huang 2026, direct corollary of
Grone–Merris–Bai, Bai 2011). Passed explicitly as a hypothesis in Theorem 3. -/
def VertexCoverLaplacianBound (H : SimpleGraph V) [DecidableRel H.Adj]
    (X : Finset V) (r : ℕ) : Prop :=
  (∀ u v, H.Adj u v → u ∈ X ∨ v ∈ X) →
  topEigSum (laplacianMatrix H) (laplacianMatrix_isHermitian H) r ≤
    (H.edgeFinset.card : ℝ) + (X.card : ℝ) * (r : ℝ)

end GraphMatrices

end DistanceLaplacianBrouwer
