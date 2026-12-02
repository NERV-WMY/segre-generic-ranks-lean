import OMAReductions.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R3_H2_R1

/-!
Four Segre secant ranks.
-/

-- Credit: @NERV-WMY


/-
Splitting augmented tangent spans.

`Q A B C P M N` uses coordinate sets `A`, `B`, and `C`, with independent
index sets for full tangent points, middle-factor supplements, and last-factor
supplements. It is the coordinate form of the augmented Segre tangent span.
The last-factor splitting lemma adds the points from the other blocks to the
last-factor supplements and preserves the middle supplements in their assigned
blocks. All spans are over the complex numbers.
-/

namespace SegreStructural

private def Spans {A B C P M N : Type*} [Fintype P] [Fintype M] [Fintype N]
    (x : P → A → ℂ) (y : P → B → ℂ) (z : P → C → ℂ)
    (xM : M → A → ℂ) (zM : M → C → ℂ) (xN : N → A → ℂ) (yN : N → B → ℂ) : Prop :=
  ∀ T : A → B → C → ℂ,
    ∃ u : P → A → ℂ, ∃ v : P → B → ℂ, ∃ w : P → C → ℂ,
    ∃ vM : M → B → ℂ, ∃ wN : N → C → ℂ, ∀ i j k,
      T i j k = (∑ p, (u p i * (y p j * z p k) + x p i * (v p j * z p k) +
        x p i * (y p j * w p k))) +
        (∑ m, xM m i * (vM m j * zM m k)) + ∑ n, xN n i * (yN n j * wN n k)

/-- A full tangent span augmented by two independent families of one-factor variations. -/
def Q (A B C P M N : Type*) [Fintype P] [Fintype M] [Fintype N] : Prop :=
  ∃ x : P → A → ℂ, ∃ y : P → B → ℂ, ∃ z : P → C → ℂ,
    ∃ xM : M → A → ℂ, ∃ zM : M → C → ℂ, ∃ xN : N → A → ℂ, ∃ yN : N → B → ℂ,
      Spans x y z xM zM xN yN

private inductive FactorCoordinate (A B C P M N : Type*)
  | fullLeft (p : P) (i : A)
  | fullMiddle (p : P) (j : B)
  | fullLast (p : P) (k : C)
  | middleLeft (m : M) (i : A)
  | middleLast (m : M) (k : C)
  | lastLeft (n : N) (i : A)
  | lastMiddle (n : N) (j : B)

private abbrev Columns (A B C P M N : Type*) :=
  (P × (A ⊕ B ⊕ C)) ⊕ (M × B) ⊕ (N × C)

private def coefficientMatrix {K A B C P M N : Type*} [Semiring K]
    [DecidableEq A] [DecidableEq B] [DecidableEq C]
    (v : FactorCoordinate A B C P M N → K) : Matrix (A × B × C) (Columns A B C P M N) K
  | (i, j, k), .inl (p, .inl i') =>
      if i' = i then v (.fullMiddle p j) * v (.fullLast p k) else 0
  | (i, j, k), .inl (p, .inr (.inl j')) =>
      if j' = j then v (.fullLeft p i) * v (.fullLast p k) else 0
  | (i, j, k), .inl (p, .inr (.inr k')) =>
      if k' = k then v (.fullLeft p i) * v (.fullMiddle p j) else 0
  | (i, j, k), .inr (.inl (m, j')) =>
      if j' = j then v (.middleLeft m i) * v (.middleLast m k) else 0
  | (i, j, k), .inr (.inr (n, k')) =>
      if k' = k then v (.lastLeft n i) * v (.lastMiddle n j) else 0

private theorem coefficientMatrix_map {K L A B C P M N : Type*} [Semiring K] [Semiring L]
    [DecidableEq A] [DecidableEq B] [DecidableEq C] (f : K →+* L)
    (v : FactorCoordinate A B C P M N → K) :
    (coefficientMatrix v).map f = coefficientMatrix (fun t => f (v t)) := by
  funext row col
  rcases row with ⟨i, j, k⟩
  rcases col with ⟨p, d⟩ | rest
  · rcases d with i' | j' | k' <;>
      simp only [Matrix.map_apply, coefficientMatrix] <;> split_ifs <;> simp
  · rcases rest with ⟨m, j'⟩ | ⟨n, k'⟩ <;>
      simp only [Matrix.map_apply, coefficientMatrix] <;> split_ifs <;> simp

private theorem coefficientMatrix_apply {A B C P M N : Type*}
    [Fintype A] [Fintype B] [Fintype C] [Fintype P] [Fintype M] [Fintype N]
    [DecidableEq A] [DecidableEq B] [DecidableEq C]
    (v : FactorCoordinate A B C P M N → ℂ) (q : Columns A B C P M N → ℂ)
    (i : A) (j : B) (k : C) :
    (coefficientMatrix v).mulVec q (i, j, k) =
      (∑ p, (q (.inl (p, .inl i)) * (v (.fullMiddle p j) * v (.fullLast p k)) +
        v (.fullLeft p i) * (q (.inl (p, .inr (.inl j))) * v (.fullLast p k)) +
        v (.fullLeft p i) * (v (.fullMiddle p j) * q (.inl (p, .inr (.inr k)))))) +
      (∑ m, v (.middleLeft m i) * (q (.inr (.inl (m, j))) * v (.middleLast m k))) +
      ∑ n, v (.lastLeft n i) * (v (.lastMiddle n j) * q (.inr (.inr (n, k)))) := by
  classical
  change (∑ d, coefficientMatrix v (i, j, k) d * q d) = _
  simp [Fintype.sum_sum_type, Fintype.sum_prod_type, coefficientMatrix,
    add_assoc, mul_assoc, mul_comm, mul_left_comm]

private theorem surjective_iff_spans {A B C P M N : Type*}
    [Fintype A] [Fintype B] [Fintype C] [Fintype P] [Fintype M] [Fintype N]
    [DecidableEq A] [DecidableEq B] [DecidableEq C] (v : FactorCoordinate A B C P M N → ℂ) :
    Function.Surjective (coefficientMatrix v).mulVec ↔
      Spans (fun p i => v (.fullLeft p i)) (fun p j => v (.fullMiddle p j))
        (fun p k => v (.fullLast p k)) (fun m i => v (.middleLeft m i))
        (fun m k => v (.middleLast m k)) (fun n i => v (.lastLeft n i))
        (fun n j => v (.lastMiddle n j)) := by
  constructor
  · intro onto T
    obtain ⟨q, hq⟩ := onto (fun (i, j, k) => T i j k)
    refine ⟨fun p i => q (.inl (p, .inl i)), fun p j => q (.inl (p, .inr (.inl j))),
      fun p k => q (.inl (p, .inr (.inr k))), fun m j => q (.inr (.inl (m, j))),
      fun n k => q (.inr (.inr (n, k))), ?_⟩
    intro i j k
    exact (congrFun hq (i, j, k)).symm.trans (coefficientMatrix_apply v q i j k)
  · intro cover T
    obtain ⟨u, w, s, wM, sN, rep⟩ := cover (fun i j k => T (i, j, k))
    let q : Columns A B C P M N → ℂ
      | .inl (p, .inl i) => u p i
      | .inl (p, .inr (.inl j)) => w p j
      | .inl (p, .inr (.inr k)) => s p k
      | .inr (.inl (m, j)) => wM m j
      | .inr (.inr (n, k)) => sN n k
    refine ⟨q, ?_⟩
    funext ⟨i, j, k⟩
    rw [coefficientMatrix_apply]
    exact (rep i j k).symm

private def factorValues {A B C P M N : Type*}
    (x : P → A → ℂ) (y : P → B → ℂ) (z : P → C → ℂ)
    (xM : M → A → ℂ) (zM : M → C → ℂ) (xN : N → A → ℂ) (yN : N → B → ℂ) :
    FactorCoordinate A B C P M N → ℂ
  | .fullLeft p i => x p i
  | .fullMiddle p j => y p j
  | .fullLast p k => z p k
  | .middleLeft m i => xM m i
  | .middleLast m k => zM m k
  | .lastLeft n i => xN n i
  | .lastMiddle n j => yN n j

private def readBlock {A B P M N G : Type*} {C : G → Type*}
    (fullBlock : P → G) (middleBlock : M → G) (g : G) :
    FactorCoordinate A B (C g) {p : P // fullBlock p = g} {m : M // middleBlock m = g}
      (N ⊕ {p : P // fullBlock p ≠ g}) → FactorCoordinate A B (Σ h, C h) P M N
  | .fullLeft p i => .fullLeft p.val i
  | .fullMiddle p j => .fullMiddle p.val j
  | .fullLast p k => .fullLast p.val ⟨g, k⟩
  | .middleLeft m i => .middleLeft m.val i
  | .middleLast m k => .middleLast m.val ⟨g, k⟩
  | .lastLeft (.inl n) i => .lastLeft n i
  | .lastLeft (.inr p) i => .fullLeft p.val i
  | .lastMiddle (.inl n) j => .lastMiddle n j
  | .lastMiddle (.inr p) j => .fullMiddle p.val j

set_option maxHeartbeats 1500000 in
/-- Assemble blocks in the last factor, preserving both independent supplement families. -/
theorem split_last {A B P M N G : Type*} {C : G → Type*}
    [Fintype A] [Fintype B] [Fintype P] [Fintype M] [Fintype N] [Fintype G]
    [∀ g, Fintype (C g)] [DecidableEq G]
    (fullBlock : P → G) (middleBlock : M → G)
    (each : ∀ g, Q A B (C g) {p : P // fullBlock p = g} {m : M // middleBlock m = g}
      (N ⊕ {p : P // fullBlock p ≠ g})) :
    Q A B (Σ g, C g) P M N := by
  classical
  let F := FactorCoordinate A B (Σ g, C g) P M N
  let read (g : G) := readBlock (A := A) (B := B) (C := C) (N := N) fullBlock middleBlock g
  let matrix (g : G) := coefficientMatrix (fun t => MvPolynomial.X (R := ℂ) (read g t))
  have evalMatrix (g : G) (v : F → ℂ) :
      (matrix g).map (MvPolynomial.eval v) = coefficientMatrix (fun t => v (read g t)) := by
    simp [matrix, coefficientMatrix_map]
  have locallyOnto (g : G) : ∃ v : F → ℂ,
      Function.Surjective ((matrix g).map (MvPolynomial.eval v)).mulVec := by
    obtain ⟨x, y, z, xM, zM, xN, yN, covers⟩ := each g
    let values : F → ℂ
      | .fullLeft p i => if h : fullBlock p = g then x ⟨p, h⟩ i else xN (.inr ⟨p, h⟩) i
      | .fullMiddle p j => if h : fullBlock p = g then y ⟨p, h⟩ j else yN (.inr ⟨p, h⟩) j
      | .fullLast p ⟨h, k⟩ => if eq : h = g then
          if hp : fullBlock p = g then z ⟨p, hp⟩ (cast (congrArg C eq) k) else 0 else 0
      | .middleLeft m i => if h : middleBlock m = g then xM ⟨m, h⟩ i else 0
      | .middleLast m ⟨h, k⟩ => if eq : h = g then
          if hm : middleBlock m = g then zM ⟨m, hm⟩ (cast (congrArg C eq) k) else 0 else 0
      | .lastLeft n i => xN (.inl n) i
      | .lastMiddle n j => yN (.inl n) j
    have reads : (fun t => values (read g t)) = factorValues x y z xM zM xN yN := by
      funext t
      cases t with
      | fullLeft p i => simp [read, readBlock, values, factorValues, p.property]
      | fullMiddle p j => simp [read, readBlock, values, factorValues, p.property]
      | fullLast p k => simp [read, readBlock, values, factorValues, p.property]
      | middleLeft m i => simp [read, readBlock, values, factorValues, m.property]
      | middleLast m k => simp [read, readBlock, values, factorValues, m.property]
      | lastLeft n i =>
        rcases n with n | p
        · rfl
        · simp [read, readBlock, values, factorValues, p.property]
      | lastMiddle n j =>
        rcases n with n | p
        · rfl
        · simp [read, readBlock, values, factorValues, p.property]
    refine ⟨values, ?_⟩
    rw [evalMatrix, reads]
    exact (surjective_iff_spans _).2 covers
  obtain ⟨shared, good⟩ := CriticalHigher.Blocks.common_surjective matrix locallyOnto
  have common (g : G) := (surjective_iff_spans (fun t => shared (read g t))).1
    (by rw [← evalMatrix]; exact good g)
  let x (p : P) (i : A) := shared (.fullLeft p i)
  let y (p : P) (j : B) := shared (.fullMiddle p j)
  let z (p : P) (k : Σ g, C g) := if fullBlock p = k.1 then shared (.fullLast p k) else 0
  let xM (m : M) (i : A) := shared (.middleLeft m i)
  let zM (m : M) (k : Σ g, C g) := if middleBlock m = k.1 then shared (.middleLast m k) else 0
  let xN (n : N) (i : A) := shared (.lastLeft n i)
  let yN (n : N) (j : B) := shared (.lastMiddle n j)
  refine ⟨x, y, z, xM, zM, xN, yN, ?_⟩
  intro T
  choose U V W VM WN rep using fun g => common g (fun i j k => T i j ⟨g, k⟩)
  let u (p : P) (i : A) := U (fullBlock p) ⟨p, rfl⟩ i
  let v (p : P) (j : B) := V (fullBlock p) ⟨p, rfl⟩ j
  let w (p : P) (k : Σ g, C g) := if h : fullBlock p = k.1 then
      W k.1 ⟨p, h⟩ k.2 else WN k.1 (.inr ⟨p, h⟩) k.2
  let vM (m : M) (j : B) := VM (middleBlock m) ⟨m, rfl⟩ j
  let wN (n : N) (k : Σ g, C g) := WN k.1 (.inl n) k.2
  refine ⟨u, v, w, vM, wN, ?_⟩
  rintro i j ⟨g, k⟩
  have fullSum :
      (∑ p, (u p i * (y p j * z p ⟨g, k⟩) + x p i * (v p j * z p ⟨g, k⟩) +
        x p i * (y p j * w p ⟨g, k⟩))) =
      (∑ p : {p : P // fullBlock p = g},
        (U g p i * (y p.val j * shared (.fullLast p.val ⟨g, k⟩)) +
         x p.val i * (V g p j * shared (.fullLast p.val ⟨g, k⟩)) +
         x p.val i * (y p.val j * W g p k))) +
      (∑ p : {p : P // fullBlock p ≠ g}, x p.val i * (y p.val j * WN g (.inr p) k)) := by
    rw [← (Equiv.sumCompl fun p : P => fullBlock p = g).sum_comp, Fintype.sum_sum_type]
    congr 1
    · apply Finset.sum_congr rfl
      rintro ⟨p, h⟩ _
      subst g
      simp [u, v, w, z]
    · apply Finset.sum_congr rfl
      rintro ⟨p, h⟩ _
      simp [w, z, h]
  have middleSum : (∑ m, xM m i * (vM m j * zM m ⟨g, k⟩)) =
      ∑ m : {m : M // middleBlock m = g},
        xM m.val i * (VM g m j * shared (.middleLast m.val ⟨g, k⟩)) := by
    rw [← (Equiv.sumCompl fun m : M => middleBlock m = g).sum_comp, Fintype.sum_sum_type]
    apply Eq.trans _ (add_zero _)
    congr 1
    · apply Finset.sum_congr rfl
      rintro ⟨m, h⟩ _
      subst g
      simp [vM, zM]
    · apply Finset.sum_eq_zero
      rintro ⟨m, h⟩ _
      simp [zM, h]
  rw [fullSum, middleSum]
  simpa [read, readBlock, x, y, xM, xN, yN, wN, Fintype.sum_sum_type, add_assoc, add_comm,
    add_left_comm] using rep g i j k

/-- Exchanging the middle and last factors exchanges their supplement families. -/
theorem swap_last {A B C P M N : Type*} [Fintype P] [Fintype M] [Fintype N]
    (h : Q A B C P M N) : Q A C B P N M := by
  obtain ⟨x, y, z, xM, zM, xN, yN, covers⟩ := h
  refine ⟨x, z, y, xN, yN, xM, zM, ?_⟩
  intro T
  obtain ⟨u, v, w, vM, wN, rep⟩ := covers (fun i j k => T i k j)
  refine ⟨u, w, v, wN, vM, ?_⟩
  intro i k j
  simpa [add_assoc, add_comm, add_left_comm, mul_assoc, mul_comm, mul_left_comm] using rep i j k

/-- Relabel coordinates and the three kinds of point independently. -/
theorem reindex {A B C P M N A' B' C' P' M' N' : Type*}
    [Fintype P] [Fintype M] [Fintype N] [Fintype P'] [Fintype M'] [Fintype N']
    (a : A' ≃ A) (b : B' ≃ B) (c : C' ≃ C) (p : P' ≃ P) (m : M' ≃ M) (n : N' ≃ N)
    (h : Q A B C P M N) : Q A' B' C' P' M' N' := by
  obtain ⟨x, y, z, xM, zM, xN, yN, covers⟩ := h
  refine ⟨fun t i => x (p t) (a i), fun t j => y (p t) (b j), fun t k => z (p t) (c k),
    fun t i => xM (m t) (a i), fun t k => zM (m t) (c k),
    fun t i => xN (n t) (a i), fun t j => yN (n t) (b j), ?_⟩
  intro T
  obtain ⟨u, v, w, vM, wN, rep⟩ := covers (fun i j k => T (a.symm i) (b.symm j) (c.symm k))
  refine ⟨fun t i => u (p t) (a i), fun t j => v (p t) (b j), fun t k => w (p t) (c k),
    fun t j => vM (m t) (b j), fun t k => wN (n t) (c k), ?_⟩
  intro i j k
  have entry := rep (a i) (b j) (c k)
  rw [← p.sum_comp, ← m.sum_comp, ← n.sum_comp] at entry
  simpa only [Equiv.symm_apply_apply] using entry

private def finFiber {G : Type*} (size : G → ℕ) (g : G) :
    Fin (size g) ≃ {p : (Σ h, Fin (size h)) // p.1 = g} where
  toFun p := ⟨⟨g, p⟩, rfl⟩
  invFun p := Fin.cast (congrArg size p.property) p.val.2
  left_inv _ := rfl
  right_inv := by
    rintro ⟨⟨h, p⟩, eq⟩
    change h = g at eq
    subst h
    rfl

/-- The last-factor split with explicit widths and finite supplement counts. -/
theorem split_last_fin (a b g n : ℕ) (width full middle : Fin g → ℕ)
    (each : ∀ i, Q (Fin a) (Fin b) (Fin (width i)) (Fin (full i)) (Fin (middle i))
      (Fin (n + ((∑ j, full j) - full i)))) :
    Q (Fin a) (Fin b) (Fin (∑ i, width i)) (Fin (∑ i, full i)) (Fin (∑ i, middle i)) (Fin n) := by
  classical
  let P := Σ i, Fin (full i)
  let M := Σ i, Fin (middle i)
  let N := Fin n
  have child (i : Fin g) : Q (Fin a) (Fin b) (Fin (width i))
      {p : P // p.1 = i} {m : M // m.1 = i} (N ⊕ {p : P // p.1 ≠ i}) := by
    have cardHere : Fintype.card {p : P // p.1 = i} = full i := by
      rw [← Fintype.card_congr (finFiber full i), Fintype.card_fin]
    have cardLast : Fintype.card (N ⊕ {p : P // p.1 ≠ i}) = n + ((∑ j, full j) - full i) := by
      simp [N, Fintype.card_subtype_compl (fun p : P => p.1 = i), cardHere, P]
    exact reindex (Equiv.refl _) (Equiv.refl _) (Equiv.refl _)
      (finFiber full i).symm (finFiber middle i).symm (Fintype.equivFinOfCardEq cardLast) (each i)
  have result := split_last (C := fun i => Fin (width i)) (P := P) (M := M) (N := N)
    Sigma.fst Sigma.fst child
  exact reindex (Equiv.refl _) (Equiv.refl _)
    (Fintype.equivFinOfCardEq (by simp)).symm
    (Fintype.equivFinOfCardEq (by simp [P])).symm
    (Fintype.equivFinOfCardEq (by simp [M])).symm (Equiv.refl _) result

end SegreStructural



/-
Rational witnesses for the structural leaves.

The square witness uses three-coordinate moment vectors at adjacent integer
nodes. For each fixed column, the arm equations and the adjacent-pair samples
propagate two roots from the diagonal to every row. The last middle-factor
sample then forces the quadratic coefficient on the diagonal to vanish.
-/

namespace SegreStructural

private def leafEval (v : Fin 3 → ℂ) (s : ℂ) : ℂ := v 0 + s * v 1 + s ^ 2 * v 2

private theorem leafEval_zero (s : ℂ) : leafEval 0 s = 0 := by simp [leafEval]

private theorem leafEval_factor {v : Fin 3 → ℂ} {a : ℂ}
    (first : leafEval v a = 0) (second : leafEval v (a + 1) = 0) (s : ℂ) :
    leafEval v s = (s - a) * (s - (a + 1)) * v 2 := by
  unfold leafEval at *
  linear_combination (a + 1 - s) * first + (s - a) * second

private theorem leafZero_of_roots_of_last_zero {v : Fin 3 → ℂ} {a : ℂ}
    (first : leafEval v a = 0) (second : leafEval v (a + 1) = 0) (last : v 2 = 0) : v = 0 := by
  have allZero (s : ℂ) : leafEval v s = 0 := by rw [leafEval_factor first second, last, mul_zero]
  have h0 : v 0 = 0 := by simpa [leafEval] using allZero 0
  have h1 : v 1 = 0 := by simpa [leafEval, h0, last] using allZero 1
  funext i
  fin_cases i
  · exact h0
  · exact h1
  · exact last

private theorem leafZero_of_roots_of_other_pair {v : Fin 3 → ℂ} {a b : ℂ} (different : a ≠ b)
    (first : leafEval v a = 0) (second : leafEval v (a + 1) = 0)
    (pair : leafEval v b + leafEval v (b + 1) = 0) : v = 0 := by
  have relation : (2 * (b - a) ^ 2) * v 2 = 0 := calc
    _ = leafEval v b + leafEval v (b + 1) := by
      rw [leafEval_factor first second b, leafEval_factor first second (b + 1)]
      ring
    _ = 0 := pair
  have scale : (2 : ℂ) * (b - a) ^ 2 ≠ 0 :=
    mul_ne_zero (by norm_num) (pow_ne_zero _ (sub_ne_zero.mpr different.symm))
  exact leafZero_of_roots_of_last_zero first second ((mul_eq_zero.mp relation).resolve_left scale)

private def leafNode {b : ℕ} (i : Fin b) : ℂ := i.val

private theorem leafNode_injective (b : ℕ) : Function.Injective (leafNode (b := b)) :=
  fun _ _ eq => Fin.ext (Nat.cast_injective eq)

private def leafEdgeLeft {b : ℕ} (j : Fin (b - 1)) : Fin b :=
  ⟨j.val, by have := j.isLt; omega⟩

private def leafEdgeRight {b : ℕ} (j : Fin (b - 1)) : Fin b :=
  ⟨j.val + 1, by have := j.isLt; omega⟩

private theorem leafEdgeNode {b : ℕ} (j : Fin (b - 1)) :
    leafNode (leafEdgeRight j) = leafNode (leafEdgeLeft j) + 1 := by
  change ((j.val + 1 : ℕ) : ℂ) = (j.val : ℂ) + 1
  simp

private theorem square_normal_zero {b : ℕ} (H : Fin b → Fin b → Fin 3 → ℂ)
    (weight : Fin b → ℂ) (weight_ne : ∀ j, weight j ≠ 0)
    (rows : ∀ j k, leafEval (H j k) (leafNode j) +
      weight j * leafEval (H j k) (leafNode j + 1) = 0)
    (cols : ∀ j k, leafEval (H j k) (leafNode k) + leafEval (H j k) (leafNode k + 1) = 0)
    (edges : ∀ (j : Fin (b - 1)) k,
      leafEval (H (leafEdgeLeft j) k) (leafNode (leafEdgeRight j)) +
        leafEval (H (leafEdgeRight j) k) (leafNode (leafEdgeRight j)) = 0)
    (diag : ∀ k, leafEval (H k k) (leafNode k) = 0 ∧ leafEval (H k k) (leafNode k + 1) = 0)
    (lastSum : ∀ j, ∑ k, H j k 2 = 0) : ∀ j k, H j k = 0 := by
  have before (k j : Fin b) (lt : j.val < k.val) : H j k = 0 := by
    generalize hd : k.val - j.val = distance
    induction distance generalizing j with
    | zero => omega
    | succ distance ih =>
      let edge : Fin (b - 1) := ⟨j.val, by have := k.isLt; omega⟩
      have left : leafEdgeLeft edge = j := Fin.ext rfl
      have rightVal : (leafEdgeRight edge).val = j.val + 1 := rfl
      have nextZero : leafEval (H (leafEdgeRight edge) k) (leafNode (leafEdgeRight edge)) = 0 := by
        by_cases eq : leafEdgeRight edge = k
        · rw [eq]
          exact (diag k).1
        · have different : (leafEdgeRight edge).val ≠ k.val := fun h => eq (Fin.ext h)
          rw [ih (leafEdgeRight edge) (by omega) (by omega), leafEval_zero]
      have edgeEq := edges edge k
      rw [nextZero, add_zero, leafEdgeNode edge, left] at edgeEq
      have first : leafEval (H j k) (leafNode j) = 0 := by simpa [edgeEq] using rows j k
      have different : leafNode j ≠ leafNode k := fun eq =>
        Nat.ne_of_lt lt (congrArg Fin.val (leafNode_injective b eq))
      exact leafZero_of_roots_of_other_pair different first edgeEq (cols j k)
  have after (k j : Fin b) (lt : k.val < j.val) : H j k = 0 := by
    generalize hd : j.val - k.val = distance
    induction distance generalizing j with
    | zero => omega
    | succ distance ih =>
      let edge : Fin (b - 1) := ⟨j.val - 1, by have := j.isLt; omega⟩
      have right : leafEdgeRight edge = j := by
        apply Fin.ext
        change j.val - 1 + 1 = j.val
        omega
      have leftVal : (leafEdgeLeft edge).val = j.val - 1 := rfl
      have prevZero : leafEval (H (leafEdgeLeft edge) k) (leafNode (leafEdgeRight edge)) = 0 := by
        by_cases eq : leafEdgeLeft edge = k
        · rw [leafEdgeNode edge, eq]
          exact (diag k).2
        · have different : (leafEdgeLeft edge).val ≠ k.val := fun h => eq (Fin.ext h)
          rw [ih (leafEdgeLeft edge) (by omega) (by omega), leafEval_zero]
      have edgeEq := edges edge k
      rw [prevZero, zero_add, right] at edgeEq
      have rowEq := rows j k
      rw [edgeEq, zero_add] at rowEq
      have second := (mul_eq_zero.mp rowEq).resolve_left (weight_ne j)
      have different : leafNode j ≠ leafNode k := fun eq =>
        Nat.ne_of_gt lt (congrArg Fin.val (leafNode_injective b eq))
      exact leafZero_of_roots_of_other_pair different edgeEq second (cols j k)
  have offDiag (j k : Fin b) (different : j ≠ k) : H j k = 0 := by
    have valNe : j.val ≠ k.val := fun eq => different (Fin.ext eq)
    rcases lt_or_gt_of_ne valNe with lt | gt
    · exact before k j lt
    · exact after k j gt
  intro j k
  by_cases eq : j = k
  · subst k
    have last : H j j 2 = 0 := by
      calc
        _ = ∑ k, H j k 2 := by
          symm
          apply Finset.sum_eq_single j
          · intro k _ ne
            exact congrFun (offDiag j k ne.symm) 2
          · simp
        _ = 0 := lastSum j
    exact leafZero_of_roots_of_last_zero (diag j).1 (diag j).2 last
  · exact offDiag j k eq

private def leafBasis {n : ℕ} (a i : Fin n) : ℂ := if i = a then 1 else 0

private theorem leafBasis_sum {n : ℕ} (a : Fin n) (f : Fin n → ℂ) :
    (∑ i, leafBasis a i * f i) = f a := by
  simp only [leafBasis, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]

private def leafMoment (s : ℂ) : Fin 3 → ℂ := ![1, s, s ^ 2]

private theorem leafMoment_sum (s : ℂ) (v : Fin 3 → ℂ) :
    (∑ i, leafMoment s i * v i) = leafEval v s := by
  simp [leafMoment, leafEval, Fin.sum_univ_three]

private def leafWeighted (s weight : ℂ) (i : Fin 3) : ℂ :=
  leafMoment s i + weight * leafMoment (s + 1) i

private theorem leafWeighted_sum (s weight : ℂ) (v : Fin 3 → ℂ) :
    (∑ i, leafWeighted s weight i * v i) = leafEval v s + weight * leafEval v (s + 1) := by
  simp only [leafWeighted, add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum,
    leafMoment_sum]

private theorem leaf_span_of_annihilator {I J K P M N : Type*}
    [Fintype I] [Fintype J] [Fintype K] [Fintype P] [Fintype M] [Fintype N]
    (x : P → I → ℂ) (y : P → J → ℂ) (z : P → K → ℂ)
    (xM : M → I → ℂ) (zM : M → K → ℂ) (xN : N → I → ℂ) (yN : N → J → ℂ)
    (detect : ∀ H : I → J → K → ℂ,
      (∀ t i, ∑ j, ∑ k, (y t j * z t k) * H i j k = 0) →
      (∀ t j, ∑ i, ∑ k, (x t i * z t k) * H i j k = 0) →
      (∀ t k, ∑ i, ∑ j, (x t i * y t j) * H i j k = 0) →
      (∀ q j, ∑ i, ∑ k, (xM q i * zM q k) * H i j k = 0) →
      (∀ q k, ∑ i, ∑ j, (xN q i * yN q j) * H i j k = 0) → H = 0) :
    ∀ T : I → J → K → ℂ,
      ∃ u : P → I → ℂ, ∃ v : P → J → ℂ, ∃ w : P → K → ℂ,
      ∃ vM : M → J → ℂ, ∃ wN : N → K → ℂ, ∀ i j k,
        T i j k = (∑ t, (u t i * (y t j * z t k) + x t i * (v t j * z t k) +
          x t i * (y t j * w t k))) + (∑ m, xM m i * (vM m j * zM m k)) +
          ∑ n, xN n i * (yN n j * wN n k) := by
  let X : P ⊕ M → I → ℂ := Sum.elim x xM
  let Y : P ⊕ M → J → ℂ := Sum.elim y 0
  let Z : P ⊕ M → K → ℂ := Sum.elim z zM
  have cover := HigherPencil.augmented_span_of_annihilator X Y Z xN yN
    (fun H first middle third outer => detect H
      (fun p i => first (.inl p) i) (fun p j => middle (.inl p) j)
      (fun p k => third (.inl p) k) (fun m j => middle (.inr m) j) outer)
  intro T
  obtain ⟨u, v, w, wN, hit⟩ := cover T
  refine ⟨fun p => u (.inl p), fun p => v (.inl p), fun p => w (.inl p),
    fun m => v (.inr m), wN, ?_⟩
  intro i j k
  have value := hit i j k
  rw [Fintype.sum_sum_type] at value
  simpa [X, Y, Z] using value

/-- A square structural leaf with `t` full points and the indicated middle-
and last-factor supplements. The factors have integer coordinates. -/
theorem square_leaf_witness {b t : ℕ} (ht : t ≤ b) :
    ∃ x : Fin t → Fin 3 → ℂ, ∃ y : Fin t → Fin b → ℂ, ∃ z : Fin t → Fin b → ℂ,
    ∃ xM : Fin (b + 1 - t) → Fin 3 → ℂ, ∃ zM : Fin (b + 1 - t) → Fin b → ℂ,
    ∃ xN : Fin (2 * b - 1 - t) → Fin 3 → ℂ, ∃ yN : Fin (2 * b - 1 - t) → Fin b → ℂ,
      ∀ T : Fin 3 → Fin b → Fin b → ℂ,
        ∃ u : Fin t → Fin 3 → ℂ, ∃ v : Fin t → Fin b → ℂ, ∃ w : Fin t → Fin b → ℂ,
        ∃ vM : Fin (b + 1 - t) → Fin b → ℂ, ∃ wN : Fin (2 * b - 1 - t) → Fin b → ℂ,
        ∀ i j k, T i j k =
          (∑ p, (u p i * (y p j * z p k) + x p i * (v p j * z p k) + x p i * (y p j * w p k))) +
          (∑ m, xM m i * (vM m j * zM m k)) + ∑ n, xN n i * (yN n j * wN n k) := by
  let labels : Fin t ⊕ Fin (b - t) ≃ Fin b := finSumFinEquiv.trans (finCongr (by omega))
  let middle : Fin (b - t) ⊕ Fin 1 ≃ Fin (b + 1 - t) :=
    finSumFinEquiv.trans (finCongr (by omega))
  let last : Fin (b - t) ⊕ Fin (b - 1) ≃ Fin (2 * b - 1 - t) :=
    finSumFinEquiv.trans (finCongr (by omega))
  let x (p : Fin t) := leafWeighted (leafNode (labels (.inl p))) 1
  let y (p : Fin t) := leafBasis (labels (.inl p))
  let z (p : Fin t) := leafBasis (labels (.inl p))
  let xM (m : Fin (b + 1 - t)) := (middle.symm m).elim
    (fun q => leafWeighted (leafNode (labels (.inr q))) 1) (fun _ => leafBasis (2 : Fin 3))
  let zM (m : Fin (b + 1 - t)) := (middle.symm m).elim
    (fun q => leafBasis (labels (.inr q))) (fun _ => 1)
  let xN (n : Fin (2 * b - 1 - t)) := (last.symm n).elim
    (fun q => leafWeighted (leafNode (labels (.inr q))) 2)
    (fun j => leafMoment (leafNode (leafEdgeRight j)))
  let yN (n : Fin (2 * b - 1 - t)) := (last.symm n).elim
    (fun q => leafBasis (labels (.inr q)))
    (fun j => leafBasis (leafEdgeLeft j) + leafBasis (leafEdgeRight j))
  refine ⟨x, y, z, xM, zM, xN, yN, leaf_span_of_annihilator x y z xM zM xN yN ?_⟩
  intro H firstVar middleVar lastVar middleOnly lastOnly
  let normal (j k : Fin b) (i : Fin 3) := H i j k
  let weight (j : Fin b) : ℂ := (labels.symm j).elim (fun _ => 1) (fun _ => 2)
  have weight_ne (j : Fin b) : weight j ≠ 0 := by
    unfold weight
    cases labels.symm j <;> simp
  have cols (j k : Fin b) : leafEval (normal j k) (leafNode k) +
      leafEval (normal j k) (leafNode k + 1) = 0 := by
    rcases hk : labels.symm k with p | q
    · have point : labels (.inl p) = k := by rw [← hk, Equiv.apply_symm_apply]
      have h := middleVar p j
      simp only [x, z, point, mul_assoc, ← Finset.mul_sum, leafBasis_sum] at h
      simpa only [normal, leafWeighted_sum, one_mul] using h
    · have point : labels (.inr q) = k := by rw [← hk, Equiv.apply_symm_apply]
      have h := middleOnly (middle (.inl q)) j
      simp only [xM, zM, Equiv.symm_apply_apply, Sum.elim_inl, point, mul_assoc,
        ← Finset.mul_sum, leafBasis_sum] at h
      simpa only [normal, leafWeighted_sum, one_mul] using h
  have rows (j k : Fin b) : leafEval (normal j k) (leafNode j) +
      weight j * leafEval (normal j k) (leafNode j + 1) = 0 := by
    rcases hj : labels.symm j with p | q
    · have point : labels (.inl p) = j := by rw [← hj, Equiv.apply_symm_apply]
      have h := lastVar p k
      simp only [x, y, point, mul_assoc, ← Finset.mul_sum, leafBasis_sum] at h
      simpa only [normal, leafWeighted_sum, weight, hj, Sum.elim_inl] using h
    · have point : labels (.inr q) = j := by rw [← hj, Equiv.apply_symm_apply]
      have h := lastOnly (last (.inl q)) k
      simp only [xN, yN, Equiv.symm_apply_apply, Sum.elim_inl, point, mul_assoc,
        ← Finset.mul_sum, leafBasis_sum] at h
      simpa only [normal, leafWeighted_sum, weight, hj, Sum.elim_inr] using h
  have edges (j : Fin (b - 1)) (k : Fin b) :
      leafEval (normal (leafEdgeLeft j) k) (leafNode (leafEdgeRight j)) +
        leafEval (normal (leafEdgeRight j) k) (leafNode (leafEdgeRight j)) = 0 := by
    have h := lastOnly (last (.inr j)) k
    simp only [xN, yN, Equiv.symm_apply_apply, Sum.elim_inr, Pi.add_apply, mul_assoc,
      ← Finset.mul_sum, add_mul, Finset.sum_add_distrib, leafBasis_sum] at h
    -- Distribute after removing the two coordinate indicators.
    simpa only [normal, mul_add, Finset.sum_add_distrib, leafMoment_sum] using h
  have diag (k : Fin b) : leafEval (normal k k) (leafNode k) = 0 ∧
      leafEval (normal k k) (leafNode k + 1) = 0 := by
    rcases hk : labels.symm k with p | q
    · have point : labels (.inl p) = k := by rw [← hk, Equiv.apply_symm_apply]
      have normalZero : normal k k = 0 := by
        funext i
        change H i k k = 0
        simpa only [y, z, point, mul_assoc, ← Finset.mul_sum, leafBasis_sum]
          using firstVar p i
      constructor <;> rw [normalZero, leafEval_zero]
    · have weightTwo : weight k = 2 := by simp only [weight, hk, Sum.elim_inr]
      have double := rows k k
      rw [weightTwo] at double
      exact ⟨by linear_combination 2 * cols k k - double, by linear_combination double - cols k k⟩
  have lastSum (j : Fin b) : ∑ k, normal j k 2 = 0 := by
    have h := middleOnly (middle (.inr 0)) j
    simpa only [normal, xM, zM, Equiv.symm_apply_apply, Sum.elim_inr, Pi.one_apply,
      mul_one, ← Finset.mul_sum, leafBasis_sum] using h
  have zero := square_normal_zero normal weight weight_ne rows cols edges diag lastSum
  funext i j k
  exact congrFun (zero j k) i

/-- A singleton third factor with one full point and exterior products on all
remaining pairs of noninitial coordinates. -/
theorem singleton_leaf_witness {b : ℕ} (hb : 0 < b) :
    ∃ x : Fin 1 → Fin 3 → ℂ, ∃ y : Fin 1 → Fin b → ℂ, ∃ z : Fin 1 → Fin 1 → ℂ,
    ∃ xM : Fin 0 → Fin 3 → ℂ, ∃ zM : Fin 0 → Fin 1 → ℂ,
    ∃ xN : Fin (2 * (b - 1)) → Fin 3 → ℂ, ∃ yN : Fin (2 * (b - 1)) → Fin b → ℂ,
      ∀ T : Fin 3 → Fin b → Fin 1 → ℂ,
        ∃ u : Fin 1 → Fin 3 → ℂ, ∃ v : Fin 1 → Fin b → ℂ, ∃ w : Fin 1 → Fin 1 → ℂ,
        ∃ vM : Fin 0 → Fin b → ℂ, ∃ wN : Fin (2 * (b - 1)) → Fin 1 → ℂ,
        ∀ i j k, T i j k =
          (∑ p, (u p i * (y p j * z p k) + x p i * (v p j * z p k) + x p i * (y p j * w p k))) +
          (∑ m, xM m i * (vM m j * zM m k)) + ∑ n, xN n i * (yN n j * wN n k) := by
  let first : Fin b := ⟨0, hb⟩
  let labels : Fin 2 × Fin (b - 1) ≃ Fin (2 * (b - 1)) := finProdFinEquiv
  let x (_ : Fin 1) := leafBasis (0 : Fin 3)
  let y (_ : Fin 1) := leafBasis first
  let z (_ : Fin 1) := leafBasis (0 : Fin 1)
  let xN (n : Fin (2 * (b - 1))) := leafBasis (Fin.succ (labels.symm n).1)
  let yN (n : Fin (2 * (b - 1))) := leafBasis (leafEdgeRight (labels.symm n).2)
  refine ⟨x, y, z, 0, 0, xN, yN,
    leaf_span_of_annihilator x y z (M := Fin 0) 0 0 xN yN ?_⟩
  intro H firstVar middleVar _ _ lastOnly
  funext i j k
  change H i j k = 0
  have hk : k = 0 := Subsingleton.elim _ _
  subst k
  by_cases jZero : j = first
  · subst j
    simpa only [y, z, mul_assoc, ← Finset.mul_sum, leafBasis_sum] using firstVar 0 i
  by_cases iZero : i = 0
  · subst i
    simpa only [x, z, mul_assoc, ← Finset.mul_sum, leafBasis_sum] using middleVar 0 j
  have hi : 0 < i.val := Nat.pos_of_ne_zero (fun h => iZero (Fin.ext h))
  have hj : 0 < j.val := Nat.pos_of_ne_zero (fun h => jZero (Fin.ext h))
  let si : Fin 2 := ⟨i.val - 1, by have := i.isLt; omega⟩
  let sj : Fin (b - 1) := ⟨j.val - 1, by have := j.isLt; omega⟩
  have eqI : Fin.succ si = i := by
    apply Fin.ext
    change i.val - 1 + 1 = i.val
    omega
  have eqJ : leafEdgeRight sj = j := by
    apply Fin.ext
    change j.val - 1 + 1 = j.val
    omega
  simpa only [xN, yN, Equiv.symm_apply_apply, eqI, eqJ, mul_assoc, ← Finset.mul_sum, leafBasis_sum]
    using lastOnly (labels (si, sj)) 0

end SegreStructural



namespace SegreStructural

/-- Relabel the finite blocks using the computed integer widths and counts. -/
theorem split_last_totals (a b g n w s m : ℕ) (width full middle : Fin g → ℕ)
    (widthCount : (∑ i, width i) = w) (fullCount : (∑ i, full i) = s)
    (middleCount : (∑ i, middle i) = m)
    (each : ∀ i, Q (Fin a) (Fin b) (Fin (width i)) (Fin (full i)) (Fin (middle i))
      (Fin (n + (s - full i)))) :
    Q (Fin a) (Fin b) (Fin w) (Fin s) (Fin m) (Fin n) := by
  have original := split_last_fin a b g n width full middle (fun i =>
    reindex (Equiv.refl _) (Equiv.refl _) (Equiv.refl _) (Equiv.refl _) (Equiv.refl _)
      (finCongr (congrArg (fun t => n + (t - full i)) fullCount)) (each i))
  exact reindex (Equiv.refl _) (Equiv.refl _) (finCongr widthCount.symm)
    (finCongr fullCount.symm) (finCongr middleCount.symm) (Equiv.refl _) original

end SegreStructural



namespace SegreStructural

/-- Full tangents and the two kinds of supplement, with the full points counted in both totals. -/
abbrev RankSpan (b c full lastTotal middleTotal : ℕ) : Prop :=
  Q (Fin 3) (Fin b) (Fin c) (Fin full) (Fin (middleTotal - full)) (Fin (lastTotal - full))

private theorem span_3_3_0_5_4 : RankSpan 3 3 0 5 4 := by
  exact square_leaf_witness (b := 3) (t := 0) (by decide)

private theorem span_3_1_1_5_1 : RankSpan 3 1 1 5 1 := by
  exact singleton_leaf_witness (b := 3) (by decide)

private theorem span_3_11_2_5_14 : RankSpan 3 11 2 5 14 := by
  let widths : Fin 5 → ℕ := ![3, 3, 3, 1, 1]
  let full : Fin 5 → ℕ := ![0, 0, 0, 1, 1]
  let adds : Fin 5 → ℕ := ![4, 4, 4, 0, 0]
  have widthCount : (∑ i, widths i) = 11 := by decide
  have fullCount : (∑ i, full i) = 2 := by decide
  have addsCount : (∑ i, adds i) = 12 := by decide
  have split := split_last_totals 3 3 5 3
    11 2 12 widths full adds widthCount fullCount addsCount (by
      intro i
      fin_cases i
      · exact span_3_3_0_5_4
      · exact span_3_3_0_5_4
      · exact span_3_3_0_5_4
      · exact span_3_1_1_5_1
      · exact span_3_1_1_5_1)
  exact split

private theorem span_3_3_1_5_4 : RankSpan 3 3 1 5 4 := by
  exact square_leaf_witness (b := 3) (t := 1) (by decide)

private theorem span_3_11_3_5_14 : RankSpan 3 11 3 5 14 := by
  let widths : Fin 5 → ℕ := ![3, 3, 3, 1, 1]
  let full : Fin 5 → ℕ := ![1, 0, 0, 1, 1]
  let adds : Fin 5 → ℕ := ![3, 4, 4, 0, 0]
  have widthCount : (∑ i, widths i) = 11 := by decide
  have fullCount : (∑ i, full i) = 3 := by decide
  have addsCount : (∑ i, adds i) = 11 := by decide
  have split := split_last_totals 3 3 5 2
    11 3 11 widths full adds widthCount fullCount addsCount (by
      intro i
      fin_cases i
      · exact span_3_3_1_5_4
      · exact span_3_3_0_5_4
      · exact span_3_3_0_5_4
      · exact span_3_1_1_5_1
      · exact span_3_1_1_5_1)
  exact split

private theorem span_2_2_0_3_3 : RankSpan 2 2 0 3 3 := by
  exact square_leaf_witness (b := 2) (t := 0) (by decide)

private theorem span_2_1_1_3_1 : RankSpan 2 1 1 3 1 := by
  exact singleton_leaf_witness (b := 2) (by decide)

private theorem span_2_3_1_3_4 : RankSpan 2 3 1 3 4 := by
  let widths : Fin 2 → ℕ := ![2, 1]
  let full : Fin 2 → ℕ := ![0, 1]
  let adds : Fin 2 → ℕ := ![3, 0]
  have widthCount : (∑ i, widths i) = 3 := by decide
  have fullCount : (∑ i, full i) = 1 := by decide
  have addsCount : (∑ i, adds i) = 3 := by decide
  have split := split_last_totals 3 2 2 2
    3 1 3 widths full adds widthCount fullCount addsCount (by
      intro i
      fin_cases i
      · exact span_2_2_0_3_3
      · exact span_2_1_1_3_1)
  exact split

private theorem span_5_3_1_8_4 : RankSpan 5 3 1 8 4 := by
  let widths : Fin 2 → ℕ := ![2, 3]
  let full : Fin 2 → ℕ := ![1, 0]
  let adds : Fin 2 → ℕ := ![2, 5]
  have widthCount : (∑ i, widths i) = 5 := by decide
  have fullCount : (∑ i, full i) = 1 := by decide
  have addsCount : (∑ i, adds i) = 7 := by decide
  have split := split_last_totals 3 3 2 3
    5 1 7 widths full adds widthCount fullCount addsCount (by
      intro i
      fin_cases i
      · exact swap_last span_2_3_1_3_4
      · exact swap_last span_3_3_0_5_4)
  exact swap_last split

private theorem span_2_4_2_3_5 : RankSpan 2 4 2 3 5 := by
  let widths : Fin 3 → ℕ := ![2, 1, 1]
  let full : Fin 3 → ℕ := ![0, 1, 1]
  let adds : Fin 3 → ℕ := ![3, 0, 0]
  have widthCount : (∑ i, widths i) = 4 := by decide
  have fullCount : (∑ i, full i) = 2 := by decide
  have addsCount : (∑ i, adds i) = 3 := by decide
  have split := split_last_totals 3 2 3 1
    4 2 3 widths full adds widthCount fullCount addsCount (by
      intro i
      fin_cases i
      · exact span_2_2_0_3_3
      · exact span_2_1_1_3_1
      · exact span_2_1_1_3_1)
  exact split

private theorem span_3_4_1_5_5 : RankSpan 3 4 1 5 5 := by
  let widths : Fin 2 → ℕ := ![3, 1]
  let full : Fin 2 → ℕ := ![0, 1]
  let adds : Fin 2 → ℕ := ![4, 0]
  have widthCount : (∑ i, widths i) = 4 := by decide
  have fullCount : (∑ i, full i) = 1 := by decide
  have addsCount : (∑ i, adds i) = 4 := by decide
  have split := split_last_totals 3 3 2 4
    4 1 4 widths full adds widthCount fullCount addsCount (by
      intro i
      fin_cases i
      · exact span_3_3_0_5_4
      · exact span_3_1_1_5_1)
  exact split

private theorem span_5_4_3_8_5 : RankSpan 5 4 3 8 5 := by
  let widths : Fin 2 → ℕ := ![2, 3]
  let full : Fin 2 → ℕ := ![2, 1]
  let adds : Fin 2 → ℕ := ![1, 4]
  have widthCount : (∑ i, widths i) = 5 := by decide
  have fullCount : (∑ i, full i) = 3 := by decide
  have addsCount : (∑ i, adds i) = 5 := by decide
  have split := split_last_totals 3 4 2 2
    5 3 5 widths full adds widthCount fullCount addsCount (by
      intro i
      fin_cases i
      · exact swap_last span_2_4_2_3_5
      · exact swap_last span_3_4_1_5_5)
  exact swap_last split

private theorem span_5_11_7_8_14 : RankSpan 5 11 7 8 14 := by
  let widths : Fin 3 → ℕ := ![3, 4, 4]
  let full : Fin 3 → ℕ := ![1, 3, 3]
  let adds : Fin 3 → ℕ := ![3, 2, 2]
  have widthCount : (∑ i, widths i) = 11 := by decide
  have fullCount : (∑ i, full i) = 7 := by decide
  have addsCount : (∑ i, adds i) = 7 := by decide
  have split := split_last_totals 3 5 3 1
    11 7 7 widths full adds widthCount fullCount addsCount (by
      intro i
      fin_cases i
      · exact span_5_3_1_8_4
      · exact span_5_4_3_8_5
      · exact span_5_4_3_8_5)
  exact split

private theorem span_14_11_14_23_14 : RankSpan 14 11 14 23 14 := by
  let widths : Fin 4 → ℕ := ![3, 3, 3, 5]
  let full : Fin 4 → ℕ := ![2, 2, 3, 7]
  let adds : Fin 4 → ℕ := ![3, 3, 2, 1]
  have widthCount : (∑ i, widths i) = 14 := by decide
  have fullCount : (∑ i, full i) = 14 := by decide
  have addsCount : (∑ i, adds i) = 9 := by decide
  have split := split_last_totals 3 11 4 0
    14 14 9 widths full adds widthCount fullCount addsCount (by
      intro i
      fin_cases i
      · exact swap_last span_3_11_2_5_14
      · exact swap_last span_3_11_2_5_14
      · exact swap_last span_3_11_3_5_14
      · exact swap_last span_5_11_7_8_14)
  exact swap_last split

private theorem span_2_7_3_3_9 : RankSpan 2 7 3 3 9 := by
  let widths : Fin 5 → ℕ := ![2, 2, 1, 1, 1]
  let full : Fin 5 → ℕ := ![0, 0, 1, 1, 1]
  let adds : Fin 5 → ℕ := ![3, 3, 0, 0, 0]
  have widthCount : (∑ i, widths i) = 7 := by decide
  have fullCount : (∑ i, full i) = 3 := by decide
  have addsCount : (∑ i, adds i) = 6 := by decide
  have split := split_last_totals 3 2 5 0
    7 3 6 widths full adds widthCount fullCount addsCount (by
      intro i
      fin_cases i
      · exact span_2_2_0_3_3
      · exact span_2_2_0_3_3
      · exact span_2_1_1_3_1
      · exact span_2_1_1_3_1
      · exact span_2_1_1_3_1)
  exact split

private theorem span_3_3_2_5_4 : RankSpan 3 3 2 5 4 := by
  exact square_leaf_witness (b := 3) (t := 2) (by decide)

private theorem span_3_7_3_5_9 : RankSpan 3 7 3 5 9 := by
  let widths : Fin 3 → ℕ := ![3, 3, 1]
  let full : Fin 3 → ℕ := ![2, 0, 1]
  let adds : Fin 3 → ℕ := ![2, 4, 0]
  have widthCount : (∑ i, widths i) = 7 := by decide
  have fullCount : (∑ i, full i) = 3 := by decide
  have addsCount : (∑ i, adds i) = 6 := by decide
  have split := split_last_totals 3 3 3 2
    7 3 6 widths full adds widthCount fullCount addsCount (by
      intro i
      fin_cases i
      · exact span_3_3_2_5_4
      · exact span_3_3_0_5_4
      · exact span_3_1_1_5_1)
  exact split

private theorem span_3_7_1_5_9 : RankSpan 3 7 1 5 9 := by
  let widths : Fin 3 → ℕ := ![3, 3, 1]
  let full : Fin 3 → ℕ := ![0, 0, 1]
  let adds : Fin 3 → ℕ := ![4, 4, 0]
  have widthCount : (∑ i, widths i) = 7 := by decide
  have fullCount : (∑ i, full i) = 1 := by decide
  have addsCount : (∑ i, adds i) = 8 := by decide
  have split := split_last_totals 3 3 3 4
    7 1 8 widths full adds widthCount fullCount addsCount (by
      intro i
      fin_cases i
      · exact span_3_3_0_5_4
      · exact span_3_3_0_5_4
      · exact span_3_1_1_5_1)
  exact split

private theorem span_14_7_9_23_9 : RankSpan 14 7 9 23 9 := by
  let widths : Fin 5 → ℕ := ![2, 3, 3, 3, 3]
  let full : Fin 5 → ℕ := ![3, 3, 1, 1, 1]
  let adds : Fin 5 → ℕ := ![0, 2, 4, 4, 4]
  have widthCount : (∑ i, widths i) = 14 := by decide
  have fullCount : (∑ i, full i) = 9 := by decide
  have addsCount : (∑ i, adds i) = 14 := by decide
  have split := split_last_totals 3 7 5 0
    14 9 14 widths full adds widthCount fullCount addsCount (by
      intro i
      fin_cases i
      · exact swap_last span_2_7_3_3_9
      · exact swap_last span_3_7_3_5_9
      · exact swap_last span_3_7_1_5_9
      · exact swap_last span_3_7_1_5_9
      · exact swap_last span_3_7_1_5_9)
  exact swap_last split

theorem span_14_18_23_23_23 : RankSpan 14 18 23 23 23 := by
  let widths : Fin 2 → ℕ := ![11, 7]
  let full : Fin 2 → ℕ := ![14, 9]
  let adds : Fin 2 → ℕ := ![0, 0]
  have widthCount : (∑ i, widths i) = 18 := by decide
  have fullCount : (∑ i, full i) = 23 := by decide
  have addsCount : (∑ i, adds i) = 0 := by decide
  have split := split_last_totals 3 14 2 0
    18 23 0 widths full adds widthCount fullCount addsCount (by
      intro i
      fin_cases i
      · exact span_14_11_14_23_14
      · exact span_14_7_9_23_9)
  exact split

private theorem span_5_5_0_9_6 : RankSpan 5 5 0 9 6 := by
  exact square_leaf_witness (b := 5) (t := 0) (by decide)

private theorem span_5_1_1_9_1 : RankSpan 5 1 1 9 1 := by
  exact singleton_leaf_witness (b := 5) (by decide)

private theorem span_5_25_5_9_29 : RankSpan 5 25 5 9 29 := by
  let widths : Fin 9 → ℕ := ![5, 5, 5, 5, 1, 1, 1, 1, 1]
  let full : Fin 9 → ℕ := ![0, 0, 0, 0, 1, 1, 1, 1, 1]
  let adds : Fin 9 → ℕ := ![6, 6, 6, 6, 0, 0, 0, 0, 0]
  have widthCount : (∑ i, widths i) = 25 := by decide
  have fullCount : (∑ i, full i) = 5 := by decide
  have addsCount : (∑ i, adds i) = 24 := by decide
  have split := split_last_totals 3 5 9 4
    25 5 24 widths full adds widthCount fullCount addsCount (by
      intro i
      fin_cases i
      · exact span_5_5_0_9_6
      · exact span_5_5_0_9_6
      · exact span_5_5_0_9_6
      · exact span_5_5_0_9_6
      · exact span_5_1_1_9_1
      · exact span_5_1_1_9_1
      · exact span_5_1_1_9_1
      · exact span_5_1_1_9_1
      · exact span_5_1_1_9_1)
  exact split

private theorem span_6_6_0_11_7 : RankSpan 6 6 0 11 7 := by
  exact square_leaf_witness (b := 6) (t := 0) (by decide)

private theorem span_3_6_3_5_7 : RankSpan 3 6 3 5 7 := by
  let widths : Fin 4 → ℕ := ![3, 1, 1, 1]
  let full : Fin 4 → ℕ := ![0, 1, 1, 1]
  let adds : Fin 4 → ℕ := ![4, 0, 0, 0]
  have widthCount : (∑ i, widths i) = 6 := by decide
  have fullCount : (∑ i, full i) = 3 := by decide
  have addsCount : (∑ i, adds i) = 4 := by decide
  have split := split_last_totals 3 3 4 2
    6 3 4 widths full adds widthCount fullCount addsCount (by
      intro i
      fin_cases i
      · exact span_3_3_0_5_4
      · exact span_3_1_1_5_1
      · exact span_3_1_1_5_1
      · exact span_3_1_1_5_1)
  exact split

private theorem span_9_6_3_16_7 : RankSpan 9 6 3 16 7 := by
  let widths : Fin 2 → ℕ := ![6, 3]
  let full : Fin 2 → ℕ := ![0, 3]
  let adds : Fin 2 → ℕ := ![11, 2]
  have widthCount : (∑ i, widths i) = 9 := by decide
  have fullCount : (∑ i, full i) = 3 := by decide
  have addsCount : (∑ i, adds i) = 13 := by decide
  have split := split_last_totals 3 6 2 4
    9 3 13 widths full adds widthCount fullCount addsCount (by
      intro i
      fin_cases i
      · exact swap_last span_6_6_0_11_7
      · exact swap_last span_3_6_3_5_7)
  exact swap_last split

private theorem span_4_4_0_7_5 : RankSpan 4 4 0 7 5 := by
  exact square_leaf_witness (b := 4) (t := 0) (by decide)

private theorem span_4_1_1_7_1 : RankSpan 4 1 1 7 1 := by
  exact singleton_leaf_witness (b := 4) (by decide)

private theorem span_4_7_3_7_8 : RankSpan 4 7 3 7 8 := by
  let widths : Fin 4 → ℕ := ![4, 1, 1, 1]
  let full : Fin 4 → ℕ := ![0, 1, 1, 1]
  let adds : Fin 4 → ℕ := ![5, 0, 0, 0]
  have widthCount : (∑ i, widths i) = 7 := by decide
  have fullCount : (∑ i, full i) = 3 := by decide
  have addsCount : (∑ i, adds i) = 5 := by decide
  have split := split_last_totals 3 4 4 4
    7 3 5 widths full adds widthCount fullCount addsCount (by
      intro i
      fin_cases i
      · exact span_4_4_0_7_5
      · exact span_4_1_1_7_1
      · exact span_4_1_1_7_1
      · exact span_4_1_1_7_1)
  exact split

private theorem span_5_7_2_9_8 : RankSpan 5 7 2 9 8 := by
  let widths : Fin 3 → ℕ := ![5, 1, 1]
  let full : Fin 3 → ℕ := ![0, 1, 1]
  let adds : Fin 3 → ℕ := ![6, 0, 0]
  have widthCount : (∑ i, widths i) = 7 := by decide
  have fullCount : (∑ i, full i) = 2 := by decide
  have addsCount : (∑ i, adds i) = 6 := by decide
  have split := split_last_totals 3 5 3 7
    7 2 6 widths full adds widthCount fullCount addsCount (by
      intro i
      fin_cases i
      · exact span_5_5_0_9_6
      · exact span_5_1_1_9_1
      · exact span_5_1_1_9_1)
  exact split

private theorem span_9_7_5_16_8 : RankSpan 9 7 5 16 8 := by
  let widths : Fin 2 → ℕ := ![4, 5]
  let full : Fin 2 → ℕ := ![3, 2]
  let adds : Fin 2 → ℕ := ![4, 7]
  have widthCount : (∑ i, widths i) = 9 := by decide
  have fullCount : (∑ i, full i) = 5 := by decide
  have addsCount : (∑ i, adds i) = 11 := by decide
  have split := split_last_totals 3 7 2 3
    9 5 11 widths full adds widthCount fullCount addsCount (by
      intro i
      fin_cases i
      · exact swap_last span_4_7_3_7_8
      · exact swap_last span_5_7_2_9_8)
  exact swap_last split

private theorem span_9_25_14_16_29 : RankSpan 9 25 14 16 29 := by
  let widths : Fin 4 → ℕ := ![6, 6, 6, 7]
  let full : Fin 4 → ℕ := ![3, 3, 3, 5]
  let adds : Fin 4 → ℕ := ![4, 4, 4, 3]
  have widthCount : (∑ i, widths i) = 25 := by decide
  have fullCount : (∑ i, full i) = 14 := by decide
  have addsCount : (∑ i, adds i) = 15 := by decide
  have split := split_last_totals 3 9 4 2
    25 14 15 widths full adds widthCount fullCount addsCount (by
      intro i
      fin_cases i
      · exact span_9_6_3_16_7
      · exact span_9_6_3_16_7
      · exact span_9_6_3_16_7
      · exact span_9_7_5_16_8)
  exact split

private theorem span_24_25_29_43_29 : RankSpan 24 25 29 43 29 := by
  let widths : Fin 4 → ℕ := ![5, 5, 5, 9]
  let full : Fin 4 → ℕ := ![5, 5, 5, 14]
  let adds : Fin 4 → ℕ := ![4, 4, 4, 2]
  have widthCount : (∑ i, widths i) = 24 := by decide
  have fullCount : (∑ i, full i) = 29 := by decide
  have addsCount : (∑ i, adds i) = 14 := by decide
  have split := split_last_totals 3 25 4 0
    24 29 14 widths full adds widthCount fullCount addsCount (by
      intro i
      fin_cases i
      · exact swap_last span_5_25_5_9_29
      · exact swap_last span_5_25_5_9_29
      · exact swap_last span_5_25_5_9_29
      · exact swap_last span_9_25_14_16_29)
  exact swap_last split

private theorem span_4_4_1_7_5 : RankSpan 4 4 1 7 5 := by
  exact square_leaf_witness (b := 4) (t := 1) (by decide)

private theorem span_4_6_3_7_7 : RankSpan 4 6 3 7 7 := by
  let widths : Fin 3 → ℕ := ![4, 1, 1]
  let full : Fin 3 → ℕ := ![1, 1, 1]
  let adds : Fin 3 → ℕ := ![4, 0, 0]
  have widthCount : (∑ i, widths i) = 6 := by decide
  have fullCount : (∑ i, full i) = 3 := by decide
  have addsCount : (∑ i, adds i) = 4 := by decide
  have split := split_last_totals 3 4 3 4
    6 3 4 widths full adds widthCount fullCount addsCount (by
      intro i
      fin_cases i
      · exact span_4_4_1_7_5
      · exact span_4_1_1_7_1
      · exact span_4_1_1_7_1)
  exact split

private theorem span_5_6_1_9_7 : RankSpan 5 6 1 9 7 := by
  let widths : Fin 2 → ℕ := ![5, 1]
  let full : Fin 2 → ℕ := ![0, 1]
  let adds : Fin 2 → ℕ := ![6, 0]
  have widthCount : (∑ i, widths i) = 6 := by decide
  have fullCount : (∑ i, full i) = 1 := by decide
  have addsCount : (∑ i, adds i) = 6 := by decide
  have split := split_last_totals 3 5 2 8
    6 1 6 widths full adds widthCount fullCount addsCount (by
      intro i
      fin_cases i
      · exact span_5_5_0_9_6
      · exact span_5_1_1_9_1)
  exact split

private theorem span_24_6_7_43_7 : RankSpan 24 6 7 43 7 := by
  let widths : Fin 5 → ℕ := ![4, 5, 5, 5, 5]
  let full : Fin 5 → ℕ := ![3, 1, 1, 1, 1]
  let adds : Fin 5 → ℕ := ![4, 8, 8, 8, 8]
  have widthCount : (∑ i, widths i) = 24 := by decide
  have fullCount : (∑ i, full i) = 7 := by decide
  have addsCount : (∑ i, adds i) = 36 := by decide
  have split := split_last_totals 3 6 5 0
    24 7 36 widths full adds widthCount fullCount addsCount (by
      intro i
      fin_cases i
      · exact swap_last span_4_6_3_7_7
      · exact swap_last span_5_6_1_9_7
      · exact swap_last span_5_6_1_9_7
      · exact swap_last span_5_6_1_9_7
      · exact swap_last span_5_6_1_9_7)
  exact swap_last split

theorem span_24_37_43_43_43 : RankSpan 24 37 43 43 43 := by
  let widths : Fin 3 → ℕ := ![25, 6, 6]
  let full : Fin 3 → ℕ := ![29, 7, 7]
  let adds : Fin 3 → ℕ := ![0, 0, 0]
  have widthCount : (∑ i, widths i) = 37 := by decide
  have fullCount : (∑ i, full i) = 43 := by decide
  have addsCount : (∑ i, adds i) = 0 := by decide
  have split := split_last_totals 3 24 3 0
    37 43 0 widths full adds widthCount fullCount addsCount (by
      intro i
      fin_cases i
      · exact span_24_25_29_43_29
      · exact span_24_6_7_43_7
      · exact span_24_6_7_43_7)
  exact split

private theorem span_3_10_1_5_13 : RankSpan 3 10 1 5 13 := by
  let widths : Fin 4 → ℕ := ![3, 3, 3, 1]
  let full : Fin 4 → ℕ := ![0, 0, 0, 1]
  let adds : Fin 4 → ℕ := ![4, 4, 4, 0]
  have widthCount : (∑ i, widths i) = 10 := by decide
  have fullCount : (∑ i, full i) = 1 := by decide
  have addsCount : (∑ i, adds i) = 12 := by decide
  have split := split_last_totals 3 3 4 4
    10 1 12 widths full adds widthCount fullCount addsCount (by
      intro i
      fin_cases i
      · exact span_3_3_0_5_4
      · exact span_3_3_0_5_4
      · exact span_3_3_0_5_4
      · exact span_3_1_1_5_1)
  exact split

private theorem span_3_10_2_5_13 : RankSpan 3 10 2 5 13 := by
  let widths : Fin 4 → ℕ := ![3, 3, 3, 1]
  let full : Fin 4 → ℕ := ![1, 0, 0, 1]
  let adds : Fin 4 → ℕ := ![3, 4, 4, 0]
  have widthCount : (∑ i, widths i) = 10 := by decide
  have fullCount : (∑ i, full i) = 2 := by decide
  have addsCount : (∑ i, adds i) = 11 := by decide
  have split := split_last_totals 3 3 4 3
    10 2 11 widths full adds widthCount fullCount addsCount (by
      intro i
      fin_cases i
      · exact span_3_3_1_5_4
      · exact span_3_3_0_5_4
      · exact span_3_3_0_5_4
      · exact span_3_1_1_5_1)
  exact split

private theorem span_5_10_5_8_13 : RankSpan 5 10 5 8 13 := by
  let widths : Fin 3 → ℕ := ![3, 3, 4]
  let full : Fin 3 → ℕ := ![1, 1, 3]
  let adds : Fin 3 → ℕ := ![3, 3, 2]
  have widthCount : (∑ i, widths i) = 10 := by decide
  have fullCount : (∑ i, full i) = 5 := by decide
  have addsCount : (∑ i, adds i) = 8 := by decide
  have split := split_last_totals 3 5 3 3
    10 5 8 widths full adds widthCount fullCount addsCount (by
      intro i
      fin_cases i
      · exact span_5_3_1_8_4
      · exact span_5_3_1_8_4
      · exact span_5_4_3_8_5)
  exact split

private theorem span_16_10_13_26_13 : RankSpan 16 10 13 26 13 := by
  let widths : Fin 4 → ℕ := ![3, 3, 5, 5]
  let full : Fin 4 → ℕ := ![1, 2, 5, 5]
  let adds : Fin 4 → ℕ := ![4, 3, 3, 3]
  have widthCount : (∑ i, widths i) = 16 := by decide
  have fullCount : (∑ i, full i) = 13 := by decide
  have addsCount : (∑ i, adds i) = 13 := by decide
  have split := split_last_totals 3 10 4 0
    16 13 13 widths full adds widthCount fullCount addsCount (by
      intro i
      fin_cases i
      · exact swap_last span_3_10_1_5_13
      · exact swap_last span_3_10_2_5_13
      · exact swap_last span_5_10_5_8_13
      · exact swap_last span_5_10_5_8_13)
  exact swap_last split

theorem span_16_20_26_26_26 : RankSpan 16 20 26 26 26 := by
  let widths : Fin 2 → ℕ := ![10, 10]
  let full : Fin 2 → ℕ := ![13, 13]
  let adds : Fin 2 → ℕ := ![0, 0]
  have widthCount : (∑ i, widths i) = 20 := by decide
  have fullCount : (∑ i, full i) = 26 := by decide
  have addsCount : (∑ i, adds i) = 0 := by decide
  have split := split_last_totals 3 16 2 0
    20 26 0 widths full adds widthCount fullCount addsCount (by
      intro i
      fin_cases i
      · exact span_16_10_13_26_13
      · exact span_16_10_13_26_13)
  exact split

private theorem span_4_19_3_7_23 : RankSpan 4 19 3 7 23 := by
  let widths : Fin 7 → ℕ := ![4, 4, 4, 4, 1, 1, 1]
  let full : Fin 7 → ℕ := ![0, 0, 0, 0, 1, 1, 1]
  let adds : Fin 7 → ℕ := ![5, 5, 5, 5, 0, 0, 0]
  have widthCount : (∑ i, widths i) = 19 := by decide
  have fullCount : (∑ i, full i) = 3 := by decide
  have addsCount : (∑ i, adds i) = 20 := by decide
  have split := split_last_totals 3 4 7 4
    19 3 20 widths full adds widthCount fullCount addsCount (by
      intro i
      fin_cases i
      · exact span_4_4_0_7_5
      · exact span_4_4_0_7_5
      · exact span_4_4_0_7_5
      · exact span_4_4_0_7_5
      · exact span_4_1_1_7_1
      · exact span_4_1_1_7_1
      · exact span_4_1_1_7_1)
  exact split

private theorem span_4_19_4_7_23 : RankSpan 4 19 4 7 23 := by
  let widths : Fin 7 → ℕ := ![4, 4, 4, 4, 1, 1, 1]
  let full : Fin 7 → ℕ := ![1, 0, 0, 0, 1, 1, 1]
  let adds : Fin 7 → ℕ := ![4, 5, 5, 5, 0, 0, 0]
  have widthCount : (∑ i, widths i) = 19 := by decide
  have fullCount : (∑ i, full i) = 4 := by decide
  have addsCount : (∑ i, adds i) = 19 := by decide
  have split := split_last_totals 3 4 7 3
    19 4 19 widths full adds widthCount fullCount addsCount (by
      intro i
      fin_cases i
      · exact span_4_4_1_7_5
      · exact span_4_4_0_7_5
      · exact span_4_4_0_7_5
      · exact span_4_4_0_7_5
      · exact span_4_1_1_7_1
      · exact span_4_1_1_7_1
      · exact span_4_1_1_7_1)
  exact split

private theorem span_7_4_1_12_5 : RankSpan 7 4 1 12 5 := by
  let widths : Fin 2 → ℕ := ![3, 4]
  let full : Fin 2 → ℕ := ![1, 0]
  let adds : Fin 2 → ℕ := ![4, 7]
  have widthCount : (∑ i, widths i) = 7 := by decide
  have fullCount : (∑ i, full i) = 1 := by decide
  have addsCount : (∑ i, adds i) = 11 := by decide
  have split := split_last_totals 3 4 2 4
    7 1 11 widths full adds widthCount fullCount addsCount (by
      intro i
      fin_cases i
      · exact swap_last span_3_4_1_5_5
      · exact swap_last span_4_4_0_7_5)
  exact swap_last split

private theorem span_3_5_2_5_6 : RankSpan 3 5 2 5 6 := by
  let widths : Fin 3 → ℕ := ![3, 1, 1]
  let full : Fin 3 → ℕ := ![0, 1, 1]
  let adds : Fin 3 → ℕ := ![4, 0, 0]
  have widthCount : (∑ i, widths i) = 5 := by decide
  have fullCount : (∑ i, full i) = 2 := by decide
  have addsCount : (∑ i, adds i) = 4 := by decide
  have split := split_last_totals 3 3 3 3
    5 2 4 widths full adds widthCount fullCount addsCount (by
      intro i
      fin_cases i
      · exact span_3_3_0_5_4
      · exact span_3_1_1_5_1
      · exact span_3_1_1_5_1)
  exact split

private theorem span_4_5_1_7_6 : RankSpan 4 5 1 7 6 := by
  let widths : Fin 2 → ℕ := ![4, 1]
  let full : Fin 2 → ℕ := ![0, 1]
  let adds : Fin 2 → ℕ := ![5, 0]
  have widthCount : (∑ i, widths i) = 5 := by decide
  have fullCount : (∑ i, full i) = 1 := by decide
  have addsCount : (∑ i, adds i) = 5 := by decide
  have split := split_last_totals 3 4 2 6
    5 1 5 widths full adds widthCount fullCount addsCount (by
      intro i
      fin_cases i
      · exact span_4_4_0_7_5
      · exact span_4_1_1_7_1)
  exact split

private theorem span_7_5_3_12_6 : RankSpan 7 5 3 12 6 := by
  let widths : Fin 2 → ℕ := ![3, 4]
  let full : Fin 2 → ℕ := ![2, 1]
  let adds : Fin 2 → ℕ := ![3, 6]
  have widthCount : (∑ i, widths i) = 7 := by decide
  have fullCount : (∑ i, full i) = 3 := by decide
  have addsCount : (∑ i, adds i) = 9 := by decide
  have split := split_last_totals 3 5 2 3
    7 3 9 widths full adds widthCount fullCount addsCount (by
      intro i
      fin_cases i
      · exact swap_last span_3_5_2_5_6
      · exact swap_last span_4_5_1_7_6)
  exact swap_last split

private theorem span_4_6_2_7_7 : RankSpan 4 6 2 7 7 := by
  let widths : Fin 3 → ℕ := ![4, 1, 1]
  let full : Fin 3 → ℕ := ![0, 1, 1]
  let adds : Fin 3 → ℕ := ![5, 0, 0]
  have widthCount : (∑ i, widths i) = 6 := by decide
  have fullCount : (∑ i, full i) = 2 := by decide
  have addsCount : (∑ i, adds i) = 5 := by decide
  have split := split_last_totals 3 4 3 5
    6 2 5 widths full adds widthCount fullCount addsCount (by
      intro i
      fin_cases i
      · exact span_4_4_0_7_5
      · exact span_4_1_1_7_1
      · exact span_4_1_1_7_1)
  exact split

private theorem span_7_6_5_12_7 : RankSpan 7 6 5 12 7 := by
  let widths : Fin 2 → ℕ := ![3, 4]
  let full : Fin 2 → ℕ := ![3, 2]
  let adds : Fin 2 → ℕ := ![2, 5]
  have widthCount : (∑ i, widths i) = 7 := by decide
  have fullCount : (∑ i, full i) = 5 := by decide
  have addsCount : (∑ i, adds i) = 7 := by decide
  have split := split_last_totals 3 6 2 2
    7 5 7 widths full adds widthCount fullCount addsCount (by
      intro i
      fin_cases i
      · exact swap_last span_3_6_3_5_7
      · exact swap_last span_4_6_2_7_7)
  exact swap_last split

private theorem span_7_19_10_12_23 : RankSpan 7 19 10 12 23 := by
  let widths : Fin 4 → ℕ := ![4, 4, 5, 6]
  let full : Fin 4 → ℕ := ![1, 1, 3, 5]
  let adds : Fin 4 → ℕ := ![4, 4, 3, 2]
  have widthCount : (∑ i, widths i) = 19 := by decide
  have fullCount : (∑ i, full i) = 10 := by decide
  have addsCount : (∑ i, adds i) = 13 := by decide
  have split := split_last_totals 3 7 4 2
    19 10 13 widths full adds widthCount fullCount addsCount (by
      intro i
      fin_cases i
      · exact span_7_4_1_12_5
      · exact span_7_4_1_12_5
      · exact span_7_5_3_12_6
      · exact span_7_6_5_12_7)
  exact split

private theorem span_23_19_23_40_23 : RankSpan 23 19 23 40 23 := by
  let widths : Fin 5 → ℕ := ![4, 4, 4, 4, 7]
  let full : Fin 5 → ℕ := ![3, 3, 3, 4, 10]
  let adds : Fin 5 → ℕ := ![4, 4, 4, 3, 2]
  have widthCount : (∑ i, widths i) = 23 := by decide
  have fullCount : (∑ i, full i) = 23 := by decide
  have addsCount : (∑ i, adds i) = 17 := by decide
  have split := split_last_totals 3 19 5 0
    23 23 17 widths full adds widthCount fullCount addsCount (by
      intro i
      fin_cases i
      · exact swap_last span_4_19_3_7_23
      · exact swap_last span_4_19_3_7_23
      · exact swap_last span_4_19_3_7_23
      · exact swap_last span_4_19_4_7_23
      · exact swap_last span_7_19_10_12_23)
  exact swap_last split

private theorem span_3_14_5_5_17 : RankSpan 3 14 5 5 17 := by
  let widths : Fin 8 → ℕ := ![3, 3, 3, 1, 1, 1, 1, 1]
  let full : Fin 8 → ℕ := ![0, 0, 0, 1, 1, 1, 1, 1]
  let adds : Fin 8 → ℕ := ![4, 4, 4, 0, 0, 0, 0, 0]
  have widthCount : (∑ i, widths i) = 14 := by decide
  have fullCount : (∑ i, full i) = 5 := by decide
  have addsCount : (∑ i, adds i) = 12 := by decide
  have split := split_last_totals 3 3 8 0
    14 5 12 widths full adds widthCount fullCount addsCount (by
      intro i
      fin_cases i
      · exact span_3_3_0_5_4
      · exact span_3_3_0_5_4
      · exact span_3_3_0_5_4
      · exact span_3_1_1_5_1
      · exact span_3_1_1_5_1
      · exact span_3_1_1_5_1
      · exact span_3_1_1_5_1
      · exact span_3_1_1_5_1)
  exact split

private theorem span_4_4_2_7_5 : RankSpan 4 4 2 7 5 := by
  exact square_leaf_witness (b := 4) (t := 2) (by decide)

private theorem span_4_14_4_7_17 : RankSpan 4 14 4 7 17 := by
  let widths : Fin 5 → ℕ := ![4, 4, 4, 1, 1]
  let full : Fin 5 → ℕ := ![2, 0, 0, 1, 1]
  let adds : Fin 5 → ℕ := ![3, 5, 5, 0, 0]
  have widthCount : (∑ i, widths i) = 14 := by decide
  have fullCount : (∑ i, full i) = 4 := by decide
  have addsCount : (∑ i, adds i) = 13 := by decide
  have split := split_last_totals 3 4 5 3
    14 4 13 widths full adds widthCount fullCount addsCount (by
      intro i
      fin_cases i
      · exact span_4_4_2_7_5
      · exact span_4_4_0_7_5
      · exact span_4_4_0_7_5
      · exact span_4_1_1_7_1
      · exact span_4_1_1_7_1)
  exact split

private theorem span_4_14_2_7_17 : RankSpan 4 14 2 7 17 := by
  let widths : Fin 5 → ℕ := ![4, 4, 4, 1, 1]
  let full : Fin 5 → ℕ := ![0, 0, 0, 1, 1]
  let adds : Fin 5 → ℕ := ![5, 5, 5, 0, 0]
  have widthCount : (∑ i, widths i) = 14 := by decide
  have fullCount : (∑ i, full i) = 2 := by decide
  have addsCount : (∑ i, adds i) = 15 := by decide
  have split := split_last_totals 3 4 5 5
    14 2 15 widths full adds widthCount fullCount addsCount (by
      intro i
      fin_cases i
      · exact span_4_4_0_7_5
      · exact span_4_4_0_7_5
      · exact span_4_4_0_7_5
      · exact span_4_1_1_7_1
      · exact span_4_1_1_7_1)
  exact split

private theorem span_23_14_17_40_17 : RankSpan 23 14 17 40 17 := by
  let widths : Fin 6 → ℕ := ![3, 4, 4, 4, 4, 4]
  let full : Fin 6 → ℕ := ![5, 4, 2, 2, 2, 2]
  let adds : Fin 6 → ℕ := ![0, 3, 5, 5, 5, 5]
  have widthCount : (∑ i, widths i) = 23 := by decide
  have fullCount : (∑ i, full i) = 17 := by decide
  have addsCount : (∑ i, adds i) = 23 := by decide
  have split := split_last_totals 3 14 6 0
    23 17 23 widths full adds widthCount fullCount addsCount (by
      intro i
      fin_cases i
      · exact swap_last span_3_14_5_5_17
      · exact swap_last span_4_14_4_7_17
      · exact swap_last span_4_14_2_7_17
      · exact swap_last span_4_14_2_7_17
      · exact swap_last span_4_14_2_7_17
      · exact swap_last span_4_14_2_7_17)
  exact swap_last split

theorem span_23_33_40_40_40 : RankSpan 23 33 40 40 40 := by
  let widths : Fin 2 → ℕ := ![19, 14]
  let full : Fin 2 → ℕ := ![23, 17]
  let adds : Fin 2 → ℕ := ![0, 0]
  have widthCount : (∑ i, widths i) = 33 := by decide
  have fullCount : (∑ i, full i) = 40 := by decide
  have addsCount : (∑ i, adds i) = 0 := by decide
  have split := split_last_totals 3 23 2 0
    33 40 0 widths full adds widthCount fullCount addsCount (by
      intro i
      fin_cases i
      · exact span_23_19_23_40_23
      · exact span_23_14_17_40_17)
  exact split

end SegreStructural



namespace SegreStructural

open Arxiv.«0805.3777»

theorem generic_of_rank_span {b c r : ℕ}
    (hb : 3 ≤ b) (hc : b ≤ c) (count : r = 3*b*c ⌈/⌉ (3+b+c-2))
    (span : RankSpan b c r r r) : IsGenericRank [3,b,c] r := by
  apply CriticalLastSlice.TwoPlanes.generic_rank_of_witness le_rfl hb hc count
  have fullSpan : Q (Fin 3) (Fin b) (Fin c) (Fin r) (Fin 0) (Fin 0) := by
    exact reindex (Equiv.refl _) (Equiv.refl _) (Equiv.refl _) (Equiv.refl _)
      (finCongr (Nat.sub_self r).symm) (finCongr (Nat.sub_self r).symm) span
  obtain ⟨x, y, z, xM, zM, xN, yN, represent⟩ := fullSpan
  refine ⟨x, y, z, ?_⟩
  intro T
  obtain ⟨u, v, w, vM, wN, witness⟩ := represent T
  refine ⟨u, v, w, ?_⟩
  intro i j k
  simpa using witness i j k

end SegreStructural

open SegreStructural

theorem OMA.solution : OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R3_H2_R1.H1 := by
  exact ⟨generic_of_rank_span (by decide) (by decide) (by decide) span_14_18_23_23_23,
    generic_of_rank_span (by decide) (by decide) (by decide) span_24_37_43_43_43,
    generic_of_rank_span (by decide) (by decide) (by decide) span_16_20_26_26_26,
    generic_of_rank_span (by decide) (by decide) (by decide) span_23_33_40_40_40⟩
