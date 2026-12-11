import Mathlib

-- Section 1 (note.tex): orthogonal adjacency inside an n × k rectangle
-- (no wrapping, no diagonal adjacency). Cells are pairs (row, column).
def gridAdj {n k : ℕ} (p q : Fin n × Fin k) : Bool :=
  decide ((p.1.val = q.1.val ∧ (p.2.val + 1 = q.2.val ∨ q.2.val + 1 = p.2.val)) ∨
          (p.2.val = q.2.val ∧ (p.1.val + 1 = q.1.val ∨ q.1.val + 1 = p.1.val)))

-- Number of orthogonal neighbors of cell p having the same value as p.
def eqNbrs {n k : ℕ} (A : Fin n × Fin k → Bool) (p : Fin n × Fin k) : ℕ :=
  (Finset.univ.filter (fun q => gridAdj p q = true ∧ A q = A p)).card

-- T(n,k) (A240519): binary n × k arrays, first cell zero (`false`), every cell
-- having a number of equal-valued orthogonal neighbors different from two.
def arrCount (n k : ℕ) : ℕ :=
  (Finset.univ.filter (fun A : Fin n × Fin k → Bool =>
    (∀ p : Fin n × Fin k, p.1.val = 0 → p.2.val = 0 → A p = false) ∧
    (∀ p : Fin n × Fin k, eqNbrs A p ≠ 2))).card

-- a_n (A240513) = the two-column count (Section 1).
def ladder (n : ℕ) : ℕ := arrCount n 2

-- Corollary 2. Fibonacci F_{n+1} with F_1 = F_2 = 1 is `Nat.fib (n + 1)`.
def wishpool_target_prop : Prop :=
  ∀ n k : ℕ, 1 ≤ n → 1 ≤ k →
    arrCount n k = arrCount k n ∧
    arrCount n 2 = ladder n ∧ arrCount 2 n = ladder n ∧
    arrCount n 1 = Nat.fib (n + 1) ∧ arrCount 1 n = Nat.fib (n + 1)
