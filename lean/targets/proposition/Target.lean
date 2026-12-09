import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Diam
import Mathlib.Data.Set.Card

open scoped BigOperators

/-- A diametral simple path containing every vertex of degree at least three. -/
def pinedaIsSpine {n : ℕ} (G : SimpleGraph (Fin n)) {a b : Fin n}
    (P : G.Walk a b) : Prop :=
  P.IsPath ∧ P.length = G.diam ∧
    ∀ v, 3 ≤ (G.neighborSet v).ncard → v ∈ P.support

/-- The weighted combinatorial Laplacian with counting measure on vertices. -/
noncomputable def pinedaWeightedLaplacian {n : ℕ} (G : SimpleGraph (Fin n))
    (w : Fin n → Fin n → ℝ) (u : Fin n → ℝ) (v : Fin n) : ℝ := by
  classical
  exact ∑ z : Fin n, if G.Adj v z then w v z * (u v - u z) else 0

/-- The two positive assertions in Question 9.1 use this same extrema condition. -/
def pinedaDiametralExtrema {n : ℕ} (G : SimpleGraph (Fin n))
    (w : Fin n → Fin n → ℝ) : Prop :=
  ∀ (u : Fin n → ℝ) (eigenvalue : ℝ),
    u ≠ 0 →
    0 < eigenvalue →
    (∑ v, u v) = 0 →
    (∀ v, pinedaWeightedLaplacian G w u v = eigenvalue * u v) →
    (∀ x : Fin n → ℝ, (∑ v, x v) = 0 →
      eigenvalue * (∑ v, x v ^ 2) ≤ ∑ v, x v * pinedaWeightedLaplacian G w x v) →
    ∀ a b, (∀ v, u v ≤ u a) → (∀ v, u b ≤ u v) → G.dist a b = G.diam

/-- Constancy on every attached pendant path, tested at its off-spine vertices. -/
def pinedaConstantPendantWeights {n : ℕ} (G : SimpleGraph (Fin n))
    (w : Fin n → Fin n → ℝ) {a b : Fin n} (P : G.Walk a b) : Prop :=
  ∀ v, v ∉ P.support → ∀ x y, G.Adj v x → G.Adj v y → w v x = w v y

/-- Pineda Montoya et al., Question 9.1, arXiv:2612.02764v1, page 17. -/
def wishpool_target_prop : Prop :=
  ∀ (n : ℕ), 2 ≤ n → ∀ (G : SimpleGraph (Fin n)), G.IsTree →
    ∀ w : Fin n → Fin n → ℝ,
      (∀ v z, G.Adj v z → w v z = w z v) →
      (∀ v z, G.Adj v z → 0 < w v z) →
      ((∃ (a b : Fin n) (P : G.Walk a b), pinedaIsSpine G P) →
        pinedaDiametralExtrema G w) ∧
      ((∃ (a b : Fin n) (P : G.Walk a b),
        pinedaIsSpine G P ∧ pinedaConstantPendantWeights G w P) →
        pinedaDiametralExtrema G w)
