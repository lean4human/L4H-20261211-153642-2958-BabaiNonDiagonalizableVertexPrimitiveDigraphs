import Mathlib

def wishpool_target_prop : Prop :=
  ∃ n : ℕ, 0 < n ∧
    ∃ arc : Fin n → Fin n → Prop,
      let preservesArcs : Equiv.Perm (Fin n) → Prop :=
        fun perm => ∀ u v, arc (perm u) (perm v) ↔ arc u v
      let adjacency : Matrix (Fin n) (Fin n) ℂ :=
        open Classical in fun u v => if arc u v then 1 else 0
      (∀ u, ¬ arc u u) ∧
      (∀ u v, ∃ perm : Equiv.Perm (Fin n), preservesArcs perm ∧ perm u = v) ∧
      (∀ related : Fin n → Fin n → Prop,
        Equivalence related →
        (∀ perm : Equiv.Perm (Fin n), preservesArcs perm →
          ∀ u v, related (perm u) (perm v) ↔ related u v) →
        (∀ u v, related u v ↔ u = v) ∨ (∀ u v, related u v)) ∧
      (¬ ∃ (P : Matrix (Fin n) (Fin n) ℂ) (diagonal : Fin n → ℂ),
        IsUnit P ∧ adjacency * P = P * Matrix.diagonal diagonal)
