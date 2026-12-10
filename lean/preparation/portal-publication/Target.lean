import Mathlib

/- Counting definitions follow FourGridCollinearTriples.lean, 5c944556f920f3b2806b458e82866ad0544e7b5b, lines 16–32. -/

/-- A point of the `d`-dimensional grid with four points on every axis. -/
abbrev OEISA178294.GridPoint (d : Nat) := Fin d -> Fin 4
/-- Collinearity expressed by the vanishing of all integral two-by-two minors. -/
def OEISA178294.Collinear {d : Nat} (x y z : OEISA178294.GridPoint d) : Prop :=
  forall i j,
    (((y i : Nat) : Int) - ((x i : Nat) : Int)) *
        (((z j : Nat) : Int) - ((x j : Nat) : Int)) =
      (((y j : Nat) : Int) - ((x j : Nat) : Int)) *
        (((z i : Nat) : Int) - ((x i : Nat) : Int))
/-- An unordered three-point subset whose points satisfy the minor equations. -/
def OEISA178294.IsCollinearTriple {d : Nat} (s : Finset (OEISA178294.GridPoint d)) : Prop :=
  s.card = 3 ∧
    ∀ x ∈ s, ∀ y ∈ s, ∀ z ∈ s, OEISA178294.Collinear x y z
/-- The number of unordered collinear triples in the four-point grid. -/
noncomputable def OEISA178294.matharCount (d : Nat) : Nat := by
  classical
  exact (((Finset.univ : Finset (OEISA178294.GridPoint d)).powersetCard 3).filter OEISA178294.IsCollinearTriple).card

def wishpool_target_prop : Prop :=
  ∀ d : ℕ, 2 * OEISA178294.matharCount d = 8 ^ d + 2 * 6 ^ d - 3 * 4 ^ d
