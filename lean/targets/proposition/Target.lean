import Mathlib

open scoped BigOperators

/-- Unnormalized geodesic betweenness for a connected graph. The order on
    the vertex labels selects one representative per unordered endpoint pair. -/
noncomputable def mostafaTwoDegreeBetweenness {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (v : Fin n) : ℚ := by
  let endpointPairs := (Finset.univ : Finset (Fin n × Fin n)).filter
    (fun pair => pair.1 < pair.2 ∧ pair.1 ≠ v ∧ pair.2 ≠ v)
  exact ∑ pair ∈ endpointPairs,
    let paths := G.finsetWalkLength (G.dist pair.1 pair.2) pair.1 pair.2
    ((paths.filter (fun walk => v ∈ walk.support)).card : ℚ) / (paths.card : ℚ)

/-- On two realized degree values, simultaneous perfect negative rank
    correlation is equivalent to this reversal of the two weak orders. -/
def wishpool_target_prop : Prop :=
  ∃ (n : ℕ) (G : SimpleGraph (Fin n)),
    letI : DecidableRel G.Adj := Classical.decRel G.Adj
    G.Connected ∧
      ((Finset.univ : Finset (Fin n)).image (fun v => G.degree v)).card = 2 ∧
      ∀ u v : Fin n,
        G.degree u ≤ G.degree v ↔
          mostafaTwoDegreeBetweenness G v ≤ mostafaTwoDegreeBetweenness G u
