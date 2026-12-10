import Mathlib

open Matrix
open scoped BigOperators ENat Classical

/- The graph and spectral definitions follow the pinned TrureTuring module
   D5.S3.Combinatorics.SpectralGraph.MandalMannaDQDilworthRefutation.
   Conjecture 10.10 quantifies over connected C-graphs of either length parity. -/

/-- Vertices of successive disjoint unions, with the most recent block last in the sum. -/
def MannaMandalTuraDQDilworth.Vertices : List ℕ → Type
  | [] => PEmpty
  | a :: rest => MannaMandalTuraDQDilworth.Vertices rest ⊕ Fin a

private instance MannaMandalTuraDQDilworth.verticesFintype : (rev : List ℕ) → Fintype (MannaMandalTuraDQDilworth.Vertices rev)
  | [] => inferInstanceAs (Fintype PEmpty)
  | a :: rest => by
      change Fintype (MannaMandalTuraDQDilworth.Vertices rest ⊕ Fin a)
      letI := MannaMandalTuraDQDilworth.verticesFintype rest
      infer_instance

/-- Complement of the disjoint union with a complete graph; the empty stage is auxiliary. -/
def MannaMandalTuraDQDilworth.reverseCGraph : (rev : List ℕ) → SimpleGraph (MannaMandalTuraDQDilworth.Vertices rev)
  | [] => ⊥
  | a :: rest => ((MannaMandalTuraDQDilworth.reverseCGraph rest).sum (⊤ : SimpleGraph (Fin a)))ᶜ

/-- C(alpha_1,...,alpha_m) with the source's chronological list. -/
@[reducible] def MannaMandalTuraDQDilworth.cGraph (alpha : List ℕ) : SimpleGraph (MannaMandalTuraDQDilworth.Vertices alpha.reverse) :=
  MannaMandalTuraDQDilworth.reverseCGraph alpha.reverse

/-- The source's one-based block index. -/
def MannaMandalTuraDQDilworth.blockIndex : (rev : List ℕ) → MannaMandalTuraDQDilworth.Vertices rev → ℕ
  | [], v => nomatch v
  | _ :: rest, Sum.inl v => MannaMandalTuraDQDilworth.blockIndex rest v
  | _ :: rest, Sum.inr _ => rest.length + 1

/-- Transmission is the sum of native shortest-path distances. -/
noncomputable def MannaMandalTuraDQDilworth.transmission {V : Type} [Fintype V] (G : SimpleGraph V) (u : V) : ℝ :=
  ∑ v : V, (G.dist u v : ℝ)

/-- D^Q(G) = diag(Tr) + D(G). -/
noncomputable def MannaMandalTuraDQDilworth.distanceSignless {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) : Matrix V V ℝ :=
  Matrix.diagonal (MannaMandalTuraDQDilworth.transmission G) + Matrix.of (fun u v => (G.dist u v : ℝ))

/-- N(u) is contained in the closed neighborhood of v. -/
def MannaMandalTuraDQDilworth.vicinal {V : Type} (G : SimpleGraph V) (u v : V) : Prop :=
  G.neighborSet u ⊆ insert v (G.neighborSet v)

/-- A cover by k vicinal chains, represented by assigning each vertex a chain. -/
def MannaMandalTuraDQDilworth.HasChainCover {V : Type} (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ c : V → Fin k, ∀ u v : V, c u = c v → MannaMandalTuraDQDilworth.vicinal G u v ∨ MannaMandalTuraDQDilworth.vicinal G v u

/-- Minimum chain-cover size in extended naturals: an empty feasible set has infimum infinity. -/
noncomputable def MannaMandalTuraDQDilworth.dilworthNumber {V : Type} (G : SimpleGraph V) : ℕ∞ :=
  sInf {k : ℕ∞ | ∃ n : ℕ, k = (n : ℕ∞) ∧ MannaMandalTuraDQDilworth.HasChainCover G n}

/-- The block-dependent local values from blocks of size at least two.
A block is a clique when the number of later complement steps is odd. -/
noncomputable def MannaMandalTuraDQDilworth.localExceptions (alpha : List ℕ) : Set ℝ :=
  {theta | ∃ i : Fin alpha.length, 2 ≤ alpha[i] ∧
    ∃ v : MannaMandalTuraDQDilworth.Vertices alpha.reverse, MannaMandalTuraDQDilworth.blockIndex alpha.reverse v = i.val + 1 ∧
      (((if Even alpha.length then Odd (i.val + 1) else Even (i.val + 1)) ∧
          theta = MannaMandalTuraDQDilworth.transmission (MannaMandalTuraDQDilworth.cGraph alpha) v - 1) ∨
       ((if Even alpha.length then Even (i.val + 1) else Odd (i.val + 1)) ∧
          theta = MannaMandalTuraDQDilworth.transmission (MannaMandalTuraDQDilworth.cGraph alpha) v - 2))}

/-- Algebraic multiplicity, using the native characteristic polynomial root multiplicity. -/
noncomputable def MannaMandalTuraDQDilworth.multiplicity {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (theta : ℝ) : ℕ :=
  Polynomial.rootMultiplicity theta (MannaMandalTuraDQDilworth.distanceSignless G).charpoly

/-- Conjecture 10.10 of arXiv:2611.06981v1, also asked in Open Problem 14.6. -/
def wishpool_target_prop : Prop := by
  classical
  exact ∀ (alpha : List ℕ), 0 < alpha.length →
    (∀ i : Fin alpha.length, 0 < alpha[i]) →
    (MannaMandalTuraDQDilworth.cGraph alpha).Connected →
    ∀ (theta : ℝ),
      Module.End.HasEigenvalue (Matrix.toLin' (MannaMandalTuraDQDilworth.distanceSignless (MannaMandalTuraDQDilworth.cGraph alpha))) theta →
      theta ∉ MannaMandalTuraDQDilworth.localExceptions alpha →
      (MannaMandalTuraDQDilworth.multiplicity (MannaMandalTuraDQDilworth.cGraph alpha) theta : ℕ∞) ≤ MannaMandalTuraDQDilworth.dilworthNumber (MannaMandalTuraDQDilworth.cGraph alpha)
