-- trureturing-ref: 5f1bb01d92f79c036c93b564d2a7931573620ef4
import Target
import D5.S3.Combinatorics.SpectralGraph.MandalMannaDQDilworthRefutation

open scoped ENat
open D5.S3.Combinatorics.SpectralGraph

-- The vertex type and its finite instance travel with the graph and block index.
private structure BlockData where
  Vertex : Type
  finite : Fintype Vertex
  graph : SimpleGraph Vertex
  index : Vertex → ℕ

private def frozenData (rev : List ℕ) : BlockData where
  Vertex := MannaMandalTuraDQDilworth.Vertices rev
  finite := inferInstance
  graph := MannaMandalTuraDQDilworth.reverseCGraph rev
  index := MannaMandalTuraDQDilworth.blockIndex rev

private def upstreamData (rev : List ℕ) : BlockData where
  Vertex := MandalMannaDQDilworthRefutation.Vertices rev
  finite := inferInstance
  graph := MandalMannaDQDilworthRefutation.reverseCGraph rev
  index := MandalMannaDQDilworthRefutation.blockIndex rev

private def addBlock (data : BlockData) (size number : ℕ) : BlockData where
  Vertex := data.Vertex ⊕ Fin size
  finite := by
    letI := data.finite
    infer_instance
  graph := (data.graph.sum (⊤ : SimpleGraph (Fin size)))ᶜ
  index := Sum.elim data.index (fun _ => number)

private theorem frozenData_cons (size : ℕ) (rest : List ℕ) :
    frozenData (size :: rest) = addBlock (frozenData rest) size (rest.length + 1) := by
  have hIndex :
      MannaMandalTuraDQDilworth.blockIndex (size :: rest) =
        Sum.elim (MannaMandalTuraDQDilworth.blockIndex rest)
          (fun _ : Fin size => rest.length + 1) := by
    funext v
    change MannaMandalTuraDQDilworth.Vertices rest ⊕ Fin size at v
    cases v <;> rfl
  exact congrArg (fun index => { frozenData (size :: rest) with index := index }) hIndex

private theorem upstreamData_cons (size : ℕ) (rest : List ℕ) :
    upstreamData (size :: rest) = addBlock (upstreamData rest) size (rest.length + 1) := by
  have hIndex :
      MandalMannaDQDilworthRefutation.blockIndex (size :: rest) =
        Sum.elim (MandalMannaDQDilworthRefutation.blockIndex rest)
          (fun _ : Fin size => rest.length + 1) := by
    funext v
    change MandalMannaDQDilworthRefutation.Vertices rest ⊕ Fin size at v
    cases v <;> rfl
  exact congrArg (fun index => { upstreamData (size :: rest) with index := index }) hIndex

private theorem blockData_eq (rev : List ℕ) : frozenData rev = upstreamData rev := by
  induction rev with
  | nil => rfl
  | cons size rest ih =>
    rw [frozenData_cons, upstreamData_cons, ih]

-- On an even-length list, odd block indices subtract one and even indices subtract two.
private def evenBlockBound (alpha : List ℕ) (data : BlockData) : Prop := by
  classical
  letI := data.finite
  exact data.graph.Connected →
    ∀ (theta : ℝ),
      Module.End.HasEigenvalue
        (Matrix.toLin' (MannaMandalTuraDQDilworth.distanceSignless data.graph)) theta →
      theta ∉ {x : ℝ | ∃ i : Fin alpha.length, 2 ≤ alpha[i] ∧
        ∃ v : data.Vertex, data.index v = i.val + 1 ∧
          ((Odd (i.val + 1) ∧ x = MannaMandalTuraDQDilworth.transmission data.graph v - 1) ∨
           (Even (i.val + 1) ∧ x = MannaMandalTuraDQDilworth.transmission data.graph v - 2))} →
      (MannaMandalTuraDQDilworth.multiplicity data.graph theta : ℕ∞) ≤
        MannaMandalTuraDQDilworth.dilworthNumber data.graph

private theorem target_implies_claim (hTarget : wishpool_target_prop) :
    MandalMannaDQDilworthRefutation.claim := by
  classical
  intro alpha hLength hEven hPositive
  change evenBlockBound alpha (upstreamData alpha.reverse)
  rw [← blockData_eq alpha.reverse]
  intro hConnected theta hEigen hNonlocal
  have hNonempty : 0 < alpha.length := by omega
  have hOutside : theta ∉ MannaMandalTuraDQDilworth.localExceptions alpha := by
    intro hLocal
    apply hNonlocal
    -- Expose the frozen vertex, index, and graph in the membership goal.
    change ∃ i : Fin alpha.length, 2 ≤ alpha[i] ∧
      ∃ v : MannaMandalTuraDQDilworth.Vertices alpha.reverse,
        MannaMandalTuraDQDilworth.blockIndex alpha.reverse v = i.val + 1 ∧
          ((Odd (i.val + 1) ∧
              theta = MannaMandalTuraDQDilworth.transmission
                (MannaMandalTuraDQDilworth.cGraph alpha) v - 1) ∨
           (Even (i.val + 1) ∧
              theta = MannaMandalTuraDQDilworth.transmission
                (MannaMandalTuraDQDilworth.cGraph alpha) v - 2))
    simp only [MannaMandalTuraDQDilworth.localExceptions, Set.mem_setOf_eq, if_pos hEven]
      at hLocal
    exact hLocal
  exact hTarget alpha hNonempty hPositive hConnected theta hEigen hOutside

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro hTarget
  exact MandalMannaDQDilworthRefutation.result
    (target_implies_claim hTarget)
