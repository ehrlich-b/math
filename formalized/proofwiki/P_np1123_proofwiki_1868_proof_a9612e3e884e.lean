module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Odd Order Complete Graph is Eulerian\"", "url": "https://proofwiki.org/wiki/Odd_Order_Complete_Graph_is_Eulerian"}
Model: gpt-6-luna
Run ID: chunk-1124-060809-forge
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-phwmyhw_.lean"], "exit": 0}, "proof_sha256": "a9612e3e884e56da2fdaae888bcf671363c1f9531d1155f5009c5423bbbf0357", "stored_at": "2026-11-24T12:00:40+00:00"}
-/

public section

/--
Let $K_n$ be the [[Definition:Complete Graph|complete graph]] of $n$ [[Definition:Vertex (Graph Theory)|vertices]].
Then $K_n$ is [[Definition:Eulerian Graph|Eulerian]] {{iff}} $n$ is [[Definition:Odd Integer|odd]].
If $n$ is even, then $K_n$ is [[Definition:Traversable Graph|traversable]] iff $n = 2$.

Citation: {"source": "ProofWiki, \"Odd Order Complete Graph is Eulerian\"", "url": "https://proofwiki.org/wiki/Odd_Order_Complete_Graph_is_Eulerian", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_1868_529f5004c6 : ∀ n : ℕ,
  (((0 < n) ∧ ∀ v : Fin n, Even ((SimpleGraph.completeGraph (Fin n)).degree v)) ↔ Odd n) ∧
    (Even n →
      (((0 < n) ∧
          ((Finset.univ.filter (fun v : Fin n => ¬ Even ((SimpleGraph.completeGraph (Fin n)).degree v))).card = 0 ∨
            (Finset.univ.filter (fun v : Fin n => ¬ Even ((SimpleGraph.completeGraph (Fin n)).degree v))).card = 2)) ↔
        n = 2)) := by
  intro n
  constructor
  · constructor
    · rintro ⟨hn, hdeg⟩
      have hEven : Even (n - 1) := by
        simpa [SimpleGraph.complete_graph_degree] using hdeg ⟨0, hn⟩
      have hn1 : 1 ≤ n := by omega
      have hpar : Odd n ↔ Odd 1 :=
        (Nat.even_sub' (m := n) (n := 1) hn1).mp hEven
      exact hpar.mpr (by norm_num)
    · intro hn
      constructor
      · have hmod := Nat.odd_iff.mp hn
        omega
      · intro v
        have hmod := Nat.odd_iff.mp hn
        have hn1 : 1 ≤ n := by omega
        have hsub : Even (n - 1) :=
          (Nat.even_sub' (m := n) (n := 1) hn1).mpr ⟨by norm_num, fun _ => hn⟩
        simpa [SimpleGraph.complete_graph_degree] using hsub
  · intro hEven
    have hodddeg : ∀ v : Fin n, ¬ Even ((SimpleGraph.completeGraph (Fin n)).degree v) := by
      intro v
      have hvlt : v.val < n := v.isLt
      have hn1 : 1 ≤ n := by omega
      have hsub : Odd (n - 1) :=
        (Nat.odd_sub' (m := n) (n := 1) hn1).mpr ⟨fun _ => hEven, by norm_num⟩
      simpa [SimpleGraph.complete_graph_degree] using hsub
    have hcard : (Finset.univ.filter (fun v : Fin n => ¬ Even ((SimpleGraph.completeGraph (Fin n)).degree v))).card = n := by
      have hs : Finset.univ.filter (fun v : Fin n => ¬ Even ((SimpleGraph.completeGraph (Fin n)).degree v)) = Finset.univ := by
        ext v
        simp only [Finset.mem_filter, Finset.mem_univ]
        constructor
        · intro _
          trivial
        · intro _
          exact ⟨trivial, hodddeg v⟩
      rw [hs]
      simp
    constructor
    · rintro ⟨hn, hc | hc⟩
      · omega
      · omega
    · intro h₂
      subst n
      constructor
      · norm_num
      · right
        exact hcard
