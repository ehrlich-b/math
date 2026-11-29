module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Accumulation Point of Sequence of Distinct Terms is Omega-Accumulation Point of Range\"", "url": "https://proofwiki.org/wiki/Accumulation_Point_of_Sequence_of_Distinct_Terms_is_Omega-Accumulation_Point_of_Range"}
Model: gpt-6-luna
Run ID: chunk-1124-064736-forge2
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-_6nvhhjg.lean"], "exit": 0}, "proof_sha256": "3f80d933c3717ae90baeb313b1459e3bba72a8c52edec705d385758571bda553", "stored_at": "2026-11-24T13:00:25+00:00"}
-/

public section

/--
Let $T = \struct {S, \tau}$ be a [[Definition:Topological Space|topological space]].
Let $\sequence {x_n}$ be a [[Definition:Sequence of Distinct Terms|sequence of distinct terms]] of $S$.
Let $\alpha$ be an [[Definition:Accumulation Point of Sequence|accumulation point]] of $\sequence {x_n}$.
Then $\alpha$ is also an [[Definition:Omega-Accumulation Point|$\omega$-accumulation point]] of $\set {x_n: n \in \N}$.

Citation: {"source": "ProofWiki, \"Accumulation Point of Sequence of Distinct Terms is Omega-Accumulation Point of Range\"", "url": "https://proofwiki.org/wiki/Accumulation_Point_of_Sequence_of_Distinct_Terms_is_Omega-Accumulation_Point_of_Range", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_10966_98475215ee : ∀ {S : Type*} [TopologicalSpace S] (x : ℕ → S) (α : S),
    Function.Injective x →
    (∀ U : Set S, IsOpen U → α ∈ U → Set.Infinite {n : ℕ | x n ∈ U}) →
    ∀ U : Set S, IsOpen U → α ∈ U → Set.Infinite (Set.range x ∩ U) := by
  intro S inst x α hinj hacc U hU hα
  have hA : (x ⁻¹' U).Infinite := hacc U hU hα
  have himage : (x '' (x ⁻¹' U)).Infinite := hA.image hinj.injOn
  convert himage using 1
  ext y
  constructor
  · rintro ⟨⟨n, rfl⟩, hn⟩
    exact ⟨n, hn, rfl⟩
  · rintro ⟨n, hn, rfl⟩
    exact ⟨⟨n, rfl⟩, hn⟩
