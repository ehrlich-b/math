module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Compact Closure of Element is Principal Ideal on Compact Subset iff Element is Compact\"", "url": "https://proofwiki.org/wiki/Compact_Closure_of_Element_is_Principal_Ideal_on_Compact_Subset_iff_Element_is_Compact"}
Model: gpt-6-luna
Run ID: chunk-1124-055244-forge
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-m_4vhxuf.lean"], "exit": 0}, "proof_sha256": "9351493de99012e3daac1cfad62aea1d7a272e1d869fab54fbcaa64a44a1082b", "stored_at": "2026-11-24T12:00:32+00:00"}
-/

public section

/--
Let $L = \left({S, \vee, \preceq}\right)$ be a [[Definition:Bounded Below Set|bounded below]] [[Definition:Algebraic Ordered Set|algebraic]] [[Definition:Join Semilattice|join semilattice]].
Let $P = \left({K \left({L} \right), \precsim}\right)$ be an [[Definition:Ordered Subset|ordered subset]] of $L$
where $K \left({L} \right)$ denotes the [[Definition:Compact Subset of Lattice|compact subset]] of $L$.
Let $x \in S$.
Then $x^{\mathrm{compact} }$ is [[Definition:Principal Ideal of Ordered Set|principal ideal]] in $P$ {{iff}} $x$ is a [[Definition:Compact Element|compact element]].

Citation: {"source": "ProofWiki, \"Compact Closure of Element is Principal Ideal on Compact Subset iff Element is Compact\"", "url": "https://proofwiki.org/wiki/Compact_Closure_of_Element_is_Principal_Ideal_on_Compact_Subset_iff_Element_is_Compact", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_13792_877b6902f6 : ∀ {L : Type*}
    [SemilatticeSup L] [OrderBot L] [IsCompactlyGenerated L] (x : L),
      let P := {k : L // IsCompactElement k}
      (∃ p : P, {k : P | (k : L) ≤ x} = (Order.Ideal.principal p : Set P)) ↔
        IsCompactElement x := by
  intro L _ _ _ x
  let P : Type _ := {k : L // IsCompactElement k}
  change (∃ p : P, {k : P | (k : L) ≤ x} = (Order.Ideal.principal p : Set P)) ↔
    IsCompactElement x
  constructor
  · rintro ⟨⟨p, hp⟩, hset⟩
    have hpx : p ≤ x := by
      have hp' : (⟨p, hp⟩ : P) ∈
          (Order.Ideal.principal (⟨p, hp⟩ : P) : Set P) :=
        Order.Ideal.mem_principal_self
      rw [← hset] at hp'
      exact hp'
    have hxp : x ≤ p := by
      apply (le_iff_forall_isCompactElement).2
      intro k hk hkx
      have hk' : (⟨k, hk⟩ : P) ∈ {k : P | (k : L) ≤ x} := hkx
      rw [hset] at hk'
      exact Order.Ideal.mem_principal.mp hk'
    exact (isCompactElement_congr hxp hpx).2 hp
  · intro hx
    refine ⟨⟨x, hx⟩, ?_⟩
    ext k
    change ((k : L) ≤ x) ↔ k ≤ (⟨x, hx⟩ : P)
    rfl
