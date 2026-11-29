module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Induced Group Product is Homomorphism iff Commutative\"", "url": "https://proofwiki.org/wiki/Induced_Group_Product_is_Homomorphism_iff_Commutative"}
Model: gpt-6-luna
Run ID: chunk-1124-073322-forge
Checker receipt: {"axioms": ["propext"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-20u1crcx.lean"], "exit": 0}, "proof_sha256": "56c1c2260a46713d274dd59c8a0422d365cef51c7d19c665893275ce167c220d", "stored_at": "2026-11-24T13:00:40+00:00"}
-/

public section

/--
Let $\struct {G, \circ}$ be a [[Definition:Group|group]].
Let $H_1, H_2$ be [[Definition:Subgroup|subgroups]] of $G$.
Let $\phi: H_1 \times H_2 \to G$ be defined such that:
:$\forall \tuple {h_1, h_2} \in H_1 \times H_2: \map \phi {h_1, h_2} = h_1 \circ h_2$
Then $\phi$ is a [[Definition:Group Homomorphism|homomorphism]] {{iff}} every element of $H_1$ [[Definition:Commute|commutes]] with every element of $H_2$.

Citation: {"source": "ProofWiki, \"Induced Group Product is Homomorphism iff Commutative\"", "url": "https://proofwiki.org/wiki/Induced_Group_Product_is_Homomorphism_iff_Commutative", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_421_911af1b42a : ∀ (G : Type*) [Group G] (H₁ H₂ : Subgroup G),
  (∀ a a' b b' : G, a ∈ H₁ → a' ∈ H₁ → b ∈ H₂ → b' ∈ H₂ →
    (a * a') * (b * b') = (a * b) * (a' * b')) ↔
  (∀ a b : G, a ∈ H₁ → b ∈ H₂ → a * b = b * a) := by
  intro G inst H₁ H₂
  constructor
  · intro h a b ha hb
    simpa using h 1 a b 1 H₁.one_mem ha hb H₂.one_mem
  · intro h a a' b b' ha ha' hb hb'
    calc
      (a * a') * (b * b') = a * (a' * (b * b')) := by rw [mul_assoc]
      _ = a * ((a' * b) * b') := by rw [mul_assoc]
      _ = a * ((b * a') * b') := by rw [h a' b ha' hb]
      _ = (a * b) * (a' * b') := by rw [← mul_assoc, ← mul_assoc, mul_assoc]
