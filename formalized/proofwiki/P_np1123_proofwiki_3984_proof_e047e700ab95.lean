module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Power of Product of Commutative Elements in Group\"", "url": "https://proofwiki.org/wiki/Power_of_Product_of_Commutative_Elements_in_Group"}
Model: gpt-6-luna
Run ID: chunk-1124-064736-forge2
Checker receipt: {"axioms": ["propext"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-2km03eie.lean"], "exit": 0}, "proof_sha256": "e047e700ab9540c7a4d728c62d458cbffc887e53978b87b3acac3acaebef77de", "stored_at": "2026-11-24T13:00:27+00:00"}
-/

public section

/--
:$a \circ b = b \circ a \iff \forall n \in \Z: \paren {a \circ b}^n = a^n \circ b^n$

Citation: {"source": "ProofWiki, \"Power of Product of Commutative Elements in Group\"", "url": "https://proofwiki.org/wiki/Power_of_Product_of_Commutative_Elements_in_Group", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_3984_a9dc3caa07 : ∀ {G : Type*} [Group G] (a b : G), a * b = b * a ↔ ∀ n : ℤ, (a * b) ^ n = a ^ n * b ^ n := by
  intro G _ a b
  constructor
  · intro hab n
    exact (show Commute a b from hab).mul_zpow n
  · intro h
    have h2 : (a * b) * (a * b) = (a * a) * (b * b) := by
      simpa [pow_two] using h 2
    have h3 : b * (a * b) = a * (b * b) :=
      mul_left_cancel (a := a) (by simpa [mul_assoc] using h2)
    exact (mul_right_cancel (by simpa [mul_assoc] using h3)).symm
