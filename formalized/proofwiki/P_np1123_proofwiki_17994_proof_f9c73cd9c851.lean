module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Graph of Real Surjection in Coordinate Plane intersects Every Horizontal Line\"", "url": "https://proofwiki.org/wiki/Graph_of_Real_Surjection_in_Coordinate_Plane_intersects_Every_Horizontal_Line"}
Model: gpt-6-luna
Run ID: chunk-1124-090631-forge
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-htsgkof_.lean"], "exit": 0}, "proof_sha256": "f9c73cd9c8513ed074cca77caaacc0d245ed0c8c6e5d34e6d2b1be0a798ff89c", "stored_at": "2026-11-24T15:00:56+00:00"}
-/

public section

/--
Let $f: \R \to \R$ be a [[Definition:Real Function|real function]] which is [[Definition:Surjection|surjective]].
Let its [[Definition:Graph of Mapping|graph]] be embedded in the [[Definition:Cartesian Plane|Cartesian plane]] $\mathcal C$:
:[[File:Graph-of-surjection-intersect-horizontal.png|520px]]
Every [[Definition:Horizontal Line|horizontal line]] through a [[Definition:Point|point]] $b$ in the [[Definition:Codomain of Mapping|codomain]] of $f$ [[Definition:Intersection (Geometry)|intersects]] the [[Definition:Graph of Mapping|graph]] of $f$ on at least one [[Definition:Point|point]] $P = \tuple {a, b}$ where $b = \map f a$.

Citation: {"source": "ProofWiki, \"Graph of Real Surjection in Coordinate Plane intersects Every Horizontal Line\"", "url": "https://proofwiki.org/wiki/Graph_of_Real_Surjection_in_Coordinate_Plane_intersects_Every_Horizontal_Line", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_17994_5074d17825 : ∀ (f : ℝ → ℝ), Function.Surjective f → ∀ b : ℝ, ∃ a : ℝ, f a = b := by
  exact fun f hf b => hf b
