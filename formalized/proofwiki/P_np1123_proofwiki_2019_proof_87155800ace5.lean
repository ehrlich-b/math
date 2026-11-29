module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Sum of Floors not greater than Floor of Sum\"", "url": "https://proofwiki.org/wiki/Sum_of_Floors_not_greater_than_Floor_of_Sum"}
Model: gpt-6-luna
Run ID: chunk-1124-055244-forge
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-unl5gngc.lean"], "exit": 0}, "proof_sha256": "87155800ace587bd0a5815f54f33edaf1f8c3c239e5f976b09ab206815cc2380", "stored_at": "2026-11-24T12:00:34+00:00"}
-/

public section

/--
Let $\left \lfloor {x} \right \rfloor$ be the [[Definition:Floor Function|floor function]].
Then:
:$\left \lfloor {x} \right \rfloor + \left \lfloor {y} \right \rfloor \le \left \lfloor {x + y} \right \rfloor$
The equality holds:
:$\left \lfloor {x} \right \rfloor + \left \lfloor {y} \right \rfloor = \left \lfloor {x + y} \right \rfloor$
{{iff}}:
:$x \bmod 1 + y \bmod 1 < 1$
where $x \bmod 1$ denotes the [[Definition:Modulo Operation|modulo operation]].

Citation: {"source": "ProofWiki, \"Sum of Floors not greater than Floor of Sum\"", "url": "https://proofwiki.org/wiki/Sum_of_Floors_not_greater_than_Floor_of_Sum", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_2019_250d913d5a : ∀ x y : ℝ,
      Int.floor x + Int.floor y ≤ Int.floor (x + y) ∧
        (Int.floor x + Int.floor y = Int.floor (x + y) ↔ Int.fract x + Int.fract y < 1) := by
  intro x y
  exact ⟨Int.le_floor_add x y, by
    simpa only [eq_comm] using (Int.floor_add_eq_add_iff (a := x) (b := y))⟩
