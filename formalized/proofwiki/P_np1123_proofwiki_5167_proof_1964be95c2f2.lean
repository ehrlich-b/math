module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Log of Gamma Function is Convex on Positive Reals\"", "url": "https://proofwiki.org/wiki/Log_of_Gamma_Function_is_Convex_on_Positive_Reals"}
Model: gpt-6-luna
Run ID: chunk-1124-090938-forge2
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-mopttos_.lean"], "exit": 0}, "proof_sha256": "1964be95c2f2627571195e0afb1cf9c48f50b59c1339d919ebb713d1a0fb9d81", "stored_at": "2026-11-24T15:01:08+00:00"}
-/

public section

/--
Let $\Gamma: \R_{>0} \to \R$ be the [[Definition:Gamma Function|Gamma function]], [[Definition:Restriction of Mapping|restricted]] to the [[Definition:Strictly Positive Real Number|strictly positive real numbers]].
Let $\ln$ denote the [[Definition:Natural Logarithm|natural logarithm function]].
Then the [[Definition:Composite Mapping|composite mapping]] $\ln \circ \operatorname \Gamma$ is a [[Definition:Convex Real Function|convex function]].

Citation: {"source": "ProofWiki, \"Log of Gamma Function is Convex on Positive Reals\"", "url": "https://proofwiki.org/wiki/Log_of_Gamma_Function_is_Convex_on_Positive_Reals", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_5167_71e6daed33 : ConvexOn ℝ (Set.Ioi (0 : ℝ)) (fun x => Real.log (Real.Gamma x)) := by
  exact Real.convexOn_log_Gamma
