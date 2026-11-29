module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Division Ring Norm is Continuous on Induced Metric Space\"", "url": "https://proofwiki.org/wiki/Division_Ring_Norm_is_Continuous_on_Induced_Metric_Space"}
Model: gpt-6-luna
Run ID: chunk-1124-092931-forge
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-407tk3wc.lean"], "exit": 0}, "proof_sha256": "d401c17af26954fb3bda7d65129768ed90a25d22909c56a8388b52ad6ad61dac", "stored_at": "2026-11-24T15:01:19+00:00"}
-/

public section

/--
Let $\struct {R, \norm {\,\cdot\,}}$ be a [[Definition:Normed Division Ring|normed division ring]].
Let $d$ be the [[Definition:Metric Induced by Norm|metric induced]] by the [[Definition:Norm on Division Ring|norm]] $\norm {\,\cdot\,}$.
The [[Definition:Mapping|mapping]] $\norm {\,\cdot\,} : \struct {R, d} \to \R$ is [[Definition:Continuous Mapping (Metric Space)|continuous]].

Citation: {"source": "ProofWiki, \"Division Ring Norm is Continuous on Induced Metric Space\"", "url": "https://proofwiki.org/wiki/Division_Ring_Norm_is_Continuous_on_Induced_Metric_Space", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_16714_b737278109 : ∀ (R : Type*) [NormedDivisionRing R], Continuous (fun x : R => ‖x‖) := fun _R _ => continuous_norm
