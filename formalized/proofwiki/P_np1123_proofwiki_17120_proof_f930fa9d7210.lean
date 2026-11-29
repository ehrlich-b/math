module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Characterisation of Non-Archimedean Division Ring Norms/Corollary 5\"", "url": "https://proofwiki.org/wiki/Characterisation_of_Non-Archimedean_Division_Ring_Norms/Corollary_5"}
Model: gpt-6-luna
Run ID: chunk-1124-074042-forge2
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-hi10rxn3.lean"], "exit": 0}, "proof_sha256": "f930fa9d7210ac9e714a055ee6f3470a93e0c1f3000ae1a9baa8e68ae3dfe605", "stored_at": "2026-11-24T14:00:24+00:00"}
-/

public section

/--
If $\norm {\, \cdot \,}$ is [[Definition:Non-Archimedean Division Ring Norm|non-Archimedean]] then:
:$\sup \set {\norm {n \cdot 1_R}: n \in \Z} = 1$
where $n \cdot 1_R =
\begin{cases}
\underbrace {1_R + 1_R + \dots + 1_R}_{\text {$n$ times} } & : n > 0 \\
0 & : n = 0 \\
\\
-\underbrace {\paren {1_R + 1_R + \dots + 1_R} }_{\text {$-n$ times} } & : n < 0 \\
\end{cases}$

Citation: {"source": "ProofWiki, \"Characterisation of Non-Archimedean Division Ring Norms/Corollary 5\"", "url": "https://proofwiki.org/wiki/Characterisation_of_Non-Archimedean_Division_Ring_Norms/Corollary_5", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_17120_d840bd9f57 : ∀ (R : Type*) [NormedDivisionRing R], (∀ x y : R, ‖x + y‖ ≤ max ‖x‖ ‖y‖) → sSup (Set.range fun n : ℤ => ‖(n : R)‖) = 1 := by
  intro R _ h
  have hi : IsUltrametricDist R :=
    IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm h
  have hb : ∀ z : ℤ, ‖(z : R)‖ ≤ 1 := fun z =>
    @IsUltrametricDist.norm_intCast_le_one R _ _ hi z
  apply le_antisymm
  · exact Real.sSup_le (by rintro x ⟨z, rfl⟩; exact hb z) (by norm_num)
  · exact le_csSup ⟨1, by rintro x ⟨z, rfl⟩; exact hb z⟩ ⟨1, by simp⟩
