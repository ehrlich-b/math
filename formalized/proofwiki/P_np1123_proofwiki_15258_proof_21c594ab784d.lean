module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Alexandroff Extension of Rational Number Space is not Hausdorff\"", "url": "https://proofwiki.org/wiki/Alexandroff_Extension_of_Rational_Number_Space_is_not_Hausdorff"}
Model: gpt-6-luna
Run ID: chunk-1124-090938-forge2
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-jthm3y_x.lean"], "exit": 0}, "proof_sha256": "21c594ab784dca1c675976228baadd6f64081cc858fffa689e2dd6206135ebbd", "stored_at": "2026-11-24T15:00:59+00:00"}
-/

public section

/--
Let $\struct {\Q, \tau_d}$ be the [[Definition:Rational Number Space|rational number space]] under the [[Definition:Euclidean Topology on Real Number Line|Euclidean topology]] $\tau_d$.
Let $p$ be a [[Definition:New Element|new element]] not in $\Q$.
Let $\Q^* := \Q \cup \set p$.
Let $T^* = \struct {\Q^*, \tau^*}$ be the [[Definition:Alexandroff Extension|Alexandroff extension]] on $\struct {\Q, \tau_d}$.
Then $T^*$ is not a [[Definition:Hausdorff Space|$T_2$ (Hausdorff) space]].

Citation: {"source": "ProofWiki, \"Alexandroff Extension of Rational Number Space is not Hausdorff\"", "url": "https://proofwiki.org/wiki/Alexandroff_Extension_of_Rational_Number_Space_is_not_Hausdorff", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_15258_50ea430081 : ¬ T2Space (OnePoint ℚ) := by
  intro hT2
  obtain ⟨U, V, hU, hV, hinfty, hzero, hUV⟩ :=
    hT2.t2 (i := (OnePoint.infty : OnePoint ℚ))
      (j := (OnePoint.some (0 : ℚ) : OnePoint ℚ)) (by simp)
  have hK : IsCompact (((↑) : ℚ → OnePoint ℚ) ⁻¹' U)ᶜ :=
    (OnePoint.isOpen_iff_of_mem hinfty).mp hU |>.2
  have hVopen : IsOpen (((↑) : ℚ → OnePoint ℚ) ⁻¹' V) :=
    hV.preimage OnePoint.continuous_coe
  have hVnonempty : (((↑) : ℚ → OnePoint ℚ) ⁻¹' V).Nonempty := ⟨0, hzero⟩
  have hsub : ((↑) : ℚ → OnePoint ℚ) ⁻¹' V ⊆ (((↑) : ℚ → OnePoint ℚ) ⁻¹' U)ᶜ :=
    fun _ hq hqU => (Set.disjoint_left.mp hUV) hqU hq
  obtain ⟨q, hqKc, hqV⟩ :=
    (Rat.dense_compl_compact hK).inter_open_nonempty _ hVopen hVnonempty
  exact hqV (hsub hqKc)
