module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Cantor Space is Dense-in-itself\"", "url": "https://proofwiki.org/wiki/Cantor_Space_is_Dense-in-itself"}
Model: gpt-6-luna
Run ID: chunk-1124-090938-forge2
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-moopbl3p.lean"], "exit": 0}, "proof_sha256": "c0eab50ea545c20aeae376fb50e1a70c9a411c28623d3da736bb36c94bea2d9b", "stored_at": "2026-11-24T15:01:06+00:00"}
-/

public section

/--
Let $T = \struct {\CC, \tau_d}$ be the [[Definition:Cantor Space|Cantor space]].
Then $T$ is [[Definition:Dense-in-itself|dense-in-itself]].

Citation: {"source": "ProofWiki, \"Cantor Space is Dense-in-itself\"", "url": "https://proofwiki.org/wiki/Cantor_Space_is_Dense-in-itself", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_3938_1cec47398d : ∀ x : ℕ → Bool, ∀ U : Set (ℕ → Bool), IsOpen U → x ∈ U → ∃ y, y ∈ U ∧ y ≠ x := by
  intro x U hU hx
  let f : ℕ → ℕ → Bool := fun n i => if i = n then !x i else x i
  have hf : Filter.Tendsto f Filter.atTop (nhds x) := by
    rw [tendsto_pi_nhds]
    intro i
    have he : (fun n : ℕ => f n i) =ᶠ[Filter.atTop] fun _ => x i := by
      filter_upwards [Filter.eventually_atTop.2 ⟨i + 1, fun n hn =>
        Nat.ne_of_gt (lt_of_lt_of_le (Nat.lt_succ_self i) hn)⟩] with n hn
      have hni : i ≠ n := Ne.symm hn
      simp [f, hni]
    exact tendsto_const_nhds.congr' he.symm
  have hmem : ∀ᶠ n : ℕ in Filter.atTop, f n ∈ U :=
    hf.eventually (hU.mem_nhds hx)
  obtain ⟨n, hn⟩ := hmem.exists
  refine ⟨f n, hn, ?_⟩
  intro h
  have hcoord := congrFun h n
  simp [f] at hcoord
