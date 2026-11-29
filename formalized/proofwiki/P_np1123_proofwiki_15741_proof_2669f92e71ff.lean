module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Uncountable Sum as Series\"", "url": "https://proofwiki.org/wiki/Uncountable_Sum_as_Series"}
Model: gpt-6-luna
Run ID: chunk-1124-102832-forge2
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-v8yuov02.lean"], "exit": 0}, "proof_sha256": "2669f92e71ffaf288cd0640a3ce1f636e624f3f4ce68164ae28b2bb9017d5fb4", "stored_at": "2026-11-24T17:00:44+00:00"}
-/

public section

/--
Let $X$ be an [[Definition:Uncountable Set|uncountable set]].
Let $f: X \to \closedint 0 {+\infty}$ be an [[Definition:Extended Real-Valued Function|extended real-valued function]].
The [[Definition:Uncountable Sum|uncountable sum]]:
:$\displaystyle \sum_{x \mathop \in X} \map f x = \sup \set {\sum_{x \mathop \in F} \map f x : F \subseteq X, F \text{ finite} }$
is $+\infty$, or can be expressed as a (possibly [[Definition:Divergent Series|divergent]]) [[Definition:Series|series]].

Citation: {"source": "ProofWiki, \"Uncountable Sum as Series\"", "url": "https://proofwiki.org/wiki/Uncountable_Sum_as_Series", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_15741_533afad5bd : ∀ (X : Type*) [Uncountable X] (f : X → ENNReal),
    (∑' x : X, f x) = (⨆ F : Finset X, F.sum f) ∧
      ((∑' x : X, f x) = ⊤ ∨
        ∃ s : ℕ → X, (∑' n : ℕ, f (s n)) = ∑' x : X, f x) := by
  classical
  intro X hX f
  constructor
  · exact tsum_eq_iSup_sum
  · by_cases htop : (∑' x : X, f x) = ⊤
    · exact Or.inl htop
    · right
      let S := f.support
      have hcount : S.Countable := Summable.countable_support_ennreal htop
      have hz : ∃ x : X, f x = 0 := by
        by_contra hn
        push Not at hn
        exact (@Set.not_countable_univ X hX) (hcount.mono (by
          intro x hx
          simpa [S, Function.mem_support] using hn x))
      obtain ⟨x₀, hx₀⟩ := hz
      let enc : Encodable S := hcount.toEncodable
      let code : S → ℕ := @Encodable.encode S enc
      let e : S ≃ Set.range code :=
        Equiv.ofInjective code (@Encodable.encode_injective S enc)
      let s : ℕ → X := fun n =>
        if hn : n ∈ Set.range code then (e.symm ⟨n, hn⟩).val else x₀
      have htotal : (∑' x : S, f x) = ∑' x : X, f x := by
        have hset : (f.support : Set X) =
            {x | x ∈ (Set.univ : Set X) ∧ f x ≠ 0} := by
          ext x
          simp [Function.mem_support]
        calc
          (∑' x : S, f x) = ∑' x : {x | x ∈ (Set.univ : Set X) ∧ f x ≠ 0}, f x := by
            change (∑' x : f.support, f x) = _
            rw [hset]
          _ = ∑' x : X, f x := by
            simpa using (tsum_subtype_eq_tsum_support (Set.univ : Set X) f).symm
      have hseq : (∑' n : ℕ, f (s n)) = ∑' x : S, f x := by
        calc
          (∑' n : ℕ, f (s n)) =
              ∑' n : ℕ, Set.indicator (Set.range code) (fun n => f (s n)) n := by
            apply tsum_congr
            intro n
            by_cases hn : n ∈ Set.range code
            · simp [hn]
            · have hs₀ : s n = x₀ := by
                dsimp only [s]
                exact dite_eq_right hn
              rw [hs₀]
              simp [hn, hx₀]
          _ = ∑' n : Set.range code, f (s n) := by
            symm
            exact _root_.tsum_subtype (Set.range code) (fun n => f (s n))
          _ = ∑' n : Set.range code, f ((e.symm n).val) := by
            apply tsum_congr
            intro n
            have hsₙ : s n = (e.symm n).val := by
              dsimp only [s]
              exact dite_eq_left n.property
            rw [hsₙ]
          _ = ∑' x : S, f x := by
            symm
            rw [← tsum_comp_eq_tsum_of_equiv e (fun n : Set.range code => f ((e.symm n).val))]
            apply tsum_congr
            intro x
            simp
      exact ⟨s, hseq.trans htotal⟩
