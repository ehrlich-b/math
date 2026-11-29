module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Upper Way Below Open Subset Complement is Non Empty implies There Exists Maximal Element of Complement\"", "url": "https://proofwiki.org/wiki/Upper_Way_Below_Open_Subset_Complement_is_Non_Empty_implies_There_Exists_Maximal_Element_of_Complement"}
Model: gpt-6-luna
Run ID: chunk-1124-092931-forge
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-_i36v05b.lean"], "exit": 0}, "proof_sha256": "e9eb844ebc8724890064e2842fbc0e55da76efa674c62ae0dc1692f24205c397", "stored_at": "2026-11-24T15:01:17+00:00"}
-/

public section

/--
Let $L = \struct {S, \vee, \wedge, \preceq}$ be a [[Definition:Complete Lattice|complete lattice]].
Let $X$ be [[Definition:Upper Set|upper]] [[Definition:Way Below Open|way below open]] [[Definition:Subset|subset]] of $S$.
Let $x \in S$ such that
:$x \in \relcomp S X$
Then
:$\exists m \in S: x \preceq m \land m = \max \relcomp S X$

Citation: {"source": "ProofWiki, \"Upper Way Below Open Subset Complement is Non Empty implies There Exists Maximal Element of Complement\"", "url": "https://proofwiki.org/wiki/Upper_Way_Below_Open_Subset_Complement_is_Non_Empty_implies_There_Exists_Maximal_Element_of_Complement", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_12828_32c4057d43 : ∀ {α : Type*} [CompleteLattice α] (X : Set α), (∀ ⦃a b : α⦄, a ∈ X → a ≤ b → b ∈ X) → (∀ D : Set α, D.Nonempty → (∀ a ∈ D, ∀ b ∈ D, ∃ c ∈ D, a ≤ c ∧ b ≤ c) → sSup D ∈ X → ∃ a ∈ D, a ∈ X) → ∀ x : α, x ∉ X → ∃ m : α, x ≤ m ∧ m ∉ X ∧ ∀ y : α, y ∉ X → m ≤ y → y = m := by
  intro α _ X hX hopen x hx
  let s : Set α := {a | a ∉ X ∧ x ≤ a}
  obtain ⟨m, hxm, hmS, hm⟩ :=
    zorn_le_nonempty₀ s (fun c hcs hc a ha => by
      have hd : ∀ u ∈ c, ∀ v ∈ c, ∃ w ∈ c, u ≤ w ∧ v ≤ w := by
        intro u hu v hv
        rcases eq_or_ne u v with huv | huv
        · subst v
          exact ⟨u, hu, le_rfl, le_rfl⟩
        · rcases hc hu hv huv with h | h
          · exact ⟨v, hv, h, le_rfl⟩
          · exact ⟨u, hu, le_rfl, h⟩
      have hout : sSup c ∉ X := by
        intro hsX
        obtain ⟨z, hzc, hzX⟩ := hopen c ⟨a, ha⟩ hd hsX
        exact (hcs hzc).1 hzX
      refine ⟨sSup c, ⟨hout, ?_⟩, ?_⟩
      · exact le_trans (hcs ha).2 (le_sSup ha)
      · intro z hz
        exact le_sSup hz) x ⟨hx, le_rfl⟩
  refine ⟨m, hxm, hmS.1, fun y hy hmy => ?_⟩
  exact le_antisymm (hm ⟨hy, hxm.trans hmy⟩ hmy) hmy
