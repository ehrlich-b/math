module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Uncountable Open Ordinal Space is First-Countable\"", "url": "https://proofwiki.org/wiki/Uncountable_Open_Ordinal_Space_is_First-Countable"}
Model: gpt-6-luna
Run ID: chunk-1124-090631-forge
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-caqmprpv.lean"], "exit": 0}, "proof_sha256": "3c07d6a19c1dd0b41f93a9a164610bdb7d3a83ec6abf060599b0808792b6172b", "stored_at": "2026-11-24T15:00:55+00:00"}
-/

public section

/--
Let $\Omega$ denote the first [[Definition:Uncountable Ordinal|uncountable ordinal]].
Let $\hointr 0 \Omega$ denote the [[Definition:Uncountable Open Ordinal Space|open ordinal space]] on $\Omega$.
Then $\hointr 0 \Omega$ is a [[Definition:First-Countable Space|first-countable space]].

Citation: {"source": "ProofWiki, \"Uncountable Open Ordinal Space is First-Countable\"", "url": "https://proofwiki.org/wiki/Uncountable_Open_Ordinal_Space_is_First-Countable", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_15309_6cee7f2304 : FirstCountableTopology (Set.Iio (Cardinal.ord (Cardinal.aleph 1))) := by
  let Ω : Ordinal := Cardinal.ord (Cardinal.aleph 1)
  refine ⟨fun x => ?_⟩
  by_cases hzero : (x : Ordinal) = 0
  · rw [nhds_subtype_eq_comap, hzero]
    change (Filter.comap Subtype.val (nhds (⊥ : Ordinal))).IsCountablyGenerated
    rw [SuccOrder.nhds_bot, Filter.comap_pure]
    have hzero' : (x : Ordinal) = ⊥ := by
      simpa only [Ordinal.bot_eq_zero] using hzero
    have hset : Subtype.val ⁻¹' ({⊥} : Set Ordinal) = {x} := by
      ext y
      simp only [Set.mem_preimage, Set.mem_singleton_iff]
      constructor
      · intro hy
        exact Subtype.ext (hy.trans hzero'.symm)
      · intro hy
        exact (congrArg Subtype.val hy).trans hzero'
    rw [hset]
    exact Filter.isCountablyGenerated_principal {x}
  · have hxpos : (0 : Ordinal) < (x : Ordinal) :=
      lt_of_le_of_ne bot_le (Ne.symm hzero)
    have hΩ : Ω = Ordinal.omega 1 := Cardinal.ord_aleph 1
    have hxω : (x : Ordinal) < Ordinal.omega 1 := by
      rw [← hΩ]
      exact x.property
    have hcnt : (Set.ofPred fun a : Ordinal => a < (x : Ordinal)).Countable := by
      change (Set.Iio (x : Ordinal)).Countable
      exact Cardinal.countable_Iio_of_lt_omega_one hxω
    have hb := SuccOrder.hasBasis_nhds_Ioc_of_exists_lt
      (a := (x : Ordinal)) ⟨0, hxpos⟩
    rw [nhds_subtype_eq_comap]
    exact Filter.HasCountableBasis.isCountablyGenerated
      ⟨hb.comap (Subtype.val : Set.Iio Ω → Ordinal), hcnt⟩
