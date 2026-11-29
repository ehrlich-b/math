module

public import Mathlib

/-!
Source citation: {"license": "GFDL-1.2", "source": "Stacks Project, Tag 00IM", "url": "https://stacks.math.columbia.edu/tag/00IM"}
Model: gpt-6-luna
Run ID: chunk-1124-090938-forge2
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-86n_wgjv.lean"], "exit": 0}, "proof_sha256": "9083d2d038223c9dc9bf2d8e66d9196b03cc1b851452e84a69e62a95c71711d2", "stored_at": "2026-11-24T15:01:14+00:00"}
-/

public section

/--
\begin{slogan}
An ideal in a Noetherian ring is nilpotent if each element
of the ideal is nilpotent.
\end{slogan}
Let $R$ be a Noetherian ring. Let $I, J$ be ideals of $R$.
Suppose $J \subset \sqrt{I}$. Then $J^n \subset I$ for some $n$.
In particular, in a Noetherian ring the notions of
``locally nilpotent ideal''
and ``nilpotent ideal'' coincide.

Citation: {"source": "Stacks Project, Tag 00IM", "url": "https://stacks.math.columbia.edu/tag/00IM", "license": "GFDL-1.2"}
-/
theorem stx1123_00IM_8b4daa1797 : ∀ {R : Type*} [CommRing R] [IsNoetherianRing R] (I J : Ideal R), J ≤ I.radical → ∃ n : ℕ, J ^ n ≤ I := by
  intro R _ _ I J h
  exact Ideal.exists_pow_le_of_le_radical_of_fg_radical h I.radical.fg_of_isNoetherianRing
