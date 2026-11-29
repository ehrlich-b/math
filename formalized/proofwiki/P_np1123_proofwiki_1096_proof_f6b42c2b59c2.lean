module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Upper Sum Never Smaller than Lower Sum\"", "url": "https://proofwiki.org/wiki/Upper_Sum_Never_Smaller_than_Lower_Sum"}
Model: gpt-6-luna
Run ID: chunk-1124-074042-forge2
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-9ta87vne.lean"], "exit": 0}, "proof_sha256": "f6b42c2b59c2cd428c36221b8c56badfc8044f3bdc933ad77267088bf45172d7", "stored_at": "2026-11-24T14:00:23+00:00"}
-/

public section

/--
Let $\closedint a b$ be a [[Definition:Closed Real Interval|closed interval]] of the set $\R$ of [[Definition:Real Number|real numbers]].
Let $P = \set {x_0, x_1, x_2, \ldots, x_{n - 1}, x_n}$ be a [[Definition:Finite Subdivision|finite subdivision]] of $\closedint a b$.
Let $f: \R \to \R$ be a [[Definition:Real Function|real function]].
Let $f$ be [[Definition:Bounded Real-Valued Function|bounded]] on $\closedint a b$.
Let $\map L P$ be the [[Definition:Lower Sum|lower sum of $\map f x$ on $\closedint a b$ belonging to the subdivision $P$]].
Let $\map U P$ be the [[Definition:Upper Sum|upper sum of $\map f x$ on $\closedint a b$ belonging to the subdivision $P$]].
Then $\map L P \le \map U P$.

Citation: {"source": "ProofWiki, \"Upper Sum Never Smaller than Lower Sum\"", "url": "https://proofwiki.org/wiki/Upper_Sum_Never_Smaller_than_Lower_Sum", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_1096_e14b79462b : ∀ (a b : ℝ) (n : ℕ) (x : Fin (n + 1) → ℝ) (f : ℝ → ℝ),
    a ≤ b →
    x 0 = a →
    x (Fin.last n) = b →
    (∀ i : Fin n, x (Fin.castSucc i) < x (Fin.succ i)) →
    (∃ C : ℝ, ∀ y ∈ Set.Icc a b, |f y| ≤ C) →
    (∑ i : Fin n,
      sInf (f '' Set.Icc (x (Fin.castSucc i)) (x (Fin.succ i))) *
        (x (Fin.succ i) - x (Fin.castSucc i))) ≤
      ∑ i : Fin n,
        sSup (f '' Set.Icc (x (Fin.castSucc i)) (x (Fin.succ i))) *
          (x (Fin.succ i) - x (Fin.castSucc i)) := by
  intro a b n x f hab hx0 hxlast hstep hbound
  rcases hbound with ⟨C, hC⟩
  have hmono : StrictMono x := (Fin.strictMono_iff_lt_succ).2 hstep
  have hleft (i : Fin n) : a ≤ x (Fin.castSucc i) := by
    rw [← hx0]
    exact hmono.monotone (Fin.zero_le _)
  have hright (i : Fin n) : x (Fin.succ i) ≤ b := by
    rw [← hxlast]
    exact hmono.monotone (Fin.le_last _)
  apply Finset.sum_le_sum
  intro i _
  let S := f '' Set.Icc (x (Fin.castSucc i)) (x (Fin.succ i))
  have hbelow : BddBelow S := by
    refine ⟨-C, ?_⟩
    rintro z ⟨y, hy, rfl⟩
    have hyab : y ∈ Set.Icc a b := ⟨(hleft i).trans hy.1, hy.2.trans (hright i)⟩
    exact (abs_le.mp (hC y hyab)).1
  have habove : BddAbove S := by
    refine ⟨C, ?_⟩
    rintro z ⟨y, hy, rfl⟩
    have hyab : y ∈ Set.Icc a b := ⟨(hleft i).trans hy.1, hy.2.trans (hright i)⟩
    exact (abs_le.mp (hC y hyab)).2
  have hmem : f (x (Fin.castSucc i)) ∈ S :=
    Set.mem_image_of_mem f (Set.left_mem_Icc.mpr (hstep i).le)
  have hle : sInf S ≤ sSup S := (csInf_le hbelow hmem).trans (le_csSup habove hmem)
  exact mul_le_mul_of_nonneg_right hle (sub_nonneg.mpr (hstep i).le)
