module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Product of Functions of Bounded Variation is of Bounded Variation\"", "url": "https://proofwiki.org/wiki/Product_of_Functions_of_Bounded_Variation_is_of_Bounded_Variation"}
Model: gpt-6-luna
Run ID: chunk-1124-082513-forge2
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-nnrcy8s6.lean"], "exit": 0}, "proof_sha256": "1fb0db45bc47ded104c98b5daf6c5d29e37cd65c5c6129b613bbbb66a4bf3f32", "stored_at": "2026-11-24T14:00:36+00:00"}
-/

public section

/--
Let $a, b$ be [[Definition:Real Number|real numbers]] with $a < b$.
Let $f, g : \closedint a b \to \R$ be [[Definition:Real Function|functions]] of [[Definition:Bounded Variation|bounded variation]].
Let $V_f$ and $V_g$ be the [[Definition:Total Variation|total variations]] of $f$ and $g$ respectively.
Then $f \times g$ is of [[Definition:Bounded Variation|bounded variation]] with:
:$V_{f \times g} \le A V_f + B V_g$
where:
:$V_{f \times g}$ denotes the [[Definition:Total Variation|total variation]] of $f \times g$
:$A, B$ are [[Definition:Non-Negative Real Number|non-negative real numbers]].

Citation: {"source": "ProofWiki, \"Product of Functions of Bounded Variation is of Bounded Variation\"", "url": "https://proofwiki.org/wiki/Product_of_Functions_of_Bounded_Variation_is_of_Bounded_Variation", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_19070_fd61406b34 : ∀ (a b : ℝ), a < b → let partitionSums : (Set.Icc a b → ℝ) → Set ℝ := fun h => {r | ∃ n : ℕ, ∃ x : Fin (n + 1) → Set.Icc a b, (∀ i : Fin n, (x i.castSucc).val ≤ (x i.succ).val) ∧ r = ∑ i : Fin n, |h (x i.succ) - h (x i.castSucc)|}; let variation : (Set.Icc a b → ℝ) → ℝ := fun h => sSup (partitionSums h); let hasBoundedVariation : (Set.Icc a b → ℝ) → Prop := fun h => BddAbove (partitionSums h); ∀ (f g : Set.Icc a b → ℝ), hasBoundedVariation f → hasBoundedVariation g → ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ hasBoundedVariation (fun x => f x * g x) ∧ variation (fun x => f x * g x) ≤ A * variation f + B * variation g := by
  intro a b hab
  let P : (Set.Icc a b → ℝ) → Set ℝ := fun h =>
    {r | ∃ n : ℕ, ∃ x : Fin (n + 1) → Set.Icc a b,
      (∀ i : Fin n, (x i.castSucc).val ≤ (x i.succ).val) ∧
      r = ∑ i : Fin n, |h (x i.succ) - h (x i.castSucc)|}
  let V : (Set.Icc a b → ℝ) → ℝ := fun h => sSup (P h)
  let HB : (Set.Icc a b → ℝ) → Prop := fun h => BddAbove (P h)
  change ∀ (f g : Set.Icc a b → ℝ), HB f → HB g →
    ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ HB (fun x => f x * g x) ∧
      V (fun x => f x * g x) ≤ A * V f + B * V g
  intro f g hf hg
  let c : Set.Icc a b := ⟨a, le_rfl, le_of_lt hab⟩
  have inc_le (h : Set.Icc a b → ℝ) (hh : HB h) (z : Set.Icc a b) :
      |h z - h c| ≤ V h := by
    let xs : Fin 2 → Set.Icc a b := ![c, z]
    have hmem : |h z - h c| ∈ P h := by
      change ∃ n : ℕ, ∃ x : Fin (n + 1) → Set.Icc a b,
        (∀ i : Fin n, (x i.castSucc).val ≤ (x i.succ).val) ∧
        |h z - h c| = ∑ i : Fin n, |h (x i.succ) - h (x i.castSucc)|
      refine ⟨1, xs, ?_, ?_⟩
      · intro i
        fin_cases i
        simpa [xs, c] using z.property.1
      · simp [xs]
    exact le_csSup hh hmem
  have zero_mem (h : Set.Icc a b → ℝ) : (0 : ℝ) ∈ P h := by
    change ∃ n : ℕ, ∃ x : Fin (n + 1) → Set.Icc a b,
      (∀ i : Fin n, (x i.castSucc).val ≤ (x i.succ).val) ∧
      (0 : ℝ) = ∑ i : Fin n, |h (x i.succ) - h (x i.castSucc)|
    refine ⟨0, fun _ => c, ?_, ?_⟩
    · intro i
      exact Fin.elim0 i
    · simp
  have var_nonneg (h : Set.Icc a b → ℝ) (hh : HB h) : 0 ≤ V h := by
    simpa using inc_le h hh c
  let A : ℝ := |g c| + V g
  let B : ℝ := |f c| + V f
  have hA : 0 ≤ A := add_nonneg (abs_nonneg _) (var_nonneg g hg)
  have hB : 0 ≤ B := add_nonneg (abs_nonneg _) (var_nonneg f hf)
  have point_bound (h : Set.Icc a b → ℝ) (hh : HB h) (z : Set.Icc a b) :
      |h z| ≤ |h c| + V h := by
    calc
      |h z| = |(h z - h c) + h c| := by congr 1; ring
      _ ≤ |h z - h c| + |h c| := abs_add_le _ _
      _ ≤ V h + |h c| := add_le_add (inc_le h hh z) (le_rfl)
      _ = |h c| + V h := add_comm _ _
  have product_bound : ∀ r ∈ P (fun x => f x * g x),
      r ≤ A * V f + B * V g := by
    intro r hr
    change ∃ n : ℕ, ∃ x : Fin (n + 1) → Set.Icc a b,
      (∀ i : Fin n, (x i.castSucc).val ≤ (x i.succ).val) ∧
      r = ∑ i : Fin n, |f (x i.succ) * g (x i.succ) -
        f (x i.castSucc) * g (x i.castSucc)| at hr
    rcases hr with ⟨n, x, hx, rfl⟩
    have fmem : (∑ i : Fin n, |f (x i.succ) - f (x i.castSucc)|) ∈ P f := by
      change ∃ n' : ℕ, ∃ y : Fin (n' + 1) → Set.Icc a b,
        (∀ i : Fin n', (y i.castSucc).val ≤ (y i.succ).val) ∧
        (∑ i : Fin n, |f (x i.succ) - f (x i.castSucc)|) =
          ∑ i : Fin n', |f (y i.succ) - f (y i.castSucc)|
      exact ⟨n, x, hx, rfl⟩
    have gmem : (∑ i : Fin n, |g (x i.succ) - g (x i.castSucc)|) ∈ P g := by
      change ∃ n' : ℕ, ∃ y : Fin (n' + 1) → Set.Icc a b,
        (∀ i : Fin n', (y i.castSucc).val ≤ (y i.succ).val) ∧
        (∑ i : Fin n, |g (x i.succ) - g (x i.castSucc)|) =
          ∑ i : Fin n', |g (y i.succ) - g (y i.castSucc)|
      exact ⟨n, x, hx, rfl⟩
    have hfvar := le_csSup hf fmem
    have hgvar := le_csSup hg gmem
    have hsum :
        (∑ i : Fin n, |f (x i.succ) * g (x i.succ) -
          f (x i.castSucc) * g (x i.castSucc)|) ≤
        A * (∑ i : Fin n, |f (x i.succ) - f (x i.castSucc)|) +
          B * (∑ i : Fin n, |g (x i.succ) - g (x i.castSucc)|) := by
      calc
        _ ≤ ∑ i : Fin n,
            (A * |f (x i.succ) - f (x i.castSucc)| +
              B * |g (x i.succ) - g (x i.castSucc)|) := by
          apply Finset.sum_le_sum
          intro i hi
          have hgy : |g (x i.succ)| ≤ A := by
            simpa [A] using point_bound g hg (x i.succ)
          have hfx : |f (x i.castSucc)| ≤ B := by
            simpa [B] using point_bound f hf (x i.castSucc)
          have hid : f (x i.succ) * g (x i.succ) -
              f (x i.castSucc) * g (x i.castSucc) =
              g (x i.succ) * (f (x i.succ) - f (x i.castSucc)) +
                f (x i.castSucc) * (g (x i.succ) - g (x i.castSucc)) := by ring
          calc
            _ = |g (x i.succ) * (f (x i.succ) - f (x i.castSucc)) +
                  f (x i.castSucc) * (g (x i.succ) - g (x i.castSucc))| := by
                    rw [← hid]
            _ ≤ |g (x i.succ) * (f (x i.succ) - f (x i.castSucc))| +
                  |f (x i.castSucc) * (g (x i.succ) - g (x i.castSucc))| := abs_add_le _ _
            _ = |g (x i.succ)| * |f (x i.succ) - f (x i.castSucc)| +
                  |f (x i.castSucc)| * |g (x i.succ) - g (x i.castSucc)| := by
                    rw [abs_mul, abs_mul]
            _ ≤ A * |f (x i.succ) - f (x i.castSucc)| +
                  B * |g (x i.succ) - g (x i.castSucc)| := add_le_add
                    (mul_le_mul_of_nonneg_right hgy (abs_nonneg _))
                    (mul_le_mul_of_nonneg_right hfx (abs_nonneg _))
        _ = A * (∑ i : Fin n, |f (x i.succ) - f (x i.castSucc)|) +
              B * (∑ i : Fin n, |g (x i.succ) - g (x i.castSucc)|) := by
                simp only [Finset.sum_add_distrib, Finset.mul_sum]
    calc
      (∑ i : Fin n, |f (x i.succ) * g (x i.succ) -
        f (x i.castSucc) * g (x i.castSucc)|) ≤
          A * (∑ i : Fin n, |f (x i.succ) - f (x i.castSucc)|) +
            B * (∑ i : Fin n, |g (x i.succ) - g (x i.castSucc)|) := hsum
      _ ≤ A * V f + B * V g := add_le_add
        (mul_le_mul_of_nonneg_left hfvar hA)
        (mul_le_mul_of_nonneg_left hgvar hB)
  have hprod : HB (fun x => f x * g x) := ⟨A * V f + B * V g, product_bound⟩
  have hvariation : V (fun x => f x * g x) ≤ A * V f + B * V g := by
    apply csSup_le ⟨0, zero_mem (fun x => f x * g x)⟩
    exact product_bound
  exact ⟨A, B, hA, hB, hprod, hvariation⟩
