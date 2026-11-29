module

public import Mathlib

/-!
Source citation: {"license": "GFDL-1.2", "source": "Stacks Project, Tag 0CN9", "url": "https://stacks.math.columbia.edu/tag/0CN9"}
Model: gpt-6-luna
Run ID: chunk-1124-100317-forge2
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-gc4kmoox.lean"], "exit": 0}, "proof_sha256": "60eefcd8f609068bbb5fb9fc38013344c4462bbafca1b0f0662baa71613762ed", "stored_at": "2026-11-24T16:01:08+00:00"}
-/

public section

/--
Let $A \subset B$ be a ring extension. Let $S \subset A$ be a
multiplicative subset. Let $n \geq 1$ and
$b_i \in B$ for $1 \leq i \leq n$. Any $x \in S^{-1}B$ such that
$$
x \not \in S^{-1}A\text{ and } b_i x^i \in S^{-1}A\text{ for }i = 1, \ldots, n
$$
is equal to $s^{-1}y$ with $s \in S$ and $y \in B$ such that
$$
y \not \in A\text{ and } b_i y^i \in A\text{ for }i = 1, \ldots, n
$$

Citation: {"source": "Stacks Project, Tag 0CN9", "url": "https://stacks.math.columbia.edu/tag/0CN9", "license": "GFDL-1.2"}
-/
theorem stx1123_0CN9_23aab2bf5b : ∀ (A B : Type*) [CommRing A] [CommRing B] (f : A →+* B), Function.Injective f → ∀ (S : Submonoid A) (n : ℕ), 1 ≤ n → ∀ (b : Fin n → B) (x : Localization (S.map f)) (u : S → (Localization (S.map f))ˣ), (∀ s : S, (u s : Localization (S.map f)) = algebraMap B (Localization (S.map f)) (f s.1)) → (∀ a : A, ∀ s : S, x ≠ algebraMap B (Localization (S.map f)) (f a) * (u s)⁻¹) → (∀ i : Fin n, ∃ a : A, ∃ s : S, algebraMap B (Localization (S.map f)) (b i) * x ^ (i.val + 1) = algebraMap B (Localization (S.map f)) (f a) * (u s)⁻¹) → ∃ s : S, ∃ y : B, x = (u s)⁻¹ * algebraMap B (Localization (S.map f)) y ∧ (∀ a : A, y ≠ f a) ∧ (∀ i : Fin n, ∃ a : A, f a = b i * y ^ (i.val + 1)) := by
  intro A B _ _ f hf S n hn b x u hu hx hcoeff
  classical
  obtain ⟨y₀, den, hrep⟩ := IsLocalization.exists_mk'_eq (S.map f) x
  rcases den with ⟨d₀, hd₀⟩
  obtain ⟨r₀, hr₀, hrd₀⟩ := Submonoid.mem_map.mp hd₀
  let s : S := ⟨r₀, hr₀⟩
  have hden : (⟨d₀, hd₀⟩ : S.map f) =
      ⟨f s, Submonoid.mem_map_of_mem f s.property⟩ := by
    apply Subtype.ext
    exact hrd₀.symm
  rw [hden] at hrep
  let ι : B →+* Localization (S.map f) := algebraMap B (Localization (S.map f))
  have hspec := IsLocalization.mk'_spec (Localization (S.map f)) y₀
    (⟨f s, Submonoid.mem_map_of_mem f s.property⟩ : S.map f)
  have hmul : x * (u s : Localization (S.map f)) = ι y₀ := by
    rw [hrep, ← hu s] at hspec
    exact hspec
  have hmul' : (u s : Localization (S.map f)) * x = ι y₀ := by
    simpa [mul_comm] using hmul
  have hx₀ : x = (u s)⁻¹ * ι y₀ := by
    calc
      x = (u s)⁻¹ * ((u s : Localization (S.map f)) * x) := by simp
      _ = (u s)⁻¹ * ι y₀ := by rw [hmul']
  have hpow (k : ℕ) : x ^ k * (u s : Localization (S.map f)) ^ k = ι y₀ ^ k := by
    calc
      x ^ k * (u s : Localization (S.map f)) ^ k =
          (↑((u s)⁻¹) * ι y₀) ^ k * (u s : Localization (S.map f)) ^ k := by rw [hx₀]
      _ = (↑((u s)⁻¹) : Localization (S.map f)) ^ k * (ι y₀) ^ k * (u s : Localization (S.map f)) ^ k := by rw [mul_pow]
      _ = (((↑((u s)⁻¹) : Localization (S.map f)) ^ k * (u s : Localization (S.map f)) ^ k) * (ι y₀) ^ k) := by ac_rfl
      _ = ι y₀ ^ k := by
        rw [← mul_pow]
        simp
  have hdata : ∀ i : Fin n, ∃ a : A, ∃ t : S, ∃ c : S.map f,
      (c : B) * (b i * y₀ ^ (i.val + 1) * f t) =
        (c : B) * (f a * f s ^ (i.val + 1)) := by
    intro i
    obtain ⟨a, t, h⟩ := hcoeff i
    have heq : ι (b i * y₀ ^ (i.val + 1) * f t) =
        ι (f a * f s ^ (i.val + 1)) := by
      calc
        ι (b i * y₀ ^ (i.val + 1) * f t) =
            ι (b i) * ι y₀ ^ (i.val + 1) * (u t : Localization (S.map f)) := by
          simp only [map_mul, map_pow]
          rw [← hu t]
        _ = ι (b i) * x ^ (i.val + 1) * (u s : Localization (S.map f)) ^ (i.val + 1) * (u t : Localization (S.map f)) := by
          rw [← hpow (i.val + 1)]
          ac_rfl
        _ = (ι (f a) * (u t)⁻¹) * (u s : Localization (S.map f)) ^ (i.val + 1) * (u t : Localization (S.map f)) := by
          rw [h]
        _ = ι (f a * f s ^ (i.val + 1)) := by
          simp only [map_mul, map_pow]
          rw [← hu s]
          simp [mul_comm, mul_left_comm]
    obtain ⟨c, hc⟩ := IsLocalization.exists_of_eq (M := S.map f) heq
    exact ⟨a, t, c, hc⟩
  choose a t c hclear using hdata
  have hpre : ∀ i : Fin n, ∃ d : S, f d = (c i : B) := by
    intro i
    rcases Submonoid.mem_map.mp (c i).property with ⟨r, hr, hrf⟩
    exact ⟨⟨r, hr⟩, hrf⟩
  choose d hd using hpre
  let z : Fin n → S := fun i => t i * d i
  let D : S := ∏ i : Fin n, z i
  have hzmap (i : Fin n) : f (z i) = f (t i) * f (d i) := by
    change f (((t i : S) : A) * ((d i : S) : A)) = f (t i) * f (d i)
    exact map_mul f (t i : A) (d i : A)
  have hzclear (i : Fin n) :
      b i * y₀ ^ (i.val + 1) * f (z i) =
        f (a i * d i * s ^ (i.val + 1)) := by
    calc
      b i * y₀ ^ (i.val + 1) * f (z i) =
          (c i : B) * (b i * y₀ ^ (i.val + 1) * f (t i)) := by
        rw [hzmap i, ← hd i]
        ring
      _ = (c i : B) * (f (a i) * f s ^ (i.val + 1)) := hclear i
      _ = f (a i * d i * s ^ (i.val + 1)) := by
        rw [← hd i]
        simp only [map_mul, map_pow]
        ring
  have hdiv (i : Fin n) : z i ∣ D := by
    exact Finset.dvd_prod_of_mem (fun j : Fin n => z j) (Finset.mem_univ i)
  have hu_mul (v w : S) : u (v * w) = u v * u w := by
    apply Units.ext
    simp [hu, map_mul]
  have hxD : x = (u (D * s))⁻¹ * ι (f D * y₀) := by
    calc
      x = (u s)⁻¹ * ι y₀ := hx₀
      _ = (u (D * s))⁻¹ * ι (f D * y₀) := by
        rw [hu_mul D s]
        simp only [map_mul]
        rw [← hu D]
        simp [mul_assoc, mul_comm, mul_left_comm]
  refine ⟨D * s, f D * y₀, hxD, ?_, ?_⟩
  · intro a₀ hay
    apply hx a₀ (D * s)
    calc
      x = (u (D * s))⁻¹ * ι (f a₀) := by rw [hxD, hay]
      _ = ι (f a₀) * (u (D * s))⁻¹ := mul_comm _ _
  · intro i
    obtain ⟨q, hq⟩ := hdiv i
    have hDval : (D : A) = (z i : A) * (q : A) := by
      exact congrArg (fun v : S => (v : A)) hq
    have hDB : f D = f (z i) * f q := by
      simpa only [map_mul] using congrArg f hDval
    refine ⟨a i * d i * s ^ (i.val + 1) * z i ^ i.val * q ^ (i.val + 1), ?_⟩
    symm
    calc
      b i * (f D * y₀) ^ (i.val + 1) =
          (b i * y₀ ^ (i.val + 1) * f (z i)) *
            (f (z i) ^ i.val * f q ^ (i.val + 1)) := by
        rw [hDB]
        simp only [mul_pow]
        rw [pow_succ]
        ring
      _ = f (a i * d i * s ^ (i.val + 1) * z i ^ i.val * q ^ (i.val + 1)) := by
        rw [hzclear i]
        simp only [map_mul, map_pow]
        ring
