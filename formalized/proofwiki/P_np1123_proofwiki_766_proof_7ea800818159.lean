module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"No Group has Two Order 2 Elements\"", "url": "https://proofwiki.org/wiki/No_Group_has_Two_Order_2_Elements"}
Model: gpt-6-luna
Run ID: chunk-1124-090938-forge2
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-co9oy6pu.lean"], "exit": 0}, "proof_sha256": "7ea80081815937dfe65e4afe46212c6e0b26ee43808fe7ca8a715c632dca2840", "stored_at": "2026-11-24T15:01:11+00:00"}
-/

public section

/--
A [[Definition:Group|group]] can not contain exactly two [[Definition:Element|elements]] of [[Definition:Order of Group Element|order]] $2$.

Citation: {"source": "ProofWiki, \"No Group has Two Order 2 Elements\"", "url": "https://proofwiki.org/wiki/No_Group_has_Two_Order_2_Elements", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_766_0b46482c30 : ∀ (G : Type*) [Group G], Set.ncard {x : G | orderOf x = 2} ≠ 2 := by
  intro G _
  classical
  let s : Set G := {x | orderOf x = 2}
  change s.ncard ≠ 2
  by_contra h
  have hcard : s.ncard = 2 := h
  obtain ⟨a, b, hab, hs⟩ := Set.ncard_eq_two.mp hcard
  have ha : orderOf a = 2 := by
    have hm : a ∈ s := by rw [hs]; simp
    exact hm
  have hb : orderOf b = 2 := by
    have hm : b ∈ s := by rw [hs]; simp
    exact hm
  let c : G := a * b * a⁻¹
  have hsemi : SemiconjBy a b c := by
    dsimp [c, SemiconjBy]
    group
  have hc : orderOf c = 2 := hsemi.orderOf_eq.symm.trans hb
  have hc_ne_a : c ≠ a := by
    intro hca
    have hba : b = a := by
      calc
        b = a⁻¹ * c * a := by dsimp [c]; group
        _ = a⁻¹ * a * a := by rw [hca]
        _ = a := by group
    exact hab hba.symm
  have hc_mem : c ∈ s := by
    change orderOf c = 2
    exact hc
  rw [hs] at hc_mem
  have hc_eq : c = a ∨ c = b := by simpa using hc_mem
  have hc_b : c = b := hc_eq.resolve_left hc_ne_a
  have hcomm : a * b = b * a := by
    calc
      a * b = c * a := hsemi
      _ = b * a := by rw [hc_b]
  have ha2 : a ^ 2 = 1 := by simpa [ha] using (pow_orderOf_eq_one a)
  have hb2 : b ^ 2 = 1 := by simpa [hb] using (pow_orderOf_eq_one b)
  have ha_mul : a * a = 1 := by simpa [pow_two] using ha2
  have ha_ne_one : a ≠ 1 := by
    intro h1
    rw [h1, orderOf_one] at ha
    norm_num at ha
  have hb_ne_one : b ≠ 1 := by
    intro h1
    rw [h1, orderOf_one] at hb
    norm_num at hb
  have hab2 : (a * b) ^ 2 = 1 := by
    calc
      (a * b) ^ 2 = a * (b * a) * b := by simp [pow_two, mul_assoc]
      _ = a * (a * b) * b := by rw [hcomm]
      _ = a ^ 2 * b ^ 2 := by simp [pow_two, mul_assoc]
      _ = 1 := by rw [ha2, hb2]; simp
  have hab_ne_one : a * b ≠ 1 := by
    intro h1
    have hba : b = a := by
      calc
        b = a * (a * b) := by rw [← mul_assoc, ha_mul, one_mul]
        _ = a * 1 := by rw [h1]
        _ = a := by simp
    exact hab hba.symm
  have hab_order : orderOf (a * b) = 2 := orderOf_eq_prime hab2 hab_ne_one
  have hab_mem : a * b ∈ s := by
    change orderOf (a * b) = 2
    exact hab_order
  rw [hs] at hab_mem
  have hab_cases : a * b = a ∨ a * b = b := by simpa using hab_mem
  rcases hab_cases with hleft | hright
  · have hb1 : b = 1 := by
      simpa [mul_assoc] using congrArg (fun x : G => a⁻¹ * x) hleft
    exact hb_ne_one hb1
  · have ha1 : a = 1 := by
      simpa [mul_assoc] using congrArg (fun x : G => x * b⁻¹) hright
    exact ha_ne_one ha1
