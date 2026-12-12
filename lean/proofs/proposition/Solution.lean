import Target

open Finset
open scoped BigOperators

private def CoreUnimodality.types (primes : Finset ℕ) :=
  (primes.powerset.erase ∅).erase primes

private def CoreUnimodality.intersecting (family : Finset (Finset ℕ)) : Prop :=
  ∀ A ∈ family, ∀ B ∈ family, (A ∩ B).Nonempty

private def CoreUnimodality.maximal (primes : Finset ℕ) (family : Finset (Finset ℕ)) : Prop :=
  CoreUnimodality.intersecting family ∧
    ∀ H ∈ (CoreUnimodality.types primes).powerset,
      family ⊆ H → CoreUnimodality.intersecting H → family = H

private instance (P : Finset ℕ) (F : Finset (Finset ℕ)) :
    Decidable (CoreUnimodality.maximal P F) := by
  unfold CoreUnimodality.maximal CoreUnimodality.intersecting
  infer_instance

private def CoreUnimodality.coeff (primes : Finset ℕ) (c d : ℕ) : ℕ :=
  ((CoreUnimodality.types primes).powerset.filter fun family =>
    CoreUnimodality.maximal primes family ∧
      (∑ A ∈ family, c * ((primes \ A).prod fun p => p - 1)) = d).card

private theorem CoreUnimodality.mem_types {P A : Finset ℕ} :
    A ∈ CoreUnimodality.types P ↔ A ⊆ P ∧ A.Nonempty ∧ A ≠ P := by
  simp only [CoreUnimodality.types, mem_erase, mem_powerset, nonempty_iff_ne_empty]
  tauto

private def CoreUnimodality.star (P : Finset ℕ) (p : ℕ) : Finset (Finset ℕ) :=
  (CoreUnimodality.types P).filter (p ∈ ·)

private theorem CoreUnimodality.singleton_type {P : Finset ℕ} {p : ℕ}
    (hp : p ∈ P) (hP : 1 < P.card) : {p} ∈ CoreUnimodality.types P := by
  refine CoreUnimodality.mem_types.mpr ⟨singleton_subset_iff.mpr hp, singleton_nonempty _, ?_⟩
  intro he
  simp [← he] at hP

private theorem CoreUnimodality.star_maximal {P : Finset ℕ} {p : ℕ}
    (hp : p ∈ P) (hP : 1 < P.card) :
    CoreUnimodality.maximal P (CoreUnimodality.star P p) := by
  constructor
  · intro A hA B hB
    exact ⟨p, mem_inter.mpr ⟨(mem_filter.mp hA).2, (mem_filter.mp hB).2⟩⟩
  · intro H _ hsub hi
    apply Subset.antisymm hsub
    intro A hA
    have hpH : {p} ∈ H := hsub (mem_filter.mpr ⟨CoreUnimodality.singleton_type hp hP, by simp⟩)
    obtain ⟨q, hq⟩ := hi A hA {p} hpH
    have hqp := mem_singleton.mp (mem_inter.mp hq).2
    exact mem_filter.mpr ⟨mem_powerset.mp ‹H ∈ (CoreUnimodality.types P).powerset› hA,
      hqp ▸ (mem_inter.mp hq).1⟩

private theorem CoreUnimodality.star_degree {P : Finset ℕ} {p c : ℕ}
    (hp : p ∈ P) (hP : ∀ q ∈ P, 0 < q) :
    (∑ A ∈ CoreUnimodality.star P p, c * ((P \ A).prod fun q => q - 1)) =
      c * ((∏ q ∈ P.erase p, q) - 1) := by
  rw [← mul_sum]
  congr 1
  calc
    _ = ∑ B ∈ (P.erase p).powerset.erase ∅, B.prod (fun q => q - 1) := by
      refine sum_bij (s := CoreUnimodality.star P p)
        (t := (P.erase p).powerset.erase ∅)
        (f := fun A => (P \ A).prod (fun q => q - 1))
        (g := fun B => B.prod (fun q => q - 1)) (fun A _ => P \ A) ?_ ?_ ?_ ?_
      · intro A hA
        obtain ⟨hAt, hpA⟩ := mem_filter.mp hA
        obtain ⟨hAP, _, hAne⟩ := CoreUnimodality.mem_types.mp hAt
        refine mem_erase.mpr ⟨?_, mem_powerset.mpr ?_⟩
        · exact fun he => hAne (Subset.antisymm hAP (sdiff_eq_empty_iff_subset.mp he))
        · exact fun x hx => mem_erase.mpr ⟨fun he => (mem_sdiff.mp hx).2 (he ▸ hpA),
            (mem_sdiff.mp hx).1⟩
      · intro A hA B hB he
        have hAP := (CoreUnimodality.mem_types.mp (mem_filter.mp hA).1).1
        have hBP := (CoreUnimodality.mem_types.mp (mem_filter.mp hB).1).1
        simpa [Finset.sdiff_sdiff_eq_self hAP, Finset.sdiff_sdiff_eq_self hBP] using congrArg (P \ ·) he
      · intro B hB
        obtain ⟨hne, hB⟩ := mem_erase.mp hB
        have hBP := (mem_powerset.mp hB).trans (erase_subset _ _)
        have hpB : p ∉ B := fun h => (mem_erase.mp (mem_powerset.mp hB h)).1 rfl
        refine ⟨P \ B, mem_filter.mpr ⟨CoreUnimodality.mem_types.mpr
          ⟨sdiff_subset, ⟨p, mem_sdiff.mpr ⟨hp, hpB⟩⟩, ?_⟩, mem_sdiff.mpr ⟨hp, hpB⟩⟩,
          Finset.sdiff_sdiff_eq_self hBP⟩
        intro he
        have hb : B.Nonempty := nonempty_iff_ne_empty.mpr hne
        obtain ⟨b, hb⟩ := hb
        exact (mem_sdiff.mp (show b ∈ P \ B from he.symm ▸ hBP hb)).2 hb
      · intros
        rfl
    _ = (∏ q ∈ P.erase p, q) - 1 := by
      have hadd := sum_erase_add ((P.erase p).powerset) (fun B => B.prod (fun q => q - 1))
        (mem_powerset.mpr (empty_subset _))
      simp only [prod_empty] at hadd
      rw [← prod_one_add (f := fun q : ℕ => q - 1)] at hadd
      have hprod : (P.erase p).prod (fun q => 1 + (q - 1)) = (P.erase p).prod id := by
        apply prod_congr rfl
        intro q hq
        have := hP q (mem_of_mem_erase hq)
        change 1 + (q - 1) = q
        omega
      rw [hprod] at hadd
      change _ + 1 = ∏ q ∈ P.erase p, q at hadd
      omega

private theorem CoreUnimodality.positive_iff {P : Finset ℕ} {c d : ℕ} :
    0 < CoreUnimodality.coeff P c d ↔
    ∃ F ⊆ CoreUnimodality.types P, CoreUnimodality.maximal P F ∧
      (∑ A ∈ F, c * ((P \ A).prod fun q => q - 1)) = d := by
  classical
  simp only [CoreUnimodality.coeff, card_pos, Finset.Nonempty, mem_filter, mem_powerset]

private theorem CoreUnimodality.star_positive {P : Finset ℕ} {c p : ℕ}
    (hp : p ∈ P) (hcard : 1 < P.card) (hprime : ∀ q ∈ P, q.Prime) :
    0 < CoreUnimodality.coeff P c (c * ((∏ q ∈ P.erase p, q) - 1)) := by
  apply CoreUnimodality.positive_iff.mpr
  exact ⟨CoreUnimodality.star P p, filter_subset _ _,
    CoreUnimodality.star_maximal hp hcard,
    CoreUnimodality.star_degree hp (fun q hq => (hprime q hq).pos)⟩

private theorem CoreUnimodality.no_gap {f : ℕ → ℕ}
    (h : ∃ m, (∀ d < m, f d ≤ f (d + 1)) ∧ (∀ d ≥ m, f (d + 1) ≤ f d))
    {x d y : ℕ} (hxd : x ≤ d) (hdy : d ≤ y) (hx : 0 < f x) (hy : 0 < f y) : 0 < f d := by
  obtain ⟨m, hl, hr⟩ := h
  have increasing : MonotoneOn f (Set.Iic m) := by
    apply monotoneOn_of_le_succ Set.ordConnected_Iic
    intro i _ _ hi
    exact hl i (by simpa using hi)
  have decreasing : AntitoneOn f (Set.Ici m) :=
    antitoneOn_nat_Ici_of_succ_le hr
  by_cases hdm : d ≤ m
  · exact hx.trans_le (increasing (hxd.trans hdm) hdm hxd)
  · have hmd : m ≤ d := by omega
    exact hy.trans_le (decreasing hmd (hmd.trans hdy) hdy)

private theorem CoreUnimodality.dvd_degree {P : Finset ℕ} {c d : ℕ}
    (h : 0 < CoreUnimodality.coeff P c d) : c ∣ d := by
  obtain ⟨F, _, _, hp⟩ := CoreUnimodality.positive_iff.mp h
  rw [← hp, ← mul_sum]
  exact dvd_mul_right _ _

private theorem CoreUnimodality.even_weight {P A : Finset ℕ}
    (hprime : ∀ q ∈ P, q.Prime) {q : ℕ} (hq : q ∈ P \ A) (hne : q ≠ 2) :
    Even ((P \ A).prod fun q => q - 1) := by
  rw [even_iff_two_dvd]
  exact dvd_trans (even_iff_two_dvd.mp ((hprime q (mem_sdiff.mp hq).1).even_sub_one hne))
    (dvd_prod_of_mem _ hq)

private theorem CoreUnimodality.odd_absent_two {P : Finset ℕ}
    (hprime : ∀ q ∈ P, q.Prime) (h2 : 2 ∉ P) {d : ℕ}
    (hd : 0 < CoreUnimodality.coeff P 1 d) : Even d := by
  obtain ⟨F, hF, _, he⟩ := CoreUnimodality.positive_iff.mp hd
  rw [← he, even_iff_two_dvd]
  apply dvd_sum
  intro A hA
  obtain ⟨hsub, _, hne⟩ := CoreUnimodality.mem_types.mp (hF hA)
  have hcomp : (P \ A).Nonempty := by
    apply nonempty_iff_ne_empty.mpr
    exact fun h => hne (Subset.antisymm hsub (sdiff_eq_empty_iff_subset.mp h))
  obtain ⟨q, hq⟩ := hcomp
  simpa only [one_mul, ← even_iff_two_dvd] using
    CoreUnimodality.even_weight hprime hq (fun h => h2 (h ▸ (mem_sdiff.mp hq).1))

private theorem CoreUnimodality.maximal_mem {P F : Finset (Finset ℕ)} {A : Finset ℕ}
    (hF : F ⊆ P) (hA : A ∈ P) (hjoin : ∀ B ∈ F, (A ∩ B).Nonempty)
    (hnt : A.Nonempty) (hmax : CoreUnimodality.intersecting F)
    (hup : ∀ H ∈ P.powerset, F ⊆ H → CoreUnimodality.intersecting H → F = H) : A ∈ F := by
  have hi : CoreUnimodality.intersecting (insert A F) := by
    intro B hB C hC
    obtain hBA | hBF := mem_insert.mp hB
    · subst B
      obtain hCA | hCF := mem_insert.mp hC
      · subst C
        simpa using hnt
      · exact hjoin C hCF
    · obtain hCA | hCF := mem_insert.mp hC
      · subst C
        simpa only [inter_comm] using hjoin B hBF
      · exact hmax B hBF C hCF
  rw [hup _ (mem_powerset.mpr (insert_subset hA hF)) (subset_insert _ _) hi]
  exact mem_insert_self _ _

private theorem CoreUnimodality.even_supported_two {P : Finset ℕ}
    (hprime : ∀ q ∈ P, q.Prime) (hp : 2 ∈ P) (hc : 1 < P.card) {d : ℕ} (heven : Even d)
    (hd : 0 < CoreUnimodality.coeff P 1 d) :
    d = (∏ q ∈ P.erase 2, q) - 1 := by
  obtain ⟨F, hF, hmax, he⟩ := CoreUnimodality.positive_iff.mp hd
  by_cases hsingle : ({2} : Finset ℕ) ∈ F
  · have hsub : F ⊆ CoreUnimodality.star P 2 := by
      intro B hB
      obtain ⟨q, hq⟩ := hmax.1 B hB {2} hsingle
      have hq2 := mem_singleton.mp (mem_inter.mp hq).2
      exact mem_filter.mpr ⟨hF hB, hq2 ▸ (mem_inter.mp hq).1⟩
    have hstar := hmax.2 (CoreUnimodality.star P 2) (mem_powerset.mpr (filter_subset _ _))
      hsub (CoreUnimodality.star_maximal hp hc).1
    rw [hstar] at he
    exact he.symm.trans (by simpa only [one_mul] using
      CoreUnimodality.star_degree (c := 1) hp (fun q hq => (hprime q hq).pos))
  · let A := P.erase 2
    have hA : A ∈ CoreUnimodality.types P := by
      apply CoreUnimodality.mem_types.mpr
      refine ⟨erase_subset _ _, ?_, ?_⟩
      · apply card_pos.mp
        rw [card_erase_of_mem hp]
        omega
      · intro heq
        have ha : 2 ∈ A := heq ▸ hp
        exact (mem_erase.mp ha).1 rfl
    have hAF : A ∈ F := by
      refine CoreUnimodality.maximal_mem hF hA ?_
        (CoreUnimodality.mem_types.mp hA).2.1 hmax.1 hmax.2
      intro B hB
      obtain ⟨hBP, hBn, _⟩ := CoreUnimodality.mem_types.mp (hF hB)
      by_contra hdisj
      have hsub : B ⊆ {2} := by
        intro q hq
        apply mem_singleton.mpr
        by_contra hne
        exact hdisj ⟨q, mem_inter.mpr ⟨mem_erase.mpr ⟨hne, hBP hq⟩, hq⟩⟩
      obtain ⟨q, hq⟩ := hBn
      have hq2 := mem_singleton.mp (hsub hq)
      have hEq : B = {2} := Subset.antisymm hsub (singleton_subset_iff.mpr (hq2 ▸ hq))
      exact hsingle (hEq ▸ hB)
    have hAcomp : P \ A = {2} := by
      ext x
      simp only [A, mem_sdiff, mem_erase, mem_singleton]
      constructor
      · rintro ⟨hx, hn⟩
        by_contra hne
        exact hn ⟨hne, hx⟩
      · rintro rfl
        simp [hp]
    rw [← he] at heven
    rw [even_iff_two_dvd] at heven
    have hdiv : 2 ∣ ∑ B ∈ F.erase A, 1 * ((P \ B).prod fun q => q - 1) := by
      apply dvd_sum
      intro B hB
      have hBne := (mem_erase.mp hB).1
      have hBP := (CoreUnimodality.mem_types.mp (hF (mem_of_mem_erase hB))).1
      have hq : ∃ q ∈ P \ B, q ≠ 2 := by
        by_contra! hq
        have hsub : P \ B ⊆ {2} := fun q h => mem_singleton.mpr (hq q h)
        by_cases h2 : 2 ∈ P \ B
        · have heq : P \ B = {2} :=
            Subset.antisymm hsub (singleton_subset_iff.mpr h2)
          apply hBne
          calc
            B = P \ (P \ B) := (Finset.sdiff_sdiff_eq_self hBP).symm
            _ = A := by
              rw [heq]
              ext x
              simp [A, and_comm]
        · have heq : P \ B = ∅ := eq_empty_iff_forall_notMem.mpr fun q h =>
            h2 (hq q h ▸ h)
          exact (CoreUnimodality.mem_types.mp (hF (mem_of_mem_erase hB))).2.2
            (Subset.antisymm hBP (sdiff_eq_empty_iff_subset.mp heq))
      obtain ⟨q, hq, hq2⟩ := hq
      simpa only [one_mul] using
        even_iff_two_dvd.mp (CoreUnimodality.even_weight hprime hq hq2)
    have hsum := sum_erase_add F (fun B => 1 * ((P \ B).prod fun q => q - 1)) hAF
    have hterm : 1 * ((P \ A).prod fun q => q - 1) = 1 := by
      rw [hAcomp, prod_singleton]
    rw [hterm] at hsum
    omega

private def CoreUnimodality.unimodal (f : ℕ → ℕ) : Prop :=
  ∃ m, (∀ d < m, f d ≤ f (d + 1)) ∧ (∀ d ≥ m, f (d + 1) ≤ f d)

private theorem CoreUnimodality.ordered_stars {P : Finset ℕ} {p q : ℕ}
    (hprime : ∀ r ∈ P, r.Prime) (hp : p ∈ P) (hq : q ∈ P) (hpq : p < q) :
    ∃ k : ℕ, 0 < k ∧
      (∏ r ∈ P.erase q, r) = p * k ∧ (∏ r ∈ P.erase p, r) = q * k := by
  let S := (P.erase q).erase p
  have hqp : q ∈ P.erase p := mem_erase.mpr ⟨hpq.ne', hq⟩
  have hpq' : p ∈ P.erase q := mem_erase.mpr ⟨hpq.ne, hp⟩
  refine ⟨∏ r ∈ S, r, prod_pos (fun r hr => (hprime r (mem_of_mem_erase
    (mem_of_mem_erase hr))).pos), ?_, ?_⟩
  · exact ((mul_comm p _).trans (prod_erase_mul _ id hpq')).symm
  · have hr := prod_erase_mul (P.erase p) id hqp
    change (∏ r ∈ (P.erase p).erase q, r) * q = ∏ r ∈ P.erase p, r at hr
    rw [erase_right_comm, mul_comm] at hr
    exact hr.symm

private theorem CoreUnimodality.radical_gt_one {P : Finset ℕ} {c : ℕ}
    (hprime : ∀ r ∈ P, r.Prime) (hc : 1 < c) (hP : 1 < P.card) :
    ¬ CoreUnimodality.unimodal (CoreUnimodality.coeff P c) := by
  intro hu
  obtain ⟨p, hp, q, hq, hpq⟩ := one_lt_card.mp hP
  wlog hlt : p < q generalizing p q
  · exact this q hq p hp hpq.symm (by omega)
  obtain ⟨k, hk, hleft, hright⟩ := CoreUnimodality.ordered_stars hprime hp hq hlt
  have hdegree : p * k - 1 < q * k - 1 := by
    have hmul := Nat.mul_lt_mul_of_pos_right hlt hk
    have hpos := Nat.mul_pos (hprime p hp).pos hk
    omega
  have hpos₁ := CoreUnimodality.star_positive (c := c) hq hP hprime
  have hpos₂ := CoreUnimodality.star_positive (c := c) hp hP hprime
  change 0 < CoreUnimodality.coeff P c (c * ((∏ r ∈ P.erase q, r) - 1)) at hpos₁
  change 0 < CoreUnimodality.coeff P c (c * ((∏ r ∈ P.erase p, r) - 1)) at hpos₂
  rw [hleft] at hpos₁
  rw [hright] at hpos₂
  have hgap := CoreUnimodality.no_gap hu (x := c * (p * k - 1))
    (d := c * (p * k - 1) + 1) (y := c * (q * k - 1)) (by omega)
    (Nat.succ_le_of_lt (Nat.mul_lt_mul_of_pos_left hdegree (by omega))) hpos₁ hpos₂
  have hdiv := CoreUnimodality.dvd_degree hgap
  have hone : c ∣ 1 := (Nat.dvd_add_iff_right (dvd_mul_right c (p * k - 1))).mpr hdiv
  exact hc.not_ge (Nat.le_of_dvd (by decide) hone)

private theorem CoreUnimodality.no_two_gap {P : Finset ℕ}
    (hprime : ∀ r ∈ P, r.Prime) (h2 : 2 ∉ P) (hP : 1 < P.card) :
    ¬ CoreUnimodality.unimodal (CoreUnimodality.coeff P 1) := by
  intro hu
  obtain ⟨p, hp, q, hq, hpq⟩ := one_lt_card.mp hP
  wlog hlt : p < q generalizing p q
  · exact this q hq p hp hpq.symm (by omega)
  obtain ⟨k, hk, hleft, hright⟩ := CoreUnimodality.ordered_stars hprime hp hq hlt
  have hdegree : p * k - 1 < q * k - 1 := by
    have hmul := Nat.mul_lt_mul_of_pos_right hlt hk
    have hpos := Nat.mul_pos (hprime p hp).pos hk
    omega
  have hpos₁ : 0 < CoreUnimodality.coeff P 1 (p * k - 1) := by
    simpa only [one_mul, hleft] using CoreUnimodality.star_positive (c := 1) hq hP hprime
  have hpos₂ : 0 < CoreUnimodality.coeff P 1 (q * k - 1) := by
    simpa only [one_mul, hright] using CoreUnimodality.star_positive (c := 1) hp hP hprime
  have hgap := CoreUnimodality.no_gap hu (x := p * k - 1)
    (d := p * k - 1 + 1) (y := q * k - 1) (by omega) (by omega) hpos₁ hpos₂
  have h₁ := CoreUnimodality.odd_absent_two hprime h2 hpos₁
  have h₂ := CoreUnimodality.odd_absent_two hprime h2 hgap
  obtain ⟨a, ha⟩ := h₁
  obtain ⟨b, hb⟩ := h₂
  omega

private theorem CoreUnimodality.at_least_two_odd_primes {P : Finset ℕ}
    (hprime : ∀ r ∈ P, r.Prime) (h2 : 2 ∈ P) (hP : 1 < (P.erase 2).card)
    (hu : CoreUnimodality.unimodal (CoreUnimodality.coeff P 1)) : False := by
  have hc : 1 < P.card := hP.trans_le (card_erase_le)
  obtain ⟨p, hp, q, hq, hpq⟩ := one_lt_card.mp hP
  have hordered : ∀ {p q}, p ∈ P.erase 2 → q ∈ P.erase 2 → p < q → False := by
    intro p q hp hq hlt
    have hpP := mem_of_mem_erase hp
    have hqP := mem_of_mem_erase hq
    let S := (P.erase q).erase p
    let k := ∏ r ∈ S, r
    have h2S : 2 ∈ S := mem_erase.mpr ⟨(mem_erase.mp hp).1.symm,
      mem_erase.mpr ⟨(mem_erase.mp hq).1.symm, h2⟩⟩
    have hkdiv : 2 ∣ k := dvd_prod_of_mem id h2S
    have hkpos : 0 < k := prod_pos (fun r hr =>
      (hprime r (mem_of_mem_erase (mem_of_mem_erase hr))).pos)
    have hk : 2 ≤ k := Nat.le_of_dvd hkpos hkdiv
    have hleft : (∏ r ∈ P.erase q, r) = p * k := by
      have hr := prod_erase_mul (P.erase q) id (mem_erase.mpr ⟨hlt.ne, hpP⟩)
      change k * p = ∏ r ∈ P.erase q, r at hr
      rw [mul_comm] at hr
      exact hr.symm
    have hright : (∏ r ∈ P.erase p, r) = q * k := by
      have hr := prod_erase_mul (P.erase p) id (mem_erase.mpr ⟨hlt.ne', hqP⟩)
      change (∏ r ∈ (P.erase p).erase q, r) * q = ∏ r ∈ P.erase p, r at hr
      rw [erase_right_comm, mul_comm] at hr
      exact hr.symm
    have hpodd := (hprime p hpP).odd_of_ne_two (mem_erase.mp hp).1
    have hqodd := (hprime q hqP).odd_of_ne_two (mem_erase.mp hq).1
    have hdiff : p + 2 ≤ q := by
      obtain ⟨a, ha⟩ := hpodd
      obtain ⟨b, hb⟩ := hqodd
      omega
    have hmul := Nat.mul_le_mul_right k hdiff
    rw [Nat.add_mul] at hmul
    have hgap : p * k - 1 + 3 ≤ q * k - 1 := by omega
    have hpos₁ : 0 < CoreUnimodality.coeff P 1 (p * k - 1) := by
      simpa only [hleft, one_mul] using CoreUnimodality.star_positive (c := 1) hqP hc hprime
    have hpos₂ : 0 < CoreUnimodality.coeff P 1 (q * k - 1) := by
      simpa only [hright, one_mul] using CoreUnimodality.star_positive (c := 1) hpP hc hprime
    have heven₁ : Even (p * k - 1 + 1) := by
      rw [Nat.sub_add_cancel (by
        have := Nat.mul_pos (hprime p hpP).pos hkpos
        omega), even_iff_two_dvd]
      exact dvd_mul_of_dvd_right hkdiv p
    have heven₃ : Even (p * k - 1 + 3) := by
      convert heven₁.add (show Even (2 : ℕ) by decide) using 1
    have h₁ := CoreUnimodality.even_supported_two hprime h2 hc heven₁
      (CoreUnimodality.no_gap hu (by omega) (by omega) hpos₁ hpos₂)
    have h₃ := CoreUnimodality.even_supported_two hprime h2 hc heven₃
      (CoreUnimodality.no_gap hu (by omega) hgap hpos₁ hpos₂)
    omega
  rcases lt_or_gt_of_ne hpq with hlt | hlt
  · exact hordered hp hq hlt
  · exact hordered hq hp hlt

private theorem CoreUnimodality.types_singleton (p : ℕ) :
    CoreUnimodality.types {p} = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro A hA
  obtain ⟨hsub, ⟨a, ha⟩, hne⟩ := CoreUnimodality.mem_types.mp hA
  have he := mem_singleton.mp (hsub ha)
  exact hne (Subset.antisymm hsub (singleton_subset_iff.mpr (he ▸ ha)))

private theorem CoreUnimodality.singleton_unimodal (p c : ℕ) :
    CoreUnimodality.unimodal (CoreUnimodality.coeff {p} c) := by
  have hcoeff (d : ℕ) : CoreUnimodality.coeff {p} c d = if d = 0 then 1 else 0 := by
    have hempty : CoreUnimodality.maximal {p} ∅ := by
      simp [CoreUnimodality.maximal, CoreUnimodality.intersecting, CoreUnimodality.types_singleton]
    unfold CoreUnimodality.coeff
    rw [CoreUnimodality.types_singleton]
    by_cases hd : d = 0 <;> simp [filter_singleton, hd, hempty, eq_comm]
  refine ⟨0, by omega, fun d _ => ?_⟩
  rw [hcoeff, hcoeff]
  split <;> split <;> omega

private theorem CoreUnimodality.six_unimodal :
    CoreUnimodality.unimodal (CoreUnimodality.coeff (6 : ℕ).primeFactors
      (6 / ((6 : ℕ).primeFactors.prod id))) := by
  have hp : (6 : ℕ).primeFactors = {2, 3} := by decide +kernel
  have hc : 6 / ({2, 3} : Finset ℕ).prod id = 1 := by decide +kernel
  rw [hp, hc]
  have h01 : CoreUnimodality.coeff {2, 3} 1 0 ≤ CoreUnimodality.coeff {2, 3} 1 1 := by decide +kernel
  have h12 : CoreUnimodality.coeff {2, 3} 1 2 ≤ CoreUnimodality.coeff {2, 3} 1 1 := by decide +kernel
  have htypes : CoreUnimodality.types ({2, 3} : Finset ℕ) = {{2}, {3}} := by decide +kernel
  have hlarge {d : ℕ} (hd : 2 < d) : CoreUnimodality.coeff {2, 3} 1 d = 0 := by
    by_contra hz
    have hpos : 0 < CoreUnimodality.coeff {2, 3} 1 d := by omega
    obtain ⟨F, hF, hmax, hdeg⟩ := CoreUnimodality.positive_iff.mp hpos
    rw [htypes] at hF
    have hboth : ¬ (({2} : Finset ℕ) ∈ F ∧ ({3} : Finset ℕ) ∈ F) := by
      rintro ⟨h₂, h₃⟩
      exact (by decide : ¬ (({2} : Finset ℕ) ∩ {3}).Nonempty) (hmax.1 _ h₂ _ h₃)
    by_cases h₂ : ({2} : Finset ℕ) ∈ F
    · have hf : F = {{2}} := by
        apply Subset.antisymm _ (singleton_subset_iff.mpr h₂)
        intro A hA
        rcases mem_insert.mp (hF hA) with rfl | hA'
        · exact mem_singleton_self _
        · exact False.elim (hboth ⟨h₂, mem_singleton.mp hA' ▸ hA⟩)
      rw [hf, sum_singleton] at hdeg
      have hweight : 1 * (({2, 3} : Finset ℕ) \ {2}).prod (fun q => q - 1) = 2 := by decide
      omega
    · have hf : F ⊆ {{3}} := by
        intro A hA
        rcases mem_insert.mp (hF hA) with rfl | hA'
        · exact False.elim (h₂ hA)
        · exact hA'
      have hle := sum_le_sum_of_subset_of_nonneg hf
        (f := fun A => 1 * ((({2, 3} : Finset ℕ) \ A).prod fun q => q - 1))
        (fun A _ _ => Nat.zero_le _)
      rw [hdeg, sum_singleton] at hle
      have hweight : 1 * (({2, 3} : Finset ℕ) \ {3}).prod (fun q => q - 1) = 1 := by decide
      omega
  refine ⟨1, ?_, ?_⟩
  · intro d hd
    have hd0 : d = 0 := by omega
    simpa [hd0] using h01
  · intro d hd
    by_cases h : d = 1
    · simpa [h] using h12
    · rw [hlarge (by omega)]
      exact Nat.zero_le _

theorem wishpool_solution : wishpool_target_prop := by
  intro n hn
  let P := n.primeFactors
  let c := n / P.prod id
  change CoreUnimodality.unimodal _ ↔ _
  refine Iff.trans ?_ (show CoreUnimodality.unimodal (CoreUnimodality.coeff P c) ↔ _ from ?_)
  · apply iff_of_eq
    congr 1
    funext d
    unfold CoreUnimodality.coeff
    congr 1
    apply filter_congr
    intro F _
    simp only [CoreUnimodality.maximal, CoreUnimodality.intersecting,
      CoreUnimodality.types, and_assoc]
    rfl
  · have hn0 : n ≠ 0 := by omega
    have hprime : ∀ q ∈ P, q.Prime := fun _ => Nat.prime_of_mem_primeFactors
    have hfactor : c * P.prod id = n := Nat.div_mul_cancel (Nat.prod_primeFactors_dvd n)
    have hcpos : 0 < c := Nat.pos_of_ne_zero fun h => by
      rw [h, zero_mul] at hfactor
      exact hn0 hfactor.symm
    constructor
    · intro hu
      by_cases hP : 1 < P.card
      · right
        have hc : c = 1 := by
          by_contra h
          exact CoreUnimodality.radical_gt_one hprime (by omega) hP hu
        have hprod : P.prod id = n := by simpa [hc] using hfactor
        rw [hc] at hu
        have h2 : 2 ∈ P := by
          by_contra h
          exact CoreUnimodality.no_two_gap hprime h hP hu
        have hcard : (P.erase 2).card = 1 := by
          have hupper : ¬ 1 < (P.erase 2).card :=
            fun h => CoreUnimodality.at_least_two_odd_primes hprime h2 h hu
          rw [card_erase_of_mem h2] at hupper ⊢
          omega
        obtain ⟨q, hq⟩ := card_eq_one.mp hcard
        have hqmem : q ∈ P.erase 2 := by simp [hq]
        have hq2 := (mem_erase.mp hqmem).1
        have hqP := mem_of_mem_erase hqmem
        have hqodd := (hprime q hqP).odd_of_ne_two hq2
        have hqge := (hprime q hqP).two_le
        have hPpair : P = {2, q} := by
          rw [← insert_erase h2, hq]
        have hprod₂ : (∏ r ∈ P.erase 2, r) = q := by simp [hq]
        have hp₂ : 0 < CoreUnimodality.coeff P 1 (q - 1) := by
          simpa only [one_mul, hprod₂] using CoreUnimodality.star_positive (c := 1) h2 hP hprime
        have hprodq : (∏ r ∈ P.erase q, r) = 2 := by
          rw [hPpair, pair_comm, erase_insert (by simpa using hq2)]
          simp
        have hp₁ : 0 < CoreUnimodality.coeff P 1 1 := by
          simpa only [one_mul, hprodq, Nat.reduceSub] using
            CoreUnimodality.star_positive (c := 1) hqP hP hprime
        have hq3 : 3 ≤ q := by omega
        have hpos₂ := CoreUnimodality.no_gap hu (d := 2) (by omega) (by omega) hp₁ hp₂
        have he := CoreUnimodality.even_supported_two hprime h2 hP (by decide) hpos₂
        rw [hprod₂] at he
        have hqeq : q = 3 := by omega
        rw [← hprod, hPpair, hqeq]
        decide +kernel
      · left
        have hPpos : 0 < P.card := by
          apply card_pos.mpr
          refine ⟨n.minFac, Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime (by omega), Nat.minFac_dvd _, hn0⟩⟩
        obtain ⟨p, hp⟩ := card_eq_one.mp (show P.card = 1 by omega)
        have hpP : p ∈ P := by simp [hp]
        have hpow := Nat.prod_primeFactors_pow_factorization hn0
        change n = (∏ r ∈ P, r ^ n.factorization r) at hpow
        rw [hp, prod_singleton] at hpow
        exact ⟨p, n.factorization p, hprime p hpP,
          (hprime p hpP).factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hpP),
          hpow⟩
    · rintro (⟨p, e, hp, he, hne⟩ | hne)
      · have hP : P = {p} := by
          change n.primeFactors = {p}
          rw [hne, Nat.primeFactors_prime_pow he.ne' hp]
        rw [hP]
        exact CoreUnimodality.singleton_unimodal p c
      · simpa only [P, c, hne] using CoreUnimodality.six_unimodal
