import Target

-- Part 1: Soundness of feasibleLength

private lemma s3ba2_feasibleLength_sound {p s L : ℕ} (hL : 3 ≤ L)
    (h : DDMOGMinimumOrnamentCycleLength.feasibleLength p s L = true) :
    DDMOGMinimumOrnamentCycleLength.Feasible p s L := by
  unfold DDMOGMinimumOrnamentCycleLength.feasibleLength at h
  rw [List.any_eq_true] at h
  rcases h with ⟨offsets, hmem, hbody⟩
  rw [List.mem_permutations] at hmem
  rw [Bool.and_eq_true, beq_iff_eq, List.any_eq_true] at hbody
  rcases hbody with ⟨hlen, n, _, hbal⟩
  rw [List.all_eq_true] at hbal
  refine ⟨hL, n, offsets, hmem, hlen, ?_⟩
  intro a ha
  have hb := hbal a ha
  rw [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hb
  exact hb

-- Part 2: Completeness of feasibleLength

private lemma s3ba2_labelSum_eq (n : ℕ) (entries : List (ℕ × ℤ)) (w : ℤ) :
    DDMOGMinimumOrnamentCycleLength.labelSum n entries w =
      (entries.filter fun e => e.2 == w).length * n +
        ((entries.filter fun e => e.2 == w).map Prod.fst).sum := by
  unfold DDMOGMinimumOrnamentCycleLength.labelSum
  induction entries with
  | nil => simp
  | cons hd tl ih =>
    by_cases h : (hd.2 == w) = true
    · simp only [List.filter_cons, h, ↓reduceIte, List.map_cons, List.sum_cons, List.length_cons]
      rw [ih, Nat.add_mul, Nat.one_mul]
      omega
    · have hf : (hd.2 == w) = false := Bool.eq_false_iff.mpr h
      simp only [List.filter_cons, hf, Bool.false_eq_true, ↓reduceIte]
      exact ih

private lemma s3ba2_mem_offsets_le {m : ℕ} {offsets : List ℕ}
    (hperm : offsets.Perm (List.range' 1 m)) {x : ℕ} (hx : x ∈ offsets) : x ≤ m := by
  rw [hperm.mem_iff, List.mem_range'] at hx
  rcases hx with ⟨i, hi, rfl⟩
  omega

private lemma s3ba2_getD_le {m : ℕ} {offsets : List ℕ}
    (hperm : offsets.Perm (List.range' 1 m)) (idx : ℕ) :
    offsets[idx]?.getD 0 ≤ m := by
  by_cases h : idx < offsets.length
  · rw [List.getElem?_eq_getElem h, Option.getD_some]
    exact s3ba2_mem_offsets_le hperm (List.getElem_mem h)
  · rw [List.getElem?_eq_none (Nat.le_of_not_lt h), Option.getD_none]
    exact Nat.zero_le m

private lemma s3ba2_entry_fst_le {m L : ℕ} {offsets : List ℕ}
    (hperm : offsets.Perm (List.range' 1 m)) {e : ℕ × ℤ}
    (he : e ∈ DDMOGMinimumOrnamentCycleLength.cycleEntries L offsets) : e.1 ≤ m := by
  unfold DDMOGMinimumOrnamentCycleLength.cycleEntries at he
  rw [List.mem_map] at he
  rcases he with ⟨i, _, rfl⟩
  exact s3ba2_getD_le hperm i

private lemma s3ba2_entry_snd_natAbs_le {m L : ℕ} {offsets : List ℕ}
    (hperm : offsets.Perm (List.range' 1 m)) {e : ℕ × ℤ}
    (he : e ∈ DDMOGMinimumOrnamentCycleLength.cycleEntries L offsets) : e.2.natAbs ≤ m := by
  unfold DDMOGMinimumOrnamentCycleLength.cycleEntries at he
  rw [List.mem_map] at he
  rcases he with ⟨i, _, rfl⟩
  dsimp only
  have h1 := s3ba2_getD_le hperm ((i / L) * L + (i % L + L - 1) % L)
  have h2 := s3ba2_getD_le hperm ((i / L) * L + (i % L + 1) % L)
  omega

private lemma s3ba2_sum_map_fst_le {m : ℕ} (l : List (ℕ × ℤ))
    (hbound : ∀ e ∈ l, e.1 ≤ m) : (l.map Prod.fst).sum ≤ l.length * m := by
  induction l with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have h1 := hbound hd List.mem_cons_self
    have h2 := ih (fun e he => hbound e (List.mem_cons_of_mem hd he))
    have hmul : (tl.length + 1) * m = tl.length * m + m := by rw [Nat.add_mul, Nat.one_mul]
    omega

private lemma s3ba2_filter_sum_le {m L : ℕ} {offsets : List ℕ}
    (hperm : offsets.Perm (List.range' 1 m)) (q : ℕ × ℤ → Bool) :
    (((DDMOGMinimumOrnamentCycleLength.cycleEntries L offsets).filter q).map Prod.fst).sum ≤
      m * m := by
  set entries := DDMOGMinimumOrnamentCycleLength.cycleEntries L offsets
  have h1 : ((entries.filter q).map Prod.fst).sum ≤ (entries.filter q).length * m :=
    s3ba2_sum_map_fst_le (entries.filter q) (fun e he =>
      s3ba2_entry_fst_le hperm (List.mem_of_mem_filter he))
  have h2 : (entries.filter q).length ≤ entries.length := List.length_filter_le q entries
  have h3 : entries.length = m := by
    simp only [entries, DDMOGMinimumOrnamentCycleLength.cycleEntries, List.length_map,
      List.length_range, hperm.length_eq, List.length_range']
  have h4 : (entries.filter q).length * m ≤ m * m := Nat.mul_le_mul_right m (h3 ▸ h2)
  exact Nat.le_trans h1 h4

private lemma s3ba2_site_le {m L : ℕ} {offsets : List ℕ}
    (hperm : offsets.Perm (List.range' 1 m)) {a : ℕ}
    (ha : a ∈ DDMOGMinimumOrnamentCycleLength.attachmentLabels
      (DDMOGMinimumOrnamentCycleLength.cycleEntries L offsets)) : a ≤ m := by
  unfold DDMOGMinimumOrnamentCycleLength.attachmentLabels at ha
  have h1 := List.mem_eraseDups.mp ha
  rw [List.mem_filter, List.mem_map] at h1
  rcases h1.1 with ⟨e, he, rfl⟩
  exact s3ba2_entry_snd_natAbs_le hperm he

private lemma s3ba2_feasibleLength_complete {p s K : ℕ} (hp : 0 < p)
    (h : DDMOGMinimumOrnamentCycleLength.Feasible p s K) :
    DDMOGMinimumOrnamentCycleLength.feasibleLength p s K = true := by
  rcases h with ⟨hK, n, offsets, hperm, hlen, hbal⟩
  unfold DDMOGMinimumOrnamentCycleLength.feasibleLength
  rw [List.any_eq_true]
  refine ⟨offsets, List.mem_permutations.mpr hperm, ?_⟩
  rw [Bool.and_eq_true, beq_iff_eq, List.any_eq_true]
  refine ⟨hlen, ?_⟩
  set m := p * K
  set entries := DDMOGMinimumOrnamentCycleLength.cycleEntries K offsets
  set sites := DDMOGMinimumOrnamentCycleLength.attachmentLabels entries
  have hm_pos : 0 < m := Nat.mul_pos hp (by omega)
  by_cases hdiff : ∃ a ∈ sites,
      (entries.filter fun e => e.2 == (a : ℤ)).length ≠
        (entries.filter fun e => e.2 == -(a : ℤ)).length
  · rcases hdiff with ⟨a, ha, hne⟩
    have hba := (hbal a ha).2
    rw [s3ba2_labelSum_eq, s3ba2_labelSum_eq] at hba
    have hsp := s3ba2_filter_sum_le (L := K) hperm (fun e => e.2 == (a : ℤ))
    have hsm := s3ba2_filter_sum_le (L := K) hperm (fun e => e.2 == -(a : ℤ))
    set cp := (entries.filter fun e => e.2 == (a : ℤ)).length
    set cm := (entries.filter fun e => e.2 == -(a : ℤ)).length
    have hn_le : n ≤ m * m := by
      rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
      · have h1 : (cm - cp) * n ≤ ((entries.filter fun e => e.2 == (a : ℤ)).map Prod.fst).sum := by
          rw [Nat.sub_mul]
          omega
        have h2 : n ≤ (cm - cp) * n := Nat.le_mul_of_pos_left n (by omega)
        exact Nat.le_trans h2 (Nat.le_trans h1 hsp)
      · have h1 : (cp - cm) * n ≤ ((entries.filter fun e => e.2 == -(a : ℤ)).map Prod.fst).sum := by
          rw [Nat.sub_mul]
          omega
        have h2 : n ≤ (cp - cm) * n := Nat.le_mul_of_pos_left n (by omega)
        exact Nat.le_trans h2 (Nat.le_trans h1 hsm)
    refine ⟨n, List.mem_range.mpr (Nat.lt_succ_of_le hn_le), ?_⟩
    rw [List.all_eq_true]
    intro b hb
    rw [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
    exact hbal b hb
  · push Not at hdiff
    have hm_le : m ≤ m * m := Nat.le_mul_of_pos_left m hm_pos
    refine ⟨m, List.mem_range.mpr (Nat.lt_succ_of_le hm_le), ?_⟩
    rw [List.all_eq_true]
    intro b hb
    rw [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
    refine ⟨s3ba2_site_le hperm hb, ?_⟩
    have hba := (hbal b hb).2
    have hce := hdiff b hb
    rw [s3ba2_labelSum_eq, s3ba2_labelSum_eq] at hba ⊢
    rw [hce] at hba ⊢
    omega

-- Part 3: Explicit construction proving Feasible p s (4 * s) for all p > 0, s > 0

private def s3ba2_E (s k : ℕ) : ℕ :=
  if k < s then
    if k % 2 = 0 then k else 2 * s - 1 - k
  else
    if (k - s) % 2 = 0 then 2 * s - 1 - (k - s) else k - s

private lemma s3ba2_E_lt {s k : ℕ} (hk : k < 2 * s) : s3ba2_E s k < 2 * s := by
  unfold s3ba2_E
  split_ifs <;> omega

private lemma s3ba2_E_add_s {s k : ℕ} (hk : k < s) :
    s3ba2_E s (k + s) = 2 * s - 1 - s3ba2_E s k := by
  unfold s3ba2_E
  have h1 : ¬ (k + s < s) := by omega
  have h2 : k + s - s = k := by omega
  simp only [hk, ↓reduceIte, h1, h2]
  split_ifs <;> omega

private lemma s3ba2_E_inj {s k1 k2 : ℕ} (hk1 : k1 < 2 * s) (hk2 : k2 < 2 * s)
    (heq : s3ba2_E s k1 = s3ba2_E s k2) : k1 = k2 := by
  unfold s3ba2_E at heq
  split_ifs at heq <;> omega

private def s3ba2_offset (s i : ℕ) : ℕ :=
  let L := 4 * s
  let c := i / L
  let pos := i % L
  let k := pos / 2
  if pos % 2 = 0 then
    c * L + 2 * s3ba2_E s k + 1
  else
    c * L + L - 2 * s3ba2_E s (2 * s - 1 - k)

private def s3ba2_offsets (p s : ℕ) : List ℕ :=
  (List.range (p * (4 * s))).map (s3ba2_offset s)

private lemma s3ba2_offset_bounds {p s i : ℕ} (hs : 0 < s) (hi : i < p * (4 * s)) :
    1 ≤ s3ba2_offset s i ∧ s3ba2_offset s i ≤ p * (4 * s) := by
  unfold s3ba2_offset
  dsimp only
  have hL : 0 < 4 * s := by omega
  have hc : i / (4 * s) < p := (Nat.div_lt_iff_lt_mul hL).mpr hi
  have hpos : i % (4 * s) < 4 * s := Nat.mod_lt i hL
  have hk : (i % (4 * s)) / 2 < 2 * s := by omega
  have hk' : 2 * s - 1 - (i % (4 * s)) / 2 < 2 * s := by omega
  have hE1 := s3ba2_E_lt hk
  have hE2 := s3ba2_E_lt hk'
  have hcmul : (i / (4 * s) + 1) * (4 * s) ≤ p * (4 * s) := Nat.mul_le_mul_right (4 * s) hc
  have hcmul' : i / (4 * s) * (4 * s) + 4 * s ≤ p * (4 * s) := by
    rwa [Nat.add_mul, Nat.one_mul] at hcmul
  split_ifs <;> omega

private lemma s3ba2_offset_div_and_parity {s i : ℕ} (hs : 0 < s) :
    (s3ba2_offset s i - 1) / (4 * s) = i / (4 * s) ∧
      s3ba2_offset s i % 2 = (if (i % (4 * s)) % 2 = 0 then 1 else 0) := by
  unfold s3ba2_offset
  dsimp only
  have hL : 0 < 4 * s := by omega
  have hpos : i % (4 * s) < 4 * s := Nat.mod_lt i hL
  have hk : (i % (4 * s)) / 2 < 2 * s := by omega
  have hk' : 2 * s - 1 - (i % (4 * s)) / 2 < 2 * s := by omega
  have hE1 := s3ba2_E_lt hk
  have hE2 := s3ba2_E_lt hk'
  have hev : (i / (4 * s) * (4 * s)) % 2 = 0 := by
    have h4 : 4 * s = 2 * (2 * s) := by omega
    rw [h4, ← Nat.mul_assoc, Nat.mul_comm (i / (2 * (2 * s))) 2, Nat.mul_assoc, Nat.mul_mod_right]
  split_ifs with hp
  · constructor
    · have hsub : i / (4 * s) * (4 * s) + 2 * s3ba2_E s (i % (4 * s) / 2) + 1 - 1 =
          2 * s3ba2_E s (i % (4 * s) / 2) + i / (4 * s) * (4 * s) := by omega
      rw [hsub, Nat.add_mul_div_right _ _ hL, Nat.div_eq_of_lt (by omega), Nat.zero_add]
    · omega
  · constructor
    · have hsub : i / (4 * s) * (4 * s) + 4 * s - 2 * s3ba2_E s (2 * s - 1 - i % (4 * s) / 2) - 1 =
          (4 * s - 2 * s3ba2_E s (2 * s - 1 - i % (4 * s) / 2) - 1) + i / (4 * s) * (4 * s) := by omega
      rw [hsub, Nat.add_mul_div_right _ _ hL, Nat.div_eq_of_lt (by omega), Nat.zero_add]
    · omega

private lemma s3ba2_offset_inj {s i1 i2 : ℕ} (hs : 0 < s)
    (heq : s3ba2_offset s i1 = s3ba2_offset s i2) : i1 = i2 := by
  have h1 := s3ba2_offset_div_and_parity (i := i1) hs
  have h2 := s3ba2_offset_div_and_parity (i := i2) hs
  have hc : i1 / (4 * s) = i2 / (4 * s) := by rw [← h1.1, ← h2.1, heq]
  have hpar : ((i1 % (4 * s)) % 2 = 0) ↔ ((i2 % (4 * s)) % 2 = 0) := by
    have hp : (if (i1 % (4 * s)) % 2 = 0 then 1 else 0) =
              (if (i2 % (4 * s)) % 2 = 0 then 1 else 0) := by
      rw [← h1.2, ← h2.2, heq]
    split_ifs at hp <;> simp_all
  have hL : 0 < 4 * s := by omega
  have hp1 : i1 % (4 * s) < 4 * s := Nat.mod_lt i1 hL
  have hp2 : i2 % (4 * s) < 4 * s := Nat.mod_lt i2 hL
  have hk1 : (i1 % (4 * s)) / 2 < 2 * s := by omega
  have hk2 : (i2 % (4 * s)) / 2 < 2 * s := by omega
  have hd1 : i1 = 4 * s * (i1 / (4 * s)) + i1 % (4 * s) := (Nat.div_add_mod i1 (4 * s)).symm
  have hd2 : i2 = 4 * s * (i2 / (4 * s)) + i2 % (4 * s) := (Nat.div_add_mod i2 (4 * s)).symm
  unfold s3ba2_offset at heq
  dsimp only at heq
  rw [hc] at heq
  by_cases h0 : (i1 % (4 * s)) % 2 = 0
  · have h0' : (i2 % (4 * s)) % 2 = 0 := hpar.mp h0
    simp only [h0, h0', ↓reduceIte] at heq
    have hEeq : s3ba2_E s ((i1 % (4 * s)) / 2) = s3ba2_E s ((i2 % (4 * s)) / 2) := by omega
    have hkeq := s3ba2_E_inj hk1 hk2 hEeq
    have hmod : i1 % (4 * s) = i2 % (4 * s) := by omega
    rw [hd1, hd2, hc, hmod]
  · have h0' : ¬ ((i2 % (4 * s)) % 2 = 0) := fun h => h0 (hpar.mpr h)
    simp only [h0, h0', ↓reduceIte] at heq
    have hk1' : 2 * s - 1 - (i1 % (4 * s)) / 2 < 2 * s := by omega
    have hk2' : 2 * s - 1 - (i2 % (4 * s)) / 2 < 2 * s := by omega
    have hE1 := s3ba2_E_lt hk1'
    have hE2 := s3ba2_E_lt hk2'
    have hEeq : s3ba2_E s (2 * s - 1 - (i1 % (4 * s)) / 2) =
                s3ba2_E s (2 * s - 1 - (i2 % (4 * s)) / 2) := by omega
    have hkeq := s3ba2_E_inj hk1' hk2' hEeq
    have hmod : i1 % (4 * s) = i2 % (4 * s) := by omega
    rw [hd1, hd2, hc, hmod]

private lemma s3ba2_offsets_perm {p s : ℕ} (hs : 0 < s) :
    (s3ba2_offsets p s).Perm (List.range' 1 (p * (4 * s))) := by
  have hnd1 : (s3ba2_offsets p s).Nodup := by
    unfold s3ba2_offsets
    exact List.Nodup.map (fun _ _ h => s3ba2_offset_inj hs h) List.nodup_range
  have hnd2 : (List.range' 1 (p * (4 * s))).Nodup := List.nodup_range'
  have hsub : ∀ x ∈ s3ba2_offsets p s, x ∈ List.range' 1 (p * (4 * s)) := by
    intro x hx
    unfold s3ba2_offsets at hx
    rw [List.mem_map] at hx
    rcases hx with ⟨i, hi, rfl⟩
    rw [List.mem_range] at hi
    have hb := s3ba2_offset_bounds hs hi
    rw [List.mem_range']
    exact ⟨s3ba2_offset s i - 1, by omega, by omega⟩
  have hlen : (s3ba2_offsets p s).length = (List.range' 1 (p * (4 * s))).length := by
    simp [s3ba2_offsets]
  have hsub_fin : (s3ba2_offsets p s).toFinset ⊆ (List.range' 1 (p * (4 * s))).toFinset := by
    intro x hx
    rw [List.mem_toFinset] at hx ⊢
    exact hsub x hx
  have hcard : (s3ba2_offsets p s).toFinset.card = (List.range' 1 (p * (4 * s))).toFinset.card := by
    rw [List.toFinset_card_of_nodup hnd1, List.toFinset_card_of_nodup hnd2, hlen]
  have heq_fin : (s3ba2_offsets p s).toFinset = (List.range' 1 (p * (4 * s))).toFinset :=
    Finset.eq_of_subset_of_card_le hsub_fin (le_of_eq hcard.symm)
  rw [List.perm_ext_iff_of_nodup hnd1 hnd2]
  intro x
  rw [← List.mem_toFinset, ← List.mem_toFinset, heq_fin]

private def s3ba2_diff (s j : ℕ) : ℤ :=
  2 * (s3ba2_E s j : ℤ) - 2 * (s3ba2_E s ((j + 1) % (2 * s)) : ℤ)

private lemma s3ba2_diff_add_s {s j : ℕ} (hj : j < s) :
    s3ba2_diff s (j + s) = - s3ba2_diff s j := by
  unfold s3ba2_diff
  have hE1 : s3ba2_E s (j + s) = 2 * s - 1 - s3ba2_E s j := s3ba2_E_add_s hj
  have hlt1 : s3ba2_E s j < 2 * s := s3ba2_E_lt (by omega)
  by_cases hlast : j + 1 < s
  · have hm1 : (j + 1) % (2 * s) = j + 1 := Nat.mod_eq_of_lt (by omega)
    have hm2 : (j + s + 1) % (2 * s) = (j + 1) + s := by
      have : j + s + 1 = (j + 1) + s := by omega
      rw [this, Nat.mod_eq_of_lt (by omega)]
    rw [hm1, hm2, hE1, s3ba2_E_add_s hlast]
    have hlt2 : s3ba2_E s (j + 1) < 2 * s := s3ba2_E_lt (by omega)
    omega
  · have hjeq : j + 1 = s := by omega
    have hm1 : (j + 1) % (2 * s) = 0 + s := by
      rw [hjeq, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
    have hm2 : (j + s + 1) % (2 * s) = 0 := by
      have : j + s + 1 = 2 * s := by omega
      rw [this, Nat.mod_self]
    rw [hm1, hm2, hE1, s3ba2_E_add_s (by omega)]
    have hlt2 : s3ba2_E s 0 < 2 * s := s3ba2_E_lt (by omega)
    omega

private lemma s3ba2_diff_natAbs_lt {s j : ℕ} (hj : j + 1 < s) :
    (s3ba2_diff s j).natAbs = 4 * (s - 1 - j) := by
  unfold s3ba2_diff
  have hm : (j + 1) % (2 * s) = j + 1 := Nat.mod_eq_of_lt (by omega)
  rw [hm]
  unfold s3ba2_E
  have hj1 : j < s := by omega
  simp only [hj1, hj, ↓reduceIte]
  split_ifs <;> omega

private lemma s3ba2_diff_natAbs_last {s : ℕ} (hs : 0 < s) :
    (s3ba2_diff s (s - 1)).natAbs = if s % 2 = 1 then 2 * s else 2 * (s - 1) := by
  unfold s3ba2_diff
  have hm : (s - 1 + 1) % (2 * s) = s := by
    have : s - 1 + 1 = s := by omega
    rw [this, Nat.mod_eq_of_lt (by omega)]
  rw [hm]
  unfold s3ba2_E
  have h1 : s - 1 < s := by omega
  have h2 : ¬ (s < s) := Nat.lt_irrefl s
  have h3 : s - s = 0 := Nat.sub_self s
  simp only [h1, h2, h3, ↓reduceIte]
  split_ifs <;> omega

private lemma s3ba2_diff_ne_zero {s j : ℕ} (hs : 0 < s) (hj : j < 2 * s) :
    s3ba2_diff s j ≠ 0 := by
  by_cases h1 : j < s
  · by_cases h2 : j + 1 < s
    · have ha := s3ba2_diff_natAbs_lt h2
      omega
    · have hjeq : j = s - 1 := by omega
      rw [hjeq]
      have ha := s3ba2_diff_natAbs_last hs
      split_ifs at ha <;> omega
  · have hj' : j - s < s := by omega
    have heq : j = (j - s) + s := by omega
    rw [heq, s3ba2_diff_add_s hj']
    by_cases h2 : j - s + 1 < s
    · have ha := s3ba2_diff_natAbs_lt h2
      omega
    · have hjeq : j - s = s - 1 := by omega
      rw [hjeq]
      have ha := s3ba2_diff_natAbs_last hs
      split_ifs at ha <;> omega

private lemma s3ba2_diff_natAbs_inj {s j1 j2 : ℕ} (hs : 0 < s) (hj1 : j1 < s) (hj2 : j2 < s)
    (heq : (s3ba2_diff s j1).natAbs = (s3ba2_diff s j2).natAbs) : j1 = j2 := by
  by_cases h1 : j1 + 1 < s
  · by_cases h2 : j2 + 1 < s
    · rw [s3ba2_diff_natAbs_lt h1, s3ba2_diff_natAbs_lt h2] at heq
      omega
    · have h2eq : j2 = s - 1 := by omega
      rw [h2eq, s3ba2_diff_natAbs_lt h1, s3ba2_diff_natAbs_last hs] at heq
      split_ifs at heq <;> omega
  · have h1eq : j1 = s - 1 := by omega
    by_cases h2 : j2 + 1 < s
    · rw [h1eq, s3ba2_diff_natAbs_last hs, s3ba2_diff_natAbs_lt h2] at heq
      split_ifs at heq <;> omega
    · omega

private lemma s3ba2_diff_natAbs_le {s j : ℕ} (hs : 0 < s) (hj : j < 2 * s) :
    (s3ba2_diff s j).natAbs ≤ 4 * s := by
  unfold s3ba2_diff
  have h1 := s3ba2_E_lt hj
  have h2 := s3ba2_E_lt (Nat.mod_lt (j + 1) (by omega : 0 < 2 * s))
  omega

private lemma s3ba2_cycleEntry_at {p s i : ℕ} (hs : 0 < s) (hi : i < p * (4 * s)) :
    (DDMOGMinimumOrnamentCycleLength.cycleEntries (4 * s) (s3ba2_offsets p s))[i]? =
      some (s3ba2_offset s i,
        if (i % (4 * s)) % 2 = 0 then
          s3ba2_diff s (2 * s - 1 - (i % (4 * s)) / 2)
        else
          s3ba2_diff s ((i % (4 * s)) / 2)) := by
  have hL : 0 < 4 * s := by omega
  have hlen : (s3ba2_offsets p s).length = p * (4 * s) := by simp [s3ba2_offsets]
  unfold DDMOGMinimumOrnamentCycleLength.cycleEntries
  rw [List.getElem?_map, List.getElem?_range (by omega)]
  simp only [Option.map_some, Option.some.injEq]
  have hpred_lt : (i / (4 * s)) * (4 * s) + (i % (4 * s) + 4 * s - 1) % (4 * s) < p * (4 * s) := by
    have hc : i / (4 * s) < p := (Nat.div_lt_iff_lt_mul hL).mpr hi
    have h1 : (i / (4 * s) + 1) * (4 * s) ≤ p * (4 * s) := Nat.mul_le_mul_right (4 * s) hc
    have h2 : (i % (4 * s) + 4 * s - 1) % (4 * s) < 4 * s := Nat.mod_lt _ hL
    rw [Nat.add_mul, Nat.one_mul] at h1
    omega
  have hsucc_lt : (i / (4 * s)) * (4 * s) + (i % (4 * s) + 1) % (4 * s) < p * (4 * s) := by
    have hc : i / (4 * s) < p := (Nat.div_lt_iff_lt_mul hL).mpr hi
    have h1 : (i / (4 * s) + 1) * (4 * s) ≤ p * (4 * s) := Nat.mul_le_mul_right (4 * s) hc
    have h2 : (i % (4 * s) + 1) % (4 * s) < 4 * s := Nat.mod_lt _ hL
    rw [Nat.add_mul, Nat.one_mul] at h1
    omega
  have hget : ∀ idx < p * (4 * s), (s3ba2_offsets p s)[idx]?.getD 0 = s3ba2_offset s idx := by
    intro idx hidx
    unfold s3ba2_offsets
    rw [List.getElem?_map, List.getElem?_range hidx]
    rfl
  rw [hget i hi, hget _ hpred_lt, hget _ hsucc_lt]
  refine Prod.ext rfl ?_
  set c := i / (4 * s)
  set pos := i % (4 * s)
  set k := pos / 2
  have hpos : pos < 4 * s := Nat.mod_lt i hL
  have hk : k < 2 * s := by omega
  have hdiv_add : ∀ r < 4 * s, (c * (4 * s) + r) / (4 * s) = c ∧ (c * (4 * s) + r) % (4 * s) = r := by
    intro r hr
    constructor
    · rw [Nat.add_comm, Nat.add_mul_div_right _ _ hL, Nat.div_eq_of_lt hr, Nat.zero_add]
    · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr]
  by_cases hpar : pos % 2 = 0
  · simp only [hpar, ↓reduceIte]
    have hp_r : (pos + 4 * s - 1) % (4 * s) = if pos = 0 then 4 * s - 1 else pos - 1 := by
      split_ifs with hz
      · rw [hz, Nat.zero_add]; exact Nat.mod_eq_of_lt (by omega)
      · have : pos + 4 * s - 1 = (pos - 1) + 4 * s := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    have hs_r : (pos + 1) % (4 * s) = pos + 1 := Nat.mod_eq_of_lt (by omega)
    have hpd := hdiv_add ((pos + 4 * s - 1) % (4 * s)) (Nat.mod_lt _ hL)
    have hsd := hdiv_add ((pos + 1) % (4 * s)) (Nat.mod_lt _ hL)
    unfold s3ba2_offset
    dsimp only
    rw [hpd.1, hpd.2, hsd.1, hsd.2, hp_r, hs_r]
    have hne1 : ¬ ((if pos = 0 then 4 * s - 1 else pos - 1) % 2 = 0) := by split_ifs <;> omega
    have hne2 : ¬ ((pos + 1) % 2 = 0) := by omega
    simp only [hne1, hne2, ↓reduceIte]
    have hk_s : (pos + 1) / 2 = k := by omega
    have hk_p : 2 * s - 1 - (if pos = 0 then 4 * s - 1 else pos - 1) / 2 =
        (2 * s - 1 - k + 1) % (2 * s) := by
      split_ifs with hz
      · have hk0 : k = 0 := by omega
        rw [hk0]
        have h1 : (4 * s - 1) / 2 = 2 * s - 1 := by omega
        have h2 : 2 * s - 1 - 0 + 1 = 2 * s := by omega
        rw [h1, h2, Nat.mod_self]
        omega
      · have h1 : (pos - 1) / 2 = k - 1 := by omega
        rw [h1]
        have h2 : 2 * s - 1 - (k - 1) = 2 * s - 1 - k + 1 := by omega
        rw [h2, Nat.mod_eq_of_lt (by omega)]
    rw [hk_s, hk_p]
    unfold s3ba2_diff
    have hE1 := s3ba2_E_lt (show 2 * s - 1 - k < 2 * s by omega)
    have hE2 := s3ba2_E_lt (Nat.mod_lt (2 * s - 1 - k + 1) (by omega : 0 < 2 * s))
    omega
  · simp only [hpar, ↓reduceIte]
    have hp_r : (pos + 4 * s - 1) % (4 * s) = pos - 1 := by
      have : pos + 4 * s - 1 = (pos - 1) + 4 * s := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    have hs_r : (pos + 1) % (4 * s) = if pos + 1 = 4 * s then 0 else pos + 1 := by
      split_ifs with hl
      · rw [hl, Nat.mod_self]
      · exact Nat.mod_eq_of_lt (by omega)
    have hpd := hdiv_add ((pos + 4 * s - 1) % (4 * s)) (Nat.mod_lt _ hL)
    have hsd := hdiv_add ((pos + 1) % (4 * s)) (Nat.mod_lt _ hL)
    unfold s3ba2_offset
    dsimp only
    rw [hpd.1, hpd.2, hsd.1, hsd.2, hp_r, hs_r]
    have he1 : (pos - 1) % 2 = 0 := by omega
    have he2 : (if pos + 1 = 4 * s then 0 else pos + 1) % 2 = 0 := by split_ifs <;> omega
    simp only [he1, he2, ↓reduceIte]
    have hk_p : (pos - 1) / 2 = k := by omega
    have hk_s : (if pos + 1 = 4 * s then 0 else pos + 1) / 2 = (k + 1) % (2 * s) := by
      split_ifs with hl
      · have hkl : k + 1 = 2 * s := by omega
        rw [hkl, Nat.mod_self]
      · have h1 : (pos + 1) / 2 = k + 1 := by omega
        rw [h1, Nat.mod_eq_of_lt (by omega)]
    rw [hk_p, hk_s]
    unfold s3ba2_diff
    omega

private lemma s3ba2_eraseDups_loop_nodup (l acc : List ℕ) (hacc : acc.Nodup) :
    (List.eraseDupsBy.loop (· == ·) l acc).Nodup := by
  induction l generalizing acc with
  | nil =>
    exact List.nodup_reverse.mpr hacc
  | cons a as ih =>
    unfold List.eraseDupsBy.loop
    by_cases h : acc.any (fun b => a == b) = true
    · simp only [h]
      exact ih acc hacc
    · have hf : acc.any (fun b => a == b) = false := Bool.eq_false_iff.mpr h
      simp only [hf]
      refine ih (a :: acc) (List.nodup_cons.mpr ⟨?_, hacc⟩)
      intro hmem
      have : acc.any (fun b => a == b) = true := List.any_eq_true.mpr ⟨a, hmem, beq_self_eq_true a⟩
      exact h this

private lemma s3ba2_eraseDups_nodup (l : List ℕ) : l.eraseDups.Nodup :=
  s3ba2_eraseDups_loop_nodup l [] List.nodup_nil

private lemma s3ba2_sites_length {p s : ℕ} (hp : 0 < p) (hs : 0 < s) :
    (DDMOGMinimumOrnamentCycleLength.attachmentLabels
      (DDMOGMinimumOrnamentCycleLength.cycleEntries (4 * s) (s3ba2_offsets p s))).length = s := by
  set L := 4 * s
  set entries := DDMOGMinimumOrnamentCycleLength.cycleEntries L (s3ba2_offsets p s)
  set sites := DDMOGMinimumOrnamentCycleLength.attachmentLabels entries
  have hnd_sites : sites.Nodup := s3ba2_eraseDups_nodup _
  set target := (List.range s).map fun j => (s3ba2_diff s j).natAbs
  have hnd_target : target.Nodup := by
    refine List.Nodup.map_on ?_ List.nodup_range
    intro j1 hj1 j2 hj2 heq
    rw [List.mem_range] at hj1 hj2
    exact s3ba2_diff_natAbs_inj hs hj1 hj2 heq
  have hlen_entries : entries.length = p * L := by
    simp [entries, DDMOGMinimumOrnamentCycleLength.cycleEntries, s3ba2_offsets, L]
  have hmem_iff : ∀ a, a ∈ sites ↔ a ∈ target := by
    intro a
    constructor
    · intro ha
      unfold sites DDMOGMinimumOrnamentCycleLength.attachmentLabels at ha
      have h1 := List.mem_eraseDups.mp ha
      rw [List.mem_filter, List.mem_map] at h1
      rcases h1.1 with ⟨e, he, rfl⟩
      rw [List.mem_iff_getElem?] at he
      rcases he with ⟨i, hi⟩
      have hilt : i < p * L := by
        by_contra hge
        have : entries[i]? = none := List.getElem?_eq_none (by omega)
        rw [this] at hi
        cases hi
      have hci := s3ba2_cycleEntry_at hs hilt
      rw [hci, Option.some.injEq] at hi
      subst hi
      dsimp only
      have hk : (i % L) / 2 < 2 * s := by
        have : i % L < L := Nat.mod_lt i (by omega)
        omega
      have hnat_mem : ∀ j < 2 * s, (s3ba2_diff s j).natAbs ∈ target := by
        intro j hj
        by_cases hjs : j < s
        · exact List.mem_map.mpr ⟨j, List.mem_range.mpr hjs, rfl⟩
        · have hj' : j - s < s := by omega
          have heq : j = (j - s) + s := by omega
          rw [heq, s3ba2_diff_add_s hj', Int.natAbs_neg]
          exact List.mem_map.mpr ⟨j - s, List.mem_range.mpr hj', rfl⟩
      split_ifs
      · exact hnat_mem _ (by omega)
      · exact hnat_mem _ hk
    · intro ha
      rw [List.mem_map] at ha
      rcases ha with ⟨j, hj, rfl⟩
      rw [List.mem_range] at hj
      unfold sites DDMOGMinimumOrnamentCycleLength.attachmentLabels
      rw [List.mem_eraseDups, List.mem_filter, List.mem_map]
      refine ⟨⟨(s3ba2_offset s (2 * j + 1), s3ba2_diff s j), ?_, rfl⟩, ?_⟩
      · have hi : 2 * j + 1 < p * L := by
          have h1 : 1 * L ≤ p * L := Nat.mul_le_mul_right L hp
          omega
        have hci := s3ba2_cycleEntry_at hs hi
        have hmod : (2 * j + 1) % (4 * s) = 2 * j + 1 := Nat.mod_eq_of_lt (by omega)
        have hpar : ¬ ((2 * j + 1) % 2 = 0) := by omega
        have hdiv : (2 * j + 1) / 2 = j := by omega
        simp only [hmod, hpar, ↓reduceIte, hdiv] at hci
        exact List.mem_iff_getElem?.mpr ⟨2 * j + 1, hci⟩
      · simp only [bne_iff_ne, ne_eq, Int.natAbs_eq_zero]
        exact s3ba2_diff_ne_zero hs (by omega)
  have hperm : sites.Perm target := (List.perm_ext_iff_of_nodup hnd_sites hnd_target).mpr hmem_iff
  rw [hperm.length_eq]
  simp [target]

private lemma s3ba2_list_sum_range (m : ℕ) (f : ℕ → ℕ) :
    ((List.range m).map f).sum = ∑ i ∈ Finset.range m, f i := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
        Finset.sum_range_succ, ih]

private lemma s3ba2_labelSum_eq_sum_range {p s n : ℕ} (hs : 0 < s) (w : ℤ) :
    DDMOGMinimumOrnamentCycleLength.labelSum n
      (DDMOGMinimumOrnamentCycleLength.cycleEntries (4 * s) (s3ba2_offsets p s)) w =
      ∑ i ∈ Finset.range (p * (4 * s)),
        if (if (i % (4 * s)) % 2 = 0 then
              s3ba2_diff s (2 * s - 1 - (i % (4 * s)) / 2)
            else
              s3ba2_diff s ((i % (4 * s)) / 2)) = w
        then n + s3ba2_offset s i else 0 := by
  set L := 4 * s
  set entries := DDMOGMinimumOrnamentCycleLength.cycleEntries L (s3ba2_offsets p s)
  have hlen : entries.length = p * L := by
    simp [entries, DDMOGMinimumOrnamentCycleLength.cycleEntries, s3ba2_offsets, L]
  have hgen : ∀ (l : List (ℕ × ℤ)),
      DDMOGMinimumOrnamentCycleLength.labelSum n l w =
        (l.map fun e => if e.2 = w then n + e.1 else 0).sum := by
    intro l
    unfold DDMOGMinimumOrnamentCycleLength.labelSum
    induction l with
    | nil => simp
    | cons hd tl ih =>
      by_cases h : hd.2 = w
      · have hb : (hd.2 == w) = true := beq_iff_eq.mpr h
        rw [List.filter_cons, hb]
        simp only [↓reduceIte, List.map_cons, List.sum_cons, h]
        rw [ih]
      · have hb : (hd.2 == w) = false := beq_eq_false_iff_ne.mpr h
        rw [List.filter_cons, hb]
        simp only [Bool.false_eq_true, ↓reduceIte, List.map_cons, List.sum_cons, h, Nat.zero_add]
        exact ih
  rw [hgen]
  have hmap : (entries.map fun e => if e.2 = w then n + e.1 else 0) =
      (List.range (p * L)).map fun i =>
        if (if (i % L) % 2 = 0 then
              s3ba2_diff s (2 * s - 1 - (i % L) / 2)
            else
              s3ba2_diff s ((i % L) / 2)) = w
        then n + s3ba2_offset s i else 0 := by
    refine List.ext_getElem? fun i => ?_
    rw [List.getElem?_map, List.getElem?_map]
    by_cases hi : i < p * L
    · rw [s3ba2_cycleEntry_at hs hi, List.getElem?_range hi]
      rfl
    · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by simp; omega)]
      rfl
  rw [hmap, s3ba2_list_sum_range]

private lemma s3ba2_cycle_pair_sum {s n c j : ℕ} (hs : 0 < s) (hj : j < 2 * s) :
    (n + s3ba2_offset s (c * (4 * s) + 2 * (2 * s - 1 - j))) +
      (n + s3ba2_offset s (c * (4 * s) + (2 * j + 1))) =
      2 * n + 2 * c * (4 * s) + 4 * s + 1 := by
  have hL : 0 < 4 * s := by omega
  have hr1 : 2 * (2 * s - 1 - j) < 4 * s := by omega
  have hr2 : 2 * j + 1 < 4 * s := by omega
  have hdiv_add : ∀ r < 4 * s, (c * (4 * s) + r) / (4 * s) = c ∧ (c * (4 * s) + r) % (4 * s) = r := by
    intro r hr
    constructor
    · rw [Nat.add_comm, Nat.add_mul_div_right _ _ hL, Nat.div_eq_of_lt hr, Nat.zero_add]
    · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr]
  have hd1 := hdiv_add _ hr1
  have hd2 := hdiv_add _ hr2
  unfold s3ba2_offset
  dsimp only
  rw [hd1.1, hd1.2, hd2.1, hd2.2]
  have hp1 : (2 * (2 * s - 1 - j)) % 2 = 0 := by omega
  have hp2 : ¬ ((2 * j + 1) % 2 = 0) := by omega
  simp only [hp1, hp2, ↓reduceIte]
  have hk1 : 2 * (2 * s - 1 - j) / 2 = 2 * s - 1 - j := by omega
  have hk2 : (2 * j + 1) / 2 = j := by omega
  rw [hk1, hk2]
  have hE := s3ba2_E_lt (show 2 * s - 1 - j < 2 * s by omega)
  have h2c : 2 * c * (4 * s) = c * (4 * s) + c * (4 * s) := by rw [Nat.two_mul, Nat.add_mul]
  omega

private lemma s3ba2_sum_range_eq {p s n : ℕ} (hs : 0 < s) (w : ℤ) :
    (∑ i ∈ Finset.range (p * (4 * s)),
      if (if (i % (4 * s)) % 2 = 0 then
            s3ba2_diff s (2 * s - 1 - (i % (4 * s)) / 2)
          else
            s3ba2_diff s ((i % (4 * s)) / 2)) = w
      then n + s3ba2_offset s i else 0) =
    ∑ c ∈ Finset.range p, ∑ j ∈ Finset.range (2 * s),
      if s3ba2_diff s j = w then 2 * n + 2 * c * (4 * s) + 4 * s + 1 else 0 := by
  have hL : 0 < 4 * s := by omega
  have hsplit : ∀ (f : ℕ → ℕ),
      ∑ i ∈ Finset.range (p * (4 * s)), f i =
        ∑ c ∈ Finset.range p, ∑ r ∈ Finset.range (4 * s), f (c * (4 * s) + r) := by
    intro f
    induction p with
    | zero => simp
    | succ q ih =>
      rw [Nat.succ_mul, Finset.sum_range_add, ih, Finset.sum_range_succ]
  rw [hsplit]
  refine Finset.sum_congr rfl fun c _ => ?_
  have hsplit2 : ∀ (g : ℕ → ℕ),
      ∑ r ∈ Finset.range (4 * s), g r =
        (∑ k ∈ Finset.range (2 * s), g (2 * k)) +
        (∑ k ∈ Finset.range (2 * s), g (2 * k + 1)) := by
    intro g
    have h4 : 4 * s = 2 * (2 * s) := by omega
    rw [h4]
    induction (2 * s) with
    | zero => simp
    | succ m ih =>
      have hm : 2 * (m + 1) = 2 * m + 1 + 1 := by omega
      rw [hm, Finset.sum_range_succ, Finset.sum_range_succ, ih,
          Finset.sum_range_succ, Finset.sum_range_succ]
      omega
  rw [hsplit2]
  rw [← Finset.sum_range_reflect (fun k =>
    if (if ((c * (4 * s) + 2 * k) % (4 * s)) % 2 = 0 then
          s3ba2_diff s (2 * s - 1 - ((c * (4 * s) + 2 * k) % (4 * s)) / 2)
        else
          s3ba2_diff s (((c * (4 * s) + 2 * k) % (4 * s)) / 2)) = w
    then n + s3ba2_offset s (c * (4 * s) + 2 * k) else 0) (2 * s)]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Finset.mem_range] at hj
  have hmod1 : (c * (4 * s) + 2 * (2 * s - 1 - j)) % (4 * s) = 2 * (2 * s - 1 - j) := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
  have hmod2 : (c * (4 * s) + (2 * j + 1)) % (4 * s) = 2 * j + 1 := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
  rw [hmod1, hmod2]
  have hp1 : (2 * (2 * s - 1 - j)) % 2 = 0 := by omega
  have hp2 : ¬ ((2 * j + 1) % 2 = 0) := by omega
  have hk1 : 2 * s - 1 - 2 * (2 * s - 1 - j) / 2 = j := by omega
  have hk2 : (2 * j + 1) / 2 = j := by omega
  simp only [hp1, hp2, hk1, hk2, ↓reduceIte]
  split_ifs
  · exact s3ba2_cycle_pair_sum hs hj
  · rfl

private lemma s3ba2_labelSum_neg_eq {p s n : ℕ} (hs : 0 < s) (w : ℤ) :
    DDMOGMinimumOrnamentCycleLength.labelSum n
      (DDMOGMinimumOrnamentCycleLength.cycleEntries (4 * s) (s3ba2_offsets p s)) w =
    DDMOGMinimumOrnamentCycleLength.labelSum n
      (DDMOGMinimumOrnamentCycleLength.cycleEntries (4 * s) (s3ba2_offsets p s)) (-w) := by
  rw [s3ba2_labelSum_eq_sum_range hs w, s3ba2_labelSum_eq_sum_range hs (-w),
      s3ba2_sum_range_eq hs w, s3ba2_sum_range_eq hs (-w)]
  refine Finset.sum_congr rfl fun c _ => ?_
  have h2s : 2 * s = s + s := by omega
  rw [h2s, Finset.sum_range_add, Finset.sum_range_add, Nat.add_comm]
  congr 1
  · refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_range] at hj
    have hadd : s + j = j + s := by omega
    rw [hadd, s3ba2_diff_add_s hj]
    have hiff : (-s3ba2_diff s j = w) ↔ (s3ba2_diff s j = -w) := by omega
    by_cases h : s3ba2_diff s j = -w
    · simp [h]
    · simp [mt hiff.mp h, h]
  · refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_range] at hj
    have hadd : s + j = j + s := by omega
    rw [hadd, s3ba2_diff_add_s hj]
    have hiff : (s3ba2_diff s j = w) ↔ (-s3ba2_diff s j = -w) := by omega
    by_cases h : s3ba2_diff s j = w
    · simp [h]
    · simp [h, mt hiff.mpr h]

private lemma s3ba2_feasible_four_mul {p s : ℕ} (hp : 0 < p) (hs : 0 < s) :
    DDMOGMinimumOrnamentCycleLength.Feasible p s (4 * s) := by
  refine ⟨by omega, 4 * s, s3ba2_offsets p s, s3ba2_offsets_perm hs, s3ba2_sites_length hp hs, ?_⟩
  intro a ha
  refine ⟨?_, s3ba2_labelSum_neg_eq hs (a : ℤ)⟩
  unfold DDMOGMinimumOrnamentCycleLength.attachmentLabels at ha
  have h1 := List.mem_eraseDups.mp ha
  rw [List.mem_filter, List.mem_map] at h1
  rcases h1.1 with ⟨e, he, rfl⟩
  rw [List.mem_iff_getElem?] at he
  rcases he with ⟨i, hi⟩
  have hlen : (DDMOGMinimumOrnamentCycleLength.cycleEntries (4 * s) (s3ba2_offsets p s)).length =
      p * (4 * s) := by
    simp [DDMOGMinimumOrnamentCycleLength.cycleEntries, s3ba2_offsets]
  have hilt : i < p * (4 * s) := by
    by_contra hge
    have : (DDMOGMinimumOrnamentCycleLength.cycleEntries (4 * s) (s3ba2_offsets p s))[i]? = none :=
      List.getElem?_eq_none (by omega)
    rw [this] at hi
    cases hi
  have hci := s3ba2_cycleEntry_at hs hilt
  rw [hci, Option.some.injEq] at hi
  subst hi
  dsimp only
  have hk : (i % (4 * s)) / 2 < 2 * s := by
    have : i % (4 * s) < 4 * s := Nat.mod_lt i (by omega)
    omega
  split_ifs
  · exact s3ba2_diff_natAbs_le hs (by omega)
  · exact s3ba2_diff_natAbs_le hs hk

-- Part 4: Main theorem

theorem wishpool_solution : wishpool_target_prop := by
  intro p s hp hs
  have hfeas4s : DDMOGMinimumOrnamentCycleLength.feasibleLength p s (4 * s) = true :=
    s3ba2_feasibleLength_complete hp (s3ba2_feasible_four_mul hp hs)
  have hmem4s : 4 * s ∈ List.range' 3 (4 * s - 2) := by
    rw [List.mem_range']
    exact ⟨4 * s - 3, by omega, by omega⟩
  cases hfind : DDMOGMinimumOrnamentCycleLength.leastCycleLength p s with
  | none =>
    unfold DDMOGMinimumOrnamentCycleLength.leastCycleLength at hfind
    rw [List.find?_eq_none] at hfind
    exact absurd hfeas4s (by simpa using hfind (4 * s) hmem4s)
  | some L =>
    unfold DDMOGMinimumOrnamentCycleLength.leastCycleLength at hfind
    rw [List.find?_eq_some_iff_append] at hfind
    rcases hfind with ⟨hLtrue, xs, ys, hsplit, hnone⟩
    have hLmem : L ∈ List.range' 3 (4 * s - 2) := by
      rw [hsplit]
      exact List.mem_append_right xs List.mem_cons_self
    rw [List.mem_range'] at hLmem
    rcases hLmem with ⟨idx, hidx, hLeq⟩
    have hLge3 : 3 ≤ L := by omega
    refine ⟨s3ba2_feasibleLength_sound hLge3 hLtrue, ?_⟩
    intro K hK
    have hKge3 : 3 ≤ K := hK.1
    by_contra hlt
    have hKL : K < L := Nat.lt_of_not_ge hlt
    have hK_in_xs : K ∈ xs := by
      have hidxK : K - 3 < xs.length := by
        have hlen_xs : xs.length = idx := by
          have hget := congrArg (fun l => l[xs.length]?) hsplit
          have h1 : (xs ++ L :: ys)[xs.length]? = some L := by simp
          rw [h1] at hget
          have hlt_len : xs.length < 4 * s - 2 := by
            have hl := congrArg List.length hsplit
            simp at hl
            omega
          rw [List.getElem?_range' hlt_len] at hget
          simp only [Option.some.injEq] at hget
          omega
        omega
      have hget := congrArg (fun l => l[K - 3]?) hsplit
      rw [List.getElem?_append_left hidxK] at hget
      have hlt_len : K - 3 < 4 * s - 2 := by omega
      rw [List.getElem?_range' hlt_len] at hget
      have hval : 3 + 1 * (K - 3) = K := by omega
      rw [hval] at hget
      exact List.mem_iff_getElem?.mpr ⟨K - 3, hget.symm⟩
    have hKfalse := hnone K hK_in_xs
    have hKtrue := s3ba2_feasibleLength_complete hp hK
    rw [hKtrue] at hKfalse
    exact Bool.noConfusion hKfalse
