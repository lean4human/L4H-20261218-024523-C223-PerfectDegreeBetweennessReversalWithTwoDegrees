import Target

open scoped BigOperators

private def mdAdj (u v : Fin 16) : Prop :=
  u ≠ v ∧
    ((u.val < 12 ∧ v.val < 12 ∧ u.val / 4 = v.val / 4) ∨
      (u.val % 4 = v.val % 4 ∧
        ((u.val < 12 ∧ 12 ≤ v.val) ∨ (v.val < 12 ∧ 12 ≤ u.val))))

private def mdGraph : SimpleGraph (Fin 16) where
  Adj := mdAdj
  symm := by
    constructor
    intro u v h
    change mdAdj u v at h
    change mdAdj v u
    unfold mdAdj at h ⊢
    rcases h with ⟨hne, hcl | hco⟩
    · exact ⟨Ne.symm hne, Or.inl ⟨hcl.2.1, hcl.1, hcl.2.2.symm⟩⟩
    · exact ⟨Ne.symm hne, Or.inr ⟨hco.1.symm, Or.symm hco.2⟩⟩
  loopless := by
    constructor
    intro u h
    change mdAdj u u at h
    exact h.1 rfl

private instance mdGraphDec : DecidableRel mdGraph.Adj := by
  intro u v
  change Decidable (mdAdj u v)
  unfold mdAdj
  infer_instance

private def mdD (u v : Fin 16) : ℕ :=
  if u = v then 0
  else if mdGraph.Adj u v then 1
  else if u.val < 12 ∧ v.val < 12 then
    if u.val % 4 = v.val % 4 then 2 else 3
  else if 12 ≤ u.val ∧ 12 ≤ v.val then 3
  else 2

private def mdVertex (block label : ℕ) : Fin 16 :=
  ⟨(block * 4 + label) % 16, Nat.mod_lt _ (by decide)⟩

private def mdSwitch (u v : Fin 16) : Fin 16 :=
  mdVertex (u.val / 4) (v.val % 4)

private def mdConnector (u : Fin 16) : Fin 16 :=
  mdVertex 3 (u.val % 4)

-- The full support lists of the claimed shortest walks.
private def mdShortRoutes (u v : Fin 16) : Finset (List (Fin 16)) :=
  if u = v then {[u]}
  else if mdGraph.Adj u v then {[u, v]}
  else if u.val < 12 ∧ v.val < 12 then
    if u.val % 4 = v.val % 4 then {[u, mdConnector u, v]}
    else {[u, mdConnector u, mdSwitch v u, v],
          [u, mdSwitch u v, mdConnector v, v]}
  else if u.val < 12 then {[u, mdSwitch u v, v]}
  else if v.val < 12 then {[u, mdSwitch v u, v]}
  else
    {[u, mdVertex 0 (u.val % 4), mdVertex 0 (v.val % 4), v],
     [u, mdVertex 1 (u.val % 4), mdVertex 1 (v.val % 4), v],
     [u, mdVertex 2 (u.val % 4), mdVertex 2 (v.val % 4), v]}

-- All walk supports of a specified length (including nonsimple walks).
private def mdRoutes : ℕ → Fin 16 → Fin 16 → Finset (List (Fin 16))
  | 0, u, v => if u = v then {[u]} else ∅
  | k + 1, u, v =>
      ((Finset.univ : Finset (Fin 16)).filter (fun w => mdGraph.Adj u w)).biUnion
        (fun w => (mdRoutes k w v).image (List.cons u))

private theorem mdSupport_mem {u v : Fin 16} (p : mdGraph.Walk u v) :
    p.support ∈ mdRoutes p.length u v := by
  induction p with
  | nil => simp [mdRoutes, SimpleGraph.Walk.length, SimpleGraph.Walk.support]
  | cons h p ih =>
    have hl : (SimpleGraph.Walk.cons h p).length = p.length + 1 := by
      simp [SimpleGraph.Walk.length, Nat.add_comm]
    rw [hl]
    simp only [SimpleGraph.Walk.support, mdRoutes]
    apply Finset.mem_biUnion.mpr
    refine ⟨_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩, ?_⟩
    exact Finset.mem_image.mpr ⟨p.support, ih, rfl⟩

private theorem mdRoutes_exists {d : ℕ} {u v : Fin 16} {xs : List (Fin 16)}
    (hx : xs ∈ mdRoutes d u v) :
    ∃ p : mdGraph.Walk u v, p.length = d ∧ p.support = xs := by
  induction d generalizing u v xs with
  | zero =>
    by_cases h : u = v
    · subst v
      have hxs : xs = [u] := by simpa [mdRoutes] using hx
      exact ⟨.nil, rfl, hxs.symm⟩
    · simp [mdRoutes, h] at hx
  | succ d ih =>
    rw [mdRoutes] at hx
    obtain ⟨w, hw, hxs⟩ := Finset.mem_biUnion.mp hx
    have hadj : mdGraph.Adj u w := (Finset.mem_filter.mp hw).2
    obtain ⟨ys, hy, hxy⟩ := Finset.mem_image.mp hxs
    have hex : ∃ p : mdGraph.Walk w v, p.length = d ∧ p.support = ys := by
      apply ih
      exact hy
    obtain ⟨p, hp, hs⟩ := hex
    refine ⟨.cons hadj p, ?_, ?_⟩
    · simp [SimpleGraph.Walk.length, hp]
    · change u :: p.support = xs
      rw [hs]
      exact hxy

private theorem mdSupport_head {u v : Fin 16} (p : mdGraph.Walk u v) :
    p.support.head? = some u := by
  cases p <;> rfl

private theorem mdSupport_inj {u v : Fin 16} :
    Function.Injective (fun p : mdGraph.Walk u v => p.support) := by
  first
  | exact SimpleGraph.Walk.support_injective
  | intro p
    induction p with
    | nil =>
      intro q h
      cases q with
      | nil => rfl
      | cons hq q =>
        have he : q.support = [] := by
          simpa [SimpleGraph.Walk.support] using h.symm
        have hh := mdSupport_head q
        rw [he] at hh
        cases hh
    | cons h p ih =>
      intro q he
      cases q with
      | nil =>
        have hp : p.support = [] := by
          simpa [SimpleGraph.Walk.support] using he
        have hh := mdSupport_head p
        rw [hp] at hh
        cases hh
      | cons hq q =>
        have ht : p.support = q.support := by
          simpa [SimpleGraph.Walk.support] using he
        have hh := congrArg List.head? ht
        rw [mdSupport_head p, mdSupport_head q] at hh
        injection hh with hh'
        subst_vars
        have hpq : p = q := by
          apply ih
          exact ht
        cases hpq
        rfl
  | exact?

private def mdSupportEmbedding (u v : Fin 16) :
    mdGraph.Walk u v ↪ List (Fin 16) :=
  ⟨fun p => p.support, mdSupport_inj⟩

private theorem mdWalk_mem {u v : Fin 16} (d : ℕ) (p : mdGraph.Walk u v) :
    p ∈ mdGraph.finsetWalkLength d u v ↔ p.length = d := by
  first
  | exact SimpleGraph.mem_finsetWalkLength_iff
  | exact SimpleGraph.mem_finsetWalkLength
  | simp <;> done
  | exact?
  | constructor <;> intro h <;> exact?

private theorem mdRoutes_eq (d : ℕ) (u v : Fin 16) :
    (mdGraph.finsetWalkLength d u v).map (mdSupportEmbedding u v) =
      mdRoutes d u v := by
  ext xs
  constructor
  · intro hx
    obtain ⟨p, hp, he⟩ := Finset.mem_map.mp hx
    change p.support = xs at he
    have hl := (mdWalk_mem d p).mp hp
    rw [← he, ← hl]
    exact mdSupport_mem p
  · intro hx
    obtain ⟨p, hp, hs⟩ := mdRoutes_exists hx
    exact Finset.mem_map.mpr ⟨p, (mdWalk_mem d p).mpr hp, hs⟩

private theorem mdRoutes_filter_eq (d : ℕ) (u v w : Fin 16) :
    ((mdGraph.finsetWalkLength d u v).filter (fun p => w ∈ p.support)).map
      (mdSupportEmbedding u v) =
      (mdRoutes d u v).filter (fun xs => w ∈ xs) := by
  rw [← mdRoutes_eq d u v]
  ext xs
  simp only [Finset.mem_map, Finset.mem_filter]
  constructor
  · rintro ⟨p, ⟨hp, hw⟩, he⟩
    refine ⟨⟨p, hp, he⟩, ?_⟩
    rw [← he]
    exact hw
  · rintro ⟨⟨p, hp, he⟩, hw⟩
    refine ⟨p, ⟨hp, ?_⟩, he⟩
    rw [← he] at hw
    exact hw

private theorem mdRoutes_card (d : ℕ) (u v : Fin 16) :
    (mdGraph.finsetWalkLength d u v).card = (mdRoutes d u v).card := by
  rw [← mdRoutes_eq d u v, Finset.card_map]

private theorem mdRoutes_filter_card (d : ℕ) (u v w : Fin 16) :
    ((mdGraph.finsetWalkLength d u v).filter (fun p => w ∈ p.support)).card =
      ((mdRoutes d u v).filter (fun xs => w ∈ xs)).card := by
  rw [← mdRoutes_filter_eq d u v w, Finset.card_map]

private theorem mdD_bound (u v : Fin 16) : mdD u v ≤ 3 := by
  unfold mdD
  split_ifs <;> omega

private def mdCertificate (u v : Fin 16) : Prop :=
  mdRoutes (mdD u v) u v = mdShortRoutes u v ∧
  mdShortRoutes u v ≠ ∅ ∧
  (0 < mdD u v → mdRoutes 0 u v = ∅) ∧
  (1 < mdD u v → mdRoutes 1 u v = ∅) ∧
  (2 < mdD u v → mdRoutes 2 u v = ∅)

-- A kernel decision per ordered endpoint pair, including the diagonal.
private theorem mdCert_0_0 : mdCertificate 0 0 := by
  unfold mdCertificate
  decide

private theorem mdCert_0_1 : mdCertificate 0 1 := by
  unfold mdCertificate
  decide

private theorem mdCert_0_2 : mdCertificate 0 2 := by
  unfold mdCertificate
  decide

private theorem mdCert_0_3 : mdCertificate 0 3 := by
  unfold mdCertificate
  decide

private theorem mdCert_0_4 : mdCertificate 0 4 := by
  unfold mdCertificate
  decide

private theorem mdCert_0_5 : mdCertificate 0 5 := by
  unfold mdCertificate
  decide

private theorem mdCert_0_6 : mdCertificate 0 6 := by
  unfold mdCertificate
  decide

private theorem mdCert_0_7 : mdCertificate 0 7 := by
  unfold mdCertificate
  decide

private theorem mdCert_0_8 : mdCertificate 0 8 := by
  unfold mdCertificate
  decide

private theorem mdCert_0_9 : mdCertificate 0 9 := by
  unfold mdCertificate
  decide

private theorem mdCert_0_10 : mdCertificate 0 10 := by
  unfold mdCertificate
  decide

private theorem mdCert_0_11 : mdCertificate 0 11 := by
  unfold mdCertificate
  decide

private theorem mdCert_0_12 : mdCertificate 0 12 := by
  unfold mdCertificate
  decide

private theorem mdCert_0_13 : mdCertificate 0 13 := by
  unfold mdCertificate
  decide

private theorem mdCert_0_14 : mdCertificate 0 14 := by
  unfold mdCertificate
  decide

private theorem mdCert_0_15 : mdCertificate 0 15 := by
  unfold mdCertificate
  decide

private theorem mdCert_0 (v : Fin 16) : mdCertificate 0 v := by
  fin_cases v
  · exact mdCert_0_0
  · exact mdCert_0_1
  · exact mdCert_0_2
  · exact mdCert_0_3
  · exact mdCert_0_4
  · exact mdCert_0_5
  · exact mdCert_0_6
  · exact mdCert_0_7
  · exact mdCert_0_8
  · exact mdCert_0_9
  · exact mdCert_0_10
  · exact mdCert_0_11
  · exact mdCert_0_12
  · exact mdCert_0_13
  · exact mdCert_0_14
  · exact mdCert_0_15

private theorem mdCert_1_0 : mdCertificate 1 0 := by
  unfold mdCertificate
  decide

private theorem mdCert_1_1 : mdCertificate 1 1 := by
  unfold mdCertificate
  decide

private theorem mdCert_1_2 : mdCertificate 1 2 := by
  unfold mdCertificate
  decide

private theorem mdCert_1_3 : mdCertificate 1 3 := by
  unfold mdCertificate
  decide

private theorem mdCert_1_4 : mdCertificate 1 4 := by
  unfold mdCertificate
  decide

private theorem mdCert_1_5 : mdCertificate 1 5 := by
  unfold mdCertificate
  decide

private theorem mdCert_1_6 : mdCertificate 1 6 := by
  unfold mdCertificate
  decide

private theorem mdCert_1_7 : mdCertificate 1 7 := by
  unfold mdCertificate
  decide

private theorem mdCert_1_8 : mdCertificate 1 8 := by
  unfold mdCertificate
  decide

private theorem mdCert_1_9 : mdCertificate 1 9 := by
  unfold mdCertificate
  decide

private theorem mdCert_1_10 : mdCertificate 1 10 := by
  unfold mdCertificate
  decide

private theorem mdCert_1_11 : mdCertificate 1 11 := by
  unfold mdCertificate
  decide

private theorem mdCert_1_12 : mdCertificate 1 12 := by
  unfold mdCertificate
  decide

private theorem mdCert_1_13 : mdCertificate 1 13 := by
  unfold mdCertificate
  decide

private theorem mdCert_1_14 : mdCertificate 1 14 := by
  unfold mdCertificate
  decide

private theorem mdCert_1_15 : mdCertificate 1 15 := by
  unfold mdCertificate
  decide

private theorem mdCert_1 (v : Fin 16) : mdCertificate 1 v := by
  fin_cases v
  · exact mdCert_1_0
  · exact mdCert_1_1
  · exact mdCert_1_2
  · exact mdCert_1_3
  · exact mdCert_1_4
  · exact mdCert_1_5
  · exact mdCert_1_6
  · exact mdCert_1_7
  · exact mdCert_1_8
  · exact mdCert_1_9
  · exact mdCert_1_10
  · exact mdCert_1_11
  · exact mdCert_1_12
  · exact mdCert_1_13
  · exact mdCert_1_14
  · exact mdCert_1_15

private theorem mdCert_2_0 : mdCertificate 2 0 := by
  unfold mdCertificate
  decide

private theorem mdCert_2_1 : mdCertificate 2 1 := by
  unfold mdCertificate
  decide

private theorem mdCert_2_2 : mdCertificate 2 2 := by
  unfold mdCertificate
  decide

private theorem mdCert_2_3 : mdCertificate 2 3 := by
  unfold mdCertificate
  decide

private theorem mdCert_2_4 : mdCertificate 2 4 := by
  unfold mdCertificate
  decide

private theorem mdCert_2_5 : mdCertificate 2 5 := by
  unfold mdCertificate
  decide

private theorem mdCert_2_6 : mdCertificate 2 6 := by
  unfold mdCertificate
  decide

private theorem mdCert_2_7 : mdCertificate 2 7 := by
  unfold mdCertificate
  decide

private theorem mdCert_2_8 : mdCertificate 2 8 := by
  unfold mdCertificate
  decide

private theorem mdCert_2_9 : mdCertificate 2 9 := by
  unfold mdCertificate
  decide

private theorem mdCert_2_10 : mdCertificate 2 10 := by
  unfold mdCertificate
  decide

private theorem mdCert_2_11 : mdCertificate 2 11 := by
  unfold mdCertificate
  decide

private theorem mdCert_2_12 : mdCertificate 2 12 := by
  unfold mdCertificate
  decide

private theorem mdCert_2_13 : mdCertificate 2 13 := by
  unfold mdCertificate
  decide

private theorem mdCert_2_14 : mdCertificate 2 14 := by
  unfold mdCertificate
  decide

private theorem mdCert_2_15 : mdCertificate 2 15 := by
  unfold mdCertificate
  decide

private theorem mdCert_2 (v : Fin 16) : mdCertificate 2 v := by
  fin_cases v
  · exact mdCert_2_0
  · exact mdCert_2_1
  · exact mdCert_2_2
  · exact mdCert_2_3
  · exact mdCert_2_4
  · exact mdCert_2_5
  · exact mdCert_2_6
  · exact mdCert_2_7
  · exact mdCert_2_8
  · exact mdCert_2_9
  · exact mdCert_2_10
  · exact mdCert_2_11
  · exact mdCert_2_12
  · exact mdCert_2_13
  · exact mdCert_2_14
  · exact mdCert_2_15

private theorem mdCert_3_0 : mdCertificate 3 0 := by
  unfold mdCertificate
  decide

private theorem mdCert_3_1 : mdCertificate 3 1 := by
  unfold mdCertificate
  decide

private theorem mdCert_3_2 : mdCertificate 3 2 := by
  unfold mdCertificate
  decide

private theorem mdCert_3_3 : mdCertificate 3 3 := by
  unfold mdCertificate
  decide

private theorem mdCert_3_4 : mdCertificate 3 4 := by
  unfold mdCertificate
  decide

private theorem mdCert_3_5 : mdCertificate 3 5 := by
  unfold mdCertificate
  decide

private theorem mdCert_3_6 : mdCertificate 3 6 := by
  unfold mdCertificate
  decide

private theorem mdCert_3_7 : mdCertificate 3 7 := by
  unfold mdCertificate
  decide

private theorem mdCert_3_8 : mdCertificate 3 8 := by
  unfold mdCertificate
  decide

private theorem mdCert_3_9 : mdCertificate 3 9 := by
  unfold mdCertificate
  decide

private theorem mdCert_3_10 : mdCertificate 3 10 := by
  unfold mdCertificate
  decide

private theorem mdCert_3_11 : mdCertificate 3 11 := by
  unfold mdCertificate
  decide

private theorem mdCert_3_12 : mdCertificate 3 12 := by
  unfold mdCertificate
  decide

private theorem mdCert_3_13 : mdCertificate 3 13 := by
  unfold mdCertificate
  decide

private theorem mdCert_3_14 : mdCertificate 3 14 := by
  unfold mdCertificate
  decide

private theorem mdCert_3_15 : mdCertificate 3 15 := by
  unfold mdCertificate
  decide

private theorem mdCert_3 (v : Fin 16) : mdCertificate 3 v := by
  fin_cases v
  · exact mdCert_3_0
  · exact mdCert_3_1
  · exact mdCert_3_2
  · exact mdCert_3_3
  · exact mdCert_3_4
  · exact mdCert_3_5
  · exact mdCert_3_6
  · exact mdCert_3_7
  · exact mdCert_3_8
  · exact mdCert_3_9
  · exact mdCert_3_10
  · exact mdCert_3_11
  · exact mdCert_3_12
  · exact mdCert_3_13
  · exact mdCert_3_14
  · exact mdCert_3_15

private theorem mdCert_4_0 : mdCertificate 4 0 := by
  unfold mdCertificate
  decide

private theorem mdCert_4_1 : mdCertificate 4 1 := by
  unfold mdCertificate
  decide

private theorem mdCert_4_2 : mdCertificate 4 2 := by
  unfold mdCertificate
  decide

private theorem mdCert_4_3 : mdCertificate 4 3 := by
  unfold mdCertificate
  decide

private theorem mdCert_4_4 : mdCertificate 4 4 := by
  unfold mdCertificate
  decide

private theorem mdCert_4_5 : mdCertificate 4 5 := by
  unfold mdCertificate
  decide

private theorem mdCert_4_6 : mdCertificate 4 6 := by
  unfold mdCertificate
  decide

private theorem mdCert_4_7 : mdCertificate 4 7 := by
  unfold mdCertificate
  decide

private theorem mdCert_4_8 : mdCertificate 4 8 := by
  unfold mdCertificate
  decide

private theorem mdCert_4_9 : mdCertificate 4 9 := by
  unfold mdCertificate
  decide

private theorem mdCert_4_10 : mdCertificate 4 10 := by
  unfold mdCertificate
  decide

private theorem mdCert_4_11 : mdCertificate 4 11 := by
  unfold mdCertificate
  decide

private theorem mdCert_4_12 : mdCertificate 4 12 := by
  unfold mdCertificate
  decide

private theorem mdCert_4_13 : mdCertificate 4 13 := by
  unfold mdCertificate
  decide

private theorem mdCert_4_14 : mdCertificate 4 14 := by
  unfold mdCertificate
  decide

private theorem mdCert_4_15 : mdCertificate 4 15 := by
  unfold mdCertificate
  decide

private theorem mdCert_4 (v : Fin 16) : mdCertificate 4 v := by
  fin_cases v
  · exact mdCert_4_0
  · exact mdCert_4_1
  · exact mdCert_4_2
  · exact mdCert_4_3
  · exact mdCert_4_4
  · exact mdCert_4_5
  · exact mdCert_4_6
  · exact mdCert_4_7
  · exact mdCert_4_8
  · exact mdCert_4_9
  · exact mdCert_4_10
  · exact mdCert_4_11
  · exact mdCert_4_12
  · exact mdCert_4_13
  · exact mdCert_4_14
  · exact mdCert_4_15

private theorem mdCert_5_0 : mdCertificate 5 0 := by
  unfold mdCertificate
  decide

private theorem mdCert_5_1 : mdCertificate 5 1 := by
  unfold mdCertificate
  decide

private theorem mdCert_5_2 : mdCertificate 5 2 := by
  unfold mdCertificate
  decide

private theorem mdCert_5_3 : mdCertificate 5 3 := by
  unfold mdCertificate
  decide

private theorem mdCert_5_4 : mdCertificate 5 4 := by
  unfold mdCertificate
  decide

private theorem mdCert_5_5 : mdCertificate 5 5 := by
  unfold mdCertificate
  decide

private theorem mdCert_5_6 : mdCertificate 5 6 := by
  unfold mdCertificate
  decide

private theorem mdCert_5_7 : mdCertificate 5 7 := by
  unfold mdCertificate
  decide

private theorem mdCert_5_8 : mdCertificate 5 8 := by
  unfold mdCertificate
  decide

private theorem mdCert_5_9 : mdCertificate 5 9 := by
  unfold mdCertificate
  decide

private theorem mdCert_5_10 : mdCertificate 5 10 := by
  unfold mdCertificate
  decide

private theorem mdCert_5_11 : mdCertificate 5 11 := by
  unfold mdCertificate
  decide

private theorem mdCert_5_12 : mdCertificate 5 12 := by
  unfold mdCertificate
  decide

private theorem mdCert_5_13 : mdCertificate 5 13 := by
  unfold mdCertificate
  decide

private theorem mdCert_5_14 : mdCertificate 5 14 := by
  unfold mdCertificate
  decide

private theorem mdCert_5_15 : mdCertificate 5 15 := by
  unfold mdCertificate
  decide

private theorem mdCert_5 (v : Fin 16) : mdCertificate 5 v := by
  fin_cases v
  · exact mdCert_5_0
  · exact mdCert_5_1
  · exact mdCert_5_2
  · exact mdCert_5_3
  · exact mdCert_5_4
  · exact mdCert_5_5
  · exact mdCert_5_6
  · exact mdCert_5_7
  · exact mdCert_5_8
  · exact mdCert_5_9
  · exact mdCert_5_10
  · exact mdCert_5_11
  · exact mdCert_5_12
  · exact mdCert_5_13
  · exact mdCert_5_14
  · exact mdCert_5_15

private theorem mdCert_6_0 : mdCertificate 6 0 := by
  unfold mdCertificate
  decide

private theorem mdCert_6_1 : mdCertificate 6 1 := by
  unfold mdCertificate
  decide

private theorem mdCert_6_2 : mdCertificate 6 2 := by
  unfold mdCertificate
  decide

private theorem mdCert_6_3 : mdCertificate 6 3 := by
  unfold mdCertificate
  decide

private theorem mdCert_6_4 : mdCertificate 6 4 := by
  unfold mdCertificate
  decide

private theorem mdCert_6_5 : mdCertificate 6 5 := by
  unfold mdCertificate
  decide

private theorem mdCert_6_6 : mdCertificate 6 6 := by
  unfold mdCertificate
  decide

private theorem mdCert_6_7 : mdCertificate 6 7 := by
  unfold mdCertificate
  decide

private theorem mdCert_6_8 : mdCertificate 6 8 := by
  unfold mdCertificate
  decide

private theorem mdCert_6_9 : mdCertificate 6 9 := by
  unfold mdCertificate
  decide

private theorem mdCert_6_10 : mdCertificate 6 10 := by
  unfold mdCertificate
  decide

private theorem mdCert_6_11 : mdCertificate 6 11 := by
  unfold mdCertificate
  decide

private theorem mdCert_6_12 : mdCertificate 6 12 := by
  unfold mdCertificate
  decide

private theorem mdCert_6_13 : mdCertificate 6 13 := by
  unfold mdCertificate
  decide

private theorem mdCert_6_14 : mdCertificate 6 14 := by
  unfold mdCertificate
  decide

private theorem mdCert_6_15 : mdCertificate 6 15 := by
  unfold mdCertificate
  decide

private theorem mdCert_6 (v : Fin 16) : mdCertificate 6 v := by
  fin_cases v
  · exact mdCert_6_0
  · exact mdCert_6_1
  · exact mdCert_6_2
  · exact mdCert_6_3
  · exact mdCert_6_4
  · exact mdCert_6_5
  · exact mdCert_6_6
  · exact mdCert_6_7
  · exact mdCert_6_8
  · exact mdCert_6_9
  · exact mdCert_6_10
  · exact mdCert_6_11
  · exact mdCert_6_12
  · exact mdCert_6_13
  · exact mdCert_6_14
  · exact mdCert_6_15

private theorem mdCert_7_0 : mdCertificate 7 0 := by
  unfold mdCertificate
  decide

private theorem mdCert_7_1 : mdCertificate 7 1 := by
  unfold mdCertificate
  decide

private theorem mdCert_7_2 : mdCertificate 7 2 := by
  unfold mdCertificate
  decide

private theorem mdCert_7_3 : mdCertificate 7 3 := by
  unfold mdCertificate
  decide

private theorem mdCert_7_4 : mdCertificate 7 4 := by
  unfold mdCertificate
  decide

private theorem mdCert_7_5 : mdCertificate 7 5 := by
  unfold mdCertificate
  decide

private theorem mdCert_7_6 : mdCertificate 7 6 := by
  unfold mdCertificate
  decide

private theorem mdCert_7_7 : mdCertificate 7 7 := by
  unfold mdCertificate
  decide

private theorem mdCert_7_8 : mdCertificate 7 8 := by
  unfold mdCertificate
  decide

private theorem mdCert_7_9 : mdCertificate 7 9 := by
  unfold mdCertificate
  decide

private theorem mdCert_7_10 : mdCertificate 7 10 := by
  unfold mdCertificate
  decide

private theorem mdCert_7_11 : mdCertificate 7 11 := by
  unfold mdCertificate
  decide

private theorem mdCert_7_12 : mdCertificate 7 12 := by
  unfold mdCertificate
  decide

private theorem mdCert_7_13 : mdCertificate 7 13 := by
  unfold mdCertificate
  decide

private theorem mdCert_7_14 : mdCertificate 7 14 := by
  unfold mdCertificate
  decide

private theorem mdCert_7_15 : mdCertificate 7 15 := by
  unfold mdCertificate
  decide

private theorem mdCert_7 (v : Fin 16) : mdCertificate 7 v := by
  fin_cases v
  · exact mdCert_7_0
  · exact mdCert_7_1
  · exact mdCert_7_2
  · exact mdCert_7_3
  · exact mdCert_7_4
  · exact mdCert_7_5
  · exact mdCert_7_6
  · exact mdCert_7_7
  · exact mdCert_7_8
  · exact mdCert_7_9
  · exact mdCert_7_10
  · exact mdCert_7_11
  · exact mdCert_7_12
  · exact mdCert_7_13
  · exact mdCert_7_14
  · exact mdCert_7_15

private theorem mdCert_8_0 : mdCertificate 8 0 := by
  unfold mdCertificate
  decide

private theorem mdCert_8_1 : mdCertificate 8 1 := by
  unfold mdCertificate
  decide

private theorem mdCert_8_2 : mdCertificate 8 2 := by
  unfold mdCertificate
  decide

private theorem mdCert_8_3 : mdCertificate 8 3 := by
  unfold mdCertificate
  decide

private theorem mdCert_8_4 : mdCertificate 8 4 := by
  unfold mdCertificate
  decide

private theorem mdCert_8_5 : mdCertificate 8 5 := by
  unfold mdCertificate
  decide

private theorem mdCert_8_6 : mdCertificate 8 6 := by
  unfold mdCertificate
  decide

private theorem mdCert_8_7 : mdCertificate 8 7 := by
  unfold mdCertificate
  decide

private theorem mdCert_8_8 : mdCertificate 8 8 := by
  unfold mdCertificate
  decide

private theorem mdCert_8_9 : mdCertificate 8 9 := by
  unfold mdCertificate
  decide

private theorem mdCert_8_10 : mdCertificate 8 10 := by
  unfold mdCertificate
  decide

private theorem mdCert_8_11 : mdCertificate 8 11 := by
  unfold mdCertificate
  decide

private theorem mdCert_8_12 : mdCertificate 8 12 := by
  unfold mdCertificate
  decide

private theorem mdCert_8_13 : mdCertificate 8 13 := by
  unfold mdCertificate
  decide

private theorem mdCert_8_14 : mdCertificate 8 14 := by
  unfold mdCertificate
  decide

private theorem mdCert_8_15 : mdCertificate 8 15 := by
  unfold mdCertificate
  decide

private theorem mdCert_8 (v : Fin 16) : mdCertificate 8 v := by
  fin_cases v
  · exact mdCert_8_0
  · exact mdCert_8_1
  · exact mdCert_8_2
  · exact mdCert_8_3
  · exact mdCert_8_4
  · exact mdCert_8_5
  · exact mdCert_8_6
  · exact mdCert_8_7
  · exact mdCert_8_8
  · exact mdCert_8_9
  · exact mdCert_8_10
  · exact mdCert_8_11
  · exact mdCert_8_12
  · exact mdCert_8_13
  · exact mdCert_8_14
  · exact mdCert_8_15

private theorem mdCert_9_0 : mdCertificate 9 0 := by
  unfold mdCertificate
  decide

private theorem mdCert_9_1 : mdCertificate 9 1 := by
  unfold mdCertificate
  decide

private theorem mdCert_9_2 : mdCertificate 9 2 := by
  unfold mdCertificate
  decide

private theorem mdCert_9_3 : mdCertificate 9 3 := by
  unfold mdCertificate
  decide

private theorem mdCert_9_4 : mdCertificate 9 4 := by
  unfold mdCertificate
  decide

private theorem mdCert_9_5 : mdCertificate 9 5 := by
  unfold mdCertificate
  decide

private theorem mdCert_9_6 : mdCertificate 9 6 := by
  unfold mdCertificate
  decide

private theorem mdCert_9_7 : mdCertificate 9 7 := by
  unfold mdCertificate
  decide

private theorem mdCert_9_8 : mdCertificate 9 8 := by
  unfold mdCertificate
  decide

private theorem mdCert_9_9 : mdCertificate 9 9 := by
  unfold mdCertificate
  decide

private theorem mdCert_9_10 : mdCertificate 9 10 := by
  unfold mdCertificate
  decide

private theorem mdCert_9_11 : mdCertificate 9 11 := by
  unfold mdCertificate
  decide

private theorem mdCert_9_12 : mdCertificate 9 12 := by
  unfold mdCertificate
  decide

private theorem mdCert_9_13 : mdCertificate 9 13 := by
  unfold mdCertificate
  decide

private theorem mdCert_9_14 : mdCertificate 9 14 := by
  unfold mdCertificate
  decide

private theorem mdCert_9_15 : mdCertificate 9 15 := by
  unfold mdCertificate
  decide

private theorem mdCert_9 (v : Fin 16) : mdCertificate 9 v := by
  fin_cases v
  · exact mdCert_9_0
  · exact mdCert_9_1
  · exact mdCert_9_2
  · exact mdCert_9_3
  · exact mdCert_9_4
  · exact mdCert_9_5
  · exact mdCert_9_6
  · exact mdCert_9_7
  · exact mdCert_9_8
  · exact mdCert_9_9
  · exact mdCert_9_10
  · exact mdCert_9_11
  · exact mdCert_9_12
  · exact mdCert_9_13
  · exact mdCert_9_14
  · exact mdCert_9_15

private theorem mdCert_10_0 : mdCertificate 10 0 := by
  unfold mdCertificate
  decide

private theorem mdCert_10_1 : mdCertificate 10 1 := by
  unfold mdCertificate
  decide

private theorem mdCert_10_2 : mdCertificate 10 2 := by
  unfold mdCertificate
  decide

private theorem mdCert_10_3 : mdCertificate 10 3 := by
  unfold mdCertificate
  decide

private theorem mdCert_10_4 : mdCertificate 10 4 := by
  unfold mdCertificate
  decide

private theorem mdCert_10_5 : mdCertificate 10 5 := by
  unfold mdCertificate
  decide

private theorem mdCert_10_6 : mdCertificate 10 6 := by
  unfold mdCertificate
  decide

private theorem mdCert_10_7 : mdCertificate 10 7 := by
  unfold mdCertificate
  decide

private theorem mdCert_10_8 : mdCertificate 10 8 := by
  unfold mdCertificate
  decide

private theorem mdCert_10_9 : mdCertificate 10 9 := by
  unfold mdCertificate
  decide

private theorem mdCert_10_10 : mdCertificate 10 10 := by
  unfold mdCertificate
  decide

private theorem mdCert_10_11 : mdCertificate 10 11 := by
  unfold mdCertificate
  decide

private theorem mdCert_10_12 : mdCertificate 10 12 := by
  unfold mdCertificate
  decide

private theorem mdCert_10_13 : mdCertificate 10 13 := by
  unfold mdCertificate
  decide

private theorem mdCert_10_14 : mdCertificate 10 14 := by
  unfold mdCertificate
  decide

private theorem mdCert_10_15 : mdCertificate 10 15 := by
  unfold mdCertificate
  decide

private theorem mdCert_10 (v : Fin 16) : mdCertificate 10 v := by
  fin_cases v
  · exact mdCert_10_0
  · exact mdCert_10_1
  · exact mdCert_10_2
  · exact mdCert_10_3
  · exact mdCert_10_4
  · exact mdCert_10_5
  · exact mdCert_10_6
  · exact mdCert_10_7
  · exact mdCert_10_8
  · exact mdCert_10_9
  · exact mdCert_10_10
  · exact mdCert_10_11
  · exact mdCert_10_12
  · exact mdCert_10_13
  · exact mdCert_10_14
  · exact mdCert_10_15

private theorem mdCert_11_0 : mdCertificate 11 0 := by
  unfold mdCertificate
  decide

private theorem mdCert_11_1 : mdCertificate 11 1 := by
  unfold mdCertificate
  decide

private theorem mdCert_11_2 : mdCertificate 11 2 := by
  unfold mdCertificate
  decide

private theorem mdCert_11_3 : mdCertificate 11 3 := by
  unfold mdCertificate
  decide

private theorem mdCert_11_4 : mdCertificate 11 4 := by
  unfold mdCertificate
  decide

private theorem mdCert_11_5 : mdCertificate 11 5 := by
  unfold mdCertificate
  decide

private theorem mdCert_11_6 : mdCertificate 11 6 := by
  unfold mdCertificate
  decide

private theorem mdCert_11_7 : mdCertificate 11 7 := by
  unfold mdCertificate
  decide

private theorem mdCert_11_8 : mdCertificate 11 8 := by
  unfold mdCertificate
  decide

private theorem mdCert_11_9 : mdCertificate 11 9 := by
  unfold mdCertificate
  decide

private theorem mdCert_11_10 : mdCertificate 11 10 := by
  unfold mdCertificate
  decide

private theorem mdCert_11_11 : mdCertificate 11 11 := by
  unfold mdCertificate
  decide

private theorem mdCert_11_12 : mdCertificate 11 12 := by
  unfold mdCertificate
  decide

private theorem mdCert_11_13 : mdCertificate 11 13 := by
  unfold mdCertificate
  decide

private theorem mdCert_11_14 : mdCertificate 11 14 := by
  unfold mdCertificate
  decide

private theorem mdCert_11_15 : mdCertificate 11 15 := by
  unfold mdCertificate
  decide

private theorem mdCert_11 (v : Fin 16) : mdCertificate 11 v := by
  fin_cases v
  · exact mdCert_11_0
  · exact mdCert_11_1
  · exact mdCert_11_2
  · exact mdCert_11_3
  · exact mdCert_11_4
  · exact mdCert_11_5
  · exact mdCert_11_6
  · exact mdCert_11_7
  · exact mdCert_11_8
  · exact mdCert_11_9
  · exact mdCert_11_10
  · exact mdCert_11_11
  · exact mdCert_11_12
  · exact mdCert_11_13
  · exact mdCert_11_14
  · exact mdCert_11_15

private theorem mdCert_12_0 : mdCertificate 12 0 := by
  unfold mdCertificate
  decide

private theorem mdCert_12_1 : mdCertificate 12 1 := by
  unfold mdCertificate
  decide

private theorem mdCert_12_2 : mdCertificate 12 2 := by
  unfold mdCertificate
  decide

private theorem mdCert_12_3 : mdCertificate 12 3 := by
  unfold mdCertificate
  decide

private theorem mdCert_12_4 : mdCertificate 12 4 := by
  unfold mdCertificate
  decide

private theorem mdCert_12_5 : mdCertificate 12 5 := by
  unfold mdCertificate
  decide

private theorem mdCert_12_6 : mdCertificate 12 6 := by
  unfold mdCertificate
  decide

private theorem mdCert_12_7 : mdCertificate 12 7 := by
  unfold mdCertificate
  decide

private theorem mdCert_12_8 : mdCertificate 12 8 := by
  unfold mdCertificate
  decide

private theorem mdCert_12_9 : mdCertificate 12 9 := by
  unfold mdCertificate
  decide

private theorem mdCert_12_10 : mdCertificate 12 10 := by
  unfold mdCertificate
  decide

private theorem mdCert_12_11 : mdCertificate 12 11 := by
  unfold mdCertificate
  decide

private theorem mdCert_12_12 : mdCertificate 12 12 := by
  unfold mdCertificate
  decide

private theorem mdCert_12_13 : mdCertificate 12 13 := by
  unfold mdCertificate
  decide

private theorem mdCert_12_14 : mdCertificate 12 14 := by
  unfold mdCertificate
  decide

private theorem mdCert_12_15 : mdCertificate 12 15 := by
  unfold mdCertificate
  decide

private theorem mdCert_12 (v : Fin 16) : mdCertificate 12 v := by
  fin_cases v
  · exact mdCert_12_0
  · exact mdCert_12_1
  · exact mdCert_12_2
  · exact mdCert_12_3
  · exact mdCert_12_4
  · exact mdCert_12_5
  · exact mdCert_12_6
  · exact mdCert_12_7
  · exact mdCert_12_8
  · exact mdCert_12_9
  · exact mdCert_12_10
  · exact mdCert_12_11
  · exact mdCert_12_12
  · exact mdCert_12_13
  · exact mdCert_12_14
  · exact mdCert_12_15

private theorem mdCert_13_0 : mdCertificate 13 0 := by
  unfold mdCertificate
  decide

private theorem mdCert_13_1 : mdCertificate 13 1 := by
  unfold mdCertificate
  decide

private theorem mdCert_13_2 : mdCertificate 13 2 := by
  unfold mdCertificate
  decide

private theorem mdCert_13_3 : mdCertificate 13 3 := by
  unfold mdCertificate
  decide

private theorem mdCert_13_4 : mdCertificate 13 4 := by
  unfold mdCertificate
  decide

private theorem mdCert_13_5 : mdCertificate 13 5 := by
  unfold mdCertificate
  decide

private theorem mdCert_13_6 : mdCertificate 13 6 := by
  unfold mdCertificate
  decide

private theorem mdCert_13_7 : mdCertificate 13 7 := by
  unfold mdCertificate
  decide

private theorem mdCert_13_8 : mdCertificate 13 8 := by
  unfold mdCertificate
  decide

private theorem mdCert_13_9 : mdCertificate 13 9 := by
  unfold mdCertificate
  decide

private theorem mdCert_13_10 : mdCertificate 13 10 := by
  unfold mdCertificate
  decide

private theorem mdCert_13_11 : mdCertificate 13 11 := by
  unfold mdCertificate
  decide

private theorem mdCert_13_12 : mdCertificate 13 12 := by
  unfold mdCertificate
  decide

private theorem mdCert_13_13 : mdCertificate 13 13 := by
  unfold mdCertificate
  decide

private theorem mdCert_13_14 : mdCertificate 13 14 := by
  unfold mdCertificate
  decide

private theorem mdCert_13_15 : mdCertificate 13 15 := by
  unfold mdCertificate
  decide

private theorem mdCert_13 (v : Fin 16) : mdCertificate 13 v := by
  fin_cases v
  · exact mdCert_13_0
  · exact mdCert_13_1
  · exact mdCert_13_2
  · exact mdCert_13_3
  · exact mdCert_13_4
  · exact mdCert_13_5
  · exact mdCert_13_6
  · exact mdCert_13_7
  · exact mdCert_13_8
  · exact mdCert_13_9
  · exact mdCert_13_10
  · exact mdCert_13_11
  · exact mdCert_13_12
  · exact mdCert_13_13
  · exact mdCert_13_14
  · exact mdCert_13_15

private theorem mdCert_14_0 : mdCertificate 14 0 := by
  unfold mdCertificate
  decide

private theorem mdCert_14_1 : mdCertificate 14 1 := by
  unfold mdCertificate
  decide

private theorem mdCert_14_2 : mdCertificate 14 2 := by
  unfold mdCertificate
  decide

private theorem mdCert_14_3 : mdCertificate 14 3 := by
  unfold mdCertificate
  decide

private theorem mdCert_14_4 : mdCertificate 14 4 := by
  unfold mdCertificate
  decide

private theorem mdCert_14_5 : mdCertificate 14 5 := by
  unfold mdCertificate
  decide

private theorem mdCert_14_6 : mdCertificate 14 6 := by
  unfold mdCertificate
  decide

private theorem mdCert_14_7 : mdCertificate 14 7 := by
  unfold mdCertificate
  decide

private theorem mdCert_14_8 : mdCertificate 14 8 := by
  unfold mdCertificate
  decide

private theorem mdCert_14_9 : mdCertificate 14 9 := by
  unfold mdCertificate
  decide

private theorem mdCert_14_10 : mdCertificate 14 10 := by
  unfold mdCertificate
  decide

private theorem mdCert_14_11 : mdCertificate 14 11 := by
  unfold mdCertificate
  decide

private theorem mdCert_14_12 : mdCertificate 14 12 := by
  unfold mdCertificate
  decide

private theorem mdCert_14_13 : mdCertificate 14 13 := by
  unfold mdCertificate
  decide

private theorem mdCert_14_14 : mdCertificate 14 14 := by
  unfold mdCertificate
  decide

private theorem mdCert_14_15 : mdCertificate 14 15 := by
  unfold mdCertificate
  decide

private theorem mdCert_14 (v : Fin 16) : mdCertificate 14 v := by
  fin_cases v
  · exact mdCert_14_0
  · exact mdCert_14_1
  · exact mdCert_14_2
  · exact mdCert_14_3
  · exact mdCert_14_4
  · exact mdCert_14_5
  · exact mdCert_14_6
  · exact mdCert_14_7
  · exact mdCert_14_8
  · exact mdCert_14_9
  · exact mdCert_14_10
  · exact mdCert_14_11
  · exact mdCert_14_12
  · exact mdCert_14_13
  · exact mdCert_14_14
  · exact mdCert_14_15

private theorem mdCert_15_0 : mdCertificate 15 0 := by
  unfold mdCertificate
  decide

private theorem mdCert_15_1 : mdCertificate 15 1 := by
  unfold mdCertificate
  decide

private theorem mdCert_15_2 : mdCertificate 15 2 := by
  unfold mdCertificate
  decide

private theorem mdCert_15_3 : mdCertificate 15 3 := by
  unfold mdCertificate
  decide

private theorem mdCert_15_4 : mdCertificate 15 4 := by
  unfold mdCertificate
  decide

private theorem mdCert_15_5 : mdCertificate 15 5 := by
  unfold mdCertificate
  decide

private theorem mdCert_15_6 : mdCertificate 15 6 := by
  unfold mdCertificate
  decide

private theorem mdCert_15_7 : mdCertificate 15 7 := by
  unfold mdCertificate
  decide

private theorem mdCert_15_8 : mdCertificate 15 8 := by
  unfold mdCertificate
  decide

private theorem mdCert_15_9 : mdCertificate 15 9 := by
  unfold mdCertificate
  decide

private theorem mdCert_15_10 : mdCertificate 15 10 := by
  unfold mdCertificate
  decide

private theorem mdCert_15_11 : mdCertificate 15 11 := by
  unfold mdCertificate
  decide

private theorem mdCert_15_12 : mdCertificate 15 12 := by
  unfold mdCertificate
  decide

private theorem mdCert_15_13 : mdCertificate 15 13 := by
  unfold mdCertificate
  decide

private theorem mdCert_15_14 : mdCertificate 15 14 := by
  unfold mdCertificate
  decide

private theorem mdCert_15_15 : mdCertificate 15 15 := by
  unfold mdCertificate
  decide

private theorem mdCert_15 (v : Fin 16) : mdCertificate 15 v := by
  fin_cases v
  · exact mdCert_15_0
  · exact mdCert_15_1
  · exact mdCert_15_2
  · exact mdCert_15_3
  · exact mdCert_15_4
  · exact mdCert_15_5
  · exact mdCert_15_6
  · exact mdCert_15_7
  · exact mdCert_15_8
  · exact mdCert_15_9
  · exact mdCert_15_10
  · exact mdCert_15_11
  · exact mdCert_15_12
  · exact mdCert_15_13
  · exact mdCert_15_14
  · exact mdCert_15_15

private theorem mdCert (u v : Fin 16) : mdCertificate u v := by
  fin_cases u
  · exact mdCert_0 v
  · exact mdCert_1 v
  · exact mdCert_2 v
  · exact mdCert_3 v
  · exact mdCert_4 v
  · exact mdCert_5 v
  · exact mdCert_6 v
  · exact mdCert_7 v
  · exact mdCert_8 v
  · exact mdCert_9 v
  · exact mdCert_10 v
  · exact mdCert_11 v
  · exact mdCert_12 v
  · exact mdCert_13 v
  · exact mdCert_14 v
  · exact mdCert_15 v

private theorem mdShort_eq (u v : Fin 16) :
    mdRoutes (mdD u v) u v = mdShortRoutes u v :=
  (mdCert u v).1

private theorem mdShortestWalk_exists (u v : Fin 16) :
    ∃ p : mdGraph.Walk u v, p.length = mdD u v := by
  have hn : mdRoutes (mdD u v) u v ≠ ∅ := by
    rw [mdShort_eq]
    exact (mdCert u v).2.1
  have hs : (mdRoutes (mdD u v) u v).Nonempty := by
    first
    | exact Finset.nonempty_iff_ne_empty.mpr hn
    | exact?
  obtain ⟨xs, hxs⟩ := hs
  obtain ⟨p, hp, _⟩ := mdRoutes_exists hxs
  exact ⟨p, hp⟩

private theorem mdLength_lower {u v : Fin 16} (p : mdGraph.Walk u v) :
    mdD u v ≤ p.length := by
  by_contra h
  have hd := mdD_bound u v
  have hk : p.length = 0 ∨ p.length = 1 ∨ p.length = 2 := by omega
  have hm := mdSupport_mem p
  rcases hk with hk | hk | hk
  · have hz := (mdCert u v).2.2.1 (by omega)
    simpa [hk, hz] using hm
  · have hz := (mdCert u v).2.2.2.1 (by omega)
    simpa [hk, hz] using hm
  · have hz := (mdCert u v).2.2.2.2 (by omega)
    simpa [hk, hz] using hm

private theorem mdReachable (u v : Fin 16) : mdGraph.Reachable u v := by
  obtain ⟨p, _⟩ := mdShortestWalk_exists u v
  exact ⟨p⟩

private theorem mdConnected : mdGraph.Connected where
  preconnected := mdReachable
  nonempty := ⟨(0 : Fin 16)⟩

-- The metric is identified by witnesses and the lower bound.
private theorem mdDistance (u v : Fin 16) :
    mdGraph.dist u v = mdD u v := by
  obtain ⟨p, hp⟩ := mdShortestWalk_exists u v
  have hr : mdGraph.Reachable u v := mdReachable u v
  have hle : mdGraph.dist u v ≤ p.length := by
    first
    | exact mdGraph.dist_le p
    | exact SimpleGraph.dist_le p
    | exact SimpleGraph.Walk.dist_le p
    | exact?
  have hex : ∃ q : mdGraph.Walk u v, q.length = mdGraph.dist u v := by
    first
    | exact hr.exists_walk_length_eq_dist
    | exact hr.exists_walk_of_dist
    | exact?
    | have hex' : ∃ q : mdGraph.Walk u v, mdGraph.dist u v = q.length := by
        exact?
      obtain ⟨q, hq⟩ := hex'
      exact ⟨q, hq.symm⟩
  obtain ⟨q, hq⟩ := hex
  have hlo := mdLength_lower q
  omega

private theorem mdDegree_card (u : Fin 16) :
    mdGraph.degree u =
      ((Finset.univ : Finset (Fin 16)).filter (fun w => mdGraph.Adj u w)).card := by
  have he : mdGraph.neighborFinset u =
      (Finset.univ : Finset (Fin 16)).filter (fun w => mdGraph.Adj u w) := by
    ext w
    simp
  have hc : (mdGraph.neighborFinset u).card = mdGraph.degree u := by
    first
    | rfl
    | exact mdGraph.card_neighborFinset_eq_degree u
    | exact?
  rw [← hc, he]

private theorem mdDegree_0 :
    ((Finset.univ : Finset (Fin 16)).filter (fun w => mdGraph.Adj 0 w)).card =
      (if (0 : Fin 16).val < 12 then 4 else 3) := by decide

private theorem mdDegree_1 :
    ((Finset.univ : Finset (Fin 16)).filter (fun w => mdGraph.Adj 1 w)).card =
      (if (1 : Fin 16).val < 12 then 4 else 3) := by decide

private theorem mdDegree_2 :
    ((Finset.univ : Finset (Fin 16)).filter (fun w => mdGraph.Adj 2 w)).card =
      (if (2 : Fin 16).val < 12 then 4 else 3) := by decide

private theorem mdDegree_3 :
    ((Finset.univ : Finset (Fin 16)).filter (fun w => mdGraph.Adj 3 w)).card =
      (if (3 : Fin 16).val < 12 then 4 else 3) := by decide

private theorem mdDegree_4 :
    ((Finset.univ : Finset (Fin 16)).filter (fun w => mdGraph.Adj 4 w)).card =
      (if (4 : Fin 16).val < 12 then 4 else 3) := by decide

private theorem mdDegree_5 :
    ((Finset.univ : Finset (Fin 16)).filter (fun w => mdGraph.Adj 5 w)).card =
      (if (5 : Fin 16).val < 12 then 4 else 3) := by decide

private theorem mdDegree_6 :
    ((Finset.univ : Finset (Fin 16)).filter (fun w => mdGraph.Adj 6 w)).card =
      (if (6 : Fin 16).val < 12 then 4 else 3) := by decide

private theorem mdDegree_7 :
    ((Finset.univ : Finset (Fin 16)).filter (fun w => mdGraph.Adj 7 w)).card =
      (if (7 : Fin 16).val < 12 then 4 else 3) := by decide

private theorem mdDegree_8 :
    ((Finset.univ : Finset (Fin 16)).filter (fun w => mdGraph.Adj 8 w)).card =
      (if (8 : Fin 16).val < 12 then 4 else 3) := by decide

private theorem mdDegree_9 :
    ((Finset.univ : Finset (Fin 16)).filter (fun w => mdGraph.Adj 9 w)).card =
      (if (9 : Fin 16).val < 12 then 4 else 3) := by decide

private theorem mdDegree_10 :
    ((Finset.univ : Finset (Fin 16)).filter (fun w => mdGraph.Adj 10 w)).card =
      (if (10 : Fin 16).val < 12 then 4 else 3) := by decide

private theorem mdDegree_11 :
    ((Finset.univ : Finset (Fin 16)).filter (fun w => mdGraph.Adj 11 w)).card =
      (if (11 : Fin 16).val < 12 then 4 else 3) := by decide

private theorem mdDegree_12 :
    ((Finset.univ : Finset (Fin 16)).filter (fun w => mdGraph.Adj 12 w)).card =
      (if (12 : Fin 16).val < 12 then 4 else 3) := by decide

private theorem mdDegree_13 :
    ((Finset.univ : Finset (Fin 16)).filter (fun w => mdGraph.Adj 13 w)).card =
      (if (13 : Fin 16).val < 12 then 4 else 3) := by decide

private theorem mdDegree_14 :
    ((Finset.univ : Finset (Fin 16)).filter (fun w => mdGraph.Adj 14 w)).card =
      (if (14 : Fin 16).val < 12 then 4 else 3) := by decide

private theorem mdDegree_15 :
    ((Finset.univ : Finset (Fin 16)).filter (fun w => mdGraph.Adj 15 w)).card =
      (if (15 : Fin 16).val < 12 then 4 else 3) := by decide

private theorem mdDegree (u : Fin 16) :
    mdGraph.degree u = if u.val < 12 then 4 else 3 := by
  rw [mdDegree_card]
  fin_cases u
  · exact mdDegree_0
  · exact mdDegree_1
  · exact mdDegree_2
  · exact mdDegree_3
  · exact mdDegree_4
  · exact mdDegree_5
  · exact mdDegree_6
  · exact mdDegree_7
  · exact mdDegree_8
  · exact mdDegree_9
  · exact mdDegree_10
  · exact mdDegree_11
  · exact mdDegree_12
  · exact mdDegree_13
  · exact mdDegree_14
  · exact mdDegree_15

private theorem mdDegreeClasses :
    ((Finset.univ : Finset (Fin 16)).image (fun v => mdGraph.degree v)).card = 2 := by
  simp_rw [mdDegree] <;> decide

-- Both counting operations use computational instances on the finite labels.
private def mdEligibleDec (w u v : Fin 16) :
    Decidable (u < v ∧ u ≠ w ∧ v ≠ w) :=
  inferInstanceAs (Decidable (u.val < v.val ∧ u ≠ w ∧ v ≠ w))

private def mdThroughCount (w u v : Fin 16) : ℕ :=
  (@Finset.filter (List (Fin 16)) (fun xs => w ∈ xs)
    (fun xs => inferInstanceAs (Decidable (w ∈ xs))) (mdShortRoutes u v)).card

private def mdTerm (w u v : Fin 16) : ℚ :=
  if u < v ∧ u ≠ w ∧ v ≠ w then
    (mdThroughCount w u v : ℚ) / ((mdShortRoutes u v).card : ℚ)
  else 0

private theorem mdBet_eq_rows (w : Fin 16) :
    mostafaTwoDegreeBetweenness mdGraph w =
      ∑ u : Fin 16, ∑ v : Fin 16, mdTerm w u v := by
  simp only [mostafaTwoDegreeBetweenness, mdDistance, mdRoutes_card,
    mdRoutes_filter_card, mdShort_eq, Finset.sum_filter, mdTerm, mdThroughCount]
  rw [Fintype.sum_prod_type]

private theorem mdShort_card_cases (u v : Fin 16) :
    (mdShortRoutes u v).card = 1 ∨ (mdShortRoutes u v).card = 2 ∨
      (mdShortRoutes u v).card = 3 := by
  have hpos : 0 < (mdShortRoutes u v).card :=
    Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr (mdCert u v).2.1)
  have hle : (mdShortRoutes u v).card ≤ 3 := by
    unfold mdShortRoutes
    split_ifs
    all_goals
      first
      | simpa only [Finset.card_singleton] using (show (1 : ℕ) ≤ 3 by decide)
      | exact le_trans Finset.card_le_two (show (2 : ℕ) ≤ 3 by decide)
      | exact Finset.card_le_three
  omega

-- A unit is one sixth of a geodesic contribution. Every denominator divides six.
private def mdUnitTerm (w u v : Fin 16) : ℕ :=
  @ite ℕ (u < v ∧ u ≠ w ∧ v ≠ w) (mdEligibleDec w u v)
    (mdThroughCount w u v * (6 / (mdShortRoutes u v).card)) 0

private theorem mdUnitTerm_cast (w u v : Fin 16) :
    (mdUnitTerm w u v : ℚ) = 6 * mdTerm w u v := by
  by_cases h : u < v ∧ u ≠ w ∧ v ≠ w
  · simp only [mdUnitTerm, mdTerm, if_pos h, Nat.cast_mul]
    rcases mdShort_card_cases u v with hc | hc | hc <;>
      rw [hc] <;> norm_num <;> ring
  · simp only [mdUnitTerm, mdTerm, if_neg h, Nat.cast_zero, mul_zero]

private def mdRowUnits (w u : Fin 16) : ℕ :=
  ∑ v : Fin 16, mdUnitTerm w u v

private def mdTotalUnits (w : Fin 16) : ℕ :=
  ∑ u : Fin 16, mdRowUnits w u

private theorem mdTotalUnits_cast (w : Fin 16) :
    (mdTotalUnits w : ℚ) = 6 * mostafaTwoDegreeBetweenness mdGraph w := by
  simp only [mdTotalUnits, mdRowUnits, Nat.cast_sum, mdUnitTerm_cast,
    mdBet_eq_rows, Finset.mul_sum]

-- Each closed certificate evaluates the natural-number count for one vertex.
private theorem mdTotalUnits_0 : mdTotalUnits 0 = 42 := by
  decide +kernel

private theorem mdTotalUnits_1 : mdTotalUnits 1 = 42 := by
  decide +kernel

private theorem mdTotalUnits_2 : mdTotalUnits 2 = 42 := by
  decide +kernel

private theorem mdTotalUnits_3 : mdTotalUnits 3 = 42 := by
  decide +kernel

private theorem mdTotalUnits_4 : mdTotalUnits 4 = 42 := by
  decide +kernel

private theorem mdTotalUnits_5 : mdTotalUnits 5 = 42 := by
  decide +kernel

private theorem mdTotalUnits_6 : mdTotalUnits 6 = 42 := by
  decide +kernel

private theorem mdTotalUnits_7 : mdTotalUnits 7 = 42 := by
  decide +kernel

private theorem mdTotalUnits_8 : mdTotalUnits 8 = 42 := by
  decide +kernel

private theorem mdTotalUnits_9 : mdTotalUnits 9 = 42 := by
  decide +kernel

private theorem mdTotalUnits_10 : mdTotalUnits 10 = 42 := by
  decide +kernel

private theorem mdTotalUnits_11 : mdTotalUnits 11 = 42 := by
  decide +kernel

private theorem mdTotalUnits_12 : mdTotalUnits 12 = 72 := by
  decide +kernel

private theorem mdTotalUnits_13 : mdTotalUnits 13 = 72 := by
  decide +kernel

private theorem mdTotalUnits_14 : mdTotalUnits 14 = 72 := by
  decide +kernel

private theorem mdTotalUnits_15 : mdTotalUnits 15 = 72 := by
  decide +kernel

private theorem mdTotalUnits_eq (w : Fin 16) :
    mdTotalUnits w = if w.val < 12 then 42 else 72 := by
  fin_cases w
  · exact mdTotalUnits_0
  · exact mdTotalUnits_1
  · exact mdTotalUnits_2
  · exact mdTotalUnits_3
  · exact mdTotalUnits_4
  · exact mdTotalUnits_5
  · exact mdTotalUnits_6
  · exact mdTotalUnits_7
  · exact mdTotalUnits_8
  · exact mdTotalUnits_9
  · exact mdTotalUnits_10
  · exact mdTotalUnits_11
  · exact mdTotalUnits_12
  · exact mdTotalUnits_13
  · exact mdTotalUnits_14
  · exact mdTotalUnits_15

private theorem mdBet (w : Fin 16) :
    mostafaTwoDegreeBetweenness mdGraph w =
      if w.val < 12 then 7 else 12 := by
  have h := mdTotalUnits_cast w
  rw [mdTotalUnits_eq w] at h
  by_cases hw : w.val < 12 <;> norm_num [hw] at h ⊢ <;> linarith

private theorem mdReversal (u v : Fin 16) :
    mdGraph.degree u ≤ mdGraph.degree v ↔
      mostafaTwoDegreeBetweenness mdGraph v ≤
        mostafaTwoDegreeBetweenness mdGraph u := by
  rw [mdDegree u, mdDegree v, mdBet u, mdBet v]
  by_cases hu : u.val < 12 <;> by_cases hv : v.val < 12 <;>
    norm_num [hu, hv]

-- The computational instance and the target's instance are equal by subsingleton elimination.
private theorem mdAnyDec (D : DecidableRel mdGraph.Adj) :
    letI : DecidableRel mdGraph.Adj := D
    mdGraph.Connected ∧
      ((Finset.univ : Finset (Fin 16)).image (fun v => mdGraph.degree v)).card = 2 ∧
      ∀ u v : Fin 16, mdGraph.degree u ≤ mdGraph.degree v ↔
        mostafaTwoDegreeBetweenness mdGraph v ≤ mostafaTwoDegreeBetweenness mdGraph u := by
  have hD : D = mdGraphDec := Subsingleton.elim _ _
  subst D
  exact ⟨mdConnected, mdDegreeClasses, mdReversal⟩

theorem wishpool_solution : wishpool_target_prop := by
  unfold wishpool_target_prop
  exact ⟨16, mdGraph, mdAnyDec (Classical.decRel mdGraph.Adj)⟩
