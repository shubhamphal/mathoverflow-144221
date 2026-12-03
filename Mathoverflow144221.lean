module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.Connected.LocallyConnected
public import Mathlib.Topology.Metrizable.Basic

/-!
# Peano Continua Are Not Determined by Their Hausdorff Covering Energies

This module resolves MathOverflow question 144221 (asked by `Joseph Van Name` on October 7, 2013,
`https://mathoverflow.net/questions/144221`) in the negative. For a compact metric space `(X, d)`
and a gauge function `h : ℝ → ℝ`, let `coveringEnergy d h ε` denote the infimum of finite sums
`∑ i, h(a_i)` over finite covers of `X` by open `d`-balls of radii `0 ≤ a_i < ε`, and let
`L d h = ⨆ n : ℕ, coveringEnergy d h ((n + 1)⁻¹)` denote the resulting limit as `ε → 0`. The
question asks whether two Peano spaces (compact, connected, locally connected metrizable spaces)
`X` and `Y` whose families of topologically compatible metrics have identical covering-energy
functionals `h ↦ L(·, h)` must be homeomorphic, or at least contain homeomorphic nonempty open
subsets `U ⊆ X` and `V ⊆ Y`.

We construct two explicit Peano continua `X` and `Y` such that every compatible metric on `X`
extends isometrically (with a 1-Lipschitz retraction) to a compatible metric on `Y` with the exact
same covering energy `L d h = L d' h` for every function `h : ℝ → ℝ`, and symmetrically every
compatible metric on `Y` extends isometrically (with a 1-Lipschitz retraction) to a compatible
metric on `X` with `L d h = L d' h` for every `h : ℝ → ℝ`, yet no nonempty open subset of `X` is
homeomorphic to any nonempty open subset of `Y`.

## Proof Overview

1. **Square-embedding lower bound and null-bouquet preservation.** For any topological space `Z`
   containing a continuous injective copy of the unit square `[0, 1]²`, every compatible metric `d`
   on `Z` satisfies `L d id = ⊤` by finite ball-chaining along arbitrarily many pairwise disjoint
   horizontal slices. Given a compact connected locally connected base `Z` with `L d id = ⊤` and a
   sequence of pointed compact connected locally connected fibers `(F_m, o_m, ρ_m)` with connected
   open root balls, diameters tending to `0`, and linear covering numbers `N(F_m, ρ_m, t) ≤ C_m / t`
   for `0 < t < 1`, the tree-sum metric `d_W` on the null bouquet `W = Z ∨_m F_m` yields a Peano
   space independent of the choice of compatible base metric `d` and satisfies `L d_W h = L d h`
   for every function `h : ℝ → ℝ`: if `h(t) ≥ c_0 t` on `(0, ε_0)` then `L d_W h = ⊤ = L d h`;
   otherwise uniform Lebesgue slack of any finite open ball cover of compact `Z` absorbs all
   cofinitely many small fibers at unchanged radii while the remaining finitely many fibers are
   covered at arbitrarily small radius `t` with `h(t) / t` arbitrarily small.
2. **Self-absorbing dyadic dendrite.** Partition the dyadic rationals in `(0, 1)` into the dense
   disjoint countable sets `D_0` (even 2-adic denominator exponent) and `D_1` (odd exponent).
   Iteratively attaching rescaled arcs along `D_0` with scaling factor `4^{-(j+1)}` at the `j`-th
   point of `D_0` and completing with infinite address leaves yields a compact dendrite `T` with
   connected open root balls, diameter at most `8 / 3`, and covering numbers at most `6 / t`.
3. **Alternating null bouquets and Cantor back-and-forth absorption.** Let `Y` be the null bouquet
   over `[0, 1]²` attaching rescaled copies of `T` along a dense sequence in `[0, 1]²`; let `X` be
   the null bouquet over `Y` attaching shrinking free arcs `[0, 1]` at all `D_1`-points of all tree
   edges of `Y`; and let `Y⁺` be the null bouquet over `X` attaching shrinking copies of `T` at all
   `D_0`-points of all free arcs. A strictly monotone Cantor back-and-forth bijection
   `D_0 ⊕ D_1 ≃ D_0` extends by Dedekind cuts to an orientation-preserving homeomorphism of `[0, 1]`
   and induces a homeomorphism `Y⁺ ≃ₜ Y`. Thus compatible metrics extend bidirectionally between `X`
   and `Y` while preserving `L(·, h)` for all `h`. Finally, every nonempty open `U ⊆ X` contains an
   open free arc homeomorphic to `(0, 1)`, whereas every nonempty open `V ⊆ Y` contains a
   topological triod, precluding any homeomorphism `U ≃ₜ V` by pigeonhole and the intermediate value
   theorem.
-/

@[expose] public section

namespace Mathoverflow144221

/-- A function `d` is a metric on `X`. -/
def IsMetric {X : Type} (d : X → X → ℝ) : Prop :=
  (∀ x, d x x = 0) ∧
  (∀ x y, d x y = 0 → x = y) ∧
  (∀ x y, d x y = d y x) ∧
  (∀ x y z, d x z ≤ d x y + d y z)

/-- The metric `d` induces the given topology on `X`. -/
def InducesTopology {X : Type} [TopologicalSpace X] (d : X → X → ℝ) : Prop :=
  ∀ s : Set X, IsOpen s ↔ ∀ x ∈ s, ∃ ε > 0, {y | d x y < ε} ⊆ s

/-- Infimal `h`-cost of a finite cover of `X` by open `d`-balls of radius less than `ε`. -/
noncomputable def coveringEnergy {X : Type} (d : X → X → ℝ) (h : ℝ → ℝ) (ε : ℝ) :
    ENNReal :=
  sInf { ∑ p ∈ s, ENNReal.ofReal (h p.2) |
    (s : Finset (X × ℝ))
    (_ : ∀ p ∈ s, 0 ≤ p.2 ∧ p.2 < ε)
    (_ : ∀ x : X, ∃ p ∈ s, d x p.1 < p.2) }

/-- The covering energy `L(d, h)`, obtained as the monotone limit of
`coveringEnergy` as the radius bound tends to zero. -/
noncomputable def L {X : Type} (d : X → X → ℝ) (h : ℝ → ℝ) : ENNReal :=
  ⨆ n : ℕ, coveringEnergy d h ((n + 1 : ℝ)⁻¹)

end Mathoverflow144221

end

namespace Mathoverflow144221

/-! ### Section 1: Compatible metrics, covering energies, and the square lower bound -/

private lemma isMetric_nonneg {X : Type} {d : X → X → ℝ} (hd : IsMetric d) (x y : X) :
    0 ≤ d x y := by
  have h0 : 0 ≤ d x y + d y x := by rw [← hd.1 x]; exact hd.2.2.2 x y x
  have hs : d y x = d x y := hd.2.2.1 y x
  linarith

private lemma isMetric_pos_of_ne {X : Type} {d : X → X → ℝ} (hd : IsMetric d) {x y : X}
    (hxy : x ≠ y) : 0 < d x y :=
  lt_of_le_of_ne (isMetric_nonneg hd x y) (fun h => hxy (hd.2.1 x y h.symm))

private lemma isMetric_dist (X : Type) [MetricSpace X] : IsMetric (dist : X → X → ℝ) :=
  ⟨dist_self, fun _ _ => eq_of_dist_eq_zero, dist_comm, dist_triangle⟩

private lemma inducesTopology_dist (X : Type) [MetricSpace X] :
    InducesTopology (dist : X → X → ℝ) := by
  intro s
  rw [Metric.isOpen_iff]
  refine ⟨fun h x hx => ?_, fun h x hx => ?_⟩
  · rcases h x hx with ⟨ε, hε, hsub⟩
    exact ⟨ε, hε, fun y hy => hsub (by simpa [Metric.mem_ball, dist_comm] using hy)⟩
  · rcases h x hx with ⟨ε, hε, hsub⟩
    exact ⟨ε, hε, fun y hy => hsub (by simpa [Metric.mem_ball, dist_comm] using hy)⟩

private lemma dBall_isOpen {X : Type} [TopologicalSpace X] {d : X → X → ℝ}
    (hd : IsMetric d) (ht : InducesTopology d) (x : X) (r : ℝ) :
    IsOpen {y : X | d x y < r} := by
  rw [ht]
  intro y hy
  refine ⟨r - d x y, sub_pos.mpr hy, fun z hz => ?_⟩
  have htr := hd.2.2.2 x y z
  change d x z < r
  change d x y < r at hy
  change d y z < r - d x y at hz
  linarith

private lemma dBall_isOpen_left {X : Type} [TopologicalSpace X] {d : X → X → ℝ}
    (hd : IsMetric d) (ht : InducesTopology d) (x : X) (r : ℝ) :
    IsOpen {y : X | d y x < r} := by
  have heq : {y : X | d y x < r} = {y : X | d x y < r} := by
    ext y; simp [hd.2.2.1 y x]
  rw [heq]
  exact dBall_isOpen hd ht x r

private lemma inducesTopology_continuous_pair {X : Type} [TopologicalSpace X] {d : X → X → ℝ}
    (hd : IsMetric d) (ht : InducesTopology d) :
    Continuous (fun p : X × X => d p.1 p.2) := by
  rw [continuous_def]
  intro U hU
  rw [isOpen_iff_forall_mem_open]
  intro ⟨x, y⟩ hxy
  rcases Metric.isOpen_iff.mp hU (d x y) hxy with ⟨ε, hε, hsub⟩
  have hε2 : 0 < ε / 2 := half_pos hε
  refine ⟨{x' | d x x' < ε / 2} ×ˢ {y' | d y y' < ε / 2}, ?_,
    (dBall_isOpen hd ht x (ε / 2)).prod (dBall_isOpen hd ht y (ε / 2)), ?_⟩
  · intro ⟨x', y'⟩ ⟨hx', hy'⟩
    apply hsub
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    have h1 : d x' y' ≤ d x' x + (d x y + d y y') :=
      (hd.2.2.2 x' x y').trans (add_le_add_right (hd.2.2.2 x y y') _)
    have h2 : d x y ≤ d x x' + (d x' y' + d y' y) :=
      (hd.2.2.2 x x' y).trans (add_le_add_right (hd.2.2.2 x' y' y) _)
    rw [hd.2.2.1 x' x] at h1
    rw [hd.2.2.1 y' y] at h2
    change d x x' < ε / 2 at hx'
    change d y y' < ε / 2 at hy'
    dsimp only
    exact ⟨by linarith, by linarith⟩
  · exact ⟨by simpa [hd.1 x] using hε2, by simpa [hd.1 y] using hε2⟩

private lemma inducesTopology_continuous_left {X : Type} [TopologicalSpace X] {d : X → X → ℝ}
    (hd : IsMetric d) (ht : InducesTopology d) (y : X) :
    Continuous (fun x : X => d x y) :=
  (inducesTopology_continuous_pair hd ht).comp (continuous_id.prodMk continuous_const)

private lemma finset_sum_image_ennreal_le {α β : Type} [DecidableEq β]
    (s : Finset α) (g : α → β) (f : β → ENNReal) :
    ∑ b ∈ s.image g, f b ≤ ∑ a ∈ s, f (g a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.image_insert, Finset.sum_insert ha]
    by_cases hga : g a ∈ s.image g
    · rw [Finset.insert_eq_of_mem hga]
      exact ih.trans (self_le_add_left _ _)
    · rw [Finset.sum_insert hga]
      exact add_le_add_right ih _

private lemma finset_sum_biUnion_ennreal_le {α β : Type} [DecidableEq β]
    (s : Finset α) (t : α → Finset β) (f : β → ENNReal) :
    ∑ b ∈ s.biUnion t, f b ≤ ∑ a ∈ s, ∑ b ∈ t a, f b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have hunion : ∑ b ∈ t a ∪ s.biUnion t, f b ≤
        (∑ b ∈ t a, f b) + ∑ b ∈ s.biUnion t, f b := by
      rw [← Finset.sum_union_inter]
      exact self_le_add_right _ _
    exact hunion.trans (add_le_add_right ih _)

private lemma coveringEnergy_le_of_cover {X : Type} (d : X → X → ℝ) (h : ℝ → ℝ) (ε : ℝ)
    (s : Finset (X × ℝ)) (hr : ∀ p ∈ s, 0 ≤ p.2 ∧ p.2 < ε)
    (hc : ∀ x : X, ∃ p ∈ s, d x p.1 < p.2) :
    coveringEnergy d h ε ≤ ∑ p ∈ s, ENNReal.ofReal (h p.2) :=
  sInf_le ⟨s, hr, hc, rfl⟩

private lemma coveringEnergy_antitone {X : Type} (d : X → X → ℝ) (h : ℝ → ℝ)
    {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂) :
    coveringEnergy d h ε₂ ≤ coveringEnergy d h ε₁ := by
  apply le_sInf
  rintro _ ⟨s, hr, hc, rfl⟩
  exact coveringEnergy_le_of_cover d h ε₂ s (fun p hp => ⟨(hr p hp).1, (hr p hp).2.trans_le hε⟩) hc

private lemma coveringEnergy_le_of_surj_nonexpansive {X Y : Type}
    {dX : X → X → ℝ} {dY : Y → Y → ℝ} (r : Y → X) (hsurj : Function.Surjective r)
    (hlip : ∀ y₁ y₂ : Y, dX (r y₁) (r y₂) ≤ dY y₁ y₂) (h : ℝ → ℝ) (ε : ℝ) :
    coveringEnergy dX h ε ≤ coveringEnergy dY h ε := by
  classical
  apply le_sInf
  rintro _ ⟨s, hr, hc, rfl⟩
  let g : Y × ℝ → X × ℝ := fun p => (r p.1, p.2)
  have hle : coveringEnergy dX h ε ≤ ∑ q ∈ s.image g, ENNReal.ofReal (h q.2) := by
    apply coveringEnergy_le_of_cover
    · intro q hq
      rcases Finset.mem_image.mp hq with ⟨p, hp, rfl⟩
      exact hr p hp
    · intro x
      rcases hsurj x with ⟨y, rfl⟩
      rcases hc y with ⟨p, hp, hlt⟩
      exact ⟨g p, Finset.mem_image_of_mem g hp, (hlip y p.1).trans_lt hlt⟩
  exact hle.trans (finset_sum_image_ennreal_le s g (fun q => ENNReal.ofReal (h q.2)))

private lemma L_le_of_surj_nonexpansive {X Y : Type}
    {dX : X → X → ℝ} {dY : Y → Y → ℝ} (r : Y → X) (hsurj : Function.Surjective r)
    (hlip : ∀ y₁ y₂ : Y, dX (r y₁) (r y₂) ≤ dY y₁ y₂) (h : ℝ → ℝ) :
    L dX h ≤ L dY h :=
  iSup_mono fun n => coveringEnergy_le_of_surj_nonexpansive r hsurj hlip h ((n + 1 : ℝ)⁻¹)

private lemma isMetric_comap_equiv {X Y : Type} {d : X → X → ℝ} (hd : IsMetric d)
    (e : Y ≃ X) : IsMetric (fun y₁ y₂ => d (e y₁) (e y₂)) :=
  ⟨fun y => hd.1 (e y),
   fun _ _ h => e.injective (hd.2.1 _ _ h),
   fun y₁ y₂ => hd.2.2.1 (e y₁) (e y₂),
   fun y₁ y₂ y₃ => hd.2.2.2 (e y₁) (e y₂) (e y₃)⟩

private lemma inducesTopology_comap_homeo {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {d : X → X → ℝ} (ht : InducesTopology d) (e : Y ≃ₜ X) :
    InducesTopology (fun y₁ y₂ => d (e y₁) (e y₂)) := by
  intro s
  have heq : IsOpen s ↔ IsOpen (e.symm ⁻¹' s) := by
    refine ⟨fun hs => hs.preimage e.symm.continuous, fun hs => ?_⟩
    have hs' : s = e ⁻¹' (e.symm ⁻¹' s) := by ext y; simp
    rw [hs']
    exact hs.preimage e.continuous
  rw [heq, ht]
  refine ⟨fun h y hy => ?_, fun h x hx => ?_⟩
  · rcases h (e y) (by simpa using hy) with ⟨ε, hε, hsub⟩
    exact ⟨ε, hε, fun y' hy' => by simpa using hsub (show d (e y) (e y') < ε from hy')⟩
  · rcases h (e.symm x) hx with ⟨ε, hε, hsub⟩
    refine ⟨ε, hε, fun x' hx' => hsub ?_⟩
    change d (e (e.symm x)) (e (e.symm x')) < ε
    simpa using hx'

private lemma L_comap_equiv {X Y : Type} (d : X → X → ℝ) (e : Y ≃ X) (h : ℝ → ℝ) :
    L (fun y₁ y₂ => d (e y₁) (e y₂)) h = L d h := by
  apply le_antisymm
  · exact L_le_of_surj_nonexpansive e.symm e.symm.surjective (fun x₁ x₂ => by simp) h
  · exact L_le_of_surj_nonexpansive e e.surjective (fun _ _ => le_rfl) h

/-- Positive separation between two disjoint nonempty compact subsets in a compatible metric. -/
private lemma exists_pos_sep_compact {X : Type} [TopologicalSpace X] {d : X → X → ℝ}
    (hd : IsMetric d) (ht : InducesTopology d) {K₁ K₂ : Set X}
    (hK₁ : IsCompact K₁) (hK₂ : IsCompact K₂) (hne₁ : K₁.Nonempty) (hne₂ : K₂.Nonempty)
    (hdisj : Disjoint K₁ K₂) :
    ∃ δ > 0, ∀ x ∈ K₁, ∀ y ∈ K₂, δ ≤ d x y := by
  rcases (hK₁.prod hK₂).exists_isMinOn (hne₁.prod hne₂)
    (inducesTopology_continuous_pair hd ht).continuousOn with ⟨⟨x₀, y₀⟩, ⟨hx₀, hy₀⟩, hmin⟩
  have hne : x₀ ≠ y₀ := fun h => Set.disjoint_left.mp hdisj hx₀ (h ▸ hy₀)
  exact ⟨d x₀ y₀, isMetric_pos_of_ne hd hne, fun x hx y hy => hmin (Set.mk_mem_prod hx hy)⟩

/-- Finite open-ball chaining bound along a preconnected subset. -/
private lemma preconnected_ball_chain_le {X : Type} [TopologicalSpace X] {d : X → X → ℝ}
    (hd : IsMetric d) (ht : InducesTopology d) {S : Set X} (hS : IsPreconnected S)
    (t : Finset (X × ℝ)) (hr : ∀ p ∈ t, 0 ≤ p.2)
    (hcov : ∀ z ∈ S, ∃ p ∈ t, d z p.1 < p.2) {u v : X} (hu : u ∈ S) (hv : v ∈ S) :
    d u v ≤ ∑ p ∈ t, 2 * p.2 := by
  classical
  have hgrow : ∀ (n : ℕ) (seen : Finset (X × ℝ)),
      seen ⊆ t → (t \ seen).card = n → (∃ p₀ ∈ seen, d u p₀.1 < p₀.2) →
      (∀ p ∈ seen, d u p.1 ≤ p.2 + ∑ q ∈ seen.erase p, 2 * q.2) →
      d u v ≤ ∑ p ∈ t, 2 * p.2 := by
    intro n
    induction n with
    | zero =>
      intro seen hst hcard _ hbound
      rcases hcov v hv with ⟨p, hpt, hvp⟩
      have hps : p ∈ seen := by
        by_contra hnp
        have hmem : p ∈ t \ seen := Finset.mem_sdiff.mpr ⟨hpt, hnp⟩
        rw [Finset.card_eq_zero.mp hcard] at hmem
        exact Finset.notMem_empty p hmem
      have huv : d u v ≤ d u p.1 + d p.1 v := hd.2.2.2 u p.1 v
      rw [hd.2.2.1 p.1 v] at huv
      have hp := hbound p hps
      have hsum : 2 * p.2 + ∑ q ∈ seen.erase p, 2 * q.2 = ∑ q ∈ seen, 2 * q.2 :=
        Finset.add_sum_erase seen (fun q => 2 * q.2) hps
      have hle : ∑ q ∈ seen, 2 * q.2 ≤ ∑ q ∈ t, 2 * q.2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hst fun q hqt _ => by linarith [hr q hqt]
      linarith
    | succ k ih =>
      intro seen hst hcard ⟨p₀, hp₀, hup₀⟩ hbound
      by_cases hov : ∃ p' ∈ t \ seen, ∃ p ∈ seen, ∃ z ∈ S, d z p.1 < p.2 ∧ d z p'.1 < p'.2
      · rcases hov with ⟨p', hp'diff, p, hps, z, _, hzp, hzp'⟩
        rcases Finset.mem_sdiff.mp hp'diff with ⟨hp't, hp'ns⟩
        have hsub' : insert p' seen ⊆ t := Finset.insert_subset_iff.mpr ⟨hp't, hst⟩
        have hsdiff' : t \ insert p' seen = (t \ seen).erase p' := by
          ext q; simp [Finset.mem_sdiff, Finset.mem_erase, and_left_comm]
        have hcard' : (t \ insert p' seen).card = k := by
          rw [hsdiff', Finset.card_erase_of_mem hp'diff, hcard]; omega
        apply ih (insert p' seen) hsub' hcard' ⟨p₀, Finset.mem_insert_of_mem hp₀, hup₀⟩
        intro a has
        rcases Finset.mem_insert.mp has with rfl | has'
        · rw [Finset.erase_insert hp'ns]
          have hsum : 2 * p.2 + ∑ q ∈ seen.erase p, 2 * q.2 = ∑ q ∈ seen, 2 * q.2 :=
            Finset.add_sum_erase seen (fun q => 2 * q.2) hps
          have hstep : d u a.1 ≤ d u p.1 + (d p.1 z + d z a.1) :=
            (hd.2.2.2 u p.1 a.1).trans (add_le_add_right (hd.2.2.2 p.1 z a.1) _)
          rw [hd.2.2.1 p.1 z] at hstep
          have hp := hbound p hps
          linarith
        · have hsub_er : seen.erase a ⊆ (insert p' seen).erase a :=
            Finset.erase_subset_erase a (Finset.subset_insert p' seen)
          have hle : ∑ q ∈ seen.erase a, 2 * q.2 ≤ ∑ q ∈ (insert p' seen).erase a, 2 * q.2 :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub_er fun q hq _ =>
              by linarith [hr q (hsub' (Finset.mem_of_mem_erase hq))]
          linarith [hbound a has']
      · let U₁ : Set X := ⋃ p ∈ seen, {z | d z p.1 < p.2}
        let U₂ : Set X := ⋃ p' ∈ t \ seen, {z | d z p'.1 < p'.2}
        have hU₁ : IsOpen U₁ := isOpen_biUnion fun p _ => dBall_isOpen_left hd ht p.1 p.2
        have hU₂ : IsOpen U₂ := isOpen_biUnion fun p' _ => dBall_isOpen_left hd ht p'.1 p'.2
        have hSU : S ⊆ U₁ ∪ U₂ := by
          intro z hz
          rcases hcov z hz with ⟨p, hpt, hzp⟩
          by_cases hps : p ∈ seen
          · exact Or.inl (Set.mem_iUnion₂.mpr ⟨p, hps, hzp⟩)
          · exact Or.inr (Set.mem_iUnion₂.mpr ⟨p, Finset.mem_sdiff.mpr ⟨hpt, hps⟩, hzp⟩)
        have hvp : v ∈ U₁ := by
          rcases hSU hv with hv1 | hv2
          · exact hv1
          · exfalso
            rcases hS U₁ U₂ hU₁ hU₂ hSU ⟨u, hu, Set.mem_iUnion₂.mpr ⟨p₀, hp₀, hup₀⟩⟩ ⟨v, hv, hv2⟩
              with ⟨z, hzS, hz1, hz2⟩
            rcases Set.mem_iUnion₂.mp hz1 with ⟨p, hps, hzp⟩
            rcases Set.mem_iUnion₂.mp hz2 with ⟨p', hp'd, hzp'⟩
            exact hov ⟨p', hp'd, p, hps, z, hzS, hzp, hzp'⟩
        rcases Set.mem_iUnion₂.mp hvp with ⟨p, hps, hvp'⟩
        change d v p.1 < p.2 at hvp'
        have huv : d u v ≤ d u p.1 + d p.1 v := hd.2.2.2 u p.1 v
        rw [hd.2.2.1 p.1 v] at huv
        have hp := hbound p hps
        have hsum : 2 * p.2 + ∑ q ∈ seen.erase p, 2 * q.2 = ∑ q ∈ seen, 2 * q.2 :=
          Finset.add_sum_erase seen (fun q => 2 * q.2) hps
        have hle : ∑ q ∈ seen, 2 * q.2 ≤ ∑ q ∈ t, 2 * q.2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hst fun q hqt _ => by linarith [hr q hqt]
        linarith
  rcases hcov u hu with ⟨p₀, hp₀t, hup₀⟩
  exact hgrow (t \ {p₀}).card {p₀} (Finset.singleton_subset_iff.mpr hp₀t) rfl
    ⟨p₀, Finset.mem_singleton_self p₀, hup₀⟩ (fun p hp => by
      rcases Finset.mem_singleton.mp hp with rfl
      simp [le_of_lt hup₀])

private abbrev UnitI : Type := Set.Icc (0 : ℝ) 1

private def unitZero : UnitI := ⟨0, ⟨le_rfl, zero_le_one⟩⟩

private def unitOne : UnitI := ⟨1, ⟨zero_le_one, le_rfl⟩⟩

private instance unitI_connectedSpace : ConnectedSpace UnitI :=
  Subtype.connectedSpace ⟨⟨0, ⟨le_rfl, zero_le_one⟩⟩, isPreconnected_Icc⟩

private instance unitI_locallyConnectedSpace : LocallyConnectedSpace UnitI := by
  refine ⟨fun x => Filter.hasBasis_iff.mpr fun U => ⟨fun hU => ?_, fun ⟨V, ⟨_, hxV, _⟩, hVU⟩ =>
    Filter.mem_of_superset (IsOpen.mem_nhds ‹IsOpen V› hxV) hVU⟩⟩
  rcases Metric.mem_nhds_iff.mp hU with ⟨ε, hε, hball⟩
  let V : Set UnitI := {y | y.1 ∈ Set.Ioo (x.1 - ε) (x.1 + ε)}
  have hV_open : IsOpen V := (isOpen_Ioo).preimage continuous_subtype_val
  have hxV : x ∈ V := ⟨by linarith, by linarith⟩
  have hV_sub : V ⊆ U := fun y hy => hball (by
    change |y.1 - x.1| < ε
    exact abs_lt.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩)
  have hV_conn : IsConnected V := by
    refine ⟨⟨x, hxV⟩, ?_⟩
    have himg : Subtype.val '' V = Set.Icc (0 : ℝ) 1 ∩ Set.Ioo (x.1 - ε) (x.1 + ε) := by
      ext r
      exact ⟨fun ⟨y, hy, hyr⟩ => ⟨hyr ▸ y.2, hyr ▸ hy⟩,
        fun ⟨hr1, hr2⟩ => ⟨⟨r, hr1⟩, hr2, rfl⟩⟩
    have hpre : IsPreconnected (Subtype.val '' V) := by
      rw [himg]
      exact (Set.ordConnected_Icc.inter Set.ordConnected_Ioo).isPreconnected
    exact Topology.IsInducing.subtypeVal.isPreconnected_image.mp hpre
  exact ⟨V, ⟨hV_open, hxV, hV_conn⟩, hV_sub⟩

/-- Any space containing a continuous injective image of `[0, 1]²` has `L d id = ⊤` for every
  compatible metric `d`. -/
private lemma L_id_eq_top_of_square_embedding {Z : Type} [TopologicalSpace Z]
    (emb : UnitI × UnitI → Z) (hcont : Continuous emb) (hinj : Function.Injective emb)
    {d : Z → Z → ℝ} (hd : IsMetric d) (ht : InducesTopology d) :
    L d id = ⊤ := by
  classical
  let leftEdge : Set Z := emb '' ({unitZero} ×ˢ Set.univ)
  let rightEdge : Set Z := emb '' ({unitOne} ×ˢ Set.univ)
  have hK₀ : IsCompact leftEdge := (isCompact_singleton.prod isCompact_univ).image hcont
  have hK₁ : IsCompact rightEdge := (isCompact_singleton.prod isCompact_univ).image hcont
  have hne₀ : leftEdge.Nonempty := ⟨emb (unitZero, unitZero), ⟨(unitZero, unitZero),
    ⟨Set.mem_singleton _, Set.mem_univ _⟩, rfl⟩⟩
  have hne₁ : rightEdge.Nonempty := ⟨emb (unitOne, unitZero), ⟨(unitOne, unitZero),
    ⟨Set.mem_singleton _, Set.mem_univ _⟩, rfl⟩⟩
  have hdisj₀₁ : Disjoint leftEdge rightEdge := by
    refine Set.disjoint_left.mpr ?_
    rintro _ ⟨⟨a, b⟩, ⟨ha, _⟩, rfl⟩ ⟨⟨a', b'⟩, ⟨ha', _⟩, heq⟩
    have ha0 : a = unitZero := ha
    have ha1 : a' = unitOne := ha'
    have hEq : a = a' := (congrArg Prod.fst (hinj heq)).symm
    have h01 : (0 : ℝ) = 1 := congrArg Subtype.val (ha0.symm.trans (hEq.trans ha1))
    norm_num at h01
  rcases exists_pos_sep_compact hd ht hK₀ hK₁ hne₀ hne₁ hdisj₀₁ with ⟨d₀, hd₀, hsep₀₁⟩
  rw [eq_top_iff]
  by_contra hntop
  have hlt_top : L d id < ⊤ := lt_top_iff_ne_top.mpr fun heq => hntop (by simp [heq])
  let B : ℝ := (L d id).toReal + 1
  obtain ⟨M, hM⟩ : ∃ M : ℕ, 1 ≤ M ∧ B < ((M + 1 : ℕ) : ℝ) * (d₀ / 2) := by
    obtain ⟨M, hM⟩ := exists_nat_gt (max 1 (B / (d₀ / 2)))
    have hM1 : 1 ≤ M := by
      have : (1 : ℝ) < (M : ℝ) := (le_max_left _ _).trans_lt hM
      exact_mod_cast le_of_lt this
    refine ⟨M, hM1, ?_⟩
    have h1 : B / (d₀ / 2) < (M : ℝ) := (le_max_right _ _).trans_lt hM
    have h2 : B < (M : ℝ) * (d₀ / 2) := (div_lt_iff₀ (half_pos hd₀)).mp h1
    have h3 : (M : ℝ) ≤ ((M + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ M
    exact h2.trans_le (mul_le_mul_of_nonneg_right h3 (le_of_lt (half_pos hd₀)))
  let yCoord : Fin (M + 1) → UnitI := fun j =>
    ⟨(j.1 : ℝ) / (M : ℝ), by
      have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (Nat.succ_le_iff.mp hM.1)
      refine ⟨div_nonneg (Nat.cast_nonneg _) (le_of_lt hMpos), (div_le_one hMpos).mpr ?_⟩
      exact_mod_cast Nat.le_of_lt_succ j.2⟩
  have hy_inj : Function.Injective yCoord := by
    intro j₁ j₂ heq
    have hMne : (M : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (Nat.succ_le_iff.mp hM.1))
    have hval : (j₁.1 : ℝ) / (M : ℝ) = (j₂.1 : ℝ) / (M : ℝ) := congrArg Subtype.val heq
    have hmul : (j₁.1 : ℝ) = (j₂.1 : ℝ) := by
      have := congrArg (· * (M : ℝ)) hval
      simpa [div_mul_cancel₀ _ hMne] using this
    exact Fin.ext (Nat.cast_injective hmul)
  let slice : Fin (M + 1) → Set Z := fun j => emb '' (Set.univ ×ˢ {yCoord j})
  have hslice_cpt : ∀ j, IsCompact (slice j) := fun j =>
    (isCompact_univ.prod isCompact_singleton).image hcont
  have hslice_ne : ∀ j, (slice j).Nonempty := fun j =>
    ⟨emb (unitZero, yCoord j), ⟨(unitZero, yCoord j), ⟨Set.mem_univ _, rfl⟩, rfl⟩⟩
  have hslice_conn : ∀ j, IsPreconnected (slice j) := fun j =>
    (isPreconnected_univ.prod isPreconnected_singleton).image emb hcont.continuousOn
  have hpair_sep : ∃ δ > 0, ∀ j₁ j₂ : Fin (M + 1), j₁ ≠ j₂ →
      ∀ x ∈ slice j₁, ∀ y ∈ slice j₂, δ ≤ d x y := by
    have hchoose : ∀ p : Fin (M + 1) × Fin (M + 1),
        ∃ δ > 0, p.1 ≠ p.2 → ∀ x ∈ slice p.1, ∀ y ∈ slice p.2, δ ≤ d x y := by
      intro p
      by_cases hp : p.1 = p.2
      · exact ⟨1, zero_lt_one, fun h => False.elim (h hp)⟩
      · have hdisj : Disjoint (slice p.1) (slice p.2) := by
          refine Set.disjoint_left.mpr ?_
          rintro _ ⟨⟨_, b₁⟩, ⟨_, hb₁⟩, rfl⟩ ⟨⟨_, b₂⟩, ⟨_, hb₂⟩, heq⟩
          have hb : b₁ = b₂ := (congrArg Prod.snd (hinj heq)).symm
          exact hp (hy_inj (hb₁.symm.trans (hb.trans hb₂)))
        rcases exists_pos_sep_compact hd ht (hslice_cpt p.1) (hslice_cpt p.2)
          (hslice_ne p.1) (hslice_ne p.2) hdisj with ⟨δ, hδ, hle⟩
        exact ⟨δ, hδ, fun _ => hle⟩
    let allP : Finset (Fin (M + 1) × Fin (M + 1)) := Finset.univ
    have hneP : allP.Nonempty := ⟨(0, 0), Finset.mem_univ _⟩
    refine ⟨allP.inf' hneP (fun p => (hchoose p).choose),
      (Finset.lt_inf'_iff hneP).mpr fun p _ => (hchoose p).choose_spec.1,
      fun j₁ j₂ hne x hx y hy =>
        (Finset.inf'_le (fun p => (hchoose p).choose) (Finset.mem_univ (j₁, j₂))).trans
          ((hchoose (j₁, j₂)).choose_spec.2 hne x hx y hy)⟩
  rcases hpair_sep with ⟨δ, hδ, hsep⟩
  obtain ⟨n, hn⟩ := exists_nat_gt (2 / δ)
  have hε_le : 2 * ((n + 1 : ℝ)⁻¹) ≤ δ := by
    have hn1 : 2 / δ < (n + 1 : ℝ) := hn.trans (by linarith)
    have hpos : (0 : ℝ) < (n + 1 : ℝ) := by positivity
    rw [div_lt_iff₀ hδ] at hn1
    calc 2 * ((n + 1 : ℝ)⁻¹) = 2 / (n + 1 : ℝ) := by ring
      _ ≤ δ := (div_le_iff₀ hpos).mpr (by linarith)
  have hce : ENNReal.ofReal (((M + 1 : ℕ) : ℝ) * (d₀ / 2)) ≤
      coveringEnergy d id ((n + 1 : ℝ)⁻¹) := by
    apply le_sInf
    rintro _ ⟨s, hr, hc, rfl⟩
    let sj : Fin (M + 1) → Finset (Z × ℝ) := fun j =>
      s.filter (fun p => ∃ z ∈ slice j, d z p.1 < p.2)
    have hdisj_sj : ∀ j₁ j₂ : Fin (M + 1), j₁ ≠ j₂ → Disjoint (sj j₁) (sj j₂) := by
      intro j₁ j₂ hne
      refine Finset.disjoint_left.mpr fun p hp1 hp2 => ?_
      rcases (Finset.mem_filter.mp hp1).2 with ⟨z₁, hz₁, hd₁⟩
      rcases (Finset.mem_filter.mp hp2).2 with ⟨z₂, hz₂, hd₂⟩
      have h12 : δ ≤ d z₁ z₂ := hsep j₁ j₂ hne z₁ hz₁ z₂ hz₂
      have htr : d z₁ z₂ ≤ d z₁ p.1 + d p.1 z₂ := hd.2.2.2 z₁ p.1 z₂
      rw [hd.2.2.1 p.1 z₂] at htr
      have hpr : p.2 < (n + 1 : ℝ)⁻¹ := (hr p (Finset.mem_filter.mp hp1).1).2
      linarith
    have hchain_j : ∀ j : Fin (M + 1), d₀ / 2 ≤ ∑ p ∈ sj j, p.2 := by
      intro j
      have hu : emb (unitZero, yCoord j) ∈ slice j :=
        ⟨(unitZero, yCoord j), ⟨Set.mem_univ _, rfl⟩, rfl⟩
      have hv : emb (unitOne, yCoord j) ∈ slice j :=
        ⟨(unitOne, yCoord j), ⟨Set.mem_univ _, rfl⟩, rfl⟩
      have h0 : d₀ ≤ d (emb (unitZero, yCoord j)) (emb (unitOne, yCoord j)) :=
        hsep₀₁ _ ⟨(unitZero, yCoord j), ⟨rfl, Set.mem_univ _⟩, rfl⟩
          _ ⟨(unitOne, yCoord j), ⟨rfl, Set.mem_univ _⟩, rfl⟩
      have hch := preconnected_ball_chain_le hd ht (hslice_conn j) (sj j)
        (fun p hp => (hr p (Finset.mem_filter.mp hp).1).1)
        (fun z hz => by
          rcases hc z with ⟨p, hps, hzp⟩
          exact ⟨p, Finset.mem_filter.mpr ⟨hps, z, hz, hzp⟩, hzp⟩) hu hv
      have hmul : ∑ p ∈ sj j, 2 * p.2 = 2 * ∑ p ∈ sj j, p.2 := by rw [Finset.mul_sum]
      linarith
    have hsum_real : ((M + 1 : ℕ) : ℝ) * (d₀ / 2) ≤ ∑ p ∈ s, p.2 := by
      have h1 : ((M + 1 : ℕ) : ℝ) * (d₀ / 2) ≤ ∑ j : Fin (M + 1), ∑ p ∈ sj j, p.2 := by
        calc ((M + 1 : ℕ) : ℝ) * (d₀ / 2)
            = ∑ _j : Fin (M + 1), (d₀ / 2) := by simp
          _ ≤ ∑ j : Fin (M + 1), ∑ p ∈ sj j, p.2 := Finset.sum_le_sum fun j _ => hchain_j j
      have h2 : ∑ j : Fin (M + 1), ∑ p ∈ sj j, p.2 =
          ∑ p ∈ Finset.univ.biUnion sj, p.2 :=
        (Finset.sum_biUnion fun j₁ _ j₂ _ hne => hdisj_sj j₁ j₂ hne).symm
      have h3 : ∑ p ∈ Finset.univ.biUnion sj, p.2 ≤ ∑ p ∈ s, p.2 :=
        Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.biUnion_subset.mpr fun j _ p hp => (Finset.mem_filter.mp hp).1)
          (fun p hps _ => (hr p hps).1)
      exact h1.trans (h2.trans_le h3)
    calc ENNReal.ofReal (((M + 1 : ℕ) : ℝ) * (d₀ / 2))
        ≤ ENNReal.ofReal (∑ p ∈ s, p.2) := ENNReal.ofReal_le_ofReal hsum_real
      _ = ∑ p ∈ s, ENNReal.ofReal (id p.2) :=
          ENNReal.ofReal_sum_of_nonneg fun p hps => (hr p hps).1
  have hle_L : ENNReal.ofReal B ≤ L d id :=
    (ENNReal.ofReal_le_ofReal (le_of_lt hM.2)).trans
      (hce.trans (le_iSup (fun k : ℕ => coveringEnergy d id ((k + 1 : ℝ)⁻¹)) n))
  have hB_pos : 0 ≤ B := by positivity
  have hbad : B ≤ (L d id).toReal := by
    have := ENNReal.toReal_mono (ne_of_lt hlt_top) hle_L
    rwa [ENNReal.toReal_ofReal hB_pos] at this
  linarith [show B = (L d id).toReal + 1 from rfl]

/-! ### Section 2: General null-bouquet Peano spaces and covering-energy invariance -/

/-- Specification of a countable family of pointed metric fibers attached to a base space `Z` with
  connected open root balls, null diameters, and linear covering bounds. -/
private structure NullFiberData (Z : Type) where
  attach : ℕ → Z
  Fiber : ℕ → Type
  metric : ∀ m, MetricSpace (Fiber m)
  base : ∀ m, Fiber m
  compact : ∀ m, @CompactSpace (Fiber m) (metric m).toUniformSpace.toTopologicalSpace
  locConn : ∀ m, @LocallyConnectedSpace (Fiber m) (metric m).toUniformSpace.toTopologicalSpace
  rootBall_conn : ∀ m (r : ℝ), 0 < r →
    @IsConnected (Fiber m) (metric m).toUniformSpace.toTopologicalSpace
      {u : Fiber m | (metric m).dist (base m) u < r}
  null_diam : ∀ η : ℝ, 0 < η → ∃ M : ℕ, ∀ m ≥ M, ∀ u v : Fiber m, (metric m).dist u v < η
  cover_bound : ∀ m : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 < t → t < 1 →
    ∃ A : Finset (Fiber m), (A.card : ℝ) ≤ C / t ∧
      ∀ u : Fiber m, ∃ a ∈ A, (metric m).dist u a < t

/-- Carrier of the null bouquet attaching `(D.Fiber m, D.base m)` to `Z` at `D.attach m`. -/
private def Bouquet {Z : Type} (D : NullFiberData Z) : Type :=
  Z ⊕ Σ m : ℕ, {u : D.Fiber m // u ≠ D.base m}

private def bInl {Z : Type} (D : NullFiberData Z) (z : Z) : Bouquet D := Sum.inl z

private noncomputable def bFiber {Z : Type} (D : NullFiberData Z) (m : ℕ) (u : D.Fiber m) :
    Bouquet D := by
  classical
  exact if h : u = D.base m then Sum.inl (D.attach m) else Sum.inr ⟨m, ⟨u, h⟩⟩

private lemma bFiber_base {Z : Type} (D : NullFiberData Z) (m : ℕ) :
    bFiber D m (D.base m) = Sum.inl (D.attach m) := by
  change (@dite _ (D.base m = D.base m) (Classical.propDecidable _) _ _) = _
  exact dif_pos rfl

private lemma bFiber_ne {Z : Type} (D : NullFiberData Z) (m : ℕ) {u : D.Fiber m}
    (hu : u ≠ D.base m) : bFiber D m u = Sum.inr ⟨m, ⟨u, hu⟩⟩ := by
  change (@dite _ (u = D.base m) (Classical.propDecidable _) _ _) = _
  exact dif_neg hu

private lemma fdist_pos {Z : Type} (D : NullFiberData Z) (m : ℕ) {u v : D.Fiber m}
    (h : u ≠ v) : 0 < (D.metric m).dist u v :=
    (@dist_pos _ (D.metric m) u v).mpr h

private def bRetract {Z : Type} (D : NullFiberData Z) : Bouquet D → Z
    | Sum.inl z => z
    | Sum.inr ⟨m, _⟩ => D.attach m

private def bHeight {Z : Type} (D : NullFiberData Z) : Bouquet D → ℝ
    | Sum.inl _ => 0
    | Sum.inr ⟨m, u⟩ => (D.metric m).dist (D.base m) u.1

/-- Tree-sum metric on `Bouquet D` extending an arbitrary metric `d` on `Z`. -/
private noncomputable def bDist {Z : Type} (D : NullFiberData Z) (d : Z → Z → ℝ) :
    Bouquet D → Bouquet D → ℝ
    | Sum.inr ⟨m₁, u₁⟩, Sum.inr ⟨m₂, u₂⟩ =>
      if h : m₁ = m₂ then (D.metric m₁).dist u₁.1 (h ▸ u₂.1)
      else (D.metric m₁).dist (D.base m₁) u₁.1 + d (D.attach m₁) (D.attach m₂) +
        (D.metric m₂).dist (D.base m₂) u₂.1
    | w₁, w₂ => bHeight D w₁ + d (bRetract D w₁) (bRetract D w₂) + bHeight D w₂

private lemma bHeight_nonneg {Z : Type} (D : NullFiberData Z) (w : Bouquet D) :
    0 ≤ bHeight D w := by
  cases w with
  | inl _ => exact le_rfl
  | inr p => exact @dist_nonneg _ (D.metric p.1).toPseudoMetricSpace _ _

private lemma bHeight_pos {Z : Type} (D : NullFiberData Z) (m : ℕ)
    (u : {u : D.Fiber m // u ≠ D.base m}) :
    0 < bHeight D (Sum.inr ⟨m, u⟩) :=
    fdist_pos D m u.2.symm

private lemma bDist_cross {Z : Type} (D : NullFiberData Z) (d : Z → Z → ℝ)
    (w₁ w₂ : Bouquet D)
    (hdiff : ∀ (m : ℕ) u₁ u₂, w₁ = Sum.inr ⟨m, u₁⟩ → w₂ = Sum.inr ⟨m, u₂⟩ → False) :
    bDist D d w₁ w₂ = bHeight D w₁ + d (bRetract D w₁) (bRetract D w₂) + bHeight D w₂ := by
  cases w₁ with
  | inl _ => rfl
  | inr p₁ =>
    cases w₂ with
    | inl _ => rfl
    | inr p₂ =>
      rcases p₁ with ⟨m₁, u₁⟩
      rcases p₂ with ⟨m₂, u₂⟩
      by_cases hm : m₁ = m₂
      · subst hm; exact False.elim (hdiff m₁ u₁ u₂ rfl rfl)
      · simp [bDist, hm, bHeight, bRetract]

private lemma bDist_same_inr {Z : Type} (D : NullFiberData Z) (d : Z → Z → ℝ)
    (m : ℕ) (u₁ u₂ : {u : D.Fiber m // u ≠ D.base m}) :
    bDist D d (Sum.inr ⟨m, u₁⟩) (Sum.inr ⟨m, u₂⟩) = (D.metric m).dist u₁.1 u₂.1 := by
  simp [bDist]

private lemma bDist_same_le_cross {Z : Type} (D : NullFiberData Z) {d : Z → Z → ℝ}
    (hd : IsMetric d) (m : ℕ) (u₁ u₂ : {u : D.Fiber m // u ≠ D.base m}) :
    bDist D d (Sum.inr ⟨m, u₁⟩) (Sum.inr ⟨m, u₂⟩) ≤
      bHeight D (Sum.inr ⟨m, u₁⟩) +
        d (bRetract D (Sum.inr ⟨m, u₁⟩)) (bRetract D (Sum.inr ⟨m, u₂⟩)) +
        bHeight D (Sum.inr ⟨m, u₂⟩) := by
  rw [bDist_same_inr]
  simp only [bHeight, bRetract, hd.1 (D.attach m), add_zero]
  have htr := (D.metric m).dist_triangle u₁.1 (D.base m) u₂.1
  have hcm := (D.metric m).dist_comm u₁.1 (D.base m)
  linarith

private lemma bDist_bInl {Z : Type} (D : NullFiberData Z) (d : Z → Z → ℝ) (z₁ z₂ : Z) :
    bDist D d (bInl D z₁) (bInl D z₂) = d z₁ z₂ := by
  simp [bInl, bDist, bHeight, bRetract]

private lemma bDist_bFiber {Z : Type} (D : NullFiberData Z) {d : Z → Z → ℝ} (hd : IsMetric d)
    (m : ℕ) (u₁ u₂ : D.Fiber m) :
    bDist D d (bFiber D m u₁) (bFiber D m u₂) = (D.metric m).dist u₁ u₂ := by
  by_cases h1 : u₁ = D.base m <;> by_cases h2 : u₂ = D.base m
  · subst h1; subst h2
    rw [bFiber_base]; simp [bDist, bHeight, bRetract, hd.1]
  · subst h1
    rw [bFiber_base, bFiber_ne D m h2]; simp [bDist, bHeight, bRetract, hd.1]
  · subst h2
    rw [bFiber_ne D m h1, bFiber_base]
    simp [bDist, bHeight, bRetract, hd.1, (D.metric m).dist_comm]
  · rw [bFiber_ne D m h1, bFiber_ne D m h2]; simp [bDist]

private lemma bRetract_nonexpansive {Z : Type} (D : NullFiberData Z) {d : Z → Z → ℝ}
    (hd : IsMetric d) (w₁ w₂ : Bouquet D) :
    d (bRetract D w₁) (bRetract D w₂) ≤ bDist D d w₁ w₂ := by
  cases w₁ with
  | inl z₁ =>
    have h1 := bHeight_nonneg D w₂
    change d z₁ (bRetract D w₂) ≤ 0 + d z₁ (bRetract D w₂) + bHeight D w₂
    linarith
  | inr p₁ =>
    cases w₂ with
    | inl z₂ =>
      have h1 := bHeight_nonneg D (Sum.inr p₁)
      change d (bRetract D (Sum.inr p₁)) z₂ ≤
        bHeight D (Sum.inr p₁) + d (bRetract D (Sum.inr p₁)) z₂ + 0
      linarith
    | inr p₂ =>
      rcases p₁ with ⟨m₁, u₁⟩
      rcases p₂ with ⟨m₂, u₂⟩
      by_cases hm : m₁ = m₂
      · subst hm
        rw [bDist_same_inr]
        simp only [bRetract, hd.1]
        exact @dist_nonneg _ (D.metric m₁).toPseudoMetricSpace _ _
      · have h1 := bHeight_nonneg D (Sum.inr ⟨m₁, u₁⟩)
        have h2 := bHeight_nonneg D (Sum.inr ⟨m₂, u₂⟩)
        simp only [bDist, hm, dite_false, bRetract]
        simp only [bHeight] at h1 h2
        linarith

private lemma bDist_symm {Z : Type} (D : NullFiberData Z) {d : Z → Z → ℝ} (hd : IsMetric d)
    (w₁ w₂ : Bouquet D) : bDist D d w₁ w₂ = bDist D d w₂ w₁ := by
  cases w₁ with
  | inl z₁ =>
    cases w₂ with
    | inl z₂ => simp [bDist, bHeight, bRetract, hd.2.2.1 z₁ z₂]
    | inr p₂ => simp [bDist, bHeight, bRetract, hd.2.2.1 z₁]; ring
  | inr p₁ =>
    cases w₂ with
    | inl z₂ => simp [bDist, bHeight, bRetract, hd.2.2.1 _ z₂]; ring
    | inr p₂ =>
      rcases p₁ with ⟨m₁, u₁⟩
      rcases p₂ with ⟨m₂, u₂⟩
      by_cases hm : m₁ = m₂
      · subst hm; simp [bDist, (D.metric m₁).dist_comm]
      · have hm' : m₂ ≠ m₁ := Ne.symm hm
        simp [bDist, hm, hm', hd.2.2.1 (D.attach m₁) (D.attach m₂)]
        ring

private lemma bDist_isMetric {Z : Type} (D : NullFiberData Z) {d : Z → Z → ℝ} (hd : IsMetric d) :
    IsMetric (bDist D d) := by
  refine ⟨?_, ?_, bDist_symm D hd, ?_⟩
  · intro w
    cases w with
    | inl z => simp [bDist, bHeight, bRetract, hd.1 z]
    | inr p => rcases p with ⟨m, u⟩; simp [bDist]
  · intro w₁ w₂ h0
    cases w₁ with
    | inl z₁ =>
      cases w₂ with
      | inl z₂ =>
        simp only [bDist, bHeight, bRetract, zero_add, add_zero] at h0
        exact congrArg Sum.inl (hd.2.1 z₁ z₂ h0)
      | inr p₂ =>
        rcases p₂ with ⟨m₂, u₂⟩
        have hp := bHeight_pos D m₂ u₂
        have hdn := isMetric_nonneg hd z₁ (D.attach m₂)
        simp only [bDist, bHeight, bRetract] at h0 hp
        linarith
    | inr p₁ =>
      rcases p₁ with ⟨m₁, u₁⟩
      cases w₂ with
      | inl z₂ =>
        have hp := bHeight_pos D m₁ u₁
        have hdn := isMetric_nonneg hd (D.attach m₁) z₂
        simp only [bDist, bHeight, bRetract] at h0 hp
        linarith
      | inr p₂ =>
        rcases p₂ with ⟨m₂, u₂⟩
        by_cases hm : m₁ = m₂
        · subst hm
          rw [bDist_same_inr] at h0
          have hu : u₁ = u₂ := Subtype.ext ((D.metric m₁).eq_of_dist_eq_zero h0)
          rw [hu]
        · have hp₁ := bHeight_pos D m₁ u₁
          have hp₂ := bHeight_pos D m₂ u₂
          have hdn := isMetric_nonneg hd (D.attach m₁) (D.attach m₂)
          simp only [bDist, hm, dite_false] at h0
          simp only [bHeight] at hp₁ hp₂
          linarith
  · intro w₁ w₂ w₃
    -- Check whether `w₁, w₃` are in the same fiber `m`.
    by_cases h13 : ∃ (m : ℕ) (u₁ u₃ : {u : D.Fiber m // u ≠ D.base m}),
          w₁ = Sum.inr ⟨m, u₁⟩ ∧ w₃ = Sum.inr ⟨m, u₃⟩
    · rcases h13 with ⟨m, u₁, u₃, rfl, rfl⟩
      by_cases h2 : ∃ u₂, w₂ = Sum.inr ⟨m, u₂⟩
      · rcases h2 with ⟨u₂, rfl⟩
        simp only [bDist_same_inr]
        exact (D.metric m).dist_triangle u₁.1 u₂.1 u₃.1
      · have hc12 : bDist D d (Sum.inr ⟨m, u₁⟩) w₂ =
            bHeight D (Sum.inr ⟨m, u₁⟩) +
              d (bRetract D (Sum.inr ⟨m, u₁⟩)) (bRetract D w₂) + bHeight D w₂ :=
          bDist_cross D d _ _ fun m' a b h1 h2' => by
            cases h1; exact h2 ⟨b, h2'⟩
        have hc23 : bDist D d w₂ (Sum.inr ⟨m, u₃⟩) =
            bHeight D w₂ +
              d (bRetract D w₂) (bRetract D (Sum.inr ⟨m, u₃⟩)) +
              bHeight D (Sum.inr ⟨m, u₃⟩) :=
          bDist_cross D d _ _ fun m' a b h2' h3 => by
            cases h3; exact h2 ⟨a, h2'⟩
        have hle := bDist_same_le_cross D hd m u₁ u₃
        have hdn1 := isMetric_nonneg hd (D.attach m) (bRetract D w₂)
        have hdn2 := isMetric_nonneg hd (bRetract D w₂) (D.attach m)
        have hhn := bHeight_nonneg D w₂
        have h00 : d (bRetract D (Sum.inr ⟨m, u₁⟩)) (bRetract D (Sum.inr ⟨m, u₃⟩)) = 0 :=
          hd.1 (D.attach m)
        have hdn1' : 0 ≤ d (bRetract D (Sum.inr ⟨m, u₁⟩)) (bRetract D w₂) := hdn1
        have hdn2' : 0 ≤ d (bRetract D w₂) (bRetract D (Sum.inr ⟨m, u₃⟩)) := hdn2
        linarith
    · have hc13 : bDist D d w₁ w₃ =
          bHeight D w₁ + d (bRetract D w₁) (bRetract D w₃) + bHeight D w₃ :=
        bDist_cross D d w₁ w₃ fun m u₁ u₃ h1 h3 => h13 ⟨m, u₁, u₃, h1, h3⟩
      by_cases h12 : ∃ (m : ℕ) (u₁ u₂ : {u : D.Fiber m // u ≠ D.base m}),
          w₁ = Sum.inr ⟨m, u₁⟩ ∧ w₂ = Sum.inr ⟨m, u₂⟩
      · rcases h12 with ⟨m, u₁, u₂, rfl, rfl⟩
        have hc23 : bDist D d (Sum.inr ⟨m, u₂⟩) w₃ =
            bHeight D (Sum.inr ⟨m, u₂⟩) + d (D.attach m) (bRetract D w₃) + bHeight D w₃ :=
          bDist_cross D d _ _ fun m' a b h2' h3 => by
            cases h2'; exact h13 ⟨m, u₁, b, rfl, h3⟩
        rw [hc13, bDist_same_inr, hc23]
        simp only [bHeight, bRetract]
        have htr := (D.metric m).dist_triangle (D.base m) u₂.1 u₁.1
        have hcm := (D.metric m).dist_comm u₂.1 u₁.1
        linarith
      · by_cases h23 : ∃ (m : ℕ) (u₂ u₃ : {u : D.Fiber m // u ≠ D.base m}),
          w₂ = Sum.inr ⟨m, u₂⟩ ∧ w₃ = Sum.inr ⟨m, u₃⟩
        · rcases h23 with ⟨m, u₂, u₃, rfl, rfl⟩
          have hc12 : bDist D d w₁ (Sum.inr ⟨m, u₂⟩) =
              bHeight D w₁ + d (bRetract D w₁) (D.attach m) + bHeight D (Sum.inr ⟨m, u₂⟩) :=
            bDist_cross D d _ _ fun m' a b h1 h2' => by
              cases h2'; exact h13 ⟨m, a, u₃, h1, rfl⟩
          rw [hc13, hc12, bDist_same_inr]
          simp only [bHeight, bRetract]
          have htr := (D.metric m).dist_triangle (D.base m) u₂.1 u₃.1
          linarith
        · have hc12 := bDist_cross D d w₁ w₂ fun m a b h1 h2' => h12 ⟨m, a, b, h1, h2'⟩
          have hc23 := bDist_cross D d w₂ w₃ fun m a b h2' h3 => h23 ⟨m, a, b, h2', h3⟩
          have htr := hd.2.2.2 (bRetract D w₁) (bRetract D w₂) (bRetract D w₃)
          have hhn := bHeight_nonneg D w₂
          linarith

private noncomputable instance bouquetMetricSpace {Z : Type} [MetricSpace Z]
    (D : NullFiberData Z) : MetricSpace (Bouquet D) where
  dist := bDist D dist
  dist_self := (bDist_isMetric D (isMetric_dist Z)).1
  dist_comm := (bDist_isMetric D (isMetric_dist Z)).2.2.1
  dist_triangle := (bDist_isMetric D (isMetric_dist Z)).2.2.2
  eq_of_dist_eq_zero := (bDist_isMetric D (isMetric_dist Z)).2.1 _ _

/-- For any compatible metric `d` on `Z`, the tree-sum metric `bDist D d` induces the canonical
  metric topology on `Bouquet D`. -/
private lemma bDist_inducesTopology {Z : Type} [MetricSpace Z] (D : NullFiberData Z)
    {d : Z → Z → ℝ} (hd : IsMetric d) (ht : InducesTopology d) :
    InducesTopology (bDist D d) := by
  have h1 : ∀ w : Bouquet D, ∀ ε > 0, ∃ δ > 0,
      {w' | bDist D d w w' < δ} ⊆ {w' | bDist D dist w w' < ε} := by
    intro w ε hε
    cases w with
    | inl z =>
      have hopen : IsOpen {z' : Z | dist z z' < ε / 2} :=
        dBall_isOpen (isMetric_dist Z) (inducesTopology_dist Z) z (ε / 2)
      rcases (ht _).mp hopen z (by simp [half_pos hε]) with ⟨δ₁, hδ₁, hsub⟩
      refine ⟨min δ₁ (ε / 2), lt_min hδ₁ (half_pos hε), fun w' hw' => ?_⟩
      have hret : d z (bRetract D w') < δ₁ :=
        (bRetract_nonexpansive D hd (Sum.inl z) w').trans_lt (hw'.trans_le (min_le_left _ _))
      have hdistZ : dist z (bRetract D w') < ε / 2 := hsub hret
      have hht : bHeight D w' < ε / 2 := by
        have hdn := isMetric_nonneg hd z (bRetract D w')
        have hlt : 0 + d z (bRetract D w') + bHeight D w' < ε / 2 :=
          (show bDist D d (Sum.inl z) w' < min δ₁ (ε / 2) from hw').trans_le (min_le_right _ _)
        linarith
      change 0 + dist z (bRetract D w') + bHeight D w' < ε
      linarith
    | inr p =>
      rcases p with ⟨m, u⟩
      have hhp : 0 < bHeight D (Sum.inr ⟨m, u⟩) := bHeight_pos D m u
      refine ⟨min ε (bHeight D (Sum.inr ⟨m, u⟩)), lt_min hε hhp, fun w' hw' => ?_⟩
      cases w' with
      | inl z' =>
        have hdn := isMetric_nonneg hd (D.attach m) z'
        have hlt := lt_of_lt_of_le (show bDist D _ _ _ < min _ _ from hw')
          (min_le_right _ _)
        simp only [bDist, bHeight, bRetract] at hlt hhp
        linarith
      | inr p' =>
        rcases p' with ⟨m', u'⟩
        by_cases hm : m = m'
        · subst hm
          have hw0 := lt_of_lt_of_le (show bDist D d (Sum.inr ⟨m, u⟩) (Sum.inr ⟨m, u'⟩) < _
            from hw') (min_le_left _ _)
          rw [bDist_same_inr] at hw0
          change bDist D dist _ _ < ε; rwa [bDist_same_inr]
        · have hdn := isMetric_nonneg hd (D.attach m) (D.attach m')
          have hhn := bHeight_pos D m' u'
          have hlt := lt_of_lt_of_le (show bDist D _ _ _ < min _ _ from hw')
            (min_le_right _ _)
          simp only [bDist, hm, dite_false] at hlt
          simp only [bHeight] at hlt hhp hhn
          linarith
  have h2 : ∀ w : Bouquet D, ∀ ε > 0, ∃ δ > 0,
      {w' | bDist D dist w w' < δ} ⊆ {w' | bDist D d w w' < ε} := by
    intro w ε hε
    cases w with
    | inl z =>
      have hopen : IsOpen {z' : Z | d z z' < ε / 2} := dBall_isOpen hd ht z (ε / 2)
      rcases ((inducesTopology_dist Z) _).mp hopen z (by simpa [hd.1 z] using half_pos hε)
        with ⟨δ₁, hδ₁, hsub⟩
      refine ⟨min δ₁ (ε / 2), lt_min hδ₁ (half_pos hε), fun w' hw' => ?_⟩
      have hret : dist z (bRetract D w') < δ₁ :=
        (bRetract_nonexpansive D (isMetric_dist Z) (Sum.inl z) w').trans_lt
          (hw'.trans_le (min_le_left _ _))
      have hdZ : d z (bRetract D w') < ε / 2 := hsub hret
      have hht : bHeight D w' < ε / 2 := by
        have hdn : 0 ≤ dist z (bRetract D w') := dist_nonneg
        have hlt : 0 + dist z (bRetract D w') + bHeight D w' < ε / 2 :=
          (show bDist D dist (Sum.inl z) w' < min δ₁ (ε / 2) from hw').trans_le (min_le_right _ _)
        linarith
      change 0 + d z (bRetract D w') + bHeight D w' < ε
      linarith
    | inr p =>
      rcases p with ⟨m, u⟩
      have hhp : 0 < bHeight D (Sum.inr ⟨m, u⟩) := bHeight_pos D m u
      refine ⟨min ε (bHeight D (Sum.inr ⟨m, u⟩)), lt_min hε hhp, fun w' hw' => ?_⟩
      cases w' with
      | inl z' =>
        have hdn : 0 ≤ dist (D.attach m) z' := dist_nonneg
        have hlt := lt_of_lt_of_le (show bDist D _ _ _ < min _ _ from hw')
          (min_le_right _ _)
        simp only [bDist, bHeight, bRetract] at hlt hhp
        linarith
      | inr p' =>
        rcases p' with ⟨m', u'⟩
        by_cases hm : m = m'
        · subst hm
          have hw0 := lt_of_lt_of_le (show bDist D dist (Sum.inr ⟨m, u⟩) (Sum.inr ⟨m, u'⟩) < _
            from hw') (min_le_left _ _)
          rw [bDist_same_inr] at hw0
          change bDist D d _ _ < ε; rwa [bDist_same_inr]
        · have hdn : 0 ≤ dist (D.attach m) (D.attach m') := dist_nonneg
          have hhn := bHeight_pos D m' u'
          have hlt := lt_of_lt_of_le (show bDist D _ _ _ < min _ _ from hw')
            (min_le_right _ _)
          simp only [bDist, hm, dite_false] at hlt
          simp only [bHeight] at hlt hhp hhn
          linarith
  intro s
  rw [inducesTopology_dist (Bouquet D) s]
  refine ⟨fun hs w hw => ?_, fun hs w hw => ?_⟩
  · rcases hs w hw with ⟨ε, hε, hsub⟩
    rcases h1 w ε hε with ⟨δ, hδ, hδsub⟩
    exact ⟨δ, hδ, hδsub.trans hsub⟩
  · rcases hs w hw with ⟨ε, hε, hsub⟩
    rcases h2 w ε hε with ⟨δ, hδ, hδsub⟩
    exact ⟨δ, hδ, hδsub.trans hsub⟩

private lemma bInl_continuous {Z : Type} [MetricSpace Z] (D : NullFiberData Z) :
    Continuous (bInl D) :=
  Metric.continuous_iff.mpr fun z ε hε =>
    ⟨ε, hε, fun z' hz' => by simpa [dist, bDist_bInl] using hz'⟩

private lemma bInl_injective {Z : Type} (D : NullFiberData Z) :
    Function.Injective (bInl D) :=
  Sum.inl_injective

private lemma bFiber_continuous {Z : Type} [MetricSpace Z] (D : NullFiberData Z) (m : ℕ) :
    @Continuous (D.Fiber m) (Bouquet D) (D.metric m).toUniformSpace.toTopologicalSpace _
      (bFiber D m) :=
  @Metric.continuous_iff _ _ (D.metric m).toPseudoMetricSpace _ _ |>.mpr fun u ε hε =>
    ⟨ε, hε, fun u' hu' => by
      change bDist D dist (bFiber D m u') (bFiber D m u) < ε
      rwa [bDist_bFiber D (isMetric_dist Z)]⟩

private lemma bRetract_continuous {Z : Type} [MetricSpace Z] (D : NullFiberData Z) :
    Continuous (bRetract D) :=
  Metric.continuous_iff.mpr fun w ε hε =>
    ⟨ε, hε, fun w' hw' =>
      (bRetract_nonexpansive D (isMetric_dist Z) w' w).trans_lt hw'⟩

private lemma bHeight_continuous {Z : Type} [MetricSpace Z] (D : NullFiberData Z) :
    Continuous (bHeight D) := by
  refine Metric.continuous_iff.mpr fun w ε hε => ⟨ε, hε, fun w' hw' => ?_⟩
  rw [Real.dist_eq, abs_lt]
  cases w' with
  | inl z' =>
    have h1 := bHeight_nonneg D w
    have h2 : 0 ≤ dist z' (bRetract D w) := dist_nonneg
    have hlt : 0 + dist z' (bRetract D w) + bHeight D w < ε := hw'
    change -ε < 0 - bHeight D w ∧ 0 - bHeight D w < ε
    exact ⟨by linarith, by linarith⟩
  | inr p' =>
    rcases p' with ⟨m', u'⟩
    cases w with
    | inl z =>
      have h1 := bHeight_nonneg D (Sum.inr ⟨m', u'⟩)
      have h2 : 0 ≤ dist (D.attach m') z := dist_nonneg
      change bDist D dist (Sum.inr ⟨m', u'⟩) (Sum.inl z) < ε at hw'
      simp only [bDist, bHeight, bRetract] at hw' h1 ⊢
      exact ⟨by linarith, by linarith⟩
    | inr p =>
      rcases p with ⟨m, u⟩
      by_cases hm : m' = m
      · subst hm
        change bDist D dist (Sum.inr ⟨m', u'⟩) (Sum.inr ⟨m', u⟩) < ε at hw'
        rw [bDist_same_inr] at hw'
        simp only [bHeight]
        have h1 := (D.metric m').dist_triangle (D.base m') u.1 u'.1
        have h2 := (D.metric m').dist_triangle (D.base m') u'.1 u.1
        have hc := (D.metric m').dist_comm u.1 u'.1
        exact ⟨by linarith, by linarith⟩
      · have h1 := bHeight_nonneg D (Sum.inr ⟨m', u'⟩)
        have h2 := bHeight_nonneg D (Sum.inr ⟨m, u⟩)
        have h3 : 0 ≤ dist (D.attach m') (D.attach m) := dist_nonneg
        change bDist D dist (Sum.inr ⟨m', u'⟩) (Sum.inr ⟨m, u⟩) < ε at hw'
        simp only [bDist, hm, dite_false] at hw'
        simp only [bHeight] at hw' h1 h2 ⊢
        exact ⟨by linarith, by linarith⟩

private instance bouquetCompactSpace {Z : Type} [MetricSpace Z] [CompactSpace Z]
    (D : NullFiberData Z) : CompactSpace (Bouquet D) := by
  classical
  rw [← isCompact_univ_iff, isCompact_iff_finite_subcover]
  intro ι U hU hcov
  have hZ : ∀ z : Z, ∃ (i : ι) (ε : ℝ), 0 < ε ∧
      Metric.ball (bInl D z) (2 * ε) ⊆ U i := by
    intro z
    rcases Set.mem_iUnion.mp (hcov (Set.mem_univ (bInl D z))) with ⟨i, hi⟩
    rcases Metric.isOpen_iff.mp (hU i) (bInl D z) hi with ⟨r, hr, hsub⟩
    exact ⟨i, r / 2, half_pos hr, by simpa [mul_div_cancel₀ r (two_ne_zero' ℝ)] using hsub⟩
  let iz : Z → ι := fun z => (hZ z).choose
  let εz : Z → ℝ := fun z => (hZ z).choose_spec.choose
  have hεz : ∀ z, 0 < εz z := fun z => (hZ z).choose_spec.choose_spec.1
  have hsubz : ∀ z, Metric.ball (bInl D z) (2 * εz z) ⊆ U (iz z) :=
    fun z => (hZ z).choose_spec.choose_spec.2
  rcases isCompact_univ.elim_finite_subcover (fun z : Z => Metric.ball z (εz z))
    (fun z => Metric.isOpen_ball)
    (fun z _ => Set.mem_iUnion.mpr ⟨z, Metric.mem_ball_self (hεz z)⟩) with ⟨F, hFcov⟩
  by_cases hFne : F.Nonempty
  · let η : ℝ := F.inf' hFne εz
    have hη : 0 < η := (Finset.lt_inf'_iff hFne).mpr fun z _ => hεz z
    rcases D.null_diam η hη with ⟨M, hM⟩
    have hFm : ∀ m : ℕ, ∃ Gm : Finset ι,
        Set.range (bFiber D m) ⊆ ⋃ i ∈ Gm, U i := by
      intro m
      have hcpt : IsCompact (Set.range (bFiber D m)) :=
        @isCompact_range _ _ (D.metric m).toUniformSpace.toTopologicalSpace _
          (D.compact m) _ (bFiber_continuous D m)
      exact hcpt.elim_finite_subcover U hU fun w _ => hcov (Set.mem_univ w)
    refine ⟨F.image iz ∪ (Finset.range M).biUnion (fun m => (hFm m).choose), fun w _ => ?_⟩
    cases w with
    | inl z =>
      rcases Set.mem_iUnion₂.mp (hFcov (Set.mem_univ z)) with ⟨z₀, hz₀, hzz₀⟩
      refine Set.mem_iUnion₂.mpr ⟨iz z₀,
        Finset.mem_union_left _ (Finset.mem_image_of_mem iz hz₀), hsubz z₀ ?_⟩
      change bDist D dist (bInl D z) (bInl D z₀) < 2 * εz z₀
      rw [bDist_bInl]
      have h1 : dist z z₀ < εz z₀ := hzz₀
      linarith [hεz z₀]
    | inr p =>
      rcases p with ⟨m, u⟩
      by_cases hm : m < M
      · have hmem : Sum.inr ⟨m, u⟩ ∈ Set.range (bFiber D m) :=
          ⟨u.1, bFiber_ne D m u.2⟩
        rcases Set.mem_iUnion₂.mp ((hFm m).choose_spec hmem) with ⟨i, hi, hwi⟩
        exact Set.mem_iUnion₂.mpr ⟨i, Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨m, Finset.mem_range.mpr hm, hi⟩), hwi⟩
      · rcases Set.mem_iUnion₂.mp (hFcov (Set.mem_univ (D.attach m))) with ⟨z₀, hz₀, hbz₀⟩
        refine Set.mem_iUnion₂.mpr ⟨iz z₀,
          Finset.mem_union_left _ (Finset.mem_image_of_mem iz hz₀), hsubz z₀ ?_⟩
        change (D.metric m).dist (D.base m) u.1 + dist (D.attach m) z₀ + 0 < 2 * εz z₀
        have huη : (D.metric m).dist (D.base m) u.1 < η :=
          hM m (Nat.le_of_not_lt hm) (D.base m) u.1
        have hηle : η ≤ εz z₀ := Finset.inf'_le εz hz₀
        have hbz : dist (D.attach m) z₀ < εz z₀ := hbz₀
        linarith
  · -- Then `Z` is empty, hence `Bouquet D` is also empty.
    refine ⟨∅, fun w _ => ?_⟩
    have hz : Z := bRetract D w
    rcases Set.mem_iUnion₂.mp (hFcov (Set.mem_univ hz)) with ⟨z₀, hz₀, _⟩
    exact False.elim (hFne ⟨z₀, hz₀⟩)

private lemma bouquet_sub_connected {Z : Type} [MetricSpace Z] (D : NullFiberData Z)
    {U : Set Z} (hU : IsConnected U) (r : ℝ) (hr : 0 < r) :
    IsConnected {w : Bouquet D | bRetract D w ∈ U ∧ bHeight D w < r} := by
  let S : Set (Bouquet D) := {w | bRetract D w ∈ U ∧ bHeight D w < r}
  let baseS : Set (Bouquet D) := bInl D '' U
  have hbase_conn : IsConnected baseS := hU.image _ (bInl_continuous D).continuousOn
  have hbase_sub : baseS ⊆ S := by
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨hz, hr⟩
  refine ⟨hbase_conn.1.mono hbase_sub, ?_⟩
  refine isPreconnected_of_forall_pair fun w₁ hw₁ w₂ hw₂ => ?_
  have hjoin : ∀ w ∈ S, ∃ C : Set (Bouquet D), C ⊆ S ∧ baseS ⊆ C ∧ w ∈ C ∧ IsPreconnected C := by
    intro w hw
    cases w with
    | inl z =>
      exact ⟨baseS, hbase_sub, Set.Subset.rfl, ⟨z, hw.1, rfl⟩, hbase_conn.isPreconnected⟩
    | inr p =>
      rcases p with ⟨m, u⟩
      let FmS : Set (Bouquet D) :=
        bFiber D m '' {v : D.Fiber m | (D.metric m).dist (D.base m) v < r}
      have hFm_conn : IsPreconnected FmS :=
        @IsPreconnected.image (D.Fiber m) (Bouquet D)
          (D.metric m).toUniformSpace.toTopologicalSpace inferInstance _
          (@IsConnected.isPreconnected (D.Fiber m)
            (D.metric m).toUniformSpace.toTopologicalSpace _ (D.rootBall_conn m r hr))
          (bFiber D m)
          (@Continuous.continuousOn (D.Fiber m) (Bouquet D)
            (D.metric m).toUniformSpace.toTopologicalSpace inferInstance
            (bFiber D m) _ (bFiber_continuous D m))
      have hFm_sub : FmS ⊆ S := by
        rintro _ ⟨v, hv, rfl⟩
        by_cases hvb : v = D.base m
        · subst hvb; rw [bFiber_base]; exact ⟨hw.1, hr⟩
        · rw [bFiber_ne D m hvb]; exact ⟨hw.1, hv⟩
      have hmeet : (baseS ∩ FmS).Nonempty :=
        ⟨bInl D (D.attach m), ⟨D.attach m, hw.1, rfl⟩,
          ⟨D.base m, by simpa [(D.metric m).dist_self] using hr, bFiber_base D m⟩⟩
      exact ⟨baseS ∪ FmS, Set.union_subset hbase_sub hFm_sub, Set.subset_union_left,
        Or.inr ⟨u.1, hw.2, bFiber_ne D m u.2⟩,
        hbase_conn.isPreconnected.union' hmeet hFm_conn⟩
  rcases hjoin w₁ hw₁ with ⟨C₁, hC₁S, hb₁, hw₁C, hC₁p⟩
  rcases hjoin w₂ hw₂ with ⟨C₂, hC₂S, hb₂, hw₂C, hC₂p⟩
  rcases hbase_conn.1 with ⟨w₀, hw₀⟩
  exact ⟨C₁ ∪ C₂, Set.union_subset hC₁S hC₂S, Or.inl hw₁C, Or.inr hw₂C,
    hC₁p.union' ⟨w₀, hb₁ hw₀, hb₂ hw₀⟩ hC₂p⟩

private instance bouquetConnectedSpace {Z : Type} [MetricSpace Z] [ConnectedSpace Z]
    (D : NullFiberData Z) : ConnectedSpace (Bouquet D) := by
  rw [connectedSpace_iff_univ]
  have hslice : ∀ n : ℕ, IsConnected {w : Bouquet D | bRetract D w ∈ (Set.univ : Set Z) ∧
      bHeight D w < (n + 1 : ℝ)} :=
    fun n => bouquet_sub_connected D isConnected_univ (n + 1 : ℝ) (by positivity)
  have huniv : (Set.univ : Set (Bouquet D)) =
      ⋃ n : ℕ, {w : Bouquet D | bRetract D w ∈ (Set.univ : Set Z) ∧
        bHeight D w < (n + 1 : ℝ)} := by
    ext w
    refine ⟨fun _ => ?_, fun _ => Set.mem_univ w⟩
    obtain ⟨n, hn⟩ := exists_nat_gt (bHeight D w)
    exact Set.mem_iUnion.mpr ⟨n, Set.mem_univ _, hn.trans (by linarith)⟩
  rw [huniv]
  rcases (hslice 0).1 with ⟨w₀, hw₀⟩
  refine ⟨⟨w₀, Set.mem_iUnion.mpr ⟨0, hw₀⟩⟩, isPreconnected_of_forall_pair fun a ha b hb => ?_⟩
  rcases Set.mem_iUnion.mp ha with ⟨i, hi⟩
  rcases Set.mem_iUnion.mp hb with ⟨j, hj⟩
  let k : ℕ := max i j
  have hik : (i : ℝ) ≤ (k : ℝ) := by exact_mod_cast le_max_left i j
  have hjk : (j : ℝ) ≤ (k : ℝ) := by exact_mod_cast le_max_right i j
  exact ⟨_, fun w hw => Set.mem_iUnion.mpr ⟨k, hw⟩,
  ⟨Set.mem_univ _, hi.2.trans_le (by linarith)⟩,
  ⟨Set.mem_univ _, hj.2.trans_le (by linarith)⟩,
  (hslice k).isPreconnected⟩

private instance bouquetLocallyConnectedSpace {Z : Type} [MetricSpace Z]
    [LocallyConnectedSpace Z] (D : NullFiberData Z) : LocallyConnectedSpace (Bouquet D) := by
  refine ⟨fun w => Filter.hasBasis_iff.mpr fun S => ⟨fun hS => ?_,
    fun ⟨V, ⟨hVo, hwV, _⟩, hVS⟩ => Filter.mem_of_superset (hVo.mem_nhds hwV) hVS⟩⟩
  rcases Metric.mem_nhds_iff.mp hS with ⟨ε, hε, hball⟩
  cases w with
    | inl z =>
    have hballZ : Metric.ball z (ε / 2) ∈ nhds z := Metric.ball_mem_nhds z (half_pos hε)
    rcases (LocallyConnectedSpace.open_connected_basis z).mem_iff.mp hballZ
      with ⟨U, ⟨hUo, hzU, hUc⟩, hUsub⟩
    let V : Set (Bouquet D) := {w' | bRetract D w' ∈ U ∧ bHeight D w' < ε / 2}
    have hVo : IsOpen V :=
      (hUo.preimage (bRetract_continuous D)).inter (isOpen_Iio.preimage (bHeight_continuous D))
    have hwV : (Sum.inl z : Bouquet D) ∈ V := ⟨hzU, half_pos hε⟩
    have hVc : IsConnected V := bouquet_sub_connected D hUc (ε / 2) (half_pos hε)
    have hVS : V ⊆ S := fun w' ⟨hw'U, hw'h⟩ => hball (by
      have hz' : dist z (bRetract D w') < ε / 2 := by
        simpa [Metric.mem_ball, dist_comm] using hUsub hw'U
      change dist w' (bInl D z) < ε
      rw [dist_comm]
      change 0 + dist z (bRetract D w') + bHeight D w' < ε
      linarith)
    exact ⟨V, ⟨hVo, hwV, hVc⟩, hVS⟩
    | inr p =>
    rcases p with ⟨m, u⟩
    let r : ℝ := min ε ((D.metric m).dist (D.base m) u.1)
    have hr : 0 < r := lt_min hε (fdist_pos D m u.2.symm)
    let ballF : Set (D.Fiber m) := {v : D.Fiber m | (D.metric m).dist u.1 v < r}
    have hballF : ballF ∈ @nhds (D.Fiber m) (D.metric m).toUniformSpace.toTopologicalSpace u.1 := by
      have h1 := @Metric.ball_mem_nhds (D.Fiber m) (D.metric m).toPseudoMetricSpace u.1 r hr
      have heq : @Metric.ball (D.Fiber m) (D.metric m).toPseudoMetricSpace u.1 r = ballF := by
        ext v
        exact ⟨fun (h : (D.metric m).dist v u.1 < r) => by
            change (D.metric m).dist u.1 v < r; rwa [(D.metric m).dist_comm],
          fun (h : (D.metric m).dist u.1 v < r) => by
            change (D.metric m).dist v u.1 < r; rwa [(D.metric m).dist_comm]⟩
      rwa [heq] at h1
    rcases (@LocallyConnectedSpace.open_connected_basis (D.Fiber m)
        (D.metric m).toUniformSpace.toTopologicalSpace (D.locConn m) u.1).mem_iff.mp hballF
      with ⟨W, ⟨hWo, huW, hWc⟩, hWsub⟩
    have hW_ne : ∀ v ∈ W, v ≠ D.base m := by
      intro v hv hvb
      subst hvb
      have hlt : (D.metric m).dist u.1 (D.base m) < r := hWsub hv
      have hle : r ≤ (D.metric m).dist (D.base m) u.1 := min_le_right _ _
      have hcm := (D.metric m).dist_comm u.1 (D.base m)
      linarith
    let V : Set (Bouquet D) := bFiber D m '' W
    have hVo : IsOpen V := by
      rw [Metric.isOpen_iff]
      rintro _ ⟨v, hvW, rfl⟩
      have hvne : v ≠ D.base m := hW_ne v hvW
      rcases (@Metric.isOpen_iff (D.Fiber m) (D.metric m).toPseudoMetricSpace (s := W)).mp hWo v hvW
        with ⟨δ, hδ, hδW⟩
      have hvb : 0 < (D.metric m).dist (D.base m) v := fdist_pos D m hvne.symm
      refine ⟨min δ ((D.metric m).dist (D.base m) v), lt_min hδ hvb, fun w' hw' => ?_⟩
      have hw_eq : bFiber D m v = Sum.inr ⟨m, ⟨v, hvne⟩⟩ := bFiber_ne D m hvne
      have hw'' : bDist D dist (Sum.inr ⟨m, ⟨v, hvne⟩⟩) w' <
          min δ ((D.metric m).dist (D.base m) v) := by
        have h1 : bDist D dist w' (bFiber D m v) <
            min δ ((D.metric m).dist (D.base m) v) := hw'
        have hcm := bDist_symm D (isMetric_dist Z) w' (bFiber D m v)
        rw [hcm, hw_eq] at h1; exact h1
      clear hw'; rename' hw'' => hw'
      cases w' with
      | inl z' =>
        have hdn : 0 ≤ dist (D.attach m) z' := dist_nonneg
        have hlt := lt_of_lt_of_le (show bDist D _ _ _ < min _ _ from hw')
          (min_le_right _ _)
        change (D.metric m).dist (D.base m) v + dist (D.attach m) z' + 0 < _ at hlt
        linarith
      | inr p' =>
        rcases p' with ⟨m', v'⟩
        by_cases hm : m = m'
        · subst hm
          have hlt : (D.metric m).dist v v'.1 < δ := by
            have := hw'.trans_le (min_le_left _ _)
            simpa [dist, bDist_same_inr] using this
          have hv'W : v'.1 ∈ W := hδW (by
            have hcm := (D.metric m).dist_comm v v'.1
            change (D.metric m).dist v'.1 v < δ
            linarith)
          exact ⟨v'.1, hv'W, bFiber_ne D m v'.2⟩
        · have hdn : 0 ≤ dist (D.attach m) (D.attach m') := dist_nonneg
          have hhn : 0 < (D.metric m').dist (D.base m') v'.1 :=
            fdist_pos D m' v'.2.symm
          have hlt := lt_of_lt_of_le (show bDist D _ _ _ < min _ _ from hw')
            (min_le_right _ _)
          change bDist D dist (Sum.inr ⟨m, ⟨v, hvne⟩⟩) (Sum.inr ⟨m', v'⟩) < _ at hlt
          simp only [bDist, hm, dite_false] at hlt
          linarith
    have hwV : (Sum.inr ⟨m, u⟩ : Bouquet D) ∈ V := ⟨u.1, huW, bFiber_ne D m u.2⟩
    have hVc : IsConnected V :=
      @IsConnected.image (D.Fiber m) (Bouquet D)
        (D.metric m).toUniformSpace.toTopologicalSpace inferInstance W
        hWc (bFiber D m) (@Continuous.continuousOn (D.Fiber m) (Bouquet D)
          (D.metric m).toUniformSpace.toTopologicalSpace inferInstance
          (bFiber D m) W (bFiber_continuous D m))
    have hVS : V ⊆ S := by
      rintro _ ⟨v, hvW, rfl⟩
      apply hball
      change dist (bFiber D m v) (Sum.inr ⟨m, u⟩) < ε
      have hlt : (D.metric m).dist u.1 v < ε := (hWsub hvW).trans_le (min_le_left _ _)
      have heq : Sum.inr ⟨m, u⟩ = bFiber D m u.1 := (bFiber_ne D m u.2).symm
      rw [heq]
      change bDist D dist (bFiber D m v) (bFiber D m u.1) < ε
      rw [bDist_bFiber D (isMetric_dist Z), (D.metric m).dist_comm]
      exact hlt
    exact ⟨V, ⟨hVo, hwV, hVc⟩, hVS⟩

/-- Continuity criterion for maps out of a null bouquet `Bouquet D` into a metric space. -/
private lemma bouquet_continuous {Z E : Type} [MetricSpace Z] [MetricSpace E]
    (D : NullFiberData Z) (g : Bouquet D → E)
    (hZ : Continuous (g ∘ bInl D))
    (hF : ∀ m : ℕ, @Continuous (D.Fiber m) E (D.metric m).toUniformSpace.toTopologicalSpace _
      (g ∘ bFiber D m))
    (hnull : ∀ ε : ℝ, 0 < ε → ∃ M : ℕ, ∀ m ≥ M, ∀ u : D.Fiber m,
      dist (g (bFiber D m u)) (g (bInl D (D.attach m))) < ε) :
    Continuous g := by
  refine Metric.continuous_iff.mpr fun w ε hε => ?_
  cases w with
  | inl z =>
    rcases Metric.continuous_iff.mp hZ z (ε / 2) (half_pos hε) with ⟨δZ, hδZ, hδZg⟩
    rcases hnull (ε / 2) (half_pos hε) with ⟨M, hM⟩
    have hsmall : ∀ m : ℕ, ∃ δm : ℝ, 0 < δm ∧ ∀ u : D.Fiber m,
        (D.metric m).dist u (D.base m) < δm →
        dist (g (bFiber D m u)) (g (bInl D (D.attach m))) < ε / 2 := by
      intro m
      have hbase : (g ∘ bFiber D m) (D.base m) = g (bInl D (D.attach m)) := by
        simp [Function.comp, bFiber_base, bInl]
      rcases (@Metric.continuous_iff _ _ (D.metric m).toPseudoMetricSpace _ _).mp
          (hF m) (D.base m) (ε / 2) (half_pos hε) with ⟨δm, hδm, hgm⟩
      refine ⟨δm, hδm, fun u hu => ?_⟩
      have h1 : dist (g (bFiber D m u)) (g (bFiber D m (D.base m))) < ε / 2 := hgm u hu
      rwa [show g (bFiber D m (D.base m)) = g (bInl D (D.attach m)) from hbase] at h1
    let δ : ℝ := (Finset.range M).fold min δZ (fun m => (hsmall m).choose)
    have hδ_pos : 0 < δ := by
      have hfold : ∀ s : Finset ℕ, 0 < s.fold min δZ (fun m => (hsmall m).choose) := by
        intro s
        induction s using Finset.induction_on with
        | empty => simpa using hδZ
        | @insert a s _ ih =>
          rw [Finset.fold_insert_idem]
          exact lt_min (hsmall a).choose_spec.1 ih
      exact hfold (Finset.range M)
    have hδ_le_Z : δ ≤ δZ := by
      have hfold : ∀ s : Finset ℕ, s.fold min δZ (fun m => (hsmall m).choose) ≤ δZ := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | @insert a s _ ih =>
          rw [Finset.fold_insert_idem]
          exact (min_le_right _ _).trans ih
      exact hfold (Finset.range M)
    have hδ_le_m : ∀ m < M, δ ≤ (hsmall m).choose := by
      intro m hm
      have hmem : m ∈ Finset.range M := Finset.mem_range.mpr hm
      have hfold : ∀ s : Finset ℕ, m ∈ s →
          s.fold min δZ (fun k => (hsmall k).choose) ≤ (hsmall m).choose := by
        intro s
        induction s using Finset.induction_on with
        | empty => intro h; cases h
        | @insert a s _ ih =>
          intro hms
          rw [Finset.fold_insert_idem]
          rcases Finset.mem_insert.mp hms with rfl | hms'
          · exact min_le_left _ _
          · exact (min_le_right _ _).trans (ih hms')
      exact hfold (Finset.range M) hmem
    refine ⟨δ, hδ_pos, fun w' hw' => ?_⟩
    cases w' with
    | inl z' =>
      have hzz' : dist z' z < δZ := by
        have h0 : 0 + dist z' z + 0 < δ := hw'
        linarith
      have h1 : dist (g (bInl D z')) (g (bInl D z)) < ε / 2 := hδZg z' hzz'
      exact h1.trans (by linarith)
    | inr p' =>
      rcases p' with ⟨m, u⟩
      change (D.metric m).dist (D.base m) u.1 + dist (D.attach m) z + 0 < δ at hw'
      have h1 : 0 ≤ (D.metric m).dist (D.base m) u.1 :=
        @dist_nonneg _ (D.metric m).toPseudoMetricSpace _ _
      have h2 : 0 ≤ dist (D.attach m) z := dist_nonneg
      have hbz : dist (D.attach m) z < δZ :=
        (by linarith : dist (D.attach m) z < δ).trans_le hδ_le_Z
      have hgZ : dist (g (bInl D (D.attach m))) (g (bInl D z)) < ε / 2 :=
        hδZg (D.attach m) hbz
      have heq : Sum.inr ⟨m, u⟩ = bFiber D m u.1 := (bFiber_ne D m u.2).symm
      rw [heq]
      have hgF : dist (g (bFiber D m u.1)) (g (bInl D (D.attach m))) < ε / 2 := by
        by_cases hm : m < M
        · apply (hsmall m).choose_spec.2 u.1
          rw [(D.metric m).dist_comm]
          have hcm := (D.metric m).dist_comm u.1 (D.base m)
          exact (by linarith : (D.metric m).dist (D.base m) u.1 < δ).trans_le (hδ_le_m m hm)
        · exact hM m (Nat.le_of_not_lt hm) u.1
      exact (dist_triangle (g (bFiber D m u.1)) (g (bInl D (D.attach m)))
        (g (bInl D z))).trans_lt
        (by linarith)
  | inr p =>
    rcases p with ⟨m, u⟩
    rcases (@Metric.continuous_iff _ _ (D.metric m).toPseudoMetricSpace _ _).mp
        (hF m) u.1 ε hε with ⟨δ₁, hδ₁, hg₁⟩
    have hhp : 0 < (D.metric m).dist (D.base m) u.1 := fdist_pos D m u.2.symm
    refine ⟨min δ₁ ((D.metric m).dist (D.base m) u.1), lt_min hδ₁ hhp, fun w' hw' => ?_⟩
    cases w' with
    | inl z' =>
      have hdn : 0 ≤ dist z' (D.attach m) := dist_nonneg
      have hlt := lt_of_lt_of_le (show bDist D _ _ _ < min _ _ from hw')
        (min_le_right _ _)
      change 0 + dist z' (D.attach m) + (D.metric m).dist (D.base m) u.1 < _ at hlt
      linarith
    | inr p' =>
      rcases p' with ⟨m', u'⟩
      by_cases hm : m' = m
      · subst hm
        have hlt : (D.metric m').dist u'.1 u.1 < δ₁ := by
          simpa [dist, bDist_same_inr] using hw'.trans_le (min_le_left _ _)
        have h1 : (Sum.inr ⟨m', u'⟩ : Bouquet D) = bFiber D m' u'.1 := (bFiber_ne D m' u'.2).symm
        have h2 : (Sum.inr ⟨m', u⟩ : Bouquet D) = bFiber D m' u.1 := (bFiber_ne D m' u.2).symm
        rw [h1, h2]
        exact hg₁ u'.1 hlt
      · have hdn : 0 ≤ dist (D.attach m') (D.attach m) := dist_nonneg
        have hhn : 0 < (D.metric m').dist (D.base m') u'.1 :=
          fdist_pos D m' u'.2.symm
        have hlt := lt_of_lt_of_le (show bDist D _ _ _ < min _ _ from hw')
          (min_le_right _ _)
        change bDist D dist (Sum.inr ⟨m', u'⟩) (Sum.inr ⟨m, u⟩) < _ at hlt
        simp only [bDist, hm, dite_false] at hlt
        linarith

/-- Uniform Lebesgue slack of a finite open `d`-ball cover of a compact nonempty space `Z`. -/
private lemma exists_cover_lebesgue_slack {Z : Type} [TopologicalSpace Z] [CompactSpace Z]
    [Nonempty Z] {d : Z → Z → ℝ} (hd : IsMetric d) (ht : InducesTopology d)
    (s : Finset (Z × ℝ)) (hc : ∀ z : Z, ∃ p ∈ s, d z p.1 < p.2) :
    ∃ η : ℝ, 0 < η ∧ ∀ z : Z, ∃ p ∈ s, d z p.1 + η < p.2 := by
  have hsne : s.Nonempty := by
    rcases hc (Classical.arbitrary Z) with ⟨p, hp, _⟩
    exact ⟨p, hp⟩
  let slack : Z → ℝ := fun z => s.sup' hsne (fun p => p.2 - d z p.1)
  have hslack_cont : Continuous slack := by
    have haux : ∀ (t : Finset (Z × ℝ)) (htne : t.Nonempty),
        Continuous (fun z : Z => t.sup' htne (fun p => p.2 - d z p.1)) := by
      classical
      intro t
      induction t using Finset.induction_on with
      | empty => intro h; exact False.elim (Finset.not_nonempty_empty h)
      | @insert a t _ ih =>
        intro _
        by_cases hte : t.Nonempty
        · have heq : (fun z : Z => (insert a t).sup' (Finset.insert_nonempty a t)
              (fun p => p.2 - d z p.1)) =
              fun z : Z => max (a.2 - d z a.1) (t.sup' hte (fun p => p.2 - d z p.1)) := by
            ext z; exact Finset.sup'_insert hte _
          rw [heq]
          exact (continuous_const.sub (inducesTopology_continuous_left hd ht a.1)).max (ih hte)
        · have htempty : t = ∅ := Finset.not_nonempty_iff_eq_empty.mp hte
          subst htempty
          have heq : (fun z : Z => (insert a (∅ : Finset (Z × ℝ))).sup'
              (Finset.insert_nonempty a ∅) (fun p => p.2 - d z p.1)) =
              fun z : Z => a.2 - d z a.1 := by ext z; simp
          rw [heq]
          exact continuous_const.sub (inducesTopology_continuous_left hd ht a.1)
    exact haux s hsne
  rcases isCompact_univ.exists_isMinOn Set.univ_nonempty hslack_cont.continuousOn
    with ⟨z₀, _, hmin⟩
  have hz₀ : 0 < slack z₀ := by
    rcases hc z₀ with ⟨p, hps, hlt⟩
    exact (sub_pos.mpr hlt).trans_le (Finset.le_sup' (fun q : Z × ℝ => q.2 - d z₀ q.1) hps)
  refine ⟨slack z₀ / 2, half_pos hz₀, fun z => ?_⟩
  have hlt : slack z₀ / 2 < slack z :=
    (half_lt_self hz₀).trans_le (hmin (Set.mem_univ z))
  rcases (Finset.lt_sup'_iff hsne).mp hlt with ⟨p, hps, hp⟩
  exact ⟨p, hps, by linarith⟩

/-- Exact covering-energy preservation under a null bouquet over a base space with `L d id = ⊤`:
  `L (bDist D d) h = L d h` holds for every function `h : ℝ → ℝ`. -/
private lemma bouquet_L_eq {Z : Type} [TopologicalSpace Z] [CompactSpace Z] [Nonempty Z]
    (D : NullFiberData Z) {d : Z → Z → ℝ} (hd : IsMetric d) (ht : InducesTopology d)
    (hid : L d id = ⊤) (h : ℝ → ℝ) :
    L (bDist D d) h = L d h := by
  classical
  apply le_antisymm
  · by_cases hlin : ∃ c₀ : ℝ, 0 < c₀ ∧ ∃ ε₀ : ℝ, 0 < ε₀ ∧
        ∀ t : ℝ, 0 < t → t < ε₀ → c₀ * t ≤ h t
    · -- Linear lower bound near `0` forces `L d h = ⊤` from `L d id = ⊤`.
      rcases hlin with ⟨c₀, hc₀, ε₀, hε₀, hlb⟩
      have htop : L d h = ⊤ := by
        obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε₀)
        have hscale : ∀ k : ℕ, ENNReal.ofReal c₀ * coveringEnergy d id ((k + 1 : ℝ)⁻¹) ≤
            L d h := by
          intro k
          let n : ℕ := max k N
          have hnε : ((n + 1 : ℝ)⁻¹) ≤ ε₀ := by
            have h1 : 1 / ε₀ < (n + 1 : ℝ) := by
              have hNle : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_max_right k N
              linarith
            have hnpos : (0 : ℝ) < (n + 1 : ℝ) := by positivity
            rw [div_lt_iff₀ hε₀] at h1
            rw [inv_eq_one_div, div_le_iff₀ hnpos]
            linarith
          have hk_le : coveringEnergy d id ((k + 1 : ℝ)⁻¹) ≤
              coveringEnergy d id ((n + 1 : ℝ)⁻¹) := by
            apply coveringEnergy_antitone
            apply inv_anti₀ (by positivity)
            exact_mod_cast Nat.add_le_add_right (le_max_left k N) 1
          have hn_le : ENNReal.ofReal c₀ * coveringEnergy d id ((n + 1 : ℝ)⁻¹) ≤
              coveringEnergy d h ((n + 1 : ℝ)⁻¹) := by
            apply le_sInf
            rintro _ ⟨s, hr, hc, rfl⟩
            let s' : Finset (Z × ℝ) := s.filter (fun p => 0 < p.2)
            have hc' : ∀ z : Z, ∃ p ∈ s', d z p.1 < p.2 := by
              intro z
              rcases hc z with ⟨p, hps, hzp⟩
              exact ⟨p, Finset.mem_filter.mpr ⟨hps,
                (isMetric_nonneg hd z p.1).trans_lt hzp⟩, hzp⟩
            have hr' : ∀ p ∈ s', 0 ≤ p.2 ∧ p.2 < ((n + 1 : ℝ)⁻¹) :=
              fun p hp => hr p (Finset.mem_filter.mp hp).1
            calc ENNReal.ofReal c₀ * coveringEnergy d id ((n + 1 : ℝ)⁻¹)
                ≤ ENNReal.ofReal c₀ * ∑ p ∈ s', ENNReal.ofReal (id p.2) :=
                  mul_le_mul_right (coveringEnergy_le_of_cover d id _ s' hr' hc') _
              _ = ∑ p ∈ s', ENNReal.ofReal c₀ * ENNReal.ofReal p.2 := Finset.mul_sum _ _ _
              _ ≤ ∑ p ∈ s', ENNReal.ofReal (h p.2) := by
                  refine Finset.sum_le_sum fun p hp => ?_
                  have hp0 : 0 < p.2 := (Finset.mem_filter.mp hp).2
                  have hpε : p.2 < ε₀ := (hr' p hp).2.trans_le hnε
                  rw [← ENNReal.ofReal_mul (le_of_lt hc₀)]
                  exact ENNReal.ofReal_le_ofReal (hlb p.2 hp0 hpε)
              _ ≤ ∑ p ∈ s, ENNReal.ofReal (h p.2) :=
                  Finset.sum_le_sum_of_subset (Finset.filter_subset _ s)
          have hsup : coveringEnergy d h ((n + 1 : ℝ)⁻¹) ≤ L d h :=
            le_iSup (fun r : ℕ => coveringEnergy d h ((r + 1 : ℝ)⁻¹)) n
          exact (mul_le_mul_right hk_le _).trans (hn_le.trans hsup)
        have hmul_sup : ENNReal.ofReal c₀ * L d id ≤ L d h := by
          rw [L, ENNReal.mul_iSup]
          exact iSup_le hscale
        rw [hid, ENNReal.mul_top (mt ENNReal.ofReal_eq_zero.mp (not_le.mpr hc₀))] at hmul_sup
        exact top_unique hmul_sup
      rw [htop]
      exact le_top
    · -- Sublinear branch: `coveringEnergy (bDist D d) h ε ≤ coveringEnergy d h ε`.
      -- at every positive scale `ε = (n + 1)⁻¹`.
      have hsub : ∀ c₀ : ℝ, 0 < c₀ → ∀ ε₀ : ℝ, 0 < ε₀ →
          ∃ t : ℝ, 0 < t ∧ t < ε₀ ∧ h t < c₀ * t := by
        intro c₀ hc₀ ε₀ hε₀
        by_contra hall
        exact hlin ⟨c₀, hc₀, ε₀, hε₀, fun t ht0 htε =>
          not_lt.mp fun hlt => hall ⟨t, ht0, htε, hlt⟩⟩
      refine iSup_mono fun n => ?_
      let ε : ℝ := ((n + 1 : ℝ)⁻¹)
      have hε : 0 < ε := by positivity
      apply le_sInf
      rintro _ ⟨s, hr, hc, rfl⟩
      refine ENNReal.le_of_forall_pos_le_add fun δnn hδnn _ => ?_
      let δ : ℝ := (δnn : ℝ)
      have hδ : 0 < δ := by exact_mod_cast hδnn
      rcases exists_cover_lebesgue_slack hd ht s hc with ⟨η, hη, hslack⟩
      rcases D.null_diam η hη with ⟨M, hM⟩
      let Cm : ℕ → ℝ := fun m => (D.cover_bound m).choose
      have hCm_pos : ∀ m, 0 < Cm m := fun m => (D.cover_bound m).choose_spec.1
      let Ctot : ℝ := 1 + ∑ m ∈ Finset.range M, Cm m
      have hCtot_pos : 0 < Ctot := by
        have hsum : 0 ≤ ∑ m ∈ Finset.range M, Cm m :=
          Finset.sum_nonneg fun m _ => le_of_lt (hCm_pos m)
        linarith
      rcases hsub (δ / Ctot) (div_pos hδ hCtot_pos) (min ε 1) (lt_min hε zero_lt_one)
        with ⟨t, ht0, htmin, hht⟩
      have htε : t < ε := htmin.trans_le (min_le_left _ _)
      have ht1 : t < 1 := htmin.trans_le (min_le_right _ _)
      let sBase : Finset (Bouquet D × ℝ) := s.image (fun p => (bInl D p.1, p.2))
      let sFib : ℕ → Finset (Bouquet D × ℝ) := fun m =>
        ((D.cover_bound m).choose_spec.2 t ht0 ht1).choose.image (fun a => (bFiber D m a, t))
      let sW : Finset (Bouquet D × ℝ) := sBase ∪ (Finset.range M).biUnion sFib
      have hrW : ∀ q ∈ sW, 0 ≤ q.2 ∧ q.2 < ε := by
        intro q hq
        rcases Finset.mem_union.mp hq with hqb | hqf
        · rcases Finset.mem_image.mp hqb with ⟨p, hps, rfl⟩
          exact hr p hps
        · rcases Finset.mem_biUnion.mp hqf with ⟨m, _, hqm⟩
          rcases Finset.mem_image.mp hqm with ⟨a, _, rfl⟩
          exact ⟨le_of_lt ht0, htε⟩
      have hcW : ∀ w : Bouquet D, ∃ q ∈ sW, bDist D d w q.1 < q.2 := by
        intro w
        cases w with
        | inl z =>
          rcases hslack z with ⟨p, hps, hzp⟩
          refine ⟨(bInl D p.1, p.2),
            Finset.mem_union_left _ (Finset.mem_image_of_mem _ hps), ?_⟩
          change bDist D d (bInl D z) (bInl D p.1) < p.2
          rw [bDist_bInl]; linarith
        | inr pr =>
          rcases pr with ⟨m, u⟩
          by_cases hm : m < M
          · rcases ((D.cover_bound m).choose_spec.2 t ht0 ht1).choose_spec.2 u.1
              with ⟨a, ha, hua⟩
            refine ⟨(bFiber D m a, t), Finset.mem_union_right _
              (Finset.mem_biUnion.mpr ⟨m, Finset.mem_range.mpr hm,
                Finset.mem_image_of_mem _ ha⟩), ?_⟩
            have heq : (Sum.inr ⟨m, u⟩ : Bouquet D) = bFiber D m u.1 := (bFiber_ne D m u.2).symm
            rw [heq, bDist_bFiber D hd]
            exact hua
          · rcases hslack (D.attach m) with ⟨p, hps, hbp⟩
            refine ⟨(bInl D p.1, p.2),
              Finset.mem_union_left _ (Finset.mem_image_of_mem _ hps), ?_⟩
            have huη : (D.metric m).dist (D.base m) u.1 < η :=
              hM m (Nat.le_of_not_lt hm) (D.base m) u.1
            change (D.metric m).dist (D.base m) u.1 + d (D.attach m) p.1 + 0 < p.2
            linarith
      have hfib_cost : ∑ q ∈ (Finset.range M).biUnion sFib, ENNReal.ofReal (h q.2) ≤
          (δnn : ENNReal) := by
        have h1 := finset_sum_biUnion_ennreal_le (Finset.range M) sFib
          (fun q => ENNReal.ofReal (h q.2))
        have h2 : ∑ m ∈ Finset.range M, ∑ q ∈ sFib m, ENNReal.ofReal (h q.2) ≤
            ENNReal.ofReal δ := by
          by_cases hht0 : h t ≤ 0
          · have hzero : ENNReal.ofReal (h t) = 0 := ENNReal.ofReal_of_nonpos hht0
            have hall0 : ∀ m ∈ Finset.range M, ∑ q ∈ sFib m, ENNReal.ofReal (h q.2) = 0 := by
              intro m _
              refine Finset.sum_eq_zero fun q hq => ?_
              rcases Finset.mem_image.mp hq with ⟨_, _, rfl⟩
              exact hzero
            rw [Finset.sum_eq_zero hall0]
            exact bot_le
          · have hht_pos : 0 < h t := not_le.mp hht0
            have hm_le : ∀ m ∈ Finset.range M,
                ∑ q ∈ sFib m, ENNReal.ofReal (h q.2) ≤
                  ENNReal.ofReal (Cm m * (δ / Ctot)) := by
              intro m _
              let A := ((D.cover_bound m).choose_spec.2 t ht0 ht1).choose
              have hcard : (A.card : ℝ) ≤ Cm m / t :=
                ((D.cover_bound m).choose_spec.2 t ht0 ht1).choose_spec.1
              have himg := finset_sum_image_ennreal_le A (fun a => (bFiber D m a, t))
                (fun q => ENNReal.ofReal (h q.2))
              have hprod : (A.card : ℝ) * h t ≤ Cm m * (δ / Ctot) := by
                calc (A.card : ℝ) * h t
                    ≤ (Cm m / t) * ((δ / Ctot) * t) :=
                      mul_le_mul hcard (le_of_lt hht) (le_of_lt hht_pos)
                        (le_of_lt (div_pos (hCm_pos m) ht0))
                  _ = Cm m * (δ / Ctot) := by field_simp [ne_of_gt ht0]
              calc ∑ q ∈ sFib m, ENNReal.ofReal (h q.2)
                  ≤ ∑ _a ∈ A, ENNReal.ofReal (h t) := himg
                _ = ENNReal.ofReal ((A.card : ℝ) * h t) := by
                    simp [ENNReal.ofReal_mul (Nat.cast_nonneg _)]
                _ ≤ ENNReal.ofReal (Cm m * (δ / Ctot)) := ENNReal.ofReal_le_ofReal hprod
            have hsum_le : (∑ m ∈ Finset.range M, Cm m * (δ / Ctot)) ≤ δ := by
              rw [← Finset.sum_mul]
              have hle1 : (∑ m ∈ Finset.range M, Cm m) ≤ Ctot := by
                dsimp only [Ctot]; linarith
              calc (∑ m ∈ Finset.range M, Cm m) * (δ / Ctot)
                  ≤ Ctot * (δ / Ctot) :=
                    mul_le_mul_of_nonneg_right hle1 (le_of_lt (div_pos hδ hCtot_pos))
                _ = δ := mul_div_cancel₀ δ (ne_of_gt hCtot_pos)
            calc ∑ m ∈ Finset.range M, ∑ q ∈ sFib m, ENNReal.ofReal (h q.2)
                ≤ ∑ m ∈ Finset.range M, ENNReal.ofReal (Cm m * (δ / Ctot)) :=
                  Finset.sum_le_sum hm_le
              _ = ENNReal.ofReal (∑ m ∈ Finset.range M, Cm m * (δ / Ctot)) :=
                  (ENNReal.ofReal_sum_of_nonneg fun m _ =>
                    le_of_lt (mul_pos (hCm_pos m) (div_pos hδ hCtot_pos))).symm
              _ ≤ ENNReal.ofReal δ := ENNReal.ofReal_le_ofReal hsum_le
        have hδeq : ENNReal.ofReal δ = (δnn : ENNReal) := ENNReal.ofReal_coe_nnreal
        exact h1.trans (hδeq ▸ h2)
      have hbase_cost : ∑ q ∈ sBase, ENNReal.ofReal (h q.2) ≤
          ∑ p ∈ s, ENNReal.ofReal (h p.2) :=
        finset_sum_image_ennreal_le s (fun p => (bInl D p.1, p.2))
          (fun q => ENNReal.ofReal (h q.2))
      have hunion : ∑ q ∈ sW, ENNReal.ofReal (h q.2) ≤
          (∑ q ∈ sBase, ENNReal.ofReal (h q.2)) +
            ∑ q ∈ (Finset.range M).biUnion sFib, ENNReal.ofReal (h q.2) := by
        rw [← Finset.sum_union_inter]
        exact self_le_add_right _ _
      exact (coveringEnergy_le_of_cover (bDist D d) h ε sW hrW hcW).trans
        (hunion.trans (add_le_add hbase_cost hfib_cost))
  · exact L_le_of_surj_nonexpansive (bRetract D) (fun z => ⟨Sum.inl z, rfl⟩)
      (bRetract_nonexpansive D hd) h

/-! ### Section 3: Disjoint dense dyadic sets and Cantor back-and-forth homeomorphism -/

private lemma odd_mul_two_pow_eq {i₁ i₂ e₁ e₂ : ℕ}
    (h : (2 * i₁ + 1) * 2 ^ e₁ = (2 * i₂ + 1) * 2 ^ e₂) : e₁ = e₂ ∧ i₁ = i₂ := by
  have he : e₁ = e₂ := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · obtain ⟨d, rfl⟩ : ∃ d, e₂ = e₁ + (d + 1) := ⟨e₂ - e₁ - 1, by omega⟩
      have h' : (2 * i₁ + 1) * 2 ^ e₁ = ((2 * i₂ + 1) * 2 ^ (d + 1)) * 2 ^ e₁ := by
        rw [h, pow_add]; ring
      have hc := Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero (by positivity)) h'
      have heven : (2 * i₁ + 1) % 2 = 0 := by
        rw [hc, pow_succ, ← mul_assoc]; omega
      omega
    · obtain ⟨d, rfl⟩ : ∃ d, e₁ = e₂ + (d + 1) := ⟨e₁ - e₂ - 1, by omega⟩
      have h' : ((2 * i₁ + 1) * 2 ^ (d + 1)) * 2 ^ e₂ = (2 * i₂ + 1) * 2 ^ e₂ := by
        rw [← h, pow_add]; ring
      have hc := Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero (by positivity)) h'
      have heven : (2 * i₂ + 1) % 2 = 0 := by
        rw [← hc, pow_succ, ← mul_assoc]; omega
      omega
  subst he
  have hc := Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero (by positivity)) h
  exact ⟨rfl, by omega⟩

private def decEven (k r : ℕ) : ℕ × ℕ :=
  if r < 2 ^ (2 * k + 1) then (k, r)
  else decEven (k + 1) (r - 2 ^ (2 * k + 1))
termination_by r
  decreasing_by
  have : 0 < 2 ^ (2 * k + 1) := by positivity
  omega

private def encEven (k i : ℕ) : ℕ :=
  (∑ j ∈ Finset.range k, 2 ^ (2 * j + 1)) + i

private lemma decEven_bound (k r : ℕ) : (decEven k r).2 < 2 ^ (2 * (decEven k r).1 + 1) := by
  unfold decEven
  split_ifs with h
  · exact h
  · exact decEven_bound (k + 1) (r - 2 ^ (2 * k + 1))
  termination_by r
decreasing_by
  have : 0 < 2 ^ (2 * k + 1) := by positivity
  omega

private lemma decEven_enc (k r : ℕ) :
    encEven (decEven k r).1 (decEven k r).2 =
      (∑ j ∈ Finset.range k, 2 ^ (2 * j + 1)) + r := by
  unfold decEven
  split_ifs with h
  · rfl
  · rw [decEven_enc (k + 1) (r - 2 ^ (2 * k + 1)), Finset.sum_range_succ]
    omega
  termination_by r
decreasing_by
  have : 0 < 2 ^ (2 * k + 1) := by positivity
  omega

private lemma decEven_of_sum (k m i : ℕ) (hi : i < 2 ^ (2 * (k + m) + 1)) :
    decEven k ((∑ j ∈ Finset.range m, 2 ^ (2 * (k + j) + 1)) + i) = (k + m, i) := by
  induction m generalizing k with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, zero_add, Nat.add_zero] at hi ⊢
    rw [decEven, if_pos hi]
  | succ m ih =>
    have hsplit : (∑ j ∈ Finset.range (m + 1), 2 ^ (2 * (k + j) + 1)) + i =
        2 ^ (2 * k + 1) + ((∑ j ∈ Finset.range m, 2 ^ (2 * (k + 1 + j) + 1)) + i) := by
      rw [Finset.sum_range_succ']
      have hcongr : ∑ j ∈ Finset.range m, 2 ^ (2 * (k + (j + 1)) + 1) =
          ∑ j ∈ Finset.range m, 2 ^ (2 * (k + 1 + j) + 1) :=
        Finset.sum_congr rfl fun j _ => by ring_nf
      rw [hcongr]; ring
    rw [hsplit]
    unfold decEven
    have hnot : ¬ (2 ^ (2 * k + 1) +
        ((∑ j ∈ Finset.range m, 2 ^ (2 * (k + 1 + j) + 1)) + i) < 2 ^ (2 * k + 1)) := by omega
    rw [if_neg hnot, Nat.add_sub_cancel_left]
    have heqk : k + 1 + m = k + (m + 1) := by omega
    rw [ih (k + 1) (by rwa [heqk]), heqk]

private lemma decEven_encEven (k i : ℕ) (hi : i < 2 ^ (2 * k + 1)) :
    decEven 0 (encEven k i) = (k, i) := by
  simpa [encEven] using decEven_of_sum 0 k i (by simpa using hi)

private def decOdd (k r : ℕ) : ℕ × ℕ :=
  if r < 2 ^ (2 * k) then (k, r)
  else decOdd (k + 1) (r - 2 ^ (2 * k))
termination_by r
  decreasing_by
  have : 0 < 2 ^ (2 * k) := by positivity
  omega

private def encOdd (k i : ℕ) : ℕ :=
  (∑ j ∈ Finset.range k, 2 ^ (2 * j)) + i

private lemma decOdd_bound (k r : ℕ) : (decOdd k r).2 < 2 ^ (2 * (decOdd k r).1) := by
  unfold decOdd
  split_ifs with h
  · exact h
  · exact decOdd_bound (k + 1) (r - 2 ^ (2 * k))
  termination_by r
decreasing_by
  have : 0 < 2 ^ (2 * k) := by positivity
  omega

private lemma decOdd_enc (k r : ℕ) :
    encOdd (decOdd k r).1 (decOdd k r).2 =
      (∑ j ∈ Finset.range k, 2 ^ (2 * j)) + r := by
  unfold decOdd
  split_ifs with h
  · rfl
  · rw [decOdd_enc (k + 1) (r - 2 ^ (2 * k)), Finset.sum_range_succ]
    omega
  termination_by r
decreasing_by
  have : 0 < 2 ^ (2 * k) := by positivity
  omega

private lemma decOdd_of_sum (k m i : ℕ) (hi : i < 2 ^ (2 * (k + m))) :
    decOdd k ((∑ j ∈ Finset.range m, 2 ^ (2 * (k + j))) + i) = (k + m, i) := by
  induction m generalizing k with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, zero_add, Nat.add_zero] at hi ⊢
    rw [decOdd, if_pos hi]
  | succ m ih =>
    have hsplit : (∑ j ∈ Finset.range (m + 1), 2 ^ (2 * (k + j))) + i =
        2 ^ (2 * k) + ((∑ j ∈ Finset.range m, 2 ^ (2 * (k + 1 + j))) + i) := by
      rw [Finset.sum_range_succ']
      have hcongr : ∑ j ∈ Finset.range m, 2 ^ (2 * (k + (j + 1))) =
          ∑ j ∈ Finset.range m, 2 ^ (2 * (k + 1 + j)) :=
        Finset.sum_congr rfl fun j _ => by ring_nf
      rw [hcongr]; ring
    rw [hsplit]
    unfold decOdd
    have hnot : ¬ (2 ^ (2 * k) +
        ((∑ j ∈ Finset.range m, 2 ^ (2 * (k + 1 + j))) + i) < 2 ^ (2 * k)) := by omega
    rw [if_neg hnot, Nat.add_sub_cancel_left]
    have heqk : k + 1 + m = k + (m + 1) := by omega
    rw [ih (k + 1) (by rwa [heqk]), heqk]

private lemma decOdd_encOdd (k i : ℕ) (hi : i < 2 ^ (2 * k)) :
    decOdd 0 (encOdd k i) = (k, i) := by
  simpa [encOdd] using decOdd_of_sum 0 k i (by simpa using hi)

/-- Enumeration of `D_0`, the dyadic rationals in `(0, 1)` with even 2-adic denominator exponent. -/
private noncomputable def dyad0 (n : ℕ) : ℝ :=
  ((2 * (decEven 0 n).2 + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (2 * ((decEven 0 n).1 + 1))

/-- Enumeration of `D_1`, the dyadic rationals in `(0, 1)` with odd 2-adic denominator exponent. -/
private noncomputable def dyad1 (n : ℕ) : ℝ :=
  ((2 * (decOdd 0 n).2 + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (2 * (decOdd 0 n).1 + 1)

private lemma dyad0_pos (n : ℕ) : 0 < dyad0 n := by unfold dyad0; positivity

private lemma dyad0_lt_one (n : ℕ) : dyad0 n < 1 := by
  unfold dyad0
  rw [div_lt_one (by positivity)]
  have hb := decEven_bound 0 n
  have hlt : 2 * (decEven 0 n).2 + 1 < 2 ^ (2 * ((decEven 0 n).1 + 1)) := by
    have hpow : 2 ^ (2 * ((decEven 0 n).1 + 1)) = 2 * 2 ^ (2 * (decEven 0 n).1 + 1) := by
      have : 2 * ((decEven 0 n).1 + 1) = (2 * (decEven 0 n).1 + 1) + 1 := by omega
      rw [this, pow_succ]; ring
    omega
  exact_mod_cast hlt

private lemma dyad1_pos (n : ℕ) : 0 < dyad1 n := by unfold dyad1; positivity

private lemma dyad1_lt_one (n : ℕ) : dyad1 n < 1 := by
  unfold dyad1
  rw [div_lt_one (by positivity)]
  have hb := decOdd_bound 0 n
  have hlt : 2 * (decOdd 0 n).2 + 1 < 2 ^ (2 * (decOdd 0 n).1 + 1) := by
    rw [pow_succ]; omega
  exact_mod_cast hlt

private lemma dyad0_injective : Function.Injective dyad0 := by
  intro n₁ n₂ h
  unfold dyad0 at h
  rw [div_eq_div_iff (by positivity) (by positivity)] at h
  have hnat : (2 * (decEven 0 n₁).2 + 1) * 2 ^ (2 * ((decEven 0 n₂).1 + 1)) =
      (2 * (decEven 0 n₂).2 + 1) * 2 ^ (2 * ((decEven 0 n₁).1 + 1)) := by exact_mod_cast h
  rcases odd_mul_two_pow_eq hnat with ⟨he, hi⟩
  have hk : (decEven 0 n₁).1 = (decEven 0 n₂).1 := by omega
  have h1 := decEven_enc 0 n₁
  have h2 := decEven_enc 0 n₂
  simp only [Finset.range_zero, Finset.sum_empty, zero_add] at h1 h2
  rw [← h1, ← h2, hk, hi]

private lemma dyad1_injective : Function.Injective dyad1 := by
  intro n₁ n₂ h
  unfold dyad1 at h
  rw [div_eq_div_iff (by positivity) (by positivity)] at h
  have hnat : (2 * (decOdd 0 n₁).2 + 1) * 2 ^ (2 * (decOdd 0 n₂).1 + 1) =
      (2 * (decOdd 0 n₂).2 + 1) * 2 ^ (2 * (decOdd 0 n₁).1 + 1) := by exact_mod_cast h
  rcases odd_mul_two_pow_eq hnat with ⟨he, hi⟩
  have hk : (decOdd 0 n₁).1 = (decOdd 0 n₂).1 := by omega
  have h1 := decOdd_enc 0 n₁
  have h2 := decOdd_enc 0 n₂
  simp only [Finset.range_zero, Finset.sum_empty, zero_add] at h1 h2
  rw [← h1, ← h2, hk, hi]

private lemma dyad0_ne_dyad1 (n m : ℕ) : dyad0 n ≠ dyad1 m := by
  intro h
  unfold dyad0 dyad1 at h
  rw [div_eq_div_iff (by positivity) (by positivity)] at h
  have hnat : (2 * (decEven 0 n).2 + 1) * 2 ^ (2 * (decOdd 0 m).1 + 1) =
      (2 * (decOdd 0 m).2 + 1) * 2 ^ (2 * ((decEven 0 n).1 + 1)) := by exact_mod_cast h
  have he := (odd_mul_two_pow_eq hnat).1
  omega

private lemma nat_lt_two_pow (n : ℕ) : n < 2 ^ n := by
  induction n with
  | zero => norm_num
  | succ k ih => rw [pow_succ]; omega

private lemma dyad0_dense {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    ∃ n : ℕ, a < dyad0 n ∧ dyad0 n < b := by
  obtain ⟨k, hk⟩ := exists_nat_gt (2 / (b - a))
  have hpow_gt : 2 / (b - a) < (2 : ℝ) ^ (2 * (k + 1)) := by
    have hlt : k < 2 ^ (2 * (k + 1)) :=
      (by omega : k < 2 * (k + 1)).trans (nat_lt_two_pow (2 * (k + 1)))
    have hlt' : (k : ℝ) < ((2 ^ (2 * (k + 1)) : ℕ) : ℝ) := Nat.cast_lt.mpr hlt
    push_cast at hlt'
    exact hk.trans hlt'
  let P : ℝ := (2 : ℝ) ^ (2 * (k + 1))
  have hP_pos : 0 < P := by positivity
  have hgap : 2 < (b - a) * P := by
    have := (div_lt_iff₀ (sub_pos.mpr hab)).mp hpow_gt; dsimp only [P]; linarith
  let u : ℕ := Nat.floor (a * P)
  have hu_le : (u : ℝ) ≤ a * P := Nat.floor_le (mul_nonneg ha (le_of_lt hP_pos))
  have hu_gt : a * P < (u : ℝ) + 1 := Nat.lt_floor_add_one (a * P)
  let i : ℕ := (u + 1) / 2
  have hi1 : u + 1 ≤ 2 * i + 1 := by omega
  have hi2 : 2 * i + 1 ≤ u + 2 := by omega
  have hlo : a * P < ((2 * i + 1 : ℕ) : ℝ) := by
    have : (u : ℝ) + 1 ≤ ((2 * i + 1 : ℕ) : ℝ) := by exact_mod_cast hi1
    linarith
  have hhi : ((2 * i + 1 : ℕ) : ℝ) < b * P := by
    have : ((2 * i + 1 : ℕ) : ℝ) ≤ (u : ℝ) + 2 := by exact_mod_cast hi2
    linarith
  have hi_bound : i < 2 ^ (2 * k + 1) := by
    have hltP : ((2 * i + 1 : ℕ) : ℝ) < ((2 ^ (2 * (k + 1)) : ℕ) : ℝ) := by
      have hbP : b * P ≤ P := mul_le_of_le_one_left (le_of_lt hP_pos) hb
      simpa [P] using hhi.trans_le hbP
    have hnat : 2 * i + 1 < 2 ^ (2 * (k + 1)) := by exact_mod_cast hltP
    have hpow : 2 ^ (2 * (k + 1)) = 2 * 2 ^ (2 * k + 1) := by
      have : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
      rw [this, pow_succ]; ring
    omega
  refine ⟨encEven k i, ?_, ?_⟩
  · unfold dyad0
    rw [decEven_encEven k i hi_bound, lt_div_iff₀ hP_pos]
    exact hlo
  · unfold dyad0
    rw [decEven_encEven k i hi_bound, div_lt_iff₀ hP_pos]
    exact hhi

private lemma dyad1_dense {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    ∃ n : ℕ, a < dyad1 n ∧ dyad1 n < b := by
  obtain ⟨k, hk⟩ := exists_nat_gt (2 / (b - a))
  have hpow_gt : 2 / (b - a) < (2 : ℝ) ^ (2 * k + 1) := by
    have hlt : k < 2 ^ (2 * k + 1) :=
      (by omega : k < 2 * k + 1).trans (nat_lt_two_pow (2 * k + 1))
    have hlt' : (k : ℝ) < ((2 ^ (2 * k + 1) : ℕ) : ℝ) := Nat.cast_lt.mpr hlt
    push_cast at hlt'
    exact hk.trans hlt'
  let P : ℝ := (2 : ℝ) ^ (2 * k + 1)
  have hP_pos : 0 < P := by positivity
  have hgap : 2 < (b - a) * P := by
    have := (div_lt_iff₀ (sub_pos.mpr hab)).mp hpow_gt; dsimp only [P]; linarith
  let u : ℕ := Nat.floor (a * P)
  have hu_le : (u : ℝ) ≤ a * P := Nat.floor_le (mul_nonneg ha (le_of_lt hP_pos))
  have hu_gt : a * P < (u : ℝ) + 1 := Nat.lt_floor_add_one (a * P)
  let i : ℕ := (u + 1) / 2
  have hi1 : u + 1 ≤ 2 * i + 1 := by omega
  have hi2 : 2 * i + 1 ≤ u + 2 := by omega
  have hlo : a * P < ((2 * i + 1 : ℕ) : ℝ) := by
    have : (u : ℝ) + 1 ≤ ((2 * i + 1 : ℕ) : ℝ) := by exact_mod_cast hi1
    linarith
  have hhi : ((2 * i + 1 : ℕ) : ℝ) < b * P := by
    have : ((2 * i + 1 : ℕ) : ℝ) ≤ (u : ℝ) + 2 := by exact_mod_cast hi2
    linarith
  have hi_bound : i < 2 ^ (2 * k) := by
    have hltP : ((2 * i + 1 : ℕ) : ℝ) < ((2 ^ (2 * k + 1) : ℕ) : ℝ) := by
      have hbP : b * P ≤ P := mul_le_of_le_one_left (le_of_lt hP_pos) hb
      simpa [P] using hhi.trans_le hbP
    have hnat : 2 * i + 1 < 2 ^ (2 * k + 1) := by exact_mod_cast hltP
    rw [pow_succ] at hnat
    omega
  refine ⟨encOdd k i, ?_, ?_⟩
  · unfold dyad1
    rw [decOdd_encOdd k i hi_bound, lt_div_iff₀ hP_pos]
    exact hlo
  · unfold dyad1
    rw [decOdd_encOdd k i hi_bound, div_lt_iff₀ hP_pos]
    exact hhi

/-- Combined valuation `D_0 ⊕ D_1 → (0, 1)`. -/
private noncomputable def dyadVal : ℕ ⊕ ℕ → ℝ
    | Sum.inl j => dyad0 j
    | Sum.inr l => dyad1 l

private lemma dyadVal_pos (a : ℕ ⊕ ℕ) : 0 < dyadVal a := by
  cases a with
  | inl j => exact dyad0_pos j
  | inr l => exact dyad1_pos l

private lemma dyadVal_lt_one (a : ℕ ⊕ ℕ) : dyadVal a < 1 := by
  cases a with
  | inl j => exact dyad0_lt_one j
  | inr l => exact dyad1_lt_one l

private lemma dyadVal_injective : Function.Injective dyadVal := by
  intro a₁ a₂ h
  cases a₁ with
  | inl j₁ =>
    cases a₂ with
    | inl j₂ => exact congrArg Sum.inl (dyad0_injective h)
    | inr l₂ => exact False.elim (dyad0_ne_dyad1 j₁ l₂ h)
  | inr l₁ =>
    cases a₂ with
    | inl j₂ => exact False.elim (dyad0_ne_dyad1 j₂ l₁ h.symm)
    | inr l₂ => exact congrArg Sum.inr (dyad1_injective h)

/-- Finite strictly monotone partial correspondence between `ℕ ⊕ ℕ` (via `dyadVal`) and `ℕ`
  (via `dyad0`), constructed by Cantor back-and-forth. -/
private def BFGood (L : List ((ℕ ⊕ ℕ) × ℕ)) : Prop :=
  ∀ p ∈ L, ∀ q ∈ L, (dyadVal p.1 < dyadVal q.1 ↔ dyad0 p.2 < dyad0 q.2)

private lemma bfGood_eq_iff {L : List ((ℕ ⊕ ℕ) × ℕ)} (hL : BFGood L)
    {p q : (ℕ ⊕ ℕ) × ℕ} (hp : p ∈ L) (hq : q ∈ L) :
    p.1 = q.1 ↔ p.2 = q.2 := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · by_contra hne
    rcases lt_or_gt_of_ne (fun he => hne (dyad0_injective he)) with hlt | hgt
    · have := (hL p hp q hq).mpr hlt; rw [h] at this; exact lt_irrefl _ this
    · have := (hL q hq p hp).mpr hgt; rw [h] at this; exact lt_irrefl _ this
  · by_contra hne
    rcases lt_or_gt_of_ne (fun he => hne (dyadVal_injective he)) with hlt | hgt
    · have := (hL p hp q hq).mp hlt; rw [h] at this; exact lt_irrefl _ this
    · have := (hL q hq p hp).mp hgt; rw [h] at this; exact lt_irrefl _ this

/-- Given a list of pairs `(u_i, v_i)` in `(0, 1) × (0, 1)` preserving strict order and a target
  `t` distinct from all `u_i`, there exists an open subinterval `(lo, hi) ⊆ [0, 1]` separating the
`v_i` with `u_i < t` from those with `t < u_i`. -/
private noncomputable def gapLower {α : Type} (u v : α → ℝ) (t : ℝ) : List α → ℝ
    | [] => 0
    | x :: xs =>
      by classical exact if u x < t then max (v x) (gapLower u v t xs) else gapLower u v t xs

private noncomputable def gapUpper {α : Type} (u v : α → ℝ) (t : ℝ) : List α → ℝ
    | [] => 1
    | x :: xs =>
      by classical exact if t < u x then min (v x) (gapUpper u v t xs) else gapUpper u v t xs

private lemma exists_order_gap {α : Type} (u v : α → ℝ)
    (hv0 : ∀ x, 0 < v x) (hv1 : ∀ x, v x < 1)
    (L : List α) (hord : ∀ x ∈ L, ∀ y ∈ L, u x < u y → v x < v y) (t : ℝ) :
    ∃ lo hi : ℝ, 0 ≤ lo ∧ lo < hi ∧ hi ≤ 1 ∧
      (∀ x ∈ L, u x < t → v x ≤ lo) ∧ (∀ x ∈ L, t < u x → hi ≤ v x) := by
  have hlo : ∀ xs : List α, 0 ≤ gapLower u v t xs ∧
      (∀ x ∈ xs, u x < t → v x ≤ gapLower u v t xs) ∧
      (gapLower u v t xs = 0 ∨ ∃ x ∈ xs, u x < t ∧ gapLower u v t xs = v x) := by
    intro xs; induction xs with
    | nil => exact ⟨le_rfl, fun _ h => False.elim (List.not_mem_nil h), Or.inl rfl⟩
    | cons x xs ih =>
      rcases ih with ⟨h0, hle, hwit⟩
      by_cases hxt : u x < t
      · have heq : gapLower u v t (x :: xs) = max (v x) (gapLower u v t xs) := by
          change (@ite _ (u x < t) (Classical.propDecidable _) _ _) = _; exact if_pos hxt
        rw [heq]
        refine ⟨le_max_of_le_right h0, fun y hy hyt => ?_, ?_⟩
        · rcases List.mem_cons.mp hy with rfl | hy'
          · exact le_max_left _ _
          · exact (hle y hy' hyt).trans (le_max_right _ _)
        · rcases max_choice (v x) (gapLower u v t xs) with hm | hm
          · exact Or.inr ⟨x, List.mem_cons_self, hxt, hm⟩
          · rcases hwit with hz | ⟨z, hzL, hzt, hzeq⟩
            · have hvle : v x ≤ gapLower u v t xs := by
                have := le_max_left (v x) (gapLower u v t xs); linarith
              linarith [hv0 x]
            · exact Or.inr ⟨z, List.mem_cons_of_mem x hzL, hzt, hm.trans hzeq⟩
      · have heq : gapLower u v t (x :: xs) = gapLower u v t xs := by
          change (@ite _ (u x < t) (Classical.propDecidable _) _ _) = _; exact if_neg hxt
        rw [heq]
        refine ⟨h0, fun y hy hyt => ?_, ?_⟩
        · rcases List.mem_cons.mp hy with rfl | hy'
          · exact False.elim (hxt hyt)
          · exact hle y hy' hyt
        · exact hwit.imp id fun ⟨z, hzL, hzt, hzeq⟩ =>
            ⟨z, List.mem_cons_of_mem x hzL, hzt, hzeq⟩
  have hhi : ∀ xs : List α, gapUpper u v t xs ≤ 1 ∧
      (∀ x ∈ xs, t < u x → gapUpper u v t xs ≤ v x) ∧
      (gapUpper u v t xs = 1 ∨ ∃ y ∈ xs, t < u y ∧ gapUpper u v t xs = v y) := by
    intro xs; induction xs with
    | nil => exact ⟨le_rfl, fun _ h => False.elim (List.not_mem_nil h), Or.inl rfl⟩
    | cons y xs ih =>
      rcases ih with ⟨h1, hle, hwit⟩
      by_cases hty : t < u y
      · have heq : gapUpper u v t (y :: xs) = min (v y) (gapUpper u v t xs) := by
          change (@ite _ (t < u y) (Classical.propDecidable _) _ _) = _; exact if_pos hty
        rw [heq]
        refine ⟨min_le_of_right_le h1, fun z hz htz => ?_, ?_⟩
        · rcases List.mem_cons.mp hz with rfl | hz'
          · exact min_le_left _ _
          · exact (min_le_right _ _).trans (hle z hz' htz)
        · rcases min_choice (v y) (gapUpper u v t xs) with hm | hm
          · exact Or.inr ⟨y, List.mem_cons_self, hty, hm⟩
          · rcases hwit with ho | ⟨z, hzL, htz, hzeq⟩
            · have hvge : gapUpper u v t xs ≤ v y := by
                have := min_le_left (v y) (gapUpper u v t xs); linarith
              linarith [hv1 y]
            · exact Or.inr ⟨z, List.mem_cons_of_mem y hzL, htz, hm.trans hzeq⟩
      · have heq : gapUpper u v t (y :: xs) = gapUpper u v t xs := by
          change (@ite _ (t < u y) (Classical.propDecidable _) _ _) = _; exact if_neg hty
        rw [heq]
        refine ⟨h1, fun z hz htz => ?_, ?_⟩
        · rcases List.mem_cons.mp hz with rfl | hz'
          · exact False.elim (hty htz)
          · exact hle z hz' htz
        · exact hwit.imp id fun ⟨z, hzL, htz, hzeq⟩ =>
            ⟨z, List.mem_cons_of_mem y hzL, htz, hzeq⟩
  rcases hlo L with ⟨hlo0, hlo_m, hlo_c⟩
  rcases hhi L with ⟨hhi1, hhi_m, hhi_c⟩
  have hlt : gapLower u v t L < gapUpper u v t L := by
    rcases hlo_c with h0 | ⟨x, hxL, hxt, hxeq⟩ <;>
      rcases hhi_c with h1 | ⟨y, hyL, hty, hyeq⟩
    · rw [h0, h1]; exact zero_lt_one
    · rw [h0, hyeq]; exact hv0 y
    · rw [hxeq, h1]; exact hv1 x
    · rw [hxeq, hyeq]; exact hord x hxL y hyL (hxt.trans hty)
  exact ⟨gapLower u v t L, gapUpper u v t L, hlo0, hlt, hhi1, hlo_m, hhi_m⟩

private noncomputable def bfForward (L : List ((ℕ ⊕ ℕ) × ℕ)) (hL : BFGood L) (a : ℕ ⊕ ℕ) :
    {L' : List ((ℕ ⊕ ℕ) × ℕ) // BFGood L' ∧ (∀ p ∈ L, p ∈ L') ∧ ∃ j, (a, j) ∈ L'} := by
  classical
  by_cases hex : ∃ j, (a, j) ∈ L
  · exact ⟨L, hL, fun _ h => h, hex⟩
  · have hgap := exists_order_gap (fun p : (ℕ ⊕ ℕ) × ℕ => dyadVal p.1) (fun p => dyad0 p.2)
      (fun p => dyad0_pos p.2) (fun p => dyad0_lt_one p.2) L
      (fun p hp q hq => (hL p hp q hq).mp) (dyadVal a)
    let lo := hgap.choose
    let hi := hgap.choose_spec.choose
    rcases hgap.choose_spec.choose_spec with ⟨hlo0, hlohi, hhi1, hlo_mem, hhi_mem⟩
    let j := (dyad0_dense hlo0 hlohi hhi1).choose
    rcases (dyad0_dense hlo0 hlohi hhi1).choose_spec with ⟨hj_lo, hj_hi⟩
    refine ⟨(a, j) :: L, ?_, fun p hp => List.mem_cons_of_mem _ hp, ⟨j, List.mem_cons_self⟩⟩
    intro p hp q hq
    rcases List.mem_cons.mp hp with rfl | hp' <;> rcases List.mem_cons.mp hq with rfl | hq'
    · simp
    · have hne : a ≠ q.1 := fun h => hex ⟨q.2, h ▸ hq'⟩
      rcases lt_or_gt_of_ne (fun h => hne (dyadVal_injective h)) with hlt | hgt
      · exact ⟨fun _ => hj_hi.trans_le (hhi_mem q hq' hlt), fun _ => hlt⟩
      · exact ⟨fun h => absurd h (not_lt.mpr (le_of_lt hgt)),
          fun h => absurd h (not_lt.mpr (le_of_lt ((hlo_mem q hq' hgt).trans_lt hj_lo)))⟩
    · have hne : p.1 ≠ a := fun h => hex ⟨p.2, h ▸ hp'⟩
      rcases lt_or_gt_of_ne (fun h => hne (dyadVal_injective h)) with hlt | hgt
      · exact ⟨fun _ => (hlo_mem p hp' hlt).trans_lt hj_lo, fun _ => hlt⟩
      · exact ⟨fun h => absurd h (not_lt.mpr (le_of_lt hgt)),
          fun h => absurd h (not_lt.mpr (le_of_lt (hj_hi.trans_le (hhi_mem p hp' hgt))))⟩
    · exact hL p hp' q hq'

private noncomputable def bfBackward (L : List ((ℕ ⊕ ℕ) × ℕ)) (hL : BFGood L) (j : ℕ) :
    {L' : List ((ℕ ⊕ ℕ) × ℕ) // BFGood L' ∧ (∀ p ∈ L, p ∈ L') ∧ ∃ a, (a, j) ∈ L'} := by
  classical
  by_cases hex : ∃ a, (a, j) ∈ L
  · exact ⟨L, hL, fun _ h => h, hex⟩
  · have hgap := exists_order_gap (fun p : (ℕ ⊕ ℕ) × ℕ => dyad0 p.2) (fun p => dyadVal p.1)
      (fun p => dyadVal_pos p.1) (fun p => dyadVal_lt_one p.1) L
      (fun p hp q hq => (hL p hp q hq).mpr) (dyad0 j)
    let lo := hgap.choose
    let hi := hgap.choose_spec.choose
    rcases hgap.choose_spec.choose_spec with ⟨hlo0, hlohi, hhi1, hlo_mem, hhi_mem⟩
    let a : ℕ ⊕ ℕ := Sum.inl (dyad0_dense hlo0 hlohi hhi1).choose
    have ha_lo : lo < dyadVal a := (dyad0_dense hlo0 hlohi hhi1).choose_spec.1
    have ha_hi : dyadVal a < hi := (dyad0_dense hlo0 hlohi hhi1).choose_spec.2
    refine ⟨(a, j) :: L, ?_, fun p hp => List.mem_cons_of_mem _ hp, ⟨a, List.mem_cons_self⟩⟩
    intro p hp q hq
    rcases List.mem_cons.mp hp with rfl | hp' <;> rcases List.mem_cons.mp hq with rfl | hq'
    · simp
    · have hne : j ≠ q.2 := fun h => hex ⟨q.1, h ▸ hq'⟩
      rcases lt_or_gt_of_ne (fun h => hne (dyad0_injective h)) with hlt | hgt
      · exact ⟨fun _ => hlt, fun _ => ha_hi.trans_le (hhi_mem q hq' hlt)⟩
      · exact ⟨fun h => absurd h (not_lt.mpr (le_of_lt ((hlo_mem q hq' hgt).trans_lt ha_lo))),
          fun h => absurd h (not_lt.mpr (le_of_lt hgt))⟩
    · have hne : p.2 ≠ j := fun h => hex ⟨p.1, h ▸ hp'⟩
      rcases lt_or_gt_of_ne (fun h => hne (dyad0_injective h)) with hlt | hgt
      · exact ⟨fun _ => hlt, fun _ => (hlo_mem p hp' hlt).trans_lt ha_lo⟩
      · exact ⟨fun h => absurd h (not_lt.mpr (le_of_lt (ha_hi.trans_le (hhi_mem p hp' hgt)))),
          fun h => absurd h (not_lt.mpr (le_of_lt hgt))⟩
    · exact hL p hp' q hq'

private def unsumNat (n : ℕ) : ℕ ⊕ ℕ :=
  if n % 2 = 0 then Sum.inl (n / 2) else Sum.inr (n / 2)

private def sumNat : ℕ ⊕ ℕ → ℕ
    | Sum.inl k => 2 * k
    | Sum.inr k => 2 * k + 1

private lemma unsum_sum (a : ℕ ⊕ ℕ) : unsumNat (sumNat a) = a := by
  cases a with
  | inl k => simp [sumNat, unsumNat]
  | inr k =>
    unfold sumNat unsumNat
    have hmod : (2 * k + 1) % 2 = 1 := by omega
    have hdiv : (2 * k + 1) / 2 = k := by omega
    simp [hmod, hdiv]

private noncomputable def bfChain : (n : ℕ) → {L : List ((ℕ ⊕ ℕ) × ℕ) // BFGood L}
    | 0 => ⟨[], fun _ h => by cases h⟩
    | n + 1 =>
      let prev := bfChain n
      let s1 := bfForward prev.1 prev.2 (unsumNat n)
      let s2 := bfBackward s1.1 s1.2.1 n
      ⟨s2.1, s2.2.1⟩

private lemma bfChain_mono {m n : ℕ} (hmn : m ≤ n) :
    ∀ p ∈ (bfChain m).1, p ∈ (bfChain n).1 := by
  induction hmn with
  | refl => intro _ h; exact h
  | @step k _ ih =>
    intro p hp
    let prev := bfChain k
    let s1 := bfForward prev.1 prev.2 (unsumNat k)
    let s2 := bfBackward s1.1 s1.2.1 k
    exact s2.2.2.1 p (s1.2.2.1 p (ih p hp))

private lemma bfChain_dom (a : ℕ ⊕ ℕ) : ∃ j, (a, j) ∈ (bfChain (sumNat a + 1)).1 := by
  let k := sumNat a
  let prev := bfChain k
  let s1 := bfForward prev.1 prev.2 (unsumNat k)
  let s2 := bfBackward s1.1 s1.2.1 k
  rcases s1.2.2.2 with ⟨j, hj⟩
  have hmem : (unsumNat k, j) ∈ (bfChain (sumNat a + 1)).1 := s2.2.2.1 _ hj
  have heq : unsumNat k = a := unsum_sum a
  rw [heq] at hmem
  exact ⟨j, hmem⟩

private lemma bfChain_cod (j : ℕ) : ∃ a, (a, j) ∈ (bfChain (j + 1)).1 := by
  let prev := bfChain j
  let s1 := bfForward prev.1 prev.2 (unsumNat j)
  let s2 := bfBackward s1.1 s1.2.1 j
  exact s2.2.2.2

/-- Strictly order-preserving Cantor back-and-forth bijection `(ℕ ⊕ ℕ, dyadVal) ≃ (ℕ, dyad0)`. -/
private noncomputable def dyadEquiv : (ℕ ⊕ ℕ) ≃ ℕ where
  toFun a := (bfChain_dom a).choose
  invFun j := (bfChain_cod j).choose
  left_inv a := by
    let j := (bfChain_dom a).choose
    have h1 : (a, j) ∈ (bfChain (sumNat a + 1)).1 := (bfChain_dom a).choose_spec
    have h2 : ((bfChain_cod j).choose, j) ∈ (bfChain (j + 1)).1 := (bfChain_cod j).choose_spec
    let N := max (sumNat a + 1) (j + 1)
    exact (bfGood_eq_iff (bfChain N).2
      (bfChain_mono (le_max_right _ _) _ h2)
      (bfChain_mono (le_max_left _ _) _ h1)).mpr rfl
  right_inv j := by
    let a := (bfChain_cod j).choose
    have h1 : (a, j) ∈ (bfChain (j + 1)).1 := (bfChain_cod j).choose_spec
    have h2 : (a, (bfChain_dom a).choose) ∈ (bfChain (sumNat a + 1)).1 :=
      (bfChain_dom a).choose_spec
    let N := max (sumNat a + 1) (j + 1)
    exact (bfGood_eq_iff (bfChain N).2
      (bfChain_mono (le_max_left _ _) _ h2)
      (bfChain_mono (le_max_right _ _) _ h1)).mp rfl

private lemma dyadEquiv_lt_iff (a b : ℕ ⊕ ℕ) :
    dyadVal a < dyadVal b ↔ dyad0 (dyadEquiv a) < dyad0 (dyadEquiv b) := by
  let N := max (sumNat a + 1) (sumNat b + 1)
  exact (bfChain N).2 _ (bfChain_mono (le_max_left _ _) _ (bfChain_dom a).choose_spec)
    _ (bfChain_mono (le_max_right _ _) _ (bfChain_dom b).choose_spec)

private noncomputable def alphaMap (j : ℕ) : ℕ := dyadEquiv (Sum.inl j)

private noncomputable def gammaMap (l : ℕ) : ℕ := dyadEquiv (Sum.inr l)

private lemma alphaMap_injective : Function.Injective alphaMap :=
  dyadEquiv.injective.comp Sum.inl_injective

private lemma gammaMap_injective : Function.Injective gammaMap :=
  dyadEquiv.injective.comp Sum.inr_injective

private lemma alphaMap_ne_gammaMap (j l : ℕ) : alphaMap j ≠ gammaMap l :=
    fun h => by have := dyadEquiv.injective h; cases this

/-- Dedekind-cut extension of `dyadEquiv` to a continuous strictly increasing self-map of `[0, 1]`
  fixing `0` and `1`. -/
private noncomputable def sigmaCut (x : ℝ) : Set ℝ :=
  insert (0 : ℝ) {y : ℝ | ∃ a : ℕ ⊕ ℕ, dyadVal a < x ∧ y = dyad0 (dyadEquiv a)}

private noncomputable def sigmaMap (x : ℝ) : ℝ := sSup (sigmaCut x)

private lemma sigmaCut_nonempty (x : ℝ) : (sigmaCut x).Nonempty :=
  ⟨0, Set.mem_insert 0 _⟩

private lemma sigmaCut_bddAbove (x : ℝ) : BddAbove (sigmaCut x) := by
  refine ⟨1, fun y hy => ?_⟩
  rcases Set.mem_insert_iff.mp hy with rfl | ⟨a, _, rfl⟩
  · exact zero_le_one
  · exact le_of_lt (dyad0_lt_one _)

private lemma sigmaMap_zero : sigmaMap 0 = 0 := by
  apply le_antisymm
  · refine csSup_le (sigmaCut_nonempty 0) fun y hy => ?_
    rcases Set.mem_insert_iff.mp hy with rfl | ⟨a, ha, rfl⟩
    · exact le_rfl
    · linarith [dyadVal_pos a]
  · exact le_csSup (sigmaCut_bddAbove 0) (Set.mem_insert 0 _)

private lemma sigmaMap_one : sigmaMap 1 = 1 := by
  apply le_antisymm
  · refine csSup_le (sigmaCut_nonempty 1) fun y hy => ?_
    rcases Set.mem_insert_iff.mp hy with rfl | ⟨a, _, rfl⟩
    · exact zero_le_one
    · exact le_of_lt (dyad0_lt_one _)
  · apply le_of_forall_lt
    intro c hc
    by_cases hc0 : c < 0
    · exact hc0.trans_le (le_csSup (sigmaCut_bddAbove 1) (Set.mem_insert 0 _))
    · rcases dyad0_dense (not_lt.mp hc0) hc le_rfl with ⟨j, hcj, _⟩
      let a : ℕ ⊕ ℕ := dyadEquiv.symm j
      have hja : dyadEquiv a = j := dyadEquiv.apply_symm_apply j
      exact hcj.trans_le (le_csSup (sigmaCut_bddAbove 1)
        (Set.mem_insert_of_mem 0 ⟨a, dyadVal_lt_one a, congrArg dyad0 hja.symm⟩))

private lemma sigmaMap_dyadVal (a : ℕ ⊕ ℕ) : sigmaMap (dyadVal a) = dyad0 (dyadEquiv a) := by
  apply le_antisymm
  · refine csSup_le (sigmaCut_nonempty _) fun y hy => ?_
    rcases Set.mem_insert_iff.mp hy with rfl | ⟨b, hba, rfl⟩
    · exact le_of_lt (dyad0_pos _)
    · exact le_of_lt ((dyadEquiv_lt_iff b a).mp hba)
  · apply le_of_forall_lt
    intro c hc
    by_cases hc0 : c < 0
    · exact hc0.trans_le (le_csSup (sigmaCut_bddAbove _) (Set.mem_insert 0 _))
    · rcases dyad0_dense (not_lt.mp hc0) hc (le_of_lt (dyad0_lt_one _)) with ⟨j, hcj, hja⟩
      let b : ℕ ⊕ ℕ := dyadEquiv.symm j
      have hjb : dyadEquiv b = j := dyadEquiv.apply_symm_apply j
      have hba : dyadVal b < dyadVal a := (dyadEquiv_lt_iff b a).mpr (by rwa [hjb])
      exact hcj.trans_le (le_csSup (sigmaCut_bddAbove _)
        (Set.mem_insert_of_mem 0 ⟨b, hba, congrArg dyad0 hjb.symm⟩))

private lemma sigmaMap_dyad0 (j : ℕ) : sigmaMap (dyad0 j) = dyad0 (alphaMap j) :=
  sigmaMap_dyadVal (Sum.inl j)

private lemma sigmaMap_dyad1 (l : ℕ) : sigmaMap (dyad1 l) = dyad0 (gammaMap l) :=
  sigmaMap_dyadVal (Sum.inr l)

private lemma sigmaMap_strictMonoOn : StrictMonoOn sigmaMap (Set.Icc 0 1) := by
  intro x hx y hy hxy
  rcases dyad0_dense hx.1 hxy hy.2 with ⟨j₁, hxj₁, hj₁y⟩
  rcases dyad0_dense (le_of_lt (dyad0_pos j₁)) hj₁y hy.2 with ⟨j₂, hj₁₂, hj₂y⟩
  have h1 : sigmaMap x ≤ sigmaMap (dyad0 j₁) :=
    csSup_le_csSup (sigmaCut_bddAbove _) (sigmaCut_nonempty x) fun z hz => by
      rcases Set.mem_insert_iff.mp hz with rfl | ⟨a, hax, rfl⟩
      · exact Set.mem_insert 0 _
      · exact Set.mem_insert_of_mem 0 ⟨a, hax.trans hxj₁, rfl⟩
  have h2 : sigmaMap (dyad0 j₁) < sigmaMap (dyad0 j₂) := by
    rw [sigmaMap_dyad0, sigmaMap_dyad0]
    exact (dyadEquiv_lt_iff (Sum.inl j₁) (Sum.inl j₂)).mp hj₁₂
  have h3 : sigmaMap (dyad0 j₂) ≤ sigmaMap y :=
    csSup_le_csSup (sigmaCut_bddAbove y) (sigmaCut_nonempty _) fun z hz => by
      rcases Set.mem_insert_iff.mp hz with rfl | ⟨a, ha, rfl⟩
      · exact Set.mem_insert 0 _
      · exact Set.mem_insert_of_mem 0 ⟨a, ha.trans hj₂y, rfl⟩
  exact (h1.trans_lt h2).trans_le h3

private lemma sigmaMap_pos {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) : 0 < sigmaMap x := by
  rw [← sigmaMap_zero]
  exact sigmaMap_strictMonoOn ⟨le_rfl, zero_le_one⟩ ⟨le_of_lt hx0, hx1⟩ hx0

private lemma sigmaMap_le_one {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) : sigmaMap x ≤ 1 := by
  rcases eq_or_lt_of_le hx1 with rfl | hlt
  · exact le_of_eq sigmaMap_one
  · exact le_of_lt ((sigmaMap_strictMonoOn ⟨hx0, hx1⟩ ⟨zero_le_one, le_rfl⟩ hlt).trans_le
      (le_of_eq sigmaMap_one))

private lemma sigmaMap_continuousOn : ContinuousOn sigmaMap (Set.Icc 0 1) := by
  intro x hx
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  have hleft : ∃ δ₁ > 0, ∀ y ∈ Set.Icc (0 : ℝ) 1, x - δ₁ < y → sigmaMap x - ε < sigmaMap y := by
    by_cases hx0 : x = 0
    · subst hx0
      refine ⟨1, zero_lt_one, fun y hy _ => ?_⟩
      rcases eq_or_lt_of_le hy.1 with rfl | hpos
      · linarith
      · linarith [sigmaMap_strictMonoOn ⟨le_rfl, zero_le_one⟩ hy hpos]
    · have hxpos : 0 < x := lt_of_le_of_ne hx.1 (Ne.symm hx0)
      have hspos : 0 < sigmaMap x := sigmaMap_pos hxpos hx.2
      have hlo : 0 ≤ max 0 (sigmaMap x - ε) := le_max_left _ _
      have hlt : max 0 (sigmaMap x - ε) < sigmaMap x := max_lt hspos (by linarith)
      rcases dyad0_dense hlo hlt (sigmaMap_le_one hx.1 hx.2) with ⟨j, hjlo, hjhi⟩
      let a := dyadEquiv.symm j
      have hsig : sigmaMap (dyadVal a) = dyad0 j := by
        rw [sigmaMap_dyadVal, dyadEquiv.apply_symm_apply]
      have hax : dyadVal a < x := by
        by_contra hge
        have hle := not_lt.mp hge
        have haI : dyadVal a ∈ Set.Icc (0 : ℝ) 1 :=
          ⟨le_of_lt (dyadVal_pos a), le_of_lt (dyadVal_lt_one a)⟩
        rcases eq_or_lt_of_le hle with heq | hgt
        · have : sigmaMap x = dyad0 j := heq ▸ hsig; linarith
        · have := sigmaMap_strictMonoOn hx haI hgt; rw [hsig] at this; linarith
      refine ⟨x - dyadVal a, sub_pos.mpr hax, fun y hy hdy => ?_⟩
      have hay : dyadVal a < y := by linarith
      have haI : dyadVal a ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨le_of_lt (dyadVal_pos a), le_of_lt (dyadVal_lt_one a)⟩
      have hsy : dyad0 j < sigmaMap y := hsig ▸ sigmaMap_strictMonoOn haI hy hay
      linarith [(le_max_right 0 (sigmaMap x - ε)).trans_lt hjlo]
  have hright : ∃ δ₂ > 0, ∀ y ∈ Set.Icc (0 : ℝ) 1, y < x + δ₂ → sigmaMap y < sigmaMap x + ε := by
    by_cases hx1 : x = 1
    · subst hx1
      refine ⟨1, zero_lt_one, fun y hy _ => ?_⟩
      have hle := sigmaMap_le_one hy.1 hy.2
      rw [sigmaMap_one]; linarith
    · have hxlt : x < 1 := lt_of_le_of_ne hx.2 hx1
      have hslt : sigmaMap x < 1 := by
        rw [← sigmaMap_one]; exact sigmaMap_strictMonoOn hx ⟨zero_le_one, le_rfl⟩ hxlt
      have hhi : min 1 (sigmaMap x + ε) ≤ 1 := min_le_left _ _
      have hlt : sigmaMap x < min 1 (sigmaMap x + ε) := lt_min hslt (by linarith)
      have hs_nn : 0 ≤ sigmaMap x := by
        rcases eq_or_lt_of_le hx.1 with rfl | hp
        · rw [sigmaMap_zero]
        · exact le_of_lt (sigmaMap_pos hp hx.2)
      rcases dyad0_dense hs_nn hlt hhi with ⟨j, hjlo, hjhi⟩
      let a := dyadEquiv.symm j
      have hsig : sigmaMap (dyadVal a) = dyad0 j := by
        rw [sigmaMap_dyadVal, dyadEquiv.apply_symm_apply]
      have hxa : x < dyadVal a := by
        by_contra hge
        have hle := not_lt.mp hge
        have haI : dyadVal a ∈ Set.Icc (0 : ℝ) 1 :=
          ⟨le_of_lt (dyadVal_pos a), le_of_lt (dyadVal_lt_one a)⟩
        rcases eq_or_lt_of_le hle with heq | hgt
        · have : sigmaMap x = dyad0 j := heq.symm ▸ hsig; linarith
        · have := sigmaMap_strictMonoOn haI hx hgt; rw [hsig] at this; linarith
      refine ⟨dyadVal a - x, sub_pos.mpr hxa, fun y hy hdy => ?_⟩
      have hya : y < dyadVal a := by linarith
      have haI : dyadVal a ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨le_of_lt (dyadVal_pos a), le_of_lt (dyadVal_lt_one a)⟩
      have hsy : sigmaMap y < dyad0 j := hsig ▸ sigmaMap_strictMonoOn hy haI hya
      linarith [hjhi.trans_le (min_le_right 1 (sigmaMap x + ε))]
  rcases hleft with ⟨δ₁, hδ₁, hl⟩
  rcases hright with ⟨δ₂, hδ₂, hr⟩
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun y hy hdist => ?_⟩
  rw [Real.dist_eq, abs_lt] at hdist ⊢
  have h1 : δ₁ ≥ min δ₁ δ₂ := min_le_left _ _
  have h2 : δ₂ ≥ min δ₁ δ₂ := min_le_right _ _
  exact ⟨by linarith [hl y hy (by linarith)], by linarith [hr y hy (by linarith)]⟩

/-! ### Section 4: The self-absorbing dyadic dendrite and its covering bound -/

private abbrev PosUnit : Type := {t : ℝ // 0 < t ∧ t ≤ 1}

/-- Points of the self-absorbing dyadic dendrite `T`: the root, interior/tip points `(w, t)` of
  finite-address edges (`t ∈ (0, 1]`), and infinite-address leaves `f : ℕ → ℕ`. -/
private inductive TreePt : Type
    | root : TreePt
    | edge (w : List ℕ) (t : PosUnit) : TreePt
    | leaf (f : ℕ → ℕ) : TreePt

private noncomputable def branchFactor (j : ℕ) : ℝ := (4 : ℝ)⁻¹ ^ (j + 1)

private lemma branchFactor_pos (j : ℕ) : 0 < branchFactor j := by
  unfold branchFactor; positivity

private lemma branchFactor_le_quarter (j : ℕ) : branchFactor j ≤ (4 : ℝ)⁻¹ := by
  unfold branchFactor
  calc (4 : ℝ)⁻¹ ^ (j + 1) = (4 : ℝ)⁻¹ ^ j * (4 : ℝ)⁻¹ := pow_succ _ _
    _ ≤ 1 * (4 : ℝ)⁻¹ := mul_le_mul_of_nonneg_right
        (pow_le_one₀ (by norm_num) (by norm_num)) (by norm_num)
    _ = (4 : ℝ)⁻¹ := one_mul _

private noncomputable def wordScale : List ℕ → ℝ
    | [] => 1
    | j :: w => branchFactor j * wordScale w

private lemma wordScale_pos (w : List ℕ) : 0 < wordScale w := by
  induction w with
  | nil => simp [wordScale]
  | cons j w ih => exact mul_pos (branchFactor_pos j) ih

private lemma wordScale_append (u v : List ℕ) :
    wordScale (u ++ v) = wordScale u * wordScale v := by
  induction u with
  | nil => simp [wordScale]
  | cons j u ih => simp [wordScale, ih, mul_assoc]

private lemma wordScale_le_quarter_pow (w : List ℕ) :
    wordScale w ≤ (4 : ℝ)⁻¹ ^ w.length := by
  induction w with
  | nil => simp [wordScale]
    | cons j w ih =>
    simp only [wordScale, List.length_cons, pow_succ']
    exact mul_le_mul (branchFactor_le_quarter j) ih (le_of_lt (wordScale_pos w)) (by norm_num)

private def wordWeight : List ℕ → ℕ
    | [] => 0
    | j :: w => (j + 1) + wordWeight w

private lemma wordScale_eq_pow_weight (w : List ℕ) :
    wordScale w = (4 : ℝ)⁻¹ ^ wordWeight w := by
  induction w with
  | nil => simp [wordScale, wordWeight]
    | cons j w ih =>
    simp only [wordScale, wordWeight, branchFactor, ih, pow_add]

private def seqPrefix (f : ℕ → ℕ) : ℕ → List ℕ
    | 0 => []
    | n + 1 => f 0 :: seqPrefix (fun k => f (k + 1)) n

private lemma seqPrefix_length (f : ℕ → ℕ) (n : ℕ) : (seqPrefix f n).length = n := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih => simp [seqPrefix, ih]

private lemma leafTerm_summable (f : ℕ → ℕ) :
    Summable (fun n : ℕ => wordScale (seqPrefix f n) * dyad0 (f n)) := by
  refine Summable.of_nonneg_of_le (fun n => mul_nonneg (le_of_lt (wordScale_pos _))
      (le_of_lt (dyad0_pos _))) (fun n => ?_)
    (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ (4 : ℝ)⁻¹) (by norm_num))
  calc wordScale (seqPrefix f n) * dyad0 (f n)
      ≤ wordScale (seqPrefix f n) * 1 :=
        mul_le_mul_of_nonneg_left (le_of_lt (dyad0_lt_one _)) (le_of_lt (wordScale_pos _))
    _ = wordScale (seqPrefix f n) := mul_one _
    _ ≤ (4 : ℝ)⁻¹ ^ n := by simpa [seqPrefix_length] using wordScale_le_quarter_pow (seqPrefix f n)

private noncomputable def edgeRootDist : List ℕ → PosUnit → ℝ
    | [], t => t.1
    | j :: w, t => dyad0 j + branchFactor j * edgeRootDist w t

private noncomputable def leafRootDist (f : ℕ → ℕ) : ℝ :=
  ∑' n : ℕ, wordScale (seqPrefix f n) * dyad0 (f n)

private lemma leafRootDist_unfold (f : ℕ → ℕ) :
    leafRootDist f = dyad0 (f 0) + branchFactor (f 0) * leafRootDist (fun k => f (k + 1)) := by
  unfold leafRootDist
  rw [(leafTerm_summable f).tsum_eq_zero_add]
  simp only [seqPrefix, wordScale, one_mul, mul_assoc]
  rw [tsum_mul_left]

private noncomputable def rootDist : TreePt → ℝ
    | TreePt.root => 0
    | TreePt.edge w t => edgeRootDist w t
    | TreePt.leaf f => leafRootDist f

private lemma rootDist_nonneg (p : TreePt) : 0 ≤ rootDist p := by
  cases p with
  | root => exact le_rfl
    | edge w t =>
    induction w with
    | nil => exact le_of_lt t.2.1
    | cons j w ih =>
      simp only [rootDist, edgeRootDist]
      exact add_nonneg (le_of_lt (dyad0_pos j)) (mul_nonneg (le_of_lt (branchFactor_pos j)) ih)
  | leaf f =>
    exact tsum_nonneg fun n =>
      mul_nonneg (le_of_lt (wordScale_pos _)) (le_of_lt (dyad0_pos _))

private lemma rootDist_pos_of_ne_root {p : TreePt} (hp : p ≠ TreePt.root) : 0 < rootDist p := by
  cases p with
  | root => exact False.elim (hp rfl)
    | edge w t =>
    cases w with
    | nil => exact t.2.1
    | cons j w =>
      have hnn : 0 ≤ rootDist (TreePt.edge w t) := rootDist_nonneg _
      simp only [rootDist, edgeRootDist]
      have hmul : 0 ≤ branchFactor j * edgeRootDist w t :=
        mul_nonneg (le_of_lt (branchFactor_pos j)) hnn
      linarith [dyad0_pos j]
  | leaf f =>
    rw [rootDist, leafRootDist_unfold]
    have hnn : 0 ≤ leafRootDist (fun k => f (k + 1)) :=
      rootDist_nonneg (TreePt.leaf (fun k => f (k + 1)))
    have hmul : 0 ≤ branchFactor (f 0) * leafRootDist (fun k => f (k + 1)) :=
      mul_nonneg (le_of_lt (branchFactor_pos _)) hnn
    linarith [dyad0_pos (f 0)]

private lemma rootDist_le (p : TreePt) : rootDist p ≤ 4 / 3 := by
  cases p with
  | root => change (0 : ℝ) ≤ 4 / 3; norm_num
  | edge w t =>
    induction w with
    | nil =>
      have ht : t.1 ≤ 1 := t.2.2
      simp only [rootDist, edgeRootDist]; linarith
    | cons j w ih =>
      simp only [rootDist, edgeRootDist]
      have hj := dyad0_lt_one j
      have hb := branchFactor_le_quarter j
      have hnn : 0 ≤ edgeRootDist w t := rootDist_nonneg (TreePt.edge w t)
      have hmul : branchFactor j * edgeRootDist w t ≤ (4 : ℝ)⁻¹ * (4 / 3) :=
        mul_le_mul hb ih hnn (by norm_num)
      linarith
  | leaf f =>
    have hgeom : HasSum (fun n : ℕ => ((4 : ℝ)⁻¹) ^ n) ((1 - (4 : ℝ)⁻¹)⁻¹) :=
      hasSum_geometric_of_lt_one (by norm_num) (by norm_num)
    have hle := Summable.tsum_le_tsum (fun n => by
      calc wordScale (seqPrefix f n) * dyad0 (f n)
          ≤ wordScale (seqPrefix f n) * 1 :=
            mul_le_mul_of_nonneg_left (le_of_lt (dyad0_lt_one _)) (le_of_lt (wordScale_pos _))
        _ ≤ (4 : ℝ)⁻¹ ^ n := by
            rw [mul_one]
            simpa [seqPrefix_length] using wordScale_le_quarter_pow (seqPrefix f n))
      (leafTerm_summable f) hgeom.summable
    rw [hgeom.tsum_eq] at hle
    exact hle.trans (by norm_num)

/-- Similarity embedding of `TreePt` as the `j`-th child subtree attached at `edge [] (dyad0 j)`. -/
private noncomputable def dyad0Pos (j : ℕ) : PosUnit :=
  ⟨dyad0 j, dyad0_pos j, le_of_lt (dyad0_lt_one j)⟩

private noncomputable def childShift (j : ℕ) : TreePt → TreePt
    | TreePt.root => TreePt.edge [] (dyad0Pos j)
    | TreePt.edge w t => TreePt.edge (j :: w) t
    | TreePt.leaf f => TreePt.leaf (fun n => match n with | 0 => j | k + 1 => f k)

/-- Extraction of the immediate strict child `(j, q)` (`q ≠ root`) of a point off the root edge. -/
private def unchild : TreePt → Option (ℕ × TreePt)
    | TreePt.root => none
    | TreePt.edge [] _ => none
    | TreePt.edge (j :: w) t => some (j, TreePt.edge w t)
    | TreePt.leaf f => some (f 0, TreePt.leaf (fun k => f (k + 1)))

private lemma unchild_ne_root {p q : TreePt} {j : ℕ} (h : unchild p = some (j, q)) :
    q ≠ TreePt.root := by
  cases p with
  | root => cases h
    | edge w t =>
    cases w with
    | nil => cases h
    | cons j' w' =>
      simp only [unchild, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨_, rfl⟩; intro hc; cases hc
  | leaf f =>
    simp only [unchild, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨_, rfl⟩; intro hc; cases hc

private lemma childShift_unchild {p q : TreePt} {j : ℕ} (h : unchild p = some (j, q)) :
    childShift j q = p := by
  cases p with
  | root => cases h
    | edge w t =>
    cases w with
    | nil => cases h
    | cons j' w' =>
      simp only [unchild, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩; rfl
  | leaf f =>
    simp only [unchild, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    simp only [childShift]
    congr 1; ext n; cases n <;> rfl

private lemma unchild_childShift (j : ℕ) {q : TreePt} (hq : q ≠ TreePt.root) :
    unchild (childShift j q) = some (j, q) := by
  cases q with
  | root => exact False.elim (hq rfl)
  | edge w t => rfl
  | leaf f => rfl

private noncomputable def rootProj : TreePt → ℝ
    | TreePt.root => 0
    | TreePt.edge [] t => t.1
    | TreePt.edge (j :: _) _ => dyad0 j
    | TreePt.leaf f => dyad0 (f 0)

private noncomputable def rootHt : TreePt → ℝ
    | TreePt.root => 0
    | TreePt.edge [] _ => 0
    | TreePt.edge (j :: w) t => branchFactor j * rootDist (TreePt.edge w t)
    | TreePt.leaf f => branchFactor (f 0) * rootDist (TreePt.leaf (fun k => f (k + 1)))

private lemma rootDist_eq_proj_add_ht (p : TreePt) : rootDist p = rootProj p + rootHt p := by
  cases p with
  | root => simp [rootDist, rootProj, rootHt]
    | edge w t =>
    cases w with
    | nil => simp [rootDist, edgeRootDist, rootProj, rootHt]
    | cons j w => rfl
  | leaf f => exact leafRootDist_unfold f

private lemma rootProj_nonneg (p : TreePt) : 0 ≤ rootProj p := by
  cases p with
  | root => exact le_rfl
    | edge w t =>
    cases w with
    | nil => exact le_of_lt t.2.1
    | cons j _ => exact le_of_lt (dyad0_pos j)
  | leaf f => exact le_of_lt (dyad0_pos (f 0))

private lemma rootProj_le_one (p : TreePt) : rootProj p ≤ 1 := by
  cases p with
  | root => exact zero_le_one
    | edge w t =>
    cases w with
    | nil => exact t.2.2
    | cons j _ => exact le_of_lt (dyad0_lt_one j)
  | leaf f => exact le_of_lt (dyad0_lt_one (f 0))

private lemma rootHt_nonneg (p : TreePt) : 0 ≤ rootHt p := by
  cases p with
  | root => exact le_rfl
    | edge w t =>
    cases w with
    | nil => exact le_rfl
    | cons j w => exact mul_nonneg (le_of_lt (branchFactor_pos j)) (rootDist_nonneg _)
  | leaf f => exact mul_nonneg (le_of_lt (branchFactor_pos _)) (rootDist_nonneg _)

private lemma rootProj_of_unchild {p q : TreePt} {j : ℕ} (h : unchild p = some (j, q)) :
    rootProj p = dyad0 j := by
  rw [← childShift_unchild h]
  cases q with
  | root => exact False.elim (unchild_ne_root h rfl)
  | edge _ _ => rfl
  | leaf _ => rfl

private lemma rootHt_of_unchild {p q : TreePt} {j : ℕ} (h : unchild p = some (j, q)) :
    rootHt p = branchFactor j * rootDist q := by
  rw [← childShift_unchild h]
  cases q with
  | root => exact False.elim (unchild_ne_root h rfl)
  | edge _ _ => rfl
  | leaf _ => rfl

private lemma rootProj_childShift (j : ℕ) (q : TreePt) :
    rootProj (childShift j q) = dyad0 j := by
  cases q <;> rfl

private lemma rootHt_childShift (j : ℕ) (q : TreePt) :
    rootHt (childShift j q) = branchFactor j * rootDist q := by
  cases q with
  | root => simp [childShift, rootHt, rootDist]
  | edge _ _ => rfl
  | leaf _ => rfl

/-- Finite recursion depth for two distinct points in `TreePt`: length of their shared strict
  child-prefix. -/
private noncomputable def pairDepth (p₁ p₂ : TreePt) : ℕ := by
  classical
  exact
    if hp : p₁ = p₂ then 0
    else match p₁, p₂ with
      | TreePt.edge (j₁ :: w₁) _, TreePt.edge (j₂ :: _) _ => if j₁ = j₂ then w₁.length + 1 else 0
      | TreePt.edge (j₁ :: w₁) _, TreePt.leaf f₂ => if j₁ = f₂ 0 then w₁.length + 1 else 0
      | TreePt.leaf f₁, TreePt.edge (j₂ :: w₂) _ => if f₁ 0 = j₂ then w₂.length + 1 else 0
      | TreePt.leaf f₁, TreePt.leaf f₂ =>
          Nat.find (show ∃ n, f₁ n ≠ f₂ n from Function.ne_iff.mp fun h => hp (congrArg _ h))
      | _, _ => 0

private lemma pairDepth_unchild_lt {p₁ p₂ q₁ q₂ : TreePt} {j : ℕ}
    (hne : p₁ ≠ p₂) (h1 : unchild p₁ = some (j, q₁)) (h2 : unchild p₂ = some (j, q₂)) :
    pairDepth q₁ q₂ < pairDepth p₁ p₂ := by
  classical
  have hqne : q₁ ≠ q₂ := fun h =>
    hne ((childShift_unchild h1).symm.trans ((congrArg (childShift j) h).trans
      (childShift_unchild h2)))
  cases p₁ with
  | root => cases h1
    | edge w₁ t₁ =>
    cases w₁ with
    | nil => cases h1
    | cons j₁ w₁ =>
      simp only [unchild, Option.some.injEq, Prod.mk.injEq] at h1; rcases h1 with ⟨rfl, rfl⟩
      cases p₂ with
      | root => cases h2
      | edge w₂ t₂ =>
        cases w₂ with
        | nil => cases h2
        | cons j₂ w₂ =>
          simp only [unchild, Option.some.injEq, Prod.mk.injEq] at h2
          rcases h2 with ⟨hjj, rfl⟩; subst hjj
          have hrhs : pairDepth (TreePt.edge (j₂ :: w₁) t₁) (TreePt.edge (j₂ :: w₂) t₂) =
              w₁.length + 1 := by
            unfold pairDepth; dsimp only; rw [dif_neg hne]; simp
          rw [hrhs]
          cases w₁ with
          | nil => simp [pairDepth, hqne]
          | cons a₁ w₁' =>
            cases w₂ with
            | nil => simp [pairDepth, hqne]
            | cons a₂ w₂' =>
              simp only [pairDepth, hqne, dite_false, List.length_cons]
              split_ifs <;> omega
      | leaf f₂ =>
        simp only [unchild, Option.some.injEq, Prod.mk.injEq] at h2; rcases h2 with ⟨hjj, rfl⟩
        have hrhs : pairDepth (TreePt.edge (j₁ :: w₁) t₁) (TreePt.leaf f₂) =
            w₁.length + 1 := by
          unfold pairDepth; dsimp only; rw [dif_neg hne]; simp [hjj]
        rw [hrhs]
        cases w₁ with
        | nil => simp [pairDepth, hqne]
        | cons a₁ w₁' =>
          simp only [pairDepth, hqne, dite_false, List.length_cons]
          split_ifs <;> omega
  | leaf f₁ =>
    simp only [unchild, Option.some.injEq, Prod.mk.injEq] at h1; rcases h1 with ⟨rfl, rfl⟩
    cases p₂ with
    | root => cases h2
    | edge w₂ t₂ =>
      cases w₂ with
      | nil => cases h2
      | cons j₂ w₂ =>
        simp only [unchild, Option.some.injEq, Prod.mk.injEq] at h2; rcases h2 with ⟨hjj, rfl⟩
        have hrhs : pairDepth (TreePt.leaf f₁) (TreePt.edge (j₂ :: w₂) t₂) =
            w₂.length + 1 := by
          unfold pairDepth; rw [@dif_neg _ (Classical.propDecidable _) hne]; simp [hjj]
        rw [hrhs]
        cases w₂ with
        | nil => simp [pairDepth, hqne]
        | cons a₂ w₂' =>
          simp only [pairDepth, hqne, dite_false, List.length_cons]
          split_ifs <;> omega
    | leaf f₂ =>
      simp only [unchild, Option.some.injEq, Prod.mk.injEq] at h2; rcases h2 with ⟨hjj, rfl⟩
      have hex1 : ∃ n, f₁ n ≠ f₂ n := Function.ne_iff.mp fun h => hne (congrArg _ h)
      have hex2 : ∃ k, f₁ (k + 1) ≠ f₂ (k + 1) :=
        Function.ne_iff.mp fun h => hqne (congrArg _ h)
      have hrhs : pairDepth (TreePt.leaf f₁) (TreePt.leaf f₂) = Nat.find hex1 := by
        unfold pairDepth; rw [dif_neg hne]
      have hlhs : pairDepth (TreePt.leaf (fun k => f₁ (k + 1)))
          (TreePt.leaf (fun k => f₂ (k + 1))) = Nat.find hex2 := by
        unfold pairDepth; rw [dif_neg hqne]
      rw [hlhs, hrhs]
      let m := Nat.find hex1
      have hm_spec : f₁ m ≠ f₂ m := Nat.find_spec hex1
      have hm_pos : 0 < m := Nat.pos_of_ne_zero fun h0 => hm_spec (h0 ▸ hjj.symm)
      have hle : Nat.find hex2 ≤ m - 1 :=
        Nat.find_min' hex2 (by simpa [Nat.sub_add_cancel hm_pos] using hm_spec)
      omega

/-- Tree metric on `TreePt`, recursing on `pairDepth p₁ p₂`. -/
private noncomputable def treeDist (p₁ p₂ : TreePt) : ℝ := by
  classical
  exact
    if hne : p₁ = p₂ then 0
    else match h1 : unchild p₁, h2 : unchild p₂ with
      | some (j₁, q₁), some (j₂, q₂) =>
          if hj : j₁ = j₂ then branchFactor j₁ * treeDist q₁ q₂
          else rootHt p₁ + |rootProj p₁ - rootProj p₂| + rootHt p₂
      | _, _ => rootHt p₁ + |rootProj p₁ - rootProj p₂| + rootHt p₂
  termination_by pairDepth p₁ p₂
decreasing_by
  subst hj
  exact pairDepth_unchild_lt hne h1 h2

private lemma treeDist_self (p : TreePt) : treeDist p p = 0 := by
  rw [treeDist]; simp

private lemma treeDist_same_unchild {p₁ p₂ q₁ q₂ : TreePt} {j : ℕ}
    (h1 : unchild p₁ = some (j, q₁)) (h2 : unchild p₂ = some (j, q₂)) :
    treeDist p₁ p₂ = branchFactor j * treeDist q₁ q₂ := by
  by_cases hp : p₁ = p₂
  · subst hp
    have hq : q₁ = q₂ := by
      rw [h1] at h2; exact (Prod.mk.inj (Option.some.inj h2)).2
    subst hq
    simp [treeDist_self]
  · classical
    rw [treeDist, dif_neg hp]
    cases hu1 : unchild p₁ with
    | none => rw [h1] at hu1; cases hu1
    | some pr₁ =>
      cases hu2 : unchild p₂ with
      | none => rw [h2] at hu2; cases hu2
      | some pr₂ =>
        rcases pr₁ with ⟨j₁, r₁⟩
        rcases pr₂ with ⟨j₂, r₂⟩
        rcases Prod.mk.inj (Option.some.inj (hu1.symm.trans h1)) with ⟨rfl, rfl⟩
        rcases Prod.mk.inj (Option.some.inj (hu2.symm.trans h2)) with ⟨rfl, rfl⟩
        simp

private lemma treeDist_cross {p₁ p₂ : TreePt}
    (hdiff : ∀ j q₁ q₂, unchild p₁ = some (j, q₁) → unchild p₂ = some (j, q₂) → False) :
    treeDist p₁ p₂ = rootHt p₁ + |rootProj p₁ - rootProj p₂| + rootHt p₂ := by
  by_cases hp : p₁ = p₂
  · subst hp
    cases h : unchild p₁ with
    | none =>
      have h0 : rootHt p₁ = 0 := by
        cases p₁ with
        | root => rfl
        | edge w _ => cases w with | nil => rfl | cons _ _ => cases h
        | leaf _ => cases h
      simp [treeDist_self, h0]
    | some pr => exact False.elim (hdiff pr.1 pr.2 pr.2 h h)
  · rw [treeDist]
    simp only [hp, dite_false]
    cases h1 : unchild p₁ with
    | none => rfl
    | some pr₁ =>
      cases h2 : unchild p₂ with
      | none => rfl
      | some pr₂ =>
        rcases pr₁ with ⟨j₁, q₁⟩
        rcases pr₂ with ⟨j₂, q₂⟩
        have hj : j₁ ≠ j₂ := fun h => by subst h; exact hdiff j₁ q₁ q₂ h1 h2
        simp [hj]

private lemma treeDist_root_left (p : TreePt) : treeDist TreePt.root p = rootDist p := by
  rw [treeDist_cross fun _ _ _ h _ => by cases h]
  rw [rootDist_eq_proj_add_ht]
  have h0h : rootHt TreePt.root = 0 := rfl
  have h0p : rootProj TreePt.root = 0 := rfl
  rw [h0h, h0p, zero_sub, abs_neg, abs_of_nonneg (rootProj_nonneg p), zero_add]

private lemma treeDist_symm (p₁ p₂ : TreePt) : treeDist p₁ p₂ = treeDist p₂ p₁ := by
  by_cases hp : p₁ = p₂
  · subst hp; rfl
  · cases h1 : unchild p₁ with
    | none =>
      rw [treeDist_cross (fun _ _ _ h _ => by rw [h1] at h; cases h),
          treeDist_cross (fun _ _ _ _ h => by rw [h1] at h; cases h), abs_sub_comm]
      ring
    | some pr₁ =>
      cases h2 : unchild p₂ with
      | none =>
        rw [treeDist_cross (fun _ _ _ _ h => by rw [h2] at h; cases h),
            treeDist_cross (fun _ _ _ h _ => by rw [h2] at h; cases h), abs_sub_comm]
        ring
      | some pr₂ =>
        rcases pr₁ with ⟨j₁, q₁⟩
        rcases pr₂ with ⟨j₂, q₂⟩
        by_cases hj : j₁ = j₂
        · subst hj
          have _ := pairDepth_unchild_lt hp h1 h2
          rw [treeDist_same_unchild h1 h2, treeDist_same_unchild h2 h1, treeDist_symm q₁ q₂]
        · rw [treeDist_cross (fun j a b ha hb => by
                rw [h1] at ha; rw [h2] at hb
                exact hj ((Prod.mk.inj (Option.some.inj ha)).1.trans
                  (Prod.mk.inj (Option.some.inj hb)).1.symm)),
              treeDist_cross (fun j a b ha hb => by
                rw [h2] at ha; rw [h1] at hb
                exact hj ((Prod.mk.inj (Option.some.inj hb)).1.trans
                  (Prod.mk.inj (Option.some.inj ha)).1.symm)),
              abs_sub_comm]
          ring
  termination_by pairDepth p₁ p₂

private lemma treeDist_root_right (p : TreePt) : treeDist p TreePt.root = rootDist p := by
  rw [treeDist_symm, treeDist_root_left]

private lemma treeDist_nonneg (p₁ p₂ : TreePt) : 0 ≤ treeDist p₁ p₂ := by
  by_cases hp : p₁ = p₂
  · subst hp; simp [treeDist_self]
  · by_cases hsame : ∃ j q₁ q₂, unchild p₁ = some (j, q₁) ∧ unchild p₂ = some (j, q₂)
    · rcases hsame with ⟨j, q₁, q₂, h1, h2⟩
      have _ := pairDepth_unchild_lt hp h1 h2
      rw [treeDist_same_unchild h1 h2]
      exact mul_nonneg (le_of_lt (branchFactor_pos j)) (treeDist_nonneg q₁ q₂)
    · rw [treeDist_cross fun j q₁ q₂ h1 h2 => hsame ⟨j, q₁, q₂, h1, h2⟩]
      have h1 := rootHt_nonneg p₁
      have h2 := rootHt_nonneg p₂
      have h3 := abs_nonneg (rootProj p₁ - rootProj p₂)
      linarith
  termination_by pairDepth p₁ p₂

private lemma treeDist_eq_zero {p₁ p₂ : TreePt} (h0 : treeDist p₁ p₂ = 0) : p₁ = p₂ := by
  by_contra hp
  by_cases hsame : ∃ j q₁ q₂, unchild p₁ = some (j, q₁) ∧ unchild p₂ = some (j, q₂)
  · rcases hsame with ⟨j, q₁, q₂, h1, h2⟩
    have _ := pairDepth_unchild_lt hp h1 h2
    rw [treeDist_same_unchild h1 h2] at h0
    have hq0 : treeDist q₁ q₂ = 0 :=
      (mul_eq_zero.mp h0).resolve_left (ne_of_gt (branchFactor_pos j))
    have hq : q₁ = q₂ := treeDist_eq_zero hq0
    exact hp ((childShift_unchild h1).symm.trans (hq ▸ childShift_unchild h2))
  · rw [treeDist_cross fun j q₁ q₂ h1 h2 => hsame ⟨j, q₁, q₂, h1, h2⟩] at h0
    have hh1 : rootHt p₁ = 0 := by
      linarith [rootHt_nonneg p₁, rootHt_nonneg p₂, abs_nonneg (rootProj p₁ - rootProj p₂)]
    have hh2 : rootHt p₂ = 0 := by
      linarith [rootHt_nonneg p₁, rootHt_nonneg p₂, abs_nonneg (rootProj p₁ - rootProj p₂)]
    have habs : |rootProj p₁ - rootProj p₂| = 0 := by linarith
    have hpr : rootProj p₁ = rootProj p₂ := sub_eq_zero.mp (abs_eq_zero.mp habs)
    have hnone : ∀ p : TreePt, rootHt p = 0 → unchild p = none := by
      intro p hhp
      cases hu : unchild p with
      | none => rfl
      | some pr =>
        have hpos : 0 < rootHt p := by
          rw [rootHt_of_unchild hu]
          exact mul_pos (branchFactor_pos pr.1) (rootDist_pos_of_ne_root (unchild_ne_root hu))
        linarith
    have hn1 := hnone p₁ hh1
    have hn2 := hnone p₂ hh2
    cases p₁ with
    | root =>
      cases p₂ with
      | root => exact hp rfl
      | edge w₂ t₂ =>
        cases w₂ with
        | nil => linarith [show (0 : ℝ) = t₂.1 from hpr, t₂.2.1]
        | cons _ _ => cases hn2
      | leaf _ => cases hn2
    | edge w₁ t₁ =>
      cases w₁ with
      | nil =>
        cases p₂ with
        | root => linarith [show t₁.1 = (0 : ℝ) from hpr, t₁.2.1]
        | edge w₂ t₂ =>
          cases w₂ with
          | nil => exact hp (congrArg (TreePt.edge []) (Subtype.ext hpr))
          | cons _ _ => cases hn2
        | leaf _ => cases hn2
      | cons _ _ => cases hn1
    | leaf _ => cases hn1
  termination_by pairDepth p₁ p₂

private lemma treeDist_le_root_sum (p₁ p₂ : TreePt) :
    treeDist p₁ p₂ ≤ rootDist p₁ + rootDist p₂ := by
  by_cases hp : p₁ = p₂
  · subst hp; rw [treeDist_self]; linarith [rootDist_nonneg p₁]
  · by_cases hsame : ∃ j q₁ q₂, unchild p₁ = some (j, q₁) ∧ unchild p₂ = some (j, q₂)
    · rcases hsame with ⟨j, q₁, q₂, h1, h2⟩
      have _ := pairDepth_unchild_lt hp h1 h2
      rw [treeDist_same_unchild h1 h2, rootDist_eq_proj_add_ht p₁, rootDist_eq_proj_add_ht p₂,
          rootHt_of_unchild h1, rootHt_of_unchild h2]
      have hmul : branchFactor j * treeDist q₁ q₂ ≤
          branchFactor j * (rootDist q₁ + rootDist q₂) :=
        mul_le_mul_of_nonneg_left (treeDist_le_root_sum q₁ q₂) (le_of_lt (branchFactor_pos j))
      linarith [rootProj_nonneg p₁, rootProj_nonneg p₂]
    · rw [treeDist_cross fun j q₁ q₂ h1 h2 => hsame ⟨j, q₁, q₂, h1, h2⟩,
          rootDist_eq_proj_add_ht p₁, rootDist_eq_proj_add_ht p₂]
      have habs : |rootProj p₁ - rootProj p₂| ≤ rootProj p₁ + rootProj p₂ :=
        abs_le.mpr ⟨by linarith [rootProj_nonneg p₁], by linarith [rootProj_nonneg p₂]⟩
      linarith
  termination_by pairDepth p₁ p₂

private lemma treeDist_root_sub_le (p₁ p₂ : TreePt) :
    rootDist p₁ ≤ treeDist p₁ p₂ + rootDist p₂ := by
  by_cases hp : p₁ = p₂
  · subst hp; rw [treeDist_self]; linarith
  · by_cases hsame : ∃ j q₁ q₂, unchild p₁ = some (j, q₁) ∧ unchild p₂ = some (j, q₂)
    · rcases hsame with ⟨j, q₁, q₂, h1, h2⟩
      have _ := pairDepth_unchild_lt hp h1 h2
      rw [treeDist_same_unchild h1 h2, rootDist_eq_proj_add_ht p₁, rootDist_eq_proj_add_ht p₂,
          rootProj_of_unchild h1, rootProj_of_unchild h2,
          rootHt_of_unchild h1, rootHt_of_unchild h2]
      have hmul : branchFactor j * rootDist q₁ ≤
          branchFactor j * (treeDist q₁ q₂ + rootDist q₂) :=
        mul_le_mul_of_nonneg_left (treeDist_root_sub_le q₁ q₂) (le_of_lt (branchFactor_pos j))
      linarith
    · rw [treeDist_cross fun j q₁ q₂ h1 h2 => hsame ⟨j, q₁, q₂, h1, h2⟩,
          rootDist_eq_proj_add_ht p₁, rootDist_eq_proj_add_ht p₂]
      have habs : rootProj p₁ - rootProj p₂ ≤ |rootProj p₁ - rootProj p₂| := le_abs_self _
      linarith [rootHt_nonneg p₂]
  termination_by pairDepth p₁ p₂

private lemma treeDist_triangle (p₁ p₂ p₃ : TreePt) :
    treeDist p₁ p₃ ≤ treeDist p₁ p₂ + treeDist p₂ p₃ := by
  by_cases h13eq : p₁ = p₃
  · subst h13eq; rw [treeDist_self]; linarith [treeDist_nonneg p₁ p₂, treeDist_nonneg p₂ p₁]
  · by_cases h13 : ∃ j q₁ q₃, unchild p₁ = some (j, q₁) ∧ unchild p₃ = some (j, q₃)
    · rcases h13 with ⟨j, q₁, q₃, hu1, hu3⟩
      by_cases h2 : ∃ q₂, unchild p₂ = some (j, q₂)
      · rcases h2 with ⟨q₂, hu2⟩
        have _ := pairDepth_unchild_lt h13eq hu1 hu3
        rw [treeDist_same_unchild hu1 hu3, treeDist_same_unchild hu1 hu2,
            treeDist_same_unchild hu2 hu3, ← mul_add]
        exact mul_le_mul_of_nonneg_left (treeDist_triangle q₁ q₂ q₃)
          (le_of_lt (branchFactor_pos j))
      · have hc12 := treeDist_cross (p₁ := p₁) (p₂ := p₂) fun j' a b ha hb => by
          rw [hu1] at ha; rcases Prod.mk.inj (Option.some.inj ha) with ⟨rfl, _⟩; exact h2 ⟨b, hb⟩
        have hc23 := treeDist_cross (p₁ := p₂) (p₂ := p₃) fun j' a b ha hb => by
          rw [hu3] at hb; rcases Prod.mk.inj (Option.some.inj hb) with ⟨rfl, _⟩; exact h2 ⟨a, ha⟩
        rw [treeDist_same_unchild hu1 hu3, hc12, hc23, rootHt_of_unchild hu1, rootHt_of_unchild hu3]
        have hle : branchFactor j * treeDist q₁ q₃ ≤
            branchFactor j * (rootDist q₁ + rootDist q₃) :=
          mul_le_mul_of_nonneg_left (treeDist_le_root_sum q₁ q₃) (le_of_lt (branchFactor_pos j))
        linarith [rootHt_nonneg p₂, abs_nonneg (rootProj p₁ - rootProj p₂),
          abs_nonneg (rootProj p₂ - rootProj p₃)]
    · have hc13 := treeDist_cross (p₁ := p₁) (p₂ := p₃)
        fun j a b ha hb => h13 ⟨j, a, b, ha, hb⟩
      by_cases h12 : ∃ j q₁ q₂, unchild p₁ = some (j, q₁) ∧ unchild p₂ = some (j, q₂)
      · rcases h12 with ⟨j, q₁, q₂, hu1, hu2⟩
        have hc23 := treeDist_cross (p₁ := p₂) (p₂ := p₃) fun j' a b ha hb => by
          rw [hu2] at ha; rcases Prod.mk.inj (Option.some.inj ha) with ⟨rfl, _⟩
          exact h13 ⟨j, q₁, b, hu1, hb⟩
        rw [hc13, treeDist_same_unchild hu1 hu2, hc23,
            rootProj_of_unchild hu1, rootProj_of_unchild hu2,
            rootHt_of_unchild hu1, rootHt_of_unchild hu2]
        have hsub : branchFactor j * rootDist q₁ ≤
            branchFactor j * (treeDist q₁ q₂ + rootDist q₂) :=
          mul_le_mul_of_nonneg_left (treeDist_root_sub_le q₁ q₂) (le_of_lt (branchFactor_pos j))
        linarith
      · by_cases h23 : ∃ j q₂ q₃, unchild p₂ = some (j, q₂) ∧ unchild p₃ = some (j, q₃)
        · rcases h23 with ⟨j, q₂, q₃, hu2, hu3⟩
          have hc12 := treeDist_cross (p₁ := p₁) (p₂ := p₂) fun j' a b ha hb => by
            rw [hu2] at hb; rcases Prod.mk.inj (Option.some.inj hb) with ⟨rfl, _⟩
            exact h13 ⟨j, a, q₃, ha, hu3⟩
          rw [hc13, hc12, treeDist_same_unchild hu2 hu3,
              rootProj_of_unchild hu2, rootProj_of_unchild hu3,
              rootHt_of_unchild hu2, rootHt_of_unchild hu3]
          have hsub : branchFactor j * rootDist q₃ ≤
              branchFactor j * (treeDist q₃ q₂ + rootDist q₂) :=
            mul_le_mul_of_nonneg_left (treeDist_root_sub_le q₃ q₂) (le_of_lt (branchFactor_pos j))
          rw [treeDist_symm q₃ q₂] at hsub
          linarith
        · have hc12 := treeDist_cross (p₁ := p₁) (p₂ := p₂)
            fun j a b ha hb => h12 ⟨j, a, b, ha, hb⟩
          have hc23 := treeDist_cross (p₁ := p₂) (p₂ := p₃)
            fun j a b ha hb => h23 ⟨j, a, b, ha, hb⟩
          have habs := abs_sub_le (rootProj p₁) (rootProj p₂) (rootProj p₃)
          linarith [rootHt_nonneg p₂]
  termination_by pairDepth p₁ p₃

private noncomputable instance treeMetricSpace : MetricSpace TreePt where
  dist := treeDist
  dist_self := treeDist_self
  dist_comm := treeDist_symm
  dist_triangle := treeDist_triangle
  eq_of_dist_eq_zero := treeDist_eq_zero

private lemma treeDist_diam_le (p₁ p₂ : TreePt) : dist p₁ p₂ ≤ 8 / 3 :=
  (treeDist_le_root_sum p₁ p₂).trans (by linarith [rootDist_le p₁, rootDist_le p₂])

private lemma treeDist_childShift (j : ℕ) (q₁ q₂ : TreePt) :
    dist (childShift j q₁) (childShift j q₂) = branchFactor j * dist q₁ q₂ := by
  by_cases h1 : q₁ = TreePt.root <;> by_cases h2 : q₂ = TreePt.root
  · subst h1; subst h2; simp [dist_self]
  · subst h1
    change treeDist (TreePt.edge [] (dyad0Pos j)) (childShift j q₂) =
      branchFactor j * treeDist TreePt.root q₂
    rw [treeDist_cross fun _ _ _ h _ => (by cases h), treeDist_root_left,
        rootProj_childShift, rootHt_childShift]
    simp [rootHt, rootProj, dyad0Pos]
  · subst h2
    rw [dist_comm, dist_comm q₁ TreePt.root]
    change treeDist (TreePt.edge [] (dyad0Pos j)) (childShift j q₁) =
      branchFactor j * treeDist TreePt.root q₁
    rw [treeDist_cross fun _ _ _ h _ => (by cases h), treeDist_root_left,
        rootProj_childShift, rootHt_childShift]
    simp [rootHt, rootProj, dyad0Pos]
  · exact treeDist_same_unchild (unchild_childShift j h1) (unchild_childShift j h2)

/-- Iterated subtree similarity embedding at finite word address `w : List ℕ`. -/
private noncomputable def subEmb : List ℕ → TreePt → TreePt
    | [], p => p
    | j :: w, p => childShift j (subEmb w p)

private lemma treeDist_subEmb (w : List ℕ) (q₁ q₂ : TreePt) :
    dist (subEmb w q₁) (subEmb w q₂) = wordScale w * dist q₁ q₂ := by
  induction w with
  | nil => simp [subEmb, wordScale]
  | cons j w ih => simp [subEmb, wordScale, treeDist_childShift, ih, mul_assoc]

private lemma subEmb_continuous (w : List ℕ) : Continuous (subEmb w) :=
  Metric.continuous_iff.mpr fun q ε hε =>
    ⟨ε / wordScale w, div_pos hε (wordScale_pos w), fun q' hq' => by
      rw [treeDist_subEmb]
      have := (lt_div_iff₀ (wordScale_pos w)).mp hq'
      linarith [mul_comm (dist q' q) (wordScale w)]⟩

private lemma subEmb_injective (w : List ℕ) : Function.Injective (subEmb w) := by
  intro q₁ q₂ h
  have hd : dist (subEmb w q₁) (subEmb w q₂) = 0 := by rw [h, dist_self]
  rw [treeDist_subEmb] at hd
  exact eq_of_dist_eq_zero ((mul_eq_zero.mp hd).resolve_left (ne_of_gt (wordScale_pos w)))

private lemma subEmb_edge (u v : List ℕ) (t : PosUnit) :
    subEmb u (TreePt.edge v t) = TreePt.edge (u ++ v) t := by
  induction u with
  | nil => rfl
  | cons j u ih => simp [subEmb, ih, childShift]

private def prependSeq : List ℕ → (ℕ → ℕ) → ℕ → ℕ
    | [], f, n => f n
    | j :: _, _, 0 => j
    | _ :: u, f, k + 1 => prependSeq u f k

private lemma subEmb_leaf (u : List ℕ) (f : ℕ → ℕ) :
    subEmb u (TreePt.leaf f) = TreePt.leaf (prependSeq u f) := by
  induction u with
  | nil => rfl
  | cons j u ih =>
    simp only [subEmb, ih, childShift]
    congr 1; ext n; cases n <;> rfl

private lemma subEmb_cons_root (w : List ℕ) (j : ℕ) :
    subEmb (w ++ [j]) TreePt.root = TreePt.edge w (dyad0Pos j) := by
  induction w with
  | nil => rfl
  | cons a w ih => simp [subEmb, ih, childShift]

private lemma treeDist_edge_same (w : List ℕ) (t₁ t₂ : PosUnit) :
    dist (TreePt.edge w t₁) (TreePt.edge w t₂) = wordScale w * |t₁.1 - t₂.1| := by
  have he1 : TreePt.edge w t₁ = subEmb w (TreePt.edge [] t₁) := by rw [subEmb_edge, List.append_nil]
  have he2 : TreePt.edge w t₂ = subEmb w (TreePt.edge [] t₂) := by rw [subEmb_edge, List.append_nil]
  rw [he1, he2, treeDist_subEmb]
  congr 1
  change treeDist (TreePt.edge [] t₁) (TreePt.edge [] t₂) = |t₁.1 - t₂.1|
  rw [treeDist_cross (fun _ _ _ h _ => by cases h)]
  have h1 : rootHt (TreePt.edge [] t₁) = 0 := rfl
  have h2 : rootHt (TreePt.edge [] t₂) = 0 := rfl
  have h3 : rootProj (TreePt.edge [] t₁) = t₁.1 := rfl
  have h4 : rootProj (TreePt.edge [] t₂) = t₂.1 := rfl
  rw [h1, h2, h3, h4, zero_add, add_zero]

/-- Root-edge embedding `[0, 1] → TreePt` along an address `w` (from `subEmb w root` to
  `edge w 1`). -/
private noncomputable def rootArc (x : UnitI) : TreePt :=
  if hx : x.1 = 0 then TreePt.root
  else TreePt.edge [] ⟨x.1, lt_of_le_of_ne x.2.1 (Ne.symm hx), x.2.2⟩

private lemma rootArc_zero : rootArc unitZero = TreePt.root := dif_pos rfl

private lemma rootArc_pos (x : UnitI) (hx : 0 < x.1) :
    rootArc x = TreePt.edge [] ⟨x.1, hx, x.2.2⟩ := dif_neg (ne_of_gt hx)

private lemma rootArc_isometry (x y : UnitI) :
    dist (rootArc x) (rootArc y) = |x.1 - y.1| := by
  by_cases hx : x.1 = 0 <;> by_cases hy : y.1 = 0
  · simp [rootArc, hx, hy]
  · simp only [rootArc, hx, hy, dite_true, dite_false]
    change treeDist TreePt.root _ = _
    rw [treeDist_root_left]
    simp [rootDist, edgeRootDist, abs_of_nonneg y.2.1]
  · simp only [rootArc, hx, hy, dite_true, dite_false]
    change treeDist _ TreePt.root = _
    rw [treeDist_root_right]
    simp [rootDist, edgeRootDist, abs_of_nonneg x.2.1]
  · simp only [rootArc, hx, hy, dite_false]
    simpa [wordScale] using treeDist_edge_same []
      ⟨x.1, lt_of_le_of_ne x.2.1 (Ne.symm hx), x.2.2⟩
      ⟨y.1, lt_of_le_of_ne y.2.1 (Ne.symm hy), y.2.2⟩

private lemma rootArc_continuous : Continuous rootArc :=
  Metric.continuous_iff.mpr fun x ε hε =>
    ⟨ε, hε, fun y hy => by rwa [rootArc_isometry]⟩

/-- Open balls around `TreePt.root` are connected (each point connects to `TreePt.root` by a
  chain of rootward edge segments along which `rootDist` is strictly decreasing). -/
private lemma tree_rootBall_connected (r : ℝ) (hr : 0 < r) :
    IsConnected {p : TreePt | dist TreePt.root p < r} := by
  let B : Set TreePt := {p | dist TreePt.root p < r}
  have hrootB : TreePt.root ∈ B := by simpa [B] using hr
  have hfin_join : ∀ (n : ℕ) (w : List ℕ), w.length = n → ∀ t : PosUnit,
      TreePt.edge w t ∈ B →
      ∃ C : Set TreePt, C ⊆ B ∧ TreePt.root ∈ C ∧ TreePt.edge w t ∈ C ∧ IsPreconnected C := by
    intro n
    induction n with
    | zero =>
      intro w hw t hpt
      cases w with
      | nil =>
        let seg : Set TreePt := rootArc '' {x : UnitI | x.1 ≤ t.1}
        have himg : Subtype.val '' {x : UnitI | x.1 ≤ t.1} = Set.Icc (0 : ℝ) t.1 := by
          ext s
          exact ⟨fun ⟨x, hx, hxs⟩ => ⟨hxs ▸ x.2.1, hxs ▸ hx⟩,
            fun ⟨hs0, hst⟩ => ⟨⟨s, hs0, hst.trans t.2.2⟩, hst, rfl⟩⟩
        have hpre : IsPreconnected seg :=
          (Topology.IsInducing.subtypeVal.isPreconnected_image.mp
            (himg ▸ isPreconnected_Icc)).image rootArc rootArc_continuous.continuousOn
        have hpr : t.1 < r := by
          simpa [B, dist, treeDist_root_left, rootDist, edgeRootDist] using hpt
        have hsubB : seg ⊆ B := by
          rintro _ ⟨x, hx, rfl⟩
          have hd := rootArc_isometry unitZero x
          rw [rootArc_zero] at hd
          change dist TreePt.root (rootArc x) < r
          rw [hd]; have h0 : (unitZero : UnitI).1 = 0 := rfl
          rw [h0, zero_sub, abs_neg, abs_of_nonneg x.2.1]; exact hx.trans_lt hpr
        exact ⟨seg, hsubB, ⟨unitZero, le_of_lt t.2.1, rootArc_zero⟩,
          ⟨⟨t.1, le_of_lt t.2.1, t.2.2⟩, show t.1 ≤ t.1 from le_rfl, rootArc_pos _ t.2.1⟩, hpre⟩
      | cons _ _ => cases hw
    | succ k ih =>
      intro w hw t hpt
      have hne : w ≠ [] := by intro h; simp [h] at hw
      let w' : List ℕ := w.dropLast
      let j : ℕ := w.getLast hne
      have hw_eq : w = w' ++ [j] := (List.dropLast_append_getLast hne).symm
      have hw'_len : w'.length = k := by simp [w', hw]
      have hroot_dist : ∀ u : List ℕ, ∀ x : UnitI,
          rootDist (subEmb (u ++ [j]) (rootArc x)) =
            rootDist (TreePt.edge u (dyad0Pos j)) + wordScale (u ++ [j]) * x.1 := by
        intro u x
        induction u with
        | nil =>
          by_cases hx : x.1 = 0
          · have hra : rootArc x = TreePt.root := dif_pos hx
            simp [subEmb, hra, hx, childShift, rootDist, edgeRootDist]
          · have hra := rootArc_pos x (lt_of_le_of_ne x.2.1 (Ne.symm hx))
            change rootDist (childShift j (rootArc x)) =
              dyad0 j + (branchFactor j * 1) * x.1
            rw [hra, mul_one]; rfl
        | cons a u ihu =>
          have hstep : subEmb ((a :: u) ++ [j]) (rootArc x) =
              childShift a (subEmb (u ++ [j]) (rootArc x)) := rfl
          rw [hstep]
          have hrd : rootDist (childShift a (subEmb (u ++ [j]) (rootArc x))) =
              dyad0 a + branchFactor a * rootDist (subEmb (u ++ [j]) (rootArc x)) := by
            rw [rootDist_eq_proj_add_ht, rootProj_childShift, rootHt_childShift]
          rw [hrd, ihu]
          simp only [rootDist, edgeRootDist, List.cons_append, wordScale]
          ring
      have hpt_dist : rootDist (TreePt.edge w t) < r := by
        simpa [B, dist, treeDist_root_left] using hpt
      have hpt_eq : TreePt.edge w t =
          subEmb (w' ++ [j]) (rootArc ⟨t.1, le_of_lt t.2.1, t.2.2⟩) := by
        have hra : rootArc ⟨t.1, le_of_lt t.2.1, t.2.2⟩ = TreePt.edge [] t :=
          dif_neg (ne_of_gt t.2.1)
        rw [hw_eq, hra, subEmb_edge, List.append_nil]
      have hparB : TreePt.edge w' (dyad0Pos j) ∈ B := by
        change treeDist TreePt.root _ < r
        rw [treeDist_root_left]
        have h1 := hroot_dist w' ⟨t.1, le_of_lt t.2.1, t.2.2⟩
        rw [← hpt_eq] at h1
        have hpos : 0 < wordScale (w' ++ [j]) * t.1 :=
          mul_pos (wordScale_pos _) t.2.1
        linarith
      rcases ih w' hw'_len (dyad0Pos j) hparB with ⟨C₀, hC₀B, hrC₀, hpC₀, hC₀pre⟩
      let seg : Set TreePt := (subEmb (w' ++ [j]) ∘ rootArc) '' {x : UnitI | x.1 ≤ t.1}
      have himg : Subtype.val '' {x : UnitI | x.1 ≤ t.1} = Set.Icc (0 : ℝ) t.1 := by
        ext s
        exact ⟨fun ⟨x, hx, hxs⟩ => ⟨hxs ▸ x.2.1, hxs ▸ hx⟩,
          fun ⟨hs0, hst⟩ => ⟨⟨s, hs0, hst.trans t.2.2⟩, hst, rfl⟩⟩
      have hseg_pre : IsPreconnected seg :=
        (Topology.IsInducing.subtypeVal.isPreconnected_image.mp (himg ▸ isPreconnected_Icc)).image
          _ ((subEmb_continuous _).comp rootArc_continuous).continuousOn
      have hseg_sub : seg ⊆ B := by
        rintro _ ⟨x, hx, rfl⟩
        change treeDist TreePt.root _ < r
        rw [treeDist_root_left, Function.comp_apply, hroot_dist]
        have h1 := hroot_dist w' ⟨t.1, le_of_lt t.2.1, t.2.2⟩
        rw [← hpt_eq] at h1
        have hle : wordScale (w' ++ [j]) * x.1 ≤ wordScale (w' ++ [j]) * t.1 :=
          mul_le_mul_of_nonneg_left hx (le_of_lt (wordScale_pos _))
        linarith
      have hmeet : (C₀ ∩ seg).Nonempty :=
        ⟨TreePt.edge w' (dyad0Pos j), hpC₀,
          ⟨unitZero, le_of_lt t.2.1, by
            simp [Function.comp, rootArc, unitZero, subEmb_cons_root]⟩⟩
      exact ⟨C₀ ∪ seg, Set.union_subset hC₀B hseg_sub, Or.inl hrC₀,
        Or.inr ⟨⟨t.1, le_of_lt t.2.1, t.2.2⟩, show t.1 ≤ t.1 from le_rfl, hpt_eq.symm⟩,
        hC₀pre.union' hmeet hseg_pre⟩
  let E : Set TreePt := {p ∈ B | ∃ C ⊆ B, TreePt.root ∈ C ∧ p ∈ C ∧ IsPreconnected C}
  have hrE : TreePt.root ∈ E :=
    ⟨hrootB, {TreePt.root}, by simpa using hrootB, rfl, rfl, isPreconnected_singleton⟩
  have hE_pre : IsPreconnected E := by
    refine isPreconnected_of_forall_pair fun p₁ hp₁ p₂ hp₂ => ?_
    rcases hp₁.2 with ⟨C₁, hC₁B, hr₁, hp₁C, hC₁p⟩
    rcases hp₂.2 with ⟨C₂, hC₂B, hr₂, hp₂C, hC₂p⟩
    have hC₁E : C₁ ⊆ E := fun q hq => ⟨hC₁B hq, C₁, hC₁B, hr₁, hq, hC₁p⟩
    have hC₂E : C₂ ⊆ E := fun q hq => ⟨hC₂B hq, C₂, hC₂B, hr₂, hq, hC₂p⟩
    exact ⟨C₁ ∪ C₂, Set.union_subset hC₁E hC₂E, Or.inl hp₁C, Or.inr hp₂C,
      hC₁p.union' ⟨TreePt.root, hr₁, hr₂⟩ hC₂p⟩
  have hEB : E ⊆ B := fun _ h => h.1
  have hBcl : B ⊆ closure E := by
    intro p hpB
    cases p with
    | root => exact subset_closure hrE
    | edge w t =>
      exact subset_closure ⟨hpB, hfin_join w.length w rfl t hpB⟩
    | leaf f =>
      rw [Metric.mem_closure_iff]
      intro ε hε
      obtain ⟨n, hn⟩ : ∃ n : ℕ, (4 / 3 : ℝ) * (4 : ℝ)⁻¹ ^ n < ε := by
        have htend : Filter.Tendsto (fun n : ℕ => (4 / 3 : ℝ) * (4 : ℝ)⁻¹ ^ n) Filter.atTop
            (nhds ((4 / 3 : ℝ) * 0)) :=
          (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_mul _
        rw [mul_zero] at htend
        exact ((tendsto_order.mp htend).2 ε hε).exists
      let q : TreePt := TreePt.edge (seqPrefix f n) (dyad0Pos (f n))
      have hleaf_eq : ∀ (g : ℕ → ℕ) (m : ℕ),
          ∃ g' : ℕ → ℕ, g' 0 = g m ∧ TreePt.leaf g = subEmb (seqPrefix g m) (TreePt.leaf g') := by
        intro g m
        induction m generalizing g with
        | zero => exact ⟨g, rfl, rfl⟩
        | succ m ih =>
          rcases ih (fun k => g (k + 1)) with ⟨g', hg'0, hgeq⟩
          refine ⟨g', hg'0, ?_⟩
          simp only [seqPrefix, subEmb, ← hgeq, childShift]
          congr 1; ext k; cases k <;> rfl
      rcases hleaf_eq f n with ⟨g', hg'0, hfeq⟩
      have hqeq : q = subEmb (seqPrefix f n) (childShift (g' 0) TreePt.root) := by
        simp [q, hg'0, childShift, subEmb_edge]
      have hfeq' : TreePt.leaf f =
          subEmb (seqPrefix f n) (childShift (g' 0) (TreePt.leaf (fun k => g' (k + 1)))) := by
        rw [hfeq]
        congr 1
        simp only [childShift]; congr 1; ext k; cases k <;> rfl
      have hdist_fq : dist (TreePt.leaf f) q < ε := by
        rw [hfeq', hqeq, treeDist_subEmb, treeDist_childShift, dist_comm _ TreePt.root]
        change wordScale (seqPrefix f n) * (branchFactor (g' 0) *
          treeDist TreePt.root (TreePt.leaf (fun k => g' (k + 1)))) < ε
        rw [treeDist_root_left]
        have hws : wordScale (seqPrefix f n) ≤ (4 : ℝ)⁻¹ ^ n := by
          simpa [seqPrefix_length] using wordScale_le_quarter_pow (seqPrefix f n)
        have hbf : branchFactor (g' 0) ≤ 1 := (branchFactor_le_quarter _).trans (by norm_num)
        have hrd : rootDist (TreePt.leaf (fun k => g' (k + 1))) ≤ 4 / 3 := rootDist_le _
        have hprod : branchFactor (g' 0) * rootDist (TreePt.leaf (fun k => g' (k + 1))) ≤ 4 / 3 :=
          (mul_le_mul hbf hrd (rootDist_nonneg _) zero_le_one).trans (by norm_num)
        have htot : wordScale (seqPrefix f n) *
            (branchFactor (g' 0) * rootDist (TreePt.leaf (fun k => g' (k + 1)))) ≤
            (4 / 3 : ℝ) * (4 : ℝ)⁻¹ ^ n := by
          calc _ ≤ (4 : ℝ)⁻¹ ^ n * (4 / 3) :=
                mul_le_mul hws hprod (mul_nonneg (le_of_lt (branchFactor_pos _))
                  (rootDist_nonneg _)) (by positivity)
            _ = (4 / 3 : ℝ) * (4 : ℝ)⁻¹ ^ n := mul_comm _ _
        exact htot.trans_lt hn
      have hq_le : rootDist q ≤ rootDist (TreePt.leaf f) := by
        have hmono : ∀ (u : List ℕ) (a : ℕ) (p : TreePt),
            rootDist (subEmb u (childShift a TreePt.root)) ≤
              rootDist (subEmb u (childShift a p)) := by
          intro u a p
          induction u with
          | nil =>
            rw [subEmb, subEmb, rootDist_eq_proj_add_ht, rootDist_eq_proj_add_ht,
              rootProj_childShift, rootHt_childShift, rootProj_childShift, rootHt_childShift]
            have hr0 : rootDist TreePt.root = 0 := rfl
            rw [hr0, mul_zero, add_zero]
            linarith [mul_nonneg (le_of_lt (branchFactor_pos a)) (rootDist_nonneg p)]
          | cons b u ihu =>
            rw [subEmb, subEmb, rootDist_eq_proj_add_ht, rootDist_eq_proj_add_ht,
              rootProj_childShift, rootHt_childShift, rootProj_childShift, rootHt_childShift]
            exact add_le_add_right
              (mul_le_mul_of_nonneg_left ihu (le_of_lt (branchFactor_pos b))) _
        rw [hqeq, hfeq']
        exact hmono (seqPrefix f n) (g' 0) (TreePt.leaf (fun k => g' (k + 1)))
      have hqB : q ∈ B := by
        change treeDist TreePt.root q < r
        rw [treeDist_root_left]
        have hfB : rootDist (TreePt.leaf f) < r := by
          simpa [B, dist, treeDist_root_left] using hpB
        exact hq_le.trans_lt hfB
      exact ⟨q, ⟨hqB, hfin_join _ _ rfl _ hqB⟩, hdist_fq⟩
  exact ⟨⟨TreePt.root, hrootB⟩, hE_pre.subset_closure hEB hBcl⟩

private instance treeConnectedSpace : ConnectedSpace TreePt := by
  rw [connectedSpace_iff_univ]
  have heq : (Set.univ : Set TreePt) = {p : TreePt | dist TreePt.root p < 3} := by
    ext p
    simp only [Set.mem_univ, true_iff]
    exact (treeDist_diam_le TreePt.root p).trans_lt (by norm_num)
  rw [heq]
  exact tree_rootBall_connected 3 (by norm_num)

/-- Convexity of rootward geodesics in `TreePt`: for every `c` and `edge w t`, a preconnected
  subset joins `root` and `edge w t` inside the closed ball of radius
`max (dist root c) (dist (edge w t) c)` around `c`. -/
private lemma tree_exists_root_geodesic (c : TreePt) :
    ∀ (n : ℕ) (w : List ℕ), w.length = n → ∀ t : PosUnit,
      ∃ C : Set TreePt,
        (∀ z ∈ C, dist z c ≤ max (dist TreePt.root c) (dist (TreePt.edge w t) c)) ∧
        TreePt.root ∈ C ∧ TreePt.edge w t ∈ C ∧ IsPreconnected C := by
  have hconvex_seg : ∀ (w : List ℕ) (x₁ x₂ x : UnitI),
      x₁.1 ≤ x.1 → x.1 ≤ x₂.1 →
      dist (subEmb w (rootArc x)) c ≤
        max (dist (subEmb w (rootArc x₁)) c) (dist (subEmb w (rootArc x₂)) c) := by
    intro w x₁ x₂ x hx1 hx2
    induction w generalizing c with
    | nil =>
      simp only [subEmb]
      have hreal : ∀ (a : ℝ) (h : ℝ), 0 ≤ h →
          |x.1 - a| + h ≤ max (|x₁.1 - a| + h) (|x₂.1 - a| + h) := by
        intro a h _
        by_cases hxa : x.1 ≤ a
        · apply le_max_of_le_left
          rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
          linarith
        · apply le_max_of_le_right
          rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
          linarith
      have hform : ∀ y : UnitI, dist (rootArc y) c = |y.1 - rootProj c| + rootHt c := by
        intro y
        change treeDist (rootArc y) c = _
        have hn : unchild (rootArc y) = none := by
          unfold rootArc; split_ifs <;> rfl
        rw [treeDist_cross (fun _ _ _ h _ => by rw [hn] at h; cases h)]
        have hh : rootHt (rootArc y) = 0 := by
          unfold rootArc; split_ifs <;> rfl
        have hp : rootProj (rootArc y) = y.1 := by
          unfold rootArc; split_ifs with hy
          · exact hy.symm
          · rfl
        rw [hh, hp, zero_add]
      rw [hform x, hform x₁, hform x₂]
      exact hreal (rootProj c) (rootHt c) (rootHt_nonneg c)
    | cons j w ih =>
      simp only [subEmb]
      by_cases hc : ∃ qc, unchild c = some (j, qc)
      · rcases hc with ⟨qc, huc⟩
        rw [← childShift_unchild huc, treeDist_childShift, treeDist_childShift,
            treeDist_childShift, ← mul_max_of_nonneg _ _ (le_of_lt (branchFactor_pos j))]
        exact mul_le_mul_of_nonneg_left (ih qc) (le_of_lt (branchFactor_pos j))
      · have hform : ∀ y : UnitI,
            dist (childShift j (subEmb w (rootArc y))) c =
              branchFactor j * dist (subEmb w (rootArc y)) TreePt.root +
                (|dyad0 j - rootProj c| + rootHt c) := by
          intro y
          change treeDist (childShift j (subEmb w (rootArc y))) c = _
          rw [treeDist_cross (fun j' a b ha hb => by
            by_cases h0 : subEmb w (rootArc y) = TreePt.root
            · rw [h0] at ha; cases ha
            · rw [unchild_childShift j h0] at ha
              rcases Prod.mk.inj (Option.some.inj ha) with ⟨rfl, _⟩
              exact hc ⟨b, hb⟩)]
          rw [rootProj_childShift, rootHt_childShift, ← treeDist_root_right]
          have hd : treeDist (subEmb w (rootArc y)) TreePt.root =
              dist (subEmb w (rootArc y)) TreePt.root := rfl
          rw [hd]; ring
        rw [hform x, hform x₁, hform x₂]
        have hih := ih TreePt.root
        have hmul : branchFactor j * dist (subEmb w (rootArc x)) TreePt.root ≤
            max (branchFactor j * dist (subEmb w (rootArc x₁)) TreePt.root)
                (branchFactor j * dist (subEmb w (rootArc x₂)) TreePt.root) := by
          rw [← mul_max_of_nonneg _ _ (le_of_lt (branchFactor_pos j))]
          exact mul_le_mul_of_nonneg_left hih (le_of_lt (branchFactor_pos j))
        rcases le_max_iff.mp hmul with h1 | h2
        · exact le_max_of_le_left (by linarith)
        · exact le_max_of_le_right (by linarith)
  intro n
  induction n with
  | zero =>
    intro w hw t
    cases w with
    | nil =>
      let xt : UnitI := ⟨t.1, le_of_lt t.2.1, t.2.2⟩
      let seg : Set TreePt := rootArc '' {x : UnitI | x.1 ≤ t.1}
      have himg : Subtype.val '' {x : UnitI | x.1 ≤ t.1} = Set.Icc (0 : ℝ) t.1 := by
        ext s
        exact ⟨fun ⟨x, hx, hxs⟩ => ⟨hxs ▸ x.2.1, hxs ▸ hx⟩,
          fun ⟨hs0, hst⟩ => ⟨⟨s, hs0, hst.trans t.2.2⟩, hst, rfl⟩⟩
      have hpre : IsPreconnected seg :=
        (Topology.IsInducing.subtypeVal.isPreconnected_image.mp
          (himg ▸ isPreconnected_Icc)).image rootArc rootArc_continuous.continuousOn
      refine ⟨seg, ?_, ⟨unitZero, le_of_lt t.2.1, by simp [rootArc, unitZero]⟩,
        ⟨xt, show t.1 ≤ t.1 from le_rfl, rootArc_pos xt t.2.1⟩, hpre⟩
      rintro _ ⟨x, hx, rfl⟩
      have hcv := hconvex_seg [] unitZero xt x x.2.1 hx
      rw [subEmb, subEmb, subEmb, rootArc_zero, rootArc_pos xt t.2.1] at hcv
      exact hcv
    | cons _ _ => cases hw
  | succ k ih =>
    intro w hw t
    have hne : w ≠ [] := fun h => by simp [h] at hw
    let w' : List ℕ := w.dropLast
    let j : ℕ := w.getLast hne
    have hw_eq : w = w' ++ [j] := (List.dropLast_append_getLast hne).symm
    have hw'_len : w'.length = k := by simp [w', hw]
    -- Check that the branch point `b = edge w' (dyad0Pos j)` also has
    -- `dist b c ≤ max (dist root c) (dist (edge w t) c)`!
    have hbranch_le : ∀ (u : List ℕ) (a : ℕ) (q : TreePt) (c₀ : TreePt),
        dist (subEmb u (childShift a TreePt.root)) c₀ ≤
          max (dist (subEmb u TreePt.root) c₀) (dist (subEmb u (childShift a q)) c₀) := by
      intro u a q c₀
      induction u generalizing c₀ with
      | nil =>
        simp only [subEmb]
        by_cases hc₀ : ∃ qc, unchild c₀ = some (a, qc)
        · rcases hc₀ with ⟨qc, huc⟩
          apply le_max_of_le_left
          rw [← childShift_unchild huc, treeDist_childShift]
          change branchFactor a * treeDist TreePt.root qc ≤
            treeDist TreePt.root (childShift a qc)
          rw [treeDist_root_left, treeDist_root_left,
              rootDist_eq_proj_add_ht (childShift a qc),
              rootProj_childShift, rootHt_childShift]
          linarith [dyad0_pos a]
        · apply le_max_of_le_right
          change treeDist (TreePt.edge [] (dyad0Pos a)) c₀ ≤ treeDist (childShift a q) c₀
          rw [treeDist_cross fun _ _ _ h _ => (by cases h),
              treeDist_cross fun j' x y hx hy => by
                by_cases hq0 : q = TreePt.root
                · simp [hq0, childShift, unchild] at hx
                · rw [unchild_childShift a hq0] at hx
                  rcases Prod.mk.inj (Option.some.inj hx) with ⟨rfl, _⟩
                  exact hc₀ ⟨y, hy⟩]
          rw [rootProj_childShift, rootHt_childShift]
          simp only [rootHt, rootProj, dyad0Pos, zero_add]
          linarith [mul_nonneg (le_of_lt (branchFactor_pos a)) (rootDist_nonneg q)]
      | cons b u ihu =>
        simp only [subEmb]
        by_cases hc₀ : ∃ qc, unchild c₀ = some (b, qc)
        · rcases hc₀ with ⟨qc, huc⟩
          rw [← childShift_unchild huc, treeDist_childShift, treeDist_childShift,
              treeDist_childShift, ← mul_max_of_nonneg _ _ (le_of_lt (branchFactor_pos b))]
          exact mul_le_mul_of_nonneg_left (ihu qc) (le_of_lt (branchFactor_pos b))
        · have hform : ∀ z : TreePt, dist (childShift b z) c₀ =
              branchFactor b * dist z TreePt.root + (|dyad0 b - rootProj c₀| + rootHt c₀) := by
            intro z
            change treeDist (childShift b z) c₀ = _
            rw [treeDist_cross (fun j' x y hx hy => by
              by_cases hz : z = TreePt.root
              · simp [hz, childShift, unchild] at hx
              · rw [unchild_childShift b hz] at hx
                rcases Prod.mk.inj (Option.some.inj hx) with ⟨rfl, _⟩
                exact hc₀ ⟨y, hy⟩)]
            rw [rootProj_childShift, rootHt_childShift, ← treeDist_root_right]
            have hdz : treeDist z TreePt.root = dist z TreePt.root := rfl
            rw [hdz]; ring
          rw [hform, hform, hform]
          have hm := mul_le_mul_of_nonneg_left (ihu TreePt.root)
            (le_of_lt (branchFactor_pos b))
          rw [mul_max_of_nonneg _ _ (le_of_lt (branchFactor_pos b))] at hm
          rcases le_max_iff.mp hm with h1 | h2
          · exact le_max_of_le_left (by linarith)
          · exact le_max_of_le_right (by linarith)
    let xt : UnitI := ⟨t.1, le_of_lt t.2.1, t.2.2⟩
    have hpt_eq : TreePt.edge w t = subEmb (w' ++ [j]) (rootArc xt) := by
      have hra : rootArc xt = TreePt.edge [] t := dif_neg (ne_of_gt t.2.1)
      rw [hw_eq, hra, subEmb_edge, List.append_nil]
    have hbr_eq : TreePt.edge w' (dyad0Pos j) = subEmb w' (childShift j TreePt.root) := by
      rw [← subEmb_cons_root w' j]
      clear hw_eq; induction w' with
      | nil => rfl
      | cons a u ihu => simp [subEmb, ihu]
    have hpt_eq2 : TreePt.edge w t = subEmb w' (childShift j (rootArc xt)) := by
      rw [hpt_eq]
      clear hw_eq; induction w' with
      | nil => rfl
      | cons a u ihu => simp [subEmb, ihu]
    have hbr_bound : dist (TreePt.edge w' (dyad0Pos j)) c ≤
        max (dist TreePt.root c) (dist (TreePt.edge w t) c) := by
      have hstep : ∀ (m : ℕ) (u : List ℕ), u.length = m → ∀ (a : ℕ) (q : TreePt),
          dist (subEmb u (childShift a TreePt.root)) c ≤
            max (dist TreePt.root c) (dist (subEmb u (childShift a q)) c) := by
        intro m
        induction m with
        | zero =>
          intro u hu a q
          cases u with
          | nil => simpa [subEmb] using hbranch_le [] a q c
          | cons _ _ => cases hu
        | succ m' ihm =>
          intro u hu a q
          have hune : u ≠ [] := fun h => by simp [h] at hu
          let u' := u.dropLast
          let b := u.getLast hune
          have hueq : u = u' ++ [b] := (List.dropLast_append_getLast hune).symm
          have h1 := hbranch_le u a q c
          have hcat : ∀ z, subEmb (u' ++ [b]) z = subEmb u' (childShift b z) := by
            intro z; induction u' with
            | nil => rfl
            | cons d v ihv => simp [subEmb, ihv]
          have h2 : dist (subEmb u TreePt.root) c ≤
              max (dist TreePt.root c) (dist (subEmb u (childShift a q)) c) := by
            rw [hueq, hcat TreePt.root, hcat (childShift a q)]
            exact ihm u' (by simp [u', hu]) b (childShift a q)
          exact h1.trans (max_le h2 (le_max_right _ _))
      rw [hbr_eq, hpt_eq2]
      exact hstep w'.length w' rfl j (rootArc xt)
    rcases ih w' hw'_len (dyad0Pos j) with ⟨C₀, hC₀le, hrC₀, hbrC₀, hC₀pre⟩
    let seg : Set TreePt := (subEmb (w' ++ [j]) ∘ rootArc) '' {x : UnitI | x.1 ≤ t.1}
    have himg : Subtype.val '' {x : UnitI | x.1 ≤ t.1} = Set.Icc (0 : ℝ) t.1 := by
      ext s
      exact ⟨fun ⟨x, hx, hxs⟩ => ⟨hxs ▸ x.2.1, hxs ▸ hx⟩,
        fun ⟨hs0, hst⟩ => ⟨⟨s, hs0, hst.trans t.2.2⟩, hst, rfl⟩⟩
    have hseg_pre : IsPreconnected seg :=
      (Topology.IsInducing.subtypeVal.isPreconnected_image.mp (himg ▸ isPreconnected_Icc)).image
        _ ((subEmb_continuous _).comp rootArc_continuous).continuousOn
    have hseg_le : ∀ z ∈ seg,
        dist z c ≤ max (dist TreePt.root c) (dist (TreePt.edge w t) c) := by
      rintro _ ⟨x, hx, rfl⟩
      have hcv := hconvex_seg (w' ++ [j]) unitZero xt x x.2.1 hx
      have h0 : subEmb (w' ++ [j]) (rootArc unitZero) = TreePt.edge w' (dyad0Pos j) := by
        simp [rootArc, unitZero, subEmb_cons_root]
      rw [h0, ← hpt_eq] at hcv
      exact hcv.trans (max_le hbr_bound (le_max_right _ _))
    have hC₀le' : ∀ z ∈ C₀,
        dist z c ≤ max (dist TreePt.root c) (dist (TreePt.edge w t) c) :=
      fun z hz => (hC₀le z hz).trans (max_le (le_max_left _ _) hbr_bound)
    have hmeet : (C₀ ∩ seg).Nonempty :=
      ⟨TreePt.edge w' (dyad0Pos j), hbrC₀,
        ⟨unitZero, le_of_lt t.2.1, by
          simp [Function.comp, rootArc, unitZero, subEmb_cons_root]⟩⟩
    refine ⟨C₀ ∪ seg, fun z hz => hz.elim (hC₀le' z) (hseg_le z), Or.inl hrC₀,
      Or.inr ⟨xt, show t.1 ≤ t.1 from le_rfl, hpt_eq.symm⟩, hC₀pre.union' hmeet hseg_pre⟩
/-- Finite-address points are dense in `TreePt`. -/
private lemma tree_exists_edge_near (p : TreePt) {ε : ℝ} (hε : 0 < ε) :
    ∃ (w : List ℕ) (j : ℕ), dist p (TreePt.edge w (dyad0Pos j)) < ε := by
  cases p with
  | root =>
    rcases dyad0_dense le_rfl (lt_min hε zero_lt_one) (min_le_right _ _) with ⟨j, _, hj⟩
    refine ⟨[], j, ?_⟩
    change treeDist TreePt.root (TreePt.edge [] (dyad0Pos j)) < ε
    rw [treeDist_root_left]
    exact hj.trans_le (min_le_left _ _)
  | edge w t =>
    let δ : ℝ := min (ε / wordScale w) t.1
    have hδ : 0 < δ := lt_min (div_pos hε (wordScale_pos w)) t.2.1
    rcases dyad0_dense (sub_nonneg.mpr (min_le_right _ _)) (sub_lt_self t.1 hδ) t.2.2
      with ⟨j, hjlo, hjhi⟩
    refine ⟨w, j, ?_⟩
    rw [treeDist_edge_same]
    have habs : |t.1 - dyad0 j| < ε / wordScale w := by
      rw [abs_of_pos (by linarith)]
      exact (by linarith : t.1 - dyad0 j < δ).trans_le (min_le_left _ _)
    have hmul := mul_lt_mul_of_pos_left habs (wordScale_pos w)
    rwa [mul_div_cancel₀ ε (ne_of_gt (wordScale_pos w))] at hmul
  | leaf f =>
    have htend : Filter.Tendsto (fun n : ℕ => (4 / 3 : ℝ) * (4 : ℝ)⁻¹ ^ n) Filter.atTop
        (nhds ((4 / 3 : ℝ) * 0)) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_mul _
    rw [mul_zero] at htend
    rcases ((tendsto_order.mp htend).2 ε hε).exists with ⟨n, hn⟩
    refine ⟨seqPrefix f n, f n, ?_⟩
    have hleaf_eq : ∀ (g : ℕ → ℕ) (m : ℕ),
        ∃ g' : ℕ → ℕ, g' 0 = g m ∧ TreePt.leaf g = subEmb (seqPrefix g m) (TreePt.leaf g') := by
      intro g m
      induction m generalizing g with
      | zero => exact ⟨g, rfl, rfl⟩
      | succ m ih =>
        rcases ih (fun k => g (k + 1)) with ⟨g', hg'0, hgeq⟩
        refine ⟨g', hg'0, ?_⟩
        simp only [seqPrefix, subEmb, ← hgeq, childShift]
        congr 1; ext k; cases k <;> rfl
    rcases hleaf_eq f n with ⟨g', hg'0, hfeq⟩
    have h1 : TreePt.leaf f =
        subEmb (seqPrefix f n) (childShift (g' 0) (TreePt.leaf (fun k => g' (k + 1)))) := by
      rw [hfeq]; congr 1; simp only [childShift]; congr 1; ext k; cases k <;> rfl
    have h2 : TreePt.edge (seqPrefix f n) (dyad0Pos (f n)) =
        subEmb (seqPrefix f n) (childShift (g' 0) TreePt.root) := by
      simp [hg'0, childShift, subEmb_edge]
    rw [h1, h2, treeDist_subEmb, treeDist_childShift, dist_comm _ TreePt.root]
    change wordScale (seqPrefix f n) *
      (branchFactor (g' 0) * treeDist TreePt.root _) < ε
    rw [treeDist_root_left]
    have hws : wordScale (seqPrefix f n) ≤ (4 : ℝ)⁻¹ ^ n := by
      simpa [seqPrefix_length] using wordScale_le_quarter_pow (seqPrefix f n)
    have hbf : branchFactor (g' 0) ≤ 1 := (branchFactor_le_quarter _).trans (by norm_num)
    have hrd := rootDist_le (TreePt.leaf (fun k => g' (k + 1)))
    have hprod : branchFactor (g' 0) * rootDist (TreePt.leaf (fun k => g' (k + 1))) ≤ 4 / 3 :=
      (mul_le_mul hbf hrd (rootDist_nonneg _) zero_le_one).trans (by norm_num)
    calc wordScale (seqPrefix f n) *
          (branchFactor (g' 0) * rootDist (TreePt.leaf (fun k => g' (k + 1))))
        ≤ (4 : ℝ)⁻¹ ^ n * (4 / 3) :=
          mul_le_mul hws hprod (mul_nonneg (le_of_lt (branchFactor_pos _))
            (rootDist_nonneg _)) (by positivity)
      _ = (4 / 3 : ℝ) * (4 : ℝ)⁻¹ ^ n := mul_comm _ _
      _ < ε := hn

/-- Same density lemma with `D_1`-coordinates along finite edges of `TreePt`. -/
private noncomputable def dyad1Pos (l : ℕ) : PosUnit :=
  ⟨dyad1 l, dyad1_pos l, le_of_lt (dyad1_lt_one l)⟩

private lemma tree_exists_dyad1_edge_near (p : TreePt) {ε : ℝ} (hε : 0 < ε) :
    ∃ (w : List ℕ) (l : ℕ), dist p (TreePt.edge w (dyad1Pos l)) < ε := by
  rcases tree_exists_edge_near p (half_pos hε) with ⟨w, j, h1⟩
  let δ : ℝ := min ((ε / 2) / wordScale w) (dyad0 j)
  have hδ : 0 < δ := lt_min (div_pos (half_pos hε) (wordScale_pos w)) (dyad0_pos j)
  rcases dyad1_dense (sub_nonneg.mpr (min_le_right _ _)) (sub_lt_self (dyad0 j) hδ)
    (le_of_lt (dyad0_lt_one j)) with ⟨l, hllo, hlhi⟩
  refine ⟨w, l, (dist_triangle p (TreePt.edge w (dyad0Pos j)) _).trans_lt ?_⟩
  have h2 : dist (TreePt.edge w (dyad0Pos j)) (TreePt.edge w (dyad1Pos l)) < ε / 2 := by
    rw [treeDist_edge_same]
    have habs : |dyad0 j - dyad1 l| < (ε / 2) / wordScale w := by
      rw [abs_of_pos (by linarith)]
      exact (by linarith : dyad0 j - dyad1 l < δ).trans_le (min_le_left _ _)
    have hmul := mul_lt_mul_of_pos_left habs (wordScale_pos w)
    rwa [mul_div_cancel₀ (ε / 2) (ne_of_gt (wordScale_pos w))] at hmul
  linarith

private lemma tree_ball_connected_of_root_mem (c : TreePt) {r : ℝ}
    (hrc : dist TreePt.root c < r)
    (hroot_join : ∀ (n : ℕ) (w : List ℕ), w.length = n → ∀ t : PosUnit,
      ∃ C : Set TreePt,
        (∀ z ∈ C, dist z c ≤ max (dist TreePt.root c) (dist (TreePt.edge w t) c)) ∧
        TreePt.root ∈ C ∧ TreePt.edge w t ∈ C ∧ IsPreconnected C) :
    IsConnected (Metric.ball c r) := by
  let B : Set TreePt := Metric.ball c r
  let E : Set TreePt := {p ∈ B | ∃ C ⊆ B, TreePt.root ∈ C ∧ p ∈ C ∧ IsPreconnected C}
  have hrB : TreePt.root ∈ B := hrc
  have hrE : TreePt.root ∈ E :=
    ⟨hrB, {TreePt.root}, by simpa using hrB, rfl, rfl, isPreconnected_singleton⟩
  have hE_pre : IsPreconnected E := by
    refine isPreconnected_of_forall_pair fun p₁ hp₁ p₂ hp₂ => ?_
    rcases hp₁.2 with ⟨C₁, hC₁B, hr₁, hp₁C, hC₁p⟩
    rcases hp₂.2 with ⟨C₂, hC₂B, hr₂, hp₂C, hC₂p⟩
    exact ⟨C₁ ∪ C₂,
      Set.union_subset (fun q hq => ⟨hC₁B hq, C₁, hC₁B, hr₁, hq, hC₁p⟩)
        (fun q hq => ⟨hC₂B hq, C₂, hC₂B, hr₂, hq, hC₂p⟩),
      Or.inl hp₁C, Or.inr hp₂C, hC₁p.union' ⟨TreePt.root, hr₁, hr₂⟩ hC₂p⟩
  have hedgeE : ∀ (w : List ℕ) (t : PosUnit), TreePt.edge w t ∈ B → TreePt.edge w t ∈ E := by
    intro w t hB
    rcases hroot_join w.length w rfl t with ⟨C, hCle, hrC, hpC, hCp⟩
    exact ⟨hB, C, fun z hz => (hCle z hz).trans_lt (max_lt hrc hB), hrC, hpC, hCp⟩
  have hBcl : B ⊆ closure E := by
    intro p hpB
    rw [Metric.mem_closure_iff]
    intro ε hε
    let δ : ℝ := min ε (r - dist p c)
    have hδ : 0 < δ := lt_min hε (sub_pos.mpr hpB)
    rcases tree_exists_edge_near p hδ with ⟨w, j, hdist⟩
    have hqB : TreePt.edge w (dyad0Pos j) ∈ B := by
      rw [Metric.mem_ball]
      have htr := dist_triangle (TreePt.edge w (dyad0Pos j)) p c
      rw [dist_comm p] at hdist
      linarith [hdist.trans_le (min_le_right _ _)]
    exact ⟨TreePt.edge w (dyad0Pos j), hedgeE w (dyad0Pos j) hqB,
      hdist.trans_le (min_le_left _ _)⟩
  exact ⟨⟨TreePt.root, hrB⟩, hE_pre.subset_closure (fun _ h => h.1) hBcl⟩

private lemma tree_ball_edge_nil_connected (t : PosUnit) {r : ℝ} (hr : 0 < r) :
    IsConnected (Metric.ball (TreePt.edge [] t) r) := by
  let c : TreePt := TreePt.edge [] t
  let B : Set TreePt := Metric.ball c r
  have hcB : c ∈ B := Metric.mem_ball_self hr
  refine ⟨⟨c, hcB⟩, isPreconnected_of_forall_pair fun p₁ hp₁ p₂ hp₂ => ?_⟩
  have hseg : ∀ y : UnitI, |y.1 - t.1| < r →
      ∃ C ⊆ B, c ∈ C ∧ rootArc y ∈ C ∧ IsPreconnected C := by
    intro y hy
    let a : ℝ := min y.1 t.1
    let b : ℝ := max y.1 t.1
    let I : Set UnitI := {x : UnitI | a ≤ x.1 ∧ x.1 ≤ b}
    have himg : Subtype.val '' I = Set.Icc a b := by
      ext s
      exact ⟨fun ⟨x, hx, hxs⟩ => hxs ▸ hx, fun ⟨h1, h2⟩ =>
        ⟨⟨s, (le_min y.2.1 (le_of_lt t.2.1)).trans h1, h2.trans (max_le y.2.2 t.2.2)⟩,
          ⟨h1, h2⟩, rfl⟩⟩
    have hpre : IsPreconnected (rootArc '' I) :=
      (Topology.IsInducing.subtypeVal.isPreconnected_image.mp
        (himg ▸ isPreconnected_Icc)).image rootArc rootArc_continuous.continuousOn
    have hsub : rootArc '' I ⊆ B := by
      rintro _ ⟨x, ⟨hax, hxb⟩, rfl⟩
      rw [Metric.mem_ball]
      have hc_eq : c = rootArc ⟨t.1, le_of_lt t.2.1, t.2.2⟩ := by
        simp [c, rootArc, ne_of_gt t.2.1]
      rw [hc_eq, rootArc_isometry, abs_lt]
      rw [abs_lt] at hy
      have h1 : a = y.1 ∨ a = t.1 := min_choice y.1 t.1
      have h2 : b = y.1 ∨ b = t.1 := max_choice y.1 t.1
      rcases h1 with ha | ha <;> rcases h2 with hb | hb <;> exact ⟨by linarith, by linarith⟩
    have hcI : c ∈ rootArc '' I :=
      ⟨⟨t.1, le_of_lt t.2.1, t.2.2⟩, ⟨min_le_right _ _, le_max_right _ _⟩,
        by simp [c, rootArc, ne_of_gt t.2.1]⟩
    have hyI : rootArc y ∈ rootArc '' I := ⟨y, ⟨min_le_left _ _, le_max_left _ _⟩, rfl⟩
    exact ⟨rootArc '' I, hsub, hcI, hyI, hpre⟩
  have hjoin : ∀ p ∈ B, ∃ C ⊆ B, c ∈ C ∧ p ∈ C ∧ IsPreconnected C := by
    intro p hp
    cases hu : unchild p with
    | none =>
      cases p with
      | root =>
        have ht : |0 - t.1| < r := by
          have : treeDist TreePt.root c < r := hp
          rw [treeDist_root_left] at this
          simpa [c, rootDist, edgeRootDist, abs_of_pos t.2.1] using this
        rcases hseg unitZero ht with ⟨C, hCB, hcC, h0C, hCp⟩
        exact ⟨C, hCB, hcC, by simpa [rootArc, unitZero] using h0C, hCp⟩
      | edge w s =>
        cases w with
        | nil =>
          have hs : |s.1 - t.1| < r := by
            have : dist (TreePt.edge [] s) (TreePt.edge [] t) < r := hp
            simpa [treeDist_edge_same, wordScale] using this
          rcases hseg ⟨s.1, le_of_lt s.2.1, s.2.2⟩ hs with ⟨C, hCB, hcC, hsC, hCp⟩
          exact ⟨C, hCB, hcC, by simpa [rootArc, ne_of_gt s.2.1] using hsC, hCp⟩
        | cons _ _ => cases hu
      | leaf _ => cases hu
    | some pr =>
      rcases pr with ⟨j, q⟩
      have hdist : branchFactor j * rootDist q + |dyad0 j - t.1| < r := by
        have hlt : treeDist p c < r := hp
        rw [treeDist_cross fun _ _ _ _ h => (by cases h),
            rootProj_of_unchild hu, rootHt_of_unchild hu] at hlt
        simpa [c, rootHt, rootProj] using hlt
      have hjr : |dyad0 j - t.1| < r := by
        linarith [mul_nonneg (le_of_lt (branchFactor_pos j)) (rootDist_nonneg q)]
      let r' : ℝ := (r - |dyad0 j - t.1|) / branchFactor j
      have hr' : 0 < r' := div_pos (sub_pos.mpr hjr) (branchFactor_pos j)
      let S₂ : Set TreePt := childShift j '' {z : TreePt | dist TreePt.root z < r'}
      have hS₂_pre : IsPreconnected S₂ :=
        (tree_rootBall_connected r' hr').isPreconnected.image (childShift j)
          (subEmb_continuous [j]).continuousOn
      have hS₂_sub : S₂ ⊆ B := by
        rintro _ ⟨z, hz, rfl⟩
        change treeDist (childShift j z) c < r
        rw [treeDist_cross fun _ _ _ _ h => (by cases h),
            rootProj_childShift, rootHt_childShift]
        have hzr : rootDist z < r' := by simpa [dist, treeDist_root_left] using hz
        have hmul : branchFactor j * rootDist z < r - |dyad0 j - t.1| := by
          have := mul_lt_mul_of_pos_left hzr (branchFactor_pos j)
          rwa [mul_div_cancel₀ _ (ne_of_gt (branchFactor_pos j))] at this
        simp only [c, rootHt, rootProj, add_zero]
        linarith
      have hqS₂ : p ∈ S₂ := by
        refine ⟨q, ?_, childShift_unchild hu⟩
        change treeDist TreePt.root q < r'
        rw [treeDist_root_left, lt_div_iff₀ (branchFactor_pos j)]
        linarith [mul_comm (rootDist q) (branchFactor j)]
      rcases hseg ⟨dyad0 j, le_of_lt (dyad0_pos j), le_of_lt (dyad0_lt_one j)⟩ hjr
        with ⟨S₁, hS₁B, hcS₁, hjS₁, hS₁p⟩
      have hbase : TreePt.edge [] (dyad0Pos j) ∈ S₁ ∩ S₂ :=
        ⟨by simpa [rootArc, ne_of_gt (dyad0_pos j), dyad0Pos] using hjS₁,
          ⟨TreePt.root, by simpa using hr', rfl⟩⟩
      exact ⟨S₁ ∪ S₂, Set.union_subset hS₁B hS₂_sub, Or.inl hcS₁, Or.inr hqS₂,
        hS₁p.union' ⟨_, hbase⟩ hS₂_pre⟩
  rcases hjoin p₁ hp₁ with ⟨C₁, hC₁B, hc₁, hp₁C, hC₁p⟩
  rcases hjoin p₂ hp₂ with ⟨C₂, hC₂B, hc₂, hp₂C, hC₂p⟩
  exact ⟨C₁ ∪ C₂, Set.union_subset hC₁B hC₂B, Or.inl hp₁C, Or.inr hp₂C,
    hC₁p.union' ⟨c, hc₁, hc₂⟩ hC₂p⟩

/-- Every open ball in `TreePt` is connected. -/
private lemma tree_openBall_connected (c : TreePt) (r : ℝ) (hr : 0 < r) :
    IsConnected (Metric.ball c r) := by
  have haux : ∀ (N : ℕ) (c : TreePt) (r : ℝ), 0 < r →
      (4 / 3 : ℝ) * (4 : ℝ)⁻¹ ^ N < r → IsConnected (Metric.ball c r) := by
    intro N
    induction N with
    | zero =>
      intro c r hr hN
      have hrc : dist TreePt.root c < r := by
        change treeDist TreePt.root c < r
        rw [treeDist_root_left]
        exact (rootDist_le c).trans_lt (by simpa using hN)
      exact tree_ball_connected_of_root_mem c hrc (tree_exists_root_geodesic c)
    | succ N ih =>
      intro c r hr hN
      cases hu : unchild c with
      | none =>
        cases c with
        | root =>
          simpa [Metric.ball, dist_comm] using tree_rootBall_connected r hr
        | edge w t =>
          cases w with
          | nil => exact tree_ball_edge_nil_connected t hr
          | cons _ _ => cases hu
        | leaf _ => cases hu
      | some pr =>
        rcases pr with ⟨j, qc⟩
        have hceq : c = childShift j qc := (childShift_unchild hu).symm
        let r' : ℝ := r / branchFactor j
        have hr' : 0 < r' := div_pos hr (branchFactor_pos j)
        have hN' : (4 / 3 : ℝ) * (4 : ℝ)⁻¹ ^ N < r' := by
          rw [lt_div_iff₀ (branchFactor_pos j)]
          calc (4 / 3 : ℝ) * (4 : ℝ)⁻¹ ^ N * branchFactor j
              ≤ (4 / 3 : ℝ) * (4 : ℝ)⁻¹ ^ N * (4 : ℝ)⁻¹ :=
                mul_le_mul_of_nonneg_left (branchFactor_le_quarter j) (by positivity)
            _ = (4 / 3 : ℝ) * (4 : ℝ)⁻¹ ^ (N + 1) := by rw [pow_succ]; ring
            _ < r := hN
        have hsub_conn : IsConnected (childShift j '' Metric.ball qc r') :=
          (ih qc r' hr' hN').image (childShift j) (subEmb_continuous [j]).continuousOn
        by_cases hbase : branchFactor j * rootDist qc < r
        · let r₀ : ℝ := r - branchFactor j * rootDist qc
          have hr₀ : 0 < r₀ := sub_pos.mpr hbase
          have heq : Metric.ball c r =
              (childShift j '' Metric.ball qc r') ∪
                Metric.ball (TreePt.edge [] (dyad0Pos j)) r₀ := by
            ext p
            refine ⟨fun hp => ?_, fun hp => ?_⟩
            · by_cases hjp : ∃ q, unchild p = some (j, q)
              · rcases hjp with ⟨q, hup⟩
                refine Or.inl ⟨q, ?_, childShift_unchild hup⟩
                rw [Metric.mem_ball, lt_div_iff₀ (branchFactor_pos j),
                    mul_comm (dist q qc)]
                rw [Metric.mem_ball, ← childShift_unchild hup, hceq, treeDist_childShift] at hp
                exact hp
              · refine Or.inr ?_
                have hlt : treeDist p c < r := hp
                rw [treeDist_cross (fun j' a b ha hb => by
                      rw [hu] at hb; rcases Prod.mk.inj (Option.some.inj hb) with ⟨rfl, _⟩
                      exact hjp ⟨a, ha⟩),
                    rootProj_of_unchild hu, rootHt_of_unchild hu] at hlt
                change treeDist p (TreePt.edge [] (dyad0Pos j)) < r₀
                rw [treeDist_cross fun _ _ _ _ h => by cases h]
                have h0h : rootHt (TreePt.edge [] (dyad0Pos j)) = 0 := rfl
                have h0p : rootProj (TreePt.edge [] (dyad0Pos j)) = dyad0 j := rfl
                rw [h0h, h0p]; dsimp only [r₀]; linarith
            · rcases hp with ⟨q, hq, rfl⟩ | hp₀
              · rw [Metric.mem_ball, hceq, treeDist_childShift]
                have := mul_lt_mul_of_pos_left (show dist q qc < r' from hq) (branchFactor_pos j)
                rwa [mul_div_cancel₀ r (ne_of_gt (branchFactor_pos j))] at this
              · rw [Metric.mem_ball]
                calc dist p c ≤ dist p (childShift j TreePt.root) +
                      dist (childShift j TreePt.root) c := dist_triangle _ _ _
                  _ < r₀ + branchFactor j * rootDist qc := by
                      have h2 : dist (childShift j TreePt.root) c =
                          branchFactor j * rootDist qc := by
                        rw [hceq, treeDist_childShift]
                        change branchFactor j * treeDist TreePt.root qc = _
                        rw [treeDist_root_left]
                      rw [h2]
                      exact add_lt_add_left (show dist p (childShift j TreePt.root) < r₀ from hp₀) _
                  _ = r := sub_add_cancel _ _
          have hmeet : ((childShift j '' Metric.ball qc r') ∩
              Metric.ball (TreePt.edge [] (dyad0Pos j)) r₀).Nonempty := by
            refine ⟨TreePt.edge [] (dyad0Pos j), ⟨TreePt.root, ?_, rfl⟩,
              Metric.mem_ball_self hr₀⟩
            rw [Metric.mem_ball, lt_div_iff₀ (branchFactor_pos j), mul_comm _ (branchFactor j)]
            change branchFactor j * treeDist TreePt.root qc < r
            rwa [treeDist_root_left]
          rw [heq]
          exact ⟨⟨c, heq ▸ Metric.mem_ball_self hr⟩,
            hsub_conn.isPreconnected.union' hmeet
              (tree_ball_edge_nil_connected (dyad0Pos j) hr₀).isPreconnected⟩
        · have heq : Metric.ball c r = childShift j '' Metric.ball qc r' := by
            ext p
            constructor
            · intro hp
              by_cases hjp : ∃ q, unchild p = some (j, q)
              · rcases hjp with ⟨q, hup⟩
                refine ⟨q, ?_, childShift_unchild hup⟩
                rw [Metric.mem_ball, lt_div_iff₀ (branchFactor_pos j), mul_comm _ (branchFactor j)]
                rw [Metric.mem_ball, ← childShift_unchild hup, hceq, treeDist_childShift] at hp
                exact hp
              · exfalso
                have hlt : treeDist p c < r := hp
                rw [treeDist_cross (fun j' a b ha hb => by
                      rw [hu] at hb; rcases Prod.mk.inj (Option.some.inj hb) with ⟨rfl, _⟩
                      exact hjp ⟨a, ha⟩),
                    rootProj_of_unchild hu, rootHt_of_unchild hu] at hlt
                linarith [rootHt_nonneg p, abs_nonneg (rootProj p - dyad0 j)]
            · rintro ⟨q, hq, rfl⟩
              rw [Metric.mem_ball, hceq, treeDist_childShift]
              have := mul_lt_mul_of_pos_left (show dist q qc < r' from hq) (branchFactor_pos j)
              rwa [mul_div_cancel₀ r (ne_of_gt (branchFactor_pos j))] at this
          rw [heq]
          exact hsub_conn
  have htend : Filter.Tendsto (fun N : ℕ => (4 / 3 : ℝ) * (4 : ℝ)⁻¹ ^ N) Filter.atTop
      (nhds ((4 / 3 : ℝ) * 0)) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_mul _
  rw [mul_zero] at htend
  rcases ((tendsto_order.mp htend).2 r hr).exists with ⟨N, hN⟩
  exact haux N c r hr hN

private instance treeLocallyConnectedSpace : LocallyConnectedSpace TreePt := by
  refine ⟨fun c => Filter.hasBasis_iff.mpr fun U => ⟨fun hU => ?_,
    fun ⟨V, ⟨hVo, hcV, _⟩, hVU⟩ => Filter.mem_of_superset (hVo.mem_nhds hcV) hVU⟩⟩
  rcases Metric.mem_nhds_iff.mp hU with ⟨r, hr, hsub⟩
  exact ⟨Metric.ball c r, ⟨Metric.isOpen_ball, Metric.mem_ball_self hr,
    tree_openBall_connected c r hr⟩, hsub⟩

/-! #### Linear covering numbers and compactness of `TreePt` -/

private def heavyWords : ℕ → Finset (List ℕ)
  | 0 => {[]}
  | s + 1 =>
      insert [] ((Finset.range (s + 1)).biUnion fun j =>
        (heavyWords (s - j)).image (fun w => j :: w))

private lemma mem_heavyWords_iff (s : ℕ) (w : List ℕ) :
    w ∈ heavyWords s ↔ wordWeight w ≤ s := by
  induction s using Nat.strong_induction_on generalizing w with
  | h s ih =>
    cases s with
    | zero =>
      cases w with
      | nil => simp [heavyWords, wordWeight]
      | cons j u => simp [heavyWords, wordWeight]
    | succ s =>
      cases w with
      | nil => simp [heavyWords, wordWeight]
      | cons j u =>
        simp only [heavyWords, Finset.mem_insert, reduceCtorEq, false_or, Finset.mem_biUnion,
          Finset.mem_range, Finset.mem_image, List.cons.injEq, wordWeight]
        refine ⟨fun ⟨j', hj', u', hu', hjj, huu⟩ => ?_, fun hle => ?_⟩
        · subst hjj; subst huu
          have := (ih (s - j') (by omega) u').mp hu'
          omega
        · refine ⟨j, by omega, u, (ih (s - j) (by omega) u).mpr (by omega), rfl, rfl⟩

private lemma heavyWords_card_le (s : ℕ) : (heavyWords s).card ≤ 2 ^ s := by
  induction s using Nat.strong_induction_on with
  | h s ih =>
    cases s with
    | zero => simp [heavyWords]
    | succ s =>
      rw [heavyWords]
      have h1 : (insert [] ((Finset.range (s + 1)).biUnion fun j =>
          (heavyWords (s - j)).image (fun w => j :: w))).card ≤
          1 + ∑ j ∈ Finset.range (s + 1), (heavyWords (s - j)).card := by
        calc _ ≤ ((Finset.range (s + 1)).biUnion fun j =>
              (heavyWords (s - j)).image (fun w => j :: w)).card + 1 := Finset.card_insert_le _ _
          _ ≤ (∑ j ∈ Finset.range (s + 1),
              ((heavyWords (s - j)).image (fun w => j :: w)).card) + 1 :=
              Nat.add_le_add_right Finset.card_biUnion_le 1
          _ ≤ (∑ j ∈ Finset.range (s + 1), (heavyWords (s - j)).card) + 1 :=
              Nat.add_le_add_right (Finset.sum_le_sum fun j _ => Finset.card_image_le) 1
          _ = 1 + ∑ j ∈ Finset.range (s + 1), (heavyWords (s - j)).card := Nat.add_comm _ _
      have h2 : ∑ j ∈ Finset.range (s + 1), (heavyWords (s - j)).card ≤
          ∑ j ∈ Finset.range (s + 1), 2 ^ (s - j) :=
        Finset.sum_le_sum fun j hj =>
          ih (s - j) (by have := Finset.mem_range.mp hj; omega)
      have hgeom_nat : ∀ m : ℕ, 1 + ∑ j ∈ Finset.range (m + 1), 2 ^ (m - j) = 2 ^ (m + 1) := by
        intro m
        induction m with
        | zero => simp
        | succ m ihm =>
          rw [Finset.sum_range_succ']
          simp only [Nat.sub_zero]
          have hcongr : ∑ k ∈ Finset.range (m + 1), 2 ^ (m + 1 - (k + 1)) =
              ∑ k ∈ Finset.range (m + 1), 2 ^ (m - k) :=
            Finset.sum_congr rfl fun k _ => congrArg (2 ^ ·) (by omega)
          rw [hcongr, ← add_assoc, ihm, pow_succ]; ring
      exact h1.trans ((Nat.add_le_add_left h2 1).trans (le_of_eq (hgeom_nat s)))

private lemma heavyWords_scale_sum_le (s : ℕ) :
    ∑ w ∈ heavyWords s, wordScale w ≤ 2 := by
  induction s using Nat.strong_induction_on with
  | h s ih =>
    cases s with
    | zero => simp [heavyWords, wordScale]
    | succ s =>
      have hnot : ([] : List ℕ) ∉ (Finset.range (s + 1)).biUnion fun j =>
          (heavyWords (s - j)).image (fun w => j :: w) := by simp
      have hdisj : Set.PairwiseDisjoint (↑(Finset.range (s + 1)) : Set ℕ)
          (fun j => (heavyWords (s - j)).image (fun w => j :: w)) := by
        intro j₁ _ j₂ _ hne
        refine Finset.disjoint_left.mpr fun w hw1 hw2 => ?_
        rcases Finset.mem_image.mp hw1 with ⟨u₁, _, rfl⟩
        rcases Finset.mem_image.mp hw2 with ⟨u₂, _, heq⟩
        exact hne (List.cons.inj heq).1.symm
      rw [heavyWords, Finset.sum_insert hnot, Finset.sum_biUnion hdisj]
      have hterm : ∀ j ∈ Finset.range (s + 1),
          ∑ w ∈ (heavyWords (s - j)).image (fun u => j :: u), wordScale w ≤
            2 * (4 : ℝ)⁻¹ ^ (j + 1) := by
        intro j hj
        rw [Finset.sum_image fun _ _ _ _ h => (List.cons.inj h).2]
        simp only [wordScale, ← Finset.mul_sum, branchFactor]
        have hih := ih (s - j) (by have := Finset.mem_range.mp hj; omega)
        calc (4 : ℝ)⁻¹ ^ (j + 1) * ∑ u ∈ heavyWords (s - j), wordScale u
            ≤ (4 : ℝ)⁻¹ ^ (j + 1) * 2 := mul_le_mul_of_nonneg_left hih (by positivity)
          _ = 2 * (4 : ℝ)⁻¹ ^ (j + 1) := mul_comm _ _
      have hgeom : ∑ j ∈ Finset.range (s + 1), (4 : ℝ)⁻¹ ^ j ≤ 4 / 3 := by
        have hg : HasSum (fun j : ℕ => ((4 : ℝ)⁻¹) ^ j) ((1 - (4 : ℝ)⁻¹)⁻¹) :=
          hasSum_geometric_of_lt_one (by norm_num) (by norm_num)
        exact (hg.summable.sum_le_tsum (Finset.range (s + 1)) fun _ _ => by positivity).trans
          (by rw [hg.tsum_eq]; norm_num)
      have hsum_le : ∑ j ∈ Finset.range (s + 1), 2 * (4 : ℝ)⁻¹ ^ (j + 1) ≤ 1 := by
        have heq : ∑ j ∈ Finset.range (s + 1), 2 * (4 : ℝ)⁻¹ ^ (j + 1) =
            (1 / 2 : ℝ) * ∑ j ∈ Finset.range (s + 1), (4 : ℝ)⁻¹ ^ j := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [pow_succ]; ring
        rw [heq]; linarith
      simp only [wordScale]
      linarith [Finset.sum_le_sum hterm]

/-- Explicit `O(1 / t)` covering-number bound `N(TreePt, t) ≤ 8 / t` for all `0 < t < 1`. -/
private lemma tree_cover_bound (t : ℝ) (ht0 : 0 < t) (ht1 : t < 1) :
    ∃ A : Finset TreePt, (A.card : ℝ) ≤ 8 / t ∧ ∀ p : TreePt, ∃ a ∈ A, dist p a < t := by
  classical
  have hexS : ∃ n : ℕ, (4 : ℝ)⁻¹ ^ n < t / 4 := by
    have htend := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ (4 : ℝ)⁻¹)
      (by norm_num)
    exact ((tendsto_order.mp htend).2 (t / 4) (by linarith)).exists
  let S : ℕ := Nat.find hexS
  have hS_spec : (4 : ℝ)⁻¹ ^ S < t / 4 := Nat.find_spec hexS
  have hS_pos : 1 ≤ S := by
    by_contra h0
    have hSz : S = 0 := by omega
    rw [hSz, pow_zero] at hS_spec
    linarith
  have hS_min : t / 4 ≤ (4 : ℝ)⁻¹ ^ (S - 1) := by
    by_contra hlt
    exact Nat.find_min hexS (by omega : S - 1 < S) (not_le.mp hlt)
  have htwo_le : ((2 ^ (S - 1) : ℕ) : ℝ) ≤ 4 / t := by
    have hfour : (4 : ℝ) ^ (S - 1) ≤ 4 / t := by
      have hpos : (0 : ℝ) < (4 : ℝ) ^ (S - 1) := by positivity
      rw [inv_pow] at hS_min
      have h1 : (t / 4) * (4 : ℝ) ^ (S - 1) ≤ 1 := by
        calc (t / 4) * (4 : ℝ) ^ (S - 1)
            ≤ ((4 : ℝ) ^ (S - 1))⁻¹ * (4 : ℝ) ^ (S - 1) :=
              mul_le_mul_of_nonneg_right hS_min (le_of_lt hpos)
          _ = 1 := inv_mul_cancel₀ (ne_of_gt hpos)
      rw [le_div_iff₀ ht0]
      linarith
    have h24 : ((2 ^ (S - 1) : ℕ) : ℝ) ≤ (4 : ℝ) ^ (S - 1) := by
      simp only [Nat.cast_pow, Nat.cast_ofNat]
      exact pow_le_pow_left₀ (by norm_num) (by norm_num) (S - 1)
    exact h24.trans hfour
  let Kw : List ℕ → ℕ := fun w => Nat.floor (2 * wordScale w / t) + 1
  have hKw_pos : ∀ w, (0 : ℝ) < (Kw w : ℝ) := fun w => Nat.cast_pos.mpr (Nat.succ_pos _)
  have hKw_step : ∀ w, wordScale w / (Kw w : ℝ) < t / 2 := by
    intro w
    have hgt : 2 * wordScale w / t < (Kw w : ℝ) := by
      dsimp [Kw]; push_cast; exact Nat.lt_floor_add_one _
    rw [div_lt_iff₀ (hKw_pos w)]
    rw [div_lt_iff₀ ht0] at hgt
    linarith
  have hKw_le : ∀ w, (Kw w : ℝ) ≤ 2 * wordScale w / t + 1 := by
    intro w
    have hnn : 0 ≤ 2 * wordScale w / t :=
      div_nonneg (mul_nonneg (by norm_num) (le_of_lt (wordScale_pos w))) (le_of_lt ht0)
    have hfl : (Nat.floor (2 * wordScale w / t) : ℝ) ≤ 2 * wordScale w / t := Nat.floor_le hnn
    have hke : (Kw w : ℝ) = (Nat.floor (2 * wordScale w / t) : ℝ) + 1 := by simp [Kw]
    linarith
  let gridPt : List ℕ → ℕ → TreePt := fun w i =>
    subEmb w (rootArc ⟨min 1 ((i : ℝ) / (Kw w : ℝ)),
      le_min zero_le_one (div_nonneg (Nat.cast_nonneg i) (le_of_lt (hKw_pos w))),
      min_le_left _ _⟩)
  let edgeNet : List ℕ → Finset TreePt := fun w => (Finset.range (Kw w)).image (gridPt w)
  let A : Finset TreePt := (heavyWords (S - 1)).biUnion edgeNet
  have hcard : (A.card : ℝ) ≤ 8 / t := by
    have hnat : A.card ≤ ∑ w ∈ heavyWords (S - 1), Kw w := by
      refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun w _ => ?_)
      exact Finset.card_image_le.trans (by simp)
    have hreal : (A.card : ℝ) ≤ ∑ w ∈ heavyWords (S - 1), (Kw w : ℝ) := by exact_mod_cast hnat
    have hsum : ∑ w ∈ heavyWords (S - 1), (Kw w : ℝ) ≤
        (2 / t) * (∑ w ∈ heavyWords (S - 1), wordScale w) +
          ((heavyWords (S - 1)).card : ℝ) := by
      calc ∑ w ∈ heavyWords (S - 1), (Kw w : ℝ)
          ≤ ∑ w ∈ heavyWords (S - 1), (2 * wordScale w / t + 1) :=
            Finset.sum_le_sum fun w _ => hKw_le w
        _ = (∑ w ∈ heavyWords (S - 1), (2 / t) * wordScale w) +
              ((heavyWords (S - 1)).card : ℝ) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
            congr 1; refine Finset.sum_congr rfl fun w _ => by ring
        _ = (2 / t) * (∑ w ∈ heavyWords (S - 1), wordScale w) +
              ((heavyWords (S - 1)).card : ℝ) := by rw [Finset.mul_sum]
    have h1 : (2 / t) * (∑ w ∈ heavyWords (S - 1), wordScale w) ≤ 4 / t := by
      have h2t : 0 ≤ 2 / t := div_nonneg (by norm_num) (le_of_lt ht0)
      calc (2 / t) * (∑ w ∈ heavyWords (S - 1), wordScale w)
          ≤ (2 / t) * 2 := mul_le_mul_of_nonneg_left (heavyWords_scale_sum_le (S - 1)) h2t
        _ = 4 / t := by ring
    have h2 : ((heavyWords (S - 1)).card : ℝ) ≤ 4 / t :=
      (show ((heavyWords (S - 1)).card : ℝ) ≤ ((2 ^ (S - 1) : ℕ) : ℝ) from
        by exact_mod_cast heavyWords_card_le (S - 1)).trans htwo_le
    have h44 : 4 / t + 4 / t = 8 / t := by ring
    linarith
  have hcov_edge : ∀ w ∈ heavyWords (S - 1), ∀ x : UnitI,
      ∃ a ∈ A, dist (subEmb w (rootArc x)) a < t / 2 := by
    intro w hw x
    let i : ℕ := min (Kw w - 1) (Nat.floor (x.1 * (Kw w : ℝ)))
    have hi_lt : i < Kw w := by
      have hpos : 1 ≤ Kw w := by dsimp [Kw]; omega
      exact (min_le_left _ _).trans_lt (by omega)
    have hi_div_le : (i : ℝ) / (Kw w : ℝ) ≤ 1 :=
      (div_le_one (hKw_pos w)).mpr (by exact_mod_cast le_of_lt hi_lt)
    have hdiff : |x.1 - (i : ℝ) / (Kw w : ℝ)| ≤ 1 / (Kw w : ℝ) := by
      have hnn : 0 ≤ x.1 * (Kw w : ℝ) := mul_nonneg x.2.1 (le_of_lt (hKw_pos w))
      have hile : (i : ℝ) ≤ x.1 * (Kw w : ℝ) := by
        have h1 : (i : ℝ) ≤ (Nat.floor (x.1 * (Kw w : ℝ)) : ℝ) := by
          exact_mod_cast min_le_right (Kw w - 1) (Nat.floor (x.1 * (Kw w : ℝ)))
        exact h1.trans (Nat.floor_le hnn)
      have hige : x.1 * (Kw w : ℝ) ≤ (i : ℝ) + 1 := by
        by_cases hcase : Kw w - 1 ≤ Nat.floor (x.1 * (Kw w : ℝ))
        · have hieq : i = Kw w - 1 := min_eq_left hcase
          have h1 : (i : ℝ) + 1 = (Kw w : ℝ) := by
            rw [hieq]
            have hpos : 1 ≤ Kw w := by dsimp only [Kw]; omega
            exact_mod_cast Nat.sub_add_cancel hpos
          rw [h1]
          exact mul_le_of_le_one_left (le_of_lt (hKw_pos w)) x.2.2
        · have hieq : i = Nat.floor (x.1 * (Kw w : ℝ)) := min_eq_right (le_of_not_ge hcase)
          rw [hieq]
          exact le_of_lt (Nat.lt_floor_add_one _)
      rw [abs_of_nonneg (sub_nonneg.mpr ((div_le_iff₀ (hKw_pos w)).mpr hile))]
      rw [sub_le_iff_le_add']
      calc x.1 ≤ ((i : ℝ) + 1) / (Kw w : ℝ) := (le_div_iff₀ (hKw_pos w)).mpr hige
        _ = (i : ℝ) / (Kw w : ℝ) + 1 / (Kw w : ℝ) := add_div _ _ _
    refine ⟨gridPt w i, Finset.mem_biUnion.mpr
      ⟨w, hw, Finset.mem_image_of_mem _ (Finset.mem_range.mpr hi_lt)⟩, ?_⟩
    dsimp only [gridPt]
    rw [treeDist_subEmb, rootArc_isometry]
    change wordScale w * |x.1 - min 1 ((i : ℝ) / (Kw w : ℝ))| < t / 2
    rw [min_eq_right hi_div_le]
    calc wordScale w * |x.1 - (i : ℝ) / (Kw w : ℝ)|
        ≤ wordScale w * (1 / (Kw w : ℝ)) :=
          mul_le_mul_of_nonneg_left hdiff (le_of_lt (wordScale_pos w))
      _ = wordScale w / (Kw w : ℝ) := by ring
      _ < t / 2 := hKw_step w
  -- Split any heavy-weight word `w` into `w₀ ++ [j] ++ v` with `w₀ ∈ heavyWords (S - 1)` and
  -- `wordWeight (w₀ ++ [j]) ≥ S`.
  have hsplit_word : ∀ (u v : List ℕ), wordWeight u ≤ S - 1 → S ≤ wordWeight (u ++ v) →
      ∃ (w₀ : List ℕ) (j : ℕ) (rest : List ℕ),
        u ++ v = w₀ ++ (j :: rest) ∧ wordWeight w₀ ≤ S - 1 ∧ S ≤ wordWeight (w₀ ++ [j]) := by
    intro u v
    induction v generalizing u with
    | nil => intro h1 h2; simp at h2; omega
    | cons a v ih =>
      intro hu huv
      have hwt : ∀ x y, wordWeight (x ++ y) = wordWeight x + wordWeight y := by
        intro x y; induction x with
        | nil => simp [wordWeight]
        | cons b x ihx => simp [wordWeight, ihx]; omega
      by_cases hnext : S ≤ wordWeight (u ++ [a])
      · exact ⟨u, a, v, rfl, hu, hnext⟩
      · have hcat : (u ++ [a]) ++ v = u ++ (a :: v) := by simp
        rcases ih (u ++ [a]) (by omega) (by rwa [hcat]) with ⟨w₀, j, rest, heq, h1, h2⟩
        exact ⟨w₀, j, rest, hcat ▸ heq, h1, h2⟩
  have htail_near : ∀ (w₀ : List ℕ) (j : ℕ) (q : TreePt),
      wordWeight w₀ ≤ S - 1 → S ≤ wordWeight (w₀ ++ [j]) →
      ∃ a ∈ A, dist (subEmb (w₀ ++ [j]) q) a < t := by
    intro w₀ j q hw₀ hSj
    have hw₀_mem : w₀ ∈ heavyWords (S - 1) := (mem_heavyWords_iff _ _).mpr hw₀
    let xj : UnitI := ⟨dyad0 j, le_of_lt (dyad0_pos j), le_of_lt (dyad0_lt_one j)⟩
    rcases hcov_edge w₀ hw₀_mem xj with ⟨a, ha, hja⟩
    have hbase_eq : subEmb w₀ (rootArc xj) = subEmb (w₀ ++ [j]) TreePt.root := by
      have hra : rootArc xj = TreePt.edge [] (dyad0Pos j) := dif_neg (ne_of_gt (dyad0_pos j))
      rw [subEmb_cons_root, hra, subEmb_edge, List.append_nil]
    have hsc : wordScale (w₀ ++ [j]) < t / 4 := by
      rw [wordScale_eq_pow_weight]
      exact (pow_le_pow_of_le_one (by norm_num) (by norm_num) hSj).trans_lt hS_spec
    have hd1 : dist (subEmb (w₀ ++ [j]) q) (subEmb (w₀ ++ [j]) TreePt.root) < t / 2 := by
      rw [treeDist_subEmb, dist_comm]
      change wordScale (w₀ ++ [j]) * treeDist TreePt.root q < t / 2
      rw [treeDist_root_left]
      have hrd := rootDist_le q
      calc wordScale (w₀ ++ [j]) * rootDist q
          ≤ (t / 4) * (4 / 3) := mul_le_mul (le_of_lt hsc) hrd (rootDist_nonneg q) (by linarith)
        _ = t / 3 := by ring
        _ < t / 2 := by linarith
    rw [← hbase_eq] at hd1
    exact ⟨a, ha, (dist_triangle (subEmb (w₀ ++ [j]) q) (subEmb w₀ (rootArc xj)) a).trans_lt
      (by linarith)⟩
  refine ⟨A, hcard, fun p => ?_⟩
  cases p with
  | root =>
    rcases hcov_edge [] ((mem_heavyWords_iff _ _).mpr (Nat.zero_le _)) unitZero with ⟨a, ha, h0⟩
    exact ⟨a, ha, by simpa [subEmb, rootArc, unitZero] using (h0.trans (by linarith))⟩
  | edge w u =>
    by_cases hw : wordWeight w ≤ S - 1
    · rcases hcov_edge w ((mem_heavyWords_iff _ _).mpr hw) ⟨u.1, le_of_lt u.2.1, u.2.2⟩
        with ⟨a, ha, hlt⟩
      refine ⟨a, ha, ?_⟩
      have heq : subEmb w (rootArc ⟨u.1, le_of_lt u.2.1, u.2.2⟩) = TreePt.edge w u := by
        have hra : rootArc ⟨u.1, le_of_lt u.2.1, u.2.2⟩ = TreePt.edge [] u :=
          dif_neg (ne_of_gt u.2.1)
        rw [hra, subEmb_edge, List.append_nil]
      rw [heq] at hlt
      linarith
    · rcases hsplit_word [] w (Nat.zero_le _) (by simp; omega)
        with ⟨w₀, j, rest, heq, hw₀, hSj⟩
      have hpeq : TreePt.edge w u = subEmb (w₀ ++ [j]) (TreePt.edge rest u) := by
        rw [subEmb_edge]; congr 1; simpa using heq
      rw [hpeq]
      exact htail_near w₀ j (TreePt.edge rest u) hw₀ hSj
  | leaf f =>
    have hwt_ge : ∀ (g : ℕ → ℕ) (n : ℕ), n ≤ wordWeight (seqPrefix g n) := by
      intro g n
      induction n generalizing g with
      | zero => simp [seqPrefix, wordWeight]
      | succ n ih =>
        have := ih (fun k => g (k + 1))
        simp only [seqPrefix, wordWeight]; omega
    have hleaf_sub : ∀ (g : ℕ → ℕ) (n : ℕ),
        ∃ g' : ℕ → ℕ, TreePt.leaf g = subEmb (seqPrefix g n) (TreePt.leaf g') := by
      intro g n
      induction n generalizing g with
      | zero => exact ⟨g, rfl⟩
      | succ n ih =>
        rcases ih (fun k => g (k + 1)) with ⟨g', hgeq⟩
        refine ⟨g', ?_⟩
        simp only [seqPrefix, subEmb, ← hgeq, childShift]
        congr 1; ext k; cases k <;> rfl
    rcases hsplit_word [] (seqPrefix f S) (Nat.zero_le _) (by simpa using hwt_ge f S)
      with ⟨w₀, j, rest, heq, hw₀, hSj⟩
    rcases hleaf_sub f S with ⟨g', hfeq⟩
    have hsub_app : ∀ (x y : List ℕ) (z : TreePt), subEmb (x ++ y) z = subEmb x (subEmb y z) := by
      intro x y z; induction x with
      | nil => rfl
      | cons a x ihx => simp [subEmb, ihx]
    have hfeq' : TreePt.leaf f = subEmb (w₀ ++ [j]) (subEmb rest (TreePt.leaf g')) := by
      rw [hfeq, show seqPrefix f S = (w₀ ++ [j]) ++ rest by simpa using heq, hsub_app]
    rw [hfeq']
    exact htail_near w₀ j (subEmb rest (TreePt.leaf g')) hw₀ hSj

private lemma tree_totallyBounded : TotallyBounded (Set.univ : Set TreePt) := by
  rw [Metric.totallyBounded_iff]
  intro ε hε
  let t : ℝ := min ε (1 / 2)
  have ht0 : 0 < t := lt_min hε (by norm_num)
  have ht1 : t < 1 := (min_le_right _ _).trans_lt (by norm_num)
  rcases tree_cover_bound t ht0 ht1 with ⟨A, _, hcov⟩
  refine ⟨↑A, A.finite_toSet, fun p _ => ?_⟩
  rcases hcov p with ⟨a, ha, hpa⟩
  exact Set.mem_iUnion₂.mpr ⟨a, ha, hpa.trans_le (min_le_left _ _)⟩

private lemma rootProj_lipschitz (p₁ p₂ : TreePt) :
    |rootProj p₁ - rootProj p₂| ≤ dist p₁ p₂ := by
  by_cases hsame : ∃ j q₁ q₂, unchild p₁ = some (j, q₁) ∧ unchild p₂ = some (j, q₂)
  · rcases hsame with ⟨j, q₁, q₂, h1, h2⟩
    rw [rootProj_of_unchild h1, rootProj_of_unchild h2, sub_self, abs_zero]
    exact dist_nonneg
  · change |rootProj p₁ - rootProj p₂| ≤ treeDist p₁ p₂
    rw [treeDist_cross fun j a b ha hb => hsame ⟨j, a, b, ha, hb⟩]
    linarith [rootHt_nonneg p₁, rootHt_nonneg p₂]

private def TreeDeep (u : ℕ → TreePt) (w : List ℕ) (j : ℕ) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ N : ℕ, ∃ n ≥ N, ∃ q : TreePt,
    u n = subEmb w (childShift j q) ∧ δ ≤ rootDist q

private lemma subEmb_child_sep (w : List ℕ) (j : ℕ) (q p : TreePt)
    (hnot : ∀ q', p = subEmb w (childShift j q') → q' = TreePt.root) :
    wordScale w * (branchFactor j * rootDist q) ≤ dist (subEmb w (childShift j q)) p := by
  induction w generalizing p with
  | nil =>
    simp only [subEmb, wordScale, one_mul]
    by_cases hq0 : q = TreePt.root
    · subst hq0; simp [rootDist]
    · change branchFactor j * rootDist q ≤ treeDist (childShift j q) p
      rw [treeDist_cross fun j' a b ha hb => by
        rw [unchild_childShift j hq0] at ha
        rcases Prod.mk.inj (Option.some.inj ha) with ⟨rfl, _⟩
        exact unchild_ne_root hb (hnot b (childShift_unchild hb).symm)]
      rw [rootHt_childShift]
      linarith [rootHt_nonneg p, abs_nonneg (rootProj (childShift j q) - rootProj p)]
  | cons a w ih =>
    simp only [subEmb, wordScale]
    by_cases hap : ∃ r, unchild p = some (a, r)
    · rcases hap with ⟨r, hur⟩
      rw [← childShift_unchild hur, treeDist_childShift, mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (ih r fun q' hq' => hnot q' ((childShift_unchild hur).symm.trans
          (congrArg (childShift a) hq')))
        (le_of_lt (branchFactor_pos a))
    · have hne0 : subEmb w (childShift j q) ≠ TreePt.root := by
        intro hc
        cases w with
        | nil => cases q <;> cases hc
        | cons b w' =>
          have hcs : ∀ z, childShift b z ≠ TreePt.root := fun z => by cases z <;> simp [childShift]
          exact hcs _ hc
      rw [mul_assoc]
      change branchFactor a * (wordScale w * (branchFactor j * rootDist q)) ≤
        treeDist (childShift a (subEmb w (childShift j q))) p
      rw [treeDist_cross (fun j' x y hx hy => by
        rw [unchild_childShift a hne0] at hx
        rcases Prod.mk.inj (Option.some.inj hx) with ⟨rfl, _⟩
        exact hap ⟨y, hy⟩), rootHt_childShift]
      have hroot : wordScale w * (branchFactor j * rootDist q) ≤
          rootDist (subEmb w (childShift j q)) := by
        simpa [dist, treeDist_root_right] using
          ih TreePt.root fun q' hq' => by
            exfalso
            cases w with
            | nil => cases q' <;> cases hq'
            | cons b w' =>
              have hcs : ∀ z, childShift b z ≠ TreePt.root := fun z => by
                cases z <;> simp [childShift]
              exact hcs _ hq'.symm
      have hmul := mul_le_mul_of_nonneg_left hroot (le_of_lt (branchFactor_pos a))
      linarith [rootHt_nonneg p,
        abs_nonneg (rootProj (childShift a (subEmb w (childShift j q))) - rootProj p)]

private lemma treeDeep_eventually {u : ℕ → TreePt} (hu : CauchySeq u) {w : List ℕ} {j : ℕ}
    (hdeep : TreeDeep u w j) :
    ∃ N : ℕ, ∀ n ≥ N, ∃ q : TreePt, u n = subEmb (w ++ [j]) q := by
  have hcat : ∀ (u₀ : List ℕ) (q : TreePt), subEmb (u₀ ++ [j]) q = subEmb u₀ (childShift j q) := by
    intro u₀ q; induction u₀ with
    | nil => rfl
    | cons a u₀ ih => exact congrArg (childShift a) ih
  rcases hdeep with ⟨δ, hδ, hfreq⟩
  let ε : ℝ := wordScale w * (branchFactor j * (δ / 2))
  have hε : 0 < ε := mul_pos (wordScale_pos w) (mul_pos (branchFactor_pos j) (half_pos hδ))
  rcases Metric.cauchySeq_iff.mp hu ε hε with ⟨N, hN⟩
  rcases hfreq N with ⟨m, hm, q₀, hqm, hq₀⟩
  refine ⟨N, fun n hn => ?_⟩
  by_cases hex : ∃ q, u n = subEmb w (childShift j q)
  · rcases hex with ⟨q, hq⟩
    exact ⟨q, hq.trans (hcat w q).symm⟩
  · exfalso
    have hlt : dist (u m) (u n) < ε := hN m hm n hn
    rw [hqm] at hlt
    have hge := subEmb_child_sep w j q₀ (u n) fun q' hq' => False.elim (hex ⟨q', hq'⟩)
    have hle : ε < wordScale w * (branchFactor j * rootDist q₀) :=
      mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left (by linarith) (branchFactor_pos j))
        (wordScale_pos w)
    linarith

private lemma cauchySeq_tendsto_of_no_deep {q : ℕ → TreePt} (hq : CauchySeq q)
    (hno : ∀ j : ℕ, ¬ TreeDeep q [] j) :
    ∃ p : TreePt, Filter.Tendsto q Filter.atTop (nhds p) := by
  have hht : Filter.Tendsto (fun n => rootHt (q n)) Filter.atTop (nhds 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have htend : Filter.Tendsto (fun J : ℕ => (4 / 3 : ℝ) * (4 : ℝ)⁻¹ ^ (J + 1)) Filter.atTop
        (nhds ((4 / 3 : ℝ) * 0)) :=
      ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
        (Filter.tendsto_add_atTop_nat 1)).const_mul _
    rw [mul_zero] at htend
    rcases ((tendsto_order.mp htend).2 ε hε).exists with ⟨J, hJ⟩
    have hfin : ∀ j : ℕ, ∃ Nj : ℕ, ∀ n ≥ Nj, ∀ r : TreePt,
        q n = childShift j r → branchFactor j * rootDist r < ε := by
      intro j
      have hnd := hno j
      have hexN : ∃ Nj : ℕ, ∀ n ≥ Nj, ¬ (∃ r : TreePt,
          q n = childShift j r ∧ ε / branchFactor j ≤ rootDist r) := by
        by_contra hall
        apply hnd
        refine ⟨ε / branchFactor j, div_pos hε (branchFactor_pos j), fun N => ?_⟩
        by_contra hnone
        exact hall ⟨N, fun n hn hr => hnone ⟨n, hn, hr⟩⟩
      rcases hexN with ⟨Nj, hNj⟩
      refine ⟨Nj, fun n hn r hqr => ?_⟩
      have hlt : rootDist r < ε / branchFactor j :=
        not_le.mp fun hge => hNj n hn ⟨r, hqr, hge⟩
      have := mul_lt_mul_of_pos_left hlt (branchFactor_pos j)
      rwa [mul_div_cancel₀ ε (ne_of_gt (branchFactor_pos j))] at this
    let N : ℕ := (Finset.range J).sup fun j => (hfin j).choose
    refine ⟨N, fun n hn => ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (rootHt_nonneg _)]
    cases hu : unchild (q n) with
    | none =>
      have h0 : rootHt (q n) = 0 := by
        cases hqn : q n with
        | root => rfl
        | edge w _ => cases w with | nil => rfl | cons _ _ => rw [hqn] at hu; cases hu
        | leaf _ => rw [hqn] at hu; cases hu
      rw [h0]; exact hε
    | some pr =>
      rcases pr with ⟨j, r⟩
      rw [rootHt_of_unchild hu]
      by_cases hj : j < J
      · have hnj : (hfin j).choose ≤ n :=
          (Finset.le_sup (f := fun k => (hfin k).choose) (Finset.mem_range.mpr hj)).trans hn
        exact (hfin j).choose_spec n hnj r (childShift_unchild hu).symm
      · have hbf : branchFactor j ≤ (4 : ℝ)⁻¹ ^ (J + 1) :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
        calc branchFactor j * rootDist r
            ≤ (4 : ℝ)⁻¹ ^ (J + 1) * (4 / 3) :=
              mul_le_mul hbf (rootDist_le r) (rootDist_nonneg r) (by positivity)
          _ = (4 / 3 : ℝ) * (4 : ℝ)⁻¹ ^ (J + 1) := mul_comm _ _
          _ < ε := hJ
  have hproj_cauchy : CauchySeq (fun n => rootProj (q n)) :=
    Metric.cauchySeq_iff.mpr fun ε hε => by
      rcases Metric.cauchySeq_iff.mp hq ε hε with ⟨N, hN⟩
      exact ⟨N, fun m hm n hn => (rootProj_lipschitz (q m) (q n)).trans_lt (hN m hm n hn)⟩
  rcases cauchySeq_tendsto_of_complete hproj_cauchy with ⟨x, hx⟩
  have hx0 : 0 ≤ x := ge_of_tendsto' hx fun n => rootProj_nonneg (q n)
  have hx1 : x ≤ 1 := le_of_tendsto' hx fun n => rootProj_le_one (q n)
  let p : TreePt := rootArc ⟨x, hx0, hx1⟩
  refine ⟨p, Metric.tendsto_atTop.mpr fun ε hε => ?_⟩
  rcases Metric.tendsto_atTop.mp hht (ε / 2) (half_pos hε) with ⟨N₁, hN₁⟩
  rcases Metric.tendsto_atTop.mp hx (ε / 2) (half_pos hε) with ⟨N₂, hN₂⟩
  refine ⟨max N₁ N₂, fun n hn => ?_⟩
  have h1 : rootHt (q n) < ε / 2 := by
    simpa [Real.dist_eq, abs_of_nonneg (rootHt_nonneg _)] using hN₁ n ((le_max_left _ _).trans hn)
  have h2 : |rootProj (q n) - x| < ε / 2 := hN₂ n ((le_max_right _ _).trans hn)
  have hnone : unchild p = none := by dsimp only [p, rootArc]; split_ifs <;> rfl
  have hpht : rootHt p = 0 := by dsimp only [p, rootArc]; split_ifs <;> rfl
  have hppr : rootProj p = x := by
    dsimp only [p, rootArc]; split_ifs with h0
    · exact h0.symm
    · rfl
  change treeDist (q n) p < ε
  rw [treeDist_cross (fun _ _ _ _ h => by rw [hnone] at h; cases h), hpht, hppr]
  linarith

private noncomputable def cauchyTrace (u : ℕ → TreePt) : ℕ → Option (List ℕ)
  | 0 => some []
  | k + 1 =>
      match cauchyTrace u k with
      | none => none
      | some w =>
          by
            classical
            exact if h : ∃ j : ℕ, TreeDeep u w j then some (w ++ [h.choose]) else none

private instance treeCompleteSpace : CompleteSpace TreePt := by
  classical
  refine Metric.complete_of_cauchySeq_tendsto fun u hu => ?_
  have htrace_ev : ∀ (k : ℕ) (w : List ℕ), cauchyTrace u k = some w →
      w.length = k ∧ ∃ N : ℕ, ∀ n ≥ N, ∃ q : TreePt, u n = subEmb w q := by
    intro k
    induction k with
    | zero =>
      intro w hw
      cases hw
      exact ⟨rfl, 0, fun n _ => ⟨u n, rfl⟩⟩
    | succ k ih =>
      intro w hw
      simp only [cauchyTrace] at hw
      cases hk : cauchyTrace u k with
      | none => rw [hk] at hw; cases hw
      | some w₀ =>
        rw [hk] at hw
        by_cases hex : ∃ j, TreeDeep u w₀ j
        · simp only [hex, dite_true, Option.some.injEq] at hw
          subst hw
          exact ⟨by simp [(ih w₀ hk).1], treeDeep_eventually hu hex.choose_spec⟩
        · simp [hex] at hw
  by_cases hall : ∀ k : ℕ, ∃ w, cauchyTrace u k = some w
  · let wAt : ℕ → List ℕ := fun k => (hall k).choose
    have hwAt : ∀ k, cauchyTrace u k = some (wAt k) := fun k => (hall k).choose_spec
    have hstep : ∀ k, ∃ j : ℕ, wAt (k + 1) = wAt k ++ [j] := by
      intro k
      have h1 := hwAt (k + 1)
      simp only [cauchyTrace, hwAt k] at h1
      by_cases hex : ∃ j, TreeDeep u (wAt k) j
      · simp only [hex, dite_true, Option.some.injEq] at h1
        exact ⟨hex.choose, h1.symm⟩
      · simp [hex] at h1
    let f : ℕ → ℕ := fun k => (hstep k).choose
    have hpref : ∀ k, wAt k = seqPrefix f k := by
      have hsp : ∀ (g : ℕ → ℕ) (m : ℕ), seqPrefix g (m + 1) = seqPrefix g m ++ [g m] := by
        intro g m
        induction m generalizing g with
        | zero => rfl
        | succ m ihm => simp [seqPrefix, ← ihm]
      intro k
      induction k with
      | zero =>
        have h0 : some [] = some (wAt 0) := hwAt 0
        exact (Option.some.inj h0).symm
      | succ k ih =>
        have hs : wAt (k + 1) = wAt k ++ [f k] := (hstep k).choose_spec
        rw [hs, ih, hsp f k]
    refine ⟨TreePt.leaf f, Metric.tendsto_atTop.mpr fun ε hε => ?_⟩
    have htend : Filter.Tendsto (fun k : ℕ => (8 / 3 : ℝ) * (4 : ℝ)⁻¹ ^ k) Filter.atTop
        (nhds ((8 / 3 : ℝ) * 0)) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_mul _
    rw [mul_zero] at htend
    rcases ((tendsto_order.mp htend).2 ε hε).exists with ⟨k, hk⟩
    rcases (htrace_ev k (seqPrefix f k) (hpref k ▸ hwAt k)).2 with ⟨N, hN⟩
    have hleaf_sub : ∀ (g : ℕ → ℕ) (m : ℕ),
        ∃ g' : ℕ → ℕ, TreePt.leaf g = subEmb (seqPrefix g m) (TreePt.leaf g') := by
      intro g m
      induction m generalizing g with
      | zero => exact ⟨g, rfl⟩
      | succ m ihm =>
        rcases ihm (fun r => g (r + 1)) with ⟨g', hgeq⟩
        refine ⟨g', ?_⟩
        simp only [seqPrefix, subEmb, ← hgeq, childShift]
        congr 1; ext r; cases r <;> rfl
    rcases hleaf_sub f k with ⟨g', hfeq⟩
    refine ⟨N, fun n hn => ?_⟩
    rcases hN n hn with ⟨q, hqn⟩
    rw [hqn, hfeq, treeDist_subEmb]
    have hws : wordScale (seqPrefix f k) ≤ (4 : ℝ)⁻¹ ^ k := by
      simpa [seqPrefix_length] using wordScale_le_quarter_pow (seqPrefix f k)
    calc wordScale (seqPrefix f k) * dist q (TreePt.leaf g')
        ≤ (4 : ℝ)⁻¹ ^ k * (8 / 3) :=
          mul_le_mul hws (treeDist_diam_le _ _) dist_nonneg (by positivity)
      _ = (8 / 3 : ℝ) * (4 : ℝ)⁻¹ ^ k := mul_comm _ _
      _ < ε := hk
  · have hex_none : ∃ k : ℕ, cauchyTrace u k = none := by
      by_contra hno
      apply hall
      intro k
      cases hk : cauchyTrace u k with
      | none => exact False.elim (hno ⟨k, hk⟩)
      | some w => exact ⟨w, rfl⟩
    let K : ℕ := Nat.find hex_none
    have hK_none : cauchyTrace u K = none := Nat.find_spec hex_none
    have hK_pos : 1 ≤ K := by
      by_contra h0
      have hKz : K = 0 := by omega
      rw [hKz, cauchyTrace] at hK_none; cases hK_none
    obtain ⟨w, hw⟩ : ∃ w, cauchyTrace u (K - 1) = some w := by
      cases hk : cauchyTrace u (K - 1) with
      | none => exact False.elim (Nat.find_min hex_none (by omega) hk)
      | some w => exact ⟨w, rfl⟩
    have hno_deep : ∀ j : ℕ, ¬ TreeDeep u w j := by
      intro j hj
      have hex : ∃ i, TreeDeep u w i := ⟨j, hj⟩
      have hstep : cauchyTrace u K = some (w ++ [hex.choose]) := by
        conv_lhs => rw [show K = (K - 1) + 1 by omega]
        simp [cauchyTrace, hw, hex]
      rw [hK_none] at hstep; cases hstep
    rcases (htrace_ev (K - 1) w hw).2 with ⟨N₀, hN₀⟩
    let q : ℕ → TreePt := fun n => (hN₀ (n + N₀) (by omega)).choose
    have hq_eq : ∀ n, u (n + N₀) = subEmb w (q n) :=
      fun n => (hN₀ (n + N₀) (by omega)).choose_spec
    have hq_cauchy : CauchySeq q :=
      Metric.cauchySeq_iff.mpr fun ε hε => by
        rcases Metric.cauchySeq_iff.mp hu (wordScale w * ε)
            (mul_pos (wordScale_pos w) hε) with ⟨N₁, hN₁⟩
        refine ⟨N₁, fun m hm n hn => ?_⟩
        have hlt := hN₁ (m + N₀) (by omega) (n + N₀) (by omega)
        rw [hq_eq m, hq_eq n, treeDist_subEmb] at hlt
        exact lt_of_mul_lt_mul_left hlt (le_of_lt (wordScale_pos w))
    have hq_no : ∀ j : ℕ, ¬ TreeDeep q [] j := by
      intro j ⟨δ, hδ, hfreq⟩
      apply hno_deep j
      refine ⟨δ, hδ, fun N => ?_⟩
      rcases hfreq N with ⟨n, hn, r, hqr, hrδ⟩
      exact ⟨n + N₀, by omega, r, by simpa [subEmb, hqr] using hq_eq n, hrδ⟩
    rcases cauchySeq_tendsto_of_no_deep hq_cauchy hq_no with ⟨p, hp⟩
    refine ⟨subEmb w p, Metric.tendsto_atTop.mpr fun ε hε => ?_⟩
    rcases Metric.tendsto_atTop.mp ((subEmb_continuous w).continuousAt.tendsto.comp hp) ε hε
      with ⟨N₁, hN₁⟩
    refine ⟨N₁ + N₀, fun n hn => ?_⟩
    have hlt := hN₁ (n - N₀) (by omega)
    simp only [Function.comp_apply, ← hq_eq (n - N₀), Nat.sub_add_cancel (by omega : N₀ ≤ n)]
      at hlt
    exact hlt

private instance treeCompactSpace : CompactSpace TreePt :=
  isCompact_univ_iff.mp (tree_totallyBounded.isCompact_of_isClosed isClosed_univ)

/-! #### The Cantor self-embedding `treePsi : TreePt → TreePt` -/

private noncomputable def sigmaPos (t : PosUnit) : PosUnit :=
  ⟨sigmaMap t.1, sigmaMap_pos t.2.1 t.2.2, sigmaMap_le_one (le_of_lt t.2.1) t.2.2⟩

private noncomputable def treePsi : TreePt → TreePt
  | TreePt.root => TreePt.root
  | TreePt.edge w t => TreePt.edge (w.map alphaMap) (sigmaPos t)
  | TreePt.leaf f => TreePt.leaf (fun n => alphaMap (f n))

private lemma treePsi_childShift (j : ℕ) (q : TreePt) :
    treePsi (childShift j q) = childShift (alphaMap j) (treePsi q) := by
  cases q with
  | root =>
    simp only [childShift, treePsi, List.map_nil]
    congr 1; exact Subtype.ext (sigmaMap_dyad0 j)
  | edge w t => rfl
  | leaf f =>
    simp only [childShift, treePsi]
    congr 1; ext n; cases n <;> rfl

private lemma treePsi_subEmb (w : List ℕ) (q : TreePt) :
    treePsi (subEmb w q) = subEmb (w.map alphaMap) (treePsi q) := by
  induction w with
  | nil => rfl
  | cons j w ih => simp [subEmb, treePsi_childShift, ih]

private lemma treePsi_injective : Function.Injective treePsi := by
  intro p₁ p₂ h
  cases p₁ with
  | root =>
    cases p₂ <;> simp [treePsi] at h
    rfl
  | edge w₁ t₁ =>
    cases p₂ with
    | root => simp [treePsi] at h
    | edge w₂ t₂ =>
      simp only [treePsi, TreePt.edge.injEq] at h
      have hw : w₁ = w₂ := List.map_injective_iff.mpr alphaMap_injective h.1
      have ht : t₁.1 = t₂.1 := sigmaMap_strictMonoOn.injOn
        ⟨le_of_lt t₁.2.1, t₁.2.2⟩ ⟨le_of_lt t₂.2.1, t₂.2.2⟩ (congrArg Subtype.val h.2)
      exact hw ▸ Subtype.ext ht ▸ rfl
    | leaf _ => simp [treePsi] at h
  | leaf f₁ =>
    cases p₂ with
    | root => simp [treePsi] at h
    | edge _ _ => simp [treePsi] at h
    | leaf f₂ =>
      simp only [treePsi, TreePt.leaf.injEq] at h
      exact congrArg TreePt.leaf (funext fun n => alphaMap_injective (congrFun h n))

private lemma branchFactor_injective_null {g : ℕ → ℕ} (hg : Function.Injective g)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ J : ℕ, ∀ j ≥ J, (4 / 3 : ℝ) * branchFactor (g j) < ε := by
  have htend : Filter.Tendsto (fun M : ℕ => (4 / 3 : ℝ) * (4 : ℝ)⁻¹ ^ (M + 1)) Filter.atTop
      (nhds ((4 / 3 : ℝ) * 0)) :=
    ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
      (Filter.tendsto_add_atTop_nat 1)).const_mul _
  rw [mul_zero] at htend
  rcases ((tendsto_order.mp htend).2 ε hε).exists with ⟨M, hM⟩
  have hfin : Set.Finite {j : ℕ | g j < M} :=
    (Set.finite_lt_nat M).preimage hg.injOn
  refine ⟨hfin.toFinset.sup id + 1, fun j hj => ?_⟩
  have hge : M ≤ g j := by
    by_contra hlt
    have hmem : j ∈ hfin.toFinset := hfin.mem_toFinset.mpr (not_le.mp hlt)
    have hle : j ≤ hfin.toFinset.sup id := Finset.le_sup (f := id) hmem
    change _ ≤ hfin.toFinset.sup id at hle; omega
  have hbf : branchFactor (g j) ≤ (4 : ℝ)⁻¹ ^ (M + 1) :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  exact (mul_le_mul_of_nonneg_left hbf (by norm_num)).trans_lt hM

private lemma treePsi_continuousAt_root : ContinuousAt treePsi TreePt.root := by
  rw [Metric.continuousAt_iff]
  intro ε hε
  rcases Metric.continuousWithinAt_iff.mp
      (sigmaMap_continuousOn 0 ⟨le_rfl, zero_le_one⟩) (ε / 2) (half_pos hε)
    with ⟨δ₁, hδ₁, hsig⟩
  rcases branchFactor_injective_null alphaMap_injective (half_pos hε) with ⟨J, hJ⟩
  let δ : ℝ := (Finset.range J).fold min δ₁ dyad0
  have hδ_pos : 0 < δ := by
    dsimp only [δ]
    generalize Finset.range J = s
    induction s using Finset.induction_on with
    | empty => simpa using hδ₁
    | @insert a s _ ih => rw [Finset.fold_insert_idem]; exact lt_min (dyad0_pos a) ih
  have hδ_le1 : δ ≤ δ₁ := by
    dsimp only [δ]
    generalize Finset.range J = s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s _ ih => rw [Finset.fold_insert_idem]; exact (min_le_right _ _).trans ih
  have hδ_lej : ∀ j < J, δ ≤ dyad0 j := by
    intro j hj
    have hmem : j ∈ Finset.range J := Finset.mem_range.mpr hj
    dsimp only [δ]
    generalize Finset.range J = s at hmem
    induction s using Finset.induction_on with
    | empty => cases hmem
    | @insert a s _ ih =>
      rw [Finset.fold_insert_idem]
      rcases Finset.mem_insert.mp hmem with rfl | hm
      · exact min_le_left _ _
      · exact (min_le_right _ _).trans (ih hm)
  refine ⟨δ, hδ_pos, fun p hp => ?_⟩
  have hrd : rootDist p < δ := by simpa [dist, treeDist_root_right] using hp
  have hsig_lt : ∀ x ∈ Set.Icc (0 : ℝ) 1, x < δ → sigmaMap x < ε / 2 := by
    intro x hx hxd
    have h := hsig hx (by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hx.1]; exact hxd.trans_le hδ_le1)
    rw [sigmaMap_zero, Real.dist_eq, sub_zero, abs_of_nonneg (by
      rcases eq_or_lt_of_le hx.1 with rfl | hp'
      · rw [sigmaMap_zero]
      · exact le_of_lt (sigmaMap_pos hp' hx.2))] at h
    exact h
  cases hu : unchild p with
  | none =>
    cases p with
    | root => simpa [treePsi] using hε
    | edge w t =>
      cases w with
      | nil =>
        have htδ : t.1 < δ := hrd
        change treeDist (TreePt.edge [] (sigmaPos t)) TreePt.root < ε
        rw [treeDist_root_right]
        exact (hsig_lt t.1 ⟨le_of_lt t.2.1, t.2.2⟩ htδ).trans (by linarith)
      | cons _ _ => cases hu
    | leaf _ => cases hu
  | some pr =>
    rcases pr with ⟨j, q⟩
    rw [← childShift_unchild hu, treePsi_childShift]
    rw [rootDist_eq_proj_add_ht, rootProj_of_unchild hu] at hrd
    have hjδ : dyad0 j < δ := by linarith [rootHt_nonneg p]
    have hjJ : J ≤ j := by
      by_contra hlt; linarith [hδ_lej j (Nat.lt_of_not_le hlt)]
    have h1 : dyad0 (alphaMap j) < ε / 2 := by
      rw [← sigmaMap_dyad0]
      exact hsig_lt (dyad0 j) ⟨le_of_lt (dyad0_pos j), le_of_lt (dyad0_lt_one j)⟩ hjδ
    have h2 : branchFactor (alphaMap j) * rootDist (treePsi q) < ε / 2 :=
      (mul_le_mul_of_nonneg_left (rootDist_le _) (le_of_lt (branchFactor_pos _))).trans_lt
        (by linarith [hJ j hjJ])
    change treeDist (childShift (alphaMap j) (treePsi q)) TreePt.root < ε
    rw [treeDist_root_right, rootDist_eq_proj_add_ht, rootProj_childShift, rootHt_childShift]
    linarith

private lemma treePsi_continuousAt_edge_nil (t : PosUnit) :
    ContinuousAt treePsi (TreePt.edge [] t) := by
  classical
  rw [Metric.continuousAt_iff]
  intro ε hε
  rcases Metric.continuousWithinAt_iff.mp
      (sigmaMap_continuousOn t.1 ⟨le_of_lt t.2.1, t.2.2⟩) (ε / 2) (half_pos hε)
    with ⟨δ₁, hδ₁, hsig⟩
  rcases branchFactor_injective_null alphaMap_injective (half_pos hε) with ⟨J, hJ⟩
  have hsub_j : ∀ j : ℕ, ∃ δj : ℝ, 0 < δj ∧ ∀ q : TreePt, rootDist q < δj →
      branchFactor (alphaMap j) * rootDist (treePsi q) < ε := by
    intro j
    rcases Metric.continuousAt_iff.mp treePsi_continuousAt_root
        (ε / branchFactor (alphaMap j)) (div_pos hε (branchFactor_pos _))
      with ⟨δj, hδj, hgj⟩
    refine ⟨δj, hδj, fun q hq => ?_⟩
    have hqd : dist q TreePt.root < δj := by
      change treeDist q TreePt.root < δj; rwa [treeDist_root_right]
    have hg : rootDist (treePsi q) < ε / branchFactor (alphaMap j) := by
      have h1 : treeDist (treePsi q) TreePt.root < ε / branchFactor (alphaMap j) := hgj hqd
      rwa [treeDist_root_right] at h1
    have := mul_lt_mul_of_pos_left hg (branchFactor_pos (alphaMap j))
    rwa [mul_div_cancel₀ ε (ne_of_gt (branchFactor_pos _))] at this
  let stepJ : ℕ → ℝ := fun j =>
    if dyad0 j = t.1 then branchFactor j * (hsub_j j).choose else |dyad0 j - t.1|
  have hstepJ_pos : ∀ j, 0 < stepJ j := by
    intro j; dsimp only [stepJ]
    split_ifs with h
    · exact mul_pos (branchFactor_pos j) (hsub_j j).choose_spec.1
    · exact abs_pos.mpr (sub_ne_zero.mpr h)
  let δ₀ : ℝ := min t.1 δ₁
  let δ : ℝ := (Finset.range J).fold min δ₀ stepJ
  have hδ_pos : 0 < δ := by
    have h0 : 0 < δ₀ := lt_min t.2.1 hδ₁
    dsimp only [δ]; generalize Finset.range J = s
    induction s using Finset.induction_on with
    | empty => simpa using h0
    | @insert a s _ ih => rw [Finset.fold_insert_idem]; exact lt_min (hstepJ_pos a) ih
  have hδ_le0 : δ ≤ δ₀ := by
    dsimp only [δ]; generalize Finset.range J = s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s _ ih => rw [Finset.fold_insert_idem]; exact (min_le_right _ _).trans ih
  have hδ_lej : ∀ j < J, δ ≤ stepJ j := by
    intro j hj
    have hmem : j ∈ Finset.range J := Finset.mem_range.mpr hj
    dsimp only [δ]; generalize Finset.range J = s at hmem
    induction s using Finset.induction_on with
    | empty => cases hmem
    | @insert a s _ ih =>
      rw [Finset.fold_insert_idem]
      rcases Finset.mem_insert.mp hmem with rfl | hm
      · exact min_le_left _ _
      · exact (min_le_right _ _).trans (ih hm)
  refine ⟨δ, hδ_pos, fun p hp => ?_⟩
  have hdt : δ ≤ t.1 := hδ_le0.trans (min_le_left _ _)
  have hd1 : δ ≤ δ₁ := hδ_le0.trans (min_le_right _ _)
  cases hu : unchild p with
  | none =>
    cases p with
    | root =>
      have : t.1 < δ := by simpa [dist, treeDist_root_left, rootDist, edgeRootDist] using hp
      linarith
    | edge w s =>
      cases w with
      | nil =>
        have hst : |s.1 - t.1| < δ₁ :=
          (by simpa [treeDist_edge_same, wordScale] using hp : |s.1 - t.1| < δ).trans_le hd1
        have hs := hsig ⟨le_of_lt s.2.1, s.2.2⟩ hst
        simp only [treePsi, List.map_nil, treeDist_edge_same, wordScale, one_mul, sigmaPos]
        exact (show |sigmaMap s.1 - sigmaMap t.1| < ε / 2 from hs).trans (by linarith)
      | cons _ _ => cases hu
    | leaf _ => cases hu
  | some pr =>
    rcases pr with ⟨j, q⟩
    have hlt : branchFactor j * rootDist q + |dyad0 j - t.1| < δ := by
      have h1 : treeDist p (TreePt.edge [] t) < δ := hp
      rw [treeDist_cross fun _ _ _ _ h => (by cases h),
          rootProj_of_unchild hu, rootHt_of_unchild hu] at h1
      simpa [rootHt, rootProj] using h1
    rw [← childShift_unchild hu, treePsi_childShift]
    change treeDist (childShift (alphaMap j) (treePsi q)) (TreePt.edge [] (sigmaPos t)) < ε
    rw [treeDist_cross fun _ _ _ _ h => (by cases h), rootProj_childShift, rootHt_childShift]
    simp only [rootHt, rootProj, sigmaPos, add_zero]
    by_cases hj : j < J
    · have hle := hδ_lej j hj
      dsimp only [stepJ] at hle
      split_ifs at hle with hjt
      · have hqlt : rootDist q < (hsub_j j).choose :=
          lt_of_mul_lt_mul_left ((by linarith [abs_nonneg (dyad0 j - t.1)] :
            branchFactor j * rootDist q < δ).trans_le hle) (le_of_lt (branchFactor_pos j))
        have hsig_eq : dyad0 (alphaMap j) = sigmaMap t.1 := by rw [← hjt, sigmaMap_dyad0]
        rw [hsig_eq, sub_self, abs_zero, add_zero]
        exact (hsub_j j).choose_spec.2 q hqlt
      · linarith [mul_nonneg (le_of_lt (branchFactor_pos j)) (rootDist_nonneg q)]
    · have hjJ : J ≤ j := Nat.le_of_not_lt hj
      have hjt : |dyad0 j - t.1| < δ₁ :=
        (by linarith [mul_nonneg (le_of_lt (branchFactor_pos j)) (rootDist_nonneg q)] :
          |dyad0 j - t.1| < δ).trans_le hd1
      have h1 : |dyad0 (alphaMap j) - sigmaMap t.1| < ε / 2 := by
        rw [← sigmaMap_dyad0]
        exact hsig ⟨le_of_lt (dyad0_pos j), le_of_lt (dyad0_lt_one j)⟩ hjt
      have h2 : branchFactor (alphaMap j) * rootDist (treePsi q) < ε / 2 :=
        (mul_le_mul_of_nonneg_left (rootDist_le _) (le_of_lt (branchFactor_pos _))).trans_lt
          (by linarith [hJ j hjJ])
      linarith

private lemma treePsi_continuous : Continuous treePsi := by
  rw [continuous_iff_continuousAt]
  intro p
  cases p with
  | root => exact treePsi_continuousAt_root
  | edge w t =>
    induction w with
    | nil => exact treePsi_continuousAt_edge_nil t
    | cons j w ih =>
      rw [Metric.continuousAt_iff] at ih ⊢
      intro ε hε
      rcases ih (ε / branchFactor (alphaMap j)) (div_pos hε (branchFactor_pos _))
        with ⟨δ₁, hδ₁, hg₁⟩
      let q₀ : TreePt := TreePt.edge w t
      have hq₀ : q₀ ≠ TreePt.root := TreePt.noConfusion
      let δ : ℝ := branchFactor j * min δ₁ (rootDist q₀)
      have hδ : 0 < δ := mul_pos (branchFactor_pos j)
        (lt_min hδ₁ (rootDist_pos_of_ne_root hq₀))
      refine ⟨δ, hδ, fun p hp => ?_⟩
      by_cases hjp : ∃ q, unchild p = some (j, q)
      · rcases hjp with ⟨q, hup⟩
        have hce : TreePt.edge (j :: w) t = childShift j q₀ := rfl
        rw [← childShift_unchild hup, hce] at hp ⊢
        rw [treeDist_childShift] at hp
        have hqδ : dist q q₀ < δ₁ :=
          (lt_of_mul_lt_mul_left hp (le_of_lt (branchFactor_pos j))).trans_le (min_le_left _ _)
        rw [treePsi_childShift, treePsi_childShift, treeDist_childShift]
        have := mul_lt_mul_of_pos_left (hg₁ hqδ) (branchFactor_pos (alphaMap j))
        rwa [mul_div_cancel₀ ε (ne_of_gt (branchFactor_pos _))] at this
      · exfalso
        have hlt : treeDist p (childShift j q₀) < δ := hp
        rw [treeDist_cross (fun j' a b ha hb => by
              rw [unchild_childShift j hq₀] at hb
              rcases Prod.mk.inj (Option.some.inj hb) with ⟨rfl, _⟩
              exact hjp ⟨a, ha⟩),
            rootHt_childShift] at hlt
        have hle : δ ≤ branchFactor j * rootDist q₀ :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) (le_of_lt (branchFactor_pos j))
        linarith [rootHt_nonneg p, abs_nonneg (rootProj p - rootProj (childShift j q₀))]
  | leaf f =>
    rw [Metric.continuousAt_iff]
    intro ε hε
    have htend : Filter.Tendsto (fun k : ℕ => (8 / 3 : ℝ) * (4 : ℝ)⁻¹ ^ k) Filter.atTop
        (nhds ((8 / 3 : ℝ) * 0)) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_mul _
    rw [mul_zero] at htend
    rcases ((tendsto_order.mp htend).2 ε hε).exists with ⟨k, hk⟩
    have hlock : ∀ (g : ℕ → ℕ) (m : ℕ), ∃ δ > 0, ∀ p : TreePt,
        dist p (TreePt.leaf g) < δ → ∃ q : TreePt, p = subEmb (seqPrefix g m) q := by
      intro g m
      induction m generalizing g with
      | zero => exact ⟨1, zero_lt_one, fun p _ => ⟨p, rfl⟩⟩
      | succ m ih =>
        rcases ih (fun r => g (r + 1)) with ⟨δ₁, hδ₁, hg₁⟩
        let q₀ : TreePt := TreePt.leaf (fun r => g (r + 1))
        let δ : ℝ := branchFactor (g 0) * min δ₁ (rootDist q₀)
        have hδ : 0 < δ := mul_pos (branchFactor_pos _)
          (lt_min hδ₁ (rootDist_pos_of_ne_root TreePt.noConfusion))
        refine ⟨δ, hδ, fun p hp => ?_⟩
        by_cases hjp : ∃ q, unchild p = some (g 0, q)
        · rcases hjp with ⟨q, hup⟩
          have hge : TreePt.leaf g = childShift (g 0) q₀ := by
            simp only [childShift, q₀]; congr 1; ext r; cases r <;> rfl
          rw [← childShift_unchild hup, hge, treeDist_childShift] at hp
          have hqδ : dist q q₀ < δ₁ :=
            (lt_of_mul_lt_mul_left hp (le_of_lt (branchFactor_pos _))).trans_le (min_le_left _ _)
          rcases hg₁ q hqδ with ⟨r, rfl⟩
          exact ⟨r, (childShift_unchild hup).symm⟩
        · exfalso
          have hlt : treeDist p (TreePt.leaf g) < δ := hp
          have hcr := treeDist_cross (p₁ := p) (p₂ := TreePt.leaf g) (fun j' a b ha hb => by
            simp only [unchild, Option.some.injEq, Prod.mk.injEq] at hb
            rcases hb with ⟨rfl, _⟩; exact hjp ⟨a, ha⟩)
          rw [hcr] at hlt
          have hht : rootHt (TreePt.leaf g) = branchFactor (g 0) * rootDist q₀ := rfl
          have hle : δ ≤ branchFactor (g 0) * rootDist q₀ :=
            mul_le_mul_of_nonneg_left (min_le_right _ _) (le_of_lt (branchFactor_pos _))
          linarith [rootHt_nonneg p, abs_nonneg (rootProj p - rootProj (TreePt.leaf g))]
    rcases hlock f k with ⟨δ, hδ, hlk⟩
    have hleaf_sub : ∀ (g : ℕ → ℕ) (m : ℕ),
        ∃ g' : ℕ → ℕ, TreePt.leaf g = subEmb (seqPrefix g m) (TreePt.leaf g') := by
      intro g m
      induction m generalizing g with
      | zero => exact ⟨g, rfl⟩
      | succ m ihm =>
        rcases ihm (fun r => g (r + 1)) with ⟨g', hgeq⟩
        refine ⟨g', ?_⟩
        simp only [seqPrefix, subEmb, ← hgeq, childShift]
        congr 1; ext r; cases r <;> rfl
    rcases hleaf_sub f k with ⟨g', hfeq⟩
    refine ⟨δ, hδ, fun p hp => ?_⟩
    rcases hlk p hp with ⟨q, rfl⟩
    rw [hfeq, treePsi_subEmb, treePsi_subEmb, treeDist_subEmb]
    have hws : wordScale ((seqPrefix f k).map alphaMap) ≤ (4 : ℝ)⁻¹ ^ k := by
      simpa [seqPrefix_length] using wordScale_le_quarter_pow ((seqPrefix f k).map alphaMap)
    calc wordScale ((seqPrefix f k).map alphaMap) * dist (treePsi q) (treePsi (TreePt.leaf g'))
        ≤ (4 : ℝ)⁻¹ ^ k * (8 / 3) :=
          mul_le_mul hws (treeDist_diam_le _ _) dist_nonneg (by positivity)
      _ = (8 / 3 : ℝ) * (4 : ℝ)⁻¹ ^ k := mul_comm _ _
      _ < ε := hk

/-! ### Section 5: Alternating null bouquets, Cantor absorption, and open-set separation -/

/-- Rescaled metric space `(X, c · dist)` with the identical underlying topology. -/
private noncomputable abbrev scaledMetric (X : Type) [M : MetricSpace X] (c : ℝ) (hc : 0 < c) :
    MetricSpace X where
  toUniformSpace := M.toUniformSpace
  dist x y := c * M.dist x y
  dist_self x := by rw [M.dist_self, mul_zero]
  dist_comm x y := by simp [M.dist_comm]
  dist_triangle x y z := by
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (M.dist_triangle x y z) (le_of_lt hc)
  eq_of_dist_eq_zero h := M.eq_of_dist_eq_zero ((mul_eq_zero.mp h).resolve_left (ne_of_gt hc))
  edist x y := ENNReal.ofReal (c * M.dist x y)
  edist_dist x y := rfl
  uniformity_dist := by
    rw [M.uniformity_dist]
    apply le_antisymm
    · refine le_iInf₂ fun ε hε => (iInf₂_le (ε / c) (div_pos hε hc)).trans ?_
      refine Filter.principal_mono.mpr fun p hp => ?_
      have h1 : M.dist p.1 p.2 < ε / c := hp
      change c * M.dist p.1 p.2 < ε
      have := mul_lt_mul_of_pos_left h1 hc
      rwa [mul_div_cancel₀ ε (ne_of_gt hc)] at this
    · refine le_iInf₂ fun ε hε => (iInf₂_le (c * ε) (mul_pos hc hε)).trans ?_
      refine Filter.principal_mono.mpr fun p hp => ?_
      have h1 : c * M.dist p.1 p.2 < c * ε := hp
      exact lt_of_mul_lt_mul_left h1 (le_of_lt hc)

private lemma scaled_tree_cover (c : ℝ) (hc0 : 0 < c) (hc1 : c ≤ 1) :
    ∀ t : ℝ, 0 < t → t < 1 → ∃ A : Finset TreePt, (A.card : ℝ) ≤ 16 / t ∧
      ∀ u : TreePt, ∃ a ∈ A, (scaledMetric TreePt c hc0).dist u a < t := by
  intro t ht0 ht1
  by_cases htc : t < c
  · have hs0 : 0 < t / c := div_pos ht0 hc0
    have hs1 : t / c < 1 := (div_lt_one hc0).mpr htc
    rcases tree_cover_bound (t / c) hs0 hs1 with ⟨A, hcard, hcov⟩
    refine ⟨A, ?_, fun u => ?_⟩
    · rw [div_div_eq_mul_div] at hcard
      exact hcard.trans (div_le_div_of_nonneg_right (by linarith) (le_of_lt ht0))
    · rcases hcov u with ⟨a, ha, hua⟩
      refine ⟨a, ha, ?_⟩
      change c * dist u a < t
      have := mul_lt_mul_of_pos_left hua hc0
      rwa [mul_div_cancel₀ t (ne_of_gt hc0)] at this
  · have hct : c ≤ t := not_lt.mp htc
    rcases tree_cover_bound (1 / 2) (by norm_num) (by norm_num) with ⟨A, hcard, hcov⟩
    refine ⟨A, ?_, fun u => ?_⟩
    · have h16 : (A.card : ℝ) ≤ 16 := hcard.trans (by norm_num)
      have hlt : 16 < 16 / t := (lt_div_iff₀ ht0).mpr (by linarith)
      exact h16.trans (le_of_lt hlt)
    · rcases hcov u with ⟨a, ha, hua⟩
      refine ⟨a, ha, ?_⟩
      change c * dist u a < t
      have := mul_lt_mul_of_pos_left hua hc0
      linarith

private lemma unitI_cover_bound (s : ℝ) (hs0 : 0 < s) (hs1 : s < 1) :
    ∃ A : Finset UnitI, (A.card : ℝ) ≤ 2 / s ∧ ∀ u : UnitI, ∃ a ∈ A, dist u a < s := by
  classical
  let K : ℕ := Nat.floor (1 / s) + 1
  have hK_pos : (0 : ℝ) < (K : ℝ) := by dsimp [K]; positivity
  have hK_gt : 1 / s < (K : ℝ) := by dsimp only [K]; push_cast; exact Nat.lt_floor_add_one _
  have hstep : 1 / (K : ℝ) < s := by
    rw [div_lt_iff₀ hK_pos]
    have := (div_lt_iff₀ hs0).mp hK_gt
    linarith [mul_comm (K : ℝ) s]
  let pt : ℕ → UnitI := fun i =>
    ⟨min 1 ((i : ℝ) / (K : ℝ)),
      le_min zero_le_one (div_nonneg (Nat.cast_nonneg i) (le_of_lt hK_pos)),
      min_le_left _ _⟩
  let A : Finset UnitI := (Finset.range K).image pt
  have hcard : (A.card : ℝ) ≤ 2 / s := by
    have h1 : (A.card : ℝ) ≤ (K : ℝ) := by
      exact_mod_cast (Finset.card_image_le.trans (by simp : (Finset.range K).card ≤ K))
    have h2 : (K : ℝ) ≤ 1 / s + 1 := by
      dsimp only [K]; push_cast; linarith [Nat.floor_le (le_of_lt (div_pos zero_lt_one hs0))]
    have h3 : (1 : ℝ) ≤ 1 / s := (one_le_div hs0).mpr (le_of_lt hs1)
    have h11 : 1 / s + 1 / s = 2 / s := by ring
    linarith
  refine ⟨A, hcard, fun u => ?_⟩
  let i : ℕ := min (K - 1) (Nat.floor (u.1 * (K : ℝ)))
  have hi_lt : i < K := by
    have : 1 ≤ K := by dsimp [K]; omega
    exact (min_le_left _ _).trans_lt (by omega)
  have hdiv : (i : ℝ) / (K : ℝ) ≤ 1 :=
    (div_le_one hK_pos).mpr (by exact_mod_cast le_of_lt hi_lt)
  refine ⟨pt i, Finset.mem_image_of_mem pt (Finset.mem_range.mpr hi_lt), ?_⟩
  change |u.1 - min 1 ((i : ℝ) / (K : ℝ))| < s
  rw [min_eq_right hdiv]
  have hile : (i : ℝ) ≤ u.1 * (K : ℝ) :=
    (show (i : ℝ) ≤ (Nat.floor (u.1 * (K : ℝ)) : ℝ) from
      by exact_mod_cast min_le_right _ _).trans
      (Nat.floor_le (mul_nonneg u.2.1 (le_of_lt hK_pos)))
  have hige : u.1 * (K : ℝ) ≤ (i : ℝ) + 1 := by
    by_cases hc : K - 1 ≤ Nat.floor (u.1 * (K : ℝ))
    · have hieq : i = K - 1 := min_eq_left hc
      have h1 : (i : ℝ) + 1 = (K : ℝ) := by
        rw [hieq]; have : 1 ≤ K := by dsimp only [K]; omega
        exact_mod_cast Nat.sub_add_cancel this
      rw [h1]; exact mul_le_of_le_one_left (le_of_lt hK_pos) u.2.2
    · rw [show i = Nat.floor (u.1 * (K : ℝ)) from min_eq_right (le_of_not_ge hc)]
      exact le_of_lt (Nat.lt_floor_add_one _)
  have hle : |u.1 - (i : ℝ) / (K : ℝ)| ≤ 1 / (K : ℝ) := by
    rw [abs_of_nonneg (sub_nonneg.mpr ((div_le_iff₀ hK_pos).mpr hile)), sub_le_iff_le_add']
    calc u.1 ≤ ((i : ℝ) + 1) / (K : ℝ) := (le_div_iff₀ hK_pos).mpr hige
      _ = (i : ℝ) / (K : ℝ) + 1 / (K : ℝ) := add_div _ _ _
  exact hle.trans_lt hstep

private lemma scaled_unitI_cover (c : ℝ) (hc0 : 0 < c) (hc1 : c ≤ 1) :
    ∀ t : ℝ, 0 < t → t < 1 → ∃ A : Finset UnitI, (A.card : ℝ) ≤ 4 / t ∧
      ∀ u : UnitI, ∃ a ∈ A, (scaledMetric UnitI c hc0).dist u a < t := by
  intro t ht0 ht1
  by_cases htc : t < c
  · rcases unitI_cover_bound (t / c) (div_pos ht0 hc0) ((div_lt_one hc0).mpr htc)
      with ⟨A, hcard, hcov⟩
    refine ⟨A, ?_, fun u => ?_⟩
    · rw [div_div_eq_mul_div] at hcard
      exact hcard.trans (div_le_div_of_nonneg_right (by linarith) (le_of_lt ht0))
    · rcases hcov u with ⟨a, ha, hua⟩
      refine ⟨a, ha, ?_⟩
      change c * dist u a < t
      have := mul_lt_mul_of_pos_left hua hc0
      rwa [mul_div_cancel₀ t (ne_of_gt hc0)] at this
  · have hct : c ≤ t := not_lt.mp htc
    rcases unitI_cover_bound (1 / 2) (by norm_num) (by norm_num) with ⟨A, hcard, hcov⟩
    refine ⟨A, ?_, fun u => ?_⟩
    · have h4 : (A.card : ℝ) ≤ 4 := hcard.trans (by norm_num)
      exact h4.trans (le_of_lt ((lt_div_iff₀ ht0).mpr (by linarith)))
    · rcases hcov u with ⟨a, ha, hua⟩
      refine ⟨a, ha, ?_⟩
      change c * dist u a < t
      have := mul_lt_mul_of_pos_left hua hc0
      linarith

private lemma unitI_rootBall_connected (r : ℝ) (hr : 0 < r) :
    IsConnected {u : UnitI | dist unitZero u < r} := by
  refine ⟨⟨unitZero, by simpa using hr⟩, ?_⟩
  have himg : Subtype.val '' {u : UnitI | dist unitZero u < r} =
      Set.Icc (0 : ℝ) 1 ∩ Set.Iio r := by
    ext s
    refine ⟨fun ⟨u, hu, hus⟩ => ⟨hus ▸ u.2, ?_⟩, fun ⟨hs1, hs2⟩ => ⟨⟨s, hs1⟩, ?_, rfl⟩⟩
    · subst hus
      have : |0 - u.1| < r := hu
      rwa [zero_sub, abs_neg, abs_of_nonneg u.2.1] at this
    · change |0 - s| < r
      rwa [zero_sub, abs_neg, abs_of_nonneg hs1.1]
  exact Topology.IsInducing.subtypeVal.isPreconnected_image.mp
    (himg ▸ (Set.ordConnected_Icc.inter Set.ordConnected_Iio).isPreconnected)

/-! #### Elementary bijections `ℕ × ℕ ≃ ℕ` and `List ℕ ≃ ℕ` -/

private def triSum : ℕ → ℕ
  | 0 => 0
  | n + 1 => triSum n + (n + 1)

private def pairN (p : ℕ × ℕ) : ℕ := triSum (p.1 + p.2) + p.1

private def unpairAux (d r : ℕ) : ℕ × ℕ :=
  if r ≤ d then (r, d - r) else unpairAux (d + 1) (r - (d + 1))
termination_by r
decreasing_by omega

private def unpairN (n : ℕ) : ℕ × ℕ := unpairAux 0 n

private lemma unpairAux_pair (d r : ℕ) :
    pairN (unpairAux d r) = triSum d + r := by
  unfold unpairAux
  split_ifs with h
  · simp [pairN, Nat.add_sub_of_le h]
  · rw [unpairAux_pair (d + 1) (r - (d + 1)), triSum]; omega
termination_by r
decreasing_by omega

private lemma pairN_unpairN (n : ℕ) : pairN (unpairN n) = n := by
  simpa [unpairN, triSum] using unpairAux_pair 0 n

private lemma unpairAux_shift (d m a : ℕ) (ha : a ≤ d + m) :
    unpairAux d (triSum (d + m) - triSum d + a) = (a, d + m - a) := by
  induction m generalizing d with
  | zero =>
    simp only [Nat.add_zero, Nat.sub_self, zero_add] at ha ⊢
    unfold unpairAux; simp [ha]
  | succ m ih =>
    have hge : triSum d + (d + 1) ≤ triSum (d + (m + 1)) := by
      have hmono : ∀ x y, x ≤ y → triSum x ≤ triSum y := by
        intro x y hxy; induction hxy with
        | refl => exact le_rfl
        | @step k _ ihk => simp [triSum]; omega
      simpa [triSum] using hmono (d + 1) (d + (m + 1)) (by omega)
    unfold unpairAux
    have hnot : ¬ (triSum (d + (m + 1)) - triSum d + a ≤ d) := by omega
    rw [if_neg hnot]
    have hsub : triSum (d + (m + 1)) - triSum d + a - (d + 1) =
        triSum (d + 1 + m) - triSum (d + 1) + a := by
      have heq : d + (m + 1) = d + 1 + m := by omega
      rw [heq] at hge ⊢
      simp only [triSum] at hge ⊢; omega
    rw [hsub, ih (d + 1) (by omega)]
    congr 2; omega

private lemma unpairN_pairN (p : ℕ × ℕ) : unpairN (pairN p) = p := by
  rcases p with ⟨a, b⟩
  have h := unpairAux_shift 0 (a + b) a (by omega)
  simpa [unpairN, pairN, triSum] using h

private def pairEquiv : ℕ × ℕ ≃ ℕ where
  toFun := pairN
  invFun := unpairN
  left_inv := unpairN_pairN
  right_inv := pairN_unpairN

private lemma pairN_ge_left (a b : ℕ) : a ≤ pairN (a, b) := by unfold pairN; omega

private lemma pairN_ge_right (a b : ℕ) : b ≤ pairN (a, b) := by
  have h : ∀ n, n ≤ triSum n := by
    intro n; induction n with | zero => exact le_rfl | succ k ih => simp only [triSum]; omega
  have := h (a + b); dsimp only [pairN]; omega

private def listEnc : List ℕ → ℕ
  | [] => 0
  | j :: w => pairN (j, listEnc w) + 1

private def listDec : ℕ → List ℕ
  | 0 => []
  | n + 1 =>
      let p := unpairN n
      p.1 :: listDec p.2
termination_by n => n
decreasing_by
  have := pairN_ge_right (unpairN n).1 (unpairN n).2
  rw [pairN_unpairN] at this
  omega

private lemma listDec_listEnc (w : List ℕ) : listDec (listEnc w) = w := by
  induction w with
  | nil => rw [listEnc, listDec]
  | cons j w ih => rw [listEnc, listDec]; simp [unpairN_pairN, ih]

private lemma listEnc_listDec (n : ℕ) : listEnc (listDec n) = n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => rw [listDec, listEnc]
    | succ k =>
      have hlt : (unpairN k).2 < k + 1 := by
        have := pairN_ge_right (unpairN k).1 (unpairN k).2
        rw [pairN_unpairN] at this; omega
      rw [listDec]; simp only [listEnc, ih _ hlt, Prod.mk.eta, pairN_unpairN]

private def listEquiv : List ℕ ≃ ℕ where
  toFun := listEnc
  invFun := listDec
  left_inv := listDec_listEnc
  right_inv := listEnc_listDec

private def stickEquiv : (ℕ × List ℕ × ℕ) ≃ ℕ where
  toFun x := pairEquiv (x.1, pairEquiv (listEquiv x.2.1, x.2.2))
  invFun n :=
    let p := pairEquiv.symm n
    let q := pairEquiv.symm p.2
    (p.1, listEquiv.symm q.1, q.2)
  left_inv x := by rcases x with ⟨k, w, l⟩; simp
  right_inv n := by simp

/-! #### The three Peano null bouquets `SpaceY`, `SpaceX`, and `SpaceYPlus` -/

private abbrev SquareZ : Type := UnitI × UnitI

private noncomputable def denseSquare (k : ℕ) : SquareZ :=
  let p := pairEquiv.symm k
  (⟨dyad0 p.1, le_of_lt (dyad0_pos p.1), le_of_lt (dyad0_lt_one p.1)⟩,
   ⟨dyad0 p.2, le_of_lt (dyad0_pos p.2), le_of_lt (dyad0_lt_one p.2)⟩)

private lemma denseSquare_near (z : SquareZ) {ε : ℝ} (hε : 0 < ε) :
    ∃ k : ℕ, dist z (denseSquare k) < ε := by
  have hcoord : ∀ u : UnitI, ∃ j : ℕ, |u.1 - dyad0 j| < ε := by
    intro u
    let lo : ℝ := max 0 (u.1 - ε / 2)
    let hi : ℝ := min 1 (u.1 + ε / 2)
    have hlt : lo < hi := max_lt (lt_min zero_lt_one (by linarith [u.2.1]))
      (lt_min (by linarith [u.2.2]) (by linarith))
    rcases dyad0_dense (le_max_left _ _) hlt (min_le_left _ _) with ⟨j, h1, h2⟩
    refine ⟨j, abs_lt.mpr ?_⟩
    have ha := (le_max_right 0 (u.1 - ε / 2)).trans_lt h1
    have hb := h2.trans_le (min_le_right 1 (u.1 + ε / 2))
    exact ⟨by linarith, by linarith⟩
  rcases hcoord z.1 with ⟨j₁, hj₁⟩
  rcases hcoord z.2 with ⟨j₂, hj₂⟩
  refine ⟨pairEquiv (j₁, j₂), ?_⟩
  simp only [denseSquare, Equiv.symm_apply_apply, Prod.dist_eq]
  exact max_lt hj₁ hj₂

private noncomputable def treeScale (m : ℕ) : ℝ := (4 : ℝ)⁻¹ * (2 : ℝ)⁻¹ ^ m

private lemma treeScale_pos (m : ℕ) : 0 < treeScale m := by unfold treeScale; positivity

private lemma treeScale_le_one (m : ℕ) : treeScale m ≤ 1 := by
  unfold treeScale
  calc (4 : ℝ)⁻¹ * (2 : ℝ)⁻¹ ^ m ≤ (4 : ℝ)⁻¹ * 1 :=
        mul_le_mul_of_nonneg_left (pow_le_one₀ (by norm_num) (by norm_num)) (by norm_num)
    _ ≤ 1 := by norm_num

private noncomputable def stickScale (m : ℕ) : ℝ := (2 : ℝ)⁻¹ ^ m

private lemma stickScale_pos (m : ℕ) : 0 < stickScale m := by unfold stickScale; positivity

private lemma stickScale_le_one (m : ℕ) : stickScale m ≤ 1 :=
  pow_le_one₀ (by norm_num) (by norm_num)

private lemma tree_nullFiber_diam (η : ℝ) (hη : 0 < η) :
    ∃ M : ℕ, ∀ m ≥ M, ∀ u v : TreePt,
      (scaledMetric TreePt (treeScale m) (treeScale_pos m)).dist u v < η := by
  have htend := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ (2 : ℝ)⁻¹)
    (by norm_num)
  rcases ((tendsto_order.mp htend).2 η hη).exists with ⟨M, hM⟩
  refine ⟨M, fun m hm u v => ?_⟩
  change treeScale m * dist u v < η
  have h1 : treeScale m * dist u v ≤ (2 : ℝ)⁻¹ ^ m := by
    unfold treeScale
    calc (4 : ℝ)⁻¹ * (2 : ℝ)⁻¹ ^ m * dist u v
        ≤ (4 : ℝ)⁻¹ * (2 : ℝ)⁻¹ ^ m * (8 / 3) :=
          mul_le_mul_of_nonneg_left (treeDist_diam_le u v) (by positivity)
      _ = (2 / 3 : ℝ) * (2 : ℝ)⁻¹ ^ m := by ring
      _ ≤ 1 * (2 : ℝ)⁻¹ ^ m := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      _ = (2 : ℝ)⁻¹ ^ m := one_mul _
  have h2 : (2 : ℝ)⁻¹ ^ m ≤ (2 : ℝ)⁻¹ ^ M :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hm
  exact (h1.trans h2).trans_lt hM

private lemma tree_scaled_rootBall_conn (m : ℕ) (r : ℝ) (hr : 0 < r) :
    IsConnected {u : TreePt |
      (scaledMetric TreePt (treeScale m) (treeScale_pos m)).dist TreePt.root u < r} := by
  have heq : {u : TreePt | treeScale m * dist TreePt.root u < r} =
      {u : TreePt | dist TreePt.root u < r / treeScale m} := by
    ext u; simp only [lt_div_iff₀ (treeScale_pos m), mul_comm (treeScale m)]
  exact heq ▸ tree_rootBall_connected (r / treeScale m) (div_pos hr (treeScale_pos m))

private noncomputable def dataY : NullFiberData SquareZ where
  attach := denseSquare
  Fiber _ := TreePt
  metric m := scaledMetric TreePt (treeScale m) (treeScale_pos m)
  base _ := TreePt.root
  compact _ := treeCompactSpace
  locConn _ := treeLocallyConnectedSpace
  rootBall_conn := tree_scaled_rootBall_conn
  null_diam := tree_nullFiber_diam
  cover_bound m := ⟨16, by norm_num,
    scaled_tree_cover (treeScale m) (treeScale_pos m) (treeScale_le_one m)⟩

private abbrev SpaceY : Type := Bouquet dataY

private noncomputable def stickAttach (m : ℕ) : SpaceY :=
  let x := stickEquiv.symm m
  bFiber dataY x.1 (TreePt.edge x.2.1 (dyad1Pos x.2.2))

private noncomputable def dataX : NullFiberData SpaceY where
  attach := stickAttach
  Fiber _ := UnitI
  metric m := scaledMetric UnitI (stickScale m) (stickScale_pos m)
  base _ := unitZero
  compact _ := (inferInstance : CompactSpace UnitI)
  locConn _ := unitI_locallyConnectedSpace
  rootBall_conn m r hr := by
    have heq : {u : UnitI | stickScale m * dist unitZero u < r} =
        {u : UnitI | dist unitZero u < r / stickScale m} := by
      ext u; simp only [lt_div_iff₀ (stickScale_pos m), mul_comm (stickScale m)]
    exact heq ▸ unitI_rootBall_connected (r / stickScale m) (div_pos hr (stickScale_pos m))
  null_diam η hη := by
    have htend := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ (2 : ℝ)⁻¹)
      (by norm_num)
    rcases ((tendsto_order.mp htend).2 (η / 2) (half_pos hη)).exists with ⟨M, hM⟩
    refine ⟨M, fun m hm u v => ?_⟩
    change stickScale m * |u.1 - v.1| < η
    have h1 : |u.1 - v.1| ≤ 1 :=
      abs_le.mpr ⟨by linarith [u.2.1, v.2.2], by linarith [u.2.2, v.2.1]⟩
    have h2 : stickScale m ≤ (2 : ℝ)⁻¹ ^ M :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hm
    have h3 : stickScale m * |u.1 - v.1| ≤ (2 : ℝ)⁻¹ ^ M :=
      (mul_le_of_le_one_right (le_of_lt (stickScale_pos m)) h1).trans h2
    linarith
  cover_bound m := ⟨4, by norm_num,
    scaled_unitI_cover (stickScale m) (stickScale_pos m) (stickScale_le_one m)⟩

private abbrev SpaceX : Type := Bouquet dataX

private noncomputable def dyad0Unit (j : ℕ) : UnitI :=
  ⟨dyad0 j, le_of_lt (dyad0_pos j), le_of_lt (dyad0_lt_one j)⟩

private noncomputable def innerAttach (r : ℕ) : SpaceX :=
  let p := pairEquiv.symm r
  bFiber dataX p.1 (dyad0Unit p.2)

private noncomputable def dataYP : NullFiberData SpaceX where
  attach := innerAttach
  Fiber _ := TreePt
  metric r := scaledMetric TreePt (treeScale r) (treeScale_pos r)
  base _ := TreePt.root
  compact _ := treeCompactSpace
  locConn _ := treeLocallyConnectedSpace
  rootBall_conn := tree_scaled_rootBall_conn
  null_diam := tree_nullFiber_diam
  cover_bound r := ⟨16, by norm_num,
    scaled_tree_cover (treeScale r) (treeScale_pos r) (treeScale_le_one r)⟩

private abbrev SpaceYPlus : Type := Bouquet dataYP

/-! #### The Cantor absorption homeomorphism `SpaceYPlus ≃ₜ SpaceY` -/

private noncomputable def absorbY : SpaceY → SpaceY
  | Sum.inl z => bInl dataY z
  | Sum.inr ⟨k, u⟩ => bFiber dataY k (treePsi u.1)

private noncomputable def absorbX : SpaceX → SpaceY
  | Sum.inl y => absorbY y
  | Sum.inr ⟨m, x⟩ =>
      let s := stickEquiv.symm m
      have hx0 : 0 < x.1.1 := lt_of_le_of_ne x.1.2.1 fun h => x.2 (Subtype.ext h.symm)
      bFiber dataY s.1
        (TreePt.edge (s.2.1.map alphaMap ++ [gammaMap s.2.2]) ⟨x.1.1, hx0, x.1.2.2⟩)

private noncomputable def absorbYP : SpaceYPlus → SpaceY
  | Sum.inl x => absorbX x
  | Sum.inr ⟨r, p⟩ =>
      let q := pairEquiv.symm r
      let s := stickEquiv.symm q.1
      bFiber dataY s.1 (subEmb (s.2.1.map alphaMap ++ [gammaMap s.2.2, q.2]) p.1)

private lemma absorbY_bFiber (k : ℕ) (p : TreePt) :
    absorbY (bFiber dataY k p) = bFiber dataY k (treePsi p) := by
  by_cases hp : p = TreePt.root
  · subst hp
    have h0 : bFiber dataY k TreePt.root = Sum.inl (denseSquare k) := bFiber_base dataY k
    rw [h0]; change bInl dataY (denseSquare k) = bFiber dataY k TreePt.root; rw [h0]; rfl
  · rw [bFiber_ne dataY k hp]; rfl

private lemma absorbX_bFiber (m : ℕ) (x : UnitI) :
    absorbX (bFiber dataX m x) =
      bFiber dataY (stickEquiv.symm m).1
        (subEmb ((stickEquiv.symm m).2.1.map alphaMap ++ [gammaMap (stickEquiv.symm m).2.2])
          (rootArc x)) := by
  by_cases hx : x = unitZero
  · subst hx
    have hx0 : (unitZero : UnitI).1 = 0 := rfl
    rw [show bFiber dataX m unitZero = Sum.inl (stickAttach m) from bFiber_base dataX m]
    have hra : rootArc unitZero = TreePt.root := dif_pos rfl
    rw [hra, subEmb_cons_root]
    change absorbY (stickAttach m) = _
    dsimp only [stickAttach]
    rw [absorbY_bFiber]
    congr 1
    simp only [treePsi]
    congr 1
    exact Subtype.ext (sigmaMap_dyad1 _)
  · have hx0 : x.1 ≠ 0 := fun h => hx (Subtype.ext h)
    rw [bFiber_ne dataX m hx]
    have hra : rootArc x = TreePt.edge [] ⟨x.1, lt_of_le_of_ne x.2.1 (Ne.symm hx0), x.2.2⟩ :=
      dif_neg hx0
    rw [hra, subEmb_edge, List.append_nil]; rfl

private lemma absorbYP_bFiber (r : ℕ) (p : TreePt) :
    absorbYP (bFiber dataYP r p) =
      bFiber dataY (stickEquiv.symm (pairEquiv.symm r).1).1
        (subEmb ((stickEquiv.symm (pairEquiv.symm r).1).2.1.map alphaMap ++
          [gammaMap (stickEquiv.symm (pairEquiv.symm r).1).2.2, (pairEquiv.symm r).2]) p) := by
  by_cases hp : p = TreePt.root
  · subst hp
    have hd0 : (dyad0Unit (pairEquiv.symm r).2).1 ≠ 0 := ne_of_gt (dyad0_pos _)
    have hsplit : ∀ u : List ℕ, ∀ a b : ℕ, u ++ [a, b] = (u ++ [a]) ++ [b] := by simp
    rw [show bFiber dataYP r TreePt.root = Sum.inl (innerAttach r) from bFiber_base dataYP r]
    change absorbX (innerAttach r) = _
    dsimp only [innerAttach]
    rw [absorbX_bFiber]
    have hra : rootArc (dyad0Unit (pairEquiv.symm r).2) =
        TreePt.edge [] (dyad0Pos (pairEquiv.symm r).2) := dif_neg hd0
    rw [hra, subEmb_edge, List.append_nil, hsplit, subEmb_cons_root]
  · rw [bFiber_ne dataYP r hp]; rfl

/-- Finiteness of word addresses whose `alphaMap`-image has `wordScale` above a positive cutoff. -/
private lemma finite_alpha_words {c : ℝ} (hc : 0 < c) :
    Set.Finite {w : List ℕ | c ≤ wordScale (w.map alphaMap)} := by
  have htend := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ (4 : ℝ)⁻¹)
    (by norm_num)
  rcases ((tendsto_order.mp htend).2 c hc).exists with ⟨S, hS⟩
  have hletters : Set.Finite {j : ℕ | alphaMap j < S} :=
    (Set.finite_lt_nat S).preimage alphaMap_injective.injOn
  have hbounded : ∀ n : ℕ, Set.Finite {w : List ℕ | w.length ≤ n ∧ ∀ j ∈ w, alphaMap j < S} := by
    intro n
    induction n with
    | zero =>
      refine (Set.finite_singleton ([] : List ℕ)).subset fun w hw => ?_
      cases w with | nil => rfl | cons _ _ => simp at hw
    | succ n ih =>
      let step : ℕ × List ℕ → List ℕ := fun p => p.1 :: p.2
      refine (Set.finite_singleton ([] : List ℕ) |>.union
          ((hletters.prod ih).image step)).subset fun w hw => ?_
      cases w with
      | nil => exact Or.inl rfl
      | cons j u =>
        refine Or.inr ⟨(j, u), ⟨hw.2 j List.mem_cons_self, Nat.le_of_succ_le_succ hw.1,
          fun i hi => hw.2 i (List.mem_cons_of_mem j hi)⟩, rfl⟩
  refine (hbounded S).subset fun w hw => ?_
  have hw : c ≤ wordScale (w.map alphaMap) := hw
  have hwt : wordWeight (w.map alphaMap) < S := by
    by_contra hge
    have hle : wordScale (w.map alphaMap) ≤ (4 : ℝ)⁻¹ ^ S := by
      rw [wordScale_eq_pow_weight]
      exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_of_not_lt hge)
    linarith
  have hlen : ∀ u : List ℕ, u.length ≤ wordWeight u := by
    intro u; induction u with
    | nil => exact le_rfl
    | cons a u ih => change u.length + 1 ≤ (a + 1) + wordWeight u; omega
  have hmem : ∀ u : List ℕ, ∀ a ∈ u, a < wordWeight u := by
    intro u; induction u with
    | nil => intro _ h; cases h
    | cons b u ih =>
      intro a ha
      rcases List.mem_cons.mp ha with rfl | ha'
      · change a < (a + 1) + wordWeight u; omega
      · have := ih a ha'; change a < (b + 1) + wordWeight u; omega
  have hwl : w.length ≤ wordWeight (w.map alphaMap) := by
    simpa [List.length_map] using hlen (w.map alphaMap)
  exact ⟨hwl.trans (le_of_lt hwt),
    fun j hj => (hmem (w.map alphaMap) (alphaMap j) (List.mem_map_of_mem hj)).trans hwt⟩

private lemma finite_sticks_above {c : ℝ} (hc : 0 < c) :
    Set.Finite {m : ℕ |
      let s := stickEquiv.symm m
      c ≤ treeScale s.1 * wordScale (s.2.1.map alphaMap ++ [gammaMap s.2.2])} := by
  have htend2 := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ (2 : ℝ)⁻¹)
    (by norm_num)
  rcases ((tendsto_order.mp htend2).2 c hc).exists with ⟨K, hK⟩
  have htend4 := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ (4 : ℝ)⁻¹)
    (by norm_num)
  rcases ((tendsto_order.mp htend4).2 c hc).exists with ⟨L, hL⟩
  have hfinK : Set.Finite {k : ℕ | k < K} := Set.finite_lt_nat K
  have hfinW : Set.Finite {w : List ℕ | c ≤ wordScale (w.map alphaMap)} := finite_alpha_words hc
  have hfinL : Set.Finite {l : ℕ | gammaMap l < L} :=
    (Set.finite_lt_nat L).preimage gammaMap_injective.injOn
  refine ((hfinK.prod (hfinW.prod hfinL)).image stickEquiv).subset fun m hm => ?_
  have hm : c ≤ _ := hm
  let s := stickEquiv.symm m
  have hs_eq : stickEquiv s = m := stickEquiv.apply_symm_apply m
  have hwa : wordScale (s.2.1.map alphaMap ++ [gammaMap s.2.2]) =
      wordScale (s.2.1.map alphaMap) * branchFactor (gammaMap s.2.2) := by
    simp [wordScale_append, wordScale]
  have hts_le1 : treeScale s.1 ≤ 1 := treeScale_le_one s.1
  have hws_le1 : wordScale (s.2.1.map alphaMap) ≤ 1 :=
    (wordScale_le_quarter_pow _).trans (pow_le_one₀ (by norm_num) (by norm_num))
  have hbf_le1 : branchFactor (gammaMap s.2.2) ≤ 1 :=
    (branchFactor_le_quarter _).trans (by norm_num)
  have hts_ge : c ≤ treeScale s.1 := hm.trans (mul_le_of_le_one_right
    (le_of_lt (treeScale_pos s.1))
    (hwa ▸ mul_le_one₀ hws_le1 (le_of_lt (branchFactor_pos _)) hbf_le1))
  have hws_ge : c ≤ wordScale (s.2.1.map alphaMap) := by
    have h1 : treeScale s.1 * (wordScale (s.2.1.map alphaMap) * branchFactor (gammaMap s.2.2)) ≤
        wordScale (s.2.1.map alphaMap) := by
      calc _ ≤ 1 * (wordScale (s.2.1.map alphaMap) * 1) :=
            mul_le_mul hts_le1 (mul_le_mul_of_nonneg_left hbf_le1 (le_of_lt (wordScale_pos _)))
              (mul_nonneg (le_of_lt (wordScale_pos _)) (le_of_lt (branchFactor_pos _))) zero_le_one
        _ = wordScale (s.2.1.map alphaMap) := by ring
    exact hm.trans (hwa ▸ h1)
  have hbf_ge : c ≤ branchFactor (gammaMap s.2.2) := by
    have h1 : treeScale s.1 * (wordScale (s.2.1.map alphaMap) * branchFactor (gammaMap s.2.2)) ≤
        branchFactor (gammaMap s.2.2) := by
      calc _ ≤ 1 * (1 * branchFactor (gammaMap s.2.2)) :=
            mul_le_mul hts_le1 (mul_le_mul_of_nonneg_right hws_le1 (le_of_lt (branchFactor_pos _)))
              (mul_nonneg (le_of_lt (wordScale_pos _)) (le_of_lt (branchFactor_pos _))) zero_le_one
        _ = branchFactor (gammaMap s.2.2) := by ring
    exact hm.trans (hwa ▸ h1)
  have hk_lt : s.1 < K := by
    by_contra hge
    have h1 : treeScale s.1 ≤ (2 : ℝ)⁻¹ ^ K := by
      unfold treeScale
      calc (4 : ℝ)⁻¹ * (2 : ℝ)⁻¹ ^ s.1 ≤ 1 * (2 : ℝ)⁻¹ ^ s.1 :=
            mul_le_mul_of_nonneg_right (by norm_num) (pow_nonneg (by norm_num) _)
        _ = (2 : ℝ)⁻¹ ^ s.1 := one_mul _
        _ ≤ (2 : ℝ)⁻¹ ^ K := pow_le_pow_of_le_one (by norm_num) (by norm_num)
            (Nat.le_of_not_lt hge)
    linarith
  have hl_lt : gammaMap s.2.2 < L := by
    by_contra hge
    have h1 : branchFactor (gammaMap s.2.2) ≤ (4 : ℝ)⁻¹ ^ L :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    linarith
  exact ⟨s, ⟨hk_lt, hws_ge, hl_lt⟩, hs_eq⟩

private lemma absorbYP_continuous : Continuous absorbYP := by
  have hY : Continuous absorbY := by
    apply bouquet_continuous dataY absorbY
    · exact bInl_continuous dataY
    · intro k
      have heq : absorbY ∘ bFiber dataY k = bFiber dataY k ∘ treePsi := by
        ext p; exact absorbY_bFiber k p
      rw [heq]
      exact @Continuous.comp TreePt TreePt SpaceY _ _ _ _ _
        (bFiber_continuous dataY k) treePsi_continuous
    · intro ε hε
      rcases tree_nullFiber_diam ε hε with ⟨M, hM⟩
      refine ⟨M, fun k hk p => ?_⟩
      have h1 : absorbY (bFiber dataY k p) = bFiber dataY k (treePsi p) := absorbY_bFiber k p
      have h0 : absorbY (bInl dataY (dataY.attach k)) = bFiber dataY k TreePt.root := by
        exact (bFiber_base dataY k).symm
      rw [h1, h0]
      have hd := bDist_bFiber dataY (isMetric_dist SquareZ) k (treePsi p) TreePt.root
      change bDist dataY dist (bFiber dataY k (treePsi p)) (bFiber dataY k TreePt.root) < ε
      rw [hd]
      exact hM k hk (treePsi p) TreePt.root
  have hX : Continuous absorbX := by
    apply bouquet_continuous dataX absorbX
    · exact hY
    · intro m
      have heq : absorbX ∘ bFiber dataX m =
          bFiber dataY (stickEquiv.symm m).1 ∘
            subEmb ((stickEquiv.symm m).2.1.map alphaMap ++
              [gammaMap (stickEquiv.symm m).2.2]) ∘ rootArc := by
        ext x; exact absorbX_bFiber m x
      rw [heq]
      exact @Continuous.comp UnitI TreePt SpaceY _ _ _ _ _
        (bFiber_continuous dataY _) ((subEmb_continuous _).comp rootArc_continuous)
    · intro ε hε
      have hfin := finite_sticks_above (half_pos hε)
      refine ⟨hfin.toFinset.sup id + 1, fun m hm x => ?_⟩
      let s := stickEquiv.symm m
      let u := s.2.1.map alphaMap ++ [gammaMap s.2.2]
      have hlt : treeScale s.1 * wordScale u < ε / 2 := by
        by_contra hge
        have hmem : m ∈ hfin.toFinset := hfin.mem_toFinset.mpr (not_lt.mp hge)
        have hle : id m ≤ hfin.toFinset.sup id := Finset.le_sup (f := id) hmem
        dsimp only [id] at hle; omega
      have h0 : absorbX (bInl dataX (dataX.attach m)) = absorbX (bFiber dataX m unitZero) := by
        exact congrArg absorbX (bFiber_base dataX m).symm
      rw [h0, absorbX_bFiber m x, absorbX_bFiber m unitZero]
      have hd := bDist_bFiber dataY (isMetric_dist SquareZ) s.1
        (subEmb u (rootArc x)) (subEmb u (rootArc unitZero))
      change bDist dataY dist (bFiber dataY s.1 (subEmb u (rootArc x)))
        (bFiber dataY s.1 (subEmb u (rootArc unitZero))) < ε
      rw [hd]
      have hse : treeDist (subEmb u (rootArc x)) (subEmb u (rootArc unitZero)) =
          wordScale u * |x.1 - (unitZero : UnitI).1| :=
        (treeDist_subEmb u (rootArc x) (rootArc unitZero)).trans
          (congrArg (wordScale u * ·) (rootArc_isometry x unitZero))
      change treeScale s.1 * treeDist (subEmb u (rootArc x)) (subEmb u (rootArc unitZero)) < ε
      rw [hse]
      have hx1 : |x.1 - (unitZero : UnitI).1| ≤ 1 := by
        simp [unitZero, abs_of_nonneg x.2.1, x.2.2]
      calc treeScale s.1 * (wordScale u * |x.1 - (unitZero : UnitI).1|)
          = (treeScale s.1 * wordScale u) * |x.1 - (unitZero : UnitI).1| := by ring
        _ ≤ treeScale s.1 * wordScale u :=
            mul_le_of_le_one_right (mul_nonneg (le_of_lt (treeScale_pos _))
              (le_of_lt (wordScale_pos _))) hx1
        _ < ε / 2 := hlt
        _ < ε := by linarith
  apply bouquet_continuous dataYP absorbYP
  · exact hX
  · intro r
    have heq : absorbYP ∘ bFiber dataYP r =
        bFiber dataY (stickEquiv.symm (pairEquiv.symm r).1).1 ∘
          subEmb ((stickEquiv.symm (pairEquiv.symm r).1).2.1.map alphaMap ++
            [gammaMap (stickEquiv.symm (pairEquiv.symm r).1).2.2, (pairEquiv.symm r).2]) := by
      ext p; exact absorbYP_bFiber r p
    rw [heq]
    exact @Continuous.comp TreePt TreePt SpaceY _ _ _ _ _
      (bFiber_continuous dataY _) (subEmb_continuous _)
  · intro ε hε
    let c : ℝ := ε / 3
    have hc : 0 < c := by dsimp [c]; linarith
    have hfinM := finite_sticks_above hc
    have htend4 := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ (4 : ℝ)⁻¹)
      (by norm_num)
    rcases ((tendsto_order.mp htend4).2 c hc).exists with ⟨J, hJ⟩
    have hfinR : Set.Finite {r : ℕ |
        let q := pairEquiv.symm r
        let s := stickEquiv.symm q.1
        c ≤ treeScale s.1 * wordScale (s.2.1.map alphaMap ++ [gammaMap s.2.2, q.2])} := by
      refine ((hfinM.prod (Set.finite_lt_nat J)).image pairEquiv).subset fun r hr => ?_
      have hr : c ≤ _ := hr
      let q := pairEquiv.symm r
      let s := stickEquiv.symm q.1
      have hsplit : wordScale (s.2.1.map alphaMap ++ [gammaMap s.2.2, q.2]) =
          wordScale (s.2.1.map alphaMap ++ [gammaMap s.2.2]) * branchFactor q.2 := by
        have : s.2.1.map alphaMap ++ [gammaMap s.2.2, q.2] =
            (s.2.1.map alphaMap ++ [gammaMap s.2.2]) ++ [q.2] := by simp
        rw [this, wordScale_append]; simp [wordScale]
      have hbf1 : branchFactor q.2 ≤ 1 := (branchFactor_le_quarter _).trans (by norm_num)
      have hm_mem : c ≤ treeScale s.1 * wordScale (s.2.1.map alphaMap ++ [gammaMap s.2.2]) :=
        hr.trans (by
          rw [hsplit, ← mul_assoc]
          exact mul_le_of_le_one_right (mul_nonneg (le_of_lt (treeScale_pos _))
            (le_of_lt (wordScale_pos _))) hbf1)
      have hj_lt : q.2 < J := by
        by_contra hge
        have h1 : treeScale s.1 * wordScale (s.2.1.map alphaMap ++ [gammaMap s.2.2]) ≤ 1 :=
          mul_le_one₀ (treeScale_le_one _) (le_of_lt (wordScale_pos _))
            ((wordScale_le_quarter_pow _).trans (pow_le_one₀ (by norm_num) (by norm_num)))
        have hbf_ge : c ≤ branchFactor q.2 := hr.trans (by
          rw [hsplit, ← mul_assoc]
          exact mul_le_of_le_one_left (le_of_lt (branchFactor_pos _)) h1)
        have hbf_le : branchFactor q.2 ≤ (4 : ℝ)⁻¹ ^ J :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
        linarith
      exact ⟨q, ⟨hm_mem, hj_lt⟩, pairEquiv.apply_symm_apply r⟩
    refine ⟨hfinR.toFinset.sup id + 1, fun r hr p => ?_⟩
    let q := pairEquiv.symm r
    let s := stickEquiv.symm q.1
    let u := s.2.1.map alphaMap ++ [gammaMap s.2.2, q.2]
    have hlt : treeScale s.1 * wordScale u < c := by
      by_contra hge
      have hmem : r ∈ hfinR.toFinset := hfinR.mem_toFinset.mpr (not_lt.mp hge)
      have hle : id _ ≤ _ := Finset.le_sup (f := id) hmem
      dsimp only [id] at hle; omega
    have h0 : absorbYP (bInl dataYP (dataYP.attach r)) =
        absorbYP (bFiber dataYP r TreePt.root) := by
      exact congrArg absorbYP (bFiber_base dataYP r).symm
    rw [h0, absorbYP_bFiber r p, absorbYP_bFiber r TreePt.root]
    have hd := bDist_bFiber dataY (isMetric_dist SquareZ) s.1 (subEmb u p) (subEmb u TreePt.root)
    change bDist dataY dist (bFiber dataY s.1 (subEmb u p))
      (bFiber dataY s.1 (subEmb u TreePt.root)) < ε
    rw [hd]
    have hse : treeDist (subEmb u p) (subEmb u TreePt.root) =
        wordScale u * treeDist p TreePt.root := treeDist_subEmb u p TreePt.root
    change treeScale s.1 * treeDist (subEmb u p) (subEmb u TreePt.root) < ε
    rw [hse]
    calc treeScale s.1 * (wordScale u * treeDist p TreePt.root)
        = (treeScale s.1 * wordScale u) * treeDist p TreePt.root := by ring
      _ ≤ c * (8 / 3) := mul_le_mul (le_of_lt hlt) (treeDist_diam_le p TreePt.root)
          (treeDist_nonneg p TreePt.root) (le_of_lt hc)
      _ = (8 / 9 : ℝ) * ε := by dsimp [c]; ring
      _ < ε := by linarith

/-- Unique decomposition of any word in `List ℕ` at its first letter in `Set.range gammaMap`. -/
private lemma word_alpha_gamma_split (u : List ℕ) :
    (∃ w : List ℕ, u = w.map alphaMap) ∨
      ∃ (w : List ℕ) (l : ℕ) (rest : List ℕ), u = w.map alphaMap ++ (gammaMap l :: rest) := by
  induction u with
  | nil => exact Or.inl ⟨[], rfl⟩
  | cons a u ih =>
    cases ha : dyadEquiv.symm a with
    | inl j =>
      have haj : a = alphaMap j := by
        simpa [alphaMap] using (dyadEquiv.apply_symm_apply a).symm.trans (congrArg dyadEquiv ha)
      subst haj
      rcases ih with ⟨w, rfl⟩ | ⟨w, l, rest, rfl⟩
      · exact Or.inl ⟨j :: w, rfl⟩
      · exact Or.inr ⟨j :: w, l, rest, rfl⟩
    | inr l =>
      have hal : a = gammaMap l := by
        simpa [gammaMap] using (dyadEquiv.apply_symm_apply a).symm.trans (congrArg dyadEquiv ha)
      subst hal
      exact Or.inr ⟨[], l, u, rfl⟩

private lemma alpha_ne_alpha_gamma (w₁ w₂ : List ℕ) (l : ℕ) (rest : List ℕ) :
    w₁.map alphaMap ≠ w₂.map alphaMap ++ (gammaMap l :: rest) := by
  induction w₁ generalizing w₂ with
  | nil =>
    cases w₂ <;> simp
  | cons j₁ w₁ ih =>
    cases w₂ with
    | nil =>
      intro h; exact alphaMap_ne_gammaMap j₁ l (List.cons.inj h).1
    | cons j₂ w₂ =>
      intro h; exact ih w₂ (List.cons.inj h).2

private lemma alpha_gamma_unique {w₁ w₂ : List ℕ} {l₁ l₂ : ℕ} {r₁ r₂ : List ℕ}
    (h : w₁.map alphaMap ++ (gammaMap l₁ :: r₁) = w₂.map alphaMap ++ (gammaMap l₂ :: r₂)) :
    w₁ = w₂ ∧ l₁ = l₂ ∧ r₁ = r₂ := by
  induction w₁ generalizing w₂ with
  | nil =>
    cases w₂ with
    | nil =>
      rcases List.cons.inj h with ⟨hl, hr⟩
      exact ⟨rfl, gammaMap_injective hl, hr⟩
    | cons j₂ w₂ =>
      exact False.elim (alphaMap_ne_gammaMap j₂ l₁ (List.cons.inj h).1.symm)
  | cons j₁ w₁ ih =>
    cases w₂ with
    | nil =>
      exact False.elim (alphaMap_ne_gammaMap j₁ l₂ (List.cons.inj h).1)
    | cons j₂ w₂ =>
      rcases List.cons.inj h with ⟨hj, hrest⟩
      rcases ih hrest with ⟨hw, hl, hr⟩
      exact ⟨congrArg₂ List.cons (alphaMap_injective hj) hw, hl, hr⟩

private lemma alpha_seq_ne_prepend (f h : ℕ → ℕ) (w : List ℕ) (l j : ℕ) :
    (fun n => alphaMap (f n)) ≠ prependSeq (w.map alphaMap ++ [gammaMap l, j]) h := by
  induction w generalizing f with
  | nil =>
    intro heq
    exact alphaMap_ne_gammaMap (f 0) l (congrFun heq 0)
  | cons a w ih =>
    intro heq
    exact ih (fun k => f (k + 1)) (funext fun k => congrFun heq (k + 1))

private lemma prepend_gamma_unique {w₁ w₂ : List ℕ} {l₁ l₂ j₁ j₂ : ℕ} {h₁ h₂ : ℕ → ℕ}
    (heq : prependSeq (w₁.map alphaMap ++ [gammaMap l₁, j₁]) h₁ =
           prependSeq (w₂.map alphaMap ++ [gammaMap l₂, j₂]) h₂) :
    w₁ = w₂ ∧ l₁ = l₂ ∧ j₁ = j₂ ∧ h₁ = h₂ := by
  induction w₁ generalizing w₂ with
  | nil =>
    cases w₂ with
    | nil =>
      have hl : l₁ = l₂ := gammaMap_injective (congrFun heq 0)
      have hj : j₁ = j₂ := congrFun heq 1
      have hh : h₁ = h₂ := funext fun n => congrFun heq (n + 2)
      exact ⟨rfl, hl, hj, hh⟩
    | cons a₂ w₂ =>
      exact False.elim (alphaMap_ne_gammaMap a₂ l₁ (congrFun heq 0).symm)
  | cons a₁ w₁ ih =>
    cases w₂ with
    | nil =>
      exact False.elim (alphaMap_ne_gammaMap a₁ l₂ (congrFun heq 0))
    | cons a₂ w₂ =>
      have ha : a₁ = a₂ := alphaMap_injective (congrFun heq 0)
      rcases ih (funext fun k => congrFun heq (k + 1)) with ⟨hw, hl, hj, hh⟩
      exact ⟨congrArg₂ List.cons ha hw, hl, hj, hh⟩

private lemma sigmaPos_surjective (t : PosUnit) : ∃ s : PosUnit, sigmaPos s = t := by
  have hmem : t.1 ∈ Set.Icc (sigmaMap 0) (sigmaMap 1) := by
    rw [sigmaMap_zero, sigmaMap_one]; exact ⟨le_of_lt t.2.1, t.2.2⟩
  rcases intermediate_value_Icc zero_le_one sigmaMap_continuousOn hmem with ⟨x, hx, hxt⟩
  have hx0 : 0 < x := lt_of_le_of_ne hx.1 fun h => by
    rw [← h, sigmaMap_zero] at hxt; linarith [t.2.1]
  exact ⟨⟨x, hx0, hx.2⟩, Subtype.ext hxt⟩

/-- Fiber-level classification: each point of `absorbYP` is either `Sum.inl z` (unique) or
`Sum.inr ⟨k, ⟨q, hq⟩⟩` with `q` uniquely tagged across the three fiber layers. -/
private lemma bFiberY_inr {k : ℕ} {q : TreePt} (hq : q ≠ TreePt.root) :
    bFiber dataY k q = Sum.inr ⟨k, ⟨q, hq⟩⟩ := bFiber_ne dataY k hq

private lemma treePsi_ne_root {p : TreePt} (hp : p ≠ TreePt.root) : treePsi p ≠ TreePt.root :=
  fun h => hp (treePsi_injective (h.trans rfl))

private lemma subEmb_ne_root_of_nonempty {u : List ℕ} (hu : u ≠ []) (p : TreePt) :
    subEmb u p ≠ TreePt.root := by
  cases u with
  | nil => exact False.elim (hu rfl)
  | cons a u =>
    cases h : subEmb u p <;> simp [subEmb, h, childShift]

private lemma absorbYP_bijective : Function.Bijective absorbYP := by
  -- Helper unpacking `bFiber dataY k₁ q₁ = bFiber dataY k₂ q₂` for non-root `q₁, q₂`.
  have hfib_inj : ∀ {k₁ k₂ : ℕ} {q₁ q₂ : TreePt},
      q₁ ≠ TreePt.root → q₂ ≠ TreePt.root →
      bFiber dataY k₁ q₁ = bFiber dataY k₂ q₂ → k₁ = k₂ ∧ q₁ = q₂ := by
    intro k₁ k₂ q₁ q₂ h1 h2 heq
    rw [bFiberY_inr h1, bFiberY_inr h2] at heq
    have hsig := Sum.inr.inj heq
    have hk : k₁ = k₂ := congrArg Sigma.fst hsig
    subst hk
    exact ⟨rfl, congrArg Subtype.val (eq_of_heq (Sigma.mk.inj hsig).2)⟩
  -- Tag each `w : SpaceYPlus`: base `0`, outer tree `1`, bare stick `2`, inner tree `3`.
  have hinj : Function.Injective absorbYP := by
    have hno_base : ∀ {z : SquareZ} {k : ℕ} {q : TreePt}, q ≠ TreePt.root →
        bInl dataY z ≠ bFiber dataY k q := by
      intro z k q hq h; rw [bFiberY_inr hq] at h; cases h
    have hno_12 : ∀ (k₁ : ℕ) (p : TreePt) (hp : p ≠ TreePt.root)
        (m : ℕ) (t : PosUnit),
        bFiber dataY k₁ (treePsi p) ≠
          bFiber dataY (stickEquiv.symm m).1
            (TreePt.edge ((stickEquiv.symm m).2.1.map alphaMap ++
              [gammaMap (stickEquiv.symm m).2.2]) t) := by
      intro k₁ p hp m t h
      rcases hfib_inj (treePsi_ne_root hp) (by simp) h with ⟨_, hq⟩
      cases p with
      | root => exact hp rfl
      | edge w s =>
        exact alpha_ne_alpha_gamma w (stickEquiv.symm m).2.1 (stickEquiv.symm m).2.2 []
          (TreePt.edge.inj hq).1
      | leaf _ => cases hq
    have hno_13 : ∀ (k₁ : ℕ) (p₁ : TreePt) (hp₁ : p₁ ≠ TreePt.root)
        (r : ℕ) (p₂ : TreePt) (hp₂ : p₂ ≠ TreePt.root),
        bFiber dataY k₁ (treePsi p₁) ≠
          bFiber dataY (stickEquiv.symm (pairEquiv.symm r).1).1
            (subEmb ((stickEquiv.symm (pairEquiv.symm r).1).2.1.map alphaMap ++
              [gammaMap (stickEquiv.symm (pairEquiv.symm r).1).2.2, (pairEquiv.symm r).2]) p₂) := by
      intro k₁ p₁ hp₁ r p₂ hp₂ h
      let q := pairEquiv.symm r
      let s := stickEquiv.symm q.1
      rcases hfib_inj (treePsi_ne_root hp₁) (subEmb_ne_root_of_nonempty (by simp) p₂) h
        with ⟨_, hq⟩
      cases p₁ with
      | root => exact hp₁ rfl
      | edge w₁ t₁ =>
        cases p₂ with
        | root => exact hp₂ rfl
        | edge v₂ t₂ =>
          rw [subEmb_edge] at hq
          have heq : w₁.map alphaMap = s.2.1.map alphaMap ++ (gammaMap s.2.2 :: q.2 :: v₂) := by
            simpa using (TreePt.edge.inj hq).1
          exact alpha_ne_alpha_gamma w₁ s.2.1 s.2.2 (q.2 :: v₂) heq
        | leaf f₂ => rw [subEmb_leaf] at hq; cases hq
      | leaf f₁ =>
        cases p₂ with
        | root => exact hp₂ rfl
        | edge v₂ t₂ => rw [subEmb_edge] at hq; cases hq
        | leaf f₂ =>
          rw [subEmb_leaf] at hq
          exact alpha_seq_ne_prepend f₁ f₂ s.2.1 s.2.2 q.2 (TreePt.leaf.inj hq)
    have hno_23 : ∀ (m : ℕ) (t : PosUnit) (r : ℕ) (p₂ : TreePt) (hp₂ : p₂ ≠ TreePt.root),
        bFiber dataY (stickEquiv.symm m).1
          (TreePt.edge ((stickEquiv.symm m).2.1.map alphaMap ++
            [gammaMap (stickEquiv.symm m).2.2]) t) ≠
        bFiber dataY (stickEquiv.symm (pairEquiv.symm r).1).1
          (subEmb ((stickEquiv.symm (pairEquiv.symm r).1).2.1.map alphaMap ++
            [gammaMap (stickEquiv.symm (pairEquiv.symm r).1).2.2, (pairEquiv.symm r).2]) p₂) := by
      intro m t r p₂ hp₂ h
      rcases hfib_inj (by simp) (subEmb_ne_root_of_nonempty (by simp) p₂) h with ⟨_, hq⟩
      cases p₂ with
      | root => exact hp₂ rfl
      | edge v₂ t₂ =>
        rw [subEmb_edge] at hq
        have heq : (stickEquiv.symm m).2.1.map alphaMap ++ [gammaMap (stickEquiv.symm m).2.2] =
            (stickEquiv.symm (pairEquiv.symm r).1).2.1.map alphaMap ++
              (gammaMap (stickEquiv.symm (pairEquiv.symm r).1).2.2 ::
                (pairEquiv.symm r).2 :: v₂) := by
          simpa using (TreePt.edge.inj hq).1
        have := (alpha_gamma_unique heq).2.2
        cases this
      | leaf f₂ => rw [subEmb_leaf] at hq; cases hq
    intro a b h
    cases a with
    | inl xa =>
      cases xa with
      | inl ya =>
        cases ya with
        | inl za =>
          cases b with
          | inl xb =>
            cases xb with
            | inl yb =>
              cases yb with
              | inl zb => exact congrArg (Sum.inl ∘ Sum.inl ∘ Sum.inl) (Sum.inl.inj h)
              | inr pb => exact False.elim (hno_base (treePsi_ne_root pb.2.2) h)
            | inr mb => exact False.elim (hno_base (by simp) h)
          | inr rb =>
            exact False.elim (hno_base (subEmb_ne_root_of_nonempty (by simp) rb.2.1) h)
        | inr pa =>
          cases b with
          | inl xb =>
            cases xb with
            | inl yb =>
              cases yb with
              | inl zb => exact False.elim (hno_base (treePsi_ne_root pa.2.2) h.symm)
              | inr pb =>
                rcases pa with ⟨ka, ua⟩; rcases pb with ⟨kb, ub⟩
                rcases hfib_inj (treePsi_ne_root ua.2) (treePsi_ne_root ub.2) h with ⟨hk, hq⟩
                subst hk
                have hu : ua = ub := Subtype.ext (treePsi_injective hq)
                rw [hu]
            | inr mb => exact False.elim (hno_12 pa.1 pa.2.1 pa.2.2 mb.1 _ h)
          | inr rb => exact False.elim (hno_13 pa.1 pa.2.1 pa.2.2 rb.1 rb.2.1 rb.2.2 h)
      | inr ma =>
        cases b with
        | inl xb =>
          cases xb with
          | inl yb =>
            cases yb with
            | inl zb => exact False.elim (hno_base (by simp) h.symm)
            | inr pb => exact False.elim (hno_12 pb.1 pb.2.1 pb.2.2 ma.1 _ h.symm)
          | inr mb =>
            rcases ma with ⟨m₁, x₁⟩; rcases mb with ⟨m₂, x₂⟩
            rcases hfib_inj (by simp) (by simp) h with ⟨hk, hq⟩
            rcases TreePt.edge.inj hq with ⟨hw, ht⟩
            rcases alpha_gamma_unique hw with ⟨hw', hl', _⟩
            have hs : stickEquiv.symm m₁ = stickEquiv.symm m₂ := by
              rcases h1 : stickEquiv.symm m₁ with ⟨k₁, w₁, l₁⟩
              rcases h2 : stickEquiv.symm m₂ with ⟨k₂, w₂, l₂⟩
              simp only [h1, h2] at hk hw' hl'
              rw [hk, hw', hl']
            have hm : m₁ = m₂ := stickEquiv.symm.injective hs
            subst hm
            have hxv : x₁.1.1 = x₂.1.1 := congrArg (fun z : PosUnit => z.1) ht
            have hx : x₁ = x₂ := Subtype.ext (Subtype.ext hxv)
            rw [hx]
        | inr rb => exact False.elim (hno_23 ma.1 _ rb.1 rb.2.1 rb.2.2 h)
    | inr ra =>
      cases b with
      | inl xb =>
        cases xb with
        | inl yb =>
          cases yb with
          | inl zb =>
            exact False.elim (hno_base (subEmb_ne_root_of_nonempty (by simp) ra.2.1) h.symm)
          | inr pb => exact False.elim (hno_13 pb.1 pb.2.1 pb.2.2 ra.1 ra.2.1 ra.2.2 h.symm)
        | inr mb => exact False.elim (hno_23 mb.1 _ ra.1 ra.2.1 ra.2.2 h.symm)
      | inr rb =>
        rcases ra with ⟨r₁, p₁⟩; rcases rb with ⟨r₂, p₂⟩
        rcases hfib_inj (subEmb_ne_root_of_nonempty (by simp) p₁.1)
            (subEmb_ne_root_of_nonempty (by simp) p₂.1) h with ⟨hk, hq⟩
        let q₁ := pairEquiv.symm r₁; let s₁ := stickEquiv.symm q₁.1
        let q₂ := pairEquiv.symm r₂; let s₂ := stickEquiv.symm q₂.1
        have hmatch : s₁.2.1 = s₂.2.1 ∧ s₁.2.2 = s₂.2.2 ∧ q₁.2 = q₂.2 := by
          cases hp1 : p₁.1 with
          | root => exact False.elim (p₁.2 hp1)
          | edge v₁ t₁ =>
            cases hp2 : p₂.1 with
            | root => exact False.elim (p₂.2 hp2)
            | edge v₂ t₂ =>
              rw [hp1, hp2, subEmb_edge, subEmb_edge] at hq
              have heq : s₁.2.1.map alphaMap ++ (gammaMap s₁.2.2 :: q₁.2 :: v₁) =
                  s₂.2.1.map alphaMap ++ (gammaMap s₂.2.2 :: q₂.2 :: v₂) := by
                simpa using (TreePt.edge.inj hq).1
              rcases alpha_gamma_unique heq with ⟨hw, hl, hrest⟩
              exact ⟨hw, hl, (List.cons.inj hrest).1⟩
            | leaf f₂ => rw [hp1, hp2, subEmb_edge, subEmb_leaf] at hq; cases hq
          | leaf f₁ =>
            cases hp2 : p₂.1 with
            | root => exact False.elim (p₂.2 hp2)
            | edge v₂ t₂ => rw [hp1, hp2, subEmb_leaf, subEmb_edge] at hq; cases hq
            | leaf f₂ =>
              rw [hp1, hp2, subEmb_leaf, subEmb_leaf] at hq
              rcases prepend_gamma_unique (TreePt.leaf.inj hq) with ⟨hw, hl, hj, _⟩
              exact ⟨hw, hl, hj⟩
        have hs : s₁ = s₂ := by
          rcases h1 : s₁ with ⟨k₁, w₁, l₁⟩
          rcases h2 : s₂ with ⟨k₂, w₂, l₂⟩
          have hk' : k₁ = k₂ := (congrArg Prod.fst h1).symm.trans (hk.trans (congrArg Prod.fst h2))
          have hw' : w₁ = w₂ := by simpa [h1, h2] using hmatch.1
          have hl' : l₁ = l₂ := by simpa [h1, h2] using hmatch.2.1
          rw [hk', hw', hl']
        have hqm : q₁.1 = q₂.1 := stickEquiv.symm.injective hs
        have hqeq : q₁ = q₂ := Prod.ext hqm hmatch.2.2
        have hr : r₁ = r₂ := pairEquiv.symm.injective hqeq
        subst hr
        have hp : p₁ = p₂ := Subtype.ext (subEmb_injective _ hq)
        rw [hp]
  have hsurj : Function.Surjective absorbYP := by
    intro y
    cases y with
    | inl z => exact ⟨Sum.inl (Sum.inl (Sum.inl z)), rfl⟩
    | inr pr =>
      rcases pr with ⟨k, ⟨q, hq⟩⟩
      have hbf : Sum.inr ⟨k, ⟨q, hq⟩⟩ = bFiber dataY k q := (bFiberY_inr hq).symm
      rw [hbf]
      cases q with
      | root => exact False.elim (hq rfl)
      | edge u t =>
        rcases word_alpha_gamma_split u with ⟨w, rfl⟩ | ⟨w, l, rest, rfl⟩
        · rcases sigmaPos_surjective t with ⟨s, rfl⟩
          exact ⟨Sum.inl (Sum.inl (Sum.inr ⟨k, ⟨TreePt.edge w s, TreePt.noConfusion⟩⟩)), rfl⟩
        · cases rest with
          | nil =>
            let m : ℕ := stickEquiv (k, w, l)
            let x : UnitI := ⟨t.1, le_of_lt t.2.1, t.2.2⟩
            have hx : x ≠ unitZero := fun h =>
              ne_of_gt t.2.1 (congrArg Subtype.val h)
            refine ⟨Sum.inl (Sum.inr ⟨m, ⟨x, hx⟩⟩), ?_⟩
            have hsm : stickEquiv.symm m = (k, w, l) := stickEquiv.symm_apply_apply _
            dsimp only [absorbYP, absorbX]
            rw [hsm]
          | cons j v =>
            let m : ℕ := stickEquiv (k, w, l)
            let r : ℕ := pairEquiv (m, j)
            refine ⟨Sum.inr ⟨r, ⟨TreePt.edge v t, TreePt.noConfusion⟩⟩, ?_⟩
            have hpr : pairEquiv.symm r = (m, j) := pairEquiv.symm_apply_apply _
            have hsm : stickEquiv.symm m = (k, w, l) := stickEquiv.symm_apply_apply _
            dsimp only [absorbYP]
            rw [hpr, hsm, subEmb_edge]
            simp
      | leaf g =>
        by_cases hgam : ∃ n : ℕ, ∃ l : ℕ, g n = gammaMap l
        · classical
          let n : ℕ := Nat.find hgam
          rcases Nat.find_spec hgam with ⟨l, hgn⟩
          have hprev : ∀ i < n, ∃ a : ℕ, g i = alphaMap a := by
            intro i hi
            cases hsym : dyadEquiv.symm (g i) with
            | inl a =>
              exact ⟨a, by
                simpa [alphaMap] using
                  (dyadEquiv.apply_symm_apply (g i)).symm.trans (congrArg dyadEquiv hsym)⟩
            | inr l' =>
              have hgl : g i = gammaMap l' := by
                simpa [gammaMap] using
                  (dyadEquiv.apply_symm_apply (g i)).symm.trans (congrArg dyadEquiv hsym)
              exact False.elim (Nat.find_min hgam hi ⟨l', hgl⟩)
          let w : List ℕ := List.ofFn (fun i : Fin n => (hprev i.1 i.2).choose)
          let j : ℕ := g (n + 1)
          let h : ℕ → ℕ := fun i => g (n + 2 + i)
          have hg_eq : g = prependSeq (w.map alphaMap ++ [gammaMap l, j]) h := by
            have hprep : ∀ (u : List ℕ) (f : ℕ → ℕ) (i : ℕ),
                prependSeq u f i = if hi : i < u.length then u[i] else f (i - u.length) := by
              intro u f
              induction u with
              | nil => intro i; simp [prependSeq]
              | cons b u ih =>
                intro idx
                cases idx with
                | zero => simp [prependSeq]
                | succ k' =>
                  simp only [prependSeq, ih k', List.length_cons, Nat.succ_lt_succ_iff,
                    List.getElem_cons_succ, Nat.succ_sub_succ_eq_sub]
            ext i
            rw [hprep]
            have hlen : (w.map alphaMap ++ [gammaMap l, j]).length = n + 2 := by simp [w]
            by_cases hi : i < n
            · have hi2 : i < (w.map alphaMap ++ [gammaMap l, j]).length := by omega
              rw [dif_pos hi2, List.getElem_append_left (by simp [w, hi])]
              simp only [List.getElem_map, w, List.getElem_ofFn]
              exact (hprev i hi).choose_spec
            · by_cases hin : i = n
              · subst hin
                have hi2 : n < (w.map alphaMap ++ [gammaMap l, j]).length := by omega
                rw [dif_pos hi2, List.getElem_append_right (by simp [w])]
                simpa [w] using hgn
              · by_cases hin1 : i = n + 1
                · subst hin1
                  have hi2 : n + 1 < (w.map alphaMap ++ [gammaMap l, j]).length := by omega
                  rw [dif_pos hi2, List.getElem_append_right (by simp [w])]
                  have hidx : n + 1 - (w.map alphaMap).length = 1 := by simp [w]
                  simp only [hidx]; rfl
                · have hi2 : ¬ i < (w.map alphaMap ++ [gammaMap l, j]).length := by omega
                  rw [dif_neg hi2, hlen]
                  simp only [h]
                  congr 1; omega
          let m : ℕ := stickEquiv (k, w, l)
          let r : ℕ := pairEquiv (m, j)
          refine ⟨Sum.inr ⟨r, ⟨TreePt.leaf h, TreePt.noConfusion⟩⟩, ?_⟩
          have hpr : pairEquiv.symm r = (m, j) := pairEquiv.symm_apply_apply _
          have hsm : stickEquiv.symm m = (k, w, l) := stickEquiv.symm_apply_apply _
          dsimp only [absorbYP]
          rw [hpr, hsm, subEmb_leaf, ← hg_eq]
        · have hall : ∀ n : ℕ, ∃ a : ℕ, g n = alphaMap a := by
            intro n
            cases hsym : dyadEquiv.symm (g n) with
            | inl a =>
              exact ⟨a, by
                simpa [alphaMap] using
                  (dyadEquiv.apply_symm_apply (g n)).symm.trans (congrArg dyadEquiv hsym)⟩
            | inr l =>
              have hgl : g n = gammaMap l := by
                simpa [gammaMap] using
                  (dyadEquiv.apply_symm_apply (g n)).symm.trans (congrArg dyadEquiv hsym)
              exact False.elim (hgam ⟨n, l, hgl⟩)
          let f : ℕ → ℕ := fun n => (hall n).choose
          have hgf : (fun n => alphaMap (f n)) = g :=
            funext fun n => ((hall n).choose_spec).symm
          refine ⟨Sum.inl (Sum.inl (Sum.inr ⟨k, ⟨TreePt.leaf f, TreePt.noConfusion⟩⟩)), ?_⟩
          dsimp only [absorbYP, absorbX, absorbY, treePsi]
          rw [hgf]
  exact ⟨hinj, hsurj⟩

private noncomputable def absorbHomeo : SpaceYPlus ≃ₜ SpaceY :=
  Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective absorbYP absorbYP_bijective)
    (show Continuous (Equiv.ofBijective absorbYP absorbYP_bijective) from absorbYP_continuous)

/-! #### Bidirectional metric extension preserving `L(·, h)` for every `h : ℝ → ℝ` -/

private lemma spaceY_L_id_top {d : SpaceY → SpaceY → ℝ}
    (hd : IsMetric d) (ht : InducesTopology d) : L d id = ⊤ :=
  L_id_eq_top_of_square_embedding (bInl dataY) (bInl_continuous dataY)
    (bInl_injective dataY) hd ht

private lemma spaceX_L_id_top {d : SpaceX → SpaceX → ℝ}
    (hd : IsMetric d) (ht : InducesTopology d) : L d id = ⊤ :=
  L_id_eq_top_of_square_embedding (bInl dataX ∘ bInl dataY)
    ((bInl_continuous dataX).comp (bInl_continuous dataY))
    ((bInl_injective dataX).comp (bInl_injective dataY)) hd ht

private lemma spaceY_metric_extends_to_spaceX (d : SpaceY → SpaceY → ℝ)
    (hd : IsMetric d) (ht : InducesTopology d) :
    ∃ d' : SpaceX → SpaceX → ℝ, IsMetric d' ∧ InducesTopology d' ∧
      (∃ (f : SpaceY → SpaceX) (r : SpaceX → SpaceY),
        Continuous f ∧ Continuous r ∧ (∀ y, r (f y) = y) ∧
        (∀ y₁ y₂, d' (f y₁) (f y₂) = d y₁ y₂) ∧
        (∀ x₁ x₂, d (r x₁) (r x₂) ≤ d' x₁ x₂)) ∧
      ∀ h : ℝ → ℝ, L d h = L d' h := by
  refine ⟨bDist dataX d, bDist_isMetric dataX hd, bDist_inducesTopology dataX hd ht,
    ⟨bInl dataX, bRetract dataX, bInl_continuous dataX, bRetract_continuous dataX,
      fun _ => rfl, bDist_bInl dataX d, bRetract_nonexpansive dataX hd⟩,
    fun h => (bouquet_L_eq dataX hd ht (spaceY_L_id_top hd ht) h).symm⟩

private lemma spaceX_metric_extends_to_spaceY (d : SpaceX → SpaceX → ℝ)
    (hd : IsMetric d) (ht : InducesTopology d) :
    ∃ d' : SpaceY → SpaceY → ℝ, IsMetric d' ∧ InducesTopology d' ∧
      (∃ (f : SpaceX → SpaceY) (r : SpaceY → SpaceX),
        Continuous f ∧ Continuous r ∧ (∀ x, r (f x) = x) ∧
        (∀ x₁ x₂, d' (f x₁) (f x₂) = d x₁ x₂) ∧
        (∀ y₁ y₂, d (r y₁) (r y₂) ≤ d' y₁ y₂)) ∧
      ∀ h : ℝ → ℝ, L d h = L d' h := by
  let dP : SpaceYPlus → SpaceYPlus → ℝ := bDist dataYP d
  have hdP : IsMetric dP := bDist_isMetric dataYP hd
  have htP : InducesTopology dP := bDist_inducesTopology dataYP hd ht
  let d' : SpaceY → SpaceY → ℝ := fun y₁ y₂ => dP (absorbHomeo.symm y₁) (absorbHomeo.symm y₂)
  refine ⟨d', isMetric_comap_equiv hdP absorbHomeo.symm.toEquiv,
    inducesTopology_comap_homeo htP absorbHomeo.symm,
    ⟨absorbHomeo ∘ bInl dataYP, bRetract dataYP ∘ absorbHomeo.symm,
      absorbHomeo.continuous.comp (bInl_continuous dataYP),
      (bRetract_continuous dataYP).comp absorbHomeo.symm.continuous,
      fun x => by simp only [Function.comp_apply, Homeomorph.symm_apply_apply]; rfl,
      fun x₁ x₂ => by
        simp only [Function.comp_apply, d', Homeomorph.symm_apply_apply, dP, bDist_bInl],
      fun y₁ y₂ => bRetract_nonexpansive dataYP hd _ _⟩,
    fun h => by
      dsimp only [d']
      exact ((bouquet_L_eq dataYP hd ht (spaceX_L_id_top hd ht) h).symm.trans
        (L_comap_equiv dP absorbHomeo.symm.toEquiv h).symm)⟩

/-! #### Open-set topological disjointness: free arcs in `SpaceX` vs. triods in `SpaceY` -/

/-- No three continuous arms `[0, 1] → ℝ` meeting solely at their common basepoint `t = 0` exist. -/
private lemma no_real_triod (g : Fin 3 → UnitI → ℝ) (hcont : ∀ i, Continuous (g i))
    (hbase : ∀ i, g i unitZero = g 0 unitZero)
    (hdisj : ∀ i j s t, (i ≠ j ∨ s ≠ t) → (s ≠ unitZero ∨ t ≠ unitZero) → g i s ≠ g j t) :
    False := by
  let c : ℝ := g 0 unitZero
  have hne : ∀ i : Fin 3, g i unitOne ≠ c := fun i h =>
    hdisj i i unitOne unitZero
      (Or.inr fun hc => by have := congrArg Subtype.val hc; norm_num [unitOne, unitZero] at this)
      (Or.inl fun hc => by have := congrArg Subtype.val hc; norm_num [unitOne, unitZero] at this)
      (h.trans (hbase i).symm)
  have hsame : ∀ (i j : Fin 3), i ≠ j →
      (c < g i unitOne ∧ c < g j unitOne) ∨ (g i unitOne < c ∧ g j unitOne < c) → False := by
    intro i j hij hcases
    let lift : Fin 3 → ℝ → ℝ := fun a x =>
      g a ⟨max 0 (min 1 x), le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
    have hlc : ∀ a, ContinuousOn (lift a) (Set.Icc 0 1) := fun a =>
      ((hcont a).comp ((continuous_const.max (continuous_const.min continuous_id)).subtype_mk
        _)).continuousOn
    have hl0 : ∀ a, lift a 0 = c := fun a => by
      dsimp only [lift]
      rw [show (⟨max 0 (min 1 (0 : ℝ)), le_max_left _ _,
        max_le zero_le_one (min_le_left _ _)⟩ : UnitI) = unitZero from
        Subtype.ext (by norm_num [unitZero]), hbase a]
    have hl1 : ∀ a, lift a 1 = g a unitOne := fun a => by
      dsimp only [lift]
      rw [show (⟨max 0 (min 1 (1 : ℝ)), le_max_left _ _,
        max_le zero_le_one (min_le_left _ _)⟩ : UnitI) = unitOne from
        Subtype.ext (by norm_num [unitOne])]
    rcases hcases with ⟨hi, hj⟩ | ⟨hi, hj⟩
    · let y : ℝ := min (g i unitOne) (g j unitOne)
      have hyc : c < y := lt_min hi hj
      have hmi : y ∈ Set.Icc (lift i 0) (lift i 1) :=
        ⟨(hl0 i).symm ▸ le_of_lt hyc, (hl1 i).symm ▸ min_le_left _ _⟩
      have hmj : y ∈ Set.Icc (lift j 0) (lift j 1) :=
        ⟨(hl0 j).symm ▸ le_of_lt hyc, (hl1 j).symm ▸ min_le_right _ _⟩
      rcases intermediate_value_Icc zero_le_one (hlc i) hmi with ⟨s, hs, hsy⟩
      rcases intermediate_value_Icc zero_le_one (hlc j) hmj with ⟨t, ht, hty⟩
      have hs0 : s ≠ 0 := fun h => by subst h; linarith [hl0 i]
      let su : UnitI := ⟨s, hs⟩
      let tu : UnitI := ⟨t, ht⟩
      have hsu_eq : g i su = y := by
        have h1 : lift i s = g i su := by
          dsimp only [lift]; congr 1
          exact Subtype.ext (by simp [su, min_eq_right hs.2, max_eq_right hs.1])
        exact h1.symm.trans hsy
      have htu_eq : g j tu = y := by
        have h1 : lift j t = g j tu := by
          dsimp only [lift]; congr 1
          exact Subtype.ext (by simp [tu, min_eq_right ht.2, max_eq_right ht.1])
        exact h1.symm.trans hty
      exact hdisj i j su tu (Or.inl hij) (Or.inl fun h => hs0 (congrArg Subtype.val h))
        (hsu_eq.trans htu_eq.symm)
    · let y : ℝ := max (g i unitOne) (g j unitOne)
      have hyc : y < c := max_lt hi hj
      have hci : ContinuousOn (fun x => -lift i x) (Set.Icc 0 1) := (hlc i).neg
      have hcj : ContinuousOn (fun x => -lift j x) (Set.Icc 0 1) := (hlc j).neg
      have hmi : -y ∈ Set.Icc (-lift i 0) (-lift i 1) :=
        ⟨by linarith [hl0 i], by linarith [hl1 i, le_max_left (g i unitOne) (g j unitOne)]⟩
      have hmj : -y ∈ Set.Icc (-lift j 0) (-lift j 1) :=
        ⟨by linarith [hl0 j], by linarith [hl1 j, le_max_right (g i unitOne) (g j unitOne)]⟩
      rcases intermediate_value_Icc zero_le_one hci hmi with ⟨s, hs, hsy⟩
      rcases intermediate_value_Icc zero_le_one hcj hmj with ⟨t, ht, hty⟩
      have hs0 : s ≠ 0 := fun h => by subst h; linarith [hl0 i]
      let su : UnitI := ⟨s, hs⟩
      let tu : UnitI := ⟨t, ht⟩
      have hsu_eq : g i su = y := by
        have h1 : lift i s = g i su := by
          dsimp only [lift]; congr 1
          exact Subtype.ext (by simp [su, min_eq_right hs.2, max_eq_right hs.1])
        dsimp only at hsy; linarith
      have htu_eq : g j tu = y := by
        have h1 : lift j t = g j tu := by
          dsimp only [lift]; congr 1
          exact Subtype.ext (by simp [tu, min_eq_right ht.2, max_eq_right ht.1])
        dsimp only at hty; linarith
      exact hdisj i j su tu (Or.inl hij) (Or.inl fun h => hs0 (congrArg Subtype.val h))
        (hsu_eq.trans htu_eq.symm)
  rcases lt_or_gt_of_ne (hne 0) with h0 | h0 <;>
    rcases lt_or_gt_of_ne (hne 1) with h1 | h1 <;>
    rcases lt_or_gt_of_ne (hne 2) with h2 | h2
  · exact hsame 0 1 (by intro h; cases h) (Or.inr ⟨h0, h1⟩)
  · exact hsame 0 1 (by intro h; cases h) (Or.inr ⟨h0, h1⟩)
  · exact hsame 0 2 (by intro h; cases h) (Or.inr ⟨h0, h2⟩)
  · exact hsame 1 2 (by intro h; cases h) (Or.inl ⟨h1, h2⟩)
  · exact hsame 1 2 (by intro h; cases h) (Or.inr ⟨h1, h2⟩)
  · exact hsame 0 2 (by intro h; cases h) (Or.inl ⟨h0, h2⟩)
  · exact hsame 0 1 (by intro h; cases h) (Or.inl ⟨h0, h1⟩)
  · exact hsame 0 1 (by intro h; cases h) (Or.inl ⟨h0, h1⟩)

/-- Every nonempty open subset `V ⊆ SpaceY` contains a topological triod. -/
private lemma spaceY_open_has_triod {V : Set SpaceY} (hVo : IsOpen V) (hVne : V.Nonempty) :
    ∃ γ : Fin 3 → UnitI → SpaceY,
      (∀ i, Continuous (γ i)) ∧
      (∀ i s, γ i s ∈ V) ∧
      (∀ i, γ i unitZero = γ 0 unitZero) ∧
      (∀ i j s t, (i ≠ j ∨ s ≠ t) → (s ≠ unitZero ∨ t ≠ unitZero) → γ i s ≠ γ j t) := by
  rcases hVne with ⟨y₀, hy₀⟩
  rcases Metric.isOpen_iff.mp hVo y₀ hy₀ with ⟨r₀, hr₀, hball₀⟩
  -- Find a branch point `q = bFiber dataY k (TreePt.edge w (dyad0Pos j)) ∈ V`.
  have hbranch : ∃ (k : ℕ) (w : List ℕ) (j : ℕ),
      bFiber dataY k (TreePt.edge w (dyad0Pos j)) ∈ V := by
    cases y₀ with
    | inl z =>
      rcases denseSquare_near z (half_pos hr₀) with ⟨k, hk⟩
      rcases dyad0_dense le_rfl (lt_min (div_pos (half_pos hr₀) (treeScale_pos k)) zero_lt_one)
          (min_le_right _ _) with ⟨j, _, hj⟩
      refine ⟨k, [], j, hball₀ ?_⟩
      have hne : TreePt.edge [] (dyad0Pos j) ≠ TreePt.root := by simp
      have hcm := dist_comm (bFiber dataY k (TreePt.edge [] (dyad0Pos j))) (bInl dataY z)
      change dist (bFiber dataY k (TreePt.edge [] (dyad0Pos j))) (bInl dataY z) < r₀
      rw [hcm, bFiberY_inr hne]
      change 0 + dist z (denseSquare k) + treeScale k * dist TreePt.root _ < r₀
      have hmul : treeScale k * dist TreePt.root (TreePt.edge [] (dyad0Pos j)) < r₀ / 2 := by
        have hd : dist TreePt.root (TreePt.edge [] (dyad0Pos j)) < (r₀ / 2) / treeScale k := by
          change treeDist TreePt.root _ < _
          rw [treeDist_root_left]
          exact hj.trans_le (min_le_left _ _)
        have := mul_lt_mul_of_pos_left hd (treeScale_pos k)
        rwa [mul_div_cancel₀ (r₀ / 2) (ne_of_gt (treeScale_pos k))] at this
      linarith
    | inr pr =>
      rcases pr with ⟨k, u⟩
      rcases tree_exists_edge_near u.1 (div_pos hr₀ (treeScale_pos k)) with ⟨w, j, hwj⟩
      refine ⟨k, w, j, hball₀ ?_⟩
      have hcm := dist_comm (bFiber dataY k (TreePt.edge w (dyad0Pos j)))
        (Sum.inr ⟨k, u⟩ : SpaceY)
      have hd := bDist_bFiber dataY (isMetric_dist SquareZ) k u.1 (TreePt.edge w (dyad0Pos j))
      change dist (bFiber dataY k (TreePt.edge w (dyad0Pos j))) (Sum.inr ⟨k, u⟩ : SpaceY) < r₀
      rw [hcm, show (Sum.inr ⟨k, u⟩ : SpaceY) = bFiber dataY k u.1 from (bFiberY_inr u.2).symm]
      change bDist dataY dist (bFiber dataY k u.1)
        (bFiber dataY k (TreePt.edge w (dyad0Pos j))) < r₀
      rw [hd]
      have hmul : treeScale k * treeDist u.1 (TreePt.edge w (dyad0Pos j)) < r₀ := by
        have := mul_lt_mul_of_pos_left hwj (treeScale_pos k)
        rwa [mul_div_cancel₀ r₀ (ne_of_gt (treeScale_pos k))] at this
      exact hmul
  rcases hbranch with ⟨k, w, j, hqV⟩
  let q₀ : TreePt := TreePt.edge w (dyad0Pos j)
  rcases Metric.isOpen_iff.mp hVo (bFiber dataY k q₀) hqV with ⟨r, hr, hball⟩
  let δ : ℝ := min (min (dyad0 j / 2) ((1 - dyad0 j) / 2))
    (r / (2 * (treeScale k * wordScale w)))
  have hδ : 0 < δ := lt_min
    (lt_min (half_pos (dyad0_pos j)) (half_pos (sub_pos.mpr (dyad0_lt_one j))))
    (div_pos hr (mul_pos (by norm_num) (mul_pos (treeScale_pos k) (wordScale_pos w))))
  have hδ_lo : δ ≤ dyad0 j / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have hδ_hi : δ ≤ (1 - dyad0 j) / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hδ_r : treeScale k * (wordScale w * δ) < r := by
    have hle : δ ≤ r / (2 * (treeScale k * wordScale w)) := min_le_right _ _
    have hpos : 0 < treeScale k * wordScale w := mul_pos (treeScale_pos k) (wordScale_pos w)
    have hmul := mul_le_mul_of_nonneg_left hle (le_of_lt hpos)
    have heq : (treeScale k * wordScale w) * (r / (2 * (treeScale k * wordScale w))) = r / 2 := by
      set A : ℝ := treeScale k * wordScale w
      have hAne : A ≠ 0 := ne_of_gt hpos
      field_simp [hAne]
    linarith
  have hδ_lt1 : δ ≤ 1 := by linarith [dyad0_lt_one j]
  let armT : Fin 3 → UnitI → TreePt
    | ⟨0, _⟩, s => subEmb w (rootArc ⟨dyad0 j - δ * s.1,
        by nlinarith [s.2.2, dyad0_pos j], by nlinarith [s.2.1, dyad0_lt_one j]⟩)
    | ⟨1, _⟩, s => subEmb w (rootArc ⟨dyad0 j + δ * s.1,
        by nlinarith [s.2.1, dyad0_pos j], by nlinarith [s.2.2, dyad0_lt_one j]⟩)
    | ⟨2, _⟩, s => subEmb (w ++ [j]) (rootArc ⟨δ * s.1,
        mul_nonneg (le_of_lt hδ) s.2.1,
        mul_le_one₀ hδ_lt1 s.2.1 s.2.2⟩)
  let γ : Fin 3 → UnitI → SpaceY := fun i s => bFiber dataY k (armT i s)
  have harm_cont : ∀ i : Fin 3, Continuous (armT i) := by
    intro ⟨i, hi⟩
    match i, hi with
    | 0, _ =>
      exact (subEmb_continuous w).comp (rootArc_continuous.comp
        ((continuous_const.sub (continuous_const.mul continuous_subtype_val)).subtype_mk _))
    | 1, _ =>
      exact (subEmb_continuous w).comp (rootArc_continuous.comp
        ((continuous_const.add (continuous_const.mul continuous_subtype_val)).subtype_mk _))
    | 2, _ =>
      exact (subEmb_continuous (w ++ [j])).comp (rootArc_continuous.comp
        ((continuous_const.mul continuous_subtype_val).subtype_mk _))
  have harm_base : ∀ i : Fin 3, armT i unitZero = q₀ := by
    have h0 : subEmb w (rootArc (dyad0Unit j)) = q₀ := by
      have hra : rootArc (dyad0Unit j) = TreePt.edge [] (dyad0Pos j) :=
        dif_neg (ne_of_gt (dyad0_pos j))
      rw [hra, subEmb_edge, List.append_nil]
    intro ⟨i, hi⟩
    match i, hi with
    | 0, _ =>
      have : (⟨dyad0 j - δ * 0, by nlinarith [dyad0_pos j],
        by nlinarith [dyad0_lt_one j]⟩ : UnitI) = dyad0Unit j := Subtype.ext (by simp [dyad0Unit])
      dsimp only [armT, unitZero]; rwa [this]
    | 1, _ =>
      have : (⟨dyad0 j + δ * 0, by nlinarith [dyad0_pos j],
        by nlinarith [dyad0_lt_one j]⟩ : UnitI) = dyad0Unit j := Subtype.ext (by simp [dyad0Unit])
      dsimp only [armT, unitZero]; rwa [this]
    | 2, _ =>
      have : (⟨δ * 0, mul_nonneg (le_of_lt hδ) le_rfl,
        mul_le_one₀ hδ_lt1 le_rfl zero_le_one⟩ : UnitI) = unitZero :=
        Subtype.ext (by simp [unitZero])
      dsimp only [armT, unitZero]; rw [this]
      have hra : rootArc unitZero = TreePt.root := dif_pos rfl
      rw [hra, subEmb_cons_root]
  have harm_ne_root : ∀ i s, armT i s ≠ TreePt.root := by
    intro ⟨i, hi⟩ s
    match i, hi with
    | 0, _ =>
      have hpos : 0 < dyad0 j - δ * s.1 := by nlinarith [s.2.2, dyad0_pos j]
      dsimp only [armT]; rw [rootArc_pos _ hpos, subEmb_edge]; exact TreePt.noConfusion
    | 1, _ =>
      have hpos : 0 < dyad0 j + δ * s.1 := by nlinarith [s.2.1, dyad0_pos j]
      dsimp only [armT]; rw [rootArc_pos _ hpos, subEmb_edge]; exact TreePt.noConfusion
    | 2, _ => exact subEmb_ne_root_of_nonempty (by simp) _
  have harm_inV : ∀ i s, γ i s ∈ V := by
    intro ⟨i, hi⟩ s
    apply hball
    have hd := bDist_bFiber dataY (isMetric_dist SquareZ) k (armT ⟨i, hi⟩ s) q₀
    change bDist dataY dist (bFiber dataY k (armT ⟨i, hi⟩ s)) (bFiber dataY k q₀) < r
    rw [hd, ← harm_base ⟨i, hi⟩]
    change treeScale k * dist (armT ⟨i, hi⟩ s) (armT ⟨i, hi⟩ unitZero) < r
    match i, hi with
    | 0, _ =>
      simp only [armT, treeDist_subEmb, rootArc_isometry, unitZero]
      have habs : |(dyad0 j - δ * s.1) - (dyad0 j - δ * 0)| ≤ δ := by
        rw [show (dyad0 j - δ * s.1) - (dyad0 j - δ * 0) = -(δ * s.1) by ring, abs_neg,
            abs_of_nonneg (mul_nonneg (le_of_lt hδ) s.2.1)]
        exact mul_le_of_le_one_right (le_of_lt hδ) s.2.2
      exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left habs
        (le_of_lt (wordScale_pos w))) (le_of_lt (treeScale_pos k))).trans_lt hδ_r
    | 1, _ =>
      simp only [armT, treeDist_subEmb, rootArc_isometry, unitZero]
      have habs : |(dyad0 j + δ * s.1) - (dyad0 j + δ * 0)| ≤ δ := by
        rw [show (dyad0 j + δ * s.1) - (dyad0 j + δ * 0) = δ * s.1 by ring,
            abs_of_nonneg (mul_nonneg (le_of_lt hδ) s.2.1)]
        exact mul_le_of_le_one_right (le_of_lt hδ) s.2.2
      exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left habs
        (le_of_lt (wordScale_pos w))) (le_of_lt (treeScale_pos k))).trans_lt hδ_r
    | 2, _ =>
      simp only [armT, treeDist_subEmb, rootArc_isometry, unitZero]
      have hsc : wordScale (w ++ [j]) ≤ wordScale w := by
        rw [wordScale_append]; simp only [wordScale, mul_one]
        exact mul_le_of_le_one_right (le_of_lt (wordScale_pos w))
          ((branchFactor_le_quarter j).trans (by norm_num))
      have habs : |δ * s.1 - δ * 0| ≤ δ := by
        rw [mul_zero, sub_zero, abs_of_nonneg (mul_nonneg (le_of_lt hδ) s.2.1)]
        exact mul_le_of_le_one_right (le_of_lt hδ) s.2.2
      exact (mul_le_mul_of_nonneg_left (mul_le_mul hsc habs (abs_nonneg _)
        (le_of_lt (wordScale_pos w))) (le_of_lt (treeScale_pos k))).trans_lt hδ_r
  have harm_edge : ∀ (i : Fin 3) (s : UnitI), s ≠ unitZero →
      (i = 0 → ∃ t : PosUnit, armT i s = TreePt.edge w t ∧ t.1 = dyad0 j - δ * s.1) ∧
      (i = 1 → ∃ t : PosUnit, armT i s = TreePt.edge w t ∧ t.1 = dyad0 j + δ * s.1) ∧
      (i = 2 → ∃ t : PosUnit, armT i s = TreePt.edge (w ++ [j]) t ∧ t.1 = δ * s.1) := by
    intro i s hs
    have hs_pos : 0 < s.1 := lt_of_le_of_ne s.2.1 fun h => hs (Subtype.ext h.symm)
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
    · subst h
      have hp : 0 < dyad0 j - δ * s.1 := by nlinarith [s.2.2, dyad0_pos j]
      exact ⟨⟨dyad0 j - δ * s.1, hp, by nlinarith [s.2.1, dyad0_lt_one j]⟩,
        by dsimp only [armT]; rw [rootArc_pos _ hp, subEmb_edge, List.append_nil], rfl⟩
    · subst h
      have hp : 0 < dyad0 j + δ * s.1 := by nlinarith [s.2.1, dyad0_pos j]
      exact ⟨⟨dyad0 j + δ * s.1, hp, by nlinarith [s.2.2, dyad0_lt_one j]⟩,
        by dsimp only [armT]; rw [rootArc_pos _ hp, subEmb_edge, List.append_nil], rfl⟩
    · subst h
      have hp : 0 < δ * s.1 := mul_pos hδ hs_pos
      exact ⟨⟨δ * s.1, hp, mul_le_one₀ hδ_lt1 s.2.1 s.2.2⟩,
        by dsimp only [armT]; rw [rootArc_pos _ hp, subEmb_edge, List.append_nil], rfl⟩
  have harm_val : ∀ (i : Fin 3) (s : UnitI),
      (i = 0 → ∃ t : PosUnit, armT i s = TreePt.edge w t ∧ t.1 = dyad0 j - δ * s.1) ∧
      (i = 1 → ∃ t : PosUnit, armT i s = TreePt.edge w t ∧ t.1 = dyad0 j + δ * s.1) := by
    intro i s
    refine ⟨fun h => ?_, fun h => ?_⟩
    · subst h
      have hp : 0 < dyad0 j - δ * s.1 := by nlinarith [s.2.2, dyad0_pos j]
      exact ⟨⟨dyad0 j - δ * s.1, hp, by nlinarith [s.2.1, dyad0_lt_one j]⟩,
        by dsimp only [armT]; rw [rootArc_pos _ hp, subEmb_edge, List.append_nil], rfl⟩
    · subst h
      have hp : 0 < dyad0 j + δ * s.1 := by nlinarith [s.2.1, dyad0_pos j]
      exact ⟨⟨dyad0 j + δ * s.1, hp, by nlinarith [s.2.2, dyad0_lt_one j]⟩,
        by dsimp only [armT]; rw [rootArc_pos _ hp, subEmb_edge, List.append_nil], rfl⟩
  refine ⟨γ, fun i => @Continuous.comp UnitI TreePt SpaceY _ _ _ _ _
    (bFiber_continuous dataY k) (harm_cont i), harm_inV,
    fun i => congrArg (bFiber dataY k) ((harm_base i).trans (harm_base 0).symm), ?_⟩
  intro i j' s t hijst hst heq
  dsimp only [γ] at heq
  rw [bFiberY_inr (harm_ne_root i s), bFiberY_inr (harm_ne_root j' t)] at heq
  have haeq : armT i s = armT j' t :=
    congrArg Subtype.val (eq_of_heq (Sigma.mk.inj (Sum.inr.inj heq)).2)
  have hs_pos_iff : ∀ u : UnitI, u ≠ unitZero → 0 < u.1 := fun u hu =>
    lt_of_le_of_ne u.2.1 fun h => hu (Subtype.ext h.symm)
  have hcheck : ∀ (a b : Fin 3) (u v : UnitI),
      (a ≠ b ∨ u ≠ v) → u ≠ unitZero → armT a u = armT b v → False := by
    intro ⟨a, ha⟩ ⟨b, hb⟩ u v hab hu he
    have hup : 0 < δ * u.1 := mul_pos hδ (hs_pos_iff u hu)
    have hvp : 0 ≤ δ * v.1 := mul_nonneg (le_of_lt hδ) v.2.1
    match a, ha, b, hb with
    | 0, _, 0, _ =>
      rcases (harm_val 0 u).1 rfl with ⟨t₁, h1, hv1⟩
      rcases (harm_val 0 v).1 rfl with ⟨t₂, h2, hv2⟩
      rw [h1, h2] at he
      have htv : t₁.1 = t₂.1 := congrArg Subtype.val (TreePt.edge.inj he).2
      have huv : u.1 = v.1 := mul_left_cancel₀ (ne_of_gt hδ) (by linarith)
      exact hab.elim (fun h => h rfl) (fun h => h (Subtype.ext huv))
    | 0, _, 1, _ =>
      rcases (harm_val 0 u).1 rfl with ⟨t₁, h1, hv1⟩
      rcases (harm_val 1 v).2 rfl with ⟨t₂, h2, hv2⟩
      rw [h1, h2] at he
      have htv : t₁.1 = t₂.1 := congrArg Subtype.val (TreePt.edge.inj he).2
      linarith
    | 0, _, 2, _ =>
      by_cases hv : v = unitZero
      · subst hv; rw [harm_base 2] at he
        rcases (harm_val 0 u).1 rfl with ⟨t₁, h1, hv1⟩
        rw [h1] at he
        have htv : t₁.1 = dyad0 j := congrArg Subtype.val (TreePt.edge.inj he).2
        linarith
      · rcases (harm_val 0 u).1 rfl with ⟨t₁, h1, _⟩
        rcases (harm_edge 2 v hv).2.2 rfl with ⟨t₂, h2, _⟩
        rw [h1, h2] at he
        have hlen := congrArg List.length (TreePt.edge.inj he).1
        simp at hlen
    | 1, _, 0, _ =>
      rcases (harm_val 1 u).2 rfl with ⟨t₁, h1, hv1⟩
      rcases (harm_val 0 v).1 rfl with ⟨t₂, h2, hv2⟩
      rw [h1, h2] at he
      have htv : t₁.1 = t₂.1 := congrArg Subtype.val (TreePt.edge.inj he).2
      linarith
    | 1, _, 1, _ =>
      rcases (harm_val 1 u).2 rfl with ⟨t₁, h1, hv1⟩
      rcases (harm_val 1 v).2 rfl with ⟨t₂, h2, hv2⟩
      rw [h1, h2] at he
      have htv : t₁.1 = t₂.1 := congrArg Subtype.val (TreePt.edge.inj he).2
      have huv : u.1 = v.1 := mul_left_cancel₀ (ne_of_gt hδ) (by linarith)
      exact hab.elim (fun h => h rfl) (fun h => h (Subtype.ext huv))
    | 1, _, 2, _ =>
      by_cases hv : v = unitZero
      · subst hv; rw [harm_base 2] at he
        rcases (harm_val 1 u).2 rfl with ⟨t₁, h1, hv1⟩
        rw [h1] at he
        have htv : t₁.1 = dyad0 j := congrArg Subtype.val (TreePt.edge.inj he).2
        linarith
      · rcases (harm_val 1 u).2 rfl with ⟨t₁, h1, _⟩
        rcases (harm_edge 2 v hv).2.2 rfl with ⟨t₂, h2, _⟩
        rw [h1, h2] at he
        have hlen := congrArg List.length (TreePt.edge.inj he).1
        simp at hlen
    | 2, _, 0, _ =>
      rcases (harm_edge 2 u hu).2.2 rfl with ⟨t₁, h1, _⟩
      rcases (harm_val 0 v).1 rfl with ⟨t₂, h2, _⟩
      rw [h1, h2] at he
      have hlen := congrArg List.length (TreePt.edge.inj he).1
      simp at hlen
    | 2, _, 1, _ =>
      rcases (harm_edge 2 u hu).2.2 rfl with ⟨t₁, h1, _⟩
      rcases (harm_val 1 v).2 rfl with ⟨t₂, h2, _⟩
      rw [h1, h2] at he
      have hlen := congrArg List.length (TreePt.edge.inj he).1
      simp at hlen
    | 2, _, 2, _ =>
      by_cases hv : v = unitZero
      · subst hv; rw [harm_base 2] at he
        rcases (harm_edge 2 u hu).2.2 rfl with ⟨t₁, h1, _⟩
        rw [h1] at he
        have hlen := congrArg List.length (TreePt.edge.inj he).1
        simp at hlen
      · rcases (harm_edge 2 u hu).2.2 rfl with ⟨t₁, h1, hv1⟩
        rcases (harm_edge 2 v hv).2.2 rfl with ⟨t₂, h2, hv2⟩
        rw [h1, h2] at he
        have htv : t₁.1 = t₂.1 := congrArg Subtype.val (TreePt.edge.inj he).2
        have huv : u.1 = v.1 := mul_left_cancel₀ (ne_of_gt hδ) (by linarith)
        exact hab.elim (fun h => h rfl) (fun h => h (Subtype.ext huv))
  rcases hst with hs | ht
  · exact hcheck i j' s t hijst hs haeq
  · exact hcheck j' i t s (hijst.imp Ne.symm Ne.symm) ht haeq.symm

/-- Every nonempty open subset `U ⊆ SpaceX` contains a nonempty open free-arc subset embedding
continuously and injectively into `ℝ`. -/
private lemma spaceX_open_has_arc {U : Set SpaceX} (hUo : IsOpen U) (hUne : U.Nonempty) :
    ∃ (U₀ : Set SpaceX) (π : SpaceX → ℝ),
      IsOpen U₀ ∧ U₀.Nonempty ∧ U₀ ⊆ U ∧ ContinuousOn π U₀ ∧ Set.InjOn π U₀ := by
  rcases hUne with ⟨x₀, hx₀⟩
  rcases Metric.isOpen_iff.mp hUo x₀ hx₀ with ⟨r₀, hr₀, hball₀⟩
  -- Locate a point `Sum.inr ⟨m, u⟩ ∈ U` with `0 < u.1.1 < 1`.
  have hstick : ∃ (m : ℕ) (u : UnitI), 0 < u.1 ∧ u.1 < 1 ∧ bFiber dataX m u ∈ U := by
    cases x₀ with
    | inr pr =>
      rcases pr with ⟨m, ⟨u, hu⟩⟩
      have hu0 : 0 < u.1 := lt_of_le_of_ne u.2.1 fun h => hu (Subtype.ext h.symm)
      let s : ℝ := max (u.1 / 2) (u.1 - min (u.1 / 2) (r₀ / (2 * stickScale m)))
      have hs0 : 0 < s := (half_pos hu0).trans_le (le_max_left _ _)
      have hs1 : s < 1 := by
        have hpos : 0 < min (u.1 / 2) (r₀ / (2 * stickScale m)) :=
          lt_min (half_pos hu0) (div_pos hr₀ (mul_pos (by norm_num) (stickScale_pos m)))
        exact max_lt (by linarith [u.2.2]) (by linarith [u.2.2])
      let su : UnitI := ⟨s, le_of_lt hs0, le_of_lt hs1⟩
      refine ⟨m, su, hs0, hs1, hball₀ ?_⟩
      change dist (bFiber dataX m su) (Sum.inr ⟨m, ⟨u, hu⟩⟩ : SpaceX) < r₀
      rw [show (Sum.inr ⟨m, ⟨u, hu⟩⟩ : SpaceX) = bFiber dataX m u from
        (bFiber_ne dataX m hu).symm]
      have hd := bDist_bFiber dataX (isMetric_dist SpaceY) m su u
      change bDist dataX dist (bFiber dataX m su) (bFiber dataX m u) < r₀
      rw [hd]
      change stickScale m * |s - u.1| < r₀
      have hdiff : |s - u.1| ≤ r₀ / (2 * stickScale m) := by
        have hle : s = u.1 - min (u.1 / 2) (r₀ / (2 * stickScale m)) :=
          max_eq_right (by linarith [min_le_left (u.1 / 2) (r₀ / (2 * stickScale m))])
        rw [hle, show u.1 - min (u.1 / 2) (r₀ / (2 * stickScale m)) - u.1 =
          -min (u.1 / 2) (r₀ / (2 * stickScale m)) by ring, abs_neg,
          abs_of_pos (lt_min (half_pos hu0)
            (div_pos hr₀ (mul_pos (by norm_num) (stickScale_pos m))))]
        exact min_le_right _ _
      have hmul := mul_le_mul_of_nonneg_left hdiff (le_of_lt (stickScale_pos m))
      have heq : stickScale m * (r₀ / (2 * stickScale m)) = r₀ / 2 := by
        field_simp [ne_of_gt (stickScale_pos m)]
      linarith
    | inl y =>
      -- Stick attachment points `stickAttach m` are dense in `SpaceY`.
      have hdense : ∃ m : ℕ, dist (stickAttach m) y < r₀ / 2 := by
        cases y with
        | inl z =>
          rcases denseSquare_near z (by linarith : 0 < r₀ / 4) with ⟨k, hk⟩
          rcases dyad1_dense le_rfl
              (lt_min (div_pos (by linarith : 0 < r₀ / 4) (treeScale_pos k)) zero_lt_one)
              (min_le_right _ _) with ⟨l, _, hl⟩
          let m : ℕ := stickEquiv (k, [], l)
          refine ⟨m, ?_⟩
          have hst : stickAttach m =
              Sum.inr ⟨k, ⟨TreePt.edge [] (dyad1Pos l), TreePt.noConfusion⟩⟩ := by
            dsimp only [stickAttach, m]; rw [Equiv.symm_apply_apply]
            exact bFiber_ne dataY k TreePt.noConfusion
          have hcm : dist (stickAttach m) (bInl dataY z) = dist (bInl dataY z) (stickAttach m) :=
            dist_comm _ _
          change dist (stickAttach m) (bInl dataY z) < r₀ / 2
          rw [hcm, hst]
          change 0 + dist z (denseSquare k) + treeScale k * dist TreePt.root _ < r₀ / 2
          have hm : treeScale k * dist TreePt.root (TreePt.edge [] (dyad1Pos l)) < r₀ / 4 := by
            have hd : dist TreePt.root (TreePt.edge [] (dyad1Pos l)) < (r₀ / 4) / treeScale k := by
              change treeDist TreePt.root _ < _
              rw [treeDist_root_left]
              exact hl.trans_le (min_le_left _ _)
            have := mul_lt_mul_of_pos_left hd (treeScale_pos k)
            rwa [mul_div_cancel₀ (r₀ / 4) (ne_of_gt (treeScale_pos k))] at this
          linarith
        | inr pr =>
          rcases pr with ⟨k, u⟩
          rcases tree_exists_dyad1_edge_near u.1 (div_pos (half_pos hr₀) (treeScale_pos k))
            with ⟨w, l, hwl⟩
          let m : ℕ := stickEquiv (k, w, l)
          refine ⟨m, ?_⟩
          have hst : stickAttach m = bFiber dataY k (TreePt.edge w (dyad1Pos l)) := by
            dsimp only [stickAttach, m]; rw [Equiv.symm_apply_apply]
          have hcm : bDist dataY dist (stickAttach m) (Sum.inr ⟨k, u⟩) =
              bDist dataY dist (Sum.inr ⟨k, u⟩) (stickAttach m) :=
            bDist_symm dataY (isMetric_dist SquareZ) _ _
          have hd := bDist_bFiber dataY (isMetric_dist SquareZ) k u.1 (TreePt.edge w (dyad1Pos l))
          change bDist dataY dist (stickAttach m) (Sum.inr ⟨k, u⟩) < r₀ / 2
          rw [hcm, hst, show (Sum.inr ⟨k, u⟩ : SpaceY) = bFiber dataY k u.1 from
            (bFiberY_inr u.2).symm]
          rw [hd]
          change treeScale k * treeDist u.1 (TreePt.edge w (dyad1Pos l)) < r₀ / 2
          have := mul_lt_mul_of_pos_left hwl (treeScale_pos k)
          rwa [mul_div_cancel₀ (r₀ / 2) (ne_of_gt (treeScale_pos k))] at this
      rcases hdense with ⟨m, hm⟩
      let s : ℝ := min (1 / 2) (r₀ / (4 * stickScale m))
      have hs0 : 0 < s := lt_min (by norm_num)
        (div_pos hr₀ (mul_pos (by norm_num) (stickScale_pos m)))
      have hs1 : s < 1 := (min_le_left _ _).trans_lt (by norm_num)
      let su : UnitI := ⟨s, le_of_lt hs0, le_of_lt hs1⟩
      have hsu : su ≠ unitZero := fun h => ne_of_gt hs0 (congrArg Subtype.val h)
      refine ⟨m, su, hs0, hs1, hball₀ ?_⟩
      change dist (bFiber dataX m su) (bInl dataX y) < r₀
      rw [show bFiber dataX m su = Sum.inr ⟨m, ⟨su, hsu⟩⟩ from bFiber_ne dataX m hsu]
      change stickScale m * |0 - s| + dist (stickAttach m) y + 0 < r₀
      rw [zero_sub, abs_neg, abs_of_pos hs0]
      have hle : stickScale m * s ≤ r₀ / 4 := by
        have := mul_le_mul_of_nonneg_left (min_le_right (1 / 2) (r₀ / (4 * stickScale m)))
          (le_of_lt (stickScale_pos m))
        have heq : stickScale m * (r₀ / (4 * stickScale m)) = r₀ / 4 := by
          field_simp [ne_of_gt (stickScale_pos m)]
        linarith
      linarith
  rcases hstick with ⟨m, u, hu0, hu1, huU⟩
  have hune : u ≠ unitZero := fun h => ne_of_gt hu0 (congrArg Subtype.val h)
  rcases Metric.isOpen_iff.mp hUo (bFiber dataX m u) huU with ⟨r, hr, hball⟩
  let δ : ℝ := min (min (u.1 / 2) ((1 - u.1) / 2)) (r / (2 * stickScale m))
  have hδ : 0 < δ := lt_min (lt_min (half_pos hu0) (half_pos (sub_pos.mpr hu1)))
    (div_pos hr (mul_pos (by norm_num) (stickScale_pos m)))
  let U₀ : Set SpaceX := Metric.ball (bFiber dataX m u) (stickScale m * δ)
  have hδ_u : δ < u.1 := (min_le_left _ _).trans_lt ((min_le_left _ _).trans_lt (by linarith))
  have hδ_r : stickScale m * δ < r := by
    have := mul_le_mul_of_nonneg_left (min_le_right (min (u.1 / 2) ((1 - u.1) / 2))
      (r / (2 * stickScale m))) (le_of_lt (stickScale_pos m))
    have heq : stickScale m * (r / (2 * stickScale m)) = r / 2 := by
      field_simp [ne_of_gt (stickScale_pos m)]
    linarith
  have hU₀_fiber : ∀ x ∈ U₀, ∃ v : {v : UnitI // v ≠ unitZero}, x = Sum.inr ⟨m, v⟩ := by
    intro x hx
    change dist x (bFiber dataX m u) < stickScale m * δ at hx
    rw [show bFiber dataX m u = Sum.inr ⟨m, ⟨u, hune⟩⟩ from bFiber_ne dataX m hune] at hx
    cases x with
    | inl y =>
      change 0 + dist y (stickAttach m) + stickScale m * |0 - u.1| < stickScale m * δ at hx
      rw [zero_sub, abs_neg, abs_of_pos hu0] at hx
      have := mul_lt_mul_of_pos_left hδ_u (stickScale_pos m)
      linarith [dist_nonneg (x := y) (y := stickAttach m)]
    | inr pr =>
      rcases pr with ⟨m', v⟩
      by_cases hm : m' = m
      · subst hm; exact ⟨v, rfl⟩
      · change bDist dataX dist (Sum.inr ⟨m', v⟩) (Sum.inr ⟨m, ⟨u, hune⟩⟩) < _ at hx
        simp only [bDist, hm, dite_false] at hx
        have h1 : 0 ≤ (dataX.metric m').dist (dataX.base m') v.1 :=
          @dist_nonneg _ (dataX.metric m').toPseudoMetricSpace _ _
        have h2 : 0 ≤ dist (dataX.attach m') (dataX.attach m) := dist_nonneg
        have h3 : (dataX.metric m).dist (dataX.base m) u = stickScale m * u.1 := by
          change stickScale m * |0 - u.1| = _
          rw [zero_sub, abs_neg, abs_of_pos hu0]
        have := mul_lt_mul_of_pos_left hδ_u (stickScale_pos m)
        linarith
  let π : SpaceX → ℝ := fun x => bHeight dataX x / stickScale m
  have hπ_cont : Continuous π := (bHeight_continuous dataX).div_const _
  have hπ_val : ∀ v : {v : UnitI // v ≠ unitZero}, π (Sum.inr ⟨m, v⟩) = v.1.1 := by
    intro v
    simp only [π, bHeight]
    change (stickScale m * |0 - v.1.1|) / stickScale m = v.1.1
    rw [zero_sub, abs_neg, abs_of_nonneg v.1.2.1,
        mul_div_cancel_left₀ _ (ne_of_gt (stickScale_pos m))]
  have hπ_inj : Set.InjOn π U₀ := by
    intro x₁ hx₁ x₂ hx₂ hpeq
    rcases hU₀_fiber x₁ hx₁ with ⟨v₁, rfl⟩
    rcases hU₀_fiber x₂ hx₂ with ⟨v₂, rfl⟩
    rw [hπ_val v₁, hπ_val v₂] at hpeq
    have hv : v₁ = v₂ := Subtype.ext (Subtype.ext hpeq)
    rw [hv]
  exact ⟨U₀, π, Metric.isOpen_ball,
    ⟨bFiber dataX m u, Metric.mem_ball_self (mul_pos (stickScale_pos m) hδ)⟩,
    fun x hx => hball (Metric.mem_ball.mpr ((Metric.mem_ball.mp hx).trans hδ_r)),
    hπ_cont.continuousOn, hπ_inj⟩

/-- No nonempty open subset of `SpaceX` is homeomorphic to any nonempty open subset of `SpaceY`. -/
private lemma spaceX_spaceY_no_homeomorphic_opens :
    ¬ ∃ (U : Set SpaceX) (V : Set SpaceY),
      IsOpen U ∧ IsOpen V ∧ U.Nonempty ∧ V.Nonempty ∧ Nonempty (U ≃ₜ V) := by
  rintro ⟨U, V, hUo, hVo, hUne, _, ⟨φ⟩⟩
  rcases spaceX_open_has_arc hUo hUne with ⟨U₀, π, hU₀o, ⟨x₀, hx₀⟩, hU₀U, hπc, hπi⟩
  let W : Set U := {u : U | u.1 ∈ U₀}
  have hWo : IsOpen W := hU₀o.preimage continuous_subtype_val
  have hφWo : IsOpen (φ '' W) := φ.isOpenMap W hWo
  let V₀ : Set SpaceY := Subtype.val '' (φ '' W)
  have hV₀o : IsOpen V₀ := hVo.isOpenMap_subtype_val _ hφWo
  have hV₀ne : V₀.Nonempty :=
    ⟨(φ ⟨x₀, hU₀U hx₀⟩).1, φ ⟨x₀, hU₀U hx₀⟩, ⟨⟨x₀, hU₀U hx₀⟩, hx₀, rfl⟩, rfl⟩
  have hV₀V : V₀ ⊆ V := by rintro _ ⟨v, _, rfl⟩; exact v.2
  have hV₀_back : ∀ y : SpaceY, ∀ hy : y ∈ V₀, (φ.symm ⟨y, hV₀V hy⟩).1 ∈ U₀ := by
    intro y ⟨v, ⟨u, huW, huv⟩, hvy⟩
    have hveq : (⟨y, hV₀V ⟨v, ⟨u, huW, huv⟩, hvy⟩⟩ : V) = v := Subtype.ext hvy.symm
    rw [hveq, ← huv, φ.symm_apply_apply]
    exact huW
  rcases spaceY_open_has_triod hV₀o hV₀ne with ⟨γ, hγc, hγV, hγ0, hγd⟩
  let back : Fin 3 → UnitI → SpaceX := fun i s =>
    (φ.symm ⟨γ i s, hV₀V (hγV i s)⟩).1
  have hback_cont : ∀ i, Continuous (back i) := fun i =>
    continuous_subtype_val.comp (φ.symm.continuous.comp ((hγc i).subtype_mk _))
  have hback_mem : ∀ i s, back i s ∈ U₀ := fun i s => hV₀_back (γ i s) (hγV i s)
  let g : Fin 3 → UnitI → ℝ := fun i s => π (back i s)
  have hg_cont : ∀ i, Continuous (g i) := fun i =>
    hπc.comp_continuous (hback_cont i) (hback_mem i)
  have hg_base : ∀ i, g i unitZero = g 0 unitZero := fun i => by
    dsimp only [g, back]
    congr 3
    exact Subtype.ext (hγ0 i)
  have hg_disj : ∀ i j s t, (i ≠ j ∨ s ≠ t) → (s ≠ unitZero ∨ t ≠ unitZero) → g i s ≠ g j t := by
    intro i j s t hijst hst heq
    have hbeq : back i s = back j t := hπi (hback_mem i s) (hback_mem j t) heq
    have hsub : φ.symm ⟨γ i s, hV₀V (hγV i s)⟩ = φ.symm ⟨γ j t, hV₀V (hγV j t)⟩ :=
      Subtype.ext hbeq
    have hγeq : γ i s = γ j t := congrArg Subtype.val (φ.symm.injective hsub)
    exact hγd i j s t hijst hst hγeq
  exact no_real_triod g hg_cont hg_base hg_disj

end Mathoverflow144221

/-! ### Section 6: Public theorems and verification of axioms -/

@[expose] public section

namespace Mathoverflow144221

/-- Strengthened negative resolution of MathOverflow 144221: there exist two Peano spaces `X` and
`Y` (compact, connected, locally connected metrizable spaces) such that every topologically
compatible metric `d` on `X` extends isometrically along a continuous embedding `f : X → Y`
with a continuous 1-Lipschitz retraction `r : Y → X` (`r ∘ f = id`) to a topologically compatible
metric `d'` on `Y` satisfying `L d h = L d' h` for every function `h : ℝ → ℝ` (requiring no
continuity, monotonicity, boundedness, or normalization hypotheses on `h`), and symmetrically
every topologically compatible metric on `Y` extends isometrically with a continuous 1-Lipschitz
retraction to a topologically compatible metric on `X` with identical covering energies for every
`h : ℝ → ℝ`, yet no nonempty open subset of `X` is homeomorphic to any nonempty open subset of
`Y`. -/
theorem exists_peano_spaces_same_coveringEnergy_no_homeomorphic_opens :
    ∃ (X Y : Type) (tX : TopologicalSpace X) (tY : TopologicalSpace Y),
      @CompactSpace X tX ∧ @ConnectedSpace X tX ∧ @LocallyConnectedSpace X tX ∧
      @TopologicalSpace.MetrizableSpace X tX ∧
      @CompactSpace Y tY ∧ @ConnectedSpace Y tY ∧ @LocallyConnectedSpace Y tY ∧
      @TopologicalSpace.MetrizableSpace Y tY ∧
      (∀ (d : X → X → ℝ), IsMetric d → @InducesTopology X tX d →
        ∃ (d' : Y → Y → ℝ), IsMetric d' ∧ @InducesTopology Y tY d' ∧
          (∃ (f : X → Y) (r : Y → X),
            @Continuous X Y tX tY f ∧ @Continuous Y X tY tX r ∧
            (∀ x : X, r (f x) = x) ∧
            (∀ x₁ x₂ : X, d' (f x₁) (f x₂) = d x₁ x₂) ∧
            (∀ y₁ y₂ : Y, d (r y₁) (r y₂) ≤ d' y₁ y₂)) ∧
          ∀ (h : ℝ → ℝ), L d h = L d' h) ∧
      (∀ (d : Y → Y → ℝ), IsMetric d → @InducesTopology Y tY d →
        ∃ (d' : X → X → ℝ), IsMetric d' ∧ @InducesTopology X tX d' ∧
          (∃ (f : Y → X) (r : X → Y),
            @Continuous Y X tY tX f ∧ @Continuous X Y tX tY r ∧
            (∀ y : Y, r (f y) = y) ∧
            (∀ y₁ y₂ : Y, d' (f y₁) (f y₂) = d y₁ y₂) ∧
            (∀ x₁ x₂ : X, d (r x₁) (r x₂) ≤ d' x₁ x₂)) ∧
          ∀ (h : ℝ → ℝ), L d h = L d' h) ∧
      ¬ ∃ (U : Set X) (V : Set Y),
        @IsOpen X tX U ∧ @IsOpen Y tY V ∧ U.Nonempty ∧ V.Nonempty ∧
          Nonempty (@Homeomorph U V (@instTopologicalSpaceSubtype X (· ∈ U) tX)
            (@instTopologicalSpaceSubtype Y (· ∈ V) tY)) :=
  ⟨SpaceX, SpaceY, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance,
    spaceX_metric_extends_to_spaceY, spaceY_metric_extends_to_spaceX,
    spaceX_spaceY_no_homeomorphic_opens⟩

/-- Negative resolution of MathOverflow 144221: two Peano spaces whose compatible metrics have
identical covering-energy functionals `L(·, h)` across all continuous, monotone, nonnegative gauge
functions `h : ℝ → ℝ` with `h 0 = 0` need not share any homeomorphic nonempty open subsets (and
in particular need not be homeomorphic). -/
theorem mathoverflow_144221 :
    ¬ (∀ (X Y : Type)
      [TopologicalSpace X] [CompactSpace X] [ConnectedSpace X]
      [LocallyConnectedSpace X] [TopologicalSpace.MetrizableSpace X]
      [TopologicalSpace Y] [CompactSpace Y] [ConnectedSpace Y]
      [LocallyConnectedSpace Y] [TopologicalSpace.MetrizableSpace Y],
      (∀ (d : X → X → ℝ), IsMetric d → InducesTopology d →
        ∃ (d' : Y → Y → ℝ), IsMetric d' ∧ InducesTopology d' ∧
          ∀ (h : ℝ → ℝ), Continuous h → Monotone h → h 0 = 0 →
            (∀ t, 0 ≤ h t) → L d h = L d' h) →
      (∀ (d : Y → Y → ℝ), IsMetric d → InducesTopology d →
        ∃ (d' : X → X → ℝ), IsMetric d' ∧ InducesTopology d' ∧
          ∀ (h : ℝ → ℝ), Continuous h → Monotone h → h 0 = 0 →
            (∀ t, 0 ≤ h t) → L d h = L d' h) →
      ∃ (U : Set X) (V : Set Y),
        IsOpen U ∧ IsOpen V ∧ U.Nonempty ∧ V.Nonempty ∧
          Nonempty (U ≃ₜ V)) := by
  intro hall
  apply spaceX_spaceY_no_homeomorphic_opens
  refine hall SpaceX SpaceY (fun d hd ht => ?_) (fun d hd ht => ?_)
  · rcases spaceX_metric_extends_to_spaceY d hd ht with ⟨d', hd', ht', _, hL⟩
    exact ⟨d', hd', ht', fun h _ _ _ _ => hL h⟩
  · rcases spaceY_metric_extends_to_spaceX d hd ht with ⟨d', hd', ht', _, hL⟩
    exact ⟨d', hd', ht', fun h _ _ _ _ => hL h⟩

end Mathoverflow144221

end
