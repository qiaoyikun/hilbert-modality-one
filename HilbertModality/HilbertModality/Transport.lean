import HilbertModality.IdealGeometry
import HilbertModality.Criterion

/-!
# Transporting strata across the presentation correspondence

An incidence dimension calculation on invariant sets suffices. No
constructibility hypothesis on an entire orbit-dimension stratum is used.
-/
noncomputable section
namespace HilbertModality

variable {H : HF} {β : Law (radicalDim H)} {J : Ideal (Trunc H)}

/-- The full locus of ideals presenting some law in the given subset. -/
def idealCounterpart (H : HF) (S : Set (Law (radicalDim H))) : Set (Ideal (Trunc H)) :=
  {J | ∃ β ∈ S, Presents H β J}

/-- The dimension identity for a law locus and its presentation locus. -/
def ShiftOn (H : HF) (S : Set (Law (radicalDim H))) : Prop :=
  lawDim S + natDim (embDim H * radicalDim H) =
    idealDim H (idealCounterpart H S) + natDim (radicalDim H ^ 2)

/-- A sufficient geometric input, applicable to an arbitrary invariant subset. -/
def TransportShift (H : HF) : Prop :=
  ∀ S ⊆ X H, (∀ β ∈ S, lawOrbit β ⊆ S) → ShiftOn H S

theorem idealCounterpart_orbit (h : Presents H β J) :
    idealCounterpart H (lawOrbit β) = idealOrbit H J := by
  ext K
  constructor
  · rintro ⟨γ, hγ, hk⟩
    exact (presents_orbit_iff h hk).mp hγ
  · intro hk
    obtain ⟨γ, hγ⟩ := exists_presents_of_mem_Y (idealOrbit_subset_Y h.2.1 hk)
    exact ⟨γ, (presents_orbit_iff h hγ).mpr hk, hγ⟩

theorem TransportShift.orbit (ht : TransportShift H) : OrbitShift H := by
  intro β J h
  have he := ht _ (lawOrbit_subset_X h.1) (fun _ hγ _ ↦ lawOrbit_trans hγ)
  rwa [ShiftOn, idealCounterpart_orbit h] at he

theorem TransportShift.union (ht : TransportShift H) : UnionShift H :=
  fun _ _ hS _ hi ↦ ht _ (fun _ h ↦ (hS h).1) hi

theorem TransportShift.strata (ht : TransportShift H) (j : ℕ) : ShiftOn H (Xstratum H j) :=
  ht _ (fun _ h ↦ h.1) (fun _ h ↦ lawOrbit_subset_stratum h)

theorem natDim_add (a b : ℕ) : natDim (a + b) = natDim a + natDim b := by
  simp only [natDim, ENat.coe_add, WithBot.coe_add]

theorem natDim_injective : Function.Injective natDim :=
  fun _ _ h ↦ le_antisymm (natDim_le_natDim.mp h.le) (natDim_le_natDim.mp h.ge)

theorem OrbitShift.index (ho : OrbitShift H) (h : Presents H β J)
    {j k : ℕ} (hx : β ∈ Xstratum H j) (hy : J ∈ Ystratum H k) :
    j + embDim H * radicalDim H = k + radicalDim H ^ 2 := by
  apply natDim_injective
  rw [natDim_add, natDim_add, ← hx.2, ← hy.2]
  exact ho _ _ h

theorem OrbitShift.counterpart (ho : OrbitShift H) {j k : ℕ}
    (he : j + embDim H * radicalDim H = k + radicalDim H ^ 2) :
    idealCounterpart H (Xstratum H j) = Ystratum H k := by
  ext J
  constructor
  · rintro ⟨β, hβ, hp⟩
    obtain ⟨i, hi⟩ := idealDim_eq_nat ⟨J, idealOrbit_refl H J⟩ (idealOrbit_subset_Y hp.2.1)
    have hit := ho.index hp hβ (k := i) ⟨hp.2.1, hi⟩
    have hik : i = k := Nat.add_right_cancel (hit.symm.trans he)
    exact ⟨hp.2.1, hik ▸ hi⟩
  · intro hJ
    obtain ⟨β, hp⟩ := exists_presents_of_mem_Y hJ.1
    obtain ⟨i, hi⟩ := lawDim_eq_nat (show (lawOrbit β).Nonempty from ⟨β, lawOrbit_refl β⟩)
    have hit := ho.index hp (j := i) ⟨hp.1, hi⟩ hJ
    have hij : i = j := Nat.add_right_cancel (hit.trans he.symm)
    exact ⟨β, ⟨hp.1, hij ▸ hi⟩, hp⟩

/-- Corresponding nonempty strata yield the same threshold inequalities. -/
theorem OrbitShift.compare (ho : OrbitShift H) {j k : ℕ} (hs : ShiftOn H (Xstratum H j))
    (hp : Presents H β J) (hβ : β ∈ Xstratum H j) (hJ : J ∈ Ystratum H k) (r : ℕ) :
    natDim (j + r) ≤ lawDim (Xstratum H j) ↔ natDim (k + r) ≤ idealDim H (Ystratum H k) := by
  have he := ho.index hp hβ hJ
  obtain ⟨a, ha⟩ := lawDim_eq_nat (show (Xstratum H j).Nonempty from ⟨β, hβ⟩)
  obtain ⟨b, hb⟩ := idealDim_eq_nat (show (Ystratum H k).Nonempty from ⟨J, hJ⟩)
    (fun _ h ↦ h.1)
  rw [ShiftOn, ho.counterpart he, ha, hb, ← natDim_add, ← natDim_add] at hs
  have hd := natDim_injective hs
  rw [ha, hb, natDim_le_natDim, natDim_le_natDim]
  omega

/-- For the threshold comparison it suffices to know the shift on orbits and
on each whole stratum. This argument includes empty loci. -/
theorem OrbitShift.thresholds (ho : OrbitShift H)
    (hs : ∀ j, ShiftOn H (Xstratum H j)) (r : ℕ) :
    ModalityAtLeast H r ↔ PresentationAtLeast H r := by
  constructor
  · rintro ⟨j, ⟨β, hβ⟩, hd⟩
    obtain ⟨J, hp⟩ := exists_presents_of_mem_X hβ.1
    obtain ⟨k, hk⟩ := idealDim_eq_nat ⟨J, idealOrbit_refl H J⟩ (idealOrbit_subset_Y hp.2.1)
    have hJ : J ∈ Ystratum H k := ⟨hp.2.1, hk⟩
    exact ⟨k, ⟨J, hJ⟩, (ho.compare (hs j) hp hβ hJ r).mp hd⟩
  · rintro ⟨k, ⟨J, hJ⟩, hd⟩
    obtain ⟨β, hp⟩ := exists_presents_of_mem_Y hJ.1
    obtain ⟨j, hj⟩ := lawDim_eq_nat (show (lawOrbit β).Nonempty from ⟨β, lawOrbit_refl β⟩)
    have hβ : β ∈ Xstratum H j := ⟨hp.1, hj⟩
    exact ⟨j, ⟨β, hβ⟩, (ho.compare (hs j) hp hβ hJ r).mpr hd⟩

theorem TransportShift.thresholds (ht : TransportShift H) (r : ℕ) :
    ModalityAtLeast H r ↔ PresentationAtLeast H r :=
  ht.orbit.thresholds ht.strata r

/-- Two geometric inputs suffice for the full statement. The family
comparison is only needed for positive thresholds. -/
theorem presentation_of_transport
    (ht : ∀ H, wellFormed H = true → 1 ≤ lastDegree H → TransportShift H)
    (hf : ∀ H, wellFormed H = true → 1 ≤ lastDegree H → ∀ r,
      ModalityAtLeast H (r + 1) ↔ FamilyAtLeast H (r + 1)) :
    PresentationStatement := by
  intro H hw
  refine ⟨lawRealization H, fun he ↦ ?_⟩
  have h := ht H hw he
  refine ⟨orbitCorrespondence H, h.orbit, h.union, h.thresholds, ?_⟩
  rintro (_ | r)
  · exact (modalityAtLeast_zero_iff H).trans (familyAtLeast_zero_iff H).symm
  · exact hf H hw he r

end HilbertModality
