# Palomar submission checklist

Requirements taken from <https://palomar-registry.org/how-to-submit>, the
[Palomar submission policy](https://github.com/PalomarRegistry/PalomarPolicy/blob/main/CONTRIBUTING.md),
the `formalization.yaml` v0.4 schema
(<https://github.com/mathlib-initiative/formalization.yaml>, `schema/v0.4.schema.json`) and the
template validator `scripts/validate-formalization.rb`, all read on 2026-10-29.

Legend: `[x]` verified (with date and how), `[ ]` open. "Decision" marks items that are not
mechanical and need the people named.

## 1. Lean project

- [x] One lakefile (`lakefile.toml`), committed `lake-manifest.json`. (2026-10-29)
- [x] `lean-toolchain` is `leanprover/lean4:v4.35.0-rc2`: equal to Mathlib's `lean-toolchain` at the
      pinned revision (`v4.35.0-rc2`), and not older than the minimum `v4.35.0-rc2` of
      `toolchains.json` in `PalomarRegistry/PalomarSubmission`. (2026-10-29)
- [x] Every `.lean` file starts with `module`; the largest file has 935 lines (cap: 10,000 physical
      lines per file); `python3 scripts/check-lean-sources.py` passes. (2026-10-29)
- [x] `lake build` succeeds (all targets, 9103 jobs); the only `sorry` are the 11 deliberate ones in
      `Challenge.lean`; no `axiom`, `native_decide` or `implemented_by` in the development.
      (2026-10-29; re-run after every change to the sources)
- [x] `Challenge.lean`: 310 lines, 17.6 KiB (preferred review surface: 300 lines and 32 KiB; hard
      limits: 1,000 lines and 100 KiB). Imports only `Mathlib`. (2026-10-29)
- [ ] `(cd docbuild && lake build PansuC2:docs)` has never been run locally.

## 2. Comparator and axioms

- [x] `./scripts/verify-comparator.sh`: "Your solution is okay!" — the Lean kernel, nanoda and
      con-ron accept the 11 theorems and 36 definitions of `comparator.json`. (2026-10-29)
- [x] `#print axioms` on each of the 11 theorems of `comparator.json`: only `propext`,
      `Classical.choice`, `Quot.sound`. (2026-10-29)
- [x] `comparator.json` has no `external_kernels` field (Palomar rejects it; `enable_nanoda` is
      ignored by Palomar). (2026-10-29)
- [ ] Re-run both on the final commit.

## 3. `formalization.yaml`

The validator reports every value matching `TEMPLATE` or `TEMPLATE: …`. At 2026-10-29 there are
**30** such values:

- [ ] `project.name`, `project.description`
- [ ] `project.authors[0]`, `project.responsible_maintainers[0]` — **decision, agreed with
      Chen–Kao–Lien**: Dario Sterzi is author and responsible maintainer of this formalization of
      CKL-JS and CKL-RIG. Palomar reserves both fields for humans; AI contributions go in
      `automation`, not here.
- [ ] `classification.arxiv[0]`, `classification.msc2020[0]` (1–2 arXiv codes, 1–8 MSC2020 codes).
      Printed MSC2020: CKL-RIG "Primary 53C17, 53C24; Secondary 49Q10, 53C42", CKL-JS "Primary
      53C17, 49Q10; Secondary 35P15, 32V20" (union: 6 codes, within the limit of 8). arXiv
      categories still to choose (math.DG, and math.MG or math.SP?).
- [ ] `sources[0].author_endorsement`, `sources[1].author_endorsement` — **decision** with
      Chen–Kao–Lien (one of participated, endorsed, no-response, not-contacted, declined, n/a, other).
- [ ] `related_formalizations[0].{id, relationship, note}`: remove the field or set `[]` if none.
      (Other formalizations of the same series of preprints may count as related once public.)
- [ ] `status.scope`
- [ ] `status.sorry_count` (`0`), `status.sorry_in_definitions` (`0`), `status.axioms` (`[]`), as
      unquoted values.
- [ ] `automation.methods[0].{method, models[0], framework, tool_setup, cost.wall_time,
      cost.spend_usd, cost.hardware, prompting_notes}`, `automation.spend_usd`, `automation.notes`
      (8 + 2 values): "record each material automated method and model role honestly"; `method` takes
      one of the five values listed in the template comment.
- [ ] `fidelity.divergences` (from the README "Deviations" and `docs/statement-review.md`).
- [ ] `review.status`, `review.reviewers[0]`, `review.notes` (the statement reviews in
      `docs/statement-review.md`).
- [ ] `acknowledgements`.

Other items in the file:

- [ ] `sources[*].type`: currently `"article (preprint)"`; to be `paper` (Dario's requirement; the
      v0.4 schema itself only asks for a free-text string).
- [ ] `sources[1]` (CKL-JS): `relationship: adapts` and its `note` predate the spectral part; CKL-JS
      Theorem 1.3 is now formalized (`formalizes`), Corollary 1.4 adapted, Corollary 1.2 not
      formalized. Update both.
- [ ] `alignment`: add the four `JacobiSpectrum` theorems (`countBelow_eq`, `countBelow_zero`,
      `exists_countBelow_pos`, `isJacobiField_iff`, with the counting-function reading, the
      operator-free kernel and their quoted inputs);
      `alignment.namespace` is a single string (`StableRigidity`) while the surface has two
      namespaces (the schema leaves `alignment` free-form).
- [x] `project.license: "Apache-2.0"` matches `LICENSE`. (2026-10-29)
- [ ] `ruby scripts/validate-formalization.rb` reports no sentinel: Ruby is not installed on the
      working machine; never run.

## 4. Licence and repository contents

- [x] Exactly one licence file at the root, `LICENSE` (Apache License 2.0, verbatim), plus
      `NOTICE`; SPDX `Apache-2.0` equals `project.license`. (2026-10-29)
- [x] The preprints (`papers/`) and local notes are not tracked. (2026-10-29)
- [ ] Fresh sweep of the tracked files for private references just before the final commit
      (the pre-commit hook checks only added lines).
- [ ] `PLAN.md`: trim the outdated status sections, or drop the file from the submission.

## 5. README and narrative

- [x] README links the submission form <https://submit.palomar-registry.org/> (the only entry
      point) and the policy, and states the 40-character SHA requirement. (2026-10-29)
- [ ] Editorial narrative: a plain-language account of every compared theorem, what is original or
      adapted, the role of AI and of human review, fidelity gaps and scope limits. The README has
      most of it; the "How this formalization was made" paragraph is still to be agreed (models,
      names) and must say that the statements were reviewed by humans, if they were.
- [ ] README "Status" date and the `PLAN.md` references are dated 2026-10-28; refresh at freeze.

## 6. Authorship

- [ ] **Decision, agreed with Chen–Kao–Lien:** Dario Sterzi is author and maintainer of this
      formalization of their two papers (CKL-JS, CKL-RIG); the source papers keep their authors in
      `sources[*].authors`. Record it in `project.authors`, `project.responsible_maintainers`, and in
      the form ("responsible author or maintainer").
- [ ] Whether Chen, Kao or Lien are listed as `sources[*].contributors` or reviewers, and the
      `author_endorsement` values: their call.

## 7. GitHub, CI and release

- [x] `Daste/hn-stable-rigidity-palomar` exists, is private, and GitHub Actions are disabled
      (`actions/permissions: enabled=false`). (2026-10-29)
- [ ] CI (`.github/workflows/ci.yml`, from the Palomar template; Palomar itself does not require
      submitter CI, it runs its own public verification workflow): re-enable with
      `gh api -X PUT repos/Daste/hn-stable-rigidity-palomar/actions/permissions -F enabled=true`
      only after the local checks pass; it was red before (Lean step: cause unknown; docs job hit
      its 30-minute timeout; metadata job fails on the `TEMPLATE` values). Must be green on the
      final commit.
- [ ] Make the repository public (Palomar fetches only public commits; the repository, the commit
      and the submission ID become public at verification). **Decision**: Dario.
- [ ] Push the final snapshot; copy the full 40-character SHA (`git rev-parse HEAD`); submit at
      <https://submit.palomar-registry.org/>; prove write access (GitHub sign-in); keep the status
      page link. A revision needs a new submission at a new SHA.
