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
- [x] `(cd docbuild && lake build PansuC2:docs)` with the CI environment (`MATHLIB_NO_CACHE_ON_UPDATE=1`,
      `DISABLE_EQUATIONS=1`, `DOCGEN_SRC=github`) succeeds (27336 jobs, 2 h 15 min on 6 cores: doc-gen4
      documents all of Mathlib, which the library imports). (2026-11-09)

## 2. Comparator and axioms

- [x] `./scripts/verify-comparator.sh`: "Your solution is okay!" — the Lean kernel, nanoda and
      con-ron accept the 11 theorems and 36 definitions of `comparator.json`. (2026-10-29)
- [x] `#print axioms` on each of the 11 theorems of `comparator.json`: only `propext`,
      `Classical.choice`, `Quot.sound`. (2026-10-29)
- [x] `comparator.json` has no `external_kernels` field (Palomar rejects it; `enable_nanoda` is
      ignored by Palomar). (2026-10-29)
- [x] Re-run on `ba62525` (2026-11-09): "Your solution is okay!" (Lean kernel, nanoda, con-ron).
- [ ] Re-run both on the final commit.

## 3. `formalization.yaml`

Filled on 2026-10-29. The file validates against `schema/v0.4.schema.json` (Python `jsonschema`)
except for the two `author_endorsement` placeholders. `TODO(CKL)` and `TODO(Dario)` comments in the
file mark what is left; those values stay `TEMPLATE` so that the validator keeps reporting them.

- [ ] `sources[0].author_endorsement`, `sources[1].author_endorsement` — **CKL**.
- [ ] `classification.arxiv`: `math.DG` entered; primary category and a possible second one to
      confirm — **CKL**.
- [ ] `sources[*].contributors`, `related_formalizations` (now `[]`), people in
      `acknowledgements` — **CKL**, optional.
- [x] `review.status: agent-reviewed`, reviewers = the fresh model review passes (Dario, 2026-10-29); <!-- private-refs: ok -->
      **CKL** to update if they review.
- [ ] `automation.methods[0].prompting_notes` — **Dario**; deferred (the session logs before 2026-10-22
      are on another machine).
- [x] `project.*`, `msc2020` (the 6 printed codes), `sources[*].type: paper`, the CKL-JS
      relationship (`formalizes`) and note, `status`, `automation` (other fields; `wall_time` ≈ 40 h: ≈ 20 h from commits and session logs, doubled for the earlier Lean development, by its size), `fidelity`,
      `review.notes`, `alignment` (11 entries, incl. the four `JacobiSpectrum` theorems),
      `acknowledgements` (tools). (2026-10-29)
- [x] `project.license: "Apache-2.0"` matches `LICENSE`. (2026-10-29)
- [ ] `ruby scripts/validate-formalization.rb` (Ruby 3.3.12, run in a container, 2026-11-09): passes
      every check except the three deferred `TEMPLATE` values (`sources[0..1].author_endorsement`,
      `automation.methods[0].prompting_notes`). The licence detection of CI (`licensee`) reports
      exactly `Apache-2.0`.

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
      final commit. 2026-11-09: docs timeout raised to 360 min and comparator timeout to 120 min
      (local timings: docs 2 h 15 min, clean project build 14 min on 6 cores); the build job
      (`lake exe cache get && lake build`) passes from a fresh clone locally. Run 42649884089: build,
      comparator and README checks green; docs ran out of memory after 14 min while lake compiled
      the project and ran doc-gen4 jobs together. Run 42687834073 (project compiled in a separate
      step, lake capped at 3 parallel jobs): docs still failed, with lake unable to spawn processes
      ("not enough memory") 3 min into doc-gen4, with no compile running; cause not found (the same
      build succeeds locally). The docs job is now `continue-on-error` (Palomar builds its own
      documentation); the thread cap is dropped. 2026-11-14: the failing spawns are the `git` calls of
      `DOCGEN_SRC=github` (reproduced locally in the companion repository, where `DOCGEN_SRC=file`
      builds); CI now uses `DOCGEN_SRC=file`.
- [ ] Make the repository public (Palomar fetches only public commits; the repository, the commit
      and the submission ID become public at verification). **Decision**: Dario.
- [ ] Push the final snapshot; copy the full 40-character SHA (`git rev-parse HEAD`); submit at
      <https://submit.palomar-registry.org/>; prove write access (GitHub sign-in); keep the status
      page link. A revision needs a new submission at a new SHA.
