# Research trajectory (selection)

`actions.jsonl` holds **75 selected events** out of the original sessions: 64 messages and 11 tool calls with their
output. It is **not a full
transcript**. The complete session logs are kept by the author and are available to reviewers on
request, after removal of credentials and private data.

## Files

- `actions.jsonl`: the selection with a short description and category for each event.
- `session.jsonl` and `manifest.json`: the same events in the Physics Commons common format
  [pc-trace/1](https://openrsi.foundation/openrsi-physics/trace/TRACE_FORMAT.md); a tool moment is
  split into a call and a result. `python3 pc_trace.py check trace` accepts it.

## Format of actions.jsonl

One JSON object per line, in time order:

| Field | Meaning |
|---|---|
| `utc` | Original timestamp of the event in the session log |
| `action` | Short English label **written on 24 December 2026** by the curator; not part of the original |
| `record` | **Verbatim excerpt** of the original message, in its original language (mostly Spanish). For tool events: `CALL:` the start of the call, `OUTPUT:` part of what it returned |
| `category` | Curator's tag (advance, counterexample, correction, human_intervention, …) |
| `actor`, `phase`, `source` | Who wrote it, research phase, and the session identifier (Codex records also carry the event's ordinal) |

## What was changed

Excerpts were cut by script from the stored text. The only edits are truncation, marked `[...]`,
replacement of local absolute paths by `<workspace>/` or `<home>`, and normalisation of line
endings in tool output. The `CALL:` and `OUTPUT:` labels were added by the curator. No record was
rewritten, translated or reconstructed.

Several `record` texts mention file names such as `I35-decision-general.md`. These are working
notes of the campaign that are not part of this repository; the released paper and Lean sources
supersede them.

## Missing material

- The reasoning of the Codex agents is stored encrypted by the harness and cannot be read.
- Messages between Codex agents are also stored encrypted. Their tool calls, tool outputs and
  visible messages are in plain text.
- We know of no missing research session: the logs cover every phase from the first instruction on
  20 December to the closing session on 21 December.
- Sessions used to prepare this submission are not part of the research trajectory.

## Reading guide

- First candidate proof: 20 Dec 21:35 and 22:48.
- Cross-model input relayed by the human: 20 Dec 19:12 → 19:48.
- How the proof was built: 20 Dec 19:50 to 21:33; main idea at 20:49, key simplification at 21:26,
  proof notes written at 20:47, 21:16 and 21:33.
- Refuted shortcuts and repairs: 20 Dec 22:07, 22:12; 21 Dec 00:12–00:43, 01:21, 19:07, 19:57.
- Formal closure in Lean: 21 Dec 13:49 → 15:07 → 17:42.
- Computations and checker output (tool events): 20 Dec 16:00, 21:58, 22:19; 21 Dec 13:17 (two),
  14:03, 15:07, 17:40. A remaining `sorryAx` dependency is visible at 13:17:48 and gone at 13:17:59.
