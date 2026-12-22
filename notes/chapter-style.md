# How a chapter is written

Authors: Eric Vergo, Claude Opus 5.6

The model is `blueprint/TDCSGBlueprint/Walls.lean`. The content of each chapter is in
`notes/storyboards.md`; the look is in `blueprint/book.css`.

## Structure

- **One module per chapter.** Set the option `verso.blueprint.foldProofBlocks` before `#doc`. The head of the chapter has
  `tag` and `htmlSplit := .never`, so that the chapter is one page.
- **Opening.** The question in italics, two short paragraphs, then the picture. No summary of what the chapter will do and
  no "this chapter of Part II".
- **Sections** carry one idea each, have a `tag` and `number := false` (statements stay "Lemma 5.3"). A tag that other
  pages use keeps its name: it moves to the section that holds the idea.
- **End.** What the reader has now and what comes next; then "Side remarks" for everything the main line can do without,
  the names in Lean included.

## A section

1. The question or the object, on a picture or in an example.
2. New words, set in italics where they are explained, before they are used.
3. The reason in plain language, directly before the statement.
4. The statement, exact, with its proof folded beneath it.
5. Back to the example, with numbers.

## Markup

```
# Dead ends

%%%
tag := "lens"
number := false
-- Film 4.4, "The tip and the line" (notes/storyboards.md): where it goes and what stands there now.
%%%

:::lemma_ "sharp_lens" (lean := "TDCSG.Five.div_two_lt_norm_sub_of_le_re") (uses := "…")
The statement, saying what the Lean declaration says.
:::

:::proof "sharp_lens"
The complete proof, with {bpref "lens_tip"}[words for the statement it cites].
:::
```

- `lean` names the declarations that the statement describes; `uses` names the statements whose declarations the Lean
  proof uses. Labels never change. A proof is complete for an expert; the text above it is complete for a puzzle reader.
- Links: `{figref "label"}[]` gives a figure's number, `{bpref "label"}[words]` a statement, `{ref "tag"}[words]` a chapter or
  section. Inside a caption every link needs words.
- The comment for a film stands in the `%%%` block of its section. It is Lean, so it never reaches the page.
- Long formulas go on their own line with `` $$`…` ``. They scroll in their own box on a phone.

## Wording

Short sentences, American spelling, "we" for the argument and the imperative for the reader. One name for one thing: point,
center, window, step, walk, counter, floor, stair, dead end, wall. The word Lean uses (label, level, good level, leaf) is
given once. Round numbers with `≈` or say how they are rounded.

## Captions

What the picture shows and what each mark means, in the order a reader looks: at most six lines. Mathematics only, nothing
about browsers, key frames or engines; that belongs on the page of the figures' theorems. Say so when something is drawn
at rounded places or out of scale. The `alt` text describes the picture for someone who cannot see it.

## Marking claims

| Claim | On the page |
|---|---|
| proved in Lean | a numbered statement with `lean := …`; in running text the Lean name in code type |
| proved on paper | `_(Proved on paper.)_` after the claim, with the proof there or a link to it |
| computed exactly for one example | "decided exactly", or the theorem that a figure links to |
| numerical | `_(Numerical.)_` after the claim |
| known earlier | `_(Known: who, where.)_`; forum members by forum name with a link to the post, saying what they found and what is proved here |

A paragraph without a mark explains a marked claim beside it and claims nothing further.
