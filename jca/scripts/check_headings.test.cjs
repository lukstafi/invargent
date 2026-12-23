const assert = require('node:assert/strict');
const test = require('node:test');
const check = require('./check_headings.cjs');

const errors = (lines, html = '') => check('note.md', lines.join('\n'), html).errors;
const missing = (line, heading) =>
  'note.md:' + line + ': the page has no such section here, rebuild it: ' + heading;
const unread = (line, heading) =>
  'note.md:' + line + ': cannot read this heading form: ' + heading;

test('a heading whose section the page lacks is reported', () => {
  assert.deepEqual(errors(['# Note', '', '## Kept {#kept}', '', '## Added later {#later}'],
    '<h1>Note</h1><h2>Kept</h2>'), [missing(5, '## Added later {#later}')]);
});

test('a source is compared with the page that its builder writes', () => {
  for (const [file, page] of [
    ['agent-collab/refined-datatypes/README.md', 'agent-collab/refined-datatypes/index.html'],
    ['agent-collab/reviews/README.md', 'agent-collab/reviews/README.html'],
    ['agent-collab/reviews/round-README.md', 'agent-collab/reviews/round-README.html'],
  ]) {
    assert.equal(check.pageOf(file), page);
  }
});

test('a heading of another level, out of order or repeated needs its own section', () => {
  assert.deepEqual(errors(['## A'], '<h3>A</h3>'), [missing(1, '## A')]);
  assert.deepEqual(errors(['## A', '', '## B'], '<h2>B</h2><h2>A</h2>'), [missing(3, '## B')]);
  assert.deepEqual(errors(['## A', '', '## A'], '<h2>A</h2>'), [missing(3, '## A')]);
  assert.deepEqual(errors(['## A', '', '## A'], '<h2>A</h2><h2>A</h2>'), []);
});

test('the title that the template prints is no section', () => {
  assert.deepEqual(errors(['# Note'], '<h1 class="title">Note</h1>'), [missing(1, '# Note')]);
});

test('typographic characters, code, emphasis and formulas match as Pandoc prints them', () => {
  for (const [source, html] of [
    ['The thesis\'s "one -- or two"...', 'The thesis’s “one – or two”…'],
    ['Finite scope vs. proof---once again', 'Finite scope vs.\u00a0proof—once\nagain'],
    ['Already “curly” — and so', 'Already “curly” — and so'],
    ['What `a_b*c` does *not* do', 'What <code>a_b*c</code> does <em>not</em> do'],
    ['Over $x<y$ and \\(T_{F}\\)',
      'Over <span class="math inline">\\(x&lt;y\\)</span> and <span>\\(T_{F}\\)</span>'],
    ['The set $\\{x\\}$', 'The set <span>\\(\\{x\\}\\)</span>'],
  ]) {
    assert.deepEqual(errors(['## ' + source], '<h2>' + html + '</h2>'), []);
    assert.deepEqual(errors(['## ' + source], '<h2>Other</h2>'), [missing(1, '## ' + source)]);
  }
});

test('lines that look like headings in code, display math and YAML are skipped', () => {
  assert.deepEqual(errors(['---', 'title: T', '---', '', '```sh', '## code', '```', '',
    '~~~', '## code', '~~~', '', '$$', 'x', '=', '## y', '$$', '', '#348 is prose.', '', '---',
    '', 'A rule stands above.']), []);
});

test('the check resumes after a fence, and a rule that opens the file hides nothing', () => {
  assert.deepEqual(errors(['---', '', '## Real', '', '---']), [missing(3, '## Real')]);
  assert.deepEqual(errors(['```', '## code', '```', '', '## Real']), [missing(5, '## Real')]);
  assert.deepEqual(errors(['```', '## code']), ['note.md:1: unclosed code fence']);
});

test('a heading form outside the list is reported even where the page has the text', () => {
  for (const text of ['A [link](x)', 'A_B', '_A_', '**A**', 'A \\* B', 'A &amp; B', 'A <b>B</b>',
    'A^2^', 'A ##', 'A {.class}', 'A[^1]', 'A ``b`` c', 'costs $5 or $6', '*A', '']) {
    const heading = ('## ' + text).trim();
    assert.deepEqual(errors([heading], '<h2>' + text + '</h2>'), [unread(1, heading)]);
  }
  for (const line of [' ## A', '    # A', '> ## A', '># A', '>># A', '- ## A', '1. ## A', '(a) # A', ':   ## A',
    '<!-- c -->## A', '##A', '####### A',
    '<h2>A</h2>', 'Text <H3 id="a">A</H3>']) {
    assert.deepEqual(errors([line], '<h2>A</h2>'), [unread(1, line.trim())]);
  }
  for (const underline of ['===', '---', '-', '> ---']) {
    assert.deepEqual(errors(['> A', underline], '<h2>A</h2>'), [unread(2, underline)]);
  }
});
