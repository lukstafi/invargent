const assert = require('node:assert/strict');
const test = require('node:test');
const check = require('./check_html.cjs');

test('Round 50 paper macros fail in math, but code examples and expanded notation pass', async () => {
  const commands = ['tup', 'cons', 'nil', 'llbracket', 'rrbracket', 'Inst'];
  const bad = commands.map(name => '<span class="math inline">\\(\\' + name + ' x\\)</span>');
  const good = '<code>\\nil</code><span class="math display">\\[\\mathsf{nil} &lt; \\bar{x}\\]</span>';
  const result = await check([['round-50.html', [...bad, good].join('\n')]]);
  assert.equal(result.formulas, commands.length + 1);
  assert.deepEqual(result.errors, commands.map((name, i) =>
    'round-50.html:' + (i + 1) + ': Undefined control sequence \\' + name));
});

test('an AMS operator is local to the page that declares it', async () => {
  const use = '<span class="math inline">\\(\\Inst x\\)</span>';
  const declaration = '<span class="math display">\\[\\DeclareMathOperator{\\Inst}{Inst}\\]</span>';
  const result = await check([['first.html', declaration + use], ['second.html', use]]);
  assert.deepEqual(result.errors, ['second.html:1: Undefined control sequence \\Inst']);
});

test('a malformed span or a rendered error marker cannot bypass the check', async () => {
  const result = await check([['note.html',
    '<span class="math inline">\\nil</span>\n<mjx-merror></mjx-merror>']]);
  assert.deepEqual(result.errors, [
    'note.html:1: expected a delimited Pandoc math span',
    'note.html:2: unexpected rendered math mjx-merror',
  ]);
});

test('Review 66 needs the published page and the size anchor on that page', async () => {
  const result = await check([
    ['agent-collab/thesis-review-65-polyhedron.html', [
      '<a href="thesis-review-66.md#size">old link</a>',
      '<a href="thesis-review-66.html#size">Review 66</a>',
      '<a href="thesis-review-66.html#missing">wrong section</a>',
      '<a id="missing" href="#size">wrong page</a>',
      '<a href="../Herbrand_JCA.html?view=1#%CE%B1">index</a>',
      '<a href="../../doc/thesis.pdf#page=1">PDF</a>',
      '<a href="https://example.org/#elsewhere">external</a>',
      '<a id="a%20b" href="#a%20b">literal percent escape</a>',
    ].join('\n')],
    ['agent-collab/thesis-review-66.html', '<section id="size"></section>'],
    ['Herbrand_JCA.html', '<a name="α"></a>'],
  ]);
  assert.equal(result.links, 6);
  const file = 'agent-collab/thesis-review-65-polyhedron.html';
  assert.deepEqual(result.errors, [
    file + ':1: no published HTML page for thesis-review-66.md#size',
    file + ':3: no anchor for thesis-review-66.html#missing',
    file + ':4: no anchor for #size',
  ]);
});
