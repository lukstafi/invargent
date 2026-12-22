const assert = require('node:assert/strict');
const test = require('node:test');
const check = require('./check_lists.cjs');

const flagged = lines => check('note.md', lines.join('\n'));
const at = (...lines) => lines.map(line =>
  'note.md:' + line + ': list marker without a blank line above it');

test('each marker directly under a paragraph or heading is reported once per list', () => {
  for (const marker of ['-', '*', '+', '1.', '12)']) {
    assert.deepEqual(flagged(['Signature:', marker + ' first', marker + ' second']), at(2));
    assert.deepEqual(flagged(['## Strengths', '  ' + marker + ' first']), at(2));
  }
});

test('separated lists, nested lists and lines that only resemble items pass', () => {
  assert.deepEqual(flagged(['- at the start', '', 'Text:', '', '- a', '  continued',
    '- b', '  1. nested', '', '-x', '**bold**', '3.14', '-']), []);
});

test('fenced code is ignored, and the check resumes after it', () => {
  for (const fence of ['```', '~~~~']) {
    assert.deepEqual(flagged(['', fence + 'sh', 'text', '- a', fence.slice(1), 'text', '- b',
      fence, '- after the fence', '', 'text', '- c']), at(12));
    assert.deepEqual(flagged(['text', '- ' + fence + 'sh', '  text', '  - a', '  ' + fence,
      '', 'text', '- b']), at(2, 8));
  }
  assert.deepEqual(flagged(['text', '~~~', '- a', '~~~']), at(3));
  assert.deepEqual(flagged(['', '```', 'text', '- a']), ['note.md:2: unclosed code fence']);
});

test('display math is ignored, and the check resumes after it', () => {
  for (const [open, close] of [['$$', '$$'], ['\\[', '\\]']]) {
    assert.deepEqual(flagged([open, 'x', '- y', close, '', 'text', '- c']), at(7));
    assert.deepEqual(flagged(['So ' + open + 'x', '- y' + close + ' holds.', '- c']), at(3));
    assert.deepEqual(flagged([open + 'x' + close, '- c']), at(2));
    assert.deepEqual(flagged(['stray ' + open, '', 'text', '- c']), at(4));
    assert.deepEqual(flagged(['the `' + open + '` delimiter', '- c']), at(2));
    assert.deepEqual(flagged(['the ``echo ' + open + '`` command', '- c']), at(2));
  }
});

test('a fence-like line inside a display is math, and a delimiter inside a fence is code', () => {
  for (const [open, close] of [['$$', '$$'], ['\\[', '\\]']]) {
    for (const line of ['- ~~~y', '~~~', '```']) {
      assert.deepEqual(flagged([open, 'x', line, '- z', close, '', 'text', '- c']), at(8));
    }
    // The delimiter in the code must not pair with the one after it.
    assert.deepEqual(flagged(['~~~', open, '~~~', 'text', '- a ' + close]), at(5));
    assert.deepEqual(flagged(['text ' + open, 'x' + close, '```', open, '- a', '```',
      'text', '- b ' + close]), at(8));
  }
});

test('a delimiter that opens no display hides nothing, even with a closer below', () => {
  for (const [closer, ...text] of [
    ['\\]', '$\\begin{pmatrix}a\\\\[2pt]b\\end{pmatrix}$'],
    ['$$', 'Run `echo $$', 'here` to inspect the process.'],
    ['\\]', 'Run ``echo ` \\[', 'here`` once.'],
    ['$x$$y$', '$x$$y$ or'],
    ['\\]', 'an escaped \\\\[ bracket'],
  ]) {
    assert.deepEqual(flagged([...text, '- first']), at(text.length + 1), text[0]);
    assert.deepEqual(flagged([...text, '- first ' + closer]), at(text.length + 1), text[0]);
  }
  assert.deepEqual(flagged(['a stray $$ or \\[', '- first']), at(2));
});
