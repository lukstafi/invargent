// Check that a blank line precedes each list in the JCA Markdown sources.
// Without one, Pandoc folds a list into the paragraph above it and prints
// its markers as running text.
//
// Read every *.md file in the four directories below. Report a line that
// opens, after any indentation, with "-", "*", "+", "1." or "1)" and a
// space, when the line above is not blank, not indented and not a list
// item. Skip fenced code, and display math whose $$ or \[ \] delimiters both
// stand in one paragraph.
//
// The rule reads lines, not Pandoc's syntax tree. It also asks for a blank
// line under a heading or a table row, where Pandoc would start the list
// anyway, and under an unindented continuation of a list item. Prose that
// wraps onto a line opening with "- " or "2015. " must be wrapped elsewhere,
// and so must a code span or inline math.
// It does not look under indented lines, inside block quotes, or at other
// markers ("#.", "(1)", "a.").

const fs = require('node:fs');
const path = require('node:path');

const item = /^\s*(?:[-*+]|\d+[.)])\s/;

// Tokens of a paragraph, tried from left to right. Only a display with
// both delimiters hides lines. The other tokens are consumed so that a
// delimiter in a code span, in inline math or after a backslash (the row
// break "\\[2pt]") cannot open one.
const tokens = new RegExp([
  /(?<display>\$\$[^]*?\$\$|\\\[(?:[^\\]|\\[^\]])*?\\\])/,
  /(?<ticks>`+)(?!`)[^]*?(?<!`)\k<ticks>(?!`)/,
  /`|\$\$|\\[^[]/,
  /\$(?!\s)(?:[^$\\]|\\[^])+(?<!\s)\$(?!\d)/,
].map(token => token.source).join('|'), 'g');

// The indices of the lines that begin inside a display.
function displayLines(lines) {
  const inside = new Set();
  for (let start = 0, end; start < lines.length; start = end + 1) {
    for (end = start; lines[end]?.trim();) end++;
    const text = lines.slice(start, end).join('\n');
    for (const {0: token, index, groups} of text.matchAll(tokens)) {
      if (!groups.display) continue;
      const first = start + text.slice(0, index).split('\n').length;
      for (let i = 1; i < token.split('\n').length; i++) inside.add(first + i - 1);
    }
  }
  return inside;
}

function check(file, markdown) {
  const errors = [];
  const where = i => file + ':' + (i + 1);
  let fence;
  const lines = markdown.split(/\r?\n/);
  lines.forEach((line, i) => {
    if (fence) {
      const close = /^\s*(`{3,}|~{3,})\s*$/.exec(line);
      if (close?.[1].startsWith(fence.run)) fence = undefined;
      lines[i] = '';
      return;
    }
    const marker = item.exec(line)?.[0] ?? '';
    const open = /^\s*(`{3,}(?=[^`]*$)|~{3,})/.exec(line.slice(marker.length));
    // Pandoc reads tildes directly under a paragraph as text.
    if (open && (open[1][0] === '`' || marker || !lines[i - 1]?.trim())) {
      fence = {run: open[1], i};
      lines[i] = marker;
    }
  });
  const math = displayLines(lines);
  // A line of math can open with a minus sign and is no list item.
  const isItem = i => !math.has(i) && item.test(lines[i]);
  lines.forEach((_, i) => {
    if (i && isItem(i) && /^\S/.test(lines[i - 1]) && !isItem(i - 1)) {
      errors.push(where(i) + ': list marker without a blank line above it');
    }
  });
  if (fence) errors.push(where(fence.i) + ': unclosed code fence');
  return errors;
}

module.exports = check;

if (require.main === module) {
  const jca = path.join(__dirname, '..');
  const errors = [];
  let sources = 0;
  for (const dir of ['.', 'agent-collab', 'agent-collab/reviews', 'agent-collab/refined-datatypes']) {
    for (const name of fs.readdirSync(path.join(jca, dir)).sort()) {
      if (!name.endsWith('.md')) continue;
      const file = path.posix.join(dir, name);
      errors.push(...check(file, fs.readFileSync(path.join(jca, file), 'utf8')));
      sources++;
    }
  }
  console.log('Checked list boundaries in %d Markdown sources', sources);
  for (const error of errors) console.error(error);
  if (errors.length) process.exitCode = 1;
}
