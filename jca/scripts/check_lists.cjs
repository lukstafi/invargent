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

// Scan the paragraph that starts at a line. Set math to the lines that
// begin inside one of its displays, and return the line after its last.
function scanParagraph(lines, start, math) {
  let end = start;
  while (lines[end]?.trim()) math.delete(end++);
  const text = lines.slice(start, end).join('\n');
  for (const {0: token, index, groups} of text.matchAll(tokens)) {
    if (!groups.display) continue;
    const first = start + text.slice(0, index).split('\n').length;
    for (let i = 1; i < token.split('\n').length; i++) math.add(first + i - 1);
  }
  return end;
}

// Split a source into lines with its fenced code blanked out. Return them
// with the set of lines that begin inside display math, and an error for
// an unclosed fence. check_headings.cjs shares this scan.
function scan(file, markdown) {
  const errors = [];
  const where = i => file + ':' + (i + 1);
  const lines = markdown.split(/\r?\n/);
  const math = new Set();
  // A display that opens before a fence-like line
  // contains it, and a fence that opens first contains the delimiters. So
  // the text after a fence is scanned afresh.
  for (let i = 0, end = 0; i < lines.length; i++) {
    if (i >= end) end = scanParagraph(lines, i, math);
    if (math.has(i)) continue;
    const marker = item.exec(lines[i])?.[0] ?? '';
    const open = /^\s*(`{3,}(?=[^`]*$)|~{3,})/.exec(lines[i].slice(marker.length));
    // Pandoc reads tildes directly under a paragraph as text.
    if (!open || !(open[1][0] === '`' || marker || !lines[i - 1]?.trim())) continue;
    lines[i] = marker;
    const opener = i;
    for (let closed = false; !closed;) {
      if (++i === lines.length) {
        errors.push(where(opener) + ': unclosed code fence');
        break;
      }
      closed = /^\s*(`{3,}|~{3,})\s*$/.exec(lines[i])?.[1].startsWith(open[1]);
      lines[i] = '';
    }
    end = i + 1;
  }
  return {lines, math, errors, where};
}

function check(file, markdown) {
  const {lines, math, errors, where} = scan(file, markdown);
  // A line of math can open with a minus sign and is no list item.
  const isItem = i => !math.has(i) && item.test(lines[i]);
  lines.forEach((_, i) => {
    if (i && isItem(i) && /^\S/.test(lines[i - 1]) && !isItem(i - 1)) {
      errors.push(where(i) + ': list marker without a blank line above it');
    }
  });
  return errors;
}

function* readSources() {
  const jca = path.join(__dirname, '..');
  for (const dir of ['.', 'agent-collab', 'agent-collab/reviews', 'agent-collab/refined-datatypes']) {
    for (const name of fs.readdirSync(path.join(jca, dir)).sort()) {
      if (!name.endsWith('.md')) continue;
      const file = path.posix.join(dir, name);
      yield [file, fs.readFileSync(path.join(jca, file), 'utf8')];
    }
  }
}

module.exports = Object.assign(check, {scan, readSources});

if (require.main === module) {
  const errors = [];
  let sources = 0;
  for (const [file, markdown] of readSources()) {
    errors.push(...check(file, markdown));
    sources++;
  }
  console.log('Checked list boundaries in %d Markdown sources', sources);
  for (const error of errors) console.error(error);
  if (errors.length) process.exitCode = 1;
}
