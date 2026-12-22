// Check that a blank line precedes each list in the JCA Markdown sources.
// Without one, Pandoc folds a list into the paragraph above it and prints
// its markers as running text.
//
// Read every *.md file in the four directories below. Report a line that
// opens, after any indentation, with "-", "*", "+", "1." or "1)" and a
// space, when the line above is not blank, not indented and not a list
// item. Skip fenced code and display math between $$ or \[ \] delimiters.
//
// The rule reads lines, not Pandoc's syntax tree. It also asks for a blank
// line under a heading or a table row, where Pandoc would start the list
// anyway, and under an unindented continuation of a list item. Prose that
// wraps onto a line opening with "- " or "2015. " must be wrapped elsewhere.
// It does not look under indented lines, inside block quotes, or at other
// markers ("#.", "(1)", "a.").

const fs = require('node:fs');
const path = require('node:path');

const item = /^\s*(?:[-*+]|\d+[.)])\s/;
const codeSpan = /(?<!`)(`+)(?!`).*?(?<!`)\1(?!`)/g;

function check(file, markdown) {
  const errors = [];
  let above = '';
  let itemAbove = false;
  let fence;
  let math;
  markdown.split(/\r?\n/).forEach((line, i) => {
    const where = file + ':' + (i + 1);
    if (fence) {
      const close = /^\s*(`{3,}|~{3,})\s*$/.exec(line);
      if (close?.[1].startsWith(fence.run)) fence = undefined;
      above = '';
      return;
    }
    // Display math cannot contain a blank line, so a stray delimiter hides
    // no more than the rest of its paragraph.
    if (!line.trim()) math = undefined;
    // A line of math can open with a minus sign and is no list item.
    const isItem = !math && item.test(line);
    if (isItem && /^\S/.test(above) && !itemAbove) {
      errors.push(where + ': list marker without a blank line above it');
    }
    const open = !math && /^\s*(`{3,}(?=[^`]*$)|~{3,})/.exec(isItem ? line.replace(item, '') : line);
    // Pandoc reads tildes directly under a paragraph as text.
    if (open && (open[1][0] === '`' || isItem || !above.trim())) {
      fence = {run: open[1], where};
      return;
    }
    for (const [delimiter] of line.replace(codeSpan, '').matchAll(/\$\$|\\[[\]]/g)) {
      if (!math && delimiter !== '\\]') math = delimiter === '$$' ? '$$' : '\\]';
      else if (delimiter === math) math = undefined;
    }
    above = line;
    itemAbove = isItem;
  });
  if (fence) errors.push(fence.where + ': unclosed code fence');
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
