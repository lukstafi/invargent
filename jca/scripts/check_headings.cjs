// Check that each heading in a JCA Markdown source has its section in the
// committed page, so that a page nobody rebuilt fails CI. This needs no
// Pandoc.
//
// Read every source that check_lists.cjs reads, except those in the
// unpublished set below. The page has the same name with .html, except
// where the builder registers another name. A source without its page is
// an error.
//
// Read a heading as an unindented line of one to six "#", a space and text
// made only of:
//   - plain characters, which are all but \ ` $ * _ { } [ ] < & @ # ~ ^
//   - `code` between single backticks
//   - math as $...$ or \(...\)
//   - *emphasis* around plain characters
//   - a final {#identifier}, which is dropped
// The page must have a heading of that level and text, after the match for
// the source's previous heading. Pandoc's typographic quotes, dashes,
// ellipses and no-break spaces equal their ASCII spellings.
//
// Report, as a form this check cannot read: other text in a heading, "##"
// anywhere else, a "#" before a blank and after a blank or ">", a line
// underlined with "=" or "-" (in a list item or block quote too), and an
// HTML heading tag. So a heading in a list item, block quote or definition
// is reported, and so is an indented code block with a "# " comment, which
// must be fenced.
//
// Skip a YAML block that opens the file, and the fenced code and display
// math that check_lists.cjs finds. It takes a fence at any indentation, so
// an unindented heading between two fence lines that Pandoc reads as
// indented code is missed. The check compares headings only: it does not
// see a stale body, identifier or site header, or a section the page has
// and the source has lost.

const fs = require('node:fs');
const path = require('node:path');
const {parse} = require('parse5');
const {scan, readSources} = require('./check_lists.cjs');

// The builder registers no page for these.
const unpublished = new Set(['agent-collab/thesis-review-34-40-instrumented.md']);

// build_agent_collab_html.sh gives this source a page of another name.
const renamed = new Map([
  ['agent-collab/refined-datatypes/README.md', 'agent-collab/refined-datatypes/index.html'],
]);
const pageOf = file => renamed.get(file) ?? file.replace(/\.md$/, '.html');

const plain = /[^\\`$*_{}[\]<&@#~^]+/.source;
const inline = new RegExp([
  '(?<plain>' + plain + ')',
  /`(?<code>[^`]+)`(?!`)/.source,
  /\$(?!\s)(?<dollars>(?:[^$\\]|\\[^])+)(?<!\s)\$(?!\d)/.source,
  /\\\((?<parens>.+?)\\\)/.source,
  /\*(?!\s)(?<emphasis>PLAIN)(?<!\s)\*/.source.replace('PLAIN', plain),
].join('|'), 'y');

const ascii = {'‘': "'", '’': "'", '“': '"', '”': '"', '–': '--', '—': '---', '…': '...'};
const normalize = text =>
  text.replace(/[‘’“”–—…]/g, c => ascii[c]).replace(/\s+/g, ' ').trim();

// The text of a heading as the page shows it, or undefined.
function headingText(source) {
  const text = source.replace(/\s\{#[\w:.-]+\}\s*$/, '').trim();
  let shown = '';
  for (inline.lastIndex = 0; inline.lastIndex < text.length;) {
    const groups = inline.exec(text)?.groups;
    if (!groups) return;
    const math = groups.dollars ?? groups.parens;
    shown += math ? '\\(' + math + '\\)' : groups.plain ?? groups.code ?? groups.emphasis;
  }
  return normalize(shown) || undefined;
}

const textOf = node => node.value ?? (node.childNodes ?? []).map(textOf).join('');

// The template prints the YAML title as h1.title, which is no section.
const isTitle = node => node.attrs.some(a => a.name === 'class' && a.value === 'title');

function* pageHeadings(node) {
  if (/^h[1-6]$/.test(node.tagName) && !isTitle(node)) {
    yield {level: +node.tagName[1], text: normalize(textOf(node))};
  }
  for (const child of node.childNodes ?? []) yield* pageHeadings(child);
}

function check(file, markdown, html) {
  const {lines, math, errors, where} = scan(file, markdown);
  const shown = [...pageHeadings(parse(html))];
  let next = 0;
  let start = 0;
  // Above a blank line, "---" is a rule and opens no YAML block.
  if (lines[0] === '---' && lines[1]?.trim()) {
    const end = lines.findIndex((line, i) => i && /^(---|\.\.\.)\s*$/.test(line));
    if (end > 0) start = end + 1;
  }
  let headings = 0;
  for (let i = start; i < lines.length; i++) {
    if (math.has(i)) continue;
    const line = lines[i];
    const heading = /^(#{1,6})\s+(.*)$/.exec(line);
    if (!heading) {
      if (/##|(?:^|[\s>])#(?:\s|$)/.test(line) ||
          (/^[\s>]*(=+|-+)\s*$/.test(line) && i > start && /[^\s>]/.test(lines[i - 1])) ||
          /<h[1-6]\b/i.test(line)) {
        errors.push(where(i) + ': cannot read this heading form: ' + line.trim());
      }
      continue;
    }
    headings++;
    const level = heading[1].length;
    const text = headingText(heading[2]);
    if (text === undefined) {
      errors.push(where(i) + ': cannot read this heading form: ' + line.trim());
      continue;
    }
    const found = shown.findIndex((h, k) => k >= next && h.level === level && h.text === text);
    if (found < 0) {
      errors.push(where(i) + ': the page has no such section here, rebuild it: ' + line.trim());
    } else {
      next = found + 1;
    }
  }
  return {errors, headings};
}

module.exports = Object.assign(check, {pageOf});

if (require.main === module) {
  const jca = path.join(__dirname, '..');
  const errors = [];
  let pages = 0;
  let headings = 0;
  for (const [file, markdown] of readSources()) {
    if (unpublished.has(file)) continue;
    const page = pageOf(file);
    if (!fs.existsSync(path.join(jca, page))) {
      errors.push(file + ': no committed page ' + page);
      continue;
    }
    const result = check(file, markdown, fs.readFileSync(path.join(jca, page), 'utf8'));
    errors.push(...result.errors);
    headings += result.headings;
    pages++;
  }
  console.log('Checked %d headings against %d pages', headings, pages);
  for (const error of errors) console.error(error);
  if (errors.length) process.exitCode = 1;
}
