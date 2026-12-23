// Check the generated JCA index and the HTML in the three note directories
// below. Read Pandoc's text-only span.math with \( ... \) or \[ ... \].
// Compile each page with MathJax 3 base and AMS. Reject other packages
// and pre-rendered MathJax output. Only a browser checks the CDN script,
// page JavaScript, font loading and layout. Ignore TeX outside these spans.
//
// Warn about a paragraph that looks like a collapsed Markdown list: its
// direct text has a colon, whitespace, then "- " or "1. ", and later a
// second "- " or "2. ". Direct text leaves out nested markup, code and math.
// So the heuristic misses a list whose lead-in has no colon, or has it
// inside markup such as <em>. It also misses one-item lists and other
// markers. check_lists.cjs checks the Markdown source without needing a
// colon. The warning remains for lists in block quotes and in indented
// paragraphs, which check_lists.cjs does not check. It never affects the
// exit status.
//
// Resolve nonempty a[href] fragments against the published page URL and
// try literal then decoded IDs and named anchors, or the special #top.
// Require an explicit HTML filename for other pages. Skip other origins,
// PDF #page=N and Lean/OCaml #LN links. Targets must exist before scripts
// run. Assume no <base> tag.

const fs = require('node:fs');
const path = require('node:path');
const {unescape: percentDecode} = require('node:querystring');
const {parse} = require('parse5');
const mathjax = require('mathjax');

const root = new URL('https://lukstafi.github.io/invargent/jca/');

function* pages() {
  const jca = path.join(__dirname, '..');
  yield ['Herbrand_JCA.html', fs.readFileSync(path.join(jca, 'Herbrand_JCA.html'), 'utf8')];
  for (const dir of ['agent-collab', 'agent-collab/reviews', 'agent-collab/refined-datatypes']) {
    for (const name of fs.readdirSync(path.join(jca, dir)).sort()) {
      if (name.endsWith('.html')) {
        yield [dir + '/' + name, fs.readFileSync(path.join(jca, dir, name), 'utf8')];
      }
    }
  }
}

function* elements(node) {
  if (node.tagName) yield node;
  for (const child of node.childNodes || []) yield* elements(child);
}

function localFragment(href, url) {
  if (!href?.includes('#')) return;
  const target = new URL(href, url);
  if (target.origin !== root.origin || !target.hash) return;
  const page = decodeURIComponent(target.pathname);
  const fragment = target.hash.slice(1);
  if (/\.pdf$/.test(page) && /^page=\d+$/.test(fragment)) return;
  if (/\.(lean|mli?)$/.test(page) && /^L\d+(-L?\d+)?$/.test(fragment)) return;
  return {page, fragment};
}

// MathJax normally paints an unknown command red and continues. Turning
// off noundefined makes the first such command a TeX error in each span.
const ready = mathjax.init({
  loader: {load: ['input/tex']},
  tex: {packages: ['base', 'ams'], formatError(_jax, error) { throw error; }},
});

async function check(inputs) {
  const mj = await ready;
  const anchors = new Map();
  const links = [];
  const errors = [];
  const warnings = [];
  let formulas = 0;
  for (const [file, html] of inputs) {
    const url = new URL(file.split('/').map(encodeURIComponent).join('/'), root);
    const ids = new Set();
    anchors.set(root.pathname + file, ids);
    // texReset clears equation numbers but retains AMS operator definitions.
    mj.startup.getComponents();
    mj.startup.makeMethods();
    for (const node of elements(parse(html, {sourceCodeLocationInfo: true}))) {
      const attr = name => node.attrs.find(a => a.name === name)?.value;
      const where = file + ':' + node.sourceCodeLocation?.startLine;
      if (node.tagName === 'p') {
        const text = node.childNodes.map(child =>
          child.nodeName === '#text' ? child.value : '\uFFFC').join('');
        if (/:\s+-\s[\s\S]*\s-\s|:\s+1\.\s[\s\S]*\s2\.\s/.test(text)) {
          warnings.push(where + ': possible Markdown list rendered as a paragraph');
        }
      }
      if (attr('id')) ids.add(attr('id'));
      if (node.tagName === 'a') {
        if (attr('name')) ids.add(attr('name'));
        const href = attr('href');
        try {
          const target = localFragment(href, url);
          if (target) links.push({where, href, ...target});
        } catch (error) {
          errors.push(where + ': ' + error.message + ' in ' + href);
        }
      }
      if (['mjx-container', 'mjx-merror', 'merror'].includes(node.tagName)) {
        errors.push(where + ': unexpected rendered math ' + node.tagName);
      }
      if (node.tagName !== 'span' || !attr('class')?.split(/\s+/).includes('math')) continue;
      const tex = node.childNodes.map(child => child.value).join('').trim();
      const display = tex.startsWith('\\[') && tex.endsWith('\\]');
      if (node.childNodes.some(child => child.nodeName !== '#text') ||
          !(display || (tex.startsWith('\\(') && tex.endsWith('\\)')))) {
        errors.push(where + ': expected a delimited Pandoc math span');
        continue;
      }
      formulas++;
      try {
        await mj.tex2mmlPromise(tex.slice(2, -2), {display});
      } catch (error) {
        errors.push(where + ': ' + error.message);
      }
    }
  }

  for (const {where, href, page, fragment} of links) {
    const ids = anchors.get(page);
    if (!ids) {
      errors.push(where + ': no published HTML page for ' + href);
      continue;
    }
    if (ids.has(fragment)) continue;
    const decoded = percentDecode(fragment);
    if (!ids.has(decoded) && decoded.toLowerCase() !== 'top') {
      errors.push(where + ': no anchor for ' + href);
    }
  }
  return {errors, warnings, pages: anchors.size, formulas, links: links.length};
}

module.exports = check;

if (require.main === module) {
  check(pages()).then(({errors, warnings, pages, formulas, links}) => {
    console.log('Checked %d pages, %d formulas and %d local fragments', pages, formulas, links);
    for (const warning of warnings) console.warn('warning: ' + warning);
    for (const error of errors) console.error(error);
    if (errors.length) process.exitCode = 1;
  });
}
