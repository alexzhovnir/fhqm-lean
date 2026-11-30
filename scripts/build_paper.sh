#!/usr/bin/env bash
# Build docs/paper/koide_note.pdf from docs/PAPER_EN.md with pandoc (MathML) and headless Chromium.
set -euo pipefail
ROOT="$(cd "$(dirname "$0")/.." && pwd)"
TMP="$(mktemp -d)"
trap 'rm -rf "$TMP"' EXIT
# English figures: SVG from the main script, PNG by a screenshot in headless Chromium.
python3 "$ROOT/scripts/koide_bridges.py" --svg-rule "$ROOT/docs/paper/fig_triangle_en.svg" > /dev/null
python3 "$ROOT/scripts/koide_bridges.py" --svg-compton "$ROOT/docs/paper/fig_compton_en.svg" > /dev/null
python3 "$ROOT/scripts/koide_bridges.py" --svg-line "$ROOT/docs/paper/fig_line_en.svg" > /dev/null
cat > "$TMP/shot.js" <<'JS'
const { chromium } = require('playwright');
(async () => {
  const b = await chromium.launch();
  for (const f of process.argv.slice(2)) {
    const p = await b.newPage({ viewport: { width: 1500, height: 900 }, deviceScaleFactor: 2 });
    await p.goto('file://' + f + '.svg');
    await p.screenshot({ path: f + '.png' });
    await p.close();
  }
  await b.close();
})();
JS
NODE_PATH="$(npm root -g)" node "$TMP/shot.js" "$ROOT/docs/paper/fig_triangle_en" "$ROOT/docs/paper/fig_compton_en" "$ROOT/docs/paper/fig_line_en"
python3 - "$ROOT" "$TMP" <<'PY'
import sys
root, tmp = sys.argv[1], sys.argv[2]
s = open(root + '/docs/PAPER_EN.md', encoding='utf-8').read()
fig = lambda f, cap: f'\n![{cap}]({root}/docs/paper/{f})\n\n'
a = '## 3. The figure as Compton kinematics\n'
b = '## 4. Koide\'s relation as independence of two shares\n'
assert s.count(a) == 1 and s.count(b) == 1
s = s.replace(a, fig('fig_triangle_en.png', 'Figure 1. The ideal triangle in velocity space with its incircle and horocycle arcs.') + a)
s = s.replace(b, fig('fig_compton_en.png', 'Figure 2. Compton scattering at the electron\'s rest energy: rest frame and velocity space.') + b)
open(tmp + '/paper.md', 'w', encoding='utf-8').write(s)
open(tmp + '/style.html', 'w').write('''<style>
html{font-size:11pt}
body{font-family:"DejaVu Serif","Liberation Serif",Georgia,serif;max-width:none;margin:0;padding:0;line-height:1.45;color:#111}
h1.title{font-size:17pt;text-align:center;line-height:1.25;margin:0 0 .4em}
p.author,p.date{text-align:center;margin:.1em 0;color:#444}
h2{font-size:13pt;margin:1.3em 0 .4em;break-after:avoid}
table{border-collapse:collapse;margin:.8em auto;font-size:10pt;break-inside:avoid}
th,td{border:1px solid #999;padding:3px 8px;text-align:left}
th{background:#eee}
code{font-family:"DejaVu Sans Mono",monospace;font-size:9pt}
img{max-width:78%;display:block;margin:.6em auto}
figure{margin:1em 0;break-inside:avoid} figcaption{text-align:center;font-size:9.5pt;color:#333}
math{font-size:105%}
</style>''')
PY
pandoc "$TMP/paper.md" -s --mathml --include-in-header "$TMP/style.html" -o "$TMP/paper.html"
cat > "$TMP/pdf.js" <<'JS'
const { chromium } = require('playwright');
(async () => {
  const [html, out] = process.argv.slice(2);
  const b = await chromium.launch();
  const p = await b.newPage();
  await p.goto('file://' + html);
  await p.pdf({ path: out, format: 'A4', margin: { top: '22mm', bottom: '22mm', left: '22mm', right: '22mm' },
    displayHeaderFooter: true, headerTemplate: '<span></span>',
    footerTemplate: '<div style="font-size:8pt;width:100%;text-align:center"><span class="pageNumber"></span></div>' });
  await b.close();
})();
JS
NODE_PATH="$(npm root -g)" node "$TMP/pdf.js" "$TMP/paper.html" "$ROOT/docs/paper/koide_note.pdf"
echo "built $ROOT/docs/paper/koide_note.pdf"
