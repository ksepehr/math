"""Build manuscript.pdf using pdfLaTeX with shell escape disabled. Requires Python 3.10+."""
from pathlib import Path
import argparse
import hashlib
import os
import re
import shutil
import subprocess
import sys
import tempfile

def build(root,output,keep=None):
    tex=root/'tex'
    rootfiles=sorted(tex.glob('*.tex'))
    if not rootfiles or (tex/'paper.tex') not in rootfiles:
        raise RuntimeError(f'Missing source in {tex}')
    if output.exists() and output.is_dir(): raise RuntimeError(output)
    with tempfile.TemporaryDirectory(prefix='tex-') as d:
        run=Path(d)
        for file in rootfiles:
            if file.is_symlink(): raise RuntimeError(file)
            shutil.copyfile(file,run/file.name)
        env=dict(os.environ, SOURCE_DATE_EPOCH='1798588800',FORCE_SOURCE_DATE='1',
                 TZ='UTC',openin_any='p',openout_any='p')
        command=['pdflatex','-no-shell-escape','-file-line-error','-interaction=nonstopmode',
                 '-halt-on-error','paper.tex']
        previous=None
        for i in range(1,7):
            proc=subprocess.run(command,cwd=run,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
            if proc.returncode:
                print(proc.stdout.decode(errors='replace')[-2200:],file=sys.stderr)
                raise RuntimeError(f'pdfLaTeX failed on pass {i}')
            log=(run/'paper.log').read_text(errors='replace')
            stable=tuple((run/f'paper.{ext}').read_bytes() for ext in ['aux','out'])
            if i>=3 and stable==previous and not re.search(r'Rerun to get|Rerun LaTeX|Please rerun',log,re.I):
                break
            previous=stable
        else: raise RuntimeError('Page numbers or bookmarks did not stabilize.')
        alerts=re.findall(r'(?im)^.*(?:Warning:|overfull \\[hv]box|missing character|undefined references|multiply defined|has been referenced but does not exist).*$',log)
        if keep:
            keep.mkdir(exist_ok=True,parents=True)
            for ext in ('aux','log','out','pdf'):
                shutil.copyfile(run/f'paper.{ext}',keep/f'paper.{ext}')
        if alerts: raise RuntimeError('Inspect the final log.\n'+'\n'.join(alerts))
        pdf=(run/'paper.pdf').read_bytes()
        output.parent.mkdir(exist_ok=True,parents=True)
        output.write_bytes(pdf)
        print(f'{root.name} built using {i} passes, {len(pdf):,} bytes, SHA-256 {hashlib.sha256(pdf).hexdigest()}')
if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--root',type=Path,default=Path(__file__).resolve().parent)
    parser.add_argument('--out',type=Path,default=Path('recompiled.pdf'))
    parser.add_argument('--logs',type=Path)
    options=parser.parse_args()
    build(options.root,options.out,options.logs)
