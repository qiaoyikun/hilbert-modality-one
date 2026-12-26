"""Package the statement guide and the independent Lean library without local caches."""
from pathlib import Path
import hashlib
import zipfile

root = Path(__file__).resolve().parents[1]
out = root / 'output/pdf'
package = 'hilbert-functions-and-lean'
archive = out / (package + '.zip')
def digest(data):
    return hashlib.sha256(data).hexdigest()

# Use only the reviewed edition of the full paper and its proof library.
edition = {}
for manifest in ['formalisation-paper/evidence/sources.sha256', 'SHA256SUMS']:
    for line in (root / manifest).read_text().splitlines():
        key, name = line.split('  ', 1)
        edition[name] = key

def reviewed(name):
    data = (root / name).read_bytes()
    if digest(data) != edition[name]:
        raise ValueError('Changed since the statement comparison: '+name)
    return data

files = {}
for name in sorted(edition):
    if (name.startswith('HilbertModality/HilbertModality/') and name.endswith('.lean')) or name in {
        'HilbertModality/HilbertModality.lean', 'HilbertModality/lake-manifest.json',
        'HilbertModality/lakefile.toml', 'HilbertModality/lean-toolchain',
        'HilbertModality/Checks/Audit.lean', 'HilbertModality/Checks/Replay.lean',
        'HilbertModality/Checks/Counts.lean', 'manuscript/main.pdf',
        'notices/CC-BY-4.0.txt', 'notices/MIT-prior.txt', 'CITATION.bib',
    }:
        files[name] = reviewed(name)
library = {p.relative_to(root).as_posix()
           for p in (root/'HilbertModality/HilbertModality').rglob('*.lean')}
if not library or not library.issubset(files):
    raise ValueError('Review new modules before packaging')
for f in ['Reader.lean','build.py','verify.sh']:
    files['companion/'+f]=reviewed('companion/'+f)
files['README.md']=reviewed('companion/README.md')
files['hilbert-functions.pdf']=reviewed('output/pdf/hilbert-functions.pdf')
# Preserve the original notices with plain paths for resources outside the slim bundle.
notice=reviewed('NOTICES.md').decode()
for display, target in [('Revision notes','revision/README.md'),('computations','computations/')]:
    notice=notice.replace('['+display+']('+target+')',display+' in the full repository')
files['NOTICES.md']=notice.encode()
files['SHA256SUMS']=''.join(f'{digest(files[k])}  {k}\n' for k in sorted(files)).encode()
with zipfile.ZipFile(archive, 'w') as z:
    for k in sorted(files):
        entry=zipfile.ZipInfo(package+'/'+k, (2026,12,26,0,0,0))
        entry.external_attr=(0o100755 if k.endswith('.sh') else 0o100644)<<16
        z.writestr(entry,files[k],compress_type=zipfile.ZIP_DEFLATED,compresslevel=9)
with zipfile.ZipFile(archive) as z:
    assert z.testzip() is None
    assert len(z.namelist()) == len(files)
    assert all(z.read(package+'/'+k)==v for k,v in files.items())
print(f'{archive.name} contains {len(files)} files, including {len(library)+1} library modules.')
