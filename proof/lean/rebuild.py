"""Read-only source inventory or clean local proof rebuild. Python 3.10+."""
import argparse, hashlib, json, os, re, subprocess, sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent
LEAN = '611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9'
MATH = 'fc4f59e577feb1a4956671bc04ac18aaaf8cd842'
ALLOWED = ['propext', 'Quot.sound', 'Classical.choice']
CLAIMS = ['Seat5Export.tuple_claims','Seat5Export.period_claim',
          'Seat5Export.scale','Seat5Export.exponent','Seat5.elementary_period']
PRIMS = ('Quot Quot.mk Quot.lift Quot.ind Nat.add Nat.sub Nat.mul Nat.pow Nat.gcd Nat.div '
         'Nat.mod Nat.beq Nat.ble Nat.land Nat.lor Nat.xor Nat.shiftLeft Nat.shiftRight '
         'String.ofList Char.ofNat List eagerReduce Nat String String.mk Char optParam '
         'autoParam semiOutParam outParam').split()

def require(test, msg):
    if not test:
        raise SystemExit(msg)

def digest(path):
    h = hashlib.sha256()
    with path.open('rb') as src:
        for block in iter(lambda: src.read(4*1024*1024), b''):
            h.update(block)
    return h.hexdigest()

def inventory():
    record = json.loads((ROOT/'sources.json').read_text(encoding='utf8'))
    files = {p.relative_to(ROOT).as_posix():p for p in ROOT.rglob('*.lean')}
    require(set(files) == set(record), 'Unexpected or missing Lean files')
    for name, p in files.items():
        require(not p.is_symlink() and p.resolve().is_relative_to(ROOT) and
                digest(p)==record[name], 'Source mismatch: '+name)
    mods = {}
    for top, count in [('app',326),('helpers',5),('vendor/abc-lean/src',604),('review',2)]:
        ps = sorted((ROOT/top).rglob('*.lean'))
        require(len(ps)==count,'Count mismatch for '+top)
        for p in ps:
            name = '.'.join(p.relative_to(ROOT/top).with_suffix('').parts)
            require(name not in mods and name.split('.')[0] not in ('Mathlib','Init','Lean'),
                    'Ambiguous module '+name)
            mods[name]=(p,top)
        print(top,count)
    require(len(set(n.lower() for n in mods))==len(mods),'Case-insensitive name conflict')
    seen,visiting,order = set(),set(),[]
    def visit(n):
        if n in seen or n.split('.')[0] in ('Init','Lean','Mathlib'):
            return
        require(n in mods and n not in visiting,'Missing or cyclic dependency '+n)
        visiting.add(n)
        source=mods[n][0].read_text(encoding='utf8')
        for dep in re.findall(r'(?m)^import[ \t]+([\w.]+)',source):
            visit(dep)
        visiting.remove(n)
        order.append(n)
        seen.add(n)
    for root in ['VerifyConclusion','Elementary']:
        visit(root)
    require(seen == set(mods),'Unreachable sources: '+str(set(mods)-seen))
    for mod in ['Seat5Full','Theorems.Subspace','CollatzLib.FiveRunGenuine',
                'CollatzLib.SixActualGenuine','Seat5Conclusion']:
        require(mod in seen, 'Absent dependency: '+mod)
    print('Source inventory and import graph checked. This alone establishes no proof.')
    return mods,order

def environment(base,build):
    bin_dir=base/'lean-4.36.0/bin'
    ext='.exe' if os.name=='nt' else ''
    programs = {k:bin_dir/(k+ext) for k in ['lean','leanexport','nanoda_bin']}
    version = subprocess.check_output([programs['lean'],'--version'],text=True)
    print(version.strip())
    require('4.36.0' in version and LEAN in version,'Compiler pin mismatch')
    math=base/'mathlib4'
    manifest=json.loads((ROOT/'vendor/abc-lean/lake-manifest.json').read_text(encoding='utf8'))
    require(next(p['rev'] for p in manifest['packages'] if p['name']=='mathlib')==MATH,
            'Mathlib pin mismatch')
    paths = [build]
    for p in manifest['packages']:
        repo=math if p['name']=='mathlib' else math/'.lake/packages'/p['name']
        rev=subprocess.check_output(['git','-C',repo,'rev-parse','HEAD'],text=True).strip()
        require(rev==p['rev'], 'Git pin mismatch at '+str(repo))
        require(not subprocess.check_output(['git','-C',repo,'status','--porcelain','-uno']),
                'Changed tracked files at '+str(repo))
        paths.append(repo/'.lake/build/lib/lean')
    require((math/'.lake/build/lib/lean/Mathlib.olean').is_file(),'Need compiled Mathlib')
    env=dict(os.environ,LEAN_PATH=os.pathsep.join(map(str,paths)),LEAN_NUM_THREADS='2')
    print('Pinned compiler and Mathlib checkouts found. Their existing binaries are trusted inputs.')
    return programs,env

def compile_one(name,info,build,lean,env):
    path,top=info
    target=build/Path(*name.split('.')).with_suffix('.olean')
    target.parent.mkdir(exist_ok=True,parents=True)
    flags=['-DautoImplicit=false','-DmaxSynthPendingDepth=3','-Dlinter.concreteInstances=false'] if top in ('helpers','vendor/abc-lean/src') else []
    result=subprocess.run([lean,'-j2','--root=.',*flags,'-o',target,path.relative_to(ROOT/top)],
                          cwd=ROOT/top, env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,
                          text=True,encoding='utf8',errors='replace')
    out=result.stdout
    (target.with_suffix('.log')).write_text(out,encoding='utf8')
    if result.returncode or not target.is_file() or 'sorryAx' in out or re.search(r'declaration uses .sorry.',out):
        raise SystemExit(name+' failed\n'+out[-2300:])
    if top=='review':
        for claim in CLAIMS:
            if (name=='Elementary') != (claim=='Seat5.elementary_period'):
                continue
            matches=re.findall("^'"+re.escape(claim)+r"' depends on axioms: \[([^\]]*)\]$",out,re.M)
            require(len(matches)==1 and set(matches[0].split(', '))<=set(ALLOWED),'Audit failed: '+claim)
            print(claim,'axioms',matches[0])

def independent(build,programs,env):
    # Import the two review statements together so the independent checker sees both.
    joint=build/'JoinedAudit.lean'
    joint.write_text('import VerifyConclusion\nimport Elementary\n', encoding='utf8')
    subprocess.run([programs['lean'],'-j2','--root=.','-o','JoinedAudit.olean',joint.name],
                   cwd=build,env=env,check=True)
    exported=build/'audit.ndjson'
    with exported.open('xb') as stream:
        subprocess.run([programs['leanexport'],'JoinedAudit','--',*PRIMS[:4],*CLAIMS,*PRIMS[4:]],
                       cwd=build,env=env,stdout=stream,check=True)
    print('Export bytes',exported.stat().st_size,'SHA256',digest(exported))
    cfg=build/'nanoda.json'
    cfg.write_text(json.dumps(dict(use_stdin=False,export_file_path=str(exported),
        permitted_axioms=ALLOWED,unpermitted_axiom_hard_error=True,num_threads=2,
        nat_extension=True,string_extension=True)),encoding='utf8')
    subprocess.run([programs['nanoda_bin'],cfg],cwd=build,env=env,check=True)
    print('Independent checker exited successfully on both review statements and their dependencies.')

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--base',type=Path,help='Parent of lean-4.36.0 and mathlib4')
    parser.add_argument('--stage',type=Path,help='New empty directory outside the source tree')
    parser.add_argument('--nanoda',action='store_true',help='Export and replay the complete proof after compiling')
    args=parser.parse_args()
    mods,order=inventory()
    if not args.base:
        require(not args.stage and not args.nanoda,'Pass --base to compile')
        return
    base=args.base.resolve()
    stage=args.stage.resolve() if args.stage else ROOT.parent/'inventory_only'
    require(not stage.is_relative_to(ROOT) and not stage.is_relative_to(base),'Use separate scratch storage')
    programs,env=environment(base,stage)
    if not args.stage:
        require(not args.nanoda,'--nanoda requires --stage')
        return
    require(not stage.exists() or (stage.is_dir() and not any(stage.iterdir())),'Need a new empty build directory')
    stage.mkdir(exist_ok=True,parents=True)
    for i,name in enumerate(order,1):
        print(i,'/',len(order),name)
        compile_one(name,mods[name],stage,programs['lean'],env)
    print('Lean accepted the named results. Review their definitions independently.')
    if args.nanoda:
        independent(stage,programs,env)

if __name__=='__main__':
    sys.stdout.reconfigure(encoding='utf8',line_buffering=True)
    main()
