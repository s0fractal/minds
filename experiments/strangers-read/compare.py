"""How many programs of the readers agree with the reference on the whole grid (README.md). Runs text that models wrote,
with no builtins but int, min, max and abs; read the answers before you run it on new ones."""
import json,hashlib,itertools,re,glob
B='experiments/strangers-read/'
def fn(src,name):
    g={'__builtins__':{'int':int,'min':min,'max':max,'abs':abs}}; exec(src,g); return g[name]
for d,a in(('','answers-1.txt'),('again/','answers-2.txt')):
    A=json.load(open(B+a))
    for f in sorted(glob.glob(B+d+'0*.json')):
        q=json.load(open(f)); h=hashlib.sha256(open(f,'rb').read()).hexdigest()
        ref=fn(q['reference'],q['name']); grid=list(itertools.product(*q['grid'])); n=0; rest=[]
        for x in A:
            if x['question']!=h: continue
            m=re.search(r'def '+q['name']+r'\(.*?(?=\n```|\n\S|\Z)',x['text'],re.S)
            try:
                p=fn(m.group(0),q['name']); bad=sum(int(p(*v) or 0)!=ref(*v) if q['name']=='status' else bool(p(*v))!=bool(ref(*v)) for v in grid)
                if bad==0: n+=1
                else: rest.append((x['model'][:12],bad))
            except Exception as e: rest.append((x['model'][:12],'no program'))
        print(d+f.split('/')[-1],n,rest)
