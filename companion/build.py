"""Vector statement guide. Run with Python and ReportLab. No TeX engine is used."""
import os
import math
import ast
import re
import sys
from pathlib import Path
from functools import lru_cache
from reportlab.lib.colors import HexColor
from reportlab.pdfgen import canvas
from reportlab.pdfbase import pdfmetrics as fm
from reportlab.pdfbase.ttfonts import TTFont
from reportlab.lib.pagesizes import A4

ROOT = Path(__file__).resolve().parents[1]
dest = ROOT/'output/pdf/hilbert-functions.pdf'
dest.parent.mkdir(exist_ok=True, parents=True)
# Use installed OpenType/TrueType faces. FONT_DIR may also be a flat folder.
fontdir = Path(os.environ.get('FONT_DIR','/usr/local/texlive/2026/texmf-dist/fonts/truetype'))
for key, base in {
    'T':'CrimsonPro-Medium', 'I':'CrimsonPro-MediumItalic',
    'B':'CrimsonPro-Bold', 'H':'CrimsonPro-SemiBold',
    'S':'OpenSans-Regular','SB':'OpenSans-Bold','SK':'OpenSans-ExtraBold',
    'M':'NotoSansMono-Medium', 'D':'DejaVuSans', 'DS':'DejaVuSerif'
}.items():
    p=next(fontdir.rglob(base+'.ttf'),None)
    if not p: raise FileNotFoundError(base+'.ttf')
    fm.registerFont(TTFont(key, str(p)))
W,H=A4
L,R=42,W-42
U=R-L
mid=W/2
ink='#162543'
body='#23334A'
muted='#495D73'
rule='#CDD9E3'
teal='#006C65'
mint='#78EDC8'
blue='#3045AF'
sky='#A6C0FF'
apricot='#FFB275'
orange='#A83F1E'
purple='#6348A2'
faint='#F1F5F9'
foam='#E5F6EF'
ice='#EEF1FF'
melon='#FFF0E6'
white='#FFFFFF'
c=canvas.Canvas(str(dest),pagesize=A4,pageCompression=1,invariant=1)
c.setTitle('Hilbert functions of modality at most one')
c.setSubject('Statement guide for commutative local Artinian complex algebras, with Lean 4 verification')
c.setCreator('ReportLab')
c.setAuthor('Hilbert Modality project')
c.setViewerPreference('DisplayDocTitle','true')
errors=[]
def box(x,t,w,h,col):
    c.setFillColor(HexColor(col))
    c.rect(x,H-t-h,w,h,fill=1,stroke=0)
def line(x,t,end,b,col=rule,lw=.65):
    c.setStrokeColor(HexColor(col)); c.setLineWidth(lw)
    c.line(x,H-t,end,H-b)
def width(s,f,z):
    return fm.stringWidth(s,f,z)
def text(x,y,s,f='T',z=13,col=body,align='left',mx=None,track=0):
    w=width(s,f,z)+max(0,len(s)-1)*track
    if align=='right': x-=w
    if align=='center': x-=w*.5
    if mx and w>mx+.1: errors.append((page,y,'excess',round(w-mx,2),s))
    if x<-.1 or x+w>W+.1: errors.append((page,y,'off page',s))
    for ch in s:
        if ord(ch) not in fm.getFont(f).face.charToGlyph:
            raise ValueError((s,f,ch))
    g=c.beginText(x,H-y)
    g.setFillColor(HexColor(col)); g.setFont(f,z)
    if track: g.setCharSpace(track)
    g.textOut(s)
    if track: g.setCharSpace(0)
    c.drawText(g)
    return w
def cap(x,y,s,col=muted,align='left',z=8.2,track=1.15,mx=None):
    return text(x,y,s,'SB',z,col,align,mx,track)
# '$' toggles math italics. Grouped superscripts are used for repeated blocks,
# single powers and angle brackets, with subscripts for indices.
@lru_cache(maxsize=None)
def spans(s,size):
    runs=[]
    def add(v,font,z,dy):
        if runs and (font,z,dy)==runs[-1][1:]: runs[-1]=(runs[-1][0]+v,font,z,dy)
        else: runs.append((v,font,z,dy))
    def parse(part,z,dy=0,math=False):
        i=0
        while i<len(part):
            ch=part[i]
            if ch=='$':
                math=not math; i+=1; continue
            if ch in '^_':
                if part[i+1]=='{':
                    depth,b=1,i+2
                    k=b
                    while depth:
                        depth+=(part[k]=='{')-(part[k]=='}'); k+=1
                    atom=part[b:k-1]; i=k
                else: atom=part[i+1]; i+=2
                parse(atom,.716*z,dy+(-.382*z if ch=='^' else .208*z),True)
                continue
            roman=next((a for a in ('dim','max','min','mod','Aut','GL','log','odd','and','or','rank','span','Sym','det') if part.startswith(a,i)),None)
            if math and roman:
                add(roman,'T',z,dy); i+=len(roman); continue
            font='I' if math and (ch.isalpha() or ch=='ℓ') else 'T'
            k=1
            if ch=='@':
                ch='m'; font='H'
            if ch in 'ℂℕℙ': font='DS'; k=.85
            elif ch in '≡≢⇔↔→∈≤≥≠≲⊆≔⊕∪∤∣∉∅√∑∩⌊⌋⟨⟩':
                font='D'; k=.78
            elif ch=='β': font='DS';k=.84
            elif ch=='μ': font='I'
            elif ord(ch) not in fm.getFont(font).face.charToGlyph:
                font='D';k=.82
            add(ch,font,z*k,dy)
            i+=1
    parse(s,size)
    return runs
def rich(x,y,s,z=13.6,col=body,align='left',mx=None):
    v=spans(s,z)
    w=sum(width(t,f,a) for t,f,a,_ in v)
    if mx and w>mx+.1: errors.append((page,y,'excess',round(w-mx,2),s))
    if align=='center': x-=w/2
    if align=='right': x-=w
    for t,f,a,d in v: x+=text(x,y+d,t,f,a,col)
    return w
def lines(y,ss,z=13.6,dy=17.2,x=L,mx=U,col=body):
    for i,s in enumerate(ss): rich(x,y+i*dy,s,z,col,mx=mx)
def motif(x,t,accent,base,unit=4.5):
    # Heights reproduce the final Hilbert function in the opening example.
    for j,h in enumerate([1,3,2,2,1,1]):
        for k in range(h):
            box(x+j*(unit+1.8),t-(k+1)*(unit+1.8),unit,unit,accent if j>=4 else base)
def start(i,category,heading,accent,subtitle=None):
    global page
    page=i
    c.bookmarkPage('p'+str(i))
    c.addOutlineEntry(heading,'p'+str(i))
    if i==1: return
    motif(L,40,orange,accent,3.7)
    cap(L+45,36,category.upper(),accent)
    cap(R,36,'HILBERT FUNCTIONS    /    STATEMENTS',muted,'right',7.8,.85)
    line(L,51,R,51,accent,1.3)
    text(L,92,heading,'H',32.5,ink,mx=U)
    if subtitle: rich(L,117,subtitle,14,muted,mx=U)
def foot(ac,main,lean):
    line(L,778,R,778)
    cap(L,796,'PAPER',ac,z=7.8,track=.75)
    text(L+41,796,main,'S',8.8,body,mx=U-101)
    cap(L,813,'LEAN',ac,z=7.8,track=.75)
    text(L+41,813,lean,'M',8.0,body,mx=U-89)
    if page == 1:
        text(L,827,'Run the Lean checks from the bundle with','S',8.4,muted)
        text(L+173,827,'bash companion/verify.sh','M',8.2,blue)
    text(R,807,str(page)+' / 5','SB',10.4,ac,'right')
    c.showPage()
def label(y,name,ac,ref=None):
    text(L,y,name,'H',20,ink,mx=U-80)
    if ref: cap(R,y-2,ref,ac,'right',8,.7)
def celltitle(y,second,third,x3,ac):
    box(L,y,U,25,ac)
    for xx,ss in [(L+9,'ROW'),(L+55,second),(x3,third)]:
        cap(xx,y+16,ss,white,z=8.1,track=.95)
def link(i,x,y,x2,y2):
    c.linkRect('', 'p'+str(i), (x,H-y2,x2,H-y), relative=0,thickness=0)
def nums(path,name):
    txt=(ROOT/'HilbertModality/HilbertModality'/path).read_text()
    a=re.search(r'def '+name+r' : List ℕ :=\s*\[([0-9,\s]+)\]',txt)
    return list(map(int,a[1].split(',')))


# 1 · The threshold theorem and the intrinsic parameter count
start(1,'','Hilbert functions of modality at most one',ink)
box(0,0,W,172,ink)
motif(L,42,mint,sky,4.65)
cap(L+53,37,'STATEMENT GUIDE',white,z=8.4,track=1.35)
cap(R,37,'LEAN 4    /    DECEMBER 2026',sky,'right',8.4,.8)
text(L,86,'Hilbert functions','H',41.5,white)
text(L,126,'of modality at most one','H',41.5,mint)
text(L,153,'Commutative local Artinian algebras over the complex numbers','S',11,white)
lines(200,[
    'Let $A$ be a finite-dimensional commutative local $ℂ$-algebra with unit, maximal ideal $@$ and',
    'residue field $ℂ$. We consider all $ℂ$-algebra isomorphisms, with no chosen basis or grading.'
],13.85,18)
rich(mid,249,'$H = (1, h_1, …, h_e)$      $h_i = dim_{ℂ}(@^i/@^{i+1})$      $n = h_1$      $ℓ = 1 + h_1 + ⋯ + h_e$',16.3,ink,'center',U)
lines(276,[
    'Stop at the last nonzero entry and set all later entries to zero. The embedding dimension is $n$',
    'and the length is $ℓ$. A list is admissible if some such algebra has that Hilbert function.'
],13.8)
label(331,'The classification',blue,'THEOREM 14.1')
rich(L,352,'Exactly one line applies to each admissible $H$, regardless of length or embedding dimension.',13.35,mx=U)
for idx,(val,col,bg,txt,ref) in enumerate([
    ('$μ = 0$',teal,foam,'The field $(1)$ or a function in F1 to F12. There are finitely many classes.','p. 2'),
    ('$μ = 1$',blue,ice,'A function in rows A to G. The embedding dimension is at most four.','p. 3'),
    ('$μ ≥ 2$',orange,melon,'Every other admissible function. Some have exactly two parameters.','p. 3')
]):
    y=366+idx*35
    box(L,y,U,33,bg); box(L,y,3,33,col)
    rich(L+39,y+21.5,val,17.5,col,'center')
    rich(L+78,y+21,txt,12.95,ink,mx=U-90-(28 if ref else 0))
    if ref:
        text(R-11,y+20.5,ref,'SB',8.4,col,'right')
        link(int(ref[-1]),L,y,R,y+33)
rich(L,489,'Outside the finite list, each admissible $H$ has continuum many isomorphism classes.',13.35,mx=U)
label(524,'What does modality measure?',teal,'DEFINITION 2.1')
lines(546,[
    'Put $D = ℓ − 1$ and $V = ℂ^D$. Let $X_H$ consist of the commutative associative bilinear products on $V$',
    'with $dim V^i = h_i + ⋯ + h_e$ for $1 ≤ i ≤ e$ and $V^{e+1} = 0$. Here $V^i$ is the span of all $i$-fold products.',
    'The orbits under changes of basis are the isomorphism classes. Let $X_j$ consist of laws with orbit',
    'dimension $j$. Measure each stratum by the dimension of its Zariski closure. The modality is'
],13.25,16.4)
rich(mid,627,'$μ(H) = max_{j : X_j ≠ ∅} (dim X_j − j)$',20.5,teal,'center',U)
lines(651,[
    'For admissible $H$, this is the largest dimension of an irreducible affine variety mapping',
    'polynomially to $X_H$ with finite inverse images of orbits. An empty locus has modality $−∞$.'
],13.35,16.5)
cap(L,701,'APPENDING A FINAL ONE CAN CHANGE THE ANSWER IN EITHER DIRECTION',muted,z=8.0,track=.78)
for j,(seq,val,ac) in enumerate([([1,3,2,2],0,teal),([1,3,2,2,1],2,orange),([1,3,2,2,1,1],1,blue)]):
    x=L+j*(U+8)/3
    if j: line(x-8,715,x-8,756)
    for ii,n in enumerate(seq):
        for k in range(n): box(x+ii*8,748-8*k,6.5,6.5,ac if ii>=4 else ink)
    rich(x+58,732,'$(' + ', '.join(map(str,seq)) + ')$',13.15,body)
    rich(x+58,753,'$μ = '+str(val)+'$',17.2,ac)
foot(blue,'Definition 2.1 · Propositions 2.5 and 2.7 · Theorem 14.1 · Remark 14.2',
     'Reader.classification · Reader.examples · Reader.families · MainResults.embedding_bound')

# 2 · Finite type and the growth test
start(2,'Classification    /    Modality zero','Finitely many classes',teal,
      'An admissible $H$ has $μ(H) = 0$ exactly when it is $(1)$ or one of the twelve rows below.')
lines(149,[
    'Write $C(a,b)$ for the binomial coefficient “$a$ choose $b$” and $N_i(n) = C(n + i − 1, i)$.',
    'All indices are nonnegative integers. The block $a^{[t]}$ means $t$ consecutive copies of $a$.',
    'Empty blocks disappear. Earlier entries count separately. Every row is admissible.'
],13.6,17)
x3=L+294
celltitle(201,'HILBERT FUNCTION','ALLOWED INDICES',x3,teal)
finite=[
    ('$(1, N_1(n), …, N_e(n))$','$n ≥ 1$ and $e ≥ 1$'),
    ('$(1, n, 1^{[s]})$','$n ≥ 2$ and $s ≥ 1$'),
    ('$(1, n, N_2(n) − 1)$','$n ≥ 3$'),
    ('$(1, 2, 2^{[t]}, 1^{[s]})$','$t ≥ 1$, with $s ∈ {0, 1}$ or $s ≥ 2t$'),
    ('$(1, 2, 3, 1^{[s]})$','$s ≥ 1$'),
    ('$(1, 2, 3, 4, 1^{[s]})$','$s ≥ 2$'),
    ('$(1, 2, 3, 2, 1^{[s]})$','$s = 2$ or $s ≥ 4$'),
    ('$(1, 2, 3, 3^{[u]})$','$1 ≤ u ≤ 3$'),
    ('$(1, 3, 2, 1^{[s]})$','$s ≥ 0$'),
    ('$(1, 3, 2^{[t]})$','$t ≥ 2$ and $t ≢ 1$ (mod $3$)'),
    ('$(1, 3, 4)$ or $(1, 3, 5, 7)$','Both functions'),
    ('$(1, 3, 6, 1^{[s]})$','$s ≥ 2$')
]
for i,(form,condition) in enumerate(finite):
    y=226+28.2*i
    if i%2==0: box(L,y,U,28.2,'#F0F8F6')
    text(L+10,y+18.7,'F'+str(i+1),'SB',10,teal)
    rich(L+55,y+18.9,form,14.6,ink,mx=x3-L-63)
    rich(x3,y+18.9,condition,13.9,mx=R-x3-4)
line(L,565,R,565,teal,.9)
label(604,'Which lists are admissible?',teal,'PROPOSITION 2.11')
lines(627,[
    'Start with any finite list $(1,h_1,…,h_e)$ of positive integers. For $h ≥ 1$ and $i ≥ 1$, write $h$ greedily',
    'as a sum of binomial coefficients. At each step choose the largest upper index that fits the',
    'remainder, starting with lower index $i$ and decreasing it by one each time. Stop at zero.'
],13.55,17)
rich(mid,690,'$h = C(b_i,i) + ⋯ + C(b_j,j)$       $h^{⟨i⟩} = C(b_i + 1,i + 1) + ⋯ + C(b_j + 1,j + 1)$',14.2,ink,'center',U)
box(L,704,U,35,foam)
rich(mid,727,'$H$ is admissible   $⇔$   $h_{i+1} ≤ h_i^{⟨i⟩}$  for every  $1 ≤ i < e$.',16.3,teal,'center',U)
rich(L,758,'Equivalently, $H$ is the Hilbert function of a standard graded quotient of $ℂ[x_1, …, x_n]$.',13.15,mx=U)
foot(teal,'Table 1 · Propositions 2.7 and 2.11 · Theorem 14.1',
     'FiniteShape · Reader.admissibility · Reader.listed · MainResults.threshold')


# 3 · The seven rows, including all small-index cases
start(3,'Classification    /    Modality one','Exactly one parameter',blue,
      'These seven rows are admissible. They give exactly the Hilbert functions with $μ(H) = 1$.')
lines(148,[
    'All indices are nonnegative integers. Read $a^{[t]}$ as $t$ copies of $a$. In A, B, E and F, $k$ is the degree',
    'of the last two. In C, $m$ counts all the threes. In D, $u$ counts the fours after the first four.'
],13.6,17.5)
x3=L+226
celltitle(182,'HILBERT FUNCTION','ALLOWED INDICES OR ALTERNATIVES',x3,blue)
y=207
def row(code,h,forms,conds,step=17,fs=13.15):
    global y
    if code in 'ACEG': box(L,y,U,h,'#F2F5FE')
    text(L+10,y+20,code,'SK',11.2,blue)
    lines(y+20,forms,13.95,step,x=L+55,mx=x3-L-59,col=ink)
    lines(y+20,conds,fs,step,x=x3,mx=R-x3-4)
    y+=h
    line(L,y,R,y,rule,.5)
row('A',34,['$(1, 2^{[k]}, 1^{[s]})$'],['$k ≥ 3$ and $2 ≤ s ≤ 2k − 3$'])
row('B',101,['$(1, 2, 3, 2^{[k−2]}, 1^{[s]})$'],[
    '$k = 3$     $s ∈ {0, 1, 3}$',
    '$k = 4$     $s ≠ 2$',
    '$k = 5$     $s = 0$ or $s ≥ 5$',
    '$k ≥ 6$     $s ∈ {0, 1, 2, 2k − 7}$ or $s ≥ 2k − 5$,',
    '              excluding $(k, s) = (7, 2)$.'
])
row('C',85,['$(1, 2, 3^{[m]}, 2^{[b]}, 1^{[s]})$'],[
    '$b = s = 0$ and $m ≥ 5$',
    '$b = 0$, $s ≥ 2$ and either $m = 2$ or ($m = 3$ and $s ≠ 3$)',
    '$b = 1$, $s ≥ 2$ and $m = 2$',
    '$b ≥ 2$, $b ≠ 3$, $s = 0$ and $m = 2$'
])
row('D',70,['$(1, 2, 3, 4, 1)$','$(1, 2, 3, 4, 5, 1^{[s]})$','$(1, 2, 3, 4, 4^{[u]})$'],
    ['Single function','$s ≥ 2$','$1 ≤ u ≤ 4$'],step=18)
row('E',67,['$(1, 3, 2^{[k−1]}, 1^{[s]})$'],[
    '$k ≥ 3$ in both cases.',
    'If $s = 0$, require $k ≡ 2$ (mod $3$).',
    'If $s > 0$, exclude the pairs in $Z$ below.'
])
row('F',35,['$(1, 4, 2^{[k−1]}, 1^{[s]})$'],['$k ≥ 2$ and ($k = 2$ or $s = 0$)'])
row('G',70,['$(1, 3, 3, 1^{[s]})$','Six further functions'],[
    '$s ≥ 0$',
    '$(1, 3, 4, 5)$,   $(1, 3, 5, 7, 9)$,   $(1, 3, 6, 1)$,',
    '$(1, 3, 6, 9)$,   $(1, 4, 8)$,   $(1, 4, 9, 16)$'
],step=18)
line(L,y,R,y,blue,.9)
label(709,'When the answer is exactly two',orange,'THEOREM 11.4')
rich(L,731,'For $H = (1, 3, 2^{[k−1]}, 1^{[s]})$ with $k ≥ 3$ and $s ≥ 0$, one has $μ(H) = 2$ if and only if $(k, s) ∈ Z$, where',13.85,mx=U)
box(L,742,U,27,melon)
rich(mid,760,'$Z = {(3, 1), (4, 2)} ∪ {(k, s) ∣ 3 ≤ s ≤ 2k − 7}$',15.3,orange,'center',U)
foot(blue,'Tables 2 to 4 · Equation (1.2) · Theorems 11.4 and 14.1',
     'OneShape · InRowB · InRowC · Reader.listed · Reader.two · MainResults.threshold')

# 4 · Two descriptions of the orbits, and the exact answer in every degree
start(4,'Exact formula    /    Terminal profiles','Full growth before the last degree',purple)
lines(121,[
    'Choose integers $n ≥ 1$, $d ≥ 2$ and $1 ≤ q ≤ N_d(n)$, where $N_i(n) = C(n + i − 1,i)$. Put $r = N_d(n) − q$.',
    'Degree $d$ has $q$ outputs and $r$ relations. All earlier degrees have their full dimensions.',
    'The case $r = 0$ is included. In degree two the list is simply $(1,n,q)$.'
],13.8,17.4)
box(L,175,U,95,ink)
cap(L+17,196,'THEOREM 3.8',sky,z=8.35)
rich(mid,219,'$H = (1, N_1(n), …, N_{d−1}(n), q)$',17.3,white,'center',U-20)
rich(mid,251,'$μ(H) = max(0, qr + 1 − n^2)$',24.3,mint,'center',U-20)
# For d=2, the coefficient string runs from N_1 through N_1.
for j,(prod,ans,col,bg) in enumerate([('qr < n^2','μ = 0',teal,foam),('qr = n^2','μ = 1',blue,ice),('qr > n^2','μ ≥ 2',orange,melon)]):
    x=L+j*(U+3)/3
    box(x,274,(U-6)/3,34,bg)
    rich(x+(U-6)/6,296,'$'+prod+'$    $⇔$    $'+ans+'$',14.3,col,'center')
label(341,'The eight cases of modality one',blue,'THEOREM 3.8  /  PROPOSITION 4.2')
rich(L,363,'Among these profiles the following are all the possibilities. The row letters refer to page 3.',13.6,mx=U)
reader=(ROOT/'companion/Reader.lean').read_text()
eight=ast.literal_eval(re.search(r'def eight .*?:=\s*(\[.*?\])',reader)[1])
assert len(set(eight))==len(eight)==8
rowrefs={(2,3,3):'G',(2,4,2):'F',(2,4,8):'G',(3,2,2):'B',
         (3,3,1):'G',(3,3,9):'G',(4,2,1):'D',(4,2,4):'D'}
assert set(eight)==set(rowrefs)
for i,degree in enumerate((2,3,4)):
    y=377+27*i
    if i!=1: box(L,y,U,27,faint)
    rich(L+12,y+18,'$d = '+str(degree)+'$',14.2,blue)
    for j,(d,n,q) in enumerate(v for v in eight if v[0]==degree):
        coeffs=tuple(math.comb(n+a-1,a) for a in range(d))+(q,)
        assert (math.comb(n+d-1,d)-q)*q==n*n
        x=L+84+j*143
        text(x,y+17.5,rowrefs[d,n,q],'SB',9,blue)
        rich(x+18,y+18,'$'+str(coeffs)+'$',13.9,body,mx=102)
        link(3,x-6,y,x+119,y+27)
line(L,458,R,458)
label(493,'Laws and presentations',purple,'THEOREM 2.3')
lines(515,[
    'For any positive list $H = (1,h_1,…,h_e)$ with $e ≥ 1$, let $T = ℂ[x_1,…,x_n]/(x_1,…,x_n)^{e+1}$ and let $M$',
    'be its maximal ideal. Let $Y_H$ consist of ideals $J ⊆ M^2$ for which $T/J$ has Hilbert function $H$.',
    'The $Aut(T)$-orbits in $Y_H$ correspond bijectively to the law orbits in $X_H$. For any union $S$ of',
    'law orbits and the corresponding union $S′$ of presentation orbits, including empty unions,'
],13.35,16.75)
rich(mid,594,'$dim S + nD = dim S′ + D^2$.',17.3,purple,'center',U)
rich(L,616,'The two actions have the same modality. Here $D = ℓ − 1$ and $dim ∅ = −∞$.',13.45,mx=U)
label(653,'Orbit dimensions at full growth',purple,'THEOREM 3.8')
lines(677,[
    'For the profile at the top of this page, put $P = min(qr,n^2 − 1)$. The largest presentation orbit',
    'has dimension $P$. The largest law orbit has dimension $D(D − n) + P$, and the smallest algebra',
    'automorphism group has dimension $nD − P$. If $qr ≥ n^2$, only the stratum of largest law orbits',
    'attains the modality. If $qr = n^2$, just finitely many classes have smaller orbits.'
],13.65,18)
foot(purple,'Theorems 2.3 and 3.8 · Proposition 4.2 · Appendix D',
     'Reader.presentations · Reader.shift · Reader.fullGrowth · Reader.terminalList')


# 5 · Read the initial counts and the periodic constants from the checked source.
start(5,'Enumeration    /    By length','Counting Hilbert functions',teal)
lines(120,[
    'At length $ℓ = 1 + h_1 + ⋯ + h_e$, count each admissible $H$ once, however many algebras realise it.',
    'Let $f_ℓ$ count modality zero, $g_ℓ$ modality one and $a_ℓ = f_ℓ + g_ℓ$ modality at most one.'
],13.7,17.3)
box(L,158,U,79,ink)
cap(L+16,180,'LIMITING SHARES AMONG FUNCTIONS OF MODALITY AT MOST ONE',white,z=8.1,track=.89)
rich(L+16,207,'$f_ℓ / a_ℓ  →  5/8$    finite type',15.8,mint)
rich(R-16,207,'$g_ℓ / a_ℓ  →  3/8$    modality one',15.8,'#C3D1FF','right')
for i in range(8):
    w=(U-32-7*3)/8
    box(L+16+i*(w+3),218,w,7,mint if i<5 else sky)
label(272,'The first thirty lengths',teal,'TABLE 5')
g=nums('CountOne.lean','firstG')
a=nums('CountAtMostOne.lean','firstA')
corr=nums('CountOne.lean','constants')
assert len(a)==len(g)==31 and len(corr)==12 and g[0]==a[0]==0
for j in range(2):
    y=285+j*69
    for i,(nm,arr,col) in enumerate([('ℓ',list(range(31)),muted),('g_ℓ',g,blue),('a_ℓ',a,ink)]):
        if i==0: box(L,y,U,20,faint)
        rich(L+16,y+14+20*i,'$'+nm+'$',13.6,col,'center')
        for k in range(15):
            x=L+38+(k+.5)*(U-38)/15
            text(x,y+14+i*20,str(arr[1+k+15*j]),'SB' if i==1 else 'S',10.05,col,'center')
    line(L,y+61,R,y+61)
rich(L,436,'At length $35$ there are $51$ finite-type functions and $31$ of modality one, for a total of $82$.',13.5,mx=U)
label(469,'Exact counts beyond the table',teal,'THEOREMS 15.1 AND 15.2')
lines(491,[
    'Write $[P]$ for $1$ if $P$ holds and $0$ otherwise. Let $B(ℓ)$ count ordered pairs $(n,e)$ with $n,e ≥ 2$ and',
    '$C(n + e,e) = ℓ$. Set $Q(ℓ) = [8ℓ + 9$ is a square$]$. The following starting lengths are sharp.'
],13.6,17.1)
for i,(ll,eq) in enumerate([
    (17,'$f_ℓ = ℓ + 5 + ⌊(ℓ − 3)/4⌋ + [2 ∣ ℓ$ and $6 ∤ ℓ] + B(ℓ) + Q(ℓ)$'),
    (31,'$a_ℓ = 2ℓ + 8 + [ℓ$ odd$] + [3 ∣ ℓ] + B(ℓ) + Q(ℓ)$'),
    (31,'$4g_ℓ = 3ℓ + c_{ℓ mod 12}$     and     $g_{ℓ+12} = g_ℓ + 9$')]):
    y=522+i*29
    ac,bg=(teal,foam) if i==0 else (ink,faint) if i==1 else (blue,ice)
    box(L,y,U,27,bg)
    rich(L+12,y+18,'$ℓ ≥ '+str(ll)+'$',13.9,ac)
    rich(L+82,y+18,eq,14.1,ac,mx=U-85)
rich(L,629,'$(c_0, …, c_{11}) = ('+', '.join(map(str,corr))+')$.   Its least eventual period is $12$.',13.65,mx=U)
label(666,'Growth and bounded errors',teal,'COROLLARY 15.3')
rich(mid,693,'$f_ℓ = 5ℓ/4 + O(log ℓ)$         $g_ℓ = 3ℓ/4 + O(1)$         $a_ℓ = 2ℓ + O(log ℓ)$',15.6,ink,'center',U)
lines(719,[
    'Each logarithmic error is bounded if and only if Singmaster’s conjecture holds, namely that the',
    'number of occurrences of $ℓ ≥ 2$ in Pascal’s triangle is uniformly bounded. For lengths up to $X$,',
    'only $O(√X)$ fail to satisfy $a_ℓ = 2ℓ + 8 + [ℓ$ odd$] + [3 ∣ ℓ]$.'
],13.25,16.7)
foot(teal,'Theorems 15.1 and 15.2 · Corollary 15.3 · Table 5',
     'Counts.count_one · Counts.f_formula_17 · Counts.count_at_most_one · Counts.counts')

c.save()
for err in errors: print('Width check',err)
if errors: sys.exit(1)
print('Wrote',dest)
