# 第十三章　局部化与换底

局部化通过使指定的一类元素可逆构造新的环及模。与整环的分式域不同，一般交换环有零因子，故分式的等价关系必须考虑分母集合对元素的零化作用。本章给出局部化的构造、泛性质与正合性，并研究换底及素谱上的局部性质。

## 13.1 允许一批分母

以下 $R$ 为交换含幺环，$S\subseteq R$ 为含 $1$ 且对乘法封闭的集合，$M$ 为 $R$-模。允许 $0\in S$，以包含零环情形。对 $(m,s),(n,t)\in M\times S$，定义 $(m,s)\sim(n,t)$ 当且仅当存在 $u\in S$ 使 $u(tm-sn)=0$。自反性取 $u=1$，对称性由差的取负得到。若 $u(tm-sn)=0$、$v(rn-tw)=0$，其中 $u,v,r,s,t\in S$，则将第一等式乘以 $vr$、第二等式乘以 $us$ 后相加，得到 $uvt(rm-sw)=0$；因 $uvt\in S$，传递性成立。将 $(m,s)$ 的等价类记为 $m/s$，全体等价类构成局部化 $S^{-1}M$。零元的类为 $0/1$，于是 $m/s=0$ 当且仅当存在 $u\in S$ 使 $um=0$。若 $0\in S$，所有等价类均为此零类。

加法定义为 $(m/s)+(n/t)=(tm+sn)/(st)$。若 $m/s=m'/s'$、$n/t=n'/t'$，对两种加法结果作交叉乘积，其差为
$$
tt'(s'm-sm')+ss'(t'n-tn').
$$
由两原等价关系分别选取 $u,v\in S$ 零化上式括号内的差，则 $uv\in S$ 零化整个差，故加法良定义。加法单位元为 $0/1$，加法逆元为 $-m/s$。取 $M=R$，定义乘法 $(a/s)(b/t)=ab/(st)$，若 $a/s=a'/s'$、$b/t=b'/t'$，交叉相乘的差为 $t'b(s'a-sa')+sa'(t'b-tb')$，由相同的乘积分母集合元素将该差零化，故乘法良定义，单位元为 $1/1$。同理定义标量乘法 $(a/s)(m/t)=am/(st)$，两个乘积的交叉差分解为 $t'm(s'a-sa')+sa'(t'm-tm')$，故与代表元无关。令有限多个分式通分至同一分母，或者将等式两端按同一分母表示，再用原环及模的运算律，即得环和模的各项公理。自然映射 $R\to S^{-1}R$、$M\to S^{-1}M$ 分别为 $a\mapsto a/1$、$m\mapsto m/1$。原分母 $s/1$ 在局部化环中为单位，逆为 $1/s$，但自然映射一般不必单射。

## 13.2 局部化的泛性质与正合性

设 $f:R\to T$ 为交换含幺环同态，使各 $s\in S$ 的像 $f(s)$ 均为单位。则存在唯一环同态 $\bar f:S^{-1}R\to T$ 延拓 $f$，其公式为 $\bar f(a/s)=f(a)f(s)^{-1}$。若 $u(ta-sb)=0$，则应用 $f$ 并消去可逆的 $f(u),f(s),f(t)$，得两代表元的像相同。按定义验证其保持加法、乘法及单位元；由于 $a/s=(a/1)(s/1)^{-1}$，该延拓唯一。对 $T$-模 $N$，沿 $f$ 限制标量。给定 $R$-线性映射 $g:M\to N$，定义 $\bar g(m/s)=f(s)^{-1}g(m)$。应用 $g$ 至原等价关系并消去可逆标量可证良定义，按分式运算检查其为 $S^{-1}R$-同态（$N$ 经 $\bar f$ 作用），且延拓 $g$。反之任何此类延拓必须满足上述公式，故唯一。此泛性质也适用于零环（采用含幺同态约定）。

给定在中间项正合的模列 $A\xrightarrow{g}M\xrightarrow{h}N$，局部化同态定义为 $a/s\mapsto g(a)/s$、$m/s\mapsto h(m)/s$，由线性及分式等价关系可证良定义。若 $h(m)/s=0$，则存在 $u\in S$ 使 $h(um)=0$，故存在 $a\in A$ 使 $g(a)=um$。由 $m/s=um/(us)=g(a)/(us)$，可知该元素属于局部化后 $g$ 的像。反向包含由 $hg=0$ 直接得到。若某同态满射，选择分子的原像即可证明局部化后满射；若同态单射，将其作为 $0\to M\to N$ 的正合列应用上述结论，得局部化后核为零。因而局部化保持正合列，特别保持任意模的短正合列。

平衡映射 $(a/s,m)\mapsto am/s$ 给出 $S^{-1}R\otimes_R M\cong S^{-1}M$。反向映射为 $m/s\mapsto(1/s)\otimes m$；若 $u(tm-sn)=0$，两像之差等于 $(1/st)\otimes(tm-sn)=(1/(ust))\otimes u(tm-sn)=0$，所以良定义。两映射在分式及纯张量上互逆。结合正合性，$S^{-1}R$ 是平坦的 $R$-模。

## 13.3 换底与素谱

设 $\phi:R\to T$ 为交换含幺环同态，$M$ 为 $R$-模，则 $T\otimes_R M$ 通过 $t'(t\otimes m)=(t't)\otimes m$ 成为 $T$-模，称扩张标量。给定 $T$-模 $N$，限制标量经 $\phi$ 定义 $r n=\phi(r)n$。任一 $T$-线性映射 $v:T\otimes_R M\to N$ 给出 $R$-线性映射 $u(m)=v(1\otimes m)$，因为 $v(1\otimes rm)=v(\phi(r)\otimes m)=\phi(r)v(1\otimes m)$。反之给定 $u$，平衡映射 $(t,m)\mapsto tu(m)$ 诱导 $T$-线性映射 $v$。两构造互逆并关于 $M,N$ 自然，故扩张标量是限制标量的左伴随函子。再给定交换含幺环同态 $\psi:T\to U$，有自然 $U$-模同构 $U\otimes_T(T\otimes_R M)\cong U\otimes_R M$，由 $u\otimes(t\otimes m)\mapsto u\psi(t)\otimes m$ 与 $u\otimes m\mapsto u\otimes(1\otimes m)$ 定义；两映射均与相应平衡关系相容，且在纯张量上互逆。

记 $\operatorname{Spec}R$ 为全体素理想的集合（素理想按定义为真理想）。对任意理想 $I$，定义 $V(I)=\{\mathfrak p\in\operatorname{Spec}R:I\subseteq\mathfrak p\}$。这些集合构成 Zariski 拓扑的闭集：$V(R)=\varnothing$、$V((0))=\operatorname{Spec}R$，任意交 $\bigcap_\alpha V(I_\alpha)=V(\sum_\alpha I_\alpha)$。又有 $V(I)\cup V(J)=V(IJ)$，因为若 $I$ 或 $J$ 包含于素理想，则积理想也包含于它；反之若 $IJ\subseteq\mathfrak p$ 且存在 $a\in I\setminus\mathfrak p$，则任一 $b\in J$ 满足 $ab\in\mathfrak p$，素性给出 $b\in\mathfrak p$，故 $J\subseteq\mathfrak p$。记基本开集 $D(a)=\{\mathfrak p:a\notin\mathfrak p\}$，由素性有 $D(a)\cap D(b)=D(ab)$，且 $\operatorname{Spec}R\setminus V(I)=\bigcup_{a\in I}D(a)$。因此 $\{D(a):a\in R\}$ 是该拓扑的开集基。

局部化环的素理想与原环中不交 $S$ 的素理想逐一对应。令 $q:R\to S^{-1}R$ 为自然映射。对素理想 $\mathfrak q$，其原像 $q^{-1}(\mathfrak q)$ 是原环的素理想（由含幺同态及素性），并不含各 $s\in S$，因 $s/1$ 为单位。反之若 $\mathfrak p\cap S=\varnothing$，定义 $S^{-1}\mathfrak p=\{a/s:a\in\mathfrak p,s\in S\}$。若 $a/s=b/t$ 且 $a\in\mathfrak p$，则存在 $u\in S$ 使 $u(sb-ta)=0$，故 $us b=ut a\in\mathfrak p$，而 $us\notin\mathfrak p$，由素性得 $b\in\mathfrak p$；于是分子条件不依赖代表元。分式加法、取负和吸收性直接说明其为理想；因 $1\notin\mathfrak p$，它为真理想。若 $(a/s)(b/t)$ 属于该理想，则 $ab\in\mathfrak p$，故 $a$ 或 $b$ 属于 $\mathfrak p$，理想为素。其在 $R$ 的原像恰为 $\mathfrak p$；而任意 $\mathfrak q$ 中的 $a/s$ 属于 $\mathfrak q$ 当且仅当 $a/1$ 属于它（因 $s/1$ 可逆），故两对应互逆。若取 $S=R\setminus\mathfrak p$，写 $R_{\mathfrak p}$；分子在 $S$ 的任一分式都是单位（可取倒数），分子在 $\mathfrak p$ 的分式构成真理想 $\mathfrak p R_{\mathfrak p}$，包含全部非单位元且不含单位。故该理想是唯一极大理想，$R_{\mathfrak p}$ 为局部环。

素理想的对应也与拓扑相容。环同态 $\phi:R\to T$ 诱导 $\operatorname{Spec}T\to\operatorname{Spec}R$，$\mathfrak q\mapsto\phi^{-1}(\mathfrak q)$，基本开集 $D(a)$ 的原像是 $D(\phi(a))$，故此映射连续。对 $R\to R_f$，其中 $R_f$ 表示使 $f$ 可逆的局部化，其像为 $D(f)$，而基本开集 $D(a/f^n)$ 对应于 $D(a)\cap D(f)$，因为分母不属于任何素理想。因此 $\operatorname{Spec}R_f$ 与子空间 $D(f)$ 同胚。

## 13.4 用局部化检验正合

模的零性可由所有极大理想处的局部化检验：对任意 $R$-模 $M$，$M=0$ 当且仅当每个极大理想 $\mathfrak m$ 处都有 $M_{\mathfrak m}=0$。只需证明充分性。若 $x\in M$ 非零，则其零化理想 $I=\{a\in R:ax=0\}$ 为真理想，因为 $1x=x\ne0$。由第5章的极大理想存在性，选取包含 $I$ 的极大理想 $\mathfrak m$。分母集合 $R\setminus\mathfrak m$ 不交 $I$，故没有分母零化 $x$，因而 $x/1\ne0$ 于 $M_{\mathfrak m}$，矛盾。必要性由零模的局部化定义即得。若 $R$ 为零环，含幺模仅为零模，虽无极大理想，等价关系仍成立。

给定模同态 $f:A\to B$，由局部化的正合性，$\ker(f_{\mathfrak m})\cong(\ker f)_{\mathfrak m}$ 且 $\operatorname{coker}(f_{\mathfrak m})\cong(\operatorname{coker}f)_{\mathfrak m}$。应用零模判据得到 $f$ 单射（分别满射、同构）当且仅当每个极大理想处的 $f_{\mathfrak m}$ 单射（分别满射、同构）。更一般地，对满足 $ba=0$ 的复形 $A\xrightarrow{a}B\xrightarrow{b}C$，在 $B$ 处的同调为 $\ker b/\operatorname{im}a$。局部化保持核、像及商，因此局部化该同调就得到局部复形在 $B_{\mathfrak m}$ 处的同调。由零模判据，原复形在 $B$ 处正合当且仅当各极大理想处的局部复形在 $B_{\mathfrak m}$ 处正合。这是仿射概形上模的准凝聚层可由各茎检验正合性的代数基础。

以域 $k$ 上的交换环 $R=k[x,y]/(xy)$ 为例，将坐标类仍记为 $x,y$。由于 $R/(x)\cong k[y]$ 且 $y$ 在该商中非零，故原环的 $y$ 非零。但在 $R_x$ 中 $x$ 可逆，而 $xy=0$，所以 $y/1=0$。原点对应极大理想 $\mathfrak m=(x,y)$（其商为 $k$）。若 $s\notin\mathfrak m$，则其在 $k[y]$ 中的像具有非零常数项。该多项式与非零元 $y$ 的乘积在整环 $k[y]$ 中非零，故 $sy\ne0$ 于 $R$。因此 $y/1$ 在 $R_{\mathfrak m}$ 中非零。该例说明局部化在一部分基本开集上可使非零元素消失，而同一元素在另一点的局部环中仍非零。

## 习题

[查看本章题解](SOLUTIONS.md#第十三章)

<div data-mb-exercise="localization-zero-examples">

**练习 13.1.** 计算 $\mathbb Q\otimes_{\mathbb Z}(\mathbb Z/n)$（$n\ge1$），并比较将 $\mathbb Z/6$ 局部化于 $S=\{1,2,4,\ldots\}$ 的结果。

</div>

<div data-mb-exercise="localization-local-int">

**练习 13.2.** 对素数 $p$，描述 $\mathbb Z_{(p)}$ 的元素、单位与唯一极大理想。

</div>

<div data-mb-exercise="localization-scalar-to-field">

**练习 13.3.** 设 $R=k[t]$，通过 $t\mapsto0$ 将标量扩张到 $k$。计算 $k\otimes_R R/(t^2)$ 与 $k\otimes_R R/(t-1)$。

</div>
