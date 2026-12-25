# 第十五章　群上同调的 Bar 分解与 Shapiro 引理

第十二章依靠循环群的一条特殊关系写出周期分解。然而对任意群，未必能找到那么短的公式。好在群的乘法本身就能生成一条统一的自由分解：用一串群元素记录一段数据，用删去一项记录它的边界。这个分解不一定节省计算量，却能看清低阶上同调中的方程，也能在线性层面把子群和大群的计算联系起来。

## 15.1 从删去一个坐标得到自由分解

设 $G$ 为群，$M$ 为左 $\mathbb Z[G]$-模。本章沿用第十二章定义 12.2：$H^n(G,M)=\operatorname{Ext}^n_{\mathbb Z[G]}(\mathbb Z,M)$，其中 $\mathbb Z$ 的作用平凡。为了计算它，只需为这个平凡模构造一条自由分解。

对 $n\ge0$，令 $P_n=\mathbb Z[G^{n+1}]$，即以 $(n+1)$ 元组 $(g_0,\ldots,g_n)$ 为基的自由阿贝尔群。$G$ 按左对角方式作用：$h(g_0,\ldots,g_n)=(hg_0,\ldots,hg_n)$。定义
$$
d_n(g_0,\ldots,g_n)=
\sum_{i=0}^n(-1)^i(g_0,\ldots,\widehat{g_i},\ldots,g_n)\qquad(n\ge1),
$$
帽子表示省去该项。增广 $\epsilon:P_0\to\mathbb Z$ 将每个 $(g_0)$ 送到 $1$。这就是齐次的 Bar 复形。

**定理 15.1（Bar 自由分解）。** 增广复形 $P_\bullet\to\mathbb Z$ 是平凡 $\mathbb Z[G]$-模 $\mathbb Z$ 的自由分解。

**证明**　删除坐标与左对角作用可交换，所以各 $d_n$ 是 $\mathbb Z[G]$-线性的；增广也相容，因为目标作用平凡。对 $n\ge2$，$d_{n-1}d_n$ 中删去原来第 $i,j$ 项（$i<j$）的同一个元组出现两次，分别带符号 $(-1)^{i+j-1}$ 和 $(-1)^{j+i}$，故相消。$n=1$ 时增广把所剩两个基元素都送到 $1$，两项相减为零。

每个元组都能唯一写成
$$
(g_0,\ldots,g_n)=g_0(1,g_0^{-1}g_1,\ldots,g_0^{-1}g_n).
$$
因此以首项为 $1$ 的元组各自生成一个自由轨道，并且轨道互不相交。故 $P_n$ 在 $\mathbb Z[G]$ 上自由。

为证正合，将群作用暂时忘掉，定义阿贝尔群映射
$$
s_n(g_0,\ldots,g_n)=(1,g_0,\ldots,g_n),\qquad s_{-1}(1)=(1).
$$
在 $d_{n+1}s_n$ 中，删去新添的第一项会给回原元组；余下各项是 $-s_{n-1}d_n$。故 $d_{n+1}s_n+s_{n-1}d_n=1$，其中 $n=0$ 时用增广代替 $d_0$。此外 $\epsilon s_{-1}=1$。所以增广复形作为阿贝尔群复形可缩，尤其正合。正合在这里仍能返回到 $\mathbb Z[G]$-模：各箭头已经线性，其核与像作为阿贝尔群相等，便是作为子模相等。不需要 $s_n$ 自己保持群作用。

这最后一点很关键。添加坐标 $1$ 当然通常不与左平移交换；如果误把这个收缩当成 $\mathbb Z[G]$-线性的，就会错误地推出所有群的正次上同调都为零。

## 15.2 低阶方程究竟是什么

将 $\operatorname{Hom}_{\mathbb Z[G]}(-,M)$ 应用到 Bar 分解。第 $n$ 次上链可写作齐次等变函数 $F:G^{n+1}\to M$，满足
$$
F(hg_0,\ldots,hg_n)=hF(g_0,\ldots,g_n).
$$
其余边界由对各坐标交替删除得到。也可用一个任意函数 $f:G^n\to M$ 记录同一上链，只需令
$$
f(g_1,\ldots,g_n)=F(1,g_1,g_1g_2,\ldots,g_1\cdots g_n).
$$
反向用 $F(x_0,\ldots,x_n)=x_0 f(x_0^{-1}x_1,x_1^{-1}x_2,\ldots,x_{n-1}^{-1}x_n)$。两式互逆，因为从相邻差恢复制定的元组，只需从首坐标依次乘回去。

**命题 15.2（非齐次余边界公式）。** 在这套函数坐标里，$C^n(G,M)$ 为所有 $G^n\to M$ 的函数，余边界为
$$
\begin{aligned}
(\delta f)(g_1,\ldots,g_{n+1})
={}&g_1 f(g_2,\ldots,g_{n+1})\\
&+\sum_{i=1}^n(-1)^i f(g_1,\ldots,g_ig_{i+1},\ldots,g_{n+1})\\
&+(-1)^{n+1}f(g_1,\ldots,g_n).
\end{aligned}
$$
当 $n=0$，函数空间即 $M$，公式是 $(\delta m)(g)=gm-m$。

**证明**　对齐次上链，余边界作用是先删一个坐标再取值，并交替相加。把这个公式应用到 $(1,g_1,g_1g_2,\ldots,g_1\cdots g_{n+1})$。若删去最前的 $1$，剩下的元组首项为 $g_1$，等变性给出外面的因子 $g_1$。若删去中间一个坐标，则相邻的两次跳跃合并为 $g_ig_{i+1}$。若删去末项，只剩前 $n$ 次跳跃。各项的符号仍是相应删除位置的符号，于是得到公式。这与对自由分解取 Hom 完全相同，故其上同调计算 $H^n(G,M)$。

**推论 15.3（零次和一次的解释）。** $H^0(G,M)=M^G$。$H^1(G,M)$ 是所有满足
$$
f(gh)=f(g)+g f(h)
$$
的函数 $G\to M$，模去形如 $f_m(g)=gm-m$ 的函数所得的商。这些满足条件的函数称为交叉同态。若 $G$ 的作用平凡，则 $H^1(G,M)=\operatorname{Hom}_{\mathrm{Grp}}(G,(M,+))$。

**证明**　在零次用命题 15.2，闭的条件是对所有 $g$ 有 $gm=m$，且没有负一次的余边界。在一次，闭的条件是 $g f(h)-f(gh)+f(g)=0$，而从零次来的余边界正是 $f_m$。平凡作用时，交叉条件成为群同态条件，且所有 $f_m$ 为零，得最后一句。

**例 15.4（非平凡作用改变一次上同调）**　令加法群 $\mathbb Z$ 作用在 $M=\mathbb Z$ 上，整数 $n$ 以 $(-1)^n$ 乘法作用。若 $a=f(1)$，交叉条件先给 $f(0)=0$ 和 $f(n+1)=f(n)+(-1)^n a$。沿这个递推向正负两个方向，$f(n)$ 在偶数处为零，在奇数处为 $a$。反过来，该函数满足交叉条件：若 $n$ 偶，右边为 $f(m)$；若 $n$ 奇，则右边为 $a-f(m)$，与 $n+m$ 的奇偶相符。因此一次闭上链由 $a\in\mathbb Z$ 参数化。主余边界在 $1$ 处取值 $-2m$，于是在这个作用下 $H^1(\mathbb Z,\mathbb Z)\cong\mathbb Z/2$。这与同一底群、同一系数群取平凡作用时的 $H^1\cong\mathbb Z$ 不同。

## 15.3 在什么系数下可以转到子群

取子群 $H\le G$，以及左 $\mathbb Z[H]$-模 $N$。将 $\mathbb Z[G]$ 看作左 $\mathbb Z[H]$-模和右 $\mathbb Z[G]$-模，定义**余诱导模**
$$
\operatorname{Coind}_H^G N=\operatorname{Hom}_{\mathbb Z[H]}(\mathbb Z[G],N)
$$
并以 $(g\cdot f)(x)=f(xg)$ 赋予左 $G$-作用。这里右乘 $g$ 与左乘 $H$ 相容，所以 $g\cdot f$ 仍是 $\mathbb Z[H]$-线性的。由定义 $g(g'f)$ 在 $x$ 处的值是 $f(xgg')$，这确是左作用。在群元素上看，余诱导模由满足 $f(hx)=h f(x)$ 的函数 $G\to N$ 构成；不要求有限支撑。

**引理 15.5（限制与余诱导的伴随计算）。** 对任意左 $\mathbb Z[G]$-模 $Q$，有自然同构
$$
\operatorname{Hom}_{\mathbb Z[G]}(Q,\operatorname{Coind}_H^G N)
\ \cong\
\operatorname{Hom}_{\mathbb Z[H]}(\operatorname{Res}_H^G Q,N),
$$
其中 $\operatorname{Res}_H^G Q$ 是只保留 $H$ 作用的模。

**证明**　将 $\Phi$ 送到 $q\mapsto\Phi(q)(1)$。对 $h\in H$，$\Phi(hq)(1)=(h\cdot\Phi(q))(1)=\Phi(q)(h)=h\Phi(q)(1)$，所以所得映射 $\mathbb Z[H]$-线性。反向给定 $a:\operatorname{Res}_H^G Q\to N$，令 $\Phi_a(q)(x)=a(xq)$。对 $x$ 的左 $H$-线性来自 $a$ 的线性；对 $q$ 的 $G$-相容性来自 $\Phi_a(gq)(x)=a(xgq)=\Phi_a(q)(xg)$。在 $1$ 处取值恢复制定的 $a$，而 $\Phi(xq)(1)=\Phi(q)(x)$ 保证反向复合也恢复原映射（先对 $x\in G$ 核对，再线性延拓）。自然性则由公式与两端预合成、后合成可交换直接得出。

**定理 15.6（Shapiro 引理）。** 对每个 $n\ge0$，有自然同构
$$
H^n(G,\operatorname{Coind}_H^G N)\cong H^n(H,N).
$$

**证明**　取定理 15.1 的自由 $\mathbb Z[G]$-分解 $P_\bullet\to\mathbb Z$。限制作用不改变底层阿贝尔群，也不改变核、像或正合性。取一组陪集 $Hx$ 的代表 $x$，则 $\mathbb Z[G]$ 作为左 $\mathbb Z[H]$-模是各 $\mathbb Z[H]x$ 的直和，故仍自由。因此 $\operatorname{Res}_H^G P_\bullet$ 是平凡 $\mathbb Z[H]$-模 $\mathbb Z$ 的自由分解。按引理 15.5 逐次应用，得到同构的两个上链复形
$$
\operatorname{Hom}_{\mathbb Z[G]}(P_\bullet,\operatorname{Coind}_H^G N)
\cong
\operatorname{Hom}_{\mathbb Z[H]}(\operatorname{Res}_H^G P_\bullet,N).
$$
微分来自对分解箭头的前合成，和前述自然同构交换。取上同调得到结论。证明没有要求 $H$ 指数有限；在无限指数时尤其要用没有有限支撑要求的余诱导。

## 15.4 有限群与平均

**定理 15.7（群阶可除时的消失）。** 设 $G$ 为有限群，$|G|=q$。若整数乘 $q$ 在 $M$ 上是同构，则 $H^n(G,M)=0$ 对每个 $n>0$ 成立。

**证明**　整数乘 $q$ 与群作用交换，故其逆也交换。记它为 $q^{-1}$。在齐次等变上链坐标上，对 $n\ge1$ 定义
$$
(sF)(g_0,\ldots,g_{n-1})=q^{-1}\sum_{h\in G}F(h,g_0,\ldots,g_{n-1}).
$$
这个函数等变：同时将 $g_i$ 左乘 $k$，再把求和指标改写为 $h=kh'$，用 $F$ 的等变性抽出 $k$，就得到 $k(sF)(g_0,\ldots,g_{n-1})$。计算 $s\delta F$ 时，对 $(h,g_0,\ldots,g_n)$ 的第一项删除 $h$，得到与 $h$ 无关的 $F(g_0,\ldots,g_n)$，平均后就是它本身。其余删除位置比对应的 $\delta sF$ 项多一位，符号相反，故
$$
s\delta F+\delta sF=F\qquad(n>0).
$$
若 $F$ 闭，便得到 $F=\delta sF$，所以每个正次闭上链都是余边界。

在零次，群平均给出从 $M$ 到固定子模 $M^G$ 的投影；正次的消失来自在整个上链复形里使用相容的平均。若群阶不能除，不能删去此前提：第十二章已给出特征整除群阶时的非零循环群上同调，而且下面会直接看到不变量函子不再保持满射。

对照资料：[Romyar Sharifi：Group cohomology](https://math.ucla.edu/~sharifi/notes/groupcoh-ch01.html)，[Kenneth S. Brown：Cohomology of Groups](https://link.springer.com/book/10.1007/978-1-4684-9327-6)。

## 15.5 为什么可以省去含单位元的参数

用 Bar 上链求一个二阶类时，遇到 $f(1,g)$、$f(g,1)$ 的取值。下一章从保持单位元的截面构造因子集，这两种取值都为零。能否只用这一类上链，连高次数也一起计算？

令 $R=\mathbb Z[G]$，沿用左 $R$-模 $P_n=\mathbb Z[G^{n+1}]$。除了删去一个坐标的面映射，还可用重复第 $i$ 个坐标的映射 $P_n\to P_{n+1}$ 作为退化。更一般地，记 $\Delta$ 为有限非空有序集 $[n]=\{0,\ldots,n\}$ 及保序映射组成的范畴。对 $\alpha:[m]\to[n]$，令 $P(\alpha):P_n\to P_m$ 抽取序列 $(g_{\alpha(0)},\ldots,g_{\alpha(m)})$，并线性延拓。抽取与左平移交换，所以得到 $R$-线性映射。抽取保持恒等并反转复合，故这定义了单纯 $R$-模 $P:\Delta^{\mathrm{op}}\to R\text{-}\mathrm{Mod}$。它的交错面链复形就是已经构造的 $P_\bullet$。

设 $D_n\subset P_n$ 由含相邻相等坐标的元组生成。这些元组正好由退化得到，且 $D_0=0$。若某元组满足 $g_i=g_{i+1}$，删去这两项中的任一项得到同一个结果，符号相反；其余删除项仍含相邻重复。因此 $d_n(D_n)\subset D_{n-1}$。令 $\overline P_n=P_n/D_n$，取诱导的链微分及原来的零次增广。这是单纯 $R$-模的正规化链复形的商模型。

**命题 15.8（正规化 Bar 分解）。** 对任意群 $G$，$\overline P_\bullet\to\mathbb Z$ 仍是平凡左 $R$-模的自由分解，且商映射 $P_\bullet\to\overline P_\bullet$ 是 $R$-线性的链同伦等价。

**证明。** 作为阿贝尔群，商由相邻坐标各异的元组自由生成。这些元组仍按 $G$ 的左对角作用分轨道，每条轨道恰有一个以 $1$ 开头的代表，且稳定子平凡。因此以这些代表为基得到自由 $R$-模，零次也包括代表 $(1)$。

第 15.1 节在首位插入 $1$ 的收缩把已有相邻重复的元组仍送到含相邻重复的元组。所以它给商的增广复形一个阿贝尔群上的收缩，原来的 $ds+sd=1$ 和 $\epsilon s_{-1}=1$ 均在商中成立。由此得到正合性。商映射是两条自由分解之间提升 $\mathbb Z$ 上恒等的链映射。由[比较定理 4.4](04_projective_and_injective_resolutions.md)，可在反方向取 $R$-线性提升，两个复合分别链同伦于相应的恒等。这证明链同伦等价。证毕。

沿商映射预复合，将 $\operatorname{Hom}_R(\overline P_\bullet,M)$ 嵌入 $C^\bullet(G,M)$。它的像在齐次坐标下是消去所有相邻重复元组的上链，换到命题 15.2 的非齐次坐标，就是只要任一参数为 $1$ 便取零的函数。在零次没有参数，仍取整个 $M$。这些函数在原余边界下构成子复形，且包含诱导同调同构，因为对链同伦等价取 Hom 仍得上链同伦等价。这给出了下一章中规范化因子集在整个群上同调复形中的位置。

**例 15.9（二阶群的正规化上链）。** 设 $G=C_2=\{1,t\}$，$A$ 是带平凡作用的阿贝尔群。每个正次的正规化函数只在全为 $t$ 的参数上允许非零，因此每次上链群都可写成 $A$。在全为 $t$ 的参数上计算命题 15.2 的公式，中间项因 $t^2=1$ 而消失，只留下首尾两项。在次数 $n$，微分是乘 $1+(-1)^{n+1}$，$n=0$ 也成立，因为平凡作用使零次微分为零。所以 $H^0(C_2,A)=A$，正奇次同调为 $A[2]=\{a:2a=0\}$，正偶次同调为 $A/2A$。例如 $A=\mathbb Z/2$ 时各次均为 $\mathbb Z/2$；第 15.4 节群阶在系数上可逆的假设在这里失效。

上面用显式收缩完成了 bar 分解的比较。一般的 Dold–Kan 定理将正规化组织为一个范畴等价，源为任意阿贝尔范畴 $\mathcal A$ 的单纯对象范畴，目标为 $\mathcal A$ 中的非负链复形范畴。一般结论的陈述及证明见 [Stacks Project, Theorem 14.24.3](https://stacks.math.columbia.edu/tag/019G)。阿贝尔群情形可以从退化分解读到按满射重建单纯对象的公式。[退化分解](https://github.com/glenzli/math-library/blob/3d168f1f9c5c91646fef8acdae71728fced63090/books/category-theory/57_normalized_simplicial_chains_and_degeneracies.md) · [按满射重建单纯对象](https://github.com/glenzli/math-library/blob/3d168f1f9c5c91646fef8acdae71728fced63090/books/category-theory/58_dold_kan_by_surjection_summands.md)

## 练习

[查看本章题解](SOLUTIONS.md#第十五章)

<div data-mb-exercise="ha-bar-first-degrees">

**练习 15.1**　将 $(1,g)$ 与 $(1,g,gh)$ 分别记为 $[g]$ 与 $[g|h]$，用齐次删除公式写出它们的链边界，并直接检查 $d_1d_2=0$。再取 $G=S_3$、$M=\mathbb Z/6$ 且作用平凡，计算 $H^1(G,M)$。

</div>

<div data-mb-exercise="ha-bar-commuting-generators">

**练习 15.2**　设 $G=\mathbb Z^2$，其标准生成元在阿贝尔群 $M$ 上分别作用为交换的自同构 $T,U$。证明交叉同态由它在两生成元上的值 $(a,b)$ 唯一决定，并且恰可取满足 $(T-1)b=(U-1)a$ 的那些对。写出相应的 $H^1(G,M)$。可以在半直积 $M\rtimes\mathbb Z^2$ 中构造交叉同态。

</div>

<div data-mb-exercise="ha-shapiro-trivial-subgroup">

**练习 15.3**　取 $H=\{1\}$、$N$ 为任意阿贝尔群。写出 $\operatorname{Coind}_{\{1\}}^G N$ 的函数空间与 $G$-作用。求其零次与正次群上同调，并直接用函数解释零次结论。不要假设 $G$ 有限。

</div>

<div data-mb-exercise="ha-shapiro-permutation-module">

**练习 15.4**　设 $G=S_3$，$H$ 为由一个对换生成的二阶子群，$H$ 在 $\mathbb Z$ 上作用平凡。令 $M$ 为从陪集集合 $H\backslash G$ 到 $\mathbb Z$ 的函数模，$G$ 作用为 $(g f)(Hx)=f(Hxg)$。说明它是余诱导模，并计算 $H^0(G,M),H^1(G,M),H^2(G,M)$。最后两项可用第十二章的周期分解。

</div>

<div data-mb-exercise="ha-averaging-failure">

**练习 15.5**　设 $G$ 有限，且底环 $k$ 中群阶可逆。用平均说明任一满的 $k[G]$-模同态 $M\to N$ 在固定子模上仍满。再令 $k=\mathbb F_p$、$G=C_p$，对增广 $k[G]\to k$ 说明结论为什么失败，并写出其固定子模上的映射。

</div>

<div data-mb-exercise="ha-bar-normalized-sign">

**练习 15.6**　设 $C_2=\{1,t\}$，$t$ 在 $A=\mathbb Z$ 上作用为取负。用正规化上链写出每条余边界，并计算所有 $H^n(C_2,A)$，包括 $n=0$。

</div>

<div data-mb-exercise="ha-bar-normalized-carry">

**练习 15.7**　设 $G=C_3=\langle t\rangle$，系数取平凡模 $\mathbb Z$。正规化一次上链由 $f(t)=a,f(t^2)=b$ 决定。按 $(t,t),(t,t^2),(t^2,t),(t^2,t^2)$ 的次序求 $\delta f$ 的坐标。再证明进位函数 $c(t^i,t^j)=\lfloor(i+j)/3\rfloor$（$0\le i,j<3$）为二阶闭上链，并由这些坐标判定它的上同调类的阶。

</div>
