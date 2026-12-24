# 第八十七章　完全图停车理想的链自由分辨与 Stirling 数

上一章将停车函数实现为一个单项式商环的基。接下来可以问：定义这个商环的关系之间如何产生更高阶关系？自由分辨提供了将这些层次记录下来的方法。一般单项式理想的生成元之间具有许多冗余关系，但完全图的停车理想有一种很规整的形式：每个非空顶点子集对应一个生成元，而子集包含链恰好索引最小自由分辨的基。这个构造会把总 Betti 数化成第二类 Stirling 数。

## 87.1 完全图停车理想的生成元

设根以外有 $n\ge1$ 个顶点，编号 $[n]=\{1,\ldots,n\}$，图为 $K_{n+1}$，底域为任意域 $\mathbb k$。令 $R=\mathbb k[x_1,\ldots,x_n]$，并使用指数多次数。对非空 $S\subseteq[n]$，每个 $i\in S$ 的跨割边数为 $n+1-|S|$，所以停车理想为
$$
 I_n=(m_S:\varnothing\ne S\subseteq[n]),
 \qquad m_S=\prod_{i\in S}x_i^{n+1-|S|}.
 \tag{87.1}
$$
每个指数均正，因此 $m_S$ 的变量支持恰好为 $S$。若两个不同生成元之间有整除关系 $m_S\mid m_T$，必须有 $S\subsetneq T$，然而在 $S$ 的每个变量上，$m_S$ 的指数 $n+1-|S|$ 大于 $m_T$ 的指数 $n+1-|T|$，与整除矛盾。因此这 $2^n-1$ 个生成元是一个最小单项式生成集。

对于一条长度 $k$ 的严格非空子集链
$$
 \mathcal C=(\varnothing\ne S_1\subsetneq S_2\subsetneq\cdots
                       \subsetneq S_k\subseteq[n]),
$$
定义链标签 $M_{\mathcal C}=\operatorname{lcm}(m_{S_1},\ldots,m_{S_k})$，并约定空链标签为一。若 $S_0=\varnothing$，变量在链中第一次出现的位置决定其指数：因为指数 $n+1-|S_j|$ 随链的位置严格减小，
$$
 M_{\mathcal C}=\prod_{j=1}^k\prod_{i\in S_j\setminus S_{j-1}}
                  x_i^{n+1-|S_j|}.
 \tag{87.2}
$$
这个表达式稍后用于检查边界映射的每个系数是否为正次数单项式。

## 87.2 链自由复形及其边界

设 $F_0=R e_{\varnothing}$，空链的基元多次数为零。对于 $1\le k\le n$，定义自由分次 $R$ 模
$$
 F_k=\bigoplus_{\mathcal C:\,\text{长度 }k}R e_{\mathcal C},
$$
规定 $e_{\mathcal C}$ 的多次数为 $M_{\mathcal C}$ 的指数向量。若 $k>n$，令 $F_k=0$。对基元定义
$$
 d_k(e_{\mathcal C})=\sum_{j=1}^k(-1)^{j-1}
       \frac{M_{\mathcal C}}{M_{\mathcal C\setminus S_j}}
       e_{\mathcal C\setminus S_j}.
 \tag{87.3}
$$
删除任一子集后仍为链；其标签由较少单项式取最小公倍数，必整除原标签。因此系数为 $R$ 中单项式，边界按多次数保持次数。空链约定保证 $d_1(e_S)=m_S e_{\varnothing}$。再取增广映射 $F_0\to R/I_n$，将 $e_{\varnothing}$ 映为 $1$。

为了验证 $d_{k-1}d_k=0$，固定一条链并考察删除其中两个位置 $i<j$。两种删除顺序得到相同的最终子链，并且单项式系数都因中间标签消去而等于
$$
 \frac{M_{\mathcal C}}{M_{\mathcal C\setminus\{S_i,S_j\}}}.
$$
先删 $i$ 再删原第 $j$ 个位置（现在为第 $j-1$）的符号为 $(-1)^{i+j-3}$，先删 $j$ 再删 $i$ 的符号为 $(-1)^{i+j-2}$，彼此相反，故所有项逐对抵消。即使域的特征为二，两个同项相加也为零。$d_1$ 的像由 $m_S$ 张成，恰是增广映射的核。因此这是一个增广链复形，下面要证明其在更高次数也正合。

## 87.3 每个多次数上的链复形都是一个锥

固定指数向量 $a\in\mathbb Z_{\ge0}^n$。多次数为 $a$ 的 $F_k$ 部分由形如
$$
 \frac{x^a}{M_{\mathcal C}}e_{\mathcal C}
$$
的基元组成，其中要求 $M_{\mathcal C}\mid x^a$。这一条件恰等价于链上的每个 $m_{S_j}\mid x^a$。定义有限偏序集
$$
 P_a=\{\varnothing\ne S\subseteq[n]:m_S\mid x^a\},
$$
按包含关系排序。将上述基元简记为 $[\mathcal C]$，则 (87.3) 在固定多次数上恰变成普通的有符号删点边界
$$
 \partial[S_1,\ldots,S_k]
 =\sum_{j=1}^k(-1)^{j-1}[S_1,\ldots,\widehat S_j,\ldots,S_k],
 \tag{87.4}
$$
其中 $k=1$ 的删除结果为空链，且 $\partial[\varnothing]=0$。多项式比值恰好将基元送为对应的子链基元，不再产生其他标量系数。

若 $P_a$ 为空，则 $x^a$ 不被任何生成元整除，$R/I_n$ 的多次数 $a$ 部分是一维，由 $\overline{x^a}$ 张成。此时只有 $F_0$ 有非零多次数 $a$ 部分，增广映射在该部分为同构，正合性成立。

若 $P_a$ 非空，它具有一个最大元。确实若 $S,T\in P_a$，则对任意 $i\in S\cup T$，它属于 $S$ 或 $T$（也可能同时属于两者）。假如属于 $S$，有
$$
 a_i\ge n+1-|S|\ge n+1-|S\cup T|;
$$
属于 $T$ 则有同样不等式。因此 $m_{S\cup T}\mid x^a$，即 $S\cup T\in P_a$。有限次取并得到最大元 $U_a=\bigcup_{S\in P_a}S\in P_a$。

在 $P_a$ 非空的情况下，定义从链长度 $k$ 到 $k+1$ 的线性映射
$$
 h_k[S_1,\ldots,S_k]=
 \begin{cases}
 (-1)^k[S_1,\ldots,S_k,U_a],&U_a\text{ 不在链中},\\
 0,&U_a\text{ 已在链中}.
 \end{cases}
$$
对空链定义 $h_0[\varnothing]=[U_a]$。由于 $U_a$ 最大，附加它确实产生严格链（若链未含它）。逐项检查等式
$$
 \partial h+h\partial=\operatorname{id}.
 \tag{87.5}
$$
若原链长度为 $k$ 且不含 $U_a$，则 $\partial h$ 的最后一项是原链，其他项是在某个原位置删点并附加 $U_a$，符号为 $(-1)^{k+j-1}$。$h\partial$ 的相应项符号为 $(-1)^{j-1}(-1)^{k-1}=(-1)^{k+j-2}$，恰相消。空链情况下 $\partial h_0[\varnothing]=[\varnothing]$，也成立。若原链含 $U_a$，它只能位于最后，故 $h$ 作用为零；在 $h\partial$ 中，只有删除最后一个子集的项仍可附加 $U_a$，其边界符号 $(-1)^{k-1}$ 与附加符号 $(-1)^{k-1}$ 的乘积为一，恰产生原链。这样就验证了全部情形。

等式 (87.5) 是显式的链收缩同伦：若某元素 $z$ 是循环，即 $\partial z=0$，则 $z=\partial(hz)$，所以 $z$ 为边界。该多次数下的增广目标 $(R/I_n)_a$ 为零（因为有生成元整除 $x^a$），因此固定多次数上的复形正合。整个复形是这些多次数部分的直和，且边界保持多次数，逐次数正合蕴含整体正合（元素的多次数分量只有有限多个）。故
$$
 0\longrightarrow F_n\longrightarrow\cdots\longrightarrow F_1
 \longrightarrow F_0\longrightarrow R/I_n\longrightarrow0
 \tag{87.6}
$$
是自由分辨。这个论证不需要先引用一般的单项式理想胞腔分辨定理。

## 87.4 为什么完全图的分辨恰好最小

设 $\mathfrak m=(x_1,\ldots,x_n)\subseteq R$。一个标准分次自由分辨是最小的，当其每个正次边界矩阵的所有条目都属于 $\mathfrak m$；这等价于张量 $R/\mathfrak m=\mathbb k$ 后所有边界映射都为零。这里的 Betti 数由自由分辨计算的 $\operatorname{Tor}_k^R(R/I_n,\mathbb k)$ 的维数定义。若分辨满足上述条件，张量后 $k$ 阶同调就是 $F_k\otimes_R\mathbb k$，因而其秩等于第 $k$ 个 Betti 数，无需从一个更大的分辨中消去单位系数。

对给定链 $\mathcal C$ 和其中 $S_j$，选一个 $i\in S_j\setminus S_{j-1}$，这一差集非空。由 (87.2)，原标签中 $x_i$ 的指数为 $n+1-|S_j|$。删除 $S_j$ 后，若 $j<k$，变量 $i$ 首次出现于 $S_{j+1}$，相应指数减小为 $n+1-|S_{j+1}|$；若 $j=k$，该变量从链标签中完全消失，指数变成零。因此删除任一子集均使至少一个变量指数严格下降，系数 $M_{\mathcal C}/M_{\mathcal C\setminus S_j}$ 具有正次数。所有 (87.3) 的条目都属于 $\mathfrak m$，所以自由分辨最小。

值得区分的是，最大元导致的正合性和最小性是两件不同的事。一般图中，若仍给每个非空集合配上跨割单项式，$m_S$ 的部分变量指数可能为零；满足整除条件的集合仍对并封闭（因为固定点到更大集合外部的边数只会减小），因此相同多次数锥论证依然给出自由分辨。但删除一个集合可能不改变链标签，边界就会出现单位系数，分辨未必最小。完全图中严格下降的指数保证了不发生这种冗余。

## 87.5 由有序分块计算 Betti 数

记 $\left\{\begin{smallmatrix}s\\k\end{smallmatrix}\right\}$ 为第二类 Stirling 数，即将 $s$ 个带标签元素划分成 $k$ 个非空无序块的方法数。对于长度为 $k$ 的子集链，先选末集合 $S_k$，设其大小为 $s$；再把 $S_k$ 分成按顺序排列的 $k$ 个非空块 $S_j\setminus S_{j-1}$。反过来给定这些块的有序分拆，取逐步并集即唯一恢复链。因此 $F_k$ 的秩为
$$
 \beta_k=\sum_{s=k}^n\binom ns k!
             \left\{\begin{matrix}s\\k\end{matrix}\right\}.
$$
为了简化，给 $[n]$ 添一个新标签 $*$。按包含 $*$ 的块的补集 $S$ 枚举 $[n]\cup\{*\}$ 的 $k+1$ 块无序分拆：若 $|S|=s$，则非 $*$ 块组成 $S$ 的 $k$ 块分拆。因而
$$
 \sum_{s=k}^n\binom ns\left\{\begin{matrix}s\\k\end{matrix}\right\}
 =\left\{\begin{matrix}n+1\\k+1\end{matrix}\right\}.
$$
得到全部总 Betti 数
$$
 \boxed{\beta_k(R/I_n)=k!\left\{\begin{matrix}n+1\\k+1\end{matrix}\right\}
 \quad(0\le k\le n).}
 \tag{87.7}
$$
这里 $\beta_0=1$ 与空链一致；$\beta_1=2^n-1$ 是最小生成元数，$\beta_n=n!$ 恰是完全图的唯一源无圈定向数，亦等于上一章计算的底座维数。对 $n=2$，理想为 $(x_1^2,x_2^2,x_1x_2)$，总 Betti 数为 $(1,3,2)$。对 $n=3$ 则为 $(1,7,12,6)$。公式不仅计数，还由各条链的标签给出了多次数偏移与具体的边界系数，这些数据可用来计算多分次 Betti 数。

## 习题

<div data-mb-exercise="ch87-ex01">

当 $n=2$ 时，写出全部非空子集链的标签以及从 $F_2$ 到 $F_1$ 的边界映射，直接核对两条关系。

</div>

<div data-mb-exercise="ch87-ex02">

在 $n=4$ 的完全图停车理想中取多次数 $a=(0,3,4,3)$，求 $P_a$ 的所有元素与最大元。在该次数上列出长度二的链，并对其中一条计算 $\partial h+h\partial$。

</div>

<div data-mb-exercise="ch87-ex03">

证明 $\beta_{n-1}=\binom{n+1}{2}(n-1)!$，并计算 $n=4$ 的全部总 Betti 数。

</div>

<div data-mb-exercise="ch87-ex04">

图为路径 $r-u-v$。取全部非空集合的割单项式，说明按链构造所得自由分辨的边界会出现单位系数，指出为何这不与第 87.3 节的正合性论证矛盾。

</div>

<div data-mb-exercise="ch87-ex05">

当 $n=3$ 时，考虑链 $\{2\}\subsetneq\{1,2\}\subsetneq\{1,2,3\}$。求链标签和删除各个子集后的商系数；解释该最高阶链为什么对应一个次数为三的底座单项式（最高阶链标签指数同时减一）。

</div>
