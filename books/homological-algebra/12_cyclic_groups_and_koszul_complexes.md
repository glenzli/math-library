# 第十二章　循环群的周期分解与 Koszul 复形

循环群的生成元 $g$ 满足 $g^m=1$，这条式子分解为 $(g-1)(1+g+\cdots+g^{m-1})=0$。两个因子可以交替作微分。多项式环上两个坐标的关系则产生另一条短分解，两个坐标的交换性保证微分平方为零。这两类复形分别演示了投射分解何时会无限延续，以及正则序列何时给出有界的分解。

## 12.1 循环群的周期分解

设 $G=C_m=\langle g\mid g^m=1\rangle$ 且 $m\ge2$，$R=\mathbb Z[G]$。平凡左模 $\mathbb Z$ 由增广 $\varepsilon:R\to\mathbb Z$ 给出，其中 $\varepsilon(\sum a_i g^i)=\sum a_i$。记 $\mathcal N=1+g+\cdots+g^{m-1}$。考虑增广列

$$
\cdots\xrightarrow{\mathcal N} R\xrightarrow{g-1}R
\xrightarrow{\mathcal N}R\xrightarrow{g-1}R
\xrightarrow{\varepsilon}\mathbb Z\longrightarrow0,
$$

其中奇数次微分乘 $g-1$，正偶数次微分乘 $\mathcal N$。群环在这里交换，乘法给出左模同态。

**命题 12.1**　这条增广列是 $\mathbb Z$ 的自由分解。

**证明**　对 $\varepsilon(x)=0$ 的 $x=\sum a_i g^i$，可写 $x=\sum a_i(g^i-1)$，每个 $g^i-1$ 均被 $g-1$ 整除。反向包含由 $\varepsilon(g-1)=0$ 给出，因此 $\ker\varepsilon=(g-1)R$。若 $(g-1)x=0$，循环平移不改变 $x$ 的系数，故系数全相等，给出 $\ker(g-1)=\mathbb Z\mathcal N$。另一方面 $\mathcal N x=\varepsilon(x)\mathcal N$，所以 $\mathcal N R=\mathbb Z\mathcal N$，而 $\ker\mathcal N=\ker\varepsilon=(g-1)R$。这些等式验证了每项正合。证毕。

**定义 12.2（群上同调）**　对左 $\mathbb Z[G]$-模 $M$，定义群上同调 $H^n(G,M)=\operatorname{Ext}^n_{\mathbb Z[G]}(\mathbb Z,M)$，其中 $\mathbb Z$ 取平凡作用。零次是群不变量 $M^G$，因为从平凡模出发的同态由 $1$ 的像决定，像须在群作用下固定。

对周期分解取 $\operatorname{Hom}_R(-,M)$，并在 $1\in R$ 上取值，每项识别为 $M$。上链微分从次数零起依次为 $g-1,\mathcal N,g-1,\mathcal N,\ldots$ 的作用。因此对 $j\ge0$，

$$
\begin{aligned}
H^0(G,M)&=\ker(g-1),\\
H^{2j+1}(G,M)&=\ker\mathcal N/(g-1)M,\\
H^{2j+2}(G,M)&=\ker(g-1)/\mathcal N M.
\end{aligned}
$$

若作用平凡，则 $g-1$ 为零，$\mathcal N$ 变成整数乘 $m$。于是正奇数次为 $M[m]$，正偶数次为 $M/mM$。取 $M=\mathbb Z$ 时得到正奇数次为零，正偶数次为 $\mathbb Z/m$。取 $M=\mathbb F_p$ 且 $p\mid m$ 时，两种微分都为零，所有非负次数均得 $\mathbb F_p$。

还可以用周期分解算平凡整数系数上的 Yoneda 积。令 $\eta\in H^2(G,\mathbb Z)$ 由二重扩张

$$
0\longrightarrow\mathbb Z
\xrightarrow{j_{\mathcal N}}R\xrightarrow{g-1}R
\xrightarrow{\varepsilon}\mathbb Z\longrightarrow0
$$

给出，其中 $j_{\mathcal N}(1)=\mathcal N$。它是 $R$-模态射，因为 $r\mathcal N=\varepsilon(r)\mathcal N$。两个扩张拼接时的接缝箭头是 $j_{\mathcal N}\varepsilon$，即乘 $\mathcal N$。所以 $\eta^r$ 正是周期分解在长度 $2r$ 处的截断，并将最左的关系模 $\mathcal NR$ 通过 $\mathcal N\mapsto1$ 识别为 $\mathbb Z$。按第六章的关系模计算，代表它的 $2r$ 次上链映射是

$$
R=P_{2r}\xrightarrow{\times\mathcal N}\mathcal NR
\xrightarrow{\mathcal N\mapsto1}\mathbb Z,
$$

也就是 $\varepsilon$。它在 $\operatorname{Hom}_R(R,\mathbb Z)=\mathbb Z$ 中取值为 $1$，所以 $\eta^r$ 生成该次的 $\mathbb Z/m$。零次为 $\mathbb Z$，正奇数次为零，且每个正次幂的阶均为 $m$，故带 Yoneda 积的分次环为 $\mathbb Z[\eta]/(m\eta)$，其中 $\eta$ 在次数二。

## 12.2 Koszul 微分与正则序列

设 $R$ 为交换含幺环，$\mathbf x=(x_1,\ldots,x_s)$ 为元素列。定义 $K(\mathbf x)$ 的 $i$ 次项为 $\bigwedge^i_R R^s$。对标准基 $e_1,\ldots,e_s$ 取微分

$$
d(e_{j_1}\wedge\cdots\wedge e_{j_i})=
\sum_{a=1}^i(-1)^{a-1}x_{j_a}
e_{j_1}\wedge\cdots\widehat{e_{j_a}}\cdots\wedge e_{j_i}
\qquad(j_1<\cdots<j_i).
$$

帽子表示省去该因子。两次微分中每一对被省去的位置可以按两个顺序出现。系数乘积相同，而第二次移动的位置相差一，所以两项异号，$d^2=0$。定义在基元上给出，故确定一个 $R$-线性微分。零次同调为 $R/(x_1,\ldots,x_s)$。空列时，$K$ 只有零次的 $R$。

称 $\mathbf x$ 为正则序列，若其生成理想为真理想，且每个 $x_j$ 在 $R/(x_1,\ldots,x_{j-1})$ 上以乘法作用为单射。乘法的单射性正是短两项复形正次数无同调的条件。

**命题 12.3**　若 $\mathbf x$ 为正则序列，则 $K(\mathbf x)$ 是 $R/(\mathbf x)$ 的自由分解。

**证明**　设 $K'=K(x_1,\ldots,x_{s-1})$。对 $K'$ 中乘 $x_s$ 的链映射取锥。次数 $i$ 的同构

$$
\operatorname{Cone}(x_s:K'\to K')_i\longrightarrow K(\mathbf x)_i,\qquad
(u,v)\longmapsto u+(-1)^{i-1}v\wedge e_s
$$

来自外幂基元是否含 $e_s$ 的划分。$v\wedge e_s$ 中省去 $e_s$ 的微分项有符号 $(-1)^{i-1}$，与公式外的同一符号相消，得到 $x_s v$。保留 $e_s$ 的项给出

$$
d\big(u+(-1)^{i-1}v\wedge e_s\big)
=d'u+x_s v+(-1)^{i-1}d'v\wedge e_s.
$$

在次数 $i-1$ 的对应同构下，锥微分的第二分量 $-d'v$ 送到 $(-1)^{i-2}(-d'v)\wedge e_s$，等于右侧第三项。于是所给同构确实交换微分。

空列的断言直接成立。归纳假设 $K'$ 仅有零次同调 $R/(x_1,\ldots,x_{s-1})$。第三章锥的长正合列给出新复形仅可能在次数 $1,0$ 有同调，分别为乘 $x_s$ 的核与余核。前者由正则性为零，后者是 $R/(\mathbf x)$。各次项自由，故归纳完成。证毕。

## 12.3 二坐标商的导出张量

取 $R=k[x,y]$，其中 $k$ 为域。$x$ 在 $R$ 上乘法单射，$y$ 在 $R/(x)=k[y]$ 上乘法单射，因而 $(x,y)$ 正则。对应分解为

$$
0\longrightarrow R\xrightarrow{\binom{-y}{x}}R^2
\xrightarrow{(x\ \ y)}R\longrightarrow k\longrightarrow0.
$$

这里 $k$ 作为 $R/(x,y)$。将它与 $k$ 张量，所有微分都变为零，得到

$$
\operatorname{Tor}^R_0(k,k)=k,\qquad
\operatorname{Tor}^R_1(k,k)\cong k^2,\qquad
\operatorname{Tor}^R_2(k,k)\cong k.
$$

更高次数为零。若改取 $R=k[\epsilon]/(\epsilon^2)$ 与一元列 $(\epsilon)$，Koszul 复形的次数一同调是 $\epsilon R$，所以在正次数还要继续取分解。第六章的周期分解逐次加入乘 $\epsilon$ 的箭头，对应的 $\operatorname{Tor}^R_i(k,k)$ 在每个 $i\ge0$ 都为 $k$。

**例 12.1（张量后仍有非零微分）**　设 $S=k[x,y]/(x^2)$，用同一份 Koszul 分解计算 $\operatorname{Tor}^R_i(S,k)$，其中 $R=k[x,y]$。张量后的箭头仍为

$$
S\xrightarrow{\binom{-y}{x}}S^2\xrightarrow{(x\ \ y)}S.
$$

$S$ 是以 $1,x$ 为基的自由 $k[y]$-模，故乘 $y$ 单射。次二的核于是为零，零次余核为 $k$。若 $(u,v)$ 是一次循环，则 $x u+y v=0$。在 $S/(y)=k[x]/(x^2)$ 中约化，可知 $u=x a+y b$，其中 $a,b\in S$。代回得到 $y(x b+v)=0$，故 $v=-x b$。减去边界 $d_2(-b)=(y b,-x b)$ 后，循环由 $(x a,0)$ 代表。

这个代表仅依赖 $a$ 在 $S/(x,y)$ 中的类。$a$ 增加 $x$ 的倍数时第一分量不变；增加 $y c$ 时增加的循环为 $(xyc,0)=d_2(-xc)$。反过来，若 $(x a,0)=(-yt,xt)$，则 $xt=0$，而 $S=k[y]\oplus xk[y]$ 中被 $x$ 消去的子模是 $xS$。故 $t=x t_1$，在 $S/(y)$ 中有 $x a=0$，于是 $a\in(x,y)$。所以一次 Tor 恰为 $k$，可取循环 $(x,0)$ 的类为生成元。

## 练习

[查看本章题解](SOLUTIONS.md#第十二章)

<div data-mb-exercise="ha-worked-1">

**练习 12.1**　设 $G=C_2$，$M=\mathbb Z$ 且生成元 $g$ 以 $-1$ 作用。计算 $H^n(G,M)$ 的各次值。

</div>

<div data-mb-exercise="ha-worked-2">

**练习 12.2**　取 $R=k[x,y]$，用第 12.3 节的分解计算 $\operatorname{Tor}^R_i(R/(x),k)$。先将分解与 $R/(x)$ 张量，然后求所得复形的同调。

</div>

<div data-mb-exercise="ha-worked-3">

**练习 12.3**　设 $R=k[x_1,x_2,x_3]$。验证 $(x_1,x_2,x_3)$ 正则，写出 Koszul 复形与 $k=R/(x_1,x_2,x_3)$ 张量后的各次项与同调。

</div>
