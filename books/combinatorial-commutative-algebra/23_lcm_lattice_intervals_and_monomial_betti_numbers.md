# 第二十三章　最小公倍式格：从一个标签下方读出多少关系

Taylor 复形中，不同的生成元组合可以落在同一个最小公倍式标签上。若只数这些组合，会把本来抵消的关系也算进去。我们改问：这个标签以下，还有哪些严格更小的标签，它们可以排成怎样的链？这些链构成一个单纯复形，它的同调恰给出该多分次的全部 Betti 数。这个解释也分清了两种信息：只知道 Hilbert 分子时，某处系数可能为零；若能看到格区间的同调，才知道是真的没关系，还是几个同调次数的贡献恰好相消。

## 23.1　按整除排列最小公倍单项式

沿用非零真单项式理想 $I=(m_1,\ldots,m_s)\subset S$ 与其极小生成元。令 $\ell_U$ 是生成元下标集合 $U\subseteq[s]$ 对应的最小公倍单项式，规定 $\ell_\varnothing=1$。定义

$$
L_I=\{\ell_U:U\subseteq[s]\},
$$

按整除关系排序。这是一个有限格：有最小元 $1$，两项的并是它们在单项式中的最小公倍式，因为 $\ell_U\vee\ell_V=\ell_{U\cup V}$；两项的交是其共同下界在这个格内的并。后一项不必等于整个单项式整除格中的最大公因式，例如 $I=(x^2y,xy^2)$ 时 $xy$ 不是 $L_I$ 的元素。格的原子正是极小生成元，并且每个元素由其下方的原子取并得到。

记 $\mathcal O(1,v)$ 为开区间 $(1,v)$ 的**序复形**：顶点是该开区间的元素，单纯面是其中的有限严格链。我们使用约化同调；没有顶点、但含有空面的复形在次数 $-1$ 有一份 $k$，更低次数为零。于是原子下方虽没有任何中间顶点，却不应读成任何次数都没有链。

## 23.2　同标签的 Taylor 微分来自相对链

**定理 23.1（最小公倍式格的区间公式）。** 对 $v\in L_I\setminus\{1\}$ 与 $i\ge1$，有

$$
\beta_{i,v}(S/I)=\dim_k\widetilde H_{i-2}(\mathcal O(1,v);k).
\tag{23.1}
$$

若 $v$ 不是 $L_I$ 中的标签，则该多分次没有 Betti 数；$v=1$ 时仅 $\beta_{0,1}=1$。

**证明。** 先取 $A_v=\{a:m_a\mid v\}$，让 $\Delta_v$ 为顶点集 $A_v$ 上的全单纯形，令 $K_v=\{U\subseteq A_v:\ell_U\text{ 严格整除 }v\}$。后者是子复形，因为去掉生成元只会缩小最小公倍式。相对约化链 $\widetilde C_{i-1}(\Delta_v,K_v;k)$ 的基恰是 $|U|=i$ 且 $\ell_U=v$ 的集合：严格整除的那些面在取商时被杀去。删除一个生成元只在还有标签 $v$ 时才剩下，而且符号就是按下标次序的删面符号。由[第六章](06_taylor_resolution_and_multigraded_cancellations.md)，这逐次等同于 $k\otimes_S T_\bullet$ 的标签 $v$ 那一块，链维数退一是因为 $i$ 个顶点的面维数为 $i-1$。

$v>1$ 保证 $A_v$ 非空，$\Delta_v$ 的约化链可缩。短正合链列 $0\to\widetilde C(K_v)\to\widetilde C(\Delta_v)\to\widetilde C(\Delta_v,K_v)\to0$ 的长正合同调列给

$$
H_{i-1}(\widetilde C(\Delta_v,K_v;k))\cong\widetilde H_{i-2}(K_v;k).
$$

这一步包括 $i=1$：若 $v$ 是原子，$K_v$ 只含空面，在次数 $-1$ 的约化同调给一份生成元。接下来将 $K_v$ 和序复形对应。

取 $K_v$ 的非空面偏序 $\mathcal F(K_v)$，按包含排序。两条保序映射为

$$
\begin{aligned}
\lambda\colon \mathcal F(K_v)&\longrightarrow(1,v),& U&\longmapsto \ell_U,\\
\rho\colon (1,v)&\longrightarrow\mathcal F(K_v),& w&\longmapsto\{a:m_a\mid w\}.
\end{aligned}
$$

对 $w$，它是一些原子的并，故这一组原子非空且最小公倍式仍为 $w$。因此 $\lambda\rho=\mathrm{id}$；对每个 $U$，有 $U\subseteq\rho\lambda(U)$。一般地，若两个保序映射 $\alpha,\gamma$ 在每点满足 $\alpha(u)\le\gamma(u)$，它们的序复形映射同伦：对一条链 $u_0<\cdots<u_r$，把它与单位区间的棱柱按切换位置分成单纯形，在切换处选用序列 $\alpha(u_0),\ldots,\alpha(u_i),\gamma(u_i),\ldots,\gamma(u_r)$。这仍是链（可有重项，用退化单纯形的解释），且沿任一棱柱公共面给同一个分割映射，从而拼成两端的同伦。应用于恒等与 $\rho\lambda$，得两边的序复形同伦等价。$\mathcal F(K_v)$ 的序复形是 $K_v$ 的重心细分（每个顶点放在相应面的重心，链铺开各个子单纯形），约化同调不变。两者没有非空面的情形同时发生，且次数 $-1$ 也吻合。得到 (23.1)；对不在 $L_I$ 的标签，Taylor 没有基项，单位标签则仅来自空集合。

格的同构足以将多分次 Betti 数按标签重编，因为同构给出每个开区间的同一个序复形。它却不记录标签的总次数。例如 $(x)$ 与 $(x^7)$ 的格都只有两个元素，但各自的唯一一次关系位移为一与七。**投射维数**只看同调次数所以保持；**总次数正则度**还看单项式次数，不能只从格的抽象同构推出。

## 23.3　Möbius 值为何看不见相消的次数

**命题 23.2（Hilbert 分子按格计数）。** 定义格上的 Möbius 函数 $\mu(1,1)=1$，且对 $v>1$ 有 $\sum_{w\mid v,\ w\in L_I}\mu(1,w)=0$。用 $\mathbf t^v$ 表示单项式 $v$ 的多分次权，则

$$
H_{S/I}(\mathbf t)\prod_{j=1}^n(1-t_j)
=\sum_{v\in L_I}\mu(1,v)\,\mathbf t^v .
\tag{23.2}
$$

**证明。** Taylor 公式给定标签 $v$ 的系数为 $c_v=\sum_{\ell_U=v}(-1)^{|U|}$。把系数沿 $v$ 的下方相加，得到 $\sum_{U\subseteq A_v}(-1)^{|U|}$，因为 $\ell_U\mid v$ 等价于 $U$ 只含 $v$ 下方的原子。$v=1$ 时 $A_v$ 空，值为一；$v>1$ 时 $A_v$ 非空，正负成对抵消，值为零。递推唯一给 $c_v=\mu(1,v)$。

**例 23.3（分子里没有该标签，却有两份 Betti 数）。** 取 $I=(bd,cd,ad,abc)$ 与顶标签 $v=abcd$。在 $K_v$ 中，前三个生成元的任两项给严格较小的最小公倍式，但三项合起来就是 $v$；最后一个生成元与前三个的任何一项合起来都是 $v$。故 $K_v$ 是一圈三条边加一个孤立顶点，$\widetilde H_0$ 和 $\widetilde H_1$ 各一维。$v$ 的 Betti 数因此是 $\beta_{2,v}=1,\ \beta_{3,v}=1$，在 Hilbert 分子里两项符号相反，系数为零。环的特征不会改变这个例子的两份同调。

## 习题

<div data-mb-exercise="ch23-ex01">

对 $I=(xy,xz,yz)$，画出或写出 $L_I$ 并明确最高标签的开区间。核对该标签的 Betti 数和 Möbius 值。

</div>

<div data-mb-exercise="ch23-ex02">

对 $I=(x^2,y^3,z^4)$，说明最小公倍式格为何为三原子的 Boolean 格，计算各个同调次数的总 Betti 数并求正则度。在最高标签处明确描述序复形。

</div>

<div data-mb-exercise="ch23-ex03">

取 $I=(ab,ac,bd,cd)$。直接列出 $K_{abcd}$ 的边，并求商环各同调次数的总 Betti 数，核对唯一最高次数项的多分次。

</div>

<div data-mb-exercise="ch23-ex04">

继续例 23.3，写出 $I=(bd,cd,ad,abc)$ 的整个多分次 Hilbert 分子，并仅用格的 Möbius 递推核对 $\mu(1,abcd)=0$。为什么不能据此将顶标签从 Betti 表删掉？

</div>

<div data-mb-exercise="ch23-ex05">

比较 $I=(x^2,xy,y^2)$ 与 $J=(x^4,x^2y^3,y^6)$，给一个明确的格同构。求两商环的投射维数及正则度，说明同构保持了什么，哪里不保持。

</div>

[查看本章题解](SOLUTIONS.md#第二十三章)

## 延伸阅读

[Vesselin Gasharov、Irena Peeva 与 Volkmar Welker, *The lcm-lattice in monomial resolutions*](https://www.intlpress.com/site/pub/files/_fulltext/journals/mrl/1999/0006/0005/MRL-1999-0006-0005-a005.pdf) 用最小公倍式格解释单项式理想的自由分解。本文中的相对 Taylor 块直接展示了为何区间同调的次数比 Betti 同调次数少二。
