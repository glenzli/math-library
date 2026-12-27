# 第一章　从受限幂级数到闭圆盘

在完备的非阿基米德赋值域上，想让坐标 $T$ 在 $|t|\le 1$ 处取值，必须先规定哪些无穷式算作圆盘上的函数。把 $t=1$ 代入形式幂级数 $\sum_{n\ge 0}T^n$，相邻部分和的差始终是 $1$，于是部分和不收敛。若系数趋于零，强三角不等式给出了统一的控制。只要 $|t|\le 1$，两个截断和之差的绝对值，就不会超过两处截断之间绝对值最大的系数。

系数的最大绝对值还可以衡量一个函数在代入具体坐标前的大小。这个大小能否与乘法相容，取决于乘积中达到最大绝对值的项会不会相互抵消。找出一个不发生这种抵消的系数之后，就能把这种取大小的规则与圆盘上的点评价放在同一个空间里。

## 1.1　系数趋零与多项式逼近

设 $K$ 是域，带有完备、非平凡的实值非阿基米德绝对值 $|\cdot|$。这里完备性针对距离 $|s-t|$，非阿基米德性指强三角不等式 $|s+t|\le\max(|s|,|t|)$。值群 $|K^\times|$ 可以是非离散的。

一元**受限幂级数**构成的集合及其 **Gauss 范数**定义为
$$
A=K\langle T\rangle
=\left\{\sum_{n\ge 0} a_nT^n\in K[[T]]:\ |a_n|\longrightarrow 0\right\},
\qquad
\left\|\sum_{n\ge 0} a_nT^n\right\|_{\mathrm G}
=\sup_{n\ge 0}|a_n|.
$$
这里先把级数视为形式幂级数。对非零级数，取一个非零系数 $a_j$。由于 $|a_n|\to 0$，满足 $|a_n|\ge |a_j|$ 的指标只有有限多个，所以上确界在这些指标中取到。零级数的范数为零。逐项相加及乘以标量保持系数趋零，并分别给出 $\|f+g\|_{\mathrm G}\le\max(\|f\|_{\mathrm G},\|g\|_{\mathrm G})$ 和 $\|\lambda f\|_{\mathrm G}=|\lambda|\|f\|_{\mathrm G}$。

令 $f=\sum_{i\ge 0}a_iT^i$、$g=\sum_{j\ge 0}b_jT^j$。形式乘积 $fg$ 的第 $n$ 个系数是有限和
$$
c_n=\sum_{i+j=n} a_i b_j,\qquad i,j\ge 0.
$$
若有一个因子为零，所有 $c_n$ 均为零。对两个非零因子，记 $M=\|f\|_{\mathrm G}$、$N=\|g\|_{\mathrm G}$。给定 $\varepsilon>0$，选 $L$，使 $i\ge L$ 时 $|a_i|<\varepsilon/N$，且 $j\ge L$ 时 $|b_j|<\varepsilon/M$。若 $n\ge 2L$，每对 $i+j=n$ 至少有一个指标不小于 $L$，故 $|a_ib_j|<\varepsilon$。强三角不等式给出 $|c_n|<\varepsilon$，从而 $fg\in A$。对所有 $n$，每个乘积项的绝对值至多是 $MN$，故
$$
\|fg\|_{\mathrm G}\le \|f\|_{\mathrm G}\|g\|_{\mathrm G}.
$$
因此 $A$ 是 $K[[T]]$ 的含幺子代数，范数次乘且 $\|1\|_{\mathrm G}=1$。

**命题 1.1（完备性与稠密性）**　$A$ 在 Gauss 范数下完备，且 $K[T]$ 在 $A$ 中稠密。

**证明。** 设 $f^{(m)}=\sum_{n\ge 0}a_n^{(m)}T^n$ 是 Gauss 范数下的 Cauchy 列。对每个 $n$，有
$$
|a_n^{(m)}-a_n^{(k)}|\le\|f^{(m)}-f^{(k)}\|_{\mathrm G},
$$
故 $a_n^{(m)}$ 在 $K$ 中收敛于某个 $a_n$。为控制全部系数，给定 $\varepsilon>0$，选 $m_0$ 使 $m,k\ge m_0$ 时右边小于 $\varepsilon/2$。固定 $m\ge m_0$，令 $k\to\infty$，得对每个 $n$ 都有 $|a_n^{(m)}-a_n|\le\varepsilon/2$。取 $m=m_0$，当 $n$ 充分大时 $|a_n^{(m_0)}|<\varepsilon/2$，于是 $|a_n|\le\varepsilon/2<\varepsilon$。因此 $f=\sum_{n\ge 0}a_nT^n$ 属于 $A$。上述对所有 $n$ 的估计还给出，当 $m\ge m_0$ 时 $\|f^{(m)}-f\|_{\mathrm G}\le\varepsilon/2$。

对任意 $f\in A$，令 $P_m=\sum_{n=0}^m a_nT^n$。由 $\|f-P_m\|_{\mathrm G}=\sup_{n>m}|a_n|\to 0$，多项式在 $A$ 中稠密。

这里使用的交换含幺 **Banach $K$-代数**，是带完备非阿基米德范数的交换含幺 $K$-代数。范数须对标量齐次、对乘法次乘，且 $\|1\|=1$。所以 $A$ 已经是一个 Banach $K$-代数。要把 Gauss 范数用作圆盘上的一个点，还需要把乘积的上界变成等式。

## 1.2　乘积中不会抵消的最大项

若 $|u|>|v|$，强三角不等式先给出 $|u+v|\le |u|$。对 $u=(u+v)-v$ 再应用一次，便得 $|u+v|=|u|$。因此有限和中若恰有一项的绝对值严格最大，则整个和的绝对值等于这一项的绝对值。应用这条规则时，需要在某个固定次数中找到唯一的最大项。

**命题 1.2（Gauss 范数的乘法性）**　对任意 $f,g\in A$，有 $\|fg\|_{\mathrm G}=\|f\|_{\mathrm G}\|g\|_{\mathrm G}$。

**证明。** 一个因子为零时，两边均为零。设两个因子非零，并沿用 $a_i,b_j,M,N$ 表示两列系数及其范数。取
$$
i_0=\max\{i\ge 0:\ |a_i|=M\},
\qquad
j_0=\max\{j\ge 0:\ |b_j|=N\}.
$$
这两个指标存在，因为最大值取到且只有有限多项达到它。在次数 $i_0+j_0$ 上，项 $a_{i_0}b_{j_0}$ 的绝对值为 $MN$。其余同次项 $a_i b_j$ 满足 $i>i_0$ 或 $j>j_0$，因而至少有一个因子严格小于相应的范数，乘积的绝对值严格小于 $MN$。按有限和的最大项规则，$|c_{i_0+j_0}|=MN$。与已得的上界合并即得等式。

例如在 $(1+T)(1-T)=1-T^2$ 中，两个因子的常数项和一次项都达到 Gauss 范数 $1$。次数 $1$ 上确有抵消，取两个最大指标之和 $2$ 则留下绝对值为 $1$ 的系数。这个证明只使用趋零系数列的最大值及其最后一次出现的位置，值群稠密时也适用。

## 1.3　点评价、Gauss 点与闭圆盘

对交换含幺 Banach $K$-代数 $B$，它的 **Berkovich 谱** $\mathcal M(B)$ 由下列有界乘法半范数组成。每个点 $x$ 是映射 $B\to\mathbb R_{\ge 0}$，写作 $f\mapsto |f|_x$，满足对 $c\in K$、$f,g\in B$ 有
$$
|c1_B|_x=|c|,\qquad
|fg|_x=|f|_x|g|_x,\qquad
|f+g|_x\le\max(|f|_x,|g|_x).
$$
有界性指存在 $C_x>0$，使每个 $f\in B$ 都满足 $|f|_x\le C_x\|f\|$。半范数允许非零元素取值为零。$\mathcal M(B)$ 取点态拓扑，即使所有实值函数 $x\mapsto|f|_x$ 连续的最粗拓扑。它的基本邻域由有限多个元素的取值各落在给定开集的条件决定。

**命题 1.3（有界性给出的逐项上界）**　每个 $x\in\mathcal M(B)$ 满足 $|f|_x\le\|f\|$，其中 $f\in B$ 任意。

**证明。** 对每个正整数 $m$，由乘法性、有界性和范数的次乘性，
$$
|f|_x^m=|f^m|_x\le C_x\|f^m\|\le C_x\|f\|^m.
$$
开 $m$ 次方并令 $m\to\infty$，用 $C_x^{1/m}\to 1$ 即得所求不等式。反过来，逐项上界给出有界常数 $C_x=1$。

这个上界还使每个点能识别随范数收敛的近似。写 $f=g+(f-g)$，由强三角不等式得到 $|f|_x\le |g|_x+|f-g|_x$，交换 $f,g$ 并用 $|-1|_x=1$，可得
$$
\bigl|\,|f|_x-|g|_x\,\bigr|\le |f-g|_x\le\|f-g\|.
$$

**取坐标值。** 设 $L$ 是带完备非阿基米德绝对值的扩域 $L/K$，其绝对值在 $K$ 上等于给定的绝对值。对 $t\in L$ 且 $|t|\le 1$，多项式 $P=\sum_{n=0}^m b_nT^n$ 满足 $|P(t)|\le\max_{0\le n\le m}|b_n|=\|P\|_{\mathrm G}$。这条估计施于多项式之差，说明任何收敛到 $f\in A$ 的多项式列 $(P_m)$ 在 $t$ 处的值构成 Cauchy 列。同一估计表明，换用另一列收敛到 $f$ 的多项式，不影响 $P_m(t)$ 的极限。定义
$$
\operatorname{ev}_t(f)=\lim_{m\to\infty}P_m(t)\in L .
$$
取截断多项式时，这就是 $\sum_{n\ge 0}a_nt^n$ 的和，并且 $|\operatorname{ev}_t(f)|\le\|f\|_{\mathrm G}$。

若 $P_m\to f$、$Q_m\to g$，则 $P_m+Q_m\to f+g$，且
$$
\|P_mQ_m-fg\|_{\mathrm G}
\le\max\bigl(
\|P_m\|_{\mathrm G}\|Q_m-g\|_{\mathrm G},
\|P_m-f\|_{\mathrm G}\|g\|_{\mathrm G}
\bigr)\longrightarrow 0.
$$
这里 $\|P_m\|_{\mathrm G}$ 有界，因为 $\|P_m\|_{\mathrm G}\le\max(\|f\|_{\mathrm G},\|P_m-f\|_{\mathrm G})$。取 $L$ 中的极限，并用多项式代入保持加法和乘法，得到 $\operatorname{ev}_t$ 保持加法和乘法。它在常数上是给定的嵌入 $K\hookrightarrow L$，因而是含幺 $K$-代数同态。于是 $|f|_{x_t}=|\operatorname{ev}_t(f)|$ 定义了 $\mathcal M(A)$ 的点。特别地，对任何 $x\in\mathcal M(A)$ 都有 $|T|_x\le 1$，所以 $|t|\le 1$ 也是坐标代入给出这类点的必要条件。

例如选 $\pi\in K$ 满足 $0<|\pi|<1$。非平凡性保证存在绝对值异于 $1$ 的非零元素，必要时取其逆即可。令 $f=\sum_{n\ge 0}\pi^n T^n$。在 $|t|\le 1$ 处，有限几何和满足
$$
(1-\pi t)\sum_{n=0}^m(\pi t)^n=1-(\pi t)^{m+1}.
$$
因 $|\pi t|<1$，有 $|1-\pi t|=1$ 且右边趋于 $1$，故 $\operatorname{ev}_t(f)=(1-\pi t)^{-1}$，$|f|_{x_t}=1$。若在 $t=\pi^{-1}$ 代入同一受限幂级数，每项都是 $1$，相邻部分和之差也等于 $1$，级数发散。

**按系数取大小。** 命题 1.2 给出另一个点 $x_{\mathrm G}$，定义为 $|f|_{x_{\mathrm G}}=\|f\|_{\mathrm G}$。它在常数上的值、强三角不等式及有界性都由 Gauss 范数的定义和估计给出。对任意 $t\in K$ 且 $|t|\le 1$，有
$$
|T-t|_{x_t}=0,\qquad |T-t|_{x_{\mathrm G}}=\max(1,|t|)=1.
$$
因此 $x_{\mathrm G}$ 与所有 $K$-有理点评价相区分。

称 $\mathcal M(K\langle T\rangle)$ 为 Berkovich 闭单位圆盘。它以带 Gauss 范数的 $K$-代数为输入，由实值有界乘法半范数组成。对离散 Huber 对 $(R,R^+)$，输入是带离散拓扑的环 $R$ 和指定的在 $R$ 内整闭的子环 $R^+$，$\operatorname{Spa}(R,R^+)$ 的点则由在 $R^+$ 上取值至多为 $1$ 的连续赋值的等价类给出，其值群允许是一般的全序阿贝尔群。在 $K\langle T\rangle$ 的 Gauss 范数拓扑中，非零常数列 $\pi^n\to 0$。因此这个代数的拓扑是非离散的，且常数 $\pi$ 是一个拓扑幂零单位。

若要在保留 $|T|_x\le 1$ 的同时给 $|T|_x$ 加上正的下界，可以用第二个坐标 $U$ 加入关系 $TU=a$，其中 $0<|a|<1$。对满足 $|U|_x\le 1$ 的点，乘法性立即给出 $|T|_x\ge |a|$。新的问题是如何构造这类关系所定义的完备函数代数。

## 习题

<div data-mb-exercise="ch01-ex01">

**1.1**　设 $b,c\in K$，$r=\max(|b|,|c|)<1$。证明 $1-bT-cT^2$ 在 $A$ 中可逆，求其逆元的第 $n$ 个系数 $d_n$ 的有限求和公式。证明 $d_0=1$ 且对每个 $n\ge 1$ 有 $|d_n|\le r^{\lceil n/2\rceil}$，并计算逆元的 Gauss 范数。

</div>

<div data-mb-exercise="ch01-ex02">

**1.2**　对非零 $f=\sum_{n\ge 0}a_nT^n\in A$，令 $d(f)$ 为绝对值达到 $\|f\|_{\mathrm G}$ 的最大系数指标。证明对任意非零 $f,g\in A$ 有 $d(fg)=d(f)+d(g)$。由此判定 $f$ 可逆的充要条件，并用判据找出使 $T-a$ 在 $A$ 中可逆的所有 $a\in K$。

</div>

<div data-mb-exercise="ch01-ex03">

**1.3**　设 $x\in\mathcal M(A)$、$a\in K$，且 $|T-a|_x=0$。证明 $|a|\le 1$ 且 $x=x_a$。进一步证明 $t\mapsto x_t$ 将 $K$ 的闭单位圆盘拓扑嵌入 $\mathcal M(A)$。可先用 $t^n-s^n$ 的因式分解来估计 $|f(t)-f(s)|$。

</div>

<div data-mb-exercise="ch01-ex04">

**1.4**　对实数 $r\in[0,1]$，令
$$
|f|_{y_r}=\sup_{n\ge 0}|a_n|r^n,\qquad f=\sum_{n\ge 0}a_nT^n,
$$
其中 $r^0=1$。证明 $y_r\in\mathcal M(A)$，并证明 $r\mapsto y_r$ 是从 $[0,1]$ 到其像的同胚。判定哪些 $y_r$ 是 $K$-有理点评价。

</div>

<div data-mb-exercise="ch01-ex05">

**1.5**　设 $\beta$ 是 $K[T]$ 上扩张 $K$ 的绝对值的实值乘法半范数，满足强三角不等式，且对所有 $P\in K[T]$ 有 $\beta(P)\le C\|P\|_{\mathrm G}$，其中 $C>0$ 固定。证明 $\beta$ 唯一延拓成 $\mathcal M(A)$ 的点。再证明仅用多项式的取值函数 $x\mapsto|P|_x$，就能生成 $\mathcal M(A)$ 的点态拓扑。

</div>

[习题解答](SOLUTIONS.md#第一章)
