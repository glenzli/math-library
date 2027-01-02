# 第一百二十七章 Cantor Julia 集的 Lyapunov 多重分形与 Legendre 维数谱

上一章证明了实逃逸二次 Cantor Julia 系统的压力严格凸且可微，并建立内部 Lyapunov 指数与平衡概率参数的对应关系。本章由圆柱覆盖建立指定指数 $a$ 的水平集维数上界，再由相应 Gibbs 概率的精确维数得到下界，从而确定内部指数的 Legendre 维数谱及 Green 测度的局部维数水平集。

## 127.1 圆柱集合与球质量的双边估计

固定 $p(z)=z^2-c,\ c\ge3$、Julia 集 $J$ 及对应的二元编码。沿用区间 $I=[-\beta,\beta]$、$I_w$、$l_w=|I_w|/(2\beta)$、$C,r_-,q$ 与第126章的 $\phi,P,\nu_s$。记 $\omega|_n$ 为无限词的前 $n$ 个符号，$x=\pi_{\rm cod}(\omega)$，$L_n(x)=|I_{\omega|_n}|$。

由第122章的一级间隙比例 $g=a_0/\beta>0$（这里 $a_0=\sqrt{c-\beta}$，与本章的 Lyapunov 指数 $a$ 区分），任意父圆柱内两个子圆柱之间的间隙长度至少 $g/C$ 倍父区间长度。若 $y\in J\setminus I_{\omega|_n}$，其编码与 $\omega$ 首次分歧出现在前 $n$ 个符号内。令共同前缀为 $w$，则二者位于 $I_w$ 内的不同子区间，两点间距至少 $(g/C)|I_w|\ge(g/C)L_n(x)$。所以取 $\zeta=g/(2C)>0$，

$$
\overline B(x,\zeta L_n(x))\cap J\subset J\cap I_{\omega|_n}
\subset B(x,2L_n(x))\cap J .
$$

同时父子长度下界给 $L_{n+1}/L_n\ge\kappa=C^{-1}r_->0$；由准乘法性及统一收缩，对每个 $j\ge1$，

$$
L_{n+j}\le Cq^j L_n .
$$

因此可对任意小半径 $r$ 选 $n$ 使 $\zeta L_{n+1}<r\le\zeta L_n$，并取固定整数 $j$ 使 $2Cq^j\le\zeta\kappa$。对任意支撑于 $J$ 的概率 $\eta$，

$$
\eta(J\cap I_{\omega|_{n+j}})\le \eta(B(x,r))\le\eta(J\cap I_{\omega|_n}).
$$

其中 $j$ 与 $x,n,r$ 均无关：下界由 $2L_{n+j}\le\zeta\kappa L_n<r$ 得到，上界由 $r\le\zeta L_n$ 得到。上述估计将球质量限制在同一编码的两个固定层差的圆柱质量之间，适用于不具有统一 Ahlfors 指数的 Gibbs 概率。

因此若在某点 $x$，

$$
-\frac1n\log L_n(x)\to a>0,\qquad
-\frac1n\log\eta(J\cap I_{\omega|_n})\to h,
$$

由 $-\log r=-\log L_n(x)+O(1)$，结合上述固定层差的圆柱质量双边估计，可得

$$
\lim_{r\downarrow0}\frac{\log\eta(B(x,r))}{\log r}=\frac{h}{a}.
$$

这里假设所涉圆柱质量为正且 $h$ 为有限非负数，以使对数及极限比值有意义；下面的 Gibbs 与 Green 概率将在相应指数水平集上满足这些条件；第128章的端点拼接概率也适用。

## 127.2 Lyapunov 水平集和 Gibbs 精确维数

对实数 $a>0$，定义

$$
J(a)=\left\{x=\pi_{\rm cod}(\omega)\in J:
\lim_{n\to\infty}\frac1n\sum_{j=0}^{n-1}\phi(\sigma^j\omega)=a\right\}.
$$

由对数长度与 Lyapunov 部分和之间的一致误差界，上述条件等价于 $-n^{-1}\log L_n(x)\to a$。由于该点集由连续函数列的逐点极限条件定义，故为 Borel 集。

若 $J(a)$ 非空，则 $a\in[a_-,a_+]$，其中两端为第126.5节定义的不变概率 Lyapunov 指数的极值。为此，任取该水平集内点的编码，轨道经验概率 $\eta_n=n^{-1}\sum_{j=0}^{n-1}\delta_{\sigma^j\omega}$ 在紧度量空间上具有弱聚点 $\eta$。时间平均的首尾差表明该测度不变；由连续性有 $\int\phi\,d\eta=a$，故指数属于上述区间。

对于参数 $s\in\mathbb R$，记 $a_s=\chi_{\nu_s}$，并以 $\eta_s=(\pi_{\rm cod})_*\nu_s$ 表示 $J$ 上 Gibbs 概率。由于 $\nu_s$ 遍历，Birkhoff 定理给 $\eta_s(J(a_s))=1$。由 Gibbs 圆柱界及上述长度极限，在此满测集合上

$$
-\frac1n\log \eta_s(J\cap I_{\omega|_n})\longrightarrow
P(s)+s a_s=h(\nu_s).
$$

应用第127.1节的球圆柱比较，得到在 $\eta_s$ 几乎处处，

$$
\lim_{r\downarrow0}\frac{\log\eta_s(B(x,r))}{\log r}
=\frac{h(\nu_s)}{a_s}
=\frac{P(s)+s a_s}{a_s}.
$$

由第121章的精确维数判据，$\dim_H\eta_s=(P(s)+sa_s)/a_s$。又 $\eta_s(J(a_s))=1$，故

$$
\dim_H J(a_s)\ge \frac{P(s)+s a_s}{a_s}.
$$

此处仅使用满测集的 Hausdorff 维数不小于测度维数的性质，并不假定一般 Gibbs 概率具有统一的球质量幂指数；零压力 Gibbs 概率的 Ahlfors 正则性已在第124章证明。

## 127.3 圆柱计数与 Lyapunov 水平集维数上界

**命题（压力型水平集上界）。** 若 $J(a)$ 非空，则对每个实参数 $s$，

$$
\dim_H J(a)\le\frac{P(s)+sa}{a}.
$$

**证明。** 定 $\epsilon\in(0,a)$，令 $\mathcal W_n(a,\epsilon)$ 为所有长度 $n$ 且

$$
e^{-n(a+\epsilon)}\le l_w\le e^{-n(a-\epsilon)}
$$

使用归一化长度 $l_w$ 而非 $L_n=2\beta l_w$ 仅使对数除以 $n$ 后增加一个趋零的项。若 $x\in J(a)$，则其前缀对全部充分大的 $n$ 均属于 $\mathcal W_n(a,\epsilon)$。对任一满足该条件的词，任意符号的实参数 $s$ 均满足

$$
l_w^s\ge e^{-n(sa+|s|\epsilon)},
$$

故

$$
\#\mathcal W_n(a,\epsilon)\le Z_n(s)e^{n(sa+|s|\epsilon)}
\le C^{|s|}e^{n(P(s)+sa+|s|\epsilon)}.
$$

令 $J_N(a,\epsilon)=\{x\in J:\ \omega|_n\in\mathcal W_n(a,\epsilon)\ \forall n\ge N\}$（$\omega$ 为其编码）。则 $J(a)\subset\bigcup_N J_N(a,\epsilon)$，并且对每个 $n\ge N$，该 $J_N$ 可由 $\mathcal W_n$ 的区间覆盖。

任取实数 $t>(P(s)+sa)/a$ 且 $t>0$。由严格不等式，可取充分小的 $\epsilon>0$，使 $P(s)+sa+|s|\epsilon-t(a-\epsilon)<0$。结合上述计数和区间长度上界 $2\beta e^{-n(a-\epsilon)}$，得到覆盖的 $t$ 阶直径幂和上界

$$
(2\beta)^t C^{|s|} e^{n(P(s)+sa+|s|\epsilon-t(a-\epsilon))}\longrightarrow0 .
$$

最大直径也趋零，所以 $\mathcal H^t(J_N(a,\epsilon))=0$，再对可数个 $N$ 取并给 $\mathcal H^t(J(a))=0$。因 $J(a)$ 非空，前一节轨道经验概率的极限给某个不变概率 $\eta$ 具有 $\chi_\eta=a$，由变分原理 $P(s)+sa\ge h(\eta)\ge0$，故可令 $t$ 从上趋于 $(P(s)+sa)/a$，证明结论。

## 127.4 内部 Lyapunov 水平的 Legendre 公式

**定理（内部指数的精确维数谱）。** 对每个 $a\in(a_-,a_+)$，存在唯一实参数 $s(a)$ 使 $\chi_{\nu_{s(a)}}=a$，且 $J(a)$ 非空，满足

$$
\boxed{\dim_H J(a)
=\frac{P(s(a))+s(a)a}{a}
=\inf_{s\in\mathbb R}\frac{P(s)+sa}{a}.}
$$

**证明。** 唯一参数存在性来自第126.5节，且 Gibbs 概率 $\eta_{s(a)}$ 对该水平集给满质量，故非空。第127.2节给下界 $(P(s(a))+s(a)a)/a$，第127.3节给相同量的上界。对于任意 $s$，它也给以 $s$ 为参数的上界，因此该值必等于全部参数的下确界。亦可用第126.4节 $\frac d{ds}(P(s)+sa)=a-\chi_{\nu_s}$，由严格凸性在唯一临界参数 $s(a)$ 取得全局最小值。

本定理在内部指数处建立了匹配的上下界。端点 $a_\pm$ 虽在不变概率中可取到，但不一定对应于本章的有限 Gibbs 参数 $s$，故上述证明不能直接确定端点维数。

## 127.5 Green 测度的局部维数水平集

第122章证明 Green 测度 $\mu_J$ 在所有第 $n$ 层圆柱的质量均为 $2^{-n}$。因此对每个 $x\in J(a)$，第127.1节的球圆柱比较给

$$
\lim_{r\downarrow0}\frac{\log\mu_J(B(x,r))}{\log r}=\frac{\log2}{a}.
$$

反向，若某点处 Green 测度局部维数存在且等于 $d_0>0$，则闭球具有相同的局部维数极限，因为 $\mu_J(B(x,r))\le\mu_J(\overline B(x,r))\le\mu_J(B(x,2r))$，且 $\log(2r)/\log r\to1$。于是可利用

$$
\mu_J(\overline B(x,\zeta L_n))\le 2^{-n}
\le\mu_J(B(x,2L_n)),
$$

两个球半径的对数均与 $\log L_n$ 相差有界量，且 $L_n\to0$。因此局部维数极限与质量夹逼给出 $n\log2/(-\log L_n)\to d_0$，继而该点的 Lyapunov 指数存在且等于 $a=\log2/d_0$。于是内部局部维数水平集与相应的 Lyapunov 水平集相同。定义

$$
\mathcal E(d_0)=\{x\in J:\ \lim_{r\downarrow0}\log\mu_J(B(x,r))/\log r=d_0\},
$$

当 $a=\log2/d_0\in(a_-,a_+)$ 时，有

$$
\dim_H\mathcal E(d_0)=\frac{P(s(a))+s(a)a}{a}.
$$

公平概率对应于参数 $s=0$，其典型局部维数为 $d_G=\log2/\chi_{\nu_0}$。零压力参数 $s_*$ 则对应于具有最大集合维数的水平集（由 $P(s_*)=0$，维数公式给出 $\dim_H J(a_{s_*})=s_*$）。第125章的严格维数不等式区分了这两种典型尺度结构；由指数关于参数的严格递减性还有 $a_{s_*}<a_0^{\rm typ}:=\chi_{\nu_0}$，因为 $s_*>0$。因此具有整个 Julia 集维数的这个水平集对应于较小的平均膨胀指数。

还可从上述包含关系得到对所有点一致成立的粗局部维数界。由 $r_-^n\le l_{\omega|_n}\le q^n$，并根据 127.1 对半径 $r$ 选取整数 $n$，有 $n\log(1/q)+O(1)\le-\log r\le n\log(1/r_-)+O(1)$。公平圆柱质量为 $2^{-n}$，故同一球圆柱比较给 $n\log 2\le-\log\mu_J(B(x,r))\le(n+j)\log 2$。当 $r\downarrow0$ 时 $n\to\infty$，所以
$$
0<\frac{\log2}{\log(1/r_-)}
\le\liminf_{r\downarrow0}\frac{\log\mu_J(B(x,r))}{\log r}
\le\limsup_{r\downarrow0}\frac{\log\mu_J(B(x,r))}{\log r}
\le\frac{\log2}{\log(1/q)}<\infty.
$$
特别地，若局部维数存在，则必为有限正值；因此上述局部维数与 Lyapunov 指数的对应没有遗漏零或无穷的情形。

## 习题

<div data-mb-exercise="ch127-ex01">

从两个子圆柱的间隙界推导第127.1节的球圆柱包含，并严格核对为何可用固定的 $j$ 比较任意小半径的球质量。

</div>
<div data-mb-exercise="ch127-ex02">

证明若某点的 Lyapunov 时间平均存在，则其值必在 $[a_-,a_+]$。需要验证轨道概率的任何弱聚点均不变。

</div>
<div data-mb-exercise="ch127-ex03">

由圆柱压力推导指定长度指数窗口中的词数上界，说明当负参数 $s<0$ 时误差项为何是 $|s|\epsilon$，再证明水平集的维数上界。

</div>
<div data-mb-exercise="ch127-ex04">

利用变分原理的严格凸性与端点范围证明 $P(s)+sa$ 的最小点确实由 $-\!P'(s)=a$ 唯一确定。核对在 $a=\chi_{\nu_0}$ 和 $a=\chi_{\nu_{s_*}}$ 两个参数对应的维数值。

</div>
<div data-mb-exercise="ch127-ex05">

考虑两个比例分别为 $u,v\in(0,1)$、$u+v<1,u\ne v$ 的分离相似分支。令符号 $+$ 的长期频率为 $\vartheta\in(0,1)$，利用 Bernoulli 概率和压力公式推导该频率水平集的 Hausdorff 维数，并与本章的内部 Legendre 公式比较。

</div>

[本章习题解答](SOLUTIONS.md#第一百二十七章)
