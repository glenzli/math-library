# 第三十四章　Bernstein 数与有限严格奇异包含算子

自然包含 $\ell^p\hookrightarrow\ell^q$ 在正向指数情形下不是紧算子，因为标准基向量的像不具有范数收敛子列。但非紧性并不意味着算子在某个高维子空间上必定有一致下界。本章通过 Bernstein 数定量刻画自然包含以及加权对角乘子在有限维子空间上的最小伸长率，并与逼近数比较。

## 34.1 Bernstein 数、逼近数与严格奇异性

给定同一标量域上的 Banach 空间 $X,Y$ 以及有界线性算子 $T:X\to Y$，对正整数 $n$ 定义第 $n$ 个 Bernstein 数与逼近数
$$
 b_n(T)=\sup_{\dim E=n}\ \inf_{\substack{x\in E\\\|x\|_X=1}}\|Tx\|_Y,\qquad
 a_n(T)=\inf_{\operatorname{rank}F<n}\|T-F\|.
 \tag{34.1}
$$
式中的 $F:X\to Y$ 是有界线性算子；若 $n>\dim X$，约定 $b_n(T)=0$。第一个量在每个 $n$ 维子空间内先看最弱的方向，再比较这些下界；第二个量是秩小于 $n$ 的算子可达到的逼近误差的下确界。因为任何这样的 $F$ 在任意 $n$ 维 $E$ 上都必须杀掉某个单位向量，有 $b_n(T)\le a_n(T)$。若 $b_n(T)\to0$，称 $T$ **有限严格奇异**；若仅知道没有任何无限维子空间上 $T$ 一致有下界，则称 **严格奇异**。前者蕴含后者：一个无限维子空间上的正下界会延伸到其中每个有限维子空间。

紧算子均为有限严格奇异算子，此结论不依赖有限秩逼近性质。给定 $\delta>0$，取 $T$ 的单位球像的有限 $\delta$-网，其网点数为 $N$。任意维数超过 $N$ 的子空间内，由 Riesz 引理逐步取 $N+1$ 个两两距离大于 $1/2$ 的单位向量；其中两个的像必属于同一网球。将这两个向量之差归一化，所得向量的像的范数小于 $4\delta$，因此 $b_n(T)\to0$。下一节给出其逆命题不成立的实例。

## 34.2 对角乘子的 Bernstein 数

**定理 34.1（饱和坐标给出的精确数值）。** 设 $1\le p<q\le\infty$，$1/r=1/p-1/q$（按 $1/\infty=0$），$w_j>0$ 有界且非增。对 $D_w:\ell^p\to\ell^q$ 有
$$
 b_n(D_w)=\left(\sum_{j=1}^n w_j^{-r}\right)^{-1/r}.
 \tag{34.2}
$$
特别地，自然包含 $I_{p,q}$ 的 Bernstein 数是 $n^{1/q-1/p}$。

**证明。** 对前 $n$ 个坐标形成的子空间，当 $q<\infty$ 用 Hölder 得
$$
 \|x\|_p\le\|D_wx\|_q
       \left(\sum_{j=1}^n w_j^{-r}\right)^{1/r};
$$
当 $q=\infty$，逐项应用不等式 $|x_j|\le w_j^{-1}\|D_wx\|_\infty$ 再取 $p$ 次幂求和，即得同一估计。这给下界，且在该子空间内取 $|x_j|^p$ 与 $w_j^{-r}$ 成比例即可取等。

为证明任意 $n$ 维子空间 $E$ 上的统一上界，当 $q<\infty$，令 $s_j=w_j^{q/(q-p)}$；当 $q=\infty$ 令 $s_j=w_j$。在 $E$ 上取由 $\|(s_jx_j)\|_\infty\le1$ 定义的单位球。该集合为有限维范数空间的闭单位球，紧且有非零极点 $x$（也可在其上最大化任一严格凸的欧氏平方范数）。极点至少有 $n$ 个坐标满足 $|s_jx_j|=1$。否则由线性代数存在 $0\ne h\in E$ 在所有已饱和坐标为零；在其余有限个前部坐标上不等式有严格余量，而尾部的 $s_jx_j$ 和 $s_jh_j$ 趋零，所以 $x\pm\delta h$ 在足够小的 $\delta>0$ 时仍满足约束，违背极点性。复空间中的相同结论成立，因为要求相应坐标为零构成复线性方程。

在这至少 $n$ 个坐标上，$|x_j|^p=w_j^{-r}$。由于 $w_j$ 非增，$\|x\|_p^p\ge\sum_{j=1}^n w_j^{-r}$。若 $q<\infty$，则
$$
 \|D_wx\|_q^q=\sum_j |s_jx_j|^{q-p}|x_j|^p\le\|x\|_p^p.
$$
因 $p/q-1<0$，利用上述 $\|x\|_p$ 下界可得 $\|D_wx\|_q/\|x\|_p\le(\sum_{j=1}^n w_j^{-r})^{-1/r}$；若 $q=\infty$，同样由 $\|D_wx\|_\infty\le1$ 得到。对全部 $E$ 取上确界得证。$\square$

这给出一个具体的有限严格奇异算子 $I_{p,q}$，而[上一章](33_pitt_compactness_and_diagonal_multipliers.md)的单位向量反例表明其并非紧算子。对可变指数序列空间的扩展可参看 [Lang 与 Nekvinda 的论文](https://arxiv.org/abs/2304.12416)；本节只处理常指数并给出明确的加权式。

## 34.3 自然包含的逼近数

若 $p<q<\infty$，任一有限秩 $F:\ell^p\to\ell^q$ 的 $F e_j$ 属于一个固定有限维有界集。其输出尾部一致趋零，因此 $|(Fe_j)_j|\to0$。考察第 $j$ 个坐标以估计 $I_{p,q}e_j-Fe_j$，得 $\|I_{p,q}-F\|\ge1$。取 $F=0$ 得上界一，故
$$
 a_n(I_{p,q})=1\quad(1\le n<\infty),\qquad
 b_n(I_{p,q})\longrightarrow0 .
 \tag{34.3}
$$
两个量具有不同的渐近行为：逼近数说明不存在依算子范数逼近自然包含的有限秩算子，而 Bernstein 数趋零说明其在任何足够高维的子空间上的最小伸长率都趋于零。若值域扩大到 $\ell^\infty$，有限维有界集不必满足坐标尾部一致趋于零，(34.3) 的论证会变；习题 34.4 给出该端点的精确逼近数。

## 习题

<div data-mb-exercise="ch34-ex01">

**34.1　Bernstein 数对应的最小维数。** 对 $I_{2,4}$，给定 $0<\delta<1$，求保证每个 $n$ 维子空间都含一个 $\ell^2$ 单位向量且 $\ell^4$ 范数至多 $\delta$ 的最小维数。证明再小一维就不保证。

</div>

<div data-mb-exercise="ch34-ex02">

**34.2　Bernstein 数的理想性质。** 设 $A,B$ 为可接在 $T$ 前后的有界线性算子。直接证明 $b_n(BTA)\le\|B\|\|A\|b_n(T)$。讨论 $A$ 在某个候选子空间上的限制具有非零核的情形。

</div>

<div data-mb-exercise="ch34-ex03">

**34.3　幂权对角乘子的 Bernstein 数。** 设 $1\le p<q\le\infty$、$w_j=j^{-\beta}$、$\beta\ge0$，求 $b_n(D_w:\ell^p\to\ell^q)$ 的首项。即使 $\beta$ 只比零略大，紧性有没有改变？

</div>

<div data-mb-exercise="ch34-ex04">

**34.4　端点包含的逼近数与 Bernstein 数。** 对 $I_{1,\infty}:\ell^1\to\ell^\infty$，计算 $a_n$ 和 $b_n$。可试 $F x=\tfrac12(\sum_jx_j)\mathbf 1$，其中 $\mathbf 1$ 是无穷常数序列；下界可利用有限秩像中单位向量像的 Cauchy 子序列。

</div>

<div data-mb-exercise="ch34-ex05">

**34.5　有限秩投影族的非一致性。** 在 $\ell^2$ 上令 $P_m$ 为前 $m$ 个坐标投影，求每个 $b_n(P_m)$，并算 $\lim_{n\to\infty}\sup_m b_n(P_m)$ 和 $\sup_m\lim_{n\to\infty}b_n(P_m)$。判定该有限秩算子族的 Bernstein 数是否具有一致的消失维数。

</div>
