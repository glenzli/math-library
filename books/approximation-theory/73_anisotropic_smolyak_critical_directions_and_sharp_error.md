# 第七十三章　各向异性稀疏求积的临界方向与误差锐性

前两章的 Smolyak 求积假定所有方向的 Fourier 衰减指数相同。实际问题中，有的方向只有较弱的平滑性，而另一些方向的高频早已十分微小。如果在每个方向仍使用相同的层级成本，就会把本可省下的节点用在更光滑的方向。本章设计带不同层级权重的稀疏规则，证明决定其点数与误差的对数因子的并非总维数，而是恰好最不平滑的方向数。

## 73.1 混合各向异性类与权重

仍在周期环面 $\mathbb T^d$ 上。设各方向有衰减指数 $s_i>1$，考虑系数类

$$
|c_{\boldsymbol k}|\le M\prod_{i=1}^d(1+|k_i|)^{-s_i},
$$

其中 $M>0$，按这些系数构造的 Fourier 级数绝对一致收敛。沿用第71章的二进嵌套梯形公式及差值 $\Delta_\ell$，并记 $D_{\boldsymbol\ell}=\bigotimes_i\Delta_{\ell_i}$。将第71章的单层估计逐个方向应用，得

$$
|D_{\boldsymbol\ell}f|\le M C_{\boldsymbol s}
2^{-\sum_i s_i\ell_i},\qquad
C_{\boldsymbol s}=\prod_i\max(1+2\zeta(s_i),2^{s_i+1}\zeta(s_i)).
$$

设 $s=\min_i s_i$，令 $R=\{i:s_i=s\}$ 为临界方向集，$m=|R|\ge1$，其余方向集合记 $S$。选择权重 $w_i$ 满足

$$
w_i=1\quad(i\in R),\qquad
1<w_i<s_i/s\quad(i\in S).
$$

当 $S$ 为空，条件退化为等权重。对于任意整数层级预算 $L\ge0$，定义

$$
\mathcal I_L=\{\boldsymbol\ell\in\mathbb N_0^d:
\boldsymbol w\cdot\boldsymbol\ell\le L\},\qquad
A_L^{\boldsymbol w}f=\sum_{\boldsymbol\ell\in\mathcal I_L}D_{\boldsymbol\ell}f.
$$

对高平滑方向选 $w_i>1$，使其深层网格消耗更多层级预算；但又要求 $sw_i<s_i$，使误差的剩余几何和仍然收敛。这两个严格间隙是本章论证的关键。

## 73.2 误差尾部按临界方向分解

各方向 $s_i>1$ 给绝对可和性，所以与第71章相同，通过矩形望远镜和得到 $I(f)=\sum_{\boldsymbol\ell}D_{\boldsymbol\ell}f$。为估计未包含的层级，将临界方向层级和记为 $n=\sum_{i\in R}\ell_i$，其余方向指标记为 $\boldsymbol v=(\ell_i)_{i\in S}$，定义 $a(\boldsymbol v)=\sum_{i\in S}w_i v_i\ge0$。则

$$
|I(f)-A_L^{\boldsymbol w}f|
\le MC_{\boldsymbol s}\sum_{\boldsymbol v\ge0}2^{-\sum_{i\in S}s_i v_i}
\sum_{n\ge0,\ n>L-a(\boldsymbol v)}
\binom{n+m-1}{m-1}2^{-sn}.
$$

引入一维尾函数（这里 $T$ 是实阈值）：

$$
H(T)=\sum_{n\in\mathbb N_0,\ n>T}\binom{n+m-1}{m-1}2^{-sn}.
$$

第71章的几何尾估计及取整数部分给出：存在仅依赖 $m,s$ 的常数 $C$，对任何实 $T$，

$$
H(T)\le C(1+\max(T,0))^{m-1}2^{-s\max(T,0)}.
$$

确实当 $T\ge0$ 时，令 $n=\lfloor T\rfloor+j$，$j\ge1$，组合数可由常数乘 $(1+T)^{m-1}(1+j)^{m-1}$ 控制，且 $2^{-s\lfloor T\rfloor}\le2^s2^{-sT}$；剩余几何和有限。若 $T<0$，内层为全部非负层级和，它有有限常数上界。

代入 $T=L-a(\boldsymbol v)$，有 $\max(T,0)\le L$，亦有 $2^{-s\max(T,0)}\le2^{-sT}$。因此

$$
\begin{aligned}
|I(f)-A_L^{\boldsymbol w}f|
&\le CM C_{\boldsymbol s}(1+L)^{m-1}2^{-sL}
\sum_{\boldsymbol v\ge0}2^{-\sum_{i\in S}(s_i-sw_i)v_i}\\
&=CM C_{\boldsymbol s}(1+L)^{m-1}2^{-sL}
\prod_{i\in S}(1-2^{-(s_i-sw_i)})^{-1}.
\end{aligned}
$$

每个因子都有限，恰因为选了 $sw_i<s_i$。故误差上界为固定参数下的

$$
|I(f)-A_L^{\boldsymbol w}f|
\le C_{\boldsymbol s,\boldsymbol w,d}M(1+L)^{m-1}2^{-sL}.
$$

若直接选 $w_i=s_i/s$，上述剩余几何因子变为无穷，不能直接使用此改进估计。

## 73.3 点数上界与下界

令 $\mathcal G_L^{\boldsymbol w}$ 为所有允许指标对应张量网格的并，点数 $N_L^{\boldsymbol w}=|\mathcal G_L^{\boldsymbol w}|$。权重均正，故指标集向下封闭；由第71章的最小差层分割，

$$
N_L^{\boldsymbol w}=\sum_{\boldsymbol\ell\in\mathcal I_L}\prod_i h_{\ell_i},
\quad h_0=1,\quad h_\ell=2^{\ell-1}\ (\ell\ge1).
$$

按未去重网格点数上界 $2^{|\boldsymbol\ell|}$，用 73.2 同样的分组得

$$
N_L^{\boldsymbol w}
\le\sum_{\boldsymbol v:a(\boldsymbol v)\le L}2^{\sum_{i\in S}v_i}
\sum_{n=0}^{\lfloor L-a(\boldsymbol v)\rfloor}
\binom{n+m-1}{m-1}2^n .
$$

内层按最大组合数及几何和，至多为常数乘 $2^{L-a(\boldsymbol v)}(1+L)^{m-1}$。于是

$$
N_L^{\boldsymbol w}\le C_d\,2^L(1+L)^{m-1}
\prod_{i\in S}(1-2^{-(w_i-1)})^{-1},
$$

利用的是另一严格条件 $w_i>1$。

反向只计高平滑方向均为零层、临界方向层级全正且总和为 $L$ 的差层张量。对于整数 $L\ge m$，这些共有 $\binom{L-1}{m-1}$ 个，每个有 $2^{L-m}$ 个点，彼此不交。因此

$$
N_L^{\boldsymbol w}\ge 2^{L-m}\binom{L-1}{m-1}.
$$

对于固定参数、充分大整数 $L$，得到精确数量阶 $N_L^{\boldsymbol w}\asymp 2^L(1+L)^{m-1}$。

## 73.4 临界频率给误差下界

只利用临界方向构造坏函数。取 $\boldsymbol\ell_R$ 各分量正且总和 $L+1$，令 $k_i=2^{\ell_i-1}$ 对 $i\in R$，而 $k_i=0$ 对 $i\in S$。这种模式在高平滑方向只能有零层响应。临界方向的非零差值仍对应选择坐标子集，因 $w_i=1$，所有真子集都满足预算，完整临界集超出预算。因此与第72章相同，

$$
A_L^{\boldsymbol w}e^{i\boldsymbol k\cdot x}=(-1)^{m+1},
\qquad I(e^{i\boldsymbol k\cdot x})=0.
$$

叠加这些正频率向量与其相反数形成实余弦和，每一对允许 Fourier 系数大小为 $M\prod_{i\in R}(1+2^{\ell_i-1})^{-s}$，高平滑方向的因子为一。它们的误差同号，故

$$
\sup_f|I(f)-A_L^{\boldsymbol w}f|
\ge2M\binom L{m-1}2^{-s(L+1)}\qquad(L\ge m-1).
$$

与 73.2 合并，得该特定规则的无噪声最坏误差阶（按计划网格节点数）：

$$
\boxed{\sup_f|I(f)-A_L^{\boldsymbol w}f|
\asymp M(N_L^{\boldsymbol w})^{-s}
(1+\log N_L^{\boldsymbol w})^{(s+1)(m-1)}.}
$$

特别若只有一个最不平滑的方向，即 $m=1$，这个误差阶中便没有额外对数幂。若全部方向同等平滑，恢复第72章的 $m=d$ 结果。下界只针对本规则，并非全体采样算法的不可辨识下界。

## 73.5 习题

<div data-mb-exercise="ch73-ex01">

将第71章的单层系数估计推广到各方向指数 $s_i$ 不同的情形，并证明全层级差值和仍为目标积分。

</div>

<div data-mb-exercise="ch73-ex02">

证明实阈值尾函数 $H(T)$ 的上界，并按临界方向分组证明带权稀疏规则的误差阶上界。

</div>

<div data-mb-exercise="ch73-ex03">

给出加权指标集合的差层精确计数，以及点数上下界；说明两种不同的几何因子分别需要 $w_i>1$ 和 $sw_i<s_i$ 的原因。

</div>

<div data-mb-exercise="ch73-ex04">

用仅含临界方向的频率构造最坏误差下界，从而推导按计划点数计量的准确数量阶。

</div>

<div data-mb-exercise="ch73-ex05">

对于三方向指数 $(2,3,5)$，给出一个符合条件的权重组，并分析点数和误差的数量阶；再比较若第三方向变成指数二时的结果。

</div>

[本章习题解答](SOLUTIONS.md#第七十三章)
