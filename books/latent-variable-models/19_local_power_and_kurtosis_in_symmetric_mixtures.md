# 第十九章　八次根边界上的局部似然与峰度检验

分离比八次根尺度更小时，两份数据几乎看不出区别；分离大得多时，峰度统计量能稳定报警。实际最值得比较的是刚好落在这个尺度：这时既不总能判对，也不是纯猜。本章直接展开每条读数提供的似然比，把留下的一维信号、用样本均值和方差带来的影响，以及能达到的最高功效放在同一条计算线上。

## 19.1　边界上的似然比只剩一个高斯得分

沿用[第十八章](18_unknown_variance_mixture_eighth_root_separation.md)的标准化模型 $P_t$、$s(x)=-H_4(x)/12$，并令 $\lambda\ge0$ 固定、$t_n=\lambda n^{-1/8}$。写对数似然比和得分和为
$$
\ell_n=\log\frac{dP_{t_n}^{\,n}}{dP_0^{\,n}},\qquad D_n=\frac1{\sqrt n}\sum_{i=1}^n s(X_i).
$$

**定理 19.1（匹配方差子模型的局部似然）。** 在 $P_0^{\,n}$ 下，
$$
D_n\Rightarrow N(0,1/6),\qquad
\ell_n=\lambda^4 D_n-\frac{\lambda^8}{12}+o_{\mathbb P_0}(1).
\tag{19.1}
$$
在 $P_{t_n}^{\,n}$ 下，$D_n\Rightarrow N(\lambda^4/6,1/6)$。

**证明。** 令 $B_{n,i}=t_n^4s(X_i)+r_{t_n}(X_i)$，使每条读数的密度比为 $1+B_{n,i}$。由于两密度的积分都为一且 $\mathbb E_0s=0$，有 $\mathbb E_0r_{t_n}=0$。引理 18.1 给出
$$
\mathbb E_0\left|\sum_i r_{t_n}(X_i)\right|^2=O(nt_n^{12})\to0,\qquad
\mathbb E_0\sum_i|B_{n,i}|^3=O(nt_n^{12})\to0.
$$
这些估计还给 $\max_i|B_{n,i}|\to0$ 依概率。在最大值不超过 $1/2$ 的事件上，$\sum_i\log(1+B_{n,i})=\sum_i B_{n,i}-\frac12\sum_i B_{n,i}^2+o_{\mathbb P_0}(1)$，因为三次余项之和趋零。用 Cauchy–Schwarz 得
$$
\mathbb E_0\sum_i|B_{n,i}^2-t_n^8s(X_i)^2|=O(nt_n^{10}+nt_n^{12})\to0.
$$
再由 $nt_n^8=\lambda^8$ 和大数律，平方和趋于 $\lambda^8/6$。线性主项就是 $\lambda^4 D_n$，而 $D_n$ 的高斯极限由独立同分布中心极限定理得到。

为在备择下取极限，注意 $\exp(\ell_n)$ 的零模型二阶矩为 $[1+\chi^2(P_{t_n},P_0)]^n$，趋于 $e^{\lambda^8/6}$，因此这些密度比一致可积。对任一有界连续函数 $f$，备择期望 $\mathbb E_{t_n} f(D_n)$ 等于 $\mathbb E_0[\exp(\ell_n)f(D_n)]$。先截断密度比再用联合分布收敛，随后借一致可积去掉截断，极限为
$$
\mathbb E\big[e^{\lambda^4 D-\lambda^8/12}f(D)\big],\qquad D\sim N(0,1/6).
$$
在高斯密度指数里配平方，即知被倾斜后的 $D$ 的均值是 $\lambda^4/6$、方差仍为 $1/6$。当 $\lambda=0$ 时两模型相同，结论也直接成立。

## 19.2　不知道原假设的均值与方差，也能达到局部功效界

用第十八章的样本超额峰度定义 $K_n=-\sqrt{n/24}\widehat\kappa$。在零模型下 (18.5) 给 $K_n=\sqrt6D_n+o_{\mathbb P_0}(1)$。该余项在备择下也趋零：对任何零模型概率趋零的事件 $A_n$，由密度比二阶矩有界和 Cauchy–Schwarz，备择概率不超过常数乘 $\mathbb P_0(A_n)^{1/2}$。故 $K_n$ 在两侧的极限分别是 $N(0,1)$ 与 $N(\lambda^4/\sqrt6,1)$。

**推论 19.2（边界上的最优功效）。** 固定 $0<\alpha<1$。基于 $K_n>z_{1-\alpha}$ 的检验在复合正态原假设下具有渐近水平 $\alpha$；对上述 $\lambda$ 备择的功效趋于
$$
1-\Phi\!\left(z_{1-\alpha}-\frac{\lambda^4}{\sqrt6}\right).
\tag{19.2}
$$
在该备择序列处，这个值是所有渐近水平不超过 $\alpha$ 的检验的功效上极限界。

**证明。** $K_n$ 平移、尺度不变，所以零模型下同一个分布适用于所有未知 $(\mu,v)$；备择若作同样的平移和缩放，其功效也不变。由两侧极限得到第一部分。固定 $\lambda>0$，在标准化的简单原假设与简单备择之间用似然阈值 $c=\exp(\lambda^4z_{1-\alpha}/\sqrt6-\lambda^8/12)$，记 $\psi_n=\mathbf1\{e^{\ell_n}>c\}$。在原假设下它的拒绝率趋 $\alpha$，在备择下由 (19.1) 和前述小概率事件转移，它的拒绝率趋 (19.2)。对任意检验函数 $0\le\phi_n\le1$，逐点有 $(\phi_n-\psi_n)(e^{\ell_n}-c)\le0$，因而
$$
\mathbb E_{t_n}(\phi_n-\psi_n)\le c\,\mathbb E_0(\phi_n-\psi_n).
$$
在复合原假设下渐近水平不超过 $\alpha$ 的 $\phi_n$，对当前这一个单正态自然也有此限制，故不能超出 $\psi_n$ 的极限功效。$\lambda=0$ 时，功效上界就是水平本身。

可从两个正态扰动再看一次为何未知中心和方差没有抢走第四阶信号：它们在标准正态下的得分分别与 $x$、$x^2-1$ 成正比，$H_4$ 与这两项均正交。这里的最优性仍只针对等权、对称、同成分方差的模型及所述匹配方差路径；不能据此把不等权或不同方差的正态混合也约成同一个高斯实验。

## 19.3　由峰度反解分离度时，零点会吃掉一部分概率

总体关系是 $\kappa=-2t^4$。可用 $\widehat t=\min(1,(-\widehat\kappa/2)_+^{1/4})$ 作样本估计，其中 $x_+=\max(x,0)$；上方截断只是令估计不超过模型允许的上端，在局部序列上以趋一概率不生效。由 (19.2) 前的 $K_n$ 极限及连续映射，
$$
n^{1/8}\widehat t\Rightarrow(\lambda^4+\sqrt6 Z)_+^{1/4},\qquad Z\sim N(0,1).
$$
极限在零点有质量 $\Phi(-\lambda^4/\sqrt6)$，所以分离估计不是以真分离为中心的对称正态误差。这并不妨碍总方差在较快尺度上估计；需要慢下来的是将其拆成成分方差与分离造成的方差。

## 习题

<div data-mb-exercise="ch19-ex01">

利用正态矩验证 $\mathbb E H_4(Z)Z=0$、$\mathbb E H_4(Z)(Z^2-1)=0$。两处为零分别依赖什么结构？

</div>

<div data-mb-exercise="ch19-ex02">

令 $\lambda^4=\sqrt6$、$\alpha=0.05$。求局部功效的近似值。若样本量增至十六倍而真实 $t$ 不变（仍用局部尺度近似），归入公式的 $\lambda$ 及其对应的高斯均值怎样变？

</div>

<div data-mb-exercise="ch19-ex03">

$\lambda=0$ 时，求 $n^{1/8}\widehat t$ 的极限在零点的概率，并写出该极限在 $u>0$ 的分布函数。解释非负约束在估计中的作用。

</div>

<div data-mb-exercise="ch19-ex04">

由引理 18.1 算出整份局部密度比 $e^{\ell_n}$ 的二阶矩极限。用它证明零模型中任意概率为 $o(1)$ 的坏事件，在匹配的备择中也是 $o(1)$，并说明为何不能只凭二阶矩有界推出两个模型完全相同。

</div>

<div data-mb-exercise="ch19-ex05">

用第十八章的 $\widehat v$ 和本章的 $\widehat t$ 估计成分方差为 $\widehat\sigma^2=\widehat v(1-\widehat t^2)$。在固定 $v>0$、$t_n=\lambda n^{-1/8}$ 下，求 $n^{1/4}(\widehat\sigma^2-\sigma_n^2)/v$ 的极限，其中 $\sigma_n^2=v(1-t_n^2)$。

</div>
