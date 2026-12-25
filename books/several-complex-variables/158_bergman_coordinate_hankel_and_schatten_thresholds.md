# 第一百五十八章　坐标 Hankel 算子的谱与 Schatten 类

Toeplitz 算子取乘法后全纯部分的投影，与之互补的 Hankel 算子则测量乘法导致的非全纯部分。对反全纯坐标符号，可以利用加权球上单项式的精确范数计算其全部奇异值。这不仅给出紧性，还揭示一元和多元情形的临界指数为何真正不同。关键是比较全纯坐标乘法向上移动次数时的范数，与它的伴随向下移动次数时的范数；在两者的平方差中，指标在不同坐标间的分配会改变主阶抵消。

## 158.1　投影的乘法分解

设 $\mathcal H=A^2_\alpha(\mathbb B^n)$、$\alpha>-1$，在 $L^2(dV_\alpha)$ 中令 $P$ 为到 $\mathcal H$ 的正交投影。对有界可测符号 $\phi$，乘法算子记为 $M_\phi$，定义
$$
           T_\phi=P M_\phi|_{\mathcal H}:\mathcal H\to\mathcal H,\qquad
           H_\phi=(I-P)M_\phi|_{\mathcal H}:\mathcal H\to\mathcal H^\perp .
\tag{158.1}
$$
这两个算子均有界且范数至多 $\|\phi\|_\infty$。若 $\phi$ 有界全纯，则 $\phi f$ 仍全纯，所以 $H_\phi=0$。对于一般符号，$T_\phi$ 与 $H_\phi$ 是乘法后的互相正交的两部分，故
$$
                      \|H_\phi f\|^2=\|\phi f\|^2-\|T_\phi f\|^2 .
\tag{158.2}
$$
由乘法算子的伴随 $M_\phi^*=M_{\bar\phi}$，也可直接得到 $T_\phi^*=T_{\bar\phi}$，以及
$$
                         H_\phi^*H_\phi=T_{|\phi|^2}-T_\phi^*T_\phi .
\tag{158.3}
$$
这后一式也可通过 (158.2) 的二次型极化证明。对于 $\phi=\bar z_j$，$T_{\bar z_j}=T_{z_j}^*$，故 (158.3) 与坐标乘法算子的交换子直接相关：因为 $H_{z_j}=0$，$T_{|z_j|^2}=T_{z_j}^*T_{z_j}$，
$$
                    H_{\bar z_j}^*H_{\bar z_j}
                                  =T_{z_j}^*T_{z_j}-T_{z_j}T_{z_j}^*.
\tag{158.4}
$$
这个式子显示坐标乘法对其伴随的自交换子为正。

## 158.2　单项式上的精确奇异值

沿用 $p=n+1+\alpha$，记 $k=|\nu|$，$m_\nu=\|z^\nu\|^2$，$e_\nu=z^\nu/\sqrt{m_\nu}$。由 (154.1) 得范数比
$$
                   \frac{m_{\nu+e_j}}{m_\nu}=\frac{\nu_j+1}{p+k},
                \qquad\frac{m_\nu}{m_{\nu-e_j}}=\frac{\nu_j}{p+k-1}
                                      \quad(\nu_j\ge1),
\tag{158.5}
$$
其中 $e_j$ 在多重指标下表示第 $j$ 个坐标单位向量，而 $e_\nu$ 表示归一化函数。由乘法及正交基，
$$
  T_{z_j} e_\nu=\sqrt{\frac{\nu_j+1}{p+k}}\,e_{\nu+e_j},\qquad
  T_{\bar z_j} e_\nu=
  \begin{cases}
   \sqrt{\dfrac{\nu_j}{p+k-1}}\,e_{\nu-e_j},&\nu_j\ge1,\\
   0,&\nu_j=0 .
  \end{cases}
$$
因而 (158.4) 在该基中对角，并有特征值
$$
                   \ell_{\nu,j}=\frac{\nu_j+1}{p+k}
                                   -\frac{\nu_j}{p+k-1}
                       =\frac{p+k-1-\nu_j}{(p+k)(p+k-1)}.
\tag{158.6}
$$
当 $\nu_j=0$ 时，第二项确为零，仍满足合并后的公式。注意 $p>n\ge1$，故分母处处严格正，特别在 $k=0$ 也无除零问题。分子可写为 $p-1+(k-\nu_j)>0$，恰反映了 $H_{\bar z_j}^*H_{\bar z_j}$ 非负。由 (158.6) 亦有
$$
                              0<\ell_{\nu,j}\le\frac1{p+k},
$$
因此这些特征值随总次数增大一致趋零，$H_{\bar z_j}^*H_{\bar z_j}$ 为紧算子；由 Hilbert 空间有界算子的已知性质 $A^*A$ 紧当且仅当 $A$ 紧（也可用第 156.2 节的弱序列证明），$H_{\bar z_j}$ 自身为紧算子。它的奇异值是 $\sqrt{\ell_{\nu,j}}$，集合中应计入每个多重指标的重数。

## 158.3　一复维与多复维的不同临界

对于紧算子 $H$，$\mathcal S_s$（$s>0$）表示奇异值的 $s$ 次幂可和。依 (158.6)，
$$
                     H_{\bar z_j}\in\mathcal S_s
                         \quad\Longleftrightarrow\quad
                           \sum_{\nu\in\mathbb Z_{\ge0}^n}
                                             \ell_{\nu,j}^{\,s/2}<\infty .
\tag{158.7}
$$

若 $n=1$，唯一的指标 $\nu_1=k$，故 (158.6) 的分子为常数 $p-1=\alpha+1$。于是 $\ell_{k,1}\asymp k^{-2}$，奇异值 $\sqrt{\ell_{k,1}}\asymp k^{-1}$。由 $p$ 级数判据，一维条件恰为 $s>1$。

若 $n\ge2$，$\ell_{\nu,j}\lesssim k^{-1}$，总次数 $k$ 的指标个数 $N_k=\binom{n+k-1}{n-1}\asymp k^{n-1}$，故总和在 $n-1-s/2<-1$，即 $s>2n$ 时收敛。为证明这一阈值也是必要的，考虑 $\nu_j\le k/2$ 的那部分指标，则 $k-\nu_j\ge k/2$，从 (158.6) 得 $\ell_{\nu,j}\gtrsim k^{-1}$。此类指标有
$$
                           \sum_{a=0}^{\lfloor k/2\rfloor}
                                       \binom{k-a+n-2}{n-2}\asymp k^{n-1}
$$
个：对每个 $a$，余下的 $n-1$ 个非负整数之和为 $k-a$，组合数在 $0\le a\le k/2$ 时一致与 $k^{n-2}$ 可比（$n=2$ 时它等于 $1$）。因而各总次数层贡献至少常数倍 $k^{n-1-s/2}$，当 $s\le2n$ 时发散。综上
$$
                         \boxed{
                          H_{\bar z_j}\in\mathcal S_s\ \Longleftrightarrow\
                           \begin{cases}
                             s>1,&n=1,\\
                             s>2n,&n\ge2 .
                           \end{cases}}
\tag{158.8}
$$
一元情形中总次数全由所选坐标占据，(158.6) 的两项有更强的主阶抵消；多元情形大多数指标至少分配一部分次数给其他坐标，这个抵消不再达到二阶，从而临界指数改变。这种差异即使改变允许的权参数 $\alpha$ 也不消失。

## 158.4　合并坐标及平方范数的总衰减

作为校验，对所有坐标的 (158.6) 求和，得到同一总次数 $k$ 上
$$
                \sum_{j=1}^n\ell_{\nu,j}
                               =\frac{n}{p+k}-\frac{k}{(p+k)(p+k-1)}
                               =\frac{(n-1)k+n(p-1)}
                                             {(p+k)(p+k-1)}.
$$
所以合并的多元 Hankel 算子 $f\mapsto(H_{\bar z_1}f,\ldots,H_{\bar z_n}f)$ 的平方算子也按总次数对角。$n\ge2$ 时其特征值和 $k^{-1}$ 严格可比，$n=1$ 时仍为 $k^{-2}$，与 (158.8) 一致。这一计算同时表明单坐标 Hankel 紧性可直接推广到有限坐标组合，但对任意有界符号的紧性不能只凭有限组合推断；下一章将利用一致符号逼近处理连续符号。

## 习题

<div data-mb-exercise="ch158-ex01">

**练习 158.1。** 从 (158.1) 的投影正交分解直接证明 (158.3)，再对全纯坐标 $\phi=z_j$ 核对 (158.4)。

</div>

<div data-mb-exercise="ch158-ex02">

**练习 158.2。** 对无权单位圆盘（$n=1,\alpha=0$），写出 (158.6) 的 $\ell_{k,1}$，计算 $\|H_{\bar z}\|_{\mathcal S_2}^2$，并判断它是否迹类（作为两个 Hilbert 空间之间的奇异值可和算子）。

</div>

<div data-mb-exercise="ch158-ex03">

**练习 158.3。** 对无权单位球 $\mathbb B^2$，固定 $j=1$，计算多重指标 $\nu=(0,k)$、$\nu=(k,0)$ 上的 $\ell_{\nu,1}$，比较两者的衰减阶。

</div>

<div data-mb-exercise="ch158-ex04">

**练习 158.4。** 当 $n=3$，$\alpha=1$ 时，判断 $H_{\bar z_j}$ 分别是否属于 $\mathcal S_2,\mathcal S_6,\mathcal S_7$，并说明临界值的发散性质。

</div>

<div data-mb-exercise="ch158-ex05">

**练习 158.5。** 证明合并的坐标 Hankel 算子平方谱为第 158.4 节公式，并对 $n=2$ 说明它属于 $\mathcal S_s$ 的充要条件。

</div>

[本章习题解答](SOLUTIONS.md#第一百五十八章)
