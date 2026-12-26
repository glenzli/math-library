# 第四十三章　局部 B 样条的双对偶基为何具有指数衰减，怎样得到无限样条空间的正交投影

上一章已在实直线建立 cardinal B 样条整移位的 Riesz 稳定性及有限带宽 Gram 符号。虽然基函数自身有紧支撑，但要从一般 $L^2$ 函数提取精确样条投影的系数，就要反解 Gram 卷积。逆矩阵未必还保持有限支撑，却可以由符号的正下界证明具有指数衰减。本章从一个明确的 Neumann 级数构造该逆，再建立双正交基、唯一系数与正交投影公式。

## 43.1　Gram 卷积算子和周期倒数

沿用第42章记号，$S_pc=\sum_j c_j B_p(\cdot-j)$，$g_k=\langle B_p,B_p(\cdot-k)\rangle$，$G_p(\theta)=\sum_k g_k e^{-ik\theta}$，且 $0<A_p\le G_p\le1$。$L^2$ 与 $\ell^2$ 的复内积均约定在第一变量线性。

定义离散卷积算子

$$
 (\mathcal G c)_j=\sum_{k=-p}^{p}g_kc_{j-k}.
 \tag{43.1}
$$

这个有限卷积关于离散 Fourier 变换恰为乘以 $G_p$。由 (42.4)，$S_p$ 有界，其 Hilbert 空间伴随满足

$$
 (S_p^*f)_j=\langle f,B_p(\cdot-j)\rangle_{L^2}.
 \tag{43.2}
$$

事实上对有限 $c$，$\langle S_pc,f\rangle=\sum_j c_j\langle B_p(\cdot-j),f\rangle=\langle c,S_p^*f\rangle$，故该表达确为伴随坐标；$\|S_p^* f\|_{\ell^2}\le\|f\|_2$。并且 $S_p^*S_p=\mathcal G$，因为其第 $j$ 项等于 $\sum_i c_i g_{j-i}$（用 (42.5) 的平移不变性以及 $g_{-k}=g_k$）。有界延拓保证这些等式在所有 $\ell^2$ 序列成立。

所以 Gram 卷积正定可逆，逆算子的 Fourier 乘子正好是连续的正函数 $1/G_p$。我们下面不仅证明逆算子有界，还给出其卷积系数的绝对可和与衰减速率。

## 43.2　Neumann 级数给逆卷积系数的指数界

取

$$
 \gamma=\frac{2}{1+A_p},\qquad
 q=\frac{1-A_p}{1+A_p}\in[0,1).
$$

由于 $G_p$ 的值在 $[A_p,1]$ 内，对任意 $\theta$，

$$
 |1-\gamma G_p(\theta)|\le q .
$$

因此有一致绝对收敛的函数级数

$$
 \frac1{G_p(\theta)}
   =\gamma\sum_{r=0}^\infty(1-\gamma G_p(\theta))^r.
 \tag{43.3}
$$

令 $b_k$ 为这个周期倒数的 Fourier 系数，即

$$
 b_k=\frac1{2\pi}\int_{-\pi}^\pi
                 \frac{e^{ik\theta}}{G_p(\theta)}\,d\theta .
 \tag{43.4}
$$

因 $G_p$ 为实偶函数，$b_k$ 实且 $b_{-k}=b_k$。

**定理 43.1（逆 Gram 的指数衰减）。** 当 $p\ge1$ 且 $q>0$ 时，对所有 $k$，

$$
 |b_k|\le
   \frac{\gamma}{1-q}\,q^{\lceil |k|/p\rceil}.
 \tag{43.5}
$$

特别地 $(b_k)\in\ell^1(\mathbb Z)$，且其 Fourier 级数 $\sum_k b_ke^{-ik\theta}$ 一致收敛到 $1/G_p$。若 $q=0$（包括 $p=0$ 的情形），则 $G_p=1$，逆系数为 $b_0=1,b_k=0\ (k\ne0)$。

**证明。** 先设 $p\ge1,q>0$。由 (42.6)，$1-\gamma G_p$ 是次数不超过 $p$ 的三角多项式，故其第 $r$ 次幂的 Fourier 系数在 $|k|>pr$ 时为零（由有限乘积的频率指标相加）。所有系数的绝对值又不大于该幂的统一范数 $\|(1-\gamma G_p)^r\|_\infty\le q^r$。将一致收敛的 (43.3) 代入 (43.4) 并逐项积分，前 $r<\lceil |k|/p\rceil$ 的项全部为零，所以

$$
 |b_k|\le\gamma\sum_{r\ge\lceil |k|/p\rceil}q^r
         =\frac{\gamma}{1-q}\,q^{\lceil |k|/p\rceil}.
$$

该几何衰减直接给 $\ell^1$。其 Fourier 级数因绝对一致收敛定义连续函数，且系数等于 $1/G_p$ 的所有系数，由 Fourier 唯一性两函数相同。若 $q=0$，$A_p=1$，由 $A_p\le G_p\le1$ 知 $G_p=1$，故系数为所述单位脉冲。证毕。

令 $g=(g_k)$，则 $g$ 有限支撑而 $b\in\ell^1$，相乘 Fourier 级数给 $\sum_k(g*b)_k e^{-ik\theta}=1$，所以

$$
 (g*b)_k=\delta_{k0}.
 \tag{43.6}
$$

离散 $\ell^2$ 上以 $b$ 作卷积从而是 $\mathcal G$ 的逆。具体来说，卷积算子有界，因为 $\|b*c\|_2\le\sum_k|b_k|\|c(\cdot-k)\|_2=\|b\|_1\|c\|_2$，并且在有限序列上由 (43.6) 可核对左右逆，延拓到 $\ell^2$ 后仍成立。

这个证明得到指数衰减不需要研究复平面多项式的全部根，只依赖实周期符号的正下界及其有限次数。常数由这里所用的谱区间给定，未必达到真实衰减的最佳指数。

## 43.3　双对偶基及其空间局部化

定义实直线上的对偶生成函数

$$
 \widetilde B_p(x)=\sum_{k\in\mathbb Z}b_kB_p(x-k).
 \tag{43.7}
$$

因为 $b\in\ell^1\subset\ell^2$，它属于前章的闭样条空间 $V_p$。点态表达在每个紧区间仍只涉及有限项，因此它继承 $B_p$ 的样条光滑性质。

**定理 43.2（双正交基）。** 令 $\widetilde B_j(x)=\widetilde B_p(x-j)$，$B_j(x)=B_p(x-j)$。则

$$
 \langle\widetilde B_j,B_i\rangle_{L^2}=\delta_{ij}
                      \quad(i,j\in\mathbb Z).
 \tag{43.8}
$$

并且这些 $\widetilde B_j$ 自身在 $V_p$ 中张成一个 Riesz 基；对有限 $c$ 有

$$
 \sum_j|c_j|^2
     \le \left\|\sum_j c_j\widetilde B_j\right\|_2^2
     \le A_p^{-1}\sum_j|c_j|^2.
 \tag{43.9}
$$

**证明。** 对偶移位 $\widetilde B_j$ 在原 B 样条中的系数为 $b_{k-j}$。应用 (43.1)–(43.2) 及 (43.6)，其与 $B_i$ 的配对等于 $(g*b)_{i-j}=\delta_{ij}$，得到 (43.8)。

给定有限系数 $c$，其对偶基展开为 $S_p(b*c)=S_p\mathcal G^{-1}c$。离散 Fourier 域中乘子为 $1/G_p$，故由 (42.2)（先于有限序列成立，再由 $\ell^2$ 连续延拓），

$$
 \left\|\sum_j c_j\widetilde B_j\right\|_2^2
   =\frac1{2\pi}\int_{-\pi}^{\pi}
                     |C(\theta)|^2G_p(\theta)^{-1}\,d\theta.
$$

$1\le G_p^{-1}\le A_p^{-1}$，再次使用 Parseval 得 (43.9)。由于 $\mathcal G^{-1}$ 是 $\ell^2$ 上有界双射且 $S_p$ 从 $\ell^2$ 满射到 $V_p$，对偶展开也是一个到 $V_p$ 的有界双射，故为 Riesz 基。证毕。

对于 $p\ge1,q>0$，还可逐点估计 $\widetilde B_p$ 的空间衰减。由第30章的单位分解及非负性，$0\le B_p\le1$。若 $B_p(x-k)\ne0$，则 $k\in[x-m,x]$。因此 $|k|\ge\max(0,|x|-m)$，且该区间内的整数数目至多 $m+1$。从 (43.5) 得

$$
 |\widetilde B_p(x)|
  \le (m+1)\frac{\gamma}{1-q}\,
                    q^{\max(0,|x|-m)/p}.
 \tag{43.10}
$$

这里用 $q^{\lceil |k|/p\rceil}\le q^{|k|/p}$。故即使对偶基不是紧支撑，其值仍有逐点的指数包络。若 $q=0$ 则它等于原紧支撑基，结论更直接。

## 43.4　最小平方误差投影由对偶系数读出

**定理 43.3（正交投影及精确系数）。** 对任意 $f\in L^2(\mathbb R)$，其在 $V_p$ 上的正交投影为

$$
 \Pi_{V_p}f=\sum_{j\in\mathbb Z}
             \langle f,\widetilde B_j\rangle B_j
           =S_p\mathcal G^{-1}S_p^*f .
 \tag{43.11}
$$

该系数是平方可和的，级数于 $L^2$ 收敛。投影唯一最小化 $\|f-s\|_2$（$s\in V_p$）。

**证明。** 令 $c=\mathcal G^{-1}S_p^*f\in\ell^2$，定义候选 $s=S_pc\in V_p$。由 $S_p^*S_p=\mathcal G$，有 $S_p^*(f-s)=0$，即 $f-s$ 与每个 $B_j$ 正交，故与它们的闭张成空间 $V_p$ 正交。因而 $s$ 是正交投影；对任意 $v\in V_p$，有 $\|f-v\|_2^2=\|f-s\|_2^2+\|s-v\|_2^2$，给唯一最小性。

由 (43.8)、$s=S_pc$ 且样条展开在 $L^2$ 收敛，可知 $\langle s,\widetilde B_j\rangle=c_j$（在复内积第一变量线性约定下）。而 $f-s$ 与所有 $\widetilde B_j\in V_p$ 正交，所以 $c_j=\langle f,\widetilde B_j\rangle$，得到 (43.11)。证毕。

若以任意 $f$ 直接取原基配对 $\langle f,B_j\rangle$ 作为样条系数，通常不是正交投影，因为重叠基不正交。式 (43.11) 精确指明需要反解 Gram 卷积；对偶函数是这一反解在空间域中的表达。

## 43.5　一次样条逆 Gram 的精确衰减

当 $p=1$，上一章给 $g_0=2/3,\ g_{\pm1}=1/6$，故 (43.6) 化成二阶差分方程

$$
 b_{k-1}+4b_k+b_{k+1}=6\delta_{k0}.
 \tag{43.12}
$$

对 $k\ne0$，特征方程 $r^2+4r+1=0$ 的两个根为 $-2\pm\sqrt3$。记 $r=-2+\sqrt3\in(-1,0)$，另一个根的绝对值大于一。由于要求系数绝对可和，且 $b_{-k}=b_k$，可寻找 $b_k=C r^{|k|}$ 形式的倒数系数。对 $k\ne0$ 直接满足齐次方程，在 $k=0$ 将其代入得到 $C(4+2r)=6$，即

$$
 b_k=\sqrt3\,(-2+\sqrt3)^{|k|}.
 \tag{43.13}
$$

该候选绝对可和且满足完整卷积等式，由 Gram 逆的唯一性，它就是定理43.1 的逆系数，而非仅仅近似公式。相邻指数项改变符号，绝对值衰减比例为 $2-\sqrt3$。这一例子证明了正的原样条 Gram 矩阵的逆系数未必全部非负，并且显式通用 Neumann 衰减界允许真实衰减更加迅速。

还有一个范数核对：由 (43.7) 与 (43.8)，以及 $b_k$ 实且平方可和，
$\|\widetilde B_p\|_2^2=\sum_k b_k\langle B_k,\widetilde B_0\rangle=b_0$。因此一次对偶生成函数的范数平方为 $\sqrt3$，符合 (43.9)（$A_1=1/3$）给单个单位系数时的界 $1\le\|\widetilde B_1\|^2\le3$。

**小结。** Gram 符号的倒数通过 Neumann 级数给局部基的指数衰减逆卷积；以该逆作用至原样条基即可构造双正交 Riesz 基及精确正交投影。一次样条还允许精确解出每一个逆 Gram 系数，从而看见符号交替及真正的衰减比例。

## 习题

<div data-mb-exercise="ch43-ex01">

对于 $p=0$ 的区间指标基，求 $b_k,\widetilde B_0$ 和投影在每个单位区间上的取值。

</div>

<div data-mb-exercise="ch43-ex02">

对一次样条，$A_1=1/3$，求 Neumann 级数选取的 $\gamma,q$，并由 (43.5) 给出 $|b_3|$ 的上界。用 (43.13) 对照真实的 $|b_3|$。

</div>

<div data-mb-exercise="ch43-ex03">

对任意 $p$，令 $f=B_p(\cdot-2)$。利用 (43.8)–(43.11) 求其投影系数及投影函数。

</div>

<div data-mb-exercise="ch43-ex04">

证明通过 (43.11) 得到的投影算子满足 $\Pi_{V_p}^2=\Pi_{V_p}$ 且自伴。提示：可直接使用 $S_p\mathcal G^{-1}S_p^*$。

</div>

<div data-mb-exercise="ch43-ex05">

对一次样条，计算 $b_0,b_1,b_2$，并验证在 $k=1$ 处的齐次差分等式。再核对 $\|\widetilde B_1\|_2^2=b_0$。

</div>
