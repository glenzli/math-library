# 第3章　从加权素数和到临界线

在连续的对数坐标上，两个长度相同区间的重叠长度形成三角函数。它是将离散素数幂迹转成连续函数的最简单平滑器，并且 Laplace 变换在右半平面不消失。

若直接对每个素数迹使用逐项绝对值界，求和通常只在比所需临界线更右侧的区域收敛。这里将区间重叠得到的平滑窗乘在迹的权重上，再对窗的位置积分；关键是其变换不能在欲排除零点的区域中消失。

## 3.1 三角权重及变换

令 $0<h<\log2/2$，$I=(0,h)$、$J=(d,d+h)$、$\lambda>0$。求 $t\in I$ 且 $t+\lambda\in J$ 的集合长度，即

$$
\theta_h(d-\lambda)=(h-|d-\lambda|)_+ .
$$

事实上两区间的左端相差 $d-\lambda$，当绝对值不小于 $h$ 时交为空，否则交长为 $h-|d-\lambda|$。$\theta_h$ 也是区间 $[-h/2,h/2]$ 的指标函数与自身的卷积。用卷积公式（有限支集保证 Fubini）得到

$$
\int_{-h}^h\theta_h(u)e^{-zu}\,du
=\left(\frac{2\sinh(hz/2)}{z}\right)^2=:K_h(z).
$$

$z=0$ 时连续延拓为 $h^2$。其余零点满足 $hz/2\in i\pi\mathbb Z$，因此整个 $\operatorname{Re} z>0$ 内无零点。

## 3.2 解析桥梁

取 $\lambda_{p,j}=j\log p$，$c_{p,j}=(\log p)a_{p,j}/p^j$ 并定义

$$
S_h(d)=\sum_{p,j\ge1}c_{p,j}\theta_h(d-\lambda_{p,j}).
$$

局部只有有限项。在良好处 Hasse 界 $|a_{p,j}|\le2p^{j/2}$，坏处使用对应局部因子的幂和（有限个坏素数）。在 $\operatorname{Re} z>1/2$，$\sum_{p,j}|c_{p,j}|p^{-j\operatorname{Re} z}<\infty$，因 $j=1$ 可由素数集合上的 $\sum \log p/p^\sigma$（$\sigma>1$）控制，$j\ge2$ 是收敛几何尾项。

**命题 3.1。** 若 $S_h$ 在 $d\ge0$ 上有界，则椭圆曲线 $L(E,1+z)$ 的对数导数从绝对收敛域延拓为 $\operatorname{Re} z>0$ 上的全纯函数。

**证明。** Laplace 积分 $F(z)=\int_0^\infty S_h(d)e^{-zd}\,{\rm d}d$ 在右半平面局部一致收敛，且每阶求导可由 $d^k e^{-\varepsilon d}$ 控制。绝对收敛域交换求和，且每个中心 $\lambda_{p,j}>h$，故

$$
F(z)=K_h(z)\sum_{p,j} c_{p,j}p^{-jz}
=-K_h(z)\frac{L'}{L}(E,1+z).
$$

右半平面 $K_h$ 非零，$-F/K_h$ 即所求延拓。若已知 $L$ 在此域亚纯，则其零点或极点会令对数导数有非零整数留数，不可能存在。证毕。

H 的加权迹界正是上面假设；再使用已知完成函数的函数方程，右半平面无零对应左半平面无零。这个桥梁不能反过来仅由平滑器或单素数界推出。H §1.2 的全局高度与局部交估计，以及其证明所依赖的原稿材料，是单独的外部研究结论。

## 练习

<div data-mb-exercise="sac-03-01">

**练习 3.1。** 若 $h=1/4,d=2,\lambda=2.1$，算 $\theta_h(d-\lambda)$。

</div>

<div data-mb-exercise="sac-03-02">

**练习 3.2。** 计算 $\int_{\mathbb R}\theta_h(u)\,du$。

</div>

<div data-mb-exercise="sac-03-03">

**练习 3.3。** 若有 $S_h(d)=O((1+d)^m)$ 而非有界，命题 3.1 的延拓是否仍成立？

</div>

<div data-mb-exercise="sac-03-04">

**练习 3.4。** 若 $L(E,s)$ 在 $s_0$ 有重数 $m>0$ 的零，给出 $L'/L$ 的局部表达。

</div>
