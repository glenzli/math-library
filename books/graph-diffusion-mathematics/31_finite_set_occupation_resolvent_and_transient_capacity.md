# 第三十一章　把单个占据时钟推广到有限点集，为什么仍只需求一个有限维线性系统

第二十九、三十章分析了格点随机游走在单个位置上的占据时间折扣，并由自由 Green 函数算出总质量的长时间变化。当折扣发生在多个格点时，单点公式的各个分母不能简单独立相乘，因为不同格点之间来回访问会产生相互影响。本章建立一个精确的有限矩阵变换，随后在暂留维数中通过正定二次能量解释这些点的联合容量与相互作用。

## 31.1　有限点集上的占据泛函

沿用格点空间 $\mathbb Z^d$ 与连续时间对称最近邻游走 $X_t$，每条近邻边的跳跃速率为 $\kappa>0$。取有限非空点集 $K=\{z_1,\ldots,z_m\}$（各点互异）和正常数 $q_i>0$，定义
$$
 V(x)=\sum_{i=1}^m q_i\mathbf1_{\{x=z_i\}},
 \qquad S_x(t)=\mathbb E_x\exp\left(-\int_0^t V(X_s)ds\right).
 \tag{31.1}
$$
$S_x(t)$ 就是该占据泛函的 Laplace 型期望；它非负、非增且位于 $[0,1]$。记 $\mu>0$，自由转移函数和 Green 函数分别为 $p_t(x,y)$ 与
$$
 G_\mu(x)=\int_0^\infty e^{-\mu t}p_t(x,0)dt,\qquad
 v_\mu(x)=\mu\int_0^\infty e^{-\mu t} S_x(t)dt .
 \tag{31.2}
$$
定义列向量 $g_\mu(x)$ 的第 $i$ 项为 $G_\mu(x-z_i)$，以及矩阵
$$
 \mathsf G_\mu=(G_\mu(z_i-z_j))_{i,j=1}^m,\qquad
 Q=\operatorname{diag}(q_1,\ldots,q_m).
$$
注意 $v_\mu$ 不是某个固定物理时刻的读数，而是用指数分布的时间权作平均所得的量。

## 31.2　有限矩阵预解式

**定理 31.1（有限点集的精确变换）。** 在上述定义下，$A_\mu=Q^{-1}+\mathsf G_\mu$ 严格正定，令
$$
 a_\mu=A_\mu^{-1}\mathbf1 ,
$$
则每一项 $(a_\mu)_i$ 严格正，并且
$$
 v_\mu(x)=1-g_\mu(x)^\mathsf T a_\mu,\qquad
 (a_\mu)_i=q_i v_\mu(z_i).
 \tag{31.3}
$$

**证明。** 固定 $t$，先在每条路径上用积分恒等式
$$
 e^{-\int_0^t V(X_u)du}=
    1-\int_0^t V(X_s)e^{-\int_s^t V(X_u)du}ds .
$$
对未来作 Markov 条件化（$V$ 有界，积分合法），得到
$$
 S_x(t)=1-\sum_i q_i\int_0^t p_s(x,z_i) S_{z_i}(t-s)\,ds.
$$
对 $t$ 作带 $\mu$ 的 Laplace 变换，各卷积非负且变换有限，可用 Tonelli 交换积分，得
$$
 v_\mu(x)=1-\sum_i q_i G_\mu(x-z_i)v_\mu(z_i).
$$
令 $(a_\mu)_i=q_i v_\mu(z_i)$，在 $x=z_j$ 处取值，即为 $Q^{-1}a_\mu+\mathsf G_\mu a_\mu=\mathbf1$。

矩阵 $\mathsf G_\mu$ 由第27章 Fourier 公式有二次型
$$
 w^\mathsf T\mathsf G_\mu w=
 \frac1{(2\pi)^d}\int_{[-\pi,\pi]^d}
  \frac{|\sum_j w_j e^{i z_j\cdot\theta}|^2}{\mu+
                2\kappa\sum_{\ell=1}^d(1-\cos\theta_\ell)}\,d\theta\ge0 .
 \tag{31.4}
$$
故 $A_\mu$ 严格正定（$Q^{-1}$ 正定）。最后，$V(X_s)\le q_{\max}=\max_i q_i$，所以 $S_x(t)\ge e^{-q_{\max}t}$，$v_\mu(x)\ge\mu/(\mu+q_{\max})>0$。于是 $a_\mu$ 的各分量严格正。$\square$

这条正性不是「正定矩阵的逆必逐项非负」；一般正定矩阵没有这种性质。这里右端恰为常数向量，且特殊解由原概率泛函识别，才得到了 $a_\mu>0$ 的逐项结论。

## 31.3　暂留维数中的长期剩余和联合容量

在 $d\ge3$ 时，第28章已经证明 $G_0(0)<\infty$。对每个 $x$，$G_0(x)=\int_0^\infty p_t(x,0)dt$ 同样有限：例如自由热核 Fourier 表示或对称半群的 Cauchy 不等式给 $0\le p_t(x,0)\le p_t(0,0)$。记 $\mathsf G_0,g_0(x)$ 为前述矩阵与向量在 $\mu=0$ 的值。

**定理 31.2（联合容量的二次能量公式）。** 在 $d\ge3$ 时令
$$
 A_0=Q^{-1}+\mathsf G_0,\qquad a_0=A_0^{-1}\mathbf1,\qquad
 C_K=\mathbf1^\mathsf T a_0 .
 \tag{31.5}
$$
则
$$
 S_x(\infty)=1-g_0(x)^\mathsf T a_0>0,\qquad (a_0)_i>0.
 \tag{31.6}
$$
此外联合软容量 $C_K>0$ 可表示成
$$
 C_K=\frac1{\displaystyle
            \min\{w^\mathsf T A_0 w:\mathbf1^\mathsf T w=1\}},
 \qquad w_*=\frac{a_0}{C_K} .
 \tag{31.7}
$$
这里最小值在全实仿射超平面上取得，而唯一最优向量恰为一个严格正的概率向量。

**证明。** 由单调收敛，在暂留维数中 $\mathsf G_\mu\to\mathsf G_0$，且 $\mathsf G_0\succeq0$ 由 (31.4) 的极限即可得出。于是 $A_0$ 正定，有限维矩阵求逆连续性给 $a_\mu\to a_0$；对 $g_\mu(x)$ 也有逐项收敛。由 $S_x(t)$ 的单调有界性，存在极限 $S_x(\infty)$，且以 $u=\mu t$ 换元后，由支配收敛可得 $v_\mu(x)\to S_x(\infty)$。这给出 (31.6) 的等式。

又由 Tonelli，
$$
 \mathbb E_x\int_0^\infty V(X_s)ds
       =\sum_i q_i G_0(x-z_i)<\infty .
$$
因此这项非负累积随机变量几乎必然有限，指数权严格正，其期望亦严格正；由单调有界收敛这恰是 $S_x(\infty)$。由 (31.3) 的第二式取极限知 $a_0$ 各分量严格正，所以 $C_K>0$。

最后，$A_0 w_*=\mathbf1/C_K$，且 $\mathbf1^\mathsf T w_*=1$。任意同一超平面上的 $w=w_*+h$ 满足 $\mathbf1^\mathsf T h=0$，因而
$$
 w^\mathsf TA_0w=\frac1{C_K}+h^\mathsf TA_0h
 \ge\frac1{C_K},
$$
等号当且仅当 $h=0$。得到 (31.7)。$\square$

增加某个 $q_i$ 将 $Q^{-1}$ 的对应对角项减小，最小二次能量不会增加，因此 $C_K$ 不会下降。这种容量刻画点集整体对占据泛函的作用，而不仅取决于成员数。

## 31.4　联合容量与单点容量的关系

由于 $G_0(x)\ge0$，对正向量 $a_0$ 的每个方程，
$$
 (q_i^{-1}+G_0(0))(a_0)_i+
          \sum_{j\ne i}G_0(z_i-z_j)(a_0)_j=1 .
$$
这给出 $(a_0)_i\le (q_i^{-1}+G_0(0))^{-1}$。另一方面，在 (31.7) 的仿射约束中取测试向量 $w=e_i$，给 $1/C_K\le q_i^{-1}+G_0(0)$。因此
$$
 \max_i\frac1{q_i^{-1}+G_0(0)}
 \le C_K\le
 \sum_{i=1}^m\frac1{q_i^{-1}+G_0(0)} .
 \tag{31.8}
$$
两界说明联合容量至少达到任何一个成员的容量，却一般小于把成员看成没有相互影响时的和。

**命题 31.3（远离的两簇容量趋于相加）。** 在 $d\ge3$ 时，固定两组有限点及各点正权，保留第一组位置，将第二组整体平移 $y$。当 $|y|\to\infty$，联合容量趋于两组原容量之和。

**证明。** 对 $d\ge3$，格点 Fourier 表示的 $1/\lambda(\theta)$ 在频域立方体上可积：原点附近与 $|\theta|^{-2}$ 同阶（这里 $\lambda=2\kappa\sum(1-\cos\theta_\ell)$），在维数大于二时可积。这与第28–29章的 Green 极限一致，由支配收敛有
$$
 G_0(x)=\frac1{(2\pi)^d}\int_{[-\pi,\pi]^d}
         e^{ix\cdot\theta}\lambda(\theta)^{-1}\,d\theta .
$$
Riemann–Lebesgue 引理给 $G_0(x)\to0$ 当 $|x|\to\infty$。因此两簇对应的 $A_0$ 的非对角块趋于零，两个对角块分别保持不变且正定。由求逆的连续性，联合 $a_0$ 趋于两个独立向量的拼接，求总和即得容量相加。$\square$

这里的结论仅关于两组点距离远离时的极限，没有未经估计就声明一个统一的有限距离误差率；那需要格点 Green 函数的进一步空间渐近。

## 习题

<div data-mb-exercise="ch31-ex01">

**31.1　两点等强度的有限参数公式。** 设 $q_1=q_2=q$，记 $G_\mu(0)=g$、$G_\mu(z_1-z_2)=h$，求 $a_\mu$ 两项及任意 $v_\mu(x)$ 的表达式。

</div>

<div data-mb-exercise="ch31-ex02">

**31.2　单点容量恢复。** 在 $d\ge3$、$m=1$ 的情形，从 (31.5)–(31.7) 恢复第二十九章的长期剩余质量和单点容量。

</div>

<div data-mb-exercise="ch31-ex03">

**31.3　两个暂留点的联合容量。** 在 $d\ge3$ 时取相同的两点强度 $q$，记 $g=G_0(0)$、$h=G_0(z_1-z_2)$，求联合容量，与两个单点容量之和比较；在点间距离趋无穷时求极限。

</div>

<div data-mb-exercise="ch31-ex04">

**31.4　忽略交叉项的容量界。** 从 (31.7) 用一般仿射测试向量、以及从 $A_0a_0=\mathbf1$ 和 $a_0>0$ 的逐项方程，各自重新推导 (31.8) 的一侧。

</div>

<div data-mb-exercise="ch31-ex05">

**31.5　统一强度参数的单调性。** 若所有 $q_i$ 同时乘以 $c>1$，证明暂留联合容量不减。再说明当 $c\downarrow0$ 时，$C_K/c$ 趋于原来的 $\sum_iq_i$。

</div>

[查看本章题解](SOLUTIONS.md#第三十一章)
