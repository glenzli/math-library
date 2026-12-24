# 第二十章　边界从给定温度变成给定通量，离散式怎样平稳过渡

Robin 条件可以看成边界在约束值与约束通量之间逐渐改变权重。若只把 Robin 条件改写成“通量等于边值误差除以一个小数”，然后直接装进弱式，小数趋零时的罚项就会飞到无穷。这里把边界误差与网格上的可分辨长度一起缩放：强边值时恢复 Nitsche，纯通量时只留下可解释的通量残差项，而且整个参数区间用同一条逆迹估计就能证明稳定。

## 20.1 从边界残差直接写出离散式

沿用[第十九章](19_symmetric_nitsche_dirichlet_and_dual_error.md)的网格、空间和边法导数。设真实边界条件写成
$$
 u+\epsilon\,\partial_n u=g_D+\epsilon g_N=:g_\epsilon,\qquad \epsilon\ge0 .
 \tag{20.1}
$$
$\epsilon$ 有长度量纲；取 $\epsilon=0$ 就是给值，而除以 $\epsilon$ 再令其趋于无穷得到给通量 $\partial_n u=g_N$。记 $d_F=h_F/\gamma$。先用分部积分的残差 $(\nabla w,\nabla v)-(\partial_n w,v)_\Gamma-(f,v)$，再加入
$$
 \sum_F\frac{\langle w+\epsilon\partial_n w-g_\epsilon,\,
                             v-d_F\partial_n v\rangle_F}{\epsilon+d_F}.
 \tag{20.2}
$$
精确解令两个残差同时消失，故所得离散法一致。把 $w,v$ 项整理后，得到对称的试探型
$$
 \begin{aligned}
 a_{\epsilon,h}(w,v)
  =(\nabla w,\nabla v)+\sum_F\frac{1}{\epsilon+d_F}\big[
      &\langle w,v\rangle_F
      -d_F\langle\partial_nw,v\rangle_F-d_F\langle w,\partial_nv\rangle_F\\
      &-\epsilon d_F\langle\partial_nw,\partial_nv\rangle_F\big],
 \end{aligned}
 \tag{20.3}
$$
右侧为 $(f,v)+\sum_F\langle g_\epsilon,v-d_F\partial_n v\rangle_F/(\epsilon+d_F)$。边值项没有分母 $\epsilon$，而是 $\epsilon+d_F$；当物理长度已经小于网格上的 $d_F$，边值罚强度饱和在 $d_F^{-1}$ 附近，而不是继续按 $\epsilon^{-1}$ 增长。

## 20.2 用一个常数控制整个参数区间

记 $\|v\|_{\epsilon,h}^2=\|\nabla v\|_2^2+\sum_F(\epsilon+d_F)^{-1}\|v\|_F^2$；增强范数另外加上 $\sum_Fd_F\|\partial_n v\|_F^2$。离散空间上，增强项由 (19.2) 以 $C_{\mathrm{tr}}/\gamma$ 倍梯度能量控制。

**定理 20.1（参数一致强制性）。** 若固定 $\gamma>2C_{\mathrm{tr}}$，则每个有限 $\epsilon\ge0$ 的型满足
$$
 a_{\epsilon,h}(v_h,v_h)
 \ge (1-2C_{\mathrm{tr}}/\gamma)\|\nabla v_h\|_2^2+
       \frac12\sum_F\frac{\|v_h\|_F^2}{\epsilon+d_F}.
 \tag{20.4}
$$

**证明。** 对每条边，用 Young 不等式估计交叉项：
$$
 \frac{2d_F}{\epsilon+d_F}|\langle\partial_n v_h,v_h\rangle_F|
 \le \frac{1}{2(\epsilon+d_F)}\|v_h\|_F^2
       +\frac{2d_F^2}{\epsilon+d_F}\|\partial_n v_h\|_F^2 .
$$
加上型内的负通量平方项后，被减去的通量系数至多
$$
 \frac{2d_F^2+\epsilon d_F}{\epsilon+d_F}
   =d_F\frac{2d_F+\epsilon}{\epsilon+d_F}\le2d_F .
$$
代入离散逆迹估计即得 (20.4)。对有限 $\epsilon$，梯度项和边值项共同排除常数核。$\square$

同一个增强范数下，型的连续性也与 $\epsilon$ 无关。比如交叉项的归一系数为 $\sqrt{d_F/(\epsilon+d_F)}\le1$，通量平方项的归一系数为 $\epsilon/(\epsilon+d_F)\le1$。由一致性、(20.4) 和离散增强范数的控制，重复 (19.4) 的论证得到对增强误差的最佳逼近界，其常数不随 $\epsilon$ 变坏。这个结论没有断言精确解的 $H^2$ 范数对所有数据也统一有界；近 Neumann 时，若总源与给定总通量不平衡，解本身的常数部分仍会发散。

## 20.3 两个极限的矩阵检查

$\epsilon=0$ 时 (20.3) 恢复原来的对称 Dirichlet Nitsche 型，因为 $1/d_F=\gamma/h_F$，负通量平方项消失。当 $\epsilon\to\infty$（固定网格），边界部分的极限为
$$
 a_{\infty,h}(w,v)=(\nabla w,\nabla v)-\sum_Fd_F\langle\partial_n w,\partial_n v\rangle_F,\qquad
 L_{\infty,h}(v)=(f,v)+\sum_F\langle g_N,v-d_F\partial_n v\rangle_F .
 \tag{20.5}
$$
这个式子保留了通量的残差稳定项，**不是**字面上的普通 Neumann Galerkin 矩阵。不过对真实满足 $\partial_nu=g_N$ 的解，残差为零，所以仍是同一个 Neumann 问题的相容离散。用 $v_h=1$ 测试，得到相容条件 $\int_\Omega f+\int_\Gamma g_N=0$。满足它后，(19.2) 与 $\gamma>C_{\mathrm{tr}}$ 使 (20.5) 在去掉常数的商空间上强制，其上的解唯一。有限 $\epsilon$ 时 $v_h=1$ 还能给边值与通量残差的加权总量。对固定相容数据，可据此用 $\sum_F\int_F[u_\infty-g_D-d_F(\partial_nu_\infty-g_N)]=0$ 选出极限中的常数代表。相容或不相容时的常数规模，都可用习题 20.5 的缩放分块证明。

上述方法的源头和更多误差估计可见 [Juntunen 与 Stenberg 的原论文](https://doi.org/10.1090/S0025-5718-08-02183-2)。这里选择直接从一个边界残差重组，便于同时看见一致性、参数缩放和极限中剩余的通量项。

## 习题

<div data-mb-exercise="ch20-ex01">

**20.1　不要漏掉负的通量平方项。** 从残差 (20.2) 展开，分项推得式 (20.3) 及其负载。若只删去该负项而不改右侧，精确解留下什么离散残差？

</div>

<div data-mb-exercise="ch20-ex02">

**20.2　一个区间元覆盖所有有限参数。** 区间长度 $h$，两端都弱施加 (20.1)，且 $d_F=d=h/\gamma$。沿端点向量 $(1,1)$ 和 $(1,-1)$ 算出对称矩阵的特征值。比较有限 $\epsilon$ 的正定阈值及 $\epsilon\to\infty$ 两个特征值的极限。

</div>

<div data-mb-exercise="ch20-ex03">

**20.3　纯通量时必须先核对总量。** 由 (20.5) 证明总通量相容是可解的充要条件，并说明为什么只能确定到一个加法常数。为什么负的通量平方项并没有额外造出零模态？

</div>

<div data-mb-exercise="ch20-ex04">

**20.4　有限参数也能精确保住一条仿射函数。** 用同一仿射函数 $u$ 的边值和外法导数作为 $g_D,g_N$，取 $f=0$。写出两种残差均为零的理由，并解释当 $\epsilon=\infty$ 时“精确”的含义。

</div>

<div data-mb-exercise="ch20-ex05">

**20.5　总量失配怎样逼出发散的常数方向。** 用 $v_h=1$ 得出有限 $\epsilon$ 时边值和通量残差的加权恒等式。固定网格，写 $u_h=c_\epsilon+z_\epsilon$、$\int_\Omega z_\epsilon=0$，并以 $\epsilon^{-1}c_\epsilon$ 为未知量。证明若总量 $F_*=\int_\Omega f+\int_\Gamma g_N\ne0$，则 $c_\epsilon=\epsilon F_*/|\Gamma|+O(1)$ 而 $z_\epsilon$ 有界；若 $F_*=0$，写出极限的常数规范。

</div>
